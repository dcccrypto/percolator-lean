//! FeedRelay (certified ELF `feed_relay`) driver: wire format, builders, parsers, a mock Pyth push feed, and
//! [`FeedRelayStack`], which deploys a Core market whose oracle authority is the relay PDA and drives
//! push / crank / halt on a [`World`].
//!
//! Source of truth: `client/feedrelay.ts` (builders, `parseRelayCfg`, `parseFeed`), `e2e/feedrelay-e2e.ts` (how the
//! root, the push-PDA source and the mode 1 market are set up) and `Companions/FeedRelay.lean` (CfgOff, InitIx, RErr).
//! Nothing here is trusted: a wrong byte makes the program refuse the instruction.
use crate::core::*;
use crate::world::{Fail, MarketId, Sent, World};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

pub const RELAY_CFG_SIZE: usize = 352;
pub const RELAY_VERSION: u8 = 3;
pub const ROOT_SIZE: usize = 10_048;
pub const FEED_SIZE: usize = 32;
pub const RELAY_SEED: &[u8] = b"frly";
pub const ROOT_SEED: &[u8] = b"frrt";
pub const SOURCE_PYTH_V2: u8 = 1;
pub const DEFAULT_MIN_FUND_DT: u64 = 10;
/// Log event ids (`log64`): a crank that calls Core logs EVT_CRANK, a held one EVT_HOLD (cfg crankCount unchanged).
pub const EVT_CRANK: u64 = 123;
pub const EVT_HOLD: u64 = 127;
pub const BPF_UPGRADEABLE: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
/// Pyth PriceUpdateV2 account discriminator (OracleAdapter `DISC_PYTH_V2`).
pub const PRICE_UPDATE_V2_DISC: u64 = 0xcdf47e9d6323f122;
pub const MOCK_FEED_SIZE: usize = 200;

/// Relay error codes (mirrors TS `RERR`).
pub mod rerr {
    pub const PROG_MISMATCH: u32 = 960;
    pub const HALTED: u32 = 961;
    pub const NOT_GUARDIAN: u32 = 962;
    pub const BAD_PARAMS: u32 = 963;
    pub const SOURCE_MISMATCH: u32 = 964;
    pub const WIDE_CONF: u32 = 965;
    pub const FEED_MISMATCH: u32 = 966;
    pub const BAD_PDA: u32 = 967;
    pub const CFG_MISMATCH: u32 = 968;
    pub const MARKET_MISMATCH: u32 = 969;
    pub const WRONG_MODE: u32 = 970;
    pub const TOO_SOON: u32 = 971;
    pub const NOT_ACTIVE: u32 = 972;
    pub const BAD_SOURCE: u32 = 973;
    pub const NOT_REGISTRAR: u32 = 974;
    pub const BAD_ROOT: u32 = 975;
    pub const NOT_REGISTERED: u32 = 976;
    pub const SOURCE_RETIRED: u32 = 977;
    pub const SOURCE_DRIFT: u32 = 978;
    pub const NOT_PUSH_FEED: u32 = 979;
    pub const NOT_UPGRADE_AUTH: u32 = 980;
    pub const NOT_PINNABLE: u32 = 981;
}
/// Toly OracleAdapter errors the relay surfaces (mirrors TS `OERR`).
pub mod oerr {
    pub const FEED_STALE: u32 = 300;
    pub const FEED_WIDE_CONF: u32 = 301;
    pub const FEED_MISMATCH: u32 = 302;
    pub const BAD_FEED_FORMAT: u32 = 304;
    pub const BAD_FEED_ID: u32 = 305;
}

/// Mirrors TS `deriveRelayPda`: PDA `["frly", cfg]` of the relay program (mode 1: the market's oracleAuth).
pub fn derive_relay_pda(rp: &Address, cfg: &Address) -> (Address, u8) {
    Address::find_program_address(&[RELAY_SEED, cfg.as_ref()], rp)
}
/// Mirrors TS `deriveRelayRoot`: THE relay root PDA `["frrt"]`.
pub fn derive_relay_root(rp: &Address) -> (Address, u8) {
    Address::find_program_address(&[ROOT_SEED], rp)
}
/// Mirrors TS `programDataOf`.
pub fn program_data_of(prog: &Address) -> Address {
    Address::find_program_address(&[prog.as_ref()], &BPF_UPGRADEABLE).0
}
/// Mirrors TS `derivePushFeed`: Pyth push-oracle PDA `[shard u16 LE, feed_id]` under the push program.
pub fn derive_push_feed(push_prog: &Address, shard: u16, feed_id: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[&shard.to_le_bytes(), feed_id.as_slice()], push_prog)
}

/// Mirrors TS `InitRelayParams`.
#[derive(Clone, Debug)]
pub struct InitRelayParams {
    pub source_type: u8,
    /// 0 = push into a Custom FEED, 1 = crank a Core market whose oracle authority is the relay PDA.
    pub mode: u8,
    /// Seconds (Pyth publish time vs the Clock).
    pub max_source_age: u64,
    pub max_conf_bps: u64,
    pub feed_id: [u8; 32],
    pub pda_bump: u8,
    pub ewma_alpha_bps: u64,
    pub ewma_max_dev_bps: u64,
    pub mult_bps: u64,
    pub min_fund_dt: u64,
    /// Index of the source's entry in the relay root (RegisterSource order).
    pub root_idx: u8,
}
impl Default for InitRelayParams {
    fn default() -> Self {
        Self {
            source_type: SOURCE_PYTH_V2,
            mode: 1,
            max_source_age: 60,
            max_conf_bps: 50,
            feed_id: [0xb7; 32],
            pda_bump: 0,
            ewma_alpha_bps: 0,
            ewma_max_dev_bps: 500,
            mult_bps: 0,
            min_fund_dt: DEFAULT_MIN_FUND_DT,
            root_idx: 0,
        }
    }
}

fn wr(k: Address, signer: bool) -> AccountMeta {
    AccountMeta::new(k, signer)
}
fn ro(k: Address, signer: bool) -> AccountMeta {
    if signer {
        AccountMeta::new_readonly(k, true)
    } else {
        AccountMeta::new_readonly(k, false)
    }
}

/// Mirrors TS `initRelay` (op 0). `fom` = the fresh FEED (mode 0, signs) or the Core market (mode 1). `cfg` signs.
pub fn ix_init_relay(rp: Address, cfg: Address, percolator: Address, source: Address, guardian: Address, fom: Address, p: &InitRelayParams) -> Instruction {
    let mut d = vec![0u8; 96];
    d[0] = 0;
    d[1] = p.source_type;
    d[2] = p.mode;
    d[3] = p.pda_bump;
    d[8..16].copy_from_slice(&p.max_source_age.to_le_bytes());
    d[16..24].copy_from_slice(&p.max_conf_bps.to_le_bytes());
    d[24..56].copy_from_slice(&p.feed_id);
    d[56..64].copy_from_slice(&p.ewma_alpha_bps.to_le_bytes());
    d[64..72].copy_from_slice(&p.ewma_max_dev_bps.to_le_bytes());
    d[72..80].copy_from_slice(&p.mult_bps.to_le_bytes());
    d[80..88].copy_from_slice(&p.min_fund_dt.to_le_bytes());
    d[88] = p.root_idx;
    Instruction {
        program_id: rp,
        accounts: vec![wr(cfg, true), ro(percolator, false), ro(source, false), ro(guardian, false), wr(fom, p.mode == 0), ro(derive_relay_root(&rp).0, false)],
        data: d,
    }
}

/// Mirrors TS `push` (op 1, mode 0, permissionless).
pub fn ix_push(rp: Address, cfg: Address, feed: Address, source: Address) -> Instruction {
    Instruction { program_id: rp, accounts: vec![wr(cfg, false), wr(feed, false), ro(source, false), ro(derive_relay_root(&rp).0, false)], data: vec![1] }
}

/// Mirrors TS `setHalt` (op 2, guardian signs).
pub fn ix_set_halt(rp: Address, cfg: Address, guardian: Address, halt: bool) -> Instruction {
    Instruction { program_id: rp, accounts: vec![wr(cfg, false), ro(guardian, true)], data: vec![2, halt as u8] }
}

/// Mirrors TS `crank` (op 3, mode 1, permissionless): price (+ premium funding) CPI into Core UpdateOracle.
pub fn ix_crank(rp: Address, cfg: Address, market: Address, source: Address, relay_pda: Address, percolator: Address) -> Instruction {
    Instruction {
        program_id: rp,
        accounts: vec![wr(cfg, false), wr(market, false), ro(source, false), ro(relay_pda, false), ro(percolator, false), ro(derive_relay_root(&rp).0, false)],
        data: vec![3],
    }
}

/// Mirrors TS `initRoot` (op 4). `authority` must be the relay program's upgrade authority and signs (and pays the rent).
/// A zero owner disables that source type; a zero push program disables Pyth.
pub fn ix_init_root(rp: Address, authority: Address, registrar: Address, pyth_push_prog: Address, owner_pyth: Address, owner_chainlink: Address, owner_switchboard: Address) -> Instruction {
    let mut d = vec![0u8; 168];
    d[0] = 4;
    d[8..40].copy_from_slice(registrar.as_ref());
    d[40..72].copy_from_slice(pyth_push_prog.as_ref());
    d[72..104].copy_from_slice(owner_pyth.as_ref());
    d[104..136].copy_from_slice(owner_chainlink.as_ref());
    d[136..168].copy_from_slice(owner_switchboard.as_ref());
    Instruction {
        program_id: rp,
        accounts: vec![wr(derive_relay_root(&rp).0, false), wr(authority, true), ro(SYSTEM_PROGRAM_ID, false), ro(rp, false), ro(program_data_of(&rp), false)],
        data: d,
    }
}

/// Mirrors TS `registerSource` (op 5): the registrar adds one exact source account (Pyth: shard + bump of its push PDA).
pub fn ix_register_source(rp: Address, registrar: Address, source: Address, source_type: u8, shard: u16, bump: u8) -> Instruction {
    let mut d = vec![0u8; 5];
    d[0] = 5;
    d[1] = source_type;
    d[2..4].copy_from_slice(&shard.to_le_bytes());
    d[4] = bump;
    Instruction { program_id: rp, accounts: vec![wr(derive_relay_root(&rp).0, false), ro(registrar, true), ro(source, false)], data: d }
}

/// Mirrors TS `retireSource` (op 6).
pub fn ix_retire_source(rp: Address, registrar: Address, idx: u8) -> Instruction {
    Instruction { program_id: rp, accounts: vec![wr(derive_relay_root(&rp).0, false), ro(registrar, true)], data: vec![6, idx] }
}

fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}
fn pk_at(b: &[u8], o: usize) -> Address {
    Address::new_from_array(b[o..o + 32].try_into().unwrap())
}

/// Mirrors TS `parseRelayCfg`.
#[derive(Clone, Debug)]
pub struct RelayCfg {
    pub version: u8,
    pub source_type: u8,
    pub mode: u8,
    pub halt: u8,
    pub percolator: Address,
    pub feed: Address,
    pub source_account: Address,
    pub source_owner: Address,
    pub source_feed_id: [u8; 32],
    pub guardian: Address,
    pub max_source_age: u64,
    pub max_conf_bps: u64,
    pub last_push_slot: u64,
    pub push_count: u64,
    pub market: Address,
    pub market_id: u64,
    pub pda_bump: u8,
    pub ewma_alpha_bps: u64,
    pub ewma_max_dev_bps: u64,
    pub ewma_price: u64,
    pub mult_bps: u64,
    pub min_fund_dt: u64,
    pub crank_count: u64,
    pub cum_fund_e6: u64,
    pub fund_carry: u64,
    pub carry_sign: u8,
    pub root_idx: u8,
    pub ewma_tag: u32,
}
pub fn parse_relay_cfg(b: &[u8]) -> Result<RelayCfg, String> {
    if b.len() != RELAY_CFG_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != 0x594c_5246 {
        return Err("not a RelayCfg".into());
    }
    Ok(RelayCfg {
        version: b[4],
        source_type: b[5],
        mode: b[6],
        halt: b[7],
        percolator: pk_at(b, 8),
        feed: pk_at(b, 40),
        source_account: pk_at(b, 72),
        source_owner: pk_at(b, 104),
        source_feed_id: b[136..168].try_into().unwrap(),
        guardian: pk_at(b, 168),
        max_source_age: u64_at(b, 200),
        max_conf_bps: u64_at(b, 208),
        last_push_slot: u64_at(b, 216),
        push_count: u64_at(b, 224),
        market: pk_at(b, 232),
        market_id: u64_at(b, 264),
        pda_bump: b[272],
        ewma_alpha_bps: u64_at(b, 280),
        ewma_max_dev_bps: u64_at(b, 288),
        ewma_price: u64_at(b, 296),
        mult_bps: u64_at(b, 304),
        min_fund_dt: u64_at(b, 312),
        crank_count: u64_at(b, 320),
        cum_fund_e6: u64_at(b, 328),
        fund_carry: u64_at(b, 336),
        carry_sign: b[344],
        root_idx: b[346],
        ewma_tag: u32::from_le_bytes(b[348..352].try_into().unwrap()),
    })
}

/// Mirrors TS `parseFeed` (mode 0 Custom FEED: magic "FEED"@0, price@8, conf@16, publishSlot@24).
pub fn parse_feed(b: &[u8]) -> Result<(u64, u64, u64), String> {
    if b.len() != FEED_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != 0x4445_4546 {
        return Err("not a FEED".into());
    }
    Ok((u64_at(b, 8), u64_at(b, 16), u64_at(b, 24)))
}

/// The 133 bytes of a fully verified Pyth `PriceUpdateV2` (expo -8) padded to [`MOCK_FEED_SIZE`]; mirrors the
/// e2e's `mockPythBytes`. `price_e6` / `conf_e6` are 1e6-scaled USD (stored x100 at expo -8).
pub fn mock_pyth_bytes(authority: &Address, feed_id: &[u8; 32], price_e6: u64, conf_e6: u64, publish_time: i64, posted_slot: u64) -> Vec<u8> {
    let mut d = vec![0u8; MOCK_FEED_SIZE];
    let (price, conf) = ((price_e6 * 100) as i64, conf_e6 * 100);
    d[0..8].copy_from_slice(&PRICE_UPDATE_V2_DISC.to_le_bytes());
    d[8..40].copy_from_slice(authority.as_ref());
    d[40] = 1; // verification level Full
    d[41..73].copy_from_slice(feed_id);
    d[73..81].copy_from_slice(&price.to_le_bytes());
    d[81..89].copy_from_slice(&conf.to_le_bytes());
    d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
    d[93..101].copy_from_slice(&publish_time.to_le_bytes());
    d[101..109].copy_from_slice(&(publish_time - 1).to_le_bytes());
    d[109..117].copy_from_slice(&price.to_le_bytes());
    d[117..125].copy_from_slice(&conf.to_le_bytes());
    d[125..133].copy_from_slice(&posted_slot.to_le_bytes());
    d
}

/// (Re)write the mock Pyth push-feed account `feed` (owner `pyth_owner`) with `price_e6` published at the World's
/// current unix time and posted one slot ago. This is the e2e's `writeSource`.
pub fn write_pyth_feed(w: &mut World, feed: &Address, pyth_owner: &Address, feed_id: &[u8; 32], price_e6: u64, conf_e6: u64) {
    let (ts, slot) = (w.unix_time(), w.slot());
    let data = mock_pyth_bytes(feed, feed_id, price_e6, conf_e6, ts, slot.saturating_sub(1));
    w.set_data(feed, pyth_owner, data);
}

/// Make `authority` the upgrade authority of the relay program in the LiteSVM programdata account (LiteSVM's
/// `add_program` leaves it None, and InitRoot requires the upgrade authority to sign).
pub fn set_upgrade_authority(w: &mut World, prog: &Address, authority: &Address) {
    let pd = program_data_of(prog);
    let mut acc: Account = w.svm.get_account(&pd).expect("programdata account of the relay").into();
    acc.data[12] = 1;
    acc.data[13..45].copy_from_slice(authority.as_ref());
    w.svm.set_account(pd, acc).unwrap();
}

/// A deployed relay + Core market (mode 1) and the keys that drive it.
pub struct FeedRelayStack {
    pub rp: Address,
    pub cfg: Address,
    pub root: Address,
    pub pda: Address,
    pub pda_bump: u8,
    pub market: MarketId,
    pub source: Address,
    pub push_prog: Address,
    pub pyth_owner: Address,
    pub feed_id: [u8; 32],
    pub guardian: Keypair,
    pub registrar: Keypair,
    pub params: InitRelayParams,
    /// Last price / confidence written by [`set_feed_price`] (1e6-scaled USD).
    pub price_e6: u64,
    pub conf_e6: u64,
    cfg_kp: Keypair,
}

impl FeedRelayStack {
    /// Core market defaults + the given relay params (`mode` is forced to 1). Mirrors the e2e's `relay1Market`.
    pub fn deploy(w: &mut World, params: InitRelayParams) -> Self {
        Self::deploy_with(w, params, MarketParams::default())
    }

    /// Steps: load `feed_relay`; make the admin its upgrade authority; InitRoot (registrar, push program, Pyth owner);
    /// write a mock Pyth push-PDA source at the initial market price and RegisterSource it; allocate the cfg (a signer
    /// keypair, program-owned, 352 B); derive the relay PDA; create the Core market with oracle authority = the PDA
    /// (`World::market_external`); InitRelay (mode 1).
    pub fn deploy_with(w: &mut World, mut params: InitRelayParams, mp: MarketParams) -> Self {
        params.mode = 1;
        let rp = w.load("feed_relay");
        let admin = w.admin.insecure_clone();
        set_upgrade_authority(w, &rp, &admin.pubkey());
        let registrar = Keypair::new();
        let push_prog = Keypair::new().pubkey();
        let pyth_owner = Keypair::new().pubkey();
        let root = derive_relay_root(&rp).0;
        let ix = ix_init_root(rp, admin.pubkey(), registrar.pubkey(), push_prog, pyth_owner, Address::default(), Address::default());
        w.send_as(&[ix], &[&admin]).unwrap_or_else(|e| panic!("InitRoot: {e} {:?}", e.logs));
        // source = the push-oracle PDA [shard 0, feed id] of the stand-in push program, owned by the Pyth stand-in
        let (source, sbump) = derive_push_feed(&push_prog, 0, &params.feed_id);
        write_pyth_feed(w, &source, &pyth_owner, &params.feed_id, mp.init_price, mp.init_price * 4 / 10_000);
        let ix = ix_register_source(rp, registrar.pubkey(), source, SOURCE_PYTH_V2, 0, sbump);
        w.send_as(&[ix], &[&registrar]).unwrap_or_else(|e| panic!("RegisterSource: {e} {:?}", e.logs));
        params.root_idx = 0;
        // cfg must sign InitRelay, so it is a keypair address allocated as a relay-owned account
        let cfg_kp = Keypair::new();
        let cfg = cfg_kp.pubkey();
        w.alloc_at(cfg, &rp, RELAY_CFG_SIZE);
        let (pda, bump) = derive_relay_pda(&rp, &cfg);
        params.pda_bump = bump;
        let market = w.market_external(mp.clone(), pda);
        let guardian = Keypair::new();
        let core = w.core;
        let ix = ix_init_relay(rp, cfg, core, source, guardian.pubkey(), w.mkt(market), &params);
        w.send_as(&[ix], &[&cfg_kp]).unwrap_or_else(|e| panic!("InitRelay: {e} {:?}", e.logs));
        w.note(format!("feedrelay {rp} cfg {cfg} pda {pda} source {source} market {}", market.0));
        let feed_id = params.feed_id;
        FeedRelayStack { rp, cfg, root, pda, pda_bump: bump, market, source, push_prog, pyth_owner, feed_id, guardian, registrar, params, price_e6: mp.init_price, conf_e6: mp.init_price * 4 / 10_000, cfg_kp }
    }

    /// Write the mock Pyth source at `price_e6` / `conf_e6` (1e6-scaled USD), published at the World's current unix time.
    /// Call it in the slot of the crank: the relay refuses a source older than `max_source_age` seconds (300 / 305 stale).
    pub fn set_feed_price(&mut self, w: &mut World, price_e6: u64, conf_e6: u64) {
        self.price_e6 = price_e6;
        self.conf_e6 = conf_e6;
        write_pyth_feed(w, &self.source, &self.pyth_owner, &self.feed_id, price_e6, conf_e6);
    }

    /// Mode 0 only (op 1). Not usable on the mode 1 stack deployed by [`deploy`]; the relay answers wrongMode 970.
    pub fn push(&self, w: &mut World) -> Result<Sent, Fail> {
        let ix = ix_push(self.rp, self.cfg, self.cfg_feed(w), self.source);
        w.send_as(&[ix], &[])
    }

    /// Op 3: price crank into Core UpdateOracle. Permissionless. A crank in the same slot as Core's last update is
    /// refused by Core (126); a gate-held crank succeeds with EVT_HOLD (127) and no Core call (see [`crank_landed`]).
    pub fn crank(&self, w: &mut World) -> Result<Sent, Fail> {
        let ix = ix_crank(self.rp, self.cfg, w.mkt(self.market), self.source, self.pda, w.core);
        w.send_as(&[ix], &[])
    }

    /// Op 2, signed by the guardian.
    pub fn halt(&self, w: &mut World, halt: bool) -> Result<Sent, Fail> {
        let ix = ix_set_halt(self.rp, self.cfg, self.guardian.pubkey(), halt);
        let g = self.guardian.insecure_clone();
        w.send_as(&[ix], &[&g])
    }

    /// Op 2 signed by an arbitrary key (for the notGuardian 962 check).
    pub fn halt_as(&self, w: &mut World, who: &Keypair, halt: bool) -> Result<Sent, Fail> {
        let ix = ix_set_halt(self.rp, self.cfg, who.pubkey(), halt);
        w.send_as(&[ix], &[who])
    }

    pub fn cfg_state(&self, w: &World) -> RelayCfg {
        parse_relay_cfg(&w.svm.get_account(&self.cfg).expect("cfg account").data).expect("relay cfg")
    }
    pub fn is_halted(&self, w: &World) -> bool {
        self.cfg_state(w).halt != 0
    }
    /// Core's mark and last-oracle-slot for the stack's market.
    pub fn mark(&self, w: &World) -> u64 {
        w.mkt_u64(self.market, MKT_MARK_PRICE)
    }
    pub fn last_oracle_slot(&self, w: &World) -> u64 {
        w.mkt_u64(self.market, MKT_LAST_ORACLE_SLOT)
    }
    fn cfg_feed(&self, w: &World) -> Address {
        self.cfg_state(w).feed
    }
    /// The relay's cfg keypair (it only signs InitRelay).
    pub fn cfg_keypair(&self) -> &Keypair {
        &self.cfg_kp
    }
}

/// Mirrors TS `crankLanded`: a crank executed when the cfg's `crank_count` grew (a hold leaves it unchanged).
pub fn crank_landed(before: &RelayCfg, after: &RelayCfg) -> bool {
    after.crank_count > before.crank_count
}
/// True when a landed transaction's logs carry an EVT_HOLD (`Program log: 0x7f, ...`).
pub fn logs_have_hold(s: &Sent) -> bool {
    s.logs.iter().any(|l| l.contains("Program log: 0x7f,"))
}
