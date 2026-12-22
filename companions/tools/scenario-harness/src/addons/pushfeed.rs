//! PushFeed (ELF `pushfeed`, draft) driver: wire format, builders, parsers, a deploy helper ([`PfStack`]) and a Rust mirror of
//! the aggregation (the Nat model `Companions/PushFeedModel.lean` `aggregate`) and of the Post per-entry checks (SPEC §4 with
//! BUILD-NOTES 4: replay / one-post-per-slot only against a stored post of the same key generation).
//!
//! Source of truth for the wire format: `client/pushfeed.ts` and `Companions/PushFeed.lean` (RootOff, SetOff, KeyOff, FeedOff,
//! PostOff, PostIx, ParOff). The mirror is written from the model and the SPEC, not from the handler, so a handler that drifts
//! from the model shows up as a differential mismatch. Nothing here is trusted: a wrong byte makes the program refuse.
use crate::core::SYSTEM_PROGRAM_ID;
pub use crate::world::{Fail, Sent};
use crate::world::World;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

pub const ELF: &str = "pushfeed";
pub const ROOT_SIZE: usize = 192;
pub const SET_SIZE: usize = 640;
pub const FEED_SIZE: usize = 512;
pub const KEYS_MAX: usize = 8;
pub const BATCH_MAX: usize = 28;
pub const MAX_PRICE: u64 = 1_000_000_000_000;
pub const BPS: u64 = 10_000;
pub const ROOT_SEED: &[u8] = b"pfrt";
pub const BPF_UPGRADEABLE: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
pub const COMPUTE_BUDGET: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
pub const DELAY_MIN: u64 = 216_000;
pub const DELAY_MAX: u64 = 2_160_000;
pub const TTL_MULT: u64 = 7;
pub const MAGIC_FEED: u32 = 0x4445_4546;
pub const MAGIC_PFDA: u32 = 0x4144_4650;
pub const MAGIC_PSET: u32 = 0x5445_5350;
pub const MAGIC_PFRT: u32 = 0x5452_4650;

/// Log event ids (`log64`, first word).
pub mod evt {
    pub const ROOT: u64 = 160;
    pub const SET: u64 = 161;
    pub const FEED: u64 = 162;
    pub const POST: u64 = 163;
    pub const SKIP: u64 = 164;
    pub const AGG: u64 = 165;
    pub const PROPOSE: u64 = 166;
    pub const APPLY: u64 = 167;
    pub const CANCEL: u64 = 168;
    pub const REMOVE: u64 = 169;
    pub const TIGHTEN: u64 = 170;
    pub const REVERT: u64 = 171;
    pub const PAUSE: u64 = 172;
    pub const PAUSERS: u64 = 173;
}

/// Program error codes (mirrors TS `PFERR`).
pub mod pferr {
    pub const BAD_ROOT: u32 = 1300;
    pub const BAD_SET: u32 = 1301;
    pub const BAD_FEED: u32 = 1302;
    pub const SET_MISMATCH: u32 = 1303;
    pub const NOT_ADMIN: u32 = 1304;
    pub const NOT_GUARDIAN: u32 = 1305;
    pub const NOT_PUSHER: u32 = 1306;
    pub const BAD_PARAMS: u32 = 1307;
    pub const BAD_KEYS: u32 = 1308;
    pub const PENDING_BUSY: u32 = 1309;
    pub const NO_PENDING: u32 = 1310;
    pub const TOO_EARLY: u32 = 1311;
    pub const EXPIRED: u32 = 1312;
    pub const NOT_TIGHTER: u32 = 1313;
    pub const NOT_PAUSER: u32 = 1314;
    pub const ALREADY_INIT: u32 = 1315;
    pub const NOT_UPGRADE_AUTH: u32 = 1316;
    pub const BAD_BATCH: u32 = 1317;
    pub const BAD_RECIPIENT: u32 = 1318;
    /// Percolator `PErr.aliasedAccounts` (duplicate account in the instruction).
    pub const ALIASED: u32 = 109;
    /// Percolator `PErr.invalidInstruction` (unknown opcode).
    pub const INVALID_INSTRUCTION: u32 = 123;
}

/// Post per-entry skip codes (EVT_SKIP word 2).
pub mod skip {
    pub const PRICE: u64 = 1;
    pub const CONF: u64 = 2;
    pub const FUTURE: u64 = 3;
    pub const OLD: u64 = 4;
    pub const REPLAY: u64 = 5;
    pub const SAME_SLOT: u64 = 6;
    pub const POLICY: u64 = 7;
}

pub mod kind {
    pub const ADD_KEY: u8 = 1;
    pub const SET_PARAMS: u8 = 2;
    pub const SET_POLICY: u8 = 3;
    pub const CLOSE_FEED: u8 = 4;
}

/// Toly OracleAdapter error codes.
pub mod oerr {
    pub const FEED_STALE: u32 = 300;
    pub const FEED_WIDE_CONF: u32 = 301;
    pub const FEED_MISMATCH: u32 = 302;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub k: u64,
    pub max_age_slots: u64,
    pub max_age_secs: u64,
    pub max_future_secs: u64,
    pub band_bps: u64,
    pub conf_cap_bps: u64,
}
impl Default for Params {
    /// TS `DEFAULT_PARAMS`: k 2, 75 slots, 30 s, 10 s future, band 50 bps, conf cap 50 bps.
    fn default() -> Self {
        Params { k: 2, max_age_slots: 75, max_age_secs: 30, max_future_secs: 10, band_bps: 50, conf_cap_bps: 50 }
    }
}
impl Params {
    pub fn with_k(k: u64) -> Self {
        Params { k, ..Default::default() }
    }
    pub fn write(&self, b: &mut [u8], off: usize) {
        for (i, v) in [self.k, self.max_age_slots, self.max_age_secs, self.max_future_secs, self.band_bps, self.conf_cap_bps].iter().enumerate() {
            b[off + 8 * i..off + 8 * i + 8].copy_from_slice(&v.to_le_bytes());
        }
    }
    pub fn read(b: &[u8], off: usize) -> Self {
        Params {
            k: u64_at(b, off),
            max_age_slots: u64_at(b, off + 8),
            max_age_secs: u64_at(b, off + 16),
            max_future_secs: u64_at(b, off + 24),
            band_bps: u64_at(b, off + 32),
            conf_cap_bps: u64_at(b, off + 40),
        }
    }
    /// SPEC §3 / §6 canon (Lean `paramsCanon`).
    pub fn canon(&self) -> bool {
        self.k >= 2 && self.k <= 8 && (50..=100).contains(&self.max_age_slots) && (20..=60).contains(&self.max_age_secs)
            && self.max_future_secs <= 30 && (10..=100).contains(&self.band_bps) && (10..=100).contains(&self.conf_cap_bps)
    }
}

pub fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}
pub fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().unwrap())
}
fn pk_at(b: &[u8], o: usize) -> Address {
    Address::new_from_array(b[o..o + 32].try_into().unwrap())
}
fn wr(k: Address, s: bool) -> AccountMeta {
    AccountMeta::new(k, s)
}
fn ro(k: Address, s: bool) -> AccountMeta {
    AccountMeta::new_readonly(k, s)
}

pub fn derive_root(prog: &Address) -> (Address, u8) {
    Address::find_program_address(&[ROOT_SEED], prog)
}
pub fn program_data_of(prog: &Address) -> Address {
    Address::find_program_address(&[prog.as_ref()], &BPF_UPGRADEABLE).0
}
/// ComputeBudget `SetComputeUnitLimit(units)`.
pub fn ix_cu_limit(units: u32) -> Instruction {
    let mut d = vec![2u8];
    d.extend_from_slice(&units.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: d }
}

// ------------------------------------------------------------------------------------------------ builders (mirror TS)
/// Op 0 InitRoot. Accounts: root (W), authority (S, W), system, program, programData.
#[allow(clippy::too_many_arguments)]
pub fn ix_init_root_at(prog: Address, root: Address, authority: Address, auth_signs: bool, program_acc: Address, program_data: Address,
    admin: Address, guardian: Address, pauser0: Address, pauser1: Address, delay: u64) -> Instruction {
    let mut d = vec![0u8; 152];
    d[8..40].copy_from_slice(admin.as_ref());
    d[40..72].copy_from_slice(guardian.as_ref());
    d[72..104].copy_from_slice(pauser0.as_ref());
    d[104..136].copy_from_slice(pauser1.as_ref());
    d[136..144].copy_from_slice(&delay.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![wr(root, false), wr(authority, auth_signs), ro(SYSTEM_PROGRAM_ID, false), ro(program_acc, false), ro(program_data, false)],
        data: d,
    }
}
pub fn ix_init_root(prog: Address, authority: Address, admin: Address, guardian: Address, pauser0: Address, pauser1: Address, delay: u64) -> Instruction {
    ix_init_root_at(prog, derive_root(&prog).0, authority, true, prog, program_data_of(&prog), admin, guardian, pauser0, pauser1, delay)
}
/// Op 1 InitSet. Accounts: set (W), root (W), admin (S).
pub fn ix_init_set(prog: Address, set: Address, admin: Address, p: &Params, keys: &[Address]) -> Instruction {
    let mut d = vec![0u8; 56 + 32 * keys.len()];
    d[0] = 1;
    d[1] = keys.len() as u8;
    p.write(&mut d, 8);
    for (i, k) in keys.iter().enumerate() {
        d[56 + 32 * i..88 + 32 * i].copy_from_slice(k.as_ref());
    }
    Instruction { program_id: prog, accounts: vec![wr(set, false), wr(derive_root(&prog).0, false), ro(admin, true)], data: d }
}
/// Op 2 InitFeed. Accounts: feed (W), set, root (W), admin (S).
pub fn ix_init_feed(prog: Address, feed: Address, set: Address, admin: Address, unit_exp: i8, policy: &[u8; 32]) -> Instruction {
    let mut d = vec![0u8; 40];
    d[0] = 2;
    d[1] = unit_exp as u8;
    d[8..40].copy_from_slice(policy);
    Instruction { program_id: prog, accounts: vec![wr(feed, false), ro(set, false), wr(derive_root(&prog).0, false), ro(admin, true)], data: d }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    pub feed: Address,
    pub price: u64,
    pub conf: u64,
    pub pub_time: u64,
    pub tag: u32,
}
/// Op 3 Post data: `[3, keyIdx, B, pad×5, digest32, B × {price, conf, pubTime, tag u32, pad u32}]`.
pub fn post_data(key_idx: u8, b: u8, entries: &[Entry]) -> Vec<u8> {
    let mut d = vec![0u8; 40 + 32 * entries.len()];
    d[0] = 3;
    d[1] = key_idx;
    d[2] = b;
    for (i, e) in entries.iter().enumerate() {
        let o = 40 + 32 * i;
        d[o..o + 8].copy_from_slice(&e.price.to_le_bytes());
        d[o + 8..o + 16].copy_from_slice(&e.conf.to_le_bytes());
        d[o + 16..o + 24].copy_from_slice(&e.pub_time.to_le_bytes());
        d[o + 24..o + 28].copy_from_slice(&e.tag.to_le_bytes());
    }
    d
}
/// Op 3 Post. Accounts: pusher (S), set, feed_1..feed_B (W).
pub fn ix_post(prog: Address, pusher: Address, set: Address, key_idx: u8, entries: &[Entry]) -> Instruction {
    let mut accounts = vec![ro(pusher, true), ro(set, false)];
    accounts.extend(entries.iter().map(|e| wr(e.feed, false)));
    Instruction { program_id: prog, accounts, data: post_data(key_idx, entries.len() as u8, entries) }
}
/// Op 4 Propose AddKey (data 56 B, as TS). Accounts: set (W), root, admin (S).
pub fn ix_propose_add_key(prog: Address, set: Address, admin: Address, idx: u8, new_key: Address) -> Instruction {
    let mut d = vec![0u8; 56];
    d[0] = 4;
    d[1] = kind::ADD_KEY;
    d[2] = idx;
    d[8..40].copy_from_slice(new_key.as_ref());
    Instruction { program_id: prog, accounts: vec![wr(set, false), ro(derive_root(&prog).0, false), ro(admin, true)], data: d }
}
pub fn ix_propose_set_params(prog: Address, set: Address, admin: Address, p: &Params) -> Instruction {
    let mut d = vec![0u8; 56];
    d[0] = 4;
    d[1] = kind::SET_PARAMS;
    p.write(&mut d, 8);
    Instruction { program_id: prog, accounts: vec![wr(set, false), ro(derive_root(&prog).0, false), ro(admin, true)], data: d }
}
/// Op 4 Propose (feed). Accounts: feed (W), set, root, admin (S).
pub fn ix_propose_set_policy(prog: Address, feed: Address, set: Address, admin: Address, policy: &[u8; 32]) -> Instruction {
    let mut d = vec![0u8; 40];
    d[0] = 4;
    d[1] = kind::SET_POLICY;
    d[8..40].copy_from_slice(policy);
    Instruction { program_id: prog, accounts: vec![wr(feed, false), ro(set, false), ro(derive_root(&prog).0, false), ro(admin, true)], data: d }
}
pub fn ix_propose_close_feed(prog: Address, feed: Address, set: Address, admin: Address) -> Instruction {
    let mut d = vec![0u8; 8];
    d[0] = 4;
    d[1] = kind::CLOSE_FEED;
    Instruction { program_id: prog, accounts: vec![wr(feed, false), ro(set, false), ro(derive_root(&prog).0, false), ro(admin, true)], data: d }
}
/// Op 5 Apply (anyone). Set: set (W), root.
pub fn ix_apply_set(prog: Address, set: Address) -> Instruction {
    Instruction { program_id: prog, accounts: vec![wr(set, false), ro(derive_root(&prog).0, false)], data: vec![5, 0] }
}
/// Op 5 Apply (feed): feed (W), set, root, recipient (W).
pub fn ix_apply_feed(prog: Address, feed: Address, set: Address, recipient: Address) -> Instruction {
    Instruction { program_id: prog, accounts: vec![wr(feed, false), ro(set, false), ro(derive_root(&prog).0, false), wr(recipient, false)], data: vec![5, 1] }
}
/// Op 6 Cancel (admin or guardian).
pub fn ix_cancel_set(prog: Address, set: Address, signer: Address) -> Instruction {
    Instruction { program_id: prog, accounts: vec![wr(set, false), ro(derive_root(&prog).0, false), ro(signer, true)], data: vec![6, 0] }
}
pub fn ix_cancel_feed(prog: Address, feed: Address, set: Address, signer: Address) -> Instruction {
    Instruction { program_id: prog, accounts: vec![wr(feed, false), ro(set, false), ro(derive_root(&prog).0, false), ro(signer, true)], data: vec![6, 1] }
}
/// Op 7 RemoveKey (admin or guardian).
pub fn ix_remove_key(prog: Address, set: Address, signer: Address, idx: u8) -> Instruction {
    Instruction { program_id: prog, accounts: vec![wr(set, false), ro(derive_root(&prog).0, false), ro(signer, true)], data: vec![7, idx] }
}
/// Op 8 Tighten (admin).
pub fn ix_tighten(prog: Address, set: Address, admin: Address, p: &Params) -> Instruction {
    let mut d = vec![0u8; 56];
    d[0] = 8;
    p.write(&mut d, 8);
    Instruction { program_id: prog, accounts: vec![wr(set, false), ro(derive_root(&prog).0, false), ro(admin, true)], data: d }
}
/// Op 9 RevertTighten (guardian).
pub fn ix_revert_tighten(prog: Address, set: Address, guardian: Address) -> Instruction {
    Instruction { program_id: prog, accounts: vec![wr(set, false), ro(derive_root(&prog).0, false), ro(guardian, true)], data: vec![9] }
}
/// Op 10 SetPause. Accounts: root (W), signer (S), feeds (W).
pub fn ix_set_pause(prog: Address, signer: Address, feeds: &[Address], on: u8) -> Instruction {
    let mut accounts = vec![wr(derive_root(&prog).0, false), ro(signer, true)];
    accounts.extend(feeds.iter().map(|f| wr(*f, false)));
    Instruction { program_id: prog, accounts, data: vec![10, on] }
}
/// Op 11 SetPausers (guardian).
pub fn ix_set_pausers(prog: Address, guardian: Address, p0: Address, p1: Address) -> Instruction {
    let mut d = vec![0u8; 72];
    d[0] = 11;
    d[8..40].copy_from_slice(p0.as_ref());
    d[40..72].copy_from_slice(p1.as_ref());
    Instruction { program_id: prog, accounts: vec![wr(derive_root(&prog).0, false), ro(guardian, true)], data: d }
}

// ------------------------------------------------------------------------------------------------ parsers (mirror TS)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RootState {
    pub magic: u32,
    pub version: u8,
    pub bump: u8,
    pub admin: Address,
    pub guardian: Address,
    pub pauser0: Address,
    pub pauser1: Address,
    pub armed0: u8,
    pub armed1: u8,
    pub add_delay_slots: u64,
    pub set_count: u64,
    pub feed_count: u64,
}
pub fn parse_root(b: &[u8]) -> RootState {
    assert_eq!(b.len(), ROOT_SIZE, "root size");
    RootState {
        magic: u32_at(b, 0),
        version: b[4],
        bump: b[5],
        admin: pk_at(b, 8),
        guardian: pk_at(b, 40),
        pauser0: pk_at(b, 72),
        pauser1: pk_at(b, 104),
        armed0: b[136],
        armed1: b[137],
        add_delay_slots: u64_at(b, 144),
        set_count: u64_at(b, 152),
        feed_count: u64_at(b, 160),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct KeyEnt {
    pub key: Address,
    pub active_from: u64,
    pub gen: u32,
    pub live: u8,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetState {
    pub magic: u32,
    pub version: u8,
    pub n_live: u8,
    pub params: Params,
    pub prev: Params,
    pub p_kind: u8,
    pub p_idx: u8,
    pub p_propose: u64,
    pub p_effective: u64,
    pub p_payload: Vec<u8>,
    pub keys: Vec<KeyEnt>,
}
pub fn parse_set(b: &[u8]) -> SetState {
    assert_eq!(b.len(), SET_SIZE, "set size");
    let keys = (0..KEYS_MAX)
        .map(|i| {
            let o = 200 + 48 * i;
            KeyEnt { key: pk_at(b, o), active_from: u64_at(b, o + 32), gen: u32_at(b, o + 40), live: b[o + 44] }
        })
        .collect();
    SetState {
        magic: u32_at(b, 0),
        version: b[4],
        n_live: b[5],
        params: Params::read(b, 8),
        prev: Params::read(b, 56),
        p_kind: b[104],
        p_idx: b[105],
        p_propose: u64_at(b, 112),
        p_effective: u64_at(b, 120),
        p_payload: b[128..176].to_vec(),
        keys,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct PostRec {
    pub price: u64,
    pub conf: u64,
    pub pub_time: u64,
    pub post_slot: u64,
    pub gen: u32,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FeedState {
    pub magic: u32,
    pub price: u64,
    pub conf: u64,
    pub publish_slot: u64,
    pub magic2: u32,
    pub version: u8,
    pub paused: u8,
    pub unit_exp: i8,
    pub set: Address,
    pub policy: [u8; 32],
    pub last_agg_slot: u64,
    pub agg_count: u64,
    pub posts: Vec<PostRec>,
    pub p_kind: u8,
    pub p_propose: u64,
    pub p_effective: u64,
    pub p_policy: [u8; 32],
}
impl FeedState {
    /// The 32-byte Toly Custom FEED record words (magic, price, conf, publishSlot).
    pub fn record(&self) -> (u32, u64, u64, u64) {
        (self.magic, self.price, self.conf, self.publish_slot)
    }
}
pub fn parse_feed(b: &[u8]) -> FeedState {
    assert_eq!(b.len(), FEED_SIZE, "feed size");
    let posts = (0..KEYS_MAX)
        .map(|i| {
            let o = 120 + 40 * i;
            PostRec { price: u64_at(b, o), conf: u64_at(b, o + 8), pub_time: u64_at(b, o + 16), post_slot: u64_at(b, o + 24), gen: u32_at(b, o + 32) }
        })
        .collect();
    FeedState {
        magic: u32_at(b, 0),
        price: u64_at(b, 8),
        conf: u64_at(b, 16),
        publish_slot: u64_at(b, 24),
        magic2: u32_at(b, 32),
        version: b[36],
        paused: b[37],
        unit_exp: b[38] as i8,
        set: pk_at(b, 40),
        policy: b[72..104].try_into().unwrap(),
        last_agg_slot: u64_at(b, 104),
        agg_count: u64_at(b, 112),
        posts,
        p_kind: b[440],
        p_propose: u64_at(b, 448),
        p_effective: u64_at(b, 456),
        p_policy: b[464..496].try_into().unwrap(),
    }
}
pub fn tag_of(policy: &[u8; 32]) -> u32 {
    u32::from_le_bytes(policy[0..4].try_into().unwrap())
}

// ------------------------------------------------------------------------------------------------ logs
/// Every `log64` line of a landed tx as its 5 words (`Program log: 0xa4, 0x0, ...`).
pub fn log64s(logs: &[String]) -> Vec<[u64; 5]> {
    let mut out = vec![];
    for l in logs {
        let Some(rest) = l.strip_prefix("Program log: ") else { continue };
        let parts: Vec<&str> = rest.split(", ").collect();
        if parts.len() != 5 {
            continue;
        }
        let mut w = [0u64; 5];
        let mut ok = true;
        for (i, p) in parts.iter().enumerate() {
            match p.strip_prefix("0x").and_then(|h| u64::from_str_radix(h, 16).ok()) {
                Some(v) => w[i] = v,
                None => ok = false,
            }
        }
        if ok {
            out.push(w);
        }
    }
    out
}
/// The EVT_SKIP events of a tx as (keyIdx, code, price, pubTime), in order.
pub fn skips(s: &Sent) -> Vec<(u64, u64, u64, u64)> {
    log64s(&s.logs).into_iter().filter(|w| w[0] == evt::SKIP).map(|w| (w[1], w[2], w[3], w[4])).collect()
}
/// The EVT_AGG events as (price, conf, publishSlot, aggCount).
pub fn aggs(s: &Sent) -> Vec<(u64, u64, u64, u64)> {
    log64s(&s.logs).into_iter().filter(|w| w[0] == evt::AGG).map(|w| (w[1], w[2], w[3], w[4])).collect()
}
/// The EVT_POST event as (keyIdx, B, written, slot).
pub fn post_evt(s: &Sent) -> Option<(u64, u64, u64, u64)> {
    log64s(&s.logs).into_iter().find(|w| w[0] == evt::POST).map(|w| (w[1], w[2], w[3], w[4]))
}

// ------------------------------------------------------------------------------------------------ the model mirror
/// Model `counts` (Nat semantics; u128 so nothing wraps).
pub fn counts(p: &Params, now_slot: u64, now_ts: u64, k: &KeyEnt, s: &PostRec) -> bool {
    k.live == 1
        && k.active_from <= now_slot
        && s.gen == k.gen
        && s.post_slot <= now_slot
        && now_slot - s.post_slot <= p.max_age_slots
        && (now_ts as u128) <= s.pub_time as u128 + p.max_age_secs as u128
        && s.price > 0
        && s.price <= MAX_PRICE
        && (s.conf as u128) * (BPS as u128) <= (p.conf_cap_bps as u128) * (s.price as u128)
}
/// Model `lowerMedian`: least element with at least `midIdx n + 1` elements at or below it (xs non-empty).
pub fn lower_median(xs: &[u64]) -> u64 {
    let need = (xs.len() - 1) / 2 + 1;
    xs.iter().copied().filter(|v| xs.iter().filter(|x| *x <= v).count() >= need).min().expect("non-empty")
}
/// Model `within`: `|x - m| · 1e4 <= band · m`.
pub fn within(band: u64, m: u64, x: u64) -> bool {
    (x.abs_diff(m) as u128) * (BPS as u128) <= (band as u128) * (m as u128)
}
/// Model `aggregate`: `None` = no write; else (price, conf, publishSlot).
pub fn aggregate(p: &Params, now_slot: u64, now_ts: u64, keys: &[KeyEnt], posts: &[PostRec], prev_slot: u64) -> Option<(u64, u64, u64)> {
    let f: Vec<&PostRec> = posts.iter().zip(keys.iter()).filter(|(s, k)| counts(p, now_slot, now_ts, k, s)).map(|(s, _)| s).collect();
    if (f.len() as u64) < p.k || p.k == 0 {
        return None;
    }
    let m = lower_median(&f.iter().map(|s| s.price).collect::<Vec<_>>());
    let a: Vec<&&PostRec> = f.iter().filter(|s| within(p.band_bps, m, s.price)).collect();
    if (a.len() as u64) < p.k {
        return None;
    }
    let c = lower_median(&a.iter().map(|s| s.conf).collect::<Vec<_>>());
    let min_s = a.iter().map(|s| s.post_slot).min().unwrap();
    Some((m, c, prev_slot.max(min_s)))
}

/// SPEC §4 per-entry checks (BUILD-NOTES 4: replay / same slot only against a same-generation stored post). Returns every
/// failing check (empty = the entry is stored). The program logs the first in the order price, conf, future, old, replay,
/// sameSlot, policy.
#[allow(clippy::too_many_arguments)]
pub fn entry_faults(p: &Params, now_slot: u64, now_ts: u64, key_gen: u32, stored: &PostRec, price: u64, conf: u64, pub_time: u64, tag: u32, ptag: u32) -> Vec<u64> {
    let mut v = vec![];
    if !(price > 0 && price <= MAX_PRICE) {
        v.push(skip::PRICE);
    }
    if (conf as u128) * (BPS as u128) > (p.conf_cap_bps as u128) * (price as u128) {
        v.push(skip::CONF);
    }
    if pub_time as u128 > now_ts as u128 + p.max_future_secs as u128 {
        v.push(skip::FUTURE);
    }
    if now_ts as u128 > pub_time as u128 + p.max_age_secs as u128 {
        v.push(skip::OLD);
    }
    let same_gen = stored.gen == key_gen;
    if same_gen && pub_time < stored.pub_time {
        v.push(skip::REPLAY);
    }
    if same_gen && now_slot <= stored.post_slot {
        v.push(skip::SAME_SLOT);
    }
    if tag != ptag {
        v.push(skip::POLICY);
    }
    v
}

// ------------------------------------------------------------------------------------------------ clock
/// Set slot and unix time independently (the World's `set_slot` ties them at 400 ms/slot).
pub fn set_clock(w: &mut World, slot: u64, ts: i64) {
    let mut c: Clock = w.svm.get_sysvar();
    c.slot = slot;
    c.unix_timestamp = ts;
    w.svm.set_sysvar(&c);
    w.svm.expire_blockhash();
}
pub fn now(w: &World) -> (u64, u64) {
    let c: Clock = w.svm.get_sysvar();
    (c.slot, c.unix_timestamp as u64)
}

/// Fail the test (not BLOCKED) when the draft ELF is absent: a PushFeed scenario must never pass vacuously.
pub fn require_elf() {
    assert!(
        crate::elfs::available(ELF),
        "pushfeed ELF (sha256 {}) not found: build it (companions/build-pushfeed.sh) or set SCENARIO_ELF_DIRS",
        crate::elfs::entry(ELF).sha256
    );
}

/// Make `authority` the upgrade authority in the programdata account (LiteSVM's `add_program` leaves it None).
pub fn set_upgrade_authority(w: &mut World, prog: &Address, authority: &Address) {
    let pd = program_data_of(prog);
    let mut acc: Account = w.svm.get_account(&pd).expect("programdata account").into();
    acc.data[12] = 1;
    acc.data[13..45].copy_from_slice(authority.as_ref());
    w.svm.set_account(pd, acc).unwrap();
}

// ------------------------------------------------------------------------------------------------ the stack
/// A deployed PushFeed program with its root and the role keys.
pub struct PfStack {
    pub prog: Address,
    pub root: Address,
    pub upgrade_auth: Keypair,
    pub admin: Keypair,
    pub guardian: Keypair,
    pub pauser0: Keypair,
    pub pauser1: Keypair,
    pub delay: u64,
}

/// One set with its pusher keypairs (index = key index).
pub struct PfSet {
    pub set: Address,
    pub pushers: Vec<Keypair>,
}

impl PfStack {
    /// Load the ELF at a fresh id (upgradeable loader: program + programdata accounts), make `upgrade_auth` its upgrade
    /// authority, InitRoot with fresh admin / guardian / pausers and `delay`.
    pub fn deploy(w: &mut World, delay: u64) -> Self {
        let s = Self::load_only(w, delay);
        let ix = ix_init_root(s.prog, s.upgrade_auth.pubkey(), s.admin.pubkey(), s.guardian.pubkey(), s.pauser0.pubkey(), s.pauser1.pubkey(), delay);
        let ua = s.upgrade_auth.insecure_clone();
        w.send_as(&[ix], &[&ua]).unwrap_or_else(|e| panic!("InitRoot: {e} {:?}", e.logs));
        s
    }
    /// Load and set the upgrade authority, no InitRoot.
    pub fn load_only(w: &mut World, delay: u64) -> Self {
        let prog = w.load(ELF);
        let upgrade_auth = Keypair::new();
        w.fund_sol(&upgrade_auth.pubkey(), 10_000_000_000);
        set_upgrade_authority(w, &prog, &upgrade_auth.pubkey());
        let admin = Keypair::new();
        w.fund_sol(&admin.pubkey(), 1_000_000_000);
        let (guardian, pauser0, pauser1) = (Keypair::new(), Keypair::new(), Keypair::new());
        PfStack { prog, root: derive_root(&prog).0, upgrade_auth, admin, guardian, pauser0, pauser1, delay }
    }

    pub fn root_state(&self, w: &World) -> RootState {
        parse_root(&w.svm.get_account(&self.root).expect("root").data)
    }
    pub fn set_state(&self, w: &World, set: &Address) -> SetState {
        parse_set(&w.svm.get_account(set).expect("set").data)
    }
    pub fn feed_state(&self, w: &World, feed: &Address) -> FeedState {
        parse_feed(&w.svm.get_account(feed).expect("feed").data)
    }
    pub fn feed_bytes(&self, w: &World, feed: &Address) -> Vec<u8> {
        w.svm.get_account(feed).expect("feed").data
    }

    /// A program-owned zero set account + InitSet with `n` fresh pusher keys.
    pub fn new_set(&self, w: &mut World, p: &Params, n: usize) -> PfSet {
        let pushers: Vec<Keypair> = (0..n).map(|_| Keypair::new()).collect();
        let keys: Vec<Address> = pushers.iter().map(|k| k.pubkey()).collect();
        let set = self.alloc_set(w);
        let r = self.init_set(w, &set, p, &keys);
        if let Err(e) = r {
            panic!("InitSet: {e} {:?}", e.logs);
        }
        PfSet { set, pushers }
    }
    pub fn alloc_set(&self, w: &mut World) -> Address {
        w.alloc(&self.prog, SET_SIZE)
    }
    pub fn init_set(&self, w: &mut World, set: &Address, p: &Params, keys: &[Address]) -> Result<Sent, Fail> {
        let ix = ix_init_set(self.prog, *set, self.admin.pubkey(), p, keys);
        let a = self.admin.insecure_clone();
        w.send_as(&[ix], &[&a])
    }
    /// A program-owned zero feed account + InitFeed bound to `set`.
    pub fn new_feed(&self, w: &mut World, set: &Address, policy: &[u8; 32]) -> Address {
        let feed = w.alloc(&self.prog, FEED_SIZE);
        let r = self.init_feed(w, &feed, set, policy);
        if let Err(e) = r {
            panic!("InitFeed: {e} {:?}", e.logs);
        }
        feed
    }
    pub fn init_feed(&self, w: &mut World, feed: &Address, set: &Address, policy: &[u8; 32]) -> Result<Sent, Fail> {
        let ix = ix_init_feed(self.prog, *feed, *set, self.admin.pubkey(), -6, policy);
        let a = self.admin.insecure_clone();
        w.send_as(&[ix], &[&a])
    }

    /// Post a batch as key `ki` of `s`, signed by that key (CU limit raised to 1.4 M so batch size, not the default 200 k
    /// limit, is what a row measures).
    pub fn post(&self, w: &mut World, s: &PfSet, ki: usize, entries: &[Entry]) -> Result<Sent, Fail> {
        let kp = s.pushers[ki].insecure_clone();
        self.post_as(w, &s.set, &kp, ki as u8, entries)
    }
    pub fn post_as(&self, w: &mut World, set: &Address, signer: &Keypair, ki: u8, entries: &[Entry]) -> Result<Sent, Fail> {
        let ix = ix_post(self.prog, signer.pubkey(), *set, ki, entries);
        w.send_as(&[ix_cu_limit(1_400_000), ix], &[signer])
    }
    /// One honest-shaped entry for `feed` at the current clock (pubTime = now, tag of `policy`).
    pub fn entry(&self, w: &World, feed: Address, price: u64, conf: u64, policy: &[u8; 32]) -> Entry {
        Entry { feed, price, conf, pub_time: now(w).1, tag: tag_of(policy) }
    }

    pub fn send_admin(&self, w: &mut World, ix: Instruction) -> Result<Sent, Fail> {
        let a = self.admin.insecure_clone();
        w.send_as(&[ix], &[&a])
    }
    pub fn send_guardian(&self, w: &mut World, ix: Instruction) -> Result<Sent, Fail> {
        let g = self.guardian.insecure_clone();
        w.send_as(&[ix], &[&g])
    }
    pub fn send_signed(&self, w: &mut World, ix: Instruction, kp: &Keypair) -> Result<Sent, Fail> {
        let k = kp.insecure_clone();
        w.send_as(&[ix], &[&k])
    }
    pub fn send_anyone(&self, w: &mut World, ix: Instruction) -> Result<Sent, Fail> {
        w.send_as(&[ix], &[])
    }

    /// What the model says the record must be after the next aggregation of `feed` at the current clock (None = no write).
    pub fn mirror(&self, w: &World, set: &Address, feed: &Address) -> Option<(u64, u64, u64)> {
        let (ss, fs) = (self.set_state(w, set), self.feed_state(w, feed));
        let (sl, ts) = now(w);
        aggregate(&ss.params, sl, ts, &ss.keys, &fs.posts, fs.publish_slot)
    }
}

// ------------------------------------------------------------------------------------------------ Toly's OracleAdapter
pub fn derive_oracle_auth(oa: &Address, adapter_cfg: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"orac", adapter_cfg.as_ref()], oa)
}
/// OracleAdapter Op 0 InitAdapter (Custom feed type 0; owner pinned to the feed account's owner at init).
pub fn ix_adapter_init(oa: Address, cfg: Address, payer: Address, perc: Address, market: Address, feed: Address, feed_type: u8, max_feed_age: u64, max_conf_bps: u64) -> Instruction {
    let (_, bump) = derive_oracle_auth(&oa, &cfg);
    let mut d = vec![0u8; 28];
    d[1] = bump;
    d[2] = feed_type;
    d[4..12].copy_from_slice(&max_feed_age.to_le_bytes());
    d[12..20].copy_from_slice(&max_conf_bps.to_le_bytes());
    Instruction { program_id: oa, data: d, accounts: vec![wr(cfg, true), ro(payer, false), ro(perc, false), ro(market, false), ro(feed, false)] }
}
/// OracleAdapter Op 1 Crank (permissionless).
pub fn ix_adapter_crank(oa: Address, cfg: Address, market: Address, feed: Address, perc: Address) -> Instruction {
    let (auth, _) = derive_oracle_auth(&oa, &cfg);
    Instruction { program_id: oa, data: vec![1], accounts: vec![wr(cfg, false), wr(market, false), ro(feed, false), ro(auth, false), ro(perc, false)] }
}

/// A Core market priced by Toly's OracleAdapter reading a PushFeed feed (Custom type 0).
pub struct AdapterMarket {
    pub oa: Address,
    pub cfg: Address,
    pub market: crate::world::MarketId,
    pub feed: Address,
}
impl AdapterMarket {
    /// Load `core_oracle_adapter`, allocate a 312 B adapter cfg (signer keypair), create a Core market whose oracle authority is
    /// the adapter PDA `["orac", cfg]`, InitAdapter(type 0, `feed`, `max_age` slots, `max_conf_bps`).
    pub fn deploy(w: &mut World, feed: Address, mp: crate::core::MarketParams, max_age: u64, max_conf_bps: u64) -> Self {
        let oa = w.load("core_oracle_adapter");
        let cfg_kp = Keypair::new();
        w.alloc_at(cfg_kp.pubkey(), &oa, 312);
        let (auth, _) = derive_oracle_auth(&oa, &cfg_kp.pubkey());
        let market = w.market_external(mp, auth);
        let (payer, core, mkt) = (w.payer.pubkey(), w.core, w.mkt(market));
        let ix = ix_adapter_init(oa, cfg_kp.pubkey(), payer, core, mkt, feed, 0, max_age, max_conf_bps);
        w.send_as(&[ix], &[&cfg_kp]).unwrap_or_else(|e| panic!("InitAdapter: {e} {:?}", e.logs));
        AdapterMarket { oa, cfg: cfg_kp.pubkey(), market, feed }
    }
    pub fn crank(&self, w: &mut World) -> Result<Sent, Fail> {
        let ix = ix_adapter_crank(self.oa, self.cfg, w.mkt(self.market), self.feed, w.core);
        w.send_as(&[ix], &[])
    }
    pub fn mark(&self, w: &World) -> u64 {
        w.mkt_u64(self.market, crate::core::MKT_MARK_PRICE)
    }
    pub fn last_oracle_slot(&self, w: &World) -> u64 {
        w.mkt_u64(self.market, crate::core::MKT_LAST_ORACLE_SLOT)
    }
}

// ------------------------------------------------------------------------------------------------ small deterministic RNG
/// splitmix64 (no extra crate; the S3 seed is recorded in the report).
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    /// Uniform in `lo..=hi`.
    pub fn range(&mut self, lo: u64, hi: u64) -> u64 {
        lo + self.next() % (hi - lo + 1)
    }
    pub fn chance(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
}

/// A 32-byte policy hash from a label (not sha256 of a JCS policy; the program only stores and compares it).
pub fn policy(label: u8) -> [u8; 32] {
    let mut p = [0u8; 32];
    for (i, b) in p.iter_mut().enumerate() {
        *b = label.wrapping_mul(31).wrapping_add(i as u8 * 7 + 1);
    }
    p
}

// ------------------------------------------------------------------------------------------------ test helpers
pub const NEEDS: &[&str] = &["core_percolator", ELF];
pub const NEEDS_ADAPTER: &[&str] = &["core_percolator", "core_oracle_adapter", ELF];

/// Expect a revert whose error text contains `needle` (LeanSVM builtin errors: `MissingRequiredSignature`, ...).
pub fn expect_builtin<T>(sc: &mut crate::scenario::Scenario, name: &str, r: Result<T, Fail>, needle: &str) {
    match r {
        Ok(_) => sc.expect(name, false, "transaction succeeded, expected a revert".to_string()),
        Err(f) => sc.expect(name, f.text.contains(needle), format!("reverted with {:?} ({}), want {needle}", f.code, f.text)),
    }
}
/// Expect a landed tx and return its result (None and a FAIL row when it reverted).
pub fn landed(sc: &mut crate::scenario::Scenario, name: &str, r: Result<Sent, Fail>) -> Option<Sent> {
    match r {
        Ok(s) => {
            sc.expect(name, true, format!("landed, {} CU", s.cu));
            Some(s)
        }
        Err(f) => {
            sc.expect(name, false, format!("reverted with {:?} ({}) logs {:?}", f.code, f.text, f.logs));
            None
        }
    }
}
