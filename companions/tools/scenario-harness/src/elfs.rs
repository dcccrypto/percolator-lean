//! The certified ELF table and a content-addressed loader.
//!
//! `certified.tsv` lists every program the harness may load with its full sha256. [`load`] looks for a `*.so` whose
//! bytes hash to that value in the directories named by `SCENARIO_ELF_DIRS` (colon separated, searched to depth 4), then
//! in the default build directories of this repo. A file with the right name but other bytes is never used. A missing
//! ELF is an error: the harness does not fall back to another build.
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const TABLE: &str = include_str!("../certified.tsv");

#[derive(Clone, Debug)]
pub struct Entry {
    pub name: String,
    pub sha256: String,
    pub bytes: usize,
    /// `draft` ELFs are not released (RC option B): never required, scenarios that need one report BLOCKED when it is absent.
    pub draft: bool,
    pub source: String,
}

pub fn table() -> Vec<Entry> {
    TABLE
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| {
            let f: Vec<&str> = l.split('\t').collect();
            assert!(f.len() == 5, "certified.tsv: bad row {l:?}");
            assert!(f[3] == "certified" || f[3] == "draft", "certified.tsv: bad tier in {l:?}");
            Entry { name: f[0].into(), sha256: f[1].into(), bytes: f[2].parse().expect("bytes"), draft: f[3] == "draft", source: f[4].into() }
        })
        .collect()
}

pub fn entry(name: &str) -> Entry {
    table().into_iter().find(|e| e.name == name).unwrap_or_else(|| panic!("no certified ELF named {name}"))
}

pub fn sha256_hex(b: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(b);
    h.finalize().iter().map(|x| format!("{x:02x}")).collect()
}

fn search_dirs() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::env::var("SCENARIO_ELF_DIRS")
        .unwrap_or_default()
        .split(':')
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .collect();
    let m = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    v.push(m.join("elfs"));
    v.push(m.join("../../build"));
    v.push(m.join("../../earn-tranche/build"));
    v.push(m.join("../../../build"));
    v
}

fn walk(dir: &Path, depth: usize, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            if depth > 0 {
                walk(&p, depth - 1, out);
            }
        } else if p.extension().map(|x| x == "so").unwrap_or(false) {
            out.push(p);
        }
    }
}

/// sha256 -> path, over every `*.so` in the search dirs (hashed once per process).
fn index() -> &'static HashMap<String, PathBuf> {
    static IDX: OnceLock<HashMap<String, PathBuf>> = OnceLock::new();
    IDX.get_or_init(|| {
        let mut files = vec![];
        for d in search_dirs() {
            walk(&d, 4, &mut files);
        }
        let mut m = HashMap::new();
        for f in files {
            if let Ok(b) = std::fs::read(&f) {
                m.entry(sha256_hex(&b)).or_insert(f);
            }
        }
        m
    })
}

/// Test-only: `SCENARIO_ELF_OVERRIDE=name=path[,name=path]` makes [`load`] use that file for `name` whatever its hash (mutant kill
/// runs, ci/run-pushfeed-mutants.py). Unset (or no entry for `name`) changes nothing.
pub fn override_path(name: &str) -> Option<PathBuf> {
    let v = std::env::var("SCENARIO_ELF_OVERRIDE").ok()?;
    v.split(',').filter_map(|kv| kv.split_once('=')).find(|(n, p)| n.trim() == name && !p.trim().is_empty()).map(|(_, p)| PathBuf::from(p.trim()))
}

/// What the trace records for a loaded ELF: `sha256 xxxxxxxx` for a certified one, `override name=path sha256 <full hash>` for an overridden one.
pub fn describe(name: &str) -> String {
    match override_path(name) {
        Some(p) => format!("override {name}={} sha256 {}", p.display(), sha256_hex(&std::fs::read(&p).unwrap_or_default())),
        None => format!("sha256 {}", &entry(name).sha256[..8]),
    }
}

/// True when the ELF `name` can be found. Scenarios call this to report BLOCKED instead of a false PASS.
pub fn available(name: &str) -> bool {
    if override_path(name).is_some() {
        return true;
    }
    index().contains_key(&entry(name).sha256)
}

/// The certified bytes of `name`, verified against the table. Panics (fail closed) when absent.
pub fn load(name: &str) -> Vec<u8> {
    if let Some(p) = override_path(name) {
        return std::fs::read(&p).unwrap_or_else(|e| panic!("SCENARIO_ELF_OVERRIDE {name}={}: {e}", p.display()));
    }
    let e = entry(name);
    let p = index().get(&e.sha256).unwrap_or_else(|| {
        panic!(
            "certified ELF {name} (sha256 {}) not found. Set SCENARIO_ELF_DIRS to a directory holding it (see README, stage-elfs.sh)",
            e.sha256
        )
    });
    let b = std::fs::read(p).expect("read ELF");
    assert_eq!(sha256_hex(&b), e.sha256, "{name}: hash changed after indexing");
    assert_eq!(b.len(), e.bytes, "{name}: size != table");
    b
}

pub fn path_of(name: &str) -> Option<PathBuf> {
    if let Some(p) = override_path(name) {
        return Some(p);
    }
    index().get(&entry(name).sha256).cloned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_is_well_formed() {
        let t = table();
        assert!(t.len() >= 15, "table lost rows");
        for e in &t {
            assert_eq!(e.sha256.len(), 64, "{}: sha256 length", e.name);
            assert!(e.sha256.chars().all(|c| c.is_ascii_hexdigit()), "{}: sha256 hex", e.name);
            assert!(e.bytes > 1_000, "{}: size", e.name);
        }
        let mut names: Vec<&str> = t.iter().map(|e| e.name.as_str()).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), t.len(), "duplicate names");
        let mut hashes: Vec<&str> = t.iter().map(|e| e.sha256.as_str()).collect();
        hashes.sort();
        hashes.dedup();
        assert_eq!(hashes.len(), t.len(), "two names share one hash");
    }

    #[test]
    fn core_hashes_are_the_track_certified_index() {
        // TypedCertifiedIndex.lean at release-src/track-7c96c4eb-412 (deploy/core-certified-track.txt): the 8-hex prefixes
        for (n, p) in [
            ("core_percolator", "84839615"),
            ("core_percolator_vault", "f0e07408"),
            ("core_insurance_module", "da656a1c"),
            ("core_reward_module", "cc861695"),
            ("core_oracle_adapter", "14576ba9"),
            ("core_oracle_amm_matcher", "76754973"),
        ] {
            assert!(entry(n).sha256.starts_with(p), "{n}");
        }
    }

    #[test]
    fn sha256_known_vector() {
        // the loader keys files by the sha256 of their bytes, never by name
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    }
}
