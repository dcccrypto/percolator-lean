//! Scenario runner: verdicts, result files, expected-outcome bookkeeping.
//!
//! A scenario returns PASS when every `expect` held and no invariant was violated. `Expect::Fail` marks a scenario that
//! documents a known defect: the test passes while the defect reproduces and goes red when it is fixed (flip the
//! expectation then). `Blocked` means a certified ELF was not found; it is an error when `SCENARIO_REQUIRE_ELFS=1` (draft ELFs excepted).
use crate::world::World;
use std::io::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    Pass,
    /// The scenario is expected to FAIL because it reproduces a defect (see the scenario's doc comment).
    Fail,
    /// Like `Fail`, but only the named expectations (exact names) may fail, each must fail, and no invariant may be violated.
    /// Any other failure (setup error, a different step reverting) turns the test red, and so does a fix of the defect.
    FailOn(&'static [&'static str]),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Pass,
    Fail(String),
    Blocked(String),
}

pub struct Scenario {
    pub id: &'static str,
    pub w: World,
    pub results: Vec<(String, bool, String)>,
}

impl Scenario {
    /// The world, for drivers that take `&mut World`.
    pub fn w_mut(&mut self) -> &mut World {
        &mut self.w
    }
    /// A second world beside the one of `run` (for with/without comparisons).
    pub fn fresh(id: &'static str) -> Scenario { Scenario { id, w: World::new(), results: vec![] } }
    pub fn expect(&mut self, name: &str, ok: bool, detail: impl Into<String>) {
        let d = detail.into();
        self.w.note(format!("{} {}: {}", if ok { "ok  " } else { "FAIL" }, name, d));
        self.results.push((name.to_string(), ok, d));
    }
    pub fn expect_eq<T: PartialEq + std::fmt::Debug>(&mut self, name: &str, got: T, want: T) {
        let ok = got == want;
        self.expect(name, ok, format!("got {:?}, want {:?}", got, want));
    }
    /// Expect a failed transaction with a given custom error code (None = any failure).
    pub fn expect_err<T>(&mut self, name: &str, r: Result<T, crate::world::Fail>, code: Option<u32>) {
        match r {
            Ok(_) => self.expect(name, false, "transaction succeeded, expected a revert".to_string()),
            Err(f) => {
                let ok = code.is_none() || f.code == code;
                self.expect(name, ok, format!("reverted with {:?} ({})", f.code, f.text));
            }
        }
    }
    pub fn expect_ok<T>(&mut self, name: &str, r: Result<T, crate::world::Fail>) -> Option<T> {
        match r {
            Ok(v) => {
                self.expect(name, true, "landed".to_string());
                Some(v)
            }
            Err(f) => {
                self.expect(name, false, format!("reverted with {:?} ({})", f.code, f.text));
                None
            }
        }
    }
    pub fn note(&mut self, s: impl Into<String>) {
        self.w.note(s);
    }
    pub fn verdict(&mut self) -> Verdict {
        self.w.check();
        let mut bad: Vec<String> = self.results.iter().filter(|r| !r.1).map(|r| format!("{}: {}", r.0, r.2)).collect();
        bad.extend(self.w.violations.iter().map(|v| format!("invariant {v}")));
        if bad.is_empty() {
            Verdict::Pass
        } else {
            Verdict::Fail(bad.join("; "))
        }
    }
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', " ")
}

fn write_result(id: &str, expect: Expect, v: &Verdict, steps: usize, trace: &[String], file: &str) {
    let dir = std::path::PathBuf::from(std::env::var("SCENARIO_RESULTS_DIR").unwrap_or_else(|_| format!("{}/target/scenario-results", env!("CARGO_MANIFEST_DIR"))));
    let _ = std::fs::create_dir_all(&dir);
    let (verdict, detail) = match v {
        Verdict::Pass => ("PASS", String::new()),
        Verdict::Fail(d) => ("FAIL", d.clone()),
        Verdict::Blocked(d) => ("BLOCKED", d.clone()),
    };
    let mut f = std::fs::File::create(dir.join(format!("{id}.json"))).unwrap();
    let _ = writeln!(
        f,
        "{{\"id\":\"{}\",\"file\":\"{}\",\"verdict\":\"{}\",\"expected\":\"{}\",\"steps\":{},\"detail\":\"{}\"}}",
        id,
        file,
        verdict,
        if expect == Expect::Pass { "PASS" } else { "FAIL" },
        steps,
        json_escape(&detail)
    );
    let mut t = std::fs::File::create(dir.join(format!("{id}.trace.txt"))).unwrap();
    for l in trace {
        let _ = writeln!(t, "{l}");
    }
}

/// Run one scenario. `file` is the scenario source path recorded in the result (`file!()`).
/// Panics (test failure) when the verdict differs from `expect`.
pub fn run(id: &'static str, file: &str, expect: Expect, needs: &[&str], body: impl FnOnce(&mut Scenario)) -> Verdict {
    let missing: Vec<&str> = needs.iter().copied().filter(|n| !crate::elfs::available(n)).collect();
    if !missing.is_empty() {
        let why = format!("certified ELF not found: {}", missing.join(", "));
        println!("VERDICT {id} BLOCKED {why}");
        write_result(id, expect, &Verdict::Blocked(why.clone()), 0, &[], file);
        let hard = missing.iter().any(|n| !crate::elfs::entry(n).draft);
        if hard && std::env::var("SCENARIO_REQUIRE_ELFS").map(|v| v == "1").unwrap_or(false) {
            panic!("{id}: BLOCKED ({why}) with SCENARIO_REQUIRE_ELFS=1");
        }
        return Verdict::Blocked(why);
    }
    let mut sc = Scenario { id, w: World::new(), results: vec![] };
    body(&mut sc);
    let v = sc.verdict();
    write_result(id, expect, &v, sc.w.steps, &sc.w.trace, file);
    match &v {
        Verdict::Pass => println!("VERDICT {id} PASS ({} landed tx, {} expectations)", sc.w.steps, sc.results.len()),
        Verdict::Fail(d) => println!("VERDICT {id} FAIL {d}"),
        Verdict::Blocked(_) => {}
    }
    if std::env::var("SCENARIO_TRACE").map(|v| v == "1").unwrap_or(false) {
        for l in &sc.w.trace {
            println!("{l}");
        }
    }
    let got_pass = v == Verdict::Pass;
    let want_pass = expect == Expect::Pass;
    let mut precise = true;
    if let Expect::FailOn(names) = expect {
        let failed: Vec<&str> = sc.results.iter().filter(|r| !r.1).map(|r| r.0.as_str()).collect();
        let all_listed = failed.iter().all(|f| names.iter().any(|n| *f == *n));
        let each_failed = names.iter().all(|n| failed.iter().any(|f| *f == *n));
        precise = all_listed && each_failed && sc.w.violations.is_empty();
        if !precise {
            eprintln!("{id}: expected exactly {:?} to fail, failed: {:?}, invariant violations: {:?}", names, failed, sc.w.violations);
        }
    }
    if got_pass != want_pass || !precise {
        for l in &sc.w.trace {
            eprintln!("{l}");
        }
        panic!("{id}: verdict {:?} but the scenario expects {:?}", v, expect);
    }
    v
}
