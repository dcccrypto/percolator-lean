//! Scenario harness for the Lean stack.
//!
//! Core and the add-ons run from the certified ELFs (`certified.tsv`, loaded by sha256) on LiteSVM with the live
//! mainnet feature set (`live-svm`). A scenario scripts users, markets, prices, trades, liquidations and add-on calls
//! through [`world::World`]; the conservation invariants (C+I+R+F+B == V, SPL == V, OI long == OI short, ...) are checked
//! after every landed transaction. [`scenario::run`] turns a script into a PASS/FAIL/BLOCKED verdict and a result file.
//!
//! Tests only. Nothing here changes a program.
pub mod core;
pub mod elfs;
pub mod scenario;
pub mod world;
pub mod addons;
