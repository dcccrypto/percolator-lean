# buffertranche_fixtures

Test-only attacker program for tests/addon_392_buffertranche_sync_imrec.rs. It is NOT a deployable artefact and is not in certified.tsv.
poke.so is gitignored by *.so: add it with `git add -f`.

- poke.c: copies its instruction data to the start of account 0's data (account 0 must be writable and owned by this program). No other behaviour.
- Build (Solana platform-tools v1.53, clang 20.1.7-rust-dev, a repeatable build):
  `B=~/.cache/solana/v1.53/platform-tools/llvm/bin; $B/clang -target sbf -fPIC -O2 -fno-builtin -c poke.c -o poke.o && $B/ld.lld -z notext -shared --Bdynamic -entry entrypoint -o poke.so poke.o`
- sha256 poke.so: 52b6b62920d941ff4a252016613309b2b73e4dbe1d1feae1cc54119d4eb6a8b8
- sha256 poke.c:  4b704bd32bde2bdde3492895e10d05f53518663028613686436ab206ff577290
