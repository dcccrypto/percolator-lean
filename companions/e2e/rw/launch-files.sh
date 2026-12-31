#!/bin/bash
# launch-files.sh DIR: unpacks the program files of the devnet launch (e2e/fixtures/launch) into DIR and compares them with their list of hashes.
F=$(cd "$(dirname "$0")/../fixtures/launch" && pwd) || exit 2; mkdir -p "$1" && cd "$1" || exit 2
for z in "$F"/*.so.gz; do gzip -dc "$z" > "$(basename "$z" .gz)" || exit 1; done
if command -v sha256sum > /dev/null; then sha256sum -c "$F/SHA256" > /dev/null; else shasum -a 256 -c "$F/SHA256" > /dev/null; fi || { echo "launch-files.sh: a file is not the launch's"; exit 1; }
