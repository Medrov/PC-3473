#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp submission/Solution.lean audit/CheckProof.lean audit/Strengthening.lean "$tmp/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --version
  lean -DwarningAsError=true -o Solution.olean Solution.lean
  lean -DwarningAsError=true CheckProof.lean
  leanchecker --verbose Solution
  lean -j 3 -o Strengthening.olean Strengthening.lean
  leanchecker --verbose Strengthening
' bash "$tmp"
