#!/usr/bin/env bash
# Run from the repository root in a configured Lean/Mathlib environment.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{Daykin.olean,Daykin.olean.*,Daykin.ilean,Daykin.ir,*.log}; rmdir "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
sha256sum --check SHA256SUMS
lean -j1 -DwarningAsError=true -o "$tmp/Daykin.olean" Daykin.lean >"$tmp/lean.log"
leanchecker --verbose Daykin >"$tmp/kernel.log"
lean -j1 -DwarningAsError=true StatementCheck.lean >"$tmp/statement.log"
python3 check_examples.py >"$tmp/examples.log"
for log in lean kernel statement examples; do
    diff -u "$log.log" "$tmp/$log.log"
done
echo "PASS: proof, kernel replay, restatement and examples"
