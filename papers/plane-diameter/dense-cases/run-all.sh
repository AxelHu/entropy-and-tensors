#!/usr/bin/env bash
set -euo pipefail
d=papers/plane-diameter/dense-cases
export d
export FINCH_SHARDS_ROOT="${FINCH_SHARDS_ROOT:-$PWD/.lake/finch-shards}"
export FINCH_DENSE_JOBS="${FINCH_DENSE_JOBS:-2}"
run_case() {
  local n=$1 a=$2 b=$3 c=$4 mod chunks
  printf -v mod 'N%02d_%d_%d_%d' "$n" "$a" "$b" "$c"
  if [[ ! -s "$FINCH_SHARDS_ROOT/$mod.rowjoins" ]]; then
    bash "$d/prepare.sh" "$n" "$a" "$b" "$c" || return
  fi
  chunks=$(find "$FINCH_SHARDS_ROOT/src/FinchShards/$mod" -name 'Chunk*.lean' | wc -l)
  test "$chunks" -gt 0 || return
  bash "$d/run.sh" "$mod" gridtiles 0 || return
  bash "$d/run.sh" "$mod" 0 "$chunks" || return
  bash "$d/run.sh" "$mod" all 0 || return
  grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' \
    "$FINCH_SHARDS_ROOT/logs/$mod/FinalCertificate.log"
}
export -f run_case
python3 - "$d/weights.jsonl" <<'PY' |
import json
import sys

for row in map(json.loads, open(sys.argv[1])):
    print(*row[:4])
PY
  xargs -r -n 4 -P "$FINCH_DENSE_JOBS" bash -c 'run_case "$@"' _
