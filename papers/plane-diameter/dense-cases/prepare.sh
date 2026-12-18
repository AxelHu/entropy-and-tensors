#!/usr/bin/env bash
# Run from the repository root with the pinned Lean toolchain and cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
case "${1:?pass 1 or 2}" in
  1) num=01; rows=8 ;;
  2) num=02; rows=12 ;;
  *) exit 2 ;;
esac
export FINCH_SHARDS_ROOT="${FINCH_SHARDS_ROOT:-$PWD/.lake/finch-shards}"
export FINCH_SHARDS_WEIGHTS="$here/weights.jsonl"
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p "$FINCH_SHARDS_ROOT"
if [[ -e "$FINCH_SHARDS_ROOT/src/FinchShards/N${num}_1_0_0" ]]; then
  printf 'Generated sources already exist. Choose a fresh root to regenerate.\n' >&2
  exit 2
fi
lake env lean --run "$here/ExportGrid.lean" "$1" 1 0 0 >"$FINCH_SHARDS_ROOT/grid-$num.json"
lake env lean --run "$here/ExportCounts.lean" "$1" 1 0 0 >"$FINCH_SHARDS_ROOT/parts-$num.json"
python3 "$here/make_shards.py" "$1" 1 0 0 "$rows"
python3 "$here/make_grid_slices.py" "$1" 1 0 0 40
python3 "$here/fix_join.py" "$1" 1 0 0
python3 "$here/fix_rows.py" "$1" 1 0 0 8
