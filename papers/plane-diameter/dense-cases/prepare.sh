#!/usr/bin/env bash
# Run from the repository root with the pinned Lean toolchain and cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
n=${1:?pass n or n a b c}
a=${2:-1}
b=${3:-0}
c=${4:-0}
case "$n" in
  1) rows=8 ;;
  2) rows=12 ;;
  3) rows=20 ;;
  4) rows=26 ;;
  5) rows=32 ;;
  6) rows=36 ;;
  7) rows=40 ;;
  *) printf 'Unsupported sharded certificate n=%s\n' "$n" >&2; exit 2 ;;
esac
printf -v mod 'N%02d_%d_%d_%d' "$n" "$a" "$b" "$c"
export FINCH_SHARDS_ROOT="${FINCH_SHARDS_ROOT:-$PWD/.lake/finch-shards}"
export FINCH_SHARDS_WEIGHTS="$here/weights.jsonl"
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p "$FINCH_SHARDS_ROOT"
if [[ -e "$FINCH_SHARDS_ROOT/src/FinchShards/$mod" ]]; then
  printf 'Generated sources already exist. Choose a fresh root to regenerate.\n' >&2
  exit 2
fi
lake env lean -j1 --run "$here/ExportGrid.lean" "$n" "$a" "$b" "$c" >"$FINCH_SHARDS_ROOT/grid-$mod.json"
lake env lean -j1 --run "$here/ExportCounts.lean" "$n" "$a" "$b" "$c" >"$FINCH_SHARDS_ROOT/parts-$mod.json"
python3 "$here/make_shards.py" "$n" "$a" "$b" "$c" "$rows"
python3 "$here/make_grid_slices.py" "$n" "$a" "$b" "$c" 40
python3 "$here/fix_join.py" "$n" "$a" "$b" "$c"
python3 "$here/fix_rows.py" "$n" "$a" "$b" "$c" 8
