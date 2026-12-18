#!/usr/bin/env bash
set -euo pipefail
r=${FINCH_SHARDS_ROOT:?Run prepare.sh first and set FINCH_SHARDS_ROOT}
mod=$1
first=$2
last=$3
export PATH=$HOME/.elan/bin:$PATH
lake env bash -c '
set -euo pipefail
r=$1
mod=$2
first=$3
last=$4
base=FinchShards/$mod
export LEAN_PATH="$r/build:${LEAN_PATH:-}"
mkdir -p "$r/build/$base" "$r/logs/$mod"
compile() (
  local name="$1" path="$base/$1"
  exec 9>"$r/logs/$mod/$name.lock"
  flock 9
  test -s "$r/build/$path.olean" && test -f "$r/logs/$mod/$name.ok" && return 0
  rm -f "$r/build/$path.tmp.olean"
  if (ulimit -v 12582912; /usr/bin/time -f "elapsed %e max-KiB %M" nice -n 12 lean -j 1 -s 65536 -t0 -DwarningAsError=true --root="$r/src" -o "$r/build/$path.tmp.olean" "$r/src/$path.lean") >"$r/logs/$mod/$name.log" 2>&1; then
    mv "$r/build/$path.tmp.olean" "$r/build/$path.olean"
    touch "$r/logs/$mod/$name.ok"
    printf "%s checked\n" "$path"
  else
    tail -40 "$r/logs/$mod/$name.log"
    return 1
  fi
)
compile Data
if [[ $first = gridtiles ]]; then
  compile GridCore
  while IFS= read -r tile; do compile "$tile"; done <"$r/$mod.tiles"
  for i in {0..5}; do compile "JoinPanel$i"; done
  compile GridLiteral
  compile GridJoin
  exit
fi
if [[ $first = grid ]]; then compile Grid; exit; fi
if [[ $first = all ]]; then
  compile GridJoin
  while IFS= read -r part; do compile "$part"; done <"$r/$mod.rowjoins"
  exit
fi
for ((i=first; i<last; ++i)); do
  printf -v name "Chunk%03d" "$i"
  compile "$name"
done
' _ "$r" "$mod" "$first" "$last"
