#!/usr/bin/env bash
set -euo pipefail
export PATH=$HOME/.elan/bin:$PATH
r="${FINCH_ENDPOINT_ROOT:-$PWD/.lake/finch-endpoint}"
export FINCH_SHARDS_ROOT="${FINCH_SHARDS_ROOT:-$PWD/.lake/finch-shards}"
export FINCH_COMPILE_JOBS="${FINCH_COMPILE_JOBS:-3}"
export FINCH_AGGREGATE_VMEM_KIB="${FINCH_AGGREGATE_VMEM_KIB:-50331648}"
export r
python3 papers/plane-diameter/assemble-checks.py "$r"
lake env bash -c '
set -euo pipefail
export LEAN_PATH="$r/build:$FINCH_SHARDS_ROOT/build:${LEAN_PATH:-}"
mkdir -p "$r/build/FinchVerified/Ordinary" "$r/logs"
compile() (
  local m=$1 f="$r/src/FinchVerified/$1.lean" b="$r/build/FinchVerified/$1.olean"
  local log="$r/logs/${1//\//_}"
  local vmem=12582912
  case "$m" in AllCases|Main) vmem="$FINCH_AGGREGATE_VMEM_KIB";; esac
  exec {lock}>"$log.lock"
  flock "$lock"
  test -s "$b" && test "$b" -nt "$f" && test -f "$log.ok" && return 0
  if (ulimit -v "$vmem"; /usr/bin/time -f "elapsed %e max-KiB %M" nice -n 14 lean -j1 -s 65536 -t0 -DwarningAsError=true --root="$r/src" -o "$b.tmp" "$f") >"$log" 2>&1; then
    mv "$b.tmp" "$b"; touch "$log.ok"; printf "compiled %s\n" "$m"
  else
    tail -30 "$log"; printf "failed %s\n" "$m"; return 1
  fi
)
export -f compile
compile Interface
if [[ $1 == compile-ordinary ]]; then
  { printf "Reference\n"; find "$r/src/FinchVerified/Ordinary" -type f -name "Case*.lean" -printf "Ordinary/%f\n" | sed "s/\.lean\$//" | sort -r; } |
    xargs -r -P "$FINCH_COMPILE_JOBS" -n 1 bash -c "compile \"\$1\"" _
elif [[ $1 == band ]]; then
  compile "$2"
elif [[ $1 == final ]]; then
  for i in {01..28}; do compile "Band$i"; done
  compile AllCases
  compile Main
else
  printf "usage: %s {compile-ordinary|band Band01|final}\n" "$0" >&2
  exit 2
fi
' _ "$@"
