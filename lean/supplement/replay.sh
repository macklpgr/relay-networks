#!/bin/sh
# Check against an existing build without invoking Lake.
set -eu
case ${1-} in
  /*) packages=$1 ;;
  *) echo "Usage: $0 /absolute/path/to/.lake/packages" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Order/BigOperators/Ring/Finset.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi
LEAN_PATH=
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"; fi
done
export LEAN_PATH
version=$(nice -n 10 "$lean" -j1 --version)
echo "$version"
case $version in
  "Lean (version 4.37.1,"*) ;;
  *) echo "Lean 4.37.1 required" >&2; exit 1 ;;
esac
exec nice -n 10 "$lean" -j1 -DwarningAsError=true Relay.lean
