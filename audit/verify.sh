#!/bin/sh
# Check the independent specification and the correspondence proofs.
set -eu
base=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "$base/.."
test -f .lake/build/lib/lean/SmoothedSDP/PaperTheorem.olean || {
  echo "Run lake build from the project root first." >&2
  exit 1
}
build=$(mktemp -d "$PWD/.lake/statement-check.XXXXXXXX")
export base build
lake env sh -eu <<'EOF'
lean --version
export LEAN_PATH="$build:$LEAN_PATH"
set -- CodeModel TapeModel Statement Cylinder GridAudit Semidefinite Coverage Boundary CodeBridge TapeBridge Correspondence FidelityAudit
for m in "$@"; do
  echo "Checking $m"
  lean -DwarningAsError=true -R "$base" -o "$build/$m.olean" "$base/$m.lean"
done
LEAN_NUM_THREADS=2 leanchecker --verbose "$@"
echo "All audit modules replayed."
if [ "${FRESH:-1}" = 1 ]; then
  leanchecker --fresh --verbose FidelityAudit
  echo "Fresh kernel replay of the audit and its imports passed."
fi
EOF
echo "Correspondence checks passed."
