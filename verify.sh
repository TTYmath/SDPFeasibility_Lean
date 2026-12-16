#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
lake env lean Audit.lean
lake env leanchecker --verbose SmoothedSDP
echo "All checks passed."
