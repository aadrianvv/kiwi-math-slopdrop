#!/usr/bin/env bash
# Independent strict cold replay of the exact R412 ranked theorem.
set -euo pipefail
exec python3 "$(dirname "$0")/../audit/r412-certified/verify.py" "$@"
