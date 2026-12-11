#!/usr/bin/env bash
# Check the actual n−4 stack-sortable descent diagonal in Lean.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lake env python3 replays/check-wave56-7.py
