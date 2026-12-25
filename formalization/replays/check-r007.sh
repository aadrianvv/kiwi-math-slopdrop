#!/usr/bin/env bash
# Strict replay of every project module imported by the partition equivalents.
set -euo pipefail
exec bash "$(dirname "$0")/check-top50-progress.sh" R007
