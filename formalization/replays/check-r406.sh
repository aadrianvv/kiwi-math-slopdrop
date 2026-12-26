#!/usr/bin/env bash
# Strict replay of the three-ray theorem and its project dependencies.
set -euo pipefail
exec bash "$(dirname "$0")/check-top50-progress.sh" R406
