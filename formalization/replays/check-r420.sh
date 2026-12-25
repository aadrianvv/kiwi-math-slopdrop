#!/usr/bin/env bash
# Exact strict project-source replay and kernel check of P26b / R420.
set -euo pipefail
exec bash "$(dirname "$0")/check-top50-progress.sh" R420
