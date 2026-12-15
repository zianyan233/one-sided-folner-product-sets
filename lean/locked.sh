#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LOCKDIR="/tmp/math-sprint-lean-build.lock"
while ! mkdir "$LOCKDIR" 2>/dev/null; do sleep 5; done
trap 'rmdir "$LOCKDIR" 2>/dev/null || true' EXIT
lake "$@"
rmdir "$LOCKDIR" 2>/dev/null || true
trap - EXIT
