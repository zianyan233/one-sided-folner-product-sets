#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
{
  lean --version
  ./locked.sh build
  lake env lean OneSided.lean
} 2>&1 | tee build.log
