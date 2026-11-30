#!/bin/sh
# Run a command inside its own cgroup with a memory and a CPU ceiling, so that a runaway
# Lean / clang / build process is killed on its own instead of taking the machine (and
# the session that started it) down.
#
#   scripts/limited.sh <command> [args...]
#
#   LIMIT_MEM   memory ceiling            (default 8G)
#   LIMIT_CPU   CPU quota, 100% = 1 core  (default 400%)
#   LIMIT_TIME  wall-clock limit, seconds (default 1800)
set -eu
[ $# -ge 1 ] || { echo "usage: $0 <command> [args...]" >&2; exit 2; }
exec systemd-run --user --scope -q \
  -p MemoryMax="${LIMIT_MEM:-8G}" -p MemorySwapMax=0 -p CPUQuota="${LIMIT_CPU:-400%}" \
  timeout "${LIMIT_TIME:-1800}" "$@"
