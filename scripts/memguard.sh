#!/usr/bin/env bash
# Memory and concurrency guard for heavy build/proof/checker commands.
#
# Defense in depth so a runaway Lean/Cargo/checker build can never OOM the host:
#   1. Bounded concurrency defaults: LEAN_NUM_THREADS, CARGO_BUILD_JOBS, JOBS
#      (bare `lake build` defaults to `nproc` workers x `-j 3` threads each).
#   2. Kernel OOM priority: raises /proc/self/oom_score_adj to 500 on workers so
#      the host/agent/SSH is never targeted first.
#   3. Kernel cgroup v2 hard limit via `systemd-run --user --scope` when
#      available (MemoryHigh, MemoryMax, MemorySwapMax=0, OOMPolicy=kill).
#   4. Active `/proc` watchdog polling both guarded-tree memory and host-wide
#      `MemAvailable`; cleanly kills the entire process tree before the host
#      can enter swap thrashing or OOM.
#
# Environment knobs (all optional; safe defaults derived from host RAM):
#   MEMGUARD_MAX_MB         Hard memory cap for the guarded command (MiB).
#   MEMGUARD_HIGH_MB        Soft cgroup throttle threshold (MiB; default 85% of max).
#   MEMGUARD_SWAP_MAX_MB    Swap limit for cgroup v2 (MiB; default 0).
#   MEMGUARD_MIN_AVAIL_MB   Host-wide MemAvailable floor (MiB); sustained drop aborts.
#   MEMGUARD_CRIT_AVAIL_MB  Immediate-abort host MemAvailable floor (MiB).
#   MEMGUARD_JOBS           Default worker cap for LEAN_NUM_THREADS/CARGO_BUILD_JOBS/JOBS.
#   MEMGUARD_INTERVAL       Watchdog poll interval in seconds (default 0.5).
#   MEMGUARD_GRACE_SECS     Seconds between SIGTERM and SIGKILL on abort (default 2).
#   MEMGUARD_OOM_SCORE_ADJ  oom_score_adj applied to guarded workers (default 500).
#   MEMGUARD_NO_SYSTEMD     Set to 1 to force pure-watchdog fallback mode.
#   MEMGUARD_VERBOSE        Set to 1 to log active limits to stderr on startup.

set -u

SELF_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
SELF="$SELF_DIR/$(basename -- "$0")"

usage() {
  cat >&2 <<'EOF'
Usage: scripts/memguard.sh [--] <command> [args...]

Runs <command> inside a memory-bounded cgroup v2 scope (when available) plus an
active /proc MemAvailable/RSS watchdog and bounded Lean/Cargo concurrency.
EOF
}

# Internal helper invoked inside `systemd-run --user --scope` so systemd never
# sees or expands `$var` / `%` sequences from the wrapped command's arguments.
if [ "${1:-}" = "--exec-argv" ]; then
  argv_file="${2:-}"
  if [ -z "$argv_file" ] || [ ! -r "$argv_file" ]; then
    echo "[memguard] internal error: unreadable argv file" >&2
    exit 125
  fi
  mapfile -d '' -t _mg_cmd < "$argv_file"
  rm -f "$argv_file"
  if [ -w /proc/self/oom_score_adj ]; then
    printf '%s\n' "${MEMGUARD_OOM_SCORE_ADJ:-500}" > /proc/self/oom_score_adj 2>/dev/null || true
  fi
  exec "${_mg_cmd[@]}"
fi

if [ "${1:-}" = "-h" ] || [ "${1:-}" = "--help" ]; then
  usage
  exit 0
fi

if [ "${1:-}" = "--" ]; then
  shift
fi

if [ $# -eq 0 ]; then
  usage
  exit 2
fi

read_meminfo_mb() {
  local key="$1"
  if [ -r /proc/meminfo ]; then
    awk -v k="${key}:" '$1 == k { printf "%d\n", int($2 / 1024); exit }' /proc/meminfo
  fi
}

total_mb=$(read_meminfo_mb MemTotal)
if [ -z "${total_mb:-}" ] || [ "$total_mb" -le 0 ] 2>/dev/null; then
  total_mb=16384
fi

# Compute hardware-aware safe defaults.
if [ -z "${MEMGUARD_MAX_MB:-}" ]; then
  pct_cap=$(( total_mb * 65 / 100 ))
  reserve_cap=$(( total_mb - 4096 ))
  if [ "$reserve_cap" -lt 2048 ]; then
    MEMGUARD_MAX_MB=$(( total_mb * 70 / 100 ))
  elif [ "$pct_cap" -lt "$reserve_cap" ]; then
    MEMGUARD_MAX_MB="$pct_cap"
  else
    MEMGUARD_MAX_MB="$reserve_cap"
  fi
  [ "$MEMGUARD_MAX_MB" -lt 1024 ] && MEMGUARD_MAX_MB=1024
fi

if [ -z "${MEMGUARD_HIGH_MB:-}" ]; then
  MEMGUARD_HIGH_MB=$(( MEMGUARD_MAX_MB * 85 / 100 ))
  [ "$MEMGUARD_HIGH_MB" -lt 512 ] && MEMGUARD_HIGH_MB="$MEMGUARD_MAX_MB"
fi

MEMGUARD_SWAP_MAX_MB="${MEMGUARD_SWAP_MAX_MB:-0}"

if [ -z "${MEMGUARD_MIN_AVAIL_MB:-}" ]; then
  min_avail=$(( total_mb * 15 / 100 ))
  if [ "$total_mb" -ge 6144 ]; then
    [ "$min_avail" -lt 2048 ] && min_avail=2048
    [ "$min_avail" -gt 6144 ] && min_avail=6144
  fi
  MEMGUARD_MIN_AVAIL_MB="$min_avail"
fi

if [ -z "${MEMGUARD_CRIT_AVAIL_MB:-}" ]; then
  MEMGUARD_CRIT_AVAIL_MB=$(( MEMGUARD_MIN_AVAIL_MB / 2 ))
fi

if [ -z "${MEMGUARD_JOBS:-}" ]; then
  jobs=$(( MEMGUARD_MAX_MB / 6144 ))
  [ "$jobs" -lt 1 ] && jobs=1
  [ "$jobs" -gt 3 ] && jobs=3
  MEMGUARD_JOBS="$jobs"
fi

MEMGUARD_INTERVAL="${MEMGUARD_INTERVAL:-0.5}"
MEMGUARD_GRACE_SECS="${MEMGUARD_GRACE_SECS:-2}"
MEMGUARD_OOM_SCORE_ADJ="${MEMGUARD_OOM_SCORE_ADJ:-500}"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$MEMGUARD_JOBS}"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-$MEMGUARD_JOBS}"
export JOBS="${JOBS:-$MEMGUARD_JOBS}"
export MEMGUARD_OOM_SCORE_ADJ

# Already inside an outer memguard scope/watchdog: avoid nested scopes/watchdogs.
if [ "${MEMGUARD_ACTIVE:-0}" = "1" ]; then
  exec "$@"
fi
export MEMGUARD_ACTIVE=1

# Non-Linux fallback: still enforce bounded concurrency defaults.
if [ ! -r /proc/meminfo ]; then
  exec "$@"
fi

# Detect whether user-level systemd cgroup v2 scopes are usable.
use_systemd=0
if [ "${MEMGUARD_NO_SYSTEMD:-0}" != "1" ] && command -v systemd-run >/dev/null 2>&1; then
  if systemd-run --user --scope -q -p MemoryMax=64M -p MemorySwapMax=0 true >/dev/null 2>&1; then
    use_systemd=1
  fi
fi

tmp_dir=$(mktemp -d "${TMPDIR:-/tmp}/oss-proof-memguard.XXXXXX")
abort_file="$tmp_dir/aborted"
argv_file="$tmp_dir/argv"
unit_name=""
child_pid=""
wd_pid=""

# Collect all descendant PIDs of $1 (including $1) using /proc.
list_tree_pids() {
  local root_pid="$1"
  awk -v root="$root_pid" '
    BEGIN { seen[root] = 1 }
    {
      pid = $1; ppid = $2
      kids[ppid] = kids[ppid] " " pid
    }
    END {
      q[1] = root; head = 1; tail = 1
      while (head <= tail) {
        cur = q[head++]
        print cur
        n = split(kids[cur], arr, " ")
        for (i = 1; i <= n; i++) {
          c = arr[i]
          if (c != "" && !(c in seen)) {
            seen[c] = 1
            q[++tail] = c
          }
        }
      }
    }
  ' <(ps -eo pid=,ppid= 2>/dev/null)
}

# Sum RSS (MiB) of a process tree rooted at $1.
tree_rss_mb() {
  local root_pid="$1"
  local pids
  pids=$(list_tree_pids "$root_pid" | tr '\n' ',' | sed 's/,$//')
  [ -z "$pids" ] && { echo 0; return; }
  ps -o rss= -p "$pids" 2>/dev/null | awk '{ s += $1 } END { printf "%d\n", int(s / 1024) }'
}

# Print top 5 RSS processes in the guarded scope/tree for abort diagnostics.
log_top_procs() {
  local root_pid="$1"
  local cg_dir="${2:-}"
  local pids=""
  if [ -n "$cg_dir" ] && [ -r "$cg_dir/cgroup.procs" ]; then
    pids=$(tr '\n' ',' < "$cg_dir/cgroup.procs" | sed 's/,$//')
  else
    pids=$(list_tree_pids "$root_pid" | tr '\n' ',' | sed 's/,$//')
  fi
  if [ -n "$pids" ]; then
    echo "[memguard] Top guarded processes (PID, RSS_KiB, CMD):" >&2
    ps -o pid=,rss=,comm= -p "$pids" --sort=-rss 2>/dev/null | head -n 5 | sed 's/^/[memguard]   /' >&2 || true
  fi
}

# Find cgroup v2 directory for a running systemd scope, strictly matching $unit.
find_cgroup_dir() {
  local pid="$1"
  local unit="$2"
  local rel=""
  if [ -r "/proc/$pid/cgroup" ]; then
    rel=$(awk -F: '$1 == "0" { print $3; exit }' "/proc/$pid/cgroup" 2>/dev/null || true)
    case "$rel" in
      */"$unit")
        if [ -d "/sys/fs/cgroup${rel}" ]; then
          printf '%s\n' "/sys/fs/cgroup${rel}"
          return 0
        fi
        ;;
    esac
  fi
  local uid
  uid=$(id -u)
  local fallback="/sys/fs/cgroup/user.slice/user-${uid}.slice/user@${uid}.service/app.slice/${unit}"
  if [ -d "$fallback" ]; then
    printf '%s\n' "$fallback"
    return 0
  fi
  return 1
}

# Read anonymous memory (MiB) of cgroup v2 dir (excludes reclaimable clean page cache).
cgroup_anon_mb() {
  local cg_dir="$1"
  if [ -r "$cg_dir/memory.stat" ]; then
    awk '$1 == "anon" { printf "%d\n", int($2 / 1048576); exit }' "$cg_dir/memory.stat" 2>/dev/null
  else
    echo 0
  fi
}

terminate_guarded_tree() {
  local sig="$1"
  if [ "$use_systemd" = "1" ] && [ -n "$unit_name" ]; then
    systemctl --user kill --signal="$sig" "$unit_name" >/dev/null 2>&1 || true
  fi
  if [ -n "$child_pid" ]; then
    local p my_pgid child_pgid
    for p in $(list_tree_pids "$child_pid" 2>/dev/null); do
      kill "-$sig" "$p" 2>/dev/null || true
    done
    my_pgid=$(ps -o pgid= -p "$$" 2>/dev/null | tr -d ' ')
    child_pgid=$(ps -o pgid= -p "$child_pid" 2>/dev/null | tr -d ' ')
    if [ -n "$child_pgid" ] && [ "$child_pgid" = "$child_pid" ] && [ "$child_pgid" != "$my_pgid" ]; then
      kill "-$sig" -- "-$child_pgid" 2>/dev/null || true
    fi
    kill "-$sig" "$child_pid" 2>/dev/null || true
  fi
}

kill_guarded_tree() {
  terminate_guarded_tree TERM
  local waited=0
  local max_steps=$(( MEMGUARD_GRACE_SECS * 5 ))
  while [ "$waited" -lt "$max_steps" ]; do
    if [ -n "$child_pid" ] && ! kill -0 "$child_pid" 2>/dev/null; then
      break
    fi
    sleep 0.2
    waited=$(( waited + 1 ))
  done
  terminate_guarded_tree KILL
}

cleanup() {
  if [ -n "$wd_pid" ]; then
    kill "$wd_pid" 2>/dev/null || true
    wait "$wd_pid" 2>/dev/null || true
    wd_pid=""
  fi
  rm -rf "$tmp_dir"
}

on_signal() {
  local sig="$1"
  if [ -n "$wd_pid" ]; then
    kill "$wd_pid" 2>/dev/null || true
    wait "$wd_pid" 2>/dev/null || true
    wd_pid=""
  fi
  kill_guarded_tree
  wait "$child_pid" 2>/dev/null || true
  rm -rf "$tmp_dir"
  exit $(( 128 + sig ))
}

trap 'on_signal 2' INT
trap 'on_signal 15' TERM
trap 'on_signal 1' HUP

if [ "${MEMGUARD_VERBOSE:-0}" = "1" ]; then
  echo "[memguard] mode=$([ "$use_systemd" = "1" ] && echo cgroup+watchdog || echo watchdog) max=${MEMGUARD_MAX_MB}MiB high=${MEMGUARD_HIGH_MB}MiB swap=${MEMGUARD_SWAP_MAX_MB}MiB min_avail=${MEMGUARD_MIN_AVAIL_MB}MiB jobs=${LEAN_NUM_THREADS}" >&2
fi

if [ "$use_systemd" = "1" ]; then
  unit_name="oss-proof-memguard-$$-$(date +%s%N 2>/dev/null || echo $$).scope"
  printf '%s\0' "$@" > "$argv_file"
  systemd-run --user --scope -q --unit="$unit_name" \
    -p "MemoryHigh=${MEMGUARD_HIGH_MB}M" \
    -p "MemoryMax=${MEMGUARD_MAX_MB}M" \
    -p "MemorySwapMax=${MEMGUARD_SWAP_MAX_MB}M" \
    -p "OOMPolicy=kill" \
    -- "$SELF" --exec-argv "$argv_file" &
  child_pid=$!
else
  if command -v setsid >/dev/null 2>&1; then
    (
      if [ -w /proc/self/oom_score_adj ]; then
        printf '%s\n' "$MEMGUARD_OOM_SCORE_ADJ" > /proc/self/oom_score_adj 2>/dev/null || true
      fi
      exec setsid "$@"
    ) &
  else
    (
      if [ -w /proc/self/oom_score_adj ]; then
        printf '%s\n' "$MEMGUARD_OOM_SCORE_ADJ" > /proc/self/oom_score_adj 2>/dev/null || true
      fi
      exec "$@"
    ) &
  fi
  child_pid=$!
fi

# Active watchdog loop monitoring both host MemAvailable and guarded tree memory.
(
  low_streak=0
  cg_dir=""
  while kill -0 "$child_pid" 2>/dev/null; do
    avail_mb=$(read_meminfo_mb MemAvailable)
    [ -z "${avail_mb:-}" ] && avail_mb=999999

    if [ "$use_systemd" = "1" ]; then
      if [ -z "$cg_dir" ] || [ ! -d "$cg_dir" ]; then
        cg_dir=$(find_cgroup_dir "$child_pid" "$unit_name" 2>/dev/null || true)
      fi
      if [ -n "$cg_dir" ] && [ -r "$cg_dir/memory.stat" ]; then
        used_mb=$(cgroup_anon_mb "$cg_dir")
      else
        used_mb=$(tree_rss_mb "$child_pid")
      fi
    else
      used_mb=$(tree_rss_mb "$child_pid")
    fi
    [ -z "${used_mb:-}" ] && used_mb=0

    reason=""
    if [ "$used_mb" -gt "$MEMGUARD_MAX_MB" ]; then
      reason="guarded memory ${used_mb} MiB exceeded MEMGUARD_MAX_MB=${MEMGUARD_MAX_MB} MiB"
    elif [ "$avail_mb" -lt "$MEMGUARD_CRIT_AVAIL_MB" ]; then
      reason="host MemAvailable ${avail_mb} MiB dropped below critical floor ${MEMGUARD_CRIT_AVAIL_MB} MiB"
    elif [ "$avail_mb" -lt "$MEMGUARD_MIN_AVAIL_MB" ]; then
      low_streak=$(( low_streak + 1 ))
      if [ "$low_streak" -ge 2 ]; then
        reason="host MemAvailable ${avail_mb} MiB stayed below floor ${MEMGUARD_MIN_AVAIL_MB} MiB"
      fi
    else
      low_streak=0
    fi

    if [ -n "$reason" ]; then
      printf '%s\n' "$reason" > "$abort_file"
      echo "[memguard] ABORTING: $reason (guarded=${used_mb}MiB, host_avail=${avail_mb}MiB, jobs=${LEAN_NUM_THREADS})" >&2
      log_top_procs "$child_pid" "$cg_dir"
      kill_guarded_tree
      exit 0
    fi

    sleep "$MEMGUARD_INTERVAL"
  done
) &
wd_pid=$!

wait "$child_pid"
status=$?

was_aborted=0
[ -f "$abort_file" ] && was_aborted=1

cleanup

if [ "$was_aborted" = "1" ]; then
  exit 137
fi
exit "$status"
