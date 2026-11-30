#!/bin/sh
# Count and attribute dlopen() calls made by a curl binary for one command line.
#
#   scripts/dlopen-trace.sh [-L <libdir>] <curl-binary> [curl args...]
#
# Runs the binary under gdb with a breakpoint on dlopen and prints each call with the
# file requested and a short backtrace, followed by the total. Use it only against
# local servers. -L prepends a directory to LD_LIBRARY_PATH: a libtool `.libs/curl`
# started directly resolves libcurl from the system unless the build's own
# `lib/.libs` is given, and then the trace describes the wrong library.
set -eu

libdir=
if [ "${1:-}" = "-L" ]; then
  libdir=$2
  shift 2
fi
[ $# -ge 1 ] || { echo "usage: $0 [-L <libdir>] <curl-binary> [curl args...]" >&2; exit 2; }
command -v gdb >/dev/null 2>&1 || { echo "gdb not found" >&2; exit 2; }

cmds=$(mktemp)
log=$(mktemp)
trap 'rm -f "$cmds" "$log"' EXIT
cat > "$cmds" <<'G'
set pagination off
set breakpoint pending on
set confirm off
break dlopen
commands
silent
printf "DLOPEN file=%s\n", (char*)$rdi
bt 8
continue
end
run
G

if [ -n "$libdir" ]; then
  LD_LIBRARY_PATH="$libdir${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
  export LD_LIBRARY_PATH
fi
echo "libcurl resolved to: $(ldd "$1" | awk '/libcurl/ { print $3 }')"
ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0} gdb -q -batch -x "$cmds" --args "$@" > "$log" 2>&1 || true
grep -A8 '^DLOPEN' "$log" | grep -v '^--$' || true
# A sanitizer build reports each call twice (interceptor, then libc); count libc's.
n=$(grep -A1 '^DLOPEN' "$log" | grep -c '^#0 .*___dlopen\|^#0 .*dlopen (' || true)
echo "dlopen calls: $n"
