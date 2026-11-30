#!/bin/sh
set -eu

BIN=${1:-/usr/bin/curl}

if [ ! -e "$BIN" ]; then
  echo "Target binary not found: $BIN" >&2
  exit 1
fi

echo "=== curl Library & Symbol Closure Audit ==="
echo "Binary: $BIN"
echo

echo "--- 1. Shared Library Closure (ldd) ---"
ldd "$BIN"
echo

echo "--- 2. Direct ELF DT_NEEDED Entries ---"
readelf -d "$BIN" | grep NEEDED || true
echo

echo "--- 3. Undefined Symbols Imported by Binary ---"
if command -v llvm-nm >/dev/null 2>&1; then
  llvm-nm -u -D "$BIN" 2>/dev/null | head -n 80
  total_undef=$(llvm-nm -u -D "$BIN" 2>/dev/null | wc -l)
else
  nm -u -D "$BIN" 2>/dev/null | head -n 80
  total_undef=$(nm -u -D "$BIN" 2>/dev/null | wc -l)
fi
echo "(Total undefined dynamic symbols in $BIN: $total_undef)"
echo

echo "--- 4. Libcurl Direct DT_NEEDED & Exported vs Imported Summary ---"
libcurl_path=$(ldd "$BIN" | awk '/libcurl\.so/ {print $3; exit}')
if [ -n "$libcurl_path" ] && [ -e "$libcurl_path" ]; then
  echo "libcurl: $libcurl_path"
  readelf -d "$libcurl_path" | grep NEEDED || true
  if command -v llvm-nm >/dev/null 2>&1; then
    libcurl_undef=$(llvm-nm -u -D "$libcurl_path" 2>/dev/null | wc -l)
  else
    libcurl_undef=$(nm -u -D "$libcurl_path" 2>/dev/null | wc -l)
  fi
  echo "(Total undefined dynamic symbols in libcurl: $libcurl_undef)"
fi
