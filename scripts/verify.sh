#!/bin/sh
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)
BUILD="$ROOT/build"

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

run_lean_exe() {
  (
    cd "$ROOT"
    PATH="${HOME}/.elan/bin:${PATH}"
    export PATH LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
    lake build --wfail proof-examples >&2
    exec lake exe proof-examples "$@"
  )
}

emit_openssl_cleanse_ref() {
  out_s=$1
  # Exact ELF x86-64 GAS output produced by crypto/perlasm/x86_64-xlate.pl
  # from pinned OpenSSL commit d94024ffc7e726566a6255228ad0a7de4cfc956d
  # (crypto/x86_64cpuid.pl, OPENSSL_cleanse).
  cat > "$out_s" <<'EOF'
.text
.globl	OPENSSL_cleanse
.type	OPENSSL_cleanse,@function
.align	16
OPENSSL_cleanse:
.cfi_startproc
.byte	243,15,30,250
	xorq	%rax,%rax
	cmpq	$15,%rsi
	jae	.Lot
	cmpq	$0,%rsi
	je	.Lret
.Little:
	movb	%al,(%rdi)
	subq	$1,%rsi
	leaq	1(%rdi),%rdi
	jnz	.Little
.Lret:
	.byte	0xf3,0xc3
.align	16
.Lot:
	testq	$7,%rdi
	jz	.Laligned
	movb	%al,(%rdi)
	leaq	-1(%rsi),%rsi
	leaq	1(%rdi),%rdi
	jmp	.Lot
.Laligned:
	movq	%rax,(%rdi)
	leaq	-8(%rsi),%rsi
	testq	$-8,%rsi
	leaq	8(%rdi),%rdi
	jnz	.Laligned
	cmpq	$0,%rsi
	jne	.Little
	.byte	0xf3,0xc3
.cfi_endproc
.size	OPENSSL_cleanse,.-OPENSSL_cleanse
EOF
}

run_asm_binary() {
  cc_cmd=${CC:-clang}
  target=$(python3 -IB -c 'import sys, tomllib; print(tomllib.load(open(sys.argv[1], "rb"))["arch"])' "$ROOT/profiles/curl-debian.toml")
  [ -n "$target" ] || target="x86_64-unknown-linux-gnu"
  ossl_commit=$(python3 -IB "$ROOT/scripts/upstreams.py" pin openssl)
  version=$($cc_cmd --version | head -n 1)

  mkdir -p "$BUILD"
  work=$(mktemp -d "$BUILD/asm-XXXXXX")
  lean_dir="$work/lean"
  ref_dir="$work/ref"
  mkdir -p "$lean_dir" "$ref_dir"

  run_lean_exe emit-asm "$lean_dir"
  emit_openssl_cleanse_ref "$ref_dir/openssl_cleanse.s"

  (cd "$lean_dir" && $cc_cmd --target="$target" -g0 -c openssl_cleanse.s -o openssl_cleanse.o)
  (cd "$ref_dir" && $cc_cmd --target="$target" -g0 -c openssl_cleanse.s -o openssl_cleanse.o)

  lsha=$(sha256_file "$lean_dir/openssl_cleanse.o")
  rsha=$(sha256_file "$ref_dir/openssl_cleanse.o")
  if cmp -s "$ref_dir/openssl_cleanse.o" "$lean_dir/openssl_cleanse.o"; then
    eq=true
  else
    eq=false
  fi

  cat > "$work/report.json" <<EOF
{
  "compiler": "$version",
  "target": "$target",
  "openssl_commit": "$ossl_commit",
  "objects": {
    "openssl_cleanse.o": {
      "equal": $eq,
      "reference_sha256": "$rsha",
      "lean_sha256": "$lsha"
    }
  },
  "all_equal": $eq
}
EOF

  echo "[asm-binary] openssl_cleanse.o byte-identical: $eq (ref=$rsha, lean=$lsha)"
  echo "$work/report.json"
  if [ "$eq" != "true" ] && command -v objdump >/dev/null 2>&1; then
    objdump -d "$ref_dir/openssl_cleanse.o" > "$work/ref.asm" || true
    objdump -d "$lean_dir/openssl_cleanse.o" > "$work/lean.asm" || true
    diff -u "$work/ref.asm" "$work/lean.asm" | head -n 60 || true
  fi
  [ "$eq" = "true" ]
}

pick_cc() {
  if [ -n "${CC:-}" ]; then
    printf '%s\n' "$CC"
    return
  fi
  which_clang=$(command -v clang 2>/dev/null || true)
  case "$which_clang" in
    *lean-*) [ -x /usr/bin/clang ] && printf '/usr/bin/clang\n' || printf 'clang\n' ;;
    *) [ -n "$which_clang" ] && printf '%s\n' "$which_clang" || printf '/usr/bin/clang\n' ;;
  esac
}

fetch_repo() (
  name=$1
  commit=$2
  url=$3
  patch=$4
  dest=$5
  mkdir -p "$(dirname "$dest")"
  exec 9>"$dest.fetch.lock"
  flock -x 9
  if git -C "$dest" rev-parse --git-dir >/dev/null 2>&1 && [ -e "$dest/.git" ]; then
    echo "[fetch] $name already present at $dest"
    return 0
  fi
  if [ -e "$dest" ]; then
    echo "[fetch] existing path is not an upstream checkout: $dest" >&2
    return 1
  fi
  stage=$(mktemp -d "$dest.fetch.XXXXXX")
  trap 'rm -rf "$stage"' EXIT
  git init --quiet "$stage/repo"
  if git -C "$stage/repo" fetch --quiet --depth 1 "$url" "$commit" 2>/dev/null; then
    git -C "$stage/repo" checkout --quiet FETCH_HEAD
  else
    git clone --quiet --no-checkout "$url" "$stage/full"
    git -C "$stage/full" checkout --quiet "$commit"
    mv "$stage/repo" "$stage/empty"
    mv "$stage/full" "$stage/repo"
  fi
  for p in $patch; do
    [ "$p" != "-" ] || continue
    git -C "$stage/repo" -c user.name="oss-proof" -c user.email="noreply@example.invalid" am --quiet "$ROOT/$p"
  done
  mv "$stage/repo" "$dest"
  echo "[fetch] $name ready at $dest (commit=$commit, patches=$patch)"
)

run_fetch() {
  filter=${1:-}
  mkdir -p "$ROOT/upstream"
  found=0
  mkdir -p "$BUILD"
  pins_tmp=$(mktemp "$BUILD/pins-XXXXXX")
  python3 -IB "$ROOT/scripts/upstreams.py" pins | sed '1d' > "$pins_tmp"
  while IFS='	' read -r name commit url patch strict; do
    [ -n "$name" ] || continue
    if [ -n "$filter" ] && [ "$name" != "$filter" ]; then
      continue
    fi
    found=1
    fetch_repo "$name" "$commit" "$url" "$patch $strict" "$ROOT/upstream/$name"
  done < "$pins_tmp"
  rm -f "$pins_tmp"
  if [ -n "$filter" ] && [ "$found" -eq 0 ]; then
    echo "[fetch] unknown repo: $filter" >&2
    exit 1
  fi
}

ensure_upstream() {
  repo=$1
  work_ref_root=$2
  if [ -d "$ROOT/upstream/$repo/.git" ]; then
    printf '%s\n' "$ROOT/upstream/$repo"
    return 0
  fi
  line=$(python3 -IB "$ROOT/scripts/upstreams.py" pins | awk -F '\t' -v r="$repo" '$1 == r { print $0; exit }')
  commit=$(printf '%s' "$line" | awk -F '\t' '{ print $2 }')
  url=$(printf '%s' "$line" | awk -F '\t' '{ print $3 }')
  patch=$(printf '%s' "$line" | awk -F '\t' '{ print $4 " " $5 }')
  dest="$work_ref_root/$repo"
  fetch_repo "$repo" "$commit" "$url" "$patch" "$dest" >&2
  printf '%s\n' "$dest"
}

check_c_tu() {
  cc_cmd=$1
  target=$2
  cflags=$3
  lean_c=$4
  lean_inc=$5
  ref_c=$6
  ref_inc=$7
  lean_o=$8
  ref_o=$9
  label=${10}

  $cc_cmd --target="$target" $cflags -I "$lean_inc" -c "$lean_c" -o "$lean_o"
  $cc_cmd --target="$target" $cflags -I "$ref_inc" -c "$ref_c" -o "$ref_o"
  lsha=$(sha256_file "$lean_o")
  rsha=$(sha256_file "$ref_o")
  if cmp -s "$ref_o" "$lean_o"; then
    eq=true
  else
    eq=false
  fi
  echo "[c-binary] $label byte-identical: $eq (ref=$rsha, lean=$lsha)"
  if [ "$eq" != "true" ] && command -v objdump >/dev/null 2>&1; then
    objdump -d "$ref_o" > "${ref_o}.asm" || true
    objdump -d "$lean_o" > "${lean_o}.asm" || true
    diff -u "${ref_o}.asm" "${lean_o}.asm" | head -n 60 || true
  fi
  LAST_LSHA=$lsha
  LAST_RSHA=$rsha
  LAST_EQ=$eq
}

run_c_binary() {
  cc_cmd=$(pick_cc)
  target=$(python3 -IB -c 'import sys, tomllib; print(tomllib.load(open(sys.argv[1], "rb"))["arch"])' "$ROOT/profiles/curl-debian.toml")
  [ -n "$target" ] || target="x86_64-unknown-linux-gnu"
  version=$($cc_cmd --version | head -n 1)

  mkdir -p "$BUILD"
  work=$(mktemp -d "$BUILD/c-XXXXXX")
  lean_dir="$work/lean"
  mkdir -p "$lean_dir" "$work/ref" "$work/obj/ref/zlib" "$work/obj/ref/libpsl"

  run_lean_exe emit-c "$lean_dir"

  zlib_ref=$(ensure_upstream zlib "$work/ref")
  psl_ref=$(ensure_upstream libpsl "$work/ref")

  all_eq=true

  zlib_cflags="-O3 -std=gnu17 -g0 -DNDEBUG -ffunction-sections -fPIC -D_LARGEFILE64_SOURCE=1 -DHAVE_HIDDEN"
  check_c_tu "$cc_cmd" "$target" "$zlib_cflags" \
    "$lean_dir/zlib/zutil.c" "$lean_dir/zlib" \
    "$zlib_ref/zutil.c" "$zlib_ref" \
    "$lean_dir/zlib/zutil.o" "$work/obj/ref/zlib/zutil.o" "zlib/zutil.o"
  zutil_eq=$LAST_EQ; zutil_r=$LAST_RSHA; zutil_l=$LAST_LSHA
  [ "$zutil_eq" = "true" ] || all_eq=false

  check_c_tu "$cc_cmd" "$target" "$zlib_cflags" \
    "$lean_dir/zlib/adler32.c" "$lean_dir/zlib" \
    "$zlib_ref/adler32.c" "$zlib_ref" \
    "$lean_dir/zlib/adler32.o" "$work/obj/ref/zlib/adler32.o" "zlib/adler32.o"
  adler_eq=$LAST_EQ; adler_r=$LAST_RSHA; adler_l=$LAST_LSHA
  [ "$adler_eq" = "true" ] || all_eq=false

  psl_cflags="-O3 -std=gnu17 -g0 -DNDEBUG -fPIC"
  check_c_tu "$cc_cmd" "$target" "$psl_cflags" \
    "$lean_dir/libpsl/lookup_string_in_fixed_set.c" "$lean_dir/libpsl" \
    "$psl_ref/src/lookup_string_in_fixed_set.c" "$psl_ref/src" \
    "$lean_dir/libpsl/lookup_string_in_fixed_set.o" "$work/obj/ref/libpsl/lookup_string_in_fixed_set.o" \
    "libpsl/lookup_string_in_fixed_set.o"
  psl_lookup_eq=$LAST_EQ; psl_lookup_r=$LAST_RSHA; psl_lookup_l=$LAST_LSHA
  [ "$psl_lookup_eq" = "true" ] || all_eq=false

  cat > "$work/report.json" <<EOF
{
  "compiler": "$version",
  "target": "$target",
  "objects": {
    "zlib/zutil.o": {
      "equal": $zutil_eq,
      "reference_sha256": "$zutil_r",
      "lean_sha256": "$zutil_l"
    },
    "zlib/adler32.o": {
      "equal": $adler_eq,
      "reference_sha256": "$adler_r",
      "lean_sha256": "$adler_l"
    },
    "libpsl/lookup_string_in_fixed_set.o": {
      "equal": $psl_lookup_eq,
      "reference_sha256": "$psl_lookup_r",
      "lean_sha256": "$psl_lookup_l"
    }
  },
  "all_equal": $all_eq
}
EOF

  echo "$work/report.json"
  [ "$all_eq" = "true" ]
}

case "${1:-}" in
  asm-binary) shift; run_asm_binary "$@" ;;
  c-binary) shift; run_c_binary "$@" ;;
  fetch) shift; run_fetch "$@" ;;
  *) echo "usage: $0 (asm-binary|c-binary|fetch)" >&2; exit 2 ;;
esac
