#!/bin/sh
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)
BUILD="$ROOT/build"
UPSTREAM="$BUILD/upstream"
CONFIG="$ROOT/lakefile.toml"

# One string value of a table of lakefile.toml: `toml_get upstream.zlib commit`.
toml_get() {
  awk -v sec="$1" -v key="$2" '
    /^[[:space:]]*\[/ { cur = $0; sub(/^[[:space:]]*\[+/, "", cur); sub(/\].*/, "", cur); next }
    cur == sec && match($0, "^[[:space:]]*" key "[[:space:]]*=[[:space:]]*\"") {
      v = substr($0, RSTART + RLENGTH); sub(/".*/, "", v); print v; exit
    }' "$CONFIG"
}

# The strings of a one-line array of a table of lakefile.toml, one per line.
toml_list() {
  awk -v sec="$1" -v key="$2" '
    /^[[:space:]]*\[/ { cur = $0; sub(/^[[:space:]]*\[+/, "", cur); sub(/\].*/, "", cur); next }
    cur == sec && match($0, "^[[:space:]]*" key "[[:space:]]*=[[:space:]]*\\[") {
      v = substr($0, RSTART + RLENGTH); sub(/\].*/, "", v)
      while (match(v, /"[^"]*"/)) { print substr(v, RSTART + 1, RLENGTH - 2); v = substr(v, RSTART + RLENGTH) }
      exit
    }' "$CONFIG"
}

# One value of the `[pins]` table (tools).
pin() {
  toml_get pins "$1"
}

# One value of the `[upstream.<name>]` table (a library), or a failure if it is missing.
upstream() {
  v=$(toml_get "upstream.$1" "$2")
  [ -n "$v" ] || { echo "Missing $2 in lakefile.toml [upstream.$1]" >&2; exit 1; }
  printf '%s\n' "$v"
}

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

# The pinned commit of the library `[upstream.<name>]`, fetched once into build/upstream/<name>
# and checked out there, with the table's `patch` applied if it has one. Prints the tree's path.
fetch_upstream() {
  name=$1
  dir="$UPSTREAM/$name"
  url=$(upstream "$name" url)
  commit=$(upstream "$name" commit)
  patch=$(toml_get "upstream.$name" patch)
  if ! git -C "$dir" cat-file -e "$commit^{commit}" 2>/dev/null; then
    mkdir -p "$dir"
    git -C "$dir" init -q
    git -C "$dir" fetch -q --depth 1 "$url" "$commit"
  fi
  git -C "$dir" -c advice.detachedHead=false checkout -q -f "$commit"
  git -C "$dir" clean -q -f -d -x
  [ -z "$patch" ] || git -C "$dir" apply --whitespace=nowarn "$ROOT/$patch"
  printf '%s\n' "$dir"
}

materialize_reference() {
  dest=$1
  configure=$2
  pin=$(upstream zlib commit)
  stage=$(fetch_upstream zlib)

  paths=$(git -C "$stage" ls-tree --name-only "$pin" | awk '
    /\.c$/ || /\.h$/ { print; next }
    '"$configure"' == 1 && ($0 == "configure" || $0 == "Makefile.in" || $0 == "zconf.h.in" || $0 == "zlib.pc.in" || $0 == "zlib.map") { print }
  ')
  [ -n "$paths" ] || { echo "No library sources found at pinned zlib commit $pin" >&2; exit 1; }

  mkdir -p "$dest"
  if [ -d "$dest" ]; then
    for existing in "$dest"/*; do
      [ -e "$existing" ] || continue
      base=$(basename "$existing")
      if ! printf '%s\n' "$paths" | grep -qxF "$base"; then
        echo "Unexpected file in reference destination $dest: $base" >&2
        exit 1
      fi
    done
  fi
  printf '%s\n' "$paths" | while IFS= read -r name; do
    cp "$stage/$name" "$dest/$name"
  done
  [ "$configure" != "1" ] || chmod 755 "$dest/configure"
}

run_reference() {
  configure=0
  dest="$BUILD/reference"
  while [ $# -gt 0 ]; do
    case "$1" in
      --configure) configure=1 ;;
      *) dest=$1 ;;
    esac
    shift
  done
  materialize_reference "$dest" "$configure"
}

# Run a project's tool (`lake exe <project> …`), building it first. Needs the project's code and
# statement, not its proof.
run_lean_exe() {
  (
    project=$1; shift
    cd "$ROOT"
    PATH="${HOME}/.elan/bin:${PATH}"
    export PATH LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
    lake build --wfail "$project" >&2
    exec lake exe "$project" "$@"
  )
}

# The flags every project is compared under, unless it has a build recipe of its own (zlib takes
# them from its configure script).
default_flags() {
  echo "-O3 -std=$(pin clang-standard) -g0 -DNDEBUG -ffunction-sections"
}

# The system Clang, not the one bundled with the Lean toolchain.
default_clang() {
  case "$(command -v clang 2>/dev/null || true)" in
    *lean-*) [ -x /usr/bin/clang ] && echo /usr/bin/clang || echo clang ;;
    *) echo clang ;;
  esac
}

# A project whose reference C files are kept in the repository, in lean/projects/<Name>/upstream:
# compile each of them and the C printed from the Lean sources with the same flags, and compare
# the object files.
run_binary_local() {
  project=$1
  name=$(printf '%s' "$project" | awk '{ print toupper(substr($0, 1, 1)) substr($0, 2) }')
  ref="$ROOT/lean/projects/$name/upstream"
  [ -d "$ref" ] || { echo "No reference sources for project $project: $ref" >&2; exit 1; }
  cc_cmd=${CC:-$(default_clang)}
  flags=$(default_flags)
  mkdir -p "$BUILD"
  work=$(mktemp -d "$BUILD/$project-XXXXXX")
  mkdir "$work/reference"
  run_lean_exe "$project" emit "$work/lean"
  total=0
  equal=0
  for src in "$ref"/*.c; do
    base=$(basename "$src" .c)
    total=$((total + 1))
    $cc_cmd $flags -c "$src" -o "$work/reference/$base.o"
    (cd "$work/lean" && $cc_cmd $flags -c "$base.c" -o "$base.o")
    if cmp -s "$work/reference/$base.o" "$work/lean/$base.o"; then
      equal=$((equal + 1))
    else
      echo "  DIFF $base.o"
    fi
  done
  echo "[$project] $equal/$total objects byte-identical"
  [ "$total" -gt 0 ] && [ "$equal" = "$total" ]
}

# A project covering some files of a library `[upstream.<name>]` (its `files`): fetch the pinned
# commit and compile each covered file of the upstream tree and of the C printed from the Lean
# sources with the same flags, from the root of each tree under the same relative path, and
# compare the object files.
run_binary_upstream() {
  project=$1
  files=$(toml_list "upstream.$project" files)
  flags=$(default_flags)
  [ -n "$files" ] || { echo "Missing files in lakefile.toml [upstream.$project]" >&2; exit 1; }
  tree=$(fetch_upstream "$project")
  cc_cmd=${CC:-$(default_clang)}
  mkdir -p "$BUILD"
  work=$(mktemp -d "$BUILD/$project-XXXXXX")
  run_lean_exe "$project" emit "$work/lean"
  mkdir -p "$work/objects/reference" "$work/objects/lean"
  total=0
  equal=0
  while IFS= read -r file; do
    total=$((total + 1))
    obj=$(printf '%s' "$file" | tr '/' '_')
    obj="${obj%.c}.o"
    # The flags are split into words on purpose.
    (cd "$tree" && $cc_cmd $flags -c "$file" -o "$work/objects/reference/$obj")
    (cd "$work/lean" && $cc_cmd $flags -c "$file" -o "$work/objects/lean/$obj")
    if cmp -s "$work/objects/reference/$obj" "$work/objects/lean/$obj"; then
      equal=$((equal + 1))
    else
      echo "  DIFF $file"
    fi
  done <<EOF
$files
EOF
  echo "[$project] $equal/$total objects byte-identical"
  [ "$total" -gt 0 ] && [ "$equal" = "$total" ]
}

run_binary() {
  if [ "${1:-}" = "--project" ] && [ "${2:-}" != "zlib" ]; then
    if [ -n "$(toml_get "upstream.$2" commit)" ]; then
      run_binary_upstream "$2"
    else
      run_binary_local "$2"
    fi
    return
  fi
  [ "${1:-}" != "--project" ] || shift 2
  pinned=0
  compcert=0
  lean_dir=""
  abi_check_dir=""
  out_dir=""

  while [ $# -gt 0 ]; do
    case "$1" in
      --pinned) pinned=1 ;;
      --compcert) compcert=1 ;;
      --lean-dir) shift; lean_dir=$1 ;;
      --abi-check-dir) shift; abi_check_dir=$1 ;;
      --output) shift; out_dir=$1 ;;
      *) echo "Unknown option: $1" >&2; exit 2 ;;
    esac
    shift
  done

  if [ "$compcert" = "1" ] && [ "$pinned" = "1" ]; then
    echo "--pinned cannot be combined with --compcert" >&2
    exit 2
  fi

  sysname=$(uname -s)
  clang_ver=$(pin clang-version)
  clang_target=$(pin clang-target)
  clang_std=$(pin clang-standard)

  if [ "$compcert" = "1" ]; then
    cc_cmd=${CC:-ccomp}
    ar_cmd=${AR:-ar}
    ranlib_cmd=${RANLIB:-"ranlib -D"}
    compiler_kind="compcert"
    target="$(uname -m)-unknown-linux-gnu"
    base_cflags="-O -DNDEBUG -fstruct-passing -fbitfields -D_POSIX_C_SOURCE=200809L"
    ar_flags="rcsD"
    version=$( ($cc_cmd -version 2>/dev/null || $cc_cmd --version 2>/dev/null) | head -n 1 | tr '"' "'" )
  else
    compiler_kind="clang"
    if [ "$sysname" = "Darwin" ]; then
      [ "$pinned" != "1" ] || { echo "--pinned Linux audit must run on x86_64-linux-gnu" >&2; exit 1; }
      cc_cmd=${CC:-"/usr/bin/clang --target=x86_64-apple-darwin"}
      ar_cmd=${AR:-/usr/bin/ar}
      ranlib_cmd=${RANLIB:-/usr/bin/ranlib}
      base_cflags="-O3 -std=$clang_std -g0 -DNDEBUG -ffunction-sections -fno-ident"
      export ZERO_AR_DATE=1
    else
      cc_cmd=${CC:-$(default_clang)}
      ar_cmd=${AR:-llvm-ar}
      ranlib_cmd=${RANLIB:-llvm-ranlib}
      base_cflags="-O3 -std=$clang_std -g0 -DNDEBUG -ffunction-sections"
    fi
    version=$($cc_cmd --version | head -n 1)
    if [ "$pinned" = "1" ]; then
      [ "$version" = "$clang_ver" ] || { echo "expected $clang_ver, found $version" >&2; exit 1; }
      case " $cc_cmd " in
        *" --target="*) ;;
        *) cc_cmd="$cc_cmd --target=$clang_target" ;;
      esac
    fi
    target=$($cc_cmd -dumpmachine)
    if [ "$pinned" = "1" ]; then
      [ "$target" = "$clang_target" ] || { echo "expected $clang_target, found $target" >&2; exit 1; }
    fi
    ar_flags="rcsD"
  fi

  if [ -n "$out_dir" ]; then
    mkdir -p "$out_dir"
    work=$(CDPATH= cd -- "$out_dir" && pwd)
  else
    mkdir -p "$BUILD"
    work=$(mktemp -d "$BUILD/archive-XXXXXX")
  fi

  lean_work="$work/lean"
  ref_work="$work/reference"
  if [ -n "$lean_dir" ]; then
    cp -R "$lean_dir" "$lean_work"
  else
    run_lean_exe zlib emit "$lean_work"
  fi

  materialize_reference "$ref_work" 1
  (
    cd "$ref_work"
    export CC="$cc_cmd" AR="$ar_cmd" RANLIB="$ranlib_cmd" ARFLAGS="$ar_flags" SOURCE_DATE_EPOCH=0 CFLAGS="$base_cflags"
    if [ "$compcert" != "1" ] && [ "$sysname" != "Darwin" ]; then
      export CHOST="$target"
    fi
    ./configure --static >/dev/null
  )

  flags=$(
    cd "$ref_work"
    export CC="$cc_cmd" AR="$ar_cmd" RANLIB="$ranlib_cmd" ARFLAGS="$ar_flags" SOURCE_DATE_EPOCH=0 CFLAGS="$base_cflags"
    printf 'abi-flags:\n\t@echo $(CFLAGS)\n' | make -s -f Makefile -f - abi-flags
  )

  if [ "$compcert" != "1" ] && { [ -n "$abi_check_dir" ] || [ -z "$lean_dir" ]; }; then
    abi_work="$work/abi"
    if [ -n "$abi_check_dir" ]; then
      cp -R "$abi_check_dir" "$abi_work"
    else
      run_lean_exe zlib emit-abi-check "$abi_work" >/dev/null
    fi
    awk '/^struct static_tree_desc_s[[:space:]]*\{/,/^\};/' "$ref_work/trees.c" > "$abi_work/ref_static_tree_desc.h"
    $cc_cmd $flags -I "$ref_work" -I "$abi_work" -fsyntax-only "$abi_work/abi_check_ref_deflate.c"
    $cc_cmd $flags -I "$ref_work" -fsyntax-only "$abi_work/abi_check_ref_inflate.c"
    $cc_cmd $flags -I "$ref_work" -fsyntax-only "$abi_work/abi_check_ref_gz.c"
    $cc_cmd $flags -I "$lean_work" -fsyntax-only "$abi_work/abi_check_lean.c"
    echo "ABI structs OK: 10/10 structs, 163 fields verified"
  fi

  (
    cd "$ref_work"
    export CC="$cc_cmd" AR="$ar_cmd" RANLIB="$ranlib_cmd" ARFLAGS="$ar_flags" SOURCE_DATE_EPOCH=0 CFLAGS="$base_cflags"
    make -s libz.a
  )

  expected=$($ar_cmd t "$ref_work/libz.a" | awk '!/^__\.SYMDEF/')
  [ -n "$expected" ] || { echo "Empty reference archive" >&2; exit 1; }

  compile_errs=0
  compile_err_log=""
  for src_path in "$lean_work"/*.c; do
    [ -f "$src_path" ] || continue
    src=$(basename "$src_path")
    if err=$(cd "$lean_work" && $cc_cmd $flags -c "$src" -o "${src%.c}.o" 2>&1); then
      :
    else
      compile_errs=$((compile_errs + 1))
      clean_err=$(printf '%s' "$err" | head -n 5 | tr '\n\r"' ';  ')
      compile_err_log="${compile_err_log}  COMPILE ERROR ${src}: ${clean_err}
"
    fi
  done

  total=0
  eq_count=0
  missing_count=0
  obj_json=""
  diffs=""
  for m in $expected; do
    total=$((total + 1))
    ref_o="$ref_work/$m"
    lean_o="$lean_work/$m"
    rsha=$(sha256_file "$ref_o")
    if [ ! -f "$lean_o" ]; then
      missing_count=$((missing_count + 1))
      is_eq=false
      lsha=""
      rlen=$(wc -c < "$ref_o" | tr -d ' ')
      diffs="${diffs}  MISSING $m: reference=${rlen} bytes
"
    else
      lsha=$(sha256_file "$lean_o")
      if cmp -s "$ref_o" "$lean_o"; then
        is_eq=true
        eq_count=$((eq_count + 1))
      else
        is_eq=false
        rlen=$(wc -c < "$ref_o" | tr -d ' ')
        llen=$(wc -c < "$lean_o" | tr -d ' ')
        diffs="${diffs}  DIFF $m: reference=${rlen} bytes, lean=${llen} bytes
"
      fi
    fi
    [ -z "$obj_json" ] || obj_json="${obj_json},"
    obj_json="${obj_json}
    \"$m\": {\"equal\": $is_eq, \"reference_sha256\": \"$rsha\", \"lean_sha256\": \"$lsha\"}"
  done

  arch_eq=false
  lean_arch_sha=""
  if [ "$compile_errs" = "0" ] && [ "$missing_count" = "0" ]; then
    (
      cd "$lean_work"
      if [ "$sysname" = "Darwin" ]; then
        $ar_cmd rcs libz.a $expected
        $ranlib_cmd libz.a
      else
        $ar_cmd rcsD libz.a $expected
        $ranlib_cmd libz.a
      fi
    )
    if [ "$eq_count" = "$total" ] && cmp -s "$ref_work/libz.a" "$lean_work/libz.a"; then
      arch_eq=true
    fi
    lean_arch_sha=$(sha256_file "$lean_work/libz.a")
  fi
  ref_arch_sha=$(sha256_file "$ref_work/libz.a")

  cat > "$work/report.json" <<EOF
{
  "compiler_kind": "$compiler_kind",
  "pinned": $([ "$pinned" = "1" ] && echo true || echo false),
  "zlib": "$(upstream zlib commit)",
  "target": "$target",
  "compiler": "$version",
  "reference_sha256": "$ref_arch_sha",
  "lean_sha256": "$lean_arch_sha",
  "compile_errors": $compile_errs,
  "missing": $missing_count,
  "objects": {$obj_json
  },
  "archive_equal": $arch_eq
}
EOF

  echo "[$compiler_kind] $eq_count/$total objects byte-identical; archive equal: $arch_eq"
  [ -z "$compile_err_log" ] || printf '%s' "$compile_err_log"
  [ -z "$diffs" ] || printf '%s' "$diffs"
  if [ -n "$diffs" ] && command -v objdump >/dev/null 2>&1; then
    for m in $expected; do
      if [ -f "$lean_work/$m" ] && ! cmp -s "$ref_work/$m" "$lean_work/$m"; then
        echo "  --- objdump diff: $m ---"
        if objdump -d "$ref_work/$m" > "$work/ref.asm" 2>/dev/null &&
           objdump -d "$lean_work/$m" > "$work/lean.asm" 2>/dev/null; then
          diff -u "$work/ref.asm" "$work/lean.asm" | head -n 60 || true
        fi
      fi
    done
  fi
  echo "$work/report.json"
  [ "$arch_eq" = "true" ] || return 1
  if [ "$pinned" = 1 ] && [ -z "$lean_dir" ]; then
    run_lean_exe zlib emit-clients "$work/clients"
    run_lean_exe zlib emit-client-abi "$work/abi"
    for unit in abi_zip.c abi_unzip.c; do
      $cc_cmd $flags -I "$UPSTREAM/zlib" -fsyntax-only "$work/abi/$unit"
      $cc_cmd $flags -I "$work/clients" -I "$ref_work" -fsyntax-only "$work/abi/$unit"
    done
    run_lean_exe zlib client-functions > "$work/client-functions.tsv"
    python3 "$ROOT/scripts/check-zlib-clients.py" "$UPSTREAM/zlib" "$work/clients" \
      "$work/client-functions.tsv" "$work/client-objects" --cc "$cc_cmd" --std "$clang_std"
    run_lean_exe zlib emit-zran-test "$work/zran-test"
    # Both source paths retain the basename Clang writes into the ELF file symbol.
    $cc_cmd $flags -Werror=format -DTEST -I"$UPSTREAM/zlib" -c "$UPSTREAM/zlib/examples/zran.c" -o "$work/zran-test/reference.o"
    $cc_cmd $flags -Werror=format -c "$work/zran-test/examples/zran.c" -o "$work/zran-test/emitted.o"
    cmp "$work/zran-test/reference.o" "$work/zran-test/emitted.o"
    echo "[zran -DTEST] byte-identical object"
  fi
}

# Export the complete example and client trees from the patched pin. Keep source, headers,
# build descriptions, notices and test data together, including the non-C Linux bindings.
client_reference() (
  stage=$1
  dest=$2
  mkdir -p "$dest"
  manifest=$(mktemp "$BUILD/zlib-client-files-XXXXXX")
  trap 'rm -f "$manifest"' EXIT
  git -C "$stage" ls-files --cached --others --exclude-standard -- examples test contrib | awk '
      /^contrib\/(crc32vx|dotzlib|testzlib|vstudio|zlib1-dll)\// { next }
      /^contrib\/minizip\/iowin32\.[ch]$/ { next }
      { print }
  ' > "$manifest"
  # A repeated export must contain only the current pin's files. Preserve unrelated user files.
  (cd "$dest" && find . ! -type d -print) | awk '
    NR == FNR { expected["./" $0] = 1; next }
    !($0 in expected) && $0 != "./client-files" && $0 != "./pinned-clients.tar" {
      print "Unexpected file in client reference destination: " $0 > "/dev/stderr"; failed = 1
    }
    END { exit failed }
  ' "$manifest" -
  cp "$manifest" "$dest/client-files"
  (cd "$stage" && tar -cf "$dest/pinned-clients.tar" -T "$manifest")
  tar -xf "$dest/pinned-clients.tar" -C "$dest"
)

# Build the pinned MiniZip clients against the archive compiled from the Lean translation.
run_zlib_clients() {
  mkdir -p "$BUILD"
  work=$(mktemp -d "$BUILD/zlib-clients-XXXXXX")
  stage=$(fetch_upstream zlib)
  client_reference "$stage" "$work"
  cp "$stage/zlib.h" "$stage/zconf.h" "$work/"
  run_lean_exe zlib emit "$work/emitted"
  cc_cmd=${CC:-$(default_clang)}
  flags=$(default_flags)
  for src in "$work"/emitted/*.c; do
    $cc_cmd $flags -c "$src" -o "${src%.c}.o"
  done
  ${AR:-ar} rcs "$work/libz.a" "$work"/emitted/*.o
  run_lean_exe zlib emit-clients "$work/clients"
  $cc_cmd -std=c99 -Wall -Wextra -Werror -I"$work/emitted" \
    "$work/clients/segmented-header.c" "$work/libz.a" -o "$work/segmented-header"
  "$work/segmented-header"
  # The translated MiniZip units use the pinned x86-64 glibc layout.
  if [ "$(uname -s)-$(uname -m)" = Linux-x86_64 ] && getconf GNU_LIBC_VERSION >/dev/null 2>&1; then
    (
      cd "$work"
      $cc_cmd $flags -I. clients/test/example.c libz.a -o example
      ./example
      $cc_cmd $flags -I. clients/examples/zpipe.c libz.a -o zpipe
      ./zpipe < examples/README.examples > example.z
      ./zpipe -d < example.z > example.out
      cmp examples/README.examples example.out
      $cc_cmd $flags clients/contrib/blast/blast.c clients/contrib/blast/blast-test.c -o blast-test
      ./blast-test < contrib/blast/test/test.pk > blast.out
      cmp contrib/blast/test/test.txt blast.out
      $cc_cmd $flags clients/contrib/puff/puff.c clients/contrib/puff/pufftest.c -o puff-test
      ./puff-test < contrib/puff/zeros.raw
      # Positive CLI paths for the translated Unix examples, using pinned input files.
      $cc_cmd $flags -I. clients/test/minigzip.c libz.a -o minigzip
      for client in gun gzjoin gzappend gznorm fitblk; do
        $cc_cmd $flags -I. "clients/examples/$client.c" libz.a -o "$client"
      done
      $cc_cmd $flags clients/examples/enough.c -o enough

      # Open, append and close the log each time, including an empty initial write.
      cat > gzlog-client.c <<'EOF'
#include <string.h>
#include "gzlog.h"

int main(int argc, char **argv) {
    if (argc != 3)
        return 1;
    gzlog *log = gzlog_open(argv[1]);
    if (log == NULL)
        return 1;
    int status = gzlog_write(log, argv[2], strlen(argv[2]));
    return gzlog_close(log) != 0 || status != 0;
}
EOF
      $cc_cmd $flags -Iexamples clients/examples/gzlog.c gzlog-client.c libz.a -o gzlog-client
      : > gzlog.expected
      for message in '' 'first entry' 'second entry'; do
        ./gzlog-client append-log "$message"
        printf '%s' "$message" >> gzlog.expected
        gzip -cd append-log.gz > gzlog.out
        cmp gzlog.expected gzlog.out
      done

      ./minigzip -c < examples/README.examples > minigzip.gz
      run_lean_exe zlib emit-zran-test "$work/zran-test"
      $cc_cmd $flags zran-test/examples/zran.c libz.a -o zran-test-client
      ./zran-test-client minigzip.gz 0 > zran.out
      cmp examples/README.examples zran.out
      ./minigzip -d -c < minigzip.gz > minigzip.out
      cmp examples/README.examples minigzip.out

      cp minigzip.gz gun-input.gz
      ./gun gun-input.gz
      test ! -e gun-input.gz
      cmp examples/README.examples gun-input

      ./gzjoin minigzip.gz minigzip.gz > joined.gz
      ./minigzip -d -c < joined.gz > joined.out
      cat examples/README.examples examples/README.examples > joined.expected
      cmp joined.expected joined.out

      # This pinned input ends mid-byte, so gzappend reaches deflatePrime.
      cp minigzip.gz append.gz
      ./gzappend append.gz contrib/blast/test/test.txt
      ./minigzip -d -c < append.gz > append.out
      cat examples/README.examples contrib/blast/test/test.txt > append.expected
      cmp append.expected append.out

      cat minigzip.gz minigzip.gz > multi-member.gz
      ./gznorm < multi-member.gz > normalized.gz
      ./minigzip -d -c < normalized.gz > normalized.out
      cmp joined.expected normalized.out

      ./fitblk 256 < examples/README.examples > fitblk.z
      ./zpipe -d < fitblk.z > fitblk.out
      fitblk_len=$(wc -c < fitblk.out | tr -d ' ')
      test "$fitblk_len" -gt 0
      test "$(wc -c < fitblk.z | tr -d ' ')" -le 256
      head -c "$fitblk_len" examples/README.examples > fitblk.prefix
      cmp fitblk.prefix fitblk.out

      ./enough 8 4 4 > enough.out
      test -s enough.out
    )
    cp "$work"/clients/contrib/minizip/*.c "$work/contrib/minizip/"
  fi
  (
    cd "$work/contrib/minizip"
    # The source includes iowin32.h only on Win32. Build both CLI objects for the active target.
    $cc_cmd $flags -I../.. -c miniunz.c
    $cc_cmd $flags -I../.. -c minizip.c
    make -s -o miniunz.o -o minizip.o CC="$cc_cmd" CFLAGS="$flags" mztools.o test
  )
}

# Independent check of the final theorem and everything it depends on with con-leche
# (https://github.com/leanprover/con-leche), an external Lean checker with a machine-checked
# consistency proof, built from the commit pinned in lakefile.toml. Reads the .olean files
# produced by `make build`.
run_external() {
  project=${1:-zlib}
  pin=$(pin con-leche)
  [ -n "$pin" ] || { echo "Missing con-leche commit in lakefile.toml [pins]" >&2; exit 1; }
  dir="$BUILD/con-leche"
  PATH="${HOME}/.elan/bin:${PATH}"; export PATH
  if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)" != "$pin" ]; then
    rm -rf "$dir"; mkdir -p "$dir"
    git -C "$dir" init -q
    git -C "$dir" fetch -q --depth 1 https://github.com/leanprover/con-leche.git "$pin"
    git -C "$dir" checkout -q FETCH_HEAD
  fi
  (cd "$dir" && lake build con-leche >&2)
  cd "$ROOT"
  # "<proof root module> <theorem>", from the project's own tool.
  set -- $(run_lean_exe "$project" theorem)
  [ $# -eq 2 ] || { echo "$project has no proved theorem to check" >&2; exit 1; }
  exec "$dir/.lake/build/bin/con-leche" --olean --jobs="${JOBS:-4}" --progress=300s \
    --search-path="$(lake env printenv LEAN_PATH):$(lean --print-libdir)" \
    --constant="$2" "$1"
}

case "${1:-}" in
  client-reference)
    dest=${2:-"$BUILD/client-reference"}
    mkdir -p "$dest"
    dest=$(CDPATH= cd -- "$dest" && pwd)
    client_reference "$(fetch_upstream zlib)" "$dest"
    ;;
  zlib-clients) run_zlib_clients ;;
  reference) shift; run_reference "$@" ;;
  binary) shift; run_binary "$@" ;;
  external) shift; run_external "$@" ;;
  *) echo "usage: $0 client-reference [dest] | $0 zlib-clients | $0 reference [--configure] [dest] | $0 external [PROJECT] | $0 binary [--project NAME] [--pinned] [--compcert] [--lean-dir DIR] [--abi-check-dir DIR] [--output DIR]" >&2; exit 2 ;;
esac
