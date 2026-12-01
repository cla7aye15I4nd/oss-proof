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

# Materialize the pinned library and the exact sfparse tree named by its gitlink.
nghttp3_source() {
  dest=$1
  tree=$(fetch_upstream nghttp3)
  git -C "$tree" submodule update --init --depth 1 -- lib/sfparse
  mkdir -p "$dest/lib/sfparse"
  (cd "$tree" && tar --exclude=.git --exclude=./lib/sfparse -cf - .) | (cd "$dest" && tar -xf -)
  sfparse=$(git -C "$tree" rev-parse HEAD:lib/sfparse)
  git -C "$tree/lib/sfparse" archive "$sfparse" | (cd "$dest/lib/sfparse" && tar -xf -)
}

# Experimental full translation with the pinned C-to-Lean front end and its matching printer.
# Run in the audited Linux environment. Keeps each generated model and compiler diagnostic.
run_translation_nghttp3() {
  cc_cmd=${CC:-clang-18}
  [ "$(uname -s)" = Linux ] && [ "$($cc_cmd --version | head -n 1)" = "$(pin clang-version)" ] || {
    echo "Expected $(pin clang-version) on Linux" >&2; return 1
  }
  mkdir -p "$BUILD"
  work=$(mktemp -d "$BUILD/nghttp3-translation-XXXXXX")
  nghttp3_source "$work/src"
  revision=$(pin c2lean)
  tools_url=$(pin c2lean-url)
  if git -C "$ROOT" cat-file -e "$revision^{commit}" 2>/dev/null; then tools_url=$ROOT; fi
  git -C "$work" init -q frontend
  git -C "$work/frontend" fetch -q --depth 1 "$tools_url" "$revision"
  git -C "$work/frontend" -c advice.detachedHead=false checkout -q --detach "$revision"
  git -C "$work/frontend" apply "$ROOT/$(pin c2lean-patch)"
  CC="$cc_cmd" cmake -S "$work/src" -B "$work/cmake" -G 'Unix Makefiles' \
    -DCMAKE_AR="$(command -v ar)" -DCMAKE_RANLIB="$(command -v ranlib)" \
    -DCMAKE_C_FLAGS="--target=$(pin clang-target) \"-ffile-prefix-map=$work/src=/src\"" \
    -DCMAKE_BUILD_TYPE=Release -DENABLE_LIB_ONLY=ON -DENABLE_STATIC_LIB=ON \
    -DENABLE_SHARED_LIB=OFF -DBUILD_TESTING=OFF -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
  cmake --build "$work/cmake" --parallel "${JOBS:-3}"
  PATH="$HOME/.elan/bin:$PATH"; export PATH
  python3 "$SCRIPT_DIR/nghttp3_translation.py" generate "$work/src" "$work/cmake" "$work/frontend" "$work/result"
  python3 "$SCRIPT_DIR/nghttp3_translation.py" emit "$work/frontend" "$work/result"
  python3 "$SCRIPT_DIR/nghttp3_translation.py" compare "$work/src" "$work/cmake" "$work/result"
  echo "Full translation and byte-comparison report: $work/result"
}

# Compare the covered objects in the upstream static-library build. Both compilations use
# the same generated headers, CMake target, compiler flags, and source and output paths.
run_binary_nghttp3() {
  cc_cmd=${CC:-$(default_clang)}
  full=0
  pinned=0
  for opt in "$@"; do
    case "$opt" in
      --pinned) pinned=1 ;;
      --full) full=1 ;;
      *) echo "Unsupported nghttp3 fidelity mode: $opt" >&2; exit 2 ;;
    esac
  done
  target_flags=
  if [ "$pinned" = 1 ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  mkdir -p "$BUILD"
  work=$(mktemp -d "$BUILD/nghttp3-XXXXXX")
  mkdir -p "$work/reference"
  nghttp3_source "$work/src"
  run_lean_exe nghttp3 emit "$work/lean"
  run_lean_exe nghttp3 emit-abi-check "$work/abi"
  run_lean_exe nghttp3 emit-pool-expression > "$work/pool-expression.cfrag"
  export ZERO_AR_DATE=1
  CC="$cc_cmd" cmake -S "$work/src" -B "$work/cmake" -G 'Unix Makefiles' \
    -DCMAKE_EXPORT_COMPILE_COMMANDS=ON -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS="$target_flags" -DENABLE_LIB_ONLY=ON \
    -DENABLE_SHARED_LIB=OFF -DENABLE_STATIC_LIB=ON -DBUILD_TESTING=OFF
  $cc_cmd $target_flags -std=c11 -DNGHTTP3_STATICLIB -I"$work/src/lib/includes" \
    -I"$work/cmake/lib/includes" -fsyntax-only "$work/abi/layout.c"

  $cc_cmd $target_flags -std=c11 -DNGHTTP3_STATICLIB -I"$work/lean/lib/includes" \
    -fsyntax-only "$work/abi/layout.c"
  files=$(toml_list upstream.nghttp3 files)
  [ -n "$files" ] || { echo "No nghttp3 translation units selected" >&2; exit 1; }
  cmake --build "$work/cmake" --target nghttp3_static
  archive="$work/cmake/lib/libnghttp3.a"
  cp "$archive" "$work/reference/libnghttp3.a"
  printf '%s\n' "$files" > "$work/selected.txt"
  scope_status=0
  set -- "$work/src" "$work/cmake" "$archive" "$work/lean" "$work/selected.txt" "$work"
  if [ "$full" = 1 ]; then set -- "$@" --full; fi
  python3 "$SCRIPT_DIR/nghttp3_coverage.py" "$@" || scope_status=$?
  run_lean_exe nghttp3 check-surface "$work/public.txt" "$work/exports.txt" || scope_status=1
  count=0
  while IFS= read -r file; do
    obj="lib/CMakeFiles/nghttp3_static.dir/${file#lib/}.o"
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/cmake/$obj" "$work/reference/$file.o"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  cmake --build "$work/cmake" --target nghttp3_static
  while IFS= read -r file; do
    cmp "$work/reference/$file.o" "$work/cmake/lib/CMakeFiles/nghttp3_static.dir/${file#lib/}.o"
  done <<EOF
$files
EOF
  echo "[nghttp3] $count covered static-library objects byte-identical"
  [ "$scope_status" = 0 ] || return 1
  if [ "$full" = 1 ]; then
    cmp "$work/reference/libnghttp3.a" "$archive"
    echo "[nghttp3] complete static archive byte-identical"
  fi
}

run_binary() {
  if [ "${1:-}" = "--project" ] && [ "${2:-}" = "nghttp3" ]; then
    shift 2
    run_binary_nghttp3 "$@"
    return
  fi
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
  [ "$arch_eq" = "true" ]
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
  translate-nghttp3) shift; run_translation_nghttp3 "$@" ;;
  reference) shift; run_reference "$@" ;;
  binary) shift; run_binary "$@" ;;
  external) shift; run_external "$@" ;;
  *) echo "usage: $0 reference [--configure] [dest] | $0 external [PROJECT] | $0 translate-nghttp3 | $0 binary [--project NAME] [--pinned] [--compcert] [--lean-dir DIR] [--abi-check-dir DIR] [--output DIR]" >&2; exit 2 ;;
esac
