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

run_oss_proof() {
  cargo_bin=${CARGO:-$(command -v cargo 2>/dev/null || echo "$HOME/.cargo/bin/cargo")}
  "$cargo_bin" build --release --quiet --manifest-path "$ROOT/tools/Cargo.toml"
  "$ROOT/tools/target/release/oss-proof" "$@"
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
  dir=${2:-"$UPSTREAM/$name"}
  url=$(upstream "$name" url)
  commit=$(upstream "$name" commit)
  patch=$(toml_get "upstream.$name" patch)
  if ! git -C "$dir" cat-file -e "$commit^{commit}" 2>/dev/null; then
    mkdir -p "$dir"
    git -C "$dir" init -q
    if [ "$dir" != "$UPSTREAM/$name" ] && git -C "$UPSTREAM/$name" cat-file -e "$commit^{commit}" 2>/dev/null; then
      git -C "$dir" fetch -q --depth 1 "$UPSTREAM/$name" "$commit"
    else
      fetched=0
      for src_url in "$url" $(toml_list "upstream.$name" mirrors); do
        if git -C "$dir" fetch -q --depth 1 "$src_url" "$commit" 2>/dev/null; then
          fetched=1
          break
        fi
      done
      [ "$fetched" = "1" ] || { echo "Failed to fetch $name commit $commit from $url" >&2; exit 1; }
    fi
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
  flags=$base_cflags
  mkdir -p "$work/reference"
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
  flags=$base_cflags
  [ -n "$files" ] || { echo "Missing files in lakefile.toml [upstream.$project]" >&2; exit 1; }
  tree=$(fetch_upstream "$project")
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

# Compare only Lean-emitted inputs with objects from the real upstream archives.
# decoder/full additionally require coverage of every archive member in that build.
run_compression_binary() {
  project=$1
  shift
  scope=covered
  cc=${CC:-$(default_clang)}
  target=""
  for arg do
    case "$arg" in
      decoder|full|covered) scope=$arg ;;
      --pinned)
        version=$("$cc" --version | head -n 1)
        target=$(pin clang-target)
        [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] &&
          [ "$("$cc" --target="$target" -dumpmachine)" = "$target" ] ||
          { echo "expected $(pin clang-version) targeting $target on Linux, found $version" >&2; exit 1; } ;;
      *) echo "unknown compression build option: $arg" >&2; exit 2 ;;
    esac
  done
  tree=$(fetch_upstream "$project")
  work=$(mktemp -d "$BUILD/$project-XXXXXX")
  run_lean_exe "$project" emit "$work/lean"
  files=$(toml_list "upstream.$project" files)
  # Paths come from the pinned file list and contain no whitespace.
  run_oss_proof compression-objects "$project" "$scope" "$tree" "$work" "$cc" $files ${target:+--target="$target"}
}

# Compare the covered objects of libunistring in the upstream static-library build.
run_binary_libunistring() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported libunistring fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream libunistring)
  gnulib_rev=$(toml_get translation.libunistring.bootstrap-checkouts commit)
  [ -n "$gnulib_rev" ] || { echo "Missing gnulib commit in lakefile.toml [translation.libunistring.bootstrap-checkouts]" >&2; exit 1; }
  gnulib_dir="$UPSTREAM/gnulib"
  if ! git -C "$gnulib_dir" cat-file -e "$gnulib_rev^{commit}" 2>/dev/null; then
    mkdir -p "$gnulib_dir"
    git -C "$gnulib_dir" init -q
    gnulib_url=$(toml_get translation.libunistring.bootstrap-checkouts url)
    fetched=0
    for src_url in "$gnulib_url" $(toml_list translation.libunistring.bootstrap-checkouts mirrors); do
      if git -C "$gnulib_dir" fetch -q --depth 1 "$src_url" "$gnulib_rev" 2>/dev/null; then
        fetched=1
        break
      fi
    done
    [ "$fetched" = "1" ] || { echo "Failed to fetch gnulib commit $gnulib_rev" >&2; exit 1; }
  fi
  git -C "$gnulib_dir" -c advice.detachedHead=false checkout -q -f "$gnulib_rev"
  git -C "$gnulib_dir" clean -q -f -d -x

  work=$(mktemp -d "$BUILD/libunistring-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe libunistring emit "$work/lean"
  (
    cd "$work/src"
    export SOURCE_DATE_EPOCH=0
    GNULIB_SRCDIR="$gnulib_dir" ./autogen.sh >/dev/null 2>&1
    CC="$cc_cmd" CFLAGS="-O2 $target_flags" ./configure --enable-static --disable-shared >/dev/null 2>&1
    make -s -j4 -C lib >/dev/null
  )

  files=$(toml_list upstream.libunistring files)
  [ -n "$files" ] || { echo "No libunistring translation units selected" >&2; exit 1; }
  count=0
  while IFS= read -r file; do
    rel=${file#lib/}
    sub=$(dirname "$rel")
    base=$(basename "$rel" .c)
    if [ "$sub" = "." ]; then
      obj="lib/libunistring_la-${base}.o"
      lo="lib/libunistring_la-${base}.lo"
    else
      obj="lib/${sub}/libunistring_la-${base}.o"
      lo="lib/${sub}/libunistring_la-${base}.lo"
    fi
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/src/$obj" "$work/reference/$file.o"
    rm -f "$work/src/$lo"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  (
    cd "$work/src"
    export SOURCE_DATE_EPOCH=0
    make -s -j4 -C lib >/dev/null
  )
  diffs=0
  while IFS= read -r file; do
    rel=${file#lib/}
    sub=$(dirname "$rel")
    base=$(basename "$rel" .c)
    if [ "$sub" = "." ]; then
      obj="lib/libunistring_la-${base}.o"
    else
      obj="lib/${sub}/libunistring_la-${base}.o"
    fi
    if ! cmp -s "$work/reference/$file.o" "$work/src/$obj"; then
      echo "  DIFF $file" >&2
      diffs=$((diffs + 1))
    fi
  done <<EOF
$files
EOF
  [ "$diffs" = "0" ] || { echo "[libunistring] $diffs/$count objects differed" >&2; exit 1; }
  echo "[libunistring] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects in the upstream static-library build. Both compilations use
# the same generated headers, CMake target, compiler flags, and source and output paths.
run_binary_nghttp2() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported nghttp2 fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream nghttp2)
  work=$(mktemp -d "$BUILD/nghttp2-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe nghttp2 emit "$work/lean"
  run_lean_exe nghttp2 emit-abi-check "$work/abi"
  CC="$cc_cmd" cmake -S "$work/src" -B "$work/cmake" -G 'Unix Makefiles' \
    -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS="$target_flags" -DENABLE_LIB_ONLY=ON \
    -DBUILD_SHARED_LIBS=OFF -DBUILD_STATIC_LIBS=ON -DBUILD_TESTING=OFF
  $cc_cmd $target_flags -std=c11 -DNGHTTP2_STATICLIB -I"$work/src/lib/includes" \
    -I"$work/cmake/lib/includes" -fsyntax-only "$work/abi/layout.c"

  files=$(toml_list upstream.nghttp2 files)
  [ -n "$files" ] || { echo "No nghttp2 translation units selected" >&2; exit 1; }
  cmake --build "$work/cmake" --target nghttp2_static
  count=0
  while IFS= read -r file; do
    obj="lib/CMakeFiles/nghttp2_static.dir/${file#lib/}.o"
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/cmake/$obj" "$work/reference/$file.o"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  cmake --build "$work/cmake" --target nghttp2_static
  while IFS= read -r file; do
    cmp "$work/reference/$file.o" "$work/cmake/lib/CMakeFiles/nghttp2_static.dir/${file#lib/}.o"
  done <<EOF
$files
EOF
  echo "[nghttp2] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects in the upstream static-library build. Both compilations use
# the same generated headers, CMake target, compiler flags, and source and output paths.
run_binary_nghttp3() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported nghttp3 fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream nghttp3)
  git -C "$tree" submodule update --init --depth 1 -- lib/sfparse
  work=$(mktemp -d "$BUILD/nghttp3-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe nghttp3 emit "$work/lean"
  run_lean_exe nghttp3 emit-abi-check "$work/abi"
  CC="$cc_cmd" cmake -S "$work/src" -B "$work/cmake" -G 'Unix Makefiles' \
    -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS="$target_flags" -DENABLE_LIB_ONLY=ON \
    -DENABLE_SHARED_LIB=OFF -DENABLE_STATIC_LIB=ON -DBUILD_TESTING=OFF
  $cc_cmd $target_flags -std=c11 -DNGHTTP3_STATICLIB -I"$work/src/lib/includes" \
    -I"$work/cmake/lib/includes" -fsyntax-only "$work/abi/layout.c"

  files=$(toml_list upstream.nghttp3 files)
  [ -n "$files" ] || { echo "No nghttp3 translation units selected" >&2; exit 1; }
  cmake --build "$work/cmake" --target nghttp3_static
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
  echo "[nghttp3] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects in the upstream static-library build. Both compilations use
# the same generated headers, CMake target, compiler flags, and source and output paths.
run_binary_ngtcp2() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported ngtcp2 fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream ngtcp2)
  work=$(mktemp -d "$BUILD/ngtcp2-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe ngtcp2 emit "$work/lean"
  run_lean_exe ngtcp2 emit-abi-check "$work/abi"
  CC="$cc_cmd" cmake -S "$work/src" -B "$work/cmake" -G 'Unix Makefiles' \
    -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS="$target_flags" -DENABLE_LIB_ONLY=ON \
    -DENABLE_SHARED_LIB=OFF -DENABLE_STATIC_LIB=ON -DENABLE_OPENSSL=OFF -DBUILD_TESTING=OFF
  $cc_cmd $target_flags -std=c11 -DNGTCP2_STATICLIB -I"$work/src/lib/includes" \
    -I"$work/cmake/lib/includes" -fsyntax-only "$work/abi/layout.c"

  files=$(toml_list upstream.ngtcp2 files)
  [ -n "$files" ] || { echo "No ngtcp2 translation units selected" >&2; exit 1; }
  cmake --build "$work/cmake" --target ngtcp2_static
  count=0
  while IFS= read -r file; do
    obj="lib/CMakeFiles/ngtcp2_static.dir/${file#lib/}.o"
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/cmake/$obj" "$work/reference/$file.o"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  cmake --build "$work/cmake" --target ngtcp2_static
  while IFS= read -r file; do
    cmp "$work/reference/$file.o" "$work/cmake/lib/CMakeFiles/ngtcp2_static.dir/${file#lib/}.o"
  done <<EOF
$files
EOF
  echo "[ngtcp2] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects in the upstream libssh2 static-library build.
run_binary_libssh2() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported libssh2 fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream libssh2)
  work=$(mktemp -d "$BUILD/libssh2-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe libssh2 emit "$work/lean"
  CC="$cc_cmd" cmake -S "$work/src" -B "$work/cmake" -G 'Unix Makefiles' \
    -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS="$target_flags -DLIBSSH2_NO_MLKEM" \
    -DBUILD_STATIC_LIBS=ON -DBUILD_SHARED_LIBS=OFF -DBUILD_EXAMPLES=OFF -DBUILD_TESTING=OFF \
    -DENABLE_ZLIB_COMPRESSION=OFF -DENABLE_DEBUG_LOGGING=OFF -DCRYPTO_BACKEND=OpenSSL

  files=$(toml_list upstream.libssh2 files)
  [ -n "$files" ] || { echo "No libssh2 translation units selected" >&2; exit 1; }
  cmake --build "$work/cmake" --target libssh2_static
  count=0
  while IFS= read -r file; do
    obj="src/CMakeFiles/libssh2_static.dir/${file#src/}.o"
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/cmake/$obj" "$work/reference/$file.o"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  cmake --build "$work/cmake" --target libssh2_static
  while IFS= read -r file; do
    cmp "$work/reference/$file.o" "$work/cmake/src/CMakeFiles/libssh2_static.dir/${file#src/}.o"
  done <<EOF
$files
EOF
  echo "[libssh2] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects of libidn2 in the upstream static-library build.
run_binary_libidn2() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported libidn2 fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream libidn2)
  gnulib_rev=$(sed -n 's/^GNULIB_REVISION=//p' "$tree/bootstrap.conf" | head -n 1)
  [ -n "$gnulib_rev" ] || { echo "Missing GNULIB_REVISION in libidn2 bootstrap.conf" >&2; exit 1; }
  gnulib_dir="$UPSTREAM/gnulib-libidn2"
  if ! git -C "$gnulib_dir" cat-file -e "$gnulib_rev^{commit}" 2>/dev/null; then
    mkdir -p "$gnulib_dir"
    git -C "$gnulib_dir" init -q
    git -C "$gnulib_dir" fetch -q --depth 1 https://github.com/coreutils/gnulib.git "$gnulib_rev"
  fi
  git -C "$gnulib_dir" -c advice.detachedHead=false checkout -q -f "$gnulib_rev"
  git -C "$gnulib_dir" clean -q -f -d -x

  work=$(mktemp -d "$BUILD/libidn2-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe libidn2 emit "$work/lean"
  (
    cd "$work/src"
    gengetopt_bin=$(command -v gengetopt 2>/dev/null || echo true)
    GENGETOPT="$gengetopt_bin" ./bootstrap --skip-po --no-git --gnulib-srcdir="$gnulib_dir" >/dev/null 2>&1
    CC="$cc_cmd" CFLAGS="-O2 $target_flags" ./configure --enable-static --disable-shared --with-included-libunistring >/dev/null 2>&1
    make -s -j4 -C gl >/dev/null
    make -s -j4 -C lib >/dev/null
  )

  files=$(toml_list upstream.libidn2 files)
  [ -n "$files" ] || { echo "No libidn2 translation units selected" >&2; exit 1; }
  count=0
  while IFS= read -r file; do
    case "$file" in
      lib/*.c)
        base=$(basename "$file" .c)
        obj="lib/${base}.o"
        lo="lib/${base}.lo" ;;
      gl/*.c)
        rel=${file#gl/}
        sub=$(dirname "$rel")
        base=$(basename "$rel" .c)
        if [ "$sub" = "." ]; then
          obj="gl/libgnu_la-${base}.o"
          lo="gl/libgnu_la-${base}.lo"
        else
          obj="gl/${sub}/libgnu_la-${base}.o"
          lo="gl/${sub}/libgnu_la-${base}.lo"
        fi ;;
      *)
        echo "Unexpected libidn2 source path: $file" >&2; exit 1 ;;
    esac
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/src/$obj" "$work/reference/$file.o"
    rm -f "$work/src/$lo"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  (
    cd "$work/src"
    make -s -j4 -C gl >/dev/null
    make -s -j4 -C lib >/dev/null
  )
  while IFS= read -r file; do
    case "$file" in
      lib/*.c)
        base=$(basename "$file" .c)
        obj="lib/${base}.o" ;;
      gl/*.c)
        rel=${file#gl/}
        sub=$(dirname "$rel")
        base=$(basename "$rel" .c)
        if [ "$sub" = "." ]; then
          obj="gl/libgnu_la-${base}.o"
        else
          obj="gl/${sub}/libgnu_la-${base}.o"
        fi ;;
    esac
    cmp "$work/reference/$file.o" "$work/src/$obj"
  done <<EOF
$files
EOF
  echo "[libidn2] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects in the upstream curl static-library build.
run_binary_curl() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported curl fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream curl)
  work=$(mktemp -d "$BUILD/curl-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe curl emit "$work/lean"
  CC="$cc_cmd" cmake -S "$work/src" -B "$work/cmake" -G 'Unix Makefiles' \
    -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS="$target_flags" \
    -DBUILD_STATIC_LIBS=ON -DBUILD_SHARED_LIBS=OFF -DBUILD_CURL_EXE=OFF \
    -DBUILD_TESTING=OFF -DBUILD_EXAMPLES=OFF -DCURL_USE_OPENSSL=ON \
    -DCURL_USE_LIBPSL=OFF -DUSE_LIBIDN2=ON -DCURL_ZLIB=ON -DCURL_ZSTD=ON \
    -DCURL_BROTLI=OFF -DUSE_NGHTTP2=OFF -DCURL_USE_LIBSSH2=OFF -DCURL_USE_LIBSSH=OFF \
    -DCURL_DISABLE_LDAP=ON -DCURL_DISABLE_LDAPS=ON -DCURL_USE_GSSAPI=OFF \
    -DCURL_USE_GSASL=OFF -DUSE_NGTCP2=OFF -DUSE_QUICHE=OFF \
    -DCURL_USE_LIBUV=OFF >/dev/null

  files=$(toml_list upstream.curl files)
  [ -n "$files" ] || { echo "No curl translation units selected" >&2; exit 1; }
  cmake --build "$work/cmake" --target libcurl_static -j4 >/dev/null
  count=0
  while IFS= read -r file; do
    rel=${file#lib/}
    obj="lib/CMakeFiles/libcurl_static.dir/${rel}.o"
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/cmake/$obj" "$work/reference/$file.o"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  cmake --build "$work/cmake" --target libcurl_static -j4 >/dev/null
  while IFS= read -r file; do
    rel=${file#lib/}
    obj="lib/CMakeFiles/libcurl_static.dir/${rel}.o"
    cmp "$work/reference/$file.o" "$work/cmake/$obj"
  done <<EOF
$files
EOF
  echo "[curl] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects in the upstream krb5 static-library build.
run_binary_krb5() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported krb5 fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream krb5)
  work=$(mktemp -d "$BUILD/krb5-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe krb5 emit "$work/lean"
  (
    cd "$work/src/src"
    export SOURCE_DATE_EPOCH=0
    autoreconf -fi >/dev/null 2>&1
    CC="$cc_cmd" CFLAGS="-O2 $target_flags" ./configure --enable-static --disable-shared --without-system-verto --without-keyutils --without-krb5-config >/dev/null 2>&1
    make -s -j4 all-prerecurse >/dev/null
    make -s -j4 -C util >/dev/null
    make -s -j4 -C include >/dev/null
    make -s -j4 -C lib >/dev/null
  )

  files=$(toml_list upstream.krb5 files)
  [ -n "$files" ] || { echo "No krb5 translation units selected" >&2; exit 1; }
  count=0
  while IFS= read -r file; do
    rel=${file#src/}
    dir=$(dirname "$rel")
    obj_dir=$dir
    [ "$dir" != "lib/krb5/unicode/ucdata" ] || obj_dir="lib/krb5/unicode"
    base=$(basename "$rel" .c)
    obj="${base}.o"
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/src/src/$obj_dir/$obj" "$work/reference/$file.o"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  (
    cd "$work/src/src"
    export SOURCE_DATE_EPOCH=0
    make -s -j4 -C util >/dev/null
    make -s -j4 -C include >/dev/null
    make -s -j4 -C lib >/dev/null
  )
  while IFS= read -r file; do
    rel=${file#src/}
    dir=$(dirname "$rel")
    obj_dir=$dir
    [ "$dir" != "lib/krb5/unicode/ucdata" ] || obj_dir="lib/krb5/unicode"
    base=$(basename "$rel" .c)
    obj="${base}.o"
    cmp "$work/reference/$file.o" "$work/src/src/$obj_dir/$obj"
  done <<EOF
$files
EOF
  echo "[krb5] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects in the upstream OpenLDAP static-library build.
run_binary_openldap() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported openldap fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream openldap)
  work=$(mktemp -d "$BUILD/openldap-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe openldap emit "$work/lean"
  (
    cd "$work/src"
    export SOURCE_DATE_EPOCH=0
    CC="$cc_cmd" CFLAGS="-O2 $target_flags" ./configure --enable-static --disable-shared --disable-slapd --without-cyrus-sasl >/dev/null 2>&1
    # libraries/liblutil/uuid.c is translated for the libuuid configuration (uuid-dev).
    grep -q '^#define HAVE_UUID_GENERATE 1' include/portable.h ||
      { echo "OpenLDAP configure did not find libuuid (uuid_generate): install uuid-dev" >&2; exit 1; }
    make -s -j4 -C include >/dev/null
    make -s -j4 -C libraries >/dev/null
  )

  files=$(toml_list upstream.openldap files)
  [ -n "$files" ] || { echo "No openldap translation units selected" >&2; exit 1; }
  count=0
  while IFS= read -r file; do
    lib_dir=$(printf '%s' "$file" | cut -d/ -f1-2)
    base=$(basename "$file" .c)
    obj="${base}.o"
    mkdir -p "$work/reference/$(dirname "$file")"
    mv "$work/src/$lib_dir/$obj" "$work/reference/$file.o"
    rm -f "$work/src/$lib_dir/${base}.lo"
    cp "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  (
    cd "$work/src"
    export SOURCE_DATE_EPOCH=0
    make -s -j4 -C libraries >/dev/null
  )
  while IFS= read -r file; do
    lib_dir=$(printf '%s' "$file" | cut -d/ -f1-2)
    base=$(basename "$file" .c)
    obj="${base}.o"
    cmp "$work/reference/$file.o" "$work/src/$lib_dir/$obj"
  done <<EOF
$files
EOF
  echo "[openldap] $count/$count covered static-library objects byte-identical"
}

# Compare the covered objects in the upstream OpenSSL static-library build.
run_binary_openssl() {
  cc_cmd=${CC:-$(default_clang)}
  case "${1:-}" in
    ""|--pinned) ;;
    *) echo "Unsupported openssl fidelity mode: $1" >&2; exit 2 ;;
  esac
  target_flags=
  if [ "${1:-}" = "--pinned" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream openssl)
  work=$(mktemp -d "$BUILD/openssl-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe openssl emit "$work/lean"
  (
    cd "$work/src"
    export SOURCE_DATE_EPOCH=0
    CC="$cc_cmd" perl Configure linux-x86_64-clang no-shared no-tests no-buildinfo-cflags $target_flags >/dev/null
    make -s -j4 build_libs >/dev/null
  )

  files=$(toml_list upstream.openssl files)
  [ -n "$files" ] || { echo "No openssl translation units selected" >&2; exit 1; }
  count=0
  while IFS= read -r file; do
    dir=$(dirname "$file")
    base=$(basename "$file" .c)
    obj=
    for pref in libcrypto-lib- libdefault-lib- libcommon-lib- libssl-lib-; do
      if [ -f "$work/src/$dir/${pref}${base}.o" ]; then
        obj="$dir/${pref}${base}.o"
        break
      fi
    done
    [ -n "$obj" ] || { echo "Missing reference object for openssl unit $file" >&2; exit 1; }
    mkdir -p "$work/reference/$dir"
    mv "$work/src/$obj" "$work/reference/$file.o"
    cp -f "$work/lean/$file" "$work/src/$file"
    count=$((count + 1))
  done <<EOF
$files
EOF
  (
    cd "$work/src"
    export SOURCE_DATE_EPOCH=0
    make -s -j4 build_libs >/dev/null
  )
  while IFS= read -r file; do
    dir=$(dirname "$file")
    base=$(basename "$file" .c)
    obj=
    for pref in libcrypto-lib- libdefault-lib- libcommon-lib- libssl-lib-; do
      if [ -f "$work/src/$dir/${pref}${base}.o" ]; then
        obj="$dir/${pref}${base}.o"
        break
      fi
    done
    [ -n "$obj" ] || { echo "Missing rebuilt object for openssl unit $file" >&2; exit 1; }
    cmp "$work/reference/$file.o" "$work/src/$obj"
  done <<EOF
$files
EOF
  echo "[openssl] $count/$count covered static-library objects byte-identical"
}

run_binary_rtmpdump() {
  pinned=0
  while [ $# -gt 0 ]; do
    case "$1" in
      --pinned) pinned=1 ;;
      *) echo "Unknown rtmpdump option: $1" >&2; exit 2 ;;
    esac
    shift
  done
  cc_cmd=${CC:-$(default_clang)}
  ar_cmd=${AR:-ar}
  target_flags=""
  if [ "$pinned" = "1" ]; then
    target_flags="--target=$(pin clang-target)"
    version=$($cc_cmd --version | head -n 1)
    [ "$(uname -s)" = Linux ] && [ "$version" = "$(pin clang-version)" ] || {
      echo "Expected $(pin clang-version) on Linux, found $version on $(uname -s)" >&2
      exit 1
    }
  fi
  tree=$(fetch_upstream rtmpdump)
  work=$(mktemp -d "$BUILD/rtmpdump-XXXXXX")
  mkdir -p "$work/src" "$work/reference"
  (cd "$tree" && tar --exclude=.git -cf - .) | (cd "$work/src" && tar -xf -)
  run_lean_exe rtmpdump emit "$work/lean"

  files=$(toml_list upstream.rtmpdump files)
  [ -n "$files" ] || { echo "No rtmpdump translation units selected" >&2; exit 1; }
  count=0
  while IFS= read -r file; do
    dir=$(dirname "$file")
    base=$(basename "$file" .c)
    obj="${base}.o"
    (cd "$work/src/$dir" && make -s CC="$cc_cmd" AR="$ar_cmd" SHARED= CRYPTO= XCFLAGS="$target_flags" "$obj")
    mkdir -p "$work/reference/$dir"
    mv "$work/src/$dir/$obj" "$work/reference/$file.o"
    cp "$work/lean/$file" "$work/src/$file"
    (cd "$work/src/$dir" && make -s CC="$cc_cmd" AR="$ar_cmd" SHARED= CRYPTO= XCFLAGS="$target_flags" "$obj")
    cmp "$work/reference/$file.o" "$work/src/$dir/$obj"
    count=$((count + 1))
  done <<EOF
$files
EOF
  echo "[rtmpdump] $count/$count covered static-library objects byte-identical"
}

# The native Meson target supplies the configuration, generated suffix table and member order.
# CompCert consumes those same inputs with its own C frontend.
build_libpsl() {
  [ "$sysname" = Linux ] && [ "$(uname -m)" = x86_64 ] || {
    echo "The modeled libpsl ABI requires x86-64 Linux with glibc" >&2; exit 1; }
  tree=$(fetch_upstream "$project" "$work/source")
  list_pin=$(git -C "$tree" rev-parse HEAD:list)
  cached="$UPSTREAM/libpsl/list"
  if git -C "$cached" cat-file -e "$list_pin^{commit}" 2>/dev/null; then
    git -C "$tree" -c protocol.file.allow=always -c "submodule.list.url=$cached" submodule update --init --depth 1 list
  else
    git -C "$tree" submodule update --init --depth 1 list
  fi
  [ "$(git -C "$tree/list" rev-parse HEAD)" = "$list_pin" ]
  touch -d "@$(git -C "$tree/list" show -s --format=%ct HEAD)" "$tree/list/public_suffix_list.dat"

  native_build="$work/meson"
  configure_cc=$cc_cmd
  [ "$compcert" = 0 ] || configure_cc=gcc
  CC="$configure_cc" meson setup "$native_build" "$tree" --buildtype=release --default-library=static -Druntime=no -Dtests=false
  files=$(toml_list upstream.libpsl files)
  # Check every C source of the configured target, including its order in the archive.
  sources=$(meson introspect --targets "$native_build" | python3 -c '
import json, pathlib, sys
target, = (t for t in json.load(sys.stdin) if t["name"] == "psl" and t["type"] == "static library")
root = pathlib.Path(sys.argv[1])
for group in target["target_sources"]:
    for src in group.get("sources", []) + group.get("generated_sources", []):
        if src.endswith(".c"):
            print(pathlib.Path(src).relative_to(root).as_posix())
' "$tree")
  [ -n "$sources" ] && [ "$sources" = "$files" ] || {
    echo "Configured libpsl translation units differ from lakefile.toml: $sources" >&2; exit 1; }
  mkdir -p "$ref_work"
  if [ -n "$abi_check_dir" ]; then
    abi_src="$abi_check_dir/abi_check_libpsl.c"
  else
    run_lean_exe "$project" emit-abi-check "$work/abi"
    abi_src="$work/abi/abi_check_libpsl.c"
  fi
  $cc_cmd $base_cflags -D_POSIX_C_SOURCE=200809L -D_FILE_OFFSET_BITS=64 -c "$abi_src" -o "$work/abi_check.o"

  if [ "$compcert" = 0 ]; then
    for dest in "$ref_work" "$lean_work"; do
      if [ "$dest" = "$lean_work" ]; then
        for src in $sources; do cp "$lean_work/$src" "$tree/$src"; done
        ninja -C "$native_build" -t clean "src/$archive" >/dev/null
      fi
      ninja -C "$native_build" "src/$archive"
      cp "$native_build/src/$archive" "$dest/$archive"
      (cd "$dest" && $ar_cmd x "$archive")
    done
    conversion=strtol
  else
    ninja -C "$native_build" src/suffixes_dafsa.h
    for dest in "$ref_work" "$lean_work"; do
      srcdir=$tree
      [ "$dest" = "$ref_work" ] || srcdir=$lean_work
      set --
      for src in $sources; do
        obj=$(basename "$src").o
        $cc_cmd $base_cflags -D_FILE_OFFSET_BITS=64 -DHAVE_CONFIG_H -DBUILDING_PSL '-DPSL_DISTFILE=""' \
          -I"$native_build" -I"$native_build/src" -I"$native_build/include" -I"$tree/src" -I"$tree/include" \
          -c "$srcdir/$src" -o "$dest/$obj"
        set -- "$@" "$obj"
      done
      (cd "$dest" && $ar_cmd "$ar_flags" "$archive" "$@" && $ranlib_cmd "$archive")
    done
    conversion=atoi
  fi
  expected=$($ar_cmd t "$ref_work/$archive")
  members=$(for src in $sources; do echo "$(basename "$src").o"; done)
  [ "$expected" = "$members" ] || { echo "Unexpected reference archive members: $expected" >&2; exit 1; }
  compile_errs=0
  compile_err_log=""
  python3 - "$native_build" "$ref_work/$archive" "$conversion" <<'PY_SYMBOLS'
import re
import subprocess
import sys
from pathlib import Path

LIBC_IMPORTS = {
    "calloc", "fclose", "feof", "fgets", "fopen64", "fread", "free", "malloc",
    "memchr", "memcpy", "qsort", "realloc", "stat64", "strchr", "strcmp", "strcpy",
    "strlen", "strncmp", "strstr", "strtol",
}


def check_symbols(build, archive, conversion):
    header = (build / "include/libpsl.h").read_text()
    public = set(re.findall(r"^PSL_API\s+[^;{]+?\b(psl_\w+)\s*\(", header, flags=re.M))
    rows = subprocess.check_output(["readelf", "--wide", "--syms", archive], text=True)
    exports = set(re.findall(r"\bFUNC\s+GLOBAL\s+DEFAULT\s+\d+\s+(\S+)\s*$", rows, flags=re.M))
    symbols = re.findall(r"^\s*\d+:\s+\S+\s+\d+\s+\S+\s+(?:GLOBAL|WEAK)\s+"
                         r"\S+\s+(\S+)\s+(\S+)\s*$", rows, flags=re.M)
    defined = {name for index, name in symbols if index != "UND"}
    imported = {name for index, name in symbols if index == "UND"} - defined
    internal = {"LookupStringInFixedSet", "GetUtfMode"} if conversion == "atoi" else set()
    if len(public) != 22 or exports != public | internal:
        raise SystemExit(f"Public header and archive differ: {sorted((public | internal) ^ exports)}")
    expected_imports = (LIBC_IMPORTS - {"strtol"}) | {conversion}
    if imported != expected_imports:
        raise SystemExit(f"External contract boundary differs: {sorted(imported ^ expected_imports)}")
    print(f"{len(public)} public entries, {len(imported)} external libc symbols", flush=True)


check_symbols(Path(sys.argv[1]), sys.argv[2], sys.argv[3])
PY_SYMBOLS
}

run_binary() {
  if [ "${1:-}" = "--project" ]; then
    case "${2:-}" in
      brotli|zstd) shift; run_compression_binary "$@"; return ;;
      curl) shift 2; run_binary_curl "$@"; return ;;
      krb5) shift 2; run_binary_krb5 "$@"; return ;;
      libunistring) shift 2; run_binary_libunistring "$@"; return ;;
      libidn2) shift 2; run_binary_libidn2 "$@"; return ;;
      libssh2) shift 2; run_binary_libssh2 "$@"; return ;;
      nghttp2) shift 2; run_binary_nghttp2 "$@"; return ;;
      nghttp3) shift 2; run_binary_nghttp3 "$@"; return ;;
      ngtcp2) shift 2; run_binary_ngtcp2 "$@"; return ;;
      openldap) shift 2; run_binary_openldap "$@"; return ;;
      openssl) shift 2; run_binary_openssl "$@"; return ;;
      rtmpdump) shift 2; run_binary_rtmpdump "$@"; return ;;
    esac
  fi
  project=zlib
  pinned=0
  compcert=0
  lean_dir=""
  abi_check_dir=""
  out_dir=""

  while [ $# -gt 0 ]; do
    case "$1" in
      --project) shift; project=$1 ;;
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
    case "$version" in
      *CompCert*) ;;
      *) echo "Expected CompCert, found $version" >&2; exit 1 ;;
    esac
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
    if [ "$sysname" = Darwin ]; then ar_flags=rcs; else ar_flags=rcsD; fi
  fi

  if [ -n "$out_dir" ]; then
    mkdir -p "$out_dir"
    work=$(CDPATH= cd -- "$out_dir" && pwd)
    for component in lean reference meson source; do
      [ ! -e "$work/$component" ] || { echo "Output directory already contains $component: $work" >&2; exit 1; }
    done
  else
    mkdir -p "$BUILD"
    work=$(mktemp -d "$BUILD/archive-XXXXXX")
  fi

  lean_work="$work/lean"
  ref_work="$work/reference"
  if [ -n "$lean_dir" ]; then
    mkdir -p "$lean_work"
    cp -R "$lean_dir/." "$lean_work/"
  else
    run_lean_exe "$project" emit "$lean_work"
  fi

  case "$project" in
    zlib) archive=libz.a ;;
    libpsl)
      archive=libpsl.a
      build_libpsl
      compare_archive
      return ;;
    *)
      if [ -n "$(toml_get "upstream.$project" commit)" ]; then run_binary_upstream "$project"
      else run_binary_local "$project"; fi
      return ;;
  esac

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

  compare_archive
}

compare_archive() {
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
    if [ "$project" = zlib ]; then
      (cd "$lean_work" && $ar_cmd "$ar_flags" "$archive" $expected && $ranlib_cmd "$archive")
    fi
    if [ "$eq_count" = "$total" ] && cmp -s "$ref_work/$archive" "$lean_work/$archive"; then
      arch_eq=true
    fi
    lean_arch_sha=$(sha256_file "$lean_work/$archive")
  fi
  ref_arch_sha=$(sha256_file "$ref_work/$archive")

  cat > "$work/report.json" <<EOF
{
  "compiler_kind": "$compiler_kind",
  "pinned": $([ "$pinned" = "1" ] && echo true || echo false),
  "$project": "$(upstream "$project" commit)",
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
  exec "$dir/.lake/build/bin/con-leche" --olean --jobs="${JOBS:-4}" --progress="${PROGRESS:-300s}" \
    --search-path="$(lake env printenv LEAN_PATH):$(lean --print-libdir)" \
    --constant="$2" "$1"
}

case "${1:-}" in
  reference) shift; run_reference "$@" ;;
  binary) shift; run_binary "$@" ;;
  external) shift; run_external "$@" ;;
  *) echo "usage: $0 reference [--configure] [dest] | $0 external [PROJECT] | $0 binary [--project NAME] [--pinned] [--compcert] [--lean-dir DIR] [--abi-check-dir DIR] [--output DIR]" >&2; exit 2 ;;
esac
