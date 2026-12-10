# syntax=docker/dockerfile:1
#
# Single reproducible build of the static musl `curl` proof target ("curl-core")
# from pinned upstream commits + minimal repository patches.
#
# 1) Build & run the standalone static musl `curl` binary (one command):
#      docker build -f env/Dockerfile --target curl-bin -t oss-proof-curl .
#      docker run --rm oss-proof-curl -V
#    Or export just the static binary to ./out/curl:
#      docker build -f env/Dockerfile --target curl-bin --output out .
#
# 2) Export the full differential-test bundle (binary, linker map, Core-IR, test servers):
#      docker build -f env/Dockerfile --output build/curl-core-musl .
#
# Output of the default `export` stage (build/curl-core-musl/):
#   bin/curl            the native static musl reference binary
#   curl.map            linker map (which function of which library was linked)
#   ir/<name>/*.json    Core-IR of every TU of curl-core, mbedtls, zlib, and libpsl
#   curl/               curl's source tree overlaid with test servers, curlinfo, and man pages
#   lib/*.a             libcurl, mbedtls, zlib, libpsl, and musl libc
#   curl_config.h       the configuration curl was compiled with
#   VERSIONS            resolved toolchain and source commit hashes
#
# Note: no proof build reads anything from this image; the proof object is the generated Lean
# code checked into `proof/Curl/Code/` and `proof/Musl/`.

FROM alpine:3.25.0@sha256:69447917796609cfd4bc55d0e4989e311549510ca3c5ee4eb768e25dce5f78bc AS curl-build

RUN apk add --no-cache build-base clang cmake meson samurai perl git linux-headers pkgconf

ARG JOBS=4
ENV CC=clang \
    CFLAGS="-O2 -DNDEBUG -ffunction-sections -fdata-sections" \
    PREFIX=/opt/prefix \
    PKG_CONFIG_LIBDIR=/opt/prefix/lib/pkgconfig
WORKDIR /work

# ── 1. musl libc (pinned commit + UB fixes from env/patches/musl-ub.patch) ───
ARG MUSL_COMMIT=7813e9119eb5fe681b6750b8a033a0490bca0941
COPY env/patches/musl-ub.patch /tmp/musl-ub.patch
RUN git clone -q https://git.musl-libc.org/git/musl build/upstream/musl \
 && cd build/upstream/musl \
 && git checkout -q ${MUSL_COMMIT} \
 && git apply /tmp/musl-ub.patch \
 && ./configure --prefix=/usr --disable-shared \
 && make -j${JOBS} \
 && make install

# ── 2. zlib (pinned commit, pure C — no SSSE3/cpuid SIMD) ─────────────────────
ARG ZLIB_COMMIT=358aaf67b33c3f87cbf03e6bd988507f896e05f6
RUN git init -q build/upstream/zlib && cd build/upstream/zlib \
 && git fetch -q --depth 1 https://github.com/madler/zlib.git ${ZLIB_COMMIT} \
 && git checkout -q FETCH_HEAD && cd /work \
 && CFLAGS="${CFLAGS} -DZ_NO_ADLER32_SIMD" \
    cmake -S build/upstream/zlib -B build/dep/zlib -DCMAKE_BUILD_TYPE=Release \
      -DCMAKE_INSTALL_PREFIX=${PREFIX} -DZLIB_BUILD_SHARED=OFF -DZLIB_BUILD_STATIC=ON \
      -DZLIB_BUILD_TESTING=OFF \
 && cmake --build build/dep/zlib -j${JOBS} \
 && cmake --install build/dep/zlib

# ── 3. mbedTLS (pinned commit, pure C — no inline assembly / AES-NI) ──────────
ARG MBEDTLS_COMMIT=ae4c2b2532fee699f4b2d24011b87fc275e5f2de
RUN apk add --no-cache python3 py3-jinja2 py3-jsonschema bash \
 && git init -q build/upstream/mbedtls && cd build/upstream/mbedtls \
 && git fetch -q --depth 1 https://github.com/Mbed-TLS/mbedtls.git ${MBEDTLS_COMMIT} \
 && git checkout -q FETCH_HEAD \
 && git submodule update -q --init --recursive --depth 1 \
 && python3 scripts/config.py unset MBEDTLS_HAVE_ASM \
 && python3 scripts/config.py unset MBEDTLS_AESNI_C \
 && cd /work \
 && cmake -S build/upstream/mbedtls -B build/dep/mbedtls -DCMAKE_BUILD_TYPE=Release \
      -DCMAKE_INSTALL_PREFIX=${PREFIX} -DCMAKE_INSTALL_LIBDIR=lib -DENABLE_TESTING=OFF \
      -DENABLE_PROGRAMS=OFF -DUSE_STATIC_MBEDTLS_LIBRARY=ON -DUSE_SHARED_MBEDTLS_LIBRARY=OFF \
 && cmake --build build/dep/mbedtls -j${JOBS} \
 && cmake --install build/dep/mbedtls

# ── 4. libpsl (pinned commit, builtin PSL list, no IDN) ───────────────────────
ARG LIBPSL_COMMIT=06ea770deae17bb2bd4551d3390fe2ef53826a22
RUN git init -q build/upstream/libpsl && cd build/upstream/libpsl \
 && git fetch -q --depth 1 https://github.com/rockdaboot/libpsl.git ${LIBPSL_COMMIT} \
 && git checkout -q FETCH_HEAD \
 && git submodule update -q --init --depth 1 \
 && cd /work \
 && meson setup build/dep/libpsl build/upstream/libpsl --prefix=${PREFIX} --libdir=lib \
      --buildtype=release -Ddefault_library=static -Druntime=no -Dbuiltin=true \
      -Dtests=false \
 && ninja -C build/dep/libpsl -j${JOBS} install

# ── 5. curl static musl binary (pinned commit, HTTP/1 + HTTPS + FILE) ─────────
ARG CURL_COMMIT=b3ade9c1f7baec0153d1e570a33fc5abfc9bbbf3
RUN git init -q build/upstream/curl && cd build/upstream/curl \
 && git fetch -q --depth 1 https://github.com/curl/curl.git ${CURL_COMMIT} \
 && git checkout -q FETCH_HEAD && cd /work \
 && cmake -S build/upstream/curl -B build/curl-core -DCMAKE_BUILD_TYPE=Release \
      -DCMAKE_PREFIX_PATH=${PREFIX} \
      -DZLIB_ROOT=${PREFIX} -DZLIB_USE_STATIC_LIBS=ON \
      "-DCMAKE_EXE_LINKER_FLAGS=-static -Wl,--gc-sections -Wl,-Map=/work/build/curl-core/curl.map" \
      -DBUILD_SHARED_LIBS=OFF -DBUILD_STATIC_LIBS=ON -DBUILD_TESTING=ON \
      -DBUILD_EXAMPLES=OFF \
      -DCURL_USE_OPENSSL=OFF -DCURL_USE_MBEDTLS=ON -DCURL_ZLIB=ON -DCURL_USE_LIBPSL=ON \
      -DUSE_NGHTTP2=OFF -DUSE_LIBIDN2=OFF -DCURL_BROTLI=OFF -DCURL_ZSTD=OFF \
      -DCURL_USE_LIBSSH2=OFF -DCURL_DISABLE_WEBSOCKETS=ON \
      -DCURL_DISABLE_LDAP=ON -DCURL_DISABLE_LDAPS=ON -DCURL_DISABLE_DICT=ON \
      -DCURL_DISABLE_FTP=ON -DCURL_DISABLE_GOPHER=ON -DCURL_DISABLE_IMAP=ON \
      -DCURL_DISABLE_MQTT=ON -DCURL_DISABLE_POP3=ON -DCURL_DISABLE_RTSP=ON \
      -DCURL_DISABLE_SMTP=ON -DCURL_DISABLE_TELNET=ON -DCURL_DISABLE_TFTP=ON \
      -DCURL_DISABLE_IPFS=ON \
 && cmake --build build/curl-core --target curl -j${JOBS} \
 && cp build/curl-core/curl.map build/curl.map \
 && build/curl-core/src/curl -V

# ── Target 1: Minimal standalone static musl `curl` binary ──────────────────────
FROM scratch AS curl-bin
COPY --from=curl-build /work/build/curl-core/src/curl /curl
ENTRYPOINT ["/curl"]

# ── Target 2: Full differential-test & Core-IR export bundle (default) ────────
FROM curl-build AS ir-build
RUN apk add --no-cache cargo \
 && cmake --build build/curl-core -j${JOBS} --target curlinfo servers \
      generate-curl.1 curl-man curl-opts-man curl-generate-curl-config.1 \
      curl-generate-mk-ca-bundle.1 curl-generate-wcurl.1

COPY tcb/c2lean tcb/c2lean
COPY tools/Cargo.toml tools/Cargo.toml
COPY tools/src tools/src
RUN RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j ${JOBS}

COPY lakefile.toml lakefile.toml
COPY projects/curl/curl-core.cfg projects/curl/curl-core.cfg
COPY projects/mbedtls/mbedtls.cfg projects/mbedtls/mbedtls.cfg
COPY projects/zlib/zlib.cfg projects/zlib/zlib.cfg
COPY projects/libpsl/libpsl.cfg projects/libpsl/libpsl.cfg
RUN tools/target/release/oss-proof diff --only projects \
      --project projects/curl/curl-core.cfg --project projects/mbedtls/mbedtls.cfg \
      --project projects/zlib/zlib.cfg --project projects/libpsl/libpsl.cfg

RUN mkdir -p /out/bin /out/lib /out/ir \
 && cp build/curl-core/src/curl /out/bin/curl \
 && cp build/curl.map build/curl-core/lib/curl_config.h /out/ \
 && cp build/curl-core/lib/libcurl.a ${PREFIX}/lib/*.a /usr/lib/libc.a /out/lib/ \
 && for p in curl-core mbedtls zlib libpsl; do cp -r build/$p-ir /out/ir/$p; done \
 && cp -r build/upstream/curl /out/curl && rm -rf /out/curl/.git \
 && cp -r build/curl-core/tests build/curl-core/docs /out/curl/ \
 && find /out/curl -name CMakeFiles -prune -exec rm -rf {} + \
 && cp build/curl-core/curl-config /out/curl/ \
 && cp build/curl-core/src/curl build/curl-core/src/curlinfo /out/curl/src/ \
 && cp build/curl-core/lib/curl_config.h /out/curl/lib/ \
 && sed -i -e 's#-I/work/build/upstream/curl/#-I../#g' -e 's#-I/work/build/curl-core/#-I../#g' \
      /out/curl/tests/configurehelp.pm \
 && { echo "alpine $(cat /etc/alpine-release)"; clang --version | head -n 1; \
      for p in musl zlib mbedtls libpsl curl; do \
        echo "$p $(git -C build/upstream/$p rev-parse HEAD)"; done; \
      /out/bin/curl -V; } > /out/VERSIONS

FROM scratch AS export
COPY --from=ir-build /out/ /
