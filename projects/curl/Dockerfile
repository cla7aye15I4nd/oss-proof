# syntax=docker/dockerfile:1
#
# Differential-test reference build of the curl "core" proof target: a fully static
# HTTP/1 curl linked against musl libc, with every input pinned by commit.
#
# This image is used for differential testing only. The proof object is the generated
# Lean code checked into the repository; no proof build reads anything from here. The
# image builds the native binary the model is compared against and translates the same
# preprocessed sources with the repository's own c2lean, so both come from one input.
# Only the differential test's own Lean modules (git-ignored) are generated from the
# Core-IR this image exports.
#
#   docker build -f projects/curl/Dockerfile --output build/curl-core-musl .
#
# The build context is the repository root, filtered by Dockerfile.dockerignore.
# Output (build/curl-core-musl/):
#   bin/curl            the native reference binary
#   curl.map            linker map (which function of which library was linked)
#   ir/<name>/*.json    Core-IR of every translation unit of curl-core, mbedtls, zlib and
#                       libpsl (projects/curl/curl-core.cfg, projects/<name>/<name>.cfg)
#   curl/               curl's source tree with the build's test files laid over it
#                       (tests/server/servers, src/curlinfo, generated test configuration
#                       and manual pages): what tests/runtests.pl needs, in one tree
#   lib/*.a             libcurl, the three dependency libraries and musl libc
#   curl_config.h       the configuration curl was compiled with
#   VERSIONS            resolved toolchain and source versions
#
# Lean does not run in this image (there is no musl build of it). The host turns the
# exported Core-IR into Lean modules and runs the test suite on them:
#   oss-proof diff --only projects --ir-root build/curl-core-musl/ir \
#     --project projects/curl/curl-core.cfg --project projects/mbedtls/mbedtls.cfg \
#     --project projects/zlib/zlib.cfg --project projects/libpsl/libpsl.cfg
#
# Scope and build switches are documented in curl-core.cfg. Apart from the reduced
# protocol and library set, one thing differs from an untouched upstream build:
# mbedTLS is built without assembly. The resolver is upstream's default (threaded).

FROM alpine:3.25.0@sha256:69447917796609cfd4bc55d0e4989e311549510ca3c5ee4eb768e25dce5f78bc AS build

RUN apk add --no-cache build-base clang cmake meson samurai perl git linux-headers pkgconf cargo

ARG JOBS=4
ENV CC=clang \
    CFLAGS="-O2 -DNDEBUG -ffunction-sections -fdata-sections" \
    PREFIX=/opt/prefix \
    PKG_CONFIG_LIBDIR=/opt/prefix/lib/pkgconfig
WORKDIR /work

# musl: the exact source the model compiles (projects/musl/musl.cfg), including the
# repository's UB fixes. Only headers, crt objects and static libraries are replaced;
# the image's own tools keep running on the distribution's shared libc.
ARG MUSL_COMMIT=7813e9119eb5fe681b6750b8a033a0490bca0941
COPY projects/musl/musl-ub.patch /tmp/musl-ub.patch
RUN git clone -q https://git.musl-libc.org/git/musl build/upstream/musl \
 && cd build/upstream/musl \
 && git checkout -q ${MUSL_COMMIT} \
 && git apply /tmp/musl-ub.patch \
 && ./configure --prefix=/usr --disable-shared \
 && make -j${JOBS} \
 && make install

# zlib (upstream `develop` head of 2026-12-09). C implementation only: its SSSE3
# Adler-32 with cpuid dispatch is switched off.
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

# mbedTLS (upstream `development` head of 2026-12-09, with its TF-PSA-Crypto
# submodule). C implementations only: the two switches that select inline assembly
# and AES-NI on x86-64 are turned off with upstream's own configuration script.
# Python is needed only by mbedTLS's build, which generates sources from templates.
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

# libpsl (upstream `master` head of 2026-12-09) with its pinned copy of the public
# suffix list compiled in, and no IDN library behind it (host names reach it in the
# form curl already holds)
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

# curl (upstream `master` head of 2026-12-09): the configuration described in
# curl-core.cfg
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

# What curl's own test suite needs besides the tool, from the same tree and as static
# musl binaries: the test servers, `curlinfo`, and the generated manual pages some tests
# read. (The linker map of `curl` was saved above: these links write the same file.)
RUN cmake --build build/curl-core -j${JOBS} --target curlinfo servers \
      generate-curl.1 curl-man curl-opts-man curl-generate-curl-config.1 \
      curl-generate-mk-ca-bundle.1 curl-generate-wcurl.1

# Translate curl and the three libraries to Core-IR with the repository's own translator,
# through the same project configurations the host uses. Every translation unit of each
# build is translated, linked into `curl` or not.
COPY tools/Cargo.toml tools/Cargo.toml
COPY tools/src tools/src
RUN cargo build --release --manifest-path tools/Cargo.toml -j ${JOBS}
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
COPY --from=build /out/ /
