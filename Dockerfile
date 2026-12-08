# Reproducible, resource-bounded build environment for oss-proof (c-proof).
# Usage:
#   docker build -t oss-proof .
#   docker run --rm --memory=12g --cpus=4 -v "$PWD":/work -w /work oss-proof make check P=DemoCli
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates \
      clang \
      cmake \
      curl \
      git \
      make \
      python3 \
    && rm -rf /var/lib/apt/lists/*

# Install Rust toolchain (for pure-std `tools/` c2lean CLI)
ENV RUSTUP_HOME=/usr/local/rustup \
    CARGO_HOME=/usr/local/cargo \
    PATH=/usr/local/cargo/bin:/usr/local/elan/bin:$PATH
RUN curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain stable

# Install elan and pre-fetch the pinned Lean 4 toolchain from lean-toolchain
ENV ELAN_HOME=/usr/local/elan
COPY lean-toolchain /tmp/lean-toolchain
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none \
    && elan toolchain install "$(cat /tmp/lean-toolchain)" \
    && rm -f /tmp/lean-toolchain

WORKDIR /work
