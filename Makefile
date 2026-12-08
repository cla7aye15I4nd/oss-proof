SHELL := /bin/bash
export LEAN_NUM_THREADS ?= 3
export PATH := $(HOME)/.elan/bin:$(HOME)/.cargo/bin:$(PATH)
LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)
CARGO ?= $(shell command -v cargo 2>/dev/null || echo $(HOME)/.cargo/bin/cargo)
MEMGUARD ?= scripts/memguard.sh

PROJECTS := DemoCli Curl
P ?= $(PROJECTS)

.PHONY: framework tools test-tools build check-arch test-sem diff-test test-curl-cli check clean

framework:
	$(MEMGUARD) $(LAKE) build --wfail Core Semantics Spec Logic.Interface Logic.Soundness Tests Tool cproof

tools:
	$(MEMGUARD) $(CARGO) build --release --manifest-path tools/Cargo.toml

test-tools:
	$(MEMGUARD) $(CARGO) test --manifest-path tools/Cargo.toml

build: framework $(addprefix build-,$(P))
build-%: framework
	$(MEMGUARD) $(LAKE) build --wfail $*

check-arch: framework
	$(MEMGUARD) $(LAKE) exe cproof check-arch $(P)

test-sem: framework
	$(MEMGUARD) $(LAKE) exe cproof test-sem

diff-test: framework
	$(MEMGUARD) $(LAKE) exe cproof diff-test

test-curl-cli: tools framework
	$(MEMGUARD) python3 scripts/test_curl_cli.py

check: build check-arch test-sem diff-test
	@for proj in $(P); do \
	  $(MEMGUARD) $(LAKE) exe cproof check-tcb "$$proj"; \
	done

clean:
	rm -rf .lake/build
