SHELL := /bin/bash
export LEAN_NUM_THREADS ?= 3
export PATH := $(HOME)/.elan/bin:$(HOME)/.cargo/bin:$(PATH)

LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)
CARGO ?= $(shell command -v cargo 2>/dev/null || echo $(HOME)/.cargo/bin/cargo)
DOCKER ?= docker
DOCKER_IMAGE ?= oss-proof
DOCKER_MEM ?= 12g
DOCKER_CPUS ?= 4

PROJECTS := DemoCli Curl
P ?= $(PROJECTS)

.PHONY: framework tools test-tools build check-arch test-sem diff-test check-cli-parity \
        test-sem-corpus test-curl-cli check docker-image docker-check clean

framework:
	$(LAKE) build --wfail Core Semantics Spec Logic.Interface Logic.Soundness Tests Tool cproof

tools:
	$(CARGO) build --release --manifest-path tools/Cargo.toml

test-tools:
	RUSTFLAGS="-D warnings" $(CARGO) test --manifest-path tools/Cargo.toml

build: framework $(addprefix build-,$(P))
build-%: framework
	$(LAKE) build --wfail $*

check-arch: framework
	$(LAKE) exe cproof check-arch $(P)

test-sem: framework
	$(LAKE) exe cproof test-sem

diff-test: framework
	$(LAKE) exe cproof diff-test

check-cli-parity: framework
	$(LAKE) exe cproof check-cli-parity

test-sem-corpus: tools framework
	python3 scripts/test_sem_corpus.py $(CORPUS_ARGS)

test-curl-cli: tools framework
	python3 scripts/test_curl_cli.py

check: build check-arch test-sem diff-test check-cli-parity
	@for proj in $(P); do \
	  $(LAKE) exe cproof check-tcb "$$proj"; \
	done

docker-image:
	$(DOCKER) build -t $(DOCKER_IMAGE) .

docker-check:
	$(DOCKER) run --rm --memory=$(DOCKER_MEM) --cpus=$(DOCKER_CPUS) \
	  -v "$(CURDIR)":/work -w /work $(DOCKER_IMAGE) \
	  make check P="$(P)"

clean:
	rm -rf .lake/build
