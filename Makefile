export LEAN_NUM_THREADS ?= 4
export PATH := $(HOME)/.elan/bin:$(PATH)
LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)

# Each listed module and its imports must pass fresh kernel replay.
PROJECTS := $(notdir $(patsubst %/Safety.lean,%,$(wildcard lean/projects/*/Safety.lean)))
PROOF_MODULES := C99.Composition X86_64.Composition Curl.Target C99.Logic.SelfTests $(addsuffix .Safety,$(PROJECTS))

.PHONY: build emit-asm emit-c pins status fetch asm-equal c-equal check-tcb check-kernel check-unit audit-closure translate-report worklist

build:
	$(LAKE) build --wfail C99 X86_64

.PHONY: build-examples
build-examples: check-layout
	$(LAKE) build --wfail $(PROOF_MODULES) C99 C99.Proof X86_64 X86_64.Proof $(PROJECTS) proof-examples

emit-asm: build-examples
	$(LAKE) exe proof-examples emit-asm build/generated/asm

emit-c: build-examples
	$(LAKE) exe proof-examples emit-c build/generated/c

pins:
	python3 -IB scripts/upstreams.py pins

status: build-examples
	$(LAKE) exe proof-examples status

fetch:
	scripts/verify.sh fetch $(REPO)

asm-equal: build-examples
	scripts/verify.sh asm-binary

c-equal: build-examples
	scripts/verify.sh c-binary

check-tcb: build-examples
	$(LAKE) exe proof-examples check-tcb $(PROOF_MODULES)

# Fast feedback for one proof and its imported modules.
check-unit:
	$(LAKE) build --wfail "+$${MODULE:?set MODULE to a Lean module}"
	$(LAKE) env leanchecker --fresh "$$MODULE"

check-kernel: build-examples
	@roots="$$($(LAKE) exe proof-examples kernel-roots $(PROOF_MODULES))" && \
		printf '%s\n' "$$roots" | xargs -P $(LEAN_NUM_THREADS) -I{} $(LAKE) env leanchecker --fresh -v {}

audit-closure:
	scripts/audit-closure.sh /usr/bin/curl

# Per library: files translated / elaborating in Lean / byte-identical to upstream's objects,
# from the last runs of `scripts/limited.sh scripts/translate-sweep.py --obj <lib>`.
translate-report:
	python3 -IB scripts/translate-sweep.py --report

# Risk-ranked proof worklist (docs/WORKLIST.md).
worklist:
	scripts/limited.sh python3 -IB scripts/worklist.py --top 200


.PHONY: check-layout agent-next agent-status
check-layout:
	python3 -IB -m unittest discover -s scripts/tests
	python3 -IB scripts/project-code.py --check

agent-next:
	python3 -IB scripts/agent-work.py next

agent-status:
	python3 -IB scripts/agent-work.py summary

.PHONY: check-project check-zlib zlib-fidelity
check-project:
	python3 -IB scripts/check-project.py "$${PROJECT:?set PROJECT to a Lake package directory}"

# The declared theorem against its statement and axioms, then the package's own gates: full
# build, API coverage, trusted-base audits and one fresh-kernel replay of the whole proof.
check-zlib:
	python3 -IB scripts/check-project.py --statement-only examples/zlib
	$(MAKE) -C examples/zlib check

zlib-fidelity:
	cd examples/zlib && scripts/verify.sh binary $(FIDELITY_FLAGS)
	cd examples/zlib && scripts/verify.sh binary --project example

ZLIB_HEADER_CHECK := --check-header contrib/minizip/mztools.h=contrib/minizip/mztools.c

.PHONY: zlib-source-equal
zlib-source-equal:
	python3 -IB scripts/check-source-tree.py Zlib --headers Zlib.Headers.allABIHeaders $(ZLIB_HEADER_CHECK)

.PHONY: zlib-translate
zlib-translate:
	python3 -IB scripts/generate-project.py Zlib $(ZLIB_HEADER_CHECK)
