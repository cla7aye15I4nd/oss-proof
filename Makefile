export LEAN_NUM_THREADS ?= 3
export PATH := $(HOME)/.elan/bin:$(PATH)
LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)

# Every part builds and checks on its own: the framework, then each project. A project is a
# directory lean/projects/<Name> with a Tool.lean; it is "proved" once it has a Proof.lean.
#   make build                 everything          make build P=Example      one project
#   make check P="Zlib Example"                    make framework            the framework libraries only
PROJECTS := $(patsubst lean/projects/%/Tool.lean,%,$(wildcard lean/projects/*/Tool.lean))
PROVED   := $(patsubst lean/projects/%/Proof.lean,%,$(wildcard lean/projects/*/Proof.lean))
PARTIAL  := $(filter-out $(PROVED),$(patsubst lean/projects/%/Proof/Partial.lean,%,$(wildcard lean/projects/*/Proof/Partial.lean)))
P ?= $(PROJECTS)
tool = $(shell echo $(1) | tr A-Z a-z)
proofModule = $(if $(filter $(1),$(PROVED)),$(1).Proof,$(if $(filter $(1),$(PARTIAL)),$(1).Proof.Partial))

.PHONY: framework build check check-external binary-equal

# The machine, the C language and both proof engines. Warnings are errors.
framework:
	$(LAKE) build --wfail Machine C99 C99.Spec C99.DSL C99.Proof C99.Tool VCGen SepLogic

# A project: its code, its statement, its tool and, if it has one, its whole proof.
build: $(addprefix build-,$(P))
build-%: framework
	$(LAKE) build --wfail $* $*.Safety $(call proofModule,$*) $(call tool,$*)

# The proof gates of a proved project: the trusted-base audit (layering, line budgets, no
# `sorry`, only the standard axioms, the theorem states the goal) and a replay of its whole
# proof in a fresh Lean kernel. zlib adds API coverage against the patched zlib.h.
check: $(addprefix check-,$(filter $(P),$(PROVED) $(PARTIAL)))
check-%: build-%
	$(LAKE) exe $(call tool,$*) $(if $(filter $*,$(PROVED)),check-tcb,check-partial)
	$(LAKE) env leanchecker --fresh $(call proofModule,$*)
check-Zlib: api-Zlib
api-Zlib: build-Zlib
	scripts/verify.sh reference build/reference
	$(LAKE) exe zlib check-api build/reference/zlib.h

# A second opinion on the kernel: the project's theorem and everything it depends on, checked
# by con-leche, an independent checker with a machine-checked consistency proof (pinned commit).
check-external: $(addprefix external-,$(filter $(P),$(PROVED)))
external-%: build-%
	scripts/verify.sh external $(call tool,$*)

# The C fidelity gate: the C printed from a project's Lean sources compiles to objects
# byte-identical to its upstream's. Needs the project's tool, not
# its proof. MODE=pinned (pinned Linux Clang) or MODE=compcert selects the compiler.
binary-equal: $(addprefix binary-,$(P))
binary-Zlib: binary_mode = $(MODE)
binary-Libpsl: binary_mode = $(MODE)
binary-Nghttp3: binary_mode = $(filter pinned,$(MODE))
binary-%:
	scripts/verify.sh binary --project $(call tool,$*) $(addprefix --,$(binary_mode))
