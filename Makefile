export LEAN_NUM_THREADS ?= 3
export PATH := $(HOME)/.elan/bin:$(PATH)
LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)

# Every part builds and checks on its own: the framework, then each project. A project is a
# directory lean/projects/<Name> with a Tool.lean; it is "proved" once it has a Proof.lean.
#   make build                 everything          make build P=Example      one project
#   make check P="Zlib Example"                    make framework            the three libraries only
PROJECTS := $(patsubst lean/projects/%/Tool.lean,%,$(wildcard lean/projects/*/Tool.lean))
PROVED   := $(patsubst lean/projects/%/Proof.lean,%,$(wildcard lean/projects/*/Proof.lean))
P ?= $(PROJECTS)
tool = $(shell echo $(1) | tr A-Z a-z)
proved = $(filter $(1),$(PROVED))

.PHONY: framework build check check-external binary-equal

# The framework: the machine, the C language, the proof engine. Warnings are errors.
framework:
	$(LAKE) build --wfail Machine C99 C99.Spec C99.ContractSafety C99.DSL C99.Proof C99.Tool VCGen VCGen.Stateless

# A project: its code, its statement, its tool and, if it has one, its whole proof.
build: $(addprefix build-,$(P))
build-%: framework
	$(LAKE) build --wfail $* $*.Safety $(if $(call proved,$*),$*.Proof) $(call tool,$*)

# The proof gates of a proved project: the trusted-base audit (layering, line budgets, no
# `sorry`, only the standard axioms, the theorem states the goal) and a replay of its whole
# proof in a fresh Lean kernel. zlib adds API coverage against the patched zlib.h.
check: $(addprefix check-,$(filter $(P),$(PROVED)))
check-%: build-%
	$(LAKE) exe $(call tool,$*) check-tcb
	$(LAKE) env leanchecker --fresh $*.Proof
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
# its proof. MODE=pinned selects the audited Linux Clang for zlib, Brotli and zstd.
# zlib also supports MODE=compcert.
binary-equal: $(addprefix binary-,$(P))
binary-%:
	scripts/verify.sh binary --project $(call tool,$*) $(if $(filter Zlib,$*),$(if $(MODE),--$(MODE)))
binary-Brotli binary-Zstd: binary-%:
	scripts/verify.sh binary --project $(call tool,$*) $(if $(filter pinned,$(MODE)),--pinned)

# Complete object coverage of the decoder or the full static libraries in the selected build.
decoder-objects-Brotli decoder-objects-Zstd: decoder-objects-%:
	scripts/verify.sh binary --project $(call tool,$*) decoder $(if $(filter pinned,$(MODE)),--pinned)
full-objects-Brotli full-objects-Zstd: full-objects-%:
	scripts/verify.sh binary --project $(call tool,$*) full $(if $(filter pinned,$(MODE)),--pinned)

# Batch translation of a pinned reference configuration. REPORT_DIR must be new.
TRANSLATION_FRONTEND ?= build/translation-frontend
REPORT_DIR ?= build/translation-$(PROJECT)
PYTHON ?= python3
TRANSLATION_JOBS ?= 2
TRANSLATION_TIMEOUT ?= 600
.PHONY: translate
translate:
	@test -n "$(PROJECT)" || { echo 'Set PROJECT to a configured translation project in lakefile.toml'; exit 2; }
	$(PYTHON) scripts/translation_build.py frontend "$(TRANSLATION_FRONTEND)"
	$(PYTHON) scripts/translation_build.py "$(PROJECT)" "$(REPORT_DIR)"
	$(PYTHON) scripts/translation_batch.py run --jobs $(TRANSLATION_JOBS) --timeout $(TRANSLATION_TIMEOUT) --export "$(REPORT_DIR)/results/frontend/matched" --build "$(REPORT_DIR)/build.json" --frontend "$(TRANSLATION_FRONTEND)" --out "$(REPORT_DIR)/results"
	$(PYTHON) scripts/translation_batch.py emit --jobs $(TRANSLATION_JOBS) --timeout $(TRANSLATION_TIMEOUT) --engine proof --frontend "$(TRANSLATION_FRONTEND)" --out "$(REPORT_DIR)/results"
	$(PYTHON) scripts/translation_batch.py compare --jobs $(TRANSLATION_JOBS) --timeout $(TRANSLATION_TIMEOUT) --engine proof --export "$(REPORT_DIR)/results/proof/matched" --frontend "$(TRANSLATION_FRONTEND)" --out "$(REPORT_DIR)/results"

# Full local roadmap round: bounded project workers, per-project logs and a summary after each round.
TRANSLATION_ROUNDS ?= 1
TRANSLATION_WORKERS ?= 3
TRANSLATION_PYTHON ?= $(PYTHON)
TRANSLATION_ROUND_DIR ?= build/translation-rounds/$(shell date +%Y%m%d-%H%M%S)
TRANSLATION_ROUND_JOBS ?= 1
.PHONY: translation-round
translation-round:
	$(TRANSLATION_PYTHON) scripts/translation_round.py --python $(TRANSLATION_PYTHON) --out "$(TRANSLATION_ROUND_DIR)" --rounds $(TRANSLATION_ROUNDS) --workers $(TRANSLATION_WORKERS) --jobs $(TRANSLATION_ROUND_JOBS) --timeout $(TRANSLATION_TIMEOUT) $(if $(PREVIOUS),--previous "$(PREVIOUS)")
