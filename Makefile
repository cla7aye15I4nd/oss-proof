export LEAN_NUM_THREADS ?= 3
export PATH := $(HOME)/.elan/bin:$(HOME)/.cargo/bin:$(PATH)
LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)
CARGO ?= $(shell command -v cargo 2>/dev/null || echo $(HOME)/.cargo/bin/cargo)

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

.PHONY: framework build check check-external check-symbols binary-equal

# The machine, the C language and both proof engines. Warnings are errors.
framework:
	$(LAKE) build --wfail Machine C99 C99.Spec C99.ContractSafety C99.DSL C99.Proof C99.Tool VCGen VCGen.Stateless SepLogic

# A project: its code, its statement, its tool and, if it has one, its whole proof.
build: $(addprefix build-,$(P))
build-%: framework
	$(LAKE) build --wfail $* $*.Safety $(call proofModule,$*) $(call tool,$*)

# Fresh-kernel replay mode for proved projects:
#   cone (default): export the exact transitive cone of the final theorem via `leanexport` and
#                   replay it in the unmodified official Lean 4 kernel (`leanchecker --from-export`).
#                   ~10x faster and ~28x less RAM than full-module replay.
#   full:           replay every transitive module including meta/tactic imports (`leanchecker --fresh`).
CHECK_FRESH_MODE ?= cone

# The proof gates of a proved project: the trusted-base audit (layering, line budgets, no
# `sorry`, only the standard axioms, the theorem states the goal) and a replay of its whole
# proof in a fresh Lean kernel. zlib adds API coverage against the patched zlib.h.
check: $(addprefix check-,$(filter $(P),$(PROVED) $(PARTIAL)))
check-%: build-%
	$(LAKE) exe $(call tool,$*) $(if $(filter $*,$(PROVED)),check-tcb,check-partial)
	@if [ "$(CHECK_FRESH_MODE)" = "cone" ] && [ -n "$(filter $*,$(PROVED))" ]; then \
	  set -eu; \
	  set -- $$($(LAKE) exe $(call tool,$*) theorem); \
	  tmp=$$(mktemp "$${TMPDIR:-/tmp}/oss-proof-cone-$*.XXXXXX.ndjson"); \
	  trap 'rm -f "$$tmp"' EXIT; \
	  $(LAKE) env leanexport "$$1" -- "$$2" > "$$tmp"; \
	  $(LAKE) env leanchecker --from-export "$$tmp"; \
	else \
	  $(LAKE) env leanchecker --fresh $(call proofModule,$*); \
	fi
check-Zlib: api-Zlib
api-Zlib: build-Zlib
	scripts/verify.sh reference build/reference
	$(LAKE) exe zlib check-api build/reference/zlib.h
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	  cp build/reference/zconf.h "$$tmp/"; \
	  sed -e 's/const char \* ZEXPORT zlibVersion(void)/void ZEXPORT zlibVersion(void)/' \
	      -e 's/gzprintf(gzFile file, const char \*format, \.\.\.)/gzprintf(gzFile file, const char *format)/' \
	      -e 's/inflateValidate(z_streamp, int)/inflateValidate(z_streamp, unsigned)/' \
	      build/reference/zlib.h > "$$tmp/zlib.h"; \
	  if $(LAKE) exe zlib check-api "$$tmp/zlib.h" > "$$tmp/log" 2>&1; then \
	    echo 'check-api accepted incompatible header declarations' >&2; exit 1; fi; \
	  for fn in zlibVersion gzprintf inflateValidate; do \
	    grep -q "$$fn signature mismatch" "$$tmp/log" || { cat "$$tmp/log" >&2; exit 1; }; done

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
binary-Libidn2: binary_mode = $(filter pinned,$(MODE))
binary-Libssh2: binary_mode = $(filter pinned,$(MODE))
binary-Libunistring: binary_mode = $(filter pinned,$(MODE))
binary-Brotli: binary_mode = $(filter pinned,$(MODE))
binary-Curl: binary_mode = $(filter pinned,$(MODE))
binary-Krb5: binary_mode = $(filter pinned,$(MODE))
binary-Nghttp2: binary_mode = $(filter pinned,$(MODE))
binary-Nghttp3: binary_mode = $(filter pinned,$(MODE))
binary-Ngtcp2: binary_mode = $(filter pinned,$(MODE))
binary-OpenLDAP: binary_mode = $(filter pinned,$(MODE))
binary-OpenSSL: binary_mode = $(filter pinned,$(MODE))
binary-Rtmpdump: binary_mode = $(filter pinned,$(MODE))
binary-Zstd: binary_mode = $(filter pinned,$(MODE))
binary-%:
	scripts/verify.sh binary --project $(call tool,$*) $(addprefix --,$(binary_mode))

# Complete object coverage of the decoder or the full static libraries in the selected build.
decoder-objects-Brotli decoder-objects-Zstd: decoder-objects-%:
	scripts/verify.sh binary --project $(call tool,$*) decoder $(if $(filter pinned,$(MODE)),--pinned)
full-objects-Brotli full-objects-Zstd: full-objects-%:
	scripts/verify.sh binary --project $(call tool,$*) full $(if $(filter pinned,$(MODE)),--pinned)

# Batch translation of a pinned reference configuration. REPORT_DIR must be new.
TRANSLATION_FRONTEND ?= build/translation-frontend
REPORT_DIR ?= build/translation-$(PROJECT)
OSS_PROOF ?= tools/target/release/oss-proof
TRANSLATION_JOBS ?= 2
TRANSLATION_TIMEOUT ?= 600
.PHONY: translate
translate:
	@test -n "$(PROJECT)" || { echo 'Set PROJECT to a configured translation project in lakefile.toml'; exit 2; }
	$(CARGO) build --release --manifest-path tools/Cargo.toml
	$(OSS_PROOF) translate build frontend "$(TRANSLATION_FRONTEND)"
	$(OSS_PROOF) translate build "$(PROJECT)" "$(REPORT_DIR)"
	$(OSS_PROOF) translate-batch run --jobs $(TRANSLATION_JOBS) --timeout $(TRANSLATION_TIMEOUT) --export "$(REPORT_DIR)/results/frontend/matched" --build "$(REPORT_DIR)/build.json" --frontend "$(TRANSLATION_FRONTEND)" --out "$(REPORT_DIR)/results"
	$(OSS_PROOF) translate-batch emit --jobs $(TRANSLATION_JOBS) --timeout $(TRANSLATION_TIMEOUT) --engine proof --frontend "$(TRANSLATION_FRONTEND)" --out "$(REPORT_DIR)/results"
	$(OSS_PROOF) translate-batch compare --jobs $(TRANSLATION_JOBS) --timeout $(TRANSLATION_TIMEOUT) --engine proof --export "$(REPORT_DIR)/results/proof/matched" --frontend "$(TRANSLATION_FRONTEND)" --out "$(REPORT_DIR)/results"

# Full local roadmap round: bounded project workers, per-project logs and a summary after each round.
TRANSLATION_ROUNDS ?= 1
TRANSLATION_WORKERS ?= 3
TRANSLATION_ROUND_DIR ?= build/translation-rounds/$(shell date +%Y%m%d-%H%M%S)
TRANSLATION_ROUND_JOBS ?= 1
.PHONY: translation-round
translation-round:
	$(CARGO) build --release --manifest-path tools/Cargo.toml
	$(OSS_PROOF) translate round --out "$(TRANSLATION_ROUND_DIR)" --rounds $(TRANSLATION_ROUNDS) --workers $(TRANSLATION_WORKERS) --jobs $(TRANSLATION_ROUND_JOBS) --timeout $(TRANSLATION_TIMEOUT) $(if $(PREVIOUS),--previous "$(PREVIOUS)")

# Unified ELF export symbol and external libc import coverage audit (pure std Rust CLI).
SYMBOL_AUDIT_FLAGS ?=
check-symbols:
	$(CARGO) run --release --manifest-path tools/Cargo.toml -- symbol-audit --all $(SYMBOL_AUDIT_FLAGS)
