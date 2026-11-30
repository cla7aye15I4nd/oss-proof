export LEAN_NUM_THREADS ?= 3
export PATH := $(HOME)/.elan/bin:$(PATH)
LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)

.PHONY: build check check-external binary-equal

# Everything: the C99 framework, zlib in the C-like language, its statement, the whole proof
# (the import closure of `Zlib.Proof`, ending in `Zlib.Proof.LibzAsm.libz_safety`), the example
# project and the lean2c tool. Warnings are errors.
build:
	$(LAKE) build --wfail C99 C99.Proof VCGen Zlib Zlib.Safety Zlib.Proof Example.Proof lean2c

# The proof gates, for zlib and for the example project: public API coverage against the
# patched zlib.h, the trusted-base audit (LOC budgets, no `sorry`, only the three standard
# axioms reachable) and a replay of the whole proof in a fresh Lean kernel.
check: build
	scripts/verify.sh reference build/reference
	$(LAKE) exe lean2c zlib check-api build/reference/zlib.h
	$(LAKE) exe lean2c zlib check-tcb
	$(LAKE) exe lean2c example check-tcb
	$(LAKE) env leanchecker --fresh Zlib.Proof
	$(LAKE) env leanchecker --fresh Example.Proof

# A second opinion on the kernel: the final theorem and everything it depends on, checked by
# con-leche, an independent checker with a machine-checked consistency proof (pinned commit).
check-external: build
	scripts/verify.sh external

# The C fidelity gate: the emitted C compiles to objects byte-identical to patched zlib's, to the
# example's and, in each of its build groups, to libpsl's. Needs only the emitter, not the proof.
# MODE=pinned (pinned Linux Clang) or MODE=compcert, for zlib.
binary-equal:
	scripts/verify.sh binary $(if $(MODE),--$(MODE))
	scripts/verify.sh binary --project example
	scripts/verify.sh binary --project libpsl
