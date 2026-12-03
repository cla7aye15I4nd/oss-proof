import OpenSSL.Code.crypto.ec.«curve25519.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/curve25519.c`: bodies proved under an inferred footprint

`equal`, `fe51_0`, `fe51_1`, `fe51_add`, `fe51_copy`, `fe51_neg`, `fe51_sub`, `fe64_0`, `fe64_1`,
`fe64_copy`, `load_3`, `load_4`, `load_6`, `load_7`, `load_8`, `negative`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcCurve25519

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `equal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def equal_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_equal.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_equal.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .int .i8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_equal.retTy rv⌝

theorem equal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "equal" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_equal (equal_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe51_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 5 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe51_0_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_0.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_0.retTy
  ghost := BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.1.perm = .rw ∧ (0 < g.2.2.2.length) ∧ (0 < g.2.2.2.length → 1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).length →    3 <     (((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).set 2 (ofIntCast IntKind.u64 0)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).length →    3 <      (((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).set 2        (ofIntCast IntKind.u64 0)).length →     4 <      ((((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).set 2 (ofIntCast IntKind.u64 0)).set        3 (ofIntCast IntKind.u64 0)).length)⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_0.retTy rv⌝

theorem fe51_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe51_0" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_0 (fe51_0_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3, _hreq4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3 _hreq4
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe51_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 5 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe51_1_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_1.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_1.retTy
  ghost := BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.1.perm = .rw ∧ (0 < g.2.2.2.length) ∧ (0 < g.2.2.2.length → 1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).length →    3 <     (((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).set 2 (ofIntCast IntKind.u64 0)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).length →    3 <      (((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).set 2        (ofIntCast IntKind.u64 0)).length →     4 <      ((((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).set 2 (ofIntCast IntKind.u64 0)).set        3 (ofIntCast IntKind.u64 0)).length)⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_1.retTy rv⌝

theorem fe51_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe51_1" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_1 (fe51_1_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3, _hreq4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3 _hreq4
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe51_add`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 5 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe51_add_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_add.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_add.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.length) ∧ (1 <  (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.set 0    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +       (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (2 <  ((g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.set 0      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +         (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    1    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑g.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +       (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (3 <  (((g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.set 0        (Val.int IntKind.u64         (BitVec.ofInt 64          ((↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +           (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set      1      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑((↑g.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +         (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    2    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑g.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +       (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (4 <  ((((g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.set 0          (Val.int IntKind.u64           (BitVec.ofInt 64            ((↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +             (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set        1        (Val.int IntKind.u64         (BitVec.ofInt 64          ((↑((↑g.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +           (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set      2      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑((↑g.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +         (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    3    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑g.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +       (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length)⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    BlockInfo g.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_add.retTy rv⌝

theorem fe51_add_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe51_add" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_add (fe51_add_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2, v4, v6, v8, v1, v3, v5, v7, v9, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hreq0, _hreq1, _hreq2, _hreq3, _hreq4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hreq0 _hreq1 _hreq2 _hreq3 _hreq4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe51_copy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 5 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe51_copy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_copy.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_copy.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.2.length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.2.length → 1 < (g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.2.length →  1 < (g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).length →   2 < ((g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.2.length →  1 < (g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).length →   2 < ((g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).length →    3 < (((g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).set 2 (Val.int IntKind.u64 g.2.2.2.2.2.2.2.1)).length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.2.length →  1 < (g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).length →   2 < ((g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).length →    3 <      (((g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).set 2        (Val.int IntKind.u64 g.2.2.2.2.2.2.2.1)).length →     4 <      ((((g.2.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).set 2 (Val.int IntKind.u64 g.2.2.2.2.2.2.2.1)).set 3        (Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1)).length)⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    BlockInfo g.1 g.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_copy.retTy rv⌝

theorem fe51_copy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe51_copy" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_copy (fe51_copy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, v4, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1, _hreq2, _hreq3, _hreq4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1 _hreq2 _hreq3 _hreq4
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe51_neg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 5 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe51_neg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_neg.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_neg.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.2.length) ∧ (1 <  (g.2.2.2.2.2.2.2.2.2.2.2.set 0    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑9007199254740916 : Int) - (↑((↑g.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (2 <  ((g.2.2.2.2.2.2.2.2.2.2.2.set 0      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑9007199254740916 : Int) - (↑((↑g.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    1    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑9007199254740988 : Int) - (↑((↑g.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (3 <  (((g.2.2.2.2.2.2.2.2.2.2.2.set 0        (Val.int IntKind.u64         (BitVec.ofInt 64          ((↑9007199254740916 : Int) -           (↑((↑g.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set      1      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑9007199254740988 : Int) - (↑((↑g.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    2    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑9007199254740988 : Int) - (↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (4 <  ((((g.2.2.2.2.2.2.2.2.2.2.2.set 0          (Val.int IntKind.u64           (BitVec.ofInt 64            ((↑9007199254740916 : Int) -             (↑((↑g.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set        1        (Val.int IntKind.u64         (BitVec.ofInt 64          ((↑9007199254740988 : Int) -           (↑((↑g.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set      2      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑9007199254740988 : Int) - (↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    3    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑9007199254740988 : Int) - (↑((↑g.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length)⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    BlockInfo g.1 g.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_neg.retTy rv⌝

theorem fe51_neg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe51_neg" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_neg (fe51_neg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, v4, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1, _hreq2, _hreq3, _hreq4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1 _hreq2 _hreq3 _hreq4
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe51_sub`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 5 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe51_sub_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_sub.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_sub.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.length) ∧ (1 <  (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.set 0    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑9007199254740916 : Int)) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int) -       (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (2 <  ((g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.set 0      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑9007199254740916 : Int)) %                 (↑18446744073709551616 : Int)).toNat :              Int) %             (↑18446744073709551616 : Int)).toNat :          Int) -         (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    1    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑9007199254740988 : Int)) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int) -       (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (3 <  (((g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.set 0        (Val.int IntKind.u64         (BitVec.ofInt 64          ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +                    (↑9007199254740916 : Int)) %                   (↑18446744073709551616 : Int)).toNat :                Int) %               (↑18446744073709551616 : Int)).toNat :            Int) -           (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set      1      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑9007199254740988 : Int)) %                 (↑18446744073709551616 : Int)).toNat :              Int) %             (↑18446744073709551616 : Int)).toNat :          Int) -         (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    2    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑9007199254740988 : Int)) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int) -       (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length) ∧ (4 <  ((((g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.set 0          (Val.int IntKind.u64           (BitVec.ofInt 64            ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +                      (↑9007199254740916 : Int)) %                     (↑18446744073709551616 : Int)).toNat :                  Int) %                 (↑18446744073709551616 : Int)).toNat :              Int) -             (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set        1        (Val.int IntKind.u64         (BitVec.ofInt 64          ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +                    (↑9007199254740988 : Int)) %                   (↑18446744073709551616 : Int)).toNat :                Int) %               (↑18446744073709551616 : Int)).toNat :            Int) -           (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set      2      (Val.int IntKind.u64       (BitVec.ofInt 64        ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑9007199254740988 : Int)) %                 (↑18446744073709551616 : Int)).toNat :              Int) %             (↑18446744073709551616 : Int)).toNat :          Int) -         (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).set    3    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑(((↑((↑g.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑9007199254740988 : Int)) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int) -       (↑((↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int))))).length)⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    BlockInfo g.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_sub.retTy rv⌝

theorem fe51_sub_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe51_sub" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe51_sub (fe51_sub_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2, v4, v6, v8, v1, v3, v5, v7, v9, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hreq0, _hreq1, _hreq2, _hreq3, _hreq4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hreq0 _hreq1 _hreq2 _hreq3 _hreq4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe64_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe64_0_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_0.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_0.retTy
  ghost := BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.1.perm = .rw ∧ (0 < g.2.2.2.length) ∧ (0 < g.2.2.2.length → 1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).length →    3 <     (((g.2.2.2.set 0 (ofIntCast IntKind.u64 0)).set 1 (ofIntCast IntKind.u64 0)).set 2 (ofIntCast IntKind.u64 0)).length)⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_0.retTy rv⌝

theorem fe64_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe64_0" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_0 (fe64_0_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe64_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe64_1_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_1.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_1.retTy
  ghost := BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.1.perm = .rw ∧ (0 < g.2.2.2.length) ∧ (0 < g.2.2.2.length → 1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).length) ∧ (0 < g.2.2.2.length →  1 < (g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).length →   2 < ((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).length →    3 <     (((g.2.2.2.set 0 (ofIntCast IntKind.u64 1)).set 1 (ofIntCast IntKind.u64 0)).set 2 (ofIntCast IntKind.u64 0)).length)⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_1.retTy rv⌝

theorem fe64_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe64_1" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_1 (fe64_1_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fe64_copy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fe64_copy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_copy.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_copy.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.length → 1 < (g.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.length →  1 < (g.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).length →   2 < ((g.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.length →  1 < (g.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).length →   2 < ((g.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).length →    3 < (((g.2.2.2.2.2.2.2.2.2.2.set 0 (Val.int IntKind.u64 g.2.2.2.2.2.1)).set 1 (Val.int IntKind.u64 g.2.2.2.2.2.2.1)).set 2 (Val.int IntKind.u64 g.2.2.2.2.2.2.2.1)).length)⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    BlockInfo g.1 g.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_copy.retTy rv⌝

theorem fe64_copy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "fe64_copy" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_fe64_copy (fe64_copy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `load_3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def load_3_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_3.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_3.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_3.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)

theorem load_3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "load_3" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_3 (load_3_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `load_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def load_4_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_4.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_4.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_4.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)

theorem load_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "load_4" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_4 (load_4_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `load_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def load_6_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_6.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_6.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 5 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_6.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2)

theorem load_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "load_6" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_6 (load_6_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, v4, v5⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `load_7`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def load_7_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_7.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_7.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 6 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 6) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_7.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 6) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2)

theorem load_7_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "load_7" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_7 (load_7_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, v4, v5, v6⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `load_8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def load_8_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_8.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_8.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 7 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 6) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 7) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_8.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 6) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 7) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2)

theorem load_8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "load_8" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_load_8 (load_8_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, v4, v5, v6, v7⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `negative`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def negative_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_negative.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.Curve25519.sourceTU_fn_negative.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.Curve25519.sourceTU_fn_negative.retTy rv⌝

theorem negative_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "negative" OpenSSL.CryptoEc.Curve25519.sourceTU_fn_negative (negative_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEcCurve25519
