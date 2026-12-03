import OpenLDAP.Code.libraries.liblutil.«md5.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/liblutil/md5.c`: bodies proved under an inferred footprint

`getu32`, `putu32`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LiblutilMd5

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `getu32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def getu32_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Liblutil.Md5.sourceTU_fn_getu32.params.map (·.ty)
  retTy := OpenLDAP.Liblutil.Md5.sourceTU_fn_getu32.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Liblutil.Md5.sourceTU_fn_getu32.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)

theorem getu32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "getu32" OpenLDAP.Liblutil.Md5.sourceTU_fn_getu32 (getu32_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v3, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `putu32`: footprint inferred by `pcm_infer_fn`.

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
def putu32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Liblutil.Md5.sourceTU_fn_putu32.params.map (·.ty)
  retTy := OpenLDAP.Liblutil.Md5.sourceTU_fn_putu32.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.length) ∧ (0 < g.2.2.2.2.length → 1 < (g.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 (↑g.1.toNat : Int) }).length) ∧ (2 <  ((g.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 (↑g.1.toNat : Int) }).set 1    { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 256) : Int) }).length) ∧ (3 <  (((g.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 (↑g.1.toNat : Int) }).set 1      { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 256) : Int) }).set    2 { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 65536) : Int) }).length)⌝ ∗
    BlockInfo g.2.1 g.2.2.2.1 ∗
    BytesAt g.2.1 g.2.2.1 Frac.full g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblutil.Md5.sourceTU_fn_putu32.retTy rv⌝

theorem putu32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "putu32" OpenLDAP.Liblutil.Md5.sourceTU_fn_putu32 (putu32_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end OpenLDAP.Proof.Inferred.LiblutilMd5
