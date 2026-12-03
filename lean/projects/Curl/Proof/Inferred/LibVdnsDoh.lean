import Curl.Code.lib.vdns.«doh.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/vdns/doh.c`: bodies proved under an inferred footprint

`de_cleanup`, `doh_get16bit`, `doh_type2name`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibVdnsDoh

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `de_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def de_cleanup_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVdns.Doh.sourceTU_fn_de_cleanup.params.map (·.ty)
  retTy := Curl.LibVdns.Doh.sourceTU_fn_de_cleanup.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.Doh.sourceTU_fn_de_cleanup.retTy rv⌝

theorem de_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "de_cleanup" Curl.LibVdns.Doh.sourceTU_fn_de_cleanup (de_cleanup_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `doh_get16bit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def doh_get16bit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVdns.Doh.sourceTU_fn_doh_get16bit.params.map (·.ty)
  retTy := Curl.LibVdns.Doh.sourceTU_fn_doh_get16bit.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (g.2.2.1.toNat < g.2.2.2.2.2.length) ∧ (g.2.2.1.toNat < g.2.2.2.2.2.length →  (((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) + (↑1 : Int)) % (↑4294967296 : Int)).toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVdns.Doh.sourceTU_fn_doh_get16bit.retTy rv⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2

theorem doh_get16bit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "doh_get16bit" Curl.LibVdns.Doh.sourceTU_fn_doh_get16bit (doh_get16bit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `doh_type2name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def doh_type2name_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVdns.Doh.sourceTU_fn_doh_type2name.params.map (·.ty)
  retTy := Curl.LibVdns.Doh.sourceTU_fn_doh_type2name.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.Doh.sourceTU_fn_doh_type2name.retTy rv⌝

theorem doh_type2name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "doh_type2name" Curl.LibVdns.Doh.sourceTU_fn_doh_type2name (doh_type2name_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibVdnsDoh
