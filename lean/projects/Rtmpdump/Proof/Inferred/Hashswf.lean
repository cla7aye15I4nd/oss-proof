import Rtmpdump.Code.librtmp.«hashswf.c»
import SepLogic.PCM.AutoSegment

/-!
# `librtmp/hashswf.c`: bodies proved under an inferred footprint

`RTMP_HashSWF`, `__bswap_16`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Rtmpdump/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Rtmpdump.Proof.Inferred.Hashswf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_HashSWF`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_HashSWF_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Hashswf.hashswfTU_fn_RTMP_HashSWF.params.map (·.ty)
  retTy := Rtmpdump.Hashswf.hashswfTU_fn_RTMP_HashSWF.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Hashswf.hashswfTU_fn_RTMP_HashSWF.retTy rv⌝

theorem RTMP_HashSWF_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "RTMP_HashSWF" Rtmpdump.Hashswf.hashswfTU_fn_RTMP_HashSWF (RTMP_HashSWF_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __bswap_16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Hashswf.hashswfTU_fn___bswap_16.params.map (·.ty)
  retTy := Rtmpdump.Hashswf.hashswfTU_fn___bswap_16.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Hashswf.hashswfTU_fn___bswap_16.retTy rv⌝

theorem __bswap_16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_16" Rtmpdump.Hashswf.hashswfTU_fn___bswap_16 (__bswap_16_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Rtmpdump.Proof.Inferred.Hashswf
