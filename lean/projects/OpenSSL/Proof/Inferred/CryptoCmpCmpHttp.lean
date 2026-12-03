import OpenSSL.Code.crypto.cmp.«cmp_http.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/cmp/cmp_http.c`: bodies proved under an inferred footprint

`keep_alive`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCmpCmpHttp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `keep_alive`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def keep_alive_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpHttp.sourceTU_fn_keep_alive.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpHttp.sourceTU_fn_keep_alive.retTy
  ghost := BitVec 32 × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpHttp.sourceTU_fn_keep_alive.retTy rv⌝

theorem keep_alive_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "keep_alive" OpenSSL.CryptoCmp.CmpHttp.sourceTU_fn_keep_alive (keep_alive_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCmpCmpHttp
