import OpenSSL.Code.crypto.dh.«dh_group_params.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/dh/dh_group_params.c`: bodies proved under an inferred footprint

`DH_get_nid`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoDhDhGroupParams

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DH_get_nid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get_nid_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhGroupParams.sourceTU_fn_DH_get_nid.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhGroupParams.sourceTU_fn_DH_get_nid.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 60 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 60) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhGroupParams.sourceTU_fn_DH_get_nid.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 60) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem DH_get_nid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "params" = some (8, (.typedef "FFC_PARAMS" (.structTy "ffc_params_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ffc_params_st") "nid" = some (52, (.int .i32))) :
    PCMBodyValid prog cfg ext n "DH_get_nid" OpenSSL.CryptoDh.DhGroupParams.sourceTU_fn_DH_get_nid (DH_get_nid_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoDhDhGroupParams
