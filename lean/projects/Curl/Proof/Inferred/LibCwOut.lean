import Curl.Code.lib.«cw-out.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/cw-out.c`: bodies proved under an inferred footprint

`cw_out_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCwOut

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cw_out_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cw_out_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CwOut.sourceTU_fn_cw_out_init.params.map (·.ty)
  retTy := Curl.Lib.CwOut.sourceTU_fn_cw_out_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) (.ptr (.structTy "cw_out_buf")) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 40) (.ptr (.structTy "cw_out_buf")) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 48) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CwOut.sourceTU_fn_cw_out_init.retTy rv⌝

theorem cw_out_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cwriter") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cw_out_ctx") "buf" = some (32, (.ptr (.structTy "cw_out_buf"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cw_out_ctx") "tail" = some (40, (.ptr (.structTy "cw_out_buf"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "cw_out_ctx") "buffered_len" = some (48, (.typedef "size_t" (.int .u64))))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cw_out_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cw_out_init" Curl.Lib.CwOut.sourceTU_fn_cw_out_init (cw_out_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred.LibCwOut
