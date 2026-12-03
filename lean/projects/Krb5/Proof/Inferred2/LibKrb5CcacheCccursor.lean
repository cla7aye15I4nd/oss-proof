import Krb5.Code.src.lib.krb5.ccache.«cccursor.c»
import Krb5.Proof.Inferred.LibKrb5KrbKerrs
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/ccache/cccursor.c`: bodies that call functions

`save_first_error`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibKrb5CcacheCccursor

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `save_first_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_save_ctx_error`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def save_first_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Cccursor.sourceTU_fn_save_first_error.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Cccursor.sourceTU_fn_save_first_error.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 152) (.int .i64) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 160) (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.int .i64) (.int .i64 g.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 8) (.ptr (.int .i8))
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Cccursor.sourceTU_fn_save_first_error.retTy rv⌝

theorem save_first_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "save_first_error" ++ prog.globalEnv).lookup "k5_save_ctx_error" = none)
    (hce0 : enumConst? prog.tags "k5_save_ctx_error" = none)
    (hcp0 : prog.fnProtos "k5_save_ctx_error" = some ((Krb5.Proof.Inferred.LibKrb5KrbKerrs.k5_save_ctx_error_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibKrb5KrbKerrs.k5_save_ctx_error_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibKrb5KrbKerrs.k5_save_ctx_error_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_save_ctx_error" (Krb5.Proof.Inferred.LibKrb5KrbKerrs.k5_save_ctx_error_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "errinfo") "code" = some (0, (.int .i64))) :
    PCMBodyValid prog cfg ext n "save_first_error" Krb5.LibKrb5Ccache.Cccursor.sourceTU_fn_save_first_error (save_first_error_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, v1, v2, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5CcacheCccursor
