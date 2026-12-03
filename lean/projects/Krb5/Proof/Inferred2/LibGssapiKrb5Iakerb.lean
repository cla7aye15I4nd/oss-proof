import Krb5.Code.src.lib.gssapi.krb5.«iakerb.c»
import Krb5.Proof.Inferred.LibGssapiKrb5GssapiKrb5
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/iakerb.c`: bodies that call functions

`iakerb_gss_delete_sec_context`, `iakerb_gss_set_sec_context_option`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5Iakerb

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `iakerb_gss_delete_sec_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iakerb_release_context`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def iakerb_gss_delete_sec_context_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.Iakerb.sourceTU_fn_iakerb_gss_delete_sec_context.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.Iakerb.sourceTU_fn_iakerb_gss_delete_sec_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) g.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) (.ptr .void) ∗
    P0 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.Iakerb.sourceTU_fn_iakerb_gss_delete_sec_context.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) (.ptr .void)

theorem iakerb_gss_delete_sec_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "iakerb_gss_delete_sec_context" ++ prog.globalEnv).lookup "iakerb_release_context" = none)
    (hce0 : enumConst? prog.tags "iakerb_release_context" = none)
    (hcp0 : prog.fnProtos "iakerb_release_context" = some ((PCMFnSpec.handed [(.typedef "iakerb_ctx_id_t" (.ptr (.typedef "iakerb_ctx_id_rec" (.structTy "_iakerb_ctx_id_rec"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "iakerb_ctx_id_t" (.ptr (.typedef "iakerb_ctx_id_rec" (.structTy "_iakerb_ctx_id_rec"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "iakerb_ctx_id_t" (.ptr (.typedef "iakerb_ctx_id_rec" (.structTy "_iakerb_ctx_id_rec"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iakerb_release_context" (PCMFnSpec.handed [(.typedef "iakerb_ctx_id_t" (.ptr (.typedef "iakerb_ctx_id_rec" (.structTy "_iakerb_ctx_id_rec"))))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "length" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "value" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "iakerb_gss_delete_sec_context" Krb5.LibGssapiKrb5.Iakerb.sourceTU_fn_iakerb_gss_delete_sec_context (iakerb_gss_delete_sec_context_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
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

/-- `iakerb_gss_set_sec_context_option`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `krb5_gss_set_sec_context_option`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def iakerb_gss_set_sec_context_option_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.Iakerb.sourceTU_fn_iakerb_gss_set_sec_context_option.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.Iakerb.sourceTU_fn_iakerb_gss_set_sec_context_option.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 48) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) g.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.Iakerb.sourceTU_fn_iakerb_gss_set_sec_context_option.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 48) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) g.2.2.2.2.2.2.2.2.2.2.2

theorem iakerb_gss_set_sec_context_option_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "iakerb_gss_set_sec_context_option" ++ prog.globalEnv).lookup "krb5_gss_set_sec_context_option" = none)
    (hce0 : enumConst? prog.tags "krb5_gss_set_sec_context_option" = none)
    (hcp0 : prog.fnProtos "krb5_gss_set_sec_context_option" = some ((Krb5.Proof.Inferred.LibGssapiKrb5GssapiKrb5.krb5_gss_set_sec_context_option_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibGssapiKrb5GssapiKrb5.krb5_gss_set_sec_context_option_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibGssapiKrb5GssapiKrb5.krb5_gss_set_sec_context_option_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_gss_set_sec_context_option" (Krb5.Proof.Inferred.LibGssapiKrb5GssapiKrb5.krb5_gss_set_sec_context_option_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "_iakerb_ctx_id_rec") "gssc" = some (48, (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))))) :
    PCMBodyValid prog cfg ext n "iakerb_gss_set_sec_context_option" Krb5.LibGssapiKrb5.Iakerb.sourceTU_fn_iakerb_gss_set_sec_context_option (iakerb_gss_set_sec_context_option_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiKrb5Iakerb
