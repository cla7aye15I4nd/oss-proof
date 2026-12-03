import Krb5.Code.src.lib.gssapi.krb5.«inq_context.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/inq_context.c`: bodies that call functions

`gss_krb5int_inq_sspi_session_key`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5InqContext

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gss_krb5int_inq_sspi_session_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `inq_session_key_result`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_krb5int_inq_sspi_session_key_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.InqContext.sourceTU_fn_gss_krb5int_inq_sspi_session_key.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.InqContext.sourceTU_fn_gss_krb5int_inq_sspi_session_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 176 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 176) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.InqContext.sourceTU_fn_gss_krb5int_inq_sspi_session_key.retTy rv⌝

theorem gss_krb5int_inq_sspi_session_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_krb5int_inq_sspi_session_key" ++ prog.globalEnv).lookup "inq_session_key_result" = none)
    (hce0 : enumConst? prog.tags "inq_session_key_result" = none)
    (hcp0 : prog.fnProtos "inq_session_key_result" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "inq_session_key_result" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "terminated" = some (4, (.bitField (.int .u32) 1 4)))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "established" = some (4, (.bitField (.int .u32) 1 1)))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "have_acceptor_subkey" = some (4, (.bitField (.int .u32) 1 2)))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "acceptor_subkey" = some (176, (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "subkey" = some (48, (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))))) :
    PCMBodyValid prog cfg ext n "gss_krb5int_inq_sspi_session_key" Krb5.LibGssapiKrb5.InqContext.sourceTU_fn_gss_krb5int_inq_sspi_session_key (gss_krb5int_inq_sspi_session_key_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, v3, v2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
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

end Krb5.Proof.Inferred2.LibGssapiKrb5InqContext
