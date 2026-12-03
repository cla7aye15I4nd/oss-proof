import Krb5.Code.src.lib.gssapi.krb5.«lucid_context.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/lucid_context.c`: bodies that call functions

`free_external_lucid_ctx_v1`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5LucidContext

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `free_external_lucid_ctx_v1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free_lucid_key_data`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def free_external_lucid_ctx_v1_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.LucidContext.sourceTU_fn_free_external_lucid_ctx_v1.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.LucidContext.sourceTU_fn_free_external_lucid_ctx_v1.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × G0 × G0 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 40 + 8) : Int))] ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 64 + 8) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 64 + 24) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.LucidContext.sourceTU_fn_free_external_lucid_ctx_v1.retTy rv⌝

theorem free_external_lucid_ctx_v1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "free_external_lucid_ctx_v1" ++ prog.globalEnv).lookup "free_lucid_key_data" = none)
    (hce0 : enumConst? prog.tags "free_lucid_key_data" = none)
    (hcp0 : prog.fnProtos "free_lucid_key_data" = some ((PCMFnSpec.handed [(.ptr (.typedef "gss_krb5_lucid_key_t" (.structTy "gss_krb5_lucid_key")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "gss_krb5_lucid_key_t" (.structTy "gss_krb5_lucid_key")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "gss_krb5_lucid_key_t" (.structTy "gss_krb5_lucid_key")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free_lucid_key_data" (PCMFnSpec.handed [(.ptr (.typedef "gss_krb5_lucid_key_t" (.structTy "gss_krb5_lucid_key")))] false .void P0))
    (hcl1 : (prog.fnStatics "free_external_lucid_ctx_v1" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_krb5_lucid_context_v1") "protocol" = some (32, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_krb5_lucid_context_v1") "rfc1964_kd" = some (40, (.typedef "gss_krb5_rfc1964_keydata_t" (.structTy "gss_krb5_rfc1964_keydata"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "gss_krb5_rfc1964_keydata") "ctx_key" = some (8, (.typedef "gss_krb5_lucid_key_t" (.structTy "gss_krb5_lucid_key"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "gss_krb5_lucid_context_v1") "cfx_kd" = some (64, (.typedef "gss_krb5_cfx_keydata_t" (.structTy "gss_krb5_cfx_keydata"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "gss_krb5_cfx_keydata") "ctx_key" = some (8, (.typedef "gss_krb5_lucid_key_t" (.structTy "gss_krb5_lucid_key"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "gss_krb5_cfx_keydata") "have_acceptor_subkey" = some (0, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl6 : fieldLayout? prog.tags (.structTy "gss_krb5_cfx_keydata") "acceptor_subkey" = some (24, (.typedef "gss_krb5_lucid_key_t" (.structTy "gss_krb5_lucid_key")))) :
    PCMBodyValid prog cfg ext n "free_external_lucid_ctx_v1" Krb5.LibGssapiKrb5.LucidContext.sourceTU_fn_free_external_lucid_ctx_v1 (free_external_lucid_ctx_v1_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiKrb5LucidContext
