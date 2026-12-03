import Krb5.Code.src.lib.gssapi.mechglue.«g_imp_name.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/mechglue/g_imp_name.c`: bodies that call functions

`val_imp_name_args`.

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

namespace Krb5.Proof.Inferred2.LibGssapiMechglueGImpName

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `val_imp_name_args`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcmp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def val_imp_name_args_inferred_spec (tags : TypeEnv) (b4 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GImpName.sourceTU_fn_val_imp_name_args.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GImpName.sourceTU_fn_val_imp_name_args.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val × BitVec 32 × Val × BitVec 32 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))) ∗
    PointsTo tags b4 0 g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GImpName.sourceTU_fn_val_imp_name_args.retTy rv⌝

theorem val_imp_name_args_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "val_imp_name_args" ++ prog.globalEnv).lookup "memcmp" = none)
    (hce0 : enumConst? prog.tags "memcmp" = none)
    (hcp0 : prog.fnProtos "memcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcmp" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "length" = some (0, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "length" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "value" = some (8, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "elements" = some (8, (.ptr .void)))
    (hgv4 : (prog.fnStatics "val_imp_name_args" ++ prog.globalEnv).lookup "GSS_C_NT_ANONYMOUS" = some (b4, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))) :
    PCMBodyValid prog cfg ext n "val_imp_name_args" Krb5.LibGssapiMechglue.GImpName.sourceTU_fn_val_imp_name_args (val_imp_name_args_inferred_spec prog.tags b4 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b5, o5, q, v5, v6, v2, v7, v4, v8, gc0⟩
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

end Krb5.Proof.Inferred2.LibGssapiMechglueGImpName
