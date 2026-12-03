import Krb5.Code.src.lib.kadm5.«kadm_rpc_xdr.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/kadm5/kadm_rpc_xdr.c`: bodies that call functions

`xdr_calias_arg`, `xdr_chpass_arg`, `xdr_chrand_arg`, `xdr_cpol_arg`, `xdr_cprinc_arg`,
`xdr_dpol_arg`, `xdr_dprinc_arg`, `xdr_generic_ret`, `xdr_getpkeys_arg`, `xdr_getprivs_ret`,
`xdr_gpol_arg`, `xdr_gpol_ret`, `xdr_gpols_arg`, `xdr_gprinc_arg`, `xdr_gprinc_ret`,
`xdr_gprincs_arg`, `xdr_gstrings_arg`, `xdr_kadm5_key_data`, `xdr_kadm5_policy_ent_rec`,
`xdr_kadm5_principal_ent_rec`, `xdr_krb5_deltat`, `xdr_krb5_enctype`, `xdr_krb5_flags`,
`xdr_krb5_key_salt_tuple`, `xdr_krb5_kvno`, `xdr_krb5_octet`, `xdr_krb5_salttype`,
`xdr_krb5_string_attr`, `xdr_krb5_timestamp`, `xdr_krb5_ui_4`, `xdr_mpol_arg`, `xdr_mprinc_arg`,
`xdr_purgekeys_arg`, `xdr_rprinc_arg`, `xdr_sstring_arg`, `xdr_ui_4`.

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

namespace Krb5.Proof.Inferred2.LibKadm5KadmRpcXdr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_calias_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_calias_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_calias_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_calias_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_calias_arg.retTy rv⌝

theorem xdr_calias_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_calias_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_calias_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "calias_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "calias_arg") "alias" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "calias_arg") "target" = some (16, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) :
    PCMBodyValid prog cfg ext n "xdr_calias_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_calias_arg (xdr_calias_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_chpass_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`, `xdr_nullstring`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_chpass_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_chpass_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_chpass_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_chpass_arg.retTy rv⌝

theorem xdr_chpass_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_chpass_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_chpass_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_chpass_arg" ++ prog.globalEnv).lookup "xdr_nullstring" = none)
    (hce2 : enumConst? prog.tags "xdr_nullstring" = none)
    (hcp2 : prog.fnProtos "xdr_nullstring" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "xdr_nullstring" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "chpass_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "chpass_arg") "princ" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "chpass_arg") "pass" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "xdr_chpass_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_chpass_arg (xdr_chpass_arg_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_chrand_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_chrand_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_chrand_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_chrand_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_chrand_arg.retTy rv⌝

theorem xdr_chrand_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_chrand_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_chrand_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "chrand_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "chrand_arg") "princ" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) :
    PCMBodyValid prog cfg ext n "xdr_chrand_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_chrand_arg (xdr_chrand_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_cpol_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `_xdr_kadm5_policy_ent_rec`, `gssrpc_xdr_long`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_cpol_arg_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_cpol_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_cpol_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int)),  ofIntCast IntKind.i32 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 112) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_cpol_arg.retTy rv⌝

theorem xdr_cpol_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_cpol_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_cpol_arg" ++ prog.globalEnv).lookup "_xdr_kadm5_policy_ent_rec" = none)
    (hce1 : enumConst? prog.tags "_xdr_kadm5_policy_ent_rec" = none)
    (hcp1 : prog.fnProtos "_xdr_kadm5_policy_ent_rec" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "_xdr_kadm5_policy_ent_rec" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_cpol_arg" ++ prog.globalEnv).lookup "gssrpc_xdr_long" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_long" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_long" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_long" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "cpol_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cpol_arg") "rec" = some (8, (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cpol_arg") "mask" = some (112, (.int .i64))) :
    PCMBodyValid prog cfg ext n "xdr_cpol_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_cpol_arg (xdr_cpol_arg_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_cprinc_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `_xdr_kadm5_principal_ent_rec`, `gssrpc_xdr_long`, `xdr_nullstring`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_cprinc_arg_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_cprinc_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_cprinc_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int)),  ofIntCast IntKind.i32 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 112) : Int))] ∗
    P3 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 120) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_cprinc_arg.retTy rv⌝

theorem xdr_cprinc_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_cprinc_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_cprinc_arg" ++ prog.globalEnv).lookup "_xdr_kadm5_principal_ent_rec" = none)
    (hce1 : enumConst? prog.tags "_xdr_kadm5_principal_ent_rec" = none)
    (hcp1 : prog.fnProtos "_xdr_kadm5_principal_ent_rec" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "_xdr_kadm5_principal_ent_rec" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_cprinc_arg" ++ prog.globalEnv).lookup "gssrpc_xdr_long" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_long" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_long" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_long" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2))
    (hcl3 : (prog.fnStatics "xdr_cprinc_arg" ++ prog.globalEnv).lookup "xdr_nullstring" = none)
    (hce3 : enumConst? prog.tags "xdr_nullstring" = none)
    (hcp3 : prog.fnProtos "xdr_nullstring" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "xdr_nullstring" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "cprinc_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cprinc_arg") "rec" = some (8, (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cprinc_arg") "mask" = some (112, (.int .i64)))
    (hfl3 : fieldLayout? prog.tags (.structTy "cprinc_arg") "passwd" = some (120, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "xdr_cprinc_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_cprinc_arg (xdr_cprinc_arg_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_dpol_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_nullstring`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_dpol_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_dpol_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_dpol_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_dpol_arg.retTy rv⌝

theorem xdr_dpol_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_dpol_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_dpol_arg" ++ prog.globalEnv).lookup "xdr_nullstring" = none)
    (hce1 : enumConst? prog.tags "xdr_nullstring" = none)
    (hcp1 : prog.fnProtos "xdr_nullstring" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_nullstring" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "dpol_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dpol_arg") "name" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "xdr_dpol_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_dpol_arg (xdr_dpol_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_dprinc_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_dprinc_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_dprinc_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_dprinc_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_dprinc_arg.retTy rv⌝

theorem xdr_dprinc_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_dprinc_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_dprinc_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "dprinc_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dprinc_arg") "princ" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) :
    PCMBodyValid prog cfg ext n "xdr_dprinc_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_dprinc_arg (xdr_dprinc_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_generic_ret`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_kadm5_ret_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_generic_ret_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_generic_ret.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_generic_ret.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_generic_ret.retTy rv⌝

theorem xdr_generic_ret_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_generic_ret" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_generic_ret" ++ prog.globalEnv).lookup "xdr_kadm5_ret_t" = none)
    (hce1 : enumConst? prog.tags "xdr_kadm5_ret_t" = none)
    (hcp1 : prog.fnProtos "xdr_kadm5_ret_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_kadm5_ret_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "generic_ret") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "generic_ret") "code" = some (8, (.typedef "kadm5_ret_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "xdr_generic_ret" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_generic_ret (xdr_generic_ret_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_getpkeys_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`, `xdr_krb5_kvno`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_getpkeys_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_getpkeys_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_getpkeys_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_getpkeys_arg.retTy rv⌝

theorem xdr_getpkeys_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_getpkeys_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_getpkeys_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_getpkeys_arg" ++ prog.globalEnv).lookup "xdr_krb5_kvno" = none)
    (hce2 : enumConst? prog.tags "xdr_krb5_kvno" = none)
    (hcp2 : prog.fnProtos "xdr_krb5_kvno" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_kvno" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_kvno" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_kvno" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_kvno" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_kvno" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "getpkeys_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "getpkeys_arg") "princ" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "getpkeys_arg") "kvno" = some (16, (.typedef "krb5_kvno" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "xdr_getpkeys_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_getpkeys_arg (xdr_getpkeys_arg_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_getprivs_ret`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_kadm5_ret_t`, `gssrpc_xdr_long`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_getprivs_ret_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_getprivs_ret.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_getprivs_ret.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_getprivs_ret.retTy rv⌝

theorem xdr_getprivs_ret_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_getprivs_ret" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_getprivs_ret" ++ prog.globalEnv).lookup "xdr_kadm5_ret_t" = none)
    (hce1 : enumConst? prog.tags "xdr_kadm5_ret_t" = none)
    (hcp1 : prog.fnProtos "xdr_kadm5_ret_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_kadm5_ret_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_getprivs_ret" ++ prog.globalEnv).lookup "gssrpc_xdr_long" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_long" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_long" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_long" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "getprivs_ret") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "getprivs_ret") "code" = some (8, (.typedef "kadm5_ret_t" (.int .i64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "getprivs_ret") "privs" = some (16, (.int .i64))) :
    PCMBodyValid prog cfg ext n "xdr_getprivs_ret" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_getprivs_ret (xdr_getprivs_ret_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_gpol_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_nullstring`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_gpol_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpol_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpol_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpol_arg.retTy rv⌝

theorem xdr_gpol_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_gpol_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_gpol_arg" ++ prog.globalEnv).lookup "xdr_nullstring" = none)
    (hce1 : enumConst? prog.tags "xdr_nullstring" = none)
    (hcp1 : prog.fnProtos "xdr_nullstring" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_nullstring" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gpol_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gpol_arg") "name" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "xdr_gpol_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpol_arg (xdr_gpol_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_gpol_ret`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_kadm5_ret_t`, `_xdr_kadm5_policy_ent_rec`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_gpol_ret_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpol_ret.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpol_ret.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 64 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "kadm5_ret_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int)),  ofIntCast IntKind.i32 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpol_ret.retTy rv⌝

theorem xdr_gpol_ret_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_gpol_ret" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_gpol_ret" ++ prog.globalEnv).lookup "xdr_kadm5_ret_t" = none)
    (hce1 : enumConst? prog.tags "xdr_kadm5_ret_t" = none)
    (hcp1 : prog.fnProtos "xdr_kadm5_ret_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_kadm5_ret_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_gpol_ret" ++ prog.globalEnv).lookup "_xdr_kadm5_policy_ent_rec" = none)
    (hce2 : enumConst? prog.tags "_xdr_kadm5_policy_ent_rec" = none)
    (hcp2 : prog.fnProtos "_xdr_kadm5_policy_ent_rec" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "_xdr_kadm5_policy_ent_rec" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "gpol_ret") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gpol_ret") "code" = some (8, (.typedef "kadm5_ret_t" (.int .i64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "gpol_ret") "rec" = some (16, (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t")))) :
    PCMBodyValid prog cfg ext n "xdr_gpol_ret" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpol_ret (xdr_gpol_ret_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_gpols_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_nullstring`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_gpols_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpols_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpols_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpols_arg.retTy rv⌝

theorem xdr_gpols_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_gpols_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_gpols_arg" ++ prog.globalEnv).lookup "xdr_nullstring" = none)
    (hce1 : enumConst? prog.tags "xdr_nullstring" = none)
    (hcp1 : prog.fnProtos "xdr_nullstring" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_nullstring" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gpols_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gpols_arg") "exp" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "xdr_gpols_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gpols_arg (xdr_gpols_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_gprinc_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`, `gssrpc_xdr_long`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_gprinc_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprinc_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprinc_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprinc_arg.retTy rv⌝

theorem xdr_gprinc_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_gprinc_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_gprinc_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_gprinc_arg" ++ prog.globalEnv).lookup "gssrpc_xdr_long" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_long" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_long" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_long" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "gprinc_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gprinc_arg") "princ" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "gprinc_arg") "mask" = some (16, (.int .i64))) :
    PCMBodyValid prog cfg ext n "xdr_gprinc_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprinc_arg (xdr_gprinc_arg_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_gprinc_ret`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_kadm5_ret_t`, `_xdr_kadm5_principal_ent_rec`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_gprinc_ret_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprinc_ret.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprinc_ret.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 64 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "kadm5_ret_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int)),  ofIntCast IntKind.i32 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprinc_ret.retTy rv⌝

theorem xdr_gprinc_ret_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_gprinc_ret" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_gprinc_ret" ++ prog.globalEnv).lookup "xdr_kadm5_ret_t" = none)
    (hce1 : enumConst? prog.tags "xdr_kadm5_ret_t" = none)
    (hcp1 : prog.fnProtos "xdr_kadm5_ret_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_kadm5_ret_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_ret_t" (.int .i64)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_gprinc_ret" ++ prog.globalEnv).lookup "_xdr_kadm5_principal_ent_rec" = none)
    (hce2 : enumConst? prog.tags "_xdr_kadm5_principal_ent_rec" = none)
    (hcp2 : prog.fnProtos "_xdr_kadm5_principal_ent_rec" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "_xdr_kadm5_principal_ent_rec" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "gprinc_ret") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gprinc_ret") "code" = some (8, (.typedef "kadm5_ret_t" (.int .i64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "gprinc_ret") "rec" = some (16, (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t")))) :
    PCMBodyValid prog cfg ext n "xdr_gprinc_ret" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprinc_ret (xdr_gprinc_ret_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_gprincs_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_nullstring`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_gprincs_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprincs_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprincs_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprincs_arg.retTy rv⌝

theorem xdr_gprincs_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_gprincs_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_gprincs_arg" ++ prog.globalEnv).lookup "xdr_nullstring" = none)
    (hce1 : enumConst? prog.tags "xdr_nullstring" = none)
    (hcp1 : prog.fnProtos "xdr_nullstring" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_nullstring" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gprincs_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gprincs_arg") "exp" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "xdr_gprincs_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gprincs_arg (xdr_gprincs_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_gstrings_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_gstrings_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gstrings_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gstrings_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gstrings_arg.retTy rv⌝

theorem xdr_gstrings_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_gstrings_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_gstrings_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gstrings_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gstrings_arg") "princ" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) :
    PCMBodyValid prog cfg ext n "xdr_gstrings_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_gstrings_arg (xdr_gstrings_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_kadm5_key_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_krb5_kvno`, `xdr_krb5_keyblock`, `xdr_krb5_int16`, `gssrpc_xdr_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kadm5_key_data_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_key_data.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_key_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32 + 0) : Int))] ∗
    P3 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32 + 8 + 8) : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32 + 8 + 4) : Int)),  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    ((if IntKind.u32.signed = true then      (BitVec.ofInt IntKind.u32.bits        (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 64).toInt        else (↑(BitVec.ofInt IntKind.u32.bits 64).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u32.bits          (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 64).toInt          else (↑(BitVec.ofInt IntKind.u32.bits 64).toNat : Int))).toNat :       Int)) *     if IntKind.u32.signed = true then      (BitVec.ofInt IntKind.u32.bits        (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1024).toInt        else (↑(BitVec.ofInt IntKind.u32.bits 1024).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u32.bits          (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1024).toInt          else (↑(BitVec.ofInt IntKind.u32.bits 1024).toNat : Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_key_data.retTy rv⌝

theorem xdr_kadm5_key_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kadm5_key_data" ++ prog.globalEnv).lookup "xdr_krb5_kvno" = none)
    (hce0 : enumConst? prog.tags "xdr_krb5_kvno" = none)
    (hcp0 : prog.fnProtos "xdr_krb5_kvno" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_kvno" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_kvno" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_kvno" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_kvno" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_kvno" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_kadm5_key_data" ++ prog.globalEnv).lookup "xdr_krb5_keyblock" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_keyblock" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_keyblock" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_keyblock" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_kadm5_key_data" ++ prog.globalEnv).lookup "xdr_krb5_int16" = none)
    (hce2 : enumConst? prog.tags "xdr_krb5_int16" = none)
    (hcp2 : prog.fnProtos "xdr_krb5_int16" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_int16" (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_int16" (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_int16" (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_int16" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_int16" (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))))] false (.typedef "bool_t" (.int .i32)) P2))
    (hcl3 : (prog.fnStatics "xdr_kadm5_key_data" ++ prog.globalEnv).lookup "gssrpc_xdr_bytes" = none)
    (hce3 : enumConst? prog.tags "gssrpc_xdr_bytes" = none)
    (hcp3 : prog.fnProtos "gssrpc_xdr_bytes" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_bytes" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "_kadm5_key_data") "kvno" = some (0, (.typedef "krb5_kvno" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kadm5_key_data") "key" = some (8, (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_kadm5_key_data") "salt" = some (32, (.typedef "krb5_keysalt" (.structTy "_krb5_keysalt"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_keysalt") "type" = some (0, (.typedef "krb5_int16" (.typedef "int16_t" (.typedef "__int16_t" (.int .i16))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_keysalt") "data" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32))) :
    PCMBodyValid prog cfg ext n "xdr_kadm5_key_data" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_key_data (xdr_kadm5_key_data_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_kadm5_policy_ent_rec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `_xdr_kadm5_policy_ent_rec`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kadm5_policy_ent_rec_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_policy_ent_rec.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_policy_ent_rec.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 305420032).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 305420032).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_policy_ent_rec.retTy rv⌝

theorem xdr_kadm5_policy_ent_rec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kadm5_policy_ent_rec" ++ prog.globalEnv).lookup "_xdr_kadm5_policy_ent_rec" = none)
    (hce0 : enumConst? prog.tags "_xdr_kadm5_policy_ent_rec" = none)
    (hcp0 : prog.fnProtos "_xdr_kadm5_policy_ent_rec" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "_xdr_kadm5_policy_ent_rec" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_kadm5_policy_ent_rec" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_policy_ent_rec (xdr_kadm5_policy_ent_rec_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_kadm5_principal_ent_rec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `_xdr_kadm5_principal_ent_rec`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kadm5_principal_ent_rec_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_principal_ent_rec.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_principal_ent_rec.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 305420032).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 305420032).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_principal_ent_rec.retTy rv⌝

theorem xdr_kadm5_principal_ent_rec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kadm5_principal_ent_rec" ++ prog.globalEnv).lookup "_xdr_kadm5_principal_ent_rec" = none)
    (hce0 : enumConst? prog.tags "_xdr_kadm5_principal_ent_rec" = none)
    (hcp0 : prog.fnProtos "_xdr_kadm5_principal_ent_rec" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "_xdr_kadm5_principal_ent_rec" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_kadm5_principal_ent_rec" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_kadm5_principal_ent_rec (xdr_kadm5_principal_ent_rec_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_deltat`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_deltat_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_deltat.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_deltat.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_deltat.retTy rv⌝

theorem xdr_krb5_deltat_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_deltat" ++ prog.globalEnv).lookup "gssrpc_xdr_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_krb5_deltat" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_deltat (xdr_krb5_deltat_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_enctype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_enctype_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_enctype.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_enctype.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_enctype.retTy rv⌝

theorem xdr_krb5_enctype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_enctype" ++ prog.globalEnv).lookup "gssrpc_xdr_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_krb5_enctype" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_enctype (xdr_krb5_enctype_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_flags_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_flags.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_flags.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_flags.retTy rv⌝

theorem xdr_krb5_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_flags" ++ prog.globalEnv).lookup "gssrpc_xdr_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_krb5_flags" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_flags (xdr_krb5_flags_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_key_salt_tuple`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_krb5_enctype`, `xdr_krb5_salttype`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_key_salt_tuple_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_key_salt_tuple.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_key_salt_tuple.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 4) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_key_salt_tuple.retTy rv⌝

theorem xdr_krb5_key_salt_tuple_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_key_salt_tuple" ++ prog.globalEnv).lookup "xdr_krb5_enctype" = none)
    (hce0 : enumConst? prog.tags "xdr_krb5_enctype" = none)
    (hcp0 : prog.fnProtos "xdr_krb5_enctype" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_enctype" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_krb5_key_salt_tuple" ++ prog.globalEnv).lookup "xdr_krb5_salttype" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_salttype" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_salttype" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_salttype" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "__krb5_key_salt_tuple") "ks_enctype" = some (0, (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "__krb5_key_salt_tuple") "ks_salttype" = some (4, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "xdr_krb5_key_salt_tuple" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_key_salt_tuple (xdr_krb5_key_salt_tuple_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_kvno`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_kvno_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_kvno.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_kvno.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_kvno.retTy rv⌝

theorem xdr_krb5_kvno_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_kvno" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_krb5_kvno" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_kvno (xdr_krb5_kvno_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_octet`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_char`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_octet_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_octet.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_octet.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_octet.retTy rv⌝

theorem xdr_krb5_octet_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_octet" ++ prog.globalEnv).lookup "gssrpc_xdr_u_char" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_char" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_char" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_char" (.typedef "__u_char" (.int .u8))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_char" (.typedef "__u_char" (.int .u8))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_char" (.typedef "__u_char" (.int .u8))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_char" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_char" (.typedef "__u_char" (.int .u8))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_krb5_octet" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_octet (xdr_krb5_octet_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_salttype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_salttype_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_salttype.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_salttype.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_salttype.retTy rv⌝

theorem xdr_krb5_salttype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_salttype" ++ prog.globalEnv).lookup "gssrpc_xdr_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_krb5_salttype" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_salttype (xdr_krb5_salttype_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_string_attr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_nullstring`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_string_attr_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_string_attr.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_string_attr.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.enumTy "xdr_op" true) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_string_attr.retTy rv⌝

theorem xdr_krb5_string_attr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_string_attr" ++ prog.globalEnv).lookup "xdr_nullstring" = none)
    (hce0 : enumConst? prog.tags "xdr_nullstring" = none)
    (hcp0 : prog.fnProtos "xdr_nullstring" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_nullstring" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_string_attr_st") "key" = some (0, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "krb5_string_attr_st") "value" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "XDR") "x_op" = some (0, (.enumTy "xdr_op" true)))
    (hen0 : enumConst? prog.tags "XDR_DECODE" = some 1)
    (hgl0 : (prog.fnStatics "xdr_krb5_string_attr" ++ prog.globalEnv).lookup "XDR_DECODE" = none) :
    PCMBodyValid prog cfg ext n "xdr_krb5_string_attr" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_string_attr (xdr_krb5_string_attr_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_timestamp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_timestamp_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_timestamp.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_timestamp.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_timestamp.retTy rv⌝

theorem xdr_krb5_timestamp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_timestamp" ++ prog.globalEnv).lookup "gssrpc_xdr_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_krb5_timestamp" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_timestamp (xdr_krb5_timestamp_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_krb5_ui_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_krb5_ui_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_ui_4.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_ui_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_ui_4.retTy rv⌝

theorem xdr_krb5_ui_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_krb5_ui_4" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_krb5_ui_4" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_krb5_ui_4 (xdr_krb5_ui_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_mpol_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `_xdr_kadm5_policy_ent_rec`, `gssrpc_xdr_long`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_mpol_arg_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_mpol_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_mpol_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int)),  ofIntCast IntKind.i32 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 112) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_mpol_arg.retTy rv⌝

theorem xdr_mpol_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_mpol_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_mpol_arg" ++ prog.globalEnv).lookup "_xdr_kadm5_policy_ent_rec" = none)
    (hce1 : enumConst? prog.tags "_xdr_kadm5_policy_ent_rec" = none)
    (hcp1 : prog.fnProtos "_xdr_kadm5_policy_ent_rec" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "_xdr_kadm5_policy_ent_rec" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_mpol_arg" ++ prog.globalEnv).lookup "gssrpc_xdr_long" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_long" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_long" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_long" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "mpol_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "mpol_arg") "rec" = some (8, (.typedef "kadm5_policy_ent_rec" (.structTy "_kadm5_policy_ent_t"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "mpol_arg") "mask" = some (112, (.int .i64))) :
    PCMBodyValid prog cfg ext n "xdr_mpol_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_mpol_arg (xdr_mpol_arg_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_mprinc_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `_xdr_kadm5_principal_ent_rec`, `gssrpc_xdr_long`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_mprinc_arg_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_mprinc_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_mprinc_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int)),  ofIntCast IntKind.i32 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 112) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_mprinc_arg.retTy rv⌝

theorem xdr_mprinc_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_mprinc_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_mprinc_arg" ++ prog.globalEnv).lookup "_xdr_kadm5_principal_ent_rec" = none)
    (hce1 : enumConst? prog.tags "_xdr_kadm5_principal_ent_rec" = none)
    (hcp1 : prog.fnProtos "_xdr_kadm5_principal_ent_rec" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "_xdr_kadm5_principal_ent_rec" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))), (.int .i32)] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_mprinc_arg" ++ prog.globalEnv).lookup "gssrpc_xdr_long" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_long" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_long" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_long" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i64))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "mprinc_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "mprinc_arg") "rec" = some (8, (.typedef "kadm5_principal_ent_rec" (.structTy "_kadm5_principal_ent_t"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "mprinc_arg") "mask" = some (112, (.int .i64))) :
    PCMBodyValid prog cfg ext n "xdr_mprinc_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_mprinc_arg (xdr_mprinc_arg_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_purgekeys_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`, `gssrpc_xdr_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_purgekeys_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_purgekeys_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_purgekeys_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_purgekeys_arg.retTy rv⌝

theorem xdr_purgekeys_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_purgekeys_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_purgekeys_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_purgekeys_arg" ++ prog.globalEnv).lookup "gssrpc_xdr_int" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_int" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_int" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i32))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i32))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i32))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_int" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i32))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "purgekeys_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "purgekeys_arg") "princ" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "purgekeys_arg") "keepkvno" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "xdr_purgekeys_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_purgekeys_arg (xdr_purgekeys_arg_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_rprinc_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_rprinc_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_rprinc_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_rprinc_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_rprinc_arg.retTy rv⌝

theorem xdr_rprinc_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_rprinc_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_rprinc_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "rprinc_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "rprinc_arg") "src" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "rprinc_arg") "dest" = some (16, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) :
    PCMBodyValid prog cfg ext n "xdr_rprinc_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_rprinc_arg (xdr_rprinc_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_sstring_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_ui_4`, `xdr_krb5_principal`, `xdr_nullstring`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_sstring_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_sstring_arg.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_sstring_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))] ∗
    P2 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 24) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_sstring_arg.retTy rv⌝

theorem xdr_sstring_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_sstring_arg" ++ prog.globalEnv).lookup "xdr_ui_4" = none)
    (hce0 : enumConst? prog.tags "xdr_ui_4" = none)
    (hcp0 : prog.fnProtos "xdr_ui_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_ui_4" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_sstring_arg" ++ prog.globalEnv).lookup "xdr_krb5_principal" = none)
    (hce1 : enumConst? prog.tags "xdr_krb5_principal" = none)
    (hcp1 : prog.fnProtos "xdr_krb5_principal" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_krb5_principal" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_sstring_arg" ++ prog.globalEnv).lookup "xdr_nullstring" = none)
    (hce2 : enumConst? prog.tags "xdr_nullstring" = none)
    (hcp2 : prog.fnProtos "xdr_nullstring" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "xdr_nullstring" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8)))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "sstring_arg") "api_version" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sstring_arg") "princ" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "sstring_arg") "key" = some (16, (.ptr (.int .i8))))
    (hfl3 : fieldLayout? prog.tags (.structTy "sstring_arg") "value" = some (24, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "xdr_sstring_arg" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_sstring_arg (xdr_sstring_arg_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_ui_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_ui_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_ui_4.params.map (·.ty)
  retTy := Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_ui_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_ui_4.retTy rv⌝

theorem xdr_ui_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_ui_4" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_ui_4" Krb5.LibKadm5.KadmRpcXdr.sourceTU_fn_xdr_ui_4 (xdr_ui_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKadm5KadmRpcXdr
