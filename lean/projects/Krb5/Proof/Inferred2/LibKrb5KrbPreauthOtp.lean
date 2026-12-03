import Krb5.Code.src.lib.krb5.krb.«preauth_otp.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/preauth_otp.c`: bodies that call functions

`free_tokeninfo`, `is_tokeninfo_supported`, `otp_client_request_fini`, `otp_client_request_init`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbPreauthOtp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `free_tokeninfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def free_tokeninfo_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_free_tokeninfo.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_free_tokeninfo.retTy
  ghost := BlockId × Nat × Frac × Val × Val × Val × Val × G0 × G0 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_free_tokeninfo.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1

theorem free_tokeninfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "free_tokeninfo" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_responder_otp_tokeninfo") "alg_id" = some (40, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_responder_otp_tokeninfo") "challenge" = some (24, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_responder_otp_tokeninfo") "token_id" = some (32, (.ptr (.int .i8))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_responder_otp_tokeninfo") "vendor" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "free_tokeninfo" Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_free_tokeninfo (free_tokeninfo_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v3, v1, v2, v0, gc0, gc1, gc2, gc3, gc4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_tokeninfo_supported`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `is_printable_string`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_tokeninfo_supported_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_is_tokeninfo_supported.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_is_tokeninfo_supported.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × Val × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.ptr (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 24) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_is_tokeninfo_supported.retTy rv⌝

theorem is_tokeninfo_supported_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "is_tokeninfo_supported" ++ prog.globalEnv).lookup "is_printable_string" = none)
    (hce0 : enumConst? prog.tags "is_printable_string" = none)
    (hcp0 : prog.fnProtos "is_printable_string" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "is_printable_string" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_boolean" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_otp_tokeninfo") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_otp_tokeninfo") "supported_hash_alg" = some (80, (.ptr (.ptr (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_otp_tokeninfo") "iteration_count" = some (88, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_otp_tokeninfo") "vendor" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_otp_tokeninfo") "challenge" = some (24, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_otp_tokeninfo") "format" = some (44, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "is_tokeninfo_supported" Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_is_tokeninfo_supported (is_tokeninfo_supported_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v3, v1, v2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `otp_client_request_fini`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_free_pa_otp_challenge`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def otp_client_request_fini_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_otp_client_request_fini.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_otp_client_request_fini.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_pa_otp_challenge" (.structTy "_krb5_pa_otp_challenge"))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_otp_client_request_fini.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_pa_otp_challenge" (.structTy "_krb5_pa_otp_challenge"))) g.2.2.2.2.2.2.2.1

theorem otp_client_request_fini_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "otp_client_request_fini" ++ prog.globalEnv).lookup "k5_free_pa_otp_challenge" = none)
    (hce0 : enumConst? prog.tags "k5_free_pa_otp_challenge" = none)
    (hcp0 : prog.fnProtos "k5_free_pa_otp_challenge" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_pa_otp_challenge" (.structTy "_krb5_pa_otp_challenge")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_pa_otp_challenge" (.structTy "_krb5_pa_otp_challenge")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_pa_otp_challenge" (.structTy "_krb5_pa_otp_challenge")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_free_pa_otp_challenge" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_pa_otp_challenge" (.structTy "_krb5_pa_otp_challenge")))] false .void P0))
    (hcl1 : (prog.fnStatics "otp_client_request_fini" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "otp_client_request_fini" Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_otp_client_request_fini (otp_client_request_fini_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, gc0, gc1⟩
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

/-- `otp_client_request_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def otp_client_request_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_otp_client_request_init.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_otp_client_request_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_clpreauth_modreq" (.ptr (.structTy "krb5_clpreauth_modreq_st"))) ∗
    P0 g.2.2.2.2.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.u64 8#64]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_otp_client_request_init.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_clpreauth_modreq" (.ptr (.structTy "krb5_clpreauth_modreq_st")))

theorem otp_client_request_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "otp_client_request_init" ++ prog.globalEnv).lookup "calloc" = none)
    (hce0 : enumConst? prog.tags "calloc" = none)
    (hcp0 : prog.fnProtos "calloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "calloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "otp_client_request_init" Krb5.LibKrb5Krb.PreauthOtp.sourceTU_fn_otp_client_request_init (otp_client_request_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

end Krb5.Proof.Inferred2.LibKrb5KrbPreauthOtp
