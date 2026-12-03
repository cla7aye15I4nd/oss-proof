import Krb5.Code.src.lib.krb5.krb.«init_ctx.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/init_ctx.c`: bodies that call functions

`krb5_free_enctypes`, `krb5_init_context`, `krb5_init_secure_context`,
`krb5_set_default_tgs_ktypes`, `krb5int_init_context_kdc`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbInitCtx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_free_enctypes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_enctypes_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_free_enctypes.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_free_enctypes.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_free_enctypes.retTy rv⌝

theorem krb5_free_enctypes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_enctypes" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5_free_enctypes" Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_free_enctypes (krb5_free_enctypes_inferred_spec prog.tags P0) := by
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

/-- `krb5_init_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_init_context_profile`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_init_context_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_init_context.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_init_context.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.null,  Val.int IntKind.i32   (if     cmpOrd BinOp.eq       (if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits (if IntKind.i8.signed = true then g.2.2.2.1.toInt else (↑g.2.2.2.1.toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i8.signed = true then g.2.2.2.1.toInt else (↑g.2.2.2.1.toNat : Int))).toNat :         Int))       (if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toNat :         Int)) =      true then    1   else 0),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_init_context.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.1)

theorem krb5_init_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_init_context" ++ prog.globalEnv).lookup "krb5_init_context_profile" = none)
    (hce0 : enumConst? prog.tags "krb5_init_context_profile" = none)
    (hcp0 : prog.fnProtos "krb5_init_context_profile" = some ((PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_init_context_profile" (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv1 : (prog.fnStatics "krb5_init_context" ++ prog.globalEnv).lookup "krb5_brand" = some (b1, (.array (.int .i8) (some 50)))) :
    PCMBodyValid prog cfg ext n "krb5_init_context" Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_init_context (krb5_init_context_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_init_secure_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_init_context_profile`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_init_secure_context_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_init_secure_context.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_init_secure_context.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.null, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_init_secure_context.retTy rv⌝

theorem krb5_init_secure_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_init_secure_context" ++ prog.globalEnv).lookup "krb5_init_context_profile" = none)
    (hce0 : enumConst? prog.tags "krb5_init_context_profile" = none)
    (hcp0 : prog.fnProtos "krb5_init_context_profile" = some ((PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_init_context_profile" (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_init_secure_context" Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_init_secure_context (krb5_init_secure_context_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_set_default_tgs_ktypes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_set_default_tgs_enctypes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_set_default_tgs_ktypes_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_set_default_tgs_ktypes.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_set_default_tgs_ktypes.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_set_default_tgs_ktypes.retTy rv⌝

theorem krb5_set_default_tgs_ktypes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_set_default_tgs_ktypes" ++ prog.globalEnv).lookup "krb5_set_default_tgs_enctypes" = none)
    (hce0 : enumConst? prog.tags "krb5_set_default_tgs_enctypes" = none)
    (hcp0 : prog.fnProtos "krb5_set_default_tgs_enctypes" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_set_default_tgs_enctypes" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_set_default_tgs_ktypes" Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5_set_default_tgs_ktypes (krb5_set_default_tgs_ktypes_inferred_spec prog.tags P0) := by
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

/-- `krb5int_init_context_kdc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_init_context_profile`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_init_context_kdc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5int_init_context_kdc.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5int_init_context_kdc.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.null, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5int_init_context_kdc.retTy rv⌝

theorem krb5int_init_context_kdc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_init_context_kdc" ++ prog.globalEnv).lookup "krb5_init_context_profile" = none)
    (hce0 : enumConst? prog.tags "krb5_init_context_profile" = none)
    (hcp0 : prog.fnProtos "krb5_init_context_profile" = some ((PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_init_context_profile" (PCMFnSpec.handed [(.ptr (.structTy "_profile_t")), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5int_init_context_kdc" Krb5.LibKrb5Krb.InitCtx.sourceTU_fn_krb5int_init_context_kdc (krb5int_init_context_kdc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KrbInitCtx
