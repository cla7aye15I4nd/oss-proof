import Krb5.Code.src.lib.crypto.krb.«old_api_glue.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/krb/old_api_glue.c`: bodies that call functions

`is_coll_proof_cksum`, `is_keyed_cksum`, `krb5_string_to_key`, `valid_cksumtype`, `valid_enctype`.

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

namespace Krb5.Proof.Inferred2.LibCryptoKrbOldApiGlue

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_coll_proof_cksum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_c_is_coll_proof_cksum`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_coll_proof_cksum_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_is_coll_proof_cksum.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_is_coll_proof_cksum.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_is_coll_proof_cksum.retTy rv⌝

theorem is_coll_proof_cksum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "is_coll_proof_cksum" ++ prog.globalEnv).lookup "krb5_c_is_coll_proof_cksum" = none)
    (hce0 : enumConst? prog.tags "krb5_c_is_coll_proof_cksum" = none)
    (hcp0 : prog.fnProtos "krb5_c_is_coll_proof_cksum" = some ((PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_c_is_coll_proof_cksum" (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "is_coll_proof_cksum" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_is_coll_proof_cksum (is_coll_proof_cksum_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_keyed_cksum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_c_is_keyed_cksum`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_keyed_cksum_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_is_keyed_cksum.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_is_keyed_cksum.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_is_keyed_cksum.retTy rv⌝

theorem is_keyed_cksum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "is_keyed_cksum" ++ prog.globalEnv).lookup "krb5_c_is_keyed_cksum" = none)
    (hce0 : enumConst? prog.tags "krb5_c_is_keyed_cksum" = none)
    (hcp0 : prog.fnProtos "krb5_c_is_keyed_cksum" = some ((PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_c_is_keyed_cksum" (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "is_keyed_cksum" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_is_keyed_cksum (is_keyed_cksum_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_string_to_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_c_string_to_key`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_string_to_key_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_string_to_key.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_string_to_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 4 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_string_to_key.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1)

theorem krb5_string_to_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_string_to_key" ++ prog.globalEnv).lookup "krb5_c_string_to_key" = none)
    (hce0 : enumConst? prog.tags "krb5_c_string_to_key" = none)
    (hcp0 : prog.fnProtos "krb5_c_string_to_key" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_c_string_to_key" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_encrypt_block") "crypto_entry" = some (4, (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_string_to_key" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_krb5_string_to_key (krb5_string_to_key_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `valid_cksumtype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_c_valid_cksumtype`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def valid_cksumtype_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_valid_cksumtype.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_valid_cksumtype.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_valid_cksumtype.retTy rv⌝

theorem valid_cksumtype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "valid_cksumtype" ++ prog.globalEnv).lookup "krb5_c_valid_cksumtype" = none)
    (hce0 : enumConst? prog.tags "krb5_c_valid_cksumtype" = none)
    (hcp0 : prog.fnProtos "krb5_c_valid_cksumtype" = some ((PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_c_valid_cksumtype" (PCMFnSpec.handed [(.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "valid_cksumtype" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_valid_cksumtype (valid_cksumtype_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `valid_enctype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_c_valid_enctype`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def valid_enctype_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_valid_enctype.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_valid_enctype.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_valid_enctype.retTy rv⌝

theorem valid_enctype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "valid_enctype" ++ prog.globalEnv).lookup "krb5_c_valid_enctype" = none)
    (hce0 : enumConst? prog.tags "krb5_c_valid_enctype" = none)
    (hcp0 : prog.fnProtos "krb5_c_valid_enctype" = some ((PCMFnSpec.handed [(.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_c_valid_enctype" (PCMFnSpec.handed [(.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_boolean" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "valid_enctype" Krb5.LibCryptoKrb.OldApiGlue.sourceTU_fn_valid_enctype (valid_enctype_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoKrbOldApiGlue
