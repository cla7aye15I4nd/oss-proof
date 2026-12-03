import Krb5.Code.src.lib.krb5.ccache.«ccmarshal.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/ccache/ccmarshal.c`: bodies that call functions

`get16`, `get32`, `marshal_keyblock`, `put_data`, `put_len_bytes`, `unmarshal_keyblock`.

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

namespace Krb5.Proof.Inferred2.LibKrb5CcacheCcmarshal

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_input_get_uint16_n`, `k5_input_get_uint16_be`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get16_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_get16.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_get16.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_get16.retTy rv⌝

theorem get16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "get16" ++ prog.globalEnv).lookup "k5_input_get_uint16_n" = none)
    (hce0 : enumConst? prog.tags "k5_input_get_uint16_n" = none)
    (hcp0 : prog.fnProtos "k5_input_get_uint16_n" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_input_get_uint16_n" (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P0))
    (hcl1 : (prog.fnStatics "get16" ++ prog.globalEnv).lookup "k5_input_get_uint16_be" = none)
    (hce1 : enumConst? prog.tags "k5_input_get_uint16_be" = none)
    (hcp1 : prog.fnProtos "k5_input_get_uint16_be" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_input_get_uint16_be" (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P1)) :
    PCMBodyValid prog cfg ext n "get16" Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_get16 (get16_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_input_get_uint32_n`, `k5_input_get_uint32_be`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get32_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_get32.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_get32.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_get32.retTy rv⌝

theorem get32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "get32" ++ prog.globalEnv).lookup "k5_input_get_uint32_n" = none)
    (hce0 : enumConst? prog.tags "k5_input_get_uint32_n" = none)
    (hcp0 : prog.fnProtos "k5_input_get_uint32_n" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_input_get_uint32_n" (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0))
    (hcl1 : (prog.fnStatics "get32" ++ prog.globalEnv).lookup "k5_input_get_uint32_be" = none)
    (hce1 : enumConst? prog.tags "k5_input_get_uint32_be" = none)
    (hcp1 : prog.fnProtos "k5_input_get_uint32_be" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_input_get_uint32_be" (PCMFnSpec.handed [(.ptr (.structTy "k5input"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P1)) :
    PCMBodyValid prog cfg ext n "get32" Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_get32 (get32_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `marshal_keyblock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `put16`, `put_len_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def marshal_keyblock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_marshal_keyblock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_marshal_keyblock.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × Val × G0 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 4) g.2.2.2.2.2.1 (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 16) g.2.2.2.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1,  ofIntCast IntKind.u16 (if IntKind.i32.signed = true then g.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.1.toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1,  ofIntCast IntKind.u16 (if IntKind.i32.signed = true then g.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.1.toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, g.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_marshal_keyblock.retTy rv⌝

theorem marshal_keyblock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "marshal_keyblock" ++ prog.globalEnv).lookup "put16" = none)
    (hce0 : enumConst? prog.tags "put16" = none)
    (hcp0 : prog.fnProtos "put16" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "put16" (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))] false .void P0))
    (hcl1 : (prog.fnStatics "marshal_keyblock" ++ prog.globalEnv).lookup "put_len_bytes" = none)
    (hce1 : enumConst? prog.tags "put_len_bytes" = none)
    (hcp1 : prog.fnProtos "put_len_bytes" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.ptr (.const_ .void)), (.int .u32)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.ptr (.const_ .void)), (.int .u32)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.ptr (.const_ .void)), (.int .u32)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "put_len_bytes" (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.ptr (.const_ .void)), (.int .u32)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "enctype" = some (4, (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "contents" = some (16, (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "length" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "marshal_keyblock" Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_marshal_keyblock (marshal_keyblock_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, v2, v1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `put_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `put_len_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def put_data_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_put_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_put_data.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 4) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, g.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_put_data.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 4) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1

theorem put_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "put_data" ++ prog.globalEnv).lookup "put_len_bytes" = none)
    (hce0 : enumConst? prog.tags "put_len_bytes" = none)
    (hcp0 : prog.fnProtos "put_len_bytes" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.ptr (.const_ .void)), (.int .u32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.ptr (.const_ .void)), (.int .u32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.ptr (.const_ .void)), (.int .u32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "put_len_bytes" (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.ptr (.const_ .void)), (.int .u32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32))) :
    PCMBodyValid prog cfg ext n "put_data" Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_put_data (put_data_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `put_len_bytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `put32`, `k5_buf_add_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def put_len_bytes_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_put_len_bytes.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_put_len_bytes.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_put_len_bytes.retTy rv⌝

theorem put_len_bytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "put_len_bytes" ++ prog.globalEnv).lookup "put32" = none)
    (hce0 : enumConst? prog.tags "put32" = none)
    (hcp0 : prog.fnProtos "put32" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "put32" (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.int .i32), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0))
    (hcl1 : (prog.fnStatics "put_len_bytes" ++ prog.globalEnv).lookup "k5_buf_add_len" = none)
    (hce1 : enumConst? prog.tags "k5_buf_add_len" = none)
    (hcp1 : prog.fnProtos "k5_buf_add_len" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_buf_add_len" (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P1)) :
    PCMBodyValid prog cfg ext n "put_len_bytes" Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_put_len_bytes (put_len_bytes_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `unmarshal_keyblock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`, `get16`, `get_len_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def unmarshal_keyblock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_unmarshal_keyblock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_unmarshal_keyblock.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0 × G1 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.typedef "krb5_magic" (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 4) (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 16) (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64   (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "krb5_keyblock" (CTy.structTy "_krb5_keyblock"))))] ∗
    P1 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_unmarshal_keyblock.retTy rv⌝

theorem unmarshal_keyblock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "unmarshal_keyblock" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hcl1 : (prog.fnStatics "unmarshal_keyblock" ++ prog.globalEnv).lookup "get16" = none)
    (hce1 : enumConst? prog.tags "get16" = none)
    (hcp1 : prog.fnProtos "get16" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5input")), (.int .i32)] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5input")), (.int .i32)] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5input")), (.int .i32)] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "get16" (PCMFnSpec.handed [(.ptr (.structTy "k5input")), (.int .i32)] false (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) P1))
    (hcl2 : (prog.fnStatics "unmarshal_keyblock" ++ prog.globalEnv).lookup "get_len_bytes" = none)
    (hce2 : enumConst? prog.tags "get_len_bytes" = none)
    (hcp2 : prog.fnProtos "get_len_bytes" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5input")), (.int .i32), (.ptr (.int .u32))] false (.ptr .void) P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5input")), (.int .i32), (.ptr (.int .u32))] false (.ptr .void) P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5input")), (.int .i32), (.ptr (.int .u32))] false (.ptr .void) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "get_len_bytes" (PCMFnSpec.handed [(.ptr (.structTy "k5input")), (.int .i32), (.ptr (.int .u32))] false (.ptr .void) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "magic" = some (0, (.typedef "krb5_magic" (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "enctype" = some (4, (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "contents" = some (16, (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "length" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "unmarshal_keyblock" Krb5.LibKrb5Ccache.Ccmarshal.sourceTU_fn_unmarshal_keyblock (unmarshal_keyblock_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5CcacheCcmarshal
