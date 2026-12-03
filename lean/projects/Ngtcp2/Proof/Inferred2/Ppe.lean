import Ngtcp2.Code.lib.«ngtcp2_ppe.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_ppe.c`: bodies that call functions

`ngtcp2_ppe_dgram_padding`, `ngtcp2_ppe_init`, `ngtcp2_ppe_left`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Ngtcp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred2.Ppe

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_ppe_dgram_padding`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ppe_dgram_padding_size`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_ppe_dgram_padding_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_dgram_padding.params.map (·.ty)
  retTy := Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_dgram_padding.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1200).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1200).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_dgram_padding.retTy rv⌝

theorem ngtcp2_ppe_dgram_padding_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_ppe_dgram_padding" ++ prog.globalEnv).lookup "ngtcp2_ppe_dgram_padding_size" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ppe_dgram_padding_size" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ppe_dgram_padding_size" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ppe" (.structTy "ngtcp2_ppe"))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ppe" (.structTy "ngtcp2_ppe"))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ppe" (.structTy "ngtcp2_ppe"))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ppe_dgram_padding_size" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ppe" (.structTy "ngtcp2_ppe"))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ngtcp2_ppe_dgram_padding" Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_dgram_padding (ngtcp2_ppe_dgram_padding_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_ppe_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_buf_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_ppe_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_init.params.map (·.ty)
  retTy := Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.typedef "ngtcp2_crypto_cc" (.structTy "ngtcp2_crypto_cc"))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.typedef "ngtcp2_crypto_cc" (.structTy "ngtcp2_crypto_cc"))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))

theorem ngtcp2_ppe_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_ppe_init" ++ prog.globalEnv).lookup "ngtcp2_buf_init" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_buf_init" = none)
    (hcp0 : prog.fnProtos "ngtcp2_buf_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_buf_init" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "buf" = some (0, (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "dgram_offset" = some (40, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "hdlen" = some (48, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "len_offset" = some (56, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "pkt_num_offset" = some (64, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "pkt_numlen" = some (72, (.typedef "size_t" (.int .u64))))
    (hfl6 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "pkt_num" = some (80, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hfl7 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "cc" = some (32, (.ptr (.typedef "ngtcp2_crypto_cc" (.structTy "ngtcp2_crypto_cc"))))) :
    PCMBodyValid prog cfg ext n "ngtcp2_ppe_init" Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_init (ngtcp2_ppe_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha4
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_ppe_left`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_buf_left`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_ppe_left_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_left.params.map (·.ty)
  retTy := Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_left.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.ptr (.typedef "ngtcp2_crypto_cc" (.structTy "ngtcp2_crypto_cc"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_left.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.ptr (.typedef "ngtcp2_crypto_cc" (.structTy "ngtcp2_crypto_cc"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1)

theorem ngtcp2_ppe_left_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_ppe_left" ++ prog.globalEnv).lookup "ngtcp2_buf_left" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_buf_left" = none)
    (hcp0 : prog.fnProtos "ngtcp2_buf_left" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_buf_left" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "cc" = some (32, (.ptr (.typedef "ngtcp2_crypto_cc" (.structTy "ngtcp2_crypto_cc")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_ppe") "buf" = some (0, (.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_crypto_cc") "aead" = some (0, (.typedef "ngtcp2_crypto_aead" (.structTy "ngtcp2_crypto_aead"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_crypto_aead") "max_overhead" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ngtcp2_ppe_left" Ngtcp2.Ppe.sourceTU_fn_ngtcp2_ppe_left (ngtcp2_ppe_left_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Ppe
