import Curl.Code.lib.«uint-table.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/uint-table.c`: bodies that call functions

`Curl_uint32_tbl_init`, `Curl_uint32_tbl_remove`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Curl/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred2.LibUintTable

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_uint32_tbl_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_uint32_tbl_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_init.params.map (·.ty)
  retTy := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "uint32_tbl")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem Curl_uint32_tbl_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_uint32_tbl_init" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "uint32_tbl") "last_key_added" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_uint32_tbl_init" Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_init (Curl_uint32_tbl_init_inferred_spec prog.tags P0) := by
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

/-- `Curl_uint32_tbl_remove`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `uint32_tbl_clear_rows`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_uint32_tbl_remove_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_remove.params.map (·.ty)
  retTy := Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_remove.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1,  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    ((if IntKind.u32.signed = true then      (BitVec.ofInt IntKind.u32.bits (if IntKind.u32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u32.bits          (if IntKind.u32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toNat :       Int)) +     if IntKind.u32.signed = true then      (BitVec.ofInt IntKind.u32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_remove.retTy rv⌝

theorem Curl_uint32_tbl_remove_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_uint32_tbl_remove" ++ prog.globalEnv).lookup "uint32_tbl_clear_rows" = none)
    (hce0 : enumConst? prog.tags "uint32_tbl_clear_rows" = none)
    (hcp0 : prog.fnProtos "uint32_tbl_clear_rows" = some ((PCMFnSpec.handed [(.ptr (.structTy "uint32_tbl")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "uint32_tbl")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "uint32_tbl")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "uint32_tbl_clear_rows" (PCMFnSpec.handed [(.ptr (.structTy "uint32_tbl")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "uint32_tbl") "nrows" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_uint32_tbl_remove" Curl.Lib.UintTable.sourceTU_fn_Curl_uint32_tbl_remove (Curl_uint32_tbl_remove_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred2.LibUintTable
