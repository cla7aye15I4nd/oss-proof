import Curl.Code.lib.«sendf.c»
import Curl.Proof.Inferred.LibCurlxWarnless
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/sendf.c`: bodies that call functions

`Curl_client_cleanup`, `cr_in_cntrl`, `cr_lc_close`, `cr_lc_init`, `get_max_body_write_len`.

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

namespace Curl.Proof.Inferred2.LibSendf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_client_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cl_reset_reader`, `cl_reset_writer`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_client_cleanup_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Sendf.sourceTU_fn_Curl_client_cleanup.params.map (·.ty)
  retTy := Curl.Lib.Sendf.sourceTU_fn_Curl_client_cleanup.retTy
  ghost := BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 204 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 204) (.int .i32) ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Sendf.sourceTU_fn_Curl_client_cleanup.retTy rv⌝

theorem Curl_client_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_client_cleanup" ++ prog.globalEnv).lookup "cl_reset_reader" = none)
    (hce0 : enumConst? prog.tags "cl_reset_reader" = none)
    (hcp0 : prog.fnProtos "cl_reset_reader" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cl_reset_reader" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0))
    (hcl1 : (prog.fnStatics "Curl_client_cleanup" ++ prog.globalEnv).lookup "cl_reset_writer" = none)
    (hce1 : enumConst? prog.tags "cl_reset_writer" = none)
    (hcp1 : prog.fnProtos "cl_reset_writer" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "cl_reset_writer" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl1 : fieldLayout? prog.tags (.structTy "SingleRequest") "bytecount" = some (16, (.typedef "curl_off_t" (.int .i64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "SingleRequest") "headerline" = some (68, (.int .i32))) :
    PCMBodyValid prog cfg ext n "Curl_client_cleanup" Curl.Lib.Sendf.sourceTU_fn_Curl_client_cleanup (Curl_client_cleanup_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_in_cntrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cr_in_rewind`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def cr_in_cntrl_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Sendf.sourceTU_fn_cr_in_cntrl.params.map (·.ty)
  retTy := Curl.Lib.Sendf.sourceTU_fn_cr_in_cntrl.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 + 68 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 68) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Sendf.sourceTU_fn_cr_in_cntrl.retTy rv⌝

theorem cr_in_cntrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_in_cntrl" ++ prog.globalEnv).lookup "cr_in_rewind" = none)
    (hce0 : enumConst? prog.tags "cr_in_rewind" = none)
    (hcp0 : prog.fnProtos "cr_in_rewind" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_creader"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_creader"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_creader"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cr_in_rewind" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_creader"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_in_ctx") "is_paused" = some (68, (.bitField (.typedef "curl_bit" (.int .u32)) 1 3)))
    (hfl2 : fieldLayout? prog.tags (.structTy "cr_in_ctx") "seen_eos" = some (68, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cr_in_cntrl" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cr_in_cntrl" Curl.Lib.Sendf.sourceTU_fn_cr_in_cntrl (cr_in_cntrl_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_lc_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cr_lc_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Sendf.sourceTU_fn_cr_lc_close.params.map (·.ty)
  retTy := Curl.Lib.Sendf.sourceTU_fn_cr_lc_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Sendf.sourceTU_fn_cr_lc_close.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem cr_lc_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_lc_close" ++ prog.globalEnv).lookup "Curl_bufq_free" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_free" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_free" (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_lc_ctx") "buf" = some (32, (.structTy "bufq"))) :
    PCMBodyValid prog cfg ext n "cr_lc_close" Curl.Lib.Sendf.sourceTU_fn_cr_lc_close (cr_lc_close_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_lc_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_init2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cr_lc_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Sendf.sourceTU_fn_cr_lc_init.params.map (·.ty)
  retTy := Curl.Lib.Sendf.sourceTU_fn_cr_lc_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then    (BitVec.ofInt IntKind.i32.bits      ((if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toNat :         Int)) *       if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toNat :         Int))).toInt   else    (↑(BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toNat :           Int)) *         if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toNat :           Int))).toNat :     Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *     2 ^      (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)).toNat))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Sendf.sourceTU_fn_cr_lc_init.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem cr_lc_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_lc_init" ++ prog.globalEnv).lookup "Curl_bufq_init2" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_init2" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_init2" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_init2" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_lc_ctx") "buf" = some (32, (.structTy "bufq")))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cr_lc_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cr_lc_init" Curl.Lib.Sendf.sourceTU_fn_cr_lc_init (cr_lc_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_max_body_write_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The body calls `curlx_sotouz_range`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def get_max_body_write_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Sendf.sourceTU_fn_get_max_body_write_len.params.map (·.ty)
  retTy := Curl.Lib.Sendf.sourceTU_fn_get_max_body_write_len.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 + 152 < ptrDiffLimit ∧ (¬g.2.2.1.toInt = -1 → -9223372036854775808 ≤ g.2.2.1.toInt - g.2.2.2.2.toInt ∧ g.2.2.1.toInt - g.2.2.2.2.toInt ≤ 9223372036854775807)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Sendf.sourceTU_fn_get_max_body_write_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2)

theorem get_max_body_write_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "get_max_body_write_len" ++ prog.globalEnv).lookup "curlx_sotouz_range" = none)
    (hce0 : enumConst? prog.tags "curlx_sotouz_range" = none)
    (hcp0 : prog.fnProtos "curlx_sotouz_range" = some ((Curl.Proof.Inferred.LibCurlxWarnless.curlx_sotouz_range_inferred_spec prog.tags).retTy, (Curl.Proof.Inferred.LibCurlxWarnless.curlx_sotouz_range_inferred_spec prog.tags).paramTys, (Curl.Proof.Inferred.LibCurlxWarnless.curlx_sotouz_range_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_sotouz_range" (Curl.Proof.Inferred.LibCurlxWarnless.curlx_sotouz_range_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl1 : fieldLayout? prog.tags (.structTy "SingleRequest") "bytecount" = some (16, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "get_max_body_write_len" Curl.Lib.Sendf.sourceTU_fn_get_max_body_write_len (get_max_body_write_len_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred2.LibSendf
