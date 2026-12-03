import Curl.Code.lib.«netrc.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/netrc.c`: bodies that call functions

`Curl_netrc_init`, `netrc_lexer_cleanup`, `netrc_lexer_init`, `netrc_scan_cleanup`,
`netrc_scan_init`.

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

namespace Curl.Proof.Inferred2.LibNetrc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_netrc_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_dyn_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_netrc_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Netrc.sourceTU_fn_Curl_netrc_init.params.map (·.ty)
  retTy := Curl.Lib.Netrc.sourceTU_fn_Curl_netrc_init.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.int .i8)) ∗
    PointsToRW tags g.1 (g.2.1 + 40) (.int .u8) (.int .u8 g.2.2.1) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then    (BitVec.ofInt IntKind.i32.bits      ((if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 128).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 128).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 128).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 128).toNat : Int))).toNat :         Int)) *       if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toNat :         Int))).toInt   else    (↑(BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 128).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 128).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 128).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 128).toNat : Int))).toNat :           Int)) *         if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toNat :           Int))).toNat :     Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Netrc.sourceTU_fn_Curl_netrc_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .u8)

theorem Curl_netrc_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_netrc_init" ++ prog.globalEnv).lookup "curlx_dyn_init" = none)
    (hce0 : enumConst? prog.tags "curlx_dyn_init" = none)
    (hcp0 : prog.fnProtos "curlx_dyn_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_init" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "store_netrc") "filebuf" = some (0, (.structTy "dynbuf")))
    (hfl1 : fieldLayout? prog.tags (.structTy "store_netrc") "loaded" = some (40, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "store_netrc") "filename" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "Curl_netrc_init" Curl.Lib.Netrc.sourceTU_fn_Curl_netrc_init (Curl_netrc_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `netrc_lexer_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_dyn_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def netrc_lexer_cleanup_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_cleanup.params.map (·.ty)
  retTy := Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_cleanup.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_easy")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.int .i8))) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 24) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_cleanup.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_easy")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.int .i8)))

theorem netrc_lexer_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "netrc_lexer_cleanup" ++ prog.globalEnv).lookup "curlx_dyn_free" = none)
    (hce0 : enumConst? prog.tags "curlx_dyn_free" = none)
    (hcp0 : prog.fnProtos "curlx_dyn_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_free" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "netrc_lexer") "content" = some (8, (.ptr (.const_ (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "netrc_lexer") "pos" = some (16, (.ptr (.const_ (.int .i8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "netrc_lexer") "data" = some (0, (.ptr (.structTy "Curl_easy"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "netrc_lexer") "literal" = some (24, (.structTy "dynbuf"))) :
    PCMBodyValid prog cfg ext n "netrc_lexer_cleanup" Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_cleanup (netrc_lexer_cleanup_inferred_spec prog.tags P0) := by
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

/-- `netrc_lexer_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_dyn_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def netrc_lexer_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_init.params.map (·.ty)
  retTy := Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_easy")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.int .i8))) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 24) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4096).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4096).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_easy")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.int .i8)))

theorem netrc_lexer_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "netrc_lexer_init" ++ prog.globalEnv).lookup "curlx_dyn_init" = none)
    (hce0 : enumConst? prog.tags "curlx_dyn_init" = none)
    (hcp0 : prog.fnProtos "curlx_dyn_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_init" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "netrc_lexer") "literal" = some (24, (.structTy "dynbuf")))
    (hfl1 : fieldLayout? prog.tags (.structTy "netrc_lexer") "data" = some (0, (.ptr (.structTy "Curl_easy"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "netrc_lexer") "content" = some (8, (.ptr (.const_ (.int .i8)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "netrc_lexer") "pos" = some (16, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "netrc_lexer_init" Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_init (netrc_lexer_init_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `netrc_scan_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `netrc_scan_reset`, `Curl_creds_unlink`, `netrc_lexer_cleanup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def netrc_scan_cleanup_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Netrc.sourceTU_fn_netrc_scan_cleanup.params.map (·.ty)
  retTy := Curl.Lib.Netrc.sourceTU_fn_netrc_scan_cleanup.retTy
  ghost := BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.const_ (.int .i8))) ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 96) : Int))] ∗
    P2 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Netrc.sourceTU_fn_netrc_scan_cleanup.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.const_ (.int .i8)))

theorem netrc_scan_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "netrc_scan_cleanup" ++ prog.globalEnv).lookup "netrc_scan_reset" = none)
    (hce0 : enumConst? prog.tags "netrc_scan_reset" = none)
    (hcp0 : prog.fnProtos "netrc_scan_reset" = some ((PCMFnSpec.handed [(.ptr (.structTy "netrc_scanner"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "netrc_scanner"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "netrc_scanner"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "netrc_scan_reset" (PCMFnSpec.handed [(.ptr (.structTy "netrc_scanner"))] false .void P0))
    (hcl1 : (prog.fnStatics "netrc_scan_cleanup" ++ prog.globalEnv).lookup "Curl_creds_unlink" = none)
    (hce1 : enumConst? prog.tags "Curl_creds_unlink" = none)
    (hcp1 : prog.fnProtos "Curl_creds_unlink" = some ((PCMFnSpec.handed [(.ptr (.ptr (.structTy "Curl_creds")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "Curl_creds")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "Curl_creds")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_creds_unlink" (PCMFnSpec.handed [(.ptr (.ptr (.structTy "Curl_creds")))] false .void P1))
    (hcl2 : (prog.fnStatics "netrc_scan_cleanup" ++ prog.globalEnv).lookup "netrc_lexer_cleanup" = none)
    (hce2 : enumConst? prog.tags "netrc_lexer_cleanup" = none)
    (hcp2 : prog.fnProtos "netrc_lexer_cleanup" = some ((PCMFnSpec.handed [(.ptr (.structTy "netrc_lexer"))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "netrc_lexer"))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "netrc_lexer"))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "netrc_lexer_cleanup" (PCMFnSpec.handed [(.ptr (.structTy "netrc_lexer"))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "netrc_scanner") "hostname" = some (64, (.ptr (.const_ (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "netrc_scanner") "user" = some (72, (.ptr (.const_ (.int .i8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "netrc_scanner") "creds" = some (96, (.ptr (.structTy "Curl_creds"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "netrc_scanner") "lexer" = some (0, (.structTy "netrc_lexer"))) :
    PCMBodyValid prog cfg ext n "netrc_scan_cleanup" Curl.Lib.Netrc.sourceTU_fn_netrc_scan_cleanup (netrc_scan_cleanup_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `netrc_scan_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`, `netrc_lexer_init`, `netrc_scan_reset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def netrc_scan_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Netrc.sourceTU_fn_netrc_scan_init.params.map (·.ty)
  retTy := Curl.Lib.Netrc.sourceTU_fn_netrc_scan_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.const_ (.int .i8))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "netrc_scanner")))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Netrc.sourceTU_fn_netrc_scan_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.const_ (.int .i8))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.2.2.1)

theorem netrc_scan_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "netrc_scan_init" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hcl1 : (prog.fnStatics "netrc_scan_init" ++ prog.globalEnv).lookup "netrc_lexer_init" = none)
    (hce1 : enumConst? prog.tags "netrc_lexer_init" = none)
    (hcp1 : prog.fnProtos "netrc_lexer_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "netrc_lexer")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8)))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "netrc_lexer")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8)))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "netrc_lexer")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8)))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "netrc_lexer_init" (PCMFnSpec.handed [(.ptr (.structTy "netrc_lexer")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8)))] false .void P1))
    (hcl2 : (prog.fnStatics "netrc_scan_init" ++ prog.globalEnv).lookup "netrc_scan_reset" = none)
    (hce2 : enumConst? prog.tags "netrc_scan_reset" = none)
    (hcp2 : prog.fnProtos "netrc_scan_reset" = some ((PCMFnSpec.handed [(.ptr (.structTy "netrc_scanner"))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "netrc_scanner"))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "netrc_scanner"))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "netrc_scan_reset" (PCMFnSpec.handed [(.ptr (.structTy "netrc_scanner"))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "netrc_scanner") "lexer" = some (0, (.structTy "netrc_lexer")))
    (hfl1 : fieldLayout? prog.tags (.structTy "netrc_scanner") "hostname" = some (64, (.ptr (.const_ (.int .i8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "netrc_scanner") "user" = some (72, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "netrc_scan_init" Curl.Lib.Netrc.sourceTU_fn_netrc_scan_init (netrc_scan_init_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v1, gc0, gc1, gc2⟩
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

end Curl.Proof.Inferred2.LibNetrc
