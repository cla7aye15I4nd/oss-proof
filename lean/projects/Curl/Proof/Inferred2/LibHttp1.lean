import Curl.Code.lib.«http1.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/http1.c`: bodies that call functions

`Curl_h1_req_parse_free`, `Curl_h1_req_parse_init`.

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

namespace Curl.Proof.Inferred2.LibHttp1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_h1_req_parse_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_http_req_free`, `curlx_dyn_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_h1_req_parse_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http1.sourceTU_fn_Curl_h1_req_parse_free.params.map (·.ty)
  retTy := Curl.Lib.Http1.sourceTU_fn_Curl_h1_req_parse_free.retTy
  ghost := BlockId × Nat × Val × BitVec 8 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.structTy "httpreq")) g.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 72) (.int .u8) (.int .u8 g.2.2.2.1) ∗
    P0 g.2.2.2.2.1 [g.2.2.1] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Http1.sourceTU_fn_Curl_h1_req_parse_free.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "httpreq")) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.int .u8)

theorem Curl_h1_req_parse_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_h1_req_parse_free" ++ prog.globalEnv).lookup "Curl_http_req_free" = none)
    (hce0 : enumConst? prog.tags "Curl_http_req_free" = none)
    (hcp0 : prog.fnProtos "Curl_http_req_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "httpreq"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "httpreq"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "httpreq"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_http_req_free" (PCMFnSpec.handed [(.ptr (.structTy "httpreq"))] false .void P0))
    (hcl1 : (prog.fnStatics "Curl_h1_req_parse_free" ++ prog.globalEnv).lookup "curlx_dyn_free" = none)
    (hce1 : enumConst? prog.tags "curlx_dyn_free" = none)
    (hcp1 : prog.fnProtos "curlx_dyn_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_free" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "h1_req_parser") "req" = some (0, (.ptr (.structTy "httpreq"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "h1_req_parser") "scratch" = some (8, (.structTy "dynbuf")))
    (hfl2 : fieldLayout? prog.tags (.structTy "h1_req_parser") "done" = some (72, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))) :
    PCMBodyValid prog cfg ext n "Curl_h1_req_parse_free" Curl.Lib.Http1.sourceTU_fn_Curl_h1_req_parse_free (Curl_h1_req_parse_free_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_h1_req_parse_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`, `curlx_dyn_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_h1_req_parse_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Http1.sourceTU_fn_Curl_h1_req_parse_init.params.map (·.ty)
  retTy := Curl.Lib.Http1.sourceTU_fn_Curl_h1_req_parse_init.retTy
  ghost := BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "h1_req_parser")))] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Http1.sourceTU_fn_Curl_h1_req_parse_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64))

theorem Curl_h1_req_parse_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_h1_req_parse_init" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hcl1 : (prog.fnStatics "Curl_h1_req_parse_init" ++ prog.globalEnv).lookup "curlx_dyn_init" = none)
    (hce1 : enumConst? prog.tags "curlx_dyn_init" = none)
    (hcp1 : prog.fnProtos "curlx_dyn_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_init" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "h1_req_parser") "max_line_len" = some (56, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "h1_req_parser") "scratch" = some (8, (.structTy "dynbuf"))) :
    PCMBodyValid prog cfg ext n "Curl_h1_req_parse_init" Curl.Lib.Http1.sourceTU_fn_Curl_h1_req_parse_init (Curl_h1_req_parse_init_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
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

end Curl.Proof.Inferred2.LibHttp1
