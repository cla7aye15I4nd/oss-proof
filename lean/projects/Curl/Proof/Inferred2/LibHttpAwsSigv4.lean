import Curl.Code.lib.«http_aws_sigv4.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/http_aws_sigv4.c`: bodies that call functions

`qsort_compare_header_names`, `sha256_to_hex`.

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

namespace Curl.Proof.Inferred2.LibHttpAwsSigv4

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qsort_compare_header_names`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `compare_header_names`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qsort_compare_header_names_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpAwsSigv4.sourceTU_fn_qsort_compare_header_names.params.map (·.ty)
  retTy := Curl.Lib.HttpAwsSigv4.sourceTU_fn_qsort_compare_header_names.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × BitVec 32 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.1.toInt ∧ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.1.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.HttpAwsSigv4.sourceTU_fn_qsort_compare_header_names.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1

theorem qsort_compare_header_names_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "qsort_compare_header_names" ++ prog.globalEnv).lookup "compare_header_names" = none)
    (hce0 : enumConst? prog.tags "compare_header_names" = none)
    (hcp0 : prog.fnProtos "compare_header_names" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "compare_header_names" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "sort_hdr") "data" = some (8, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sort_hdr") "idx" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "qsort_compare_header_names" Curl.Lib.HttpAwsSigv4.sourceTU_fn_qsort_compare_header_names (qsort_compare_header_names_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2, v0, v3, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sha256_to_hex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_hexencode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def sha256_to_hex_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpAwsSigv4.sourceTU_fn_sha256_to_hex.params.map (·.ty)
  retTy := Curl.Lib.HttpAwsSigv4.sourceTU_fn_sha256_to_hex.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then    (BitVec.ofInt IntKind.i32.bits      ((if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then           (BitVec.ofInt IntKind.i32.bits             ((if IntKind.i32.signed = true then               (BitVec.ofInt IntKind.i32.bits                 (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                 else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt              else               (↑(BitVec.ofInt IntKind.i32.bits                   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :                Int)) *              if IntKind.i32.signed = true then               (BitVec.ofInt IntKind.i32.bits                 (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                 else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toInt              else               (↑(BitVec.ofInt IntKind.i32.bits                   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toNat :                Int))).toInt          else           (↑(BitVec.ofInt IntKind.i32.bits               ((if IntKind.i32.signed = true then                 (BitVec.ofInt IntKind.i32.bits                   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt                else                 (↑(BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :                  Int)) *                if IntKind.i32.signed = true then                 (BitVec.ofInt IntKind.i32.bits                   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toInt                else                 (↑(BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toNat :                  Int))).toNat :            Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then             (BitVec.ofInt IntKind.i32.bits               ((if IntKind.i32.signed = true then                 (BitVec.ofInt IntKind.i32.bits                   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt                else                 (↑(BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :                  Int)) *                if IntKind.i32.signed = true then                 (BitVec.ofInt IntKind.i32.bits                   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toInt                else                 (↑(BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toNat :                  Int))).toInt            else             (↑(BitVec.ofInt IntKind.i32.bits                 ((if IntKind.i32.signed = true then                   (BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt                  else                   (↑(BitVec.ofInt IntKind.i32.bits                       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                       else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :                    Int)) *                  if IntKind.i32.signed = true then                   (BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toInt                  else                   (↑(BitVec.ofInt IntKind.i32.bits                       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                       else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toNat :                    Int))).toNat :              Int))).toNat :         Int)) +       if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :         Int))).toInt   else    (↑(BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then             (BitVec.ofInt IntKind.i32.bits               ((if IntKind.i32.signed = true then                 (BitVec.ofInt IntKind.i32.bits                   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt                else                 (↑(BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :                  Int)) *                if IntKind.i32.signed = true then                 (BitVec.ofInt IntKind.i32.bits                   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toInt                else                 (↑(BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toNat :                  Int))).toInt            else             (↑(BitVec.ofInt IntKind.i32.bits                 ((if IntKind.i32.signed = true then                   (BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt                  else                   (↑(BitVec.ofInt IntKind.i32.bits                       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                       else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :                    Int)) *                  if IntKind.i32.signed = true then                   (BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toInt                  else                   (↑(BitVec.ofInt IntKind.i32.bits                       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                       else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toNat :                    Int))).toNat :              Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then               (BitVec.ofInt IntKind.i32.bits                 ((if IntKind.i32.signed = true then                   (BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt                  else                   (↑(BitVec.ofInt IntKind.i32.bits                       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                       else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :                    Int)) *                  if IntKind.i32.signed = true then                   (BitVec.ofInt IntKind.i32.bits                     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toInt                  else                   (↑(BitVec.ofInt IntKind.i32.bits                       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                       else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toNat :                    Int))).toInt              else               (↑(BitVec.ofInt IntKind.i32.bits                   ((if IntKind.i32.signed = true then                     (BitVec.ofInt IntKind.i32.bits                       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt                       else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt                    else                     (↑(BitVec.ofInt IntKind.i32.bits                         (if IntKind.i32.signed = true then                          (BitVec.ofInt IntKind.i32.bits 2).toInt                         else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :                      Int)) *                    if IntKind.i32.signed = true then                     (BitVec.ofInt IntKind.i32.bits                       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt                       else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toInt                    else                     (↑(BitVec.ofInt IntKind.i32.bits                         (if IntKind.i32.signed = true then                          (BitVec.ofInt IntKind.i32.bits 32).toInt                         else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))).toNat :                      Int))).toNat :                Int))).toNat :           Int)) +         if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :           Int))).toNat :     Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.HttpAwsSigv4.sourceTU_fn_sha256_to_hex.retTy rv⌝

theorem sha256_to_hex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "sha256_to_hex" ++ prog.globalEnv).lookup "Curl_hexencode" = none)
    (hce0 : enumConst? prog.tags "Curl_hexencode" = none)
    (hcp0 : prog.fnProtos "Curl_hexencode" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_hexencode" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64)), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "sha256_to_hex" Curl.Lib.HttpAwsSigv4.sourceTU_fn_sha256_to_hex (sha256_to_hex_inferred_spec prog.tags P0) := by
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

end Curl.Proof.Inferred2.LibHttpAwsSigv4
