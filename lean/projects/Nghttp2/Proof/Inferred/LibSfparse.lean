import Nghttp2.Code.lib.«sfparse.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/sfparse.c`: bodies proved under an inferred footprint

`is_ws`, `parser_eof`, `parser_set_op_state`, `parser_unset_inner_list_state`, `utf8_decode`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred.LibSfparse

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_ws`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_ws_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Sfparse.sfparseTU_fn_is_ws.params.map (·.ty)
  retTy := Nghttp2.Lib.Sfparse.sfparseTU_fn_is_ws.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Sfparse.sfparseTU_fn_is_ws.retTy rv⌝

theorem is_ws_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_ws" Nghttp2.Lib.Sfparse.sfparseTU_fn_is_ws (is_ws_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `parser_eof`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def parser_eof_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_eof.params.map (·.ty)
  retTy := Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_eof.retTy
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_eof.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2

theorem parser_eof_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sfparse_parser") "pos" = some (0, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sfparse_parser") "end" = some (8, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))) :
    PCMBodyValid prog cfg ext n "parser_eof" Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_eof (parser_eof_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `parser_set_op_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def parser_set_op_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_set_op_state.params.map (·.ty)
  retTy := Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_set_op_state.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_set_op_state.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem parser_set_op_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sfparse_parser") "state" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "parser_set_op_state" Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_set_op_state (parser_set_op_state_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `parser_unset_inner_list_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def parser_unset_inner_list_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_unset_inner_list_state.params.map (·.ty)
  retTy := Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_unset_inner_list_state.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_unset_inner_list_state.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem parser_unset_inner_list_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sfparse_parser") "state" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "parser_unset_inner_list_state" Nghttp2.Lib.Sfparse.sfparseTU_fn_parser_unset_inner_list_state (parser_unset_inner_list_state_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `utf8_decode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def utf8_decode_inferred_spec (tags : TypeEnv) (b2 : BlockId) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Sfparse.sfparseTU_fn_utf8_decode.params.map (·.ty)
  retTy := Nghttp2.Lib.Sfparse.sfparseTU_fn_utf8_decode.retTy
  ghost := BlockId × Nat × BitVec 8 × Frac × BitVec 32 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.length = 364 ∧ (g.2.2.1.toNat < g.2.2.2.2.2.2.length →  (((↑((↑(((↑256 : Int) + (↑((↑g.2.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int)) % (↑4294967296 : Int)).toNat :           Int) %          (↑4294967296 : Int)).toNat :       Int) +      (↑((↑((g.2.2.2.2.2.2.getD g.2.2.1.toNat 0).toNat % 256) : Int) % (↑4294967296 : Int)).toNat : Int)) %     (↑4294967296 : Int)).toNat <   g.2.2.2.2.2.2.length)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    BlockInfo b2 g.2.2.2.2.2.1 ∗
    BytesAt b2 0 g.2.2.2.1 g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Sfparse.sfparseTU_fn_utf8_decode.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    BlockInfo b2 g.2.2.2.2.2.1 ∗
    BytesAt b2 0 g.2.2.2.1 g.2.2.2.2.2.2

theorem utf8_decode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "utf8_decode" ++ prog.globalEnv).lookup "utf8d" = some (b2, (.array (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 364)))) :
    PCMBodyValid prog cfg ext n "utf8_decode" Nghttp2.Lib.Sfparse.sfparseTU_fn_utf8_decode (utf8_decode_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Nghttp2.Proof.Inferred.LibSfparse
