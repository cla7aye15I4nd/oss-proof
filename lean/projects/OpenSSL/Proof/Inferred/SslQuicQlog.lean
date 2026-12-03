import OpenSSL.Code.ssl.quic.«qlog.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/qlog.c`: bodies proved under an inferred footprint

`bit_get`, `is_term_sep_ws`, `lex_eot`, `lex_fail`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQlog

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bit_get`: footprint inferred by `pcm_infer_fn`.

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
def bit_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.Qlog.sourceTU_fn_bit_get.params.map (·.ty)
  retTy := OpenSSL.SslQuic.Qlog.sourceTU_fn_bit_get.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (((↑((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int).tdiv     (↑((↑((↑((↑8 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑8 : Int) %             (↑18446744073709551616 : Int)).toNat :          Int) %         (↑18446744073709551616 : Int)).toNat :      Int) %    (↑18446744073709551616 : Int)).toNat <  g.2.2.2.2.length)⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.2.1 (.int .u64) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.Qlog.sourceTU_fn_bit_get.retTy rv⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.2.1 (.int .u64) g.2.2.2.2

theorem bit_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "bit_get" OpenSSL.SslQuic.Qlog.sourceTU_fn_bit_get (bit_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, vs0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_term_sep_ws`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_term_sep_ws_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.Qlog.sourceTU_fn_is_term_sep_ws.params.map (·.ty)
  retTy := OpenSSL.SslQuic.Qlog.sourceTU_fn_is_term_sep_ws.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.Qlog.sourceTU_fn_is_term_sep_ws.retTy rv⌝

theorem is_term_sep_ws_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_term_sep_ws" OpenSSL.SslQuic.Qlog.sourceTU_fn_is_term_sep_ws (is_term_sep_ws_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `lex_eot`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lex_eot_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.Qlog.sourceTU_fn_lex_eot.params.map (·.ty)
  retTy := OpenSSL.SslQuic.Qlog.sourceTU_fn_lex_eot.retTy
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.Qlog.sourceTU_fn_lex_eot.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2

theorem lex_eot_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "lexer") "p" = some (0, (.ptr (.const_ (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "lexer") "term_end" = some (8, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "lex_eot" OpenSSL.SslQuic.Qlog.sourceTU_fn_lex_eot (lex_eot_inferred_spec prog.tags) := by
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

/-- `lex_fail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lex_fail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.Qlog.sourceTU_fn_lex_fail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.Qlog.sourceTU_fn_lex_fail.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.const_ (.int .i8))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.Qlog.sourceTU_fn_lex_fail.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.const_ (.int .i8))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2

theorem lex_fail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "lexer") "p" = some (0, (.ptr (.const_ (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "lexer") "term_end" = some (8, (.ptr (.const_ (.int .i8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "lexer") "end" = some (16, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "lex_fail" OpenSSL.SslQuic.Qlog.sourceTU_fn_lex_fail (lex_fail_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQlog
