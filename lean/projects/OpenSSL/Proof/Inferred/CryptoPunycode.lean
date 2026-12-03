import OpenSSL.Code.crypto.«punycode.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/punycode.c`: bodies proved under an inferred footprint

`codepoint2utf8`, `digit_decoded`, `is_basic`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPunycode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `codepoint2utf8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 14 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def codepoint2utf8_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Punycode.sourceTU_fn_codepoint2utf8.params.map (·.ty)
  retTy := OpenSSL.Crypto.Punycode.sourceTU_fn_codepoint2utf8.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.length) ∧ ((↑((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) ≤ (↑127 : Int) →  0 < g.2.2.2.2.length → 1 < (g.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 (↑g.2.2.1.toNat : Int) }).length) ∧ (1 <  (g.2.2.2.2.set 0    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 64) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               31) :             Int) |||           192#64).toNat :        Int) }).length) ∧ (2 <  ((g.2.2.2.2.set 0      {       toBitVec :=        BitVec.ofInt 8         (↑(BitVec.ofInt 64              (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 64) : Int) %                   (↑18446744073709551616 : Int)).toNat &&&                 31) :               Int) |||             192#64).toNat :          Int) }).set    1    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               63) :             Int) |||           128#64).toNat :        Int) }).length) ∧ (1 <  (g.2.2.2.2.set 0    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4096) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               15) :             Int) |||           224#64).toNat :        Int) }).length) ∧ (2 <  ((g.2.2.2.2.set 0      {       toBitVec :=        BitVec.ofInt 8         (↑(BitVec.ofInt 64              (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4096) : Int) %                   (↑18446744073709551616 : Int)).toNat &&&                 15) :               Int) |||             224#64).toNat :          Int) }).set    1    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 64) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               63) :             Int) |||           128#64).toNat :        Int) }).length) ∧ (3 <  (((g.2.2.2.2.set 0        {         toBitVec :=          BitVec.ofInt 8           (↑(BitVec.ofInt 64                (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4096) : Int) %                     (↑18446744073709551616 : Int)).toNat &&&                   15) :                 Int) |||               224#64).toNat :            Int) }).set      1      {       toBitVec :=        BitVec.ofInt 8         (↑(BitVec.ofInt 64              (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 64) : Int) %                   (↑18446744073709551616 : Int)).toNat &&&                 63) :               Int) |||             128#64).toNat :          Int) }).set    2    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               63) :             Int) |||           128#64).toNat :        Int) }).length) ∧ (1 <  (g.2.2.2.2.set 0    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 262144) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               7) :             Int) |||           240#64).toNat :        Int) }).length) ∧ (2 <  ((g.2.2.2.2.set 0      {       toBitVec :=        BitVec.ofInt 8         (↑(BitVec.ofInt 64              (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 262144) : Int) %                   (↑18446744073709551616 : Int)).toNat &&&                 7) :               Int) |||             240#64).toNat :          Int) }).set    1    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4096) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               63) :             Int) |||           128#64).toNat :        Int) }).length) ∧ (3 <  (((g.2.2.2.2.set 0        {         toBitVec :=          BitVec.ofInt 8           (↑(BitVec.ofInt 64                (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 262144) : Int) %                     (↑18446744073709551616 : Int)).toNat &&&                   7) :                 Int) |||               240#64).toNat :            Int) }).set      1      {       toBitVec :=        BitVec.ofInt 8         (↑(BitVec.ofInt 64              (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4096) : Int) %                   (↑18446744073709551616 : Int)).toNat &&&                 63) :               Int) |||             128#64).toNat :          Int) }).set    2    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 64) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               63) :             Int) |||           128#64).toNat :        Int) }).length) ∧ (4 <  ((((g.2.2.2.2.set 0          {           toBitVec :=            BitVec.ofInt 8             (↑(BitVec.ofInt 64                  (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 262144) : Int) %                       (↑18446744073709551616 : Int)).toNat &&&                     7) :                   Int) |||                 240#64).toNat :              Int) }).set        1        {         toBitVec :=          BitVec.ofInt 8           (↑(BitVec.ofInt 64                (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 4096) : Int) %                     (↑18446744073709551616 : Int)).toNat &&&                   63) :                 Int) |||               128#64).toNat :            Int) }).set      2      {       toBitVec :=        BitVec.ofInt 8         (↑(BitVec.ofInt 64              (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 64) : Int) %                   (↑18446744073709551616 : Int)).toNat &&&                 63) :               Int) |||             128#64).toNat :          Int) }).set    3    {     toBitVec :=      BitVec.ofInt 8       (↑(BitVec.ofInt 64            (↑(((↑(((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 1) : Int) %                 (↑18446744073709551616 : Int)).toNat &&&               63) :             Int) |||           128#64).toNat :        Int) }).length) ∧ (0 < g.2.2.2.2.length → 1 < (g.2.2.2.2.set 0 { toBitVec := 239#8 }).length) ∧ (0 < g.2.2.2.2.length →  1 < (g.2.2.2.2.set 0 { toBitVec := 239#8 }).length →   2 < ((g.2.2.2.2.set 0 { toBitVec := 239#8 }).set 1 { toBitVec := 191#8 }).length) ∧ (0 < g.2.2.2.2.length →  1 < (g.2.2.2.2.set 0 { toBitVec := 239#8 }).length →   2 < ((g.2.2.2.2.set 0 { toBitVec := 239#8 }).set 1 { toBitVec := 191#8 }).length →    3 < (((g.2.2.2.2.set 0 { toBitVec := 239#8 }).set 1 { toBitVec := 191#8 }).set 2 { toBitVec := 189#8 }).length)⌝ ∗
    BlockInfo g.1 g.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Punycode.sourceTU_fn_codepoint2utf8.retTy rv⌝

theorem codepoint2utf8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "codepoint2utf8" OpenSSL.Crypto.Punycode.sourceTU_fn_codepoint2utf8 (codepoint2utf8_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3, _hreq4, _hreq5, _hreq6, _hreq7, _hreq8, _hreq9, _hreq10, _hreq11, _hreq12, _hreq13⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3 _hreq4 _hreq5 _hreq6 _hreq7 _hreq8 _hreq9 _hreq10 _hreq11 _hreq12 _hreq13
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

/-- `digit_decoded`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def digit_decoded_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Punycode.sourceTU_fn_digit_decoded.params.map (·.ty)
  retTy := OpenSSL.Crypto.Punycode.sourceTU_fn_digit_decoded.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Punycode.sourceTU_fn_digit_decoded.retTy rv⌝

theorem digit_decoded_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "digit_decoded" OpenSSL.Crypto.Punycode.sourceTU_fn_digit_decoded (digit_decoded_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_basic`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_basic_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Punycode.sourceTU_fn_is_basic.params.map (·.ty)
  retTy := OpenSSL.Crypto.Punycode.sourceTU_fn_is_basic.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Punycode.sourceTU_fn_is_basic.retTy rv⌝

theorem is_basic_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_basic" OpenSSL.Crypto.Punycode.sourceTU_fn_is_basic (is_basic_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoPunycode
