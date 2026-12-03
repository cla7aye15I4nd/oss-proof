import OpenSSL.Code.crypto.sm4.«sm4.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/sm4/sm4.c`: bodies proved under an inferred footprint

`SM4_T`, `SM4_T_non_lin_sub`, `load_u32_be`, `store_u32_be`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoSm4Sm4

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SM4_T`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SM4_T_inferred_spec (tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) (b3 : BlockId) (b4 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSm4.Sm4.sourceTU_fn_SM4_T.params.map (·.ty)
  retTy := OpenSSL.CryptoSm4.Sm4.sourceTU_fn_SM4_T.retTy
  ghost := BitVec 32 × Frac × List Val × List Val × List Val × List Val
  pre := fun g args =>
    ⌜args = [.int .u32 g.1] ∧ g.2.2.1.length = 256 ∧ g.2.2.2.1.length = 256 ∧ g.2.2.2.2.1.length = 256 ∧ g.2.2.2.2.2.length = 256⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2.1 ∗
    ArrayAt tags b2 0 g.2.1 (.int .u32) g.2.2.2.1 ∗
    ArrayAt tags b3 0 g.2.1 (.int .u32) g.2.2.2.2.1 ∗
    ArrayAt tags b4 0 g.2.1 (.int .u32) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSm4.Sm4.sourceTU_fn_SM4_T.retTy rv⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2.1 ∗
    ArrayAt tags b2 0 g.2.1 (.int .u32) g.2.2.2.1 ∗
    ArrayAt tags b3 0 g.2.1 (.int .u32) g.2.2.2.2.1 ∗
    ArrayAt tags b4 0 g.2.1 (.int .u32) g.2.2.2.2.2

theorem SM4_T_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId}
    (hgv1 : (prog.fnStatics "SM4_T" ++ prog.globalEnv).lookup "SM4_SBOX_T0" = some (b1, (.array (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 256))))
    (hgv2 : (prog.fnStatics "SM4_T" ++ prog.globalEnv).lookup "SM4_SBOX_T1" = some (b2, (.array (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 256))))
    (hgv3 : (prog.fnStatics "SM4_T" ++ prog.globalEnv).lookup "SM4_SBOX_T2" = some (b3, (.array (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 256))))
    (hgv4 : (prog.fnStatics "SM4_T" ++ prog.globalEnv).lookup "SM4_SBOX_T3" = some (b4, (.array (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 256)))) :
    PCMBodyValid prog cfg ext n "SM4_T" OpenSSL.CryptoSm4.Sm4.sourceTU_fn_SM4_T (SM4_T_inferred_spec prog.tags b1 b2 b3 b4) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0, vs1, vs2, vs3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SM4_T_non_lin_sub`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SM4_T_non_lin_sub_inferred_spec (_tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSm4.Sm4.sourceTU_fn_SM4_T_non_lin_sub.params.map (·.ty)
  retTy := OpenSSL.CryptoSm4.Sm4.sourceTU_fn_SM4_T_non_lin_sub.retTy
  ghost := BitVec 32 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .u32 g.1] ∧ g.2.2.2.length = 256⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSm4.Sm4.sourceTU_fn_SM4_T_non_lin_sub.retTy rv⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2

theorem SM4_T_non_lin_sub_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "SM4_T_non_lin_sub" ++ prog.globalEnv).lookup "SM4_S" = some (b1, (.array (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 256)))) :
    PCMBodyValid prog cfg ext n "SM4_T_non_lin_sub" OpenSSL.CryptoSm4.Sm4.sourceTU_fn_SM4_T_non_lin_sub (SM4_T_non_lin_sub_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `load_u32_be`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def load_u32_be_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSm4.Sm4.sourceTU_fn_load_u32_be.params.map (·.ty)
  retTy := OpenSSL.CryptoSm4.Sm4.sourceTU_fn_load_u32_be.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat < g.2.2.2.2.2.length) ∧ (((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat < g.2.2.2.2.2.length →  (((↑((↑((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat : Int) %          (↑4294967296 : Int)).toNat :       Int) +      (↑1 : Int)) %     (↑4294967296 : Int)).toNat <   g.2.2.2.2.2.length) ∧ (((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat < g.2.2.2.2.2.length →  (((↑((↑((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat : Int) %           (↑4294967296 : Int)).toNat :        Int) +       (↑1 : Int)) %      (↑4294967296 : Int)).toNat <    g.2.2.2.2.2.length →   (((↑((↑((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat : Int) %           (↑4294967296 : Int)).toNat :        Int) +       (↑2 : Int)) %      (↑4294967296 : Int)).toNat <    g.2.2.2.2.2.length) ∧ (((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat < g.2.2.2.2.2.length →  (((↑((↑((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat : Int) %           (↑4294967296 : Int)).toNat :        Int) +       (↑1 : Int)) %      (↑4294967296 : Int)).toNat <    g.2.2.2.2.2.length →   (((↑((↑((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat : Int) %            (↑4294967296 : Int)).toNat :         Int) +        (↑2 : Int)) %       (↑4294967296 : Int)).toNat <     g.2.2.2.2.2.length →    (((↑((↑((↑4 : Int) * (↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) % (↑4294967296 : Int)).toNat :             Int) %            (↑4294967296 : Int)).toNat :         Int) +        (↑3 : Int)) %       (↑4294967296 : Int)).toNat <     g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSm4.Sm4.sourceTU_fn_load_u32_be.retTy rv⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2

theorem load_u32_be_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "load_u32_be" OpenSSL.CryptoSm4.Sm4.sourceTU_fn_load_u32_be (load_u32_be_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1 _hreq2 _hreq3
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

/-- `store_u32_be`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def store_u32_be_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSm4.Sm4.sourceTU_fn_store_u32_be.params.map (·.ty)
  retTy := OpenSSL.CryptoSm4.Sm4.sourceTU_fn_store_u32_be.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.length) ∧ (1 <  (g.2.2.2.2.set 0    { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 16777216) : Int) }).length) ∧ (2 <  ((g.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 16777216) : Int) }).set    1 { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 65536) : Int) }).length) ∧ (3 <  (((g.2.2.2.2.set 0        { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 16777216) : Int) }).set      1 { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 65536) : Int) }).set    2 { toBitVec := BitVec.ofInt 8 (↑(((↑g.1.toNat : Int) % (↑4294967296 : Int)).toNat / 256) : Int) }).length)⌝ ∗
    BlockInfo g.2.1 g.2.2.2.1 ∗
    BytesAt g.2.1 g.2.2.1 Frac.full g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoSm4.Sm4.sourceTU_fn_store_u32_be.retTy rv⌝

theorem store_u32_be_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "store_u32_be" OpenSSL.CryptoSm4.Sm4.sourceTU_fn_store_u32_be (store_u32_be_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoSm4Sm4
