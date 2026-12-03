import OpenSSL.Code.crypto.asn1.«evp_asn1.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/evp_asn1.c`: bodies proved under an inferred footprint

`asn1_int_oct_it`, `asn1_oct_int_it`, `asn1_type_init_oct`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1EvpAsn1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `asn1_int_oct_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def asn1_int_oct_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_int_oct_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_int_oct_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_int_oct_it.retTy rv⌝

theorem asn1_int_oct_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "asn1_int_oct_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "asn1_int_oct_it" OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_int_oct_it (asn1_int_oct_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `asn1_oct_int_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def asn1_oct_int_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_oct_int_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_oct_int_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_oct_int_it.retTy rv⌝

theorem asn1_oct_int_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "asn1_oct_int_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "asn1_oct_int_it" OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_oct_int_it (asn1_oct_int_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `asn1_type_init_oct`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def asn1_type_init_oct_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_type_init_oct.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_type_init_oct.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.int .u8)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_type_init_oct.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.int .u8)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i64)

theorem asn1_type_init_oct_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_string_st") "data" = some (8, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_string_st") "type" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "asn1_string_st") "flags" = some (16, (.int .i64))) :
    PCMBodyValid prog cfg ext n "asn1_type_init_oct" OpenSSL.CryptoAsn1.EvpAsn1.sourceTU_fn_asn1_type_init_oct (asn1_type_init_oct_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1EvpAsn1
