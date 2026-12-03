import OpenSSL.Code.providers.implementations.encode_decode.«ml_common_codecs.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/encode_decode/ml_common_codecs.c`: bodies proved under an inferred footprint

`pref_cmp`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsEncodeDecodeMlCommonCodecs

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pref_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def pref_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsEncodeDecode.MlCommonCodecs.sourceTU_fn_pref_cmp.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsEncodeDecode.MlCommonCodecs.sourceTU_fn_pref_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.2.toInt - g.2.2.2.2.2.1.toInt ∧ g.2.2.2.2.2.2.toInt - g.2.2.2.2.2.1.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsEncodeDecode.MlCommonCodecs.sourceTU_fn_pref_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)

theorem pref_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("fmt", (.ptr (.const_ (.typedef "ML_COMMON_PKCS8_FMT" (.anonStruct [("p8_name", (.ptr (.const_ (.int .i8)))), ("p8_bytes", (.typedef "size_t" (.int .u64))), ("p8_shift", (.int .i32)), ("p8_magic", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("seed_magic", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("seed_offset", (.typedef "size_t" (.int .u64))), ("seed_length", (.typedef "size_t" (.int .u64))), ("priv_magic", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("priv_offset", (.typedef "size_t" (.int .u64))), ("priv_length", (.typedef "size_t" (.int .u64))), ("pub_offset", (.typedef "size_t" (.int .u64))), ("pub_length", (.typedef "size_t" (.int .u64)))]))))), ("pref", (.int .i32))]) "pref" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "pref_cmp" OpenSSL.ProvidersImplementationsEncodeDecode.MlCommonCodecs.sourceTU_fn_pref_cmp (pref_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsEncodeDecodeMlCommonCodecs
