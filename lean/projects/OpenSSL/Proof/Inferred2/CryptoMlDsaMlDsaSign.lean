import OpenSSL.Code.crypto.ml_dsa.«ml_dsa_sign.c»
import OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ml_dsa/ml_dsa_sign.c`: bodies that call functions

`signature_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.CryptoMlDsaMlDsaSign

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `signature_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `vector_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def signature_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaSign.sourceTU_fn_signature_init.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaSign.sourceTU_fn_signature_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "POLY" (.structTy "poly_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "POLY" (.structTy "poly_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaSign.sourceTU_fn_signature_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "POLY" (.structTy "poly_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "POLY" (.structTy "poly_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64))

theorem signature_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "signature_init" ++ prog.globalEnv).lookup "vector_init" = none)
    (hce0 : enumConst? prog.tags "vector_init" = none)
    (hcp0 : prog.fnProtos "vector_init" = some ((OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.vector_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.vector_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.vector_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "vector_init" (OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey.vector_init_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_sig_st") "z" = some (0, (.typedef "VECTOR" (.structTy "vector_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ml_dsa_sig_st") "hint" = some (16, (.typedef "VECTOR" (.structTy "vector_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ml_dsa_sig_st") "c_tilde" = some (32, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ml_dsa_sig_st") "c_tilde_len" = some (40, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "signature_init" OpenSSL.CryptoMlDsa.MlDsaSign.sourceTU_fn_signature_init (signature_init_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, _x6⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha5
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoMlDsaMlDsaSign
