import OpenSSL.Code.providers.implementations.encode_decode.«encode_key2any.c»
import OpenSSL.Proof.Inferred.CryptoDhDhLib
import OpenSSL.Proof.Inferred.CryptoRsaRsaLib
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/encode_decode/encode_key2any.c`: bodies that call functions

`dh_check_key_type`, `rsa_check_key_type`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsEncodeDecodeEncodeKey2any

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dh_check_key_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `DH_test_flags`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dh_check_key_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any.sourceTU_fn_dh_check_key_type.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any.sourceTU_fn_dh_check_key_type.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any.sourceTU_fn_dh_check_key_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem dh_check_key_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "dh_check_key_type" ++ prog.globalEnv).lookup "DH_test_flags" = none)
    (hce0 : enumConst? prog.tags "DH_test_flags" = none)
    (hcp0 : prog.fnProtos "DH_test_flags" = some ((OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_test_flags_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_test_flags_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_test_flags_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DH_test_flags" (OpenSSL.Proof.Inferred.CryptoDhDhLib.DH_test_flags_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "dh_check_key_type" OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any.sourceTU_fn_dh_check_key_type (dh_check_key_type_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rsa_check_key_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `RSA_test_flags`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rsa_check_key_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any.sourceTU_fn_rsa_check_key_type.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any.sourceTU_fn_rsa_check_key_type.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 156 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 156) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any.sourceTU_fn_rsa_check_key_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 156) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem rsa_check_key_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "rsa_check_key_type" ++ prog.globalEnv).lookup "RSA_test_flags" = none)
    (hce0 : enumConst? prog.tags "RSA_test_flags" = none)
    (hcp0 : prog.fnProtos "RSA_test_flags" = some ((OpenSSL.Proof.Inferred.CryptoRsaRsaLib.RSA_test_flags_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoRsaRsaLib.RSA_test_flags_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoRsaRsaLib.RSA_test_flags_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "RSA_test_flags" (OpenSSL.Proof.Inferred.CryptoRsaRsaLib.RSA_test_flags_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "rsa_check_key_type" OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any.sourceTU_fn_rsa_check_key_type (rsa_check_key_type_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsEncodeDecodeEncodeKey2any
