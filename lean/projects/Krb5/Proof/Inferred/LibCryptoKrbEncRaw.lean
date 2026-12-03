import Krb5.Code.src.lib.crypto.krb.«enc_raw.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/crypto/krb/enc_raw.c`: bodies proved under an inferred footprint

`krb5int_raw_crypto_length`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibCryptoKrbEncRaw

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_raw_crypto_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5int_raw_crypto_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.EncRaw.sourceTU_fn_krb5int_raw_crypto_length.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.EncRaw.sourceTU_fn_krb5int_raw_crypto_length.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.1 (.ptr (.const_ (.structTy "krb5_enc_provider"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoKrb.EncRaw.sourceTU_fn_krb5int_raw_crypto_length.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.1 (.ptr (.const_ (.structTy "krb5_enc_provider"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)

theorem krb5int_raw_crypto_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_keytypes") "enc" = some (40, (.ptr (.const_ (.structTy "krb5_enc_provider")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "krb5_enc_provider") "block_size" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "krb5int_raw_crypto_length" Krb5.LibCryptoKrb.EncRaw.sourceTU_fn_krb5int_raw_crypto_length (krb5int_raw_crypto_length_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibCryptoKrbEncRaw
