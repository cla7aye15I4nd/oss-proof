import Krb5.Code.src.lib.crypto.krb.«prng.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/crypto/krb/prng.c`: bodies proved under an inferred footprint

`krb5_c_random_add_entropy`, `krb5_c_random_os_entropy`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibCryptoKrbPrng

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_c_random_add_entropy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_c_random_add_entropy_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.Prng.sourceTU_fn_krb5_c_random_add_entropy.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.Prng.sourceTU_fn_krb5_c_random_add_entropy.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.Prng.sourceTU_fn_krb5_c_random_add_entropy.retTy rv⌝

theorem krb5_c_random_add_entropy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_c_random_add_entropy" Krb5.LibCryptoKrb.Prng.sourceTU_fn_krb5_c_random_add_entropy (krb5_c_random_add_entropy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_c_random_os_entropy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_c_random_os_entropy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.Prng.sourceTU_fn_krb5_c_random_os_entropy.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.Prng.sourceTU_fn_krb5_c_random_os_entropy.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoKrb.Prng.sourceTU_fn_krb5_c_random_os_entropy.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2 + 0) (.int .i32)

theorem krb5_c_random_os_entropy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_c_random_os_entropy" Krb5.LibCryptoKrb.Prng.sourceTU_fn_krb5_c_random_os_entropy (krb5_c_random_os_entropy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred.LibCryptoKrbPrng
