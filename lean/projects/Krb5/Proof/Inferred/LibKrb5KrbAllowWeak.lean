import Krb5.Code.src.lib.krb5.krb.«allow_weak.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/allow_weak.c`: bodies proved under an inferred footprint

`krb5_allow_weak_crypto`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5KrbAllowWeak

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_allow_weak_crypto`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_allow_weak_crypto_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.AllowWeak.sourceTU_fn_krb5_allow_weak_crypto.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.AllowWeak.sourceTU_fn_krb5_allow_weak_crypto.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.typedef "krb5_boolean" (.int .u32))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.AllowWeak.sourceTU_fn_krb5_allow_weak_crypto.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.typedef "krb5_boolean" (.int .u32))

theorem krb5_allow_weak_crypto_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "allow_weak_crypto" = some (184, (.typedef "krb5_boolean" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "krb5_allow_weak_crypto" Krb5.LibKrb5Krb.AllowWeak.sourceTU_fn_krb5_allow_weak_crypto (krb5_allow_weak_crypto_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5KrbAllowWeak
