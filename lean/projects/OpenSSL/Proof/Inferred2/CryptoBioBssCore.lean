import OpenSSL.Code.crypto.bio.«bss_core.c»
import OpenSSL.Proof.Inferred.CryptoBioBioLib
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bss_core.c`: bodies that call functions

`bio_core_new`.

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

namespace OpenSSL.Proof.Inferred2.CryptoBioBssCore

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bio_core_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BIO_set_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bio_core_new_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssCore.sourceTU_fn_bio_core_new.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssCore.sourceTU_fn_bio_core_new.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 40) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BssCore.sourceTU_fn_bio_core_new.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 40) (.int .i32)

theorem bio_core_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "bio_core_new" ++ prog.globalEnv).lookup "BIO_set_init" = none)
    (hce0 : enumConst? prog.tags "BIO_set_init" = none)
    (hcp0 : prog.fnProtos "BIO_set_init" = some ((OpenSSL.Proof.Inferred.CryptoBioBioLib.BIO_set_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoBioBioLib.BIO_set_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoBioBioLib.BIO_set_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BIO_set_init" (OpenSSL.Proof.Inferred.CryptoBioBioLib.BIO_set_init_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "bio_core_new" OpenSSL.CryptoBio.BssCore.sourceTU_fn_bio_core_new (bio_core_new_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoBioBssCore
