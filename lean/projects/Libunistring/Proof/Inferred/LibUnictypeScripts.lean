import Libunistring.Code.lib.unictype.«scripts.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/unictype/scripts.c`: bodies proved under an inferred footprint

`scripts_hash`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibUnictypeScripts

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `scripts_hash`: footprint inferred by `pcm_infer_fn`.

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
def scripts_hash_inferred_spec (tags : TypeEnv) (b2 : BlockId) : PCMFnSpec where
  paramTys := Libunistring.LibUnictype.Scripts.sourceTU_fn_scripts_hash.params.map (·.ty)
  retTy := Libunistring.LibUnictype.Scripts.sourceTU_fn_scripts_hash.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 7 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.length = 256⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 7) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.1) ∗
    ArrayAt tags b2 0 g.2.2.2.1 (.int .u16) g.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Libunistring.LibUnictype.Scripts.sourceTU_fn_scripts_hash.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 7) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.1) ∗
    ArrayAt tags b2 0 g.2.2.2.1 (.int .u16) g.2.2.2.2.2.2.2.2

theorem scripts_hash_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "scripts_hash" ++ prog.globalEnv).lookup "asso_values" = some (b2, (.array (.const_ (.int .u16)) (some 256)))) :
    PCMBodyValid prog cfg ext n "scripts_hash" Libunistring.LibUnictype.Scripts.sourceTU_fn_scripts_hash (scripts_hash_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v2, v1, v0, v3, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Libunistring.Proof.Inferred.LibUnictypeScripts
