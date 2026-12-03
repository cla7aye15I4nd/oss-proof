import Krb5.Code.src.lib.krad.«code.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krad/code.c`: bodies proved under an inferred footprint

`krad_code_num2name`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKradCode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krad_code_num2name`: footprint inferred by `pcm_infer_fn`.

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
def krad_code_num2name_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibKrad.Code.sourceTU_fn_krad_code_num2name.params.map (·.ty)
  retTy := Krb5.LibKrad.Code.sourceTU_fn_krad_code_num2name.retTy
  ghost := BitVec 8 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .u8 g.1] ∧ g.2.2.length = 255⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.ptr (.const_ (.int .i8))) g.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrad.Code.sourceTU_fn_krad_code_num2name.retTy rv⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.ptr (.const_ (.int .i8))) g.2.2

theorem krad_code_num2name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "krad_code_num2name" ++ prog.globalEnv).lookup "codes" = some (b1, (.array (.ptr (.const_ (.int .i8))) (some 255)))) :
    PCMBodyValid prog cfg ext n "krad_code_num2name" Krb5.LibKrad.Code.sourceTU_fn_krad_code_num2name (krad_code_num2name_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end

end Krb5.Proof.Inferred.LibKradCode
