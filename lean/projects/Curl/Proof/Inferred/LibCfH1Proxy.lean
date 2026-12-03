import Curl.Code.lib.«cf-h1-proxy.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/cf-h1-proxy.c`: bodies proved under an inferred footprint

`Curl_raw_tolower`, `Curl_raw_toupper`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCfH1Proxy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_raw_tolower`: footprint inferred by `pcm_infer_fn`.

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
def Curl_raw_tolower_inferred_spec (_tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Curl.Lib.CfH1Proxy.sourceTU_fn_Curl_raw_tolower.params.map (·.ty)
  retTy := Curl.Lib.CfH1Proxy.sourceTU_fn_Curl_raw_tolower.retTy
  ghost := BitVec 8 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1] ∧ g.2.2.2.length = 256⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.CfH1Proxy.sourceTU_fn_Curl_raw_tolower.retTy rv⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2

theorem Curl_raw_tolower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "Curl_raw_tolower" ++ prog.globalEnv).lookup "Curl_tolowermap" = some (b1, (.array (.const_ (.int .u8)) (some 256)))) :
    PCMBodyValid prog cfg ext n "Curl_raw_tolower" Curl.Lib.CfH1Proxy.sourceTU_fn_Curl_raw_tolower (Curl_raw_tolower_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_raw_toupper`: footprint inferred by `pcm_infer_fn`.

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
def Curl_raw_toupper_inferred_spec (_tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Curl.Lib.CfH1Proxy.sourceTU_fn_Curl_raw_toupper.params.map (·.ty)
  retTy := Curl.Lib.CfH1Proxy.sourceTU_fn_Curl_raw_toupper.retTy
  ghost := BitVec 8 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1] ∧ g.2.2.2.length = 256⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.CfH1Proxy.sourceTU_fn_Curl_raw_toupper.retTy rv⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2

theorem Curl_raw_toupper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "Curl_raw_toupper" ++ prog.globalEnv).lookup "Curl_touppermap" = some (b1, (.array (.const_ (.int .u8)) (some 256)))) :
    PCMBodyValid prog cfg ext n "Curl_raw_toupper" Curl.Lib.CfH1Proxy.sourceTU_fn_Curl_raw_toupper (Curl_raw_toupper_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end

end Curl.Proof.Inferred.LibCfH1Proxy
