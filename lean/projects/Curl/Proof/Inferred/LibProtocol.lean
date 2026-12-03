import Curl.Code.lib.«protocol.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/protocol.c`: bodies proved under an inferred footprint

`five_letter_scheme`, `four_letter_scheme`, `three_letter_scheme`, `two_letter_scheme`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibProtocol

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `five_letter_scheme`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def five_letter_scheme_inferred_spec (tags : TypeEnv) (_b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) (_b4 : BlockId) (_b5 : BlockId) (_b6 : BlockId) (_b7 : BlockId) : PCMFnSpec where
  paramTys := Curl.Lib.Protocol.sourceTU_fn_five_letter_scheme.params.map (·.ty)
  retTy := Curl.Lib.Protocol.sourceTU_fn_five_letter_scheme.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Protocol.sourceTU_fn_five_letter_scheme.retTy rv⌝

theorem five_letter_scheme_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {b7 : BlockId}
    (hgv1 : (prog.fnStatics "five_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_https" = some (b1, (.const_ (.structTy "Curl_scheme"))))
    (hgv2 : (prog.fnStatics "five_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_ldaps" = some (b2, (.const_ (.structTy "Curl_scheme"))))
    (hgv3 : (prog.fnStatics "five_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_imaps" = some (b3, (.const_ (.structTy "Curl_scheme"))))
    (hgv4 : (prog.fnStatics "five_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_smtps" = some (b4, (.const_ (.structTy "Curl_scheme"))))
    (hgv5 : (prog.fnStatics "five_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_pop3s" = some (b5, (.const_ (.structTy "Curl_scheme"))))
    (hgv6 : (prog.fnStatics "five_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_mqtts" = some (b6, (.const_ (.structTy "Curl_scheme"))))
    (hgv7 : (prog.fnStatics "five_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_socks" = some (b7, (.const_ (.structTy "Curl_scheme")))) :
    PCMBodyValid prog cfg ext n "five_letter_scheme" Curl.Lib.Protocol.sourceTU_fn_five_letter_scheme (five_letter_scheme_inferred_spec prog.tags b1 b2 b3 b4 b5 b6 b7) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v2, v3, v4, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `four_letter_scheme`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def four_letter_scheme_inferred_spec (tags : TypeEnv) (_b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) (_b4 : BlockId) (_b5 : BlockId) (_b6 : BlockId) (_b7 : BlockId) (_b8 : BlockId) (_b9 : BlockId) (_b10 : BlockId) (_b11 : BlockId) (_b12 : BlockId) : PCMFnSpec where
  paramTys := Curl.Lib.Protocol.sourceTU_fn_four_letter_scheme.params.map (·.ty)
  retTy := Curl.Lib.Protocol.sourceTU_fn_four_letter_scheme.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Protocol.sourceTU_fn_four_letter_scheme.retTy rv⌝

theorem four_letter_scheme_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {b7 : BlockId} {b8 : BlockId} {b9 : BlockId} {b10 : BlockId} {b11 : BlockId} {b12 : BlockId}
    (hgv1 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_http" = some (b1, (.const_ (.structTy "Curl_scheme"))))
    (hgv2 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_imap" = some (b2, (.const_ (.structTy "Curl_scheme"))))
    (hgv3 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_ldap" = some (b3, (.const_ (.structTy "Curl_scheme"))))
    (hgv4 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_rtsp" = some (b4, (.const_ (.structTy "Curl_scheme"))))
    (hgv5 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_tftp" = some (b5, (.const_ (.structTy "Curl_scheme"))))
    (hgv6 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_sftp" = some (b6, (.const_ (.structTy "Curl_scheme"))))
    (hgv7 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_smtp" = some (b7, (.const_ (.structTy "Curl_scheme"))))
    (hgv8 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_ftps" = some (b8, (.const_ (.structTy "Curl_scheme"))))
    (hgv9 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_file" = some (b9, (.const_ (.structTy "Curl_scheme"))))
    (hgv10 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_mqtt" = some (b10, (.const_ (.structTy "Curl_scheme"))))
    (hgv11 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_pop3" = some (b11, (.const_ (.structTy "Curl_scheme"))))
    (hgv12 : (prog.fnStatics "four_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_dict" = some (b12, (.const_ (.structTy "Curl_scheme")))) :
    PCMBodyValid prog cfg ext n "four_letter_scheme" Curl.Lib.Protocol.sourceTU_fn_four_letter_scheme (four_letter_scheme_inferred_spec prog.tags b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `three_letter_scheme`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def three_letter_scheme_inferred_spec (tags : TypeEnv) (_b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) : PCMFnSpec where
  paramTys := Curl.Lib.Protocol.sourceTU_fn_three_letter_scheme.params.map (·.ty)
  retTy := Curl.Lib.Protocol.sourceTU_fn_three_letter_scheme.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Protocol.sourceTU_fn_three_letter_scheme.retTy rv⌝

theorem three_letter_scheme_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId}
    (hgv1 : (prog.fnStatics "three_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_ftp" = some (b1, (.const_ (.structTy "Curl_scheme"))))
    (hgv2 : (prog.fnStatics "three_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_wss" = some (b2, (.const_ (.structTy "Curl_scheme"))))
    (hgv3 : (prog.fnStatics "three_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_scp" = some (b3, (.const_ (.structTy "Curl_scheme")))) :
    PCMBodyValid prog cfg ext n "three_letter_scheme" Curl.Lib.Protocol.sourceTU_fn_three_letter_scheme (three_letter_scheme_inferred_spec prog.tags b1 b2 b3) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `two_letter_scheme`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def two_letter_scheme_inferred_spec (tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := Curl.Lib.Protocol.sourceTU_fn_two_letter_scheme.params.map (·.ty)
  retTy := Curl.Lib.Protocol.sourceTU_fn_two_letter_scheme.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Protocol.sourceTU_fn_two_letter_scheme.retTy rv⌝

theorem two_letter_scheme_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "two_letter_scheme" ++ prog.globalEnv).lookup "Curl_scheme_ws" = some (b1, (.const_ (.structTy "Curl_scheme")))) :
    PCMBodyValid prog cfg ext n "two_letter_scheme" Curl.Lib.Protocol.sourceTU_fn_two_letter_scheme (two_letter_scheme_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibProtocol
