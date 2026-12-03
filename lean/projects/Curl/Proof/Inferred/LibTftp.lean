import Curl.Code.lib.«tftp.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/tftp.c`: bodies proved under an inferred footprint

`getrpacketblock`, `getrpacketevent`, `setpacketblock`, `setpacketevent`, `tftp_translate_code`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibTftp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `getrpacketblock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def getrpacketblock_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Tftp.sourceTU_fn_getrpacketblock.params.map (·.ty)
  retTy := Curl.Lib.Tftp.sourceTU_fn_getrpacketblock.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 3 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 2) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 3) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Tftp.sourceTU_fn_getrpacketblock.retTy rv⌝

theorem getrpacketblock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tftp_packet") "data" = some (0, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "getrpacketblock" Curl.Lib.Tftp.sourceTU_fn_getrpacketblock (getrpacketblock_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `getrpacketevent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def getrpacketevent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Tftp.sourceTU_fn_getrpacketevent.params.map (·.ty)
  retTy := Curl.Lib.Tftp.sourceTU_fn_getrpacketevent.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 1) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Tftp.sourceTU_fn_getrpacketevent.retTy rv⌝

theorem getrpacketevent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tftp_packet") "data" = some (0, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "getrpacketevent" Curl.Lib.Tftp.sourceTU_fn_getrpacketevent (getrpacketevent_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `setpacketblock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def setpacketblock_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Tftp.sourceTU_fn_setpacketblock.params.map (·.ty)
  retTy := Curl.Lib.Tftp.sourceTU_fn_setpacketblock.retTy
  ghost := BlockId × Nat × BitVec 16 × BlockId × Nat × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u16 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (2 < g.2.2.2.2.2.2.2.length) ∧ (2 < g.2.2.2.2.2.2.2.length →  3 < (g.2.2.2.2.2.2.2.set 2 { toBitVec := BitVec.ofInt 8 ((BitVec.ofInt 32 (↑g.2.2.1.toNat : Int)).sshiftRight 8).toInt }).length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    BlockInfo g.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    BytesAt g.2.2.2.1 g.2.2.2.2.1 Frac.full g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Tftp.sourceTU_fn_setpacketblock.retTy rv⌝

theorem setpacketblock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tftp_packet") "data" = some (0, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "setpacketblock" Curl.Lib.Tftp.sourceTU_fn_setpacketblock (setpacketblock_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `setpacketevent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def setpacketevent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Tftp.sourceTU_fn_setpacketevent.params.map (·.ty)
  retTy := Curl.Lib.Tftp.sourceTU_fn_setpacketevent.retTy
  ghost := BlockId × Nat × BitVec 16 × BlockId × Nat × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u16 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length) ∧ (0 < g.2.2.2.2.2.2.2.length →  1 < (g.2.2.2.2.2.2.2.set 0 { toBitVec := BitVec.ofInt 8 ((BitVec.ofInt 32 (↑g.2.2.1.toNat : Int)).sshiftRight 8).toInt }).length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    BlockInfo g.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    BytesAt g.2.2.2.1 g.2.2.2.2.1 Frac.full g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Tftp.sourceTU_fn_setpacketevent.retTy rv⌝

theorem setpacketevent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tftp_packet") "data" = some (0, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "setpacketevent" Curl.Lib.Tftp.sourceTU_fn_setpacketevent (setpacketevent_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tftp_translate_code`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def tftp_translate_code_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Tftp.sourceTU_fn_tftp_translate_code.params.map (·.ty)
  retTy := Curl.Lib.Tftp.sourceTU_fn_tftp_translate_code.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Tftp.sourceTU_fn_tftp_translate_code.retTy rv⌝

theorem tftp_translate_code_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hen1 : enumConst? prog.tags "TFTP_ERR_NONE" = some (-100))
    (hgl1 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "TFTP_ERR_NONE" = none)
    (hen2 : enumConst? prog.tags "CURLE_TFTP_NOTFOUND" = some 68)
    (hgl2 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_TFTP_NOTFOUND" = none)
    (hen3 : enumConst? prog.tags "CURLE_TFTP_PERM" = some 69)
    (hgl3 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_TFTP_PERM" = none)
    (hen4 : enumConst? prog.tags "CURLE_REMOTE_DISK_FULL" = some 70)
    (hgl4 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_REMOTE_DISK_FULL" = none)
    (hen5 : enumConst? prog.tags "CURLE_TFTP_ILLEGAL" = some 71)
    (hgl5 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_TFTP_ILLEGAL" = none)
    (hen6 : enumConst? prog.tags "CURLE_TFTP_UNKNOWNID" = some 72)
    (hgl6 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_TFTP_UNKNOWNID" = none)
    (hen7 : enumConst? prog.tags "CURLE_REMOTE_FILE_EXISTS" = some 73)
    (hgl7 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_REMOTE_FILE_EXISTS" = none)
    (hen8 : enumConst? prog.tags "CURLE_TFTP_NOSUCHUSER" = some 74)
    (hgl8 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_TFTP_NOSUCHUSER" = none)
    (hen9 : enumConst? prog.tags "CURLE_OPERATION_TIMEDOUT" = some 28)
    (hgl9 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_OPERATION_TIMEDOUT" = none)
    (hen10 : enumConst? prog.tags "CURLE_COULDNT_CONNECT" = some 7)
    (hgl10 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_COULDNT_CONNECT" = none)
    (hen11 : enumConst? prog.tags "CURLE_ABORTED_BY_CALLBACK" = some 42)
    (hgl11 : (prog.fnStatics "tftp_translate_code" ++ prog.globalEnv).lookup "CURLE_ABORTED_BY_CALLBACK" = none) :
    PCMBodyValid prog cfg ext n "tftp_translate_code" Curl.Lib.Tftp.sourceTU_fn_tftp_translate_code (tftp_translate_code_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibTftp
