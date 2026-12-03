import Rtmpdump.Code.librtmp.«rtmp.c»
import SepLogic.PCM.AutoSegment

/-!
# `librtmp/rtmp.c`: bodies proved under an inferred footprint

`HandleAudio`, `HandleVideo`, `RTMPPacket_Reset`, `RTMP_EnableWrite`, `RTMP_IsConnected`,
`RTMP_IsTimedout`, `RTMP_LibVersion`, `RTMP_SetBufferMS`, `RTMP_Socket`, `RTMP_TLS_Accept`,
`RTMP_TLS_AllocServerContext`, `RTMP_TLS_FreeServerContext`, `RTMP_TLS_Init`,
`RTMP_UserInterrupt`, `__bswap_32`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Rtmpdump/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Rtmpdump.Proof.Inferred.Rtmp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HandleAudio`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HandleAudio_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_HandleAudio.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_HandleAudio.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_HandleAudio.retTy rv⌝

theorem HandleAudio_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HandleAudio" Rtmpdump.Rtmp.rtmpTU_fn_HandleAudio (HandleAudio_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HandleVideo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HandleVideo_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_HandleVideo.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_HandleVideo.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_HandleVideo.retTy rv⌝

theorem HandleVideo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HandleVideo" Rtmpdump.Rtmp.rtmpTU_fn_HandleVideo (HandleVideo_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMPPacket_Reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMPPacket_Reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMPPacket_Reset.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMPPacket_Reset.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 20 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2 + 1) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2 + 2) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 12) (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 20) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMPPacket_Reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2 + 1) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2 + 2) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 12) (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 20) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem RTMPPacket_Reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMPPacket") "m_headerType" = some (0, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "RTMPPacket") "m_packetType" = some (1, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "RTMPPacket") "m_nChannel" = some (4, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "RTMPPacket") "m_nTimeStamp" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "RTMPPacket") "m_nInfoField2" = some (12, (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "RTMPPacket") "m_hasAbsTimestamp" = some (2, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl6 : fieldLayout? prog.tags (.structTy "RTMPPacket") "m_nBodySize" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl7 : fieldLayout? prog.tags (.structTy "RTMPPacket") "m_nBytesRead" = some (20, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "RTMPPacket_Reset" Rtmpdump.Rtmp.rtmpTU_fn_RTMPPacket_Reset (RTMPPacket_Reset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_EnableWrite`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_EnableWrite_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_EnableWrite.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_EnableWrite.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16964 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16964) (.int .i32) (.int .i32 g.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_EnableWrite.retTy rv⌝

theorem RTMP_EnableWrite_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMP") "Link" = some (16688, (.typedef "RTMP_LNK" (.structTy "RTMP_LNK"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "RTMP_LNK") "protocol" = some (276, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMP_EnableWrite" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_EnableWrite (RTMP_EnableWrite_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_IsConnected`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMP_IsConnected_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_IsConnected.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_IsConnected.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 272 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_IsConnected.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem RTMP_IsConnected_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMP") "m_sb" = some (272, (.typedef "RTMPSockBuf" (.structTy "RTMPSockBuf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "RTMPSockBuf") "sb_socket" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMP_IsConnected" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_IsConnected (RTMP_IsConnected_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_IsTimedout`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMP_IsTimedout_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_IsTimedout.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_IsTimedout.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16672 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16672) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_IsTimedout.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16672) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem RTMP_IsTimedout_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMP") "m_sb" = some (272, (.typedef "RTMPSockBuf" (.structTy "RTMPSockBuf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "RTMPSockBuf") "sb_timedout" = some (16400, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMP_IsTimedout" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_IsTimedout (RTMP_IsTimedout_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_LibVersion`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_LibVersion_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_LibVersion.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_LibVersion.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_LibVersion.retTy rv⌝

theorem RTMP_LibVersion_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "RTMP_LibVersion" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_LibVersion (RTMP_LibVersion_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_SetBufferMS`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMP_SetBufferMS_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_SetBufferMS.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_SetBufferMS.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_SetBufferMS.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .i32)

theorem RTMP_SetBufferMS_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMP") "m_nBufferMS" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMP_SetBufferMS" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_SetBufferMS (RTMP_SetBufferMS_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_Socket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMP_Socket_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Socket.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Socket.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 272 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Socket.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem RTMP_Socket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMP") "m_sb" = some (272, (.typedef "RTMPSockBuf" (.structTy "RTMPSockBuf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "RTMPSockBuf") "sb_socket" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMP_Socket" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Socket (RTMP_Socket_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_TLS_Accept`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_TLS_Accept_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_Accept.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_Accept.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_Accept.retTy rv⌝

theorem RTMP_TLS_Accept_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "RTMP_TLS_Accept" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_Accept (RTMP_TLS_Accept_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_TLS_AllocServerContext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_TLS_AllocServerContext_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_AllocServerContext.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_AllocServerContext.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_AllocServerContext.retTy rv⌝

theorem RTMP_TLS_AllocServerContext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "RTMP_TLS_AllocServerContext" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_AllocServerContext (RTMP_TLS_AllocServerContext_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_TLS_FreeServerContext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_TLS_FreeServerContext_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_FreeServerContext.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_FreeServerContext.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_FreeServerContext.retTy rv⌝

theorem RTMP_TLS_FreeServerContext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "RTMP_TLS_FreeServerContext" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_FreeServerContext (RTMP_TLS_FreeServerContext_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_TLS_Init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_TLS_Init_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_Init.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_Init.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_Init.retTy rv⌝

theorem RTMP_TLS_Init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "RTMP_TLS_Init" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_TLS_Init (RTMP_TLS_Init_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_UserInterrupt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMP_UserInterrupt_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_UserInterrupt.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_UserInterrupt.retTy
  pre := fun _ args =>
    ⌜args = []⌝ ∗
    PointsToAny tags b0 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_UserInterrupt.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.int .i32)

theorem RTMP_UserInterrupt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RTMP_UserInterrupt" ++ prog.globalEnv).lookup "RTMP_ctrlC" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMP_UserInterrupt" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_UserInterrupt (RTMP_UserInterrupt_inferred_spec prog.tags b0) := by
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __bswap_32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn___bswap_32.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn___bswap_32.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn___bswap_32.retTy rv⌝

theorem __bswap_32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_32" Rtmpdump.Rtmp.rtmpTU_fn___bswap_32 (__bswap_32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Rtmpdump.Proof.Inferred.Rtmp
