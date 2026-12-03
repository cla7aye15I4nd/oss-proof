import Rtmpdump.Safety
import SepLogic.PCM.ContractBridge
import C99.Proof.GlobalBindings

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-!
# Shared Initialization, Layout & `parseurlExt` Bridge for `librtmp/amf.c` (`Rtmpdump.Proof.Amf.Init`)

Provides:
1. `AmfInit`: program-level facts (tags, globals, functions, prototypes, RO globals
   `AMFProp_Invalid`, `AMFObj_Invalid`, `AV_empty`) unpacked from `initProg Rtmpdump.contractedFiles`.
2. `allocVarInit` proofs for the three `static const` globals in `amfTU`.
3. `parseurlExt` ↔ `emptyExt` / `memExt` lifting and one-shot `bridge_call_nonvoid_parseurl` /
   `bridge_call_void_parseurl` connecting `PCMFnValid` directly to `LinkedSafety` postconditions
   (including automatic `LogGlobals` preservation whenever `allowed` is disjoint from `LibGlobals`).
4. Layout facts for `AVal`, `AMFObject`, `AMFObjectProperty`, `AMF3ClassDef` and byte helpers.
-/

namespace Rtmpdump.Proof.Amf

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open SepLogic.PCM.ApiTemplate SepLogic.PCM.LoopFreeTerm SepLogic.PCM.ContractBridge
open Rtmpdump.Spec Rtmpdump.Log Rtmpdump.Hashswf Rtmpdump.Parseurl Rtmpdump.Amf
open Rtmpdump.External.Strings

/-! ## 1. Base Program & Struct Layouts -/

abbrev baseProg : Prog := progOfTUs Rtmpdump.contractedFiles
abbrev baseTags : TypeEnv := collectTagEnv (Rtmpdump.contractedFiles.flatMap (·.items))
theorem baseProg_tags_eq : baseProg.tags = baseTags := rfl

abbrev allGlobalNames : List String :=
  ["errno", "RTMP_debuglevel", "neednl", "fmsg", "cb", "levels", "hexdig",
   "AMFProp_Invalid", "AMFObj_Invalid", "AV_empty",
   "packetSize", "RTMP_ctrlC", "RTMPProtocolStrings", "RTMPProtocolStringsLower",
   "RTMPT_cmds", "clk_tck", "DEFAULT_FLASH_VER", "RTMP_DefaultFlashVer",
   "optinfo", "options", "truth",
   "av_app", "av_connect", "av_flashVer", "av_swfUrl", "av_pageUrl", "av_tcUrl",
   "av_fpad", "av_capabilities", "av_audioCodecs", "av_videoCodecs",
   "av_videoFunction", "av_objectEncoding", "av_secureToken", "av_secureTokenResponse",
   "av_type", "av_nonprivate", "av_createStream", "av_FCSubscribe",
   "av_NetStream_Authenticate_UsherToken", "av_releaseStream", "av_FCPublish",
   "av_FCUnpublish", "av_publish", "av_live", "av_record", "av_deleteStream",
   "av_pause", "av_seek", "av__checkbw", "av__result", "av_ping", "av_pong",
   "av_play", "av_set_playlist", "av_0", "av_onBWDone", "av_onFCSubscribe",
   "av_onFCUnsubscribe", "av__onbwcheck", "av__onbwdone", "av__error", "av_close",
   "av_code", "av_level", "av_description", "av_onStatus", "av_playlist_ready",
   "av_NetStream_Failed", "av_NetStream_Play_Failed", "av_NetStream_Play_StreamNotFound",
   "av_NetConnection_Connect_InvalidApp", "av_NetStream_Play_Start",
   "av_NetStream_Play_Complete", "av_NetStream_Play_Stop", "av_NetStream_Seek_Notify",
   "av_NetStream_Pause_Notify", "av_NetStream_Play_PublishNotify",
   "av_NetStream_Play_UnpublishNotify", "av_NetStream_Publish_Start",
   "av_NetConnection_Connect_Rejected", "av_onMetaData", "av_duration", "av_video",
   "av_audio", "flvHeader", "av_setDataFrame"]

abbrev amfDataTypeTy : CTy := .typedef "AMFDataType" (.int .u32)
abbrev avalTy : CTy := .typedef "AVal" (.structTy "AVal")
abbrev amfObjTy : CTy := .typedef "AMFObject" (.structTy "AMFObject")
abbrev amfPropTy : CTy := .typedef "AMFObjectProperty" (.structTy "AMFObjectProperty")
abbrev amf3CdTy : CTy := .typedef "AMF3ClassDef" (.structTy "AMF3ClassDef")

theorem sizeof_AVal : sizeofTy baseTags (.structTy "AVal") = 16 := by cbv
theorem alignof_AVal : alignofTy baseTags (.structTy "AVal") = 8 := by cbv
theorem field_AVal_val : fieldLayout? baseTags (.structTy "AVal") "av_val" = some (0, .ptr (.int .i8)) := by cbv
theorem field_AVal_len : fieldLayout? baseTags (.structTy "AVal") "av_len" = some (8, .int .i32) := by cbv

theorem sizeof_AMFObject : sizeofTy baseTags (.structTy "AMFObject") = 16 := by cbv
theorem alignof_AMFObject : alignofTy baseTags (.structTy "AMFObject") = 8 := by cbv
theorem field_AMFObject_num : fieldLayout? baseTags (.structTy "AMFObject") "o_num" = some (0, .int .i32) := by cbv
theorem field_AMFObject_props :
    fieldLayout? baseTags (.structTy "AMFObject") "o_props" = some (8, .ptr (.structTy "AMFObjectProperty")) := by cbv

theorem sizeof_AMFObjectProperty : sizeofTy baseTags (.structTy "AMFObjectProperty") = 48 := by cbv
theorem alignof_AMFObjectProperty : alignofTy baseTags (.structTy "AMFObjectProperty") = 8 := by cbv
theorem field_AMFProp_name : fieldLayout? baseTags (.structTy "AMFObjectProperty") "p_name" = some (0, avalTy) := by cbv
theorem field_AMFProp_type : fieldLayout? baseTags (.structTy "AMFObjectProperty") "p_type" = some (16, amfDataTypeTy) := by cbv
theorem field_AMFProp_utc :
    fieldLayout? baseTags (.structTy "AMFObjectProperty") "p_UTCoffset" =
      some (40, .typedef "int16_t" (.typedef "__int16_t" (.int .i16))) := by cbv
theorem path_AMFProp_number :
    memberPath? baseTags (.structTy "AMFObjectProperty") ["p_vu", "p_number"] = some (24, .flt .f64) := by cbv
theorem path_AMFProp_aval :
    memberPath? baseTags (.structTy "AMFObjectProperty") ["p_vu", "p_aval"] = some (24, avalTy) := by cbv
theorem path_AMFProp_object :
    memberPath? baseTags (.structTy "AMFObjectProperty") ["p_vu", "p_object"] = some (24, amfObjTy) := by cbv

theorem sizeof_AMF3ClassDef : sizeofTy baseTags (.structTy "AMF3ClassDef") = 32 := by cbv
theorem alignof_AMF3ClassDef : alignofTy baseTags (.structTy "AMF3ClassDef") = 8 := by cbv
theorem field_AMF3CD_num : fieldLayout? baseTags (.structTy "AMF3ClassDef") "cd_num" = some (20, .int .i32) := by cbv
theorem field_AMF3CD_props :
    fieldLayout? baseTags (.structTy "AMF3ClassDef") "cd_props" = some (24, .ptr avalTy) := by cbv

/-! ## 2. Global Initialization Helpers for `amfTU`'s Three `static const` Globals -/

theorem mem_isAligned_zero (blk : Block) : Mem.isAligned blk 0 blk.align = true := by
  unfold Mem.isAligned
  have h0 : (0 : Int64).toInt = 0 := rfl
  simp only [h0, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨Int.le_refl 0, blk.alignPos⟩, by simpa using blk.baseAligned⟩

private theorem isAligned_div {blk : Block} {o al : Nat}
    (hal8 : blk.align = 8) (hpos : 0 < al) (hdvd8 : al ∣ 8) (ho : o < ptrDiffLimit) (hdvdo : o % al = 0) :
    Mem.isAligned blk (Int64.ofInt o) al = true := by
  unfold Mem.isAligned
  have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt ho
  simp only [hto, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hba8 : blk.baseAddr.toNat % 8 = 0 := hal8 ▸ blk.baseAligned
  obtain ⟨k, hk⟩ := hdvd8
  have hba : blk.baseAddr.toNat % al = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨k, hk⟩ (Nat.dvd_of_mod_eq_zero hba8))
  refine ⟨⟨by omega, hpos⟩, ?_⟩
  have htn : (o : Int).toNat = o := Int.toNat_natCast o
  rw [htn, Nat.add_mod, hba, hdvdo]
  simp

theorem allocChecked_zero_some {m : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {init : Nat → MemByte} (hsz : sz < ptrDiffLimit) (hal : 0 < al) :
    ∃ bid m', allocChecked m sz al perm kind 0 init = some (bid, m') := by
  have hba : (0 : UInt64).toNat % al = 0 := Nat.zero_mod al
  refine ⟨(m.alloc sz al perm kind 0 init hsz hal hba).1,
    (m.alloc sz al perm kind 0 init hsz hal hba).2, ?_⟩
  unfold allocChecked
  simp only [hsz, hal, hba, ↓reduceDIte]

theorem allocChecked_block_prop {m m' : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {ba : UInt64} {init : Nat → MemByte} {bid : BlockId}
    (h : allocChecked m sz al perm kind ba init = some (bid, m')) :
    bid = m.nextBlock ∧
    ∃ blk, m'.blocks bid = some blk ∧ blk.kind = kind ∧ blk.perm = perm ∧
      blk.size = sz ∧ blk.align = al ∧ blk.bytes = init := by
  unfold allocChecked at h
  split at h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, ⟨sz, al, perm, kind, ba, init, ‹_›, ‹_›, ‹_›⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
        simp
      · cases h
    · cases h
  · cases h

private theorem writeBytes_block_meta {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    {blk : Block} (hb : m.blocks b = some blk) (hw : m.writeBytes b off bs = some m') :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm ∧
      blk'.size = blk.size ∧ blk'.align = blk.align :=
  ⟨_, writeBytes_blocks_eq hb hw, rfl, rfl, rfl, rfl⟩

private theorem writeBytes_preserves_allConcrete {m m' : Mem} {b : BlockId} {off : Int64}
    {bs : List MemByte} {blk blk' : Block}
    (hb : m.blocks b = some blk) (hw : m.writeBytes b off bs = some m')
    (hb' : m'.blocks b = some blk')
    (hall : ∀ i < blk.size, ∃ u, blk.bytes i = .byte u)
    (hbs : ∀ mb ∈ bs, ∃ u, mb = .byte u) :
    ∀ i < blk'.size, ∃ u, blk'.bytes i = .byte u := by
  have heq := writeBytes_blocks_eq hb hw
  rw [heq] at hb'
  cases hb'
  intro i hi
  simp only at hi ⊢
  split
  · next h =>
    have hlt : i - off.toInt.toNat < bs.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hbs _ (List.getElem_mem hlt)
  · exact hall i hi

private theorem writeVal_ptr_zero_eq {m : Mem} {b : BlockId} {off : Int64} {el : CTy} {blk : Block}
    (hb : m.blocks b = some blk) (hal : Mem.isAligned blk off 8 = true) :
    Sem.writeVal m b off (.ptr el) (ofIntCast .i32 0) = m.writeBytes b off Mem.encodeNull := by
  unfold Sem.writeVal
  have h0 : ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true := rfl
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
    hb, CTy.unqual, hal, ofIntCast, h0, ↓reduceIte]

private theorem writeVal_int_eq {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {k : IntKind}
    {blk : Block} {v : Int}
    (hnc : ty.isConst = false) (hu : ty.unqual = .int k)
    (hb : m.blocks b = some blk) (hal : Mem.isAligned blk off k.align = true) :
    Sem.writeVal m b off ty (ofIntCast .i32 v) =
      m.writeBytes b off (Mem.encodeInt k (BitVec.ofInt k.bits (BitVec.ofInt 32 v).toInt)) := by
  unfold Sem.writeVal
  simp only [hnc, Bool.not_false, guard_true, bind, Option.bind, hb, hu,
    CTy.intKind?, CTy.unqual, hal, ofIntCast, valAsInt?, IntKind.signed, ↓reduceIte]
  rfl

private theorem writeVal_f64_zero_eq {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (hal : Mem.isAligned blk off 8 = true) :
    Sem.writeVal m b off (.flt .f64) (ofIntCast .i32 0) =
      m.writeBytes b off (Mem.encodeInt .u64 0) := by
  unfold Sem.writeVal
  have hal' : Mem.isAligned blk off IntKind.u64.align = true := hal
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind,
    hb, CTy.unqual, fltIntKind?, hal', ofIntCast, valAsInt?, IntKind.signed, ↓reduceIte]
  rfl

theorem enumConst_AMF_INVALID : enumConst? baseTags "AMF_INVALID" = some 255 := by cbv

private theorem tag_AVal :
    baseTags.lookup "AVal" = some (.structDef [("av_val", .ptr (.int .i8)), ("av_len", .int .i32)]) := by cbv

private theorem tag_AMFObject :
    baseTags.lookup "AMFObject" =
      some (.structDef [("o_num", .int .i32), ("o_props", .ptr (.structTy "AMFObjectProperty"))]) := by cbv

private theorem tag_AMFObjectProperty :
    baseTags.lookup "AMFObjectProperty" =
      some (.structDef [
        ("p_name", avalTy),
        ("p_type", amfDataTypeTy),
        ("p_vu", .anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)]),
        ("p_UTCoffset", .typedef "int16_t" (.typedef "__int16_t" (.int .i16)))]) := by cbv

private theorem writeInit_aval_zeros {e : Env} {m : Mem} {strBase : Nat → UInt64}
    {b : BlockId} {blk : Block} {n : Nat}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : 16 ≤ blk.size) (hal : blk.align = 8) :
    ∃ m1 m2,
      m.writeBytes b 0 Mem.encodeNull = some m1 ∧
      m1.writeBytes b (Int64.ofNat 8) (Mem.encodeInt .i32 0) = some m2 ∧
      writeInitVal baseProg e m strBase b 0 avalTy
        (.list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)]) n = some (m2, n) := by
  have hal8 : Mem.isAligned blk 0 8 = true := hal ▸ mem_isAligned_zero blk
  have hin8 : Mem.inBounds blk 0 Mem.encodeNull.length = true := by
    rw [encodeNull_length, inBounds_iff]; simp; omega
  obtain ⟨m1, hw1⟩ := writeBytes_eq_some hb hp hin8
  obtain ⟨blk1, hb1, _, hp1, hsz1, hal1⟩ := writeBytes_block_meta hb hw1
  have hal4 : Mem.isAligned blk1 (Int64.ofNat 8) IntKind.i32.align = true :=
    isAligned_div (hal1.trans hal) (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  have hin4 : Mem.inBounds blk1 (Int64.ofNat 8) (Mem.encodeInt .i32 0).length = true := by
    rw [encodeInt_length, inBounds_iff, hsz1]
    have h4 : IntKind.i32.bytes = 4 := rfl
    have h8 : (Int64.ofNat 8).toInt = 8 := rfl
    omega
  obtain ⟨m2, hw2⟩ := writeBytes_eq_some hb1 (hp1 ▸ hp) hin4
  refine ⟨m1, m2, hw1, hw2, ?_⟩
  unfold writeInitVal
  simp only [CTy.unqual, baseProg_tags_eq, tag_AVal, Int64.toInt_zero, Int.toNat_zero]
  unfold writeInitFields
  have hnm1 : nextInitMember baseTags 0 0 [("av_val", .ptr (.int .i8)), ("av_len", .int .i32)] =
      some (0, .ptr (.int .i8), 8, 0, [("av_len", .int .i32)]) := by cbv
  rw [baseProg_tags_eq, hnm1]; simp only [bind, Option.bind, Nat.add_zero]
  have h0 : Int64.ofNat 0 = (0 : Int64) := rfl
  have hst1 : writeInitVal baseProg e m strBase b (Int64.ofNat 0) (.ptr (.int .i8))
      (.expr (.lit 0 .i32 .none .dec none)) n = some (m1, n) := by
    unfold writeInitVal evalConstExpr
    simp only [CTy.stripConst, h0, bind, Option.bind]
    rw [writeVal_ptr_zero_eq hb hal8, hw1]; rfl
  rw [hst1]; dsimp only
  unfold writeInitFields
  have hnm2 : nextInitMember baseTags 8 0 [("av_len", .int .i32)] = some (8, .int .i32, 12, 0, []) := by cbv
  rw [baseProg_tags_eq, hnm2]; simp only [bind, Option.bind, Nat.zero_add]
  have hst2 : writeInitVal baseProg e m1 strBase b (Int64.ofNat 8) (.int .i32)
      (.expr (.lit 0 .i32 .none .dec none)) n = some (m2, n) := by
    unfold writeInitVal evalConstExpr
    simp only [CTy.stripConst, bind, Option.bind]
    rw [writeVal_int_eq (k := .i32) rfl rfl hb1 hal4]
    have hbv : BitVec.ofInt IntKind.i32.bits (BitVec.ofInt 32 0).toInt = (0 : BitVec IntKind.i32.bits) := by decide
    rw [hbv, hw2]; rfl
  rw [hst2]; rfl

private theorem writeInit_amfObj_zeros {e : Env} {m : Mem} {strBase : Nat → UInt64}
    {b : BlockId} {blk : Block} {n : Nat}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : 16 ≤ blk.size) (hal : blk.align = 8) :
    ∃ m1 m2,
      m.writeBytes b 0 (Mem.encodeInt .i32 0) = some m1 ∧
      m1.writeBytes b (Int64.ofNat 8) Mem.encodeNull = some m2 ∧
      writeInitVal baseProg e m strBase b 0 amfObjTy
        (.list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)]) n = some (m2, n) := by
  have hal4 : Mem.isAligned blk 0 IntKind.i32.align = true :=
    isAligned_div hal (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  have hin4 : Mem.inBounds blk 0 (Mem.encodeInt .i32 0).length = true := by
    rw [encodeInt_length, inBounds_iff]
    have h4 : IntKind.i32.bytes = 4 := rfl
    simp only [Int64.toInt_zero, Int.toNat_zero]; omega
  obtain ⟨m1, hw1⟩ := writeBytes_eq_some hb hp hin4
  obtain ⟨blk1, hb1, _, hp1, hsz1, hal1⟩ := writeBytes_block_meta hb hw1
  have hal8 : Mem.isAligned blk1 (Int64.ofNat 8) 8 = true :=
    isAligned_div (hal1.trans hal) (by decide) ⟨1, rfl⟩ (by decide) (by decide)
  have hin8 : Mem.inBounds blk1 (Int64.ofNat 8) Mem.encodeNull.length = true := by
    rw [encodeNull_length, inBounds_iff, hsz1]; have : (Int64.ofNat 8).toInt = 8 := rfl; omega
  obtain ⟨m2, hw2⟩ := writeBytes_eq_some hb1 (hp1 ▸ hp) hin8
  refine ⟨m1, m2, hw1, hw2, ?_⟩
  unfold writeInitVal
  simp only [CTy.unqual, baseProg_tags_eq, tag_AMFObject, Int64.toInt_zero, Int.toNat_zero]
  unfold writeInitFields
  have hnm1 : nextInitMember baseTags 0 0
      [("o_num", .int .i32), ("o_props", .ptr (.structTy "AMFObjectProperty"))] =
      some (0, .int .i32, 4, 0, [("o_props", .ptr (.structTy "AMFObjectProperty"))]) := by cbv
  rw [baseProg_tags_eq, hnm1]; simp only [bind, Option.bind, Nat.add_zero]
  have h0 : Int64.ofNat 0 = (0 : Int64) := rfl
  have hst1 : writeInitVal baseProg e m strBase b (Int64.ofNat 0) (.int .i32)
      (.expr (.lit 0 .i32 .none .dec none)) n = some (m1, n) := by
    unfold writeInitVal evalConstExpr
    simp only [CTy.stripConst, h0, bind, Option.bind]
    rw [writeVal_int_eq (k := .i32) rfl rfl hb hal4]
    have hbv : BitVec.ofInt IntKind.i32.bits (BitVec.ofInt 32 0).toInt = (0 : BitVec IntKind.i32.bits) := by decide
    rw [hbv, hw1]; rfl
  rw [hst1]; dsimp only
  unfold writeInitFields
  have hnm2 : nextInitMember baseTags 4 0 [("o_props", .ptr (.structTy "AMFObjectProperty"))] =
      some (8, .ptr (.structTy "AMFObjectProperty"), 16, 0, []) := by cbv
  rw [baseProg_tags_eq, hnm2]; simp only [bind, Option.bind, Nat.zero_add]
  have hst2 : writeInitVal baseProg e m1 strBase b (Int64.ofNat 8) (.ptr (.structTy "AMFObjectProperty"))
      (.expr (.lit 0 .i32 .none .dec none)) n = some (m2, n) := by
    unfold writeInitVal evalConstExpr
    simp only [CTy.stripConst, bind, Option.bind]
    rw [writeVal_ptr_zero_eq hb1 hal8, hw2]; rfl
  rw [hst2]; rfl

private theorem writeInit_amfProp_invalid {e : Env} {m : Mem} {strBase : Nat → UInt64}
    {b : BlockId} {blk : Block} {n : Nat}
    (he_none : e.lookup "AMF_INVALID" = none)
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 48) (hal : blk.align = 8)
    (hall : ∀ j < blk.size, ∃ u, blk.bytes j = .byte u) :
    ∃ m' blk',
      m'.blocks b = some blk' ∧ blk'.kind = blk.kind ∧ blk'.size = 48 ∧ blk'.align = 8 ∧
      (∀ j < 48, ∃ u, blk'.bytes j = .byte u) ∧
      ((List.range 4).map (fun j => blk'.bytes (16 + j)) = Mem.encodeInt .u32 255) ∧
      writeInitVal baseProg e m strBase b 0 (.const_ amfPropTy)
        (.list [
          .list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)],
          .expr (.var "AMF_INVALID"),
          .list [.expr (.lit 0 .i32 .none .dec none)],
          .expr (.lit 0 .i32 .none .dec none)]) n = some (m', n) := by
  have hnullC : ∀ mb ∈ Mem.encodeNull, ∃ u, mb = .byte u := by
    intro mb hmb; simp [Mem.encodeNull] at hmb; exact ⟨0, hmb⟩
  have hintC : ∀ (k : IntKind) (bv : BitVec k.bits) mb, mb ∈ Mem.encodeInt k bv → ∃ u, mb = .byte u := by
    intro k bv mb hmb; unfold Mem.encodeInt at hmb; simp only [List.mem_map, List.mem_range] at hmb
    obtain ⟨_, _, rfl⟩ := hmb; exact ⟨_, rfl⟩
  -- 1. p_name ({0, 0})
  obtain ⟨m1, m2, hw1, hw2, hst1⟩ := writeInit_aval_zeros (e := e) (strBase := strBase) (n := n)
    hb hp (by omega) hal
  obtain ⟨blk1, hb1, hk1, hp1, hsz1, hal1⟩ := writeBytes_block_meta hb hw1
  obtain ⟨blk2, hb2, hk2, hp2, hsz2, hal2⟩ := writeBytes_block_meta hb1 hw2
  have hall1 := writeBytes_preserves_allConcrete hb hw1 hb1 hall hnullC
  have hall2 := writeBytes_preserves_allConcrete hb1 hw2 hb2 hall1 (hintC .i32 _)
  have hsz2' : blk2.size = 48 := hsz2.trans (hsz1.trans hsz)
  have hal2' : blk2.align = 8 := hal2.trans (hal1.trans hal)
  -- 2. p_type = AMF_INVALID (255) at 16
  have hal4_16 : Mem.isAligned blk2 (Int64.ofNat 16) IntKind.u32.align = true :=
    isAligned_div hal2' (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  have hin4_16 : Mem.inBounds blk2 (Int64.ofNat 16) (Mem.encodeInt .u32 255).length = true := by
    rw [encodeInt_length, inBounds_iff, hsz2']; decide
  obtain ⟨m3, hw3⟩ := writeBytes_eq_some hb2 (hp2 ▸ hp1 ▸ hp) hin4_16
  obtain ⟨blk3, hb3, hk3, hp3, hsz3, hal3⟩ := writeBytes_block_meta hb2 hw3
  have hall3 := writeBytes_preserves_allConcrete hb2 hw3 hb3 hall2 (hintC .u32 _)
  have hsz3' : blk3.size = 48 := hsz3.trans hsz2'
  have hal3' : blk3.align = 8 := hal3.trans hal2'
  -- 3. p_vu.p_number = 0 at 24
  have hal8_24 : Mem.isAligned blk3 (Int64.ofNat 24) 8 = true :=
    isAligned_div hal3' (by decide) ⟨1, rfl⟩ (by decide) (by decide)
  have hin8_24 : Mem.inBounds blk3 (Int64.ofNat 24) (Mem.encodeInt .u64 0).length = true := by
    rw [encodeInt_length, inBounds_iff, hsz3']; decide
  obtain ⟨m4, hw4⟩ := writeBytes_eq_some hb3 (hp3 ▸ hp2 ▸ hp1 ▸ hp) hin8_24
  obtain ⟨blk4, hb4, hk4, hp4, hsz4, hal4⟩ := writeBytes_block_meta hb3 hw4
  have hall4 := writeBytes_preserves_allConcrete hb3 hw4 hb4 hall3 (hintC .u64 _)
  have hsz4' : blk4.size = 48 := hsz4.trans hsz3'
  have hal4' : blk4.align = 8 := hal4.trans hal3'
  -- 4. p_UTCoffset = 0 at 40
  have hal2_40 : Mem.isAligned blk4 (Int64.ofNat 40) IntKind.i16.align = true :=
    isAligned_div hal4' (by decide) ⟨4, rfl⟩ (by decide) (by decide)
  have hin2_40 : Mem.inBounds blk4 (Int64.ofNat 40) (Mem.encodeInt .i16 0).length = true := by
    rw [encodeInt_length, inBounds_iff, hsz4']; decide
  obtain ⟨m5, hw5⟩ := writeBytes_eq_some hb4 (hp4 ▸ hp3 ▸ hp2 ▸ hp1 ▸ hp) hin2_40
  obtain ⟨blk5, hb5, hk5, _, hsz5, hal5⟩ := writeBytes_block_meta hb4 hw5
  have hall5 := writeBytes_preserves_allConcrete hb4 hw5 hb5 hall4 (hintC .i16 _)
  have hsz5' : blk5.size = 48 := hsz5.trans hsz4'
  have htype255 : (List.range 4).map (fun j => blk5.bytes (16 + j)) = Mem.encodeInt .u32 255 := by
    have h3eq := writeBytes_blocks_eq hb2 hw3
    have h4eq := writeBytes_blocks_eq hb3 hw4
    have h5eq := writeBytes_blocks_eq hb4 hw5
    rw [h5eq] at hb5; cases hb5
    rw [h4eq] at hb4; cases hb4
    rw [h3eq] at hb3; cases hb3
    apply List.ext_getElem
    · simp [encodeInt_length]; rfl
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      have hj4 : j < 4 := by simp at hj1; exact hj1
      have h16 : (Int64.ofNat 16).toInt.toNat = 16 := rfl
      have h24 : (Int64.ofNat 24).toInt.toNat = 24 := rfl
      have h40 : (Int64.ofNat 40).toInt.toNat = 40 := rfl
      have hl16 : (Mem.encodeInt .u32 255).length = 4 := encodeInt_length .u32 255
      have hl24 : (Mem.encodeInt .u64 0).length = 8 := encodeInt_length .u64 0
      have hl40 : (Mem.encodeInt .i16 0).length = 2 := encodeInt_length .i16 0
      have hc5 : ¬ (40 ≤ 16 + j ∧ 16 + j < 40 + (Mem.encodeInt .i16 0).length) := by omega
      have hc4 : ¬ (24 ≤ 16 + j ∧ 16 + j < 24 + (Mem.encodeInt .u64 0).length) := by omega
      have hc3 : 16 ≤ 16 + j ∧ 16 + j < 16 + (Mem.encodeInt .u32 255).length := by omega
      simp only [h40, h24, h16, hc5, hc4, hc3, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [List.getElem?_eq_getElem hj2, Option.getD_some]
  refine ⟨m5, blk5, hb5, hk5.trans (hk4.trans (hk3.trans (hk2.trans hk1))), hsz5',
    hal5.trans hal4', fun j hj => hall5 j (hsz5' ▸ hj), htype255, ?_⟩
  unfold writeInitVal
  simp only [CTy.unqual, baseProg_tags_eq, tag_AMFObjectProperty, Int64.toInt_zero, Int.toNat_zero]
  unfold writeInitFields
  have hnm1 : nextInitMember baseTags 0 0 [
      ("p_name", avalTy), ("p_type", amfDataTypeTy),
      ("p_vu", .anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)]),
      ("p_UTCoffset", .typedef "int16_t" (.typedef "__int16_t" (.int .i16)))] =
      some (0, avalTy, 16, 0, [
        ("p_type", amfDataTypeTy),
        ("p_vu", .anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)]),
        ("p_UTCoffset", .typedef "int16_t" (.typedef "__int16_t" (.int .i16)))]) := by cbv
  rw [baseProg_tags_eq, hnm1]; simp only [bind, Option.bind, Nat.add_zero]
  have h0 : Int64.ofNat 0 = (0 : Int64) := rfl
  rw [h0, hst1]; dsimp only
  unfold writeInitFields
  have hnm2 : nextInitMember baseTags 16 0 [
      ("p_type", amfDataTypeTy),
      ("p_vu", .anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)]),
      ("p_UTCoffset", .typedef "int16_t" (.typedef "__int16_t" (.int .i16)))] =
      some (16, amfDataTypeTy, 20, 0, [
        ("p_vu", .anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)]),
        ("p_UTCoffset", .typedef "int16_t" (.typedef "__int16_t" (.int .i16)))]) := by cbv
  rw [baseProg_tags_eq, hnm2]; simp only [bind, Option.bind, Nat.zero_add]
  have hst2 : writeInitVal baseProg e m2 strBase b (Int64.ofNat 16) amfDataTypeTy
      (.expr (.var "AMF_INVALID")) n = some (m3, n) := by
    unfold writeInitVal evalConstExpr
    simp only [CTy.stripConst, he_none, baseProg_tags_eq, enumConst_AMF_INVALID, bind, Option.bind]
    rw [writeVal_int_eq (k := .u32) rfl rfl hb2 hal4_16]
    have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt 32 255).toInt = (255 : BitVec IntKind.u32.bits) := by decide
    rw [hbv, hw3]; rfl
  rw [hst2]; dsimp only
  unfold writeInitFields
  have hnm3 : nextInitMember baseTags 20 0 [
      ("p_vu", .anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)]),
      ("p_UTCoffset", .typedef "int16_t" (.typedef "__int16_t" (.int .i16)))] =
      some (24, .anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)], 40, 0, [
        ("p_UTCoffset", .typedef "int16_t" (.typedef "__int16_t" (.int .i16)))]) := by cbv
  rw [baseProg_tags_eq, hnm3]; simp only [bind, Option.bind, Nat.zero_add]
  have hst3 : writeInitVal baseProg e m3 strBase b (Int64.ofNat 24)
      (.anonUnion [("p_number", .flt .f64), ("p_aval", avalTy), ("p_object", amfObjTy)])
      (.list [.expr (.lit 0 .i32 .none .dec none)]) n = some (m4, n) := by
    unfold writeInitVal; simp only [CTy.unqual]
    unfold writeInitVal evalConstExpr
    simp only [CTy.stripConst, bind, Option.bind]
    rw [writeVal_f64_zero_eq hb3 hal8_24, hw4]; rfl
  rw [hst3]; dsimp only
  unfold writeInitFields
  have hnm4 : nextInitMember baseTags 40 0 [
      ("p_UTCoffset", .typedef "int16_t" (.typedef "__int16_t" (.int .i16)))] =
      some (40, .typedef "int16_t" (.typedef "__int16_t" (.int .i16)), 42, 0, []) := by cbv
  rw [baseProg_tags_eq, hnm4]; simp only [bind, Option.bind, Nat.zero_add]
  have hst4 : writeInitVal baseProg e m4 strBase b (Int64.ofNat 40)
      (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))
      (.expr (.lit 0 .i32 .none .dec none)) n = some (m5, n) := by
    unfold writeInitVal evalConstExpr
    simp only [CTy.stripConst, bind, Option.bind]
    rw [writeVal_int_eq (k := .i16) rfl rfl hb4 hal2_40]
    have hbv : BitVec.ofInt IntKind.i16.bits (BitVec.ofInt 32 0).toInt = (0 : BitVec IntKind.i16.bits) := by decide
    rw [hbv, hw5]; rfl
  rw [hst4]; rfl

theorem allocVarInit_avEmpty_some {e : Env} {mem : Mem} {i n : Nat} :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n amfTU_global_AV_empty = some r := by
  rw [allocVarInit.eq_1]
  simp only [amfTU_global_AV_empty, resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.const_ avalTy)) = 16 := by cbv
  have hal : max 1 (alignofTy baseTags (.const_ avalTy)) = 8 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 16) (al := 8)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1, _⟩ := allocChecked_block_prop hc
  obtain ⟨_, m2, _, _, hwr⟩ := writeInit_aval_zeros (e := e) (strBase := fun _ => 0) (n := n)
    hb1 hp1 (by omega) hal1
  have hwr' : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0 (.const_ avalTy)
      (.list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)]) n = some (m2, n) := by
    simpa [writeInitVal, CTy.unqual] using hwr
  dsimp only; rw [hwr']; exact ⟨_, rfl⟩

theorem allocVarInit_amfObjInvalid_some {e : Env} {mem : Mem} {i n : Nat} :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n amfTU_global_AMFObj_Invalid = some r := by
  rw [allocVarInit.eq_1]
  simp only [amfTU_global_AMFObj_Invalid, resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.const_ amfObjTy)) = 16 := by cbv
  have hal : max 1 (alignofTy baseTags (.const_ amfObjTy)) = 8 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 16) (al := 8)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1, _⟩ := allocChecked_block_prop hc
  obtain ⟨_, m2, _, _, hwr⟩ := writeInit_amfObj_zeros (e := e) (strBase := fun _ => 0) (n := n)
    hb1 hp1 (by omega) hal1
  have hwr' : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0 (.const_ amfObjTy)
      (.list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)]) n = some (m2, n) := by
    simpa [writeInitVal, CTy.unqual] using hwr
  dsimp only; rw [hwr']; exact ⟨_, rfl⟩

theorem allocVarInit_amfPropInvalid_some {e : Env} {mem : Mem} {i n : Nat}
    (he_none : e.lookup "AMF_INVALID" = none) :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n amfTU_global_AMFProp_Invalid = some r := by
  rw [allocVarInit.eq_1]
  simp only [amfTU_global_AMFProp_Invalid, resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.const_ amfPropTy)) = 48 := by cbv
  have hal : max 1 (alignofTy baseTags (.const_ amfPropTy)) = 8 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 48) (al := 8)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1, hby1⟩ := allocChecked_block_prop hc
  obtain ⟨m', _, _, _, _, _, _, _, hwr⟩ := writeInit_amfProp_invalid (e := e) (strBase := fun _ => 0) (n := n)
    he_none hb1 hp1 hsz1 hal1 (fun j _ => ⟨0, by rw [hby1]⟩)
  dsimp only; rw [hwr]; exact ⟨_, rfl⟩

theorem allocVarInit_amfPropInvalid_prop {e : Env} {mem : Mem} {base strBase : Nat → UInt64}
    {i n : Nat} {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat}
    (hne0 : mem.nextBlock ≠ 0) (he_none : e.lookup "AMF_INVALID" = none)
    (ha : allocVarInit baseProg e mem base strBase i n amfTU_global_AMFProp_Invalid = some (bid, ty, mm, nn)) :
    bid ≠ 0 ∧ ty = .const_ amfPropTy ∧
    ∃ blk, mm.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      blk.size = 48 ∧ blk.align = 8 ∧ (∀ j < 48, ∃ u, blk.bytes j = .byte u) ∧
      ((List.range 4).map (fun j => blk.bytes (16 + j)) = Mem.encodeInt .u32 255) := by
  rw [allocVarInit.eq_1] at ha
  simp only [amfTU_global_AMFProp_Invalid, resolveDeclTy, baseProg_tags_eq, bind, Option.bind] at ha
  have hsz : max 1 (sizeofTy baseTags (.const_ amfPropTy)) = 48 := by cbv
  have hal : max 1 (alignofTy baseTags (.const_ amfPropTy)) = 8 := by cbv
  rw [hsz, hal] at ha
  cases hc : allocChecked mem 48 8 .rw .global (base i) (fun _ => .byte 0) with
  | none => rw [hc] at ha; cases ha
  | some p =>
    rcases p with ⟨bid0, m1⟩
    rw [hc] at ha
    obtain ⟨rfl, blk1, hb1, hk1, hp1, hsz1, hal1, hby1⟩ := allocChecked_block_prop hc
    obtain ⟨m', blk', hb', hk', hsz', hal', hall', htype', hwr⟩ :=
      writeInit_amfProp_invalid (e := e) (strBase := strBase) (n := n)
        he_none hb1 hp1 hsz1 hal1 (fun j _ => ⟨0, by rw [hby1]⟩)
    dsimp only at ha
    rw [hwr] at ha
    have hro : (CTy.const_ amfPropTy).isReadOnly = true := rfl
    simp only [hro, ↓reduceIte] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    exact ⟨hne0, rfl, { blk' with perm := .ro }, by simp [hb'], hk'.trans hk1, rfl, hsz', hal', hall', htype'⟩

private theorem readBytes16_of_writes {m0 m1 m2 : Mem} {b : BlockId} {blk0 blk1 blk2 : Block}
    {bs1 bs2 expected : List MemByte}
    (hb0 : m0.blocks b = some blk0) (hsz0 : blk0.size = 16) (hby0 : blk0.bytes = fun _ => .byte 0)
    (hw1 : m0.writeBytes b 0 bs1 = some m1) (hb1 : m1.blocks b = some blk1)
    (hw2 : m1.writeBytes b (Int64.ofNat 8) bs2 = some m2) (hb2 : m2.blocks b = some blk2)
    (hlen : expected.length = 16)
    (hmatch : ∀ j < 16,
      (if 8 ≤ j ∧ j < 8 + bs2.length then bs2[j - 8]?.getD .undef
       else if j < bs1.length then bs1[j]?.getD .undef else .byte 0) = expected[j]!) :
    ({ m2 with
       blocks := fun x => if x == b then (m2.blocks b).map ({ · with perm := .ro }) else m2.blocks x
       fresh := fun x hx => by
         by_cases hxb : x == b
         · have heq : x = b := beq_iff_eq.mp hxb; subst heq; simp [m2.fresh x hx]
         · simp [hxb, m2.fresh x hx] } : Mem).readBytes b 0 16 = some expected := by
  have heq2 := writeBytes_blocks_eq hb1 hw2
  have heq1 := writeBytes_blocks_eq hb0 hw1
  rw [heq2] at hb2; cases hb2
  rw [heq1] at hb1; cases hb1
  unfold Mem.readBytes
  simp only [beq_self_eq_true, ↓reduceIte, heq2, Option.map_some, bind, Option.bind, pure, Pure.pure]
  have hin : Mem.inBounds
      { size := blk0.size, align := blk0.align, perm := .ro, kind := blk0.kind, baseAddr := blk0.baseAddr,
        bytes := fun i =>
          if (Int64.ofNat 8).toInt.toNat ≤ i ∧ i < (Int64.ofNat 8).toInt.toNat + bs2.length then
            bs2[i - (Int64.ofNat 8).toInt.toNat]?.getD .undef
          else if (0 : Int64).toInt.toNat ≤ i ∧ i < (0 : Int64).toInt.toNat + bs1.length then
            bs1[i - (0 : Int64).toInt.toNat]?.getD .undef
          else blk0.bytes i,
        sizeLt := blk0.sizeLt, alignPos := blk0.alignPos, baseAligned := blk0.baseAligned } 0 16 = true := by
    rw [inBounds_iff]; simp [hsz0]
  rw [hin]; simp only [guard_true, Option.some.injEq]
  apply List.ext_getElem
  · simp [hlen]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, Int64.toInt_zero, Int.toNat_zero, Nat.zero_add]
    have hj16 : j < 16 := by simp at h1; exact h1
    have h8 : (Int64.ofNat 8).toInt.toNat = 8 := rfl
    simp only [h8, hby0, Nat.zero_le, true_and, Nat.sub_zero]
    rw [hmatch j hj16, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem allocVarInit_amfObjInvalid_prop {e : Env} {mem : Mem} {base strBase : Nat → UInt64}
    {i n : Nat} {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat}
    (hne0 : mem.nextBlock ≠ 0)
    (ha : allocVarInit baseProg e mem base strBase i n amfTU_global_AMFObj_Invalid = some (bid, ty, mm, nn)) :
    bid ≠ 0 ∧ ty = .const_ amfObjTy ∧
    ∃ blk, mm.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      blk.size = 16 ∧ blk.align = 8 ∧
      mm.readBytes bid 0 16 = some (Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0) ++ Mem.encodeNull) := by
  rw [allocVarInit.eq_1] at ha
  simp only [amfTU_global_AMFObj_Invalid, resolveDeclTy, baseProg_tags_eq, bind, Option.bind] at ha
  have hsz : max 1 (sizeofTy baseTags (.const_ amfObjTy)) = 16 := by cbv
  have hal : max 1 (alignofTy baseTags (.const_ amfObjTy)) = 8 := by cbv
  rw [hsz, hal] at ha
  cases hc : allocChecked mem 16 8 .rw .global (base i) (fun _ => .byte 0) with
  | none => rw [hc] at ha; cases ha
  | some p =>
    rcases p with ⟨bid0, m1⟩
    rw [hc] at ha
    obtain ⟨rfl, blk1, hb1, hk1, hp1, hsz1, hal1, hby1⟩ := allocChecked_block_prop hc
    obtain ⟨m2, m3, hw1, hw2, hwr⟩ := writeInit_amfObj_zeros (e := e) (strBase := strBase) (n := n)
      hb1 hp1 (by omega) hal1
    have hwr' : writeInitVal baseProg e m1 strBase mem.nextBlock 0 (.const_ amfObjTy)
        (.list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)]) n = some (m3, n) := by
      simpa [writeInitVal, CTy.unqual] using hwr
    dsimp only at ha
    rw [hwr'] at ha
    have hro : (CTy.const_ amfObjTy).isReadOnly = true := rfl
    simp only [hro, ↓reduceIte] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    obtain ⟨blk2, hb2, hk2, _, hsz2, hal2⟩ := writeBytes_block_meta hb1 hw1
    obtain ⟨blk3, hb3, hk3, _, hsz3, hal3⟩ := writeBytes_block_meta hb2 hw2
    refine ⟨hne0, rfl, { blk3 with perm := .ro }, by simp [hb3],
      hk3.trans (hk2.trans hk1), rfl, hsz3.trans (hsz2.trans hsz1),
      hal3.trans (hal2.trans hal1), ?_⟩
    exact readBytes16_of_writes hb1 hsz1 hby1 hw1 hb2 hw2 hb3 (by decide) fun j hj => by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => decide
      | _ + 16, hj => omega

theorem allocVarInit_avEmpty_prop {e : Env} {mem : Mem} {base strBase : Nat → UInt64}
    {i n : Nat} {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat}
    (hne0 : mem.nextBlock ≠ 0)
    (ha : allocVarInit baseProg e mem base strBase i n amfTU_global_AV_empty = some (bid, ty, mm, nn)) :
    bid ≠ 0 ∧ ty = .const_ avalTy ∧
    ∃ blk, mm.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      blk.size = 16 ∧ blk.align = 8 ∧
      mm.readBytes bid 0 16 = some (Mem.encodeNull ++ Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0)) := by
  rw [allocVarInit.eq_1] at ha
  simp only [amfTU_global_AV_empty, resolveDeclTy, baseProg_tags_eq, bind, Option.bind] at ha
  have hsz : max 1 (sizeofTy baseTags (.const_ avalTy)) = 16 := by cbv
  have hal : max 1 (alignofTy baseTags (.const_ avalTy)) = 8 := by cbv
  rw [hsz, hal] at ha
  cases hc : allocChecked mem 16 8 .rw .global (base i) (fun _ => .byte 0) with
  | none => rw [hc] at ha; cases ha
  | some p =>
    rcases p with ⟨bid0, m1⟩
    rw [hc] at ha
    obtain ⟨rfl, blk1, hb1, hk1, hp1, hsz1, hal1, hby1⟩ := allocChecked_block_prop hc
    obtain ⟨m2, m3, hw1, hw2, hwr⟩ := writeInit_aval_zeros (e := e) (strBase := strBase) (n := n)
      hb1 hp1 (by omega) hal1
    have hwr' : writeInitVal baseProg e m1 strBase mem.nextBlock 0 (.const_ avalTy)
        (.list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)]) n = some (m3, n) := by
      simpa [writeInitVal, CTy.unqual] using hwr
    dsimp only at ha
    rw [hwr'] at ha
    have hro : (CTy.const_ avalTy).isReadOnly = true := rfl
    simp only [hro, ↓reduceIte] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    obtain ⟨blk2, hb2, hk2, _, hsz2, hal2⟩ := writeBytes_block_meta hb1 hw1
    obtain ⟨blk3, hb3, hk3, _, hsz3, hal3⟩ := writeBytes_block_meta hb2 hw2
    refine ⟨hne0, rfl, { blk3 with perm := .ro }, by simp [hb3],
      hk3.trans (hk2.trans hk1), rfl, hsz3.trans (hsz2.trans hsz1),
      hal3.trans (hal2.trans hal1), ?_⟩
    exact readBytes16_of_writes hb1 hsz1 hby1 hw1 hb2 hw2 hb3 (by decide) fun j hj => by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => decide
      | _ + 16, hj => omega

/-! ## 3. `AmfInit`: Shared Initialized Program State -/

def AmfInit (prog : Prog) (env : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  prog.tags = baseTags ∧
  prog.globalEnv = env ∧
  prog.fns = baseProg.fns ∧
  prog.fnProtos = baseProg.fnProtos ∧
  (∀ fn, prog.fnStatics fn = []) ∧
  os0.errnoBlk = 0 ∧
  (∀ k, k ∉ allGlobalNames → env.lookup k = none) ∧
  (∃ b_pi blk_pi,
    b_pi ≠ 0 ∧ env.lookup "AMFProp_Invalid" = some (b_pi, .const_ amfPropTy) ∧
    m0.blocks b_pi = some blk_pi ∧ blk_pi.kind = .global ∧ blk_pi.perm = .ro ∧
    blk_pi.size = 48 ∧ blk_pi.align = 8 ∧ (∀ j < 48, ∃ u, blk_pi.bytes j = .byte u) ∧
    (List.range 4).map (fun j => blk_pi.bytes (16 + j)) = Mem.encodeInt .u32 255) ∧
  (∃ b_oi blk_oi,
    b_oi ≠ 0 ∧ env.lookup "AMFObj_Invalid" = some (b_oi, .const_ amfObjTy) ∧
    m0.blocks b_oi = some blk_oi ∧ blk_oi.kind = .global ∧ blk_oi.perm = .ro ∧
    blk_oi.size = 16 ∧ blk_oi.align = 8 ∧
    m0.readBytes b_oi 0 16 = some (Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0) ++ Mem.encodeNull)) ∧
  (∃ b_av blk_av,
    b_av ≠ 0 ∧ env.lookup "AV_empty" = some (b_av, .const_ avalTy) ∧
    m0.blocks b_av = some blk_av ∧ blk_av.kind = .global ∧ blk_av.perm = .ro ∧
    blk_av.size = 16 ∧ blk_av.align = 8 ∧
    m0.readBytes b_av 0 16 = some (Mem.encodeNull ++ Mem.encodeInt .i32 0 ++ List.replicate 4 (.byte 0)))

/-! ## 4. `parseurlExt` ↔ `emptyExt` / `memExt` & `LogGlobals` Preservation -/

theorem parseurlExt_eq_libc_of_not_covered {fn : String} (hnot : fn ∉ coveredSymbols) :
    ∀ args m os out, parseurlExt fn args m os out ↔ Libc.ExtStep fn args m os out := by
  intro args m os out
  simp [parseurlExt, hnot]

theorem restrictExt_parseurl_eq_libc {syms : List String}
    (hdisj : ∀ s ∈ syms, s ∉ coveredSymbols) :
    restrictExt parseurlExt syms = restrictExt Libc.ExtStep syms := by
  funext fn args m os out
  unfold restrictExt
  by_cases h : fn ∈ syms
  · simp [h, parseurlExt_eq_libc_of_not_covered (hdisj fn h)]
  · simp [h]

theorem restrictExt_parseurl_nil : restrictExt parseurlExt [] = emptyExt :=
  restrictExt_parseurl_eq_libc (fun _ h => by cases h)

theorem restrictExt_parseurl_mem : restrictExt parseurlExt memExtSyms = memExt :=
  restrictExt_parseurl_eq_libc (fun s hs => by
    simp only [memExtSyms, coveredSymbols, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem adequacy_frameHalf_restrict_ext {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {extSyms : List String} {s0 : RunState} {f : String} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m0 : Mem} {os0 : OSState} {rt : CTy}
    {allowed : BlockSet} {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop rt)))
    (hoobExt : ExtOOBPreserved (restrictExt ext extSyms))
    (hnewExt : ExtNewBlocksOk (restrictExt ext extSyms) allowed)
    (hwp : ∀ n, WP prog cfg (restrictExt ext extSyms) n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg ext s0 ∧
    ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  have hm0 : stateMem s0 = some m0 := by
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd
    rfl
  obtain ⟨hsafeR, hpostR⟩ := WP.adequacy hwp
  refine ⟨ContractBridge.safe_of_safe_restrict hsafeR, fun rv m' os' hstar => ?_⟩
  have hstarR := ContractBridge.star_restrict_of_star hsafeR hstar
  obtain ⟨hsPCM, hP⟩ := hpostR rv m' os' hstarR
  have hoob := star_oob_preserved hoobExt hstarR hm0 rfl
  have hnew := C99.Logic.star_new_blocks_ok hnewExt hd hstarR
  exact ⟨hsPCM, hP, framePreserved_half hsPCM hoob hnew⟩

theorem logGlobals_preserved_of_frame {tags : TypeEnv} {env : Env} {errno : BlockId}
    {m0 m m' : Mem} {allowed : BlockSet}
    (hlg : LogGlobals tags env errno m0 m)
    (hfr : FramePreserved m m' allowed)
    (hdisj : ∀ b, allowed b → ¬ LibGlobals errno m0 b)
    (hdbg_in_lib : ∀ b ty, env.lookup "RTMP_debuglevel" = some (b, ty) → LibGlobals errno m0 b) :
    LogGlobals tags env errno m0 m' := by
  refine ⟨fun b blk hb hne hk => ?_, ?_⟩
  · have hlib : LibGlobals errno m0 b := ⟨blk, hb, hne, hk⟩
    have hnot : ¬ allowed b := fun ha => hdisj b ha hlib
    obtain ⟨hro, hrw⟩ := hlg.1 b blk hb hne hk
    constructor
    · intro hpro
      have hm := hro hpro
      have hlive : (m.blocks b).isSome := by rw [hm]; rfl
      exact (hfr.1 b hlive hnot).trans hm
    · intro hprw
      obtain ⟨blk', hbm, rest⟩ := hrw hprw
      have hlive : (m.blocks b).isSome := by rw [hbm]; rfl
      exact ⟨blk', (hfr.1 b hlive hnot).trans hbm, rest⟩
  · obtain ⟨b, ty, v, hl, hr⟩ := hlg.2
    have hlib := hdbg_in_lib b ty hl
    have hnot : ¬ allowed b := fun ha => hdisj b ha hlib
    have hlive : (m.blocks b).isSome := by
      obtain ⟨blk0, hb0, hne0, hk0⟩ := hlib
      cases hp0 : blk0.perm with
      | ro => rw [(hlg.1 b blk0 hb0 hne0 hk0).1 hp0]; rfl
      | rw =>
        obtain ⟨blk', hbm, _⟩ := (hlg.1 b blk0 hb0 hne0 hk0).2 hp0
        rw [hbm]; rfl
    refine ⟨b, ty, v, hl, ?_⟩
    have hbeq := hfr.1 b hlive hnot
    unfold Sem.readVal Mem.readBytes at hr ⊢
    simp only [hbeq]
    exact hr

theorem logEffect_amf_trivial {tags : TypeEnv} {env : Env} {m m' : Mem}
    {fnName : String} {args : List Val} {rv : Val}
    (h1 : fnName ≠ "RTMP_LogSetOutput") (h2 : fnName ≠ "RTMP_LogSetLevel")
    (h3 : fnName ≠ "RTMP_LogSetCallback") (h4 : fnName ≠ "RTMP_LogGetLevel") :
    LogEffect tags env m m' fnName args rv := by
  unfold LogEffect
  split <;> first | exact trivial | (exfalso; first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl)

theorem framePreserved_weaken_right {m m' : Mem} {S1 S2 : BlockSet}
    (h : FramePreserved m m' S2) : FramePreserved m m' (fun b => S1 b ∨ S2 b) :=
  ⟨fun b hb hn => h.1 b hb (fun hm => hn (.inr hm)),
   fun b blk h0 hs hn => h.2 b blk h0 hs (fun hm => hn (.inr hm))⟩

/-- One-shot `PCMFnValid` → `callState` bridge over `parseurlExt` for non-void loop-free functions. -/
theorem bridge_call_nonvoid_parseurl {prog : Prog} {cfg : PointerConfig} {extSyms : List String}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {allowed : BlockSet}
    {Post : Val → Mem → OSState → Prop}
    (ok : String → Bool)
    (hdisjCov : ∀ s ∈ extSyms, s ∉ coveredSymbols)
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hnv : S.retTy.isVoid = false)
    (hoob : ExtOOBPreserved (restrictExt Libc.ExtStep extSyms))
    (hnew : ExtNewBlocksOk (restrictExt Libc.ExtStep extSyms) allowed)
    (hbodyOk : stmtOk ok fn.body = true)
    (hparamsOk : ∀ p ∈ fn.params, ok p.name = false)
    (hgenvOk : envOk ok (prog.fnStatics fnName ++ prog.globalEnv))
    (henumOk : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog cfg parseurlExt sym)
    (hValid : ∀ n, PCMFnValid prog cfg (restrictExt Libc.ExtStep extSyms) n fnName S)
    (hpre : PCMSt m (S.pre g args) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hpostCast : ∀ rv m' os', PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      castVal m' S.retTy rv = some rv ∧ Post rv m' os') :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg parseurlExt s ∧
      TerminatesSafely prog cfg parseurlExt s ∧
      ∀ rv m' os', Star (Step prog cfg parseurlExt) s (.returned rv m' os') →
        PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) ∧
        Post rv m' os' ∧
        C99.Spec.FramePreserved m m' allowed := by
  have hre : restrictExt parseurlExt extSyms = restrictExt Libc.ExtStep extSyms :=
    restrictExt_parseurl_eq_libc hdisjCov
  obtain ⟨s, hs, hd⟩ := stepDet_callState_eq (cfg := cfg) (env := env) (m := m) (os := os) (args := args) hproto
  have hwp : ∀ n, WP prog cfg (restrictExt parseurlExt extSyms) n s
      (fun rv m' os' => PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) ∧ Post rv m' os') := by
    intro n
    rw [hre]
    refine wp_of_callState hd (hValid n) rfl hco hpre hpreOS hnv ?_
    intro rv m' os' hSt' hOS'
    obtain ⟨hcast, hP⟩ := hpostCast rv m' os' hSt' hOS'
    exact ⟨rv, hcast, hSt', hP⟩
  obtain ⟨hsafe, hres⟩ := adequacy_frameHalf_restrict_ext hd (hre.symm ▸ hoob) (hre.symm ▸ hnew) hwp
  have hterm : TerminatesSafely prog cfg parseurlExt s :=
    terminatesSafely_of_safe_call ok hd hfn hbodyOk hparamsOk hgenvOk henumOk hcallees hsafe
  exact ⟨s, hs, hsafe, hterm, hres⟩

/-- One-shot `PCMFnValid` → `callState` bridge over `parseurlExt` for `void` loop-free functions. -/
theorem bridge_call_void_parseurl {prog : Prog} {cfg : PointerConfig} {extSyms : List String}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {allowed : BlockSet}
    {Post : Val → Mem → OSState → Prop}
    (ok : String → Bool)
    (hdisjCov : ∀ s ∈ extSyms, s ∉ coveredSymbols)
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hv : S.retTy.isVoid = true)
    (hoob : ExtOOBPreserved (restrictExt Libc.ExtStep extSyms))
    (hnew : ExtNewBlocksOk (restrictExt Libc.ExtStep extSyms) allowed)
    (hbodyOk : stmtOk ok fn.body = true)
    (hparamsOk : ∀ p ∈ fn.params, ok p.name = false)
    (hgenvOk : envOk ok (prog.fnStatics fnName ++ prog.globalEnv))
    (henumOk : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog cfg parseurlExt sym)
    (hValid : ∀ n, PCMFnValid prog cfg (restrictExt Libc.ExtStep extSyms) n fnName S)
    (hpre : PCMSt m (S.pre g args) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hpost : ∀ rv m' os', PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      PCMSt m' (S.post g args .void) (frameHalfPCM m allowed) ∧ Post .void m' os') :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg parseurlExt s ∧
      TerminatesSafely prog cfg parseurlExt s ∧
      ∀ rv m' os', Star (Step prog cfg parseurlExt) s (.returned rv m' os') →
        rv = .void ∧
        PCMSt m' (S.post g args .void) (frameHalfPCM m allowed) ∧
        Post .void m' os' ∧
        C99.Spec.FramePreserved m m' allowed := by
  have hre : restrictExt parseurlExt extSyms = restrictExt Libc.ExtStep extSyms :=
    restrictExt_parseurl_eq_libc hdisjCov
  obtain ⟨s, hs, hd⟩ := stepDet_callState_eq (cfg := cfg) (env := env) (m := m) (os := os) (args := args) hproto
  have hwp : ∀ n, WP prog cfg (restrictExt parseurlExt extSyms) n s
      (fun rv m' os' => PCMSt m' (S.post g args .void) (frameHalfPCM m allowed) ∧ (rv = .void ∧ Post .void m' os')) := by
    intro n
    rw [hre]
    refine wp_of_callState_void hd (hValid n) rfl hco hpre hpreOS hv ?_
    intro rv m' os' hSt' hOS'
    obtain ⟨hStV, hP⟩ := hpost rv m' os' hSt' hOS'
    exact ⟨hStV, rfl, hP⟩
  obtain ⟨hsafe, hres⟩ := adequacy_frameHalf_restrict_ext hd (hre.symm ▸ hoob) (hre.symm ▸ hnew) hwp
  have hterm : TerminatesSafely prog cfg parseurlExt s :=
    terminatesSafely_of_safe_call ok hd hfn hbodyOk hparamsOk hgenvOk henumOk hcallees hsafe
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨hStV, ⟨hEq, hP⟩, hFr⟩ := hres rv m' os' hstar
    ⟨hEq, hStV, hP, hFr⟩⟩

theorem calleeTerminates_ext_parseurl {prog : Prog} {cfg : PointerConfig} {sym : String}
    (hfn : prog.fns sym = none) (hnot : sym ∉ coveredSymbols) :
    CalleeTerminates prog cfg parseurlExt sym := by
  refine calleeTerminates_ext hfn fun args m os => ?_
  by_cases h : ∃ ret m' os', Libc.ExtOk sym args m os ret m' os'
  · obtain ⟨ret, m', os', hok⟩ := h
    exact ⟨.ok ret m' os', (parseurlExt_eq_libc_of_not_covered hnot args m os (.ok ret m' os')).mpr hok⟩
  · exact ⟨.ub, (parseurlExt_eq_libc_of_not_covered hnot args m os .ub).mpr h⟩

/-! ## 5. Byte-Slice & Big-Endian Helpers -/

theorem u8_pointsTo_of_byte {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac} {u : UInt8}
    (hhi : o + 1 ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q [MemByte.byte u] ⊢
      PointsTo tags b o q (.int .u8) (.int .u8 u.toBitVec) := by
  have henc : encodeTyped? (.int .u8) (.int .u8 u.toBitVec) = some [MemByte.byte u] := by
    unfold encodeTyped? scalarKind? encodeScalar? Mem.encodeInt
    simp only [CTy.unqual, Option.bind, ↓reduceDIte, IntKind.bytes, IntKind.bits]
    change some [MemByte.byte (UInt8.ofNat ((u.toBitVec.toNat >>> 0) % 256))] = some [MemByte.byte u]
    congr 3; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  have hal : (bm.baseAddr.toNat + o) % alignofTy tags (.int .u8) = 0 := by
    have : alignofTy tags (.int .u8) = 1 := by unfold alignofTy alignofAux; rfl
    rw [this]; exact Nat.mod_one _
  unfold PointsTo
  exact pexists_intro bm (pexists_intro [MemByte.byte u]
    (psep_pure_intro_left ⟨henc, hal, hhi⟩ (Entails.refl _)))

theorem i8_pointsTo_of_byte {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac} {u : UInt8}
    (hhi : o + 1 ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q [MemByte.byte u] ⊢
      PointsTo tags b o q (.int .i8) (.int .i8 u.toBitVec) := by
  have henc : encodeTyped? (.int .i8) (.int .i8 u.toBitVec) = some [MemByte.byte u] := by
    unfold encodeTyped? scalarKind? encodeScalar? Mem.encodeInt
    simp only [CTy.unqual, Option.bind, ↓reduceDIte, IntKind.bytes, IntKind.bits]
    change some [MemByte.byte (UInt8.ofNat ((u.toBitVec.toNat >>> 0) % 256))] = some [MemByte.byte u]
    congr 3; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  have hal : (bm.baseAddr.toNat + o) % alignofTy tags (.int .i8) = 0 := by
    have : alignofTy tags (.int .i8) = 1 := by unfold alignofTy alignofAux; rfl
    rw [this]; exact Nat.mod_one _
  unfold PointsTo
  exact pexists_intro bm (pexists_intro [MemByte.byte u]
    (psep_pure_intro_left ⟨henc, hal, hhi⟩ (Entails.refl _)))

theorem readable_bytes_list {m : Mem} {p : Val} {n : Nat} (hr : Readable m p n) :
    ∃ (b : BlockId) (off : Int64) (blk : Block) (bs : List UInt8),
      p = .ptr b off ∧ m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat + n ≤ blk.size ∧
      bs.length = n ∧ m.readBytes b off n = some (bs.map .byte) := by
  obtain ⟨b, off, blk, rfl, hmb, hin, hbytes⟩ := hr
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  let bs : List UInt8 := (List.range n).map fun i =>
    match blk.bytes (off.toInt.toNat + i) with | .byte u => u | _ => 0
  have hlen : bs.length = n := by simp [bs]
  have hrb : m.readBytes b off n = some (bs.map .byte) := by
    unfold Mem.readBytes
    simp only [hmb, hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    apply List.ext_getElem
    · simp [bs]
    · intro i h1 _
      simp only [bs, List.getElem_map, List.getElem_range]
      have hi : i < n := by simp at h1; exact h1
      obtain ⟨u, hu⟩ := hbytes i hi
      rw [hu]
  exact ⟨b, off, blk, bs, rfl, hmb, hlo, hhi, hlen, hrb⟩

theorem pcm_fnValid_of_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {f : String} {fn : FnDef} {S : PCMFnSpec}
    (hfn : prog.fns f = some fn)
    (hok : PCMFnDefOK fn S)
    (hbody : ∀ n, PCMBodyValid prog cfg ext n f fn S) :
    ∀ n, PCMFnValid prog cfg ext n f S
  | 0 => PCMFnValid.zero f S
  | _n + 1 => pcm_fnValid_succ_of_body hfn hok (fun i _ => hbody i)

theorem pcmSt_emp_frameHalf_of_eq {m m' : Mem} {allowed : BlockSet}
    (hnb : m.nextBlock ≤ m'.nextBlock)
    (heq : ∀ b, (m.blocks b).isSome → ¬ allowed b → m'.blocks b = m.blocks b) :
    PCMSt m' pemp (frameHalfPCM m allowed) := by
  have h0 := of_frameHalf_emp m allowed
  obtain ⟨h, hemp, hc, hv⟩ := h0
  refine ⟨h, hemp, hc, ?_⟩
  have hhe : h = Heaplet.empty := hemp
  subst hhe
  rw [Heaplet.op_empty_left] at hv ⊢
  have hfo_some : ∀ {b blk}, frameOutside m allowed b = some blk → m.blocks b = some blk ∧ ¬ allowed b := by
    intro b blk hfo
    unfold frameOutside at hfo
    split at hfo
    · cases hfo
    · next hna => exact ⟨hfo, hna⟩
  refine ⟨?_, ?_, ?_⟩
  · intro b i q mb hby
    obtain ⟨blk, hb, hlt, hget⟩ := hv.1 b i q mb hby
    have hnot : ¬ allowed b := by
      unfold frameHalfPCM at hby; dsimp only at hby
      cases hfo : frameOutside m allowed b with
      | none => rw [hfo] at hby; cases hby
      | some blk0 => exact (hfo_some hfo).2
    have hlive : (m.blocks b).isSome := by rw [hb]; rfl
    exact ⟨blk, (heq b hlive hnot).trans hb, hlt, hget⟩
  · intro b bm hbm
    obtain ⟨hsz, hmeta⟩ := hv.2.1 b bm hbm
    unfold frameHalfPCM at hbm; dsimp only at hbm
    cases hfo : frameOutside m allowed b with
    | none => rw [hfo] at hbm; cases hbm
    | some blk0 =>
      obtain ⟨hmb0, hnot⟩ := hfo_some hfo
      have hlive : (m.blocks b).isSome := by rw [hmb0]; rfl
      exact ⟨Nat.lt_of_lt_of_le hsz hnb, fun blk hb' => hmeta blk ((heq b hlive hnot).symm.trans hb')⟩
  · intro b sz kind hd
    obtain ⟨blk, hb, hsz, hk⟩ := hv.2.2 b sz kind hd
    unfold frameHalfPCM at hd; dsimp only at hd
    cases hfo : frameOutside m allowed b with
    | none => rw [hfo] at hd; cases hd
    | some blk0 =>
      obtain ⟨hmb0, hnot⟩ := hfo_some hfo
      have hlive : (m.blocks b).isSome := by rw [hmb0]; rfl
      exact ⟨blk, (heq b hlive hnot).trans hb, hsz, hk⟩

theorem alloc_preserves_old {m m' : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {ba : UInt64} {init : Nat → MemByte} {bid : BlockId}
    (hsz : sz < ptrDiffLimit) (hal : 0 < al) (hba : ba.toNat % al = 0)
    (h : m.alloc sz al perm kind ba init hsz hal hba = (bid, m')) :
    bid = m.nextBlock ∧
    (∀ b, (m.blocks b).isSome → b ≠ bid ∧ m'.blocks b = m.blocks b) := by
  injection h with h1 h2; subst h1 h2
  refine ⟨rfl, fun b hb => ?_⟩
  have hlt : b < m.nextBlock := by
    cases hmb : m.blocks b with
    | none => rw [hmb] at hb; cases hb
    | some blk => exact C99.Proof.lt_nextBlock_of_some hmb
  have hne : b ≠ m.nextBlock := Nat.ne_of_lt hlt
  exact ⟨hne, by simp [hne]⟩

theorem freeStack_blocks_of_not_mem {m : Mem} {bids : List BlockId} {b : BlockId}
    (hnot : b ∉ bids) : (m.freeStack bids).blocks b = m.blocks b := by
  simp [Mem.freeStack, hnot]

end Rtmpdump.Proof.Amf
