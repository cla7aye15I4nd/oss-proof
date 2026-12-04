import Rtmpdump.Proof.Amf.Init

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-!
# Program Initialization & `RTMP` Struct Layouts for `librtmp/rtmp.c` (`Rtmpdump.Proof.Rtmp.Init`)

Provides:
1. `RtmpInit`: extends `AmfInit` with the live writable global `RTMP_ctrlC` (`int`).
2. `allocVarInit_ctrlC_prop`: unpacks `RTMP_ctrlC` from `initProg`.
3. `initGlobs_rtmp_some`: compact, modular proof that `initProg.initGlobs` succeeds for all 77
   globals of `librtmp/rtmp.c`.
4. Exact struct layouts (`RTMP`, `RTMPPacket`, `RTMPSockBuf`, `RTMP_LNK`, `RTMP_METHOD`) and
   direct `WPTermSep` → `LinkedSafety` bridges.
-/

namespace Rtmpdump.Proof.Rtmp

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open SepLogic.PCM.ApiTemplate SepLogic.PCM.LoopFreeTerm SepLogic.PCM.ContractBridge
open Rtmpdump.Spec Rtmpdump.Log Rtmpdump.Hashswf Rtmpdump.Parseurl Rtmpdump.Amf Rtmpdump.Rtmp
open Rtmpdump.External.Strings Rtmpdump.Proof.Amf

/-! ## 1. `RtmpInit` & `RTMP` Struct Layouts -/

def RtmpInit (prog : Prog) (env : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  AmfInit prog env m0 os0 ∧
  ∃ b_ctrlC blk_ctrlC,
    b_ctrlC ≠ 0 ∧ env.lookup "RTMP_ctrlC" = some (b_ctrlC, .int .i32) ∧
    m0.blocks b_ctrlC = some blk_ctrlC ∧ blk_ctrlC.kind = .global ∧ blk_ctrlC.perm = .rw ∧
    blk_ctrlC.size = 4 ∧ blk_ctrlC.align = 4 ∧
    (∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → bd ≠ b_ctrlC)

abbrev rtmpTy : CTy := .typedef "RTMP" (.structTy "RTMP")
abbrev rtmpPacketTy : CTy := .typedef "RTMPPacket" (.structTy "RTMPPacket")
abbrev rtmpSockBufTy : CTy := .typedef "RTMPSockBuf" (.structTy "RTMPSockBuf")
abbrev rtmpLnkTy : CTy := .typedef "RTMP_LNK" (.structTy "RTMP_LNK")
abbrev rtmpMethodTy : CTy := .typedef "RTMP_METHOD" (.structTy "RTMP_METHOD")
abbrev u8Ty : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
abbrev u32Ty : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
abbrev i32TdTy : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
abbrev sizeTTy : CTy := .typedef "size_t" (.int .u64)

theorem sizeof_RTMP : sizeofTy baseTags (.structTy "RTMP") = 16984 := by cbv
theorem alignof_RTMP : alignofTy baseTags (.structTy "RTMP") = 8 := by cbv
theorem sizeof_RTMPPacket : sizeofTy baseTags (.structTy "RTMPPacket") = 40 := by cbv
theorem alignof_RTMPPacket : alignofTy baseTags (.structTy "RTMPPacket") = 8 := by cbv
theorem sizeof_RTMP_METHOD : sizeofTy baseTags (.structTy "RTMP_METHOD") = 24 := by cbv
theorem alignof_RTMP_METHOD : alignofTy baseTags (.structTy "RTMP_METHOD") = 8 := by cbv
theorem sizeof_urlopt : sizeofTy baseTags (.structTy "urlopt") = 40 := by cbv
theorem alignof_urlopt : alignofTy baseTags (.structTy "urlopt") = 8 := by cbv

theorem field_RTMP_m_sb : fieldLayout? baseTags (.structTy "RTMP") "m_sb" = some (272, rtmpSockBufTy) := by cbv
theorem field_RTMPSockBuf_sb_socket :
    fieldLayout? baseTags (.structTy "RTMPSockBuf") "sb_socket" = some (0, .int .i32) := by cbv
theorem field_RTMPSockBuf_sb_timedout :
    fieldLayout? baseTags (.structTy "RTMPSockBuf") "sb_timedout" = some (16400, .int .i32) := by cbv
theorem path_RTMP_sb_socket :
    memberPath? baseTags (.structTy "RTMP") ["m_sb", "sb_socket"] = some (272, .int .i32) := by cbv
theorem path_RTMP_sb_timedout :
    memberPath? baseTags (.structTy "RTMP") ["m_sb", "sb_timedout"] = some (16672, .int .i32) := by cbv
theorem field_RTMP_m_fDuration :
    fieldLayout? baseTags (.structTy "RTMP") "m_fDuration" = some (128, .flt .f64) := by cbv
theorem field_RTMP_m_nBufferMS :
    fieldLayout? baseTags (.structTy "RTMP") "m_nBufferMS" = some (20, .int .i32) := by cbv
theorem field_RTMP_m_numCalls :
    fieldLayout? baseTags (.structTy "RTMP") "m_numCalls" = some (60, .int .i32) := by cbv
theorem field_RTMP_m_methodCalls :
    fieldLayout? baseTags (.structTy "RTMP") "m_methodCalls" = some (64, .ptr rtmpMethodTy) := by cbv
theorem field_RTMP_Link :
    fieldLayout? baseTags (.structTy "RTMP") "Link" = some (16688, rtmpLnkTy) := by cbv
theorem field_RTMP_LNK_protocol :
    fieldLayout? baseTags (.structTy "RTMP_LNK") "protocol" = some (276, .int .i32) := by cbv
theorem path_RTMP_Link_protocol :
    memberPath? baseTags (.structTy "RTMP") ["Link", "protocol"] = some (16964, .int .i32) := by cbv

theorem field_RTMPPacket_headerType :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_headerType" = some (0, u8Ty) := by cbv
theorem field_RTMPPacket_packetType :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_packetType" = some (1, u8Ty) := by cbv
theorem field_RTMPPacket_hasAbsTimestamp :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_hasAbsTimestamp" = some (2, u8Ty) := by cbv
theorem field_RTMPPacket_nChannel :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_nChannel" = some (4, .int .i32) := by cbv
theorem field_RTMPPacket_nTimeStamp :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_nTimeStamp" = some (8, u32Ty) := by cbv
theorem field_RTMPPacket_nInfoField2 :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_nInfoField2" = some (12, i32TdTy) := by cbv
theorem field_RTMPPacket_nBodySize :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_nBodySize" = some (16, u32Ty) := by cbv
theorem field_RTMPPacket_nBytesRead :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_nBytesRead" = some (20, u32Ty) := by cbv
theorem field_RTMPPacket_body :
    fieldLayout? baseTags (.structTy "RTMPPacket") "m_body" = some (32, .ptr (.int .i8)) := by cbv

theorem field_RTMP_METHOD_name :
    fieldLayout? baseTags (.structTy "RTMP_METHOD") "name" = some (0, avalTy) := by cbv
theorem field_RTMP_METHOD_num :
    fieldLayout? baseTags (.structTy "RTMP_METHOD") "num" = some (16, .int .i32) := by cbv

/-! ## 2. `RTMP_ctrlC` Unpacking Lemma -/

theorem allocVarInit_ctrlC_prop {e : Env} {mem : Mem} {base strBase : Nat → UInt64}
    {i n : Nat} {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat}
    (hne0 : mem.nextBlock ≠ 0)
    (ha : allocVarInit baseProg e mem base strBase i n rtmpTU_global_RTMP_ctrlC = some (bid, ty, mm, nn)) :
    bid ≠ 0 ∧ ty = .int .i32 ∧
    ∃ blk, mm.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .rw ∧
      blk.size = 4 ∧ blk.align = 4 := by
  rw [allocVarInit.eq_1] at ha
  simp only [rtmpTU_global_RTMP_ctrlC, resolveDeclTy, baseProg_tags_eq, bind, Option.bind] at ha
  have hsz : max 1 (sizeofTy baseTags (.int .i32)) = 4 := by cbv
  have hal : max 1 (alignofTy baseTags (.int .i32)) = 4 := by cbv
  rw [hsz, hal] at ha
  cases hc : allocChecked mem 4 4 .rw .global (base i) (fun _ => .byte 0) with
  | none => rw [hc] at ha; cases ha
  | some p =>
    rcases p with ⟨bid0, m1⟩
    rw [hc] at ha
    obtain ⟨rfl, blk1, hb1, hk1, hp1, hsz1, hal1, _⟩ := allocChecked_block_prop hc
    have hro : (CTy.int .i32).isReadOnly = false := rfl
    simp only [hro, Bool.false_eq_true, ↓reduceIte] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    exact ⟨hne0, rfl, blk1, hb1, hk1, hp1, hsz1, hal1⟩

/-! ## 3. Initialization Existence for All 77 `rtmpTU` Globals -/

private theorem isAligned_of_dvd {blk : Block} {o al : Nat}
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

private theorem writeBytes_block_meta' {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    {blk : Block} (hb : m.blocks b = some blk) (hw : m.writeBytes b off bs = some m') :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm ∧
      blk'.size = blk.size ∧ blk'.align = blk.align :=
  ⟨_, writeBytes_blocks_eq hb hw, rfl, rfl, rfl, rfl⟩

private theorem tag_AVal' :
    baseTags.lookup "AVal" = some (.structDef [("av_val", .ptr (.int .i8)), ("av_len", .int .i32)]) := by cbv

private theorem tag_urlopt :
    baseTags.lookup "urlopt" =
      some (.structDef [
        ("name", avalTy),
        ("off", .typedef "off_t" (.typedef "__off_t" (.int .i64))),
        ("otype", .int .i32),
        ("omisc", .int .i32),
        ("use", .ptr (.int .i8))]) := by cbv

private theorem nm_AVal_0 : nextInitMember baseTags 0 0 [("av_val", .ptr (.int .i8)), ("av_len", .int .i32)] =
    some (0, .ptr (.int .i8), 8, 0, [("av_len", .int .i32)]) := by cbv
private theorem nm_AVal_1 : nextInitMember baseTags 8 0 [("av_len", .int .i32)] =
    some (8, .int .i32, 12, 0, []) := by cbv

private theorem nm_urlopt_0 : nextInitMember baseTags 0 0
    [("name", avalTy), ("off", .typedef "off_t" (.typedef "__off_t" (.int .i64))),
     ("otype", .int .i32), ("omisc", .int .i32), ("use", .ptr (.int .i8))] =
    some (0, avalTy, 16, 0,
      [("off", .typedef "off_t" (.typedef "__off_t" (.int .i64))),
       ("otype", .int .i32), ("omisc", .int .i32), ("use", .ptr (.int .i8))]) := by cbv
private theorem nm_urlopt_1 : nextInitMember baseTags 16 0
    [("off", .typedef "off_t" (.typedef "__off_t" (.int .i64))),
     ("otype", .int .i32), ("omisc", .int .i32), ("use", .ptr (.int .i8))] =
    some (16, .typedef "off_t" (.typedef "__off_t" (.int .i64)), 24, 0,
      [("otype", .int .i32), ("omisc", .int .i32), ("use", .ptr (.int .i8))]) := by cbv
private theorem nm_urlopt_2 : nextInitMember baseTags 24 0
    [("otype", .int .i32), ("omisc", .int .i32), ("use", .ptr (.int .i8))] =
    some (24, .int .i32, 28, 0, [("omisc", .int .i32), ("use", .ptr (.int .i8))]) := by cbv
private theorem nm_urlopt_3 : nextInitMember baseTags 28 0
    [("omisc", .int .i32), ("use", .ptr (.int .i8))] =
    some (28, .int .i32, 32, 0, [("use", .ptr (.int .i8))]) := by cbv
private theorem nm_urlopt_4 : nextInitMember baseTags 32 0 [("use", .ptr (.int .i8))] =
    some (32, .ptr (.int .i8), 40, 0, []) := by cbv

private theorem writeVal_int_some {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {k : IntKind}
    {blk : Block} {v : Val} {vk : IntKind} {vv : Int}
    (hnc : ty.isConst = false) (hu : ty.unqual = .int k)
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hal : Mem.isAligned blk off k.align = true)
    (hin : Mem.inBounds blk off k.bytes = true)
    (hv : valAsInt? v = some (vk, vv)) :
    ∃ m' blk', Sem.writeVal m b off ty v = some m' ∧ m'.blocks b = some blk' ∧
      blk'.perm = .rw ∧ blk'.size = blk.size ∧ blk'.align = blk.align := by
  have hin' : Mem.inBounds blk off (Mem.encodeInt k (BitVec.ofInt k.bits vv)).length = true := by
    rwa [encodeInt_length]
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp hin'
  obtain ⟨blk', hb', _, hp', hsz', hal'⟩ := writeBytes_block_meta' hb hwr
  refine ⟨m', blk', ?_, hb', hp' ▸ hp, hsz', hal'⟩
  unfold Sem.writeVal
  simp only [hnc, Bool.not_false, guard_true, bind, Option.bind, hb, hu, CTy.intKind?, CTy.unqual, hal, hv, hwr]

private theorem writeVal_ptr_some {m : Mem} {b : BlockId} {off : Int64} {el : CTy}
    {blk : Block} {pb : BlockId} {po : Int64}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hal : Mem.isAligned blk off 8 = true)
    (hin : Mem.inBounds blk off 8 = true) :
    ∃ m' blk', Sem.writeVal m b off (.ptr el) (.ptr pb po) = some m' ∧ m'.blocks b = some blk' ∧
      blk'.perm = .rw ∧ blk'.size = blk.size ∧ blk'.align = blk.align := by
  have hin' : Mem.inBounds blk off (Mem.encodePtr pb po).length = true := by
    rwa [encodePtr_length]
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp hin'
  obtain ⟨blk', hb', _, hp', hsz', hal'⟩ := writeBytes_block_meta' hb hwr
  refine ⟨m', blk', ?_, hb', hp' ▸ hp, hsz', hal'⟩
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, hal, pointerValueBytes, hwr]

private theorem writeVal_null_some {m : Mem} {b : BlockId} {off : Int64} {el : CTy}
    {blk : Block}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hal : Mem.isAligned blk off 8 = true)
    (hin : Mem.inBounds blk off 8 = true) :
    ∃ m' blk', Sem.writeVal m b off (.ptr el) .null = some m' ∧ m'.blocks b = some blk' ∧
      blk'.perm = .rw ∧ blk'.size = blk.size ∧ blk'.align = blk.align := by
  have hin' : Mem.inBounds blk off Mem.encodeNull.length = true := by
    rwa [encodeNull_length]
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp hin'
  obtain ⟨blk', hb', _, hp', hsz', hal'⟩ := writeBytes_block_meta' hb hwr
  refine ⟨m', blk', ?_, hb', hp' ▸ hp, hsz', hal'⟩
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, hal, pointerValueBytes, hwr]

private theorem writeVal_ptr_zero_some {m : Mem} {b : BlockId} {off : Int64} {el : CTy}
    {blk : Block}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hal : Mem.isAligned blk off 8 = true)
    (hin : Mem.inBounds blk off 8 = true) :
    ∃ m' blk', Sem.writeVal m b off (.ptr el) (ofIntCast .i32 0) = some m' ∧ m'.blocks b = some blk' ∧
      blk'.perm = .rw ∧ blk'.size = blk.size ∧ blk'.align = blk.align := by
  have hin' : Mem.inBounds blk off Mem.encodeNull.length = true := by
    rwa [encodeNull_length]
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp hin'
  obtain ⟨blk', hb', _, hp', hsz', hal'⟩ := writeBytes_block_meta' hb hwr
  refine ⟨m', blk', ?_, hb', hp' ▸ hp, hsz', hal'⟩
  unfold Sem.writeVal
  have h0 : ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true := rfl
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, hal, ofIntCast, pointerValueBytes, h0, ↓reduceIte, hwr]

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) := rfl

private theorem flatMap_length_const {α β : Type _} (f : α → List β) (k : Nat) (xs : List α)
    (hf : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x (.head _),
      ih (fun y hy => hf y (.tail _ hy)), Nat.succ_mul]
    omega

/-- Writes `{ s, (sizeof((s))) - 1 }` into an `AVal` (or `const AVal`) at aligned offset `baseOff`. -/
private theorem writeInit_aval_str_some {e : Env} {m : Mem} {b : BlockId} {blk : Block}
    {baseOff ns : Nat} {ty : CTy} {s : String}
    (hty : ty.unqual = .structTy "AVal")
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hal : blk.align = 8)
    (hdvd : baseOff % 8 = 0) (hbound : baseOff + 16 ≤ blk.size)
    (hs : s.utf8ByteSize + 1 < ptrDiffLimit) :
    ∃ m' blk' ns',
      m'.blocks b = some blk' ∧ blk'.perm = .rw ∧ blk'.size = blk.size ∧ blk'.align = 8 ∧
      writeInitVal baseProg e m (fun _ => 0) b (Int64.ofInt baseOff) ty
        (.list [.expr (.strLit s),
          .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit s))))) (.lit 1 .i32 .none .dec none))])
        ns = some (m', ns') := by
  have hboLt : baseOff < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hbo8Lt : baseOff + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hto0 : (Int64.ofInt (baseOff : Int)).toInt = (baseOff : Int) := int64_ofNat_toInt hboLt
  have hto8 : (Int64.ofNat (baseOff + 8)).toInt = ((baseOff + 8 : Nat) : Int) := int64_ofNat_toInt hbo8Lt
  obtain ⟨sb, m1, hsalloc⟩ := allocChecked_zero_some (m := m) (sz := s.utf8ByteSize + 1) (al := 1)
    (perm := .ro) (kind := .global) (init := fun i => .byte ((s.toUTF8[i]?).getD 0)) hs (by decide)
  have hb1 : m1.blocks b = some blk := allocChecked_preserves_block hb hsalloc
  have hal0 : Mem.isAligned blk (Int64.ofNat (baseOff + 0)) 8 = true := by
    rw [Nat.add_zero, int64_ofNat_eq_ofInt]; exact isAligned_of_dvd hal (by decide) ⟨1, rfl⟩ hboLt hdvd
  have hin0 : Mem.inBounds blk (Int64.ofNat (baseOff + 0)) 8 = true := by
    rw [Nat.add_zero, int64_ofNat_eq_ofInt, inBounds_iff, hto0]; omega
  obtain ⟨m2, blk2, hwr1, hb2, hp2, hsz2, hal2⟩ := writeVal_ptr_some (el := .int .i8) (pb := sb) (po := 0) hb1 hp hal0 hin0
  have hal8 : Mem.isAligned blk2 (Int64.ofNat (baseOff + 8)) IntKind.i32.align = true := by
    have ha4 : IntKind.i32.align = 4 := rfl
    rw [int64_ofNat_eq_ofInt, ha4]; exact isAligned_of_dvd (hal2.trans hal) (by decide) ⟨2, rfl⟩ hbo8Lt (by omega)
  have hin8 : Mem.inBounds blk2 (Int64.ofNat (baseOff + 8)) IntKind.i32.bytes = true := by
    rw [inBounds_iff, hto8, hsz2]; have : IntKind.i32.bytes = 4 := rfl; omega
  have hszStr : sizeofTy baseTags (.array (.const_ (.int .i8)) (some (s.utf8ByteSize + 1))) = s.utf8ByteSize + 1 := by
    unfold sizeofTy sizeofAux
    have h1 : IntKind.i8.bytes = 1 := rfl
    cases baseTags.length <;> simp [sizeofAux, h1]
  let nVal : BitVec 64 := BitVec.ofNat 64 (s.utf8ByteSize + 1) - BitVec.ofInt 64 1
  obtain ⟨m3, blk3, hwr2, hb3, hp3, hsz3, hal3⟩ := writeVal_int_some (k := .i32) (ty := .int .i32)
    (v := .int .u64 nVal) (vk := .u64) (vv := (nVal.toNat : Int)) rfl rfl hb2 hp2 hal8 hin8 (by rfl)
  refine ⟨m3, blk3, ns + 1, hb3, hp3, hsz3.trans hsz2, hal3.trans (hal2.trans hal), ?_⟩
  unfold writeInitVal
  simp only [hty, baseProg_tags_eq, tag_AVal', hto0, Int.toNat_natCast]
  unfold writeInitFields
  rw [baseProg_tags_eq, nm_AVal_0]; simp only [bind, Option.bind]
  have hstep1 : writeInitVal baseProg e m (fun _ => 0) b (Int64.ofNat (baseOff + 0)) (.ptr (.int .i8))
      (.expr (.strLit s)) ns = some (m2, ns + 1) := by
    unfold writeInitVal evalConstExpr
    simp only [CTy.unqual, CTy.stripConst, bind, Option.bind, hsalloc, hwr1, pure, Pure.pure, Option.map_some]
  rw [hstep1]; dsimp only
  unfold writeInitFields
  rw [baseProg_tags_eq, nm_AVal_1]; simp only [bind, Option.bind]
  have heval2 : evalConstExpr baseProg e m2 (fun _ => 0) (ns + 1)
      (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit s))))) (.lit 1 .i32 .none .dec none)) =
      some (.int .u64 nVal, .int .u64, m2, ns + 1) := by
    simp only [evalConstExpr, exprType?, baseProg_tags_eq, Option.map_some, hszStr, bind, Option.bind, pure, Pure.pure]
    have hbin : applyBinary {} baseTags m2 .sub (.int .u64 (BitVec.ofNat 64 (s.utf8ByteSize + 1))) (.int .u64)
        (ofIntCast .i32 1) (.int .i32) = some (.int .u64 nVal, .int .u64) := by
      have hua : IntKind.usualArith .u64 .i32 = .u64 := by decide
      have hof : ∀ x : Int, ofIntExact .u64 x = some (.int .u64 (BitVec.ofInt 64 x)) := fun x => by
        unfold ofIntExact; rfl
      unfold applyBinary evalIntBinary ofIntCast
      simp only [CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed, Bool.false_eq_true, Bool.or_false,
        ↓reduceIte, bind, Option.bind, pure, Pure.pure, hua, hof]
      apply congrArg (fun x => some (Val.int .u64 x, CTy.int .u64))
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
      have h2 : (BitVec.ofInt 64 (BitVec.ofNat 64 (s.utf8ByteSize + 1)).toNat).toNat =
          (BitVec.ofNat 64 (s.utf8ByteSize + 1)).toNat := by
        rw [BitVec.toNat_ofInt]
        have hlt := (BitVec.ofNat 64 (s.utf8ByteSize + 1)).isLt
        change (((BitVec.ofNat 64 (s.utf8ByteSize + 1)).toNat : Int) % (2 ^ 64 : Int)).toNat = _
        omega
      change (BitVec.ofInt 64 ((BitVec.ofInt 64 (BitVec.ofNat 64 (s.utf8ByteSize + 1)).toNat).toNat -
        (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat)).toNat = nVal.toNat
      rw [h1, h2, BitVec.toNat_ofInt]
      have hlt := (BitVec.ofNat 64 (s.utf8ByteSize + 1)).isLt
      have hn : nVal.toNat = (2 ^ 64 - 1 + (BitVec.ofNat 64 (s.utf8ByteSize + 1)).toNat) % 2 ^ 64 := by
        change (BitVec.ofNat 64 (s.utf8ByteSize + 1) - 1#64).toNat = _
        rw [BitVec.toNat_sub]; rfl
      rw [hn]
      change ((((BitVec.ofNat 64 (s.utf8ByteSize + 1)).toNat : Int) - 1) % (2 ^ 64 : Int)).toNat = _
      omega
    rw [hbin]
  have hstep2 : writeInitVal baseProg e m2 (fun _ => 0) b (Int64.ofNat (baseOff + 8)) (.int .i32)
      (.expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit s))))) (.lit 1 .i32 .none .dec none)))
      (ns + 1) = some (m3, ns + 1) := by
    unfold writeInitVal
    simp only [CTy.stripConst, bind, Option.bind, heval2, hwr2, Option.map_some]
  rw [hstep2]; rfl

/-- Writes `{ 0, 0 }` into an `AVal` (or `const AVal`) at aligned offset `baseOff`. -/
private theorem writeInit_aval_zero_at_some {e : Env} {m : Mem} {b : BlockId} {blk : Block}
    {baseOff ns : Nat} {ty : CTy}
    (hty : ty.unqual = .structTy "AVal")
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hal : blk.align = 8)
    (hdvd : baseOff % 8 = 0) (hbound : baseOff + 16 ≤ blk.size) :
    ∃ m' blk',
      m'.blocks b = some blk' ∧ blk'.perm = .rw ∧ blk'.size = blk.size ∧ blk'.align = 8 ∧
      writeInitVal baseProg e m (fun _ => 0) b (Int64.ofInt baseOff) ty
        (.list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)]) ns = some (m', ns) := by
  have hboLt : baseOff < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hbo8Lt : baseOff + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hto0 : (Int64.ofInt (baseOff : Int)).toInt = (baseOff : Int) := int64_ofNat_toInt hboLt
  have hto8 : (Int64.ofNat (baseOff + 8)).toInt = ((baseOff + 8 : Nat) : Int) := int64_ofNat_toInt hbo8Lt
  have hal0 : Mem.isAligned blk (Int64.ofNat (baseOff + 0)) 8 = true := by
    rw [Nat.add_zero, int64_ofNat_eq_ofInt]; exact isAligned_of_dvd hal (by decide) ⟨1, rfl⟩ hboLt hdvd
  have hin0 : Mem.inBounds blk (Int64.ofNat (baseOff + 0)) 8 = true := by
    rw [Nat.add_zero, int64_ofNat_eq_ofInt, inBounds_iff, hto0]; omega
  obtain ⟨m1, blk1, hwr1, hb1, hp1, hsz1, hal1⟩ := writeVal_ptr_zero_some (el := .int .i8) hb hp hal0 hin0
  have hal8 : Mem.isAligned blk1 (Int64.ofNat (baseOff + 8)) IntKind.i32.align = true := by
    have ha4 : IntKind.i32.align = 4 := rfl
    rw [int64_ofNat_eq_ofInt, ha4]; exact isAligned_of_dvd (hal1.trans hal) (by decide) ⟨2, rfl⟩ hbo8Lt (by omega)
  have hin8 : Mem.inBounds blk1 (Int64.ofNat (baseOff + 8)) IntKind.i32.bytes = true := by
    rw [inBounds_iff, hto8, hsz1]; have : IntKind.i32.bytes = 4 := rfl; omega
  obtain ⟨m2, blk2, hwr2, hb2, hp2, hsz2, hal2⟩ := writeVal_int_some (k := .i32) (ty := .int .i32)
    (v := ofIntCast .i32 0) (vk := .i32) (vv := 0) rfl rfl hb1 hp1 hal8 hin8 (by decide)
  refine ⟨m2, blk2, hb2, hp2, hsz2.trans hsz1, hal2.trans (hal1.trans hal), ?_⟩
  unfold writeInitVal
  simp only [hty, baseProg_tags_eq, tag_AVal', hto0, Int.toNat_natCast]
  unfold writeInitFields
  rw [baseProg_tags_eq, nm_AVal_0]; simp only [bind, Option.bind]
  have hstep1 : writeInitVal baseProg e m (fun _ => 0) b (Int64.ofNat (baseOff + 0)) (.ptr (.int .i8))
      (.expr (.lit 0 .i32 .none .dec none)) ns = some (m1, ns) := by
    unfold writeInitVal evalConstExpr; simp only [CTy.stripConst, bind, Option.bind, hwr1, Option.map_some]
  rw [hstep1]; dsimp only
  unfold writeInitFields
  rw [baseProg_tags_eq, nm_AVal_1]; simp only [bind, Option.bind]
  have hstep2 : writeInitVal baseProg e m1 (fun _ => 0) b (Int64.ofNat (baseOff + 8)) (.int .i32)
      (.expr (.lit 0 .i32 .none .dec none)) ns = some (m2, ns) := by
    unfold writeInitVal evalConstExpr; simp only [CTy.stripConst, bind, Option.bind, hwr2, Option.map_some]
  rw [hstep2]; rfl

/-- Generic `allocVarInit` for any `static const AVal x = { s, (sizeof((s))) - 1 }`. -/
private theorem allocVarInit_strAVal_some {e : Env} {mem : Mem} {i n : Nat} {name s : String} {isS : Bool}
    (hs : s.utf8ByteSize + 1 < ptrDiffLimit) :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n
      { name := name, ty := .const_ avalTy, isStatic := isS,
        init? := some (.list [.expr (.strLit s),
          .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit s))))) (.lit 1 .i32 .none .dec none))]) } =
      some r := by
  rw [allocVarInit.eq_1]
  simp only [resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.const_ avalTy)) = 16 := by cbv
  have hal : max 1 (alignofTy baseTags (.const_ avalTy)) = 8 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 16) (al := 8)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1, _⟩ := allocChecked_block_prop hc
  obtain ⟨m2, _, ns2, _, _, _, _, hwr⟩ := writeInit_aval_str_some (e := e) (baseOff := 0) (ns := n)
    (ty := .const_ avalTy) rfl hb1 hp1 hal1 (by decide) (by omega) hs
  have h0 : (Int64.ofInt (0 : Nat)) = (0 : Int64) := rfl
  rw [h0] at hwr
  dsimp only; rw [hwr]; exact ⟨_, rfl⟩

/-- Boolean recognizer for `{ s, (sizeof((s))) - 1 }` `const AVal` global declarations. -/
private def isStrAValDecl (d : VarDecl) : Bool :=
  match d.ty, d.init? with
  | .const_ (.typedef "AVal" (.structTy "AVal")),
    some (.list [.expr (.strLit s),
      .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit s'))))) (.lit 1 .i32 .none .dec none))]) =>
    s == s' && decide (s.utf8ByteSize + 1 < ptrDiffLimit)
  | _, _ => false

private theorem allocVarInit_of_isStrAValDecl {e : Env} {mem : Mem} {i n : Nat} {d : VarDecl}
    (hd : isStrAValDecl d = true) :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n d = some r := by
  rcases d with ⟨name, ty, isS, init?⟩
  unfold isStrAValDecl at hd
  dsimp only at hd
  split at hd
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    obtain ⟨rfl, hlt⟩ := hd
    exact allocVarInit_strAVal_some hlt
  · cases hd

private theorem initGlobs_strAVal_list_some {gs : List (Linkage × VarDecl)}
    (hall : gs.all (fun g => isStrAValDecl g.2) = true) :
    ∀ idx ns env m, ∃ res, initProg.initGlobs (fun _ => 0) (fun _ => 0) baseProg idx ns env m gs = some res := by
  induction gs with
  | nil => intro idx ns env m; exact ⟨_, rfl⟩
  | cons g rest ih =>
    intro idx ns env m
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold initProg.initGlobs
    split
    · exact ih hall.2 idx ns env m
    · obtain ⟨⟨bid, ty, m', ns'⟩, ha⟩ := allocVarInit_of_isStrAValDecl (e := env) (mem := m) (i := idx) (n := ns) hall.1
      rw [ha]; dsimp only
      exact ih hall.2 (idx + 1) ns' ((g.2.name, bid, ty) :: env) m'

/-- Helper: step one global inside `initGlobs` given existence of `allocVarInit`. -/
private theorem initGlobs_step_some {idx ns : Nat} {env : Env} {m : Mem} {l : Linkage} {d : VarDecl}
    {rest : List (Linkage × VarDecl)}
    (ha : (env.lookup d.name).isSome = false →
      ∃ r, allocVarInit baseProg env m (fun _ => 0) (fun _ => 0) idx ns d = some r)
    (hrest : ∀ i' ns' env' m',
      (∀ k, k ≠ d.name → env.lookup k = none → env'.lookup k = none) →
      ∃ res, initProg.initGlobs (fun _ => 0) (fun _ => 0) baseProg i' ns' env' m' rest = some res) :
    ∃ res, initProg.initGlobs (fun _ => 0) (fun _ => 0) baseProg idx ns env m ((l, d) :: rest) = some res := by
  unfold initProg.initGlobs
  split
  · exact hrest idx ns env m (fun _ _ h => h)
  · next hnot =>
    have hfalse : (env.lookup d.name).isSome = false := Bool.eq_false_iff.mpr hnot
    obtain ⟨⟨bid, ty, m', ns'⟩, halloc⟩ := ha hfalse
    rw [halloc]; dsimp only
    exact hrest (idx + 1) ns' ((d.name, bid, ty) :: env) m' (fun k hne hlu => by
      simp only [List.lookup, beq_eq_false_iff_ne.mpr hne]; exact hlu)

private theorem allocVarInit_intSeq_some {e : Env} {mem : Mem} {i n : Nat}
    {name : String} {k : IntKind} {len : Nat} {rad : LitRadix} {vals : Array Int} {isS : Bool}
    (hsz : max 1 (sizeofTy baseTags (.array (.const_ (.int k)) (some len))) = len * k.bytes)
    (hal : max 1 (alignofTy baseTags (.array (.const_ (.int k)) (some len))) = k.align)
    (hlim : len * k.bytes < ptrDiffLimit) (halPos : 0 < k.align)
    (hvals : vals.size ≤ len) :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n
      { name := name, ty := .array (.const_ (.int k)) (some len), isStatic := isS,
        init? := some (.intSeq rad vals) } = some r := by
  rw [allocVarInit.eq_1]
  simp only [resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := len * k.bytes) (al := k.align)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) hlim halPos
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, _, _⟩ := allocChecked_block_prop hc
  let bs := vals.toList.flatMap fun v => Mem.encodeInt k (BitVec.ofInt k.bits v)
  have hbsLen : bs.length = vals.size * k.bytes := by
    have h1 := flatMap_length_const (fun v => Mem.encodeInt k (BitVec.ofInt k.bits v)) k.bytes vals.toList
      (fun v _ => encodeInt_length k _)
    simpa [bs, Array.length_toList] using h1
  have hin : Mem.inBounds blk1 0 bs.length = true := by
    rw [inBounds_iff, hsz1, hbsLen]; simp; exact Nat.mul_le_mul_right k.bytes hvals
  obtain ⟨m2, hwr⟩ := writeBytes_eq_some hb1 hp1 hin
  have hleaf : (CTy.array (.const_ (.int k)) (some len)).arrayLeafIntKind? = some k := rfl
  have hstep : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0
      (.array (.const_ (.int k)) (some len)) (.intSeq rad vals) n = some (m2, n) := by
    unfold writeInitVal
    simp only [CTy.unqual, hleaf]
    change (m1.writeBytes mem.nextBlock 0 bs).map (·, n) = some (m2, n)
    rw [hwr]; rfl
  dsimp only; rw [hstep]; exact ⟨_, rfl⟩

private theorem allocVarInit_noInit_i32_some {e : Env} {mem : Mem} {i n : Nat} {name : String} {isS : Bool} :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n
      { name := name, ty := .int .i32, isStatic := isS, init? := none } = some r := by
  rw [allocVarInit.eq_1]
  simp only [resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.int .i32)) = 4 := by cbv
  have hal : max 1 (alignofTy baseTags (.int .i32)) = 4 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 4) (al := 4)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]; exact ⟨_, rfl⟩

private theorem writeInitList_char7_some {e : Env} {m : Mem} {b : BlockId} {blk : Block}
    {idx ns : Nat} {strs : List String}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 63)
    (hbound : idx + strs.length ≤ 9)
    (hstrs : ∀ s ∈ strs, s.utf8ByteSize + 1 ≤ 7) :
    ∃ m' ns', writeInitList baseProg e m (fun _ => 0) b 0
      (.array (.const_ (.int .i8)) (some 7)) idx (strs.map fun s => .expr (.strLit s)) ns = some (m', ns') := by
  induction strs generalizing m blk idx ns with
  | nil => exact ⟨m, ns, rfl⟩
  | cons s rest ih =>
    unfold writeInitList
    have hesz : sizeofTy baseTags (.array (.const_ (.int .i8)) (some 7)) = 7 := by cbv
    simp only [List.map, bind, Option.bind, baseProg_tags_eq, hesz]
    have hlt : idx < 9 := by simp at hbound; omega
    have hslen : s.utf8ByteSize + 1 ≤ 7 := hstrs s (.head _)
    have hlim : ptrDiffLimit = 2 ^ 63 := rfl
    let off : Int64 := Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (7 : Nat))
    have hoff_toInt : off.toInt = (idx * 7 : Int) := by
      have h0 : (0 : Int64).toInt = 0 := rfl
      have h7 : ((idx : Int) * (7 : Nat)) = ((idx * 7 : Nat) : Int) := by omega
      change (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (7 : Nat))).toInt = _
      rw [h0, Int.zero_add, h7]; exact int64_ofNat_toInt (by omega)
    let bs := (List.range s.utf8ByteSize).map (fun i => MemByte.byte ((s.toUTF8[i]?).getD 0)) ++ [.byte 0]
    have hbsLen : bs.length = s.utf8ByteSize + 1 := by simp [bs]
    have hin : Mem.inBounds blk off bs.length = true := by
      rw [inBounds_iff, hoff_toInt, hsz, hbsLen]; omega
    obtain ⟨m1, hwr⟩ := writeBytes_eq_some hb hp hin
    obtain ⟨blk1, hb1, _, hp1, hsz1, _⟩ := writeBytes_block_meta' hb hwr
    have hstep : writeInitVal baseProg e m (fun _ => 0) b off (.array (.const_ (.int .i8)) (some 7))
        (.expr (.strLit s)) ns = some (m1, ns) := by
      unfold writeInitVal
      simp only [CTy.unqual]
      change (m.writeBytes b off bs).map (·, ns) = some (m1, ns)
      rw [hwr]; rfl
    rw [hstep]; dsimp only
    exact ih hb1 (hp1 ▸ hp) (hsz1.trans hsz) (by simp at hbound; omega) (fun t ht => hstrs t (.tail _ ht))

private theorem allocVarInit_protoStrs_some {e : Env} {mem : Mem} {i n : Nat}
    {name : String} {strs : List String} {isS : Bool}
    (hlen : strs.length = 9) (hstrs : ∀ s ∈ strs, s.utf8ByteSize + 1 ≤ 7) :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n
      { name := name, ty := .array (.array (.const_ (.int .i8)) (some 7)) (some 9), isStatic := isS,
        init? := some (.list (strs.map fun s => .expr (.strLit s))) } = some r := by
  rw [allocVarInit.eq_1]
  simp only [resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.array (.array (.const_ (.int .i8)) (some 7)) (some 9))) = 63 := by cbv
  have hal : max 1 (alignofTy baseTags (.array (.array (.const_ (.int .i8)) (some 7)) (some 9))) = 1 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 63) (al := 1)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, _, _⟩ := allocChecked_block_prop hc
  obtain ⟨m2, ns2, hwr⟩ := writeInitList_char7_some (e := e) (idx := 0) (ns := n)
    hb1 hp1 hsz1 (by omega) hstrs
  have hstep : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0
      (.array (.array (.const_ (.int .i8)) (some 7)) (some 9))
      (.list (strs.map fun s => .expr (.strLit s))) n = some (m2, ns2) := by
    unfold writeInitVal; simp only [CTy.unqual]; exact hwr
  dsimp only; rw [hstep]; exact ⟨_, rfl⟩

private theorem writeInitList_strPtrs4_some {e : Env} {m : Mem} {b : BlockId} {blk : Block}
    {idx ns : Nat} {strs : List String}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 32) (hal : blk.align = 8)
    (hbound : idx + strs.length ≤ 4)
    (hstrs : ∀ s ∈ strs, s.utf8ByteSize + 1 < ptrDiffLimit) :
    ∃ m' ns', writeInitList baseProg e m (fun _ => 0) b 0 (.ptr (.const_ (.int .i8))) idx
      (strs.map fun s => .expr (.strLit s)) ns = some (m', ns') := by
  induction strs generalizing m blk idx ns with
  | nil => exact ⟨m, ns, rfl⟩
  | cons s rest ih =>
    unfold writeInitList
    have hesz : sizeofTy baseTags (.ptr (.const_ (.int .i8))) = 8 := by cbv
    simp only [List.map, bind, Option.bind, baseProg_tags_eq, hesz]
    have hslen := hstrs s (.head _)
    obtain ⟨sb, m1, hsalloc⟩ := allocChecked_zero_some (m := m) (sz := s.utf8ByteSize + 1) (al := 1)
      (perm := .ro) (kind := .global) (init := fun i => .byte ((s.toUTF8[i]?).getD 0)) hslen (by decide)
    have hb1 : m1.blocks b = some blk := allocChecked_preserves_block hb hsalloc
    have hlt : idx < 4 := by simp at hbound; omega
    have hlim : ptrDiffLimit = 2 ^ 63 := rfl
    let off : Int64 := Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (8 : Nat))
    have hoff_eq : off = Int64.ofInt ((idx * 8 : Nat) : Int) := by
      have h0 : (0 : Int64).toInt = 0 := rfl
      have h8 : (idx : Int) * (8 : Nat) = ((idx * 8 : Nat) : Int) := by omega
      change Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (8 : Nat)) = _
      rw [h0, Int.zero_add, h8]
    have hal8 : Mem.isAligned blk off 8 = true := by
      rw [hoff_eq]; exact isAligned_of_dvd hal (by decide) ⟨1, rfl⟩ (by omega) (by omega)
    have hin8 : Mem.inBounds blk off 8 = true := by
      rw [hoff_eq, inBounds_iff, int64_ofNat_toInt (by omega), hsz]; omega
    obtain ⟨m2, blk2, hwr, hb2, hp2, hsz2, hal2⟩ := writeVal_ptr_some (el := .const_ (.int .i8)) (pb := sb) (po := 0) hb1 hp hal8 hin8
    have hstep : writeInitVal baseProg e m (fun _ => 0) b off (.ptr (.const_ (.int .i8)))
        (.expr (.strLit s)) ns = some (m2, ns + 1) := by
      unfold writeInitVal evalConstExpr
      simp only [CTy.unqual, CTy.stripConst, bind, Option.bind, hsalloc, hwr, pure, Pure.pure, Option.map_some]
    rw [hstep]; dsimp only
    exact ih hb2 hp2 (hsz2.trans hsz) (hal2.trans hal) (by simp at hbound; omega) (fun t ht => hstrs t (.tail _ ht))

private theorem allocVarInit_strPtrs4_some {e : Env} {mem : Mem} {i n : Nat}
    {name : String} {strs : List String} {isS : Bool}
    (hlen : strs.length = 4) (hstrs : ∀ s ∈ strs, s.utf8ByteSize + 1 < ptrDiffLimit) :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n
      { name := name, ty := .array (.ptr (.const_ (.int .i8))) (some 4), isStatic := isS,
        init? := some (.list (strs.map fun s => .expr (.strLit s))) } = some r := by
  rw [allocVarInit.eq_1]
  simp only [resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.array (.ptr (.const_ (.int .i8))) (some 4))) = 32 := by cbv
  have hal : max 1 (alignofTy baseTags (.array (.ptr (.const_ (.int .i8))) (some 4))) = 8 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 32) (al := 8)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1, _⟩ := allocChecked_block_prop hc
  obtain ⟨m2, ns2, hwr⟩ := writeInitList_strPtrs4_some (e := e) (idx := 0) (ns := n)
    hb1 hp1 hsz1 hal1 (by omega) hstrs
  have hstep : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0
      (.array (.ptr (.const_ (.int .i8))) (some 4))
      (.list (strs.map fun s => .expr (.strLit s))) n = some (m2, ns2) := by
    unfold writeInitVal; simp only [CTy.unqual]; exact hwr
  dsimp only; rw [hstep]; exact ⟨_, rfl⟩

private theorem allocVarInit_defaultFlashVer_some {e : Env} {mem : Mem} {i n : Nat} :
    ∃ bid m' ns',
      allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n rtmpTU_global_DEFAULT_FLASH_VER =
        some (bid, .array (.const_ (.int .i8)) (some 15), m', ns') := by
  rw [allocVarInit.eq_1]
  simp only [rtmpTU_global_DEFAULT_FLASH_VER, resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.array (.const_ (.int .i8)) (some 15))) = 15 := by cbv
  have hal : max 1 (alignofTy baseTags (.array (.const_ (.int .i8)) (some 15))) = 1 := by cbv
  rw [hsz, hal]
  obtain ⟨bid, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 15) (al := 1)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, _, _⟩ := allocChecked_block_prop hc
  let bs := (List.range "LNX 10,0,32,18".utf8ByteSize).map
    (fun i => MemByte.byte (("LNX 10,0,32,18".toUTF8[i]?).getD 0)) ++ [.byte 0]
  have hbsLen : bs.length = 15 := by decide
  have hin : Mem.inBounds blk1 0 bs.length = true := by
    rw [inBounds_iff, hbsLen, hsz1]; decide
  obtain ⟨m2, hwr⟩ := writeBytes_eq_some hb1 hp1 hin
  have hstep : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0
      (.array (.const_ (.int .i8)) (some 15)) (.expr (.strLit "LNX 10,0,32,18")) n = some (m2, n) := by
    unfold writeInitVal; simp only [CTy.unqual]
    change (m1.writeBytes mem.nextBlock 0 bs).map (·, n) = some (m2, n)
    rw [hwr]; rfl
  dsimp only; rw [hstep]; exact ⟨_, _, _, rfl⟩

private theorem allocVarInit_rtmpDefaultFlashVer_some {e : Env} {mem : Mem} {i n : Nat}
    {bdfv : BlockId} (hdfv : e.lookup "DEFAULT_FLASH_VER" = some (bdfv, .array (.const_ (.int .i8)) (some 15))) :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n rtmpTU_global_RTMP_DefaultFlashVer = some r := by
  rw [allocVarInit.eq_1]
  simp only [rtmpTU_global_RTMP_DefaultFlashVer, resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.const_ avalTy)) = 16 := by cbv
  have hal : max 1 (alignofTy baseTags (.const_ avalTy)) = 8 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 16) (al := 8)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1, _⟩ := allocChecked_block_prop hc
  have hal0 : Mem.isAligned blk1 0 8 = true := hal1 ▸ mem_isAligned_zero blk1
  have hin0 : Mem.inBounds blk1 0 8 = true := by rw [inBounds_iff, hsz1]; decide
  obtain ⟨m2, blk2, hwr1, hb2, hp2, hsz2, hal2⟩ := writeVal_ptr_some (el := .int .i8) (pb := bdfv) (po := 0) hb1 hp1 hal0 hin0
  have hal8 : Mem.isAligned blk2 (Int64.ofNat 8) IntKind.i32.align = true :=
    isAligned_of_dvd (hal2.trans hal1) (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  have hin8 : Mem.inBounds blk2 (Int64.ofNat 8) IntKind.i32.bytes = true := by
    rw [inBounds_iff, hsz2, hsz1]; decide
  obtain ⟨m3, _, hwr2, _, _, _, _⟩ := writeVal_int_some (k := .i32) (ty := .int .i32)
    (v := .int .u64 14#64) (vk := .u64) (vv := 14) rfl rfl hb2 hp2 hal8 hin8 (by decide)
  have hstep : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0 (.const_ avalTy)
      (.list [.expr (.cast (.ptr (.int .i8)) (.var "DEFAULT_FLASH_VER")),
        .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.var "DEFAULT_FLASH_VER"))))) (.lit 1 .i32 .none .dec none))])
      n = some (m3, n) := by
    unfold writeInitVal
    simp only [CTy.unqual, baseProg_tags_eq, tag_AVal', Int64.toInt_zero, Int.toNat_zero]
    unfold writeInitFields
    rw [baseProg_tags_eq, nm_AVal_0]; simp only [bind, Option.bind, Nat.add_zero]
    have h0 : Int64.ofNat 0 = (0 : Int64) := rfl
    have hev1 : evalConstExpr baseProg e m1 (fun _ => 0) n (.cast (.ptr (.int .i8)) (.var "DEFAULT_FLASH_VER")) =
        some (.ptr bdfv 0, .ptr (.int .i8), m1, n) := by
      simp only [evalConstExpr, hdfv, castVal, CTy.isVoid, CTy.intKind?, CTy.unqual,
        Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure, Pure.pure]
    have hs1 : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock (Int64.ofNat 0) (.ptr (.int .i8))
        (.expr (.cast (.ptr (.int .i8)) (.var "DEFAULT_FLASH_VER"))) n = some (m2, n) := by
      unfold writeInitVal
      simp only [CTy.stripConst, h0, hev1, bind, Option.bind, hwr1, Option.map_some]
    rw [hs1]; dsimp only
    unfold writeInitFields
    rw [baseProg_tags_eq, nm_AVal_1]; simp only [bind, Option.bind, Nat.zero_add]
    have hsz15 : sizeofTy baseTags (.array (.const_ (.int .i8)) (some 15)) = 15 := by cbv
    have hev2 : evalConstExpr baseProg e m2 (fun _ => 0) n
        (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.var "DEFAULT_FLASH_VER"))))) (.lit 1 .i32 .none .dec none)) =
        some (.int .u64 14#64, .int .u64, m2, n) := by
      simp only [evalConstExpr, exprType?, baseProg_tags_eq, hdfv, Option.map_some, hsz15, bind, Option.bind, pure, Pure.pure]
      have hbin : applyBinary {} baseTags m2 .sub (.int .u64 (BitVec.ofNat 64 15)) (.int .u64)
          (ofIntCast .i32 1) (.int .i32) = some (.int .u64 14#64, .int .u64) := by cbv
      rw [hbin]
    have hs2 : writeInitVal baseProg e m2 (fun _ => 0) mem.nextBlock (Int64.ofNat 8) (.int .i32)
        (.expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.var "DEFAULT_FLASH_VER"))))) (.lit 1 .i32 .none .dec none)))
        n = some (m3, n) := by
      unfold writeInitVal
      simp only [CTy.stripConst, bind, Option.bind, hev2, hwr2, Option.map_some]
    rw [hs2]; rfl
  dsimp only; rw [hstep]; exact ⟨_, rfl⟩

/-- Recognizes one `struct urlopt` entry (either a normal option entry or the trailing zero sentinel). -/
private def isUrloptEntry (iv : InitVal) : Bool :=
  match iv with
  | .list [
      .list [.expr (.strLit s),
        .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit s'))))) (.lit 1 .i32 .none .dec none))],
      .expr (.offsetOf (.structTy "RTMP") path),
      .expr (.var enumName),
      .expr (.lit _ .i32 .none .dec none),
      .expr (.strLit useStr)] =>
    s == s' && decide (s.utf8ByteSize + 1 < ptrDiffLimit) &&
    decide (useStr.utf8ByteSize + 1 < ptrDiffLimit) &&
    (memberPath? baseTags (.structTy "RTMP") path).isSome &&
    (enumName == "OPT_STR" || enumName == "OPT_INT" || enumName == "OPT_BOOL" || enumName == "OPT_CONN")
  | .list [
      .list [.expr (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))), .expr (.lit 0 .i32 .none .dec none)],
      .expr (.lit 0 .i32 .none .dec none),
      .expr (.lit 0 .i32 .none .dec none),
      .expr (.lit 0 .i32 .none .dec none),
      .expr (.lit 0 .i32 .none .dec none)] => true
  | _ => false

private theorem enum_OPT_STR : enumConst? baseTags "OPT_STR" = some 0 := by cbv
private theorem enum_OPT_INT : enumConst? baseTags "OPT_INT" = some 1 := by cbv
private theorem enum_OPT_BOOL : enumConst? baseTags "OPT_BOOL" = some 2 := by cbv
private theorem enum_OPT_CONN : enumConst? baseTags "OPT_CONN" = some 3 := by cbv

private theorem writeInit_urlopt_entry_some {e : Env} {m : Mem} {b : BlockId} {blk : Block}
    {baseOff ns : Nat} {iv : InitVal}
    (hopt : ∀ k ∈ ["OPT_STR", "OPT_INT", "OPT_BOOL", "OPT_CONN"], e.lookup k = none)
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hal : blk.align = 8)
    (hdvd : baseOff % 8 = 0) (hbound : baseOff + 40 ≤ blk.size)
    (hiv : isUrloptEntry iv = true) :
    ∃ m' blk' ns',
      m'.blocks b = some blk' ∧ blk'.perm = .rw ∧ blk'.size = blk.size ∧ blk'.align = 8 ∧
      writeInitVal baseProg e m (fun _ => 0) b (Int64.ofInt baseOff) (.structTy "urlopt") iv ns = some (m', ns') := by
  have hboLt : baseOff < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hto0 : (Int64.ofInt (baseOff : Int)).toInt = (baseOff : Int) := int64_ofNat_toInt hboLt
  have ha4 : IntKind.i32.align = 4 := rfl
  have ha8 : IntKind.i64.align = 8 := rfl
  have hb4 : IntKind.i32.bytes = 4 := rfl
  have hb8 : IntKind.i64.bytes = 8 := rfl
  unfold isUrloptEntry at hiv
  split at hiv
  · -- Normal option entry
    rename_i s s' path ename v3 useStr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hiv
    obtain ⟨⟨⟨⟨rfl, hsLt⟩, huseLt⟩, hpathSome⟩, henum⟩ := hiv
    -- 1. name (AVal) at baseOff + 0
    obtain ⟨m1, blk1, ns1, hb1, hp1, hsz1, hal1, hs1⟩ :=
      writeInit_aval_str_some (e := e) (baseOff := baseOff) (ns := ns) (ty := avalTy)
        rfl hb hp hal hdvd (by omega) hsLt
    -- 2. off (off_t = i64) at baseOff + 16
    cases hmp : memberPath? baseTags (.structTy "RTMP") path with
    | none => rw [hmp] at hpathSome; cases hpathSome
    | some fp =>
      rcases fp with ⟨foff, fty⟩
      have h16Lt : baseOff + 16 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
      have h24Lt : baseOff + 24 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
      have h28Lt : baseOff + 28 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
      have h32Lt : baseOff + 32 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
      have hal16 : Mem.isAligned blk1 (Int64.ofNat (baseOff + 16)) IntKind.i64.align = true := by
        rw [int64_ofNat_eq_ofInt, ha8]; exact isAligned_of_dvd hal1 (by decide) ⟨1, rfl⟩ h16Lt (by omega)
      have hin16 : Mem.inBounds blk1 (Int64.ofNat (baseOff + 16)) IntKind.i64.bytes = true := by
        rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h16Lt, hsz1, hb8]; omega
      obtain ⟨m2, blk2, hwr2, hb2, hp2, hsz2, hal2⟩ := writeVal_int_some (k := .i64)
        (ty := .typedef "off_t" (.typedef "__off_t" (.int .i64)))
        (v := .int .u64 (BitVec.ofNat 64 foff)) (vk := .u64) (vv := ((BitVec.ofNat 64 foff).toNat : Int))
        rfl rfl hb1 hp1 hal16 hin16 (by rfl)
      -- 3. otype (i32) at baseOff + 24
      have ⟨ev, hev, hluE⟩ : ∃ ev, enumConst? baseTags ename = some ev ∧ e.lookup ename = none := by
        rcases henum with ((rfl | rfl) | rfl) | rfl
        · exact ⟨0, enum_OPT_STR, hopt "OPT_STR" (by simp)⟩
        · exact ⟨1, enum_OPT_INT, hopt "OPT_INT" (by simp)⟩
        · exact ⟨2, enum_OPT_BOOL, hopt "OPT_BOOL" (by simp)⟩
        · exact ⟨3, enum_OPT_CONN, hopt "OPT_CONN" (by simp)⟩
      have hal24 : Mem.isAligned blk2 (Int64.ofNat (baseOff + 24)) IntKind.i32.align = true := by
        rw [int64_ofNat_eq_ofInt, ha4]; exact isAligned_of_dvd (hal2.trans hal1) (by decide) ⟨2, rfl⟩ h24Lt (by omega)
      have hin24 : Mem.inBounds blk2 (Int64.ofNat (baseOff + 24)) IntKind.i32.bytes = true := by
        rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h24Lt, hsz2, hsz1, hb4]; omega
      obtain ⟨m3, blk3, hwr3, hb3, hp3, hsz3, hal3⟩ := writeVal_int_some (k := .i32)
        (ty := .int .i32) (v := ofIntCast .i32 ev) (vk := .i32) (vv := (BitVec.ofInt 32 ev).toInt)
        rfl rfl hb2 hp2 hal24 hin24 (by rfl)
      -- 4. omisc (i32) at baseOff + 28
      have hal28 : Mem.isAligned blk3 (Int64.ofNat (baseOff + 28)) IntKind.i32.align = true := by
        rw [int64_ofNat_eq_ofInt, ha4]; exact isAligned_of_dvd (hal3.trans (hal2.trans hal1)) (by decide) ⟨2, rfl⟩ h28Lt (by omega)
      have hin28 : Mem.inBounds blk3 (Int64.ofNat (baseOff + 28)) IntKind.i32.bytes = true := by
        rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h28Lt, hsz3, hsz2, hsz1, hb4]; omega
      obtain ⟨m4, blk4, hwr4, hb4', hp4, hsz4, hal4⟩ := writeVal_int_some (k := .i32)
        (ty := .int .i32) (v := ofIntCast .i32 v3) (vk := .i32) (vv := (BitVec.ofInt 32 v3).toInt)
        rfl rfl hb3 hp3 hal28 hin28 (by rfl)
      -- 5. use (char *) at baseOff + 32
      obtain ⟨sbU, m4a, hualloc⟩ := allocChecked_zero_some (m := m4) (sz := useStr.utf8ByteSize + 1) (al := 1)
        (perm := .ro) (kind := .global) (init := fun i => .byte ((useStr.toUTF8[i]?).getD 0)) huseLt (by decide)
      have hb4a : m4a.blocks b = some blk4 := allocChecked_preserves_block hb4' hualloc
      have hal32 : Mem.isAligned blk4 (Int64.ofNat (baseOff + 32)) 8 = true := by
        rw [int64_ofNat_eq_ofInt]; exact isAligned_of_dvd (hal4.trans (hal3.trans (hal2.trans hal1))) (by decide) ⟨1, rfl⟩ h32Lt (by omega)
      have hin32 : Mem.inBounds blk4 (Int64.ofNat (baseOff + 32)) 8 = true := by
        rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h32Lt, hsz4, hsz3, hsz2, hsz1]; omega
      obtain ⟨m5, blk5, hwr5, hb5, hp5, hsz5, hal5⟩ := writeVal_ptr_some (el := .int .i8) (pb := sbU) (po := 0) hb4a hp4 hal32 hin32
      refine ⟨m5, blk5, ns1 + 1, hb5, hp5,
        hsz5.trans (hsz4.trans (hsz3.trans (hsz2.trans hsz1))),
        hal5.trans (hal4.trans (hal3.trans (hal2.trans hal1))), ?_⟩
      unfold writeInitVal
      simp only [CTy.unqual, baseProg_tags_eq, tag_urlopt, hto0, Int.toNat_natCast]
      unfold writeInitFields
      rw [baseProg_tags_eq, nm_urlopt_0]; simp only [bind, Option.bind, Nat.add_zero]
      change Option.bind (writeInitVal baseProg e m (fun _ => 0) b (Int64.ofInt baseOff) avalTy _ ns) _ = _
      rw [hs1]; simp only [Option.bind_some]
      unfold writeInitFields
      rw [baseProg_tags_eq, nm_urlopt_1]; simp only [bind, Option.bind]
      have hst2 : writeInitVal baseProg e m1 (fun _ => 0) b (Int64.ofNat (baseOff + 16))
          (.typedef "off_t" (.typedef "__off_t" (.int .i64)))
          (.expr (.offsetOf (.structTy "RTMP") path)) ns1 = some (m2, ns1) := by
        unfold writeInitVal evalConstExpr
        simp only [CTy.stripConst, baseProg_tags_eq, hmp, bind, Option.bind, hwr2, Option.map_some]
      rw [hst2]; dsimp only
      unfold writeInitFields
      rw [baseProg_tags_eq, nm_urlopt_2]; simp only [bind, Option.bind]
      have hst3 : writeInitVal baseProg e m2 (fun _ => 0) b (Int64.ofNat (baseOff + 24))
          (.int .i32) (.expr (.var ename)) ns1 = some (m3, ns1) := by
        unfold writeInitVal evalConstExpr
        simp only [CTy.stripConst, hluE, baseProg_tags_eq, hev, bind, Option.bind, hwr3, Option.map_some]
      rw [hst3]; dsimp only
      unfold writeInitFields
      rw [baseProg_tags_eq, nm_urlopt_3]; simp only [bind, Option.bind]
      have hst4 : writeInitVal baseProg e m3 (fun _ => 0) b (Int64.ofNat (baseOff + 28))
          (.int .i32) (.expr (.lit v3 .i32 .none .dec none)) ns1 = some (m4, ns1) := by
        unfold writeInitVal evalConstExpr
        simp only [CTy.stripConst, bind, Option.bind, hwr4, Option.map_some]
      rw [hst4]; dsimp only
      unfold writeInitFields
      rw [baseProg_tags_eq, nm_urlopt_4]; simp only [bind, Option.bind]
      have hst5 : writeInitVal baseProg e m4 (fun _ => 0) b (Int64.ofNat (baseOff + 32))
          (.ptr (.int .i8)) (.expr (.strLit useStr)) ns1 = some (m5, ns1 + 1) := by
        unfold writeInitVal evalConstExpr
        simp only [CTy.unqual, CTy.stripConst, bind, Option.bind, hualloc, hwr5, pure, Pure.pure, Option.map_some]
      rw [hst5]; rfl
  · -- Trailing sentinel entry: { { ((void*)0), 0 }, 0, 0, 0, 0 }
    have h8Lt : baseOff + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
    have h16Lt : baseOff + 16 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
    have h24Lt : baseOff + 24 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
    have h28Lt : baseOff + 28 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
    have h32Lt : baseOff + 32 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
    have hal0 : Mem.isAligned blk (Int64.ofNat (baseOff + 0)) 8 = true := by
      rw [Nat.add_zero, int64_ofNat_eq_ofInt]; exact isAligned_of_dvd hal (by decide) ⟨1, rfl⟩ hboLt hdvd
    have hin0 : Mem.inBounds blk (Int64.ofNat (baseOff + 0)) 8 = true := by
      rw [Nat.add_zero, int64_ofNat_eq_ofInt, inBounds_iff, hto0]; omega
    obtain ⟨m1a, blk1a, hwr1a, hb1a, hp1a, hsz1a, hal1a⟩ := writeVal_null_some (el := .int .i8) hb hp hal0 hin0
    have hal8 : Mem.isAligned blk1a (Int64.ofNat (baseOff + 8)) IntKind.i32.align = true := by
      rw [int64_ofNat_eq_ofInt, ha4]; exact isAligned_of_dvd (hal1a.trans hal) (by decide) ⟨2, rfl⟩ h8Lt (by omega)
    have hin8 : Mem.inBounds blk1a (Int64.ofNat (baseOff + 8)) IntKind.i32.bytes = true := by
      rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h8Lt, hsz1a, hb4]; omega
    obtain ⟨m1, blk1, hwr1b, hb1, hp1, hsz1, hal1⟩ := writeVal_int_some (k := .i32) (ty := .int .i32)
      (v := ofIntCast .i32 0) (vk := .i32) (vv := 0) rfl rfl hb1a hp1a hal8 hin8 (by decide)
    have hal16 : Mem.isAligned blk1 (Int64.ofNat (baseOff + 16)) IntKind.i64.align = true := by
      rw [int64_ofNat_eq_ofInt, ha8]; exact isAligned_of_dvd (hal1.trans (hal1a.trans hal)) (by decide) ⟨1, rfl⟩ h16Lt (by omega)
    have hin16 : Mem.inBounds blk1 (Int64.ofNat (baseOff + 16)) IntKind.i64.bytes = true := by
      rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h16Lt, hsz1, hsz1a, hb8]; omega
    obtain ⟨m2, blk2, hwr2, hb2, hp2, hsz2, hal2⟩ := writeVal_int_some (k := .i64)
      (ty := .typedef "off_t" (.typedef "__off_t" (.int .i64)))
      (v := ofIntCast .i32 0) (vk := .i32) (vv := 0) rfl rfl hb1 hp1 hal16 hin16 (by decide)
    have hal24 : Mem.isAligned blk2 (Int64.ofNat (baseOff + 24)) IntKind.i32.align = true := by
      rw [int64_ofNat_eq_ofInt, ha4]; exact isAligned_of_dvd (hal2.trans (hal1.trans (hal1a.trans hal))) (by decide) ⟨2, rfl⟩ h24Lt (by omega)
    have hin24 : Mem.inBounds blk2 (Int64.ofNat (baseOff + 24)) IntKind.i32.bytes = true := by
      rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h24Lt, hsz2, hsz1, hsz1a, hb4]; omega
    obtain ⟨m3, blk3, hwr3, hb3, hp3, hsz3, hal3⟩ := writeVal_int_some (k := .i32) (ty := .int .i32)
      (v := ofIntCast .i32 0) (vk := .i32) (vv := 0) rfl rfl hb2 hp2 hal24 hin24 (by decide)
    have hal28 : Mem.isAligned blk3 (Int64.ofNat (baseOff + 28)) IntKind.i32.align = true := by
      rw [int64_ofNat_eq_ofInt, ha4]; exact isAligned_of_dvd (hal3.trans (hal2.trans (hal1.trans (hal1a.trans hal)))) (by decide) ⟨2, rfl⟩ h28Lt (by omega)
    have hin28 : Mem.inBounds blk3 (Int64.ofNat (baseOff + 28)) IntKind.i32.bytes = true := by
      rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h28Lt, hsz3, hsz2, hsz1, hsz1a, hb4]; omega
    obtain ⟨m4, blk4, hwr4, hb4', hp4, hsz4, hal4⟩ := writeVal_int_some (k := .i32) (ty := .int .i32)
      (v := ofIntCast .i32 0) (vk := .i32) (vv := 0) rfl rfl hb3 hp3 hal28 hin28 (by decide)
    have hal32 : Mem.isAligned blk4 (Int64.ofNat (baseOff + 32)) 8 = true := by
      rw [int64_ofNat_eq_ofInt]; exact isAligned_of_dvd (hal4.trans (hal3.trans (hal2.trans (hal1.trans (hal1a.trans hal))))) (by decide) ⟨1, rfl⟩ h32Lt (by omega)
    have hin32 : Mem.inBounds blk4 (Int64.ofNat (baseOff + 32)) 8 = true := by
      rw [int64_ofNat_eq_ofInt, inBounds_iff, int64_ofNat_toInt h32Lt, hsz4, hsz3, hsz2, hsz1, hsz1a]; omega
    obtain ⟨m5, blk5, hwr5, hb5, hp5, hsz5, hal5⟩ := writeVal_ptr_zero_some (el := .int .i8) hb4' hp4 hal32 hin32
    refine ⟨m5, blk5, ns, hb5, hp5,
      hsz5.trans (hsz4.trans (hsz3.trans (hsz2.trans (hsz1.trans hsz1a)))),
      hal5.trans (hal4.trans (hal3.trans (hal2.trans (hal1.trans (hal1a.trans hal))))), ?_⟩
    unfold writeInitVal
    simp only [CTy.unqual, baseProg_tags_eq, tag_urlopt, hto0, Int.toNat_natCast]
    unfold writeInitFields
    rw [baseProg_tags_eq, nm_urlopt_0]; simp only [bind, Option.bind, Nat.add_zero]
    have hs1 : writeInitVal baseProg e m (fun _ => 0) b (Int64.ofNat baseOff) avalTy
        (.list [.expr (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))), .expr (.lit 0 .i32 .none .dec none)]) ns =
        some (m1, ns) := by
      unfold writeInitVal
      have hto0' : (Int64.ofNat baseOff).toInt = (baseOff : Int) := int64_ofNat_toInt hboLt
      simp only [CTy.unqual, baseProg_tags_eq, tag_AVal', hto0', Int.toNat_natCast]
      unfold writeInitFields
      rw [baseProg_tags_eq, nm_AVal_0]; simp only [bind, Option.bind]
      have hcast0 : castVal m (.ptr .void) (ofIntCast .i32 0) = some .null := by
        unfold castVal ofIntCast
        simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
      have hev1a : evalConstExpr baseProg e m (fun _ => 0) ns (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))) =
          some (.null, .ptr .void, m, ns) := by
        simp only [evalConstExpr, hcast0, bind, Option.bind, pure, Pure.pure]
      have hs1a : writeInitVal baseProg e m (fun _ => 0) b (Int64.ofNat (baseOff + 0)) (.ptr (.int .i8))
          (.expr (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none)))) ns = some (m1a, ns) := by
        unfold writeInitVal
        simp only [CTy.stripConst, hev1a, bind, Option.bind, hwr1a, Option.map_some]
      rw [hs1a]; dsimp only
      unfold writeInitFields
      rw [baseProg_tags_eq, nm_AVal_1]; simp only [bind, Option.bind]
      have hs1b : writeInitVal baseProg e m1a (fun _ => 0) b (Int64.ofNat (baseOff + 8)) (.int .i32)
          (.expr (.lit 0 .i32 .none .dec none)) ns = some (m1, ns) := by
        unfold writeInitVal evalConstExpr
        simp only [CTy.stripConst, bind, Option.bind, hwr1b, Option.map_some]
      rw [hs1b]; rfl
    rw [hs1]; dsimp only
    unfold writeInitFields
    rw [baseProg_tags_eq, nm_urlopt_1]; simp only [bind, Option.bind]
    have hs2 : writeInitVal baseProg e m1 (fun _ => 0) b (Int64.ofNat (baseOff + 16))
        (.typedef "off_t" (.typedef "__off_t" (.int .i64)))
        (.expr (.lit 0 .i32 .none .dec none)) ns = some (m2, ns) := by
      unfold writeInitVal evalConstExpr
      simp only [CTy.stripConst, bind, Option.bind, hwr2, Option.map_some]
    rw [hs2]; dsimp only
    unfold writeInitFields
    rw [baseProg_tags_eq, nm_urlopt_2]; simp only [bind, Option.bind]
    have hs3 : writeInitVal baseProg e m2 (fun _ => 0) b (Int64.ofNat (baseOff + 24))
        (.int .i32) (.expr (.lit 0 .i32 .none .dec none)) ns = some (m3, ns) := by
      unfold writeInitVal evalConstExpr
      simp only [CTy.stripConst, bind, Option.bind, hwr3, Option.map_some]
    rw [hs3]; dsimp only
    unfold writeInitFields
    rw [baseProg_tags_eq, nm_urlopt_3]; simp only [bind, Option.bind]
    have hs4 : writeInitVal baseProg e m3 (fun _ => 0) b (Int64.ofNat (baseOff + 28))
        (.int .i32) (.expr (.lit 0 .i32 .none .dec none)) ns = some (m4, ns) := by
      unfold writeInitVal evalConstExpr
      simp only [CTy.stripConst, bind, Option.bind, hwr4, Option.map_some]
    rw [hs4]; dsimp only
    unfold writeInitFields
    rw [baseProg_tags_eq, nm_urlopt_4]; simp only [bind, Option.bind]
    have hs5 : writeInitVal baseProg e m4 (fun _ => 0) b (Int64.ofNat (baseOff + 32))
        (.ptr (.int .i8)) (.expr (.lit 0 .i32 .none .dec none)) ns = some (m5, ns) := by
      unfold writeInitVal evalConstExpr
      simp only [CTy.stripConst, bind, Option.bind, hwr5, Option.map_some]
    rw [hs5]; rfl
  · cases hiv

private theorem writeInitList_urlopt_some {e : Env} {m : Mem} {b : BlockId} {blk : Block}
    {idx ns : Nat} {xs : List InitVal}
    (hopt : ∀ k ∈ ["OPT_STR", "OPT_INT", "OPT_BOOL", "OPT_CONN"], e.lookup k = none)
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 880) (hal : blk.align = 8)
    (hbound : idx + xs.length ≤ 22)
    (hall : xs.all isUrloptEntry = true) :
    ∃ m' ns', writeInitList baseProg e m (fun _ => 0) b 0 (.structTy "urlopt") idx xs ns = some (m', ns') := by
  induction xs generalizing m blk idx ns with
  | nil => exact ⟨m, ns, rfl⟩
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold writeInitList
    simp only [bind, Option.bind, baseProg_tags_eq, sizeof_urlopt]
    have hlt : idx < 22 := by simp at hbound; omega
    have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (40 : Nat)) = Int64.ofInt ((idx * 40 : Nat) : Int) := by
      have h0 : (0 : Int64).toInt = 0 := rfl
      have h40 : (idx : Int) * (40 : Nat) = ((idx * 40 : Nat) : Int) := by omega
      rw [h0, Int.zero_add, h40]
    rw [hoff_eq]
    obtain ⟨m1, blk1, ns1, hb1, hp1, hsz1, hal1, hst⟩ :=
      writeInit_urlopt_entry_some (e := e) (baseOff := idx * 40) (ns := ns)
        hopt hb hp hal (by omega) (by omega) hall.1
    rw [hst]; dsimp only
    exact ih hb1 hp1 (hsz1.trans hsz) hal1 (by simp at hbound; omega) hall.2

private def optionsInitList : List InitVal :=
  match rtmpTU_global_options.init? with | some (.list xs) => xs | _ => []

private theorem optionsInit_eq : rtmpTU_global_options.init? = some (.list optionsInitList) := rfl
private theorem optionsInit_len : optionsInitList.length = 22 := by cbv
private theorem optionsInit_all : optionsInitList.all isUrloptEntry = true := by cbv

private theorem allocVarInit_options_some {e : Env} {mem : Mem} {i n : Nat}
    (hopt : ∀ k ∈ ["OPT_STR", "OPT_INT", "OPT_BOOL", "OPT_CONN"], e.lookup k = none) :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n rtmpTU_global_options = some r := by
  rw [allocVarInit.eq_1]
  have hty : resolveDeclTy rtmpTU_global_options.ty rtmpTU_global_options.init? =
      .array (.structTy "urlopt") (some 22) := rfl
  rw [hty, optionsInit_eq]
  simp only [baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.array (.structTy "urlopt") (some 22))) = 880 := by cbv
  have hal : max 1 (alignofTy baseTags (.array (.structTy "urlopt") (some 22))) = 8 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 880) (al := 8)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1, _⟩ := allocChecked_block_prop hc
  obtain ⟨m2, ns2, hwr⟩ := writeInitList_urlopt_some (e := e) (idx := 0) (ns := n) hopt hb1 hp1 hsz1 hal1
    (by rw [optionsInit_len]; decide) optionsInit_all
  have hstep : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0
      (.array (.structTy "urlopt") (some 22)) (.list optionsInitList) n = some (m2, ns2) := by
    unfold writeInitVal; simp only [CTy.unqual]; exact hwr
  dsimp only; rw [hstep]; exact ⟨_, rfl⟩

private theorem allocVarInit_truth_some {e : Env} {mem : Mem} {i n : Nat} :
    ∃ r, allocVarInit baseProg e mem (fun _ => 0) (fun _ => 0) i n rtmpTU_global_truth = some r := by
  rw [allocVarInit.eq_1]
  simp only [rtmpTU_global_truth, resolveDeclTy, baseProg_tags_eq, bind, Option.bind]
  have hsz : max 1 (sizeofTy baseTags (.array (.const_ avalTy) (some 5))) = 80 := by cbv
  have hal : max 1 (alignofTy baseTags (.array (.const_ avalTy) (some 5))) = 8 := by cbv
  rw [hsz, hal]
  obtain ⟨_, m1, hc⟩ := allocChecked_zero_some (m := mem) (sz := 80) (al := 8)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  rw [hc]
  obtain ⟨rfl, blk1, hb1, _, hp1, hsz1, hal1, _⟩ := allocChecked_block_prop hc
  have hesz : sizeofTy baseTags (.const_ avalTy) = 16 := by cbv
  obtain ⟨m2, blk2, ns2, hb2, hp2, hsz2, hal2, hw1⟩ := writeInit_aval_str_some (e := e) (baseOff := 0) (ns := n)
    (ty := .const_ avalTy) rfl hb1 hp1 hal1 (by decide) (by omega) (by decide : "1".utf8ByteSize + 1 < ptrDiffLimit)
  obtain ⟨m3, blk3, ns3, hb3, hp3, hsz3, hal3, hw2⟩ := writeInit_aval_str_some (e := e) (baseOff := 16) (ns := ns2)
    (ty := .const_ avalTy) rfl hb2 hp2 hal2 (by decide) (by omega) (by decide : "on".utf8ByteSize + 1 < ptrDiffLimit)
  obtain ⟨m4, blk4, ns4, hb4, hp4, hsz4, hal4, hw3⟩ := writeInit_aval_str_some (e := e) (baseOff := 32) (ns := ns3)
    (ty := .const_ avalTy) rfl hb3 hp3 hal3 (by decide) (by omega) (by decide : "yes".utf8ByteSize + 1 < ptrDiffLimit)
  obtain ⟨m5, blk5, ns5, hb5, hp5, hsz5, hal5, hw4⟩ := writeInit_aval_str_some (e := e) (baseOff := 48) (ns := ns4)
    (ty := .const_ avalTy) rfl hb4 hp4 hal4 (by decide) (by omega) (by decide : "true".utf8ByteSize + 1 < ptrDiffLimit)
  obtain ⟨m6, _, _, _, _, _, hw5⟩ := writeInit_aval_zero_at_some (e := e) (baseOff := 64) (ns := ns5)
    (ty := .const_ avalTy) rfl hb5 hp5 hal5 (by decide) (by omega)
  have hstep : writeInitVal baseProg e m1 (fun _ => 0) mem.nextBlock 0 (.array (.const_ avalTy) (some 5))
      (.list [
        .list [.expr (.strLit "1"), .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit "1"))))) (.lit 1 .i32 .none .dec none))],
        .list [.expr (.strLit "on"), .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit "on"))))) (.lit 1 .i32 .none .dec none))],
        .list [.expr (.strLit "yes"), .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit "yes"))))) (.lit 1 .i32 .none .dec none))],
        .list [.expr (.strLit "true"), .expr (.binary .sub (.paren (.sizeOfExpr (.paren (.paren (.strLit "true"))))) (.lit 1 .i32 .none .dec none))],
        .list [.expr (.lit 0 .i32 .none .dec none), .expr (.lit 0 .i32 .none .dec none)]]) n = some (m6, ns5) := by
    unfold writeInitVal; simp only [CTy.unqual]
    unfold writeInitList; simp only [baseProg_tags_eq, hesz, bind, Option.bind]
    have h0 : Int64.ofInt ((0 : Int64).toInt + (0 : Nat) * (16 : Nat)) = Int64.ofInt (0 : Nat) := rfl
    rw [h0, hw1]; dsimp only
    unfold writeInitList; simp only [baseProg_tags_eq, hesz, bind, Option.bind]
    have h1 : Int64.ofInt ((0 : Int64).toInt + (0 + 1 : Nat) * (16 : Nat)) = Int64.ofInt (16 : Nat) := rfl
    rw [h1, hw2]; dsimp only
    unfold writeInitList; simp only [baseProg_tags_eq, hesz, bind, Option.bind]
    have h2 : Int64.ofInt ((0 : Int64).toInt + (0 + 1 + 1 : Nat) * (16 : Nat)) = Int64.ofInt (32 : Nat) := rfl
    rw [h2, hw3]; dsimp only
    unfold writeInitList; simp only [baseProg_tags_eq, hesz, bind, Option.bind]
    have h3 : Int64.ofInt ((0 : Int64).toInt + (0 + 1 + 1 + 1 : Nat) * (16 : Nat)) = Int64.ofInt (48 : Nat) := rfl
    rw [h3, hw4]; dsimp only
    unfold writeInitList; simp only [baseProg_tags_eq, hesz, bind, Option.bind]
    have h4 : Int64.ofInt ((0 : Int64).toInt + (0 + 1 + 1 + 1 + 1 : Nat) * (16 : Nat)) = Int64.ofInt (64 : Nat) := rfl
    rw [h4, hw5]; rfl
  dsimp only; rw [hstep]; exact ⟨_, rfl⟩

/-- The 64 `static const AVal av_*` globals preceding `flvHeader` in `librtmp/rtmp.c`. -/
def rtmpAvGlobals1 : List (Linkage × VarDecl) :=
  [(.static_, rtmpTU_global_av_app), (.static_, rtmpTU_global_av_connect),
   (.static_, rtmpTU_global_av_flashVer), (.static_, rtmpTU_global_av_swfUrl),
   (.static_, rtmpTU_global_av_pageUrl), (.static_, rtmpTU_global_av_tcUrl),
   (.static_, rtmpTU_global_av_fpad), (.static_, rtmpTU_global_av_capabilities),
   (.static_, rtmpTU_global_av_audioCodecs), (.static_, rtmpTU_global_av_videoCodecs),
   (.static_, rtmpTU_global_av_videoFunction), (.static_, rtmpTU_global_av_objectEncoding),
   (.static_, rtmpTU_global_av_secureToken), (.static_, rtmpTU_global_av_secureTokenResponse),
   (.static_, rtmpTU_global_av_type), (.static_, rtmpTU_global_av_nonprivate),
   (.static_, rtmpTU_global_av_createStream), (.static_, rtmpTU_global_av_FCSubscribe),
   (.static_, rtmpTU_global_av_NetStream_Authenticate_UsherToken),
   (.static_, rtmpTU_global_av_releaseStream), (.static_, rtmpTU_global_av_FCPublish),
   (.static_, rtmpTU_global_av_FCUnpublish), (.static_, rtmpTU_global_av_publish),
   (.static_, rtmpTU_global_av_live), (.static_, rtmpTU_global_av_record),
   (.static_, rtmpTU_global_av_deleteStream), (.static_, rtmpTU_global_av_pause),
   (.static_, rtmpTU_global_av_seek), (.static_, rtmpTU_global_av__checkbw),
   (.static_, rtmpTU_global_av__result), (.static_, rtmpTU_global_av_ping),
   (.static_, rtmpTU_global_av_pong), (.static_, rtmpTU_global_av_play),
   (.static_, rtmpTU_global_av_set_playlist), (.static_, rtmpTU_global_av_0),
   (.static_, rtmpTU_global_av_onBWDone), (.static_, rtmpTU_global_av_onFCSubscribe),
   (.static_, rtmpTU_global_av_onFCUnsubscribe), (.static_, rtmpTU_global_av__onbwcheck),
   (.static_, rtmpTU_global_av__onbwdone), (.static_, rtmpTU_global_av__error),
   (.static_, rtmpTU_global_av_close), (.static_, rtmpTU_global_av_code),
   (.static_, rtmpTU_global_av_level), (.static_, rtmpTU_global_av_description),
   (.static_, rtmpTU_global_av_onStatus), (.static_, rtmpTU_global_av_playlist_ready),
   (.static_, rtmpTU_global_av_NetStream_Failed), (.static_, rtmpTU_global_av_NetStream_Play_Failed),
   (.static_, rtmpTU_global_av_NetStream_Play_StreamNotFound),
   (.static_, rtmpTU_global_av_NetConnection_Connect_InvalidApp),
   (.static_, rtmpTU_global_av_NetStream_Play_Start),
   (.static_, rtmpTU_global_av_NetStream_Play_Complete),
   (.static_, rtmpTU_global_av_NetStream_Play_Stop),
   (.static_, rtmpTU_global_av_NetStream_Seek_Notify),
   (.static_, rtmpTU_global_av_NetStream_Pause_Notify),
   (.static_, rtmpTU_global_av_NetStream_Play_PublishNotify),
   (.static_, rtmpTU_global_av_NetStream_Play_UnpublishNotify),
   (.static_, rtmpTU_global_av_NetStream_Publish_Start),
   (.static_, rtmpTU_global_av_NetConnection_Connect_Rejected),
   (.static_, rtmpTU_global_av_onMetaData), (.static_, rtmpTU_global_av_duration),
   (.static_, rtmpTU_global_av_video), (.static_, rtmpTU_global_av_audio)]

theorem rtmpTU_globals_split :
    tuOwnGlobals Rtmp.rtmpTU.items =
      [(.static_, rtmpTU_global_packetSize),
       (.export_, rtmpTU_global_RTMP_ctrlC),
       (.export_, rtmpTU_global_RTMPProtocolStrings),
       (.export_, rtmpTU_global_RTMPProtocolStringsLower),
       (.static_, rtmpTU_global_RTMPT_cmds),
       (.static_, rtmpTU_global_clk_tck),
       (.static_, rtmpTU_global_DEFAULT_FLASH_VER),
       (.export_, rtmpTU_global_RTMP_DefaultFlashVer),
       (.static_, rtmpTU_global_optinfo),
       (.static_, rtmpTU_global_options),
       (.static_, rtmpTU_global_truth)] ++
      (rtmpAvGlobals1 ++
      [(.static_, rtmpTU_global_flvHeader),
       (.static_, rtmpTU_global_av_setDataFrame)]) := by cbv

private theorem rtmpAvGlobals1_all_strAVal :
    rtmpAvGlobals1.all (fun g => isStrAValDecl g.2) = true := by cbv

private theorem initGlobs_append_some {idx ns : Nat} {env : Env} {m : Mem}
    {gs1 gs2 : List (Linkage × VarDecl)}
    (h1 : ∃ res, initProg.initGlobs (fun _ => 0) (fun _ => 0) baseProg idx ns env m gs1 = some res)
    (h2 : ∀ i' ns' env' m', ∃ res, initProg.initGlobs (fun _ => 0) (fun _ => 0) baseProg i' ns' env' m' gs2 = some res) :
    ∃ res, initProg.initGlobs (fun _ => 0) (fun _ => 0) baseProg idx ns env m (gs1 ++ gs2) = some res := by
  induction gs1 generalizing idx ns env m with
  | nil => exact h2 idx ns env m
  | cons g rest ih =>
    rw [List.cons_append]
    unfold initProg.initGlobs at h1 ⊢
    split at h1
    · next h => simp only [h, ↓reduceIte]; exact ih h1
    · next h =>
      simp only [h, bind, Option.bind] at h1 ⊢
      cases ha : allocVarInit baseProg env m (fun _ => 0) (fun _ => 0) idx ns g.2 with
      | none => rw [ha] at h1; cases h1 with | intro _ h0 => cases h0
      | some p =>
        rcases p with ⟨bid, ty, m', ns'⟩
        rw [ha] at h1; dsimp only at h1 ⊢
        exact ih h1

theorem initGlobs_rtmp_some {idx ns : Nat} {env : Env} {m : Mem}
    (hdfv_none : env.lookup "DEFAULT_FLASH_VER" = none)
    (hopt_none : ∀ k ∈ ["OPT_STR", "OPT_INT", "OPT_BOOL", "OPT_CONN"], env.lookup k = none) :
    ∃ res, initProg.initGlobs (fun _ => 0) (fun _ => 0) baseProg idx ns env m
      (tuOwnGlobals Rtmp.rtmpTU.items) = some res := by
  rw [rtmpTU_globals_split]
  simp only [List.cons_append, List.nil_append]
  -- 1. packetSize
  refine initGlobs_step_some (fun _ => allocVarInit_intSeq_some (k := .i32) (len := 4)
    (by cbv) (by cbv) (by decide) (by decide) (by decide)) (fun idx1 ns1 env1 m1 h1 => ?_)
  -- 2. RTMP_ctrlC
  refine initGlobs_step_some (fun _ => allocVarInit_noInit_i32_some) (fun idx2 ns2 env2 m2 h2 => ?_)
  -- 3. RTMPProtocolStrings
  have hps1 : ∀ s ∈ ["RTMP", "RTMPT", "RTMPE", "RTMPTE", "RTMPS", "RTMPTS", "", "", "RTMFP"],
      s.utf8ByteSize + 1 ≤ 7 := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine initGlobs_step_some (fun _ => allocVarInit_protoStrs_some (by decide) hps1) (fun idx3 ns3 env3 m3 h3 => ?_)
  -- 4. RTMPProtocolStringsLower
  have hps2 : ∀ s ∈ ["rtmp", "rtmpt", "rtmpe", "rtmpte", "rtmps", "rtmpts", "", "", "rtmfp"],
      s.utf8ByteSize + 1 ≤ 7 := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine initGlobs_step_some (fun _ => allocVarInit_protoStrs_some (by decide) hps2) (fun idx4 ns4 env4 m4 h4 => ?_)
  -- 5. RTMPT_cmds
  have hcmds : ∀ s ∈ ["open", "send", "idle", "close"], s.utf8ByteSize + 1 < ptrDiffLimit := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  refine initGlobs_step_some (fun _ => allocVarInit_strPtrs4_some (by decide) hcmds) (fun idx5 ns5 env5 m5 h5 => ?_)
  -- 6. clk_tck
  refine initGlobs_step_some (fun _ => allocVarInit_noInit_i32_some) (fun idx6 ns6 env6 m6 h6 => ?_)
  -- 7. DEFAULT_FLASH_VER (track its env entry explicitly!)
  have hdfv6 : env6.lookup "DEFAULT_FLASH_VER" = none :=
    h6 _ (by decide) (h5 _ (by decide) (h4 _ (by decide) (h3 _ (by decide) (h2 _ (by decide) (h1 _ (by decide) hdfv_none)))))
  unfold initProg.initGlobs
  have hskip7 : (env6.lookup rtmpTU_global_DEFAULT_FLASH_VER.name).isSome = false := by
    change (env6.lookup "DEFAULT_FLASH_VER").isSome = false; rw [hdfv6]; rfl
  simp only [hskip7, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  obtain ⟨bdfv, m7, ns7, ha7⟩ := allocVarInit_defaultFlashVer_some (e := env6) (mem := m6) (i := idx6) (n := ns6)
  rw [ha7]; dsimp only
  let env7 : Env := (rtmpTU_global_DEFAULT_FLASH_VER.name, bdfv, .array (.const_ (.int .i8)) (some 15)) :: env6
  have hdfv7 : env7.lookup "DEFAULT_FLASH_VER" = some (bdfv, .array (.const_ (.int .i8)) (some 15)) := rfl
  -- 8. RTMP_DefaultFlashVer
  refine initGlobs_step_some (fun _ => allocVarInit_rtmpDefaultFlashVer_some hdfv7) (fun idx8 ns8 env8 m8 h8 => ?_)
  -- 9. optinfo
  have hopti : ∀ s ∈ ["string", "integer", "boolean", "AMF"], s.utf8ByteSize + 1 < ptrDiffLimit := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  refine initGlobs_step_some (fun _ => allocVarInit_strPtrs4_some (by decide) hopti) (fun idx9 ns9 env9 m9 h9 => ?_)
  -- 10. options
  have hopt9 : ∀ k ∈ ["OPT_STR", "OPT_INT", "OPT_BOOL", "OPT_CONN"], env9.lookup k = none := by
    intro k hk
    have hne : ∀ s ∈ ["optinfo", "RTMP_DefaultFlashVer", "DEFAULT_FLASH_VER", "clk_tck", "RTMPT_cmds",
        "RTMPProtocolStringsLower", "RTMPProtocolStrings", "RTMP_ctrlC", "packetSize"], k ≠ s := by
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hs
      rcases hk with rfl | rfl | rfl | rfl <;>
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h7 : env7.lookup k = none := by
      simp only [env7, rtmpTU_global_DEFAULT_FLASH_VER, List.lookup, beq_eq_false_iff_ne.mpr (hne "DEFAULT_FLASH_VER" (by simp))]
      exact h6 k (hne "clk_tck" (by simp)) (h5 k (hne "RTMPT_cmds" (by simp))
        (h4 k (hne "RTMPProtocolStringsLower" (by simp)) (h3 k (hne "RTMPProtocolStrings" (by simp))
          (h2 k (hne "RTMP_ctrlC" (by simp)) (h1 k (hne "packetSize" (by simp)) (hopt_none k hk))))))
    exact h9 k (hne "optinfo" (by simp)) (h8 k (hne "RTMP_DefaultFlashVer" (by simp)) h7)
  refine initGlobs_step_some (fun _ => allocVarInit_options_some hopt9) (fun idx10 ns10 env10 m10 _ => ?_)
  -- 11. truth
  refine initGlobs_step_some (fun _ => allocVarInit_truth_some) (fun idx11 ns11 env11 m11 _ => ?_)
  -- 12. 64 av_* globals + flvHeader + av_setDataFrame
  refine initGlobs_append_some
    (initGlobs_strAVal_list_some rtmpAvGlobals1_all_strAVal idx11 ns11 env11 m11)
    (fun idx12 ns12 env12 m12 => ?_)
  refine initGlobs_step_some (fun _ => allocVarInit_intSeq_some (k := .i8) (len := 13)
    (by cbv) (by cbv) (by decide) (by decide) (by decide)) (fun idx13 ns13 env13 m13 _ => ?_)
  refine initGlobs_step_some (fun _ => allocVarInit_strAVal_some (by decide : "@setDataFrame".utf8ByteSize + 1 < ptrDiffLimit))
    (fun _ _ _ _ _ => ⟨_, rfl⟩)

/-! ## 4. Direct `WPTermSep` → `LinkedSafety` Bridge (`emptyExt` / `memExt` / `rtmpExt`) -/

def rtmpExtSyms : List String := "calloc" :: memExtSyms
def rtmpExt : ExtHandler := restrictExt Libc.ExtStep rtmpExtSyms

theorem rtmpExtSyms_disj : ∀ s ∈ rtmpExtSyms, s ∉ coveredSymbols := by
  intro s hs
  simp only [rtmpExtSyms, memExtSyms, coveredSymbols, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Direct `WPTermSep` → `LinkedSafety` bridge over any external subset `extSyms` disjoint from
`coveredSymbols`, taking `FramePreserved` and `LogGlobals` preservation directly from the
`WPTermSep` postcondition (works uniformly for pure functions, `calloc`, `free`, global setters,
and loops). -/
theorem rtmp_direct_bridge {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {extSyms : List String} {fnName : String} {fn : FnDef} {args : List Val}
    {allowed : BlockSet} {retTy : CTy} {Post : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hdisjCov : ∀ s ∈ extSyms, s ∉ coveredSymbols)
    (hproto : baseProg.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hwpt : ∀ s,
      callState prog env m os fnName args = some s →
      stepDet prog strict s =
        some (.callFn fnName (.fnPtr fn.retTy (fn.params.map (·.ty)) false)
          (args.map (·, .void)) [] .returnVal env [] m os (.stop fn.retTy)) →
      WPTermSep prog strict (restrictExt Libc.ExtStep extSyms) s
        (fun rv m' os' =>
          FramePreserved m m' allowed ∧
          LogGlobals prog.tags env os0.errnoBlk m0 m' ∧
          ValHasCTy retTy rv ∧
          Post rv m' os'))
    (h1 : fnName ≠ "RTMP_LogSetOutput") (h2 : fnName ≠ "RTMP_LogSetLevel")
    (h3 : fnName ≠ "RTMP_LogSetCallback") (h4 : fnName ≠ "RTMP_LogGetLevel") :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy retTy rv ∧
        Post rv m' os' ∧
        LogEffect prog.tags env m m' fnName args rv ∧
        FramePreserved m m' (fun b => LogModified env fnName b ∨ allowed b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨_, _, _, hprotos, _, _, _, _, _, _⟩ := hInit
  have hproto' : prog.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false) := hprotos ▸ hproto
  obtain ⟨s, hs, hd⟩ := stepDet_callState_eq (cfg := strict) (env := env) (m := m) (os := os) (args := args) hproto'
  have hre : restrictExt parseurlExt extSyms = restrictExt Libc.ExtStep extSyms :=
    restrictExt_parseurl_eq_libc hdisjCov
  have hwR : WPTermSep prog strict (restrictExt parseurlExt extSyms) s
      (fun rv m' os' =>
        FramePreserved m m' allowed ∧ LogGlobals prog.tags env os0.errnoBlk m0 m' ∧
        ValHasCTy retTy rv ∧ Post rv m' os') := by
    rw [hre]; exact hwpt s hs hd
  have ht := hwR.to_wpTerm
  have hsafeR := ht.safe
  refine ⟨s, hs, ContractBridge.safe_of_safe_restrict hsafeR,
    ContractBridge.terminatesSafely_of_restrict ht.terminatesSafely, fun rv m' os' hstar => ?_⟩
  have hstarR := ContractBridge.star_restrict_of_star hsafeR hstar
  obtain ⟨hFr, hlg', hvt, hP⟩ := ht.post hstarR
  exact ⟨hvt, hP, logEffect_amf_trivial h1 h2 h3 h4, framePreserved_weaken_right hFr, hlg'⟩

/-- Convenience specialization when `allowed` is disjoint from `LibGlobals` (automatic `LogGlobals`). -/
theorem rtmp_bridge {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {extSyms : List String} {fnName : String} {fn : FnDef} {args : List Val}
    {allowed : BlockSet} {retTy : CTy} {Post : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hdisj : ∀ b, allowed b → ¬ LibGlobals os0.errnoBlk m0 b)
    (hdisjCov : ∀ s ∈ extSyms, s ∉ coveredSymbols)
    (hproto : baseProg.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hwpt : ∀ s,
      callState prog env m os fnName args = some s →
      stepDet prog strict s =
        some (.callFn fnName (.fnPtr fn.retTy (fn.params.map (·.ty)) false)
          (args.map (·, .void)) [] .returnVal env [] m os (.stop fn.retTy)) →
      WPTermSep prog strict (restrictExt Libc.ExtStep extSyms) s
        (fun rv m' os' => FramePreserved m m' allowed ∧ ValHasCTy retTy rv ∧ Post rv m' os'))
    (h1 : fnName ≠ "RTMP_LogSetOutput") (h2 : fnName ≠ "RTMP_LogSetLevel")
    (h3 : fnName ≠ "RTMP_LogSetCallback") (h4 : fnName ≠ "RTMP_LogGetLevel") :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy retTy rv ∧
        Post rv m' os' ∧
        LogEffect prog.tags env m m' fnName args rv ∧
        FramePreserved m m' (fun b => LogModified env fnName b ∨ allowed b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' :=
  rtmp_direct_bridge hInit hdisjCov hproto (fun s hs hd =>
    (hwpt s hs hd).mono fun _ _ _ ⟨hFr, hvt, hP⟩ =>
      ⟨hFr, logGlobals_preserved_of_frame hlg hFr hdisj hdbg, hvt, hP⟩) h1 h2 h3 h4

/-- Any block not live in `m` cannot be in `LibGlobals os0.errnoBlk m0` when `LogGlobals` holds. -/
theorem not_libGlobals_of_none {tags : TypeEnv} {env : Env} {errno : BlockId} {m0 m : Mem} {b : BlockId}
    (hlg : LogGlobals tags env errno m0 m) (hnone : (m.blocks b).isNone = true) :
    ¬ LibGlobals errno m0 b := by
  rintro ⟨blk, hb, hne, hk⟩
  obtain ⟨hro, hrw⟩ := hlg.1 b blk hb hne hk
  cases hp : blk.perm with
  | ro => rw [hro hp] at hnone; cases hnone
  | rw => obtain ⟨blk', hbm, _⟩ := hrw hp; rw [hbm] at hnone; cases hnone

end Rtmpdump.Proof.Rtmp
