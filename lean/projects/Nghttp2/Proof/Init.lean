import Nghttp2.Safety
import Nghttp2.Proof.LayoutFast
import Nghttp2.Proof.Linkage
import VCGen.Call

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Nghttp2.Proof

open C99 Machine C99.Sem C99.Spec Nghttp2.Spec Nghttp2.Version
open Nghttp2.Lib.Debug Nghttp2.Lib.Callbacks Nghttp2.Lib.Option
open Nghttp2.Lib.PrioritySpec Nghttp2.Lib.Ratelim Nghttp2.Lib.Extpri Nghttp2.Lib.Stream
open Nghttp2.Lib.Mem Nghttp2.Lib.Buf Nghttp2.Lib.Session Nghttp2.Lib.Submit
open Nghttp2.Lib.Alpn Nghttp2.Lib.Helper Nghttp2.Lib.Http

abbrev versionTy := CTy.typedef "nghttp2_info" (.structTy "nghttp2_info")
abbrev memDefaultTy := memTU_global_mem_default.ty
abbrev inibufTy := bufTU_global_inibuf.ty
abbrev streamRootTy := sessionTU_global_nghttp2_stream_root.ty
abbrev staticInTy := sessionTU_global_static_in.ty

abbrev baseProg := Linkage.prog

private abbrev versionInit := versionTU_global_version.init?.get (by rfl)
private abbrev memDefaultInit := memTU_global_mem_default.init?.get (by rfl)
private abbrev fields : List (String × CTy) :=
  [("age", .int .i32), ("version_num", .int .i32),
   ("version_str", .ptr (.const_ (.int .i8))), ("proto_str", .ptr (.const_ (.int .i8)))]

private abbrev u8TdInit : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev i32TdInit : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev u32TdInit : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev i64TdInit : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))
private abbrev u64TdInit : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))
private abbrev sizeTdInit : CTy := .typedef "size_t" (.int .u64)

private abbrev streamFieldsInit : List (String × CTy) := [
  ("state", .typedef "nghttp2_stream_state" (.int .u32)),
  ("pq_entry", .typedef "nghttp2_pq_entry" (.anonStruct [("index", sizeTdInit)])),
  ("content_length", i64TdInit),
  ("recv_content_length", i64TdInit),
  ("cycle", u64TdInit),
  ("seq", u64TdInit),
  ("closed_next", .ptr (.typedef "nghttp2_stream" (.structTy "nghttp2_stream"))),
  ("stream_user_data", .ptr .void),
  ("item", .ptr (.typedef "nghttp2_outbound_item" (.structTy "nghttp2_outbound_item"))),
  ("last_writelen", sizeTdInit),
  ("stream_id", i32TdInit),
  ("remote_window_size", i32TdInit),
  ("recv_window_size", i32TdInit),
  ("consumed_size", i32TdInit),
  ("recv_reduction", i32TdInit),
  ("local_window_size", i32TdInit),
  ("pending_penalty", u32TdInit),
  ("status_code", i32TdInit),
  ("http_flags", u32TdInit),
  ("flags", u8TdInit),
  ("shut_flags", u8TdInit),
  ("queued", u8TdInit),
  ("window_update_queued", u8TdInit),
  ("extpri", u8TdInit),
  ("http_extpri", u8TdInit)
]

private theorem baseProg_tags_info : baseProg.tags.lookup "nghttp2_info" = some (.structDef fields) := rfl
private theorem baseProg_tags_stream : baseProg.tags.lookup "nghttp2_stream" = some (.structDef streamFieldsInit) := rfl
private theorem baseProg_tags_mem : baseProg.tags.lookup "nghttp2_mem" =
    match memDefaultTy with | .typedef _ (.anonStruct fs) => some (.structDef fs) | _ => none := rfl
theorem baseProg_tags_len : baseProg.tags.length = 408 := rfl

private theorem object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 24 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, versionTU_global_version, baseProg_tags_len, baseProg_tags_info,
    fields, alignUp, IntKind.bytes, IntKind.align, IntKind.bits, memberBit, CTy.bitWidth?]
  rfl

private theorem object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, versionTU_global_version,
    baseProg_tags_len, baseProg_tags_info, fields, IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem mem_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy memTU_global_mem_default.ty memTU_global_mem_default.init?)) = 40 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, memTU_global_mem_default, baseProg_tags_len,
    alignUp, memberBit, CTy.bitWidth?]
  rfl

private theorem mem_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy memTU_global_mem_default.ty memTU_global_mem_default.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, memTU_global_mem_default,
    baseProg_tags_len]
  rfl

private theorem inibuf_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy bufTU_global_inibuf.ty bufTU_global_inibuf.init?)) = 1 := by
  simp only [sizeofTy, sizeofAux, resolveDeclTy, bufTU_global_inibuf, baseProg_tags_len,
    IntKind.bytes, IntKind.bits]
  rfl

private theorem inibuf_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy bufTU_global_inibuf.ty bufTU_global_inibuf.init?)) = 1 := by
  simp only [alignofTy, alignofAux, resolveDeclTy, bufTU_global_inibuf, baseProg_tags_len,
    IntKind.align]
  rfl

private abbrev streamSmallEnvInit : TypeEnv := [("nghttp2_stream", .structDef streamFieldsInit)]

private theorem streamSmallEnvInit_sub : ∀ tag defn,
    streamSmallEnvInit.lookup tag = some defn → baseProg.tags.lookup tag = some defn := by
  intro tag defn h
  unfold streamSmallEnvInit at h
  simp only [List.lookup] at h
  split at h
  · rename_i heq; have ht : tag = "nghttp2_stream" := beq_iff_eq.mp heq
    subst ht; injection h with hd; subst hd; exact baseProg_tags_stream
  · cases h

private theorem stream_root_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy sessionTU_global_nghttp2_stream_root.ty sessionTU_global_nghttp2_stream_root.init?)) = 128 := by
  change max 1 (sizeofTy baseProg.tags streamRootTy) = 128
  rw [LayoutFast.sizeofTy_eq_fast streamSmallEnvInit_sub (d := 1) (by rw [baseProg_tags_len]; omega) (by decide)]
  decide

private theorem stream_root_align : max 1 (alignofTy baseProg.tags (resolveDeclTy sessionTU_global_nghttp2_stream_root.ty sessionTU_global_nghttp2_stream_root.init?)) = 8 := by
  change max 1 (alignofTy baseProg.tags streamRootTy) = 8
  rw [LayoutFast.alignofTy_eq_fast streamSmallEnvInit_sub (d := 1) (by rw [baseProg_tags_len]; omega) (by decide)]
  decide

private theorem strict_preface_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy sessionTU_global_nghttp2_enable_strict_preface.ty sessionTU_global_nghttp2_enable_strict_preface.init?)) = 4 := by
  simp only [sizeofTy, sizeofAux, resolveDeclTy, sessionTU_global_nghttp2_enable_strict_preface,
    baseProg_tags_len, IntKind.bytes, IntKind.bits]
  rfl

private theorem strict_preface_align : max 1 (alignofTy baseProg.tags (resolveDeclTy sessionTU_global_nghttp2_enable_strict_preface.ty sessionTU_global_nghttp2_enable_strict_preface.init?)) = 4 := by
  simp only [alignofTy, alignofAux, resolveDeclTy, sessionTU_global_nghttp2_enable_strict_preface,
    baseProg_tags_len, IntKind.align]
  rfl

private theorem static_in_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy sessionTU_global_static_in.ty sessionTU_global_static_in.init?)) = 1 := by
  simp only [sizeofTy, sizeofAux, resolveDeclTy, sessionTU_global_static_in,
    baseProg_tags_len, IntKind.bytes, IntKind.bits]
  rfl

private theorem static_in_align : max 1 (alignofTy baseProg.tags (resolveDeclTy sessionTU_global_static_in.ty sessionTU_global_static_in.init?)) = 1 := by
  simp only [alignofTy, alignofAux, resolveDeclTy, sessionTU_global_static_in,
    baseProg_tags_len, IntKind.align]
  rfl

/-- Helper to mark a freshly allocated block as read-only, matching `allocVarInit`. -/
private def setBlockRo (m : Mem) (bid : BlockId) : Mem :=
  { m with
    blocks := fun x => if x == bid then (m.blocks bid).map ({ · with perm := .ro }) else m.blocks x
    fresh := fun x hx => by
      by_cases hxb : x == bid
      · have heq : x = bid := beq_iff_eq.mp hxb
        subst heq; simp [m.fresh x hx]
      · simp [hxb, m.fresh x hx] }

/-- Initialized blocks allocated in order by `initProg`:
  0: errno, 1: version, 2: "1.71.90", 3: "h2", 4: mem_default,
  5: inibuf (.ro), 6: nghttp2_stream_root, 7: nghttp2_enable_strict_preface, 8: static_in (.ro). -/
private abbrev errnoMem (e : UInt64) (he : e.toNat % 4 = 0) :=
  (Mem.empty.alloc 4 4 .rw .global e (fun _ => .byte 0) (by decide) (by decide) he).2
private abbrev objectMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 24 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2
private abbrev versionStrMem (m : Mem) (s : UInt64) :=
  (m.alloc 8 1 .ro .global s (fun i => .byte (("1.71.90".toUTF8[i]?).getD 0))
    (by decide) (by decide) (Nat.mod_one _)).2
private abbrev protoStrMem (m : Mem) (s : UInt64) :=
  (m.alloc 3 1 .ro .global s (fun i => .byte (("h2".toUTF8[i]?).getD 0))
    (by decide) (by decide) (Nat.mod_one _)).2

private def versionMem (e g0 s0 s1 : UInt64) (he : e.toNat % 4 = 0) (hg0 : g0.toNat % 8 = 0) : Mem := Id.run do
  let m := objectMem (errnoMem e he) g0 hg0
  let m := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
  let m := (m.writeBytes 1 4 (Mem.encodeInt .i32 0x01475a)).get (by rfl)
  let m := versionStrMem m s0
  let m := (m.writeBytes 1 8 (Mem.encodePtr 2 0)).get (by rfl)
  let m := protoStrMem m s1
  return (m.writeBytes 1 16 (Mem.encodePtr 3 0)).get (by rfl)

private abbrev memDefaultObjMem (m : Mem) (g1 : UInt64) (hg1 : g1.toNat % 8 = 0) :=
  (m.alloc 40 8 .rw .global g1 (fun _ => .byte 0) (by decide) (by decide) hg1).2

private def memDefaultMem (e g0 g1 s0 s1 : UInt64)
    (he : e.toNat % 4 = 0) (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0) : Mem := Id.run do
  let m := memDefaultObjMem (versionMem e g0 s0 s1 he hg0) g1 hg1
  let m := (m.writeBytes 4 0 Mem.encodeNull).get (by rfl)
  let m := (m.writeBytes 4 8 (Mem.encodeFnPtr "default_malloc")).get (by rfl)
  let m := (m.writeBytes 4 16 (Mem.encodeFnPtr "default_free")).get (by rfl)
  let m := (m.writeBytes 4 24 (Mem.encodeFnPtr "default_calloc")).get (by rfl)
  return (m.writeBytes 4 32 (Mem.encodeFnPtr "default_realloc")).get (by rfl)

private abbrev inibufRawMem (m : Mem) (g2 : UInt64) :=
  (m.alloc 1 1 .rw .global g2 (fun _ => .byte 0) (by decide) (by decide) (Nat.mod_one _)).2

private def inibufMem (e g0 g1 g2 s0 s1 : UInt64)
    (he : e.toNat % 4 = 0) (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0) : Mem :=
  setBlockRo (inibufRawMem (memDefaultMem e g0 g1 s0 s1 he hg0 hg1) g2) 5

private def streamRootMem (e g0 g1 g2 g3 s0 s1 : UInt64)
    (he : e.toNat % 4 = 0) (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0) (hg3 : g3.toNat % 8 = 0) : Mem :=
  ((inibufMem e g0 g1 g2 s0 s1 he hg0 hg1).alloc 128 8 .rw .global g3 (fun _ => .byte 0)
    (by decide) (by decide) hg3).2

private abbrev strictPrefaceRawMem (m : Mem) (g4 : UInt64) (hg4 : g4.toNat % 4 = 0) :=
  (m.alloc 4 4 .rw .global g4 (fun _ => .byte 0) (by decide) (by decide) hg4).2

private def strictPrefaceMem (e g0 g1 g2 g3 g4 s0 s1 : UInt64)
    (he : e.toNat % 4 = 0) (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0)
    (hg3 : g3.toNat % 8 = 0) (hg4 : g4.toNat % 4 = 0) : Mem :=
  let m := strictPrefaceRawMem (streamRootMem e g0 g1 g2 g3 s0 s1 he hg0 hg1 hg3) g4 hg4
  (m.writeBytes 7 0 (Mem.encodeInt .i32 1)).get (by rfl)

private abbrev staticInRawMem (m : Mem) (g5 : UInt64) :=
  (m.alloc 1 1 .rw .global g5 (fun _ => .byte 0) (by decide) (by decide) (Nat.mod_one _)).2

private def staticInMem (e g0 g1 g2 g3 g4 g5 s0 s1 : UInt64)
    (he : e.toNat % 4 = 0) (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0)
    (hg3 : g3.toNat % 8 = 0) (hg4 : g4.toNat % 4 = 0) : Mem :=
  let m := staticInRawMem (strictPrefaceMem e g0 g1 g2 g3 g4 s0 s1 he hg0 hg1 hg3 hg4) g5
  let m1 := (m.writeBytes 8 0 [.byte 0]).get (by rfl)
  setBlockRo m1 8

abbrev constU8Arr256Ty : CTy := .array (.const_ u8TdInit) (some 256)

/-- All 256 bytes of a read-only `const uint8_t[256]` lookup table block are concrete `.byte _` values. -/
def HelperTableOk (m : Mem) (bid : BlockId) : Prop :=
  ∃ blk, m.blocks bid = some blk ∧ blk.size = 256 ∧ blk.align = 1 ∧
    blk.perm = .ro ∧ blk.kind = .global ∧ ∀ i < 256, ∃ u : UInt8, blk.bytes i = .byte u

private def RwTable256 (m : Mem) (bid : BlockId) : Prop :=
  ∃ blk, m.blocks bid = some blk ∧ blk.size = 256 ∧ blk.align = 1 ∧
    blk.perm = .rw ∧ blk.kind = .global ∧ ∀ i < 256, ∃ u : UInt8, blk.bytes i = .byte u

private theorem encodeInt_u8_eq (bv : BitVec IntKind.u8.bits) :
    Mem.encodeInt .u8 bv = [.byte (UInt8.ofNat (bv.toNat % 256))] := rfl

private def encodeU8Seq (vals : Array Int) : List MemByte :=
  vals.toList.flatMap fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)

private theorem encodeU8Seq_length (vals : Array Int) : (encodeU8Seq vals).length = vals.size := by
  unfold encodeU8Seq
  have h1 : ∀ xs : List Int,
      (xs.flatMap fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)).length = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x tl ih =>
      rw [List.flatMap_cons, encodeInt_u8_eq, List.singleton_append, List.length_cons, List.length_cons, ih]
  rw [h1, Array.length_toList]

private theorem encodeU8Seq_getElem_isByte (vals : Array Int) (i : Nat) (hi : i < (encodeU8Seq vals).length) :
    ∃ u : UInt8, (encodeU8Seq vals)[i] = .byte u := by
  unfold encodeU8Seq at hi ⊢
  have h1 : ∀ (xs : List Int) (k : Nat)
      (hk : k < (xs.flatMap fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)).length),
      ∃ u : UInt8, (xs.flatMap fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v))[k] = .byte u := by
    intro xs
    induction xs with
    | nil => intro k hk; simp at hk
    | cons x tl ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, encodeInt_u8_eq, List.singleton_append, List.getElem_cons_zero]
        exact ⟨_, rfl⟩
      | succ k' =>
        have hk' : k' < (tl.flatMap fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)).length := by
          rw [List.flatMap_cons, encodeInt_u8_eq, List.singleton_append, List.length_cons] at hk
          omega
        have hstep : (List.flatMap (fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)) (x :: tl))[k' + 1] =
            (List.flatMap (fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)) tl)[k'] := by
          simp only [List.flatMap_cons, encodeInt_u8_eq, List.singleton_append, List.getElem_cons_succ]
        rw [hstep]
        exact ih k' hk'
  exact h1 vals.toList i hi

private theorem constU8Arr256_size : max 1 (sizeofTy baseProg.tags constU8Arr256Ty) = 256 := by
  simp only [sizeofTy, sizeofAux, constU8Arr256Ty, u8TdInit, IntKind.bytes, IntKind.bits]; rfl

private theorem constU8Arr256_align : max 1 (alignofTy baseProg.tags constU8Arr256Ty) = 1 := by
  simp only [alignofTy, alignofAux, constU8Arr256Ty, u8TdInit, IntKind.align]; rfl

private theorem setBlockRo_of_rwTable256 {m : Mem} {bid : BlockId} (hrw : RwTable256 m bid) :
    HelperTableOk (setBlockRo m bid) bid ∧
    (setBlockRo m bid).nextBlock = m.nextBlock ∧
    ∀ b, b ≠ bid → (setBlockRo m bid).blocks b = m.blocks b := by
  obtain ⟨blk, hb, hsz, hal, _, hk, hby⟩ := hrw
  refine ⟨⟨{ blk with perm := .ro }, ?_, hsz, hal, rfl, hk, hby⟩, rfl, fun b hne => ?_⟩
  · simp [setBlockRo, hb]
  · simp [setBlockRo, beq_iff_eq, hne]

private theorem allocVarInit_const_u8_256_intSeq (env : Env) (m : Mem) (gb str : Nat → UInt64)
    (idx ns : Nat) (d : VarDecl) (fmt : LitRadix) (vals : Array Int)
    (hty : d.ty = constU8Arr256Ty) (hinit : d.init? = some (.intSeq fmt vals))
    (hv : vals.size = 256) :
    ∃ m', allocVarInit baseProg env m gb str idx ns d =
        some (m.nextBlock, constU8Arr256Ty, m', ns) ∧
      m'.nextBlock = m.nextBlock + 1 ∧
      (∀ b, b ≠ m.nextBlock → m'.blocks b = m.blocks b) ∧
      HelperTableOk m' m.nextBlock := by
  let blk0 : Block := {
    size := 256, align := 1, perm := .rw, kind := .global, baseAddr := gb idx,
    bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ }
  let m1 := (m.alloc 256 1 .rw .global (gb idx) (fun _ => .byte 0) (by decide) (by decide) (Nat.mod_one _)).2
  have hb1 : m1.blocks m.nextBlock = some blk0 := by simp [m1, blk0, Mem.alloc]
  have hwb : ∃ m2, m1.writeBytes m.nextBlock 0 (encodeU8Seq vals) = some m2 ∧
      m2.nextBlock = m.nextBlock + 1 ∧
      (∀ b, b ≠ m.nextBlock → m2.blocks b = m.blocks b) ∧
      RwTable256 m2 m.nextBlock := by
    unfold Mem.writeBytes
    split
    · rename_i hnone; rw [hb1] at hnone; cases hnone
    · rename_i blk hblk
      rw [hb1, Option.some.injEq] at hblk; subst hblk
      have hin : Mem.inBounds blk0 0 (encodeU8Seq vals).length = true := by
        simp [Mem.inBounds, blk0, encodeU8Seq_length, hv]
      simp only [blk0, beq_self_eq_true, hin, Bool.and_self, ↓reduceIte]
      refine ⟨_, rfl, rfl, fun b hne => ?_, ?_⟩
      · simp [m1, Mem.alloc, beq_iff_eq, hne]
      · refine ⟨_, by simp only [beq_self_eq_true, ↓reduceIte]; rfl, rfl, rfl, rfl, rfl, fun i hi => ?_⟩
        have hi' : i < (encodeU8Seq vals).length := by rw [encodeU8Seq_length, hv]; exact hi
        obtain ⟨u, hu⟩ := encodeU8Seq_getElem_isByte vals i hi'
        refine ⟨u, ?_⟩
        simp only [Int64.toInt_zero, Int.toNat_zero, Nat.zero_le, Nat.sub_zero,
          encodeU8Seq_length, hv, hi, and_self, ↓reduceIte]
        rw [List.getElem?_eq_getElem hi']; exact hu
  obtain ⟨m2, hm2, hnb2, hne2, hrw2⟩ := hwb
  obtain ⟨hok, hnb3, hne3⟩ := setBlockRo_of_rwTable256 hrw2
  refine ⟨setBlockRo m2 m.nextBlock, ?_, hnb3.trans hnb2,
    fun b hne => (hne3 b hne).trans (hne2 b hne), hok⟩
  unfold allocVarInit
  rw [hty, hinit]
  have hres : resolveDeclTy constU8Arr256Ty (some (.intSeq fmt vals)) = constU8Arr256Ty := rfl
  simp only [hres, constU8Arr256_size, constU8Arr256_align]
  have halloc : allocChecked m 256 1 .rw .global (gb idx) (fun _ => .byte 0) =
      some (m.nextBlock, m1) := by
    unfold allocChecked
    rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (Nat.mod_one _)]
    rfl
  rw [halloc]
  dsimp only [bind, Option.bind]
  have hwi : writeInitVal baseProg env m1 str m.nextBlock 0 constU8Arr256Ty (.intSeq fmt vals) ns =
      some (m2, ns) := by
    unfold writeInitVal
    dsimp only [constU8Arr256Ty, u8TdInit, CTy.unqual, CTy.arrayLeafIntKind?]
    change (m1.writeBytes m.nextBlock 0 (encodeU8Seq vals)).map (·, ns) = some (m2, ns)
    rw [hm2]; rfl
  rw [hwi]; rfl

private def allLitInit : List InitVal → Bool
  | [] => true
  | .expr (.lit _ _ _ _ _) :: rest => allLitInit rest
  | _ :: _ => false

private def initListOf (d : VarDecl) : List InitVal :=
  match d.init? with | some (.list xs) => xs | _ => []

private theorem elemU8_sizeof : sizeofTy baseProg.tags (.const_ u8TdInit) = 1 := by
  simp only [sizeofTy, sizeofAux, u8TdInit, IntKind.bytes, IntKind.bits]

private theorem writeInitList_const_u8_256 (env : Env) (str : Nat → UInt64) (bid : BlockId) (ns : Nat) :
    ∀ (xs : List InitVal) (idx : Nat) (m : Mem),
      allLitInit xs = true → idx + xs.length ≤ 256 → RwTable256 m bid →
      ∃ m', writeInitList baseProg env m str bid 0 (.const_ u8TdInit) idx xs ns = some (m', ns) ∧
        m'.nextBlock = m.nextBlock ∧
        (∀ b, b ≠ bid → m'.blocks b = m.blocks b) ∧
        RwTable256 m' bid
  | [], _, m, _, _, hrw => ⟨m, rfl, rfl, fun _ _ => rfl, hrw⟩
  | iv :: rest, idx, m, hlit, hle, hrw => by
    cases iv with
    | expr e =>
      cases e with
      | lit v k rad isS isL =>
        simp only [allLitInit] at hlit
        simp only [List.length_cons] at hle
        obtain ⟨blk, hblk, hsz, hal, hperm, hkind, hby⟩ := hrw
        have hidx256 : idx < 256 := by omega
        have hoffArg : (0 : Int64).toInt + (idx : Int) * (1 : Nat) = (idx : Int) := by
          simp only [Int64.toInt_zero, Int.zero_add]; omega
        have hoff : (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat))).toInt = (idx : Int) := by
          rw [hoffArg]
          exact C99.Proof.int64_ofInt_toInt (by omega) (by omega)
        have hval : ∃ iv' : Int, valAsInt? (ofIntCast k v) = some (k, iv') := by
          unfold ofIntCast valAsInt?
          cases k <;> exact ⟨_, rfl⟩
        obtain ⟨iv', hiv'⟩ := hval
        let byteVal : UInt8 := UInt8.ofNat ((BitVec.ofInt 8 iv').toNat % 256)
        have hwrite : writeVal m bid (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat)))
            (CTy.const_ u8TdInit).stripConst (ofIntCast k v) =
            m.writeBytes bid (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat))) [.byte byteVal] := by
          unfold writeVal
          rw [show ((CTy.const_ u8TdInit).stripConst).isConst = false from rfl]
          simp only [Bool.not_false, guard, pure, Pure.pure, ↓reduceIte, bind, Option.bind, hblk]
          rw [show ((CTy.const_ u8TdInit).stripConst).unqual = .int .u8 from rfl]
          have hal1 : Mem.isAligned blk (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat))) IntKind.u8.align = true := by
            unfold Mem.isAligned; rw [hoff]; simp [show IntKind.u8.align = 1 from rfl, Nat.mod_one]
          simp only [CTy.intKind?, CTy.unqual, hal1, ↓reduceIte, hiv']; rfl
        have hwb : ∃ m1, m.writeBytes bid (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat))) [.byte byteVal] = some m1 ∧
            m1.nextBlock = m.nextBlock ∧
            (∀ b, b ≠ bid → m1.blocks b = m.blocks b) ∧
            RwTable256 m1 bid := by
          unfold Mem.writeBytes
          split
          · rename_i hnone; rw [hblk] at hnone; cases hnone
          · rename_i blk' hblk'
            rw [hblk, Option.some.injEq] at hblk'; subst hblk'
            have hin : Mem.inBounds blk (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat))) 1 = true := by
              unfold Mem.inBounds; rw [hoff, hsz]; simp; omega
            simp only [List.length_singleton, hperm, beq_self_eq_true, hin, Bool.and_self, ↓reduceIte]
            refine ⟨_, rfl, rfl, fun b hne => by simp [beq_iff_eq, hne], ?_⟩
            unfold RwTable256
            simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨_, rfl, hsz, hal, rfl, hkind, fun i hi => ?_⟩
            by_cases hhit : (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat))).toInt.toNat ≤ i ∧
                i < (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat))).toInt.toNat + 1
            · simp only [hhit, and_self, ↓reduceIte]
              have h0 : i - (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat))).toInt.toNat = 0 := by omega
              rw [h0]; exact ⟨byteVal, rfl⟩
            · simp only [hhit, ↓reduceIte]; exact hby i hi
        obtain ⟨m1, hm1, hnb1, hne1, hrw1⟩ := hwb
        obtain ⟨m2, hm2, hnb2, hne2, hrw2⟩ := writeInitList_const_u8_256 env str bid ns rest (idx + 1) m1 hlit (by omega) hrw1
        refine ⟨m2, ?_, hnb2.trans hnb1, fun b hne => (hne2 b hne).trans (hne1 b hne), hrw2⟩
        unfold writeInitList
        simp only [elemU8_sizeof, bind, Option.bind]
        have hstep : writeInitVal baseProg env m str bid (Int64.ofInt ((0 : Int64).toInt + (idx : Int) * (1 : Nat)))
            (.const_ u8TdInit) (.expr (.lit v k rad isS isL)) ns = some (m1, ns) := by
          unfold writeInitVal
          simp only [evalConstExpr, bind, Option.bind]
          rw [hwrite, hm1]; rfl
        rw [hstep]; exact hm2
      | _ => simp [allLitInit] at hlit
    | _ => simp [allLitInit] at hlit

private theorem allocVarInit_const_u8_256_list (env : Env) (m : Mem) (gb str : Nat → UInt64)
    (idx ns : Nat) (d : VarDecl) (xs : List InitVal)
    (hty : d.ty = constU8Arr256Ty) (hinit : d.init? = some (.list xs))
    (hlit : allLitInit xs = true) (hle : xs.length ≤ 256) :
    ∃ m', allocVarInit baseProg env m gb str idx ns d =
        some (m.nextBlock, constU8Arr256Ty, m', ns) ∧
      m'.nextBlock = m.nextBlock + 1 ∧
      (∀ b, b ≠ m.nextBlock → m'.blocks b = m.blocks b) ∧
      HelperTableOk m' m.nextBlock := by
  let blk0 : Block := {
    size := 256, align := 1, perm := .rw, kind := .global, baseAddr := gb idx,
    bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ }
  let m1 := (m.alloc 256 1 .rw .global (gb idx) (fun _ => .byte 0) (by decide) (by decide) (Nat.mod_one _)).2
  have hrw1 : RwTable256 m1 m.nextBlock :=
    ⟨blk0, by simp [m1, blk0, Mem.alloc], rfl, rfl, rfl, rfl, fun _ _ => ⟨0, rfl⟩⟩
  obtain ⟨m2, hm2, hnb2, hne2, hrw2⟩ := writeInitList_const_u8_256 env str m.nextBlock ns xs 0 m1 hlit (by omega) hrw1
  obtain ⟨hok, hnb3, hne3⟩ := setBlockRo_of_rwTable256 hrw2
  refine ⟨setBlockRo m2 m.nextBlock, ?_, hnb3.trans hnb2,
    fun b hne => (hne3 b hne).trans ((hne2 b hne).trans (by simp [m1, Mem.alloc, beq_iff_eq, hne])), hok⟩
  unfold allocVarInit
  rw [hty, hinit]
  have hres : resolveDeclTy constU8Arr256Ty (some (.list xs)) = constU8Arr256Ty := rfl
  simp only [hres, constU8Arr256_size, constU8Arr256_align]
  have halloc : allocChecked m 256 1 .rw .global (gb idx) (fun _ => .byte 0) =
      some (m.nextBlock, m1) := by
    unfold allocChecked
    rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (Nat.mod_one _)]
    rfl
  rw [halloc]
  dsimp only [bind, Option.bind]
  have hwi : writeInitVal baseProg env m1 str m.nextBlock 0 constU8Arr256Ty (.list xs) ns =
      some (m2, ns) := by
    unfold writeInitVal
    dsimp only [constU8Arr256Ty, CTy.unqual]
    exact hm2
  rw [hwi]; rfl

private abbrev verEnv0 : Env := [("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev memEnv1 : Env := ("mem_default", 4, memDefaultTy) :: verEnv0
private abbrev bufEnv2 : Env := ("inibuf", 5, inibufTy) :: memEnv1
private abbrev srEnv3 : Env := ("nghttp2_stream_root", 6, streamRootTy) :: bufEnv2
private abbrev spEnv4 : Env := ("nghttp2_enable_strict_preface", 7, .int .i32) :: srEnv3
private abbrev siEnv5 : Env := ("static_in", 8, staticInTy) :: spEnv4
private abbrev hEnv6 : Env := ("nghttp2_downcase_tbl", 9, constU8Arr256Ty) :: siEnv5
private abbrev hEnv7 : Env := ("VALID_HD_NAME_CHARS", 10, constU8Arr256Ty) :: hEnv6
private abbrev hEnv8 : Env := ("VALID_HD_VALUE_CHARS", 11, constU8Arr256Ty) :: hEnv7
private abbrev hEnv9 : Env := ("VALID_METHOD_CHARS", 12, constU8Arr256Ty) :: hEnv8
private abbrev hEnv10 : Env := ("VALID_PATH_CHARS", 13, constU8Arr256Ty) :: hEnv9

private abbrev helperEnv : Env := ("VALID_AUTHORITY_CHARS", 14, constU8Arr256Ty) :: hEnv10
private abbrev httpAuthority : VarDecl :=
  { httpTU_global_VALID_AUTHORITY_CHARS with name := "#22#VALID_AUTHORITY_CHARS" }

/-- The HTTP translation unit owns its separate authority table, at block 15. -/
abbrev versionEnv : Env := (httpAuthority.name, 15, constU8Arr256Ty) :: helperEnv

abbrev linked : Prog := { baseProg with
  globalEnv := versionEnv
  fnStatics := fun fn => bindTUScope versionEnv [] (baseProg.fnStatics fn) }

theorem linked_lookup_global (fn name : String)
    (fresh : Linkage.scopes.all (fun p => (p.2.lookup name).isNone) = true) :
    (linked.fnStatics fn ++ linked.globalEnv).lookup name = versionEnv.lookup name := by
  have h := C99.Proof.fnStatics_lookup_none_of_scopes (files := Nghttp2.contractedFiles)
    (name := name) (by simpa only [Linkage.scopes_checked, Option.getD_some] using fresh) fn
  rw [Linkage.prog_checked] at h
  have hBound := C99.Proof.bindTUScope_lookup_none (globals := versionEnv) (outer := []) (by rfl) h
  change (bindTUScope versionEnv [] (Linkage.prog.fnStatics fn) ++ versionEnv).lookup name = _
  simp [List.lookup_append, hBound]

theorem linked_fns_calloc : linked.fns "calloc" = none := rfl
theorem linked_fns_free : linked.fns "free" = none := rfl
theorem linked_fns_memset : linked.fns "memset" = none := rfl
theorem linked_fns_memcpy : linked.fns "memcpy" = none := rfl
theorem linked_fns_memcmp : linked.fns "memcmp" = none := rfl

mutual
private def stmtNoStatic : CStmt → Bool
  | .decl d => !d.isStatic
  | .decls ds => ds.all (!·.isStatic)
  | .block ss => stmtsNoStatic ss
  | .ifStmt _ t f? => stmtNoStatic t && match f? with | some f => stmtNoStatic f | none => true
  | .whileStmt _ b | .doWhileStmt b _ | .forStmt _ _ _ b | .switchStmt _ b
  | .caseStmt _ b | .defaultStmt b | .labelStmt _ b => stmtNoStatic b
  | _ => true
private def stmtsNoStatic : List CStmt → Bool
  | [] => true
  | s :: ss => stmtNoStatic s && stmtsNoStatic ss
end

private theorem filter_empty_of_all_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.all (!p ·) = true → xs.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.filter_cons, h.1, Bool.false_eq_true, ↓reduceIte]
    exact filter_empty_of_all_not p xs h.2

mutual
private theorem stmtNoStatic_sound : ∀ s : CStmt, stmtNoStatic s = true → collectFnStatics s = []
  | .decl d, h => by
    simp only [stmtNoStatic, Bool.not_eq_true'] at h
    simp [collectFnStatics, h]
  | .decls ds, h => by
    simp only [stmtNoStatic] at h
    rw [collectFnStatics]
    exact filter_empty_of_all_not _ ds h
  | .block ss, h => by
    simp only [stmtNoStatic] at h
    rw [collectFnStatics]
    exact stmtsNoStatic_sound ss h
  | .ifStmt _ t f?, h => by
    cases f? with
    | none =>
      simp only [stmtNoStatic, Bool.and_true] at h
      rw [collectFnStatics, stmtNoStatic_sound t h]; rfl
    | some f =>
      simp only [stmtNoStatic, Bool.and_eq_true] at h
      rw [collectFnStatics, stmtNoStatic_sound t h.1]
      exact stmtNoStatic_sound f h.2
  | .whileStmt _ b, h | .doWhileStmt b _, h | .forStmt _ _ _ b, h | .switchStmt _ b, h
  | .caseStmt _ b, h | .defaultStmt b, h | .labelStmt _ b, h => by
    simp only [stmtNoStatic] at h
    rw [collectFnStatics]
    exact stmtNoStatic_sound b h
  | .nop, _ | .expr _, _ | .breakStmt, _ | .continueStmt, _ | .gotoStmt _, _ | .returnStmt _, _
  | .fallthrough, _ | .asmStmt _ _ _ _, _ => by
    simp [collectFnStatics]

private theorem stmtsNoStatic_sound : ∀ ss : List CStmt, stmtsNoStatic ss = true → ss.flatMap collectFnStatics = []
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsNoStatic, Bool.and_eq_true] at h
    simp [List.flatMap_cons, stmtNoStatic_sound s h.1, stmtsNoStatic_sound ss h.2]
end

private theorem initStatics_empty_all (sb str : Nat → UInt64) (p0 : Prog) (gEnv : Env) :
    ∀ (fns : List FnDef) (idx ns : Nat) (m : Mem) (acc : List (String × Env)),
      (∀ f ∈ fns, collectFnStatics f.body = []) →
      (∀ k, (acc.lookup k).getD [] = []) →
      ∃ out, initProg.initStatics sb str p0 gEnv idx ns m acc fns = some (out, m) ∧
        ∀ k, (out.lookup k).getD [] = []
  | [], _, _, m, acc, _, hacc => ⟨acc, rfl, hacc⟩
  | f :: rest, idx, ns, m, acc, hall, hacc => by
    have hf : collectFnStatics f.body = [] := hall f (List.Mem.head _)
    have hacc' : ∀ k, (((f.name, []) :: acc).lookup k).getD [] = [] := by
      intro k
      by_cases hkf : (k == f.name) = true
      · simp [List.lookup, hkf]
      · simp only [List.lookup, hkf]; exact hacc k
    obtain ⟨out, hout, hlook⟩ :=
      initStatics_empty_all sb str p0 gEnv rest idx ns m ((f.name, []) :: acc)
        (fun g hg => hall g (List.Mem.tail _ hg)) hacc'
    refine ⟨out, ?_, hlook⟩
    simp only [initProg.initStatics, hf, List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    exact hout

private theorem all_fnStatics_empty :
    ((Linkage.files.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none).all
      (fun f => stmtNoStatic f.body) = true := by decide

private theorem baseProg_globals_eq : baseProg.globals = [
  (Linkage.static_, versionTU_global_version),
  (Linkage.static_, memTU_global_mem_default),
  (Linkage.static_, bufTU_global_inibuf),
  (Linkage.export_, sessionTU_global_nghttp2_stream_root),
  (Linkage.export_, sessionTU_global_nghttp2_enable_strict_preface),
  (Linkage.static_, sessionTU_global_static_in),
  (Linkage.export_, helperTU_global_nghttp2_downcase_tbl),
  (Linkage.static_, helperTU_global_VALID_HD_NAME_CHARS),
  (Linkage.static_, helperTU_global_VALID_HD_VALUE_CHARS),
  (Linkage.static_, helperTU_global_VALID_METHOD_CHARS),
  (Linkage.static_, helperTU_global_VALID_PATH_CHARS),
  (Linkage.static_, helperTU_global_VALID_AUTHORITY_CHARS),
  (Linkage.static_, httpAuthority)
] := rfl

private theorem enum_none_default_malloc : enumConst? baseProg.tags "default_malloc" = none := by
  rw [LayoutFast.enumConst_eq_aux]; decide
private theorem enum_none_default_free : enumConst? baseProg.tags "default_free" = none := by
  rw [LayoutFast.enumConst_eq_aux]; decide
private theorem enum_none_default_calloc : enumConst? baseProg.tags "default_calloc" = none := by
  rw [LayoutFast.enumConst_eq_aux]; decide
private theorem enum_none_default_realloc : enumConst? baseProg.tags "default_realloc" = none := by
  rw [LayoutFast.enumConst_eq_aux]; decide

private theorem helperTableOk_of_eq {m1 m2 : Mem} {bid : BlockId}
    (heq : m2.blocks bid = m1.blocks bid) (hok : HelperTableOk m1 bid) : HelperTableOk m2 bid := by
  obtain ⟨blk, hb, hrest⟩ := hok
  exact ⟨blk, heq.trans hb, hrest⟩

private theorem initGlobs_helperTables_exists (gb str : Nat → UInt64) (m : Mem) (hnb : m.nextBlock = 9) :
    ∃ m', initProg.initGlobs gb str baseProg 6 2 siEnv5 m [
      (Linkage.export_, helperTU_global_nghttp2_downcase_tbl),
      (Linkage.static_, helperTU_global_VALID_HD_NAME_CHARS),
      (Linkage.static_, helperTU_global_VALID_HD_VALUE_CHARS),
      (Linkage.static_, helperTU_global_VALID_METHOD_CHARS),
      (Linkage.static_, helperTU_global_VALID_PATH_CHARS),
      (Linkage.static_, helperTU_global_VALID_AUTHORITY_CHARS),
      (Linkage.static_, httpAuthority)
    ] = some (versionEnv, m', 2) ∧
    (∀ b < 9, m'.blocks b = m.blocks b) ∧
    HelperTableOk m' 9 ∧ HelperTableOk m' 10 ∧ HelperTableOk m' 11 ∧
    HelperTableOk m' 12 ∧ HelperTableOk m' 13 ∧ HelperTableOk m' 14 ∧ HelperTableOk m' 15 := by
  obtain ⟨m9, h1, hn9, hne9, hok9⟩ :=
    allocVarInit_const_u8_256_intSeq (bindTUScope siEnv5 siEnv5 (baseProg.globalFnScope helperTU_global_nghttp2_downcase_tbl.name)) m gb str 6 2 helperTU_global_nghttp2_downcase_tbl .dec
      helperTU_vals_nghttp2_downcase_tbl rfl rfl rfl
  rw [hnb] at h1 hn9 hne9 hok9
  obtain ⟨m10, h2, hn10, hne10, hok10⟩ :=
    allocVarInit_const_u8_256_list (bindTUScope hEnv6 hEnv6 (baseProg.globalFnScope helperTU_global_VALID_HD_NAME_CHARS.name)) m9 gb str 7 2 helperTU_global_VALID_HD_NAME_CHARS
      (initListOf helperTU_global_VALID_HD_NAME_CHARS) rfl rfl (by decide) (by decide)
  rw [hn9] at h2 hn10 hne10 hok10
  obtain ⟨m11, h3, hn11, hne11, hok11⟩ :=
    allocVarInit_const_u8_256_intSeq (bindTUScope hEnv7 hEnv7 (baseProg.globalFnScope helperTU_global_VALID_HD_VALUE_CHARS.name)) m10 gb str 8 2 helperTU_global_VALID_HD_VALUE_CHARS .dec
      helperTU_vals_VALID_HD_VALUE_CHARS rfl rfl rfl
  rw [hn10] at h3 hn11 hne11 hok11
  obtain ⟨m12, h4, hn12, hne12, hok12⟩ :=
    allocVarInit_const_u8_256_list (bindTUScope hEnv8 hEnv8 (baseProg.globalFnScope helperTU_global_VALID_METHOD_CHARS.name)) m11 gb str 9 2 helperTU_global_VALID_METHOD_CHARS
      (initListOf helperTU_global_VALID_METHOD_CHARS) rfl rfl (by decide) (by decide)
  rw [hn11] at h4 hn12 hne12 hok12
  obtain ⟨m13, h5, hn13, hne13, hok13⟩ :=
    allocVarInit_const_u8_256_intSeq (bindTUScope hEnv9 hEnv9 (baseProg.globalFnScope helperTU_global_VALID_PATH_CHARS.name)) m12 gb str 10 2 helperTU_global_VALID_PATH_CHARS .dec
      helperTU_vals_VALID_PATH_CHARS rfl rfl rfl
  rw [hn12] at h5 hn13 hne13 hok13
  obtain ⟨m14, h6, hn14, hne14, hok14⟩ :=
    allocVarInit_const_u8_256_list (bindTUScope hEnv10 hEnv10 (baseProg.globalFnScope helperTU_global_VALID_AUTHORITY_CHARS.name)) m13 gb str 11 2 helperTU_global_VALID_AUTHORITY_CHARS
      (initListOf helperTU_global_VALID_AUTHORITY_CHARS) rfl rfl (by decide) (by decide)
  rw [hn13] at h6 hn14 hne14 hok14
  let scopeEnv := bindTUScope helperEnv helperEnv (baseProg.globalFnScope httpAuthority.name)
  obtain ⟨m15, h7, _, hne15, hok15⟩ :=
    allocVarInit_const_u8_256_list scopeEnv m14 gb str 12 2 httpAuthority
      (initListOf httpAuthority) rfl rfl (by decide) (by decide)
  rw [hn14] at h7 hne15 hok15
  refine ⟨m15, ?_, fun b hb => (hne15 b (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (by decide)))).trans ?_, ?_, ?_, ?_, ?_, ?_, ?_, hok15⟩
  · unfold initProg.initGlobs; dsimp only [bind, Option.bind]
    rw [show (siEnv5.lookup helperTU_global_nghttp2_downcase_tbl.name).isSome = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, h1]
    rw [show (helperTU_global_nghttp2_downcase_tbl.name, 9, constU8Arr256Ty) :: siEnv5 = hEnv6 from rfl]
    unfold initProg.initGlobs; dsimp only [bind, Option.bind]
    rw [show (hEnv6.lookup helperTU_global_VALID_HD_NAME_CHARS.name).isSome = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, h2]
    rw [show (helperTU_global_VALID_HD_NAME_CHARS.name, 10, constU8Arr256Ty) :: hEnv6 = hEnv7 from rfl]
    unfold initProg.initGlobs; dsimp only [bind, Option.bind]
    rw [show (hEnv7.lookup helperTU_global_VALID_HD_VALUE_CHARS.name).isSome = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, h3]
    rw [show (helperTU_global_VALID_HD_VALUE_CHARS.name, 11, constU8Arr256Ty) :: hEnv7 = hEnv8 from rfl]
    unfold initProg.initGlobs; dsimp only [bind, Option.bind]
    rw [show (hEnv8.lookup helperTU_global_VALID_METHOD_CHARS.name).isSome = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, h4]
    rw [show (helperTU_global_VALID_METHOD_CHARS.name, 12, constU8Arr256Ty) :: hEnv8 = hEnv9 from rfl]
    unfold initProg.initGlobs; dsimp only [bind, Option.bind]
    rw [show (hEnv9.lookup helperTU_global_VALID_PATH_CHARS.name).isSome = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, h5]
    rw [show (helperTU_global_VALID_PATH_CHARS.name, 13, constU8Arr256Ty) :: hEnv9 = hEnv10 from rfl]
    unfold initProg.initGlobs; dsimp only [bind, Option.bind]
    rw [show (hEnv10.lookup helperTU_global_VALID_AUTHORITY_CHARS.name).isSome = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, h6]
    rw [show (helperTU_global_VALID_AUTHORITY_CHARS.name, 14, constU8Arr256Ty) :: hEnv10 = helperEnv from rfl]
    unfold initProg.initGlobs; dsimp only [bind, Option.bind]
    rw [show (helperEnv.lookup httpAuthority.name).isSome = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [scopeEnv] at h7
    rw [h7]; rfl
  · exact (hne14 b (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (by decide)))).trans <|
      (hne13 b (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (by decide)))).trans <|
      (hne12 b (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (by decide)))).trans <|
      (hne11 b (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (by decide)))).trans <|
      (hne10 b (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (by decide)))).trans
      (hne9 b (Nat.ne_of_lt hb))
  · apply helperTableOk_of_eq (hne15 9 (by decide))
    exact helperTableOk_of_eq ((hne14 9 (by decide)).trans <| (hne13 9 (by decide)).trans <|
      (hne12 9 (by decide)).trans <| (hne11 9 (by decide)).trans (hne10 9 (by decide))) hok9
  · apply helperTableOk_of_eq (hne15 10 (by decide))
    exact helperTableOk_of_eq ((hne14 10 (by decide)).trans <| (hne13 10 (by decide)).trans <|
      (hne12 10 (by decide)).trans (hne11 10 (by decide))) hok10
  · apply helperTableOk_of_eq (hne15 11 (by decide))
    exact helperTableOk_of_eq ((hne14 11 (by decide)).trans <| (hne13 11 (by decide)).trans
      (hne12 11 (by decide))) hok11
  · apply helperTableOk_of_eq (hne15 12 (by decide))
    exact helperTableOk_of_eq ((hne14 12 (by decide)).trans (hne13 12 (by decide))) hok12
  · apply helperTableOk_of_eq (hne15 13 (by decide))
    exact helperTableOk_of_eq (hne14 13 (by decide)) hok13
  · exact helperTableOk_of_eq (hne15 14 (by decide)) hok14

private theorem init_spec (gb sb str : Nat → UInt64) (eb : UInt64) :
    (∀ (he : eb.toNat % 4 = 0) (hg0 : (gb 0).toNat % 8 = 0) (hg1 : (gb 1).toNat % 8 = 0)
       (hg3 : (gb 3).toNat % 8 = 0) (hg4 : (gb 4).toNat % 4 = 0),
       ∃ m0, initProg Nghttp2.contractedFiles gb sb str eb = some (linked, versionEnv, m0, {errnoBlk := 0}) ∧
         (∀ b < 9, m0.blocks b = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks b) ∧
         HelperTableOk m0 9 ∧ HelperTableOk m0 10 ∧ HelperTableOk m0 11 ∧
         HelperTableOk m0 12 ∧ HelperTableOk m0 13 ∧ HelperTableOk m0 14 ∧ HelperTableOk m0 15) ∧
    (¬ (eb.toNat % 4 = 0 ∧ (gb 0).toNat % 8 = 0 ∧ (gb 1).toNat % 8 = 0 ∧
        (gb 3).toNat % 8 = 0 ∧ (gb 4).toNat % 4 = 0) →
      initProg Nghttp2.contractedFiles gb sb str eb = none) := by
  have hmain :
      if he : eb.toNat % 4 = 0 then
        if hg0 : (gb 0).toNat % 8 = 0 then
          if hg1 : (gb 1).toNat % 8 = 0 then
            if hg3 : (gb 3).toNat % 8 = 0 then
              if hg4 : (gb 4).toNat % 4 = 0 then
                ∃ m0, initProg Nghttp2.contractedFiles gb sb str eb = some (linked, versionEnv, m0, {errnoBlk := 0}) ∧
                  (∀ b < 9, m0.blocks b = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks b) ∧
                  HelperTableOk m0 9 ∧ HelperTableOk m0 10 ∧ HelperTableOk m0 11 ∧
                  HelperTableOk m0 12 ∧ HelperTableOk m0 13 ∧ HelperTableOk m0 14 ∧ HelperTableOk m0 15
              else initProg Nghttp2.contractedFiles gb sb str eb = none
            else initProg Nghttp2.contractedFiles gb sb str eb = none
          else initProg Nghttp2.contractedFiles gb sb str eb = none
        else initProg Nghttp2.contractedFiles gb sb str eb = none
      else initProg Nghttp2.contractedFiles gb sb str eb = none := by
    by_cases he : eb.toNat % 4 = 0
    · simp only [he, ↓reduceDIte]
      have herr : allocChecked Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) = some (0, errnoMem eb he) := by
        unfold allocChecked
        rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left he]; rfl
      have hinit_unfold : initProg Nghttp2.contractedFiles gb sb str eb =
          (initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals).bind
            (fun (gEnv, m1, ns1) =>
              (initProg.initStatics sb str baseProg gEnv 0 ns1 m1 []
                ((Linkage.files.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none)).bind
                (fun (fnStaticsList, m2) =>
                  some ({ baseProg with globalEnv := gEnv, fnStatics := fun fn => (fnStaticsList.lookup fn).getD [] ++ bindTUScope gEnv [] (baseProg.fnStatics fn) },
                        gEnv, m2, { errnoBlk := 0 }))) := by
        unfold initProg; rw [Linkage.files_checked, Linkage.prog_checked]; dsimp only; rw [herr]; rfl
      suffices hglobs :
          if hg0 : (gb 0).toNat % 8 = 0 then
            if hg1 : (gb 1).toNat % 8 = 0 then
              if hg3 : (gb 3).toNat % 8 = 0 then
                if hg4 : (gb 4).toNat % 4 = 0 then
                  ∃ m0, initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals =
                      some (versionEnv, m0, 2) ∧
                    (∀ b < 9, m0.blocks b = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks b) ∧
                    HelperTableOk m0 9 ∧ HelperTableOk m0 10 ∧ HelperTableOk m0 11 ∧
                    HelperTableOk m0 12 ∧ HelperTableOk m0 13 ∧ HelperTableOk m0 14 ∧ HelperTableOk m0 15
                else initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals = none
              else initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals = none
            else initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals = none
          else initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals = none by
        split <;> rename_i hg0
        · simp only [hg0, ↓reduceDIte] at hglobs
          split <;> rename_i hg1
          · simp only [hg1, ↓reduceDIte] at hglobs
            split <;> rename_i hg3
            · simp only [hg3, ↓reduceDIte] at hglobs
              split <;> rename_i hg4
              · simp only [hg4, ↓reduceDIte] at hglobs
                obtain ⟨m0, hm0, hlt, ht9, ht10, ht11, ht12, ht13, ht14, ht15⟩ := hglobs
                refine ⟨m0, ?_, hlt, ht9, ht10, ht11, ht12, ht13, ht14, ht15⟩
                rw [hinit_unfold, hm0, Option.bind_some]
                have hallEmpty : ∀ f ∈ ((Linkage.files.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none),
                    collectFnStatics f.body = [] :=
                  fun f hf => stmtNoStatic_sound f.body (List.all_eq_true.mp all_fnStatics_empty f hf)
                obtain ⟨out, hout, hlook⟩ := initStatics_empty_all sb str baseProg versionEnv _ 0 2 m0 [] hallEmpty (fun _ => rfl)
                dsimp only
                erw [hout]
                simp only [Option.bind_some, linked, baseProg, Option.some.injEq, Prod.mk.injEq, and_true]
                congr 1; funext fn; rw [hlook, List.nil_append]
              · simp only [hg4, ↓reduceDIte] at hglobs; rw [hinit_unfold, hglobs]; rfl
            · simp only [hg3, ↓reduceDIte] at hglobs; rw [hinit_unfold, hglobs]; rfl
          · simp only [hg1, ↓reduceDIte] at hglobs; rw [hinit_unfold, hglobs]; rfl
        · simp only [hg0, ↓reduceDIte] at hglobs; rw [hinit_unfold, hglobs]; rfl
      let allocGlobal (e : Env) (m : Mem) (i n : Nat) (d : VarDecl) :=
        allocVarInit baseProg (bindTUScope e e (baseProg.globalFnScope d.name)) m gb str i n d
      have hstep6 : initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals =
        (allocGlobal [("errno", 0, .int .i32)] (errnoMem eb he) 0 0 versionTU_global_version).bind fun (b0, ty0, m0, ns0) =>
        (allocGlobal ((versionTU_global_version.name, b0, ty0) :: [("errno", 0, .int .i32)]) m0 1 ns0 memTU_global_mem_default).bind fun (b1, ty1, m1, ns1) =>
        (allocGlobal ((memTU_global_mem_default.name, b1, ty1) :: (versionTU_global_version.name, b0, ty0) :: [("errno", 0, .int .i32)]) m1 2 ns1 bufTU_global_inibuf).bind fun (b2, ty2, m2, ns2) =>
        (allocGlobal ((bufTU_global_inibuf.name, b2, ty2) :: (memTU_global_mem_default.name, b1, ty1) :: (versionTU_global_version.name, b0, ty0) :: [("errno", 0, .int .i32)]) m2 3 ns2 sessionTU_global_nghttp2_stream_root).bind fun (b3, ty3, m3, ns3) =>
        (allocGlobal ((sessionTU_global_nghttp2_stream_root.name, b3, ty3) :: (bufTU_global_inibuf.name, b2, ty2) :: (memTU_global_mem_default.name, b1, ty1) :: (versionTU_global_version.name, b0, ty0) :: [("errno", 0, .int .i32)]) m3 4 ns3 sessionTU_global_nghttp2_enable_strict_preface).bind fun (b4, ty4, m4, ns4) =>
        (allocGlobal ((sessionTU_global_nghttp2_enable_strict_preface.name, b4, ty4) :: (sessionTU_global_nghttp2_stream_root.name, b3, ty3) :: (bufTU_global_inibuf.name, b2, ty2) :: (memTU_global_mem_default.name, b1, ty1) :: (versionTU_global_version.name, b0, ty0) :: [("errno", 0, .int .i32)]) m4 5 ns4 sessionTU_global_static_in).bind fun (b5, ty5, m5, ns5) =>
        initProg.initGlobs gb str baseProg 6 ns5
          ((sessionTU_global_static_in.name, b5, ty5) :: (sessionTU_global_nghttp2_enable_strict_preface.name, b4, ty4) :: (sessionTU_global_nghttp2_stream_root.name, b3, ty3) :: (bufTU_global_inibuf.name, b2, ty2) :: (memTU_global_mem_default.name, b1, ty1) :: (versionTU_global_version.name, b0, ty0) :: [("errno", 0, .int .i32)])
          m5 [
            (Linkage.export_, helperTU_global_nghttp2_downcase_tbl),
            (Linkage.static_, helperTU_global_VALID_HD_NAME_CHARS),
            (Linkage.static_, helperTU_global_VALID_HD_VALUE_CHARS),
            (Linkage.static_, helperTU_global_VALID_METHOD_CHARS),
            (Linkage.static_, helperTU_global_VALID_PATH_CHARS),
            (Linkage.static_, helperTU_global_VALID_AUTHORITY_CHARS),
            (Linkage.static_, httpAuthority)
          ] := by rw [baseProg_globals_eq]; rfl
      rw [hstep6]
      dsimp only [allocGlobal]
      have hVerScope : baseProg.globalFnScope versionTU_global_version.name = [] := rfl
      have hMemScope : baseProg.globalFnScope memTU_global_mem_default.name = [] := rfl
      simp only [hVerScope, hMemScope, bindTUScope.eq_1]
      -- 1. version (block 1, strings 2, 3)
      by_cases hg0 : (gb 0).toNat % 8 = 0
      · simp only [hg0, ↓reduceDIte]
        let m := objectMem (errnoMem eb he) (gb 0) hg0
        let m1 := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
        let m2 := (m1.writeBytes 1 4 (Mem.encodeInt .i32 0x01475a)).get (by rfl)
        let m3 := versionStrMem m2 (str 0)
        let m4 := (m3.writeBytes 1 8 (Mem.encodePtr 2 0)).get (by rfl)
        let m5 := protoStrMem m4 (str 1)
        have age : writeVal m 1 0 (.int .i32) (.int .i32 1) = some m1 := by
          change ((guard (decide ((gb 0).toNat % 4 == 0)) : Option Unit) >>= _) = _
          simp [show (gb 0).toNat % 4 = 0 by omega] <;> rfl
        have num : writeVal m1 1 4 (.int .i32) (.int .i32 0x01475a) = some m2 := by
          change ((guard (decide (((gb 0).toNat + 4) % 4 == 0)) : Option Unit) >>= _) = _
          simp [show ((gb 0).toNat + 4) % 4 = 0 by omega] <;> rfl
        have litVer : evalConstExpr baseProg [("errno", 0, .int .i32)] m2 str 0 (.strLit "1.71.90") =
            some (.ptr 2 0, .ptr (.const_ (.int .i8)), m3, 1) := by
          unfold evalConstExpr
          conv =>
            lhs; arg 1
            change (if _h : (str 0).toNat % 1 = 0 then some (2, versionStrMem m2 (str 0)) else none)
            rw [dite_eq_left (Nat.mod_one _)]
          rfl
        have ptrVer : writeVal m3 1 8 (.ptr (.const_ (.int .i8))) (.ptr 2 0) = some m4 := by
          change ((guard (decide (((gb 0).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
          simp [show ((gb 0).toNat + 8) % 8 = 0 by omega] <;> rfl
        have litProto : evalConstExpr baseProg [("errno", 0, .int .i32)] m4 str 1 (.strLit "h2") =
            some (.ptr 3 0, .ptr (.const_ (.int .i8)), m5, 2) := by
          unfold evalConstExpr
          conv =>
            lhs; arg 1
            change (if _h : (str 1).toNat % 1 = 0 then some (3, protoStrMem m4 (str 1)) else none)
            rw [dite_eq_left (Nat.mod_one _)]
          rfl
        have ptrProto : writeVal m5 1 16 (.ptr (.const_ (.int .i8))) (.ptr 3 0) =
            some (versionMem eb (gb 0) (str 0) (str 1) he hg0) := by
          change ((guard (decide (((gb 0).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
          simp [show ((gb 0).toNat + 16) % 8 = 0 by omega] <;> rfl
        have hwriteVer : writeInitVal baseProg [("errno", 0, .int .i32)] m str 1 0 versionTy
            versionInit 0 = some (versionMem eb (gb 0) (str 0) (str 1) he hg0, 2) := by
          change writeInitVal _ _ _ _ _ _ _ (.list _) _ = _
          rw [writeInitVal.eq_6 _ _ _ _ _ _ versionTy _ _ "nghttp2_info" rfl, baseProg_tags_info]
          simp only [writeInitFields, nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux,
            alignUp, IntKind.align, IntKind.bytes, IntKind.bits, bind, Option.bind]
          simp only [show max 1 (32 / 8) = 4 from rfl, show max 1 8 = 8 from rfl,
            show (32 : Nat) / 8 = 4 from rfl]
          simp only [writeInitVal.eq_def, CTy.unqual, evalConstExpr.eq_2, CTy.stripConst,
            bind, Option.bind, Option.map]
          rw (config := {transparency := .all}) [age]; dsimp only
          rw (config := {transparency := .all}) [num]; dsimp only
          rw [litVer]; dsimp only
          rw (config := {transparency := .all}) [ptrVer]; dsimp only
          rw [litProto]; dsimp only
          rw (config := {transparency := .all}) [ptrProto]
        have hallocVer : allocVarInit baseProg [("errno", 0, .int .i32)]
            (errnoMem eb he) gb str 0 0 versionTU_global_version =
            some (1, versionTy, versionMem eb (gb 0) (str 0) (str 1) he hg0, 2) := by
          unfold allocVarInit
          conv =>
            lhs; dsimp only; arg 1
            rw [object_size, object_align]
            change (if h : (gb 0).toNat % 8 = 0 then some (1, objectMem (errnoMem eb he) (gb 0) h) else none)
            rw [dite_eq_left hg0]
          dsimp only [bind, Option.bind]
          change (writeInitVal baseProg [("errno", 0, .int .i32)] m str 1 0 versionTy versionInit 0 >>= _) = _
          rw [hwriteVer]; rfl
        rw [hallocVer, Option.bind_some]
        -- 2. mem_default (block 4)
        by_cases hg1 : (gb 1).toNat % 8 = 0
        · simp only [hg1, ↓reduceDIte]
          let mm0 := memDefaultObjMem (versionMem eb (gb 0) (str 0) (str 1) he hg0) (gb 1) hg1
          let mm1 := (mm0.writeBytes 4 0 Mem.encodeNull).get (by rfl)
          let mm2 := (mm1.writeBytes 4 8 (Mem.encodeFnPtr "default_malloc")).get (by rfl)
          let mm3 := (mm2.writeBytes 4 16 (Mem.encodeFnPtr "default_free")).get (by rfl)
          let mm4 := (mm3.writeBytes 4 24 (Mem.encodeFnPtr "default_calloc")).get (by rfl)
          have hnull : writeVal mm0 4 0 (.ptr .void) (.int .i32 0) = some mm1 := by
            change ((guard (decide ((gb 1).toNat % 8 == 0)) : Option Unit) >>= _) = _
            simp [show (gb 1).toNat % 8 = 0 by omega] <;> rfl
          have hm_fn : writeVal mm1 4 8
              (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [sizeTdInit, .ptr .void] false))
              (.fnPtr "default_malloc") = some mm2 := by
            change ((guard (decide (((gb 1).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
            simp [show ((gb 1).toNat + 8) % 8 = 0 by omega] <;> rfl
          have hf_fn : writeVal mm2 4 16
              (.typedef "nghttp2_free" (.fnPtr .void [.ptr .void, .ptr .void] false))
              (.fnPtr "default_free") = some mm3 := by
            change ((guard (decide (((gb 1).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
            simp [show ((gb 1).toNat + 16) % 8 = 0 by omega] <;> rfl
          have hc_fn : writeVal mm3 4 24
              (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [sizeTdInit, sizeTdInit, .ptr .void] false))
              (.fnPtr "default_calloc") = some mm4 := by
            change ((guard (decide (((gb 1).toNat + 24) % 8 == 0)) : Option Unit) >>= _) = _
            simp [show ((gb 1).toNat + 24) % 8 = 0 by omega] <;> rfl
          have hr_fn : writeVal mm4 4 32
              (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTdInit, .ptr .void] false))
              (.fnPtr "default_realloc") =
              some (memDefaultMem eb (gb 0) (gb 1) (str 0) (str 1) he hg0 hg1) := by
            change ((guard (decide (((gb 1).toNat + 32) % 8 == 0)) : Option Unit) >>= _) = _
            simp [show ((gb 1).toNat + 32) % 8 = 0 by omega] <;> rfl
          have he1 : evalConstExpr baseProg verEnv0 mm1 str 2 (.var "default_malloc") =
              some (.fnPtr "default_malloc", .fnPtr (.ptr .void) [sizeTdInit, .ptr .void] false, mm1, 2) := by
            unfold evalConstExpr; dsimp only [verEnv0, List.lookup]; rw [enum_none_default_malloc]; rfl
          have he2 : evalConstExpr baseProg verEnv0 mm2 str 2 (.var "default_free") =
              some (.fnPtr "default_free", .fnPtr .void [.ptr .void, .ptr .void] false, mm2, 2) := by
            unfold evalConstExpr; dsimp only [verEnv0, List.lookup]; rw [enum_none_default_free]; rfl
          have he3 : evalConstExpr baseProg verEnv0 mm3 str 2 (.var "default_calloc") =
              some (.fnPtr "default_calloc", .fnPtr (.ptr .void) [sizeTdInit, sizeTdInit, .ptr .void] false, mm3, 2) := by
            unfold evalConstExpr; dsimp only [verEnv0, List.lookup]; rw [enum_none_default_calloc]; rfl
          have he4 : evalConstExpr baseProg verEnv0 mm4 str 2 (.var "default_realloc") =
              some (.fnPtr "default_realloc", .fnPtr (.ptr .void) [.ptr .void, sizeTdInit, .ptr .void] false, mm4, 2) := by
            unfold evalConstExpr; dsimp only [verEnv0, List.lookup]; rw [enum_none_default_realloc]; rfl
          have hwriteMem : writeInitVal baseProg verEnv0 mm0 str 4 0 memDefaultTy memDefaultInit 2 =
              some (memDefaultMem eb (gb 0) (gb 1) (str 0) (str 1) he hg0 hg1, 2) := by
            change writeInitVal _ _ _ _ _ _ _ (.list _) _ = _
            rw [writeInitVal.eq_5 _ _ _ _ _ _ memDefaultTy _ _ _ rfl]
            simp only [writeInitFields, nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux,
              alignUp, bind, Option.bind]
            simp only [show max 1 8 = 8 from rfl]
            simp only [writeInitVal.eq_def, evalConstExpr.eq_2, CTy.stripConst,
              bind, Option.bind, Option.map]
            rw (config := {transparency := .all}) [hnull]; dsimp only
            rw [he1]; dsimp only
            rw (config := {transparency := .all}) [hm_fn]; dsimp only
            rw [he2]; dsimp only
            rw (config := {transparency := .all}) [hf_fn]; dsimp only
            rw [he3]; dsimp only
            rw (config := {transparency := .all}) [hc_fn]; dsimp only
            rw [he4]; dsimp only
            rw (config := {transparency := .all}) [hr_fn]
          have hallocMem : allocVarInit baseProg verEnv0 (versionMem eb (gb 0) (str 0) (str 1) he hg0)
              gb str 1 2 memTU_global_mem_default =
              some (4, memDefaultTy, memDefaultMem eb (gb 0) (gb 1) (str 0) (str 1) he hg0 hg1, 2) := by
            unfold allocVarInit
            conv =>
              lhs; dsimp only; arg 1
              rw [mem_object_size, mem_object_align]
              change (if h : (gb 1).toNat % 8 = 0 then some (4, memDefaultObjMem (versionMem eb (gb 0) (str 0) (str 1) he hg0) (gb 1) h) else none)
              rw [dite_eq_left hg1]
            dsimp only [bind, Option.bind]
            change (writeInitVal baseProg verEnv0 mm0 str 4 0 memDefaultTy memDefaultInit 2 >>= _) = _
            rw [hwriteMem]; rfl
          rw [show (versionTU_global_version.name, 1, versionTy) :: [("errno", 0, .int .i32)] = verEnv0 from rfl,
            hallocMem, Option.bind_some]
          -- 3. inibuf (block 5, .ro)
          have hallocIni : allocVarInit baseProg (bindTUScope memEnv1 memEnv1 (baseProg.globalFnScope bufTU_global_inibuf.name)) (memDefaultMem eb (gb 0) (gb 1) (str 0) (str 1) he hg0 hg1)
              gb str 2 2 bufTU_global_inibuf =
              some (5, inibufTy, inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) (str 1) he hg0 hg1, 2) := by
            unfold allocVarInit; dsimp only
            rw [inibuf_object_size, inibuf_object_align]
            conv =>
              lhs; arg 1
              change (if _h : (gb 2).toNat % 1 = 0 then some (5, inibufRawMem (memDefaultMem eb (gb 0) (gb 1) (str 0) (str 1) he hg0 hg1) (gb 2)) else none)
              rw [dite_eq_left (Nat.mod_one _)]
            rfl
          rw [show (memTU_global_mem_default.name, 4, memDefaultTy) :: verEnv0 = memEnv1 from rfl,
            hallocIni, Option.bind_some]
          -- 4. nghttp2_stream_root (block 6)
          by_cases hg3 : (gb 3).toNat % 8 = 0
          · simp only [hg3, ↓reduceDIte]
            have hallocSR : allocVarInit baseProg (bindTUScope bufEnv2 bufEnv2 (baseProg.globalFnScope sessionTU_global_nghttp2_stream_root.name)) (inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) (str 1) he hg0 hg1)
                gb str 3 2 sessionTU_global_nghttp2_stream_root =
                some (6, streamRootTy, streamRootMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) (str 1) he hg0 hg1 hg3, 2) := by
              unfold allocVarInit; dsimp only
              rw [stream_root_size, stream_root_align]
              conv =>
                lhs; arg 1
                change (if h : (gb 3).toNat % 8 = 0 then some (6, streamRootMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) (str 1) he hg0 hg1 h) else none)
                rw [dite_eq_left hg3]
              rfl
            rw [show (bufTU_global_inibuf.name, 5, inibufTy) :: memEnv1 = bufEnv2 from rfl,
              hallocSR, Option.bind_some]
            -- 5. nghttp2_enable_strict_preface (block 7)
            by_cases hg4 : (gb 4).toNat % 4 = 0
            · simp only [hg4, ↓reduceDIte]
              let msp0 := strictPrefaceRawMem (streamRootMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) (str 1) he hg0 hg1 hg3) (gb 4) hg4
              have hwriteSP : writeVal msp0 7 0 (.int .i32) (.int .i32 1) =
                  some (strictPrefaceMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (str 0) (str 1) he hg0 hg1 hg3 hg4) := by
                change ((guard (decide ((gb 4).toNat % 4 == 0)) : Option Unit) >>= _) = _
                simp [show (gb 4).toNat % 4 = 0 by omega] <;> rfl
              have hallocSP : allocVarInit baseProg (bindTUScope srEnv3 srEnv3 (baseProg.globalFnScope sessionTU_global_nghttp2_enable_strict_preface.name)) (streamRootMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) (str 1) he hg0 hg1 hg3)
                  gb str 4 2 sessionTU_global_nghttp2_enable_strict_preface =
                  some (7, .int .i32, strictPrefaceMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (str 0) (str 1) he hg0 hg1 hg3 hg4, 2) := by
                unfold allocVarInit
                conv =>
                  lhs; dsimp only; arg 1
                  rw [strict_preface_size, strict_preface_align]
                  change (if h : (gb 4).toNat % 4 = 0 then some (7, strictPrefaceRawMem (streamRootMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) (str 1) he hg0 hg1 hg3) (gb 4) h) else none)
                  rw [dite_eq_left hg4]
                dsimp only [bind, Option.bind, sessionTU_global_nghttp2_enable_strict_preface, resolveDeclTy]
                have hwiSP : writeInitVal baseProg (bindTUScope srEnv3 srEnv3 (baseProg.globalFnScope sessionTU_global_nghttp2_enable_strict_preface.name)) msp0 str 7 0 (.int .i32) (.expr (.lit 1)) 2 =
                    some (strictPrefaceMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (str 0) (str 1) he hg0 hg1 hg3 hg4, 2) := by
                  unfold writeInitVal
                  simp only [evalConstExpr, CTy.stripConst, bind, Option.bind, Option.map]
                  rw (config := {transparency := .all}) [hwriteSP]
                dsimp only [sessionTU_global_nghttp2_enable_strict_preface] at hwiSP
                rw [hwiSP]; rfl
              rw [show (sessionTU_global_nghttp2_stream_root.name, 6, streamRootTy) :: bufEnv2 = srEnv3 from rfl,
                hallocSP, Option.bind_some]
              -- 6. static_in (block 8, .ro)
              have hallocSI : allocVarInit baseProg (bindTUScope spEnv4 spEnv4 (baseProg.globalFnScope sessionTU_global_static_in.name)) (strictPrefaceMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (str 0) (str 1) he hg0 hg1 hg3 hg4)
                  gb str 5 2 sessionTU_global_static_in =
                  some (8, staticInTy, staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4, 2) := by
                unfold allocVarInit; dsimp only
                rw [static_in_size, static_in_align]
                let msi0 := staticInRawMem (strictPrefaceMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (str 0) (str 1) he hg0 hg1 hg3 hg4) (gb 5)
                conv =>
                  lhs; arg 1
                  change (if _h : (gb 5).toNat % 1 = 0 then some (8, msi0) else none)
                  rw [dite_eq_left (Nat.mod_one _)]
                have hwiSI : writeInitVal baseProg (bindTUScope spEnv4 spEnv4 (baseProg.globalFnScope sessionTU_global_static_in.name)) msi0 str 8 0 staticInTy (.intSeq .dec sessionTU_vals_static_in) 2 =
                    (msi0.writeBytes 8 0 [.byte 0]).map (·, 2) := by
                  unfold writeInitVal
                  dsimp only [staticInTy, sessionTU_global_static_in, CTy.unqual, CTy.arrayLeafIntKind?]
                  rw [show (sessionTU_vals_static_in.toList.flatMap fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)) = [.byte 0] from rfl]
                dsimp only [bind, Option.bind]
                rw [show sessionTU_global_static_in.init? = some (.intSeq .dec sessionTU_vals_static_in) from rfl]
                dsimp only
                erw [hwiSI]; rfl
              rw [show (sessionTU_global_nghttp2_enable_strict_preface.name, 7, .int .i32) :: srEnv3 = spEnv4 from rfl,
                hallocSI, Option.bind_some]
              rw [show (sessionTU_global_static_in.name, 8, staticInTy) :: spEnv4 = siEnv5 from rfl]
              exact initGlobs_helperTables_exists gb str _ rfl
            · simp only [hg4, ↓reduceDIte]
              have hnone : allocVarInit baseProg (bindTUScope srEnv3 srEnv3 (baseProg.globalFnScope sessionTU_global_nghttp2_enable_strict_preface.name)) (streamRootMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) (str 1) he hg0 hg1 hg3)
                  gb str 4 2 sessionTU_global_nghttp2_enable_strict_preface = none := by
                unfold allocVarInit; dsimp only; rw [strict_preface_size, strict_preface_align]
                conv => lhs; arg 1; change (if h : (gb 4).toNat % 4 = 0 then some (7, strictPrefaceRawMem (streamRootMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) (str 1) he hg0 hg1 hg3) (gb 4) h) else none)
                simp [hg4]
              rw [show (sessionTU_global_nghttp2_stream_root.name, 6, streamRootTy) :: bufEnv2 = srEnv3 from rfl, hnone]; rfl
          · simp only [hg3, ↓reduceDIte]
            have hnone : allocVarInit baseProg (bindTUScope bufEnv2 bufEnv2 (baseProg.globalFnScope sessionTU_global_nghttp2_stream_root.name)) (inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) (str 1) he hg0 hg1)
                gb str 3 2 sessionTU_global_nghttp2_stream_root = none := by
              unfold allocVarInit; dsimp only; rw [stream_root_size, stream_root_align]
              conv => lhs; arg 1; change (if h : (gb 3).toNat % 8 = 0 then some (6, streamRootMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) (str 1) he hg0 hg1 h) else none)
              simp [hg3]
            rw [show (bufTU_global_inibuf.name, 5, inibufTy) :: memEnv1 = bufEnv2 from rfl, hnone]; rfl
        · simp only [hg1, ↓reduceDIte]
          have hnone : allocVarInit baseProg verEnv0 (versionMem eb (gb 0) (str 0) (str 1) he hg0)
              gb str 1 2 memTU_global_mem_default = none := by
            unfold allocVarInit; dsimp only; rw [mem_object_size, mem_object_align]
            conv => lhs; arg 1; change (if h : (gb 1).toNat % 8 = 0 then some (4, memDefaultObjMem (versionMem eb (gb 0) (str 0) (str 1) he hg0) (gb 1) h) else none)
            simp [hg1]
          rw [show (versionTU_global_version.name, 1, versionTy) :: [("errno", 0, .int .i32)] = verEnv0 from rfl, hnone]; rfl
      · simp only [hg0, ↓reduceDIte]
        have hnone : allocVarInit baseProg [("errno", 0, .int .i32)]
            (errnoMem eb he) gb str 0 0 versionTU_global_version = none := by
          unfold allocVarInit; dsimp only; rw [object_size, object_align]
          conv => lhs; arg 1; change (if h : (gb 0).toNat % 8 = 0 then some (1, objectMem (errnoMem eb he) (gb 0) h) else none)
          simp [hg0]
        rw [hnone]; rfl
    · simp only [he, ↓reduceDIte]
      unfold initProg allocChecked
      rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_right he]; rfl
  refine ⟨fun he hg0 hg1 hg3 hg4 => ?_, fun hnot => ?_⟩
  · simpa only [he, hg0, hg1, hg3, hg4, ↓reduceDIte] using hmain
  · by_cases he : eb.toNat % 4 = 0
    · by_cases hg0 : (gb 0).toNat % 8 = 0
      · by_cases hg1 : (gb 1).toNat % 8 = 0
        · by_cases hg3 : (gb 3).toNat % 8 = 0
          · by_cases hg4 : (gb 4).toNat % 4 = 0
            · exact absurd ⟨he, hg0, hg1, hg3, hg4⟩ hnot
            · simpa only [he, hg0, hg1, hg3, hg4, ↓reduceDIte] using hmain
          · simpa only [he, hg0, hg1, hg3, ↓reduceDIte] using hmain
        · simpa only [he, hg0, hg1, ↓reduceDIte] using hmain
      · simpa only [he, hg0, ↓reduceDIte] using hmain
    · simpa only [he, ↓reduceDIte] using hmain

private theorem init_some_inv {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    ∃ (he : eb.toNat % 4 = 0) (hg0 : (gb 0).toNat % 8 = 0) (hg1 : (gb 1).toNat % 8 = 0)
      (hg3 : (gb 3).toNat % 8 = 0) (hg4 : (gb 4).toNat % 4 = 0),
      prog = linked ∧ env = versionEnv ∧ os0 = { errnoBlk := 0 } ∧
      (∀ b < 9, m0.blocks b = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks b) ∧
      HelperTableOk m0 9 ∧ HelperTableOk m0 10 ∧ HelperTableOk m0 11 ∧
      HelperTableOk m0 12 ∧ HelperTableOk m0 13 ∧ HelperTableOk m0 14 ∧ HelperTableOk m0 15 := by
  have ⟨hsome, hnone⟩ := init_spec gb sb str eb
  by_cases hcond : eb.toNat % 4 = 0 ∧ (gb 0).toNat % 8 = 0 ∧ (gb 1).toNat % 8 = 0 ∧
      (gb 3).toNat % 8 = 0 ∧ (gb 4).toNat % 4 = 0
  · obtain ⟨he, hg0, hg1, hg3, hg4⟩ := hcond
    obtain ⟨m0', hm0', hlt, ht9, ht10, ht11, ht12, ht13, ht14, ht15⟩ := hsome he hg0 hg1 hg3 hg4
    rw [hm0', Option.some.injEq] at hi
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj hi |>.imp id (fun h => Prod.mk.inj h |>.imp id Prod.mk.inj)
    exact ⟨he, hg0, hg1, hg3, hg4, rfl, rfl, rfl, hlt, ht9, ht10, ht11, ht12, ht13, ht14, ht15⟩
  · rw [hnone hcond] at hi; cases hi

theorem init_exists : ∃ gb sb str eb, (initProg Nghttp2.contractedFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 4096, fun _ => 8192, fun _ => 12288, 16384, ?_⟩
  obtain ⟨m0, hm0, _⟩ := (init_spec (fun _ => 4096) (fun _ => 8192) (fun _ => 12288) 16384).1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hm0]; rfl

theorem init_linked {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog = linked ∧ env = versionEnv ∧ os0 = { errnoBlk := 0 } := by
  obtain ⟨_, _, _, _, _, rfl, rfl, rfl, _⟩ := init_some_inv hi
  exact ⟨rfl, rfl, rfl⟩

/-- Linkage and the readable version fields in a client memory retaining the library blocks. -/
theorem init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "nghttp2_version" = some versionTU_fn_nghttp2_version ∧
    prog.fnProtos "nghttp2_version" = some (versionTU_fn_nghttp2_version.retTy, [.int .i32], false) ∧
    (prog.fnStatics "nghttp2_version" ++ prog.globalEnv).lookup "version" = some (1, versionTy) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m → VersionInfo prog.tags m (.ptr 1 0) := by
  obtain ⟨he, hg0, hg1, hg3, hg4, rfl, rfl, rfl, hlt, _⟩ := init_some_inv hi
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro m kept
  have hb : m.blocks 1 = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks 1 :=
    kept 1 _ (hlt 1 (by decide)) (by decide) rfl
  have hs0 : m.blocks 2 = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks 2 :=
    kept 2 _ (hlt 2 (by decide)) (by decide) rfl
  have hs1 : m.blocks 3 = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks 3 :=
    kept 3 _ (hlt 3 (by decide)) (by decide) rfl
  have layoutAge : fieldLayout? linked.tags (.structTy "nghttp2_info") "age" = some (0, .int .i32) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_info, fields,
      memberBit, CTy.bitWidth?, alignofTy, alignofAux, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  have layoutNum : fieldLayout? linked.tags (.structTy "nghttp2_info") "version_num" = some (4, .int .i32) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_info, fields,
      memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  have layoutStr : fieldLayout? linked.tags (.structTy "nghttp2_info") "version_str" = some (8, .ptr (.const_ (.int .i8))) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_info, fields,
      memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  have layoutProto : fieldLayout? linked.tags (.structTy "nghttp2_info") "proto_str" = some (16, .ptr (.const_ (.int .i8))) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_info, fields,
      memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  unfold VersionInfo
  simp only [readField?, layoutAge, layoutNum, layoutStr, layoutProto, bind, Option.bind]
  refine ⟨?_, ?_, ⟨2, ?_, ?_⟩, ⟨3, ?_, ?_⟩⟩
  · unfold readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide ((gb 0).toNat % 4 == 0)) : Option Unit) >>= _) = _
    simp [show (gb 0).toNat % 4 = 0 by omega] <;> rfl
  · unfold readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 0).toNat + 4) % 4 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 0).toNat + 4) % 4 = 0 by omega] <;> rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 0).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 0).toNat + 8) % 8 = 0 by omega] <;> rfl
  · unfold Mem.readBytes; rw [hs0]; rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 0).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 0).toNat + 16) % 8 = 0 by omega] <;> rfl
  · unfold Mem.readBytes; rw [hs1]; rfl

/-- Linkage and readable fields for `mem_default` (block 4) under `GlobalsKept`. -/
theorem init_mem_default_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fnStatics "nghttp2_mem_default" ++ prog.globalEnv).lookup "mem_default" = some (4, memDefaultTy) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m →
      FieldEq prog.tags m (.ptr 4 0) "nghttp2_mem" "mem_user_data" .null ∧
      FieldEq prog.tags m (.ptr 4 0) "nghttp2_mem" "malloc" (.fnPtr "default_malloc") ∧
      FieldEq prog.tags m (.ptr 4 0) "nghttp2_mem" "free" (.fnPtr "default_free") ∧
      FieldEq prog.tags m (.ptr 4 0) "nghttp2_mem" "calloc" (.fnPtr "default_calloc") ∧
      FieldEq prog.tags m (.ptr 4 0) "nghttp2_mem" "realloc" (.fnPtr "default_realloc") := by
  obtain ⟨he, hg0, hg1, hg3, hg4, rfl, rfl, rfl, hlt, _⟩ := init_some_inv hi
  refine ⟨rfl, ?_⟩
  intro m kept
  have hb4 : m.blocks 4 = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks 4 :=
    kept 4 _ (hlt 4 (by decide)) (by decide) rfl
  have l0 : fieldLayout? linked.tags (.structTy "nghttp2_mem") "mem_user_data" = some (0, .ptr .void) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_mem, memDefaultTy,
      memTU_global_mem_default, memberBit, CTy.bitWidth?, alignofTy, alignofAux, alignUp]; rfl
  have l1 : fieldLayout? linked.tags (.structTy "nghttp2_mem") "malloc" =
      some (8, .typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [sizeTdInit, .ptr .void] false)) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_mem, memDefaultTy,
      memTU_global_mem_default, memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp]; rfl
  have l2 : fieldLayout? linked.tags (.structTy "nghttp2_mem") "free" =
      some (16, .typedef "nghttp2_free" (.fnPtr .void [.ptr .void, .ptr .void] false)) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_mem, memDefaultTy,
      memTU_global_mem_default, memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp]; rfl
  have l3 : fieldLayout? linked.tags (.structTy "nghttp2_mem") "calloc" =
      some (24, .typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [sizeTdInit, sizeTdInit, .ptr .void] false)) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_mem, memDefaultTy,
      memTU_global_mem_default, memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp]; rfl
  have l4 : fieldLayout? linked.tags (.structTy "nghttp2_mem") "realloc" =
      some (32, .typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTdInit, .ptr .void] false)) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_mem, memDefaultTy,
      memTU_global_mem_default, memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold FieldEq readField?
    simp only [l0, bind, Option.bind, readVal, CTy.unqual, Mem.readBytes, hb4]
    change ((guard (decide ((gb 1).toNat % 8 == 0)) : Option Unit) >>= _) = _
    simp [show (gb 1).toNat % 8 = 0 by omega] <;> rfl
  · unfold FieldEq readField?
    simp only [l1, bind, Option.bind, readVal, CTy.unqual, Mem.readBytes, hb4]
    change ((guard (decide (((gb 1).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 8) % 8 = 0 by omega] <;> rfl
  · unfold FieldEq readField?
    simp only [l2, bind, Option.bind, readVal, CTy.unqual, Mem.readBytes, hb4]
    change ((guard (decide (((gb 1).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 16) % 8 = 0 by omega] <;> rfl
  · unfold FieldEq readField?
    simp only [l3, bind, Option.bind, readVal, CTy.unqual, Mem.readBytes, hb4]
    change ((guard (decide (((gb 1).toNat + 24) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 24) % 8 = 0 by omega] <;> rfl
  · unfold FieldEq readField?
    simp only [l4, bind, Option.bind, readVal, CTy.unqual, Mem.readBytes, hb4]
    change ((guard (decide (((gb 1).toNat + 32) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 32) % 8 = 0 by omega] <;> rfl

/-- Linkage and readable fields for `nghttp2_stream_root` (block 6) under `GlobalsKept`. -/
theorem init_stream_root_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (∀ fn, (prog.fnStatics fn ++ prog.globalEnv).lookup "nghttp2_stream_root" = some (6, streamRootTy)) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m →
      FieldInit prog.tags m (.ptr 6 0) "nghttp2_stream" "flags" ∧
      FieldInit prog.tags m (.ptr 6 0) "nghttp2_stream" "shut_flags" ∧
      FieldInit prog.tags m (.ptr 6 0) "nghttp2_stream" "state" := by
  obtain ⟨he, hg0, hg1, hg3, hg4, rfl, rfl, rfl, hlt, _⟩ := init_some_inv hi
  refine ⟨fun fn => (linked_lookup_global fn _ (by decide)).trans rfl, ?_⟩
  intro m kept
  have hb6 : m.blocks 6 = (staticInMem eb (gb 0) (gb 1) (gb 2) (gb 3) (gb 4) (gb 5) (str 0) (str 1) he hg0 hg1 hg3 hg4).blocks 6 :=
    kept 6 _ (hlt 6 (by decide)) (by decide) rfl
  have lFlags : fieldLayout? linked.tags (.structTy "nghttp2_stream") "flags" = some (116, u8TdInit) := by
    rw [LayoutFast.fieldLayout_struct_eq_fast_small streamSmallEnvInit_sub (d := 0) rfl
      (by rw [baseProg_tags_len]; omega) (by decide)]; rfl
  have lShut : fieldLayout? linked.tags (.structTy "nghttp2_stream") "shut_flags" = some (117, u8TdInit) := by
    rw [LayoutFast.fieldLayout_struct_eq_fast_small streamSmallEnvInit_sub (d := 0) rfl
      (by rw [baseProg_tags_len]; omega) (by decide)]; rfl
  have lState : fieldLayout? linked.tags (.structTy "nghttp2_stream") "state" =
      some (0, .typedef "nghttp2_stream_state" (.int .u32)) := by
    rw [LayoutFast.fieldLayout_struct_eq_fast_small streamSmallEnvInit_sub (d := 0) rfl
      (by rw [baseProg_tags_len]; omega) (by decide)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold FieldInit readField?
    simp only [lFlags, bind, Option.bind, readVal, u8TdInit, CTy.unqual, CTy.intKind?, Mem.readBytes, hb6]
    change ((guard (decide (((gb 3).toNat + 116) % 1 == 0)) : Option Unit) >>= _).isSome = true
    simp [Nat.mod_one] <;> rfl
  · unfold FieldInit readField?
    simp only [lShut, bind, Option.bind, readVal, u8TdInit, CTy.unqual, CTy.intKind?, Mem.readBytes, hb6]
    change ((guard (decide (((gb 3).toNat + 117) % 1 == 0)) : Option Unit) >>= _).isSome = true
    simp [Nat.mod_one] <;> rfl
  · unfold FieldInit readField?
    simp only [lState, bind, Option.bind, readVal, CTy.unqual, CTy.intKind?, Mem.readBytes, hb6]
    change ((guard (decide ((gb 3).toNat % 4 == 0)) : Option Unit) >>= _).isSome = true
    simp [show (gb 3).toNat % 4 = 0 by omega] <;> rfl

private theorem helperAuthorityScope : baseProg.fnStatics "nghttp2_check_authority" = Linkage.aliases 21 := rfl

private theorem httpAuthorityScope : baseProg.fnStatics "check_authority" = Linkage.aliases 22 := rfl

/-- Linkage and initialized 256-byte table facts for the helper tables and the HTTP authority table (blocks 9..15). -/
theorem init_helper_table_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (∀ fn, (prog.fnStatics fn ++ prog.globalEnv).lookup "nghttp2_downcase_tbl" = some (9, constU8Arr256Ty)) ∧
    (∀ fn, (prog.fnStatics fn ++ prog.globalEnv).lookup "VALID_HD_NAME_CHARS" = some (10, constU8Arr256Ty)) ∧
    (∀ fn, (prog.fnStatics fn ++ prog.globalEnv).lookup "VALID_HD_VALUE_CHARS" = some (11, constU8Arr256Ty)) ∧
    (∀ fn, (prog.fnStatics fn ++ prog.globalEnv).lookup "VALID_METHOD_CHARS" = some (12, constU8Arr256Ty)) ∧
    (∀ fn, (prog.fnStatics fn ++ prog.globalEnv).lookup "VALID_PATH_CHARS" = some (13, constU8Arr256Ty)) ∧
    ((prog.fnStatics "nghttp2_check_authority" ++ prog.globalEnv).lookup "VALID_AUTHORITY_CHARS" = some (14, constU8Arr256Ty)) ∧
    ((prog.fnStatics "check_authority" ++ prog.globalEnv).lookup "VALID_AUTHORITY_CHARS" = some (15, constU8Arr256Ty)) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m →
      HelperTableOk m 9 ∧ HelperTableOk m 10 ∧ HelperTableOk m 11 ∧
      HelperTableOk m 12 ∧ HelperTableOk m 13 ∧ HelperTableOk m 14 ∧ HelperTableOk m 15 := by
  obtain ⟨_, _, _, _, _, rfl, rfl, rfl, _, ht9, ht10, ht11, ht12, ht13, ht14, ht15⟩ := init_some_inv hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 5 exact fun fn => (linked_lookup_global fn _ (by decide)).trans rfl
  · change (bindTUScope versionEnv [] (baseProg.fnStatics "nghttp2_check_authority") ++ versionEnv).lookup _ = _
    rw [helperAuthorityScope]; rfl
  · change (bindTUScope versionEnv [] (baseProg.fnStatics "check_authority") ++ versionEnv).lookup _ = _
    rw [httpAuthorityScope]; rfl
  intro m kept
  have lift : ∀ bid, bid ≠ 0 → HelperTableOk m0 bid → HelperTableOk m bid := by
    intro bid hne ⟨blk, hb, hsz, hal, hpm, hk, hby⟩
    exact ⟨blk, kept bid blk hb hne hk, hsz, hal, hpm, hk, hby⟩
  exact ⟨lift 9 (by decide) ht9, lift 10 (by decide) ht10, lift 11 (by decide) ht11,
         lift 12 (by decide) ht12, lift 13 (by decide) ht13, lift 14 (by decide) ht14, lift 15 (by decide) ht15⟩

end Nghttp2.Proof
