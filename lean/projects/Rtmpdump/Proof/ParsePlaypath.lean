import Rtmpdump.Proof.ParseurlSpecs

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-!
# Verification of `RTMP_ParsePlaypath` (`librtmp/parseurl.c`)

Proves a parameterized `vcFn` theorem for `RTMP_ParsePlaypath` (reused both for
`LinkedSafety` in `Rtmpdump.contractedFiles` and as a `CallSpec` inside `RTMP_ParseURL`
on `[parseurlTU]`).
-/
namespace Rtmpdump.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Rtmpdump.Spec
  Rtmpdump.External.Strings Rtmpdump.Parseurl

/-! ## 1. Program Facts & `SpecEnv` for `parseurl.c` -/

abbrev avalTy : CTy := .typedef "AVal" (.structTy "AVal")
abbrev avalPtrTy : CTy := .ptr avalTy
abbrev cstrTy : CTy := .ptr (.const_ (.int .i8))
abbrev strTy : CTy := .ptr (.int .i8)
abbrev sizeTTy : CTy := .typedef "size_t" (.int .u64)

/-- Program-level symbol, prototype, and tag facts shared by `contractedFiles` and `[parseurlTU]`. -/
structure ParseurlProgFacts (prog : Prog) (baseEnv : Env) : Prop where
  aval : AValLayout prog.tags
  noGlobal : ∀ sym ∈ ["strlen", "strstr", "strchr", "strncmp", "strncasecmp",
      "malloc", "strcpy", "atoi", "sscanf", "RTMP_Log", "RTMP_ParsePlaypath",
      "RTMP_LOGCRIT", "RTMP_LOGERROR", "RTMP_LOGWARNING", "RTMP_LOGINFO",
      "RTMP_LOGDEBUG", "RTMP_LOGDEBUG2", "RTMP_LOGALL"],
    baseEnv.lookup sym = none
  noEnum : ∀ sym ∈ ["strlen", "strstr", "strchr", "strncmp", "strncasecmp",
      "malloc", "strcpy", "atoi", "sscanf", "RTMP_Log", "RTMP_ParsePlaypath"],
    Sem.enumConst? prog.tags sym = none
  enumLogError : Sem.enumConst? prog.tags "RTMP_LOGERROR" = some 1
  enumLogWarning : Sem.enumConst? prog.tags "RTMP_LOGWARNING" = some 2
  enumLogDebug : Sem.enumConst? prog.tags "RTMP_LOGDEBUG" = some 4
  noFn_ext : ∀ sym ∈ ["strlen", "strstr", "strchr", "strncmp", "strncasecmp",
      "malloc", "strcpy", "atoi", "sscanf"],
    prog.fns sym = none
  proto_strlen : prog.fnProtos "strlen" = some (.int .u64, [cstrTy], false)
  proto_strstr : prog.fnProtos "strstr" = some (strTy, [cstrTy, cstrTy], false)
  proto_strchr : prog.fnProtos "strchr" = some (strTy, [cstrTy, .int .i32], false)
  proto_strncmp : prog.fnProtos "strncmp" = some (.int .i32, [cstrTy, cstrTy, sizeTTy], false)
  proto_strncasecmp : prog.fnProtos "strncasecmp" = some (.int .i32, [cstrTy, cstrTy, sizeTTy], false)
  proto_malloc : prog.fnProtos "malloc" = some (.ptr .void, [sizeTTy], false)
  proto_strcpy : prog.fnProtos "strcpy" = some (strTy, [strTy, cstrTy], false)
  proto_atoi : prog.fnProtos "atoi" = some (.int .i32, [cstrTy], false)
  proto_sscanf : prog.fnProtos "sscanf" = some (.int .i32, [cstrTy, cstrTy], true)
  proto_RTMP_Log : prog.fnProtos "RTMP_Log" = some (.void, [.int .i32, cstrTy], true)
  proto_RTMP_ParsePlaypath : prog.fnProtos "RTMP_ParsePlaypath" = some (.void, [avalPtrTy, avalPtrTy], false)
  fnStatics_pp : prog.fnStatics "RTMP_ParsePlaypath" = []

/-- External handler agreement on the libc/string symbols called by `parseurl.c`. -/
structure ParseurlExtFacts (ext : ExtHandler) : Prop where
  malloc : ∀ args m os out, ext "malloc" args m os out ↔ Libc.ExtStep "malloc" args m os out
  strlen : ∀ args m os out, ext "strlen" args m os out ↔ Libc.ExtStep "strlen" args m os out
  strchr : ∀ args m os out, ext "strchr" args m os out ↔ ExtStringsStep "strchr" args m os out
  strstr : ∀ args m os out, ext "strstr" args m os out ↔ ExtStringsStep "strstr" args m os out
  strncmp : ∀ args m os out, ext "strncmp" args m os out ↔ ExtStringsStep "strncmp" args m os out
  strncasecmp : ∀ args m os out, ext "strncasecmp" args m os out ↔ ExtStringsStep "strncasecmp" args m os out
  strcpy : ∀ args m os out, ext "strcpy" args m os out ↔ ExtStringsStep "strcpy" args m os out
  atoi : ∀ args m os out, ext "atoi" args m os out ↔ ExtStringsStep "atoi" args m os out
  sscanf : ∀ args m os out, ext "sscanf" args m os out ↔ ExtStringsStep "sscanf" args m os out

theorem parseurlExt_facts : ParseurlExtFacts parseurlExt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro args m os out <;> simp [parseurlExt, coveredSymbols]

theorem parseurlModExt_facts : ParseurlExtFacts parseurlModExt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro args m os out <;> simp [parseurlModExt, parseurlExt, coveredSymbols]

/-- Base `SpecEnv` for all external calls made by `RTMP_ParsePlaypath` (and shared by `RTMP_ParseURL`). -/
def parseurlExtSpecs {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext) :
    SpecEnv prog strict ext := fun sym =>
  match sym with
  | "malloc" => some (mallocSpec (hP.noFn_ext "malloc" (by simp)) hE.malloc)
  | "strlen" => some (strlenSpec (hP.noFn_ext "strlen" (by simp)) hE.strlen)
  | "strchr" => some (strchrSpec (hP.noFn_ext "strchr" (by simp)) hE.strchr)
  | "strstr" => some (strstrSpec (hP.noFn_ext "strstr" (by simp)) hE.strstr)
  | "strncmp" => some (strncmpSpec (hP.noFn_ext "strncmp" (by simp)) hE.strncmp)
  | "strncasecmp" => some (strncasecmpSpec (hP.noFn_ext "strncasecmp" (by simp)) hE.strncasecmp)
  | "strcpy" => some (strcpySpec (hP.noFn_ext "strcpy" (by simp)) hE.strcpy)
  | "atoi" => some (atoiSpec (hP.noFn_ext "atoi" (by simp)) hE.atoi)
  | "sscanf" => some (sscanfHexSpec (hP.noFn_ext "sscanf" (by simp)) hE.sscanf)
  | _ => none

/-! ## 2. Register Frame & State Invariants for `RTMP_ParsePlaypath` -/

/-- The 14 register-allocated variables of `RTMP_ParsePlaypath` (2 params + 12 locals). -/
structure PPRegs where
  inV : Val
  outV : Val
  addMP4 : BitVec IntKind.i32.bits
  addMP3 : BitVec IntKind.i32.bits
  subExt : BitVec IntKind.i32.bits
  playpath : Val
  temp : Val
  q : Val
  ext : Val
  ppstart : Val
  streamname : Val
  destptr : Val
  p : Val
  pplen : BitVec IntKind.i32.bits

def PPRegs.toEnv (R : PPRegs) : RegEnv :=
  [ ("pplen", .int .i32 R.pplen, .int .i32),
    ("p", R.p, strTy),
    ("destptr", R.destptr, strTy),
    ("streamname", R.streamname, strTy),
    ("ppstart", R.ppstart, cstrTy),
    ("ext", R.ext, cstrTy),
    ("q", R.q, cstrTy),
    ("temp", R.temp, cstrTy),
    ("playpath", R.playpath, cstrTy),
    ("subExt", .int .i32 R.subExt, .int .i32),
    ("addMP3", .int .i32 R.addMP3, .int .i32),
    ("addMP4", .int .i32 R.addMP4, .int .i32),
    ("out", R.outV, avalPtrTy),
    ("in", R.inV, avalPtrTy) ]

/-- Final postcondition bundle for `RTMP_ParsePlaypath`, supporting both `LinkedSafety`
and `CallSpec.of_vcFn_frame` (`post_stack` + `post_drop`) for `RTMP_ParseURL`. -/
def PPPost (tags : TypeEnv) (m0 m' : Mem) (bo : BlockId) (oo : Int64) : Prop :=
  ParsePlaypathPost tags m0 m' (.ptr bo oo) ∧
  FramePreserved m0 m' (ParsePlaypathMod m0 (.ptr bo oo)) ∧
  m0.nextBlock ≤ m'.nextBlock ∧
  ∀ blk0, m0.blocks bo = some blk0 → ∃ blk', m'.blocks bo = some blk' ∧ blk'.kind = blk0.kind

/-- Memory invariant before `malloc` succeeds: only `out` was zeroed (`NULL, 0`) and only
RO `.global` string literals have been allocated since `m0`. -/
structure PPFramePre (tags : TypeEnv) (m0 m : Mem) (bo : BlockId) (oo : Int64) : Prop where
  next_le : m0.nextBlock ≤ m.nextBlock
  old_eq : ∀ x, x ≠ bo → m0.blocks x ≠ none → m.blocks x = m0.blocks x
  bo_kind : ∀ blk0, m0.blocks bo = some blk0 → ∃ blk', m.blocks bo = some blk' ∧ blk'.kind = blk0.kind
  new_global : ∀ x blk, m0.blocks x = none → m.blocks x = some blk → blk.kind = .global
  outCell : TypedCell tags m (.ptr bo oo) (.structTy "AVal")
  outVal : readField? tags m (.ptr bo oo) "AVal" "av_val" = some .null
  outLen : readField? tags m (.ptr bo oo) "AVal" "av_len" = some (.int .i32 0)

theorem PPFramePre.to_post {tags : TypeEnv} {m0 m : Mem} {bo : BlockId} {oo : Int64}
    (h : PPFramePre tags m0 m bo oo) :
    PPPost tags m0 m bo oo := by
  refine ⟨⟨⟨.null, 0, h.outVal, h.outLen, .inl ⟨rfl, rfl⟩⟩, fun b blk hn hs hk => ?_⟩, ?_, h.next_le, h.bo_kind⟩
  · have hgl := h.new_global b blk hn hs
    rw [hk] at hgl; cases hgl
  · constructor
    · intro b hb hnot
      have hne : b ≠ bo := fun heq => hnot (.inl (by simp [PtrBlock, heq]))
      exact h.old_eq b hne (Option.isSome_iff_ne_none.mp hb)
    · intro b blk hn _ hnot
      exact False.elim (hnot (.inr (by simp [hn])))

theorem PPFramePre.of_memUnchanged {tags : TypeEnv} {m0 m1 m2 : Mem} {bo : BlockId} {oo : Int64}
    (h : PPFramePre tags m0 m1 bo oo) (hu : MemUnchanged m1 m2) :
    PPFramePre tags m0 m2 bo oo :=
  { next_le := Nat.le_trans h.next_le hu.1
    old_eq := fun x hne h0 => (hu.2 x).trans (h.old_eq x hne h0)
    bo_kind := fun blk0 h0 => let ⟨blk', hb', hk'⟩ := h.bo_kind blk0 h0; ⟨blk', (hu.2 bo).trans hb', hk'⟩
    new_global := fun x blk h0 h2 => h.new_global x blk h0 ((hu.2 x).symm.trans h2)
    outCell := typedCell_of_blocks_eq h.outCell (fun b _ => hu.2 b)
    outVal := by
      have hv := h.outVal
      unfold readField? at hv ⊢
      simp only [bind, Option.bind] at hv ⊢
      cases hf : fieldLayout? tags (.structTy "AVal") "av_val" with
      | none => simp [hf] at hv
      | some p =>
        simp only [hf] at hv ⊢
        unfold Sem.readVal Mem.readBytes at hv ⊢
        simpa [hu.2 bo] using hv
    outLen := by
      have hl := h.outLen
      unfold readField? at hl ⊢
      simp only [bind, Option.bind] at hl ⊢
      cases hf : fieldLayout? tags (.structTy "AVal") "av_len" with
      | none => simp [hf] at hl
      | some p =>
        simp only [hf] at hl ⊢
        unfold Sem.readVal Mem.readBytes at hl ⊢
        simpa [hu.2 bo] using hl }

theorem PPFramePre.of_allocAt_global {tags : TypeEnv} {m0 m : Mem} {bo : BlockId} {oo : Int64}
    {bid : BlockId} {hle : m.nextBlock ≤ bid} {sz al : Nat} {perm : Perm} {base : UInt64}
    {init : Nat → MemByte} {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0}
    (h : PPFramePre tags m0 m bo oo) :
    let m' := allocAt m bid hle sz al perm .global base init hsz hal hba
    PPFramePre tags m0 m' bo oo := by
  intro m'
  obtain ⟨bo', _, blkO, hptr, hbo, _, _, _⟩ := h.outCell
  injection hptr with hbo_eq _; subst bo'
  have hbo_ne : bo ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hbo) hle)
  have hbo_eq : m'.blocks bo = m.blocks bo := allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbo_ne
  refine
    { next_le := Nat.le_trans h.next_le (Nat.le_trans hle (Nat.le_succ _))
      old_eq := fun x hne h0 => ?_
      bo_kind := fun blk0 h0 => let ⟨blk', hb', hk'⟩ := h.bo_kind blk0 h0; ⟨blk', hbo_eq.trans hb', hk'⟩
      new_global := fun x blk h0 hx => ?_
      outCell := typedCell_of_blocks_eq h.outCell (fun b hb => by
        by_cases hbe : b = bid
        · subst hbe; exact False.elim (hb (m.fresh _ hle))
        · exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbe)
      outVal := ?_
      outLen := ?_ }
  · have hxb : x ≠ bid := fun heq => by
      subst x
      have h1 : m0.blocks bid = none := m0.fresh _ (Nat.le_trans h.next_le hle)
      exact h0 h1
    exact (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hxb).trans (h.old_eq x hne h0)
  · by_cases hxb : x = bid
    · subst x
      rw [allocAt_blocks_eq] at hx; cases hx; rfl
    · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hxb] at hx
      exact h.new_global x blk h0 hx
  · have hv := h.outVal
    unfold readField? at hv ⊢
    cases hf : fieldLayout? tags (.structTy "AVal") "av_val" with
    | none => simp [hf] at hv
    | some p =>
      simp only [hf, bind, Option.bind] at hv ⊢
      unfold Sem.readVal Mem.readBytes at hv ⊢
      simpa [hbo_eq] using hv
  · have hl := h.outLen
    unfold readField? at hl ⊢
    cases hf : fieldLayout? tags (.structTy "AVal") "av_len" with
    | none => simp [hf] at hl
    | some p =>
      simp only [hf, bind, Option.bind] at hl ⊢
      unfold Sem.readVal Mem.readBytes at hl ⊢
      simpa [hbo_eq] using hl

/-- Memory invariant after `malloc` allocates fresh heap block `sb` of size `pplen0 + 5`. -/
structure PPFramePost (tags : TypeEnv) (m0 m : Mem) (bo : BlockId) (oo : Int64)
    (b_in : BlockId) (off_pp : Int64) (slen_pp pplen0 : Nat) (sb : BlockId) (dest_off : Nat) : Prop where
  next_le : m0.nextBlock ≤ m.nextBlock
  bo_live : m0.blocks bo ≠ none
  bo_kind : ∀ blk0, m0.blocks bo = some blk0 → ∃ blk', m.blocks bo = some blk' ∧ blk'.kind = blk0.kind
  sb_fresh : m0.blocks sb = none
  old_eq : ∀ x, x ≠ bo → x ≠ sb → m0.blocks x ≠ none → m.blocks x = m0.blocks x
  only_heap : ∀ x blk, m0.blocks x = none → m.blocks x = some blk → blk.kind = .heap → x = sb
  outCell : TypedCell tags m (.ptr bo oo) (.structTy "AVal")
  sb_blk : ∃ sblk, m.blocks sb = some sblk ∧ sblk.kind = .heap ∧ sblk.perm = .rw ∧
    sblk.size = pplen0 + 5 ∧ ∀ i < dest_off, ∃ v : UInt8, sblk.bytes i = .byte v
  pp_str : m.strlenAt b_in off_pp = some slen_pp
  pplen0_le : pplen0 ≤ 2147483642
  pplen0_str : pplen0 ≤ slen_pp

theorem PPFramePost.sb_ne_bo {tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off}
    (h : PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off) : sb ≠ bo :=
  fun heq => h.bo_live (heq ▸ h.sb_fresh)

theorem PPFramePost.sb_ne_bin {tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off}
    (h : PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off)
    (hbin : m0.blocks b_in ≠ none) : sb ≠ b_in :=
  fun heq => hbin (heq ▸ h.sb_fresh)

theorem PPFramePost.of_memUnchanged {tags m0 m1 m2 bo oo b_in off_pp slen_pp pplen0 sb dest_off}
    (h : PPFramePost tags m0 m1 bo oo b_in off_pp slen_pp pplen0 sb dest_off)
    (hu : MemUnchanged m1 m2) :
    PPFramePost tags m0 m2 bo oo b_in off_pp slen_pp pplen0 sb dest_off :=
  { next_le := Nat.le_trans h.next_le hu.1
    bo_live := h.bo_live
    bo_kind := fun blk0 h0 => let ⟨blk', hb', hk'⟩ := h.bo_kind blk0 h0; ⟨blk', (hu.2 bo).trans hb', hk'⟩
    sb_fresh := h.sb_fresh
    old_eq := fun x h1 h2 h0 => (hu.2 x).trans (h.old_eq x h1 h2 h0)
    only_heap := fun x blk h0 hx hk => h.only_heap x blk h0 ((hu.2 x).symm.trans hx) hk
    outCell := typedCell_of_blocks_eq h.outCell (fun b _ => hu.2 b)
    sb_blk := let ⟨sblk, hb, rest⟩ := h.sb_blk; ⟨sblk, (hu.2 sb).trans hb, rest⟩
    pp_str := by rw [strlenAt_of_blocks_eq (hu.2 b_in)]; exact h.pp_str
    pplen0_le := h.pplen0_le
    pplen0_str := h.pplen0_str }

theorem PPFramePost.of_allocAt_nonheap {tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off}
    {bid : BlockId} {hle : m.nextBlock ≤ bid} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {base : UInt64} {init : Nat → MemByte} {hsz : sz < ptrDiffLimit} {hal : 0 < al}
    {hba : base.toNat % al = 0} (hnh : kind ≠ .heap)
    (h : PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off) :
    let m' := allocAt m bid hle sz al perm kind base init hsz hal hba
    PPFramePost tags m0 m' bo oo b_in off_pp slen_pp pplen0 sb dest_off := by
  intro m'
  obtain ⟨sblk, hsb, hsb_rest⟩ := h.sb_blk
  have hsb_ne : sb ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hsb) hle)
  obtain ⟨_, hbin_blk, _, _, _⟩ := strlenAt_spec h.pp_str
  have hbin_ne : b_in ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hbin_blk) hle)
  obtain ⟨bo', _, blkO, hptrO, hbo, _, _, _⟩ := h.outCell
  injection hptrO with hbo_eq _; subst bo'
  have hbo_ne : bo ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hbo) hle)
  refine
    { next_le := Nat.le_trans h.next_le (Nat.le_trans hle (Nat.le_succ _))
      bo_live := h.bo_live
      bo_kind := fun blk0 h0 => let ⟨blk', hb', hk'⟩ := h.bo_kind blk0 h0;
        ⟨blk', (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbo_ne).trans hb', hk'⟩
      sb_fresh := h.sb_fresh
      old_eq := fun x h1 h2 h0 => ?_
      only_heap := fun x blk h0 hx hk => ?_
      outCell := typedCell_of_blocks_eq h.outCell (fun b hb => by
        by_cases hbe : b = bid
        · subst hbe; exact False.elim (hb (m.fresh _ hle))
        · exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbe)
      sb_blk := ⟨sblk, (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hsb_ne).trans hsb, hsb_rest⟩
      pp_str := by rw [strlenAt_of_blocks_eq (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbin_ne)]; exact h.pp_str
      pplen0_le := h.pplen0_le
      pplen0_str := h.pplen0_str }
  · have hxb : x ≠ bid := fun heq => h0 (heq ▸ m0.fresh _ (Nat.le_trans h.next_le hle))
    exact (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hxb).trans (h.old_eq x h1 h2 h0)
  · by_cases hxb : x = bid
    · subst hxb; rw [allocAt_blocks_eq] at hx; cases hx; exact False.elim (hnh hk)
    · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hxb] at hx
      exact h.only_heap x blk h0 hx hk

/-- Writing 1 concrete byte at `sb[dest_off]` advances `dest_off` to `dest_off + 1` in `PPFramePost`. -/
theorem PPFramePost.write_sb_byte {tags m0 m m' bo oo b_in off_pp slen_pp pplen0 sb dest_off}
    {v : UInt8}
    (h : PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off)
    (hbin0 : m0.blocks b_in ≠ none)
    (hw : m.writeBytes sb (Int64.ofInt dest_off) [.byte v] = some m')
    (hdest_lt : dest_off < pplen0 + 5) :
    PPFramePost tags m0 m' bo oo b_in off_pp slen_pp pplen0 sb (dest_off + 1) := by
  obtain ⟨sblk, hsb, hsk, hsp, hssz, hsbytes⟩ := h.sb_blk
  obtain ⟨hnext, hne, _, blk0, sblk', hb0, _, _, hsb', hwa⟩ := writeBytes_spec hw
  rw [hsb] at hb0; cases hb0
  have hlim : dest_off < ptrDiffLimit := by have := h.pplen0_le; have := ptrDiffLimit_eq; omega
  have ho_i : (Int64.ofInt dest_off).toInt = dest_off :=
    int64_ofInt_toInt (by omega) (by have := ptrDiffLimit_eq; omega)
  have ho_n : (Int64.ofInt dest_off).toInt.toNat = dest_off := by rw [ho_i]; omega
  refine
    { next_le := by rw [hnext]; exact h.next_le
      bo_live := h.bo_live
      bo_kind := fun b0 h0 => let ⟨blk', hb', hk'⟩ := h.bo_kind b0 h0;
        ⟨blk', (hne bo h.sb_ne_bo.symm).trans hb', hk'⟩
      sb_fresh := h.sb_fresh
      old_eq := fun x h1 h2 h0 => (hne x h2).trans (h.old_eq x h1 h2 h0)
      only_heap := fun x blk h0 hx hk => by
        by_cases hxs : x = sb
        · exact hxs
        · rw [hne x hxs] at hx; exact h.only_heap x blk h0 hx hk
      outCell := typedCell_of_writeBytes h.outCell hw
      sb_blk := ⟨sblk', hsb', hwa.1.2.2.2.1.trans hsk, hwa.1.2.2.1.trans hsp,
        hwa.1.1.trans hssz, fun i hi => ?_⟩
      pp_str := by rw [strlenAt_of_blocks_eq (hne b_in (h.sb_ne_bin hbin0).symm)]; exact h.pp_str
      pplen0_le := h.pplen0_le
      pplen0_str := h.pplen0_str }
  rw [hwa.2 i, ho_n]
  by_cases hie : i = dest_off
  · subst hie; simp
  · have hnot : ¬ (dest_off ≤ i ∧ i < dest_off + 1) := by omega
    simp only [List.length_singleton, hnot, ↓reduceIte]
    exact hsbytes i (by omega)

/-- Loop invariant for the `for (p = (char *)ppstart; pplen > 0; )` loop in `RTMP_ParsePlaypath`. -/
def PPLoopInv (tags : TypeEnv) (m0 : Mem) (bo : BlockId) (oo : Int64) (os0 : OSState)
    (b_in : BlockId) (pplen0 : Nat) (sb : BlockId) (_s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (R : PPRegs) (off_pp off_p : Int64) (slen_pp dest_off consumed : Nat),
    s.regs = R.toEnv ∧ s.stack = [] ∧ s.os = os0 ∧
    R.outV = .ptr bo oo ∧ R.streamname = .ptr sb 0 ∧
    R.ppstart = .ptr b_in off_pp ∧ R.p = .ptr b_in off_p ∧
    R.destptr = .ptr sb (Int64.ofInt dest_off) ∧
    PPFramePost tags m0 s.mem bo oo b_in off_pp slen_pp pplen0 sb dest_off ∧
    0 ≤ R.pplen.toInt ∧
    consumed + R.pplen.toInt.toNat = pplen0 ∧
    off_p = Int64.ofInt (off_pp.toInt + consumed) ∧
    dest_off + R.pplen.toInt.toNat ≤ pplen0 + 4 ∧
    n = R.pplen.toInt.toNat ∧
    (R.subExt ≠ 0 → ∃ ext_off, R.ext = .ptr b_in ext_off ∧
      0 ≤ ext_off.toInt ∧ ext_off.toInt.toNat ≤ off_pp.toInt.toNat + slen_pp)

/-- Termination measure for `RTMP_ParsePlaypath`'s loop: remaining `pplen`. -/
def ppMeas (s : SymState) : Nat :=
  match s.regs.lookup "pplen" with
  | some (.int .i32 v, _) => v.toInt.toNat
  | _ => 0

@[simp] theorem ppMeas_toEnv (R : PPRegs) (stk : Env) (m : Mem) (os : OSState) :
    ppMeas { regs := R.toEnv, stack := stk, mem := m, os := os } = R.pplen.toInt.toNat := rfl

/-- Programmatic annotation configuration for `RTMP_ParsePlaypath`: `c` on stack, 1 `for` loop. -/
def ppAnnCfg (Inv : SymState → Nat → SymState → Prop) : AnnConfig :=
  { stkVars := ["c"]
    loops := fun i => if i == 0 then some ⟨Inv, ppMeas⟩ else none }

/-! ## 3. Statement Slicing & Phase Lemmas -/

private def ppBodyStmts : List CStmt :=
  match parseurlTU_fn_RTMP_ParsePlaypath.body with
  | .block ss => ss
  | _ => []

private def ppAnnStmts (Inv : SymState → Nat → SymState → Prop) : List AnnStmt :=
  (annotateCStmtListAux (ppAnnCfg Inv) 0 0 ppBodyStmts).1

private theorem annotate_ppBody_eq (Inv : SymState → Nat → SymState → Prop) :
    annotateCStmt (ppAnnCfg Inv) parseurlTU_fn_RTMP_ParsePlaypath.body =
      .block (ppAnnStmts Inv) := rfl

/-- Epilogue (`stmts [25, 26, 27]`): `*destptr = '\x00'; out->av_val = streamname; out->av_len = (int)(destptr - streamname);`. -/
private theorem pp_epilogue {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    {specs : SpecEnv prog strict ext}
    (hP : ParseurlProgFacts prog baseEnv)
    (Inv : SymState → Nat → SymState → Prop)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_pp : Int64} {slen_pp pplen0 sb dest_off : Nat}
    {R : PPRegs}
    (hR_out : R.outV = .ptr bo oo) (hR_sn : R.streamname = .ptr sb 0)
    (hR_dp : R.destptr = .ptr sb (Int64.ofInt dest_off))
    (hpost : PPFramePost prog.tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off)
    (hdest_le : dest_off ≤ pplen0 + 4)
    {k : ContPost}
    (hk : ∀ m', PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtListGen true prog strict specs.toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      ((ppAnnStmts Inv).drop 25) := by
  obtain ⟨sblk, hsb, hsk, hsp, hssz, hsbytes⟩ := hpost.sb_blk
  have hlim_d : dest_off < ptrDiffLimit := by have := hpost.pplen0_le; have := ptrDiffLimit_eq; omega
  have hdo_i : (Int64.ofInt dest_off).toInt = dest_off :=
    int64_ofInt_toInt (by omega) (by have := ptrDiffLimit_eq; omega)
  have hdo_n : (Int64.ofInt dest_off).toInt.toNat = dest_off := by rw [hdo_i]; omega
  have hin1 : Mem.inBounds sblk (Int64.ofInt dest_off) 1 = true :=
    inBounds_iff.mpr ⟨by rw [hdo_i]; omega, by rw [hdo_n, hssz]; omega⟩
  -- 1. *destptr = '\x00'
  obtain ⟨m1, hw1_v, hw1_b⟩ := writeVal_i8_some hsb hsp hin1 0
  obtain ⟨hnext1, hne1, _, blk0_1, sblk1, hb0_1, _, _, hsb1, hwa1⟩ := writeBytes_spec hw1_b
  rw [hsb] at hb0_1; cases hb0_1
  have hsb1_sz : sblk1.size = pplen0 + 5 := hwa1.1.1.trans hssz
  have hsb1_k : sblk1.kind = .heap := hwa1.1.2.2.2.1.trans hsk
  have hsb1_p : sblk1.perm = .rw := hwa1.1.2.2.1.trans hsp
  have hsb1_nul : sblk1.bytes dest_off = .byte 0 := by
    rw [hwa1.2 dest_off, hdo_n]; simp; rfl
  have hsb1_pref : ∀ i < dest_off, ∃ v : UInt8, sblk1.bytes i = .byte v := by
    intro i hi; rw [hwa1.2 i, hdo_n]
    have hnot : ¬ (dest_off ≤ i ∧ i < dest_off + 1) := by omega
    simp only [List.length_singleton, hnot, ↓reduceIte]; exact hsbytes i hi
  have hout1 : TypedCell prog.tags m1 (.ptr bo oo) (.structTy "AVal") :=
    typedCell_of_writeBytes hpost.outCell hw1_b
  -- 2. out->av_val = streamname
  obtain ⟨bs2, m2, _, hw2_b, hw2_v, hrv2, _, hout2⟩ :=
    writeAVal_val hP.aval hout1 (.inr ⟨sb, 0, rfl⟩)
  -- 3. out->av_len = (int)(destptr - streamname)
  have hsb_ne_bo : sb ≠ bo := hpost.sb_ne_bo
  have hsb2 : m2.blocks sb = some sblk1 := (writeBytes_blocks_ne hw2_b hsb_ne_bo).trans hsb1
  have hdiff : Sem.evalPtrDiff strict prog.tags m2 (.ptr sb (Int64.ofInt dest_off)) (.ptr sb 0) (.int .i8) =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((Int64.ofInt dest_off).toInt - (0 : Int64).toInt))) :=
    evalPtrDiff_i8 rfl hsb2 ⟨by rw [hdo_i]; omega, by rw [hdo_i, hsb1_sz]; omega⟩
      ⟨by decide, by change (0 : Int) ≤ ↑sblk1.size; omega⟩
  have hdiff_i : (Int64.ofInt dest_off).toInt - (0 : Int64).toInt = dest_off := by
    rw [hdo_i]; rfl
  rw [hdiff_i] at hdiff
  have hdest_i32 : dest_off ≤ 2147483646 := by have := hpost.pplen0_le; omega
  have hbv64_i : (BitVec.ofInt IntKind.i64.bits dest_off).toInt = dest_off := by
    change (BitVec.ofInt 64 dest_off).toInt = dest_off
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  let len32 : BitVec IntKind.i32.bits := BitVec.ofInt IntKind.i32.bits dest_off
  have hlen32_i : len32.toInt = dest_off := by
    change (BitVec.ofInt 32 dest_off).toInt = dest_off
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  obtain ⟨bs3, m3, _, hw3_b, hw3_v, hrl3, hrv3, _⟩ := writeAVal_len hP.aval hout2 len32
  have hrv3' : readField? prog.tags m3 (.ptr bo oo) "AVal" "av_val" = some (.ptr sb 0) :=
    hrv3.trans hrv2
  have hsb3 : m3.blocks sb = some sblk1 := (writeBytes_blocks_ne hw3_b hsb_ne_bo).trans hsb2
  have ⟨hstr3, hread3⟩ := strlenAt_ne_none_and_readable hsb3 (by omega) hsb1_pref hsb1_nul
  have hpost3 : ParsePlaypathPost prog.tags m0 m3 (.ptr bo oo) := by
    refine ⟨⟨.ptr sb 0, len32, hrv3', hrl3, .inr ⟨sb, sblk1, rfl, hpost.sb_fresh, hsb3,
      hsb1_k, hsb1_p, by omega, by rw [hlen32_i, Int.toNat_natCast, hsb1_sz]; omega,
      hstr3, by rw [hlen32_i, Int.toNat_natCast]; exact hread3⟩⟩, ?_⟩
    intro b blk h0 hb hk_h
    have hbs : b = sb := by
      by_cases hbo_b : b = bo
      · subst hbo_b; exact False.elim (hpost.bo_live h0)
      · by_cases hsb_b : b = sb
        · exact hsb_b
        · rw [writeBytes_blocks_ne hw3_b hbo_b, writeBytes_blocks_ne hw2_b hbo_b,
              writeBytes_blocks_ne hw1_b hsb_b] at hb
          exact hpost.only_heap b blk h0 hb hk_h
    subst hbs; exact hrv3'
  have hfr3 : FramePreserved m0 m3 (ParsePlaypathMod m0 (.ptr bo oo)) := by
    constructor
    · intro b hb hnot
      have hb_ne : m0.blocks b ≠ none := Option.isSome_iff_ne_none.mp hb
      have hne_bo : b ≠ bo := fun heq => hnot (.inl (by simp [PtrBlock, heq]))
      have hne_sb : b ≠ sb := fun heq => hb_ne (heq ▸ hpost.sb_fresh)
      rw [writeBytes_blocks_ne hw3_b hne_bo, writeBytes_blocks_ne hw2_b hne_bo,
          writeBytes_blocks_ne hw1_b hne_sb]
      exact hpost.old_eq b hne_bo hne_sb hb_ne
    · intro b blk hn _ hnot
      exact False.elim (hnot (.inr (by simp [hn])))
  -- Step the 3 statements via VCGen!
  dsimp only [ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
    parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
  have hfl_val : fieldLayout? prog.tags avalTy "av_val" = some (0, strTy) := by
    simpa [fieldLayout?, avalTy, CTy.unqual] using hP.aval.valField
  have hfl_len : fieldLayout? prog.tags avalTy "av_len" = some (8, .int .i32) := by
    simpa [fieldLayout?, avalTy, CTy.unqual] using hP.aval.lenField
  have ho0 : Int64.ofInt (oo.toInt + (0 : Nat)) = oo := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  obtain ⟨bo1', _, blkO1, hptr1, hbo1, _, _, _⟩ := hout1
  injection hptr1 with hbo1_eq _; subst bo1'
  obtain ⟨bo2', _, blkO2, hptr2, hbo2, _, _, _⟩ := hout2
  injection hptr2 with hbo2_eq _; subst bo2'
  have hbin : Sem.applyBinary strict prog.tags m2 .sub (.ptr sb (Int64.ofInt dest_off)) strTy
      (.ptr sb 0) strTy = some (.int .i64 (BitVec.ofInt IntKind.i64.bits dest_off), .int .i64) := by
    unfold Sem.applyBinary
    simp [strTy, CTy.isPtr, CTy.unqual, hdiff]
  have hcast32 : BitVec.ofInt IntKind.i32.bits len32.toInt = len32 := by rw [hlen32_i]
  simp only [PPRegs.toEnv, hR_dp, hR_out, hR_sn]
  iterate 12 vc_unfold
  refine ⟨⟨sblk, hsb⟩, ⟨0, rfl⟩, ?_⟩
  rw [hw1_v]
  simp only [hfl_val, strTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte, ho0]
  refine ⟨⟨blkO1, hbo1⟩, ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.isVoid, CTy.unqual, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨sb, 0, rfl⟩, ?_⟩
  rw [hw2_v]
  simp only [hfl_len, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  unfold vcBinary
  have hsub_ne : (BinOp.sub == BinOp.eq || BinOp.sub == BinOp.ne) = false := rfl
  simp only [hsub_ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbin,
    Sem.ofIntCast, valIntNum, IntKind.signed, hbv64_i]
  refine ⟨⟨blkO2, hbo2⟩, ?_⟩
  change ValScalarTyped (.int .i32) (Val.int .i32 (BitVec.ofInt IntKind.i32.bits len32.toInt)) ∧ _
  rw [hcast32]
  refine ⟨⟨len32, rfl⟩, ?_⟩
  rw [hw3_v]
  have hnext3 : m0.nextBlock ≤ m3.nextBlock := by
    obtain ⟨hn2, _⟩ := writeBytes_spec hw2_b
    obtain ⟨hn3, _⟩ := writeBytes_spec hw3_b
    rw [hn3, hn2, hnext1]; exact hpost.next_le
  have hbk3 : ∀ blk0, m0.blocks bo = some blk0 → ∃ blk', m3.blocks bo = some blk' ∧ blk'.kind = blk0.kind := by
    intro blk0 h0
    obtain ⟨blk1, hbm, hk1⟩ := hpost.bo_kind blk0 h0
    have hb1 : m1.blocks bo = some blk1 := (hne1 bo hsb_ne_bo.symm).trans hbm
    obtain ⟨_, _, _, blk0_2, blk2, hb0_2, _, _, hb2, hwa2⟩ := writeBytes_spec hw2_b
    rw [hb1] at hb0_2; cases hb0_2
    obtain ⟨_, _, _, blk0_3, blk3, hb0_3, _, _, hb3, hwa3⟩ := writeBytes_spec hw3_b
    rw [hb2] at hb0_3; cases hb0_3
    exact ⟨blk3, hb3, hwa3.1.2.2.2.1.trans (hwa2.1.2.2.2.1.trans hk1)⟩
  simpa [PPRegs.toEnv, hR_dp, hR_out, hR_sn] using hk m3 ⟨hpost3, hfr3, hnext3, hbk3⟩

/-! ## 4. Additional `PPFramePost` Transitions & Loop / Prefix / Malloc Phases -/

private theorem PPFramePost.of_freeStack_fresh {tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off}
    {bid_c : BlockId}
    (h : PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off)
    (h0c : m0.blocks bid_c = none) (hcb : bid_c ≠ bo) (hcs : bid_c ≠ sb) (hcin : bid_c ≠ b_in) :
    PPFramePost tags m0 (m.freeStack [bid_c]) bo oo b_in off_pp slen_pp pplen0 sb dest_off := by
  have hne : ∀ x, x ≠ bid_c → (m.freeStack [bid_c]).blocks x = m.blocks x := fun x hx =>
    freeStack_blocks_not_mem m [bid_c] (by simp [hx])
  obtain ⟨bo', oo', blkO, hptrO, hbo, hpO, hinO, halO⟩ := h.outCell
  injection hptrO with h1 h2; subst bo' oo'
  refine
    { next_le := by rw [freeStack_nextBlock]; exact h.next_le
      bo_live := h.bo_live
      bo_kind := fun blk0 h0 => let ⟨blk', hb', hk'⟩ := h.bo_kind blk0 h0;
        ⟨blk', (hne bo hcb.symm).trans hb', hk'⟩
      sb_fresh := h.sb_fresh
      old_eq := fun x h1 h2 h0 => by
        have hxc : x ≠ bid_c := fun heq => h0 (heq ▸ h0c)
        exact (hne x hxc).trans (h.old_eq x h1 h2 h0)
      only_heap := fun x blk h0 hx hk => by
        by_cases hxc : x = bid_c
        · subst x
          simp only [Mem.freeStack, List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hx
          cases hmc : m.blocks bid_c with
          | none => simp [hmc] at hx
          | some blk0 =>
            simp only [hmc] at hx
            cases hst : (blk0.kind == .stack) with
            | true => simp [hst] at hx
            | false =>
              simp only [hst, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hx
              subst blk; exact h.only_heap bid_c blk0 h0 hmc hk
        · rw [hne x hxc] at hx; exact h.only_heap x blk h0 hx hk
      outCell := ⟨bo, oo, blkO, rfl, (hne bo hcb.symm).trans hbo, hpO, hinO, halO⟩
      sb_blk := let ⟨sblk, hb, rest⟩ := h.sb_blk; ⟨sblk, (hne sb hcs.symm).trans hb, rest⟩
      pp_str := by rw [strlenAt_of_blocks_eq (hne b_in hcin.symm)]; exact h.pp_str
      pplen0_le := h.pplen0_le
      pplen0_str := h.pplen0_str }

private theorem PPFramePost.of_other_write {tags m0 m m' bo oo b_in off_pp slen_pp pplen0 sb dest_off}
    {bc : BlockId} {oc : Int64} {bs : List MemByte} {blkC : Block}
    (h : PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off)
    (h0c : m0.blocks bc = none) (hcb : bc ≠ bo) (hcs : bc ≠ sb) (hcin : bc ≠ b_in)
    (hmc : m.blocks bc = some blkC)
    (hle : m.nextBlock ≤ m'.nextBlock)
    (hne : ∀ x, x ≠ bc → m'.blocks x = m.blocks x)
    (hbc : ∀ blk, m.blocks bc = some blk → ∃ blk', m'.blocks bc = some blk' ∧ BlockWrittenAt blk blk' oc bs) :
    PPFramePost tags m0 m' bo oo b_in off_pp slen_pp pplen0 sb dest_off := by
  obtain ⟨bo', oo', blkO, hptrO, hbo, hpO, hinO, halO⟩ := h.outCell
  injection hptrO with h1 h2; subst bo' oo'
  refine
    { next_le := Nat.le_trans h.next_le hle
      bo_live := h.bo_live
      bo_kind := fun blk0 h0 => let ⟨blk', hb', hk'⟩ := h.bo_kind blk0 h0;
        ⟨blk', (hne bo hcb.symm).trans hb', hk'⟩
      sb_fresh := h.sb_fresh
      old_eq := fun x h1 h2 h0 => by
        have hxc : x ≠ bc := fun heq => h0 (heq ▸ h0c)
        exact (hne x hxc).trans (h.old_eq x h1 h2 h0)
      only_heap := fun x blk h0 hx hk => by
        by_cases hxc : x = bc
        · subst x
          obtain ⟨blk', hbc', hwa⟩ := hbc blkC hmc
          rw [hbc'] at hx; cases hx
          exact h.only_heap bc blkC h0 hmc (hwa.1.2.2.2.1.symm.trans hk)
        · rw [hne x hxc] at hx; exact h.only_heap x blk h0 hx hk
      outCell := ⟨bo, oo, blkO, rfl, (hne bo hcb.symm).trans hbo, hpO, hinO, halO⟩
      sb_blk := let ⟨sblk, hb, rest⟩ := h.sb_blk; ⟨sblk, (hne sb hcs.symm).trans hb, rest⟩
      pp_str := by rw [strlenAt_of_blocks_eq (hne b_in hcin.symm)]; exact h.pp_str
      pplen0_le := h.pplen0_le
      pplen0_str := h.pplen0_str }

private theorem PPFramePost.of_strcpy_lit4 {tags m0 m m' bo oo b_in off_pp slen_pp pplen0 sb}
    {raw : List MemByte} {bs4 : List UInt8}
    (h : PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb 0)
    (hbin0 : m0.blocks b_in ≠ none)
    (hle : m.nextBlock ≤ m'.nextBlock)
    (hne : ∀ x, x ≠ sb → m'.blocks x = m.blocks x)
    (hraw : raw = (bs4 ++ [0]).map MemByte.byte) (hbs4 : bs4.length = 4)
    (hwr : ∀ blk, m.blocks sb = some blk → ∃ blk', m'.blocks sb = some blk' ∧ BlockWrittenAt blk blk' 0 raw) :
    PPFramePost tags m0 m' bo oo b_in off_pp slen_pp pplen0 sb 4 := by
  obtain ⟨sblk, hsb, hsk, hsp, hssz, _⟩ := h.sb_blk
  obtain ⟨sblk', hsb', hwa⟩ := hwr sblk hsb
  obtain ⟨bo', oo', blkO, hptrO, hbo, hpO, hinO, halO⟩ := h.outCell
  injection hptrO with h1 h2; subst bo' oo'
  have h0 : (0 : Int64).toInt = 0 := rfl
  refine
    { next_le := Nat.le_trans h.next_le hle
      bo_live := h.bo_live
      bo_kind := fun blk0 h0 => let ⟨blk', hb', hk'⟩ := h.bo_kind blk0 h0;
        ⟨blk', (hne bo h.sb_ne_bo.symm).trans hb', hk'⟩
      sb_fresh := h.sb_fresh
      old_eq := fun x h1 h2 h0x => (hne x h2).trans (h.old_eq x h1 h2 h0x)
      only_heap := fun x blk h0x hx hk => by
        by_cases hxs : x = sb
        · exact hxs
        · rw [hne x hxs] at hx; exact h.only_heap x blk h0x hx hk
      outCell := ⟨bo, oo, blkO, rfl, (hne bo h.sb_ne_bo.symm).trans hbo, hpO, hinO, halO⟩
      sb_blk := ⟨sblk', hsb', hwa.1.2.2.2.1.trans hsk, hwa.1.2.2.1.trans hsp,
        hwa.1.1.trans hssz, fun i hi => ?_⟩
      pp_str := by rw [strlenAt_of_blocks_eq (hne b_in (h.sb_ne_bin hbin0).symm)]; exact h.pp_str
      pplen0_le := h.pplen0_le
      pplen0_str := h.pplen0_str }
  rw [hwa.2 i, h0, Int.toNat_zero, Nat.sub_zero, Nat.zero_add]
  have hlen : raw.length = 5 := by simp [hraw, hbs4]
  have hcond : 0 ≤ i ∧ i < raw.length := ⟨Nat.zero_le _, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  have hi4 : i < bs4.length := by omega
  have hgi : raw[i]? = some (.byte (bs4[i]'hi4)) := by
    rw [hraw, List.getElem?_map, List.getElem?_append_left hi4, List.getElem?_eq_getElem hi4]
    rfl
  rw [hgi]
  exact ⟨bs4[i]'hi4, rfl⟩

/-- Helper: `BitVec.ofInt 32 (v.toInt - k)` when `0 ≤ k ≤ v.toInt` has `.toInt = v.toInt - k`. -/
private theorem i32_sub_toInt {v : BitVec IntKind.i32.bits} {k : Nat}
    (hk : (k : Int) ≤ v.toInt) :
    (BitVec.ofInt IntKind.i32.bits (v.toInt - k)).toInt = v.toInt - k := by
  have hlt : v.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 v
  have hge : -(2 ^ 31 : Int) ≤ v.toInt := BitVec.le_toInt v
  change (BitVec.ofInt 32 (v.toInt - k)).toInt = v.toInt - k
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Helper: `Int64.ofInt ((Int64.ofInt (off.toInt + a)).toInt + b) = Int64.ofInt (off.toInt + (a + b))`. -/
private theorem int64_add_assoc_nat {off : Int64} {a b : Nat}
    (h0 : 0 ≤ off.toInt) (hlim : off.toInt.toNat + a < ptrDiffLimit) :
    Int64.ofInt ((Int64.ofInt (off.toInt + a)).toInt + b) = Int64.ofInt (off.toInt + ((a + b : Nat) : Int)) := by
  rw [int64_ofInt_add_toInt h0 hlim]
  congr 1; omega

/-- Helper: `Int64.ofInt ((Int64.ofInt d).toInt + 1) = Int64.ofInt (d + 1)`. -/
private theorem int64_succ_nat {d : Nat} (hlim : d < ptrDiffLimit) :
    Int64.ofInt ((Int64.ofInt d).toInt + 1) = Int64.ofInt ((d + 1 : Nat) : Int) := by
  have hdi : (Int64.ofInt d).toInt = d :=
    int64_ofInt_toInt (by omega) (by have := ptrDiffLimit_eq; omega)
  rw [hdi]; congr 1

private theorem applyBinary_i32_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {v : BitVec IntKind.i32.bits} {k : Nat} (hk : (k : Int) ≤ v.toInt) (hk31 : k < 2 ^ 31) :
    Sem.applyBinary cfg tags m .sub (.int .i32 v) (.int .i32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (v.toInt - k)), .int .i32) := by
  have hua : IntKind.i32.usualArith .i32 = .i32 := rfl
  have hlt : v.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 v
  have hge : -(2 ^ 31 : Int) ≤ v.toInt := BitVec.le_toInt v
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hvi : (BitVec.ofInt IntKind.i32.bits v.toInt).toInt = v.toInt := by
    change (BitVec.ofInt 32 v.toInt).toInt = v.toInt
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hki2 : (BitVec.ofInt IntKind.i32.bits (k : Int)).toInt = k := hki
  have hin : IntKind.i32.inRange (v.toInt - k) = true := by
    unfold IntKind.inRange
    have hmin : IntKind.i32.minVal = -(2 ^ 31 : Int) := rfl
    have hmax : IntKind.i32.maxVal = 2 ^ 31 - 1 := rfl
    simp [hmin, hmax]; omega
  unfold Sem.applyBinary Sem.evalIntBinary Sem.ofIntExact
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Sem.valAsInt?, IntKind.signed, bind, Option.bind, pure, Pure.pure]
  rw [hua]
  simp only [hki, hvi, hin, ↓reduceIte]

private theorem applyBinary_i32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (op : BinOp) (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge ∨ op = .eq ∨ op = .ne)
    {v1 v2 : BitVec IntKind.i32.bits} :
    Sem.applyBinary cfg tags m op (.int .i32 v1) (.int .i32) (.int .i32 v2) (.int .i32) =
      some (.int .i32 (if Sem.cmpOrd op v1.toInt v2.toInt then 1 else 0), .int .i32) := by
  have hua : IntKind.i32.usualArith .i32 = .i32 := rfl
  have hb1 : v1.toInt.bmod (2 ^ IntKind.i32.bits) = v1.toInt :=
    Int.bmod_eq_of_le (BitVec.le_toInt v1) (@BitVec.toInt_lt 32 v1)
  have hb2 : v2.toInt.bmod (2 ^ IntKind.i32.bits) = v2.toInt :=
    Int.bmod_eq_of_le (BitVec.le_toInt v2) (@BitVec.toInt_lt 32 v2)
  unfold Sem.applyBinary Sem.evalIntBinary
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [CTy.isPtr, CTy.unqual, Sem.valAsInt?, hua, IntKind.signed, hb1, hb2]

private theorem applyBinary_i8_eq_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {v1 : BitVec IntKind.i8.bits} {v2 : BitVec IntKind.i32.bits} :
    Sem.applyBinary cfg tags m .eq (.int .i8 v1) (.int .i8) (.int .i32 v2) (.int .i32) =
      some (.int .i32 (if decide (v1.toInt = v2.toInt) then 1 else 0), .int .i32) := by
  have hua : IntKind.i8.usualArith .i32 = .i32 := rfl
  have h1lt : v1.toInt < 2 ^ 7 := @BitVec.toInt_lt 8 v1
  have h1ge : -(2 ^ 7 : Int) ≤ v1.toInt := BitVec.le_toInt v1
  have hb1 : v1.toInt.bmod (2 ^ IntKind.i32.bits) = v1.toInt :=
    Int.bmod_eq_of_le (by change -(2 ^ 31 : Int) ≤ _; omega) (by change _ < (2 ^ 31 : Int); omega)
  unfold Sem.applyBinary Sem.evalIntBinary Sem.cmpOrd
  simp [CTy.isPtr, CTy.unqual, Sem.valAsInt?, hua, IntKind.signed, hb1]

private theorem applyBinary_ptr_add_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {pty el : CTy} {k : Nat}
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = .int .i8)
    (hb : m.blocks b = some blk) (hlo : 0 ≤ off.toInt + k) (hhi : off.toInt + k ≤ blk.size)
    (hk31 : k < 2 ^ 31) :
    Sem.applyBinary cfg tags m .add (.ptr b off) pty
      (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32) =
      some (.ptr b (Int64.ofInt (off.toInt + k)), pty.unqual) := by
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hval : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) = some (.i32, (k : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, ↓reduceIte, hki]
  have hadd := evalPtrAdd_i8 (cfg := cfg) (tags := tags) hel hb hlo hhi
  unfold Sem.applyBinary
  simp only [hpty, hval, hadd, CTy.isPtr, Bool.true_or, ↓reduceIte, Option.map_some]

private def ppForBodyStmts : List AnnStmt :=
  match ((ppAnnStmts (fun _ _ _ => True)).drop 24).head? with
  | some (.forLoop _ _ _ (.block ss) _ _) => ss
  | _ => []

private theorem pp_arith_step {a b : Int} {consumed dest_off pplen0 n k d : Nat}
    (hk : (k : Int) ≤ a) (hab : b = a - k)
    (hcons : consumed + a.toNat = pplen0)
    (hdest : dest_off + a.toNat ≤ pplen0 + 4) (hn : n = a.toNat) (hd : d ≤ k) :
    (0 < k → b.toNat < n) ∧ 0 ≤ b ∧ (consumed + k) + b.toNat = pplen0 ∧
    (dest_off + d) + b.toNat ≤ pplen0 + 4 := by
  refine ⟨fun _ => by omega, by omega, by omega, by omega⟩

private theorem i32_subk_bounds (v : BitVec IntKind.i32.bits) (k : Nat)
    (hk : (k : Int) ≤ v.toInt) (hk31 : k < 2 ^ 31) :
    (decide (IntKind.i32.minVal ≤ v.toInt - (BitVec.ofInt IntKind.i32.bits k).toInt) = true ∧
     decide (v.toInt - (BitVec.ofInt IntKind.i32.bits k).toInt ≤ IntKind.i32.maxVal) = true) ∧
    (v - BitVec.ofInt IntKind.i32.bits k).toInt = v.toInt - k := by
  have hlt : v.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 v
  have hmin : IntKind.i32.minVal = -(2 ^ 31 : Int) := rfl
  have hmax : IntKind.i32.maxVal = 2 ^ 31 - 1 := rfl
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨⟨decide_eq_true (by rw [hmin, hki]; omega), decide_eq_true (by rw [hmax, hki]; omega)⟩, ?_⟩
  rw [BitVec.toInt_sub, hki]
  exact Int.bmod_eq_of_le (by change -(2 ^ 31 : Int) ≤ _; omega) (by change _ < (2 ^ 31 : Int); omega)

private theorem i32_sub1_bounds (v : BitVec IntKind.i32.bits) (hpos : 0 < v.toInt) :
    decide (IntKind.i32.minVal ≤ v.toInt + (BitVec.ofInt IntKind.i32.bits (-1)).toInt) = true ∧
    decide (v.toInt + (BitVec.ofInt IntKind.i32.bits (-1)).toInt ≤ IntKind.i32.maxVal) = true := by
  have hlt : v.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 v
  have hmin : IntKind.i32.minVal = -(2 ^ 31 : Int) := rfl
  have hmax : IntKind.i32.maxVal = 2 ^ 31 - 1 := rfl
  have hn1 : (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 := by
    change (BitVec.ofInt 32 (-1)).toInt = -1
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  exact ⟨decide_eq_true (by rw [hmin, hn1]; omega), decide_eq_true (by rw [hmax, hn1]; omega)⟩

/-- Default tail of `RTMP_ParsePlaypath`'s loop body: `*destptr++ = *p++; pplen--;`. -/
private theorem pp_loop_default_step {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    {specs : SpecEnv prog strict ext}
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_pp off_p : Int64} {slen_pp pplen0 sb dest_off consumed n : Nat}
    {s0 : SymState} {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none)
    (hR_out : R.outV = .ptr bo oo) (hR_sn : R.streamname = .ptr sb 0)
    (hR_pp : R.ppstart = .ptr b_in off_pp) (hR_p : R.p = .ptr b_in off_p)
    (hR_dp : R.destptr = .ptr sb (Int64.ofInt dest_off))
    (hpost : PPFramePost prog.tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off)
    (hpos : 0 < R.pplen.toInt)
    (hcons : consumed + R.pplen.toInt.toNat = pplen0)
    (hoffp : off_p = Int64.ofInt (off_pp.toInt + consumed))
    (hdest_le : dest_off + R.pplen.toInt.toNat ≤ pplen0 + 4)
    (hn : n = R.pplen.toInt.toNat)
    (hext_ok : R.subExt ≠ 0 → ∃ ext_off, R.ext = .ptr b_in ext_off ∧
      0 ≤ ext_off.toInt ∧ ext_off.toInt.toNat ≤ off_pp.toInt.toNat + slen_pp)
    {k : ContPost}
    (hk : ∀ s', ppMeas s' < n ∧
      PPLoopInv prog.tags m0 bo oo os0 b_in pplen0 sb s0 (ppMeas s') s' → k.normal s') :
    vcStmtListGen true prog strict specs.toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      (ppForBodyStmts.drop 2) := by
  obtain ⟨sblk, hsb, hsk, hsp, hssz, _⟩ := hpost.sb_blk
  obtain ⟨blk_in, hbin, h0_pp, hlt_pp, _, _⟩ := strlenAt_full hpost.pp_str
  have hcons_lt : consumed < slen_pp := by have := hpost.pplen0_str; omega
  have hlim_c : off_pp.toInt.toNat + consumed < ptrDiffLimit :=
    Nat.lt_of_lt_of_le (by omega) blk_in.sizeLt
  have hoffp_i : off_p.toInt = off_pp.toInt + consumed := by
    rw [hoffp]; exact int64_ofInt_add_toInt h0_pp hlim_c
  obtain ⟨blk_in', vbyte, hbin', _, _, hrd_p⟩ :=
    strlenAt_readVal_i8 (tags := prog.tags) hpost.pp_str (Nat.le_of_lt hcons_lt) (ty := .int .i8) rfl
  rw [hbin] at hbin'; cases hbin'
  rw [← hoffp] at hrd_p
  let vb : BitVec IntKind.i8.bits := vbyte.toBitVec
  have hrd_p' : Sem.readVal prog.tags m b_in off_p (.int .i8) = some (.int .i8 vb) := hrd_p
  have hlim_d : dest_off < ptrDiffLimit := by have := hpost.pplen0_le; have := ptrDiffLimit_eq; omega
  have hdo_i : (Int64.ofInt dest_off).toInt = dest_off :=
    int64_ofInt_toInt (by omega) (by have := ptrDiffLimit_eq; omega)
  have hdo_n : (Int64.ofInt dest_off).toInt.toNat = dest_off := by rw [hdo_i]; omega
  have hdest_lt : dest_off < pplen0 + 5 := by omega
  have hin_sb : Mem.inBounds sblk (Int64.ofInt dest_off) 1 = true :=
    inBounds_iff.mpr ⟨by rw [hdo_i]; omega, by rw [hdo_n, hssz]; omega⟩
  have hadd_dp : Sem.applyBinary strict prog.tags m .add (.ptr sb (Int64.ofInt dest_off)) strTy
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
      some (.ptr sb (Int64.ofInt ((dest_off + 1 : Nat) : Int)), strTy) := by
    have h := applyBinary_ptr_add_i32 (cfg := strict) (tags := prog.tags) (pty := strTy) (el := .int .i8) (k := 1)
      rfl rfl hsb (by rw [hdo_i]; omega) (by rw [hdo_i, hssz]; omega) (by omega)
    rw [show ((1 : Nat) : Int) = 1 from rfl, int64_succ_nat hlim_d] at h; exact h
  have hadd_p : Sem.applyBinary strict prog.tags m .add (.ptr b_in off_p) strTy
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
      some (.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int))), strTy) := by
    have h := applyBinary_ptr_add_i32 (cfg := strict) (tags := prog.tags) (pty := strTy) (el := .int .i8) (k := 1)
      rfl rfl hbin (by rw [hoffp_i]; omega) (by rw [hoffp_i]; omega) (by omega)
    rw [show ((1 : Nat) : Int) = 1 from rfl, hoffp_i,
        show off_pp.toInt + ↑consumed + 1 = off_pp.toInt + ↑(consumed + 1) by omega] at h
    exact h
  obtain ⟨m1, hw1_v, hw1_b⟩ := writeVal_i8_some hsb hsp hin_sb vb
  have hpost1 : PPFramePost prog.tags m0 m1 bo oo b_in off_pp slen_pp pplen0 sb (dest_off + 1) :=
    hpost.write_sb_byte hbin0 hw1_b hdest_lt
  let pplen' : BitVec IntKind.i32.bits := R.pplen + BitVec.ofInt IntKind.i32.bits (-1)
  have hneg1_i : (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 := by
    change (BitVec.ofInt 32 (-1)).toInt = -1
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hpplen'_i : pplen'.toInt = R.pplen.toInt - 1 := by
    have hlt : R.pplen.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 R.pplen
    have heq : pplen' = R.pplen + BitVec.ofInt IntKind.i32.bits (-1) := rfl
    rw [heq, BitVec.toInt_add, hneg1_i]
    exact Int.bmod_eq_of_le (by change -(2 ^ 31 : Int) ≤ _; omega) (by change _ < (2 ^ 31 : Int); omega)
  let R' : PPRegs :=
    { R with
      destptr := .ptr sb (Int64.ofInt ((dest_off + 1 : Nat) : Int))
      p := .ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int)))
      pplen := pplen' }
  have hbv8 : BitVec.ofInt IntKind.i8.bits vb.toInt = vb := BitVec.ofInt_toInt
  dsimp only [ppForBodyStmts, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
    parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
  simp only [PPRegs.toEnv, hR_dp, hR_p]
  iterate 16 vc_unfold
  rw [hadd_dp]
  dsimp only
  refine ⟨Or.inr ⟨sb, _, rfl⟩, ?_⟩
  apply vcBindVal_ptr_intro
  refine ⟨by decide, ?_⟩
  rw [hadd_p]
  dsimp only
  refine ⟨Or.inr ⟨b_in, _, rfl⟩, ?_⟩
  apply vcBindVal_ptr_intro
  refine ⟨⟨blk_in, hbin⟩, ?_⟩
  rw [hrd_p']
  dsimp only
  refine ⟨⟨sblk, hsb⟩, ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.isVoid, CTy.unqual, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    Sem.ofIntCast, valIntNum, IntKind.signed, hbv8]
  refine ⟨⟨vb, rfl⟩, ?_⟩
  rw [hw1_v]
  dsimp only
  refine ⟨i32_sub1_bounds R.pplen hpos, ⟨pplen', rfl⟩, ?_⟩
  intro bv' hbv'
  rw [hbv']
  have hst_eq : SymState.mk
      [("pplen", Val.int IntKind.i32 pplen', CTy.int IntKind.i32),
       ("p", Val.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int))), strTy),
       ("destptr", Val.ptr sb (Int64.ofInt ((dest_off + 1 : Nat) : Int)), strTy),
       ("streamname", R.streamname, strTy), ("ppstart", R.ppstart, cstrTy),
       ("ext", R.ext, cstrTy), ("q", R.q, cstrTy), ("temp", R.temp, cstrTy),
       ("playpath", R.playpath, cstrTy),
       ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
       ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
       ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
       ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
      [] m1 os0 =
      SymState.mk R'.toEnv [] m1 os0 := rfl
  change k.normal (SymState.mk
      [("pplen", Val.int IntKind.i32 pplen', CTy.int IntKind.i32),
       ("p", Val.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int))), strTy),
       ("destptr", Val.ptr sb (Int64.ofInt ((dest_off + 1 : Nat) : Int)), strTy),
       ("streamname", R.streamname, strTy), ("ppstart", R.ppstart, cstrTy),
       ("ext", R.ext, cstrTy), ("q", R.q, cstrTy), ("temp", R.temp, cstrTy),
       ("playpath", R.playpath, cstrTy),
       ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
       ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
       ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
       ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
      [] m1 os0)
  rw [hst_eq]
  apply hk
  obtain ⟨hmeas, hge0, hcons', hdest'⟩ :=
    pp_arith_step (k := 1) (d := 1) (Int.add_one_le_iff.mpr hpos) hpplen'_i hcons hdest_le hn (Nat.le_refl 1)
  refine ⟨by rw [ppMeas_toEnv]; exact hmeas (Nat.zero_lt_one), ?_⟩
  exact ⟨R', off_pp, Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int)), slen_pp,
    dest_off + 1, consumed + 1, rfl, rfl, rfl, hR_out, hR_sn, hR_pp, rfl, rfl, hpost1,
    hge0, hcons', rfl, hdest', by rw [ppMeas_toEnv], hext_ok⟩

/-! ### 4.1 Stack `unsigned int c = 0`, `sscanf` readback, and `pp_loop_pct_step` / `pp_for_loop` -/

private theorem vcStmtListGen_split1 {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {hd : AnnStmt} {tl : List AnnStmt}
    (hno1 : ∀ lbl, AnnStmt.annHasLabelList lbl [hd] = false)
    (hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (h : vcStmtGen strict prog cfg contracts baseEnv retTy
      { k with normal := fun s' => vcStmtListGen strict prog cfg contracts baseEnv retTy k s' tl } s hd) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl) :=
  vcStmtListGen_append hno1 hno2 (by rwa [vcStmtListGen_singleton_mk]) (fun _ h => h)

private theorem writeVal_u32_allocAt {m : Mem} {bid : BlockId} {hle : m.nextBlock ≤ bid}
    {base : UInt64} {hsz : 4 < ptrDiffLimit} {hal : 0 < 4} {hba : base.toNat % 4 = 0}
    (v : BitVec IntKind.u32.bits) :
    let m1 := allocAt m bid hle 4 4 .rw .stack base (fun _ => .undef) hsz hal hba
    ∃ m2, Sem.writeVal m1 bid 0 (.int .u32) (.int .u32 v) = some m2 ∧
      m1.writeBytes bid 0 (Mem.encodeInt .u32 v) = some m2 ∧
      TypedCell [] m2 (.ptr bid 0) (.int .u32) := by
  intro m1
  have hb1 : m1.blocks bid = some ⟨4, 4, .rw, .stack, base, fun _ => .undef, hsz, hal, hba⟩ :=
    allocAt_blocks_eq ..
  have hin1 : Mem.inBounds ⟨4, 4, .rw, .stack, base, fun _ => .undef, hsz, hal, hba⟩ 0 4 = true := by
    rw [inBounds_iff]; refine ⟨by decide, ?_⟩; change 0 + 4 ≤ 4; omega
  have hal1 : Mem.isAligned ⟨4, 4, .rw, .stack, base, fun _ => .undef, hsz, hal, hba⟩ 0 4 = true := by
    unfold Mem.isAligned
    have h0 : (0 : Int64).toInt = 0 := rfl
    simp only [h0, Int.toNat_zero, Nat.add_zero, hba]; decide
  have hlen : (Mem.encodeInt .u32 v).length = 4 := C99.Proof.encodeInt_length .u32 v
  obtain ⟨m2, hwb⟩ := C99.Proof.writeBytes_eq_some hb1 rfl (by rw [hlen]; exact hin1)
  have hwv : Sem.writeVal m1 bid 0 (.int .u32) (.int .u32 v) = some m2 := by
    have hbv : BitVec.ofInt IntKind.u32.bits (v.toNat : Int) = v := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
      have hlt : v.toNat < 2 ^ 32 := v.isLt
      change ((v.toNat : Int) % (2 ^ 32 : Int)).toNat = v.toNat; omega
    have hu32_al : IntKind.u32.align = 4 := rfl
    unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, CTy.unqual, CTy.intKind?,
      Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, hbv, hb1,
      hu32_al, hal1, bind, Option.bind]
    exact hwb
  have hsz_u32 : sizeofTy [] (.int .u32) = 4 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have hal_u32 : alignofTy [] (.int .u32) = 4 := by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
  have htc1 : TypedCell [] m1 (.ptr bid 0) (.int .u32) :=
    ⟨bid, 0, _, rfl, hb1, rfl, by rw [hsz_u32]; exact hin1, by rw [hal_u32]; exact hal1⟩
  exact ⟨m2, hwv, hwb, typedCell_of_writeBytes htc1 hwb⟩

private theorem readVal_u32_of_written {tags : TypeEnv} {m : Mem} {bc : BlockId} {blk blk' : Block}
    {v : BitVec IntKind.u32.bits}
    (hb : m.blocks bc = some blk') (hsz : blk.size = 4) (hba : blk.baseAddr.toNat % 4 = 0)
    (hwa : BlockWrittenAt blk blk' 0 (Mem.encodeInt .u32 v)) :
    Sem.readVal tags m bc 0 (.int .u32) = some (.int .u32 v) := by
  have hsz' : blk'.size = 4 := hwa.1.1.trans hsz
  have hba' : blk'.baseAddr.toNat % 4 = 0 := by rw [hwa.1.2.2.2.2]; exact hba
  have hu32_al : IntKind.u32.align = 4 := rfl
  have hu32_by : IntKind.u32.bytes = 4 := rfl
  have hal' : Mem.isAligned blk' 0 IntKind.u32.align = true := by
    rw [hu32_al]; unfold Mem.isAligned
    have h0 : (0 : Int64).toInt = 0 := rfl
    simp only [h0, Int.toNat_zero, Nat.add_zero, hba']; decide
  have hin' : Mem.inBounds blk' 0 4 = true := by
    rw [inBounds_iff]; refine ⟨by decide, ?_⟩; change 0 + 4 ≤ blk'.size; omega
  have hlen : (Mem.encodeInt .u32 v).length = 4 := C99.Proof.encodeInt_length .u32 v
  have hrb : m.readBytes bc 0 IntKind.u32.bytes = some (Mem.encodeInt .u32 v) := by
    rw [hu32_by]; unfold Mem.readBytes
    rw [hb]; simp only [hin', guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have h0 : (0 : Int64).toInt = 0 := rfl
    simp only [h0, Int.toNat_zero, Nat.zero_add]
    rw [hwa.2 i, h0, Int.toNat_zero, Nat.sub_zero, Nat.zero_add]
    have hcond : 0 ≤ i ∧ i < (Mem.encodeInt .u32 v).length := ⟨Nat.zero_le _, by omega⟩
    simp only [hcond, and_self, ↓reduceIte, List.getElem?_eq_getElem hi2, Option.getD_some]
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hb, hal', guard_true, hrb, C99.Proof.decodeInt_encodeInt,
    bind, Option.bind, pure, Pure.pure]

private theorem evalPtrAdd_cstr_step {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off_pp : Int64} {blk : Block} {consumed k : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off_pp.toInt)
    (hlim : off_pp.toInt.toNat + consumed < ptrDiffLimit)
    (hhi : off_pp.toInt.toNat + consumed + k ≤ blk.size) (hk31 : k < 2 ^ 31) :
    Sem.applyBinary cfg tags m .add (.ptr b (Int64.ofInt (off_pp.toInt + consumed))) strTy
      (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32) =
      some (.ptr b (Int64.ofInt (off_pp.toInt + ((consumed + k : Nat) : Int))), strTy) := by
  have hi := int64_ofInt_add_toInt h0 hlim
  have h := applyBinary_ptr_add_i32 (cfg := cfg) (tags := tags) (pty := strTy) (el := .int .i8) (k := k)
    rfl rfl hb (by rw [hi]; omega) (by rw [hi]; omega) hk31
  rw [hi, show off_pp.toInt + ↑consumed + ↑k = off_pp.toInt + ↑(consumed + k) by omega] at h
  exact h

private theorem vcBinary_i32_eq_false {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {r : BitVec 32} {k : Nat} (hk31 : k < 2 ^ 31) (hne : r.toInt ≠ k) {Kt Kf : Prop}
    (hf : Kf) :
    vcBinary cfg tags m .eq (.int .i32 r) (.int .i32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32)
      (fun rv _ => vcBranch rv Kt Kf) := by
  let r' : BitVec IntKind.i32.bits := r
  have hr' : r'.toInt ≠ k := hne
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hne' : ¬ decide ((r'.toInt == (k : Int)) = true) = true := fun h =>
    hr' (beq_iff_eq.mp (of_decide_eq_true h))
  change vcBinary cfg tags m .eq (.int .i32 r') (.int .i32)
    (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32) (fun rv _ => vcBranch rv Kt Kf)
  iterate 4 vc_unfold
  rw [hki, ite_eq_right (fun h => False.elim (hne' h))]
  exact ⟨fun h => False.elim (h rfl), fun _ => hf⟩

/-- Helper: `if (*p == '%' && pplen >= 3) { unsigned int c = 0; if (sscanf(p + 1, "%02x", &c) == 1) { ... continue; } }`
followed by `*destptr++ = *p++; pplen--;`. -/
private theorem pp_loop_pct_step {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_pp off_p : Int64} {slen_pp pplen0 sb dest_off consumed n : Nat}
    {s0 : SymState} {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none)
    (hR_out : R.outV = .ptr bo oo) (hR_sn : R.streamname = .ptr sb 0)
    (hR_pp : R.ppstart = .ptr b_in off_pp) (hR_p : R.p = .ptr b_in off_p)
    (hR_dp : R.destptr = .ptr sb (Int64.ofInt dest_off))
    (hpost : PPFramePost prog.tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off)
    (hpos : 0 < R.pplen.toInt)
    (hcons : consumed + R.pplen.toInt.toNat = pplen0)
    (hoffp : off_p = Int64.ofInt (off_pp.toInt + consumed))
    (hdest_le : dest_off + R.pplen.toInt.toNat ≤ pplen0 + 4)
    (hn : n = R.pplen.toInt.toNat)
    (hext_ok : R.subExt ≠ 0 → ∃ ext_off, R.ext = .ptr b_in ext_off ∧
      0 ≤ ext_off.toInt ∧ ext_off.toInt.toNat ≤ off_pp.toInt.toNat + slen_pp)
    {k : ContPost}
    (hk_norm : ∀ s', ppMeas s' < n ∧
      PPLoopInv prog.tags m0 bo oo os0 b_in pplen0 sb s0 (ppMeas s') s' → k.normal s')
    (hk_cont : ∀ s', ppMeas s' < n ∧
      PPLoopInv prog.tags m0 bo oo os0 b_in pplen0 sb s0 (ppMeas s') s' → k.onContinue s') :
    vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      (ppForBodyStmts.drop 1) := by
  have hdef : vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 } (ppForBodyStmts.drop 2) :=
    pp_loop_default_step hbin0 hR_out hR_sn hR_pp hR_p hR_dp hpost hpos hcons hoffp hdest_le hn
      hext_ok hk_norm
  obtain ⟨sblk, hsb, _, hsp, hssz, _⟩ := hpost.sb_blk
  obtain ⟨blk_in, hbin, h0_pp, hlt_pp, _, _⟩ := strlenAt_full hpost.pp_str
  have hcons_lt : consumed < slen_pp := by have := hpost.pplen0_str; omega
  have hlim_c : off_pp.toInt.toNat + consumed < ptrDiffLimit :=
    Nat.lt_of_lt_of_le (by omega) blk_in.sizeLt
  obtain ⟨blk_in', vbyte, hbin', _, _, hrd_p⟩ :=
    strlenAt_readVal_i8 (tags := prog.tags) hpost.pp_str (Nat.le_of_lt hcons_lt) (ty := .int .i8) rfl
  rw [hbin] at hbin'; cases hbin'
  rw [← hoffp] at hrd_p
  let vb : BitVec IntKind.i8.bits := vbyte.toBitVec
  have hrd_p' : Sem.readVal prog.tags m b_in off_p (.int .i8) = some (.int .i8 vb) := hrd_p
  have h3_i : (BitVec.ofInt IntKind.i32.bits 3).toInt = 3 := by decide
  -- Split off stmt 1 from ppForBodyStmts.drop 1 (keeping `tl2` opaque!)
  let s1 := match ppForBodyStmts.drop 1 with | s :: _ => s | [] => .nop
  let tl2 := ppForBodyStmts.drop 2
  have hlist : ppForBodyStmts.drop 1 = s1 :: tl2 := rfl
  rw [hlist]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  dsimp only [s1, ppForBodyStmts, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
    parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
  simp only [PPRegs.toEnv, hR_p]
  iterate 8 vc_unfold
  refine ⟨⟨blk_in, hbin⟩, ?_⟩
  rw [hrd_p']
  dsimp only
  iterate 6 vc_unfold
  -- Short-circuit `*p == '%' && pplen >= 3`
  constructor
  · intro _
    constructor
    · intro hge3_nz
      have hge3 : 3 ≤ R.pplen.toInt := by
        rw [h3_i] at hge3_nz
        exact Classical.byContradiction fun hlt3 => by
          have hnot : ¬ (R.pplen.toInt ≥ 3) := by omega
          simp only [hnot, decide_false] at hge3_nz
          exact hge3_nz rfl
      refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
      -- Enter `.block [stackDecl "c" u32 0, if (sscanf(p+1, "%02x", &c) == 1) { ... }]`
      have hcont_c : (["c"].contains "c") = true := rfl
      simp only [hcont_c, ↓reduceIte]
      iterate 10 vc_unfold
      have hsz_u32 : sizeofTy prog.tags (.int .u32) = 4 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
      have hal_u32 : alignofTy prog.tags (.int .u32) = 4 := by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
      simp only [hsz_u32, hal_u32]
      have hsz4 : max 1 4 < ptrDiffLimit := by have := ptrDiffLimit_eq; omega
      have hal4 : 0 < max 1 4 := by decide
      refine ⟨hsz4, hal4, ⟨0, rfl⟩, ?_⟩
      intro bid_c hle_c base_c hba_c
      have hsz4' : 4 < ptrDiffLimit := hsz4
      have hal4' : 0 < 4 := hal4
      have hba4' : base_c.toNat % 4 = 0 := hba_c
      obtain ⟨m_c, hw_c_v, hw_c_b, htc_c⟩ :=
        writeVal_u32_allocAt (m := m) (bid := bid_c) (hle := hle_c) (base := base_c)
          (hsz := hsz4') (hal := hal4') (hba := hba4') 0
      -- Show bid_c is fresh w.r.t. m0, bo, sb, b_in
      have h0_c : m0.blocks bid_c = none := m0.fresh _ (Nat.le_trans hpost.next_le hle_c)
      have hc_ne_bo : bid_c ≠ bo := fun heq => hpost.bo_live (heq ▸ h0_c)
      have hc_ne_sb : bid_c ≠ sb := Nat.ne_of_gt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hsb) hle_c)
      have hc_ne_bin : bid_c ≠ b_in := Nat.ne_of_gt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hbin) hle_c)
      let m_c0 := allocAt m bid_c hle_c 4 4 .rw .stack base_c (fun _ => .undef) hsz4' hal4' hba4'
      have hpost_c0 : PPFramePost prog.tags m0 m_c0 bo oo b_in off_pp slen_pp pplen0 sb dest_off :=
        hpost.of_allocAt_nonheap (by decide)
      obtain ⟨hnext_c, hne_c, _, blkC0, blkC1, hbC0, _, _, hbC1, hwaC⟩ := writeBytes_spec hw_c_b
      have hpost_c : PPFramePost prog.tags m0 m_c bo oo b_in off_pp slen_pp pplen0 sb dest_off :=
        hpost_c0.of_other_write h0_c hc_ne_bo hc_ne_sb hc_ne_bin hbC0 (Nat.le_of_eq hnext_c.symm) hne_c
          (fun blk hb => by rw [hbC0] at hb; cases hb; exact ⟨blkC1, hbC1, hwaC⟩)
      change match Sem.writeVal m_c0 bid_c 0 (.int .u32) (.int .u32 0) with | none => False | some m2 => _
      rw [hw_c_v]; dsimp only
      -- Evaluate `if (sscanf(p + 1, "%02x", &c) == 1)`
      have hno_g : baseEnv.lookup "sscanf" = none := hP.noGlobal "sscanf" (by simp)
      have hno_e : Sem.enumConst? prog.tags "sscanf" = none := hP.noEnum "sscanf" (by simp)
      simp only [hno_g, hno_e, hP.proto_sscanf, parseurlExtSpecs, sscanfHexSpec,
        CallSpec.of_rel, Option.map_some, List.map, CTy.unqual]
      refine ⟨trivial, trivial, trivial, trivial, ?_⟩
      -- Arg 1: p + 1
      have hbin_c : m_c.blocks b_in = some blk_in := by
        have := (hne_c b_in hc_ne_bin.symm).trans (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hc_ne_bin.symm)
        exact this.trans hbin
      have hcons1_le : consumed + 1 ≤ slen_pp := by have := hpost.pplen0_str; omega
      have hadd_p1 : Sem.applyBinary strict prog.tags m_c .add (.ptr b_in off_p) strTy
          (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
          some (.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int))), strTy) := by
        rw [hoffp]; exact evalPtrAdd_cstr_step (k := 1) hbin_c h0_pp hlim_c (by omega) (by decide)
      rw [hadd_p1]; dsimp only
      -- Arg 2: "%02x" string literal
      have hlen_fmt : "%02x".utf8ByteSize = 4 := rfl
      have hsz_fmt : "%02x".utf8ByteSize + 1 < ptrDiffLimit := by
        rw [hlen_fmt]; have := ptrDiffLimit_eq; omega
      refine ⟨hsz_fmt, fun bid_f hle_f base_f => ?_⟩
      let m_f := allocAt m_c bid_f hle_f ("%02x".utf8ByteSize + 1) 1 .ro .global base_f
        (fun i => .byte (("%02x".toUTF8[i]?).getD 0)) hsz_fmt (by decide) (Nat.mod_one _)
      have hpost_f : PPFramePost prog.tags m0 m_f bo oo b_in off_pp slen_pp pplen0 sb dest_off :=
        hpost_c.of_allocAt_nonheap (by decide)
      have hbf_ne_c : bid_c ≠ bid_f :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hbC1) hle_f)
      have htc_cf : TypedCell [] m_f (.ptr bid_c 0) (.int .u32) :=
        typedCell_of_blocks_eq htc_c (fun b hb => by
          by_cases hbe : b = bid_f
          · subst hbe; exact False.elim (hb (m_c.fresh _ hle_f))
          · exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbe)
      have hmc_f : m_f.blocks bid_c = some blkC1 :=
        (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hbf_ne_c).trans hbC1
      -- Arg 3: &c = .ptr bid_c 0
      iterate 6 vc_unfold
      have hco : Sem.coerceCallArgs m_f [cstrTy, cstrTy] true
          [(.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int))), strTy),
           (.ptr bid_f 0, cstrTy), (.ptr bid_c 0, .ptr (.int .u32))] =
          some [.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int))),
                .ptr bid_f 0, .ptr bid_c 0] := by
        simp [Sem.coerceCallArgs, Sem.castVal, Sem.promoteVariadicArg,
          CTy.isVoid, CTy.unqual, CTy.intKind?, cstrTy, strTy]
      rw [hco]; dsimp only
      -- Precondition of sscanfHexSpec
      have hstr_p1 : m_f.strlenAt b_in (Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int))) =
          some (slen_pp - (consumed + 1)) :=
        strlenAt_suffix hpost_f.pp_str hcons1_le
      have ⟨_, hfmt_rb, _⟩ := allocAt_strLit_props (m := m_c) (bid := bid_f) (hle := hle_f)
        (base := base_f) (str := "%02x") (hsz := hsz_fmt) (by decide)
      refine ⟨⟨b_in, bid_f, bid_c, Int64.ofInt (off_pp.toInt + ((consumed + 1 : Nat) : Int)),
        0, 0, slen_pp - (consumed + 1), rfl, hstr_p1, hfmt_rb, htc_cf⟩, ?_⟩
      intro rv m_s os_s ⟨hos_s, hle_s, _, _, bc', _, _, oc', hargs_s, hsc_cases⟩
      subst os_s
      injection hargs_s with _ h1; injection h1 with _ h2; injection h2 with h3
      injection h3 with hbc_eq hoc_eq; subst bc' oc'
      -- Now compare rv == 1
      rcases hsc_cases with ⟨r, rfl, hr_ne1, hmem_u⟩ | ⟨rfl, hne_s, cv, hwr_s⟩
      · -- sscanf returned r != 1 -> exitBlock frees [bid_c] -> fall through to pp_loop_default_step!
        have hpost_s : PPFramePost prog.tags m0 m_s bo oo b_in off_pp slen_pp pplen0 sb dest_off :=
          hpost_f.of_memUnchanged hmem_u
        have hpost_fr : PPFramePost prog.tags m0 (m_s.freeStack [bid_c]) bo oo b_in off_pp slen_pp pplen0 sb dest_off :=
          hpost_s.of_freeStack_fresh h0_c hc_ne_bo hc_ne_sb hc_ne_bin
        iterate 6 vc_unfold
        apply vcBinary_i32_eq_false (k := 1) (by decide) hr_ne1
        have hfr_eq : List.map (fun x => x.snd.fst) (List.take 1 [("c", bid_c, CTy.int IntKind.u32)]) = [bid_c] := rfl
        have hreg_drop : List.drop (14 - 14) R.toEnv = R.toEnv := rfl
        simpa [PPRegs.toEnv, hR_p, hfr_eq, hreg_drop] using
          pp_loop_default_step hbin0 hR_out hR_sn hR_pp hR_p hR_dp hpost_fr hpos hcons hoffp
            hdest_le hn hext_ok hk_norm
      · -- sscanf returned 1! Execute `*destptr++ = (char)c; pplen -= 3; p += 3; continue;`
        have hpost_s : PPFramePost prog.tags m0 m_s bo oo b_in off_pp slen_pp pplen0 sb dest_off :=
          hpost_f.of_other_write h0_c hc_ne_bo hc_ne_sb hc_ne_bin hmc_f hle_s hne_s
            (fun blk hb => by rw [hmc_f] at hb; cases hb; exact hwr_s blkC1 hmc_f)
        obtain ⟨blkC2, hmc_s, hwaC2⟩ := hwr_s blkC1 hmc_f
        have hblkC0_eq : blkC0 = ⟨4, 4, .rw, .stack, base_c, fun _ => .undef, hsz4', hal4', hba4'⟩ := by
          rw [allocAt_blocks_eq] at hbC0; exact Option.some.inj hbC0.symm
        have hszC1 : blkC1.size = 4 := by rw [hwaC.1.1, hblkC0_eq]
        have hbaC1 : blkC1.baseAddr.toNat % 4 = 0 := by rw [hwaC.1.2.2.2.2, hblkC0_eq]; exact hba4'
        let cv' : BitVec IntKind.u32.bits := cv
        have hrd_c : Sem.readVal prog.tags m_s bid_c 0 (.int .u32) = some (.int .u32 cv') :=
          readVal_u32_of_written hmc_s hszC1 hbaC1 hwaC2
        -- Prepare *destptr++ = (char)c, pplen -= 3, p += 3 BEFORE vc_unfold
        obtain ⟨sblk_s, hsb_s, _, hsp_s, hssz_s, _⟩ := hpost_s.sb_blk
        obtain ⟨blk_in_s, hbin_s, _, hlt_pp_s, _, _⟩ := strlenAt_full hpost_s.pp_str
        have hlim_d : dest_off < ptrDiffLimit := by have := hpost_s.pplen0_le; have := ptrDiffLimit_eq; omega
        have hdo_i : (Int64.ofInt dest_off).toInt = dest_off :=
          int64_ofInt_toInt (by omega) (by have := ptrDiffLimit_eq; omega)
        have hdo_n : (Int64.ofInt dest_off).toInt.toNat = dest_off := by rw [hdo_i]; omega
        have hdest_lt : dest_off < pplen0 + 5 := by omega
        have hin_sb : Mem.inBounds sblk_s (Int64.ofInt dest_off) 1 = true :=
          inBounds_iff.mpr ⟨by rw [hdo_i]; omega, by rw [hdo_n, hssz_s]; omega⟩
        have hadd_dp : Sem.applyBinary strict prog.tags m_s .add (.ptr sb (Int64.ofInt dest_off)) strTy
            (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
            some (.ptr sb (Int64.ofInt ((dest_off + 1 : Nat) : Int)), strTy) := by
          have h := applyBinary_ptr_add_i32 (cfg := strict) (tags := prog.tags) (pty := strTy) (el := .int .i8) (k := 1)
            rfl rfl hsb_s (by rw [hdo_i]; omega) (by rw [hdo_i, hssz_s]; omega) (by decide)
          rw [show ((1 : Nat) : Int) = 1 from rfl, int64_succ_nat hlim_d] at h; exact h
        let cb : BitVec IntKind.i8.bits := BitVec.ofInt IntKind.i8.bits (cv'.toNat : Int)
        have hcb_id : BitVec.ofInt IntKind.i8.bits cb.toInt = cb := BitVec.ofInt_toInt
        obtain ⟨m_w, hw_v, hw_b⟩ := writeVal_i8_some hsb_s hsp_s hin_sb cb
        have hpost_w : PPFramePost prog.tags m0 m_w bo oo b_in off_pp slen_pp pplen0 sb (dest_off + 1) :=
          hpost_s.write_sb_byte hbin0 hw_b hdest_lt
        let pplen3 : BitVec IntKind.i32.bits := R.pplen - BitVec.ofInt IntKind.i32.bits 3
        obtain ⟨hsub3_bnds, hpplen3_i⟩ := i32_subk_bounds R.pplen 3 hge3 (by decide)
        have hbin_w : m_w.blocks b_in = some blk_in_s :=
          (writeBytes_blocks_ne hw_b (hpost_s.sb_ne_bin hbin0).symm).trans hbin_s
        have hcons3_le : off_pp.toInt.toNat + consumed + 3 ≤ blk_in_s.size := by
          have := hpost_s.pplen0_str; omega
        have hadd_p3 : Sem.applyBinary strict prog.tags m_w .add (.ptr b_in off_p) strTy
            (.int .i32 (BitVec.ofInt IntKind.i32.bits 3)) (.int .i32) =
            some (.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 3 : Nat) : Int))), strTy) := by
          rw [hoffp]; exact evalPtrAdd_cstr_step (k := 3) hbin_w h0_pp hlim_c hcons3_le (by decide)
        have hpost_fr : PPFramePost prog.tags m0 (m_w.freeStack [bid_c]) bo oo b_in off_pp slen_pp pplen0 sb (dest_off + 1) :=
          hpost_w.of_freeStack_fresh h0_c hc_ne_bo hc_ne_sb hc_ne_bin
        obtain ⟨hmeas3, hge0_3, hcons3', hdest3'⟩ :=
          pp_arith_step (k := 3) (d := 1) hge3 hpplen3_i hcons hdest_le hn (by decide)
        let R3 : PPRegs :=
          { R with
            destptr := .ptr sb (Int64.ofInt ((dest_off + 1 : Nat) : Int))
            pplen := pplen3
            p := .ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 3 : Nat) : Int))) }
        iterate 6 vc_unfold
        refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
        -- Enter inner block `{ *destptr++ = (char)c; pplen -= 3; p += 3; continue; }`
        simp only [hR_dp]
        iterate 12 vc_unfold
        rw [hadd_dp]; dsimp only
        refine ⟨Or.inr ⟨sb, _, rfl⟩, ?_⟩
        apply vcBindVal_ptr_intro
        refine ⟨⟨blkC2, hmc_s⟩, ?_⟩
        rw [hrd_c]; dsimp only
        refine ⟨⟨sblk_s, hsb_s⟩, ?_⟩
        unfold vcCast vcPureCast?
        simp only [CTy.isVoid, CTy.unqual, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
          Sem.ofIntCast, valIntNum, IntKind.signed]
        have hcb_eq : BitVec.ofInt IntKind.i8.bits (BitVec.ofInt IntKind.i8.bits (cv'.toNat : Int)).toInt = cb := hcb_id
        rw [hcb_eq]
        refine ⟨⟨cb, rfl⟩, ?_⟩
        rw [hw_v]; dsimp only
        -- pplen -= 3
        refine ⟨hsub3_bnds, ⟨pplen3, rfl⟩, ?_⟩
        intro bv3 hbv3
        rw [hbv3]
        -- p += 3
        rw [hadd_p3]; dsimp only
        refine ⟨Or.inr ⟨b_in, _, rfl⟩, ?_⟩
        apply vcBindVal_ptr_intro
        -- continue!
        have hfr_eq : List.map (fun x => x.snd.fst) (List.take 1 [("c", bid_c, CTy.int IntKind.u32)]) = [bid_c] := rfl
        have hst3 : SymState.mk
            [("pplen", Val.int IntKind.i32 pplen3, CTy.int IntKind.i32),
             ("p", Val.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 3 : Nat) : Int))), strTy),
             ("destptr", Val.ptr sb (Int64.ofInt ((dest_off + 1 : Nat) : Int)), strTy),
             ("streamname", R.streamname, strTy), ("ppstart", R.ppstart, cstrTy),
             ("ext", R.ext, cstrTy), ("q", R.q, cstrTy), ("temp", R.temp, cstrTy),
             ("playpath", R.playpath, cstrTy),
             ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
             ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
             ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
             ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
            [] (m_w.freeStack [bid_c]) os0 =
            { regs := R3.toEnv, stack := [], mem := m_w.freeStack [bid_c], os := os0 } := rfl
        rw [hfr_eq]
        change k.onContinue (SymState.mk
            [("pplen", Val.int IntKind.i32 pplen3, CTy.int IntKind.i32),
             ("p", Val.ptr b_in (Int64.ofInt (off_pp.toInt + ((consumed + 3 : Nat) : Int))), strTy),
             ("destptr", Val.ptr sb (Int64.ofInt ((dest_off + 1 : Nat) : Int)), strTy),
             ("streamname", R.streamname, strTy), ("ppstart", R.ppstart, cstrTy),
             ("ext", R.ext, cstrTy), ("q", R.q, cstrTy), ("temp", R.temp, cstrTy),
             ("playpath", R.playpath, cstrTy),
             ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
             ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
             ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
             ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
            [] (m_w.freeStack [bid_c]) os0)
        rw [hst3]
        apply hk_cont
        refine ⟨by rw [ppMeas_toEnv]; exact hmeas3 (by decide), ?_⟩
        exact ⟨R3, off_pp, Int64.ofInt (off_pp.toInt + ((consumed + 3 : Nat) : Int)), slen_pp,
          dest_off + 1, consumed + 3, rfl, rfl, rfl, hR_out, hR_sn, hR_pp, rfl, rfl, hpost_fr,
          hge0_3, hcons3', rfl, hdest3', by rw [ppMeas_toEnv], hext_ok⟩
    · -- pplen < 3 -> fall through to pp_loop_default_step
      intro _
      refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
      simpa [PPRegs.toEnv, hR_p] using hdef
  · -- *p != '%' -> short-circuit false -> fall through to pp_loop_default_step
    intro _
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    simpa [PPRegs.toEnv, hR_p] using hdef

/-! ### 4.2 Self-Contained Loop Invariant `PPLoopInvTop` & `pp_for_loop` (stmt 24) -/

/-- Closed loop invariant (depends only on `tags`) linking any loop state `s` back to loop-entry
state `s0` via `dropBlks s0.mem [sb]`. -/
def PPLoopInvTop (tags : TypeEnv) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (bo b_in sb : BlockId) (oo : Int64) (pplen0 : Nat),
    s0.regs.lookup "out" = some (.ptr bo oo, avalPtrTy) ∧
    s0.regs.lookup "streamname" = some (.ptr sb 0, strTy) ∧
    (∃ off_pp0, s0.regs.lookup "ppstart" = some (.ptr b_in off_pp0, cstrTy)) ∧
    (∃ v0 : BitVec IntKind.i32.bits, s0.regs.lookup "pplen" = some (.int .i32 v0, .int .i32) ∧
      v0.toInt = pplen0) ∧
    (dropBlks s0.mem [sb]).blocks b_in ≠ none ∧
    PPLoopInv tags (dropBlks s0.mem [sb]) bo oo s0.os b_in pplen0 sb s0 n s

private theorem PPFramePost.to_loop_entry {tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off}
    (h : PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off) :
    PPFramePost tags (dropBlks m [sb]) m bo oo b_in off_pp slen_pp pplen0 sb dest_off := by
  obtain ⟨bo', _, blkO, hptrO, hbo, _, _, _⟩ := h.outCell
  injection hptrO with h1 _; subst bo'
  have hbo_ne : bo ≠ sb := h.sb_ne_bo.symm
  refine
    { next_le := by rw [dropBlks_nextBlock]; exact Nat.le_refl _
      bo_live := by
        rw [dropBlks_blocks_not_mem _ _ (by simp [hbo_ne]), hbo]; simp
      bo_kind := fun blk0 h0 => by
        rw [dropBlks_blocks_not_mem _ _ (by simp [hbo_ne])] at h0
        exact ⟨blk0, h0, rfl⟩
      sb_fresh := dropBlks_blocks_mem _ _ (by simp)
      old_eq := fun x _ hxs _ => (dropBlks_blocks_not_mem _ _ (by simp [hxs])).symm
      only_heap := fun x blk h0 hx _ => by
        by_cases hxs : x = sb
        · exact hxs
        · rw [dropBlks_blocks_not_mem _ _ (by simp [hxs])] at h0
          rw [h0] at hx; cases hx
      outCell := h.outCell
      sb_blk := h.sb_blk
      pp_str := h.pp_str
      pplen0_le := h.pplen0_le
      pplen0_str := h.pplen0_str }

private theorem PPFramePost.from_loop_exit {tags m0 m_ent m bo oo b_in off_pp0 off_pp slen_pp0 slen_pp pplen0 sb dest_off0 dest_off}
    (h0 : PPFramePost tags m0 m_ent bo oo b_in off_pp0 slen_pp0 pplen0 sb dest_off0)
    (hl : PPFramePost tags (dropBlks m_ent [sb]) m bo oo b_in off_pp slen_pp pplen0 sb dest_off) :
    PPFramePost tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off := by
  have hnext : m0.nextBlock ≤ m.nextBlock := by
    have h1 := hl.next_le; rw [dropBlks_nextBlock] at h1
    exact Nat.le_trans h0.next_le h1
  refine
    { next_le := hnext
      bo_live := h0.bo_live
      bo_kind := fun blk0 hm0 => by
        obtain ⟨blk_ent, hent, hk_ent⟩ := h0.bo_kind blk0 hm0
        have hdrop : (dropBlks m_ent [sb]).blocks bo = some blk_ent :=
          (dropBlks_blocks_not_mem _ _ (by simp [h0.sb_ne_bo.symm])).trans hent
        obtain ⟨blk', hbm, hk'⟩ := hl.bo_kind blk_ent hdrop
        exact ⟨blk', hbm, hk'.trans hk_ent⟩
      sb_fresh := h0.sb_fresh
      old_eq := fun x hxb hxs hm0x => by
        have hm_ent : m_ent.blocks x = m0.blocks x := h0.old_eq x hxb hxs hm0x
        have hdrop : (dropBlks m_ent [sb]).blocks x = m_ent.blocks x :=
          dropBlks_blocks_not_mem _ _ (by simp [hxs])
        have hlive : (dropBlks m_ent [sb]).blocks x ≠ none := by
          rw [hdrop, hm_ent]; exact hm0x
        exact (hl.old_eq x hxb hxs hlive).trans (hdrop.trans hm_ent)
      only_heap := fun x blk hm0x hmx hk => by
        by_cases hxs : x = sb
        · exact hxs
        · by_cases hxb : x = bo
          · subst hxb; exact False.elim (h0.bo_live hm0x)
          · cases hme : m_ent.blocks x with
            | none =>
              have hdn : (dropBlks m_ent [sb]).blocks x = none :=
                (dropBlks_blocks_not_mem _ _ (by simp [hxs])).trans hme
              exact hl.only_heap x blk hdn hmx hk
            | some blk0 =>
              have hdrop : (dropBlks m_ent [sb]).blocks x = some blk0 :=
                (dropBlks_blocks_not_mem _ _ (by simp [hxs])).trans hme
              have hlive : (dropBlks m_ent [sb]).blocks x ≠ none := by rw [hdrop]; simp
              have heq := hl.old_eq x hxb hxs hlive
              rw [hmx, hdrop] at heq; cases heq
              exact h0.only_heap x blk hm0x hme hk
      outCell := hl.outCell
      sb_blk := hl.sb_blk
      pp_str := hl.pp_str
      pplen0_le := hl.pplen0_le
      pplen0_str := hl.pplen0_str }

/-- `for (p = (char *)ppstart; pplen > 0; ) { ... }` + epilogue (stmts 24..27). -/
private theorem pp_for_loop {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_pp : Int64} {slen_pp pplen0 sb dest_off0 : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none)
    (hR_out : R.outV = .ptr bo oo) (hR_sn : R.streamname = .ptr sb 0)
    (hR_pp : R.ppstart = .ptr b_in off_pp)
    (hR_dp : R.destptr = .ptr sb (Int64.ofInt dest_off0))
    (hR_len : R.pplen.toInt = pplen0)
    (hpost : PPFramePost prog.tags m0 m bo oo b_in off_pp slen_pp pplen0 sb dest_off0)
    (hdest0 : dest_off0 ≤ 4)
    (hext_ok : R.subExt ≠ 0 → ∃ ext_off, R.ext = .ptr b_in ext_off ∧
      0 ≤ ext_off.toInt ∧ ext_off.toInt.toNat ≤ off_pp.toInt.toNat + slen_pp)
    {k : ContPost}
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      ((ppAnnStmts (PPLoopInvTop prog.tags)).drop 24) := by
  let Inv := PPLoopInvTop prog.tags
  let s24 := match (ppAnnStmts Inv).drop 24 with | s :: _ => s | [] => .nop
  let tl25 := (ppAnnStmts Inv).drop 25
  have hlist : (ppAnnStmts Inv).drop 24 = s24 :: tl25 := rfl
  rw [hlist]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  dsimp only [s24, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
    parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
  apply vcStmtGen_forLoop_intro
  · -- hinit: `p = (char *)ppstart;`
    obtain ⟨blk_in, hbin, h0_pp, _, _, _⟩ := strlenAt_full hpost.pp_str
    have hbin_drop : (dropBlks m [sb]).blocks b_in ≠ none := by
      rw [dropBlks_blocks_not_mem _ _ (by simp [hpost.sb_ne_bin hbin0 |>.symm]), hbin]; simp
    have hpp0 : Int64.ofInt (off_pp.toInt + ((0 : Nat) : Int)) = off_pp := by
      rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
    let R_init : PPRegs := { R with p := .ptr b_in off_pp }
    simp only [PPRegs.toEnv, hR_pp]
    iterate 10 vc_unfold
    refine ⟨Or.inr ⟨b_in, off_pp, rfl⟩, ?_⟩
    intro off' hoff'; subst off'
    have hst_s0 : SymState.mk
        [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32),
         ("p", R.p, strTy),
         ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
         ("ppstart", Val.ptr b_in off_pp, cstrTy), ("ext", R.ext, cstrTy),
         ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
         ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
         ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
         ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
         ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
        [] m os0 = { regs := R.toEnv, stack := [], mem := m, os := os0 } := by
      simp [PPRegs.toEnv, hR_pp]
    have hst_init : SymState.mk
        [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32),
         ("p", Val.ptr b_in off_pp, strTy),
         ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
         ("ppstart", Val.ptr b_in off_pp, cstrTy), ("ext", R.ext, cstrTy),
         ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
         ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
         ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
         ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
         ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
        [] m os0 = { regs := R_init.toEnv, stack := [], mem := m, os := os0 } := by
      simp [R_init, PPRegs.toEnv, hR_pp]
    rw [hst_s0, hst_init]
    refine ⟨bo, b_in, sb, oo, pplen0,
      by simp [PPRegs.toEnv, hR_out], by simp [PPRegs.toEnv, hR_sn],
      ⟨off_pp, by simp [PPRegs.toEnv, hR_pp]⟩,
      ⟨R.pplen, by simp [PPRegs.toEnv], hR_len⟩,
      hbin_drop,
      R_init, off_pp, off_pp, slen_pp, dest_off0, 0,
      rfl, rfl, rfl, hR_out, hR_sn, hR_pp, rfl, hR_dp, hpost.to_loop_entry,
      by change 0 ≤ R.pplen.toInt; omega,
      by change 0 + R.pplen.toInt.toNat = pplen0; omega,
      hpp0.symm,
      by change dest_off0 + R.pplen.toInt.toNat ≤ pplen0 + 4; omega,
      by rw [ppMeas_toEnv], hext_ok⟩
  · -- hstep: loop condition `pplen > 0` + body
    intro n s1 hInv
    obtain ⟨bo', b_in', sb', oo', pplen0', hlk_out, hlk_sn, ⟨off_pp0, hlk_pp⟩,
      ⟨v0, hlk_len, hv0⟩, hbin_drop,
      R1, off_pp1, off_p1, slen_pp1, dest_off1, consumed1,
      hs1_regs, hs1_stk, hs1_os, hR1_out, hR1_sn, hR1_pp, hR1_p, hR1_dp,
      hpost1, hge0_1, hcons1, hoffp1, hdest1, hn1, hext1⟩ := hInv
    -- Identify bo'=bo, oo'=oo, sb'=sb, b_in'=b_in, pplen0'=pplen0 from s0.regs = R.toEnv!
    have h1_out : (Val.ptr bo' oo', avalPtrTy) = (R.outV, avalPtrTy) := by
      have : R.toEnv.lookup "out" = some (R.outV, avalPtrTy) := rfl
      rw [this] at hlk_out; exact Option.some.inj hlk_out.symm
    rw [hR_out] at h1_out; injection h1_out with h1_out'; injection h1_out' with hbo_eq hoo_eq
    subst bo' oo'
    have h1_sn : (Val.ptr sb' 0, strTy) = (R.streamname, strTy) := by
      have : R.toEnv.lookup "streamname" = some (R.streamname, strTy) := rfl
      rw [this] at hlk_sn; exact Option.some.inj hlk_sn.symm
    rw [hR_sn] at h1_sn; injection h1_sn with h1_sn'; injection h1_sn' with hsb_eq _
    subst sb'
    have h1_pp : (Val.ptr b_in' off_pp0, cstrTy) = (R.ppstart, cstrTy) := by
      have : R.toEnv.lookup "ppstart" = some (R.ppstart, cstrTy) := rfl
      rw [this] at hlk_pp; exact Option.some.inj hlk_pp.symm
    rw [hR_pp] at h1_pp; injection h1_pp with h1_pp'; injection h1_pp' with hbin_eq _
    subst b_in'
    have h1_len : (Val.int .i32 v0, CTy.int .i32) = (Val.int .i32 R.pplen, CTy.int .i32) := by
      have : R.toEnv.lookup "pplen" = some (.int .i32 R.pplen, .int .i32) := rfl
      rw [this] at hlk_len; exact Option.some.inj hlk_len.symm
    injection h1_len with h1_len'; injection h1_len' with _ hv0_eq
    have hpplen0_eq : pplen0' = pplen0 := by
      rw [hv0_eq, hR_len] at hv0; omega
    subst pplen0'
    cases s1 with | mk regs1 stk1 m1 os1 =>
    dsimp only at hs1_regs hs1_stk hs1_os hpost1
    subst regs1 stk1 os1
    -- Helper to lift `PPLoopInv` back into `Inv`
    have lift_inv : ∀ s', ppMeas s' < n ∧
        PPLoopInv prog.tags (dropBlks m [sb]) bo oo os0 b_in pplen0 sb
          { regs := R.toEnv, stack := [], mem := m, os := os0 } (ppMeas s') s' →
        ppMeas s' < n ∧ Inv { regs := R.toEnv, stack := [], mem := m, os := os0 } (ppMeas s') s' :=
      fun s' ⟨hm, hi⟩ => ⟨hm, bo, b_in, sb, oo, pplen0,
        by simp [PPRegs.toEnv, hR_out], by simp [PPRegs.toEnv, hR_sn],
        ⟨off_pp, by simp [PPRegs.toEnv, hR_pp]⟩,
        ⟨R.pplen, by simp [PPRegs.toEnv], hR_len⟩, hbin_drop, hi⟩
    -- Evaluate loop condition `pplen > 0` without unfolding the loop body!
    let loopBody := AnnStmt.block ppForBodyStmts
    change vcExprR prog strict (parseurlExtSpecs hP hE).toContracts baseEnv
      { regs := R1.toEnv, stack := [], mem := m1, os := os0 } [] []
      (.binary .gt (.var "pplen") (.lit 0)) fun vc _ s2 _ _ =>
        vcBranch vc (vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
          { normal := fun s2 => ppMeas s2 < n ∧ Inv { regs := R.toEnv, stack := [], mem := m, os := os0 } (ppMeas s2) s2
            onBreak := fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k s' tl25
            onContinue := fun s2 => ppMeas s2 < n ∧ Inv { regs := R.toEnv, stack := [], mem := m, os := os0 } (ppMeas s2) s2
            onReturn := k.onReturn
            onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl loopBody = false ∧ k.onGoto lbl s3 } s2 loopBody)
          (vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k s2 tl25)
    simp only [PPRegs.toEnv]
    iterate 5 vc_unfold
    constructor
    · -- True branch: `pplen > 0`
      intro hpos_nz
      have hpos : 0 < R1.pplen.toInt := by
        exact Classical.byContradiction fun hle0 => by
          have hnot : ¬ (R1.pplen.toInt > 0) := by omega
          simp only [hnot, decide_false] at hpos_nz
          exact hpos_nz rfl
      -- Split stmt 0 (`if (subExt && p == ext && pplen >= 4)`) off from `ppForBodyStmts`
      let s0_b := match ppForBodyStmts with | s :: _ => s | [] => .nop
      let tl1 := ppForBodyStmts.drop 1
      have hblist : ppForBodyStmts = s0_b :: tl1 := rfl
      -- Build the continuation post for `pp_loop_pct_step` (normal & continue both exit the empty block -> lift_inv)
      have hexit_id : ∀ (s' : SymState),
          PPLoopInv prog.tags (dropBlks m [sb]) bo oo os0 b_in pplen0 sb
            { regs := R.toEnv, stack := [], mem := m, os := os0 } (ppMeas s') s' →
          s'.exitBlock 14 0 = s' := by
        intro s' ⟨R', _, _, _, _, _, hr, hs, _, _⟩
        cases s' with | mk rg st mm oo' =>
        dsimp only at hr hs; subst rg st
        simp [SymState.exitBlock, PPRegs.toEnv, Mem.freeStack]
      have h_after_pct : ∀ s', ppMeas s' < n ∧
          PPLoopInv prog.tags (dropBlks m [sb]) bo oo os0 b_in pplen0 sb
            { regs := R.toEnv, stack := [], mem := m, os := os0 } (ppMeas s') s' →
          ppMeas (s'.exitBlock 14 0) < n ∧
            Inv { regs := R.toEnv, stack := [], mem := m, os := os0 }
              (ppMeas (s'.exitBlock 14 0)) (s'.exitBlock 14 0) :=
        fun s' ⟨hm, hi⟩ => by rw [hexit_id s' hi]; exact lift_inv s' ⟨hm, hi⟩
      -- Unfold `.block ppForBodyStmts`
      dsimp only [loopBody]
      unfold vcStmtGen
      dsimp only
      have hstk0 : ([] : Env).length = 0 := rfl
      simp only [hstk0]
      change vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void _
        { regs := R1.toEnv, stack := [], mem := m1, os := os0 } ppForBodyStmts
      have hpost1' : PPFramePost prog.tags (dropBlks m [sb]) m1 bo oo b_in off_pp1 slen_pp1 pplen0 sb dest_off1 := by
        rwa [← hpplen0_eq]
      have hdest1' : dest_off1 + R1.pplen.toInt.toNat ≤ pplen0 + 4 := by rwa [← hpplen0_eq]
      have hpct : vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
          { normal := fun s' => ppMeas (s'.exitBlock 14 0) < n ∧
              Inv { regs := R.toEnv, stack := [], mem := m, os := os0 }
                (ppMeas (s'.exitBlock 14 0)) (s'.exitBlock 14 0)
            onBreak := fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
              baseEnv .void k (s'.exitBlock 14 0) tl25
            onContinue := fun s' => ppMeas (s'.exitBlock 14 0) < n ∧
              Inv { regs := R.toEnv, stack := [], mem := m, os := os0 }
                (ppMeas (s'.exitBlock 14 0)) (s'.exitBlock 14 0)
            onReturn := k.onReturn
            onGoto := fun lbl s' => AnnStmt.annHasLabelList lbl tl1 = false ∧
              k.onGoto lbl (s'.exitBlock 14 0) }
          { regs := R1.toEnv, stack := [], mem := m1, os := os0 } tl1 :=
        pp_loop_pct_step hP hE hbin_drop hR1_out hR1_sn hR1_pp hR1_p hR1_dp hpost1' hpos
          hpplen0_eq hoffp1 hdest1' hn1 hext1 h_after_pct h_after_pct
      rw [hblist]
      apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
      dsimp only [s0_b, ppForBodyStmts, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux,
        annotateCStmtAux, parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
      simp only [PPRegs.toEnv]
      -- Step stmt 0: `if (subExt && p == ext && pplen >= 4) { p += 4; pplen -= 4; continue; }`
      iterate 8 vc_unfold
      constructor
      · -- subExt != 0
        intro hsub_nz
        obtain ⟨ext_off, hR1_ext, _, _⟩ := hext1 hsub_nz
        simp only [hR1_p, hR1_ext]
        iterate 6 vc_unfold
        constructor
        · -- p == ext is true
          intro _
          refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
          constructor
          · -- pplen >= 4 is true!
            intro hge4_nz
            have h4_i : (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 := by decide
            have hge4 : 4 ≤ R1.pplen.toInt := by
              rw [h4_i] at hge4_nz
              exact Classical.byContradiction fun hlt4 => by
                have hnot : ¬ (R1.pplen.toInt ≥ 4) := by omega
                simp only [hnot, decide_false] at hge4_nz
                exact hge4_nz rfl
            refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
            -- Execute `{ p += 4; pplen -= 4; continue; }`
            obtain ⟨blk_in1, hbin1, h0_pp1, hlt_pp1, _, _⟩ := strlenAt_full hpost1'.pp_str
            have hlim_c1 : off_pp1.toInt.toNat + consumed1 < ptrDiffLimit :=
              Nat.lt_of_lt_of_le (by have := hpost1'.pplen0_str; omega) blk_in1.sizeLt
            have hcons4_le : off_pp1.toInt.toNat + consumed1 + 4 ≤ blk_in1.size := by
              have := hpost1'.pplen0_str; omega
            have hadd_p4 : Sem.applyBinary strict prog.tags m1 .add (.ptr b_in off_p1) strTy
                (.int .i32 (BitVec.ofInt IntKind.i32.bits 4)) (.int .i32) =
                some (.ptr b_in (Int64.ofInt (off_pp1.toInt + ((consumed1 + 4 : Nat) : Int))), strTy) := by
              rw [hoffp1]; exact evalPtrAdd_cstr_step (k := 4) hbin1 h0_pp1 hlim_c1 hcons4_le (by decide)
            let pplen4 : BitVec IntKind.i32.bits := R1.pplen - BitVec.ofInt IntKind.i32.bits 4
            obtain ⟨hsub4_bnds, hpplen4_i⟩ := i32_subk_bounds R1.pplen 4 hge4 (by decide)
            obtain ⟨hmeas4, hge0_4, hcons4', hdest4'⟩ :=
              pp_arith_step (k := 4) (d := 0) hge4 hpplen4_i hpplen0_eq hdest1' hn1 (by decide)
            let R4 : PPRegs :=
              { R1 with
                p := .ptr b_in (Int64.ofInt (off_pp1.toInt + ((consumed1 + 4 : Nat) : Int)))
                pplen := pplen4 }
            rw [hadd_p4]; dsimp only
            unfold vcCast vcPureCast?
            simp only [strTy, CTy.isVoid, CTy.unqual, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
            refine ⟨Or.inr ⟨b_in, _, rfl⟩, ?_⟩
            apply vcBindVal_ptr_intro
            refine ⟨hsub4_bnds, ⟨pplen4, rfl⟩, ?_⟩
            intro bv4 hbv4
            rw [hbv4]
            have hst4 : SymState.mk
                [("pplen", Val.int IntKind.i32 pplen4, CTy.int IntKind.i32),
                 ("p", Val.ptr b_in (Int64.ofInt (off_pp1.toInt + ((consumed1 + 4 : Nat) : Int))), strTy),
                 ("destptr", R1.destptr, strTy), ("streamname", R1.streamname, strTy),
                 ("ppstart", R1.ppstart, cstrTy), ("ext", Val.ptr b_in ext_off, cstrTy),
                 ("q", R1.q, cstrTy), ("temp", R1.temp, cstrTy), ("playpath", R1.playpath, cstrTy),
                 ("subExt", Val.int IntKind.i32 R1.subExt, CTy.int IntKind.i32),
                 ("addMP3", Val.int IntKind.i32 R1.addMP3, CTy.int IntKind.i32),
                 ("addMP4", Val.int IntKind.i32 R1.addMP4, CTy.int IntKind.i32),
                 ("out", R1.outV, avalPtrTy), ("in", R1.inV, avalPtrTy)]
                [] m1 os0 = { regs := R4.toEnv, stack := [], mem := m1, os := os0 } := by
              simp [R4, PPRegs.toEnv, hR1_ext]
            have hs0_eq : SymState.mk
                [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
                 ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
                 ("ppstart", R.ppstart, cstrTy), ("ext", R.ext, cstrTy),
                 ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
                 ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
                 ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
                 ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
                 ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
                [] m os0 = { regs := R.toEnv, stack := [], mem := m, os := os0 } := rfl
            rw [hst4, hs0_eq]
            apply lift_inv
            refine ⟨by rw [ppMeas_toEnv]; exact hmeas4 (by decide), ?_⟩
            exact ⟨R4, off_pp1, Int64.ofInt (off_pp1.toInt + ((consumed1 + 4 : Nat) : Int)),
              slen_pp1, dest_off1, consumed1 + 4, rfl, rfl, rfl, hR1_out, hR1_sn, hR1_pp, rfl,
              hR1_dp, hpost1', hge0_4, hcons4', rfl, by rw [Nat.add_zero] at hdest4'; exact hdest4',
              by rw [ppMeas_toEnv], hext1⟩
          · -- pplen < 4 -> fall through to hpct
            intro _
            refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
            simpa [PPRegs.toEnv, hR1_p, hR1_ext] using hpct
        · -- p != ext -> fall through to hpct
          intro _
          refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
          simpa [PPRegs.toEnv, hR1_p, hR1_ext] using hpct
      · -- subExt == 0 -> fall through to hpct
        intro _
        refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
        simpa [PPRegs.toEnv] using hpct
    · -- False branch: `pplen <= 0` -> `pplen = 0` -> run `pp_epilogue` (tl25)!
      intro hle0_nz
      have hlen0 : R1.pplen.toInt = 0 := by
        have hnot : ¬ (R1.pplen.toInt > 0) := fun hgt => by
          have h10 : (1 : BitVec IntKind.i32.bits) ≠ 0 := by decide
          have : (if decide (R1.pplen.toInt > 0) = true then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0 := by
            simp only [hgt, decide_true, ↓reduceIte]; exact h10
          exact hle0_nz this
        omega
      have hdest_le : dest_off1 ≤ pplen0 + 4 := by
        have h0n : R1.pplen.toInt.toNat = 0 := by rw [hlen0]; rfl
        omega
      have hpost1' : PPFramePost prog.tags (dropBlks m [sb]) m1 bo oo b_in off_pp1 slen_pp1 pplen0 sb dest_off1 := by
        rwa [← hpplen0_eq]
      have hpost_full : PPFramePost prog.tags m0 m1 bo oo b_in off_pp1 slen_pp1 pplen0 sb dest_off1 :=
        hpost.from_loop_exit hpost1'
      exact pp_epilogue hP Inv hR1_out hR1_sn hR1_dp hpost_full hdest_le (hk_done R1)

/-! ### 4.3 Prefix Copy Phase (stmt 23) & `malloc` Phase (stmts 20–22) -/

/-- Helper for one prefix branch: `if (strncmp(ppstart, lit, 4)) { strcpy(destptr, lit); destptr += 4; } else { subExt = 0; }`. -/
private theorem pp_prefix_branch {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    (lit : String) (hlit_len : lit.utf8ByteSize = 4)
    (hlit_nonnul : ∀ i < lit.utf8ByteSize, lit.toUTF8[i]?.getD 0 ≠ 0)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_pp : Int64} {slen_pp pplen0 sb : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none)
    (hR_out : R.outV = .ptr bo oo) (hR_sn : R.streamname = .ptr sb 0)
    (hR_pp : R.ppstart = .ptr b_in off_pp) (hR_dp : R.destptr = .ptr sb 0)
    (hR_len : R.pplen.toInt = pplen0)
    (hpost : PPFramePost prog.tags m0 m bo oo b_in off_pp slen_pp pplen0 sb 0)
    (hext_ok : R.subExt ≠ 0 → ∃ ext_off, R.ext = .ptr b_in ext_off ∧
      0 ≤ ext_off.toInt ∧ ext_off.toInt.toNat ≤ off_pp.toInt.toNat + slen_pp)
    {k : ContPost}
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
      { k with normal := (fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
          baseEnv .void k s' ((ppAnnStmts (PPLoopInvTop prog.tags)).drop 24)) }
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      (.block [.ifStmt
        ((CExpr.var "strncmp").call [.var "ppstart", .strLit lit, .lit 4])
        (.block [
          .expr ((CExpr.var "strcpy").call [.var "destptr", .strLit lit]),
          .expr (.assign .addEq (.var "destptr") (.lit 4))])
        (some (.block [.expr (.assign .eq (.var "subExt") (.lit 0))]))]) := by
  let tl24 := (ppAnnStmts (PPLoopInvTop prog.tags)).drop 24
  have hno_g_ncmp : baseEnv.lookup "strncmp" = none := hP.noGlobal "strncmp" (by simp)
  have hno_e_ncmp : Sem.enumConst? prog.tags "strncmp" = none := hP.noEnum "strncmp" (by simp)
  have hno_g_cpy : baseEnv.lookup "strcpy" = none := hP.noGlobal "strcpy" (by simp)
  have hno_e_cpy : Sem.enumConst? prog.tags "strcpy" = none := hP.noEnum "strcpy" (by simp)
  have hsz_lit : lit.utf8ByteSize + 1 < ptrDiffLimit := by
    rw [hlit_len]; have := ptrDiffLimit_eq; omega
  have hco_ncmp : ∀ m1 (b1 : BlockId),
      Sem.coerceCallArgs m1 [cstrTy, cstrTy, .int .u64] false
        [(.ptr b_in off_pp, cstrTy), (.ptr b1 0, cstrTy),
         (.int .i32 (BitVec.ofInt IntKind.i32.bits 4), .int .i32)] =
        some [.ptr b_in off_pp, .ptr b1 0, .int .u64 4] := fun m1 b1 => by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed, cstrTy]; rfl
  have hco_cpy : ∀ m1 (b1 : BlockId),
      Sem.coerceCallArgs m1 [strTy, cstrTy] false
        [(.ptr sb 0, strTy), (.ptr b1 0, cstrTy)] =
        some [.ptr sb 0, .ptr b1 0] := fun m1 b1 => by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, strTy, cstrTy]
  change vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
    { k with normal := (fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
        baseEnv .void k s' tl24) }
    { regs := R.toEnv, stack := [], mem := m, os := os0 } _
  simp only [PPRegs.toEnv, hR_pp, hR_dp]
  iterate 12 vc_unfold
  simp only [hno_g_ncmp, hno_e_ncmp, hP.proto_strncmp, parseurlExtSpecs, strncmpSpec,
    CallSpec.of_rel, Option.map_some, List.map, CTy.unqual, sizeTTy]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  refine ⟨hsz_lit, fun bid1 hle1 base1 => ?_⟩
  let m1 := allocAt m bid1 hle1 (lit.utf8ByteSize + 1) 1 .ro .global base1
    (fun i => .byte ((lit.toUTF8[i]?).getD 0)) hsz_lit (by decide) (Nat.mod_one _)
  have hpost1 : PPFramePost prog.tags m0 m1 bo oo b_in off_pp slen_pp pplen0 sb 0 :=
    hpost.of_allocAt_nonheap (by decide)
  have ⟨hstr_lit1, _, _⟩ := allocAt_strLit_props (m := m) (bid := bid1) (hle := hle1)
    (base := base1) (str := lit) (hsz := hsz_lit) hlit_nonnul
  iterate 4 vc_unfold
  rw [hco_ncmp m1 bid1]; dsimp only
  refine ⟨⟨b_in, bid1, off_pp, 0, 4, slen_pp, lit.utf8ByteSize, rfl, hpost1.pp_str, hstr_lit1⟩, ?_⟩
  intro rv m2 os2 ⟨hmem12, hos2, _, _, _, _, _, _, _, r, _, _, _, hrv, _⟩
  subst os2; subst rv
  have hpost2 : PPFramePost prog.tags m0 m2 bo oo b_in off_pp slen_pp pplen0 sb 0 :=
    hpost1.of_memUnchanged hmem12
  iterate 6 vc_unfold
  constructor
  · -- strncmp != 0: `strcpy(destptr, lit); destptr += 4;`
    intro _
    simp only [hno_g_cpy, hno_e_cpy, hP.proto_strcpy, strcpySpec,
      CallSpec.of_rel, List.map, CTy.unqual]
    refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    refine ⟨hsz_lit, fun bid2 hle2 base2 => ?_⟩
    let m3 := allocAt m2 bid2 hle2 (lit.utf8ByteSize + 1) 1 .ro .global base2
      (fun i => .byte ((lit.toUTF8[i]?).getD 0)) hsz_lit (by decide) (Nat.mod_one _)
    have hpost3 : PPFramePost prog.tags m0 m3 bo oo b_in off_pp slen_pp pplen0 sb 0 :=
      hpost2.of_allocAt_nonheap (by decide)
    have ⟨hstr_lit2, hrb_lit2, _⟩ := allocAt_strLit_props (m := m2) (bid := bid2) (hle := hle2)
      (base := base2) (str := lit) (hsz := hsz_lit) hlit_nonnul
    iterate 4 vc_unfold
    rw [hco_cpy m3 bid2]; dsimp only
    obtain ⟨sblk3, hsb3, _, hsp3, hssz3, _⟩ := hpost3.sb_blk
    have hne_sb_b2 : sb ≠ bid2 :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hpost2.sb_blk.choose_spec.1) hle2)
    have hin_sb5 : Mem.inBounds sblk3 0 (lit.utf8ByteSize + 1) = true := by
      rw [inBounds_iff]; refine ⟨by decide, ?_⟩
      change 0 + (lit.utf8ByteSize + 1) ≤ sblk3.size; rw [hlit_len, hssz3]; omega
    have hdisj_sb : Libc.ptrDisjointOrEq sb 0 bid2 0 (lit.utf8ByteSize + 1) = true := by
      simp [Libc.ptrDisjointOrEq, hne_sb_b2]
    refine ⟨⟨sb, bid2, 0, 0, lit.utf8ByteSize, (lit.toUTF8.data.toList ++ [0]).map MemByte.byte,
      sblk3, rfl, hstr_lit2, hrb_lit2, hdisj_sb, hsb3, hsp3, hin_sb5⟩, ?_⟩
    intro rv_c m4 os4 ⟨hos4, hle34, bd', bs', od', os', len_s, raw, hargs4, _, hstr_s, hrb_s, hne34, hwr4⟩
    subst os4
    injection hargs4 with h1_a h2_a; injection h1_a with hsb_eq hod_eq; subst bd' od'
    injection h2_a with h3_a _; injection h3_a with hb2_eq hos_eq; subst bs' os'
    -- Match raw with (lit.toUTF8.data.toList ++ [0]).map MemByte.byte
    have hraw_eq : raw = (lit.toUTF8.data.toList ++ [0]).map MemByte.byte := by
      rw [hstr_lit2] at hstr_s; cases hstr_s
      rw [hrb_lit2] at hrb_s; exact Option.some.inj hrb_s.symm
    have hlit_dlen : lit.toUTF8.data.toList.length = 4 := by
      rw [← hlit_len]; rfl
    have hpost4 : PPFramePost prog.tags m0 m4 bo oo b_in off_pp slen_pp pplen0 sb 4 :=
      hpost3.of_strcpy_lit4 hbin0 hle34 hne34 hraw_eq hlit_dlen hwr4
    obtain ⟨sblk4, hsb4, _, _, hssz4, _⟩ := hpost4.sb_blk
    have hadd_dp4 : Sem.applyBinary strict prog.tags m4 .add (.ptr sb 0) strTy
        (.int .i32 (BitVec.ofInt IntKind.i32.bits 4)) (.int .i32) =
        some (.ptr sb (Int64.ofInt (4 : Nat)), strTy) := by
      have h := applyBinary_ptr_add_i32 (cfg := strict) (tags := prog.tags) (off := 0) (pty := strTy)
        (el := .int .i8) (k := 4) rfl rfl hsb4
        (by change (0 : Int) ≤ (0 : Int64).toInt + 4; rw [show (0 : Int64).toInt = 0 from rfl]; omega)
        (by change (0 : Int64).toInt + 4 ≤ sblk4.size; rw [show (0 : Int64).toInt = 0 from rfl]; omega)
        (by decide)
      rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add, show strTy.unqual = strTy from rfl] at h
      exact h
    iterate 6 vc_unfold
    rw [hadd_dp4]; dsimp only
    refine ⟨Or.inr ⟨sb, _, rfl⟩, ?_⟩
    intro off4 hoff4; subst off4
    let R4 : PPRegs := { R with destptr := .ptr sb (Int64.ofInt (4 : Nat)) }
    have hst4 : SymState.mk
        [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
         ("destptr", Val.ptr sb (Int64.ofInt (4 : Nat)), strTy),
         ("streamname", R.streamname, strTy), ("ppstart", Val.ptr b_in off_pp, cstrTy),
         ("ext", R.ext, cstrTy), ("q", R.q, cstrTy), ("temp", R.temp, cstrTy),
         ("playpath", R.playpath, cstrTy),
         ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
         ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
         ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
         ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
        [] m4 os0 = { regs := R4.toEnv, stack := [], mem := m4, os := os0 } := by
      simp [R4, PPRegs.toEnv, hR_pp]
    rw [hst4]
    exact pp_for_loop hP hE (R := R4) hbin0 hR_out hR_sn hR_pp rfl hR_len hpost4 (Nat.le_refl 4) hext_ok hk_done
  · -- strncmp == 0: `subExt = 0;`
    intro _
    refine ⟨⟨0, rfl⟩, fun bv0 hbv0 => ?_⟩
    rw [hbv0]
    let R0 : PPRegs := { R with subExt := 0 }
    have hst0 : SymState.mk
        [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
         ("destptr", Val.ptr sb 0, strTy),
         ("streamname", R.streamname, strTy), ("ppstart", Val.ptr b_in off_pp, cstrTy),
         ("ext", R.ext, cstrTy), ("q", R.q, cstrTy), ("temp", R.temp, cstrTy),
         ("playpath", R.playpath, cstrTy),
         ("subExt", Val.int IntKind.i32 0, CTy.int IntKind.i32),
         ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
         ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
         ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
        [] m2 os0 = { regs := R0.toEnv, stack := [], mem := m2, os := os0 } := by
      simp [R0, PPRegs.toEnv, hR_pp, hR_dp]
    rw [hst0]
    exact pp_for_loop hP hE (R := R0) hbin0 hR_out hR_sn hR_pp hR_dp hR_len hpost2 (Nat.zero_le 4)
      (fun h => False.elim (h rfl)) hk_done

/-- Prefix-copy phase + loop + epilogue (stmts 23..27). -/
private theorem pp_prefix_copy {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_pp : Int64} {slen_pp pplen0 sb : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none)
    (hR_out : R.outV = .ptr bo oo) (hR_sn : R.streamname = .ptr sb 0)
    (hR_pp : R.ppstart = .ptr b_in off_pp) (hR_dp : R.destptr = .ptr sb 0)
    (hR_len : R.pplen.toInt = pplen0)
    (hpost : PPFramePost prog.tags m0 m bo oo b_in off_pp slen_pp pplen0 sb 0)
    (hext_ok : R.subExt ≠ 0 → ∃ ext_off, R.ext = .ptr b_in ext_off ∧
      0 ≤ ext_off.toInt ∧ ext_off.toInt.toNat ≤ off_pp.toInt.toNat + slen_pp)
    {k : ContPost}
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      ((ppAnnStmts (PPLoopInvTop prog.tags)).drop 23) := by
  let Inv := PPLoopInvTop prog.tags
  let s23 := match (ppAnnStmts Inv).drop 23 with | s :: _ => s | [] => .nop
  let tl24 := (ppAnnStmts Inv).drop 24
  have hlist : (ppAnnStmts Inv).drop 23 = s23 :: tl24 := rfl
  rw [hlist]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  dsimp only [s23, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
    parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
  have hmp4 := pp_prefix_branch hP hE "mp4:" rfl (by decide)
    hbin0 hR_out hR_sn hR_pp hR_dp hR_len hpost hext_ok hk_done
  have hmp3 := pp_prefix_branch hP hE "mp3:" rfl (by decide)
    hbin0 hR_out hR_sn hR_pp hR_dp hR_len hpost hext_ok hk_done
  have hnone := pp_for_loop hP hE hbin0 hR_out hR_sn hR_pp hR_dp hR_len hpost (Nat.zero_le 4) hext_ok hk_done
  -- Unfold outer `if (addMP4)` and inner `if (addMP3)` keeping branch bodies opaque!
  let b4 := AnnStmt.block [.ifStmt
    ((CExpr.var "strncmp").call [.var "ppstart", .strLit "mp4:", .lit 4])
    (.block [
      .expr ((CExpr.var "strcpy").call [.var "destptr", .strLit "mp4:"]),
      .expr (.assign .addEq (.var "destptr") (.lit 4))])
    (some (.block [.expr (.assign .eq (.var "subExt") (.lit 0))]))]
  let b3 := AnnStmt.block [.ifStmt
    ((CExpr.var "strncmp").call [.var "ppstart", .strLit "mp3:", .lit 4])
    (.block [
      .expr ((CExpr.var "strcpy").call [.var "destptr", .strLit "mp3:"]),
      .expr (.assign .addEq (.var "destptr") (.lit 4))])
    (some (.block [.expr (.assign .eq (.var "subExt") (.lit 0))]))]
  change vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
    { k with normal := (fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
        baseEnv .void k s' tl24) }
    { regs := R.toEnv, stack := [], mem := m, os := os0 }
    (.ifStmt (.var "addMP4") b4 (some (.ifStmt (.var "addMP3") b3 none)))
  simp only [PPRegs.toEnv]
  iterate 6 vc_unfold
  constructor
  · intro _; exact hmp4
  · intro _
    constructor
    · intro _; exact hmp3
    · intro _; exact hnone

/-- `malloc((size_t)pplen + 4 + 1)`, NULL check, `destptr = streamname`, prefix copy, loop, epilogue (stmts 20..27). -/
private theorem pp_malloc_phase {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_pp : Int64} {slen_pp pplen0 : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none) (hbo0 : m0.blocks bo ≠ none)
    (hR_out : R.outV = .ptr bo oo) (hR_pp : R.ppstart = .ptr b_in off_pp)
    (hR_len : R.pplen.toInt = pplen0)
    (hpre : PPFramePre prog.tags m0 m bo oo)
    (hstr : m.strlenAt b_in off_pp = some slen_pp)
    (hpplen_le : pplen0 ≤ 2147483642)
    (hpplen_str : pplen0 ≤ slen_pp)
    (hext_ok : R.subExt ≠ 0 → ∃ ext_off, R.ext = .ptr b_in ext_off ∧
      0 ≤ ext_off.toInt ∧ ext_off.toInt.toNat ≤ off_pp.toInt.toNat + slen_pp)
    {k : ContPost}
    (hk_ret : ∀ (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.onReturn .void m' os0)
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      ((ppAnnStmts (PPLoopInvTop prog.tags)).drop 20) := by
  let Inv := PPLoopInvTop prog.tags
  let s20 := match (ppAnnStmts Inv).drop 20 with | s :: _ => s | [] => .nop
  let s21 := match (ppAnnStmts Inv).drop 21 with | s :: _ => s | [] => .nop
  let s22 := match (ppAnnStmts Inv).drop 22 with | s :: _ => s | [] => .nop
  let tl23 := (ppAnnStmts Inv).drop 23
  have hlist : (ppAnnStmts Inv).drop 20 = s20 :: s21 :: s22 :: tl23 := rfl
  rw [hlist]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  dsimp only [s20, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
    parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
  have hno_g_m : baseEnv.lookup "malloc" = none := hP.noGlobal "malloc" (by simp)
  have hno_e_m : Sem.enumConst? prog.tags "malloc" = none := hP.noEnum "malloc" (by simp)
  -- Compute `(size_t)pplen + 4 + 1`
  let szArg : BitVec 64 := BitVec.ofInt 64 (pplen0 + 5)
  have hsz_nat : szArg.toNat = pplen0 + 5 := by
    change (BitVec.ofInt 64 (pplen0 + 5)).toNat = pplen0 + 5
    rw [BitVec.toNat_ofInt]; omega
  have hco_m : ∀ v : BitVec IntKind.u64.bits,
      Sem.coerceCallArgs m [.int .u64] false [(.int .u64 v, .int .u64)] = some [.int .u64 v] := fun v => by
    have hbv : BitVec.ofInt IntKind.u64.bits (v.toNat : Int) = v := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
      have hlt : v.toNat < 2 ^ 64 := v.isLt; change ((v.toNat : Int) % (2 ^ 64 : Int)).toNat = v.toNat; omega
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed, hbv]
  simp only [PPRegs.toEnv]
  iterate 12 vc_unfold
  simp only [hno_g_m, hno_e_m, hP.proto_malloc, parseurlExtSpecs, mallocSpec,
    CallSpec.of_ext, Option.map_some, List.map, CTy.unqual, sizeTTy]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  -- Unfold arithmetic `(size_t)pplen + 4 + 1`
  iterate 10 vc_unfold
  have h4_i : (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 := by decide
  have h1_i : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
  let szArg' : BitVec IntKind.u64.bits := szArg
  have harg_eq : (BitVec.ofInt IntKind.u64.bits R.pplen.toInt + BitVec.ofInt IntKind.u64.bits 4 +
      BitVec.ofInt IntKind.u64.bits 1) = szArg' := by
    apply BitVec.eq_of_toNat_eq
    change (((BitVec.ofInt 64 R.pplen.toInt + BitVec.ofInt 64 4) + BitVec.ofInt 64 1)).toNat =
      (BitVec.ofInt 64 (pplen0 + 5)).toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofInt, hR_len]; omega
  rw [h4_i, h1_i, harg_eq, hco_m szArg']; dsimp only
  refine ⟨⟨szArg, rfl⟩, ?_⟩
  intro rv m1 os1 ⟨hos1, hle1, hm_cases⟩
  subst os1
  rcases hm_cases with ⟨rfl, hblks_eq⟩ | ⟨n_m, sb, sblk, hargs_m, rfl, _, hsb_ge, _, hsb_none,
      hsb_some, hsb_sz, _, hsb_perm, hsb_kind, _, hsb_ne⟩
  · -- malloc returned NULL!
    have hpre1 : PPFramePre prog.tags m0 m1 bo oo := hpre.of_memUnchanged ⟨hle1, hblks_eq⟩
    iterate 10 vc_unfold
    refine ⟨Or.inl rfl, ?_⟩
    -- Step s21 (`if (!streamname) return;`)
    dsimp only [s21, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
      parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
    iterate 10 vc_unfold
    exact ⟨fun _ => hk_ret m1 hpre1.to_post, fun h => False.elim (h (by decide))⟩
  · -- malloc returned `.ptr sb 0`!
    injection hargs_m with hnm_eq; injection hnm_eq with _ hnm_eq'
    have hn_eq : n_m = szArg := hnm_eq'.symm
    have hsb_sz' : sblk.size = pplen0 + 5 := by rw [hsb_sz, hn_eq, hsz_nat]
    obtain ⟨bo', oo', blkO, hptrO, hbo_m, hpO, hinO, halO⟩ := hpre.outCell
    injection hptrO with h1 h2; subst bo' oo'
    have hbo_live : m0.blocks bo ≠ none := hbo0
    iterate 10 vc_unfold
    refine ⟨Or.inr ⟨sb, 0, rfl⟩, ?_⟩
    intro off_sn hoff_sn; subst off_sn
    -- Step s21 (`if (!streamname) return;`) -> false branch
    dsimp only [s21, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
      parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
    iterate 10 vc_unfold
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    -- Step s22 (`destptr = streamname;`)
    apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    dsimp only [s22, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
      parseurlTU_fn_RTMP_ParsePlaypath, List.drop, List.head?]
    iterate 10 vc_unfold
    refine ⟨Or.inr ⟨sb, 0, rfl⟩, ?_⟩
    intro off_dp hoff_dp; subst off_dp
    -- Construct PPFramePost at dest_off = 0
    have hsb_fresh0 : m0.blocks sb = none := m0.fresh _ (Nat.le_trans hpre.next_le hsb_ge)
    have hsb_ne_bo : sb ≠ bo := fun heq => hbo_live (heq ▸ hsb_fresh0)
    have hsb_ne_bin : sb ≠ b_in := fun heq => hbin0 (heq ▸ hsb_fresh0)
    have hpost1 : PPFramePost prog.tags m0 m1 bo oo b_in off_pp slen_pp pplen0 sb 0 :=
      { next_le := Nat.le_trans hpre.next_le hle1
        bo_live := hbo_live
        bo_kind := fun blk0 h0 => let ⟨blk', hb', hk'⟩ := hpre.bo_kind blk0 h0;
          ⟨blk', (hsb_ne bo hsb_ne_bo.symm).trans hb', hk'⟩
        sb_fresh := hsb_fresh0
        old_eq := fun x h1 h2 h0 => (hsb_ne x h2).trans (hpre.old_eq x h1 h0)
        only_heap := fun x blk h0 hx hk => by
          by_cases hxs : x = sb
          · exact hxs
          · rw [hsb_ne x hxs] at hx
            have hgl := hpre.new_global x blk h0 hx
            rw [hk] at hgl; cases hgl
        outCell := ⟨bo, oo, blkO, rfl, (hsb_ne bo hsb_ne_bo.symm).trans hbo_m, hpO, hinO, halO⟩
        sb_blk := ⟨sblk, hsb_some, hsb_kind, hsb_perm, hsb_sz', fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        pp_str := by rw [strlenAt_of_blocks_eq (hsb_ne b_in hsb_ne_bin.symm)]; exact hstr
        pplen0_le := hpplen_le
        pplen0_str := hpplen_str }
    let R1 : PPRegs := { R with streamname := .ptr sb 0, destptr := .ptr sb 0 }
    have hst1 : SymState.mk
        [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
         ("destptr", Val.ptr sb 0, strTy), ("streamname", Val.ptr sb 0, strTy),
         ("ppstart", R.ppstart, cstrTy), ("ext", R.ext, cstrTy),
         ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
         ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
         ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
         ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
         ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
        [] m1 os0 = { regs := R1.toEnv, stack := [], mem := m1, os := os0 } := rfl
    rw [hst1]
    exact pp_prefix_copy hP hE (R := R1) hbin0 hR_out rfl hR_pp rfl hR_len hpost1 hext_ok hk_done

/-! ### 4.4 Extension Check Phase (stmt 19) -/

/-- Helper: calling `strncmp(ext, lit, 4)` inside `pp_ext_check` preserves `PPFramePre` and both `strlenAt`s. -/
private theorem pp_ext_strncmp_step {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo b_in : BlockId} {oo off_pp ext_off : Int64} {slen_pp slen_ext : Nat}
    {os0 : OSState} {R : PPRegs}
    (lit : String) (hlit_len : lit.utf8ByteSize = 4)
    (hlit_nonnul : ∀ i < lit.utf8ByteSize, lit.toUTF8[i]?.getD 0 ≠ 0)
    (hR_ext : R.ext = .ptr b_in ext_off)
    (hpre : PPFramePre prog.tags m0 m bo oo)
    (hstr_pp : m.strlenAt b_in off_pp = some slen_pp)
    (hstr_ext : m.strlenAt b_in ext_off = some slen_ext)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK : ∀ (r : BitVec IntKind.i32.bits) (m' : Mem),
      PPFramePre prog.tags m0 m' bo oo →
      m'.strlenAt b_in off_pp = some slen_pp →
      m'.strlenAt b_in ext_off = some slen_ext →
      K (.int .i32 r) (.int .i32) { regs := R.toEnv, stack := [], mem := m', os := os0 } [] []) :
    vcExprR prog strict (parseurlExtSpecs hP hE).toContracts baseEnv
      { regs := R.toEnv, stack := [], mem := m, os := os0 } [] []
      ((CExpr.var "strncmp").call [.var "ext", .strLit lit, .lit 4]) K := by
  have hno_g : baseEnv.lookup "strncmp" = none := hP.noGlobal "strncmp" (by simp)
  have hno_e : Sem.enumConst? prog.tags "strncmp" = none := hP.noEnum "strncmp" (by simp)
  have hsz_lit : lit.utf8ByteSize + 1 < ptrDiffLimit := by
    rw [hlit_len]; have := ptrDiffLimit_eq; omega
  have hco : ∀ m1 (b1 : BlockId),
      Sem.coerceCallArgs m1 [cstrTy, cstrTy, .int .u64] false
        [(.ptr b_in ext_off, cstrTy), (.ptr b1 0, cstrTy),
         (.int .i32 (BitVec.ofInt IntKind.i32.bits 4), .int .i32)] =
        some [.ptr b_in ext_off, .ptr b1 0, .int .u64 4] := fun m1 b1 => by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed, cstrTy]; rfl
  simp only [PPRegs.toEnv, hR_ext]
  iterate 10 vc_unfold
  simp only [hno_g, hno_e, hP.proto_strncmp, parseurlExtSpecs, strncmpSpec,
    CallSpec.of_rel, Option.map_some, List.map, CTy.unqual, sizeTTy]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  refine ⟨hsz_lit, fun bid1 hle1 base1 => ?_⟩
  let m1 := allocAt m bid1 hle1 (lit.utf8ByteSize + 1) 1 .ro .global base1
    (fun i => .byte ((lit.toUTF8[i]?).getD 0)) hsz_lit (by decide) (Nat.mod_one _)
  obtain ⟨_, hbin_m, _, _, _⟩ := strlenAt_spec hstr_pp
  have hne_bin : b_in ≠ bid1 :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hbin_m) hle1)
  have hpre1 : PPFramePre prog.tags m0 m1 bo oo := hpre.of_allocAt_global
  have hstr_pp1 : m1.strlenAt b_in off_pp = some slen_pp := by
    rw [strlenAt_of_blocks_eq (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne_bin)]; exact hstr_pp
  have hstr_ext1 : m1.strlenAt b_in ext_off = some slen_ext := by
    rw [strlenAt_of_blocks_eq (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne_bin)]; exact hstr_ext
  have ⟨hstr_lit1, _, _⟩ := allocAt_strLit_props (m := m) (bid := bid1) (hle := hle1)
    (base := base1) (str := lit) (hsz := hsz_lit) hlit_nonnul
  iterate 4 vc_unfold
  rw [hco m1 bid1]; dsimp only
  refine ⟨⟨b_in, bid1, ext_off, 0, 4, slen_ext, lit.utf8ByteSize, rfl, hstr_ext1, hstr_lit1⟩, ?_⟩
  intro rv m2 os2 ⟨hmem12, hos2, _, _, _, _, _, _, _, r, _, _, _, hrv, _⟩
  subst os2; subst rv
  have hpre2 : PPFramePre prog.tags m0 m2 bo oo := hpre1.of_memUnchanged hmem12
  have hstr_pp2 : m2.strlenAt b_in off_pp = some slen_pp := by
    rw [strlenAt_of_blocks_eq (hmem12.2 b_in)]; exact hstr_pp1
  have hstr_ext2 : m2.strlenAt b_in ext_off = some slen_ext := by
    rw [strlenAt_of_blocks_eq (hmem12.2 b_in)]; exact hstr_ext1
  have hst_eq : SymState.mk
      [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
       ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
       ("ppstart", R.ppstart, cstrTy), ("ext", Val.ptr b_in ext_off, cstrTy),
       ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
       ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
       ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
       ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
       ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
      [] m2 os0 = { regs := R.toEnv, stack := [], mem := m2, os := os0 } := by
    simp [PPRegs.toEnv, hR_ext]
  rw [hst_eq]
  exact hK r m2 hpre2 hstr_pp2 hstr_ext2

/-- Inner `if (ext) { ... }` of stmt 19 (extracted to avoid diamond blowup from `if (q)`). -/
private theorem pp_ext_check {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_orig off_pp : Int64} {slen_pp pplen0 : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none) (hbo0 : m0.blocks bo ≠ none)
    (hR_out : R.outV = .ptr bo oo)
    (hR_orig : R.playpath = .ptr b_in off_orig)
    (hR_pp : R.ppstart = .ptr b_in off_pp)
    (hR_len : R.pplen.toInt = pplen0)
    (hR_sub0 : R.subExt = 0)
    (hpre : PPFramePre prog.tags m0 m bo oo)
    (hstr : m.strlenAt b_in off_pp = some slen_pp)
    (hpplen_le : pplen0 ≤ 2147483642)
    (hpplen_str : pplen0 ≤ slen_pp)
    (hext_case : R.ext = .null ∨ ∃ ext_off slen_ext, R.ext = .ptr b_in ext_off ∧
      m.strlenAt b_in ext_off = some slen_ext ∧
      0 ≤ ext_off.toInt ∧ ext_off.toInt.toNat ≤ off_pp.toInt.toNat + slen_pp)
    {k : ContPost}
    (hk_ret : ∀ (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.onReturn .void m' os0)
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    let tl20 := (ppAnnStmts (PPLoopInvTop prog.tags)).drop 20
    let sExt := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 19 with
      | .ifStmt _ (.block (_ :: s :: _)) _ :: _ => s
      | _ => .nop
    vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
      { normal := fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
          baseEnv .void k (s'.exitBlock 14 0) tl20
        onBreak := fun s' => k.onBreak (s'.exitBlock 14 0)
        onContinue := fun s' => k.onContinue (s'.exitBlock 14 0)
        onReturn := k.onReturn
        onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 14 0) }
      { regs := R.toEnv, stack := [], mem := m, os := os0 } sExt := by
  intro tl20 sExt
  have hexit_reg : ∀ (R' : PPRegs) (m' : Mem),
      ({ regs := R'.toEnv, stack := [], mem := m', os := os0 } : SymState).exitBlock 14 0 =
        { regs := R'.toEnv, stack := [], mem := m', os := os0 } := fun R' m' => by
    simp [SymState.exitBlock, PPRegs.toEnv, Mem.freeStack]
  rcases hext_case with hnull | ⟨ext_off, slen_ext, hR_ext, hstr_ext, h0_ext, hle_ext⟩
  · -- ext == NULL -> skip body, jump straight to pp_malloc_phase!
    dsimp only [sExt, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
      parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
    simp only [PPRegs.toEnv, hnull]
    iterate 6 vc_unfold
    have hst : SymState.mk
        [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
         ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
         ("ppstart", R.ppstart, cstrTy), ("ext", Val.null, cstrTy),
         ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
         ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
         ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
         ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
         ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
        [] m os0 = { regs := R.toEnv, stack := [], mem := m, os := os0 } := by
      simp [PPRegs.toEnv, hnull]
    rw [hst]
    exact pp_malloc_phase hP hE hbin0 hbo0 hR_out hR_pp hR_len hpre hstr hpplen_le hpplen_str
      (fun h => False.elim (h hR_sub0)) hk_ret hk_done
  · -- ext == .ptr b_in ext_off!
    -- Build reusable tail goals for the 4 outcome register updates:
    have hgo : ∀ (R' : PPRegs) (m' : Mem),
        R'.outV = .ptr bo oo → R'.ppstart = .ptr b_in off_pp → R'.pplen.toInt = pplen0 →
        R'.ext = .ptr b_in ext_off →
        PPFramePre prog.tags m0 m' bo oo → m'.strlenAt b_in off_pp = some slen_pp →
        vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
          (({ regs := R'.toEnv, stack := [], mem := m', os := os0 } : SymState).exitBlock 14 0) tl20 :=
      fun R' m' ho hp hl he hpr hst => by
        rw [hexit_reg]
        exact pp_malloc_phase hP hE hbin0 hbo0 ho hp hl hpr hst hpplen_le hpplen_str
          (fun _ => ⟨ext_off, he, h0_ext, hle_ext⟩) hk_ret hk_done
    let kInner : ContPost :=
      { normal := fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
          baseEnv .void k ((s'.exitBlock 14 0).exitBlock 14 0) tl20
        onBreak := fun s' => k.onBreak ((s'.exitBlock 14 0).exitBlock 14 0)
        onContinue := fun s' => k.onContinue ((s'.exitBlock 14 0).exitBlock 14 0)
        onReturn := k.onReturn
        onGoto := fun lbl s' => k.onGoto lbl ((s'.exitBlock 14 0).exitBlock 14 0) }
    -- Helper for `addMP4 = 1; subExt = 1;`
    have hset_mp4 : ∀ (m' : Mem), PPFramePre prog.tags m0 m' bo oo → m'.strlenAt b_in off_pp = some slen_pp →
        vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void kInner
          { regs := R.toEnv, stack := [], mem := m', os := os0 }
          (.block [.expr (.assign .eq (.var "addMP4") (.lit 1)),
                   .expr (.assign .eq (.var "subExt") (.lit 1))]) := fun m' hpr hst => by
      simp only [PPRegs.toEnv]
      iterate 12 vc_unfold
      refine ⟨⟨1, rfl⟩, fun bv1 hbv1 => ⟨⟨1, rfl⟩, fun bv2 hbv2 => ?_⟩⟩
      rw [hbv1, hbv2]
      let R' : PPRegs := { R with addMP4 := 1, subExt := 1 }
      have hfr : m'.freeStack [] = m' := by simp [Mem.freeStack]
      have heq := hgo R' m' hR_out hR_pp hR_len hR_ext hpr hst
      rw [hexit_reg] at heq
      simpa [kInner, SymState.exitBlock, PPRegs.toEnv, R', hfr] using heq
    -- Helper for `else if ((ppstart == playpath) && (strncmp(ext, ".flv", 4) == 0)) ... else if (strncmp(ext, ".mp3", 4) == 0) ...`
    have helse_flv : ∀ (m' : Mem), PPFramePre prog.tags m0 m' bo oo →
        m'.strlenAt b_in off_pp = some slen_pp → m'.strlenAt b_in ext_off = some slen_ext →
        vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void kInner
          { regs := R.toEnv, stack := [], mem := m', os := os0 }
          (.ifStmt
            ((CExpr.binary .eq (.var "ppstart") (.var "playpath")).paren.logAnd
              (CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".flv", .lit 4]) (.lit 0)).paren)
            (.block [.expr (.assign .eq (.var "subExt") (.lit 1))])
            (some (.ifStmt
              (CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".mp3", .lit 4]) (.lit 0))
              (.block [.expr (.assign .eq (.var "addMP3") (.lit 1)),
                       .expr (.assign .eq (.var "subExt") (.lit 1))])
              none))) := fun m' hpr hst hste => by
      -- Helper for the inner `if (strncmp(ext, ".mp3", 4) == 0)`
      have hmp3 : ∀ (m2 : Mem), PPFramePre prog.tags m0 m2 bo oo →
          m2.strlenAt b_in off_pp = some slen_pp → m2.strlenAt b_in ext_off = some slen_ext →
          vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void kInner
            { regs := R.toEnv, stack := [], mem := m2, os := os0 }
            (.ifStmt
              (CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".mp3", .lit 4]) (.lit 0))
              (.block [.expr (.assign .eq (.var "addMP3") (.lit 1)),
                       .expr (.assign .eq (.var "subExt") (.lit 1))])
              none) := fun m2 hpr2 hst2 hste2 => by
        unfold vcStmtGen; unfold vcExprR
        apply pp_ext_strncmp_step hP hE ".mp3" rfl (by decide) hR_ext hpr2 hst2 hste2
        intro r3 m3 hpr3 hst3 _
        iterate 6 vc_unfold
        constructor
        · intro _
          simp only [PPRegs.toEnv]
          iterate 12 vc_unfold
          refine ⟨⟨1, rfl⟩, fun bv1 hbv1 => ⟨⟨1, rfl⟩, fun bv2 hbv2 => ?_⟩⟩
          rw [hbv1, hbv2]
          let R' : PPRegs := { R with addMP3 := 1, subExt := 1 }
          have hfr : m3.freeStack [] = m3 := by simp [Mem.freeStack]
          have heq := hgo R' m3 hR_out hR_pp hR_len hR_ext hpr3 hst3
          rw [hexit_reg] at heq
          simpa [kInner, SymState.exitBlock, PPRegs.toEnv, R', hfr] using heq
        · intro _
          have hfr : m3.freeStack [] = m3 := by simp [Mem.freeStack]
          have heq := hgo R m3 hR_out hR_pp hR_len hR_ext hpr3 hst3
          rw [hexit_reg] at heq
          simpa [kInner, SymState.exitBlock, PPRegs.toEnv, hfr] using heq
      -- Now evaluate `(ppstart == playpath) && (strncmp(ext, ".flv", 4) == 0)`
      let sMp3 := AnnStmt.ifStmt
        (CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".mp3", .lit 4]) (.lit 0))
        (.block [.expr (.assign .eq (.var "addMP3") (.lit 1)),
                 .expr (.assign .eq (.var "subExt") (.lit 1))])
        none
      let eFlv : CExpr :=
        (CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".flv", .lit 4]) (.lit 0)).paren
      let bSub := AnnStmt.block [.expr (.assign .eq (.var "subExt") (.lit 1))]
      change vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void _ _
        (.ifStmt ((CExpr.binary .eq (.var "ppstart") (.var "playpath")).paren.logAnd eFlv) bSub (some sMp3))
      unfold vcStmtGen; unfold vcExprR
      simp only [PPRegs.toEnv, hR_pp, hR_orig]
      iterate 6 vc_unfold
      constructor
      · intro _
        have hst_r : SymState.mk
            [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
             ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
             ("ppstart", Val.ptr b_in off_pp, cstrTy), ("ext", R.ext, cstrTy),
             ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", Val.ptr b_in off_orig, cstrTy),
             ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
             ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
             ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
             ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
            [] m' os0 = { regs := R.toEnv, stack := [], mem := m', os := os0 } := by
          simp [PPRegs.toEnv, hR_pp, hR_orig]
        rw [hst_r]
        dsimp only [eFlv]
        unfold vcExprR; unfold vcExprR
        apply pp_ext_strncmp_step hP hE ".flv" rfl (by decide) hR_ext hpr hst hste
        intro r2 m2 hpr2 hst2 hste2
        iterate 6 vc_unfold
        constructor
        · intro _
          refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
          dsimp only [bSub]; simp only [PPRegs.toEnv]
          iterate 10 vc_unfold
          refine ⟨⟨1, rfl⟩, fun bv1 hbv1 => ?_⟩
          rw [hbv1]
          let R' : PPRegs := { R with subExt := 1 }
          have hfr : m2.freeStack [] = m2 := by simp [Mem.freeStack]
          have heq := hgo R' m2 hR_out hR_pp hR_len hR_ext hpr2 hst2
          rw [hexit_reg] at heq
          simpa [kInner, SymState.exitBlock, PPRegs.toEnv, R', hfr] using heq
        · intro _
          refine ⟨fun h => False.elim (h rfl), fun _ => hmp3 m2 hpr2 hst2 hste2⟩
      · intro _
        refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
        have hst_r : SymState.mk
            [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
             ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
             ("ppstart", Val.ptr b_in off_pp, cstrTy), ("ext", R.ext, cstrTy),
             ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", Val.ptr b_in off_orig, cstrTy),
             ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
             ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
             ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
             ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
            [] m' os0 = { regs := R.toEnv, stack := [], mem := m', os := os0 } := by
          simp [PPRegs.toEnv, hR_pp, hR_orig]
        rw [hst_r]; exact hmp3 m' hpr hst hste
    -- Now step outer `if (ext) { if ((strncmp(ext, ".f4v", 4) == 0) || (strncmp(ext, ".mp4", 4) == 0)) ... else ... }`
    dsimp only [sExt, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
      parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
    let eMp4 : CExpr :=
      (CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".mp4", .lit 4]) (.lit 0)).paren
    let bMp4 := AnnStmt.block [.expr (.assign .eq (.var "addMP4") (.lit 1)),
                               .expr (.assign .eq (.var "subExt") (.lit 1))]
    let bFlv := AnnStmt.ifStmt
      ((CExpr.binary .eq (.var "ppstart") (.var "playpath")).paren.logAnd
        (CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".flv", .lit 4]) (.lit 0)).paren)
      (.block [.expr (.assign .eq (.var "subExt") (.lit 1))])
      (some (.ifStmt
        (CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".mp3", .lit 4]) (.lit 0))
        (.block [.expr (.assign .eq (.var "addMP3") (.lit 1)),
                 .expr (.assign .eq (.var "subExt") (.lit 1))])
        none))
    let sInner := AnnStmt.block [.ifStmt
      ((CExpr.binary .eq ((CExpr.var "strncmp").call [.var "ext", .strLit ".f4v", .lit 4]) (.lit 0)).paren.logOr eMp4)
      bMp4 (some bFlv)]
    change vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void _ _
      (.ifStmt (.var "ext") sInner none)
    unfold vcStmtGen; unfold vcExprR
    simp only [PPRegs.toEnv, hR_ext]
    iterate 4 vc_unfold
    refine ⟨?_, fun h => False.elim (h trivial)⟩
    have hst_r : SymState.mk
        [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
         ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
         ("ppstart", R.ppstart, cstrTy), ("ext", Val.ptr b_in ext_off, cstrTy),
         ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
         ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
         ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
         ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
         ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
        [] m os0 = { regs := R.toEnv, stack := [], mem := m, os := os0 } := by
      simp [PPRegs.toEnv, hR_ext]
    rw [hst_r]
    -- Unfold `sInner`
    dsimp only [sInner]
    unfold vcStmtGen
    have hlen14 : R.toEnv.length = 14 := rfl
    have hstk0 : ([] : Env).length = 0 := rfl
    simp only [hlen14, hstk0, vcStmtListGen_singleton_mk]
    unfold vcStmtGen; unfold vcExprR; unfold vcExprR; unfold vcExprR
    apply pp_ext_strncmp_step hP hE ".f4v" rfl (by decide) hR_ext hpre hstr hstr_ext
    intro r1 m1 hpr1 hst1 hste1
    iterate 6 vc_unfold
    constructor
    · -- strncmp(ext, ".f4v", 4) == 0 -> short-circuit `||` true!
      intro _
      refine ⟨fun _ => hset_mp4 m1 hpr1 hst1, fun h => False.elim (h (by decide))⟩
    · -- strncmp(ext, ".f4v", 4) != 0 -> evaluate `(strncmp(ext, ".mp4", 4) == 0)`
      intro _
      dsimp only [eMp4]
      unfold vcExprR; unfold vcExprR
      apply pp_ext_strncmp_step hP hE ".mp4" rfl (by decide) hR_ext hpr1 hst1 hste1
      intro r2 m2 hpr2 hst2 hste2
      iterate 6 vc_unfold
      constructor
      · intro _; refine ⟨fun _ => hset_mp4 m2 hpr2 hst2, fun h => False.elim (h (by decide))⟩
      · intro _; refine ⟨fun h => False.elim (h rfl), fun _ => helse_flv m2 hpr2 hst2 hste2⟩

/-- Helper: `vcIntBinOp` for `i64` vs `i32` comparisons (`>=` / `<=`). -/
private theorem vcIntBinOp_i64_cmp_i32 (op : BinOp) (hop : op = .ge ∨ op = .le)
    (v1 : BitVec IntKind.i64.bits) (v2 : BitVec IntKind.i32.bits) :
    vcIntBinOp op .i64 v1 .i32 v2 =
      (True, .int .i32 (if Sem.cmpOrd op v1.toInt v2.toInt then 1 else 0), .int .i32) := by
  have hua : IntKind.i64.usualArith .i32 = .i64 := rfl
  have hb2 : v2.toInt.bmod (2 ^ IntKind.i64.bits) = v2.toInt := by
    have h2ge : -(2 ^ 31 : Int) ≤ v2.toInt := BitVec.le_toInt v2
    have h2lt : v2.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 v2
    exact Int.bmod_eq_of_le (by change -(2 ^ 63 : Int) ≤ _; omega) (by change _ < (2 ^ 63 : Int); omega)
  unfold vcIntBinOp VCGen.valIntNum
  rcases hop with rfl | rfl <;> simp [hua, IntKind.signed, hb2]

/-- Helper: `ptr - k` for `char *`/`const char *`. -/
private theorem applyBinary_ptr_sub_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {pty el : CTy} {k : Nat}
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = .int .i8)
    (hb : m.blocks b = some blk) (hlo : 0 ≤ off.toInt + (- (k : Int)))
    (hhi : off.toInt + (- (k : Int)) ≤ blk.size) (hk31 : k < 2 ^ 31) :
    Sem.applyBinary cfg tags m .sub (.ptr b off) pty
      (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32) =
      some (.ptr b (Int64.ofInt (off.toInt + (- (k : Int)))), pty.unqual) := by
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hval : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) = some (.i32, (k : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, ↓reduceIte, hki]
  have hadd := evalPtrAdd_i8 (cfg := cfg) (tags := tags) hel hb hlo hhi
  unfold Sem.applyBinary
  simp only [hpty, hval, hadd, CTy.isPtr, CTy.unqual, Bool.true_or, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, Option.map_some]

/-- Helper: arithmetic bounds for `q - 4` inside `pp_ext_phase`. -/
private theorem pp_q_sub4_bounds {off_pp q_off : Int64} {slen_pp blk_sz : Nat}
    (h0_pp : 0 ≤ off_pp.toInt) (hlt_pp : off_pp.toInt.toNat + slen_pp < blk_sz)
    (hsz_lt : blk_sz < ptrDiffLimit)
    (_hq_lo : off_pp.toInt ≤ q_off.toInt) (hq_hi : q_off.toInt ≤ off_pp.toInt + slen_pp)
    (hge4 : 4 ≤ q_off.toInt - off_pp.toInt) :
    let d := (q_off.toInt - off_pp.toInt).toNat - 4
    d ≤ slen_pp ∧
    0 ≤ q_off.toInt + (-4 : Int) ∧
    q_off.toInt + (-4 : Int) ≤ blk_sz ∧
    q_off.toInt + (-4 : Int) = off_pp.toInt + (d : Int) ∧
    0 ≤ (Int64.ofInt (off_pp.toInt + (d : Int))).toInt ∧
    (Int64.ofInt (off_pp.toInt + (d : Int))).toInt.toNat ≤ off_pp.toInt.toNat + slen_pp := by
  have hlim := ptrDiffLimit_eq
  have hd : (q_off.toInt - off_pp.toInt).toNat - 4 ≤ slen_pp := by omega
  have hlt_d : off_pp.toInt.toNat + ((q_off.toInt - off_pp.toInt).toNat - 4) < ptrDiffLimit := by omega
  have hi := int64_ofInt_add_toInt h0_pp hlt_d
  exact ⟨hd, by omega, by omega, by omega, by rw [hi]; omega, by rw [hi]; omega⟩

/-- Helper: arithmetic bounds for `&ppstart[pplen - 4]` inside `pp_ext_phase`. -/
private theorem pp_idx_sub4_bounds {off_pp : Int64} {slen_pp pplen0 blk_sz : Nat}
    (h0_pp : 0 ≤ off_pp.toInt) (hlt_pp : off_pp.toInt.toNat + slen_pp < blk_sz)
    (hsz_lt : blk_sz < ptrDiffLimit)
    (hpplen_str : pplen0 ≤ slen_pp) (hge4 : 4 ≤ pplen0) :
    let d := pplen0 - 4
    d ≤ slen_pp ∧
    0 ≤ off_pp.toInt + (d : Int) ∧
    off_pp.toInt + (d : Int) ≤ blk_sz ∧
    0 ≤ (Int64.ofInt (off_pp.toInt + (d : Int))).toInt ∧
    (Int64.ofInt (off_pp.toInt + (d : Int))).toInt.toNat ≤ off_pp.toInt.toNat + slen_pp := by
  have hlim := ptrDiffLimit_eq
  have hd : pplen0 - 4 ≤ slen_pp := by omega
  have hlt_d : off_pp.toInt.toNat + (pplen0 - 4) < ptrDiffLimit := by omega
  have hi := int64_ofInt_add_toInt h0_pp hlt_d
  exact ⟨hd, by omega, by omega, by rw [hi]; omega, by rw [hi]; omega⟩

/-- Extension detection phase (`stmts 19..27`). -/
private theorem pp_ext_phase {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_orig off_pp : Int64} {slen_pp pplen0 : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none) (hbo0 : m0.blocks bo ≠ none)
    (hR_out : R.outV = .ptr bo oo)
    (hR_orig : R.playpath = .ptr b_in off_orig)
    (hR_pp : R.ppstart = .ptr b_in off_pp)
    (hR_len : R.pplen.toInt = pplen0)
    (hR_sub0 : R.subExt = 0)
    (hR_ext0 : R.ext = .null)
    (hq_case : R.q = .null ∨ ∃ q_off, R.q = .ptr b_in q_off ∧
      off_pp.toInt ≤ q_off.toInt ∧ q_off.toInt ≤ off_pp.toInt + slen_pp)
    (hpre : PPFramePre prog.tags m0 m bo oo)
    (hstr : m.strlenAt b_in off_pp = some slen_pp)
    (hpplen_le : pplen0 ≤ 2147483642)
    (hpplen_str : pplen0 ≤ slen_pp)
    {k : ContPost}
    (hk_ret : ∀ (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.onReturn .void m' os0)
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      ((ppAnnStmts (PPLoopInvTop prog.tags)).drop 19) := by
  let tl20 := (ppAnnStmts (PPLoopInvTop prog.tags)).drop 20
  let s19 := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 19 with | s :: _ => s | [] => .nop
  have hdrop19 : (ppAnnStmts (PPLoopInvTop prog.tags)).drop 19 = s19 :: tl20 := rfl
  rw [hdrop19]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  let sExt := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 19 with
    | .ifStmt _ (.block (_ :: s :: _)) _ :: _ => s | _ => .nop
  let sIfQ := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 19 with
    | .ifStmt _ (.block (s :: _)) _ :: _ => s | _ => .nop
  let b19 : AnnStmt := .block [sIfQ, sExt]
  have hs19_eq : s19 = .ifStmt (CExpr.binary .ge (.var "pplen") (.lit 4)) b19 none := rfl
  rw [hs19_eq]
  unfold vcStmtGen
  simp only [PPRegs.toEnv]
  iterate 6 vc_unfold
  have hst_r : SymState.mk
      [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
       ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
       ("ppstart", R.ppstart, cstrTy), ("ext", R.ext, cstrTy),
       ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
       ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
       ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
       ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
       ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
      [] m os0 = { regs := R.toEnv, stack := [], mem := m, os := os0 } := rfl
  have h4_i : (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 := by decide
  by_cases hge4 : (4 : Nat) ≤ pplen0
  · have hge_p : R.pplen.toInt ≥ (BitVec.ofInt IntKind.i32.bits 4).toInt := by rw [hR_len, h4_i]; omega
    rw [decide_eq_true hge_p]
    refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
    rw [hst_r]
    dsimp only [b19]
    unfold vcStmtGen
    have hlen14 : R.toEnv.length = 14 := rfl
    have hstk0 : ([] : Env).length = 0 := rfl
    rw [hlen14, hstk0]
    apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    obtain ⟨blk_in, hbin, h0_pp, hlt_pp, _, _⟩ := strlenAt_full hstr
    rcases hq_case with hq_null | ⟨q_off, hR_q, hq_lo, hq_hi⟩
    · -- q == NULL -> `ext = &ppstart[pplen - 4];`
      obtain ⟨hsub4_b, hsub4_i⟩ := i32_subk_bounds R.pplen 4 (by rw [hR_len]; omega) (by decide)
      have hbnds := pp_idx_sub4_bounds h0_pp hlt_pp blk_in.sizeLt hpplen_str hge4
      have hsub4_nat : (R.pplen - BitVec.ofInt IntKind.i32.bits 4).toInt = ((pplen0 - 4 : Nat) : Int) := by
        rw [show (4 : Int) = ((4 : Nat) : Int) from rfl, hsub4_i, hR_len]; omega
      have hadd_ext : Sem.evalPtrAdd strict prog.tags m (.ptr b_in off_pp) (.const_ (.int .i8))
          (R.pplen - BitVec.ofInt IntKind.i32.bits 4).toInt =
          some (.ptr b_in (Int64.ofInt (off_pp.toInt + ((pplen0 - 4 : Nat) : Int)))) := by
        rw [hsub4_nat]
        exact evalPtrAdd_i8 rfl hbin hbnds.2.1 hbnds.2.2.1
      dsimp only [sIfQ, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
        parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
      simp only [PPRegs.toEnv, hq_null, hR_pp]
      iterate 14 vc_unfold
      refine ⟨hsub4_b, ?_⟩
      rw [hadd_ext]; dsimp only
      refine ⟨Or.inr ⟨b_in, _, rfl⟩, fun ext_off hext_eq => ?_⟩
      subst ext_off
      let R' : PPRegs := { R with ext := .ptr b_in (Int64.ofInt (off_pp.toInt + ((pplen0 - 4 : Nat) : Int))) }
      have hst' : SymState.mk
          [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
           ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
           ("ppstart", Val.ptr b_in off_pp, cstrTy),
           ("ext", Val.ptr b_in (Int64.ofInt (off_pp.toInt + ((pplen0 - 4 : Nat) : Int))), cstrTy),
           ("q", Val.null, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
           ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
           ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
           ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
           ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
          [] m os0 = { regs := R'.toEnv, stack := [], mem := m, os := os0 } := by
        simp [R', PPRegs.toEnv, hq_null, hR_pp]
      rw [hst']
      have hstr_ext : m.strlenAt b_in (Int64.ofInt (off_pp.toInt + ((pplen0 - 4 : Nat) : Int))) =
          some (slen_pp - (pplen0 - 4)) := strlenAt_suffix hstr hbnds.1
      exact pp_ext_check hP hE (R := R') hbin0 hbo0 hR_out hR_orig hR_pp hR_len hR_sub0 hpre hstr
        hpplen_le hpplen_str (.inr ⟨_, slen_pp - (pplen0 - 4), rfl, hstr_ext, hbnds.2.2.2.1, hbnds.2.2.2.2⟩)
        hk_ret hk_done
    · -- q == .ptr b_in q_off -> `if (q - ppstart >= 4 && q - ppstart <= pplen) ext = q - 4;`
      have hdiff_q : Sem.evalPtrDiff strict prog.tags m (.ptr b_in q_off) (.ptr b_in off_pp) (.const_ (.int .i8)) =
          some (.int .i64 (BitVec.ofInt IntKind.i64.bits (q_off.toInt - off_pp.toInt))) :=
        evalPtrDiff_i8 rfl hbin ⟨by omega, by omega⟩ ⟨h0_pp, by omega⟩
      have hdiff_apply : Sem.applyBinary strict prog.tags m .sub (.ptr b_in q_off) cstrTy (.ptr b_in off_pp) cstrTy =
          some (.int .i64 (BitVec.ofInt IntKind.i64.bits (q_off.toInt - off_pp.toInt)), .int .i64) := by
        unfold Sem.applyBinary; simp only [cstrTy, CTy.isPtr, CTy.unqual, Bool.true_or, Bool.and_true, ↓reduceIte,
          hdiff_q, Option.map_some]
      have hdiff_toInt : (BitVec.ofInt IntKind.i64.bits (q_off.toInt - off_pp.toInt)).toInt = q_off.toInt - off_pp.toInt := by
        change (BitVec.ofInt 64 (q_off.toInt - off_pp.toInt)).toInt = _
        have hlim := ptrDiffLimit_eq; have hlt := blk_in.sizeLt
        rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
      -- Protect the RHS of `&&` and the assignment body with `let`s before unfolding!
      dsimp only [sIfQ, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
        parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
      let eRhs : CExpr := CExpr.binary .le (CExpr.binary .sub (.var "q") (.var "ppstart")) (.var "pplen")
      let sSetExt : AnnStmt := .expr (.assign .eq (.var "ext") (CExpr.binary .sub (.var "q") (.lit 4)))
      let sInnerQ : AnnStmt := .block [.ifStmt
        ((CExpr.binary .ge (CExpr.binary .sub (.var "q") (.var "ppstart")) (.lit 4)).logAnd eRhs) sSetExt none]
      change vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void _ _
        (.ifStmt (.var "q") sInnerQ _)
      unfold vcStmtGen; unfold vcExprR
      simp only [PPRegs.toEnv, hR_q]
      iterate 4 vc_unfold
      refine ⟨?_, fun h => False.elim (h trivial)⟩
      have hst_q : SymState.mk
          [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
           ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
           ("ppstart", R.ppstart, cstrTy), ("ext", R.ext, cstrTy),
           ("q", Val.ptr b_in q_off, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
           ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
           ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
           ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
           ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
          [] m os0 = { regs := R.toEnv, stack := [], mem := m, os := os0 } := by
        simp [PPRegs.toEnv, hR_q]
      rw [hst_q]
      have hskip : vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
          { normal := fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
              baseEnv .void k (s'.exitBlock 14 0) tl20
            onBreak := fun s' => k.onBreak (s'.exitBlock 14 0)
            onContinue := fun s' => k.onContinue (s'.exitBlock 14 0)
            onReturn := k.onReturn
            onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 14 0) }
          (({ regs := R.toEnv, stack := [], mem := m, os := os0 } : SymState).exitBlock 14 0) sExt := by
        have hex : ({ regs := R.toEnv, stack := [], mem := m, os := os0 } : SymState).exitBlock 14 0 =
            { regs := R.toEnv, stack := [], mem := m, os := os0 } := by
          simp [SymState.exitBlock, PPRegs.toEnv, Mem.freeStack]
        rw [hex]
        exact pp_ext_check hP hE hbin0 hbo0 hR_out hR_orig hR_pp hR_len hR_sub0 hpre hstr
          hpplen_le hpplen_str (.inl hR_ext0) hk_ret hk_done
      dsimp only [sInnerQ]
      unfold vcStmtGen
      rw [hlen14, hstk0, vcStmtListGen_singleton_mk]
      unfold vcStmtGen; unfold vcExprR
      simp only [PPRegs.toEnv, hR_q, hR_pp]
      iterate 8 vc_unfold
      have hsub_ne : (BinOp.sub == BinOp.eq || BinOp.sub == BinOp.ne) = false := rfl
      simp only [vcBinary, hsub_ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        cstrTy, CTy.unqual, CTy.intKind?, hdiff_apply]
      rw [vcIntBinOp_i64_cmp_i32 .ge (.inl rfl)]; dsimp only
      refine ⟨trivial, ?_⟩
      by_cases hq4 : 4 ≤ q_off.toInt - off_pp.toInt
      · have hq4_p : (BitVec.ofInt IntKind.i64.bits (q_off.toInt - off_pp.toInt)).toInt ≥
            (BitVec.ofInt IntKind.i32.bits 4).toInt := by
          rw [hdiff_toInt, show (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 by decide]; omega
        simp only [Sem.cmpOrd, hq4_p, decide_true, ↓reduceIte, vcBranch, vcTruthy]
        refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
        dsimp only [eRhs]
        iterate 8 vc_unfold
        simp only [vcBinary, hsub_ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          CTy.unqual, CTy.intKind?, hdiff_apply]
        rw [vcIntBinOp_i64_cmp_i32 .le (.inr rfl)]; dsimp only
        refine ⟨trivial, ?_⟩
        by_cases hqle : q_off.toInt - off_pp.toInt ≤ pplen0
        · have hqle_p : (BitVec.ofInt IntKind.i64.bits (q_off.toInt - off_pp.toInt)).toInt ≤ R.pplen.toInt := by
            rw [hdiff_toInt, hR_len]; exact hqle
          simp only [Sem.cmpOrd, hqle_p, decide_true, ↓reduceIte]
          refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
          refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
          have hbnds := pp_q_sub4_bounds h0_pp hlt_pp blk_in.sizeLt hq_lo hq_hi hq4
          have hsub_ptr : Sem.applyBinary strict prog.tags m .sub (.ptr b_in q_off) cstrTy
              (.int .i32 (BitVec.ofInt IntKind.i32.bits 4)) (.int .i32) =
              some (.ptr b_in (Int64.ofInt (off_pp.toInt + (((q_off.toInt - off_pp.toInt).toNat - 4 : Nat) : Int))),
                cstrTy) := by
            have h := applyBinary_ptr_sub_i32 (cfg := strict) (tags := prog.tags) (pty := cstrTy)
              (el := .const_ (.int .i8)) (k := 4) rfl rfl hbin hbnds.2.1 hbnds.2.2.1 (by decide)
            rw [show ((4 : Nat) : Int) = 4 from rfl, hbnds.2.2.2.1] at h; exact h
          dsimp only [sSetExt]
          iterate 10 vc_unfold
          simp only [vcBinary, hsub_ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, cstrTy, hsub_ptr]
          refine ⟨Or.inr ⟨b_in, _, rfl⟩, fun ext_off hext_eq => ?_⟩
          subst ext_off
          let d := (q_off.toInt - off_pp.toInt).toNat - 4
          let R' : PPRegs := { R with ext := .ptr b_in (Int64.ofInt (off_pp.toInt + (d : Int))) }
          have hst' : SymState.mk
              [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
               ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
               ("ppstart", Val.ptr b_in off_pp, cstrTy),
               ("ext", Val.ptr b_in (Int64.ofInt (off_pp.toInt + (d : Int))), cstrTy),
               ("q", Val.ptr b_in q_off, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
               ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
               ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
               ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
               ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
              [] m os0 = { regs := R'.toEnv, stack := [], mem := m, os := os0 } := by
            simp [R', PPRegs.toEnv, hR_q, hR_pp]
          rw [hst']
          have hstr_ext : m.strlenAt b_in (Int64.ofInt (off_pp.toInt + (d : Int))) =
              some (slen_pp - d) := strlenAt_suffix hstr hbnds.1
          exact pp_ext_check hP hE (R := R') hbin0 hbo0 hR_out hR_orig hR_pp hR_len hR_sub0 hpre hstr
            hpplen_le hpplen_str (.inr ⟨_, slen_pp - d, rfl, hstr_ext, hbnds.2.2.2.2.1, hbnds.2.2.2.2.2⟩)
            hk_ret hk_done
        · have hnqle_p : ¬ ((BitVec.ofInt IntKind.i64.bits (q_off.toInt - off_pp.toInt)).toInt ≤ R.pplen.toInt) := by
            rw [hdiff_toInt, hR_len]; exact hqle
          simp only [Sem.cmpOrd, hnqle_p, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => ?_⟩⟩
          have hfr : m.freeStack [] = m := by simp [Mem.freeStack]
          simpa [SymState.exitBlock, PPRegs.toEnv, hR_q, hR_pp, hfr] using hskip
      · have hnq4_p : ¬ ((BitVec.ofInt IntKind.i64.bits (q_off.toInt - off_pp.toInt)).toInt ≥
            (BitVec.ofInt IntKind.i32.bits 4).toInt) := by
          rw [hdiff_toInt, show (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 by decide]; omega
        simp only [Sem.cmpOrd, hnq4_p, decide_false, Bool.false_eq_true, ↓reduceIte, vcBranch, vcTruthy]
        refine ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => ?_⟩⟩
        have hfr : m.freeStack [] = m := by simp [Mem.freeStack]
        simpa [SymState.exitBlock, PPRegs.toEnv, hR_q, hR_pp, hfr] using hskip
  · -- pplen < 4 -> skip stmt 19 block, jump straight to pp_malloc_phase!
    have hnge_p : ¬ (R.pplen.toInt ≥ (BitVec.ofInt IntKind.i32.bits 4).toInt) := by rw [hR_len, h4_i]; omega
    rw [decide_eq_false hnge_p]
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    rw [hst_r]
    exact pp_malloc_phase hP hE hbin0 hbo0 hR_out hR_pp hR_len hpre hstr hpplen_le hpplen_str
      (fun h => False.elim (h hR_sub0)) hk_ret hk_done

/-- Length guard & `q = strchr(ppstart, '?')` phase (`stmts 17..27`). -/
private theorem pp_tail_from_17 {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_orig off_pp : Int64} {slen_pp pplen0 : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none) (hbo0 : m0.blocks bo ≠ none)
    (hR_out : R.outV = .ptr bo oo)
    (hR_orig : R.playpath = .ptr b_in off_orig)
    (hR_pp : R.ppstart = .ptr b_in off_pp)
    (hR_len : R.pplen.toInt = pplen0)
    (hR_sub0 : R.subExt = 0)
    (hR_ext0 : R.ext = .null)
    (hpre : PPFramePre prog.tags m0 m bo oo)
    (hstr : m.strlenAt b_in off_pp = some slen_pp)
    (hpplen_str : pplen0 ≤ slen_pp)
    {k : ContPost}
    (hk_ret : ∀ (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.onReturn .void m' os0)
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      ((ppAnnStmts (PPLoopInvTop prog.tags)).drop 17) := by
  let tl18 := (ppAnnStmts (PPLoopInvTop prog.tags)).drop 18
  let s17 := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 17 with | s :: _ => s | [] => .nop
  have hdrop17 : (ppAnnStmts (PPLoopInvTop prog.tags)).drop 17 = s17 :: tl18 := rfl
  rw [hdrop17]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  have hc_sub : (BitVec.ofInt IntKind.i32.bits 2147483647 - BitVec.ofInt IntKind.i32.bits 5).toInt = 2147483642 := by
    decide
  dsimp only [s17, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
    parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
  unfold vcStmtGen
  simp only [PPRegs.toEnv]
  iterate 8 vc_unfold
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  by_cases hgt : 2147483642 < pplen0
  · have hgt_p : R.pplen.toInt > (BitVec.ofInt IntKind.i32.bits 2147483647 - BitVec.ofInt IntKind.i32.bits 5).toInt := by
      rw [hR_len, hc_sub]; omega
    rw [decide_eq_true hgt_p]
    refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
    exact hk_ret m hpre.to_post
  · have hngt_p : ¬ (R.pplen.toInt > (BitVec.ofInt IntKind.i32.bits 2147483647 - BitVec.ofInt IntKind.i32.bits 5).toInt) := by
      rw [hR_len, hc_sub]; omega
    rw [decide_eq_false hngt_p]
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    have hpplen_le : pplen0 ≤ 2147483642 := Nat.le_of_not_lt hgt
    -- Stmt 18: `q = strchr(ppstart, '?');`
    let tl19 := (ppAnnStmts (PPLoopInvTop prog.tags)).drop 19
    let s18 := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 18 with | s :: _ => s | [] => .nop
    have hdrop18 : tl18 = s18 :: tl19 := rfl
    rw [hdrop18]
    apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    have hno_g : baseEnv.lookup "strchr" = none := hP.noGlobal "strchr" (by simp)
    have hno_e : Sem.enumConst? prog.tags "strchr" = none := hP.noEnum "strchr" (by simp)
    have hco : ∀ m1, Sem.coerceCallArgs m1 [cstrTy, .int .i32] false
        [(.ptr b_in off_pp, cstrTy), (.int .i32 (BitVec.ofInt IntKind.i32.bits 63), .int .i32)] =
        some [.ptr b_in off_pp, .int .i32 63] := fun m1 => by
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
        Sem.ofIntCast, IntKind.signed, cstrTy]
    dsimp only [s18, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
      parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
    simp only [hR_pp]
    iterate 14 vc_unfold
    simp only [hno_g, hno_e, hP.proto_strchr, parseurlExtSpecs, strchrSpec,
      CallSpec.of_rel, Option.map_some, List.map, CTy.unqual]
    refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    rw [hco m]; dsimp only
    refine ⟨⟨b_in, off_pp, 63, slen_pp, rfl, hstr⟩, ?_⟩
    intro rv m1 os1 ⟨hmem1, hos1, b1, off1, c1, len1, hargs1, hs1, hchr1⟩
    subst os1
    injection hargs1 with h1 h2; injection h1 with hb1 ho1; injection h2 with h3 _
    injection h3 with _ hc1; subst b1 off1 c1
    rw [hstr] at hs1; cases hs1
    have hpre1 : PPFramePre prog.tags m0 m1 bo oo := hpre.of_memUnchanged hmem1
    have hstr1 : m1.strlenAt b_in off_pp = some slen_pp := by
      rw [strlenAt_of_blocks_eq (hmem1.2 b_in)]; exact hstr
    have hq_res := memchrStep_strchr_nonnul hstr (by decide) hchr1
    obtain ⟨blk_in, _, h0_pp, hlt_pp, _, _⟩ := strlenAt_full hstr
    have hq_case : rv = .null ∨ ∃ q_off, rv = .ptr b_in q_off ∧
        off_pp.toInt ≤ q_off.toInt ∧ q_off.toInt ≤ off_pp.toInt + slen_pp := by
      rcases hq_res with rfl | ⟨k, hk, rfl, _⟩
      · exact .inl rfl
      · have hlim_k : off_pp.toInt.toNat + k < ptrDiffLimit :=
          Nat.lt_of_lt_of_le (by omega) blk_in.sizeLt
        have hi := int64_ofInt_add_toInt h0_pp hlim_k
        exact .inr ⟨_, rfl, by rw [hi]; omega, by rw [hi]; omega⟩
    let R1 : PPRegs := { R with q := rv }
    have hst1 : ∀ rv', rv' = rv → SymState.mk
        [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
         ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
         ("ppstart", Val.ptr b_in off_pp, cstrTy), ("ext", R.ext, cstrTy),
         ("q", rv', cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
         ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
         ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
         ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
         ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
        [] m1 os0 = { regs := R1.toEnv, stack := [], mem := m1, os := os0 } := fun rv' hrv' => by
      subst hrv'; simp [R1, PPRegs.toEnv, hR_pp]
    rcases hq_res with hrv | ⟨k, _, hrv, _⟩
    · rw [hrv]; simp only [cstrTy, CTy.unqual, ValScalarTyped, vcBindVal]
      refine ⟨.inl rfl, ?_⟩
      have hst1' := hst1 .null hrv.symm
      rw [hst1']
      exact pp_ext_phase hP hE (R := R1) hbin0 hbo0 hR_out hR_orig hR_pp hR_len hR_sub0 hR_ext0
        hq_case hpre1 hstr1 hpplen_le hpplen_str hk_ret hk_done
    · rw [hrv]; simp only [cstrTy, CTy.unqual, ValScalarTyped, vcBindVal]
      refine ⟨.inr ⟨b_in, _, rfl⟩, fun off' hoff' => ?_⟩
      subst off'
      have hst1' := hst1 (.ptr b_in (Int64.ofInt (off_pp.toInt + k))) hrv.symm
      rw [hst1']
      exact pp_ext_phase hP hE (R := R1) hbin0 hbo0 hR_out hR_orig hR_pp hR_len hR_sub0 hR_ext0
        hq_case hpre1 hstr1 hpplen_le hpplen_str hk_ret hk_done

/-- Helper: `int` (`> 0` or `≤ 2147483642`) cast to `size_t` (`u64`) and back. -/
private theorem u64_ofNat_toNat {n : Nat} (hn : n < ptrDiffLimit) :
    (BitVec.ofNat IntKind.u64.bits n).toNat = n := by
  have hlim := ptrDiffLimit_eq
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

private theorem cast_u64_to_i32_toInt {v : BitVec IntKind.u64.bits} {n : Nat}
    (hv : v.toNat = n) (hn : n ≤ 2147483642) :
    (BitVec.ofInt IntKind.i32.bits (v.toNat : Int)).toInt = n := by
  rw [hv]
  change (BitVec.ofInt 32 (n : Int)).toInt = n
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `slist=` parsing phase (`stmts 16..27`). -/
private theorem pp_tail_from_16 {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_orig off_pp : Int64} {slen_pp pplen0 : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none) (hbo0 : m0.blocks bo ≠ none)
    (hR_out : R.outV = .ptr bo oo)
    (hR_orig : R.playpath = .ptr b_in off_orig)
    (hR_pp : R.ppstart = .ptr b_in off_pp)
    (hR_len : R.pplen.toInt = pplen0)
    (hR_sub0 : R.subExt = 0)
    (hR_ext0 : R.ext = .null)
    (hpre : PPFramePre prog.tags m0 m bo oo)
    (hstr : m.strlenAt b_in off_pp = some slen_pp)
    (hpplen_str : pplen0 ≤ slen_pp)
    {k : ContPost}
    (hk_ret : ∀ (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.onReturn .void m' os0)
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      ((ppAnnStmts (PPLoopInvTop prog.tags)).drop 16) := by
  let tl17 := (ppAnnStmts (PPLoopInvTop prog.tags)).drop 17
  let s16 := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 16 with | s :: _ => s | [] => .nop
  have hdrop16 : (ppAnnStmts (PPLoopInvTop prog.tags)).drop 16 = s16 :: tl17 := rfl
  rw [hdrop16]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  let sBody16 := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 16 with
    | .ifStmt _ b _ :: _ => b | _ => .nop
  let eRhs16 : CExpr :=
    CExpr.binary .ne (CExpr.assign .eq (.var "temp") ((CExpr.var "strstr").call [.var "ppstart", .strLit "slist="])).paren (.lit 0)
  have hs16_eq : s16 = .ifStmt
      ((CExpr.binary .eq (CExpr.deref (.var "ppstart")) (.lit 63 .i32 .none .char)).paren.logAnd eRhs16)
      sBody16 none := rfl
  rw [hs16_eq]
  obtain ⟨blk_in, v0, hbin, _, _, hrd0⟩ :=
    strlenAt_readVal_i8_zero (tags := prog.tags) hstr (ty := .const_ (.int .i8)) rfl
  let vb0 : BitVec IntKind.i8.bits := v0.toBitVec
  have hrd0' : Sem.readVal prog.tags m b_in off_pp (.const_ (.int .i8)) = some (.int .i8 vb0) := hrd0
  have hst_r : SymState.mk
      [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
       ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
       ("ppstart", Val.ptr b_in off_pp, cstrTy), ("ext", R.ext, cstrTy),
       ("q", R.q, cstrTy), ("temp", R.temp, cstrTy), ("playpath", R.playpath, cstrTy),
       ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
       ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
       ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
       ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
      [] m os0 = { regs := R.toEnv, stack := [], mem := m, os := os0 } := by
    simp [PPRegs.toEnv, hR_pp]
  unfold vcStmtGen; unfold vcExprR
  simp only [PPRegs.toEnv, hR_pp]
  iterate 8 vc_unfold
  rw [hrd0']; dsimp only
  iterate 4 vc_unfold
  refine ⟨⟨blk_in, hbin⟩, ?_⟩
  constructor
  · -- `*ppstart == '?'` is true -> evaluate `(temp = strstr(ppstart, "slist=")) != 0`
    intro _
    dsimp only [eRhs16]
    have hno_gs : baseEnv.lookup "strstr" = none := hP.noGlobal "strstr" (by simp)
    have hno_es : Sem.enumConst? prog.tags "strstr" = none := hP.noEnum "strstr" (by simp)
    have hsz_lit : "slist=".utf8ByteSize + 1 < ptrDiffLimit := by
      have := ptrDiffLimit_eq; change 7 < _; omega
    have hco_s : ∀ m1 (b1 : BlockId),
        Sem.coerceCallArgs m1 [cstrTy, cstrTy] false [(.ptr b_in off_pp, cstrTy), (.ptr b1 0, cstrTy)] =
          some [.ptr b_in off_pp, .ptr b1 0] := fun m1 b1 => by
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, cstrTy]
    iterate 14 vc_unfold
    simp only [hno_gs, hno_es, hP.proto_strstr, parseurlExtSpecs, strstrSpec,
      CallSpec.of_rel, Option.map_some, List.map, CTy.unqual]
    refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    refine ⟨hsz_lit, fun bid1 hle1 base1 => ?_⟩
    let m1 := allocAt m bid1 hle1 ("slist=".utf8ByteSize + 1) 1 .ro .global base1
      (fun i => .byte (("slist=".toUTF8[i]?).getD 0)) hsz_lit (by decide) (Nat.mod_one _)
    have hne_bin1 : b_in ≠ bid1 :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hbin) hle1)
    have hpre1 : PPFramePre prog.tags m0 m1 bo oo := hpre.of_allocAt_global
    have hstr1 : m1.strlenAt b_in off_pp = some slen_pp := by
      rw [strlenAt_of_blocks_eq (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne_bin1)]; exact hstr
    have ⟨hstr_lit1, _, _⟩ := allocAt_strLit_props (m := m) (bid := bid1) (hle := hle1)
      (base := base1) (str := "slist=") (hsz := hsz_lit) (by decide)
    iterate 4 vc_unfold
    rw [hco_s m1 bid1]; dsimp only
    refine ⟨⟨b_in, bid1, off_pp, 0, slen_pp, "slist=".utf8ByteSize, rfl, hstr1, hstr_lit1⟩, ?_⟩
    intro rv m2 os2 ⟨hmem2, hos2, bh, bn, oh, on_, hlen, nlen, hargs, hh, hn, hres⟩
    subst os2
    injection hargs with h1 h2; injection h1 with hbh hoh; injection h2 with h3 _
    injection h3 with hbn hon; subst bh bn oh on_
    rw [hstr1] at hh; cases hh; rw [hstr_lit1] at hn; cases hn
    have hpre2 : PPFramePre prog.tags m0 m2 bo oo := hpre1.of_memUnchanged hmem2
    have hstr2 : m2.strlenAt b_in off_pp = some slen_pp := by
      rw [strlenAt_of_blocks_eq (hmem2.2 b_in)]; exact hstr1
    rcases hres with rfl | ⟨idx, hidx6, rfl⟩
    · -- strstr returned NULL -> temp = NULL, skip sBody16, go to pp_tail_from_17!
      iterate 8 vc_unfold
      refine ⟨.inl rfl, fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => ?_⟩⟩
      let R2 : PPRegs := { R with temp := .null }
      have hst2 : SymState.mk
          [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
           ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
           ("ppstart", Val.ptr b_in off_pp, cstrTy), ("ext", R.ext, cstrTy),
           ("q", R.q, cstrTy), ("temp", Val.null, cstrTy), ("playpath", R.playpath, cstrTy),
           ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
           ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
           ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
           ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
          [] m2 os0 = { regs := R2.toEnv, stack := [], mem := m2, os := os0 } := by
        simp [R2, PPRegs.toEnv, hR_pp]
      rw [hst2]
      exact pp_tail_from_17 hP hE (R := R2) hbin0 hbo0 hR_out hR_orig hR_pp hR_len hR_sub0 hR_ext0
        hpre2 hstr2 hpplen_str hk_ret hk_done
    · -- strstr hit at `off_pp + idx` with `idx + 6 ≤ slen_pp`!
      have hidx6' : idx + 6 ≤ slen_pp := hidx6
      iterate 6 vc_unfold
      refine ⟨Or.inr ⟨b_in, _, rfl⟩, fun toff htoff => ?_⟩
      subst toff
      iterate 4 vc_unfold
      refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
      refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
      -- Now execute `sBody16`!
      let off_t := Int64.ofInt (off_pp.toInt + idx)
      let R2 : PPRegs := { R with temp := .ptr b_in off_t }
      have hst2 : SymState.mk
          [("pplen", Val.int IntKind.i32 R.pplen, CTy.int IntKind.i32), ("p", R.p, strTy),
           ("destptr", R.destptr, strTy), ("streamname", R.streamname, strTy),
           ("ppstart", Val.ptr b_in off_pp, cstrTy), ("ext", R.ext, cstrTy),
           ("q", R.q, cstrTy), ("temp", Val.ptr b_in off_t, cstrTy), ("playpath", R.playpath, cstrTy),
           ("subExt", Val.int IntKind.i32 R.subExt, CTy.int IntKind.i32),
           ("addMP3", Val.int IntKind.i32 R.addMP3, CTy.int IntKind.i32),
           ("addMP4", Val.int IntKind.i32 R.addMP4, CTy.int IntKind.i32),
           ("out", R.outV, avalPtrTy), ("in", R.inV, avalPtrTy)]
          [] m2 os0 = { regs := R2.toEnv, stack := [], mem := m2, os := os0 } := by
        simp [R2, PPRegs.toEnv, hR_pp]
      rw [hst2]
      obtain ⟨blk2, hbin2, h0_pp2, hlt_pp2, _, _⟩ := strlenAt_full hstr2
      have hlim_i : off_pp.toInt.toNat + idx < ptrDiffLimit :=
        Nat.lt_of_lt_of_le (by omega) blk2.sizeLt
      have hlim_i6 : off_pp.toInt.toNat + (idx + 6) < ptrDiffLimit :=
        Nat.lt_of_lt_of_le (by omega) blk2.sizeLt
      have ht_i : off_t.toInt = off_pp.toInt + idx := int64_ofInt_add_toInt h0_pp2 hlim_i
      let off_pp3 := Int64.ofInt (off_pp.toInt + ((idx + 6 : Nat) : Int))
      have hpp3_eq : off_t.toInt + (6 : Nat) = off_pp.toInt + ((idx + 6 : Nat) : Int) := by
        rw [ht_i]; omega
      have hadd6 : Sem.applyBinary strict prog.tags m2 .add (.ptr b_in off_t) cstrTy
          (.int .i32 (BitVec.ofInt IntKind.i32.bits 6)) (.int .i32) =
          some (.ptr b_in off_pp3, cstrTy) := by
        have h := applyBinary_ptr_add_i32 (cfg := strict) (tags := prog.tags) (pty := cstrTy)
          (el := .const_ (.int .i8)) (k := 6) rfl rfl hbin2 (by rw [ht_i]; omega) (by rw [ht_i]; omega) (by decide)
        rw [hpp3_eq] at h; exact h
      have hstr3 : m2.strlenAt b_in off_pp3 = some (slen_pp - (idx + 6)) :=
        strlenAt_suffix hstr2 hidx6'
      let slen3 := slen_pp - (idx + 6)
      have hslen3_lim : slen3 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk2.sizeLt
      have hno_gl : baseEnv.lookup "strlen" = none := hP.noGlobal "strlen" (by simp)
      have hno_el : Sem.enumConst? prog.tags "strlen" = none := hP.noEnum "strlen" (by simp)
      have hno_gc : baseEnv.lookup "strchr" = none := hP.noGlobal "strchr" (by simp)
      have hno_ec : Sem.enumConst? prog.tags "strchr" = none := hP.noEnum "strchr" (by simp)
      have hco_l : ∀ m', Sem.coerceCallArgs m' [cstrTy] false [(.ptr b_in off_pp3, cstrTy)] =
          some [.ptr b_in off_pp3] := fun m' => by
        simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, cstrTy]
      have hco_c : ∀ m', Sem.coerceCallArgs m' [cstrTy, .int .i32] false
          [(.ptr b_in off_pp3, cstrTy), (.int .i32 (BitVec.ofInt IntKind.i32.bits 38), .int .i32)] =
          some [.ptr b_in off_pp3, .int .i32 38] := fun m' => by
        simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
          Sem.ofIntCast, IntKind.signed, cstrTy]
      -- Unfold `sBody16` (`[decl slen, ppstart = temp + 6, slen = strlen(ppstart), temp = strchr(ppstart, '&'), if (temp) ..., if (slen > ...) return, pplen = (int)slen]`)
      dsimp only [sBody16, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
        parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
      let tail16 : List AnnStmt :=
        [.ifStmt (CExpr.binary .gt (.var "slen")
            (CExpr.cast sizeTTy (CExpr.binary .sub (.lit 2147483647) (.lit 5)).paren))
          (.returnStmt none) none,
         .expr (.assign .eq (.var "pplen") (CExpr.cast (.int .i32) (.var "slen")))]
      -- Helper for the last 2 statements of `sBody16` given `slen` register value `sv` representing `sn ≤ slen3`
      have htail16 : ∀ (R_cur : PPRegs) (m_cur : Mem) (sv : BitVec IntKind.u64.bits) (sn : Nat),
          R_cur.outV = .ptr bo oo → R_cur.playpath = .ptr b_in off_orig →
          R_cur.ppstart = .ptr b_in off_pp3 → R_cur.subExt = 0 → R_cur.ext = .null →
          PPFramePre prog.tags m0 m_cur bo oo →
          m_cur.strlenAt b_in off_pp3 = some slen3 →
          sv.toNat = sn → sn ≤ slen3 →
          vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
            { normal := fun s' => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
                baseEnv .void k (s'.exitBlock 14 0) tl17
              onBreak := fun s' => k.onBreak (s'.exitBlock 14 0)
              onContinue := fun s' => k.onContinue (s'.exitBlock 14 0)
              onReturn := k.onReturn
              onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 14 0) }
            { regs := ("slen", .int .u64 sv, sizeTTy) :: R_cur.toEnv, stack := [], mem := m_cur, os := os0 }
            tail16 := fun R_cur m_cur sv sn ho horg hpp hsub hext hpr_c hstr_c hsv hsn_le => by
        dsimp only [tail16]
        apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
        have hc2142 : (BitVec.ofInt IntKind.i32.bits 2147483647 - BitVec.ofInt IntKind.i32.bits 5).toInt = 2147483642 := by
          decide
        have hc_u64 : (BitVec.ofInt IntKind.u64.bits 2147483642).toNat = 2147483642 := by decide
        unfold vcStmtGen
        simp only [PPRegs.toEnv]
        iterate 10 vc_unfold
        refine ⟨⟨by decide, by decide⟩, ?_⟩
        rw [hc2142]
        by_cases hgt : 2147483642 < sn
        · have hgt_p : (sv.toNat : Int) > ((BitVec.ofInt IntKind.u64.bits 2147483642).toNat : Int) := by
            rw [hsv, hc_u64]; omega
          rw [decide_eq_true hgt_p]
          refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
          exact hk_ret m_cur hpr_c.to_post
        · have hngt_p : ¬ ((sv.toNat : Int) > ((BitVec.ofInt IntKind.u64.bits 2147483642).toNat : Int)) := by
            rw [hsv, hc_u64]; omega
          rw [decide_eq_false hngt_p]
          refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
          have hsn_le_c : sn ≤ 2147483642 := Nat.le_of_not_lt hgt
          refine ⟨⟨BitVec.ofInt IntKind.i32.bits (sv.toNat : Int), rfl⟩, fun pv hpv => ?_⟩
          rw [hpv]
          let R_fin : PPRegs := { R_cur with pplen := BitVec.ofInt IntKind.i32.bits (sv.toNat : Int) }
          have hex := pp_tail_from_17 hP hE (R := R_fin) hbin0 hbo0 ho horg hpp
            (cast_u64_to_i32_toInt hsv hsn_le_c) hsub hext hpr_c hstr_c hsn_le hk_ret hk_done
          simpa [R_fin, PPRegs.toEnv] using hex
      -- Protect `tail16` and `if (temp)` with `change` before unfolding the first 4 statements of `sBody16`
      let sIfAmp : AnnStmt := .ifStmt (.var "temp")
        (.block [.expr (.assign .eq (.var "slen")
          (CExpr.cast sizeTTy (CExpr.binary .sub (.var "temp") (.var "ppstart")).paren))]) none
      change vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void _ _
        (.block (.decl _ :: .expr _ :: .expr _ :: .expr _ :: sIfAmp :: tail16))
      unfold vcStmtGen
      have hlen14 : R2.toEnv.length = 14 := rfl
      have hstk0 : ([] : Env).length = 0 := rfl
      rw [hlen14, hstk0]
      -- Split off 1: `size_t slen;` (and step into `ppstart = temp + 6;`)
      have hsz_u64 : max 1 (sizeofTy prog.tags sizeTTy) < ptrDiffLimit := by
        have := ptrDiffLimit_eq
        have h8 : sizeofTy prog.tags sizeTTy = 8 := by
          rw [← sizeofTy_unqual, show sizeTTy.unqual = .int .u64 from rfl, sizeofTy_int]; rfl
        rw [h8]; omega
      have hal_u64 : 0 < max 1 (alignofTy prog.tags sizeTTy) := by
        have h8 : alignofTy prog.tags sizeTTy = 8 := by simp [sizeTTy, alignofTy]; rfl
        rw [h8]; decide
      apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
      unfold vcStmtGen; simp only [PPRegs.toEnv]; iterate 4 vc_unfold
      have hadd_ne : (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false := rfl
      refine ⟨hsz_u64, hal_u64, by simp [R2], ?_⟩
      simp only [R2, vcBinary, hadd_ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, cstrTy, hadd6]
      iterate 4 vc_unfold
      refine ⟨Or.inr ⟨b_in, _, rfl⟩, fun p3 hp3 => ?_⟩
      subst p3
      -- Now already at `slen = strlen(ppstart);`!
      simp only [hno_gl, hno_el, hP.proto_strlen, parseurlExtSpecs, strlenSpec,
        CallSpec.of_ext, Option.map_some, List.map, CTy.unqual]
      refine ⟨trivial, trivial, trivial, trivial, ?_⟩
      iterate 4 vc_unfold
      rw [hco_l m2]; dsimp only
      refine ⟨⟨b_in, off_pp3, slen3, rfl, hstr3⟩, ?_⟩
      intro rv_l m3 os3 ⟨hmem3, hos3, bl, ol, hargl, _, hlen_fn⟩
      subst os3
      injection hargl with h1 _; injection h1 with hbl hol; subst bl ol
      let sv3 : BitVec IntKind.u64.bits := BitVec.ofNat IntKind.u64.bits slen3
      have hrv_l : rv_l = .int .u64 sv3 := hlen_fn slen3 hstr3
      subst hrv_l
      have hpre3 : PPFramePre prog.tags m0 m3 bo oo := hpre2.of_memUnchanged hmem3
      have hstr3_m3 : m3.strlenAt b_in off_pp3 = some slen3 := by
        rw [strlenAt_of_blocks_eq (hmem3.2 b_in)]; exact hstr3
      have hsv3 : sv3.toNat = slen3 := u64_ofNat_toNat hslen3_lim
      iterate 4 vc_unfold
      refine ⟨⟨sv3, rfl⟩, fun sv3' hsv3' => ?_⟩
      rw [hsv3']
      -- Now already at `temp = strchr(ppstart, '&');`!
      simp only [hno_gc, hno_ec, hP.proto_strchr, parseurlExtSpecs, strchrSpec,
        CallSpec.of_rel, Option.map_some, List.map, CTy.unqual]
      refine ⟨trivial, trivial, trivial, trivial, ?_⟩
      rw [hco_c m3]; dsimp only
      refine ⟨⟨b_in, off_pp3, 38, slen3, rfl, hstr3_m3⟩, ?_⟩
      intro rv_c m4 os4 ⟨hmem4, hos4, bc, oc, cc, lenc, hargc, hsc, hchrc⟩
      subst os4
      injection hargc with h1 h2; injection h1 with hbc hoc; injection h2 with h3 _
      injection h3 with _ hcc; subst bc oc cc
      rw [hstr3_m3] at hsc; cases hsc
      have hpre4 : PPFramePre prog.tags m0 m4 bo oo := hpre3.of_memUnchanged hmem4
      have hstr4 : m4.strlenAt b_in off_pp3 = some slen3 := by
        rw [strlenAt_of_blocks_eq (hmem4.2 b_in)]; exact hstr3_m3
      have hamp := memchrStep_strchr_nonnul hstr3_m3 (by decide) hchrc
      rcases hamp with rfl | ⟨k_amp, hk_amp, rfl, _⟩
      · -- `temp == NULL` -> skip `sIfAmp`, jump to `htail16` with `sv3`!
        simp only [CTy.unqual, ValScalarTyped, vcBindVal]
        refine ⟨.inl rfl, ?_⟩
        apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
        dsimp only [sIfAmp]; unfold vcStmtGen; iterate 6 vc_unfold
        let R4 : PPRegs := { R2 with ppstart := .ptr b_in off_pp3, temp := .null }
        exact htail16 R4 m4 sv3 slen3 hR_out hR_orig rfl hR_sub0 hR_ext0 hpre4 hstr4 hsv3 (Nat.le_refl _)
      · -- `temp == off_pp3 + k_amp` (`k_amp < slen3`) -> `slen = (size_t)(temp - ppstart);`
        simp only [CTy.unqual, ValScalarTyped, vcBindVal]
        refine ⟨.inr ⟨b_in, _, rfl⟩, fun aoff haoff => ?_⟩
        subst haoff
        apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
        obtain ⟨blk4, hbin4, h0_pp4, hlt_pp4, _, _⟩ := strlenAt_full hstr4
        have hlim_ka : off_pp3.toInt.toNat + k_amp < ptrDiffLimit :=
          Nat.lt_of_lt_of_le (by omega) blk4.sizeLt
        have hka_i : (Int64.ofInt (off_pp3.toInt + k_amp)).toInt = off_pp3.toInt + k_amp :=
          int64_ofInt_add_toInt h0_pp4 hlim_ka
        have hdiff_amp : Sem.evalPtrDiff strict prog.tags m4
            (.ptr b_in (Int64.ofInt (off_pp3.toInt + k_amp))) (.ptr b_in off_pp3) (.const_ (.int .i8)) =
            some (.int .i64 (BitVec.ofInt IntKind.i64.bits k_amp)) := by
          have h := evalPtrDiff_i8 (cfg := strict) (tags := prog.tags) (m := m4) (el := .const_ (.int .i8))
            rfl hbin4 ⟨by rw [hka_i]; omega, by rw [hka_i]; omega⟩ ⟨h0_pp4, by omega⟩
          rw [hka_i, show off_pp3.toInt + ↑k_amp - off_pp3.toInt = ↑k_amp by omega] at h; exact h
        have hdiff_app : Sem.applyBinary strict prog.tags m4 .sub
            (.ptr b_in (Int64.ofInt (off_pp3.toInt + k_amp))) cstrTy (.ptr b_in off_pp3) cstrTy =
            some (.int .i64 (BitVec.ofInt IntKind.i64.bits k_amp), .int .i64) := by
          unfold Sem.applyBinary
          simp only [cstrTy, CTy.isPtr, CTy.unqual, Bool.true_or, Bool.and_true, ↓reduceIte,
            hdiff_amp, Option.map_some]
        have hka_i64 : (BitVec.ofInt IntKind.i64.bits k_amp).toInt = k_amp := by
          change (BitVec.ofInt 64 (k_amp : Int)).toInt = k_amp
          have hlim := ptrDiffLimit_eq; have hlt := blk4.sizeLt
          rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        dsimp only [sIfAmp]; unfold vcStmtGen; iterate 16 vc_unfold
        refine ⟨?_, fun h => False.elim (h trivial)⟩
        have hsub_ne : (BinOp.sub == BinOp.eq || BinOp.sub == BinOp.ne) = false := rfl
        simp only [vcBinary, hsub_ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hdiff_app]
        iterate 6 vc_unfold
        rw [hka_i64]
        let sv_amp : BitVec IntKind.u64.bits := BitVec.ofNat IntKind.u64.bits k_amp
        have hsv_amp : sv_amp.toNat = k_amp := u64_ofNat_toNat (Nat.lt_of_lt_of_le (by omega) blk4.sizeLt)
        refine ⟨⟨sv_amp, by simp [sv_amp]⟩, fun sva hsva => ?_⟩
        rw [hsva]
        let R4 : PPRegs :=
          { R2 with ppstart := .ptr b_in off_pp3, temp := .ptr b_in (Int64.ofInt (off_pp3.toInt + k_amp)) }
        have hfr : m4.freeStack [] = m4 := by simp [Mem.freeStack]
        have hex := htail16 R4 m4 sv_amp k_amp hR_out hR_orig rfl hR_sub0 hR_ext0
          hpre4 hstr4 hsv_amp (Nat.le_of_lt hk_amp)
        simpa [SymState.exitBlock, R4, R2, PPRegs.toEnv, hfr, sv_amp] using hex
  · -- `*ppstart != '?'` -> short-circuit `&&` false, go straight to `pp_tail_from_17`!
    intro _
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    rw [hst_r]
    exact pp_tail_from_17 hP hE hbin0 hbo0 hR_out hR_orig hR_pp hR_len hR_sub0 hR_ext0
      hpre hstr hpplen_str hk_ret hk_done

/-- Length clamping block (`stmt 15..27`). -/
private theorem pp_setup_phase {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    {m0 m : Mem} {bo : BlockId} {oo : Int64} {os0 : OSState}
    {b_in : BlockId} {off_pp : Int64} {slen_pp : Nat}
    {R : PPRegs}
    (hbin0 : m0.blocks b_in ≠ none) (hbo0 : m0.blocks bo ≠ none)
    (hR_out : R.outV = .ptr bo oo)
    (hR_orig : R.playpath = .ptr b_in off_pp)
    (hR_pp : R.ppstart = .ptr b_in off_pp)
    (hR_pos : 0 < R.pplen.toInt)
    (hR_sub0 : R.subExt = 0)
    (hR_ext0 : R.ext = .null)
    (hpre : PPFramePre prog.tags m0 m bo oo)
    (hstr : m.strlenAt b_in off_pp = some slen_pp)
    {k : ContPost}
    (hk_ret : ∀ (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.onReturn .void m' os0)
    (hk_done : ∀ (R' : PPRegs) (m' : Mem),
      PPPost prog.tags m0 m' bo oo →
      k.normal { regs := R'.toEnv, stack := [], mem := m', os := os0 }) :
    vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void k
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      ((ppAnnStmts (PPLoopInvTop prog.tags)).drop 15) := by
  let tl16 := (ppAnnStmts (PPLoopInvTop prog.tags)).drop 16
  let s15 := match (ppAnnStmts (PPLoopInvTop prog.tags)).drop 15 with | s :: _ => s | [] => .nop
  have hdrop15 : (ppAnnStmts (PPLoopInvTop prog.tags)).drop 15 = s15 :: tl16 := rfl
  rw [hdrop15]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  obtain ⟨blk_in, _, _, hlt_pp, _, _⟩ := strlenAt_full hstr
  have hslen_lim : slen_pp < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk_in.sizeLt
  have hno_gl : baseEnv.lookup "strlen" = none := hP.noGlobal "strlen" (by simp)
  have hno_el : Sem.enumConst? prog.tags "strlen" = none := hP.noEnum "strlen" (by simp)
  have hco_l : Sem.coerceCallArgs m [cstrTy] false [(.ptr b_in off_pp, cstrTy)] =
      some [.ptr b_in off_pp] := by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, cstrTy]
  dsimp only [s15, ppAnnStmts, ppBodyStmts, ppAnnCfg, annotateCStmtListAux, annotateCStmtAux,
    parseurlTU_fn_RTMP_ParsePlaypath, List.drop]
  let sIfLen : AnnStmt := .ifStmt
    (CExpr.binary .gt (CExpr.cast sizeTTy (.var "pplen")) (.var "slen"))
    (.block [
      .ifStmt (CExpr.binary .gt (.var "slen")
        (CExpr.cast sizeTTy (CExpr.binary .sub (.lit 2147483647) (.lit 5)).paren))
        (.returnStmt none) none,
      .expr (.assign .eq (.var "pplen") (CExpr.cast (.int .i32) (.var "slen")))])
    none
  change vcStmtGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void _ _
    (.block [.decl { name := "slen", ty := sizeTTy, init? := some (.expr ((CExpr.var "strlen").call [.var "playpath"])) },
             sIfLen])
  unfold vcStmtGen
  have hlen14 : R.toEnv.length = 14 := rfl
  have hstk0 : ([] : Env).length = 0 := rfl
  rw [hlen14, hstk0]
  apply vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  unfold vcStmtGen; simp only [PPRegs.toEnv, hR_orig]
  iterate 12 vc_unfold
  simp only [hno_gl, hno_el, hP.proto_strlen, parseurlExtSpecs, strlenSpec,
    CallSpec.of_ext, Option.map_some, List.map, CTy.unqual, sizeTTy]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  rw [hco_l]; dsimp only
  refine ⟨⟨b_in, off_pp, slen_pp, rfl, hstr⟩, ?_⟩
  intro rv m1 os1 ⟨hmem1, hos1, bl, ol, hargl, _, hlen_fn⟩
  subst os1
  injection hargl with h1 _; injection h1 with hbl hol; subst bl ol
  let sv : BitVec IntKind.u64.bits := BitVec.ofNat IntKind.u64.bits slen_pp
  have hrv : rv = .int .u64 sv := hlen_fn slen_pp hstr
  subst hrv
  have hpre1 : PPFramePre prog.tags m0 m1 bo oo := hpre.of_memUnchanged hmem1
  have hstr1 : m1.strlenAt b_in off_pp = some slen_pp := by
    rw [strlenAt_of_blocks_eq (hmem1.2 b_in)]; exact hstr
  have hsv : sv.toNat = slen_pp := u64_ofNat_toNat hslen_lim
  have hsz_u64 : max 1 (sizeofTy prog.tags sizeTTy) < ptrDiffLimit := by
    have := ptrDiffLimit_eq
    have h8 : sizeofTy prog.tags sizeTTy = 8 := by
      rw [← sizeofTy_unqual, show sizeTTy.unqual = .int .u64 from rfl, sizeofTy_int]; rfl
    rw [h8]; omega
  have hal_u64 : 0 < max 1 (alignofTy prog.tags sizeTTy) := by
    have h8 : alignofTy prog.tags sizeTTy = 8 := by simp [sizeTTy, alignofTy]; rfl
    rw [h8]; decide
  iterate 4 vc_unfold
  refine ⟨hsz_u64, hal_u64, ⟨sv, rfl⟩, fun sv' hsv' => ?_⟩
  rw [hsv']
  -- Now evaluate `sIfLen`
  have hpv64 : (BitVec.ofInt IntKind.u64.bits R.pplen.toInt).toNat = R.pplen.toInt.toNat := by
    have hlt32 : R.pplen.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 R.pplen
    change (BitVec.ofInt 64 R.pplen.toInt).toNat = R.pplen.toInt.toNat
    rw [BitVec.toNat_ofInt]; change (R.pplen.toInt % (2 ^ 64 : Int)).toNat = R.pplen.toInt.toNat; omega
  dsimp only [sIfLen]
  unfold vcStmtGen; iterate 8 vc_unfold
  by_cases hgt : R.pplen.toInt.toNat > slen_pp
  · have hgt_p : ((BitVec.ofInt IntKind.u64.bits R.pplen.toInt).toNat : Int) > (sv.toNat : Int) := by
      rw [hpv64, hsv]; omega
    rw [decide_eq_true hgt_p]
    refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
    -- Enter inner block: `if (slen > (size_t)(2147483647 - 5)) return; pplen = (int)slen;`
    have hc2142 : (BitVec.ofInt IntKind.i32.bits 2147483647 - BitVec.ofInt IntKind.i32.bits 5).toInt = 2147483642 := by
      decide
    have hc_u64 : (BitVec.ofInt IntKind.u64.bits 2147483642).toNat = 2147483642 := by decide
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    rw [hc2142]
    by_cases hgt2 : 2147483642 < slen_pp
    · have hgt2_p : (sv.toNat : Int) > ((BitVec.ofInt IntKind.u64.bits 2147483642).toNat : Int) := by
        rw [hsv, hc_u64]; omega
      rw [decide_eq_true hgt2_p]
      refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
      exact hk_ret m1 hpre1.to_post
    · have hngt2_p : ¬ ((sv.toNat : Int) > ((BitVec.ofInt IntKind.u64.bits 2147483642).toNat : Int)) := by
        rw [hsv, hc_u64]; omega
      rw [decide_eq_false hngt2_p]
      refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
      have hslen_le : slen_pp ≤ 2147483642 := Nat.le_of_not_lt hgt2
      iterate 4 vc_unfold
      refine ⟨⟨BitVec.ofInt IntKind.i32.bits (sv.toNat : Int), rfl⟩, fun pv hpv => ?_⟩
      rw [hpv]
      let R1 : PPRegs := { R with pplen := BitVec.ofInt IntKind.i32.bits (sv.toNat : Int) }
      have hfr : m1.freeStack [] = m1 := by simp [Mem.freeStack]
      have hex := pp_tail_from_16 hP hE (R := R1) hbin0 hbo0 hR_out hR_orig hR_pp
        (cast_u64_to_i32_toInt hsv hslen_le) hR_sub0 hR_ext0 hpre1 hstr1 (Nat.le_refl _) hk_ret hk_done
      simpa [SymState.exitBlock, R1, PPRegs.toEnv, hR_orig, hfr] using hex
  · -- `(size_t)pplen ≤ slen` -> exit block, go straight to `pp_tail_from_16`!
    have hngt_p : ¬ (((BitVec.ofInt IntKind.u64.bits R.pplen.toInt).toNat : Int) > (sv.toNat : Int)) := by
      rw [hpv64, hsv]; omega
    rw [decide_eq_false hngt_p]
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    have hpplen_le_str : R.pplen.toInt.toNat ≤ slen_pp := Nat.le_of_not_lt hgt
    have hpplen_i : R.pplen.toInt = (R.pplen.toInt.toNat : Int) := by omega
    have hex := pp_tail_from_16 hP hE hbin0 hbo0 hR_out hR_orig hR_pp hpplen_i hR_sub0 hR_ext0
      hpre1 hstr1 hpplen_le_str hk_ret hk_done
    simpa [PPRegs.toEnv, hR_orig] using hex

/-! ## 5. Full Function Proof (`parsePlaypath_vcFn`), `CallSpec`, and `LinkedSafety` Theorem -/

private theorem readField_aval_val_spec {tags : TypeEnv} (hl : AValLayout tags)
    {m : Mem} {in_ val : Val}
    (h : readField? tags m in_ "AVal" "av_val" = some val) :
    ∃ bi oi blkI, in_ = .ptr bi oi ∧ m.blocks bi = some blkI ∧
      Sem.readVal tags m bi oi strTy = some val ∧
      (val = .null ∨ ∃ b o, val = .ptr b o) := by
  cases in_ with
  | ptr bi oi =>
    unfold readField? at h
    simp only [hl.valField, bind, Option.bind] at h
    have ho0 : Int64.ofInt (oi.toInt + (0 : Nat)) = oi := by
      rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
    rw [ho0] at h
    have hrd := h
    unfold Sem.readVal at h
    simp only [CTy.unqual, bind, Option.bind] at h
    cases hb : m.blocks bi with
    | none => simp [hb] at h
    | some blkI =>
      simp only [hb] at h
      cases hal : Mem.isAligned blkI oi 8 with
      | false => simp [hal, guard] at h
      | true =>
        simp only [hal, guard_true] at h
        cases hrb : m.readBytes bi oi 8 with
        | none => simp [hrb] at h
        | some bs =>
          simp only [hrb] at h
          cases hd : Mem.decodePtr bs with
          | none => simp [hd] at h
          | some dp =>
            simp only [hd] at h
            cases dp with
            | null =>
              simp only [pure, Pure.pure, Option.some.injEq] at h
              exact ⟨bi, oi, blkI, rfl, hb, hrd, .inl h.symm⟩
            | ptr pb po =>
              simp only [pure, Pure.pure, Option.some.injEq] at h
              exact ⟨bi, oi, blkI, rfl, hb, hrd, .inr ⟨pb, po, h.symm⟩⟩
            | fnPtr _ => simp at h
  | _ => simp [readField?] at h

private theorem readField_aval_len_spec {tags : TypeEnv} (hl : AValLayout tags)
    {m : Mem} {bi : BlockId} {oi : Int64} {len : BitVec IntKind.i32.bits}
    (h : readField? tags m (.ptr bi oi) "AVal" "av_len" = some (.int .i32 len)) :
    Sem.readVal tags m bi (Int64.ofInt (oi.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 len) := by
  unfold readField? at h
  simp only [hl.lenField, bind, Option.bind] at h
  exact h

/-- Precondition for `parsePlaypath_vcFn` and `parsePlaypath_callSpec`. -/
def ParsePlaypathSpecPre (tags : TypeEnv) (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  ∃ in_ out, args = [in_, out] ∧ ParsePlaypathPre tags (fun _ => False) m in_ out

/-- Postcondition for `parsePlaypath_vcFn` and `parsePlaypath_callSpec`. -/
def ParsePlaypathSpecPost (tags : TypeEnv) (m : Mem) (os : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ rv = .void ∧
  ∃ in_ bo oo, args = [in_, .ptr bo oo] ∧ PPPost tags m m' bo oo

private theorem vcStmtListGen_splitPrefix {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {pref suf : List AnnStmt}
    (hno1 : ∀ lbl, AnnStmt.annHasLabelList lbl pref = false)
    (hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl suf = false)
    (h : vcStmtListGen strict prog cfg contracts baseEnv retTy
      { k with normal := fun s1 => vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 suf }
      s pref) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (pref ++ suf) :=
  vcStmtListGen_append hno1 hno2 h (fun _ h => h)

/-- Full VCGen proof of `RTMP_ParsePlaypath` parameterized by `(hP, hE)`. -/
theorem parsePlaypath_vcFn {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    (hgenv : prog.globalEnv = baseEnv) :
    vcFn prog strict (parseurlExtSpecs hP hE) parseurlTU_fn_RTMP_ParsePlaypath
      (annotateCStmt (ppAnnCfg (PPLoopInvTop prog.tags)) parseurlTU_fn_RTMP_ParsePlaypath.body)
      (ParsePlaypathSpecPre prog.tags) (ParsePlaypathSpecPost prog.tags) := by
  intro m0 os0 args _ _ ⟨in_, out, hargs, hpre⟩
  subst args
  obtain ⟨houtCell, _, val, len, hread_val, hread_len, hval_cases⟩ := hpre
  obtain ⟨bo, oo, blkO, rfl, hbo0, hpO, hinO, halO⟩ := houtCell
  obtain ⟨bi, oi, blkI, rfl, hbi0, hrd_val, hval_shape⟩ := readField_aval_val_spec hP.aval hread_val
  have hrd_len := readField_aval_len_spec hP.aval hread_len
  -- Pre-compute the 2 writes to `out->av_val = NULL; out->av_len = 0;`
  have houtCell0 : TypedCell prog.tags m0 (.ptr bo oo) (.structTy "AVal") :=
    ⟨bo, oo, blkO, rfl, hbo0, hpO, hinO, halO⟩
  obtain ⟨bs1, m1, hbs1_len, hw1_b, hw1_v, hrv1, _, hout1⟩ := writeAVal_val hP.aval houtCell0 (.inl rfl)
  obtain ⟨bs2, m2, hbs2_len, hw2_b, hw2_v, hrl2, hrv2, hout2⟩ := writeAVal_len hP.aval hout1 0
  have hrv2' : readField? prog.tags m2 (.ptr bo oo) "AVal" "av_val" = some .null := hrv2.trans hrv1
  -- Build `PPFramePre prog.tags m0 m2 bo oo`
  obtain ⟨hnext1, hne1, _, blk0_1, blk1, hb0_1, _, _, hb1, hwa1⟩ := writeBytes_spec hw1_b
  obtain ⟨hnext2, hne2, _, blk0_2, blk2, hb0_2, _, _, hb2, hwa2⟩ := writeBytes_spec hw2_b
  have hpre2 : PPFramePre prog.tags m0 m2 bo oo :=
    { next_le := by rw [hnext2, hnext1]; exact Nat.le_refl _
      old_eq := fun x hx _ => (hne2 x hx).trans (hne1 x hx)
      bo_kind := fun blk0 h0 => by
        rw [h0] at hb0_1; cases hb0_1
        rw [hb1] at hb0_2; cases hb0_2
        exact ⟨blk2, hb2, hwa2.1.2.2.2.1.trans hwa1.1.2.2.2.1⟩
      new_global := fun x blk h0 hx => by
        have hxb : x ≠ bo := fun heq => by rw [heq, hbo0] at h0; cases h0
        rw [hne2 x hxb, hne1 x hxb, h0] at hx; cases hx
      outCell := hout2
      outVal := hrv2'
      outLen := hrl2 }
  -- Type sizes/alignments for scalar local declarations
  have hsz_i32 : max 1 (sizeofTy prog.tags (.int .i32)) < ptrDiffLimit := by
    have := ptrDiffLimit_eq; have h4 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
    rw [h4]; omega
  have hal_i32 : 0 < max 1 (alignofTy prog.tags (.int .i32)) := by
    have h4 : alignofTy prog.tags (.int .i32) = 4 := by simp [alignofTy]; rfl
    rw [h4]; decide
  have hsz_cstr : max 1 (sizeofTy prog.tags cstrTy) < ptrDiffLimit := by
    have := ptrDiffLimit_eq; have h8 : sizeofTy prog.tags cstrTy = 8 := by simp [cstrTy, sizeofTy]
    rw [h8]; omega
  have hal_cstr : 0 < max 1 (alignofTy prog.tags cstrTy) := by
    have h8 : alignofTy prog.tags cstrTy = 8 := by simp [cstrTy, alignofTy]
    rw [h8]; decide
  have hsz_str : max 1 (sizeofTy prog.tags strTy) < ptrDiffLimit := by
    have := ptrDiffLimit_eq; have h8 : sizeofTy prog.tags strTy = 8 := by simp [strTy, sizeofTy]
    rw [h8]; omega
  have hal_str : 0 < max 1 (alignofTy prog.tags strTy) := by
    have h8 : alignofTy prog.tags strTy = 8 := by simp [strTy, alignofTy]
    rw [h8]; decide
  have hfl_val : fieldLayout? prog.tags avalTy "av_val" = some (0, strTy) := by
    simpa [fieldLayout?, avalTy, CTy.unqual] using hP.aval.valField
  have hfl_len : fieldLayout? prog.tags avalTy "av_len" = some (8, .int .i32) := by
    simpa [fieldLayout?, avalTy, CTy.unqual] using hP.aval.lenField
  have hoi0 : Int64.ofInt (oi.toInt + (0 : Nat)) = oi := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  have hoo0 : Int64.ofInt (oo.toInt + (0 : Nat)) = oo := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  obtain ⟨bo1', _, blkO1, hptr1, hbo1, _, _, _⟩ := hout1
  injection hptr1 with hbo1_eq _; subst bo1'
  -- Enter function body: split into `pref15 ++ tl15` so `tl15` stays opaque!
  unfold vcStmt
  rw [annotate_ppBody_eq]
  dsimp only [fnEntryState, fnEntryPost, parseurlTU_fn_RTMP_ParsePlaypath,
    List.length, List.take, List.zip, List.zipWith, List.map, List.reverse, List.reverseAux,
    CTy.isVoid, ↓reduceIte]
  rw [hP.fnStatics_pp, hgenv]
  simp only [List.nil_append]
  unfold vcStmtGen; dsimp only
  let pref15 := (ppAnnStmts (PPLoopInvTop prog.tags)).take 15
  let tl15 := (ppAnnStmts (PPLoopInvTop prog.tags)).drop 15
  have hsplit15 : ppAnnStmts (PPLoopInvTop prog.tags) = pref15 ++ tl15 := rfl
  rw [hsplit15]
  apply vcStmtListGen_splitPrefix (fun _ => rfl) (fun _ => rfl)
  -- Concrete unfolded prefix (`stmts 0..14`) with `if ["c"].contains ...` reduced via `rfl`
  let s4_14 : List AnnStmt :=
    [ .decl { name := "temp", ty := cstrTy },
      .decl { name := "q", ty := cstrTy },
      .decl { name := "ext", ty := cstrTy, init? := some (.expr (CExpr.cast (.ptr .void) (.lit 0)).paren) },
      .decl { name := "ppstart", ty := cstrTy, init? := some (.expr (.var "playpath")) },
      .decl { name := "streamname", ty := strTy },
      .decl { name := "destptr", ty := strTy },
      .decl { name := "p", ty := strTy },
      .decl { name := "pplen", ty := .int .i32, init? := some (.expr ((CExpr.var "in").arrow "av_len")) },
      .expr (.assign .eq ((CExpr.var "out").arrow "av_val") (CExpr.cast (.ptr .void) (.lit 0)).paren),
      .expr (.assign .eq ((CExpr.var "out").arrow "av_len") (.lit 0)),
      .ifStmt ((CExpr.unary .logNot (.var "playpath")).logOr (CExpr.binary .le (.var "pplen") (.lit 0)))
        (.returnStmt none) none ]
  have hpref15_eq : pref15 =
      [ .decl { name := "addMP4", ty := .int .i32, init? := some (.expr (.lit 0)) },
        .decl { name := "addMP3", ty := .int .i32, init? := some (.expr (.lit 0)) },
        .decl { name := "subExt", ty := .int .i32, init? := some (.expr (.lit 0)) },
        .decl { name := "playpath", ty := cstrTy, init? := some (.expr ((CExpr.var "in").arrow "av_val")) } ] ++
      s4_14 := rfl
  rw [hpref15_eq]
  apply vcStmtListGen_splitPrefix (fun _ => rfl) (fun _ => rfl)
  -- Unfold decls 0, 1, 2 (`addMP4 = 0; addMP3 = 0; subExt = 0;`)
  iterate 16 vc_unfold
  refine ⟨hsz_i32, hal_i32, ⟨0, rfl⟩, fun v0 hv0 => ?_⟩
  rw [hv0]
  iterate 10 vc_unfold
  refine ⟨hsz_i32, hal_i32, ⟨0, rfl⟩, fun v1 hv1 => ?_⟩
  rw [hv1]
  iterate 10 vc_unfold
  refine ⟨hsz_i32, hal_i32, ⟨0, rfl⟩, fun v2 hv2 => ?_⟩
  rw [hv2]
  -- Decl 3: `const char * playpath = in->av_val;`
  iterate 12 vc_unfold
  simp only [hfl_val, strTy, CTy.unqual, hoi0]
  refine ⟨trivial, ⟨blkI, hbi0⟩, ?_⟩
  rw [hrd_val]; dsimp only
  -- Case split on `val = .null` vs `val = .ptr b_in off_in` so `vcBindVal` reduces!
  have hval_step : ∀ (playpath_v : Val), playpath_v = val →
      vcCast m0 cstrTy playpath_v fun cv _ =>
        max 1 (sizeofTy prog.tags cstrTy) < ptrDiffLimit ∧
        0 < max 1 (alignofTy prog.tags cstrTy) ∧
        ValScalarTyped cstrTy cv ∧
        vcBindVal cv fun v3 =>
          vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
            { normal := fun s1 => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
                baseEnv .void
                { normal := fun s' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
                    .void (s'.exitBlock 2 0).exitFn (s'.exitBlock 2 0).os
                  onBreak := fun _ => False
                  onContinue := fun _ => False
                  onReturn := fun rv m' os' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
                    rv m' os'
                  onGoto := fun _ _ => False }
                s1 tl15
              onBreak := fun _ => False
              onContinue := fun _ => False
              onReturn := fun rv m' os' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
                rv m' os'
              onGoto := fun _ _ => False }
            { regs := [("playpath", v3, cstrTy), ("subExt", .int .i32 0, .int .i32),
                ("addMP3", .int .i32 0, .int .i32), ("addMP4", .int .i32 0, .int .i32),
                ("out", .ptr bo oo, avalPtrTy), ("in", .ptr bi oi, avalPtrTy)],
              stack := [], mem := m0, os := os0 }
            s4_14 := by
    intro playpath_v hpv_eq
    subst playpath_v
    have hafter_bind : ∀ (ppv : Val), ppv = val →
        vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
          { normal := fun s1 => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
              baseEnv .void
              { normal := fun s' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
                  .void (s'.exitBlock 2 0).exitFn (s'.exitBlock 2 0).os
                onBreak := fun _ => False
                onContinue := fun _ => False
                onReturn := fun rv m' os' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
                  rv m' os'
                onGoto := fun _ _ => False }
              s1 tl15
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
              rv m' os'
            onGoto := fun _ _ => False }
          { regs := [("playpath", ppv, cstrTy), ("subExt", .int .i32 0, .int .i32),
              ("addMP3", .int .i32 0, .int .i32), ("addMP4", .int .i32 0, .int .i32),
              ("out", .ptr bo oo, avalPtrTy), ("in", .ptr bi oi, avalPtrTy)],
            stack := [], mem := m0, os := os0 }
          s4_14 := by
      intro ppv hppv; subst ppv
      let s8_14 : List AnnStmt := s4_14.drop 4
      have hs4_split : s4_14 = s4_14.take 4 ++ s8_14 := rfl
      rw [hs4_split]
      apply vcStmtListGen_splitPrefix (fun _ => rfl) (fun _ => rfl)
      dsimp only [s4_14, List.take]
      -- Decls 4..7: temp, q, ext = NULL, ppstart = playpath
      iterate 16 vc_unfold
      refine ⟨hsz_cstr, hal_cstr, hsz_cstr, hal_cstr, hsz_cstr, hal_cstr, .inl rfl, ?_⟩
      have hval_ne_undef : val ≠ .undef := by
        rcases hval_shape with rfl | ⟨_, _, rfl⟩ <;> simp
      refine ⟨hval_ne_undef, ?_⟩
      -- Cast `ppstart = playpath` + decls 8, 9, 10, 11 (`pplen = in->av_len`) + stmts 12, 13, 14
      have hrest : ∀ (ppv2 : Val), ppv2 = val →
          vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts baseEnv .void
            { normal := fun s1 => vcStmtListGen true prog strict (parseurlExtSpecs hP hE).toContracts
                baseEnv .void
                { normal := fun s' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
                    .void (s'.exitBlock 2 0).exitFn (s'.exitBlock 2 0).os
                  onBreak := fun _ => False
                  onContinue := fun _ => False
                  onReturn := fun rv m' os' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
                    rv m' os'
                  onGoto := fun _ _ => False }
                s1 tl15
              onBreak := fun _ => False
              onContinue := fun _ => False
              onReturn := fun rv m' os' => ParsePlaypathSpecPost prog.tags m0 os0 [.ptr bi oi, .ptr bo oo]
                rv m' os'
              onGoto := fun _ _ => False }
            { regs := [("ppstart", ppv2, cstrTy), ("ext", .null, cstrTy),
                ("q", .undef, cstrTy), ("temp", .undef, cstrTy),
                ("playpath", val, cstrTy), ("subExt", .int .i32 0, .int .i32),
                ("addMP3", .int .i32 0, .int .i32), ("addMP4", .int .i32 0, .int .i32),
                ("out", .ptr bo oo, avalPtrTy), ("in", .ptr bi oi, avalPtrTy)],
              stack := [], mem := m0, os := os0 }
            s8_14 := by
        intro ppv2 hppv2; subst ppv2
        dsimp only [s8_14, s4_14, List.drop]
        iterate 16 vc_unfold
        refine ⟨hsz_str, hal_str, hsz_str, hal_str, hsz_str, hal_str, ?_⟩
        -- Decl 11: `int pplen = in->av_len;`
        simp only [hfl_len, CTy.unqual]
        refine ⟨trivial, ⟨blkI, hbi0⟩, ?_⟩
        rw [hrd_len]
        iterate 8 vc_unfold
        refine ⟨hsz_i32, hal_i32, ⟨len, rfl⟩, fun len' hlen' => ?_⟩
        rw [hlen']
        -- Stmt 12: `out->av_val = NULL;`
        iterate 10 vc_unfold
        simp only [hfl_val, strTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte, hoo0]
        refine ⟨⟨blkO, hbo0⟩, .inl rfl, ?_⟩
        rw [hw1_v]; dsimp only
        -- Stmt 13: `out->av_len = 0;`
        iterate 10 vc_unfold
        refine ⟨⟨blkO1, hbo1⟩, ⟨0, rfl⟩, ?_⟩
        erw [hw2_v]; dsimp only
        -- Stmt 14: `if (!playpath || pplen <= 0) return;`
        let R0 : PPRegs :=
          { inV := .ptr bi oi, outV := .ptr bo oo
            addMP4 := 0, addMP3 := 0, subExt := 0
            playpath := val, temp := .undef, q := .undef, ext := .null, ppstart := val
            streamname := .undef, destptr := .undef, p := .undef, pplen := len }
        rcases hval_shape with rfl | ⟨b_in, off_in, rfl⟩
        · -- `playpath == NULL` -> `!playpath` is true (1), `||` yields 1, early return!
          iterate 10 vc_unfold
          refine ⟨fun _ => ⟨fun _ => ⟨rfl, rfl, .ptr bi oi, bo, oo, rfl, hpre2.to_post⟩,
            fun h => False.elim (h (by decide))⟩, fun h => False.elim (h (by decide))⟩
        · -- `playpath == .ptr b_in off_in` -> `!playpath` is false (0), check `pplen <= 0`!
          iterate 10 vc_unfold
          refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
          by_cases hle0 : len.toInt ≤ 0
          · rw [decide_eq_true hle0]
            refine ⟨fun _ => ⟨fun _ => ⟨rfl, rfl, .ptr bi oi, bo, oo, rfl, hpre2.to_post⟩,
              fun h => False.elim (h (by decide))⟩, fun h => False.elim (h (by decide))⟩
          · have hpos : 0 < len.toInt := Int.lt_of_not_ge hle0
            rw [decide_eq_false hle0]
            refine ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => ?_⟩⟩
            -- Recover `m0.strlenAt b_in off_in = some slen_in` and `DisjointRange` from `hval_cases`!
            rcases hval_cases with hnull | hle0' | ⟨b_in', off_in', slen_in, hptr_eq, hstr0, hdis0⟩
            · cases hnull
            · exact False.elim (hle0 hle0')
            · injection hptr_eq with hb_eq ho_eq; subst b_in' off_in'
              obtain ⟨_, hbin0_s, _, _, _⟩ := strlenAt_spec hstr0
              have hbin0 : m0.blocks b_in ≠ none := by rw [hbin0_s]; simp
              have hsz_aval : sizeofTy prog.tags (.structTy "AVal") = 16 := hP.aval.size
              rw [hsz_aval] at hdis0
              -- Preserve `strlenAt b_in off_in` across `hw1_b` (8 bytes at `bo, oo`) and `hw2_b` (4 bytes at `bo, oo+8`)!
              have h0_oo : 0 ≤ oo.toInt := (inBounds_iff.mp (by rw [hsz_aval] at hinO; exact hinO)).1
              have hbd_oo : oo.toInt.toNat + 16 ≤ blkO.size :=
                (inBounds_iff.mp (by rw [hsz_aval] at hinO; exact hinO)).2
              have hlim_oo8 : oo.toInt.toNat + 8 < ptrDiffLimit :=
                Nat.lt_of_lt_of_le (by omega) blkO.sizeLt
              have hdis1 : DisjointRange (.ptr bo oo) bs1.length (.ptr b_in off_in) (slen_in + 1) := by
                rw [hbs1_len, ← hoo0]
                exact disjointRange_sub_left hdis0 h0_oo (k := 0) (m_len := 8) (by omega) (by omega)
              have hdis2 : DisjointRange (.ptr bo (Int64.ofInt (oo.toInt + (8 : Nat)))) bs2.length
                  (.ptr b_in off_in) (slen_in + 1) := by
                rw [hbs2_len]
                exact disjointRange_sub_left hdis0 h0_oo (k := 8) (m_len := 4) (by omega) hlim_oo8
              have hstr1 : m1.strlenAt b_in off_in = some slen_in :=
                strlenAt_preserve_writeBytes_disjoint hstr0 hw1_b hdis1
              have hstr2 : m2.strlenAt b_in off_in = some slen_in :=
                strlenAt_preserve_writeBytes_disjoint hstr1 hw2_b hdis2
              have hbo0_ne : m0.blocks bo ≠ none := by rw [hbo0]; simp
              have hst0 : SymState.mk
                  [("pplen", Val.int IntKind.i32 len, CTy.int IntKind.i32), ("p", Val.undef, strTy),
                   ("destptr", Val.undef, strTy), ("streamname", Val.undef, strTy),
                   ("ppstart", Val.ptr b_in off_in, cstrTy), ("ext", Val.null, cstrTy),
                   ("q", Val.undef, cstrTy), ("temp", Val.undef, cstrTy),
                   ("playpath", Val.ptr b_in off_in, cstrTy),
                   ("subExt", Val.int IntKind.i32 0, CTy.int IntKind.i32),
                   ("addMP3", Val.int IntKind.i32 0, CTy.int IntKind.i32),
                   ("addMP4", Val.int IntKind.i32 0, CTy.int IntKind.i32),
                   ("out", Val.ptr bo oo, avalPtrTy), ("in", Val.ptr bi oi, avalPtrTy)]
                  [] m2 os0 = { regs := R0.toEnv, stack := [], mem := m2, os := os0 } := rfl
              rw [hst0]
              refine pp_setup_phase hP hE (R := R0) hbin0 hbo0_ne rfl rfl rfl hpos rfl rfl hpre2 hstr2 ?_ ?_
              · intro m' hpp
                exact ⟨rfl, rfl, .ptr bi oi, bo, oo, rfl, hpp⟩
              · intro R' m' hpp
                simp only [SymState.exitBlock, SymState.exitFn]
                exact ⟨rfl, rfl, .ptr bi oi, bo, oo, rfl, hpp⟩
      rcases hval_shape with rfl | ⟨b_in, off_in, rfl⟩
      · simp only [vcCast, vcPureCast?, cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?,
          Bool.false_eq_true, ↓reduceIte, ValScalarTyped, vcBindVal]
        exact ⟨hsz_cstr, hal_cstr, .inl trivial, hrest .null rfl⟩
      · simp only [vcCast, vcPureCast?, cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?,
          Bool.false_eq_true, ↓reduceIte, ValScalarTyped, vcBindVal]
        refine ⟨hsz_cstr, hal_cstr, .inr ⟨b_in, off_in, rfl⟩, fun o' ho' => ?_⟩
        subst o'; exact hrest (.ptr b_in off_in) rfl
    rcases hval_shape with rfl | ⟨b_in, off_in, rfl⟩
    · simp only [vcCast, vcPureCast?, cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?,
        Bool.false_eq_true, ↓reduceIte, ValScalarTyped, vcBindVal]
      exact ⟨hsz_cstr, hal_cstr, .inl trivial, hafter_bind .null rfl⟩
    · simp only [vcCast, vcPureCast?, cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?,
        Bool.false_eq_true, ↓reduceIte, ValScalarTyped, vcBindVal]
      refine ⟨hsz_cstr, hal_cstr, .inr ⟨b_in, off_in, rfl⟩, fun o' ho' => ?_⟩
      subst o'; exact hafter_bind (.ptr b_in off_in) rfl
  exact hval_step val rfl

/-- Helper: `readField?` agrees whenever the target block agrees. -/
private theorem readField_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {p : Val} {s fld : String}
    (heq : ∀ b o, p = .ptr b o → m1.blocks b = m2.blocks b) :
    readField? tags m1 p s fld = readField? tags m2 p s fld := by
  cases p with
  | ptr b o =>
    unfold readField?
    cases hf : fieldLayout? tags (.structTy s) fld with
    | none => rfl
    | some ft =>
      simp only [bind, Option.bind]
      unfold Sem.readVal Mem.readBytes
      simp [heq b o rfl]
  | _ => rfl

/-- Modular `CallSpec` for `RTMP_ParsePlaypath` (for use inside `RTMP_ParseURL` on `[parseurlTU]`). -/
def parsePlaypath_callSpec {prog : Prog} {baseEnv : Env} {ext : ExtHandler}
    (hP : ParseurlProgFacts prog baseEnv) (hE : ParseurlExtFacts ext)
    (hgenv : prog.globalEnv = baseEnv)
    (hfn : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath) :
    CallSpec prog strict ext :=
  CallSpec.of_vcFn_frame (parseurlExtSpecs hP hE) parseurlTU_fn_RTMP_ParsePlaypath
    (annotateCStmt (ppAnnCfg (PPLoopInvTop prog.tags)) parseurlTU_fn_RTMP_ParsePlaypath.body)
    (ParsePlaypathSpecPre prog.tags) (ParsePlaypathSpecPost prog.tags)
    hfn (erase_annotateCStmt _ _)
    (by intro p hp; simp [parseurlTU_fn_RTMP_ParsePlaypath] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.2.1⟩)
    (fun m0 os0 args rv m1 m2 os' hle hblks ⟨hos, hrv, in_, bo, oo, hargs, hpp, hfr, hnb, hbk⟩ => by
      refine ⟨hos, hrv, in_, bo, oo, hargs, ?_, hfr.of_blocks_eq hblks, Nat.le_trans hnb hle,
        fun blk0 h0 => let ⟨blk', hb', hk'⟩ := hbk blk0 h0; ⟨blk', (hblks bo).trans hb', hk'⟩⟩
      obtain ⟨⟨v, l, hrv_f, hrl_f, hcases⟩, hunique⟩ := hpp
      refine ⟨⟨v, l, (readField_of_blocks_eq (fun b _ _ => hblks b)).trans hrv_f,
        (readField_of_blocks_eq (fun b _ _ => hblks b)).trans hrl_f, ?_⟩, ?_⟩
      · rcases hcases with h1 | ⟨b, blk, hp1, hm0b, hm1b, hk, hp, h0l, hlt, hstr, hrad⟩
        · exact .inl h1
        · exact .inr ⟨b, blk, hp1, hm0b, (hblks b).trans hm1b, hk, hp, h0l, hlt,
            by rw [strlenAt_of_blocks_eq (hblks b)]; exact hstr,
            by
              obtain ⟨b', o', blk', hpeq, hb', hrb⟩ := hrad
              exact ⟨b', o', blk', hpeq, (hblks b').trans hb', hrb⟩⟩
      · intro b blk h0 h2 hk
        rw [hblks b] at h2
        have hres := hunique b blk h0 h2 hk
        exact (readField_of_blocks_eq (fun b _ _ => hblks b)).trans hres)
    (fun {m_clean m _ args} bs _ habs hagree _ _ ⟨in_, out, hargs, hout, hdis0, val, len, hrv, hrl, hcases⟩ => by
      have hout' : TypedCell prog.tags m out (.structTy "AVal") :=
        typedCell_of_blocks_eq hout (fun b hb => hagree b (fun hm => hb (habs b hm)))
      have hin_not : ∀ bi oi, in_ = .ptr bi oi → bi ∉ bs := fun bi oi hptr hm => by
        subst hptr
        unfold readField? at hrv
        simp only [hP.aval.valField, bind, Option.bind] at hrv
        unfold Sem.readVal at hrv
        simp only [CTy.unqual, habs bi hm, bind, Option.bind] at hrv
        cases hrv
      have hrv' : readField? prog.tags m in_ "AVal" "av_val" = some val := by
        rw [readField_of_blocks_eq (fun b o h => hagree b (hin_not b o h))]; exact hrv
      have hrl' : readField? prog.tags m in_ "AVal" "av_len" = some (.int .i32 len) := by
        rw [readField_of_blocks_eq (fun b o h => hagree b (hin_not b o h))]; exact hrl
      refine ⟨in_, out, hargs, hout', hdis0, val, len, hrv', hrl', ?_⟩
      rcases hcases with h1 | h2 | ⟨b, off, slen, hptr, hstr, hdis⟩
      · exact .inl h1
      · exact .inr (.inl h2)
      · obtain ⟨_, hb, _, _, _⟩ := strlenAt_spec hstr
        have hb_not : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
        exact .inr (.inr ⟨b, off, slen, hptr, by rw [strlenAt_of_blocks_eq (hagree b hb_not)]; exact hstr, hdis⟩))
    (fun {m_clean m m' _ _ args _} bs _ habs hagree _ _
        ⟨in_0, out0, hargs0, hout0, _⟩ ⟨_, _, in_, bo, oo, hargs, _, hfr, hnb, hbk⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with _ h2; injection h2 with hout_eq _
      subst hout_eq
      obtain ⟨bo', _, blkO0, hptr0, hbo_clean, _, _, _⟩ := hout0
      injection hptr0 with hbo_eq _; subst bo'
      refine ⟨hnb, fun b hb blk hbm _ => ?_, fun b blk hbm hk => ?_⟩
      · have hne_bo : b ≠ bo := fun heq => by rw [← heq, habs b hb] at hbo_clean; cases hbo_clean
        have hnot_mod : ¬ ParsePlaypathMod m (.ptr bo oo) b := by
          intro hm; rcases hm with h1 | h2
          · simp [PtrBlock] at h1; exact hne_bo h1.symm
          · rw [hbm] at h2; cases h2
        exact (hfr.1 b (by simp [hbm]) hnot_mod).trans hbm
      · by_cases hbo : b = bo
        · subst hbo; obtain ⟨blk', hb', hk'⟩ := hbk blk hbm; exact ⟨blk', hb', hk'.trans hk⟩
        · have hnot_mod : ¬ ParsePlaypathMod m (.ptr bo oo) b := by
            intro hm; rcases hm with h1 | h2
            · simp [PtrBlock] at h1; exact hbo h1.symm
            · rw [hbm] at h2; cases h2
          exact ⟨blk, (hfr.1 b (by simp [hbm]) hnot_mod).trans hbm, hk⟩)
    (fun {m_clean m m_after _ _ args _} bs hnb habs hagree hlt hstk
        ⟨in_0, out0, hargs0, hout0, _⟩ ⟨hos, hrv, in_, bo, oo, hargs, hpp, hfr, hnb_after, hbk⟩ => by
      have heq := hargs0.symm.trans hargs
      injection heq with _ h2; injection h2 with hout_eq _
      subst hout_eq
      obtain ⟨bo', _, blkO0, hptr0, hbo_clean, _, _, _⟩ := hout0
      injection hptr0 with hbo_eq _; subst bo'
      have hbo_not_bs : bo ∉ bs := fun hm => by rw [habs bo hm] at hbo_clean; cases hbo_clean
      have hbo_drop : (dropBlks m_after bs).blocks bo = m_after.blocks bo :=
        dropBlks_blocks_not_mem _ _ hbo_not_bs
      have hnb_drop : m_clean.nextBlock ≤ (dropBlks m_after bs).nextBlock := by
        rw [dropBlks_nextBlock]; exact Nat.le_trans hnb hnb_after
      have hbk_drop : ∀ blk0, m_clean.blocks bo = some blk0 →
          ∃ blk', (dropBlks m_after bs).blocks bo = some blk' ∧ blk'.kind = blk0.kind := by
        intro blk0 h0
        have hm0 : m.blocks bo = some blk0 := (hagree bo hbo_not_bs).trans h0
        obtain ⟨blk', hb', hk'⟩ := hbk blk0 hm0
        exact ⟨blk', hbo_drop.trans hb', hk'⟩
      have hfr_drop : FramePreserved m_clean (dropBlks m_after bs) (ParsePlaypathMod m_clean (.ptr bo oo)) := by
        constructor
        · intro b hb hnot
          have hb_not_bs : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
          have hne_bo : b ≠ bo := fun heq => hnot (.inl (by simp [PtrBlock, heq]))
          have hbm_is : (m.blocks b).isSome = true := by rw [hagree b hb_not_bs]; exact hb
          have hnot_m : ¬ ParsePlaypathMod m (.ptr bo oo) b := by
            intro hm; rcases hm with h1 | h2
            · simp [PtrBlock] at h1; exact hne_bo h1.symm
            · exact Option.isSome_iff_ne_none.mp hbm_is (Option.isNone_iff_eq_none.mp h2)
          exact (dropBlks_blocks_not_mem _ _ hb_not_bs).trans ((hfr.1 b hbm_is hnot_m).trans (hagree b hb_not_bs))
        · intro b blk hn _ hnot
          exact False.elim (hnot (.inr (by simp [hn])))
      have hpp_drop : ParsePlaypathPost prog.tags m_clean (dropBlks m_after bs) (.ptr bo oo) := by
        obtain ⟨⟨v, l, hrv_f, hrl_f, hcases⟩, hunique⟩ := hpp
        refine ⟨⟨v, l, (readField_of_blocks_eq (fun b _ h => by injection h with hb _; subst hb; exact hbo_drop)).trans hrv_f,
          (readField_of_blocks_eq (fun b _ h => by injection h with hb _; subst hb; exact hbo_drop)).trans hrl_f, ?_⟩, ?_⟩
        · rcases hcases with h1 | ⟨b, blk, hp1, hmb, hma, hk, hp, h0l, hlt_sz, hstr, hrad⟩
          · exact .inl h1
          · have hb_not_bs : b ∉ bs := fun hm => by
              obtain ⟨blk_s, hms, _⟩ := hstk b hm; rw [hmb] at hms; cases hms
            have hclean_b : m_clean.blocks b = none := (hagree b hb_not_bs).symm.trans hmb
            have hdrop_b : (dropBlks m_after bs).blocks b = m_after.blocks b :=
              dropBlks_blocks_not_mem _ _ hb_not_bs
            exact .inr ⟨b, blk, hp1, hclean_b, hdrop_b.trans hma, hk, hp, h0l, hlt_sz,
              by rw [strlenAt_of_blocks_eq hdrop_b]; exact hstr,
              by
                obtain ⟨b', o', blk', hpeq, hb', hrb⟩ := hrad
                injection hp1.symm.trans hpeq with hbb _; subst b'
                exact ⟨b, o', blk', hpeq, hdrop_b.trans hb', hrb⟩⟩
        · intro b blk hclean_b hdrop_b hk
          by_cases hbs : b ∈ bs
          · rw [dropBlks_blocks_mem _ _ hbs] at hdrop_b; cases hdrop_b
          · rw [dropBlks_blocks_not_mem _ _ hbs] at hdrop_b
            have hmb : m.blocks b = none := (hagree b hbs).trans hclean_b
            have hres := hunique b blk hmb hdrop_b hk
            exact (readField_of_blocks_eq (fun b _ h => by injection h with hb _; subst hb; exact hbo_drop)).trans hres
      exact ⟨hos, hrv, in_, bo, oo, hargs, hpp_drop, hfr_drop, hnb_drop, hbk_drop⟩)
    (parsePlaypath_vcFn hP hE hgenv)

/-- Discharges the `RTMP_ParsePlaypath` obligation in `LinkedSafety` (preserving `LogGlobals`). -/
theorem parsePlaypath_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {args : List Val}
    (hP : ParseurlProgFacts prog env)
    (hgenv : prog.globalEnv = env)
    (hfn : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = RTMP_ParsePlaypath_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ RTMP_ParsePlaypath_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : RTMP_ParsePlaypath_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "RTMP_ParsePlaypath" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy RTMP_ParsePlaypath_contract.retTy rv ∧
        RTMP_ParsePlaypath_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "RTMP_ParsePlaypath" args rv ∧
        FramePreserved m m' (fun b => LogModified env "RTMP_ParsePlaypath" b ∨
          RTMP_ParsePlaypath_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨in_, out, rfl⟩ : ∃ a b, args = [a, b] := by
    cases args with
    | nil => cases hlen
    | cons a rest =>
      cases rest with
      | nil => cases hlen
      | cons b rest2 =>
        cases rest2 with
        | nil => exact ⟨a, b, rfl⟩
        | cons _ _ => cases hlen
  have hpre_full : ParsePlaypathPre prog.tags (LibGlobals os0.errnoBlk m0) m in_ out := hpre
  have hdis_lib : DisjointFrom out (LibGlobals os0.errnoBlk m0) := hpre_full.2.1
  have hpre_spec : ParsePlaypathSpecPre prog.tags m os [in_, out] :=
    ⟨in_, out, rfl, hpre_full.1, fun _ _ h => False.elim h, hpre_full.2.2⟩
  have hsig : prog.fnProtos "RTMP_ParsePlaypath" = some (parseurlTU_fn_RTMP_ParsePlaypath.retTy,
      parseurlTU_fn_RTMP_ParsePlaypath.params.map (·.ty), false) := hP.proto_RTMP_ParsePlaypath
  obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "RTMP_ParsePlaypath" [in_, out] = some s := by
    unfold callState; rw [hsig]; exact ⟨_, rfl⟩
  have hstyped : ∀ pv ∈ parseurlTU_fn_RTMP_ParsePlaypath.params.zip [in_, out], ValScalarTyped pv.1.ty pv.2 := by
    intro pv hpv
    simp [parseurlTU_fn_RTMP_ParsePlaypath] at hpv
    rcases hpv with rfl | rfl
    · simpa [ValHasCTy, ValScalarTyped, avalPtrTy, CTy.unqual] using htyped _ _ (.head _)
    · simpa [ValHasCTy, ValScalarTyped, avalPtrTy, CTy.unqual] using htyped _ _ (.tail _ (.head _))
  have wp := WPTerm.callState_of_vcFn (fn := parseurlTU_fn_RTMP_ParsePlaypath)
    hfn hsig rfl (erase_annotateCStmt _ _)
    (by intro p hp; simp [parseurlTU_fn_RTMP_ParsePlaypath] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.2.1⟩)
    (fun m1 os1 args1 rv m2 m3 os' hle hblks ⟨hos, hrv, in1, bo1, oo1, hargs1, hpp, hfr, hnb, hbk⟩ => by
      refine ⟨hos, hrv, in1, bo1, oo1, hargs1, ?_, hfr.of_blocks_eq hblks, Nat.le_trans hnb hle,
        fun blk0 h0 => let ⟨blk', hb', hk'⟩ := hbk blk0 h0; ⟨blk', (hblks bo1).trans hb', hk'⟩⟩
      obtain ⟨⟨v, l, hrv_f, hrl_f, hcases⟩, hunique⟩ := hpp
      refine ⟨⟨v, l, (readField_of_blocks_eq (fun b _ _ => hblks b)).trans hrv_f,
        (readField_of_blocks_eq (fun b _ _ => hblks b)).trans hrl_f, ?_⟩, ?_⟩
      · rcases hcases with h1 | ⟨b, blk, hp1, hm0b, hm1b, hk, hp, h0l, hlt, hstr, hrad⟩
        · exact .inl h1
        · exact .inr ⟨b, blk, hp1, hm0b, (hblks b).trans hm1b, hk, hp, h0l, hlt,
            by rw [strlenAt_of_blocks_eq (hblks b)]; exact hstr,
            by
              obtain ⟨b', o', blk', hpeq, hb', hrb⟩ := hrad
              exact ⟨b', o', blk', hpeq, (hblks b').trans hb', hrb⟩⟩
      · intro b blk h0 h2 hk
        rw [hblks b] at h2
        exact (readField_of_blocks_eq (fun b _ _ => hblks b)).trans (hunique b blk h0 h2 hk))
    (parsePlaypath_vcFn hP parseurlExt_facts hgenv) rfl hstyped hpre_spec hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
  obtain ⟨_, rfl, in1, bo, oo, hargs1, hpp, hfr, _, _⟩ := wp.post hr
  injection hargs1 with _ h2; injection h2 with hout_eq _
  subst hout_eq
  have hfr_weaken : FramePreserved m m' (fun b => LogModified env "RTMP_ParsePlaypath" b ∨
      ParsePlaypathMod m (.ptr bo oo) b) :=
    ⟨fun b hb hnot => hfr.1 b hb (fun hm => hnot (.inr hm)),
     fun b blk hn hs' hnot => hfr.2 b blk hn hs' (fun hm => hnot (.inr hm))⟩
  have hlg' : LogGlobals prog.tags env os0.errnoBlk m0 m' := by
    have hglob_eq : ∀ b blk, m0.blocks b = some blk → b ≠ os0.errnoBlk → blk.kind = .global →
        m'.blocks b = m.blocks b := by
      intro b blk h0 hne hk
      have hlib : LibGlobals os0.errnoBlk m0 b := ⟨blk, h0, hne, hk⟩
      have hne_bo : b ≠ bo := fun heq => hdis_lib bo rfl (heq ▸ hlib)
      have hlive : (m.blocks b).isSome = true := by
        cases hp : blk.perm with
        | ro => rw [(hlg.1 b blk h0 hne hk).1 hp]; simp
        | rw => obtain ⟨blk', hb', _⟩ := (hlg.1 b blk h0 hne hk).2 hp; rw [hb']; simp
      have hnot_mod : ¬ ParsePlaypathMod m (.ptr bo oo) b := by
        intro hm; rcases hm with h1 | h2
        · simp [PtrBlock] at h1; exact hne_bo h1.symm
        · exact Option.isSome_iff_ne_none.mp hlive (Option.isNone_iff_eq_none.mp h2)
      exact hfr.1 b hlive hnot_mod
    refine ⟨fun b blk h0 hne hk => ?_, ?_⟩
    · rw [hglob_eq b blk h0 hne hk]; exact hlg.1 b blk h0 hne hk
    · obtain ⟨bd, td, vd, hdl, hdv⟩ := hlg.2
      obtain ⟨blk_d, hd0, hd_ne, hd_k⟩ := hdbg bd td hdl
      have hbd_eq := hglob_eq bd blk_d hd0 hd_ne hd_k
      refine ⟨bd, td, vd, hdl, ?_⟩
      unfold Sem.readVal Mem.readBytes at hdv ⊢
      simpa [hbd_eq] using hdv
  exact ⟨rfl, hpp, trivial, hfr_weaken, hlg'⟩

end Rtmpdump.Proof
