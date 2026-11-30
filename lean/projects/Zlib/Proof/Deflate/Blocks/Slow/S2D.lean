import Zlib.Proof.Deflate.Blocks.Slow.PrevLoop2

/-!
# `deflate_slow` prev-match arm: the memory-level obligation, stated (`Zlib.Proof.DeflateBlocksSlowS2D`)

Definitions `dbS2_PrevEmit`, `dbS2_PrevMemObl`, `dbS2_LoopHead`, `dbS2_PrevMemObl2` (see
`DeflateBlocksSlowS2Fl` for their use), and copies (`dbS2_k_*`) of the insert-loop frame lemmas of
`DeflateBlocksSlowPrevLoop5`, so that the memory-level proof depends only on `DeflateBlocksSlowPrevLoop2`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

theorem dbS2_k_lm_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["ins_h", "strstart", "prev_length"] : List String)) ||
      decide (f.off + f.sz ≤ 128) || (decide (132 ≤ f.off) && decide (f.off + f.sz ≤ 172)) ||
      (decide (176 ≤ f.off) && decide (f.off + f.sz ≤ 184)) || decide (188 ≤ f.off)) = true := by
  decide

theorem dbS2_k_lm_field_untouched {fld : String}
    (hnf : fld ∉ (["ins_h", "strstart", "prev_length"] : List String))
    {P : Nat → Prop} (hP : ∀ i, P i → dbH2_LoopMod i) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ P (fd.off + j) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbS2_k_lm_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  have hm := hP _ hmod
  unfold dbH2_LoopMod at hm
  rcases this with (((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h
  · exact hnf h
  all_goals omega

/-- A frame on the state block factors through a `BlkMut` (virtual memory with `m`'s state block). -/
theorem dbS2_k_frame_virt {stBid hb pb : BlockId} {mB m : Mem} {s0 : Block}
    (F : dbH2_Frame stBid hb pb mB m) (hs0 : mB.blocks stBid = some s0) :
    ∃ mV : Mem, BlkMut mB mV stBid dbH2_LoopMod ∧ mV.blocks stBid = m.blocks stBid := by
  obtain ⟨s1, hs1, hme, hby⟩ := F.2.2 s0 hs0
  have hlt : stBid < mB.nextBlock := by
    rcases Nat.lt_or_ge stBid mB.nextBlock with h | h
    · exact h
    · rw [mB.fresh stBid h] at hs0; cases hs0
  refine ⟨{ nextBlock := mB.nextBlock, blocks := fun b => if b = stBid then some s1 else mB.blocks b,
            fresh := fun b hb' => by
              by_cases hx : b = stBid
              · have : mB.nextBlock ≤ stBid := hx ▸ hb'
                exact absurd (Nat.lt_of_lt_of_le hlt this) (Nat.lt_irrefl _)
              · simp only [hx, ↓reduceIte]; exact mB.fresh b hb' },
    ⟨Nat.le_refl _, fun b hne => ?_, fun s0' hs0' => ?_⟩, ?_⟩
  · show (if b = stBid then some s1 else mB.blocks b) = _
    simp only [hne, ↓reduceIte]
  · rw [hs0, Option.some.injEq] at hs0'
    subst hs0'
    exact ⟨s1, by show (if stBid = stBid then some s1 else mB.blocks stBid) = _; simp, hme, hby⟩
  · show (if stBid = stBid then some s1 else mB.blocks stBid) = _
    simpa using hs1.symm

theorem dbS2_k_frame_readField {tags : TypeEnv} {stBid hb pb : BlockId} {mB m : Mem} {s0 : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (F : dbH2_Frame stBid hb pb mB m) (hs0 : mB.blocks stBid = some s0) {fld : String}
    (hnf : fld ∉ (["ins_h", "strstart", "prev_length"] : List String)) :
    readField? tags m (.ptr stBid 0) "internal_state" fld = readField? tags mB (.ptr stBid 0) "internal_state" fld := by
  obtain ⟨mV, hV, hVb⟩ := dbS2_k_frame_virt F hs0
  rw [← readField?_congr_block tags hVb, hV.readField?_unchanged hok hcs hs0
    (dbS2_k_lm_field_untouched hnf (fun i h => h))]


/-- The memory-level facts at the prev-match arm's exit memory `m12` (relative to the loop-head memory `m`). -/
def dbS2_PrevEmit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m12 : Mem) (os : OSState)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look sn se : Nat) : Prop :=
  dbA1_FastPreO prog gEnv m0 os0 m12 os [.ptr stBid 0, .int .i32 flush] ∧
  DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m12 ∧
  dbTF_M22 prog.tags m12 stBid ∧
  (∃ l12, readNatField? prog.tags m12 (.ptr stBid 0) "internal_state" "lookahead" = some l12 ∧ l12 < look) ∧
  (sn + 3 ≠ se → DeflateBlockLoopExtra prog.tags m12 stBid) ∧
  (sn + 3 = se →
    (∃ sn', readNatField? prog.tags m12 (.ptr stBid 0) "internal_state" "sym_next" = some sn' ∧ 0 < sn') ∧
    dbA2_LF prog.tags m12 stBid)

/-- The memory-level obligation of the prev-match arm (premises of `dbQ1_PrevFlushObl2`). -/
def dbS2_PrevMemObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (s1 : SymState) (c1 : Nat) (m10 m11 m12 : Mem),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD →
    TwoBlkMut m6 m7 stBid pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 + 4 * fdDCode (dbM2_ud ss pm) ≤ i ∧ i < 2504 + 4 * fdDCode (dbM2_ud ss pm) + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m7 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss pm) + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
    (∀ pblk7, m7.blocks pbufBid = some pblk7 →
      pblk7.bytes (litBuf + sn) = .byte (UInt8.ofNat ((dbM2_ud ss pm) % 256)) ∧
      pblk7.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((dbM2_ud ss pm) / 256)) ∧
      pblk7.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3))) →
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml - dbH2_w2)) →
    dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c1)) →
    BlkMut s1.mem m10 stBid (fun i => 168 ≤ i ∧ i < 168 + 4) →
    Sem.readVal prog.tags m10 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) →
    BlkMut m10 m11 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m11 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) →
    BlkMut m11 m12 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m12 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits c1 + BitVec.ofNat IntKind.u32.bits 1)) →
    dbS2_PrevEmit prog gEnv m0 os0 m m12 os stBid flush look sn se

/-- The hash state the insert loop must hand to its exit (to be carried by its invariant), pinned to the
loop-entry state `s0` (`strstart = c0`, `prev_length = j0`, `lookahead = la`, `insert = ins`, the `head` /
`prev` blocks and the `hash_size` / `w_size` values read there): `dbD4_P`'s content at bound
`c0 + j0 + 1` (block metadata, `prev`'s non-pointer bytes, `dbD4_HG`, `ins_h < hash_size`) with its
parameters pinned (in `dbH2_LoopExit` they are existential, so the metadata and `hash_size` are unrelated
to the state), plus the head bounds: every entry is `0`, or below the final `strstart` by `insert` (strict
head clause) and inside the horizon `strstart + lookahead` (M11); `dbD4_HG` alone gives neither when
`insert ≠ 0` resp. the final `lookahead < 2`. -/
def dbS2_LoopHead (prog : Prog) (s0 s1 : SymState) : Prop :=
  ∀ (stBid hb pb : BlockId) (hblk pblk : Block) (c0 j0 la ins hs ws : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "strstart" = some c0 →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "prev_length" = some j0 →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "lookahead" = some la →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "insert" = some ins →
    readField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) →
    readField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "hash_size" = some hs →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "w_size" = some ws →
    s0.mem.blocks hb = some hblk → s0.mem.blocks pb = some pblk →
    (∃ hblk', s1.mem.blocks hb = some hblk' ∧ BlockMetaEq hblk hblk') ∧
    (∃ pblk', s1.mem.blocks pb = some pblk' ∧ BlockMetaEq pblk pblk') ∧
    NonPtrBytes s1.mem pb (2 * ws) ∧
    dbD4_HG prog.tags s1.mem hb pb hs ws (c0 + j0 + 1) ∧
    (∃ ih, readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "ins_h" = some ih ∧ ih < hs) ∧
    ∀ i < hs, ∃ hv : BitVec 16,
      Sem.readVal prog.tags s1.mem hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ (hv.toNat + ins < c0 + j0 + 1 ∧ hv.toNat + 3 ≤ c0 + j0 + 1 + la))

/-- `dbS2_PrevMemObl` with the head bounds of the insert loop's exit (`dbS2_LoopHead`) as an extra premise. -/
def dbS2_PrevMemObl2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (s1 : SymState) (c1 : Nat) (m10 m11 m12 : Mem),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD →
    TwoBlkMut m6 m7 stBid pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 + 4 * fdDCode (dbM2_ud ss pm) ≤ i ∧ i < 2504 + 4 * fdDCode (dbM2_ud ss pm) + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m7 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss pm) + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
    (∀ pblk7, m7.blocks pbufBid = some pblk7 →
      pblk7.bytes (litBuf + sn) = .byte (UInt8.ofNat ((dbM2_ud ss pm) % 256)) ∧
      pblk7.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((dbM2_ud ss pm) / 256)) ∧
      pblk7.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3))) →
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml - dbH2_w2)) →
    dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    dbS2_LoopHead prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c1)) →
    BlkMut s1.mem m10 stBid (fun i => 168 ≤ i ∧ i < 168 + 4) →
    Sem.readVal prog.tags m10 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) →
    BlkMut m10 m11 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m11 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) →
    BlkMut m11 m12 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m12 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits c1 + BitVec.ofNat IntKind.u32.bits 1)) →
    dbS2_PrevEmit prog gEnv m0 os0 m m12 os stBid flush look sn se

/-- `dbS2_PrevMemObl` once the loop exit carries the head bounds. -/
theorem dbS2_prevMemObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hX : ∀ s0 s1, dbH2_LoopExit prog s0 s1 → dbS2_LoopHead prog s0 s1)
    (hM : dbS2_PrevMemObl2 prog gEnv m0 os0) : dbS2_PrevMemObl prog gEnv m0 os0 :=
  fun K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hex a16 a17 a18 a19 a20 a21
    a22 =>
  hM K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hex (hX _ _ hex) a16 a17 a18
    a19 a20 a21 a22

end Zlib.Proof
