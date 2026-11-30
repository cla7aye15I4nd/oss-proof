import Zlib.Proof.Inflate.Main.Fixed

/-!
# `Zlib.Proof.InflateMainPostFrame` — `hpost` conjuncts: footprint at the function exit

The post's memory is `s.exitFn` (the three stack cells freed). From `IfFrame` at the memory just
before `return`:
* `ifp_exit_blocks`: `exitFn` drops exactly the stack cells;
* `ifp_sb_range`: `PreservesOutsideRange mIn exit sb soff 112`;
* `ifp_frame`: `FramePreserved mIn exit (post footprint)`, given `hout`: the output block is
  either in the footprint (`availOut' < availOut`) or unchanged (G31, see `ifp_frame`'s doc);
* `ifp_stack`: `StackPostPreserved mIn exit (post stack footprint)`;
* `ifp_noLeak`: `NoHeapLeak mIn exit _` (no heap block is created on an `IfFrame` path).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ifp_exit_blocks {ctx : IfCtx} {s : SymState} (hst : s.stack = ctx.stkEnv)
    (hstk : ∀ b ∈ ctx.stkBlks, ∃ blk, s.mem.blocks b = some blk ∧ blk.kind = .stack)
    (b : BlockId) :
    s.exitFn.blocks b = if b ∈ ctx.stkBlks then none else s.mem.blocks b := by
  unfold SymState.exitFn Mem.freeStack
  rw [hst]
  dsimp only
  by_cases hb : b ∈ ctx.stkBlks
  · have hin : (ctx.stkEnv.map (·.2.1)).contains b = true := by
      simp only [IfCtx.stkEnv, IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      rcases hb with rfl | rfl | rfl <;> simp
    simp only [hin, hb, ↓reduceIte]
    obtain ⟨blk, hblk, hk⟩ := hstk b hb
    rw [hblk]
    simp only [hk, beq_self_eq_true, ↓reduceIte]
  · have hin : (ctx.stkEnv.map (·.2.1)).contains b = false := by
      simp only [IfCtx.stkEnv, IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr (Or.inl h)),
        fun h => hb (Or.inr (Or.inr h))⟩
    simp only [hin, hb, Bool.false_eq_true, ↓reduceIte]

theorem ifp_exit_of_mIn {ctx : IfCtx} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrame ctx s.mem os) {b : BlockId} (hs : (ctx.mIn.blocks b).isSome = true) :
    s.exitFn.blocks b = s.mem.blocks b := by
  rw [ifp_exit_blocks hst hf.stk_kind b]; simp only [ctx.not_stk_of_mIn hs, ↓reduceIte]

theorem ifp_sb_range {ctx : IfCtx} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrame ctx s.mem os) :
    PreservesOutsideRange ctx.mIn s.exitFn ctx.sb ctx.soff 112 := by
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj
  have he : s.exitFn.blocks ctx.sb = s.mem.blocks ctx.sb := ifp_exit_of_mIn hst hf (by rw [hsb0]; rfl)
  exact PreservesOutsideRange.congr1 hf.sb_range he

/-- The post's write footprint (`FramePreserved` clause of `InflatePostG`). -/
def ifPostAllowed (ctx : IfCtx) (iw' : InflateWitness) (availOut' : Nat) (b : BlockId) : Prop :=
  b = ctx.sb ∨ b ∈ iw'.ownedList ∨ (availOut' < ctx.availOut0 ∧ PtrBlock ctx.nextOut0 = some b) ∨
    (∃ h, readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" = some h ∧
      IfHeadBlk ctx.prog.tags ctx.mIn h b)

theorem ifp_head_allowed {ctx : IfCtx} {b : BlockId} (hb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b) :
    ∃ h, readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" = some h ∧
      IfHeadBlk ctx.prog.tags ctx.mIn h b :=
  ⟨ctx.head0, ctx.hhead0, hb⟩

/-- `FramePreserved` at the exit.  `hout` (G31): when no output was produced
(`availOut' = availOut`) the output block must be unchanged, which `IfFrame` does not record
(`out_range` only fixes the bytes outside `[next_out, next_out + avail_out)`). -/
theorem ifp_frame {ctx : IfCtx} {s : SymState} {os : OSState} {iw' : InflateWitness}
    {availOut' : Nat} (hst : s.stack = ctx.stkEnv) (hf : IfFrame ctx s.mem os)
    (hown : ∀ b ∈ ctx.iw.ownedList, b ∈ iw'.ownedList)
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ availOut' < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b) :
    FramePreserved ctx.mIn s.exitFn (ifPostAllowed ctx iw' availOut') := by
  refine ⟨fun b hs hna => ?_, fun b blk hnone hs hna => ?_⟩
  · rw [ifp_exit_of_mIn hst hf hs]
    by_cases hmw : ctx.MayWrite b
    · rcases hmw with rfl | ho | ⟨hpos, hob⟩ | hstk | hhd
      · exact absurd (Or.inl rfl) hna
      · exact absurd (Or.inr (Or.inl (hown _ ho))) hna
      · by_cases hlt : availOut' < ctx.availOut0
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨hlt, hob⟩))) hna
        · exact hout b hpos hob hlt
      · exact absurd hstk (ctx.not_stk_of_mIn hs)
      · exact absurd (Or.inr (Or.inr (Or.inr (ifp_head_allowed hhd)))) hna
    · exact hf.pres_other b hs hmw
  · rw [ifp_exit_blocks hst hf.stk_kind b] at hs
    by_cases hb : b ∈ ctx.stkBlks
    · simp only [hb, ↓reduceIte] at hs <;> cases hs
    · simp only [hb, ↓reduceIte] at hs
      rcases hf.new_ok b blk hnone hs with h | h
      · exact absurd h hb
      · exact h

/-- The post's stack footprint (`StackPostPreserved` clause of `InflatePostG`). -/
def ifPostStkAllowed (ctx : IfCtx) (availOut' : Nat) (b : BlockId) : Prop :=
  b = ctx.sb ∨ (availOut' < ctx.availOut0 ∧ PtrBlock ctx.nextOut0 = some b) ∨
    (∃ h, readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" = some h ∧
      IfHeadBlk ctx.prog.tags ctx.mIn h b)

private theorem ifp_meta_kind {mI m : Mem} {b : BlockId} {blk : Block}
    (h : PreservesBlockMeta mI m b) (hb : mI.blocks b = some blk) (hk : blk.kind = .stack) :
    ∃ blk', m.blocks b = some blk' ∧ blk'.kind = .stack := by
  obtain ⟨blk', hb', _, _, _, hk', _⟩ := h blk hb
  exact ⟨blk', hb', hk'.trans hk⟩

/-- `StackPostPreserved` at the exit (same `hout` as `ifp_frame`). -/
theorem ifp_stack {ctx : IfCtx} {s : SymState} {os : OSState} {availOut' : Nat}
    (hst : s.stack = ctx.stkEnv) (hf : IfFrame ctx s.mem os)
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ availOut' < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b) :
    StackPostPreserved ctx.mIn s.exitFn (ifPostStkAllowed ctx availOut') := by
  refine ⟨?_, fun b blk hb hk => ?_⟩
  · have h1 := hf.next_le
    unfold SymState.exitFn Mem.freeStack
    exact h1
  have hs : (ctx.mIn.blocks b).isSome = true := by rw [hb]; rfl
  rw [ifp_exit_of_mIn hst hf hs]
  have hmeta : ∃ blk', s.mem.blocks b = some blk' ∧ blk'.kind = .stack := by
    by_cases hmw : ctx.MayWrite b
    · rcases hmw with rfl | ho | ⟨hpos, hob⟩ | hstk | hhd
      · exact ifp_meta_kind hf.sb_range.1 hb hk
      · obtain ⟨blk', hb', hk', _⟩ := ctx.hinv0.owned_heap b ho
        rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      · obtain ⟨⟨_, _, wblk, hptr, _, _, _⟩, _⟩ := ctx.out_writable hpos
        simp only [IfCtx.outBlk?, hptr, PtrBlock, Option.some.injEq] at hob
        subst hob
        exact ifp_meta_kind (hf.out_range _ _ hpos hptr).1 hb hk
      · exact absurd hstk (ctx.not_stk_of_mIn hs)
      · exact ifp_meta_kind (hf.head_meta b hhd) hb hk
    · exact ⟨blk, (hf.pres_other b hs hmw).trans hb, hk⟩
  refine ⟨fun hna => ?_, hmeta⟩
  by_cases hmw : ctx.MayWrite b
  · rcases hmw with rfl | ho | ⟨hpos, hob⟩ | hstk | hhd
    · exact absurd (Or.inl rfl) hna
    · obtain ⟨blk', hb', hk', _⟩ := ctx.hinv0.owned_heap b ho
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
    · by_cases hlt : availOut' < ctx.availOut0
      · exact absurd (Or.inr (Or.inl ⟨hlt, hob⟩)) hna
      · exact (hout b hpos hob hlt).trans hb
    · exact absurd hstk (ctx.not_stk_of_mIn hs)
    · exact absurd (Or.inr (Or.inr (ifp_head_allowed hhd))) hna
  · exact (hf.pres_other b hs hmw).trans hb

/-- `NoHeapLeak` at the exit of an `IfFrame` path (new blocks are stack cells or literals). -/
theorem ifp_noLeak {ctx : IfCtx} {s : SymState} {os : OSState} (owned' : BlockId → Prop)
    (hst : s.stack = ctx.stkEnv) (hf : IfFrame ctx s.mem os) :
    NoHeapLeak ctx.mIn s.exitFn owned' := by
  intro b blk hs hk
  rw [ifp_exit_blocks hst hf.stk_kind b] at hs
  by_cases hb : b ∈ ctx.stkBlks
  · simp only [hb, ↓reduceIte] at hs <;> cases hs
  · simp only [hb, ↓reduceIte] at hs
    cases h0 : ctx.mIn.blocks b with
    | some _ => exact Or.inl rfl
    | none =>
      rcases hf.new_ok b blk h0 hs with h | ⟨hk', _⟩
      · exact absurd h hb
      · rw [hk] at hk'; cases hk'

/-- Field reads of entry blocks (the stream cell, the state) are unchanged by `exitFn`. -/
theorem ifp_exit_read {ctx : IfCtx} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrame ctx s.mem os) {b : BlockId} (hs : (ctx.mIn.blocks b).isSome = true)
    (off : Int64) (tn f : String) :
    readField? ctx.prog.tags s.exitFn (.ptr b off) tn f =
      readField? ctx.prog.tags s.mem (.ptr b off) tn f :=
  readField?_congr_block _ (ifp_exit_of_mIn hst hf hs)

theorem ifp_sb_some (ctx : IfCtx) : (ctx.mIn.blocks ctx.sb).isSome = true := by
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj; rw [hsb0]; rfl

/-- B4: `InflateMsgFresh` at the exit, from the reverse `msg` fact at `s.mem` (the post-call `msg`
is the pre-call one, or a fresh read-only global C string). -/
theorem ifp_msgFresh {ctx : IfCtx} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrame ctx s.mem os)
    (hrevC : ∀ msg', readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "msg" = some msg' →
      readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "msg" = some msg' ∨
      ∃ b blk, msg' = .ptr b 0 ∧ (ctx.mIn.blocks b).isNone = true ∧ s.mem.blocks b = some blk ∧
        blk.kind = .global ∧ blk.perm = .ro ∧ CString s.mem msg') :
    InflateMsgFresh ctx.prog ctx.mIn [ctx.strm, .int .i32 ctx.flush] s.exitFn := by
  intro sb soff msg' hh hm'
  simp only [List.head?_cons, Option.some.injEq] at hh
  have hs : ctx.strm = .ptr sb soff := hh
  rw [← hs] at hm' ⊢
  have hm2 : readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "msg" = some msg' := by
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, ← ifp_exit_read hst hf (ifp_sb_some ctx)]
    exact hm'
  rcases hrevC msg' hm2 with h | ⟨b, blk, rfl, hin, hb, hk, hp, hcs⟩
  · exact Or.inl h
  · have hns : b ∉ ctx.stkBlks := by
      intro hm
      obtain ⟨sblk, hsb, hsk⟩ := hf.stk_kind b hm
      rw [hb] at hsb; cases hsb; rw [hk] at hsk; cases hsk
    have he : s.exitFn.blocks b = s.mem.blocks b := by
      rw [ifp_exit_blocks hst hf.stk_kind b]; simp only [hns, ↓reduceIte]
    refine Or.inr ⟨b, blk, rfl, hin, he.trans hb, hk, hp, ?_⟩
    obtain ⟨b1, off1, len, hp1, hlen⟩ := hcs
    cases hp1
    exact ⟨b, 0, len, rfl, by rw [strlenAt_of_blocks_eq he]; exact hlen⟩

/-- `LibGlobalsOk` at the exit (the freed stack cells are neither `m0` globals nor `errno`). -/
theorem ifp_libOk {ctx : IfCtx} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrame ctx s.mem os) :
    LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.exitFn os := by
  have hex := ifp_exit_blocks hst hf.stk_kind
  have hfp : FramePreserved s.mem s.exitFn (fun b => b ∈ ctx.stkBlks) := by
    refine ⟨fun b _ hn => ?_, fun b blk hnone hs hn => ?_⟩
    · rw [hex b]; simp only [hn, ↓reduceIte]
    · rw [hex b] at hs; simp only [hn, ↓reduceIte] at hs; rw [hnone] at hs; cases hs
  have hm0 : ∀ b, (ctx.m0.blocks b).isSome = true → b ≠ ctx.os0.errnoBlk → b ∉ ctx.stkBlks := by
    intro b hb hne
    exact ctx.not_stk_of_mIn (by rw [ctx.hlib0.2.2.roGlobals b hb hne]; exact hb)
  obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hf.libOk.2.2.errnoValid
  refine hf.libOk.of_framePreserved hfp hm0 rfl ⟨eblk, ?_, hesz, heal, hep, hek⟩
  rw [hex]
  have hne : os.errnoBlk ∉ ctx.stkBlks := by
    intro hm
    obtain ⟨sblk, hsb, hsk⟩ := hf.stk_kind _ hm
    rw [heb] at hsb; cases hsb; rw [hek] at hsk; cases hsk
  simp only [hne, ↓reduceIte]; exact heb

/-- `InflateStateInv` (for any witness, e.g. one with a window allocated by `updatewindow`)
survives `exitFn`: owned blocks are heap blocks, the freed cells are stack blocks. -/
theorem ifp_inv_exit {ctx : IfCtx} {s : SymState} {iw' : InflateWitness}
    (hst : s.stack = ctx.stkEnv)
    (hstk : ∀ b ∈ ctx.stkBlks, ∃ blk, s.mem.blocks b = some blk ∧ blk.kind = .stack)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm iw') :
    InflateStateInv ctx.prog.tags ctx.gEnv s.exitFn ctx.strm iw' := by
  have hex := ifp_exit_blocks hst hstk
  have hnstk : ∀ b blk, s.mem.blocks b = some blk → blk.kind ≠ .stack → b ∉ ctx.stkBlks := by
    intro b blk hb hk hm
    obtain ⟨sblk, hsb, hsk⟩ := hstk b hm
    rw [hb] at hsb; cases hsb; exact hk hsk
  have hsame : ∀ b blk, s.mem.blocks b = some blk → blk.kind ≠ .stack →
      s.exitFn.blocks b = s.mem.blocks b := by
    intro b blk hb hk; rw [hex b]; simp only [hnstk b blk hb hk, ↓reduceIte]
  have hsb : s.exitFn.blocks ctx.sb = s.mem.blocks ctx.sb := by
    rw [hex]; simp only [ctx.not_stk_of_mIn (ifp_sb_some ctx), ↓reduceIte]
  have hrd : ∀ f, readField? ctx.prog.tags s.exitFn ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsb
  refine InflateStateInv.congr_blocks rfl (fun b hb => ?_) ⟨hrd _, hrd _, hrd _, hrd _⟩
    (fun b blk hb hk _ => hsame b blk hb (by rw [hk]; decide)) hinv
  obtain ⟨blk, hblk, hk, _⟩ := hinv.owned_heap b hb
  exact hsame b blk hblk (by rw [hk]; decide)

/-- Whole-block mutation set used for the post's `LocalEffect` on an `IfFrame` path. -/
def ifPostMb (ctx : IfCtx) (availOut' : Nat) (b : BlockId) : Prop :=
  b = ctx.sb ∨ b ∈ ctx.iw.ownedList ∨ (availOut' < ctx.availOut0 ∧ PtrBlock ctx.nextOut0 = some b) ∨
    IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b

/-- `LocalEffect mIn exit` (no ranges, no allocation, no free) on an `IfFrame` path; `hwin`: the
window block (if any) keeps its metadata; `hout` as in `ifp_frame` (G31). -/
theorem ifp_localEffect {ctx : IfCtx} {s : SymState} {os : OSState} {availOut' : Nat}
    (hst : s.stack = ctx.stkEnv) (hf : IfFrame ctx s.mem os)
    (hwin : ∀ wb, ctx.iw.win? = some wb → PreservesBlockMeta ctx.mIn s.mem wb)
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ availOut' < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b) :
    LocalEffect ctx.mIn s.exitFn ctx.osIn ctx.osIn [] (ifPostMb ctx availOut')
      (fun _ => False) (fun _ => False) := by
  have hnb : ctx.mIn.nextBlock ≤ s.exitFn.nextBlock := by
    have h1 := hf.next_le
    unfold SymState.exitFn Mem.freeStack
    exact h1
  refine ⟨hnb, rfl, fun b hs _ hnm _ => ?_, fun b blk hb hm _ => ?_, fun _ h => h.elim,
    fun b blk hnone hs => ?_⟩
  · rw [ifp_exit_of_mIn hst hf hs]
    by_cases hmw : ctx.MayWrite b
    · rcases hmw with rfl | ho | ⟨hpos, hob⟩ | hstk | hhd
      · exact absurd (Or.inl rfl) hnm
      · exact absurd (Or.inr (Or.inl ho)) hnm
      · by_cases hlt : availOut' < ctx.availOut0
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨hlt, hob⟩))) hnm
        · exact hout b hpos hob hlt
      · exact absurd hstk (ctx.not_stk_of_mIn hs)
      · exact absurd (Or.inr (Or.inr (Or.inr hhd))) hnm
    · exact hf.pres_other b hs hmw
  · have hs : (ctx.mIn.blocks b).isSome = true := by rw [hb]; rfl
    rw [ifp_exit_of_mIn hst hf hs]
    have hmeta : PreservesBlockMeta ctx.mIn s.mem b := by
      rcases hm with h | h
      · exact absurd h (touchesBlock_nil b)
      rcases h with rfl | ho | ⟨hlt, hob⟩ | hhd
      · exact hf.sb_range.1
      · simp only [InflateWitness.ownedList, List.mem_cons] at ho
        rcases ho with rfl | hw
        · exact hf.st_meta
        · cases hw' : ctx.iw.win? with
          | none => rw [hw'] at hw; cases hw
          | some wb =>
            rw [hw'] at hw
            simp only [Option.toList, List.mem_cons, List.not_mem_nil, or_false] at hw
            subst hw
            exact hwin _ hw'
      · have hpos : 0 < ctx.availOut0 := by omega
        obtain ⟨⟨_, _, wblk, hptr, _, _, _⟩, _⟩ := ctx.out_writable hpos
        simp only [hptr, PtrBlock, Option.some.injEq] at hob
        subst hob
        exact (hf.out_range _ _ hpos hptr).1
      · exact hf.head_meta b hhd
    obtain ⟨blk', hb', h1, h2, h3, h4, h5⟩ := hmeta blk hb
    exact ⟨blk', hb', ⟨h1, h2, h3, h4, h5⟩, fun hn => absurd hm (by
      rintro (h | h); exact touchesBlock_nil b h; exact hn h)⟩
  · rw [ifp_exit_blocks hst hf.stk_kind b] at hs
    by_cases hb : b ∈ ctx.stkBlks
    · simp only [hb, ↓reduceIte] at hs <;> cases hs
    · simp only [hb, ↓reduceIte] at hs
      have hlt := mem_lt_nextBlock hs
      refine ⟨hf.new_ge b hnone (by rw [hs]; rfl), ?_, ?_⟩
      · unfold SymState.exitFn Mem.freeStack; exact hlt
      · rcases hf.new_ok b blk hnone hs with h | h
        · exact absurd h hb
        · exact Or.inl h

end Zlib.Proof.InflateMain
