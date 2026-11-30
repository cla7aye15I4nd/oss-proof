import Zlib.Proof.Inflate.Main.G33P
import Zlib.Proof.Inflate.Main.PostAsm

/-!
# `Zlib.Proof.InflateMainG33Q` — the call post over a frame admitting the allocated window

`IfFrameW ctx wb m os`: `IfFrame` whose `new_ok` also admits the heap block `wb` (the window
`updatewindow` allocated).  Witness-generic copies of the `ifp_*` post helpers over `IfFrameW`
(`ifpW_*`); only `ifpW_frame`, `ifpW_noLeak`, `ifpW_localEffect` changed in substance.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

structure IfFrameW (ctx : IfCtx) (wb : BlockId) (m : Mem) (os : OSState) : Prop where
  libOk : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os
  next_le : ctx.mIn.nextBlock ≤ m.nextBlock
  os_eq : os = ctx.osIn
  pres_other : ∀ b, (ctx.mIn.blocks b).isSome = true → ¬ ctx.MayWrite b →
    m.blocks b = ctx.mIn.blocks b
  sb_range : PreservesOutsideRange ctx.mIn m ctx.sb ctx.soff 112
  st_meta : PreservesBlockMeta ctx.mIn m ctx.iw.stBid
  out_range : ∀ ob oo, 0 < ctx.availOut0 → ctx.nextOut0 = .ptr ob oo →
    PreservesOutsideRange ctx.mIn m ob oo ctx.availOut0
  new_ok : ∀ b blk, ctx.mIn.blocks b = none → m.blocks b = some blk →
    b ∈ ctx.stkBlks ∨ (blk.kind = .global ∧ blk.perm = .ro) ∨ b = wb
  stk_kind : ∀ b ∈ ctx.stkBlks, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack
  head_meta : ∀ b, IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b → PreservesBlockMeta ctx.mIn m b
  new_ge : ∀ b, ctx.mIn.blocks b = none → (m.blocks b).isSome = true → ctx.mIn.nextBlock ≤ b
  errno_rd : ErrnoReadable ctx.mIn os → ErrnoReadable m os

theorem ifpW_exit_of_mIn {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrameW ctx wb s.mem os) {b : BlockId} (hs : (ctx.mIn.blocks b).isSome = true) :
    s.exitFn.blocks b = s.mem.blocks b := by
  rw [ifp_exit_blocks hst hf.stk_kind b]; simp only [ctx.not_stk_of_mIn hs, ↓reduceIte]

theorem ifpW_sb_range {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrameW ctx wb s.mem os) :
    PreservesOutsideRange ctx.mIn s.exitFn ctx.sb ctx.soff 112 := by
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj
  have he : s.exitFn.blocks ctx.sb = s.mem.blocks ctx.sb := ifpW_exit_of_mIn hst hf (by rw [hsb0]; rfl)
  exact PreservesOutsideRange.congr1 hf.sb_range he

/-- The post's write footprint (`FramePreserved` clause of `InflatePostG`). -/

theorem ifpW_frame {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} {iw' : InflateWitness}
    {availOut' : Nat} (hst : s.stack = ctx.stkEnv) (hf : IfFrameW ctx wb s.mem os)
    (hown : ∀ b ∈ ctx.iw.ownedList, b ∈ iw'.ownedList) (hwbo : wb ∈ iw'.ownedList)
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ availOut' < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b) :
    FramePreserved ctx.mIn s.exitFn (ifPostAllowed ctx iw' availOut') := by
  refine ⟨fun b hs hna => ?_, fun b blk hnone hs hna => ?_⟩
  · rw [ifpW_exit_of_mIn hst hf hs]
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
      rcases hf.new_ok b blk hnone hs with h | h | rfl
      · exact absurd h hb
      · exact h
      · exact absurd (Or.inr (Or.inl hwbo)) hna

/-- The post's stack footprint (`StackPostPreserved` clause of `InflatePostG`). -/

private theorem ifpW_meta_kind {mI m : Mem} {b : BlockId} {blk : Block}
    (h : PreservesBlockMeta mI m b) (hb : mI.blocks b = some blk) (hk : blk.kind = .stack) :
    ∃ blk', m.blocks b = some blk' ∧ blk'.kind = .stack := by
  obtain ⟨blk', hb', _, _, _, hk', _⟩ := h blk hb
  exact ⟨blk', hb', hk'.trans hk⟩

/-- `StackPostPreserved` at the exit (same `hout` as `ifpW_frame`). -/
theorem ifpW_stack {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} {availOut' : Nat}
    (hst : s.stack = ctx.stkEnv) (hf : IfFrameW ctx wb s.mem os)
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ availOut' < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b) :
    StackPostPreserved ctx.mIn s.exitFn (ifPostStkAllowed ctx availOut') := by
  refine ⟨?_, fun b blk hb hk => ?_⟩
  · have h1 := hf.next_le
    unfold SymState.exitFn Mem.freeStack
    exact h1
  have hs : (ctx.mIn.blocks b).isSome = true := by rw [hb]; rfl
  rw [ifpW_exit_of_mIn hst hf hs]
  have hmeta : ∃ blk', s.mem.blocks b = some blk' ∧ blk'.kind = .stack := by
    by_cases hmw : ctx.MayWrite b
    · rcases hmw with rfl | ho | ⟨hpos, hob⟩ | hstk | hhd
      · exact ifpW_meta_kind hf.sb_range.1 hb hk
      · obtain ⟨blk', hb', hk', _⟩ := ctx.hinv0.owned_heap b ho
        rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      · obtain ⟨⟨_, _, wblk, hptr, _, _, _⟩, _⟩ := ctx.out_writable hpos
        simp only [IfCtx.outBlk?, hptr, PtrBlock, Option.some.injEq] at hob
        subst hob
        exact ifpW_meta_kind (hf.out_range _ _ hpos hptr).1 hb hk
      · exact absurd hstk (ctx.not_stk_of_mIn hs)
      · exact ifpW_meta_kind (hf.head_meta b hhd) hb hk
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
theorem ifpW_noLeak {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} (owned' : BlockId → Prop)
    (hst : s.stack = ctx.stkEnv) (hf : IfFrameW ctx wb s.mem os) (hwbo : owned' wb) :
    NoHeapLeak ctx.mIn s.exitFn owned' := by
  intro b blk hs hk
  rw [ifp_exit_blocks hst hf.stk_kind b] at hs
  by_cases hb : b ∈ ctx.stkBlks
  · simp only [hb, ↓reduceIte] at hs <;> cases hs
  · simp only [hb, ↓reduceIte] at hs
    cases h0 : ctx.mIn.blocks b with
    | some _ => exact Or.inl rfl
    | none =>
      rcases hf.new_ok b blk h0 hs with h | ⟨hk', _⟩ | rfl
      · exact absurd h hb
      · rw [hk] at hk'; cases hk'
      · exact Or.inr hwbo

/-- Field reads of entry blocks (the stream cell, the state) are unchanged by `exitFn`. -/
theorem ifpW_exit_read {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrameW ctx wb s.mem os) {b : BlockId} (hs : (ctx.mIn.blocks b).isSome = true)
    (off : Int64) (tn f : String) :
    readField? ctx.prog.tags s.exitFn (.ptr b off) tn f =
      readField? ctx.prog.tags s.mem (.ptr b off) tn f :=
  readField?_congr_block _ (ifpW_exit_of_mIn hst hf hs)


theorem ifpW_msgFresh {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrameW ctx wb s.mem os)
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
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, ← ifpW_exit_read hst hf (ifp_sb_some ctx)]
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
theorem ifpW_libOk {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrameW ctx wb s.mem os) :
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

theorem ifpW_localEffect {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} {availOut' : Nat}
    (hst : s.stack = ctx.stkEnv) (hf : IfFrameW ctx wb s.mem os)
    (hwin : ∀ wb, ctx.iw.win? = some wb → PreservesBlockMeta ctx.mIn s.mem wb)
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ availOut' < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b)
    (hwbk : ∀ blk, s.mem.blocks wb = some blk → blk.kind = .heap ∧ blk.perm = .rw) :
    LocalEffect ctx.mIn s.exitFn ctx.osIn ctx.osIn [] (ifPostMb ctx availOut')
      (fun b => b = wb) (fun _ => False) := by
  have hnb : ctx.mIn.nextBlock ≤ s.exitFn.nextBlock := by
    have h1 := hf.next_le
    unfold SymState.exitFn Mem.freeStack
    exact h1
  refine ⟨hnb, rfl, fun b hs _ hnm _ => ?_, fun b blk hb hm _ => ?_, fun _ h => h.elim,
    fun b blk hnone hs => ?_⟩
  · rw [ifpW_exit_of_mIn hst hf hs]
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
    rw [ifpW_exit_of_mIn hst hf hs]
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
      · rcases hf.new_ok b blk hnone hs with h | h | rfl
        · exact absurd h hb
        · exact Or.inl h
        · exact Or.inr ⟨rfl, hwbk blk hs⟩

private theorem ifpW_writable_adv {m : Mem} {b : BlockId} {off : Int64} {len k : Nat}
    (hw : Writable m (.ptr b off) len) (hk : k ≤ len) :
    Writable m (.ptr b (Int64.ofInt (off.toInt + k))) (len - k) := by
  rcases hw with ⟨_, _, blk, hp, hb, hperm, hin⟩; cases hp
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff' : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k :=
    int64_ofInt_toInt (by omega) (by omega)
  exact ⟨b, _, blk, rfl, hb, hperm, inBounds_iff.mpr ⟨by rw [hoff']; omega, by rw [hoff']; omega⟩⟩

/-- `next_out` / `avail_out` clauses of the post from `IfOutBuf` and the frame. -/
theorem ifpW_out_clauses {ctx : IfCtx} {wb : BlockId} {m' : Mem} {os' : OSState} {left : Nat} {put : Val}
    (hob : IfOutBuf ctx m' left put) (hf : IfFrameW ctx wb m' os') :
    left ≤ ctx.availOut0 ∧ (left = ctx.availOut0 → put = ctx.nextOut0) ∧
    (left < ctx.availOut0 → ∃ ob ooff, ctx.nextOut0 = .ptr ob ooff ∧
      put = .ptr ob (Int64.ofInt (ooff.toInt + (ctx.availOut0 - left))) ∧
      Readable m' ctx.nextOut0 (ctx.availOut0 - left) ∧
      PreservesOutsideRange ctx.mIn m' ob ooff ctx.availOut0 ∧
      (left = 0 ∨ Writable m' put left)) := by
  obtain ⟨hle, hor, hw, hrd⟩ := hob
  refine ⟨hle, fun heq => ?_, fun hlt => ?_⟩
  · rcases hor with ⟨_, h⟩ | ⟨ob, oo, h0, h⟩
    · exact h
    · rw [h, h0, heq, Nat.sub_self]
      rw [show oo.toInt + ((0 : Nat) : Int) = oo.toInt by omega, int64_ofInt_toInt_self]
  · have hpos : 0 < ctx.availOut0 := by omega
    have hw' : Writable m' ctx.nextOut0 ctx.availOut0 := hw.resolve_left (by omega)
    have hrd' : Readable m' ctx.nextOut0 (ctx.availOut0 - left) := hrd.resolve_left (by omega)
    rcases hor with ⟨h, _⟩ | ⟨ob, oo, h0, h⟩
    · omega
    · refine ⟨ob, oo, h0, ?_, hrd', hf.out_range ob oo hpos h0, Or.inr ?_⟩
      · rw [h]; congr 2; omega
      · rw [h0] at hw'
        have := ifpW_writable_adv hw' (Nat.sub_le ctx.availOut0 left)
        rw [show ctx.availOut0 - (ctx.availOut0 - left) = left by omega] at this
        rw [h]; exact this



theorem ifmW_post_msg {ctx : IfCtx} {wb : BlockId} {m' : Mem} {os' : OSState} (hf : IfFrameW ctx wb m' os')
    (hmsg : IfMsgOk ctx m') (hstr : IfMsgStr ctx m') : IfPostMsg ctx m' := by
  intro msg0 h0 hpre
  obtain ⟨msg', hrd, _⟩ := hmsg msg0 h0
  refine ⟨msg', hrd, ?_⟩
  rcases hstr msg' hrd with he | ⟨b, blk, rfl, _, hb, hk, hp, hcs⟩
  · rw [h0] at he; cases he
    rcases hpre with rfl | ⟨mb0, mblk0, rfl, hb0, hk0, hp0, hcs⟩
    · exact Or.inl rfl
    · have heq : m'.blocks mb0 = ctx.mIn.blocks mb0 :=
        hf.pres_other mb0 (by rw [hb0]; rfl) (ifm_not_mayWrite_ro hb0 hp0)
      refine Or.inr ⟨mb0, mblk0, rfl, heq.trans hb0, hk0, hp0, ?_⟩
      obtain ⟨b1, off1, len, hp1, hlen⟩ := hcs
      cases hp1
      exact ⟨mb0, 0, len, rfl, by rw [strlenAt_of_blocks_eq heq]; exact hlen⟩
  · exact Or.inr ⟨b, blk, rfl, hb, hk, hp, hcs⟩



open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifpaW_rd {m1 m2 : Mem} {p : Val} {n : Nat} (h : Readable m1 p n)
    (heq : ∀ b off, p = .ptr b off → m2.blocks b = m1.blocks b) : Readable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, (heq b off hp).trans hb, hin, hby⟩

private theorem ifpaW_wr {m1 m2 : Mem} {p : Val} {n : Nat} (h : Writable m1 p n)
    (heq : ∀ b off, p = .ptr b off → m2.blocks b = m1.blocks b) : Writable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := h
  exact ⟨b, off, blk, hp, (heq b off hp).trans hb, hperm, hin⟩

private theorem ifpaW_some_of_rd {m : Mem} {p : Val} {n : Nat} (h : Readable m p n) :
    ∀ b off, p = .ptr b off → (m.blocks b).isSome = true := by
  obtain ⟨b, off, blk, hp, hb, _⟩ := h
  intro b' off' hp'; rw [hp] at hp'; cases hp'; rw [hb]; rfl

private theorem ifpaW_some_of_wr {m : Mem} {p : Val} {n : Nat} (h : Writable m p n) :
    ∀ b off, p = .ptr b off → (m.blocks b).isSome = true := by
  obtain ⟨b, off, blk, hp, hb, _⟩ := h
  intro b' off' hp'; rw [hp] at hp'; cases hp'; rw [hb]; rfl

/-- The post's `msg` clause moves from the memory before `return` to `exitFn` (the message
blocks are global, the freed cells are stack blocks). -/
theorem ifpaW_msg_exit {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrameW ctx wb s.mem os) (h : IfPostMsg ctx s.mem) : IfPostMsg ctx s.exitFn := by
  intro msg0 h0 hpre
  obtain ⟨msg', hrd, hor⟩ := h msg0 h0 hpre
  refine ⟨msg', (readField?_congr_block _ (ifpW_exit_of_mIn hst hf (ifp_sb_some ctx))).trans hrd, ?_⟩
  rcases hor with h1 | ⟨mb, mblk, rfl, hb, hk, hp, hcs⟩
  · exact Or.inl h1
  · have hns : mb ∉ ctx.stkBlks := by
      intro hm
      obtain ⟨sblk, hsb, hsk⟩ := hf.stk_kind mb hm
      rw [hb] at hsb; cases hsb; rw [hk] at hsk; cases hsk
    have he : s.exitFn.blocks mb = s.mem.blocks mb := by
      rw [ifp_exit_blocks hst hf.stk_kind mb]; simp only [hns, ↓reduceIte]
    refine Or.inr ⟨mb, mblk, rfl, he.trans hb, hk, hp, ?_⟩
    obtain ⟨b1, off1, len, hp1, hlen⟩ := hcs
    cases hp1
    exact ⟨mb, 0, len, rfl, by rw [strlenAt_of_blocks_eq he]; exact hlen⟩

theorem ifpW_post_of {ctx : IfCtx} {wb : BlockId} {s : SymState} {os : OSState} {have_ left : Nat}
    {next put : Val} {r' : BitVec 32}
    {iw' : InflateWitness}
    (hst : s.stack = ctx.stkEnv) (hf : IfFrameW ctx wb s.mem os)
    (hstw : iw'.stBid = ctx.iw.stBid) (hww : iw'.win? = some wb) (hw0 : ctx.iw.win? = none)
    (hwbIn : ctx.mIn.blocks wb = none) (hwbm0 : (ctx.m0.blocks wb).isNone = true)
    (hwbe : wb ≠ ctx.os0.errnoBlk)
    (hwbk : ∀ blk, s.mem.blocks wb = some blk → blk.kind = .heap ∧ blk.perm = .rw)
    (hlt : left < ctx.availOut0)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm iw')
    (hmsg : IfMsgOk ctx s.mem) (hstr : IfMsgStr ctx s.mem)
    (hrni : readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "next_in" = some next)
    (hrai : readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "avail_in" = some have_)
    (hrno : readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "next_out" = some put)
    (hrao : readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "avail_out" = some left)
    (hib : IfInBuf ctx s.mem have_ next) (hob : IfOutBuf ctx s.mem left put)
    (hti : ∃ ti, readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "total_in" = some ti)
    (hto : ∃ to_, readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "total_out" = some to_)
    (hacc : StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
      StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm)
    (hhead : readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ left < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b)
    (hR1 : r'.toInt = 0 → have_ < ctx.availIn0 ∨ left < ctx.availOut0)
    (hR2 : ctx.flush.toInt = 0 → ctx.availIn0 > 0 → ctx.availOut0 > 0 →
      r'.toInt = 0 ∨ r'.toInt = 1 ∨ r'.toInt = 2 ∨ r'.toInt = -2 ∨ r'.toInt = -3 ∨ r'.toInt = -4)
    (hR3 : ctx.mode0 = 16180 → ctx.bits0 = 0 → r'.toInt = 1 → have_ < ctx.availIn0) :
    IfCallPostG ctx (.int .i32 r') s.exitFn os := by
  have hos : os = ctx.osIn := hf.os_eq
  have hwbIn' : (ctx.mIn.blocks wb).isNone = true := by rw [hwbIn]; rfl
  have hwbsb : wb ≠ ctx.sb := fun h => by
    have := ifp_sb_some ctx; rw [← h, hwbIn] at this; cases this
  have hwbown : wb ∉ ctx.iw.ownedList := by
    simp only [InflateWitness.ownedList, hw0, Option.toList, List.mem_cons, List.not_mem_nil,
      or_false]
    intro h; obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1; rw [← h, hwbIn] at hstb0; cases hstb0
  have hwbo : wb ∈ iw'.ownedList := by simp [InflateWitness.ownedList, hww]
  have hown : ∀ b ∈ ctx.iw.ownedList, b ∈ iw'.ownedList := by
    intro b hb
    simp only [InflateWitness.ownedList, hw0, Option.toList, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    subst hb; simp [InflateWitness.ownedList, hstw]
  subst hos
  have hsbS := ifp_sb_some ctx
  have hsbE : s.exitFn.blocks ctx.sb = s.mem.blocks ctx.sb := ifpW_exit_of_mIn hst hf hsbS
  have Fs : ∀ fld, readField? ctx.prog.tags s.exitFn ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld := fun _ => readField?_congr_block _ hsbE
  have Ns : ∀ fld, readNatField? ctx.prog.tags s.exitFn ctx.strm "z_stream_s" fld =
      readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld :=
    fun _ => readNatField?_congr_block _ hsbE
  obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1
  have hstE : s.exitFn.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid :=
    ifpW_exit_of_mIn hst hf (by rw [hstb0]; rfl)
  have hexIn : ∀ b, (ctx.mIn.blocks b).isSome = true → s.exitFn.blocks b = s.mem.blocks b :=
    fun b hb => ifpW_exit_of_mIn hst hf hb
  -- buffers
  obtain ⟨hinle, hineq, hinlt⟩ := ifp_in_clauses hib
  obtain ⟨houtle, houteq, houtlt⟩ := ifpW_out_clauses hob hf
  have hinlt' : have_ < ctx.availIn0 → ∃ ib ioff, ctx.nextIn0 = .ptr ib ioff ∧
      next = .ptr ib (Int64.ofInt (ioff.toInt + (ctx.availIn0 - have_))) ∧
      (have_ = 0 ∨ Readable s.exitFn next have_) := by
    intro hlt
    obtain ⟨ib, ioff, h0, h1, h2⟩ := hinlt hlt
    have hrdIn : Readable ctx.mIn ctx.nextIn0 ctx.availIn0 :=
      (ctx.hin_buf.resolve_left (by omega)).1
    have hib_some : (ctx.mIn.blocks ib).isSome = true := ifpaW_some_of_rd hrdIn ib ioff h0
    refine ⟨ib, ioff, h0, h1, ?_⟩
    rcases h2 with h | h
    · exact Or.inl h
    · refine Or.inr (ifpaW_rd h fun b off hp => ?_)
      rw [h1] at hp; cases hp; exact hexIn _ hib_some
  have houtlt' : left < ctx.availOut0 → ∃ ob ooff, ctx.nextOut0 = .ptr ob ooff ∧
      put = .ptr ob (Int64.ofInt (ooff.toInt + (ctx.availOut0 - left))) ∧
      Readable s.exitFn ctx.nextOut0 (ctx.availOut0 - left) ∧
      PreservesOutsideRange ctx.mIn s.exitFn ob ooff ctx.availOut0 ∧
      (left = 0 ∨ Writable s.exitFn put left) := by
    intro hlt
    obtain ⟨ob, ooff, h0, h1, h2, h3, h4⟩ := houtlt hlt
    have hwIn : Writable ctx.mIn ctx.nextOut0 ctx.availOut0 :=
      (ctx.out_writable (by omega)).1
    have hob_some : (ctx.mIn.blocks ob).isSome = true := ifpaW_some_of_wr hwIn ob ooff h0
    have he := hexIn _ hob_some
    refine ⟨ob, ooff, h0, h1, ifpaW_rd h2 fun b off hp => ?_, PreservesOutsideRange.congr1 h3 he, ?_⟩
    · rw [h0] at hp; cases hp; exact he
    · rcases h4 with h | h
      · exact Or.inl h
      · refine Or.inr (ifpaW_wr h fun b off hp => ?_)
        rw [h1] at hp; cases hp; exact he
  refine ⟨⟨⟨rfl, ifpW_libOk hst hf, ctx.strm, ctx.flush, r', rfl, rfl, Or.inr ?_⟩, ?_⟩,
    ifpW_msgFresh hst hf hstr.revC⟩
  · refine ⟨ctx.sb, ctx.soff, ctx.iw, iw', ctx.nextIn0, next, ctx.nextOut0, put,
      ctx.availIn0, have_, ctx.availOut0, left, rfl, ctx.hinv0,
      ifp_inv_exit hst hf.stk_kind hinv, ?_, ?_, ?_, ?_, hstw,
      Or.inr ⟨hlt, hw0, wb, hww, hwbIn', hwbsb, hwbm0, hwbe, hwbown⟩,
      ctx.hnin, ctx.hain, ctx.hnout, ctx.haout,
      (Fs _).trans hrni, (Ns _).trans hrai, (Fs _).trans hrno, (Ns _).trans hrao,
      hinle, houtle, hineq, hinlt', houteq, houtlt', hR1, hR2, ?_, ?_,
      ifpW_sb_range hst hf, ifpW_frame hst hf hown hwbo hout, ifpW_stack hst hf hout,
      ⟨ifpW_noLeak _ hst hf hwbo, fun hl _ => absurd hl (Nat.ne_of_lt hlt)⟩⟩
    · obtain ⟨ti, h⟩ := hti; exact ⟨ti, (Ns _).trans h⟩
    · obtain ⟨to_, h⟩ := hto; exact ⟨to_, (Ns _).trans h⟩
    · intro h0
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hacc h0
      refine ⟨⟨a, (Ns _).trans ha⟩, ⟨b, (Ns _).trans hb⟩, ⟨c, (Ns _).trans hc⟩, ⟨d, ?_⟩⟩
      unfold readIntField? at hd ⊢
      rw [Fs]; exact hd
    · rw [hstw, readField?_congr_block _ hstE]; exact hhead
    · intro hm hb hr
      rw [ctx.hmode0] at hm
      rw [ctx.hbits0] at hb
      exact hR3 (Option.some.inj hm) (Option.some.inj hb) hr
    · exact ifpaW_msg_exit hst hf (ifmW_post_msg hf hmsg hstr)
  · refine ⟨ctx.strm, [], ifPostMb ctx left, fun b => b = wb, rfl,
      ifpW_localEffect hst hf (fun w h => by rw [hw0] at h; cases h) hout hwbk,
      fun h => by simp [IfCtx.strm] at h, ?_, fun h0 => (hf.errno_rd h0).congr (hexIn _ (by obtain ⟨eblk, heb, _⟩ := ctx.hlib0.2.2.errnoValid; rw [heb]; rfl))⟩
    intro sb soff iw nextOut availOut availOut' hp hiw hno hao hao'
    have hp' : Val.ptr ctx.sb ctx.soff = .ptr sb soff := hp
    cases hp'
    have hiweq : iw = ctx.iw := InflateStateInv.wit_eq hiw ctx.hinv0
    subst hiweq
    have e1 : some ctx.nextOut0 = some nextOut :=
      (ctx.hnout : readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "next_out" = _).symm.trans hno
    have e2 : some ctx.availOut0 = some availOut :=
      (ctx.haout : readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "avail_out" = _).symm.trans hao
    have e3 : some left = some availOut' := hrao.symm.trans ((Ns _).symm.trans hao')
    cases e1; cases e2; cases e3
    refine ⟨fun b hb => ?_, fun b h => by
      subst h
      exact ⟨hwbIn', hwbm0, hwbe, hwbsb, hwbown, iw', ifp_inv_exit hst hf.stk_kind hinv, hww⟩⟩
    rcases hb with h | h
    · exact absurd h (touchesBlock_nil b)
    rcases h with rfl | ho | h3 | hhd
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ho)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (ifp_head_allowed hhd)))



end Zlib.Proof.InflateMain
