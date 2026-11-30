import Zlib.Proof.Inflate.Main.PostAsm
import Zlib.Proof.Inflate.Main.Return

/-!
# `Zlib.Proof.InflateMainPostMem` — frame through `updatewindow` and the `Z_MEM_ERROR` return

* `IfFrame.step_owned_local`: `IfFrame` survives a callee effect that only rewrites owned blocks
  (whole-block, metadata kept) and allocates nothing (the `updatewindow` failure path);
* `ifp_upd_fail_noalloc`: on the failure path (`r = 1`) `updatewindow` allocates nothing;
* `ifp_mem_post`: `IfCallPostG ctx (-4)` (`hmem`) from `ifp_post_of`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifpm_meta {m m' : Mem} {os : OSState} {mb alloced : BlockId → Prop}
    (heff : LocalEffect m m' os os [] mb alloced (fun _ => False)) {b : BlockId}
    (hs : (m.blocks b).isSome = true) : PreservesBlockMeta m m' b := by
  intro blk hb
  by_cases hm : mb b
  · obtain ⟨blk', hb', ⟨h1, h2, h3, h4, h5⟩, _⟩ := heff.2.2.2.1 b blk hb (Or.inr hm) id
    exact ⟨blk', hb', h1, h2, h3, h4, h5⟩
  · exact PreservesBlockMeta.of_blocks_eq (heff.2.2.1 b hs (touchesBlock_nil b) hm id) blk hb

theorem IfFrame.step_owned_local {ctx : IfCtx} {m m' : Mem} {os : OSState}
    {mb alloced : BlockId → Prop} (hf : IfFrame ctx m os)
    (heff : LocalEffect m m' os os [] mb alloced (fun _ => False))
    (hmb : ∀ b, mb b → b ∈ ctx.iw.ownedList) (hal : ∀ b, ¬ alloced b)
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os) :
    IfFrame ctx m' os := by
  have hown_in : ∀ b, b ∈ ctx.iw.ownedList → (ctx.mIn.blocks b).isSome = true := by
    intro b hb; obtain ⟨blk, h, _⟩ := ctx.hinv0.owned_heap b hb; rw [h]; rfl
  have hsome : ∀ b, (ctx.mIn.blocks b).isSome = true → ¬ ctx.MayWrite b → (m.blocks b).isSome = true := by
    intro b hb hn; rw [hf.pres_other b hb hn]; exact hb
  have hun : ∀ b, (m.blocks b).isSome = true → b ∉ ctx.iw.ownedList → m'.blocks b = m.blocks b :=
    fun b hs hn => heff.2.2.1 b hs (touchesBlock_nil b) (fun h => hn (hmb b h)) id
  have hsome_meta : ∀ b, PreservesBlockMeta ctx.mIn m b → (ctx.mIn.blocks b).isSome = true →
      (m.blocks b).isSome = true := by
    intro b hp hb
    rcases Option.isSome_iff_exists.mp hb with ⟨blk, hblk⟩
    obtain ⟨blk', hb', _⟩ := hp blk hblk; rw [hb']; rfl
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj
  refine ⟨hlib', Nat.le_trans hf.next_le heff.1, hf.os_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h0 => (hf.errno_rd h0).congr (hun _ hf.errno_some (fun h => hf.owned_ne_errno h rfl))⟩
  · intro x hx hnw
    have hno : x ∉ ctx.iw.ownedList := fun h => hnw (Or.inr (Or.inl h))
    exact (hun x (hsome x hx hnw) hno).trans (hf.pres_other x hx hnw)
  · exact PreservesOutsideRange.congr1 hf.sb_range
      (hun _ (hsome_meta _ hf.sb_range.1 (by rw [hsb0]; rfl)) ctx.hsb_not_own)
  · exact hf.st_meta.trans (ifpm_meta heff (hsome_meta _ hf.st_meta (hown_in _ ctx.st_mem_owned)))
  · intro ob oo hpos hno
    obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, hdisj⟩ := ctx.out_writable hpos
    rw [hno] at hptr; cases hptr
    have hne : ob ∉ ctx.iw.ownedList := fun h => hdisj ob (by simp [hno, PtrBlock]) (Or.inl h)
    exact PreservesOutsideRange.congr1 (hf.out_range ob oo hpos hno)
      (hun _ (hsome_meta _ (hf.out_range ob oo hpos hno).1 (by rw [hwb]; rfl)) hne)
  · intro x blk hnone hs
    cases hmx : m.blocks x with
    | none =>
      rcases (heff.2.2.2.2.2 x blk hmx hs).2.2 with h | ⟨h, _⟩
      · exact Or.inr h
      · exact absurd h (hal x)
    | some _ =>
      have hno : x ∉ ctx.iw.ownedList := fun h => by
        have := hown_in x h; rw [hnone] at this; cases this
      rw [hun x (by rw [hmx]; rfl) hno, hmx] at hs; cases hs
      exact hf.new_ok x blk hnone hmx
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    have hno : x ∉ ctx.iw.ownedList := fun h => ctx.not_stk_of_mIn (hown_in x h) hx
    exact ⟨sblk, (hun x (by rw [hsblk]; rfl) hno).trans hsblk, hsk⟩
  · intro x hx
    obtain ⟨⟨_, hm0, _⟩, _⟩ := ctx.hheadBlks x hx
    exact (hf.head_meta x hx).trans
      (ifpm_meta heff (hsome_meta _ (hf.head_meta x hx) (by rw [hm0]; rfl)))
  · intro x hnone hs
    cases hmx : m.blocks x with
    | none =>
      rcases Option.isSome_iff_exists.mp hs with ⟨blk, hb⟩
      exact Nat.le_trans hf.next_le (heff.2.2.2.2.2 x blk hmx hb).1
    | some _ => exact hf.new_ge x hnone (by rw [hmx]; rfl)

/-- On `updatewindow`'s failure path (`r = 1`, witness unchanged) nothing is allocated. -/
theorem ifp_upd_fail_noalloc {tags : TypeEnv} {gEnv : Env} {m m' m0 : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {iw : InflateWitness} {alloced : BlockId → Prop}
    (hinv : InflateStateInv tags gEnv m (.ptr sb soff) iw)
    (hinv' : InflateStateInv tags gEnv m' (.ptr sb soff) iw)
    (hal : ∀ b, alloced b →
      (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk ∧
      b ≠ sb ∧ b ∉ iw.ownedList ∧
      ∃ iw', InflateStateInv tags gEnv m' (.ptr sb soff) iw' ∧ iw'.win? = some b) :
    ∀ b, ¬ alloced b := by
  intro b hb
  obtain ⟨_, _, _, _, hno, iw', hinv2, hw⟩ := hal b hb
  have he : iw' = iw := InflateStateInv.wit_eq hinv2 hinv'
  subst he
  exact hno (by simp [InflateWitness.ownedList, hw])

/-- B3: with no output produced and an empty entry window, the `updatewindow` call condition is
false. -/
theorem ifws_noWin {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {m : Mem} (hc : IfCore ctx rv sf sv s) (hwc : IfWinCond ctx rv sf) (hlf : IfLeaveFacts ctx rv sf m)
    (hl : rv.left = ctx.availOut0)
    (hw0 : readNatField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0) :
    False := by
  have e : ctx.wsize0 = 0 := by
    have h := ctx.hwsize0; rw [hw0] at h; injection h with h; exact h.symm
  have hws : sf.wsize = 0 := BitVec.eq_of_toNat_eq (by rw [hlf.2.1, e]; rfl)
  have hlo := hc.left_le
  have hou := hc.out_le
  rcases hwc with h | ⟨h, _⟩
  · exact h hws
  · exact h (by omega)

/-- `hmem`: `return Z_MEM_ERROR` after a failed `updatewindow` and `state->mode = MEM`.
Remaining inputs: the restored `strm` reads (`hrni`..`hrao`, from `IfRestored`), `hstr` (G29b),
`hti` / `hto` (`IfTotals`), `hacc`, `hhead` (G32: `FrozenUpdatewindowPost` lets `updatewindow`
rewrite the whole state block, so `state->head` is not known to survive), `hout` (G31). -/
theorem ifp_mem_post {ctx : IfCtx} {s : SymState} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {r : BitVec 32} {m' m3 : Mem} {os' : OSState}
    (hc : IfCore ctx rv sf sv s)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (hmsg : IfMsgOk ctx s.mem)
    (hupd : FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv)
      (.int .i32 r) m' os')
    (hr : r ≠ 0) (hmut : MemMutRange m' m3 ctx.iw.stBid 8 (8 + 4))
    (hmode : readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16210)
    (hrni : readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "next_in" = some rv.next)
    (hrai : readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "avail_in" = some rv.have_)
    (hrno : readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "next_out" = some rv.put)
    (hrao : readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "avail_out" = some rv.left)
    (hstr : IfMsgStr ctx m3)
    (hti : ∃ ti, readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "total_in" = some ti)
    (hto : ∃ to_, readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "total_out" = some to_)
    (hacc : StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
      StreamAccumulatorsInit ctx.prog.tags m3 ctx.strm)
    (hhead : readField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
      m3.blocks b = ctx.mIn.blocks b)
    (hws3 : rv.left = ctx.availOut0 →
      readNatField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0 →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0) :
    IfCallPostG ctx (.int .i32 (BitVec.ofInt 32 (-((4 : Nat) : Int))))
      ({ s with mem := m3, os := os' } : SymState).exitFn os' := by
  obtain ⟨⟨hos', hlib', strmPtr, sb1, soff1, endPtr, copy, iw1, r1, hargs, hsp, hiw1, hret1, _,
    hcase⟩, sb2, soff2, iw2, mb, alloced, hhd2, hiw2, heff, hmb, hal⟩ := hupd
  have hsp1 : strmPtr = ctx.strm := by
    simp only [ifUpdArgs, List.cons.injEq] at hargs; exact hargs.1.symm
  subst hsp1
  have h2 : Val.ptr ctx.sb ctx.soff = .ptr sb2 soff2 := by
    simpa [ifUpdArgs, IfCtx.strm] using hhd2
  cases h2
  have e2 : iw2 = ctx.iw := InflateStateInv.wit_eq hiw2 hinv
  have e1 : iw1 = ctx.iw := InflateStateInv.wit_eq hiw1 hinv
  subst e1 e2
  obtain ⟨mb, heff, hmb⟩ := ifuw_coarse heff hmb
  have hr1 : r1 = r := by cases hret1; rfl
  subst hr1
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw := by
    rcases hcase with ⟨h0, _⟩ | ⟨_, h, _⟩
    · exact absurd (BitVec.eq_of_toInt_eq (by rw [h0]; rfl)) hr
    · exact h
  subst hos'
  have hnoal := ifp_upd_fail_noalloc hinv hinv' hal
  have hf' : IfFrame ctx m' s.os := hc.frame.step_owned_local heff hmb hnoal hlib'
  obtain ⟨stblk', hstb', _⟩ := hinv'.1
  have hf3 : IfFrame ctx m3 s.os :=
    hf'.step_memMutRange (herr := (fun he => absurd he hf'.st_ne_errno)) hmut (by rw [hstb']; rfl) (Or.inr (Or.inl rfl))
  have hinv3 : InflateStateInv ctx.prog.tags ctx.gEnv m3 ctx.strm ctx.iw :=
    InflateStateInv.of_mode hinv' hmut 16210 hmode ⟨by decide, by decide⟩ (by decide)
      (fun _ _ h => absurd h.2 (by decide))
  have hsb_s : (s.mem.blocks ctx.sb).isSome = true := by
    obtain ⟨sblk, hsb, _⟩ := hc.strm_bounds; rw [hsb]; rfl
  have hsb1 : m'.blocks ctx.sb = s.mem.blocks ctx.sb :=
    heff.2.2.1 _ hsb_s (touchesBlock_nil _) (fun h => ctx.hsb_not_own (hmb _ h)) id
  have hsb3 : m3.blocks ctx.sb = s.mem.blocks ctx.sb := (hmut.2.1 _ ctx.sb_ne_st).trans hsb1
  have hnown : ∀ b blk, s.mem.blocks b = some blk → blk.kind ≠ .heap → m'.blocks b = s.mem.blocks b := by
    intro b blk hb hk
    refine heff.2.2.1 b (by rw [hb]; rfl) (touchesBlock_nil _) (fun h => ?_) id
    obtain ⟨blk', hb', hk', _⟩ := hinv.owned_heap b (hmb b h)
    rw [hb] at hb'; cases hb'; exact hk hk'
  have hglob : ∀ b blk, s.mem.blocks b = some blk → blk.kind = .global →
      m3.blocks b = s.mem.blocks b := by
    intro b blk hb hk
    have hne : b ≠ ctx.iw.stBid := by
      intro he; subst he
      obtain ⟨stblk, hstb, hstk, _⟩ := hinv.1
      rw [hb] at hstb; cases hstb; rw [hk] at hstk; cases hstk
    exact (hmut.2.1 b hne).trans (hnown b blk hb (by rw [hk]; decide))
  have hmsg3 : IfMsgOk ctx m3 := IfMsgOk.of_pres hmsg hsb3 hglob
  have hforeign : ∀ b, ctx.Foreign b → (s.mem.blocks b).isSome = true → m3.blocks b = s.mem.blocks b := by
    intro b hfb hs
    have hne : b ≠ ctx.iw.stBid := fun h => hfb.1 (h ▸ ctx.st_mem_owned)
    exact (hmut.2.1 b hne).trans
      (heff.2.2.1 b hs (touchesBlock_nil _) (fun h => hfb.1 (hmb b h)) id)
  have Fs : ∀ fld, readField? ctx.prog.tags m3 ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld := fun _ => readField?_congr_block _ hsb3
  have Ns : ∀ fld, readNatField? ctx.prog.tags m3 ctx.strm "z_stream_s" fld =
      readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld :=
    fun _ => readNatField?_congr_block _ hsb3
  have hst3 : ({ s with mem := m3, os := s.os } : SymState).stack = ctx.stkEnv := hc.stack_eq
  have hwin : ∀ wb, ctx.iw.win? = some wb → PreservesBlockMeta ctx.mIn m3 wb := by
    intro wb hw
    have hwo : wb ∈ ctx.iw.ownedList := by simp [InflateWitness.ownedList, hw]
    obtain ⟨wblk, hwb, _⟩ := ctx.hinv0.owned_heap wb hwo
    intro blk0 hb0
    rw [hwb] at hb0; cases hb0
    have h1 := hc.base.win_blk wb hw
    have hsw : s.mem.blocks wb = ctx.mIn.blocks wb := h1.2
    have hne : wb ≠ ctx.iw.stBid := hc.base.win_ne wb hw
    have hmeta1 := ifpm_meta heff (by rw [hsw, hwb]; rfl) (b := wb)
    obtain ⟨blk1, hb1, a1, a2, a3, a4, a5⟩ := hmeta1 wblk (by rw [hsw, hwb])
    exact ⟨blk1, (hmut.2.1 wb hne).trans hb1, a1, a2, a3, a4, a5⟩
  refine ifp_post_of (s := { s with mem := m3, os := s.os }) hst3 hf3 hinv3 hmsg3 hstr
    ((Fs _).trans hrni) ((Ns _).trans hrai) ((Fs _).trans hrno) ((Ns _).trans hrao)
    (IfInBuf.congr hc.in_buf hforeign) (IfOutBuf.congr hc.out_buf hforeign)
    (by obtain ⟨ti, h⟩ := hti; exact ⟨ti, (Ns _).trans h⟩)
    (by obtain ⟨to_, h⟩ := hto; exact ⟨to_, (Ns _).trans h⟩)
    hacc hhead hwin hout (fun h => absurd h (by decide)) (fun _ _ _ => by decide)
    (fun _ _ h => absurd h (by decide)) hws3

/-- The `strm` reads after `RESTORE()` in `readField?` form (`hrni`..`hrao` of `ifp_post_of`). -/
theorem ifp_restored_reads {ctx : IfCtx} {rv : IfRegs} {m : Mem} (hr : IfRestored ctx rv m)
    (hh : rv.have_ < 2 ^ 32) (hl : rv.left < 2 ^ 32) :
    readField? ctx.prog.tags m ctx.strm "z_stream_s" "next_in" = some rv.next ∧
    readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "avail_in" = some rv.have_ ∧
    readField? ctx.prog.tags m ctx.strm "z_stream_s" "next_out" = some rv.put ∧
    readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "avail_out" = some rv.left := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readField?_strm_eq]; exact h3
  · unfold readNatField?; rw [readField?_strm_eq]; erw [h4]
    simp only [IntKind.signed]; simp
    erw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hh
  · rw [readField?_strm_eq]; exact h1
  · unfold readNatField?; rw [readField?_strm_eq]; erw [h2]
    simp only [IntKind.signed]; simp
    erw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hl

/-- `IfTotals` in `readNatField?` form. -/
theorem ifp_totals_reads {ctx : IfCtx} {m : Mem} (h : IfTotals ctx m) :
    (∃ ti, readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "total_out" = some to_) := by
  obtain ⟨⟨ti, hti⟩, ⟨to_, hto⟩, _⟩ := h
  refine ⟨⟨ti.toNat, ?_⟩, ⟨to_.toNat, ?_⟩⟩
  · unfold readNatField?; rw [readField?_strm_eq]; erw [hti]; simp only [IntKind.signed]; simp
  · unfold readNatField?; rw [readField?_strm_eq]; erw [hto]; simp only [IntKind.signed]; simp

/-- The `hmem` input of `if_leave_tail_ofG` / `if_main_tail_epi` for an `IfRetKG` continuation,
from the per-state gaps (G29b `IfMsgStr`, `hacc`, G32 `head`, G31 output block). -/
theorem ifp_hmem {ctx : IfCtx} {kp : ContPost} (hR : IfRetKG ctx kp)
    (hgap : ∀ s rv sf sv (r : BitVec 32) m' os' m3, IfCore ctx rv (restoreFields rv sf) sv s →
      IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 → MemMutRange m' m3 ctx.iw.stBid 8 (8 + 4) →
      IfMsgStr ctx m3 ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags m3 ctx.strm) ∧
      readField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        m3.blocks b = ctx.mIn.blocks b)) :
    ∀ s rv sf sv (r : BitVec 32) m' os' m3, IfCore ctx rv (restoreFields rv sf) sv s →
      IfWinCond ctx rv (restoreFields rv sf) →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 → MemMutRange m' m3 ctx.iw.stBid 8 (8 + 4) →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16210 →
      kp.onReturn (.int .i32 (BitVec.ofInt 32 (-((4 : Nat) : Int))))
        ({ s with mem := m3, os := os' } : SymState).exitFn os' := by
  intro s rv sf sv r m' os' m3 hc hwc hinv hmsg hres hlf hupd hr hmut hmode
  obtain ⟨hstr, hacc, hhead, hout⟩ := hgap s rv sf sv r m' os' m3 hc hlf hinv hupd hr hmut
  have hh : rv.have_ < 2 ^ 32 := Nat.lt_of_le_of_lt hc.in_buf.1 hc.in_lt
  have hl : rv.left < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hc.left_le hc.out_le) hc.out_lt
  obtain ⟨h1, h2, h3, h4⟩ := ifp_restored_reads hres hh hl
  obtain ⟨hti, hto⟩ := ifp_totals_reads hlf.2.2
  exact hR _ _ _ (ifp_mem_post hc hinv hmsg hupd hr hmut hmode h1 h2 h3 h4 hstr hti hto hacc hhead hout
    (fun hl hw0 => (ifws_noWin hc hwc hlf hl hw0).elim))

end Zlib.Proof.InflateMain
