import Zlib.Proof.Inflate.Main.Stored
import Zlib.Proof.Deflate.WinHelpers

/-!
# `Zlib.Proof.InflateMainCopyBuf` — output-buffer writes and buffer advances (COPY)

* `IfOutBuf.step_mut`, `IfOutBuf.advance`, `IfOutBuf.put_bounds`; `IfInBuf.advance`,
  `IfInBuf.next_bounds`.
* `IfCore.step_out_mut`: a write into the output buffer after the written prefix keeps `IfCore`.
* `InflateStateInv.step_out`, `IfMsgOk.step_out`: the other loop facts survive such writes.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem IfInBuf.congr_in' {ctx : IfCtx} {m m' : Mem} {h : Nat} {nx : Val}
    (hib : IfInBuf ctx m h nx)
    (heq : 0 < ctx.availIn0 → ∀ b, PtrBlock ctx.nextIn0 = some b → m'.blocks b = m.blocks b) :
    IfInBuf ctx m' h nx := by
  refine ⟨hib.1, ?_, hib.2.2⟩
  rcases hib.2.1 with h0 | ⟨b, off, blk, hnx, hb, hin, hcon⟩
  · exact Or.inl h0
  · by_cases hz : h = 0
    · exact Or.inl hz
    have hpos : 0 < ctx.availIn0 := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hz) hib.1
    have hpb0 : PtrBlock ctx.nextIn0 = some b := by
      rcases hib.2.2 with ⟨_, hnx'⟩ | ⟨ib, io, hn0, _, _, hnx'⟩
      · rw [← hnx', hnx]; rfl
      · rw [hnx] at hnx'; injection hnx' with h1; rw [hn0, h1]; rfl
    exact Or.inr ⟨b, off, blk, hnx, (heq hpos b hpb0).trans hb, hin, hcon⟩

/-- Facts about the output pointer when `0 < left`. -/
theorem IfOutBuf.put_bounds {ctx : IfCtx} {m : Mem} {left : Nat} {put : Val}
    (hob : IfOutBuf ctx m left put) (hpos : 0 < left) :
    ∃ ob oo po blk, ctx.nextOut0 = .ptr ob oo ∧ put = .ptr ob po ∧ m.blocks ob = some blk ∧
      blk.perm = .rw ∧ 0 ≤ oo.toInt ∧ oo.toInt.toNat + ctx.availOut0 ≤ blk.size ∧
      po.toInt = oo.toInt + ((ctx.availOut0 - left : Nat) : Int) ∧
      0 ≤ po.toInt ∧ po.toInt.toNat + left ≤ blk.size := by
  obtain ⟨hle, hrel, hwr, _⟩ := hob
  have hA : 0 < ctx.availOut0 := by omega
  rcases hwr with h0 | ⟨ob, oo, blk, hno, hb, hperm, hin⟩
  · omega
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  have hlt := blk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  rcases hrel with ⟨hl, hp⟩ | ⟨ob', oo', hno', hp⟩
  · subst hl
    refine ⟨ob, oo, oo, blk, hno, by rw [hp, hno], hb, hperm, h0, hsz, by simp, h0, by omega⟩
  · rw [hno] at hno'; injection hno' with e1 e2; subst e1 e2
    have hti : (Int64.ofInt (oo.toInt + ((ctx.availOut0 - left : Nat) : Int))).toInt =
        oo.toInt + ((ctx.availOut0 - left : Nat) : Int) := int64_ofInt_toInt (by omega) (by omega)
    refine ⟨ob, oo, _, blk, hno, hp, hb, hperm, h0, hsz, hti, by rw [hti]; omega, by rw [hti]; omega⟩

/-- A write into the output block at or after the written prefix keeps `IfOutBuf`. -/
theorem IfOutBuf.step_mut {ctx : IfCtx} {m m' : Mem} {left : Nat} {put : Val}
    {ob : BlockId} {oo : Int64} {lo hi : Nat}
    (hob : IfOutBuf ctx m left put) (hmut : MemMutRange m m' ob lo hi)
    (hno : ctx.nextOut0 = .ptr ob oo) (hlo : oo.toInt.toNat + (ctx.availOut0 - left) ≤ lo) :
    IfOutBuf ctx m' left put := by
  obtain ⟨hle, hrel, hwr, hrd⟩ := hob
  refine ⟨hle, hrel, ?_, ?_⟩
  · rcases hwr with h0 | ⟨b, off, blk, hp, hb, hperm, hin⟩
    · exact Or.inl h0
    · rw [hno] at hp; injection hp with e1 e2; subst e1 e2
      obtain ⟨blk2, hb2, hmeta, _⟩ := hmut.2.2 blk hb
      refine Or.inr ⟨ob, oo, blk2, hno, hb2, hmeta.2.2.1.trans hperm, ?_⟩
      rw [inBounds_iff] at hin ⊢; rw [hmeta.1]; exact hin
  · rcases hrd with h0 | ⟨b, off, blk, hp, hb, hin, hcon⟩
    · exact Or.inl h0
    · rw [hno] at hp; injection hp with e1 e2; subst e1 e2
      obtain ⟨blk2, hb2, hmeta, hby⟩ := hmut.2.2 blk hb
      refine Or.inr ⟨ob, oo, blk2, hno, hb2, ?_, fun i hi => ?_⟩
      · rw [inBounds_iff] at hin ⊢; rw [hmeta.1]; exact hin
      · rw [hby _ (Or.inl (by omega))]; exact hcon i hi

/-- After `c` bytes at `put` became readable: `left -= c; put += c;`. -/
theorem IfOutBuf.advance {ctx : IfCtx} {m : Mem} {left c : Nat} {put : Val}
    {ob : BlockId} {po : Int64}
    (hob : IfOutBuf ctx m left put) (hput : put = .ptr ob po) (hle : c ≤ left) (hpos : 0 < left)
    (hrd : Readable m put c) :
    IfOutBuf ctx m (left - c) (.ptr ob (Int64.ofInt (po.toInt + c))) := by
  obtain ⟨ob', oo, po', blk, hno, hput', hb, hperm, h0, hsz, hpo, hpo0, hpob⟩ := hob.put_bounds hpos
  rw [hput] at hput'; injection hput' with e1 e2; subst e1 e2
  obtain ⟨hle0, _, hwr, hrd0⟩ := hob
  refine ⟨by omega, Or.inr ⟨ob, oo, hno, ?_⟩, hwr, Or.inr ?_⟩
  · have key : ∀ (a i0 : Int) (A H C : Nat), C ≤ H → H ≤ A → a = i0 + ((A - H : Nat) : Int) →
        a + (C : Int) = i0 + ((A - (H - C) : Nat) : Int) := by intros; omega
    rw [key _ _ _ _ _ hle hle0 hpo]
  · rcases hrd with ⟨b, off, blk', hp, hb', _, hcon⟩
    rw [hput] at hp; injection hp with e1 e2; subst e1 e2
    rw [hb] at hb'; cases hb'
    refine ⟨ob, oo, blk, hno, hb, inBounds_iff.mpr ⟨h0, by omega⟩, fun i hi => ?_⟩
    by_cases hi' : i < ctx.availOut0 - left
    · rcases hrd0 with hz | ⟨b2, off2, blk2, hp2, hb2, _, hcon2⟩
      · omega
      · rw [hno] at hp2; injection hp2 with e1 e2; subst e1 e2
        rw [hb] at hb2; cases hb2
        exact hcon2 i hi'
    · have := hcon (i - (ctx.availOut0 - left)) (by omega)
      have hidx : po.toInt.toNat + (i - (ctx.availOut0 - left)) = oo.toInt.toNat + i := by omega
      rw [hidx] at this; exact this

/-- Facts about the input pointer when `0 < have`. -/
theorem IfInBuf.next_bounds {ctx : IfCtx} {m : Mem} {h : Nat} {nx : Val}
    (hib : IfInBuf ctx m h nx) (hpos : 0 < h) :
    ∃ ib io blk, nx = .ptr ib io ∧ m.blocks ib = some blk ∧ 0 ≤ io.toInt ∧
      io.toInt.toNat + h ≤ blk.size ∧ Readable m nx h := by
  rcases hib.2.1 with h0 | hr
  · omega
  · have hr' := hr
    obtain ⟨ib, io, blk, hp, hb, hin, _⟩ := hr'
    obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
    exact ⟨ib, io, blk, hp, hb, h0, hsz, hr⟩

/-- `have -= c; next += c;` -/
theorem IfInBuf.advance {ctx : IfCtx} {m : Mem} {h c : Nat} {ib : BlockId} {io : Int64}
    (hib : IfInBuf ctx m h (.ptr ib io)) (hle : c ≤ h) (hpos : 0 < h) :
    IfInBuf ctx m (h - c) (.ptr ib (Int64.ofInt (io.toInt + c))) := by
  obtain ⟨hle0, hrd, hrel⟩ := hib
  have hA : 0 < ctx.availIn0 := by omega
  obtain ⟨⟨ib0, io0, iblk0, hp0, hb0, hin0, _⟩, _⟩ := ctx.hin_buf.resolve_left (by omega)
  obtain ⟨h00, hsz0⟩ := inBounds_iff.mp hin0
  have hlt0 := iblk0.sizeLt
  rw [ptrDiffLimit_val] at hlt0
  have hio : ib0 = ib ∧ io.toInt = io0.toInt + ((ctx.availIn0 - h : Nat) : Int) := by
    rcases hrel with ⟨hh, hn⟩ | ⟨ib', io', hn0, _, _, hn⟩
    · rw [hp0] at hn; injection hn with e1 e2; subst e1 e2; exact ⟨rfl, by omega⟩
    · rw [hp0] at hn0; injection hn0 with e1 e2; subst e1 e2
      injection hn with e1 e2; subst e1 e2
      exact ⟨rfl, int64_ofInt_toInt (by omega) (by omega)⟩
  obtain ⟨rfl, hio⟩ := hio
  refine ⟨by omega, ?_, Or.inr ⟨ib0, io0, hp0, h00, by omega, ?_⟩⟩
  · by_cases hz : h - c = 0
    · exact Or.inl hz
    · rcases hrd with h0 | hr
      · omega
      · exact Or.inr (Zlib.Proof.readable_advance hr hle rfl)
  · have key : ∀ (a i0 : Int) (A H C : Nat), C ≤ H → H ≤ A → a = i0 + ((A - H : Nat) : Int) →
        a + (C : Int) = i0 + ((A - (H - C) : Nat) : Int) := by intros; omega
    rw [key _ _ _ _ _ hle hle0 hio]

/-- A write into the output block after the written prefix keeps `IfCore`. -/
theorem IfCore.step_out_mut {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} {ob : BlockId} {oo : Int64} {lo hi : Nat}
    (hc : IfCore ctx rv sf sv s) (hmut : MemMutRange s.mem m' ob lo hi)
    (hno : ctx.nextOut0 = .ptr ob oo) (hpos : 0 < ctx.availOut0)
    (hlo : oo.toInt.toNat + (ctx.availOut0 - rv.left) ≤ lo) (hhi : hi ≤ oo.toInt.toNat + ctx.availOut0)
    (hsome : (s.mem.blocks ob).isSome = true)
    (herr : ob = s.os.errnoBlk → BytesConcAt m' ob lo hi) :
    IfCore ctx rv sf sv { s with mem := m' } := by
  have hpb : PtrBlock ctx.nextOut0 = some ob := by rw [hno]; rfl
  obtain ⟨hne_own, hne_sb, hnstk⟩ := ctx.out_foreign hpos ob hpb
  obtain ⟨⟨_, _, wblk, hptr, _, _, hwin⟩, _⟩ := ctx.out_writable hpos
  rw [hno] at hptr; injection hptr with e1 e2; subst e1 e2
  obtain ⟨hoo0, _⟩ := inBounds_iff.mp hwin
  have hne_st : ctx.iw.stBid ≠ ob := fun h => hne_own (h ▸ ctx.st_mem_owned)
  have hsb : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hmut.2.1 _ (fun h => hne_sb h.symm)
  have hst : m'.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid := hmut.2.1 _ hne_st
  have hstk : ∀ b ∈ ctx.stkBlks, m'.blocks b = s.mem.blocks b :=
    fun b hb' => hmut.2.1 b (fun h => hnstk (h ▸ hb'))
  have hbase : IfBase ctx m' :=
    { st_meta := hc.base.st_meta.congr hst
      win_ne := hc.base.win_ne
      s_state := (readField?_congr_block _ hsb).trans hc.base.s_state
      s_zalloc := (readField?_congr_block _ hsb).trans hc.base.s_zalloc
      s_zfree := (readField?_congr_block _ hsb).trans hc.base.s_zfree
      s_opaque := by
        obtain ⟨op, hop, hop'⟩ := hc.base.s_opaque
        exact ⟨op, (readField?_congr_block _ hsb).trans hop, hop'⟩
      win_blk := fun wb hw => by
        have hne : wb ≠ ob := fun h => hne_own (h ▸ by simp [InflateWitness.ownedList, hw])
        exact ⟨(hc.base.win_blk wb hw).1, (hmut.2.1 wb hne).trans (hc.base.win_blk wb hw).2⟩ }
  have hin_buf' : IfInBuf ctx m' rv.have_ rv.next := by
    refine ⟨hc.in_buf.1, ?_, hc.in_buf.2.2⟩
    rcases hc.in_buf.2.1 with h0 | hr
    · exact Or.inl h0
    · by_cases hz : rv.have_ = 0
      · exact Or.inl hz
      · have hA : 0 < ctx.availIn0 := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hz) hc.in_buf.1
        rcases hr with ⟨b, off, blk, hnx, hb, hin, hcon⟩
        have hin0 := inBounds_iff.mp hin
        have hrel0 : b = b ∧ ∃ io0, ctx.nextIn0 = .ptr b io0 ∧ 0 ≤ io0.toInt ∧
            io0.toInt ≤ off.toInt ∧ off.toInt + rv.have_ ≤ io0.toInt + ctx.availIn0 := by
          rcases hc.in_buf.2.2 with ⟨hh, hnx'⟩ | ⟨ib0, io0, hn0, hio0, hle0, hnx'⟩
          · refine ⟨rfl, off, by rw [← hnx', hnx], hin0.1, Int.le_refl _, by omega⟩
          · rw [hnx] at hnx'; injection hnx' with e1 e2; subst e1
            obtain ⟨⟨_, _, iblk0, hp0, _, hin_i0, _⟩, _⟩ := ctx.hin_buf.resolve_left (by omega)
            rw [hn0] at hp0; injection hp0 with e1 e3; subst e1 e3
            have hsz0 := (inBounds_iff.mp hin_i0).2
            have hlt0 := iblk0.sizeLt; rw [ptrDiffLimit_val] at hlt0
            have hle_i := hc.in_buf.1
            have hti : off.toInt = io0.toInt + ((ctx.availIn0 - rv.have_ : Nat) : Int) := by
              rw [e2]; exact int64_ofInt_toInt (by omega) (by omega)
            exact ⟨rfl, io0, hn0, hio0, by omega, by omega⟩
        obtain ⟨_, io0, hn0, hio0, hlo_i, hhi_i⟩ := hrel0
        have hsep_cur : SeparatedSlices (.ptr b off) rv.have_ (.ptr ob oo) ctx.availOut0 := by
          have h0 := ctx.hio_disj; rw [hn0, hno] at h0
          exact separatedSlices_subranges' h0 hlo_i hhi_i (Int.le_refl _) (Int.le_refl _)
        have hdisj_mut : b ≠ ob ∨ rv.have_ = 0 ∨ off.toInt.toNat + rv.have_ ≤ lo ∨ hi ≤ off.toInt.toNat := by
          rcases hsep_cur with h1 | h2 | hne | h12 | h21
          · exact Or.inr (Or.inl h1)
          · omega
          · exact Or.inl hne
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
        exact Or.inr (by
          rw [hnx]
          exact readable_of_memMutRange_separated ⟨b, off, blk, rfl, hb, hin, hcon⟩ hmut hdisj_mut)
  exact
    { regs_eq := hc.regs_eq
      stack_eq := hc.stack_eq
      frame := hc.frame.step_memMutRange (herr := herr) hmut hsome
        (Or.inr (Or.inr (Or.inl ⟨hpos, oo, hno, by omega, by omega⟩)))
      sb_tc := Zlib.Proof.Infback.TypedCell.congr_block hsb hc.sb_tc
      base := hbase
      ret_ty := hc.ret_ty
      len_ty := hc.len_ty
      from_ty := hc.from_ty
      copy_ty := hc.copy_ty
      bits_le := hc.bits_le
      hold_lt := hc.hold_lt
      in_eq := hc.in_eq
      left_le := hc.left_le
      out_le := hc.out_le
      out_lt := hc.out_lt
      in_lt := hc.in_lt
      state_at := hc.state_at.congr_st hst
      stk_at := hc.stk_at.congr hstk
      in_buf := hin_buf'
      out_buf := hc.out_buf.step_mut hmut hno hlo }

/-- `InflateStateInv` survives a write into the output block. -/
theorem InflateStateInv.step_out {ctx : IfCtx} {m m' : Mem} {ob : BlockId} {lo hi : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw)
    (hmut : MemMutRange m m' ob lo hi) (hpos : 0 < ctx.availOut0)
    (hpb : PtrBlock ctx.nextOut0 = some ob)
    (hrw : ∀ blk, m.blocks ob = some blk → blk.perm = .rw) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw := by
  obtain ⟨hne_own, hne_sb, _⟩ := ctx.out_foreign hpos ob hpb
  have hsb : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ (fun h => hne_sb h.symm)
  refine InflateStateInv.congr_blocks rfl (fun b hb' => hmut.2.1 b (fun h => hne_own (h ▸ hb')))
    ⟨readField?_congr_block _ hsb, readField?_congr_block _ hsb, readField?_congr_block _ hsb,
      readField?_congr_block _ hsb⟩ (fun b blk hbk _ hp => ?_) h
  refine hmut.2.1 b (fun hbe => ?_)
  subst hbe
  rw [hrw blk hbk] at hp; cases hp

/-- `IfMsgOk` survives a write into a `rw` block other than the stream cell. -/
theorem IfMsgOk.step_rw {ctx : IfCtx} {m m' : Mem} {ob : BlockId} {lo hi : Nat}
    (h : IfMsgOk ctx m) (hmut : MemMutRange m m' ob lo hi) (hne_sb : ob ≠ ctx.sb)
    (hrw : ∀ blk, m.blocks ob = some blk → blk.perm = .rw) :
    IfMsgOk ctx m' := by
  have hsb : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ (fun h => hne_sb h.symm)
  intro msg0 h0
  obtain ⟨msg', hrd, hor⟩ := h msg0 h0
  refine ⟨msg', by rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, readField?_congr_block _ hsb]; exact hrd, ?_⟩
  rcases hor with e | ⟨b, blk, hb, hin, hbb, hk, hp⟩
  · exact Or.inl e
  · refine Or.inr ⟨b, blk, hb, hin, ?_, hk, hp⟩
    have hne : b ≠ ob := fun he => by subst he; rw [hrw blk hbb] at hp; cases hp
    exact (hmut.2.1 b hne).trans hbb

end Zlib.Proof.InflateMain
