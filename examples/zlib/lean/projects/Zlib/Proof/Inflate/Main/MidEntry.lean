import Zlib.Proof.Inflate.Main.MidQ

/-!
# `Zlib.Proof.InflateMainMidEntry` — `IfPostQ` at the state before statement 31

* `ifq_start`: `IfPostQ` right after `RESTORE()` (from `IfCore`, `InflateStateInv`, `IfMsgOk`,
  `IfRestored`, `IfLeaveFacts` and the gap inputs `IfMsgStrE` (G29b), `hacc`, `hhead`, `hout`);
* `IfPostQ.step_upd`: through a successful `updatewindow` that allocates nothing;
* `IfPostQ.step_sbTot`: the `strm->total_in` / `strm->total_out` writes.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifqe_meta {m m' : Mem} {os : OSState} {mb alloced : BlockId → Prop}
    (heff : LocalEffect m m' os os [] mb alloced (fun _ => False)) {b : BlockId}
    (hs : (m.blocks b).isSome = true) : PreservesBlockMeta m m' b := by
  intro blk hb
  by_cases hm : mb b
  · obtain ⟨blk', hb', ⟨h1, h2, h3, h4, h5⟩, _⟩ := heff.2.2.2.1 b blk hb (Or.inr hm) id
    exact ⟨blk', hb', h1, h2, h3, h4, h5⟩
  · exact PreservesBlockMeta.of_blocks_eq (heff.2.2.1 b hs (touchesBlock_nil b) hm id) blk hb

private theorem ifqe_rdN {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readNatField? ctx.prog.tags m' p t f = readNatField? ctx.prog.tags m p t f := by
  unfold readNatField?; rw [h]

private theorem ifqe_rdI {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readIntField? ctx.prog.tags m' p t f = readIntField? ctx.prog.tags m p t f := by
  unfold readIntField?; rw [h]

theorem ifq_start {ctx : IfCtx} {s : SymState} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    (hc : IfCore ctx rv sf sv s)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (hmsg : IfMsgOk ctx s.mem) (hres : IfRestored ctx rv s.mem) (htot : IfTotals ctx s.mem)
    (hstr : IfMsgStrE ctx s.mem)
    (hacc : StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
      StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm)
    (hhead : readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b)
    (hws : rv.left = ctx.availOut0 →
      readNatField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0 →
      readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0) :
    IfPostQ ctx rv s.mem s.os := by
  have hh : rv.have_ < 2 ^ 32 := Nat.lt_of_le_of_lt hc.in_buf.1 hc.in_lt
  have hl : rv.left < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hc.left_le hc.out_le) hc.out_lt
  obtain ⟨h1, h2, h3, h4⟩ := ifp_restored_reads hres hh hl
  obtain ⟨hti, hto⟩ := ifp_totals_reads htot
  obtain ⟨sblk, hsb, _, _, _, hal⟩ := hc.strm_bounds
  exact ⟨hc.frame, hinv, hmsg, hstr, h1, h2, h3, h4, hc.in_buf, hc.out_buf, hti, hto, hacc, hhead,
    fun wb hw => PreservesBlockMeta.of_blocks_eq (hc.base.win_blk wb hw).2, hout, hc.base.st_meta,
    ⟨sblk, hsb, hal⟩, hws⟩

/-- Through `updatewindow` (`r = 0`) when the window already exists (nothing allocated); `hhead`
(G32) at the new memory is an input; the output block is not owned, so `updatewindow` keeps it. -/
theorem IfPostQ.step_upd {ctx : IfCtx} {rv : IfRegs} {m m' : Mem} {os os' : OSState}
    {args : List Val} (hq : IfPostQ ctx rv m os) (hw : ctx.iw.win?.isSome = true)
    (hupd : FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os args (.int .i32 0) m' os')
    (hargs : args.head? = some ctx.strm)
    (hhead : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hws' : rv.left = ctx.availOut0 →
      readNatField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0 →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0) :
    IfPostQ ctx rv m' os ∧ os' = os := by
  obtain ⟨⟨hos', hlib', strmPtr, sb1, soff1, endPtr, copy, iw1, r1, hargs1, hsp, hiw1, hret1, _,
    hcase⟩, sb2, soff2, iw2, mb, alloced, hhd2, hiw2, heff, hmb, hal⟩ := hupd
  rw [hargs] at hhd2
  have h2 : Val.ptr ctx.sb ctx.soff = .ptr sb2 soff2 := Option.some.inj hhd2
  cases h2
  have e2 : iw2 = ctx.iw := InflateStateInv.wit_eq hiw2 hq.inv
  subst e2
  obtain ⟨mb, heff, hmb⟩ := ifuw_coarse heff hmb
  rw [hos'] at heff hlib'
  have hr1 : r1 = 0 := by cases hret1; rfl
  subst hr1
  have hsp' : strmPtr = ctx.strm := by
    rw [hargs1] at hargs; exact Option.some.inj hargs
  subst hsp'
  have e1 : iw1 = ctx.iw := InflateStateInv.wit_eq hiw1 hq.inv
  subst e1
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw := by
    rcases hcase with ⟨_, iw', hst, hwin, hinvw, _⟩ | ⟨h1, _⟩
    · have hww : iw'.win? = ctx.iw.win? := by
        rcases hwin with h | ⟨hn, _⟩
        · exact h
        · rw [hn] at hw; cases hw
      have : iw' = ⟨ctx.iw.stBid, ctx.iw.win?⟩ := by
        cases iw'; simp only at hst hww; rw [hst, hww]
      rw [this] at hinvw; exact hinvw
    · exact absurd h1 (by decide)
  have hnoal : ∀ b, ¬ alloced b := by
    intro b hb
    obtain ⟨hnone, _, _, _, hno, iw'', hinv2, hw2⟩ := hal b hb
    have e := InflateStateInv.wit_eq hinv2 hinv'
    subst e
    obtain ⟨blk, hblk, _⟩ := hq.inv.owned_heap b (by simp [InflateWitness.ownedList, hw2])
    rw [hblk] at hnone; cases hnone
  have hf' : IfFrame ctx m' os := hq.frame.step_owned_local heff hmb hnoal hlib'
  obtain ⟨sblk, hsb, hsp0, _⟩ := ifq_sb_bounds hq.frame
  have hun : ∀ b, (m.blocks b).isSome = true → b ∉ ctx.iw.ownedList → m'.blocks b = m.blocks b :=
    fun b hs hn => heff.2.2.1 b hs (touchesBlock_nil b) (fun h => hn (hmb b h)) id
  have hsbE : m'.blocks ctx.sb = m.blocks ctx.sb := hun _ (by rw [hsb]; rfl) ctx.hsb_not_own
  have R : ∀ f, readField? ctx.prog.tags m' ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsbE
  have hg : ∀ b blk, m.blocks b = some blk → blk.kind = .global → m'.blocks b = m.blocks b := by
    intro b blk hb hk
    refine hun b (by rw [hb]; rfl) (fun ho => ?_)
    obtain ⟨blk', hb', hk', _⟩ := hq.inv.owned_heap b ho
    rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
  have hfor : ∀ b, ctx.Foreign b → (m.blocks b).isSome = true → m'.blocks b = m.blocks b :=
    fun b hfb hs => hun b hs hfb.1
  refine ⟨⟨hf', hinv', IfMsgOk.of_pres hq.msg hsbE hg,
    hq.str.congr (R _) (fun b blk hb hk _ => hg b blk hb hk),
    (R _).trans hq.rni, (ifqe_rdN (R _)).trans hq.rai, (R _).trans hq.rno, (ifqe_rdN (R _)).trans hq.rao,
    IfInBuf.congr hq.ib hfor, IfOutBuf.congr hq.ob hfor, ?_, ?_, ?_, hhead, ?_, ?_,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (fun blk hb => ?_)).1 hq.stm, (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_eq hsbE)).2 hq.sbal,
    hws'⟩, hos'⟩
  · obtain ⟨ti, h⟩ := hq.ti; exact ⟨ti, (ifqe_rdN (R _)).trans h⟩
  · obtain ⟨to_, h⟩ := hq.to_; exact ⟨to_, (ifqe_rdN (R _)).trans h⟩
  · intro h0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hq.acc h0
    exact ⟨⟨a, (ifqe_rdN (R _)).trans ha⟩, ⟨b, (ifqe_rdN (R _)).trans hb⟩,
      ⟨c, (ifqe_rdN (R _)).trans hc⟩, ⟨d, (ifqe_rdI (R _)).trans hd⟩⟩
  · intro wb hwb
    have hwo : wb ∈ ctx.iw.ownedList := by simp [InflateWitness.ownedList, hwb]
    obtain ⟨wblk, hwbm, _⟩ := hq.inv.owned_heap wb hwo
    exact (hq.win wb hwb).trans (ifqe_meta heff (by rw [hwbm]; rfl))
  · intro b hpos hob hlt
    have he := hq.out b hpos hob hlt
    obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, hdisj⟩ := ctx.out_writable hpos
    have hno : b ∉ ctx.iw.ownedList := fun h => hdisj b hob (Or.inl h)
    simp only [IfCtx.outBlk?, hptr, PtrBlock, Option.some.injEq] at hob
    subst hob
    exact (hun _ (by rw [he, hwb]; rfl) hno).trans he
  · obtain ⟨blk', hb', e1, e2, e3, e4, e5⟩ := ifqe_meta heff (by rw [hb]; rfl) blk hb
    exact ⟨blk', hb', e1, e2, e3, e4, e5⟩

/-- The `strm->total_in` / `strm->total_out` writes (statements 28, 29). -/
theorem IfPostQ.step_sbTot {ctx : IfCtx} {rv : IfRegs} {m m' : Mem} {os : OSState} {lo hi : Nat}
    (hq : IfPostQ ctx rv m os) (hmut : MemMutRange m m' ctx.sb lo hi)
    (hr : (ctx.soff.toInt.toNat + 16 ≤ lo ∧ hi ≤ ctx.soff.toInt.toNat + 24) ∨
      (ctx.soff.toInt.toNat + 40 ≤ lo ∧ hi ≤ ctx.soff.toInt.toNat + 48))
    (hti : ∃ ti, readNatField? ctx.prog.tags m' ctx.strm "z_stream_s" "total_in" = some ti)
    (hto : ∃ to_, readNatField? ctx.prog.tags m' ctx.strm "z_stream_s" "total_out" = some to_) :
    IfPostQ ctx rv m' os := by
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := ifq_sb_bounds hq.frame
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have h4u : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have h8u : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have h4i : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  have Rni := ctx.strm_field_pres (fld := "next_in")
    (fd := ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8p]; decide)
    (by dsimp only; rw [h8p]; rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Or.inr (by omega))
  have Rai := ctx.strm_field_pres (fld := "avail_in")
    (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩)
    hsb h0 hsize hmut (by rw [h4u]; decide)
    (by dsimp only; rw [h4u]; rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Or.inr (by omega))
  have Rno := ctx.strm_field_pres (fld := "next_out")
    (fd := ⟨"next_out", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8p]; decide)
    (by dsimp only; rw [h8p]; rcases hr with ⟨_, _⟩ | ⟨_, _⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
  have Rao := ctx.strm_field_pres (fld := "avail_out")
    (fd := ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
    hsb h0 hsize hmut (by rw [h4u]; decide)
    (by dsimp only; rw [h4u]; rcases hr with ⟨_, _⟩ | ⟨_, _⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
  have Rmsg := ctx.strm_field_pres (fld := "msg")
    (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8p]; decide)
    (by dsimp only; rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Or.inl (by omega))
  have Rdt := ctx.strm_field_pres (fld := "data_type")
    (fd := ⟨"data_type", 88, .int .i32, 4, 4⟩)
    hsb h0 hsize hmut (by rw [h4i]; decide)
    (by dsimp only; rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Or.inl (by omega))
  have Rad := ctx.strm_field_pres (fld := "adler")
    (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8u]; decide)
    (by dsimp only; rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Or.inl (by omega))
  have hne_sb : ∀ b blk, m.blocks b = some blk → blk.perm = .ro → b ≠ ctx.sb := by
    intro b blk hb hp he; subst he; rw [hsb] at hb; cases hb; rw [hsp] at hp; cases hp
  have hfor : ∀ b, ctx.Foreign b → (m.blocks b).isSome = true → m'.blocks b = m.blocks b :=
    fun b hfb _ => hmut.2.1 b hfb.2.1
  have hmsg : IfMsgOk ctx m' := by
    intro msg0 h0'
    obtain ⟨msg', hrd, hor⟩ := hq.msg msg0 h0'
    refine ⟨msg', Rmsg.trans hrd, ?_⟩
    rcases hor with e | ⟨b, blk, hb, hin, hbb, hk, hp⟩
    · exact Or.inl e
    · exact Or.inr ⟨b, blk, hb, hin, (hmut.2.1 b (hne_sb b blk hbb hp)).trans hbb, hk, hp⟩
  have hhi56 : hi ≤ ctx.soff.toInt.toNat + 56 := by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨hq.frame.step_memMutRange (herr := (fun he => absurd he hq.frame.sb_ne_errno)) hmut (by rw [hsb]; rfl)
      (Or.inl ⟨rfl, by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega,
        by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩),
    InflateStateInv.of_strm_mut hq.inv hmut ⟨sblk, hsb, hsp, h0, hsize⟩ hhi56, hmsg,
    hq.str.congr Rmsg (fun b blk hb _ hp => hmut.2.1 b (hne_sb b blk hb hp)),
    Rni.trans hq.rni, (ifqe_rdN Rai).trans hq.rai, Rno.trans hq.rno, (ifqe_rdN Rao).trans hq.rao,
    IfInBuf.congr hq.ib hfor, IfOutBuf.congr hq.ob hfor, hti, hto, ?_, ?_,
    fun wb hw => PreservesBlockMeta.step_mut (hq.win wb hw) hmut, ?_,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_mut hmut)).1 hq.stm, (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_mut hmut)).2 hq.sbal,
    fun hl hw0 => by rw [readNatField?_congr_block _ (hmut.2.1 _ (Ne.symm ctx.sb_ne_st))]; exact hq.ws hl hw0⟩
  · intro h0'
    obtain ⟨_, _, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hq.acc h0'
    exact ⟨hti, hto, ⟨c, (ifqe_rdN Rad).trans hc⟩, ⟨d, (ifqe_rdI Rdt).trans hd⟩⟩
  · rw [readField?_congr_block _ (hmut.2.1 _ (Ne.symm ctx.sb_ne_st))]; exact hq.head
  · intro b hpos hob hlt
    have hne : b ≠ ctx.sb := by
      intro he; subst he
      obtain ⟨_, hdisj⟩ := ctx.out_writable hpos
      exact hdisj _ hob (Or.inr rfl)
    exact (hmut.2.1 b hne).trans (hq.out b hpos hob hlt)

end Zlib.Proof.InflateMain
