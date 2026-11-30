import Zlib.Proof.Inflate.Main.PostRest
import Zlib.Proof.Inflate.Main.MidInv

/-!
# `Zlib.Proof.InflateMainMidQ` — `IfPostQ` along the writes of statements 26..32

* `IfPostQ.step_st`: a write into `state[lo, hi)` ⊆ `[40, 56)` (`state->check`, `state->total`);
* `IfPostQ.step_sbHi`: a write into `strm[88, 112)` (`strm->data_type`, `strm->adler`);
* `IfPostQ.step_ro`: a read-only extension (the `crc32` / `adler32` call posts).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit


/-- Block metadata transport for the two `IfPostQ` layout fields. -/
theorem ifq_meta_tr {m m' : Mem} {b : BlockId} {o : Int64}
    (hp : ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    (StBlockMeta m b → StBlockMeta m' b) ∧
    ((∃ sblk, m.blocks b = some sblk ∧ Mem.isAligned sblk o 8 = true) →
      ∃ sblk, m'.blocks b = some sblk ∧ Mem.isAligned sblk o 8 = true) := by
  refine ⟨fun ⟨blk, hb, hk, hpm, hs, ha, hba⟩ => ?_, fun ⟨blk, hb, hal⟩ => ?_⟩
  · obtain ⟨blk', hb', e1, e2, e3, e4, e5⟩ := hp blk hb
    exact ⟨blk', hb', e4.trans hk, e3.trans hpm, by rw [e1]; exact hs, by rw [e2]; exact ha,
      by rw [e5]; exact hba⟩
  · obtain ⟨blk', hb', _, _, _, _, e5⟩ := hp blk hb
    refine ⟨blk', hb', ?_⟩
    unfold Mem.isAligned at hal ⊢; rw [e5]; exact hal

theorem ifq_hp_eq {m m' : Mem} {b : BlockId} (he : m'.blocks b = m.blocks b) :
    ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' :=
  fun blk hb => ⟨blk, he.trans hb, BlockMetaEq.refl blk⟩

theorem ifq_hp_mut {m m' : Mem} {b b' : BlockId} {lo hi : Nat} (hmut : MemMutRange m m' b' lo hi) :
    ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' := by
  intro blk hb
  by_cases h : b = b'
  · subst h; obtain ⟨blk', hb', hme, _⟩ := hmut.2.2 blk hb; exact ⟨blk', hb', hme⟩
  · exact ifq_hp_eq (hmut.2.1 b h) blk hb

/-- Bounds of the stream cell from the entry `TypedCell` and the frame. -/
theorem ifq_sb_bounds {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os) :
    ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧ 0 ≤ ctx.soff.toInt ∧
      ctx.soff.toInt.toNat + 112 ≤ sblk.size := by
  rcases ctx.htc0 with ⟨_, _, sblk, hinj, hsb, hperm, hin, _⟩
  cases hinj
  have hsz : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  rw [hsz] at hin
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  obtain ⟨blk', hb', hs, _, hp, _⟩ := hf.sb_range.1 sblk hsb
  exact ⟨blk', hb', hp.trans hperm, h0, by rw [hs]; omega⟩

private theorem ifq_st_blk {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ blk.kind = .heap ∧ 8328 ≤ blk.size := by
  obtain ⟨stblk, hstb, hstk, _, hstsz, _⟩ := hinv.1
  exact ⟨stblk, hstb, hstk, hstsz⟩

private theorem ifq_ne_st_of_global {ctx : IfCtx} {m : Mem} {b : BlockId} {blk : Block}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw)
    (hb : m.blocks b = some blk) (hk : blk.kind = .global) : b ≠ ctx.iw.stBid := by
  intro he; subst he
  obtain ⟨stblk, hstb, hstk, _⟩ := ifq_st_blk hinv
  rw [hb] at hstb; cases hstb; rw [hk] at hstk; cases hstk

private theorem ifq_rdN {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readNatField? ctx.prog.tags m' p t f = readNatField? ctx.prog.tags m p t f := by
  unfold readNatField?; rw [h]

private theorem ifq_rdI {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readIntField? ctx.prog.tags m' p t f = readIntField? ctx.prog.tags m p t f := by
  unfold readIntField?; rw [h]

theorem IfPostQ.step_st {ctx : IfCtx} {rv : IfRegs} {m m' : Mem} {os : OSState} {lo hi : Nat}
    (hq : IfPostQ ctx rv m os) (hmut : MemMutRange m m' ctx.iw.stBid lo hi)
    (hlo : 40 ≤ lo) (hhi : hi ≤ 56)
    (hck : ∃ c, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c)
    (htot : ∃ t, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t) :
    IfPostQ ctx rv m' os := by
  obtain ⟨stblk, hstb, _, hstsz⟩ := ifq_st_blk hq.inv
  have hsb : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ ctx.sb_ne_st
  have R : ∀ f, readField? ctx.prog.tags m' ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsb
  have hg : ∀ b blk, m.blocks b = some blk → blk.kind = .global → m'.blocks b = m.blocks b :=
    fun b blk hb hk => hmut.2.1 b (ifq_ne_st_of_global hq.inv hb hk)
  have hfor : ∀ b, ctx.Foreign b → (m.blocks b).isSome = true → m'.blocks b = m.blocks b :=
    fun b hfb _ => hmut.2.1 b (fun h => hfb.1 (h ▸ ctx.st_mem_owned))
  refine ⟨hq.frame.step_memMutRange (herr := (fun he => absurd he hq.frame.st_ne_errno)) hmut (by rw [hstb]; rfl) (Or.inr (Or.inl rfl)),
    ifq_inv_of_ck hq.inv hmut hlo hhi hck htot,
    IfMsgOk.of_pres hq.msg hsb hg,
    hq.str.congr (R _) (fun b blk hb hk _ => hg b blk hb hk),
    (R _).trans hq.rni, (ifq_rdN (R _)).trans hq.rai, (R _).trans hq.rno, (ifq_rdN (R _)).trans hq.rao,
    IfInBuf.congr hq.ib hfor, IfOutBuf.congr hq.ob hfor,
    ?_, ?_, ?_, ?_, fun wb hw => PreservesBlockMeta.step_mut (hq.win wb hw) hmut, ?_,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_mut hmut)).1 hq.stm, (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_mut hmut)).2 hq.sbal,
    fun hl hw0 => by
      rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
        ctx.st_readNat_pres hmut ⟨stblk, hstb, hstsz⟩ (fld := "wsize") (by zlib_schema_field_tac)
          (Or.inr (by dsimp only; omega))]
      exact hq.ws hl hw0⟩
  · obtain ⟨ti, h⟩ := hq.ti; exact ⟨ti, (ifq_rdN (R _)).trans h⟩
  · obtain ⟨to_, h⟩ := hq.to_; exact ⟨to_, (ifq_rdN (R _)).trans h⟩
  · intro h0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hq.acc h0
    exact ⟨⟨a, (ifq_rdN (R _)).trans ha⟩, ⟨b, (ifq_rdN (R _)).trans hb⟩,
      ⟨c, (ifq_rdN (R _)).trans hc⟩, ⟨d, (ifq_rdI (R _)).trans hd⟩⟩
  · rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
      ctx.st_read_pres hmut ⟨stblk, hstb, hstsz⟩ (by zlib_schema_field_tac) (Or.inr (by dsimp only; omega))]
    exact hq.head
  · intro b hpos hob hlt
    have hne : b ≠ ctx.iw.stBid := by
      intro he; subst he
      obtain ⟨_, hdisj⟩ := ctx.out_writable hpos
      exact hdisj _ hob (Or.inl ctx.st_mem_owned)
    exact (hmut.2.1 b hne).trans (hq.out b hpos hob hlt)

theorem ifq_inv_of_strm_hi {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hsblk : ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧ 0 ≤ ctx.soff.toInt ∧
      ctx.soff.toInt.toNat + 112 ≤ sblk.size)
    (hlo : ctx.soff.toInt.toNat + 88 ≤ lo) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := hsblk
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have hza : sizeofTy ctx.prog.tags (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
      false)) = 8 := by rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hzf : sizeofTy ctx.prog.tags (.typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false)) = 8 := by
    rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hop : sizeofTy ctx.prog.tags (.typedef "voidpf" (.ptr .void)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_ptr _ _
  refine h.congr_blocks rfl
    (fun b hb => hmut.2.1 b (fun he => ctx.hsb_not_own (he ▸ hb))) ⟨?_, ?_, ?_, ?_⟩
    (fun b blk hb _ hp => hmut.2.1 b (fun he => by
      subst he; rw [hsb] at hb; cases hb; rw [hsp] at hp; cases hp))
  · exact ctx.strm_field_pres (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
      hsb h0 hsize hmut (by rw [h8p]; decide) (Or.inr (by dsimp only; rw [h8p]; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
        false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hza]; decide) (Or.inr (by dsimp only; rw [hza]; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hzf]; decide) (Or.inr (by dsimp only; rw [hzf]; omega))
  · exact ctx.strm_field_pres (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hop]; decide) (Or.inr (by dsimp only; rw [hop]; omega))

theorem IfPostQ.step_sbHi {ctx : IfCtx} {rv : IfRegs} {m m' : Mem} {os : OSState} {lo hi : Nat}
    (hq : IfPostQ ctx rv m os) (hmut : MemMutRange m m' ctx.sb lo hi)
    (hlo : ctx.soff.toInt.toNat + 88 ≤ lo) (hhi : hi ≤ ctx.soff.toInt.toNat + 112)
    (hacc : StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
      StreamAccumulatorsInit ctx.prog.tags m' ctx.strm) :
    IfPostQ ctx rv m' os := by
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := ifq_sb_bounds hq.frame
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have h4u : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have h8u : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have Rni := ctx.strm_field_pres (fld := "next_in")
    (fd := ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8p]; decide) (Or.inr (by dsimp only; rw [h8p]; omega))
  have Rai := ctx.strm_field_pres (fld := "avail_in")
    (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩)
    hsb h0 hsize hmut (by rw [h4u]; decide) (Or.inr (by dsimp only; rw [h4u]; omega))
  have Rno := ctx.strm_field_pres (fld := "next_out")
    (fd := ⟨"next_out", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8p]; decide) (Or.inr (by dsimp only; rw [h8p]; omega))
  have Rao := ctx.strm_field_pres (fld := "avail_out")
    (fd := ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
    hsb h0 hsize hmut (by rw [h4u]; decide) (Or.inr (by dsimp only; rw [h4u]; omega))
  have Rti := ctx.strm_field_pres (fld := "total_in")
    (fd := ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8u]; decide) (Or.inr (by dsimp only; rw [h8u]; omega))
  have Rto := ctx.strm_field_pres (fld := "total_out")
    (fd := ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8u]; decide) (Or.inr (by dsimp only; rw [h8u]; omega))
  have Rmsg := ctx.strm_field_pres (fld := "msg")
    (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩)
    hsb h0 hsize hmut (by rw [h8p]; decide) (Or.inr (by dsimp only; rw [h8p]; omega))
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
  obtain ⟨stblk, hstb, _, _⟩ := ifq_st_blk hq.inv
  refine ⟨hq.frame.step_memMutRange (herr := (fun he => absurd he hq.frame.sb_ne_errno)) hmut (by rw [hsb]; rfl)
      (Or.inl ⟨rfl, by omega, by omega⟩),
    ifq_inv_of_strm_hi hq.inv hmut ⟨sblk, hsb, hsp, h0, hsize⟩ hlo, hmsg,
    hq.str.congr Rmsg (fun b blk hb _ hp => hmut.2.1 b (hne_sb b blk hb hp)),
    Rni.trans hq.rni, (ifq_rdN Rai).trans hq.rai, Rno.trans hq.rno, (ifq_rdN Rao).trans hq.rao,
    IfInBuf.congr hq.ib hfor, IfOutBuf.congr hq.ob hfor,
    ?_, ?_, hacc, ?_, fun wb hw => PreservesBlockMeta.step_mut (hq.win wb hw) hmut, ?_,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_mut hmut)).1 hq.stm, (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_mut hmut)).2 hq.sbal,
    fun hl hw0 => by rw [readNatField?_congr_block _ (hmut.2.1 _ (Ne.symm ctx.sb_ne_st))]; exact hq.ws hl hw0⟩
  · obtain ⟨ti, h⟩ := hq.ti; exact ⟨ti, (ifq_rdN Rti).trans h⟩
  · obtain ⟨to_, h⟩ := hq.to_; exact ⟨to_, (ifq_rdN Rto).trans h⟩
  · rw [readField?_congr_block _ (hmut.2.1 _ (Ne.symm ctx.sb_ne_st))]; exact hq.head
  · intro b hpos hob hlt
    have hne : b ≠ ctx.sb := by
      intro he; subst he
      obtain ⟨_, hdisj⟩ := ctx.out_writable hpos
      exact hdisj _ hob (Or.inr rfl)
    exact (hmut.2.1 b hne).trans (hq.out b hpos hob hlt)

theorem IfPostQ.step_ro {ctx : IfCtx} {rv : IfRegs} {m m' : Mem} {os : OSState}
    (hq : IfPostQ ctx rv m os) (hro : ROExt m m') : IfPostQ ctx rv m' os := by
  have hpres : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b := by
    intro b hs; rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro.2.1 b (mem_lt_nextBlock hb)
  obtain ⟨sblk, hsb, _⟩ := ifq_sb_bounds hq.frame
  have hsbE : m'.blocks ctx.sb = m.blocks ctx.sb := hpres _ (by rw [hsb]; rfl)
  have R : ∀ f, readField? ctx.prog.tags m' ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsbE
  obtain ⟨stblk, hstb, _, _⟩ := ifq_st_blk hq.inv
  have hstE : m'.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid := hpres _ (by rw [hstb]; rfl)
  have hg : ∀ b blk, m.blocks b = some blk → m'.blocks b = m.blocks b :=
    fun b blk hb => hpres b (by rw [hb]; rfl)
  refine ⟨hq.frame.step_roExt hro,
    hq.inv.congr_blocks rfl (fun b hb => by
        obtain ⟨blk, h, _⟩ := hq.inv.owned_heap b hb; exact hg b blk h)
      ⟨R _, R _, R _, R _⟩ (fun b blk hb _ _ => hg b blk hb),
    IfMsgOk.of_pres hq.msg hsbE (fun b blk hb _ => hg b blk hb),
    hq.str.congr (R _) (fun b blk hb _ _ => hg b blk hb),
    (R _).trans hq.rni, (ifq_rdN (R _)).trans hq.rai, (R _).trans hq.rno, (ifq_rdN (R _)).trans hq.rao,
    IfInBuf.congr hq.ib (fun b _ hs => hpres b hs), IfOutBuf.congr hq.ob (fun b _ hs => hpres b hs),
    ?_, ?_, ?_, ?_, fun wb hw => PreservesBlockMeta.congr_some (hq.win wb hw) hpres, ?_,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_eq hstE)).1 hq.stm, (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_eq hsbE)).2 hq.sbal,
    fun hl hw0 => by rw [readNatField?_congr_block _ hstE]; exact hq.ws hl hw0⟩
  · obtain ⟨ti, h⟩ := hq.ti; exact ⟨ti, (ifq_rdN (R _)).trans h⟩
  · obtain ⟨to_, h⟩ := hq.to_; exact ⟨to_, (ifq_rdN (R _)).trans h⟩
  · intro h0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hq.acc h0
    exact ⟨⟨a, (ifq_rdN (R _)).trans ha⟩, ⟨b, (ifq_rdN (R _)).trans hb⟩,
      ⟨c, (ifq_rdN (R _)).trans hc⟩, ⟨d, (ifq_rdI (R _)).trans hd⟩⟩
  · rw [readField?_congr_block _ hstE]; exact hq.head
  · intro b hpos hob hlt
    have he := hq.out b hpos hob hlt
    obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, _⟩ := ctx.out_writable hpos
    simp only [IfCtx.outBlk?, hptr, PtrBlock, Option.some.injEq] at hob
    subst hob
    exact (hpres _ (by rw [he, hwb]; rfl)).trans he

end Zlib.Proof.InflateMain
