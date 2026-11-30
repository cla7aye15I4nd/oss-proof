import Zlib.Proof.Inflate.Main.G33Q2
import Zlib.Proof.Inflate.Main.UwHead

/-!
# `Zlib.Proof.InflateMainG33R` — G33 transport (`IfG33Trans`)

`IfFrameW.step`: the frame at the new witness is preserved by any step that keeps the blocks
other than the stream / state blocks, keeps the stream block outside its struct and the state
block's metadata, and only adds read-only globals or the window block `wb`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem IfFrameW.of_frame {ctx : IfCtx} {wb : BlockId} {m : Mem} {os : OSState} (hf : IfFrame ctx m os) :
    IfFrameW ctx wb m os :=
  ⟨hf.libOk, hf.next_le, hf.os_eq, hf.pres_other, hf.sb_range, hf.st_meta, hf.out_range,
    fun b blk hn hs => (hf.new_ok b blk hn hs).imp id Or.inl, hf.stk_kind, hf.head_meta, hf.new_ge,
    hf.errno_rd⟩

private theorem ifr_some_mIn {ctx : IfCtx} {wb : BlockId} {m : Mem} {os : OSState}
    (hf : IfFrameW ctx wb m os) {b : BlockId} (hs : (ctx.mIn.blocks b).isSome = true)
    (hmeta : ctx.MayWrite b → PreservesBlockMeta ctx.mIn m b) : (m.blocks b).isSome = true := by
  by_cases hw : ctx.MayWrite b
  · obtain ⟨blk0, hb0⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨blk1, hb1, _⟩ := hmeta hw blk0 hb0
    rw [hb1]; rfl
  · rw [hf.pres_other b hs hw]; exact hs

theorem IfFrameW.step {ctx : IfCtx} {wb : BlockId} {m m2 : Mem} {os os2 : OSState}
    (hf : IfFrameW ctx wb m os) (hos : os2 = os)
    (hlib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m2 os2) (hnb : m.nextBlock ≤ m2.nextBlock)
    (hoth : ∀ b, (m.blocks b).isSome = true → b ≠ ctx.sb → b ≠ ctx.iw.stBid → m2.blocks b = m.blocks b)
    (hsbR : PreservesOutsideRange ctx.mIn m2 ctx.sb ctx.soff 112)
    (hstM : PreservesBlockMeta ctx.mIn m2 ctx.iw.stBid)
    (hnew : ∀ b blk, m.blocks b = none → m2.blocks b = some blk →
      m.nextBlock ≤ b ∧ ((blk.kind = .global ∧ blk.perm = .ro) ∨ b = wb)) :
    IfFrameW ctx wb m2 os2 := by
  subst hos
  have hsb_in : (ctx.mIn.blocks ctx.sb).isSome = true := by
    rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩; cases hinj; rw [hsb0]; rfl
  have hst_in : (ctx.mIn.blocks ctx.iw.stBid).isSome = true := by
    obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1; rw [hstb0]; rfl
  refine ⟨hlib, Nat.le_trans hf.next_le hnb, hf.os_eq, fun b hs hnw => ?_, hsbR, hstM,
    fun ob oo hpos hno => ?_, fun b blk hn hs => ?_, fun b hb => ?_, fun b hb => ?_, fun b hn hs => ?_,
    fun h0 => ?_⟩
  rotate_right
  · obtain ⟨eblk, heb, _⟩ := hf.libOk.2.2.errnoValid
    refine (hf.errno_rd h0).congr (hoth _ (by rw [heb]; rfl) ?_ ?_)
    · rw [hf.libOk.2.2.errnoBlkEq]; exact Ne.symm ctx.hsb_err
    · rw [hf.libOk.2.2.errnoBlkEq]; exact Ne.symm (ctx.hfresh _ ctx.st_mem_owned).2
  · have hm := hf.pres_other b hs hnw
    have hne1 : b ≠ ctx.sb := fun h => hnw (Or.inl h)
    have hne2 : b ≠ ctx.iw.stBid := fun h => hnw (Or.inr (Or.inl (h ▸ ctx.st_mem_owned)))
    exact (hoth b (by rw [hm]; exact hs) hne1 hne2).trans hm
  · obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, hdisj⟩ := ctx.out_writable hpos
    rw [hno] at hptr; cases hptr
    have hne1 : ob ≠ ctx.sb := fun h => hdisj ob (by simp [hno, PtrBlock]) (Or.inr h)
    have hne2 : ob ≠ ctx.iw.stBid := fun h => hdisj ob (by simp [hno, PtrBlock]) (Or.inl (h ▸ ctx.st_mem_owned))
    have hpo := hf.out_range ob oo hpos hno
    obtain ⟨blk1, hb1, _⟩ := hpo.1 wblk hwb
    exact PreservesOutsideRange.congr1 hpo (hoth ob (by rw [hb1]; rfl) hne1 hne2)
  · by_cases hm : (m.blocks b).isSome = true
    · have hne1 : b ≠ ctx.sb := fun h => by subst h; rw [hn] at hsb_in; cases hsb_in
      have hne2 : b ≠ ctx.iw.stBid := fun h => by subst h; rw [hn] at hst_in; cases hst_in
      have he := hoth b hm hne1 hne2
      exact hf.new_ok b blk hn (he ▸ hs)
    · have hmn : m.blocks b = none := by
        cases h : m.blocks b with
        | none => rfl
        | some _ => rw [h] at hm; exact absurd rfl hm
      rcases (hnew b blk hmn hs).2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · obtain ⟨blk, hblk, hk⟩ := hf.stk_kind b hb
    have hn : ctx.mIn.blocks b = none := by
      simp only [IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb
      obtain ⟨h1, h2, h3⟩ := ctx.hstk_abs
      rcases hb with rfl | rfl | rfl
      · exact h3
      · exact h2
      · exact h1
    have hne1 : b ≠ ctx.sb := fun h => by subst h; rw [hn] at hsb_in; cases hsb_in
    have hne2 : b ≠ ctx.iw.stBid := fun h => by subst h; rw [hn] at hst_in; cases hst_in
    exact ⟨blk, (hoth b (by rw [hblk]; rfl) hne1 hne2).trans hblk, hk⟩
  · obtain ⟨⟨blk0, hb0, _⟩, hne1, hnown, _⟩ := ctx.hheadBlks b hb
    have hne2 : b ≠ ctx.iw.stBid := fun h => hnown (h ▸ ctx.st_mem_owned)
    have hpm := hf.head_meta b hb
    obtain ⟨blk1, hb1, _⟩ := hpm blk0 hb0
    exact hpm.trans (PreservesBlockMeta.of_blocks_eq (hoth b (by rw [hb1]; rfl) hne1 hne2))
  · by_cases hm : (m.blocks b).isSome = true
    · exact hf.new_ge b hn hm
    · have hmn : m.blocks b = none := by
        cases h : m.blocks b with
        | none => rfl
        | some _ => rw [h] at hm; exact absurd rfl hm
      obtain ⟨blk, hb2⟩ := Option.isSome_iff_exists.mp hs
      exact Nat.le_trans hf.next_le (hnew b blk hmn hb2).1


/-- A `z_stream` field outside `[lo, hi)` survives a byte-level change of the stream block. -/
theorem ifr_rf_sb {ctx : IfCtx} {m m' : Mem} {lo hi : Nat} {fld : String} {fd : FieldDesc}
    (hbe : IfByteEqOut m m' ctx.sb lo hi)
    (hsbb : ∃ sblk, m.blocks ctx.sb = some sblk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ sblk.size)
    (hf : zStreamSchema.field? fld = some fd)
    (hd : ctx.soff.toInt.toNat + fd.off + fd.sz ≤ lo ∨ hi ≤ ctx.soff.toInt.toNat + fd.off) :
    readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" fld := by
  obtain ⟨sblk, hsb, h0, hsize⟩ := hsbb
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hbe sblk hsb
  have hok := zStreamLayoutOK_of_init ctx.h
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
  have hsz := (hok.fieldSizesAligns fd hmem).1
  have hfm := hok.fieldMeta hmem
  have hS : zStreamSchema.size = 112 := rfl
  rw [hS] at hfm
  have hlt := sblk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  rw [readField?_strm_eq hf, readField?_strm_eq hf]
  have ho : (Int64.ofInt (ctx.soff.toInt + (fd.off : Int))).toInt = ctx.soff.toInt + fd.off :=
    int64_ofInt_toInt (by omega) (by omega)
  refine readVal_eq_of_bytes_agree_dw hsb hb' hmeta.1 hmeta.2.2.2.2 (fun i hi' => hbytes _ ?_)
  rw [ho]
  rw [hsz] at hi'
  omega

theorem ifr_rnf_sb {ctx : IfCtx} {m m' : Mem} {lo hi : Nat} {fld : String} {fd : FieldDesc}
    (hbe : IfByteEqOut m m' ctx.sb lo hi)
    (hsbb : ∃ sblk, m.blocks ctx.sb = some sblk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ sblk.size)
    (hf : zStreamSchema.field? fld = some fd)
    (hd : ctx.soff.toInt.toNat + fd.off + fd.sz ≤ lo ∨ hi ≤ ctx.soff.toInt.toNat + fd.off) :
    readNatField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readNatField? ctx.prog.tags m ctx.strm "z_stream_s" fld := by
  unfold readNatField?; rw [ifr_rf_sb hbe hsbb hf hd]

/-- An `inflate_state` field outside `[lo, hi)` survives a byte-level change of the state block. -/
theorem ifr_rf_st {ctx : IfCtx} {m m' : Mem} {lo hi : Nat} {fld : String} {fd : FieldDesc}
    (hbe : IfByteEqOut m m' ctx.iw.stBid lo hi) (hstm : StBlockMeta m ctx.iw.stBid)
    (hf : inflateStateSchema.field? fld = some fd) (hd : fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) :
    readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hstm
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hbe stblk hstb
  have hok := inflateStateLayoutOK_of_init ctx.h
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
  have hsz := (hok.fieldSizesAligns fd hmem).1
  have hfm := hok.fieldMeta hmem
  have hS : inflateStateSchema.size = 8328 := rfl
  rw [hS] at hfm
  show readField? ctx.prog.tags m' ctx.st "inflate_state" fld = readField? ctx.prog.tags m ctx.st "inflate_state" fld
  rw [readField?_state_eq hf, readField?_state_eq hf]
  have ho : (Int64.ofNat fd.off).toInt = (fd.off : Int) := int64_ofNat_toInt (by omega)
  refine readVal_eq_of_bytes_agree_dw hstb hb' hmeta.1 hmeta.2.2.2.2 (fun i hi' => hbytes _ ?_)
  rw [ho]
  rw [hsz] at hi'
  simp only [Int.toNat_natCast]
  omega

theorem ifr_msgOk {ctx : IfCtx} {m m' : Mem} (h : IfMsgOk ctx m)
    (hrf : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg")
    (hg : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b) :
    IfMsgOk ctx m' := by
  intro msg0 h0
  obtain ⟨msg', hrd, hor⟩ := h msg0 h0
  refine ⟨msg', hrf.trans hrd, hor.imp id ?_⟩
  rintro ⟨b, blk, e, hn, hb, hk, hp⟩
  exact ⟨b, blk, e, hn, (hg b blk hb hk hp).trans hb, hk, hp⟩

theorem IfFrameW.step_mut {ctx : IfCtx} {wb : BlockId} {m m2 : Mem} {os : OSState} {b : BlockId}
    {lo hi : Nat} (hf : IfFrameW ctx wb m os) (hmut : MemMutRange m m2 b lo hi)
    (hb : b = ctx.sb ∨ b = ctx.iw.stBid) (hbs : (m.blocks b).isSome = true)
    (hrange : b = ctx.sb → ctx.soff.toInt ≤ (lo : Int) ∧ (hi : Int) ≤ ctx.soff.toInt + 112)
    (hb0 : (ctx.m0.blocks b).isNone = true) (herr : b ≠ ctx.os0.errnoBlk) : IfFrameW ctx wb m2 os :=
  hf.step rfl (ifw_lib_mut hf.libOk hmut hb0 herr) hmut.1
    (fun x _ h1 h2 => hmut.2.1 x (by rcases hb with rfl | rfl; exact h1; exact h2))
    (PreservesOutsideRange.step_mut hf.sb_range hmut hrange) (PreservesBlockMeta.step_mut hf.st_meta hmut)
    (fun x blk hn hs => by
      by_cases hx : x = b
      · subst hx; rw [hn] at hbs; cases hbs
      · rw [hmut.2.1 x hx, hn] at hs; cases hs)

theorem ifr_pbm_byte {mI m m' : Mem} {b : BlockId} {lo hi : Nat} (h : PreservesBlockMeta mI m b)
    (hbe : IfByteEqOut m m' b lo hi) : PreservesBlockMeta mI m' b := by
  intro blk0 hb0
  obtain ⟨blk1, hb1, e1, e2, e3, e4, e5⟩ := h blk0 hb0
  obtain ⟨blk2, hb2, ⟨c1, c2, c3, c4, c5⟩, _⟩ := hbe blk1 hb1
  exact ⟨blk2, hb2, c1.trans e1, c2.trans e2, c3.trans e3, c4.trans e4, c5.trans e5⟩

theorem ifr_por_byte {mI m m' : Mem} {b : BlockId} {off : Int64} {len lo hi : Nat}
    (h : PreservesOutsideRange mI m b off len) (hbe : IfByteEqOut m m' b lo hi)
    (hlo : off.toInt ≤ (lo : Int)) (hhi : (hi : Int) ≤ off.toInt + len) :
    PreservesOutsideRange mI m' b off len := by
  refine ⟨ifr_pbm_byte h.1 hbe, fun blk0 hb0 => ?_⟩
  obtain ⟨blk1, hb1, hby1⟩ := h.2 blk0 hb0
  obtain ⟨blk2, hb2, _, hby2⟩ := hbe blk1 hb1
  refine ⟨blk2, hb2, fun i hi' => (hby2 i ?_).trans (hby1 i hi')⟩
  rcases hi' with h' | h'
  · left; omega
  · right; omega

private theorem ifr_some_of_mIn {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os)
    (hw : ctx.iw.win? = none) {b : BlockId} (hs : (ctx.mIn.blocks b).isSome = true) :
    (m.blocks b).isSome = true := by
  have hmeta : ctx.MayWrite b → PreservesBlockMeta ctx.mIn m b := by
    rintro (rfl | ho | ⟨hpos, hob⟩ | hstk | hhd)
    · exact hf.sb_range.1
    · simp [InflateWitness.ownedList, hw] at ho; subst ho; exact hf.st_meta
    · cases hno : ctx.nextOut0 with
      | ptr ob oo =>
        have : ob = b := by simpa [IfCtx.outBlk?, hno, PtrBlock] using hob
        subst this
        exact (hf.out_range ob oo hpos hno).1
      | _ => simp [IfCtx.outBlk?, hno, PtrBlock] at hob
    · exact absurd hstk (ctx.not_stk_of_mIn hs)
    · exact hf.head_meta b hhd
  by_cases hw' : ctx.MayWrite b
  · obtain ⟨blk0, hb0⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨blk1, hb1, _⟩ := hmeta hw' blk0 hb0
    rw [hb1]; rfl
  · rw [hf.pres_other b hs hw']; exact hs

set_option maxHeartbeats 1000000 in
/-- **G33 transport**: the facts at the final memory of the window-allocating path. -/
theorem ifg33_trans (ctx : IfCtx) : IfG33Trans ctx := by
  intro s rv sf sv m' os' mF wb iw' m'' hc hok hinv hmsg hres hlf hpo hw hstw hww hfr hinvw hch
    hr1 hr2 hr3 hstrE hhead hq hte
  have hpo0 := hpo
  obtain ⟨⟨hos', hlibU, _⟩, sb2, soff2, iw2, mb, al, hhd2, hiw2, heff, hmb, hal⟩ := hpo
  have h2e : Val.ptr ctx.sb ctx.soff = .ptr sb2 soff2 := by simpa [ifUpdArgs, IfCtx.strm] using hhd2
  cases h2e
  have e2 : iw2 = ctx.iw := InflateStateInv.wit_eq hiw2 hinv
  subst e2
  have hmbE : ∀ b, ¬ mb b := fun b h => by have := hmb b h; rw [hw] at this; cases this
  obtain ⟨hnU, _, hpU, hmutU, _, halU⟩ := heff
  have htouch : ∀ b, TouchesBlock [(ctx.iw.stBid, 72, 84), (ctx.iw.stBid, 88, 96)] b →
      b = ctx.iw.stBid := by
    rintro b ⟨r, hr, hrb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact hrb.symm
  have hothU : ∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → m'.blocks b = s.mem.blocks b :=
    fun b hs h2 => hpU b hs (fun ht => h2 (htouch b ht)) (hmbE b) (fun h => h)
  obtain ⟨sblk, hsb, hsp, h0, hsize, _⟩ := hc.strm_bounds
  have hsbS : (s.mem.blocks ctx.sb).isSome = true := by rw [hsb]; rfl
  have hsbU : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hothU _ hsbS ctx.sb_ne_st
  obtain ⟨stblk, hstb, hstk, _, hstsz, _⟩ := hc.base.st_meta
  obtain ⟨stblkU, hstbU, hmetaU, _⟩ :=
    hmutU _ stblk hstb (Or.inl ⟨_, List.Mem.head _, rfl⟩) (fun h => h)
  have hstMU : PreservesBlockMeta s.mem m' ctx.iw.stBid := by
    intro blk hb
    rw [hstb] at hb; cases hb
    obtain ⟨e1, e2', e3, e4, e5⟩ := hmetaU
    exact ⟨stblkU, hstbU, e1, e2', e3, e4, e5⟩
  have hnewU : ∀ b blk, s.mem.blocks b = none → m'.blocks b = some blk →
      s.mem.nextBlock ≤ b ∧ ((blk.kind = .global ∧ blk.perm = .ro) ∨ b = wb) := by
    intro b blk hn hs
    obtain ⟨hge, _, hk⟩ := halU b blk hn hs
    refine ⟨hge, ?_⟩
    rcases hk with hro | ⟨ha, _, _⟩
    · exact Or.inl hro
    · obtain ⟨_, _, _, _, _, iw'', hinv3, hw3⟩ := hal b ha
      have e := hinv3.toPreReset.unique hinvw.toPreReset
      rw [e, hww] at hw3
      injection hw3 with h
      exact Or.inr h.symm
  -- stage frames
  have hsn : ((ctx.soff.toInt.toNat : Nat) : Int) = ctx.soff.toInt := Int.toNat_of_nonneg h0
  have hfW1 : IfFrameW ctx wb m' os' :=
    (IfFrameW.of_frame (wb := wb) hc.frame).step hos' hlibU hnU (fun b hs _ h2 => hothU b hs h2)
      (PreservesOutsideRange.congr1 hc.frame.sb_range hsbU) (hc.frame.st_meta.trans hstMU) hnewU
  obtain ⟨m1, m2, h1, h2, h3⟩ := hch
  have hsbU' : m'.blocks ctx.sb = some sblk := hsbU.trans hsb
  obtain ⟨blk1, hb1, ⟨ms1, _, mp1, _, _⟩, _⟩ := h1.2.2 sblk hsbU'
  obtain ⟨blk2, hb2, ⟨ms2, _, mp2, _, _⟩, _⟩ := h2.2.2 blk1 hb1
  have hfW2 : IfFrameW ctx wb m1 os' :=
    hfW1.step_mut h1 (Or.inl rfl) (by rw [hsbU']; rfl) (fun _ => ⟨by omega, by omega⟩) ctx.hsb_m0 ctx.hsb_err
  have hfW3 : IfFrameW ctx wb m2 os' :=
    hfW2.step_mut h2 (Or.inl rfl) (by rw [hb1]; rfl) (fun _ => ⟨by omega, by omega⟩) ctx.hsb_m0 ctx.hsb_err
  have hst2 : m2.blocks ctx.iw.stBid = some stblkU := by
    rw [h2.2.1 _ (Ne.symm ctx.sb_ne_st), h1.2.1 _ (Ne.symm ctx.sb_ne_st)]; exact hstbU
  have hfW4 : IfFrameW ctx wb mF os' :=
    hfW3.step_mut h3 (Or.inr rfl) (by rw [hst2]; rfl) (fun h => absurd h.symm ctx.sb_ne_st)
      (ctx.hfresh _ ctx.st_mem_owned).1 (ctx.hfresh _ ctx.st_mem_owned).2
  have hsbF : mF.blocks ctx.sb = some blk2 := (h3.2.1 _ ctx.sb_ne_st).trans hb2
  have hfW5 : IfFrameW ctx wb m'' os' :=
    hfW4.step rfl hq.lib hte.nb (fun b hs h1' h2' => hte.other b hs h1' h2')
      (ifr_por_byte hfW4.sb_range hte.sbe (by omega) (by omega)) (ifr_pbm_byte hfW4.st_meta hte.ste)
      (fun b blk hn hs => ⟨(hte.new b blk hn hs).2.2, Or.inl ⟨(hte.new b blk hn hs).1, (hte.new b blk hn hs).2.1⟩⟩)
  -- bounds
  have bU : ∃ sblk, m'.blocks ctx.sb = some sblk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ sblk.size :=
    ⟨sblk, hsbU', h0, hsize⟩
  have b1 : ∃ sblk, m1.blocks ctx.sb = some sblk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ sblk.size :=
    ⟨blk1, hb1, h0, by rw [ms1]; exact hsize⟩
  have bF : ∃ sblk, mF.blocks ctx.sb = some sblk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ sblk.size :=
    ⟨blk2, hsbF, h0, by rw [ms2, ms1]; exact hsize⟩
  -- stream fields away from the written ranges
  have hR : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 16 ∨ (24 ≤ fd.off ∧ fd.off + fd.sz ≤ 40) ∨ (48 ≤ fd.off ∧ fd.off + fd.sz ≤ 88)) →
      readField? ctx.prog.tags m'' ctx.strm "z_stream_s" fld =
        readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld := by
    intro fld fd hf hd
    have e5 := ifr_rf_sb hte.sbe bF hf (by omega)
    have e4 : readField? ctx.prog.tags mF ctx.strm "z_stream_s" fld =
        readField? ctx.prog.tags m2 ctx.strm "z_stream_s" fld :=
      readField?_congr_block _ (h3.2.1 _ ctx.sb_ne_st)
    have e3 := ifr_rf_sb (m := m1) (m' := m2) h2.2.2 b1 hf (by omega)
    have e2' := ifr_rf_sb (m := m') (m' := m1) h1.2.2 bU hf (by omega)
    have e1 : readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
        readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld := readField?_congr_block _ hsbU
    exact e5.trans (e4.trans (e3.trans (e2'.trans e1)))
  have hRN : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 16 ∨ (24 ≤ fd.off ∧ fd.off + fd.sz ≤ 40) ∨ (48 ≤ fd.off ∧ fd.off + fd.sz ≤ 88)) →
      readNatField? ctx.prog.tags m'' ctx.strm "z_stream_s" fld =
        readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld := by
    intro fld fd hf hd; unfold readNatField?; rw [hR fld fd hf hd]
  -- blocks other than the stream / state blocks
  have hO : ∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.sb → b ≠ ctx.iw.stBid →
      m''.blocks b = s.mem.blocks b := by
    intro b hs hb1' hb2'
    have e1 := hothU b hs hb2'
    have e2' : m1.blocks b = m'.blocks b := h1.2.1 b hb1'
    have e3 : m2.blocks b = m1.blocks b := h2.2.1 b hb1'
    have e4 : mF.blocks b = m2.blocks b := h3.2.1 b hb2'
    have hsF : (mF.blocks b).isSome = true := by rw [e4, e3, e2', e1]; exact hs
    exact (hte.other b hsF hb1' hb2').trans (e4.trans (e3.trans (e2'.trans e1)))
  have hglob : ∀ b blk, s.mem.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m''.blocks b = s.mem.blocks b := by
    intro b blk hb hk hp
    refine hO b (by rw [hb]; rfl) (fun h => ?_) (fun h => ?_)
    · subst h; rw [hsb] at hb; cases hb; rw [hsp] at hp; cases hp
    · subst h; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  have hrfmsg := hR "msg" ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩ (by zlib_schema_field_tac) (by decide)
  -- reads at s.mem
  have hh : rv.have_ < 2 ^ 32 := Nat.lt_of_le_of_lt hc.in_buf.1 hc.in_lt
  have hl : rv.left < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hc.left_le hc.out_le) hc.out_lt
  obtain ⟨rni, rai, _, rao⟩ := ifp_restored_reads hres hh hl
  -- the window block
  have hwo : wb ∈ iw'.ownedList := by simp [InflateWitness.ownedList, hww]
  obtain ⟨blkw, hbw, hkw, hpw⟩ := hinvw.owned_heap wb hwo
  have hwbs : s.mem.blocks wb = none := by
    cases h : s.mem.blocks wb with
    | none => rfl
    | some _ => rw [h] at hfr; cases hfr
  obtain ⟨_, _, hkw'⟩ := halU wb blkw hwbs hbw
  have halw : al wb := by
    rcases hkw' with ⟨hk, _⟩ | ⟨ha, _⟩
    · rw [hkw] at hk; cases hk
    · exact ha
  obtain ⟨_, hwm0, hwerr, hwsb, _, _⟩ := hal wb halw
  have hwst : wb ≠ ctx.iw.stBid := by
    have := hinvw.2.1 wb hww; rw [hstw] at this; exact this
  have hwbF : mF.blocks wb = some blkw := by
    rw [h3.2.1 _ hwst, h2.2.1 _ hwsb, h1.2.1 _ hwsb]; exact hbw
  have hwb'' : m''.blocks wb = some blkw := (hte.other wb (by rw [hwbF]; rfl) hwsb hwst).trans hwbF
  have hwIn : ctx.mIn.blocks wb = none := by
    cases h : ctx.mIn.blocks wb with
    | none => rfl
    | some _ =>
      have := ifr_some_of_mIn hc.frame hw (b := wb) (by rw [h]; rfl)
      rw [hwbs] at this; cases this
  -- the invariant at the new witness
  have hns : ctx.sb ∉ iw'.ownedList := by
    intro hm
    simp only [InflateWitness.ownedList, hww, Option.toList_some, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact ctx.sb_ne_st (h.trans hstw)
    · exact hwsb h.symm
  have hinv1 := ifr_inv_strm_lo hns hinvw h1 ⟨sblk, hsbU', hsp, h0, hsize⟩ (by omega)
  have hinv2 := ifr_inv_strm_lo hns hinv1 h2 ⟨blk1, hb1, mp1.trans hsp, h0, by rw [ms1]; exact hsize⟩
    (by omega)
  have hiwE : iw' = ⟨ctx.iw.stBid, some wb⟩ := by
    cases iw'; simp only at hstw hww; subst hstw hww; rfl
  rw [hiwE] at hinv2
  have hckF : ∃ c, readNatField? ctx.prog.tags mF (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c := by
    have hinv2c := hinv2
    rcases hinv2c with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨c, hck⟩, _⟩
    exact ⟨c, (ctx.st_readNat_pres h3 ⟨stblkU, hst2, by rw [hmetaU.1]; exact hstsz⟩
      (fld := "check") (by zlib_schema_field_tac) (Or.inl (by decide))).trans hck⟩
  have htotF : ∃ t, readNatField? ctx.prog.tags mF (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t := by
    obtain ⟨a, ha⟩ := hr3
    refine ⟨a.toNat, ?_⟩
    unfold readNatField?
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "total")]
    dsimp only
    rw [ha]; rfl
  have hinvF := ifr_inv_of_ckW hinv2 h3 (by decide) (by decide) hckF htotF
  have hns' : ctx.sb ∉ (⟨ctx.iw.stBid, some wb⟩ : InflateWitness).ownedList := hiwE ▸ hns
  have hinv'' := hte.invT (some wb) hns' hinvF
  rw [← hiwE] at hinv''
  -- head
  have hhU := ifuw_rf_pres (fld := "head") hpo0 rfl hc.base.s_state (by zlib_schema_field_tac) (by decide)
  have hst1 : m1.blocks ctx.iw.stBid = m'.blocks ctx.iw.stBid := h1.2.1 _ (Ne.symm ctx.sb_ne_st)
  have hst2' : m2.blocks ctx.iw.stBid = m1.blocks ctx.iw.stBid := h2.2.1 _ (Ne.symm ctx.sb_ne_st)
  have hhF : readField? ctx.prog.tags mF (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "head" :=
    ctx.st_read_pres h3 ⟨stblkU, hst2, by rw [hmetaU.1]; exact hstsz⟩ (fld := "head")
      (by zlib_schema_field_tac) (Or.inr (by decide))
  have hstmF : StBlockMeta mF ctx.iw.stBid :=
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_mut h3)).1
      ((ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_eq hst2')).1
        ((ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_eq hst1)).1
          ((ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (fun blk hb => by
            rw [hstb] at hb; cases hb; exact ⟨stblkU, hstbU, hmetaU⟩)).1 hc.base.st_meta)))
  have hh'' := ifr_rf_st (fld := "head") hte.ste hstmF (by zlib_schema_field_tac) (Or.inr (by decide))
  refine ⟨hfW5, hinv'', ifr_msgOk hmsg hrfmsg hglob, (hstrE.congr hrfmsg hglob).toStr,
    (hR "next_in" ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩
      (by zlib_schema_field_tac) (by decide)).trans rni,
    (hRN "avail_in" ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩ (by zlib_schema_field_tac)
      (by decide)).trans rai,
    (hRN "avail_out" ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩ (by zlib_schema_field_tac)
      (by decide)).trans rao,
    hc.in_buf.congr (fun b hfor hs => hO b hs hfor.2.1 (fun h => hfor.1 (h ▸ ctx.st_mem_owned))),
    ?_, ?_, ?_, hwIn, hwm0, hwerr, fun blk hb => by rw [hwb''] at hb; cases hb; exact ⟨hkw, hpw⟩⟩
  · obtain ⟨a, ha⟩ := hr1
    refine ⟨a.toNat, ?_⟩
    rw [ifr_rnf_sb (fd := ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩) hte.sbe bF
      (by zlib_schema_field_tac) (Or.inl (by dsimp only; omega))]
    unfold readNatField?
    rw [readField?_strm_eq (ctx := ctx) (fld := "total_in")]
    dsimp only
    rw [ha]; rfl
  · obtain ⟨a, ha⟩ := hr2
    refine ⟨a.toNat, ?_⟩
    rw [ifr_rnf_sb (fd := ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩) hte.sbe bF
      (by zlib_schema_field_tac) (Or.inl (by dsimp only; omega))]
    unfold readNatField?
    rw [readField?_strm_eq (ctx := ctx) (fld := "total_out")]
    dsimp only
    rw [ha]; rfl
  · rw [hh'', hhF, readField?_congr_block _ hst2', readField?_congr_block _ hst1, hhU]
    exact hhead

end Zlib.Proof.InflateMain
