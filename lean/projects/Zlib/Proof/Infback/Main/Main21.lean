import Zlib.Proof.Infback.Main.Main20

/-!
# `Zlib.Proof.InfbackMain21` — `TypedCell` of the stream and `InflateBackInv` across the prologue
writes (`strm->msg`, `state->mode/last/whave`, the `next` stack cell)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Stream cell and witness invariant at a memory (the parts of `IbCore` the prologue maintains). -/
def IbSbSt (ctx : IbCtx) (m : Mem) : Prop :=
  TypedCell ctx.prog.tags m (.ptr ctx.sb 0) (.structTy "z_stream_s") ∧
  InflateBackInv ctx.prog.tags m (.ptr ctx.sb 0) ctx.ibw

theorem IbSbSt.step_other {ctx : IbCtx} {m m' : Mem} {b : BlockId} {lo hi : Nat}
    (h : IbSbSt ctx m) (hmut : MemMutRange m m' b lo hi)
    (h1 : b ≠ ctx.sb) (h2 : b ≠ ctx.ibw.stBid) (h3 : b ≠ ctx.ibw.winBid) : IbSbSt ctx m' := by
  have hsb := hmut.2.1 _ h1.symm
  exact ⟨TypedCell.congr_block hsb h.1,
    InflateBackInv.congr_blocks (hmut.2.1 _ h2.symm) (Writable.congr_block (hmut.2.1 _ h3.symm) h.2.2.2.2.2.2.1)
      ⟨readField?_congr_block _ hsb, readField?_congr_block _ hsb,
       readField?_congr_block _ hsb, readField?_congr_block _ hsb⟩ h.2⟩

theorem IbSbSt.step_sb {ctx : IbCtx} {m m' : Mem} {lo hi : Nat}
    (h : IbSbSt ctx m) (hmut : MemMutRange m m' ctx.sb lo hi) (hdisj_inv : hi ≤ 56 ∨ 88 ≤ lo) :
    IbSbSt ctx m' := by
  obtain ⟨hne_st, hne_win, _⟩ := ctx.blocks_disj
  rcases h.1 with ⟨_, _, sblk, hinj, hsb, hsp, hsin, hsal⟩; cases hinj
  obtain ⟨sblk', hsb', hmeta, _⟩ := hmut.2.2 sblk hsb
  have hok_z := zStreamLayoutOK_of_init ctx.h
  have hsz112 : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 := hok_z.sizeEq
  have hsbsz := (inBounds_iff.mp hsin).2
  rw [hsz112] at hsbsz
  have h0tn : (0 : Int64).toInt.toNat = 0 := rfl
  rw [h0tn, Nat.zero_add] at hsbsz
  have hrf_unch : ∀ (fld : String) (fd : FieldDesc),
      zStreamSchema.field? fld = some fd → (56 ≤ fd.off ∧ fd.off + fd.sz ≤ 88) →
      readField? ctx.prog.tags m' (.ptr ctx.sb 0) "z_stream_s" fld =
        readField? ctx.prog.tags m (.ptr ctx.sb 0) "z_stream_s" fld := by
    intro fld fd hfd hrng
    rw [readField?_z_stream_eq hfd, readField?_z_stream_eq hfd]
    obtain ⟨hm, _⟩ := StructSchema.field?_mem hfd
    have hfb := (hok_z.fieldMeta hm).2.1
    have hsz_ty := (hok_z.fieldSizesAligns fd hm).1
    have h112_z : zStreamSchema.size = 112 := rfl
    rw [h112_z] at hfb
    have hoff : (Int64.ofNat fd.off).toInt = (fd.off : Int) := int64_ofNat_toInt (by omega)
    have htn : (Int64.ofNat fd.off).toInt.toNat = fd.off := by rw [hoff]; rfl
    exact readVal_eq_of_memMutRange_disjoint_ib hmut hsb (by rw [hoff]; omega)
      (by rw [htn, hsz_ty]; omega)
      (by rw [htn, hsz_ty]; rcases hdisj_inv with h1 | h2 <;> omega)
  exact ⟨⟨ctx.sb, 0, sblk', rfl, hsb', hmeta.2.2.1.trans hsp,
      by simpa [Mem.inBounds, hmeta.1] using hsin,
      by simpa [Mem.isAligned, hmeta.2.2.2.2] using hsal⟩,
    InflateBackInv.congr_blocks (hmut.2.1 _ hne_st.symm)
      (Writable.congr_block (hmut.2.1 _ hne_win.symm) h.2.2.2.2.2.2.1)
      ⟨hrf_unch "state" _ (by zlib_schema_field_tac) (by decide),
       hrf_unch "zalloc" _ (by zlib_schema_field_tac) (by decide),
       hrf_unch "zfree" _ (by zlib_schema_field_tac) (by decide),
       hrf_unch "opaque" _ (by zlib_schema_field_tac) (by decide)⟩ h.2⟩

theorem IbSbSt.step_st {ctx : IbCtx} {m m' : Mem} {lo hi : Nat}
    (h : IbSbSt ctx m) (hmut : MemMutRange m m' ctx.ibw.stBid lo hi)
    (hdisj_inv : (hi ≤ 32 ∨ (36 ≤ lo ∧ hi ≤ 68) ∨ (76 ≤ lo ∧ hi ≤ 80) ∨ (96 ≤ lo ∧ hi ≤ 8312)))
    (hwh : ∃ wh, readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" "whave" = some wh ∧
      wh ≤ 2 ^ ctx.ibw.wbits) :
    IbSbSt ctx m' := by
  obtain ⟨hne_st, _, hwin_ne_st⟩ := ctx.blocks_disj
  obtain ⟨stblk, hstb, hstk_kind, hstperm, hstsz, hstal⟩ := h.2.1
  obtain ⟨stblk', hstb', hmeta, _⟩ := hmut.2.2 stblk hstb
  have hok_s := inflateStateLayoutOK_of_init ctx.h
  have h8328_s : inflateStateSchema.size = 8328 := rfl
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have hrf_unch : ∀ (fld : String) (fd : FieldDesc),
      inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.ibw.stBid 0) "inflate_state" fld := by
    intro fld fd hfd hrng
    rw [readField?_inflate_state_eq hfd, readField?_inflate_state_eq hfd]
    obtain ⟨hm, _⟩ := StructSchema.field?_mem hfd
    have hfb := (hok_s.fieldMeta hm).2.1
    have hfs := (hok_s.fieldSizesAligns fd hm).1
    have hoff : (Int64.ofNat fd.off).toInt = (fd.off : Int) := int64_ofNat_toInt (by omega)
    exact readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [hoff]; omega)
      (by rw [hoff, hfs]; omega) (by rw [hoff, hfs]; omega)
  have hrnf_unch : ∀ (fld : String) (fd : FieldDesc),
      inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.ibw.stBid 0) "inflate_state" fld := by
    intro fld fd hfd hrng; unfold readNatField?; rw [hrf_unch fld fd hfd hrng]
  rcases h.2 with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, hwin_f, hwbits_f, hwsize_f, hwnext_f, _, hsane_f,
    hdmax_f⟩
  have hsb_eq := hmut.2.1 ctx.sb hne_st
  refine ⟨TypedCell.congr_block hsb_eq h.1,
    ⟨stblk', hstb', hmeta.2.2.2.1.trans hstk_kind, hmeta.2.2.1.trans hstperm,
      by rw [hmeta.1]; exact hstsz, by rw [hmeta.2.1]; exact hstal⟩,
    h1, h2, h3, h4, Writable.congr_block (hmut.2.1 _ hwin_ne_st) h5,
    (readField?_congr_block _ hsb_eq).trans h6,
    (readField?_congr_block _ hsb_eq).trans h7,
    (readField?_congr_block _ hsb_eq).trans h8,
    let ⟨op, hop, hty⟩ := h9; ⟨op, (readField?_congr_block _ hsb_eq).trans hop, hty⟩,
    (hrf_unch "window" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hwin_f,
    (hrnf_unch "wbits" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hwbits_f,
    (hrnf_unch "wsize" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hwsize_f,
    (hrnf_unch "wnext" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hwnext_f,
    hwh,
    (hrnf_unch "sane" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hsane_f,
    (hrnf_unch "dmax" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hdmax_f⟩

end Zlib.Proof.Infback
