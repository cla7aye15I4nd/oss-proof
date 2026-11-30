import Zlib.Proof.Inflate.Main.Tbl.Lens2

/-!
# `Zlib.Proof.InflateMainTblLens3` — the BAD exits after the LENS / DISTS calls

* `tl_roext_mmr`: an `ROExt` step followed by a write of one old block commute
  (`ROExt a b → MemMutRange b c st lo hi → ∃ d, MemMutRange a d st lo hi ∧ ROExt d c`).
* `tl_bad_head_tbl`: the shared head in mode BAD after `strm->msg = …; state->mode = BAD;`
  from a CODELENS head `hh` and an intermediate state whose `state` block differs from the head's
  only in `[120, 8312)` (plus read-only extensions), with `lencode` / `distcode` / `next` inside
  `codes`.  The invariant is rebuilt from `hh.inv` (`tlInv_rebuild`), not from the intermediate
  state (whose mode-16198 clause no longer holds).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_roext_mmr {a b c : Mem} {st : BlockId} {lo hi : Nat}
    (hro : ROExt a b) (hmut : MemMutRange b c st lo hi) (hlt : st < a.nextBlock) :
    ∃ d, MemMutRange a d st lo hi ∧ ROExt d c ∧ d.blocks st = c.blocks st := by
  refine ⟨⟨fun x => if x = st then c.blocks x else a.blocks x, a.nextBlock, fun x hx => ?_⟩,
    ⟨Nat.le_refl _, fun x hx => by simp [hx], fun blk hb => ?_⟩,
    ⟨Nat.le_trans hro.1 hmut.1, fun x hx => ?_, fun x blk hx h => ?_⟩, by simp⟩
  · have hne : x ≠ st := fun h => by subst h; exact absurd hlt (Nat.not_lt.mpr hx)
    simp only [hne, ↓reduceIte]; exact a.fresh x hx
  · have hbb : b.blocks st = some blk := by rw [hro.2.1 st hlt]; exact hb
    obtain ⟨blk', h1, hm, hby⟩ := hmut.2.2 blk hbb
    exact ⟨blk', by simpa using h1, hm, hby⟩
  · by_cases hxs : x = st
    · subst hxs; simp
    · simp only [hxs, ↓reduceIte]
      rw [hmut.2.1 x hxs, hro.2.1 x hx]
  · have hne : x ≠ st := fun h => by subst h; exact absurd hlt (Nat.not_lt.mpr hx)
    rw [hmut.2.1 x hne] at h
    exact hro.2.2 x blk hx h

theorem tl_bad_head_tbl {ctx : IfCtx} {rv rv1 : IfRegs} {sf sf1 : IfFields} {sv : IfStkVals}
    {s s1 s' : SymState} {bid : BlockId} {m3 : Mem}
    (hh : IfHead ctx rv sf sv s) (hm : sf.mode.toNat = 16198)
    (hmutA : MemMutRange s.mem m3 ctx.iw.stBid 120 8312) (hroA : ROExt m3 s1.mem)
    (hstA : s1.mem.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid)
    (hout : rv1.out = rv.out) (hhv : rv1.have_ ≤ rv.have_)
    (hhead : sf1.head = sf.head) (hws : sf1.wsize = sf.wsize)
    (hlc : sf1.lencode = .ptr ctx.iw.stBid 1384)
    (hdc : ∃ doff : Nat, sf1.distcode = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732)
    (hnx : ∃ ni : Nat, ni ≤ 1732 ∧ sf1.snext = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni)))
    (hc' : IfCore ctx rv1 { sf1 with mode := BitVec.ofNat 32 M_BAD } sv s')
    (hch : IfBadChain ctx s1.mem s'.mem) (hbin : ctx.mIn.blocks bid = none)
    (hrd : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0))
    (hblkm : ∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)
    (hcs : CString s'.mem (.ptr bid 0)) (hlft : rv1.left = rv.left) :
    IfHead ctx rv1 { sf1 with mode := BitVec.ofNat 32 M_BAD } sv s' := by
  have hc := hh.core
  obtain ⟨mA, mB, hro, hmutS, hmutT⟩ := hch
  obtain ⟨sblk, hsb, hsp, h0, hsize, _⟩ := hc.strm_bounds
  have hstb1 := hc.st_blk8328
  have hstb3 := tl_st_blk_of_mut hmutA hstb1
  have hlt_st : ctx.iw.stBid < m3.nextBlock := by
    obtain ⟨blk, hb, _⟩ := hstb3; exact mem_lt_nextBlock hb
  -- other blocks
  have hne3 : ∀ b, b ≠ ctx.iw.stBid → (s.mem.blocks b).isSome = true → s1.mem.blocks b = s.mem.blocks b :=
    fun b hb hs => by
      have h3 : m3.blocks b = s.mem.blocks b := hmutA.2.1 b hb
      have hlt : b < m3.nextBlock := by
        rcases Option.isSome_iff_exists.mp (h3 ▸ hs) with ⟨blk, hblk⟩
        exact mem_lt_nextBlock hblk
      rw [hroA.2.1 b hlt, h3]
  have hsb1 : s1.mem.blocks ctx.sb = s.mem.blocks ctx.sb := hne3 _ ctx.sb_ne_st (by rw [hsb]; rfl)
  have hsbA : mA.blocks ctx.sb = s.mem.blocks ctx.sb := by
    rw [hro.2.1 _ (mem_lt_nextBlock (hsb1.trans hsb)), hsb1]
  have hsbA' : mA.blocks ctx.sb = some sblk := hsbA.trans hsb
  have hsbB : s'.mem.blocks ctx.sb = mB.blocks ctx.sb := hmutT.2.1 _ ctx.sb_ne_st
  have hstB : mB.blocks ctx.iw.stBid = mA.blocks ctx.iw.stBid := hmutS.2.1 _ (Ne.symm ctx.sb_ne_st)
  have hstA1 : mA.blocks ctx.iw.stBid = s1.mem.blocks ctx.iw.stBid := by
    obtain ⟨blk, hb, _⟩ := hstb3
    exact hro.2.1 _ (mem_lt_nextBlock (hstA.trans hb))
  have hstbB : ∃ blk, mB.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := by
    rw [hstB, hstA1, hstA]; exact hstb3
  have hneAll : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → (s.mem.blocks b).isSome = true →
      s'.mem.blocks b = s.mem.blocks b := fun b hb hbs hs => by
    have hlt : b < s1.mem.nextBlock := by
      rcases Option.isSome_iff_exists.mp hs with ⟨blk, hblk⟩
      exact mem_lt_nextBlock ((hne3 b hb hs).trans hblk)
    rw [hmutT.2.1 b hb, hmutS.2.1 b hbs, hro.2.1 b hlt, hne3 b hb hs]
  -- stream fields
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have hza : sizeofTy ctx.prog.tags (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
      false)) = 8 := by rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hzf : sizeofTy ctx.prog.tags (.typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false)) = 8 := by
    rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hop : sizeofTy ctx.prog.tags (.typedef "voidpf" (.ptr .void)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_ptr _ _
  have hstrm : ∀ f ∈ (["state", "zalloc", "zfree", "opaque"] : List String),
      readField? ctx.prog.tags s'.mem (.ptr ctx.sb ctx.soff) "z_stream_s" f =
        readField? ctx.prog.tags s.mem (.ptr ctx.sb ctx.soff) "z_stream_s" f := by
    intro f hf
    have hA : ∀ f, readField? ctx.prog.tags mA (.ptr ctx.sb ctx.soff) "z_stream_s" f =
        readField? ctx.prog.tags s.mem (.ptr ctx.sb ctx.soff) "z_stream_s" f :=
      fun f => readField?_congr_block _ hsbA
    rw [readField?_congr_block _ hsbB, ← hA f]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ctx.strm_field_pres (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
        hsbA' h0 hsize hmutS (by rw [h8p]; decide) (Or.inl (by dsimp only; omega))
    · exact ctx.strm_field_pres (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
          [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
          false), 8, 8⟩)
        hsbA' h0 hsize hmutS (by rw [hza]; decide) (Or.inl (by dsimp only; omega))
    · exact ctx.strm_field_pres (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
          [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
        hsbA' h0 hsize hmutS (by rw [hzf]; decide) (Or.inl (by dsimp only; omega))
    · exact ctx.strm_field_pres (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
        hsbA' h0 hsize hmutS (by rw [hop]; decide) (Or.inl (by dsimp only; omega))
  -- state fields kept
  have hkeep : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      TlKeep fd.off →
      readField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld := fun fld fd hf hd =>
    (tl_keep_of_mut hmutT hstbB (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) fld hf hd).trans
      ((readField?_congr_block _ (hstB.trans (hstA1.trans hstA))).trans
        (tl_keep_of_mut hmutA hstb1 (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩) fld hf hd))
  have sa := hc'.state_at
  have rLB := IfStateAt.readNat_u32 sa (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rDB := IfStateAt.readNat_u32 sa (fld := "distbits") (off := 140) (get := fun sf => sf.distbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rNC := IfStateAt.readNat_u32 sa (fld := "ncode") (off := 144) (get := fun sf => sf.ncode)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rNL := IfStateAt.readNat_u32 sa (fld := "nlen") (off := 148) (get := fun sf => sf.nlen)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rND := IfStateAt.readNat_u32 sa (fld := "ndist") (off := 152) (get := fun sf => sf.ndist)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rHV := IfStateAt.readNat_u32 sa (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rLC := tl_readField_st sa (fld := "lencode") (get := fun sf => sf.lencode) (by zlib_schema_field_tac)
    (by simp [ifFieldTable])
  have rDC := tl_readField_st sa (fld := "distcode") (get := fun sf => sf.distcode) (by zlib_schema_field_tac)
    (by simp [ifFieldTable])
  have rNX := tl_readField_st sa (fld := "next") (get := fun sf => sf.snext) (by zlib_schema_field_tac)
    (by simp [ifFieldTable])
  dsimp only at rLC rDC rNX
  have hmdB : readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some M_BAD := by rw [hc'.readNat_mode]; rfl
  have hcl : TlModeCl ctx.prog.tags s'.mem ctx.iw := by
    intro mode hmd
    rw [hmdB] at hmd; injection hmd with hmd; subst hmd
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  obtain ⟨stb5, hstb5, hk5, hp5, hsz5, hal5, _⟩ := hc'.base.st_meta
  obtain ⟨doff, hdoff, hdoff'⟩ := hdc
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem (.ptr ctx.sb ctx.soff) ctx.iw :=
    tlInv_rebuild hh.inv ⟨stb5, hstb5, hk5, hp5, hsz5, hal5⟩ hstrm hkeep
      (fun wb hw => hneAll wb (hc.base.win_ne wb hw)
        (fun h => ctx.hsb_not_own (h ▸ by simp [InflateWitness.ownedList, hw]))
        (by rw [(hc.base.win_blk wb hw).2]; exact (hc.base.win_blk wb hw).1)) hmdB (by decide)
      (fun _ w hw => InflateStateInv.wbits8 hh.inv hc.readNat_mode (by rw [hm]; decide) hw)
      ⟨_, _, _, _, _, _, rLB, rDB, rNC, rNL, rND, rHV⟩
      (by obtain ⟨ni, hni, hni'⟩ := hnx; exact ⟨ni, hni, rNX.trans (by rw [hni'])⟩)
      ⟨_, _, rLC, rDC, Or.inl ⟨hlc, doff, hdoff, hdoff'⟩⟩
      hcl
  have hTB : IfTotals ctx mB := (hh.lf.2.2.of_sb_eq hsbA).of_sb_mut hmutS (Nat.le_refl _)
    ⟨sblk, hsbA', h0, hsize⟩
  exact tl_head_mk hh (by rw [hm]; decide) hc' hinv' (IfMsgOk.of_fresh hrd hbin hblkm)
    (by dsimp only; decide) (fun h => absurd rfl h) hout hhv hhead hws
    (fun b hb hbs hs => hneAll b hb hbs hs) (hTB.of_sb_eq hsbB) hlft (tl_mc_lit hbin hrd hblkm hcs)

end Zlib.Proof.InflateMain.Tbl
