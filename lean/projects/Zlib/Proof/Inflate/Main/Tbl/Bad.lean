import Zlib.Proof.Inflate.Main.Tbl.Exit

/-!
# `Zlib.Proof.InflateMainTblBad` — LENLENS: the BAD exit after `inflate_table(CODES, ...)` fails

`tl_lenlens_bad_head`: after `strm->msg = "invalid code lengths set"; state->mode = BAD;` the shared
head `IfHead` holds in mode BAD (terminal, measure 0).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

/-- `state`, `zalloc`, `zfree`, `opaque` survive a stream-cell write below offset 56. -/
theorem tl_strm4_pres {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hsblk : ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧ 0 ≤ ctx.soff.toInt ∧
      ctx.soff.toInt.toNat + 112 ≤ sblk.size)
    (hhi : hi ≤ ctx.soff.toInt.toNat + 56) :
    ∀ f ∈ (["state", "zalloc", "zfree", "opaque"] : List String),
      readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" f =
        readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" f := by
  obtain ⟨sblk, hsb, _, h0, hsize⟩ := hsblk
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have hza : sizeofTy ctx.prog.tags (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
      false)) = 8 := by rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hzf : sizeofTy ctx.prog.tags (.typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false)) = 8 := by
    rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hop : sizeofTy ctx.prog.tags (.typedef "voidpf" (.ptr .void)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_ptr _ _
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ctx.strm_field_pres (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
      hsb h0 hsize hmut (by rw [h8p]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
        false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hza]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hzf]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hop]; decide) (Or.inl (by dsimp only; omega))

/-- Flat fields at the BAD exit of LENLENS. -/
def tlBadF (sf : IfFields) (nx c : Val) (L : Nat) : IfFields :=
  { sf with mode := BitVec.ofNat 32 M_BAD, snext := nx, lencode := c, distcode := c, lenbits := BitVec.ofNat 32 L }

theorem tl_lenlens_bad_head {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv1 sv : IfStkVals}
    {s1 s' : SymState} {m3 m3r : Mem} {x r : BitVec 32} {nx : Val} {L : Nat} {bid : BlockId}
    (hh1 : IfHead ctx rv sf sv1 s1) (hm1 : sf.mode.toNat = 16197)
    (hc' : IfCore ctx { rv with ret := .int .i32 r }
      (tlBadF { sf with shave := x } nx (.ptr ctx.iw.stBid 1384) L) sv s')
    (hmutA : MemMutRange s1.mem m3 ctx.iw.stBid 120 8312)
    (hroA : ROExt m3 m3r)
    (hchain : IfBadChain ctx m3r s'.mem)
    (hbin : ctx.mIn.blocks bid = none)
    (hrd : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0))
    (hblkm : ∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)
    (hcs : CString s'.mem (.ptr bid 0))
    (hnx : ∃ ni : Nat, ni ≤ 1732 ∧ nx = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni))) :
    IfHead ctx { rv with ret := .int .i32 r } (tlBadF { sf with shave := x } nx (.ptr ctx.iw.stBid 1384) L)
      sv s' ∧ ifMeas ctx s' = 0 := by
  have hc1 := hh1.core
  obtain ⟨mA, mB, hro0, hmutS, hmutT⟩ := hchain
  have hro : ROExt m3 mA := ROExt.trans hroA hro0
  have hstb1 := hc1.st_blk8328
  have hstb3 := tl_st_blk_of_mut hmutA hstb1
  obtain ⟨stb3, hb3, _⟩ := hstb3
  have hstA : mA.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid := hro.2.1 _ (mem_lt_nextBlock hb3)
  have hstB : mB.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid :=
    (hmutS.2.1 _ (Ne.symm ctx.sb_ne_st)).trans hstA
  obtain ⟨sblk, hsb1, hsp, h0, hsize, _⟩ := hc1.strm_bounds
  have hsb3 : m3.blocks ctx.sb = some sblk := (hmutA.2.1 _ ctx.sb_ne_st).trans hsb1
  have hsbA : mA.blocks ctx.sb = some sblk := by rw [hro.2.1 _ (mem_lt_nextBlock hsb3)]; exact hsb3
  -- blocks other than the state and stream cells that existed at `s1`
  have hne : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → (s1.mem.blocks b).isSome = true →
      s'.mem.blocks b = s1.mem.blocks b := by
    intro b hb hbs hsome
    have h3 : m3.blocks b = s1.mem.blocks b := hmutA.2.1 b hb
    have hlt : b < m3.nextBlock := by
      rcases Option.isSome_iff_exists.mp (h3 ▸ hsome) with ⟨blk, hblk⟩
      exact mem_lt_nextBlock hblk
    rw [hmutT.2.1 b hb, hmutS.2.1 b hbs, hro.2.1 b hlt, h3]
  have sa := hc'.state_at
  have rHV := IfStateAt.readNat_u32 sa (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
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
  have hmd' : readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16209 := by rw [hc'.readNat_mode]; rfl
  have hcl : TlModeCl ctx.prog.tags s'.mem ctx.iw := by
    intro mode hmd
    rw [hmd'] at hmd; injection hmd with hmd; subst hmd
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h.2 (by decide)⟩
  have hkeep : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      TlKeep fd.off →
      readField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s1.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld := fun fld fd hf hd =>
    (tl_keep_of_mut hmutT ⟨stb3, by rw [hstB]; exact hb3, by
        obtain ⟨_, hb', hsz'⟩ := tl_st_blk_of_mut hmutA hstb1; rw [hb3] at hb'; cases hb'; exact hsz'⟩
        (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) fld hf hd).trans
      ((readField?_congr_block _ hstB).trans
        (tl_keep_of_mut hmutA hstb1 (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩) fld hf hd))
  have hstrm : ∀ f ∈ (["state", "zalloc", "zfree", "opaque"] : List String),
      readField? ctx.prog.tags s'.mem (.ptr ctx.sb ctx.soff) "z_stream_s" f =
        readField? ctx.prog.tags s1.mem (.ptr ctx.sb ctx.soff) "z_stream_s" f := fun f hf => by
    rw [readField?_congr_block _ (hmutT.2.1 _ ctx.sb_ne_st),
      tl_strm4_pres hmutS ⟨sblk, hsbA, hsp, h0, hsize⟩ (by omega) f hf,
      readField?_congr_block _ ((hro.2.1 _ (mem_lt_nextBlock hsb3)).trans (hmutA.2.1 _ ctx.sb_ne_st))]
  obtain ⟨stb5, hstb5, hk5, hp5, hsz5, hal5, _⟩ := hc'.base.st_meta
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem (.ptr ctx.sb ctx.soff) ctx.iw :=
    tlInv_rebuild hh1.inv ⟨stb5, hstb5, hk5, hp5, hsz5, hal5⟩ hstrm hkeep
      (fun wb hw => hne wb (hc1.base.win_ne wb hw)
        (fun he => ctx.hsb_not_own (by rw [← he]; simp [InflateWitness.ownedList, hw]))
        (by obtain ⟨hs, _⟩ := hc1.base.win_blk wb hw
            rw [hc1.base.win_blk wb hw |>.2]; exact hs))
      hmd' (by decide)
      (fun _ w hw => InflateStateInv.wbits8 hh1.inv hc1.readNat_mode (by rw [hm1]; decide) hw)
      ⟨_, _, _, _, _, _, rLB, rDB, rNC, rNL, rND, rHV⟩
      (by
        obtain ⟨ni, hni, rfl⟩ := hnx
        exact ⟨ni, hni, tl_readField_st sa (get := fun sf => sf.snext) (by zlib_schema_field_tac)
          (by simp [ifFieldTable])⟩)
      ⟨_, _, tl_readField_st sa (get := fun sf => sf.lencode) (by zlib_schema_field_tac)
          (by simp [ifFieldTable]),
        tl_readField_st sa (get := fun sf => sf.distcode) (by zlib_schema_field_tac)
          (by simp [ifFieldTable]),
        Or.inl ⟨rfl, 0, rfl, Nat.zero_le _⟩⟩
      hcl
  have ht : IfTotals ctx s'.mem := by
    refine IfTotals.of_sb_eq ?_ (hmutT.2.1 _ ctx.sb_ne_st)
    refine IfTotals.of_sb_mut (IfTotals.of_sb_eq hh1.lf.2.2 ?_) hmutS (Nat.le_refl _)
      ⟨sblk, hsbA, h0, hsize⟩
    exact (hro.2.1 _ (mem_lt_nextBlock hsb3)).trans (hmutA.2.1 _ ctx.sb_ne_st)
  refine ⟨tl_head_mk hh1 (by rw [hm1]; decide) hc' hinv' (IfMsgOk.of_fresh hrd hbin hblkm)
    (by simp only [tlBadF]; decide) (fun h => absurd (by simp only [tlBadF]; rfl) h) rfl
    (Nat.le_refl _) rfl rfl hne ht rfl (tl_mc_lit hbin hrd hblkm hcs), ?_⟩
  rw [hc'.ifMeas_eq']
  simp only [tlBadF]
  rfl

end Zlib.Proof.InflateMain.Tbl
