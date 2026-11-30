import Zlib.Proof.Inflate.Main.Head.Rest

/-!
# `Zlib.Proof.InflateMainHeadDone` — stores into the caller's `gz_header` cell

* `IfInBuf.congr_in` / `IfOutBuf.congr_out`: buffer facts only depend on the input / output block.
* `IfCore.step_head_mut`: a write inside an entry header block (`IfHeadBlk … mIn`) keeps `IfCore`.
* `IfHeadOk.step_cell`: a write into the header cell outside `[24, 68)` (the pointer / length
  fields) keeps `IfHeadOk`.
* `InflateStateInv.step_head` / `IfMsgOk.step_head`: the other loop facts survive such writes.
* `vc_head_done_store` + `headDoneVC_holds`: `if (state->head != Z_NULL) state->head->done = -1;`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

theorem IfInBuf.congr_in {ctx : IfCtx} {m m' : Mem} {h : Nat} {nx : Val}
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

theorem IfOutBuf.congr_out {ctx : IfCtx} {m m' : Mem} {left : Nat} {put : Val}
    (hob : IfOutBuf ctx m left put)
    (heq : 0 < ctx.availOut0 → ∀ b, PtrBlock ctx.nextOut0 = some b → m'.blocks b = m.blocks b) :
    IfOutBuf ctx m' left put := by
  obtain ⟨hle, hrel, hwr, hrd⟩ := hob
  refine ⟨hle, hrel, ?_, ?_⟩
  · rcases hwr with h0 | hw
    · exact Or.inl h0
    · by_cases h0 : ctx.availOut0 = 0
      · exact Or.inl h0
      · rcases hw with ⟨b, off, blk, hp, hb, hperm, hin⟩
        exact Or.inr ⟨b, off, blk, hp, (heq (by omega) b (by rw [hp]; rfl)).trans hb, hperm, hin⟩
  · rcases hrd with h0 | hr
    · exact Or.inl h0
    · by_cases hz : ctx.availOut0 - left = 0
      · exact Or.inl hz
      rcases hr with ⟨b, off, blk, hp, hb, hin, hcon⟩
      exact Or.inr ⟨b, off, blk, hp, (heq (by omega) b (by rw [hp]; rfl)).trans hb, hin, hcon⟩

/-- A `gz_header` cell (80 bytes) is not the 4-byte errno block. -/
theorem IfFrame.headCell_ne_errno {ctx : IfCtx} {m : Mem} {os : OSState} (hf : IfFrame ctx m os)
    {hb : BlockId} {ho : Int64}
    (htc : TypedCell ctx.prog.tags m (.ptr hb ho) (.structTy "gz_header_s")) : hb ≠ os.errnoBlk := by
  obtain ⟨_, _, blk, hp, hbk, _, hin, _⟩ := htc
  injection hp with e1 e2; subst e1 e2
  have hsz : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 := (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  rw [hsz] at hin
  exact hf.ne_errno_of_inBounds hbk hin (by decide)

/-- A write inside an entry header block keeps `IfCore`. -/
theorem IfCore.step_head_mut {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} {hb : BlockId} {lo hi : Nat}
    (hc : IfCore ctx rv sf sv s) (hmut : MemMutRange s.mem m' hb lo hi)
    (hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb)
    (hsome : (s.mem.blocks hb).isSome = true)
    (herr : hb = s.os.errnoBlk → BytesConcAt m' hb lo hi) :
    IfCore ctx rv sf sv { s with mem := m' } := by
  obtain ⟨⟨hblk0, hm0, _⟩, hne_sb, hne_own, hne_out, hne_in⟩ := ctx.hheadBlks hb hhb
  have hne_st : ctx.iw.stBid ≠ hb := fun h => hne_own (h ▸ ctx.st_mem_owned)
  have hsb : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hmut.2.1 _ (fun h => hne_sb h.symm)
  have hst : m'.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid := hmut.2.1 _ hne_st
  have hnstk : hb ∉ ctx.stkBlks := ctx.not_stk_of_mIn (by rw [hm0]; rfl)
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
        have hne : wb ≠ hb := fun h => hne_own (h ▸ by simp [InflateWitness.ownedList, hw])
        exact ⟨(hc.base.win_blk wb hw).1, (hmut.2.1 wb hne).trans (hc.base.win_blk wb hw).2⟩ }
  exact
    { regs_eq := hc.regs_eq
      stack_eq := hc.stack_eq
      frame := hc.frame.step_memMutRange (herr := herr) hmut hsome (Or.inr (Or.inr (Or.inr (Or.inr hhb))))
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
      in_buf := hc.in_buf.congr_in (fun hpos b hpb => hmut.2.1 b (fun h => hne_in hpos (h ▸ hpb)))
      out_buf := hc.out_buf.congr_out
        (fun hpos b hpb => hmut.2.1 b (fun h => hne_out hpos (h ▸ hpb))) }

/-- `InflateStateInv` survives a write inside an entry header block. -/
theorem InflateStateInv.step_head {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {lo hi : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw)
    (hmut : MemMutRange m m' hb lo hi)
    (hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb)
    (hrw : ∀ blk, m.blocks hb = some blk → blk.perm = .rw) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw := by
  obtain ⟨_, hne_sb, hne_own, _, _⟩ := ctx.hheadBlks hb hhb
  have hsb : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ (fun h => hne_sb h.symm)
  refine InflateStateInv.congr_blocks rfl (fun b hb' => hmut.2.1 b (fun h => hne_own (h ▸ hb')))
    ⟨readField?_congr_block _ hsb, readField?_congr_block _ hsb, readField?_congr_block _ hsb,
      readField?_congr_block _ hsb⟩ (fun b blk hbk _ hp => ?_) h
  refine hmut.2.1 b (fun hbe => ?_)
  subst hbe
  rw [hrw blk hbk] at hp; cases hp

/-- `IfMsgOk` survives a write inside an entry header block. -/
theorem IfMsgOk.step_head {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {lo hi : Nat}
    (h : IfMsgOk ctx m) (hmut : MemMutRange m m' hb lo hi)
    (hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb) : IfMsgOk ctx m' := by
  obtain ⟨⟨hblk0, hm0, _⟩, hne_sb, _⟩ := ctx.hheadBlks hb hhb
  intro msg0 h0
  obtain ⟨msg', hrd, hor⟩ := h msg0 h0
  have hsb : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ (fun h => hne_sb h.symm)
  refine ⟨msg', (readField?_congr_block _ hsb).trans hrd, ?_⟩
  rcases hor with h1 | ⟨b, blk, h1, h2, h3, h4, h5⟩
  · exact Or.inl h1
  · refine Or.inr ⟨b, blk, h1, h2, ?_, h4, h5⟩
    have hne : b ≠ hb := by intro he; subst he; rw [h2] at hm0; cases hm0
    rw [hmut.2.1 b hne]; exact h3

theorem readField?_gz_eq {ctx : IfCtx} {m : Mem} {hb : BlockId} {ho : Int64} {fld : String}
    {fd : FieldDesc} (hf : gzHeaderSchema.field? fld = some fd) :
    readField? ctx.prog.tags m (.ptr hb ho) "gz_header_s" fld =
      Sem.readVal ctx.prog.tags m hb (Int64.ofInt (ho.toInt + fd.off)) fd.ty := by
  have hok := gzHeaderLayoutOK_of_init ctx.h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? ctx.prog.tags (.structTy "gz_header_s") fld = some (fd.off, fd.ty) := by
    rw [← hname]; exact hok.fieldLayoutSome fd hmem
  unfold readField?
  simp only [hfl, bind, Option.bind]

theorem gz_field_pres {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {blk : Block}
    {lo hi : Nat} {fld : String} {fd : FieldDesc} (hf : gzHeaderSchema.field? fld = some fd)
    (hblk : m.blocks hb = some blk) (h0 : 0 ≤ ho.toInt) (hsz : ho.toInt.toNat + 80 ≤ blk.size)
    (hmut : MemMutRange m m' hb lo hi) (hfit : fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 80)
    (hd : hi ≤ ho.toInt.toNat + fd.off ∨ ho.toInt.toNat + fd.off + sizeofTy ctx.prog.tags fd.ty ≤ lo) :
    readField? ctx.prog.tags m' (.ptr hb ho) "gz_header_s" fld =
      readField? ctx.prog.tags m (.ptr hb ho) "gz_header_s" fld := by
  rw [readField?_gz_eq hf, readField?_gz_eq hf]
  have hs := blk.sizeLt
  rw [ptrDiffLimit_val] at hs
  have ht : (Int64.ofInt (ho.toInt + (fd.off : Int))).toInt = ho.toInt + fd.off :=
    int64_ofInt_toInt (by omega) (by omega)
  exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hblk (by rw [ht]; omega)
    (by rw [ht]; omega) (by rw [ht]; omega)

theorem hd_tot_hb {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfTotals ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi) :
    IfTotals ctx m' :=
  h.of_sb_eq (hmut.2.1 _ (fun e => ctx.headBlk_ne_sb (b := hb) (Or.inl (by rw [hptr]; rfl)) e.symm))

/-- A write into the header cell that misses the pointer / length fields `[24, 68)` keeps
`IfHeadOk`. -/
theorem IfHeadOk0.step_cell {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk0 ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hr : hi ≤ ho.toInt.toNat + 24 ∨ ho.toInt.toNat + 68 ≤ lo) : IfHeadOk0 ctx m' := by
  rcases h with h0 | ⟨⟨htc, hdj, ⟨elen, hel⟩, ⟨ep, emax, np, nmax, cp, cmax, hep, hem, hnp, hnm,
    hcp, hcm, hwe, hwn, hwc, d1, d2, d3, d4, d5, d6⟩⟩, htie⟩
  · exact Or.inl h0
  have htc' := htc
  rw [hptr] at htc'
  obtain ⟨_, _, blk, hpi, hblk, _, hin, _⟩ := htc'
  cases hpi
  have hsz80 : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  rw [hsz80] at hin
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have s4 : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have s8 : sizeofTy ctx.prog.tags (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 8 :=
    sizeofTy_ptr _ _
  have g : ∀ {fld : String} {fd : FieldDesc}, gzHeaderSchema.field? fld = some fd →
      24 ≤ fd.off → fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 68 →
      readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
        readField? ctx.prog.tags m ctx.head0 "gz_header_s" fld := fun hf hlo hhi => by
    rw [hptr]; exact gz_field_pres hf hblk h0 (by omega) hmut (by omega) (by omega)
  have rN : ∀ {fld : String}, readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" fld →
      readNatField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
        readNatField? ctx.prog.tags m ctx.head0 "gz_header_s" fld := fun e => by
    unfold readNatField?; rw [e]
  have f_extra := g (fld := "extra") (fd := ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by decide) (by dsimp only; rw [s8]; decide)
  have f_elen := g (fld := "extra_len") (fd := ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by decide) (by dsimp only; rw [s4]; decide)
  have f_emax := g (fld := "extra_max") (fd := ⟨"extra_max", 36, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by decide) (by dsimp only; rw [s4]; decide)
  have f_name := g (fld := "name") (fd := ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by decide) (by dsimp only; rw [s8]; decide)
  have f_nmax := g (fld := "name_max") (fd := ⟨"name_max", 48, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by decide) (by dsimp only; rw [s4]; decide)
  have f_comm := g (fld := "comment") (fd := ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by decide) (by dsimp only; rw [s8]; decide)
  have f_cmax := g (fld := "comm_max") (fd := ⟨"comm_max", 64, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by decide) (by dsimp only; rw [s4]; decide)
  have hbuf : ∀ p n, PtrDisjoint ctx.head0 p →
      (p = .null ∨ (Writable m p n ∧ DisjointFrom p (fun b => b ∈ ctx.iw.ownedList))) →
      (p = .null ∨ (Writable m' p n ∧ DisjointFrom p (fun b => b ∈ ctx.iw.ownedList))) := by
    intro p n hd hw
    rcases hw with e | ⟨hw, hdf⟩
    · exact Or.inl e
    · refine Or.inr ⟨Writable.congr_blk hw (fun b hpb => hmut.2.1 b (fun hbe => ?_)), hdf⟩
      subst hbe
      exact hd b (by rw [hptr]; rfl) hpb
  have hpres : PreservesBlockMeta m m' hb := by
    intro blk0 hb0
    obtain ⟨blk', hb', ⟨a, b', c, d, e⟩, _⟩ := hmut.2.2 blk0 hb0
    exact ⟨blk', hb', a, b', c, d, e⟩
  refine Or.inr ⟨⟨by rw [hptr] at htc ⊢; exact PreservesBlockMeta.typedCell hpres htc, hdj,
    ⟨elen, (rN f_elen).trans hel⟩,
    ⟨ep, emax, np, nmax, cp, cmax, f_extra.trans hep, (rN f_emax).trans hem, f_name.trans hnp,
      (rN f_nmax).trans hnm, f_comm.trans hcp, (rN f_cmax).trans hcm,
      hbuf ep emax d1 hwe, hbuf np nmax d2 hwn, hbuf cp cmax d3 hwc, d1, d2, d3, d4, d5, d6⟩⟩, ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact HdrFix.tr f_extra (htie _ (by simp))
  · exact HdrFix.tr f_emax (htie _ (by simp))
  · exact HdrFix.tr f_name (htie _ (by simp))
  · exact HdrFix.tr f_nmax (htie _ (by simp))
  · exact HdrFix.tr f_comm (htie _ (by simp))
  · exact HdrFix.tr f_cmax (htie _ (by simp))

theorem IfHeadOk.step_cell {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hr : hi ≤ ho.toInt.toNat + 24 ∨ ho.toInt.toNat + 68 ≤ lo) : IfHeadOk ctx m' :=
  ⟨IfHeadOk0.step_cell h.1 hptr hmut hr, hd_tot_hb h.2 hptr hmut⟩

theorem vcUnary_neg_i32 (bv : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcUnary .neg (.int .i32 bv) K =
      ((IntKind.i32.signed = true → IntKind.i32.inRange (-valIntNum .i32 bv) = true) ∧
        K (.int .i32 (BitVec.ofInt IntKind.i32.bits (-valIntNum .i32 bv))) (.int .i32)) := rfl

theorem vc_head_store_done {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {hb : BlockId} {ho : Int64}
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .ptr hb ho)
    (htc : TypedCell ctx.prog.tags s.mem (.ptr hb ho) (.structTy "gz_header_s"))
    (hk : ∀ m', MemMutRange s.mem m' hb (ho.toInt.toNat + 72) (ho.toInt.toNat + 72 + 4) →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") "done") (.unary .neg (.lit 1)))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  have hfl_done : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "done" =
      some (72, .int .i32) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "done" = some _)
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some (.ptr hb ho) := by
    rw [← hh]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
    infStatePtrTy, CTy.unqual, CTy.decay, hfl, vcReadHeapPlace, h56, hrd, hfl_done,
    vcExprR_unary_mk, vcExprR_lit_mk, Sem.ofIntCast, isAggTy, Bool.false_eq_true, ↓reduceIte,
    vcUnary_neg_i32]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, fun _ => by decide, ?_⟩
  obtain ⟨_, _, hblk, hpi, hbk, hperm, hin, hal⟩ := htc
  cases hpi
  have hsz80 : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  have hal8 : alignofTy ctx.prog.tags (.structTy "gz_header_s") = 8 :=
    (gzHeaderLayoutOK_of_init ctx.h).alignEq
  rw [hsz80] at hin; rw [hal8] at hal
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hszl := hblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have ho72 : (Int64.ofInt (ho.toInt + ((72 : Nat) : Int))).toInt = ho.toInt + 72 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hin72 : Mem.inBounds hblk (Int64.ofInt (ho.toInt + ((72 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.int .i32)) = true := by
    rw [inBounds_iff, ho72, sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; omega
  have hal72 : Mem.isAligned hblk (Int64.ofInt (ho.toInt + ((72 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.int .i32)) = true := by
    rw [alignofTy_int]
    unfold Mem.isAligned at hal ⊢
    rw [ho72]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]
    omega
  obtain ⟨m2, hwr, _, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (v := .int .i32 (BitVec.ofInt IntKind.i32.bits (-valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1))))
      hbk hperm hin72 hal72 rfl ⟨_, rfl⟩
  have htn : (Int64.ofInt (ho.toInt + ((72 : Nat) : Int))).toInt.toNat = ho.toInt.toNat + 72 := by
    rw [ho72]; omega
  rw [htn, sizeofTy_int] at hmut
  unfold vcAssignPlaceFinish
  refine ⟨⟨hblk, hbk⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine cast (vcCast_i32_id m _ _).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk m2 hmut

theorem headDoneVC_holds (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) :
    HeadDoneVC ctx strict contracts := by
  intro rv2 sf sv s2 k hc hhd hho hinv hmsg hk
  rcases hho with ⟨h0 | ⟨⟨htc, _⟩, _⟩, htot⟩
  · exact headDone_null hc (hhd.trans h0) ⟨Or.inl h0, htot⟩ hinv hmsg hk
  have htc0 := htc
  obtain ⟨hb, ho, hblk, hptr, hbk, hperm, _, _⟩ := htc0
  have hho : IfHeadOk ctx s2.mem := ⟨Or.inr ⟨⟨htc, by assumption⟩, by assumption⟩, htot⟩
  rw [hptr] at htc
  have hh : sf.head = .ptr hb ho := hhd.trans hptr
  have hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb := Or.inl (by rw [hptr]; rfl)
  rcases s2 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv2 := hc.regs_eq
  subst hregs0
  unfold ifHeadDone
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv2).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some (.ptr hb ho) := by
    rw [← hh]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_ptr_zero_ne]
  split
  · unfold vcBranch vcTruthy
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    refine vc_head_store_done hc hh htc (fun m' hmut => ?_)
    have hsome : (m.blocks hb).isSome = true := by rw [hbk]; rfl
    refine hk _ (hc.step_head_mut hmut hhb hsome (fun he => absurd he (hc.frame.headCell_ne_errno htc))) (hho.step_cell hptr hmut (Or.inr (by omega)))
      (InflateStateInv.step_head hinv hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))
      (IfMsgOk.step_head hmsg hmut hhb)
      (HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))
  · rename_i hnp; exact absurd (by decide) hnp

end Zlib.Proof.InflateMain
