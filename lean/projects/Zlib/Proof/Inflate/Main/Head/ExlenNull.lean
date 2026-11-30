import Zlib.Proof.Inflate.Main.Head.Exlen

/-!
# `Zlib.Proof.InflateMainHeadExlenNull` — the EXLEN else arm `head->extra = Z_NULL` (discharges `hG15`
against the relaxed `IfHead.headFix`, G15)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

abbrev bytefPtrTy : CTy := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))

/-- A write of `Z_NULL` into `head->extra` keeps `IfHeadOk` (relaxed `headFix`). -/
theorem IfHeadOk0.step_extra_null {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk0 ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hlo : lo = ho.toInt.toNat + 24) (hhi : hi = ho.toInt.toNat + 32)
    (hnull : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "extra" = some .null) :
    IfHeadOk0 ctx m' := by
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
      (fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 24 ∨ 32 ≤ fd.off) → fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 80 →
      readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
        readField? ctx.prog.tags m ctx.head0 "gz_header_s" fld := fun hf hlo' hhi' => by
    rw [hptr]; exact gz_field_pres hf hblk h0 (by omega) hmut (by omega) (by omega)
  have rN : ∀ {fld : String}, readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" fld →
      readNatField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
        readNatField? ctx.prog.tags m ctx.head0 "gz_header_s" fld := fun e => by
    unfold readNatField?; rw [e]
  have f_elen := g (fld := "extra_len") (fd := ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have f_emax := g (fld := "extra_max") (fd := ⟨"extra_max", 36, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have f_name := g (fld := "name") (fd := ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s8]; decide) (by dsimp only; rw [s8]; decide)
  have f_nmax := g (fld := "name_max") (fd := ⟨"name_max", 48, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have f_comm := g (fld := "comment") (fd := ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s8]; decide) (by dsimp only; rw [s8]; decide)
  have f_cmax := g (fld := "comm_max") (fd := ⟨"comm_max", 64, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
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
  have hnd : ∀ q, PtrDisjoint .null q := fun _ b hb => by cases hb
  have hnd' : ∀ q, PtrDisjoint q .null := fun _ b _ hb => by cases hb
  refine Or.inr ⟨⟨by rw [hptr] at htc ⊢; exact PreservesBlockMeta.typedCell hpres htc, hdj,
    ⟨elen, (rN f_elen).trans hel⟩,
    ⟨.null, emax, np, nmax, cp, cmax, hnull, (rN f_emax).trans hem, f_name.trans hnp,
      (rN f_nmax).trans hnm, f_comm.trans hcp, (rN f_cmax).trans hcm,
      Or.inl rfl, hbuf np nmax d2 hwn, hbuf cp cmax d3 hwc, hnd' _, d2, d3, hnd _, hnd _, d6⟩⟩, ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨Or.inl rfl, hnull⟩
  · exact HdrFix.tr f_emax (htie _ (by simp))
  · exact HdrFix.tr f_name (htie _ (by simp))
  · exact HdrFix.tr f_nmax (htie _ (by simp))
  · exact HdrFix.tr f_comm (htie _ (by simp))
  · exact HdrFix.tr f_cmax (htie _ (by simp))

theorem IfHeadOk.step_extra_null {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hlo : lo = ho.toInt.toNat + 24) (hhi : hi = ho.toInt.toNat + 32)
    (hnull : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "extra" = some .null) :
    IfHeadOk ctx m' :=
  ⟨IfHeadOk0.step_extra_null h.1 hptr hmut hlo hhi hnull, hd_tot_hb h.2 hptr hmut⟩

/-- `state->head->extra = Z_NULL;` for a supplied header. -/
theorem vc_head_store_extra_null {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {hb : BlockId} {ho : Int64}
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .ptr hb ho)
    (htc : TypedCell ctx.prog.tags s.mem (.ptr hb ho) (.structTy "gz_header_s"))
    (hk : ∀ m', MemMutRange s.mem m' hb (ho.toInt.toNat + 24) (ho.toInt.toNat + 24 + 8) →
      Sem.readVal ctx.prog.tags m' hb (Int64.ofInt (ho.toInt + ((24 : Nat) : Int))) bytefPtrTy = some .null →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") "extra") (.lit 0))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  have hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "extra" =
      some (24, bytefPtrTy) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "extra" = some _)
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some (.ptr hb ho) := by
    rw [← hh]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
    infStatePtrTy, CTy.unqual, CTy.decay, hfl, vcReadHeapPlace, h56, hrd, hfl_f,
    isAggTy, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  rw [vcExprR_lit_mk]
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
  have hoF : (Int64.ofInt (ho.toInt + ((24 : Nat) : Int))).toInt = ho.toInt + 24 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hszP : sizeofTy ctx.prog.tags bytefPtrTy = 8 := sizeofTy_ptr _ _
  have halP : alignofTy ctx.prog.tags bytefPtrTy = 8 := by unfold alignofTy alignofAux; rfl
  have hinF : Mem.inBounds hblk (Int64.ofInt (ho.toInt + ((24 : Nat) : Int)))
      (sizeofTy ctx.prog.tags bytefPtrTy) = true := by
    rw [inBounds_iff, hoF, hszP]; omega
  have halF : Mem.isAligned hblk (Int64.ofInt (ho.toInt + ((24 : Nat) : Int)))
      (alignofTy ctx.prog.tags bytefPtrTy) = true := by
    rw [halP]
    unfold Mem.isAligned at hal ⊢
    rw [hoF]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    omega
  obtain ⟨m2, hwr, hrdw, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (v := .null) hbk hperm hinF halF rfl (by simp [ValScalarTyped, CTy.unqual])
  have htn : (Int64.ofInt (ho.toInt + ((24 : Nat) : Int))).toInt.toNat = ho.toInt.toNat + 24 := by
    rw [hoF]; omega
  rw [htn, hszP] at hmut
  unfold vcAssignPlaceFinish
  refine ⟨⟨hblk, hbk⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  have hcast : ∀ K : Val → CTy → Prop, vcCast m bytefPtrTy (Sem.ofIntCast .i32 0) K = K .null bytefPtrTy := by
    intro K; first | rfl | simp [vcCast, vcPureCast?, Sem.castVal, Sem.ofIntCast, CTy.unqual]
  rw [hcast]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [hwr]
  exact hk m2 hmut hrdw

/-- `hG15` of `vc_exlen_case2`. -/
theorem exlenElse_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (h : HdrState ctx n rv sf sv s) (k' : ContPost)
    (hk : ∀ s', HdrState ctx n rv sf sv s' → k'.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s exlenElse := by
  have hc := h.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  unfold exlenElse
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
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
  have hrd0 : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some sf.head := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd0]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  have hho := h.headOk
  rcases hho with ⟨h0 | ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  · rw [h.headC, h0]
    erw [vcBinary_null_zero_ne]
    split
    · unfold vcBranch vcTruthy
      exact ⟨fun h1 => absurd rfl h1, fun _ => hk _ h⟩
    · rename_i hnp; exact absurd (by decide) hnp
  have hho : IfHeadOk ctx m := ⟨Or.inr ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  have htc0 := htc
  obtain ⟨hb, ho, hblk, hptr, hbk, hperm, _, _⟩ := htc0
  rw [hptr] at htc
  have hh : sf.head = .ptr hb ho := h.headC.trans hptr
  have hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb := Or.inl (by rw [hptr]; rfl)
  rw [hh]
  erw [vcBinary_ptr_zero_ne]
  split
  · unfold vcBranch vcTruthy
    refine ⟨fun _ => ?_, fun h1 => absurd (by decide) h1⟩
    refine vc_head_store_extra_null hc hh htc (fun m' hmut hrdw => ?_)
    have hsome : (m.blocks hb).isSome = true := by rw [hbk]; rfl
    have hnull : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "extra" = some .null := by
      rw [hptr, readField?_gz_eq (fd := ⟨"extra", 24, bytefPtrTy, 8, 8⟩) (by zlib_schema_field_tac)]
      exact hrdw
    have hc' := hc.step_head_mut hmut hhb hsome (fun he => absurd he (hc.frame.headCell_ne_errno htc))
    have hho' := hho.step_extra_null hptr hmut rfl rfl hnull
    refine hk _ (hdr_step h hc' rfl h.lo h.hi (IfMsgOk.step_head h.msg hmut hhb) hho'
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
      (hofr := HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm)))
  · rename_i hnp; exact absurd (by decide) hnp

/-- `case EXLEN:` fully proved. -/
theorem vc_exlen_case_full {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16184) (hK : IfCaseK ctx n k)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16185 →
      (hdrFlagX sf' → ctx.head0 ≠ .null →
        readNatField? ctx.prog.tags s'.mem ctx.head0 "gz_header_s" "extra_len" = some sf'.length.toNat) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (exlenTail ctx strict ++ rest) :=
  vc_exlen_case hctr hrest h hmode hK (fun k' hk => exlenElse_holds h k' hk) hnext

end Zlib.Proof.InflateMain
