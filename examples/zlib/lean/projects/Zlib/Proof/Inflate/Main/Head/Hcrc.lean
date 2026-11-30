import Zlib.Proof.Inflate.Main.Head.Hdr

/-!
# `Zlib.Proof.InflateMainHeadHcrc` — `case HCRC:` of `inflate()` (ends in `break` into TYPE)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

/-- `if (state->head != Z_NULL) { state->head->fld = rhs; state->head->fld2 = rhs2; }` (OS). -/
theorem headIfStore2g {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {fld fld2 : String} {fo fo2 : Nat} {rhs rhs2 : CExpr}
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, .int .i32)) (hfo : fo + 4 ≤ 80) (hfa : fo % 4 = 0) (hr : fo + 4 ≤ 24 ∨ 68 ≤ fo)
    (hfl_f2 : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld2 =
      some (fo2, .int .i32)) (hfo2 : fo2 + 4 ≤ 80) (hfa2 : fo2 % 4 = 0) (hr2 : fo2 + 4 ≤ 24 ∨ 68 ≤ fo2)
    (hrhsAll : ∀ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState), IfCore ctx rv sf sv s →
      ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ bv : BitVec IntKind.i32.bits, K (.int .i32 bv) (.int .i32) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs K)
    (hrhsAll2 : ∀ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState), IfCore ctx rv sf sv s →
      ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ bv : BitVec IntKind.i32.bits, K (.int .i32 bv) (.int .i32) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs2 K)
    {rv2 : IfRegs} {sf : IfFields} {sv : IfStkVals} {s2 : SymState} {k : ContPost}
    (hc : IfCore ctx rv2 sf sv s2) (hhd : sf.head = ctx.head0) (hho : IfHeadOk ctx s2.mem)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw) (hmsg : IfMsgOk ctx s2.mem)
    (hk : ∀ s3, IfCore ctx rv2 sf sv s3 → IfHeadOk ctx s3.mem →
      InflateStateInv ctx.prog.tags ctx.gEnv s3.mem ctx.strm ctx.iw → IfMsgOk ctx s3.mem →
      HdOutFr ctx s2.mem s3.mem → k.normal s3) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2
      (.ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
        (.block [.expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld) rhs),
          .expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld2) rhs2)]) none) := by
  rcases s2 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv2 := hc.regs_eq
  subst hregs0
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
  have hrd0 : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some sf.head := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd0]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rcases hho with ⟨h0 | ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  · rw [hhd, h0]
    erw [vcBinary_null_zero_ne]
    split
    · unfold vcBranch vcTruthy
      exact ⟨fun h => absurd rfl h, fun _ => hk _ hc ⟨Or.inl h0, hhoT⟩ hinv hmsg (HdOutFr.refl _ _)⟩
    · rename_i hnp; exact absurd (by decide) hnp
  have hho : IfHeadOk ctx m := ⟨Or.inr ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  have htc0 := htc
  obtain ⟨hb, ho, hblk, hptr, hbk, hperm, _, _⟩ := htc0
  rw [hptr] at htc
  have hh : sf.head = .ptr hb ho := hhd.trans hptr
  have hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb := Or.inl (by rw [hptr]; rfl)
  rw [hh]
  erw [vcBinary_ptr_zero_ne]
  split
  · unfold vcBranch vcTruthy
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    rw [vcStmtGen_block_cons_mk]
    refine if_seq1 (fun s1 => IfCore ctx rv2 sf sv s1 ∧ IfHeadOk ctx s1.mem ∧
        InflateStateInv ctx.prog.tags ctx.gEnv s1.mem ctx.strm ctx.iw ∧ IfMsgOk ctx s1.mem ∧
        (∃ blk1, s1.mem.blocks hb = some blk1 ∧ blk1.perm = .rw) ∧
        TypedCell ctx.prog.tags s1.mem (.ptr hb ho) (.structTy "gz_header_s") ∧ HdOutFr ctx m s1.mem)
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · refine vc_head_store_i32 hfl_f hfo hfa (hrhsAll _ _ _ _ hc) hc hh htc (fun m' hmut => ?_)
      have hsome : (m.blocks hb).isSome = true := by rw [hbk]; rfl
      obtain ⟨blk', hb', ⟨_, _, hp', _, _⟩, _⟩ := hmut.2.2 hblk hbk
      have hpres : PreservesBlockMeta m m' hb := by
        intro blk0 hb0
        obtain ⟨blk2, hb2, ⟨a1, a2, a3, a4, a5⟩, _⟩ := hmut.2.2 blk0 hb0
        exact ⟨blk2, hb2, a1, a2, a3, a4, a5⟩
      exact ⟨hc.step_head_mut hmut hhb hsome (fun he => absurd he (hc.frame.headCell_ne_errno htc)), hho.step_cell hptr hmut (by
          rcases hr with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)),
        InflateStateInv.step_head hinv hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm),
        IfMsgOk.step_head hmsg hmut hhb, ⟨blk', hb', hp'.trans hperm⟩,
        PreservesBlockMeta.typedCell hpres htc, (HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))⟩
    rintro s1 ⟨hc1, hho1, hinv1, hmsg1, ⟨blk1, hbk1, hperm1⟩, htc1, hfo1⟩
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    have hr1 : regs1 = mkIfRegs ctx rv2 := hc1.regs_eq
    have hs1 : stk1 = ctx.stkEnv := hc1.stack_eq
    subst hr1 hs1
    rw [vcStmtListGen_singleton_mk]
    refine vc_head_store_i32 hfl_f2 hfo2 hfa2 (hrhsAll2 _ _ _ _ hc1) hc1 hh htc1 (fun m' hmut => ?_)
    have hsome : (m1.blocks hb).isSome = true := by rw [hbk1]; rfl
    dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx rv2, ctx.stkEnv, m', os1⟩)
      (rLen := (mkIfRegs ctx rv2).length) (sLen := stk.length) rfl (by rw [show stk = ctx.stkEnv from hc.stack_eq])]
    refine hk _ (hc1.step_head_mut hmut hhb hsome (fun he => absurd he (hc1.frame.headCell_ne_errno htc1))) (hho1.step_cell hptr hmut (by
        rcases hr2 with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)))
      (InflateStateInv.step_head hinv1 hmut hhb (fun blk h => by rw [hbk1] at h; cases h; exact hperm1))
      (IfMsgOk.step_head hmsg1 hmut hhb)
      (hfo1.trans (HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk1] at h; cases h; exact hperm1)))
  · rename_i hnp; exact absurd (by decide) hnp

def ifCrcAdlerE : CExpr :=
  .assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check")
    (.call (.var "crc32") [.lit 0 .i64 .L, .lit 0, .lit 0]))

theorem vc_crc_adler {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr ifCrcAdlerE) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hfl_ad : fieldLayout? ctx.prog.tags (.structTy "z_stream_s") "adler" =
      some (96, .typedef "uLong" (.int .u64)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "z_stream_s") rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "adler" = some _)
  have hfl_ad' : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "adler" =
      some (96, .typedef "uLong" (.int .u64)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "adler" = some _)
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_cr : (mkIfRegs ctx rv).lookup "crc32" = none := rfl
  have hstk_cr : ctx.stkEnv.lookup "crc32" = none := rfl
  have hbe_cr : ctx.baseEnv.lookup "crc32" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ crc32_not_global)
  have hen_cr : Sem.enumConst? ctx.prog.tags "crc32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem crc32_not_enum
  have hpr_cr := Zlib.Proof.prog_fnProtos_crc32 ctx.h.base
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard ifCrcAdlerE
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hctr.crc
  have hos0X : os = ctx.osIn := hc.frame.os_eq
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_strm, hlu_st, vcVarCont_some,
    vcExprR_assign_arrow_mk, vcExprR_call_mk, infStatePtrTy, strmParamTy, CTy.decay, CTy.unqual,
    hfl_ad', hfl_ck, isAggTy, Bool.false_eq_true, ↓reduceIte, hlu_cr, vcVarCont_none,
    hstk_cr, hbe_cr, hen_cr, hpr_cr, hluX]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, List.not_mem_nil, Val.noConfusion,
    (by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hp_c : (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys =
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] := rfl
  have hv_c : (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic = false := rfl
  have hco : Sem.coerceCallArgs m (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic
      [(Sem.ofIntCast .i64 0, .int .i64), (Sem.ofIntCast .i32 0, .int .i32),
       (Sem.ofIntCast .i32 0, .int .i32)] = some [.int .u64 0, .null, .int .u32 0] := by
    rw [hp_c, hv_c]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed]
  rw [hpX, hvX, hco]; dsimp only
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hctr.bud hs) (crc32Pre_of_baseInv ctx.h.base hc.frame.libOk.2.2 (Or.inl rfl) (Or.inl rfl)), ?_⟩
  intro rv_ad m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_ad, rfl⟩ := hpoX
  have hc7 := hc.step_roExt hro7
  unfold vcAssignPlaceFinish
  obtain ⟨stblk, hstb, _⟩ := hc7.base.st_meta
  refine ⟨⟨stblk, hstb⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine cast (Zlib.Proof.Infback.vcCast_u64_id (m := m7) bv_ad).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  rw [h40]
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m7) hc7.base.st_meta 40 (.int .u64)
    (.int .u64 bv_ad) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m7 ctx.iw.stBid (Int64.ofNat 40) (.int .u64) (.int .u64 bv_ad) = some m8 at hwr
  rw [hwr]
  try dsimp only
  have hsa8 : IfStateAt ctx m8 { sf with check := bv_ad } :=
    IfStateAt.write1 (sf' := { sf with check := bv_ad }) (off := 40) (sz := 8)
      hc7.state_at hc7.base.st_meta hmut8 hrd8
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc8 := hc7.step_st_mut hmut8 hsa8
  obtain ⟨sblk, hsb, hsp, h0, hsize, hal1⟩ := hc8.strm_bounds
  refine ⟨⟨sblk, hsb⟩, fun p hp => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact Or.inl (fun h => ctx.sb_ne_st h.symm)
  try dsimp only [Sem.assignOpToBin?]
  unfold vcCast
  rw [vcPureCast_uLong_self bv_ad]
  dsimp only
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  have hszl := sblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have ho : (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))).toInt = ctx.soff.toInt + 96 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hszU : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have halU : alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  have hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [inBounds_iff, ho, hszU]; omega
  have halg : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [halU]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m9, hwr9, hrd9, hmut9⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))) (ty := .typedef "uLong" (.int .u64))
      (v := .int .u64 bv_ad) hsb hsp hin halg rfl (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  have htn : (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 96 := by rw [ho]; omega
  rw [htn, hszU] at hmut9
  have hc9 := hc8.step_sb_mut hmut9 (by omega) (by omega) (Or.inr (by omega))
  rw [hwr9]
  refine hk _ bv_ad hc9 ⟨fun b hs hne_st hne_sb _ => ?_, ?_, ?_⟩
  · dsimp only
    rw [hmut9.2.1 b hne_sb, hmut8.2.1 b hne_st]
    rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro7.2.1 b (mem_lt_nextBlock hb)
  · dsimp only
    have hsb8 : m8.blocks ctx.sb = m7.blocks ctx.sb := hmut8.2.1 _ ctx.sb_ne_st
    have hsb7 : m7.blocks ctx.sb = m.blocks ctx.sb := by
      obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
      rw [hro7.2.1 _ (mem_lt_nextBlock hsb0)]
    obtain ⟨sb8, hsb8', _, h08, hsz8', _⟩ := hc8.strm_bounds
    rw [ctx.strm_field_pres (fld := "msg") (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩)
      hsb8' h08 hsz8' hmut9 (by rw [sizeofTy_ptr]; decide) (by rw [sizeofTy_ptr]; dsimp only; omega)]
    show readField? ctx.prog.tags m8 (.ptr ctx.sb ctx.soff) _ _ = readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) _ _
    rw [readField?_congr_block _ hsb8, readField?_congr_block _ hsb7]
  · intro ht
    obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
    obtain ⟨sb8, hsb8', _, h08, hsz8', _⟩ := hc8.strm_bounds
    have had : ∃ a, readNatField? ctx.prog.tags m9 ctx.strm "z_stream_s" "adler" = some a := by
      unfold readNatField?
      rw [readField?_strm_eq (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩)]
      erw [hrd9]
      exact ⟨_, rfl⟩
    exact ((ht.of_roExt hro7 (by rw [hsb0]; rfl)).of_sb_eq (hmut8.2.1 _ ctx.sb_ne_st)).of_adler hmut9
      (by omega) (by omega) ⟨sb8, hsb8', h08, hsz8'⟩ had

theorem vcBinary_shr_i32_any {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shr (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K =
      ((0 ≤ valIntNum .i32 b ∧ valIntNum .i32 b < (IntKind.i32.bits : Int)) ∧
        K (.int .i32 ((BitVec.ofInt IntKind.i32.bits (valIntNum .i32 a)).sshiftRight
          (valIntNum .i32 b).toNat)) (.int .i32)) := rfl

theorem vcBinary_bitAnd_i32_any {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K =
      (True ∧ K (.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 a) &&&
        BitVec.ofInt IntKind.i32.bits (valIntNum .i32 b))) (.int .i32)) := rfl

def hcrcMismatchC : CExpr :=
  .logAnd (.paren (.binary .bitAnd (.arrow (.var "state") "wrap") (.lit 4)))
    (.binary .ne (.var "hold") (.paren (.binary .bitAnd (.arrow (.var "state") "check")
      (.lit 65535 .i32 .none .hex))))

def hcrcBlock (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .block [ ifNeedAnnM ctx strict 16,
    .ifStmt hcrcMismatchC (ifBadBlock "header crc mismatch") none,
    ifInitBitsAnn ]

def hcrcTail (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [ .ifStmt (.binary .bitAnd (.arrow (.var "state") "flags") (.lit 512 .i32 .none .hex))
      (hcrcBlock ctx strict) none,
    .ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
      (.block [
        .expr (.assign .eq (.arrow (.arrow (.var "state") "head") "hcrc")
          (.cast (.int .i32) (.paren (.binary .bitAnd (.paren (.binary .shr (.arrow (.var "state") "flags")
            (.lit 9))) (.lit 1))))),
        .expr (.assign .eq (.arrow (.arrow (.var "state") "head") "done") (.lit 1)) ]) none,
    .expr ifCrcAdlerE,
    .expr (hdSetMode "TYPE"),
    .breakStmt ]

theorem ifSwitchList_hcrc (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 52).take 6 = .caseStmt 16188 .nop :: AnnStmt.eraseList (hcrcTail ctx strict) :=
  rfl

/-- Break of a header mode into `TYPE` (rank 3 → 1). -/
theorem hdr_type_brk {ctx : IfCtx} {n : Nat} {rv rv' : IfRegs} {sf sf' : IfFields} {sv : IfStkVals}
    {s s' : SymState} (h : HdrState ctx n rv sf sv s) (hc' : IfCore ctx rv' sf' sv s')
    (hsf : sf' = { sf with mode := sf'.mode, check := sf'.check })
    (hmode : sf'.mode.toNat = 16191)
    (hmsg : IfMsgOk ctx s'.mem) (hho : IfHeadOk ctx s'.mem)
    (hprog : ifProg rv'.left rv'.have_ rv'.bits ≤ ifProg rv.left rv.have_ rv.bits)
    (hhave : rv'.have_ ≤ rv.have_) (hout : rv'.out = rv.out) (hret : rv'.ret = rv.ret)
    (hleft : rv'.left = rv.left := by first | rfl | assumption | exact hd_nb_left (by assumption))
    (hofr : HdOutFr ctx s.mem s'.mem := by hd_ofr) :
    ifMeas ctx s' < n ∧ IfLoopInvL ctx (ifMeas ctx s') s' := by
  have hc := h.core
  have hw8 := wbits_ge8_of_mode h.inv hc.state_at ⟨h.lo, by have := h.hi; omega⟩
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
    ifInvStep_holds ctx s.mem s'.mem s.os s'.os sf sf' h.inv hc.state_at hc'.state_at
      ⟨by rw [hsf], by omega, by omega, by omega, Or.inl (by rw [hsf]),
        fun _ => by rw [hsf]; exact hw8, by omega⟩ hc.base hc'.base hc.frame hc'.frame
  have hmeas : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits :=
    ifMeas_eq hc hc.state_at.hd_readNat_mode
  have hmeas' : ifMeas ctx s' = ifMeasOf sf'.mode.toNat rv'.left rv'.have_ rv'.bits :=
    ifMeas_eq hc' hc'.state_at.hd_readNat_mode
  have hlo := h.lo; have hhi := h.hi
  have hnt : ifTerminal sf.mode.toNat = false := by
    show (decide (16208 ≤ sf.mode.toNat) || decide (sf.mode.toNat < 16180)) = false
    simp; omega
  have hrk : ifRank sf.mode.toNat = 3 := by
    have n1 : ¬(sf.mode.toNat = 16206 ∨ sf.mode.toNat = 16207) := by omega
    have n2 : ¬(sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192) := by omega
    have n3 : ¬(sf.mode.toNat = 16194 ∨ sf.mode.toNat = 16195) := by omega
    show (if sf.mode.toNat = 16206 ∨ sf.mode.toNat = 16207 then 0 else if sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192 then 1
      else if sf.mode.toNat = 16194 ∨ sf.mode.toNat = 16195 then 2 else 3) = 3
    simp only [n1, n2, n3, ↓reduceIte]
  refine ⟨?_, IfLoopInvL.mk' hc' hinv' ⟨?_, ?_⟩ hmsg rfl (fun _ => hret.trans h.ret0)
    (by rw [hsf]; exact h.headC) hho (by omega)
    (fun h1 => by have e0 : M_HEAD = 16180 := rfl; omega)
    ⟨⟨fun _ => by omega, hofr.ou h.ou hleft, hofr.mc h.mc, by rw [hsf]; exact h.headC⟩, by rw [hsf]; exact h.ws, hho.2⟩⟩
  · refine Nat.lt_of_lt_of_le ?_ h.meas
    rw [hmeas, hmeas', hmode]
    exact ifMeasOf_lt_of_rank hnt hprog (by rw [hrk]; decide)
  · intro hm0 hb0 hhv
    have := h.cons hm0 hb0
    omega
  · intro hlt
    have hor := h.ghost.outReset (by rw [← hout]; exact hlt)
    have e1 : M_CHECK = 16206 := rfl; have e2 : M_LENGTH = 16207 := rfl
    have e3 : M_DONE = 16208 := rfl; have e4 : M_BAD = 16209 := rfl
    rcases hor with h1 | h1 | h1 | h1 <;> omega

def HcrcJ (ctx : IfCtx) (n : Nat) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s1 : SymState) :
    Prop :=
  ∃ rv1, HdrState ctx n rv1 sf sv s1 ∧ rv1.have_ ≤ rv.have_ ∧
    ifProg rv1.left rv1.have_ rv1.bits ≤ ifProg rv.left rv.have_ rv.bits

set_option linter.unusedSimpArgs false in
/-- `case HCRC:` -/
theorem vc_hcrc_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16188) (hK : IfCaseK ctx n k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (hcrcTail ctx strict ++ rest) := by
  have hnt : ifTerminal sf.mode.toNat = false := by rw [hmode]; decide
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" = some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have h40 : Int64.ofInt ((0 : Int64).toInt + (40 : Nat)) = Int64.ofNat 40 := rfl
  -- item 1: `if (state->flags & 0x0200) { NEEDBITS(16); if (...) BAD; INITBITS(); }`
  refine if_seq1 (HcrcJ ctx n rv sf sv)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · have hnorm : HcrcJ ctx n rv sf sv s := ⟨rv, h, Nat.le_refl _, Nat.le_refl _⟩
    have hblock : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
        { k with normal := HcrcJ ctx n rv sf sv } s (hcrcBlock ctx strict) := by
      rcases s with ⟨regs, stk, m, os⟩
      have hregs0 : regs = mkIfRegs ctx rv := h.core.regs_eq
      have hstk0 : stk = ctx.stkEnv := h.core.stack_eq
      subst hregs0 hstk0
      unfold hcrcBlock
      rw [vcStmtGen_block_cons_mk]
      refine if_seq1 (fun s2 => ∃ rv2, IfCore ctx rv2 sf sv s2 ∧ 16 ≤ rv2.bits ∧ NbAgree rv rv2 ∧
          rv2.have_ ≤ rv.have_ ∧ s2.mem = m ∧ s2.os = os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
      · unfold ifNeedAnnM
        refine vc_needbitsM (e := .lit ((16 : Nat) : Int)) (nValFn := fun _ => 16) (ik := .i32)
          (nbv := BitVec.ofInt IntKind.i32.bits ((16 : Nat) : Int)) h.core (by decide) rfl
          (fun rv1 s1 K _ _ _ hK => by rcases s1; rw [vcExprR_lit_mk]; exact hK) ?_ ?_
        · intro rv' s' hc' h0 _ hag hmem _
          refine hK.leave _ ?_
          try dsimp only
          rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
            (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
          exact hdr_leave_of_pull h hc' h0 hag hmem
        · intro rv' s' hc' hlo _ hag hhv hmem hos
          exact ⟨rv', hc', hlo, hag, hhv, hmem, hos⟩
      rintro s2 ⟨rv2, hc2, hlo2, hag2, hhv2, hmem2, _⟩
      have h9 := hag2.2.2.2.2.2.2.2.2
      have h2 : HdrState ctx n rv2 sf sv s2 :=
        hdr_step h hc2 rfl h.lo h.hi (by rw [hmem2]; exact h.msg) (by rw [hmem2]; exact h.headOk)
          (by unfold ifProg; rw [hag2.2.2.2.2.2.2.1]; omega) hhv2 hag2.2.2.2.2.1 hag2.1
      refine if_seq1 (fun s' => s' = s2) (fun _ => rfl) (fun _ => rfl) ?_ ?_
      · refine vc_if_bad (P := True) (by decide) hc2 ?_ (fun s' bid hc' hin hrd hblk hfr htf hcs => ?_) (fun _ => rfl)
        · intro K hK
          rcases s2 with ⟨regs2, stk2, m2, os2⟩
          have hr2 : regs2 = mkIfRegs ctx rv2 := hc2.regs_eq
          subst hr2
          have hlu_st : (mkIfRegs ctx rv2).lookup "state" =
              some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
          have hlu_h : (mkIfRegs ctx rv2).lookup "hold" =
              some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv2.hold), .int .u64) := rfl
          have hrd_wr := hc2.state_at.rd_wrap
          have hrd_ck : Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofNat 40) (.int .u64) =
              some (.int .u64 sf.check) :=
            hc2.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
          obtain ⟨stblk, hstb, _⟩ := hc2.base.st_meta
          unfold hcrcMismatchC
          simp only [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk,
            vcExprR_var_mk, hlu_st, hlu_h, vcVarCont_some, infStatePtrTy, CTy.unqual, CTy.decay,
            hfl_wr, hfl_ck, vcReadHeapPlace, h16, h40, hrd_wr, hrd_ck, vcExprR_lit_mk, Sem.ofIntCast,
            vcBranch, vcTruthy]
          repeat' (first | exact ⟨stblk, hstb⟩ | exact hK _ _ _ _ _ (fun _ => trivial) | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)
        · obtain ⟨hlt, hinv'⟩ := hdr_bad_brk (ifInvStep_holds ctx) h2.ws h2.core h2.inv
            (by rw [hmode]; decide) h2.headC h2.headOk hfr h2.cons hc' hin hrd hblk (htf h2.headOk.2)
            h2.ou hcs
          dsimp only
          rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
            (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
          exact hK.brk s' (Nat.lt_of_lt_of_le hlt h2.meas) hinv'
      intro s' hs'; rw [hs']
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      rw [vcStmtListGen_singleton_mk]
      unfold ifInitBitsAnn ifDw0
      refine vc_initbits hc2 (fun s3 hc3 hm3 _ => ?_)
      rcases s3 with ⟨regs3, stk3, m3, os3⟩
      have hr3 := hc3.regs_eq; have hs3 := hc3.stack_eq
      dsimp only at hr3 hs3 hm3
      subst hr3 hs3 hm3
      dsimp only
      rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx { rv2 with hold := 0, bits := 0 },
        ctx.stkEnv, _, os3⟩) (rLen := (mkIfRegs ctx rv).length) (sLen := ctx.stkEnv.length) rfl rfl]
      refine ⟨_, hdr_step h2 hc3 rfl h.lo h.hi h2.msg h2.headOk (by unfold ifProg; dsimp only; omega)
        (Nat.le_refl _) rfl rfl, hhv2, by unfold ifProg; dsimp only; rw [hag2.2.2.2.2.2.2.1]; omega⟩
    rcases s with ⟨regs, stk, m, os⟩
    have hregs0 : regs = mkIfRegs ctx rv := h.core.regs_eq
    subst hregs0
    have hlu_st : (mkIfRegs ctx rv).lookup "state" =
        some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
    have hrd_fl := h.core.state_at.rd_flags
    obtain ⟨stblk, hstb, _⟩ := h.core.base.st_meta
    rw [vcStmtGen_ifStmt_none_mk]
    simp only [vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
      infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl, vcReadHeapPlace, h28, hrd_fl, vcExprR_lit_mk,
      Sem.ofIntCast, vcBranch, vcTruthy]
    repeat' (first | exact hblock | exact hnorm | exact ⟨stblk, hstb⟩ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)
  rintro s1 ⟨rv1, h1, hhv1, hpr1⟩
  -- item 2: header `hcrc` / `done`
  have hfl_hc : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "hcrc" =
      some (68, .int .i32) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "hcrc" = some _)
  have hfl_dn : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "done" =
      some (72, .int .i32) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "done" = some _)
  refine if_seq1 (fun s5 => IfCore ctx rv1 sf sv s5 ∧ IfHeadOk ctx s5.mem ∧ IfMsgOk ctx s5.mem ∧
      HdOutFr ctx s1.mem s5.mem)
    (fun _ => rfl) (fun lbl => hrest lbl)
    (headIfStore2g hfl_hc (by decide) (by decide) (Or.inr (by decide)) hfl_dn (by decide) (by decide)
      (Or.inr (by decide)) ?_ ?_ h1.core h1.headC h1.headOk h1.inv h1.msg
      (fun s5 hc5 hho5 _ hm5 hfo => ⟨hc5, hho5, hm5, hfo⟩)) ?_
  · intro rvx sfx svx sx hcx K hK
    rcases sx with ⟨regsx, stkx, mx, osx⟩
    have hrx : regsx = mkIfRegs ctx rvx := hcx.regs_eq
    subst hrx
    have hlu_st : (mkIfRegs ctx rvx).lookup "state" =
        some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
    have hrd_fl : Sem.readVal ctx.prog.tags mx ctx.iw.stBid (Int64.ofNat 28) (.int .i32) =
        some (.int .i32 (BitVec.ofNat IntKind.i32.bits sfx.flags.toNat)) := by
      rw [hcx.state_at.rd_flags]
      have he : BitVec.ofNat IntKind.i32.bits sfx.flags.toNat = sfx.flags :=
        BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt sfx.flags.isLt))
      rw [he]
    obtain ⟨stblk, hstb, _⟩ := hcx.base.st_meta
    simp only [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk,
      vcExprR_var_mk, hlu_st, vcVarCont_some, infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl,
      vcReadHeapPlace, h28, hrd_fl, vcExprR_lit_mk, Sem.ofIntCast, vcBinary_shr_i32_any,
      vcBinary_bitAnd_i32_any]
    exact ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
      fun _ h => absurd h List.not_mem_nil, ⟨by decide, by decide⟩, trivial, hK _⟩
  · intro rvx sfx svx sx hcx K hK
    rcases sx with ⟨regsx, stkx, mx, osx⟩
    rw [vcExprR_lit_mk]
    exact hK _
  rintro s5 ⟨hc5, hho5, hm5, hfo5⟩
  have h5 : HdrState ctx n rv1 sf sv s5 :=
    hdr_step h1 hc5 rfl h.lo h.hi hm5 hho5 (Nat.le_refl _) (Nat.le_refl _) rfl rfl (hofr := hfo5)
  -- item 3: `strm->adler = state->check = crc32(0L, Z_NULL, 0);`
  refine if_seq1 (fun s6 => ∃ bv : BitVec 64, IfCore ctx rv1 { sf with check := bv } sv s6 ∧
      SetFr ctx s5 s6) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_crc_adler hctr hc5 (fun s' bv hc' hfr => ⟨bv, hc', hfr⟩)) ?_
  rintro s6 ⟨ck6, hc6, hfr6⟩
  -- item 4: `state->mode = TYPE;`
  have hlu_g : ctx.baseEnv.lookup "TYPE" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "TYPE" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "TYPE" = some ((16191 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE
  refine if_seq1 (fun s7 => IfCore ctx rv1 { { sf with check := ck6 } with mode := BitVec.ofNat 32 16191 } sv s7 ∧
      SetFr ctx s6 s7) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode hc6 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s7 ⟨hc7, hfr7⟩
  -- item 5: `break;`
  refine if_seq1 (fun _ => False) (fun _ => rfl) hrest ?_ (fun _ h => h.elim)
  rcases s7 with ⟨regs7, stk7, m7, os7⟩
  rw [vcStmtGen_breakStmt_mk]
  have hfr := hfr6.trans hfr7
  obtain ⟨hlt, hinv'⟩ := hdr_type_brk h5 hc7 rfl rfl (h5.msg.of_fr h5.core.frame hfr)
    (h5.headOk.of_fr hfr) (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  exact hK.brk _ hlt hinv'

end Zlib.Proof.InflateMain
