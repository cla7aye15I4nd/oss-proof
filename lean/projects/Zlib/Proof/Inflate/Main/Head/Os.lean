import Zlib.Proof.Inflate.Main.Head.Hdr

/-!
# `Zlib.Proof.InflateMainHeadOs` — `case OS:` of `inflate()` (falls through into EXLEN)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

/-- `if (state->head != Z_NULL) { state->head->fld = rhs; state->head->fld2 = rhs2; }` (OS). -/
theorem headIfStore2 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {fld fld2 : String} {fo fo2 : Nat} {rhs rhs2 : CExpr}
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, .int .i32)) (hfo : fo + 4 ≤ 80) (hfa : fo % 4 = 0) (hr : fo + 4 ≤ 24)
    (hfl_f2 : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld2 =
      some (fo2, .int .i32)) (hfo2 : fo2 + 4 ≤ 80) (hfa2 : fo2 % 4 = 0) (hr2 : fo2 + 4 ≤ 24)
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
      exact ⟨hc.step_head_mut hmut hhb hsome (fun he => absurd he (hc.frame.headCell_ne_errno htc)), hho.step_cell hptr hmut (Or.inl (by omega)),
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
    refine hk _ (hc1.step_head_mut hmut hhb hsome (fun he => absurd he (hc1.frame.headCell_ne_errno htc1))) (hho1.step_cell hptr hmut (Or.inl (by omega)))
      (InflateStateInv.step_head hinv1 hmut hhb (fun blk h => by rw [hbk1] at h; cases h; exact hperm1))
      (IfMsgOk.step_head hmsg1 hmut hhb)
      (hfo1.trans (HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk1] at h; cases h; exact hperm1)))
  · rename_i hnp; exact absurd (by decide) hnp

def osTail (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [ ifNeedAnnM ctx strict 16,
    .ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
      (.block [
        .expr (.assign .eq (.arrow (.arrow (.var "state") "head") "xflags")
          (.cast (.int .i32) (.paren (.binary .bitAnd (.var "hold") (.lit 255 .i32 .none .hex))))),
        .expr (.assign .eq (.arrow (.arrow (.var "state") "head") "os")
          (.cast (.int .i32) (.paren (.binary .shr (.var "hold") (.lit 8))))) ]) none,
    .ifStmt (ifHdrCrcCond 4) ifCrc2Ann none,
    ifInitBitsAnn,
    .expr (hdSetMode "EXLEN") ]

theorem ifSwitchList_os (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 32).take 6 = .caseStmt 16183 .nop :: AnnStmt.eraseList (osTail ctx strict) :=
  rfl

/-- `case OS:` -/
theorem vc_os_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16183) (hK : IfCaseK ctx n k)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16184 → rv'.bits = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (osTail ctx strict ++ rest) := by
  have hnt : ifTerminal sf.mode.toNat = false := by rw [hmode]; decide
  -- `NEEDBITS(16)`
  refine if_seq1 (fun s2 => ∃ rv2, IfCore ctx rv2 sf sv s2 ∧ 16 ≤ rv2.bits ∧ NbAgree rv rv2 ∧
      rv2.have_ ≤ rv.have_ ∧ s2.mem = s.mem ∧ s2.os = s.os)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifNeedAnnM
    refine vc_needbitsM (e := .lit ((16 : Nat) : Int)) (nValFn := fun _ => 16) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits ((16 : Nat) : Int)) h.core (by decide) rfl
      (fun rv1 s1 K _ _ _ hK => by rcases s1; rw [vcExprR_lit_mk]; exact hK) ?_ ?_
    · intro rv' s' hc' h0 _ hag hmem _
      exact hK.leave s' (hdr_leave_of_pull h hc' h0 hag hmem)
    · intro rv' s' hc' hlo _ hag hhv hmem hos
      exact ⟨rv', hc', hlo, hag, hhv, hmem, hos⟩
  rintro s2 ⟨rv2, hc2, hlo2, hag2, hhv2, hmem2, _⟩
  have h9 := hag2.2.2.2.2.2.2.2.2
  have h2 : HdrState ctx n rv2 sf sv s2 :=
    hdr_step h hc2 rfl h.lo h.hi (by rw [hmem2]; exact h.msg) (by rw [hmem2]; exact h.headOk)
      (by unfold ifProg; rw [hag2.2.2.2.2.2.2.1]; omega) hhv2 hag2.2.2.2.2.1 hag2.1
  -- `if (state->head != Z_NULL) { head->xflags = (int)(hold & 0xff); head->os = (int)(hold >> 8); }`
  have hfl_x : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "xflags" =
      some (16, .int .i32) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "xflags" = some _)
  have hfl_o : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "os" =
      some (20, .int .i32) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "os" = some _)
  refine if_seq1 (fun s5 => IfCore ctx rv2 sf sv s5 ∧ IfHeadOk ctx s5.mem ∧
      IfMsgOk ctx s5.mem ∧ HdOutFr ctx s2.mem s5.mem) (fun _ => rfl) (fun lbl => hrest lbl)
    (headIfStore2 hfl_x (by decide) (by decide) (by decide) hfl_o (by decide) (by decide) (by decide)
      ?_ ?_ hc2 h2.headC h2.headOk h2.inv h2.msg (fun s5 hc5 hho5 _ hm5 hfo => ⟨hc5, hho5, hm5, hfo⟩)) ?_
  · intro rvx sfx svx sx hcx K hK
    rcases sx with ⟨regsx, stkx, mx, osx⟩
    have hrx : regsx = mkIfRegs ctx rvx := hcx.regs_eq
    subst hrx
    have hlu_h : (mkIfRegs ctx rvx).lookup "hold" =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits rvx.hold), .int .u64) := rfl
    simp only [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_h,
      vcVarCont_some, vcExprR_lit_mk, Sem.ofIntCast, CTy.decay]
    repeat' (first | exact hK _ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)
  · intro rvx sfx svx sx hcx K hK
    rcases sx with ⟨regsx, stkx, mx, osx⟩
    have hrx : regsx = mkIfRegs ctx rvx := hcx.regs_eq
    subst hrx
    have hlu_h : (mkIfRegs ctx rvx).lookup "hold" =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits rvx.hold), .int .u64) := rfl
    simp only [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_h,
      vcVarCont_some, vcExprR_lit_mk, Sem.ofIntCast, CTy.decay]
    repeat' (first | exact hK _ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)
  rintro s5 ⟨hc5, hho5, hm5, hfo5⟩
  have h5 : HdrState ctx n rv2 sf sv s5 :=
    hdr_step h2 hc5 rfl h.lo h.hi hm5 hho5 (Nat.le_refl _) (Nat.le_refl _) rfl rfl (hofr := hfo5)
  -- conditional `CRC2`
  refine if_seq1 (fun s6 => ∃ ck : BitVec 64, IfCore ctx rv2 { sf with check := ck } sv s6 ∧
      SetFr ctx s5 s6) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_if_crc2 hctr hc5 (fun s' bv hc' hfr => ⟨bv, hc', hfr⟩)) ?_
  rintro s6 ⟨ck6, hc6, hfr6⟩
  have h6 : HdrState ctx n rv2 { sf with check := ck6 } sv s6 :=
    hdr_step h5 hc6 rfl h.lo h.hi (h5.msg.of_fr h5.core.frame hfr6) (h5.headOk.of_fr hfr6)
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  -- `INITBITS();`
  refine if_seq1 (fun s7 => IfCore ctx { rv2 with hold := 0, bits := 0 }
      { sf with check := ck6 } sv s7 ∧ s7.mem = s6.mem)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifInitBitsAnn ifDw0
    exact vc_initbits hc6 (fun s' hc' hm _ => ⟨hc', hm⟩)
  rintro s7 ⟨hc7, hm7⟩
  have h7 : HdrState ctx n { rv2 with hold := 0, bits := 0 }
      { sf with check := ck6 } sv s7 :=
    hdr_step h6 hc7 rfl h.lo h.hi (by rw [hm7]; exact h6.msg) (by rw [hm7]; exact h6.headOk)
      (by unfold ifProg; dsimp only; omega) (Nat.le_refl _) rfl rfl
  -- `state->mode = EXLEN;`
  have hlu_g : ctx.baseEnv.lookup "EXLEN" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "EXLEN" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "EXLEN" = some ((16184 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_EXLEN
  rcases s7 with ⟨regs7, stk7, m7, os7⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.expr (hdSetMode "EXLEN") :: rest)
  refine if_seq1 (fun s8 => IfCore ctx { rv2 with hold := 0, bits := 0 }
      { { sf with check := ck6 } with mode := BitVec.ofNat 32 16184 } sv s8 ∧
      SetFr ctx ⟨regs7, stk7, m7, os7⟩ s8) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode hc7 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s8 ⟨hc8, hfr8⟩
  exact hnext _ _ s8 (hdr_step h7 hc8 rfl (by dsimp only; decide) (by dsimp only; decide) (h7.msg.of_fr h7.core.frame hfr8)
    (h7.headOk.of_fr hfr8) (Nat.le_refl _) (Nat.le_refl _) rfl rfl) rfl rfl

end Zlib.Proof.InflateMain
