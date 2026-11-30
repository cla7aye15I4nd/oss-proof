import Zlib.Proof.Inflate.Main.Head.Hdr

/-!
# `Zlib.Proof.InflateMainHeadDict` — `case DICTID:` (falls through into DICT) and `case DICT:`
(falls through into TYPE)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy annotateInfbackListAux)

set_option maxRecDepth 200000

theorem vc_check_adler_e {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} (hc : IfCore ctx rv sf sv s)
    (he : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ bv : BitVec IntKind.u64.bits, K (.int .u64 bv) (.int .u64) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check") e))) := by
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
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_strm, hlu_st, vcVarCont_some,
    vcExprR_assign_arrow_mk, infStatePtrTy, strmParamTy, CTy.decay, CTy.unqual,
    hfl_ad', hfl_ck, isAggTy, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine he _ (fun bv_ad => ?_)
  have hc7 := hc
  unfold vcAssignPlaceFinish
  obtain ⟨stblk, hstb, _⟩ := hc7.base.st_meta
  refine ⟨⟨stblk, hstb⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine cast (Zlib.Proof.Infback.vcCast_u64_id (m := m) bv_ad).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  rw [h40]
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m) hc7.base.st_meta 40 (.int .u64)
    (.int .u64 bv_ad) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) (.int .u64 bv_ad) = some m8 at hwr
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
  · dsimp only
    have hsb8 : m8.blocks ctx.sb = m.blocks ctx.sb := hmut8.2.1 _ ctx.sb_ne_st
    have hsb7 : m.blocks ctx.sb = m.blocks ctx.sb := rfl
    obtain ⟨sb8, hsb8', _, h08, hsz8', _⟩ := hc8.strm_bounds
    rw [ctx.strm_field_pres (fld := "msg") (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩)
      hsb8' h08 hsz8' hmut9 (by rw [sizeofTy_ptr]; decide) (by rw [sizeofTy_ptr]; dsimp only; omega)]
    show readField? ctx.prog.tags m8 (.ptr ctx.sb ctx.soff) _ _ = readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) _ _
    rw [readField?_congr_block _ hsb8, readField?_congr_block _ hsb7]
  · intro ht
    obtain ⟨sb8, hsb8', _, h08, hsz8', _⟩ := hc8.strm_bounds
    have had : ∃ a, readNatField? ctx.prog.tags m9 ctx.strm "z_stream_s" "adler" = some a := by
      unfold readNatField?
      rw [readField?_strm_eq (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩)]
      erw [hrd9]
      exact ⟨_, rfl⟩
    exact (ht.of_sb_eq (hmut8.2.1 _ ctx.sb_ne_st)).of_adler hmut9 (by omega) (by omega)
      ⟨sb8, hsb8', h08, hsz8'⟩ had

/-- Break of a header mode into `TYPE` (rank 3 → 1). -/
theorem hdr_type_brk' {ctx : IfCtx} {n : Nat} {rv rv' : IfRegs} {sf sf' : IfFields} {sv : IfStkVals}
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

theorem vcBinary_shr_u64_any {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.u64.bits) (b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shr (.int .u64 a) (.int .u64) (.int .i32 b) (.int .i32) K =
      ((0 ≤ valIntNum .i32 b ∧ valIntNum .i32 b < (IntKind.u64.bits : Int)) ∧
        K (.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 a) >>> (valIntNum .i32 b).toNat))
          (.int .u64)) := rfl

theorem vcBinary_shl_u64_any {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.u64.bits) (b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shl (.int .u64 a) (.int .u64) (.int .i32 b) (.int .i32) K =
      ((0 ≤ valIntNum .i32 b ∧ valIntNum .i32 b < (IntKind.u64.bits : Int)) ∧
        K (.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 a) <<< (valIntNum .i32 b).toNat))
          (.int .u64)) := rfl

theorem vcBinary_add_u64_u64_any {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.u64.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u64 a) (.int .u64) (.int .u64 b) (.int .u64) K =
      ((vcIntBinOp .add .u64 a .u64 b).1 ∧
        K (.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 a) +
          BitVec.ofInt IntKind.u64.bits (valIntNum .u64 b))) (.int .u64)) := rfl

def zswapE : CExpr :=
  (.paren (.binary .add (.binary .add (.binary .add
        (.paren (.binary .bitAnd (.paren (.binary .shr (.paren (.var "hold")) (.lit 24))) (.lit 255 .i32 .none .hex)))
        (.paren (.binary .bitAnd (.paren (.binary .shr (.paren (.var "hold")) (.lit 8))) (.lit 65280 .i32 .none .hex))))
        (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var "hold")) (.lit 65280 .i32 .none .hex))) (.lit 8))))
        (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var "hold")) (.lit 255 .i32 .none .hex))) (.lit 24)))))

def dictidTail (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [ ifNeedAnnM ctx strict 32,
    .expr (.assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check") zswapE)),
    ifInitBitsAnn,
    .expr (hdSetMode "DICT") ]

theorem ifSwitchList_dictid (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 58).take 5 = .caseStmt 16189 .nop :: AnnStmt.eraseList (dictidTail ctx strict) :=
  rfl

/-- `case DICTID:` -/
theorem vc_dictid_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (_hmode : sf.mode.toNat = 16189) (hK : IfCaseK ctx n k)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16190 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (dictidTail ctx strict ++ rest) := by
  refine if_seq1 (fun s2 => ∃ rv2, IfCore ctx rv2 sf sv s2 ∧ 32 ≤ rv2.bits ∧ NbAgree rv rv2 ∧
      rv2.have_ ≤ rv.have_ ∧ s2.mem = s.mem ∧ s2.os = s.os)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifNeedAnnM
    refine vc_needbitsM (e := .lit ((32 : Nat) : Int)) (nValFn := fun _ => 32) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits ((32 : Nat) : Int)) h.core (by decide) rfl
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
  refine if_seq1 (fun s3 => ∃ bv : BitVec 64, IfCore ctx rv2 { sf with check := bv } sv s3 ∧
      SetFr ctx s2 s3) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_check_adler_e hc2 ?_ (fun s' bv hc' hfr => ⟨bv, hc', hfr⟩)) ?_
  · intro K hK
    rcases s2 with ⟨regs2, stk2, m2, os2⟩
    have hr2 : regs2 = mkIfRegs ctx rv2 := hc2.regs_eq
    subst hr2
    have hlu_h : (mkIfRegs ctx rv2).lookup "hold" =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv2.hold), .int .u64) := rfl
    unfold zswapE
    simp only [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_h, vcVarCont_some,
      vcExprR_lit_mk, Sem.ofIntCast, CTy.decay, vcBinary_shr_u64_any, vcBinary_shl_u64_any,
      vcBinary_bitAnd_u64_i32, vcBinary_add_u64_u64_any]
    repeat' (first | exact hK _ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)
  rintro s3 ⟨ck3, hc3, hfr3⟩
  have h3 : HdrState ctx n rv2 { sf with check := ck3 } sv s3 :=
    hdr_step h2 hc3 rfl h.lo h.hi (h2.msg.of_fr h2.core.frame hfr3) (h2.headOk.of_fr hfr3)
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  refine if_seq1 (fun s4 => IfCore ctx { rv2 with hold := 0, bits := 0 } { sf with check := ck3 } sv s4 ∧
      s4.mem = s3.mem) (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifInitBitsAnn ifDw0
    exact vc_initbits hc3 (fun s' hc' hm _ => ⟨hc', hm⟩)
  rintro s4 ⟨hc4, hm4⟩
  have h4 : HdrState ctx n { rv2 with hold := 0, bits := 0 } { sf with check := ck3 } sv s4 :=
    hdr_step h3 hc4 rfl h.lo h.hi (by rw [hm4]; exact h3.msg) (by rw [hm4]; exact h3.headOk)
      (by unfold ifProg; dsimp only; omega) (Nat.le_refl _) rfl rfl
  have hlu_g : ctx.baseEnv.lookup "DICT" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "DICT" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "DICT" = some ((16190 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_DICT
  rcases s4 with ⟨regs4, stk4, m4, os4⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.expr (hdSetMode "DICT") :: rest)
  refine if_seq1 (fun s5 => IfCore ctx { rv2 with hold := 0, bits := 0 }
      { { sf with check := ck3 } with mode := BitVec.ofNat 32 16190 } sv s5 ∧
      SetFr ctx ⟨regs4, stk4, m4, os4⟩ s5) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode hc4 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s5 ⟨hc5, hfr5⟩
  exact hnext _ _ s5 (hdr_step h4 hc5 rfl (by dsimp only; decide) (by dsimp only; decide)
    (h4.msg.of_fr h4.core.frame hfr5) (h4.headOk.of_fr hfr5) (Nat.le_refl _) (Nat.le_refl _) rfl rfl) rfl

/-- The `if (state->havedict == 0) { RESTORE(); strm->total_in += in - strm->avail_in;
return Z_NEED_DICT; }` statement (annotated as the epilogue annotates). -/
def dictRetAnn : AnnStmt :=
  ((annotateInfbackListAux ifAnnCfg0 0 0 ((ifSwitchList.drop 64).take 1)).1).headD .nop

def ifDictAdlerE : CExpr :=
  .assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check")
    (.call (.var "adler32") [.lit 0 .i64 .L, .lit 0, .lit 0]))

def dictTail : List AnnStmt :=
  [ dictRetAnn, .expr ifDictAdlerE, .expr (hdSetMode "TYPE") ]

theorem ifSwitchList_dict :
    (ifSwitchList.drop 63).take 4 = .caseStmt 16190 .nop :: AnnStmt.eraseList dictTail := rfl

/-- `case DICT:`.  The `Z_NEED_DICT` return arm (`RESTORE`, `total_in`, `return`) is the explicit
hypothesis `hret` (it is a function return, discharged against the `inflate` post by the owner
of the epilogue); the normal path falls through into TYPE with the shared loop invariant at a
strictly smaller measure. -/
theorem vc_dict_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (_hmode : sf.mode.toNat = 16190)
    (hret : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := fun s' => s' = s } s dictRetAnn)
    (hnext : ∀ s', ifMeas ctx s' < n → IfLoopInvS ctx (ifMeas ctx s') s' →
      (∀ rv' sf' sv', IfCore ctx rv' sf' sv' s' → sf'.mode.toNat = 16191) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (dictTail ++ rest) := by
  refine if_seq1 (fun s' => s' = s) (fun _ => rfl) (fun lbl => ?_) hret ?_
  · show AnnStmt.annHasLabelList lbl (_ :: _ :: rest) = false
    exact hrest lbl
  intro s' hs'; rw [hs']
  refine if_seq1 (fun s3 => ∃ bv : BitVec 64, IfCore ctx rv { sf with check := bv } sv s3 ∧
      SetFr ctx s s3) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_adler_init hctr h.core (fun s' bv hc' hfr => ⟨bv, hc', hfr⟩)) ?_
  rintro s3 ⟨ck3, hc3, hfr3⟩
  have hlu_g : ctx.baseEnv.lookup "TYPE" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "TYPE" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "TYPE" = some ((16191 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE
  refine if_seq1 (fun s4 => IfCore ctx rv { { sf with check := ck3 } with mode := BitVec.ofNat 32 16191 } sv s4 ∧
      SetFr ctx s3 s4) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode hc3 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s4 ⟨hc4, hfr4⟩
  have hfr := hfr3.trans hfr4
  obtain ⟨hlt, hinv'⟩ := hdr_type_brk' h hc4 rfl rfl (h.msg.of_fr h.core.frame hfr)
    (h.headOk.of_fr hfr) (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  exact hnext s4 hlt hinv' (fun rv' sf' sv' hc' => (Option.some.inj (hc'.state_at.readNat_mode_b.symm.trans
    hc4.state_at.readNat_mode_b)).trans (by dsimp only; decide))

end Zlib.Proof.InflateMain
