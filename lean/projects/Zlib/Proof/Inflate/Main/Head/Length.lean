import Zlib.Proof.Inflate.Main.Head.Hdr

/-!
# `Zlib.Proof.InflateMainHeadLength` — `case LENGTH:` of `inflate()` (falls through into DONE)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

def lengthBlock (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .block [ ifNeedAnnM ctx strict 32,
    .ifStmt (.logAnd (.paren (.binary .bitAnd (.arrow (.var "state") "wrap") (.lit 4)))
        (.binary .ne (.var "hold") (.paren (.binary .bitAnd (.arrow (.var "state") "total")
          (.lit 4294967295 .u32 .none .hex)))))
      (ifBadBlock "incorrect length check") none,
    ifInitBitsAnn ]

def lengthTail (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [ .ifStmt (.logAnd (.arrow (.var "state") "wrap") (.arrow (.var "state") "flags"))
      (lengthBlock ctx strict) none,
    .expr (hdSetMode "DONE") ]

theorem ifSwitchList_lengthCase (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 178).take 3 = .caseStmt 16207 .nop :: AnnStmt.eraseList (lengthTail ctx strict) :=
  rfl

/-- At LENGTH, input has been consumed whenever the call started at HEAD with `bits = 0`. -/
theorem len_cons {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16207) :
    ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ < ctx.availIn0 := by
  intro hm0 hb0
  have hle := hh.core.in_buf.1
  rcases Nat.lt_or_ge rv.have_ ctx.availIn0 with hlt | hge
  · exact hlt
  · obtain ⟨_, _, hmo⟩ := hh.ghost.noInput hm0 hb0 (by omega)
    have e1 : M_HEAD = 16180 := rfl; have e2 : M_TYPEDO = 16192 := rfl
    rcases hmo with h1 | h1 <;> omega

/-- Post of the LENGTH check `if`. -/
def LenJ (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) (s1 : SymState) :
    Prop :=
  ∃ rv1, IfCore ctx rv1 sf sv s1 ∧ SetFr ctx s s1 ∧ rv1.have_ ≤ rv.have_ ∧ rv1.out = rv.out ∧
    rv1.ret = rv.ret ∧ ifProg rv1.left rv1.have_ rv1.bits ≤ ifProg rv.left rv.have_ rv.bits ∧
    rv1.left = rv.left

set_option linter.unusedSimpArgs false in
/-- `case LENGTH:` -/
theorem vc_length_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hh : IfHead ctx rv sf sv s) (hn : n = ifMeas ctx s) (hmode : sf.mode.toNat = 16207)
    (hK : IfCaseK ctx n k)
    (hnext : ∀ s', ifMeas ctx s' < n → IfLoopInvS ctx (ifMeas ctx s') s' →
      (∀ rv' sf' sv', IfCore ctx rv' sf' sv' s' → sf'.mode.toNat = 16208) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (lengthTail ctx strict ++ rest) := by
  have hc := hh.core
  have hcons := len_cons hh hmode
  have hret0 : rv.ret = .int .i32 0 := hh.ret0 (by rw [hmode]; decide)
  have hho : IfHeadOk ctx s.mem := IfHeadOk.ofHead hh.headC hh.headFix hh.lf.2.2
  have hnt : ifTerminal sf.mode.toNat = false := by rw [hmode]; decide
  have hmeasS : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits :=
    ifMeas_eq hc hc.state_at.hd_readNat_mode
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have hfl_tt : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "total" = some (48, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "total" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have h48 : Int64.ofInt ((0 : Int64).toInt + (48 : Nat)) = Int64.ofNat 48 := rfl
  refine if_seq1 (LenJ ctx rv sf sv s) (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · have hnorm : LenJ ctx rv sf sv s s :=
      ⟨rv, hc, SetFr.refl _ _, Nat.le_refl _, rfl, rfl, Nat.le_refl _, rfl⟩
    have hblock : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
        { k with normal := LenJ ctx rv sf sv s } s (lengthBlock ctx strict) := by
      rcases s with ⟨regs, stk, m, os⟩
      have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
      have hstk0 : stk = ctx.stkEnv := hc.stack_eq
      subst hregs0 hstk0
      unfold lengthBlock
      rw [vcStmtGen_block_cons_mk]
      refine if_seq1 (fun s2 => ∃ rv2, IfCore ctx rv2 sf sv s2 ∧ 32 ≤ rv2.bits ∧ NbAgree rv rv2 ∧
          rv2.have_ ≤ rv.have_ ∧ s2.mem = m ∧ s2.os = os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
      · unfold ifNeedAnnM
        refine vc_needbitsM (e := .lit ((32 : Nat) : Int)) (nValFn := fun _ => 32) (ik := .i32)
          (nbv := BitVec.ofInt IntKind.i32.bits ((32 : Nat) : Int)) hc (by decide) rfl
          (fun rv1 s1 K _ _ _ hK => by rcases s1; rw [vcExprR_lit_mk]; exact hK) ?_ ?_
        · intro rv' s' hc' h0 _ hag hmem _
          refine hK.leave _ ?_
          try dsimp only
          rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
            (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
          obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
          have hret' : rv'.ret = .int .i32 0 := a1.trans hret0
          refine ⟨rv', sf, sv, hc', by rw [hmem]; exact hh.inv, ⟨?_, ?_⟩, by rw [hmem]; exact hh.msg,
            ⟨0, hret', fun _ => Or.inl h0, Or.inl rfl⟩, ?_,
            ⟨⟨fun _ => by rw [hmode]; decide, (HdOutFr.of_eq hmem).ou hh.lf.1.2.1 a7,
            (HdOutFr.of_eq hmem).mc hh.lf.1.2.2.1, hh.head_eq⟩, hh.lf.2.1, hd_tot_of_eq hh.lf.2.2 hmem⟩⟩
          · intro hm0 hb0 hhv
            have := hcons hm0 hb0
            omega
          · intro _
            have e2 : M_LENGTH = 16207 := rfl
            exact Or.inr (Or.inl (by rw [hmode]))
          · intro r hr h1 _ _
            rw [hret'] at hr; cases hr; exact absurd h1 (by decide)
        · intro rv' s' hc' hlo _ hag hhv hmem hos
          exact ⟨rv', hc', hlo, hag, hhv, hmem, hos⟩
      rintro s2 ⟨rv2, hc2, hlo2, hag2, hhv2, hmem2, _⟩
      have h9 := hag2.2.2.2.2.2.2.2.2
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
          have hrd_tt : Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofNat 48) (.int .u64) =
              some (.int .u64 sf.total) :=
            hc2.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.head _))))))))))
          obtain ⟨stblk, hstb, _⟩ := hc2.base.st_meta
          simp only [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk,
            vcExprR_var_mk, hlu_st, hlu_h, vcVarCont_some, infStatePtrTy, CTy.unqual, CTy.decay,
            hfl_wr, hfl_tt, vcReadHeapPlace, h16, h48, hrd_wr, hrd_tt, vcExprR_lit_mk, Sem.ofIntCast,
            vcBranch, vcTruthy]
          repeat' (first | exact ⟨stblk, hstb⟩ | exact hK _ _ _ _ _ (fun _ => trivial) | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)
        · have hc2c : IfCore ctx rv2 sf sv s2 := hc2
          have hinv2 : InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw := by
            rw [hmem2]; exact hh.inv
          have hho2 : IfHeadOk ctx s2.mem := by rw [hmem2]; exact hho
          obtain ⟨hlt, hinv'⟩ := hdr_bad_brk (ifInvStep_holds ctx) hh.lf.2.1 hc2c hinv2 hnt hh.head_eq hho2 hfr
            (fun a b => by have := hcons a b; omega) hc' hin hrd hblk (htf hho2.2)
            ((HdOutFr.of_eq hmem2).ou hh.lf.1.2.1 (by first | rfl | assumption | exact hd_nb_left (by assumption))) hcs
          dsimp only
          rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
            (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
          refine hK.brk s' (Nat.lt_of_lt_of_le hlt ?_) hinv'
          rw [hn, hmeasS, ifMeas_eq hc2c hc2c.state_at.hd_readNat_mode]
          simp only [ifMeasOf, hnt, Bool.false_eq_true, ↓reduceIte]
          unfold ifProg; rw [hag2.2.2.2.2.2.2.1]; omega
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
      refine ⟨_, hc3, SetFr.of_mem_eq' hmem2, hhv2, hag2.2.2.2.2.1, hag2.1, ?_, hag2.2.2.2.2.2.2.1⟩
      unfold ifProg; dsimp only; rw [hag2.2.2.2.2.2.2.1]; omega
    rcases s with ⟨regs, stk, m, os⟩
    have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
    subst hregs0
    have hlu_st : (mkIfRegs ctx rv).lookup "state" =
        some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
    have hrd_fl := hc.state_at.rd_flags
    have hrd_wr := hc.state_at.rd_wrap
    obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
    rw [vcStmtGen_ifStmt_none_mk]
    simp only [vcExprR_logAnd_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
      infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl, hfl_wr, vcReadHeapPlace, h28, h16, hrd_fl, hrd_wr,
      vcBranch, vcTruthy]
    repeat' (first | exact hblock | exact hnorm | exact ⟨stblk, hstb⟩ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)
  rintro s1 ⟨rv1, hc1, hfr1, hhv1, hout1, hret1, hpr1, hlf1⟩
  -- `state->mode = DONE;`
  have hlu_g : ctx.baseEnv.lookup "DONE" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "DONE" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "DONE" = some ((16208 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_DONE
  refine if_seq1 (fun s2 => IfCore ctx rv1 { sf with mode := BitVec.ofNat 32 16208 } sv s2 ∧
      SetFr ctx s1 s2) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode hc1 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s2 ⟨hc2, hfr2⟩
  have hfr := hfr1.trans hfr2
  have hw8 := wbits_ge8_of_mode hh.inv hc.state_at ⟨by omega, by omega⟩
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw :=
    ifInvStep_holds ctx s.mem s2.mem s.os s2.os sf _ hh.inv hc.state_at hc2.state_at
      ⟨rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, Or.inl rfl,
        fun _ => hw8, by dsimp only; decide⟩ hc.base hc2.base hc.frame hc2.frame
  have hmeas' : ifMeas ctx s2 = ifMeasOf 16208 rv1.left rv1.have_ rv1.bits := by
    rw [ifMeas_eq hc2 hc2.state_at.hd_readNat_mode]; rfl
  have hlt : ifMeas ctx s2 < n := by
    rw [hn, hmeasS, hmeas']
    exact ifMeasOf_lt_of_terminal hnt (by decide)
  refine hnext s2 hlt (IfLoopInvL.mk' hc2 hinv' ⟨?_, ?_⟩ (hh.msg.of_fr hc.frame hfr) rfl
    (fun _ => hret1.trans hret0) hh.head_eq (hho.of_fr hfr) (by dsimp only; decide)
    (fun h1 => absurd h1 (by dsimp only; decide))
    ⟨⟨fun _ => by dsimp only; decide, (HdOutFr.of_oth hc hfr.1 hfr.2.1).ou hh.lf.1.2.1 (by first | rfl | assumption | exact hd_nb_left (by assumption)),
      (HdOutFr.of_oth hc hfr.1 hfr.2.1).mc hh.lf.1.2.2.1, hh.head_eq⟩, hh.lf.2.1, (hho.of_fr hfr).2⟩)
    (fun rv' sf' sv' hc' => (Option.some.inj (hc'.state_at.readNat_mode_b.symm.trans
      hc2.state_at.readNat_mode_b)).trans (by dsimp only; decide))
  · intro hm0 hb0 hhv
    have := hcons hm0 hb0
    omega
  · intro _
    exact Or.inr (Or.inr (Or.inl rfl))

end Zlib.Proof.InflateMain
