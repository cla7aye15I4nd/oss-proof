import Zlib.Proof.Inflate.Main.Head.Hdr

/-!
# `Zlib.Proof.InflateMainHeadTime` — `case TIME:` of `inflate()` (falls through into OS)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

def timeTail (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [ ifNeedAnnM ctx strict 32,
    .ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") "time") (.var "hold"))) none,
    .ifStmt (ifHdrCrcCond 4) ifCrc4Ann none,
    ifInitBitsAnn,
    .expr (hdSetMode "OS") ]

theorem ifSwitchList_time (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 26).take 6 = .caseStmt 16182 .nop :: AnnStmt.eraseList (timeTail ctx strict) :=
  rfl

/-- `case TIME:` -/
theorem vc_time_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16182) (hK : IfCaseK ctx n k)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16183 → rv'.bits = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (timeTail ctx strict ++ rest) := by
  have hnt : ifTerminal sf.mode.toNat = false := by rw [hmode]; decide
  -- `NEEDBITS(32)`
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
  -- `if (state->head != Z_NULL) state->head->time = hold;`
  have hfl_tm : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "time" =
      some (8, .typedef "uLong" (.int .u64)) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
      (by zlib_schema_field_tac : gzHeaderSchema.field? "time" = some _)
  refine if_seq1 (fun s5 => IfCore ctx rv2 sf sv s5 ∧ IfHeadOk ctx s5.mem ∧
      IfMsgOk ctx s5.mem ∧ HdOutFr ctx s2.mem s5.mem) (fun _ => rfl) (fun lbl => hrest lbl)
    (headIfStore_u64 hfl_tm (by decide) (by decide) (Or.inl (by decide)) ?_ hc2 h2.headC h2.headOk
      h2.inv h2.msg (fun s5 hc5 hho5 _ hm5 _ hfo => ⟨hc5, hho5, hm5, hfo⟩)) ?_
  · intro rvx sfx svx sx hcx K hK
    rcases sx with ⟨regsx, stkx, mx, osx⟩
    have hrx : regsx = mkIfRegs ctx rvx := hcx.regs_eq
    subst hrx
    have hlu_h : (mkIfRegs ctx rvx).lookup "hold" =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits rvx.hold), .int .u64) := rfl
    rw [vcExprR_var_mk, hlu_h, vcVarCont_some]
    exact ⟨rfl, List.not_mem_nil, Val.noConfusion, hK _⟩
  rintro s5 ⟨hc5, hho5, hm5, hfo5⟩
  have h5 : HdrState ctx n rv2 sf sv s5 :=
    hdr_step h2 hc5 rfl h.lo h.hi hm5 hho5 (Nat.le_refl _) (Nat.le_refl _) rfl rfl (hofr := hfo5)
  -- conditional `CRC4`
  refine if_seq1 (fun s6 => ∃ ck : BitVec 64, IfCore ctx rv2 { sf with check := ck } sv s6 ∧
      SetFr ctx s5 s6) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_if_crc4 hctr hc5 (fun s' bv hc' hfr => ⟨bv, hc', hfr⟩)) ?_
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
  -- `state->mode = OS;`
  have hlu_g : ctx.baseEnv.lookup "OS" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "OS" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "OS" = some ((16183 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_OS
  rcases s7 with ⟨regs7, stk7, m7, os7⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.expr (hdSetMode "OS") :: rest)
  refine if_seq1 (fun s8 => IfCore ctx { rv2 with hold := 0, bits := 0 }
      { { sf with check := ck6 } with mode := BitVec.ofNat 32 16183 } sv s8 ∧
      SetFr ctx ⟨regs7, stk7, m7, os7⟩ s8) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode hc7 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s8 ⟨hc8, hfr8⟩
  exact hnext _ _ s8 (hdr_step h7 hc8 rfl (by dsimp only; decide) (by dsimp only; decide) (h7.msg.of_fr h7.core.frame hfr8)
    (h7.headOk.of_fr hfr8) (Nat.le_refl _) (Nat.le_refl _) rfl rfl) rfl rfl

end Zlib.Proof.InflateMain
