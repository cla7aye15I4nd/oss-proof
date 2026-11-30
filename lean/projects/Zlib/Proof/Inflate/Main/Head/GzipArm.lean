import Zlib.Proof.Inflate.Main.Head.Gzip
import Zlib.Proof.Inflate.Main.Head.Case

/-!
# `Zlib.Proof.InflateMainHeadGzipArm` — the gzip-magic arm of `case HEAD:` (`HeadGzipVC`) and
the complete `case HEAD:` theorem `vc_head_case_all`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

theorem SetFr.of_mem_eq {ctx : IfCtx} {s s' : SymState} (h : s'.mem = s.mem) : SetFr ctx s s' :=
  ⟨fun b _ _ _ _ => by rw [h], by rw [h], fun ht => hd_tot_of_eq ht h⟩

theorem headGzipVC_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hctr : IfHdrContracts ctx contracts) : HeadGzipVC ctx strict contracts := by
  intro rvE rv sf sv sE s2 k n he hn _ hc hlo _ hag hmem _ hK hnorm
  rcases s2 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hmem' : m = sE.mem := hmem
  have h4 : sizeofTy ctx.prog.tags (.int .u32) = 4 := sizeofTy_int _ _
  have a4 : alignofTy ctx.prog.tags (.int .u32) = 4 := alignofTy_int _ _
  have hfl_wb : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wbits" = some (68, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wbits" = some _)
  have hcons := head_consumed he hlo hag
  have h9 := hag.2.2.2.2.2.2.2.2
  -- the arm body
  have hblock : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩
      (.block [
        .ifStmt (.binary .eq (.arrow (.var "state") "wbits") (.lit 0))
          (.expr (.assign .eq (.arrow (.var "state") "wbits") (.lit 15))) none,
        .expr (.assign .eq (.arrow (.var "state") "check")
          (.call (.var "crc32") [.lit 0 .i64 .L, .lit 0, .lit 0])),
        ifCrc2Ann,
        ifInitBitsAnn,
        .expr (hdSetMode "FLAGS"),
        .breakStmt ]) := by
    rw [vcStmtGen_block_cons_mk]
    refine if_seq1 (fun s1 => ∃ sf1, IfCore ctx rv sf1 sv s1 ∧ SetFr ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ s1 ∧
        sf1 = { sf with wbits := sf1.wbits } ∧
        ((sf.wbits ≠ 0 ∧ sf1.wbits = sf.wbits) ∨ (sf.wbits = 0 ∧ sf1.wbits.toNat = 15)))
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · show vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) _ _
        (.ifStmt (.binary .eq (.arrow (.var "state") "wbits") (.lit 0))
          (.expr (.assign .eq (.arrow (.var "state") "wbits") (.lit 15))) none)
      rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
      have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
      rw [hlu_st, vcVarCont_some]
      refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
      dsimp only [CTy.decay, CTy.unqual]
      rw [hfl_wb]
      unfold vcReadHeapPlace
      dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
      have h68 : Int64.ofInt ((0 : Int64).toInt + (68 : Nat)) = Int64.ofNat 68 := rfl
      obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
      rw [h68, hc.state_at.rd_wbits]
      refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
      dsimp only
      rw [vcExprR_lit_mk]
      dsimp only [CTy.decay, Sem.ofIntCast]
      erw [Zlib.Proof.Infback.vcBinary_eq_u32_i32 sf.wbits (BitVec.ofInt IntKind.i32.bits 0)]
      refine ⟨trivial, ?_⟩
      unfold vcBranch vcTruthy
      dsimp only
      have hz : ((BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat : Int) = 0 := rfl
      rw [hz]
      refine ⟨fun hne => ?_, fun heq => ?_⟩
      · have hw0 : sf.wbits = 0 := by
          split at hne
          · rename_i hcm
            apply BitVec.eq_of_toNat_eq
            have h2 : (sf.wbits.toNat : Int) = 0 := (cmpOrd_eq_true_iff.mp hcm).trans rfl
            show sf.wbits.toNat = 0
            omega
          · exact absurd rfl hne
        refine hd_vc_st_set_e (P := fun v t => v = .int .i32 (BitVec.ofInt IntKind.i32.bits 15) ∧ t = .int .i32)
          (cvf := fun _ => .int .u32 (BitVec.ofNat 32 15)) (sff := fun _ => { sf with wbits := BitVec.ofNat 32 15 })
          (rty := .int .u32)
          hc hfl_wb rfl
          (fun K hK => by rw [vcExprR_lit_mk]; exact hK _ _ ⟨rfl, rfl⟩)
          (fun v t hP m K => by obtain ⟨rfl, rfl⟩ := hP; rfl)
          (fun v t hP => ⟨_, rfl⟩) rfl h4 a4 ⟨2, rfl⟩ rfl (by decide)
          (fun _ _ _ e he hd => by
          simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hd (by decide))
          (fun _ => rfl)
          (fun _ _ _ e he hnd => by
          simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
          (fun v t s' hP hc' hfr => ⟨_, hc', hfr, rfl, Or.inr ⟨hw0, rfl⟩⟩)
      · have hw0 : sf.wbits ≠ 0 := by
          split at heq
          · exact absurd (by decide) heq
          · rename_i hcm; intro h0; apply hcm; exact cmpOrd_eq_true_iff.mpr (by rw [h0]; rfl)
        exact ⟨sf, hc, SetFr.refl _ _, rfl, Or.inl ⟨hw0, rfl⟩⟩

    rintro s1 ⟨sf1, hc1, hfr1, hsf1, hwb1⟩
    refine if_seq1 (fun s2 => ∃ bv : BitVec 64, IfCore ctx rv { sf1 with check := bv } sv s2 ∧
        SetFr ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ s2)
      (fun _ => rfl) (fun _ => rfl)
      (vc_crc_init hctr hc1 (fun s' bv hc' hfr => ⟨bv, hc', hfr1.trans hfr⟩)) ?_
    rintro s2 ⟨bv2, hc2, hfr2⟩
    refine if_seq1 (fun s3 => ∃ bv : BitVec 64, IfCore ctx rv { sf1 with check := bv } sv s3 ∧
        SetFr ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ s3)
      (fun _ => rfl) (fun _ => rfl)
      (vc_crc2 hctr hc2 (fun s' bv hc' hfr => ⟨bv, hc', hfr2.trans hfr⟩)) ?_
    rintro s3 ⟨bv3, hc3, hfr3⟩
    refine if_seq1 (fun s4 => IfCore ctx { rv with hold := 0, bits := 0 } { sf1 with check := bv3 } sv s4 ∧
        SetFr ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ s4) (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · unfold ifInitBitsAnn ifDw0
      exact vc_initbits hc3 (fun s' hc' hm _ => ⟨hc', hfr3.trans (SetFr.of_mem_eq hm)⟩)
    rintro s4 ⟨hc4, hfr4⟩
    have hlu_g : ctx.baseEnv.lookup "FLAGS" = none :=
      baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "FLAGS" (by decide))
    have henum : Sem.enumConst? ctx.prog.tags "FLAGS" = some ((16181 : Nat) : Int) := by
      rw [ctx.h.prog_tags_eq]; exact enumConst_FLAGS
    refine if_seq1 (fun s5 => IfCore ctx { rv with hold := 0, bits := 0 }
        { sf1 with check := bv3, mode := BitVec.ofNat 32 16181 } sv s5 ∧
        SetFr ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ s5)
      (fun _ => rfl) (fun _ => rfl)
      (vc_set_mode hc4 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk =>
        ⟨hc', hfr4.trans (SetFr.of_st hblk)⟩)) ?_
    rintro s5 ⟨hc5, hfr5⟩
    rcases s5 with ⟨regs5, stk5, m5, os5⟩
    have hr5 : regs5 = mkIfRegs ctx { rv with hold := 0, bits := 0 } := hc5.regs_eq
    have hs5 : stk5 = ctx.stkEnv := hc5.stack_eq
    subst hr5 hs5
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx { rv with hold := 0, bits := 0 },
      ctx.stkEnv, m5, os5⟩) (rLen := (mkIfRegs ctx rv).length) (sLen := ctx.stkEnv.length) rfl rfl]
    have hmsg0 : IfMsgOk ctx (⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ : SymState).mem := by
      show IfMsgOk ctx m; rw [hmem']; exact he.msg
    have hho0 : IfHeadOk ctx (⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ : SymState).mem := by
      show IfHeadOk ctx m; rw [hmem']; exact he.headOk
    obtain ⟨hlt, hinv'⟩ := head_final_brk (rv3 := rv) (L := 15) (ifInvStep_holds ctx) he hc5
      (hmsg0.of_fr hc.frame hfr5) (hho0.of_fr hfr5)
      ⟨by rw [hsf1]; try rfl, Or.inr (Or.inr rfl), hwb1⟩ ⟨by decide, by decide⟩
      (by omega) hag.2.2.2.2.2.2.1 hag.2.2.2.2.1 hag.1
      (fun a b => by have := hcons a b; omega)
      ((HdOutFr.of_eq hmem').trans (HdOutFr.of_oth hc hfr5.1 hfr5.2.1))
    exact hK.brk _ (hn ▸ hlt) hinv'
  -- the condition `(state->wrap & 2) && hold == 0x8b1f`
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have hrd := hc.state_at.rd_wrap
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  unfold ifHeadGzip
  rw [vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk,
    vcExprR_var_mk, hlu_st, hlu_h, vcVarCont_some, infStatePtrTy, CTy.unqual, CTy.decay, hfl,
    vcReadHeapPlace, h16, hrd, vcExprR_lit_mk, Sem.ofIntCast, vcBranch, vcTruthy]
  repeat' (first | exact hblock | exact hnorm | exact ⟨stblk, hstb⟩ | decide | exact Val.noConfusion | exact List.not_mem_nil | trivial | rfl | apply And.intro | intro _)

/-- `case HEAD:` of `inflate()`, fully proved (inputs: the `adler32` / `crc32` contract-env
entries). -/
theorem vc_head_case_all {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (he : HeadEntry ctx rv sf sv s) (hn : n = ifMeas ctx s) (hK : IfCaseK ctx n k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifHeadTail ctx strict ++ rest) :=
  vc_head_case_gz hctr (headGzipVC_holds hctr) hrest he hn hK

end Zlib.Proof.InflateMain
