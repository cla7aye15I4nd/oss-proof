import Zlib.Proof.Inflate.Main.Dx.Match
import Zlib.Proof.Inflate.Main.CopyVC
import Zlib.Proof.Inflate.Main.Tbl.ArmA

/-!
# `Zlib.Proof.InflateMainDxMatchMid` — MATCH items 161..166 split

`dx_mid_of_split`: `DxMatchMidVC` from two narrowed obligations, `DxMatchSrcVC` (item 162, the
window / output source of the copy, including the "invalid distance too far back" arm) and
`DxMatchLoopVC` (item 166, `do { *put++ = *from++; } while (--copy);`), with items 161
(`copy = out - left;`), 163 (`if (copy > left) copy = left;`), 164 (`left -= copy;`) and 165
(`state->length -= copy;`) proved.  Interface: `DxSrcOK` (the source of the copy).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Len

set_option maxRecDepth 200000

/-- The source of the byte copy: `C` readable bytes in a block other than the output and state
blocks (the window), or `d ≥ 1` readable bytes just behind `put` in the output block (the copy
may then overlap its own output). -/
def DxSrcOK (ctx : IfCtx) (fr pt : Val) (m : Mem) (C : Nat) : Prop :=
  (∃ fb fo, fr = .ptr fb fo ∧ fb ≠ ctx.iw.stBid ∧ (∀ ob oo, ctx.nextOut0 = .ptr ob oo → fb ≠ ob) ∧
    Readable m fr C) ∨
  (∃ (ob : BlockId) (po : Int64) (d : Nat), pt = .ptr ob po ∧ fr = .ptr ob (Int64.ofInt (po.toInt - d)) ∧ 1 ≤ d ∧
    Readable m fr d)

def dxMatchItem (i : Nat) : CStmt := (ifSwitchList.drop i).headD .nop

def dxCopyOL : AnnStmt := .expr (.assign .eq (.var "copy") (.binary .sub (.var "out") (.var "left")))
def dxCopyMin : AnnStmt :=
  .ifStmt (.binary .gt (.var "copy") (.var "left")) (.expr (.assign .eq (.var "copy") (.var "left"))) none
def dxLeftSub : AnnStmt := .expr (.assign .subEq (.var "left") (.var "copy"))
def dxLenSub : AnnStmt := .expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy"))

/-- **Open** (narrowed): item 162. -/
def DxMatchSrcVC (ctx : IfCtx) (strict : Bool) : Prop :=
  ∃ A : AnnStmt, A.erase = dxMatchItem 162 ∧ (∀ lbl, AnnStmt.annHasLabel lbl A = false) ∧
  ∀ (n : Nat) (kp k : ContPost) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState),
    IfStepK ctx strict n kp → (∀ s', kp.onBreak s' → k.onBreak s') →
    IfHead ctx rv sf sv s → sf.mode.toNat = 16204 → rv.left ≠ 0 → (strict = true → ifMeas ctx s ≤ n) →
    rv.copy = .int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) →
    (∀ (C : Nat) (F : Val) (s' : SymState),
      IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 C), from_ := F } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → 1 ≤ C → C ≤ sf.length.toNat → DxSrcOK ctx F rv.put s.mem C →
      k.normal s') →
    vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k s A

def dxMatchTailItems : List CStmt := (ifSwitchList.drop 164).take 3

/-- **Open** (narrowed): items 164..166 (`left -= copy; state->length -= copy;` and the byte loop
`do { *put++ = *from++; } while (--copy);`; `IfCore`'s output-buffer clause only holds again once
`put` has caught up with `left`). -/
def DxMatchLoopVC (ctx : IfCtx) (strict : Bool) : Prop :=
  ∃ Lps : List AnnStmt, AnnStmt.eraseList Lps = dxMatchTailItems ∧
  (∀ lbl, AnnStmt.annHasLabelList lbl Lps = false) ∧
  ∀ (kp : ContPost) (T : List AnnStmt) (rv0 rv : IfRegs) (sf : IfFields) (sv : IfStkVals)
    (s0 s : SymState) (c C : Nat),
    IfHead ctx rv0 sf sv s0 → sf.mode.toNat = 16204 → (∀ lbl, AnnStmt.annHasLabelList lbl T = false) →
    IfCore ctx rv sf sv s → s.mem = s0.mem → s.os = s0.os →
    rv.copy = .int .u32 (BitVec.ofNat 32 c) → 1 ≤ c → c ≤ rv.left → c ≤ C → C ≤ sf.length.toNat →
    rv.left = rv0.left → rv.ret = rv0.ret → rv.out = rv0.out → rv.have_ = rv0.have_ → rv.bits = rv0.bits →
    DxSrcOK ctx rv.from_ rv.put s.mem C →
    (∀ (rv' : IfRegs) (L' : BitVec 32) (s' : SymState),
      IfCore ctx rv' { sf with length := L' } sv s' → L'.toNat + c = sf.length.toNat →
      rv'.left + c = rv0.left → rv'.ret = rv0.ret → rv'.out = rv0.out →
      rv'.have_ = rv0.have_ → rv'.bits = rv0.bits →
      (∀ b, IfHeadBlk ctx.prog.tags s0.mem ctx.head0 b → s'.mem.blocks b = s0.mem.blocks b) →
      s'.mem.blocks ctx.sb = s0.mem.blocks ctx.sb → IfMsgOk ctx s'.mem →
      (IfMsgC ctx s0.mem → IfMsgC ctx s'.mem) →
      DxFrT ctx s0.mem s'.mem → s'.os = s0.os →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s' T) →
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s (Lps ++ T)

theorem dx_mid_items {A : AnnStmt} {Lps : List AnnStmt} (hA : A.erase = dxMatchItem 162)
    (hL : AnnStmt.eraseList Lps = dxMatchTailItems) :
    AnnStmt.eraseList (dxCopyOL :: A :: dxCopyMin :: Lps) = dxMatchMidItems := by
  simp only [AnnStmt.eraseList_cons, hA, hL]
  rfl

/-- `copy = out - left;` -/
theorem dx_vc_copy_ol {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s dxCopyOL := by
  have hle := hc.left_le
  have hout := hc.out_le
  have h32 := hc.out_lt
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold dxCopyOL
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  have hlu_o : (mkIfRegs ctx rv).lookup "out" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.out), .int .u32) := rfl
  have hlu_l : (mkIfRegs ctx rv).lookup "left" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_o, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk, hlu_l, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  have hsub := Zlib.Proof.Infback.ib_bv_sub hle (show rv.out < 2 ^ 32 by omega)
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hb1 : bv1 = BitVec.ofNat 32 (rv.out - rv.left) := by
    first | exact hbv1.trans hsub | exact hbv1.symm.trans hsub | (rw [hbv1]; exact hsub) | (rw [← hbv1]; exact hsub)
  rw [hb1]
  dsimp only
  have hset : (mkIfRegs ctx rv).set "copy" (.int .u32 (BitVec.ofNat 32 (rv.out - rv.left))) (.int .u32) =
      mkIfRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

/-- The shared head survives a change of the `copy` / `from` registers (memory unchanged). -/
theorem dx_head_regs {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s s1 : SymState}
    {rv1 : IfRegs} (hh : IfHead ctx rv sf sv s) (hm : sf.mode.toNat = 16204) (hc1 : IfCore ctx rv1 sf sv s1)
    (hmem : s1.mem = s.mem) (h1 : rv1.ret = rv.ret) (h2 : rv1.have_ = rv.have_) (h3 : rv1.bits = rv.bits)
    (h4 : rv1.out = rv.out) (h5 : rv1.left = rv.left) : IfHead ctx rv1 sf sv s1 := by
  obtain ⟨_, hinv, hg, hmsg, hret, hhe, hhin, hC, hF, _, hlf⟩ := hh
  refine ⟨hc1, hmem ▸ hinv, ⟨fun a b c => ?_, fun hlt => ?_⟩, hmem ▸ hmsg, fun h => h1.trans (hret h), hhe,
    fun h => by rw [h2]; exact hhin h, hmem ▸ hC, by rw [hmem]; exact hF,
    ifEntry_vacuous (by rw [hm]; decide), ?_⟩
  · have := hg.noInput a b (by rw [← h2]; exact c)
    rw [h3]; exact this
  · exact hg.outReset (by rw [← h4]; exact hlt)
  · obtain ⟨⟨l1, lo, lm, lh⟩, l2, l3⟩ := hlf
    exact ⟨⟨fun h => l1 (by rw [← h4, ← h5]; exact h), (HdOutFr.of_eq hmem).ou lo h5,
      (HdOutFr.of_eq hmem).mc lm, lh⟩, l2, hmem ▸ l3⟩

theorem dx_mid_of_split {ctx : IfCtx} {strict : Bool} (hsrc : DxMatchSrcVC ctx strict)
    (hloop : DxMatchLoopVC ctx strict) : DxMatchMidVC ctx strict := by
  obtain ⟨A, hAe, hAl, hAv⟩ := hsrc
  obtain ⟨Lps, hLe, hLl, hLv⟩ := hloop
  refine ⟨dxCopyOL :: A :: dxCopyMin :: Lps, dx_mid_items hAe hLe, fun lbl => ?_, by simp, ?_⟩
  · show (AnnStmt.annHasLabel lbl dxCopyOL || (AnnStmt.annHasLabel lbl A || (AnnStmt.annHasLabel lbl dxCopyMin ||
      AnnStmt.annHasLabelList lbl Lps))) = false
    rw [hAl lbl, hLl lbl]; rfl
  intro n kp rv sf sv s T hK hR hh hm hnz hn hTl hpost
  have hc := hh.core
  have nL : ∀ lbl, AnnStmt.annHasLabelList lbl (Lps ++ T) = false := dx_nolabel_append hLl hTl
  have nM : ∀ lbl, AnnStmt.annHasLabelList lbl (dxCopyMin :: (Lps ++ T)) = false := fun lbl => by
    show (AnnStmt.annHasLabel lbl dxCopyMin || AnnStmt.annHasLabelList lbl (Lps ++ T)) = false
    rw [nL lbl]; rfl
  have nA : ∀ lbl, AnnStmt.annHasLabelList lbl (A :: dxCopyMin :: (Lps ++ T)) = false := fun lbl => by
    show (AnnStmt.annHasLabel lbl A || AnnStmt.annHasLabelList lbl (dxCopyMin :: (Lps ++ T))) = false
    rw [hAl lbl, nM lbl]; rfl
  show vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
    (dxCopyOL :: A :: dxCopyMin :: (Lps ++ T))
  -- `copy = out - left;`
  refine if_seq1 (fun s1 => IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) } sf sv s1 ∧
      s1.mem = s.mem ∧ s1.os = s.os) (fun _ => rfl) nA (dx_vc_copy_ol hc (fun s' h1 h2 h3 => ⟨h1, h2, h3⟩)) ?_
  rintro s1 ⟨hc1, hm1, ho1⟩
  have hh1 := dx_head_regs hh hm hc1 hm1 rfl rfl rfl rfl rfl
  -- the source (item 162)
  refine if_seq1 (fun s2 => ∃ (C : Nat) (F : Val),
      IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 C), from_ := F } sf sv s2 ∧
      s2.mem = s.mem ∧ s2.os = s.os ∧ 1 ≤ C ∧ C ≤ sf.length.toNat ∧ DxSrcOK ctx F rv.put s.mem C)
    hAl nM
    (hAv n kp _ _ sf sv s1 hK (fun _ h => h) hh1 hm hnz
      (fun hs => by rw [hc1.ifMeas_eq']; have := hn hs; rw [hc.ifMeas_eq'] at this; exact this) rfl
      (fun C F s2 hc2 hm2 ho2 hC1 hCL hsrc => ⟨C, F, hc2, hm2.trans hm1, ho2.trans ho1, hC1, hCL,
        by rw [← hm1]; exact hsrc⟩)) ?_
  rintro s2 ⟨C, F, hc2, hm2, ho2, hC1, hCL, hsrcok⟩
  have hl32 : rv.left < 2 ^ 32 := hc.left_lt
  have hL258 : sf.length.toNat < 2 ^ 32 := sf.length.isLt
  -- `if (copy > left) copy = left;`
  refine if_seq1 (fun s3 => IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (min C rv.left)), from_ := F }
      sf sv s3 ∧ s3.mem = s.mem ∧ s3.os = s.os) (fun _ => rfl) nL
    (vc_if_copy_min (x := "left") (xv := rv.left) hc2 rfl (by omega) rfl hl32
      (fun s' h1 h2 h3 => ⟨h1, h2.trans hm2, h3.trans ho2⟩)) ?_
  rintro s3 ⟨hc3, hm3, ho3⟩
  have hpos : 0 < rv.left := Nat.pos_of_ne_zero hnz
  refine hLv kp T rv _ sf sv s s3 (min C rv.left) C hh hm hTl hc3 hm3 ho3 rfl (by omega) (Nat.min_le_right _ _)
    (Nat.min_le_left _ _) hCL rfl rfl rfl rfl rfl (by rw [hm3]; exact hsrcok)
    (fun rv' L' s' hc' hL hleft hret' hout' hhv' hbits' hhb hsb hmsg' hmc' hfrT hos' =>
      hpost rv' L' (min C rv.left) s' hc' (by omega) (Nat.min_le_right _ _) hL hleft hret' hout' hhv' hbits'
        hhb hsb hmsg' (hmc' hh.lf.1.2.2.1) hfrT hos')

end Zlib.Proof.InflateMain.Dx
