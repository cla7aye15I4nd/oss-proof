import Zlib.Proof.Inflate.Main.Len.Len_
import Zlib.Proof.Infback.Modes.Table.Table17

/-!
# `Zlib.Proof.InflateMainTblCdl` — CODELENS, segment 1: the decode `while` loop rule (item 114)

`while (state->have < state->nlen + state->ndist) body` at the VC level for any annotated `body`
erasing to the raw loop body, given the one-iteration obligation `TlCdlBodyVC` (open; the
`for (;;)` root decode loop, the `< 16` / 16 / 17 / 18 arms).  Loop invariant `tlCdlInv`: the shared
head in mode CODELENS, `ifMeas` monotone
relative to the loop entry.  `lencode` is NOT required to be `codes` (gap G3 is handled inside the
body, which must cover both `codes` and `lenfix`; no false hypothesis is assumed).  Exit (`TlCdlExit`): `have ≥ nlen + ndist` in CODELENS, or the head in
mode BAD (the two "invalid bit length repeat" `break`s leave the `while`, not the `switch`).
Also `tl_vc_mode_bad_check` (`if (state->mode == BAD) break;`, item 115).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

def tlCdlCond : CExpr :=
  .binary .lt (.arrow (.var "state") "have")
    (.binary .add (.arrow (.var "state") "nlen") (.arrow (.var "state") "ndist"))

/-- Raw body of the code-length decoding loop (item 114). -/
def tlCdlBodyRaw : CStmt :=
  match (ifSwitchList.drop 114).head? with
  | some (.whileStmt _ b) => b
  | _ => .nop

theorem tl_cdl_item114 : (ifSwitchList.drop 114).take 1 = [.whileStmt tlCdlCond tlCdlBodyRaw] := rfl

/-- The CODELENS head facts. -/
def TlCdlHead (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) : Prop :=
  IfHead ctx rv sf sv s ∧ sf.mode.toNat = 16198

noncomputable def tlCdlMeas (ctx : IfCtx) (s : SymState) : Nat :=
  320 - (readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "have").getD 0

def tlCdlInv (ctx : IfCtx) (strict : Bool) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ rv sf sv, TlCdlHead ctx rv sf sv s1 ∧ ifMeas ctx s1 ≤ ifMeas ctx s0 ∧
    (strict = true → n = 320 - sf.shave.toNat)

/-- Loop exit. -/
def TlCdlExit (ctx : IfCtx) (s0 s : SymState) : Prop :=
  ∃ rv sf sv, ((TlCdlHead ctx rv sf sv s ∧ ¬ sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat) ∨
    (IfHead ctx rv sf sv s ∧ sf.mode.toNat = M_BAD)) ∧ ifMeas ctx s ≤ ifMeas ctx s0

/-- **Open** (hand-off): one iteration of the decode loop body. -/
def TlCdlBodyVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (body : AnnStmt) : Prop :=
  ∀ rv sf sv s (k : ContPost), TlCdlHead ctx rv sf sv s →
    sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat →
    (∀ rv' sf' sv' s', TlCdlHead ctx rv' sf' sv' s' → sf.shave.toNat < sf'.shave.toNat →
      ifMeas ctx s' ≤ ifMeas ctx s → k.normal s') →
    (∀ rv' sf' sv' s', IfHead ctx rv' sf' sv' s' → sf'.mode.toNat = M_BAD → k.onBreak s') →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s body

noncomputable def tlCdlLoop (ctx : IfCtx) (strict : Bool) (body : AnnStmt) : AnnStmt :=
  .whileLoop tlCdlCond body (tlCdlInv ctx strict) (tlCdlMeas ctx)

theorem tl_bv32_add_toNat (a b : BitVec 32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- Loop condition. -/
theorem tl_vc_cdl_cond {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {Kt Kf : SymState → Prop}
    (hc : IfCore ctx rv sf sv s) (hn : sf.nlen.toNat ≤ 286) (hd : sf.ndist.toNat ≤ 30)
    (hT : sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat → Kt s)
    (hF : ¬ sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat → Kf s) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] tlCdlCond fun vc _ s2 _ _ =>
        vcBranch vc (Kt s2) (Kf s2) := by
  have r14 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((156 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.shave) :=
    hc.state_at (156, 4, .int .u32, fun sf => .int .u32 sf.shave) (by simp [ifFieldTable])
  have r12 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((148 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.nlen) :=
    hc.state_at (148, 4, .int .u32, fun sf => .int .u32 sf.nlen) (by simp [ifFieldTable])
  have r13 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((152 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.ndist) :=
    hc.state_at (152, 4, .int .u32, fun sf => .int .u32 sf.ndist) (by simp [ifFieldTable])
  rcases s with ⟨regs, stk, m, os⟩
  unfold tlCdlCond
  rw [vcExprR_binary_mk]
  refine if_read_state_u32 hc (if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 (by simp) rfl ?_
  rw [vcExprR_binary_mk]
  refine if_read_state_u32 hc (if_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) r12 (by simp) rfl ?_
  refine if_read_state_u32 hc (if_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)) r13 (by simp) rfl ?_
  dsimp only [CTy.decay]
  erw [Zlib.Proof.Infback.vcBinary_add_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_lt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e2 := tl_bv32_add_toNat sf.nlen sf.ndist (by omega)
  erw [e2]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => hT ?_, fun heq => hF ?_⟩
  · refine Classical.byContradiction fun hcon => ?_
    apply hne; simp [Sem.cmpOrd]; intro h; exact absurd (by exact_mod_cast h) hcon
  · intro hlt
    apply heq; simp [Sem.cmpOrd]; exact ⟨by exact_mod_cast hlt, by decide⟩

/-- CODELENS facts from the shared head (mode-16198 clause). -/
theorem tl_cdl_facts {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16198) :
    257 ≤ sf.nlen.toNat ∧ sf.nlen.toNat ≤ 286 ∧ 1 ≤ sf.ndist.toNat ∧ sf.ndist.toNat ≤ 30 ∧
      sf.shave.toNat ≤ sf.nlen.toNat + sf.ndist.toNat ∧ sf.lenbits.toNat ≤ 7 ∧
      (∃ count, CodeTableValid ctx.prog.tags s.mem (.ptr ctx.iw.stBid 1384) sf.lenbits.toNat count false ∧
        count ≤ 128) ∧
      ∀ i < sf.shave.toNat, ∃ v : BitVec 16,
        Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
          some (.int .u16 v) ∧ v.toNat ≤ 15 := by
  have hmd : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16198 := by rw [hh.core.readNat_mode, hmode]
  obtain ⟨nl, nd, hv, lb, cnt, h1, h2, h3, h4, b1, b2, b3, b4, b5, b6, hct, hcnt, _, hlens⟩ :=
    (tlModeCl_of_inv hh.inv 16198 hmd).2.1 rfl
  rw [IfStateAt.readNat_u32 hh.core.state_at (fld := "nlen") (off := 148) (get := fun sf => sf.nlen)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at h1
  rw [IfStateAt.readNat_u32 hh.core.state_at (fld := "ndist") (off := 152) (get := fun sf => sf.ndist)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at h2
  rw [IfStateAt.readNat_u32 hh.core.state_at (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at h3
  rw [IfStateAt.readNat_u32 hh.core.state_at (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at h4
  injection h1 with h1; injection h2 with h2; injection h3 with h3; injection h4 with h4
  subst h1 h2 h3 h4
  exact ⟨b1, b2, b3, b4, b5, b6, ⟨cnt, hct, hcnt⟩, hlens⟩

theorem tlCdlMeas_eq {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) : tlCdlMeas ctx s = 320 - sf.shave.toNat := by
  unfold tlCdlMeas
  rw [IfStateAt.readNat_u32 hc.state_at (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
  rfl

/-- The decode `while` loop from a CODELENS head, given the body obligation. -/
theorem tl_vc_cdl_loop {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {body : AnnStmt}
    (hbody : TlCdlBodyVC ctx strict contracts body)
    (hnolbl : ∀ lbl, AnnStmt.annHasLabel lbl body = false)
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : TlCdlHead ctx rv sf sv s)
    (hg : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s')
    (hk : ∀ s', TlCdlExit ctx s s' → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlCdlLoop ctx strict body) := by
  have hc := hh.1.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlCdlLoop
  rw [vcStmtGen_whileLoop_mk]
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · cases strict
    · exact ⟨rv, sf, sv, hh, Nat.le_refl _, fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, hh, Nat.le_refl _, fun _ => tlCdlMeas_eq hc⟩
  · have hinv' : tlCdlInv ctx strict ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ n s1 := by
      cases strict
      · obtain ⟨rfl, h⟩ := hinv; exact h
      · exact hinv
    obtain ⟨rv1, sf1, sv1, hh1, hme1, hn1⟩ := hinv'
    obtain ⟨b1, b2, b3, b4, _, _, _, _⟩ := tl_cdl_facts hh1.1 hh1.2
    refine tl_vc_cdl_cond hh1.1.core b2 b4 (fun hlt => ?_)
      (fun hge => hk _ ⟨rv1, sf1, sv1, Or.inl ⟨hh1, hge⟩, hme1⟩)
    refine hbody rv1 sf1 sv1 s1 _ hh1 hlt (fun rv' sf' sv' s' hh' hlt' hme' => ?_)
      (fun rv' sf' sv' s' hh' hbad => hk _ ⟨rv', sf', sv', Or.inr ⟨hh', hbad⟩, ?_⟩)
      (fun s' hp => ⟨hnolbl _, hg s' hp⟩)
    · have hme'' : ifMeas ctx s' ≤ ifMeas ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ :=
        Nat.le_trans hme' hme1
      have hmeas' := tlCdlMeas_eq hh'.1.core
      obtain ⟨_, b2', _, b4', b5', _, _, _⟩ := tl_cdl_facts hh'.1 hh'.2
      cases strict
      · exact ⟨rv', sf', sv', hh', hme'', fun h => Bool.noConfusion h⟩
      · refine ⟨?_, rv', sf', sv', hh', hme'', fun _ => hmeas'⟩
        rw [hmeas', hn1 rfl]; omega
    · rw [hh'.core.ifMeas_eq', hbad]
      simp [ifMeasOf, ifTerminal, M_BAD, M_DONE, M_HEAD]

end Zlib.Proof.InflateMain.Tbl
