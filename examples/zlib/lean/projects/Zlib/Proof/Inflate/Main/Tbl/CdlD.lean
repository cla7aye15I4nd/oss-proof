import Zlib.Proof.Inflate.Main.Tbl.CdlC

/-!
# `Zlib.Proof.InflateMainTblCdlD` — CODELENS assembled (items 114..127, falling into LEN_)

`tl_codelens_body`: from the shared head in mode CODELENS, the annotated list
`tlCodelensAnn ctx strict body (a :: tl)` is a loop step, given
* `TlCdlBodyVC` (open): one iteration of the decode `while` body;
* `TlCdlTablesVC` (open): items 117..125 (`next = codes; lencode = next; lenbits = 9;
  ret = inflate_table(LENS, ...); if (ret) BAD; distcode = next; distbits = 6;
  ret = inflate_table(DISTS, ...); if (ret) BAD;`);
* `LnLenStep` (open): the LEN case.
`tla_codelens` is the arm; `tla_lenlens_full` closes LENLENS's continuation with it.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Len
open Zlib.Proof.Infback (annotateInfbackListAux erase_annotateInfbackList)

set_option maxRecDepth 200000

/-- Items 117..125. -/
def tlCdlSegT : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 ((ifSwitchList.drop 117).take 9)).1

def tlA126 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "mode") (.var "LEN_"))
def tlA127 : AnnStmt := .ifStmt (.binary .eq (.var "flush") (.lit 6)) (.gotoStmt "inf_leave") none

def tlCdlMid : List AnnStmt := [tlModeBadCheck, tlLens256Check] ++ tlCdlSegT ++ [tlA126, tlA127]

theorem tl_erase_cdlMid :
    AnnStmt.eraseList tlCdlMid = (ifSwitchList.drop 115).take 13 := rfl

noncomputable def tlCodelensAnn (ctx : IfCtx) (strict : Bool) (body : AnnStmt) (restLen : List AnnStmt) :
    List AnnStmt :=
  (tlCdlLoop ctx strict body :: tlCdlMid) ++ (.caseStmt 16199 .nop :: lnLen_Ann restLen)

theorem tl_erase_codelens (ctx : IfCtx) (strict : Bool) {body : AnnStmt} {restLen : List AnnStmt}
    (hb : body.erase = tlCdlBodyRaw) (hr : AnnStmt.eraseList restLen = ifSwitchList.drop 130) :
    AnnStmt.eraseList (tlCodelensAnn ctx strict body restLen) = ifSwitchList.drop 114 := by
  unfold tlCodelensAnn
  rw [tl_eraseList_append, AnnStmt.eraseList_cons, AnnStmt.eraseList_cons, ln_erase_len_ hr,
    tl_erase_cdlMid]
  have h1 : (tlCdlLoop ctx strict body).erase = .whileStmt tlCdlCond tlCdlBodyRaw := by
    show AnnStmt.erase (.whileLoop _ _ _ _) = _
    rw [AnnStmt.erase_whileLoop, hb]
  rw [h1]
  have h2 : ifSwitchList.drop 114 = .whileStmt tlCdlCond tlCdlBodyRaw :: ifSwitchList.drop 115 := rfl
  have h3 : ifSwitchList.drop 129 = (ifSwitchList.drop 115).drop 14 := by rw [List.drop_drop]
  have h4 : (ifSwitchList.drop 115).take 14 = (ifSwitchList.drop 115).take 13 ++ [.caseStmt 16199 .nop] := rfl
  rw [h2, h3, List.cons_append, ← List.take_append_drop 14 (ifSwitchList.drop 115), h4]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- **Open** (hand-off): items 117..125 (the LENS / DISTS tables). -/
def TlCdlTablesVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ rv sf sv s (k : ContPost), IfHead ctx rv sf sv s → sf.mode.toNat = 16198 →
    sf.shave.toNat = sf.nlen.toNat + sf.ndist.toNat →
    (∀ s', (∃ rv' sf' sv', IfHead ctx rv' sf' sv' s' ∧ sf'.mode.toNat = M_BAD) → k.onBreak s') →
    (∀ (L D : Nat) (nx dc : Val) (lcnt dcnt : Nat) s' m3,
      IfCore ctx { rv with ret := .int .i32 0 }
        { sf with snext := nx, lencode := .ptr ctx.iw.stBid 1384, distcode := dc, lenbits := BitVec.ofNat 32 L, distbits := BitVec.ofNat 32 D } sv s' →
      s'.os = s.os →
      MemMutRange s.mem m3 ctx.iw.stBid 120 8312 → ROExt m3 s'.mem →
      s'.mem.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid →
      L ≤ 10 → D ≤ 8 →
      CodeTableValid ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 1384) L lcnt false → lcnt ≤ 1332 →
      (∃ doff : Nat, dc = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) →
      CodeTableValid ctx.prog.tags s'.mem dc D dcnt true → (∀ doff : Nat, doff ≤ 1732 → dc = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) → doff + dcnt ≤ 1732) →
      (∃ ni : Nat, ni ≤ 1732 ∧ nx = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni))) →
      k.normal s') →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlCdlSegT

/-- `if (flush == Z_TREES) goto inf_leave;` -/
theorem tl_vc_flush6 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {k : ContPost}
    (hregs : s.regs = mkIfRegs ctx rv)
    (hg : ctx.flush.toInt = 6 → k.onGoto "inf_leave" s) (hn : ctx.flush.toInt ≠ 6 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlA127 := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs
  subst hregs
  unfold tlA127
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "flush" = some (.int .i32 ctx.flush, .int .i32) := rfl
  rw [hlu, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32]
  refine ⟨trivial, ?_⟩
  have h6 : (BitVec.ofInt IntKind.i32.bits 6).toInt = 6 := by decide
  rw [h6]
  unfold vcBranch vcTruthy
  try dsimp only
  split
  · rename_i h6c
    have hf6 := h6c
    simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at hf6
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [vcStmtGen_gotoStmt_mk]
    exact hg hf6
  · rename_i h6c
    refine ⟨fun h => absurd rfl h, fun _ => hn ?_⟩
    intro h; apply h6c; simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq]; exact h

theorem tl_meas_pos' (l h b : Nat) : 1 ≤ ifMeasOf 16198 l h b := by
  simp [ifMeasOf, ifTerminal, M_DONE, M_HEAD]; omega

theorem tl_codelens_body {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {body : AnnStmt} {a : AnnStmt} {tl : List AnnStmt}
    (hK : IfStepK ctx strict n kp)
    (hbody : TlCdlBodyVC ctx strict contracts body)
    (hnolbl : ∀ lbl, AnnStmt.annHasLabel lbl body = false)
    (htab : TlCdlTablesVC ctx strict contracts)
    (hlen : LnLenStep ctx strict contracts n kp (a :: tl))
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl (a :: tl) = false)
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16198)
    (hn : strict = true → ifMeas ctx s ≤ n) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s
      (tlCodelensAnn ctx strict body (a :: tl)) := by
  have hpos : 1 ≤ ifMeas ctx s := by rw [hh.core.ifMeas_eq', hmode]; exact tl_meas_pos' _ _ _
  let J : SymState → Prop := fun s' => ∃ rv' sf' sv', IfHead ctx rv' sf' sv' s' ∧
    sf'.mode.toNat = 16199 ∧ (strict = true → ifMeas ctx s' ≤ n)
  have hbadK : ∀ s', (∃ rv' sf' sv', IfHead ctx rv' sf' sv' s' ∧ sf'.mode.toNat = M_BAD) →
      kp.onBreak s' := fun s' ⟨rv', sf', sv', hh', hm'⟩ => hK.1 s' rv' sf' sv' hh' (fun hs => by
        rw [hh'.core.ifMeas_eq', hm']
        have := hn hs
        have h0 : ifMeasOf M_BAD rv'.left rv'.have_ rv'.bits = 0 := by
          simp [ifMeasOf, ifTerminal, M_BAD, M_DONE, M_HEAD]
        omega)
  unfold tlCodelensAnn
  refine vcStmtListGen_append (J := J) ?_ ?_ ?_ ?_
  · intro lbl
    simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff]
    exact ⟨by unfold tlCdlLoop; exact hnolbl lbl, rfl⟩
  · intro lbl
    have := hno lbl
    simp only [lnLen_Ann, AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at this ⊢
    exact ⟨rfl, rfl, this⟩
  · have hc := hh.core
    rcases s with ⟨regs, stk, m, os⟩
    have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
    have hstk0 : stk = ctx.stkEnv := hc.stack_eq
    subst hregs0 hstk0
    simp only [tlCdlMid, List.cons_append, List.nil_append]
    rw [vcStmtListGen_cons_mk]
    refine tl_vc_cdl_loop hbody hnolbl ⟨hh, hmode⟩ (fun s' hp => ⟨rfl, hK.2 s' hp⟩)
      (fun s1 hex => ?_)
    obtain ⟨rv1, sf1, sv1, hor, hme1⟩ := hex
    have hmeas1 : strict = true → ifMeas ctx s1 ≤ n := fun hs => Nat.le_trans hme1 (hn hs)
    have hh1 : IfHead ctx rv1 sf1 sv1 s1 := by rcases hor with ⟨⟨h, _⟩, _⟩ | ⟨h, _⟩ <;> exact h
    have hc1 := hh1.core
    rcases s1 with ⟨r1, st1, m1, os1⟩
    have hr1 : r1 = mkIfRegs ctx rv1 := hc1.regs_eq
    have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
    subst hr1 hs1
    dsimp only
    rw [vcStmtListGen_cons_mk]
    refine tl_vc_mode_bad_check hc1
      (by rcases hor with ⟨⟨_, h⟩, _⟩ | ⟨_, h⟩ <;> simp [h])
      (fun hb => hbadK _ ⟨rv1, sf1, sv1, hh1, hb⟩) (fun hm1 => ?_)
    have hcl1 : TlCdlHead ctx rv1 sf1 sv1 ⟨mkIfRegs ctx rv1, ctx.stkEnv, m1, os1⟩ ∧ ¬ sf1.shave.toNat < sf1.nlen.toNat + sf1.ndist.toNat := by
      rcases hor with h | ⟨_, h⟩
      · exact h
      · rw [h] at hm1; exact absurd hm1 (by decide)
    obtain ⟨b1, b2, b3, b4, b5, _, _, hlens⟩ := tl_cdl_facts hh1 hm1
    have hfull : sf1.shave.toNat = sf1.nlen.toNat + sf1.ndist.toNat := by have := hcl1.2; omega
    obtain ⟨v256, hv256, _⟩ := hlens 256 (by omega)
    dsimp only
    obtain ⟨a0, t0, hat⟩ : ∃ a t, tlCdlSegT ++ [tlA126, tlA127] = a :: t := ⟨_, _, rfl⟩
    rw [hat, vcStmtListGen_cons_mk]
    refine tl_vc_lens256 hc1 hv256
      (fun s' bid hc' _ _ hbin hrd hblk hch hcs =>
        hbadK s' ⟨_, _, _, (tl_bad_head hh1 (by rw [hm1]; decide) hc' hch hbin hrd hblk hcs).1, rfl⟩) ?_
    dsimp only
    rw [← hat]
    refine vcStmtListGen_append (J := fun s3 => ∃ (L D : Nat) (nx dc : Val) (lcnt dcnt : Nat) (m3 : Mem),
      IfCore ctx { rv1 with ret := .int .i32 0 }
        { sf1 with snext := nx, lencode := .ptr ctx.iw.stBid 1384, distcode := dc, lenbits := BitVec.ofNat 32 L, distbits := BitVec.ofNat 32 D } sv1 s3 ∧
      s3.os = os1 ∧
      MemMutRange m1 m3 ctx.iw.stBid 120 8312 ∧ ROExt m3 s3.mem ∧
      s3.mem.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid ∧
      L ≤ 10 ∧ D ≤ 8 ∧
      CodeTableValid ctx.prog.tags s3.mem (.ptr ctx.iw.stBid 1384) L lcnt false ∧ lcnt ≤ 1332 ∧
      (∃ doff : Nat, dc = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) ∧
      CodeTableValid ctx.prog.tags s3.mem dc D dcnt true ∧ (∀ doff : Nat, doff ≤ 1732 → dc = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) → doff + dcnt ≤ 1732) ∧
      (∃ ni : Nat, ni ≤ 1732 ∧ nx = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni))))
      (fun _ => rfl) (fun _ => rfl)
      (htab rv1 sf1 sv1 _ _ hh1 hm1 hfull hbadK
        (fun L D nx dc lcnt dcnt s3 m3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h11' h12 =>
          ⟨L, D, nx, dc, lcnt, dcnt, m3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11', h12⟩))
      (fun s3 hJ3 => ?_)
    obtain ⟨L, D, nx, dc, lcnt, dcnt, m3, hc3, _, hmA, hroA, hstA, hL, hD, hlct, hlcnt, hdc, hdct, hdlay, hnx⟩ := hJ3
    rcases s3 with ⟨r3, st3, m3', os3⟩
    have hr3 := hc3.regs_eq
    have hs3 := hc3.stack_eq
    simp only at hr3 hs3
    subst hr3 hs3
    rw [vcStmtListGen_cons_mk]
    refine vc_set_mode_mut hc3 rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LEN_) (by decide) (fun s5 hc5 _ hr5 hs5 hmut5 => ?_)
    obtain ⟨hh5, hme5⟩ := tl_len__head (sv' := sv1) (s5 := s5) hh1 hm1 hc5 hmA hroA hstA hmut5 hL hD hlct hlcnt
      hdc hdct hdlay hnx
    rcases s5 with ⟨r5, st5, m5, os5⟩
    simp only at hr5 hs5
    subst hr5 hs5
    dsimp only
    rw [vcStmtListGen_singleton_mk]
    refine tl_vc_flush6 rfl (fun h6 => hK.2 _ ⟨_, _, _, hh5.core, hh5.inv, hh5.ghost, hh5.msg,
      ⟨0, rfl, fun _ => Or.inr (Or.inr (Or.inr h6)), Or.inl rfl⟩,
      fun r hr h1 _ _ => by injection hr with _ h; subst h; exact absurd h1 (by decide), hh5.lf⟩)
      (fun _ => ⟨_, _, _, hh5, rfl, fun hs => by rw [hme5]; exact hmeas1 hs⟩)
  · intro s' ⟨rv', sf', sv', hh', hm', hn'⟩
    rcases s' with ⟨r', st', m', os'⟩
    unfold lnLen_Ann
    rw [vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
    try dsimp only
    have := ln_len__body hlen hh' hm' hn'
    unfold lnLen_Ann at this
    exact this

end Zlib.Proof.InflateMain.Tbl
