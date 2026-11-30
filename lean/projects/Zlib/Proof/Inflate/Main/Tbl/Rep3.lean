import Zlib.Proof.Inflate.Main.Tbl.Rep2

/-!
# `Zlib.Proof.InflateMainTblRep3` — CODELENS `else` branch: chain, tail check, fill

`tlCdlElse chain = { chain; if (have + copy > nlen + ndist) {BAD; break;} while (copy--) ... }`;
`tl_cdl_rep_vc`: `TlCdlRepVC` for it given `TlRepArmsVC` (open: the `if (here.val == 16) … else if
(here.val == 17) … else …` chain with its `NEEDBITS`, `DROPBITS`, `have == 0` check, `len`/`copy`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

def tlRepBad : AnnStmt :=
  .block [ .expr (.assign .eq (.arrow (.var "strm") "msg")
      (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid bit length repeat"))),
    .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ]

def tlRepTail : AnnStmt :=
  .ifStmt (.binary .gt (.binary .add (.arrow (.var "state") "have") (.var "copy"))
      (.binary .add (.arrow (.var "state") "nlen") (.arrow (.var "state") "ndist"))) tlRepBad none

def tlCdlElse (ctx : IfCtx) (strict : Bool) (chain : AnnStmt) : AnnStmt :=
  .block [chain, tlRepTail, tlFillLoop ctx strict]

def tlCdlChainRaw : CStmt :=
  match tlCdlElseRaw with
  | .block [c, _, _] => c
  | _ => .nop

theorem tl_erase_cdlElse (ctx : IfCtx) (strict : Bool) {chain : AnnStmt}
    (hch : chain.erase = tlCdlChainRaw) : (tlCdlElse ctx strict chain).erase = tlCdlElseRaw := by
  show CStmt.block [chain.erase, _, _] = _
  rw [hch]; rfl

theorem tl_cdlElse_nolbl (ctx : IfCtx) (strict : Bool) {chain : AnnStmt}
    (hno : ∀ lbl, AnnStmt.annHasLabel lbl chain = false) :
    ∀ lbl, AnnStmt.annHasLabel lbl (tlCdlElse ctx strict chain) = false := by
  intro lbl
  show (AnnStmt.annHasLabel lbl chain || (AnnStmt.annHasLabel lbl tlRepTail ||
    (AnnStmt.annHasLabel lbl (tlFillLoop ctx strict) || false))) = false
  rw [hno]; rfl

/-- **Open** (hand-off): the 16 / 17 / 18 chain. -/
def TlRepArmsVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (chain : AnnStmt) : Prop :=
  ∀ rv sf sv s rv1 sv1 s1 (cv : CodeVal) (k : ContPost), IfHead ctx rv sf sv s →
    sf.mode.toNat = 16198 → sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat →
    IfCore ctx rv1 sf sv1 s1 → sv1.here = some cv → NbAgree rv rv1 → rv1.have_ ≤ rv.have_ →
    (∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = s.mem.blocks b) → s1.os = s.os →
    cv.bits.toNat ≤ rv1.bits → cv.bits.toNat ≤ 15 → 16 ≤ cv.val.toNat →
    (∀ rv2 sv2 s2 (c L : Nat), IfHead ctx rv2 sf sv2 s2 → rv2.copy = .int .u32 (BitVec.ofNat 32 c) →
      rv2.len = .int .u32 (BitVec.ofNat 32 L) → L ≤ 15 → 3 ≤ c → c ≤ 138 →
      ifMeas ctx s2 ≤ ifMeas ctx s → k.normal s2) →
    (∀ rv' sf' sv' s', IfHead ctx rv' sf' sv' s' → sf'.mode.toNat = M_BAD → k.onBreak s') →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s1 chain

/-- `if (state->have + copy > state->nlen + state->ndist) { ...; BAD; break; }` -/
theorem tl_vc_rep_tail {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IfCore ctx rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hsmall : sf.shave.toNat + c < 2 ^ 32) (hN : sf.nlen.toNat + sf.ndist.toNat < 2 ^ 32)
    (hbad : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) → k.onBreak s')
    (hok : sf.shave.toNat + c ≤ sf.nlen.toNat + sf.ndist.toNat → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlRepTail := by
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
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hthen : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ tlRepBad := by
    unfold tlRepBad
    rw [vcStmtGen_block_cons_mk]
    refine vc_msg_bad_brkS (by decide) hc (fun s' bid hc' hos hr hs h1 h2 h3 h4 h5 h6 => ?_)
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr]) (by rw [hs])]
    exact hbad s' bid hc' hos h1 h2 h3 h4 h5 h6
  unfold tlRepTail
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  refine if_read_state_u32 hc (if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 (by simp) rfl ?_
  rw [vcExprR_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [Zlib.Proof.Infback.vcBinary_add_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  rw [vcExprR_binary_mk]
  refine if_read_state_u32 hc (if_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) r12 (by simp) rfl ?_
  refine if_read_state_u32 hc (if_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)) r13 (by simp) rfl ?_
  erw [Zlib.Proof.Infback.vcBinary_add_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_gt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (sf.shave + BitVec.ofNat 32 c : BitVec 32).toNat = sf.shave.toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 32),
      Nat.mod_eq_of_lt hsmall]
  have e2 : (sf.nlen + sf.ndist : BitVec 32).toNat = sf.nlen.toNat + sf.ndist.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hN]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun _ => hthen, fun heq => hok ?_⟩
  revert heq; split
  · intro h; exact (h (by decide)).elim
  · rename_i h; intro _
    simp only [Sem.cmpOrd, decide_eq_true_eq] at h
    omega

end Zlib.Proof.InflateMain.Tbl
