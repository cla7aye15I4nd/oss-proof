import Zlib.Proof.Inflate.Main.Leave1
import Zlib.Proof.Inflate.Main.Shared
import Zlib.Proof.Inflate.Main.Type
import Zlib.Proof.Inflate.Main.Specs
import Zlib.Proof.Inflate.Main.TypeStep

/-!
# `Zlib.Proof.InflateMainTail` — epilogue segments (statements 25..34)

* `ifWinCondE` / `IfWinCond` / `vc_leave_wincond`: the `updatewindow` guard
  `state->wsize || (out != strm->avail_out && state->mode < BAD && (state->mode < CHECK || flush != 4))`
  after `RESTORE()` (`IfRestored`: `strm->avail_out = left`) — proved.
* `vc_leave_updcall`: `if (updatewindow(strm, strm->next_out, out - strm->avail_out)) body`
  against `IfCtx.contracts` (`ctx.hasContract_updatewindow`) — proved, with the precondition at
  the concrete arguments `ifUpdArgs` as hypothesis `hpre` and the two outcomes (`r ≠ 0`: the
  `state->mode = MEM; return Z_MEM_ERROR;` block; `r = 0`: fall through) as continuations.

Also proved: `if_upd_pre` (the precondition, from `IfLeaveWin`), `vc_leave_membl` / `vc_leave_s25`
(statement 25 complete), `vc_leave_totals` (26..30), `vc_leave_ret` (33..34),
`if_leave_tail_of` (`IfLeaveTail` from its segments) and `if_leave_rest_of` (31..34 from a spec of
31..32).

Hand-off (open hypotheses of `if_leave_tail_of` / `if_leave_rest_of`):
* `hwin` (G26): `IfLeaveWin` at the leave state (`left ≠ out → mode ≥ 16181`; an empty output
  buffer is a valid zero-length range when `wsize ≠ 0`, from `ctx.hout0` / `ctx.wsize0` once
  `wsize` is shown unchanged by the loop);
* `htot` (G27): `strm->total_in` / `total_out` readable at the leave state (entry: `ctx.htin` /
  `ctx.htout`; the loop writes `total_out` only in CHECK);
* `hmem`: the post of `return Z_MEM_ERROR` after a failed `updatewindow`;
* `hmid`: statements 31..32 (`UPDATE_CHECK` via `IfCtx.specs_crc32` / `specs_adler32`,
  `strm->data_type = …`);
* `hpost`: `IfCallPostG` at the final memory (template `ifCallPostG_of_unchanged`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

def ifWinCondE : CExpr :=
  .logOr (.arrow (.var "state") "wsize")
    (.paren (.logAnd (.logAnd (.binary .ne (.var "out") (.arrow (.var "strm") "avail_out"))
        (.binary .lt (.arrow (.var "state") "mode") (.var "BAD")))
      (.paren (.logOr (.binary .lt (.arrow (.var "state") "mode") (.var "CHECK"))
        (.binary .ne (.var "flush") (.lit 4))))))

theorem ifLeave_wincond_shape : ∃ body, ifLeaveNoLblRaw[1]! = .ifStmt ifWinCondE body none := ⟨_, rfl⟩


/-- The C truth value of the `updatewindow` guard. -/
def IfWinCond (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) : Prop :=
  sf.wsize ≠ 0 ∨ (rv.out ≠ rv.left ∧ sf.mode.toNat < 16209 ∧ (sf.mode.toNat < 16206 ∨ ctx.flush.toInt ≠ 4))

theorem if_vcBranch_ite {P : Prop} [Decidable P] {Kt Kf : Prop} (ht : P → Kt) (hf : ¬ P → Kf) :
    vcBranch (.int .i32 (if P then 1 else 0)) Kt Kf := by
  unfold vcBranch vcTruthy
  refine ⟨fun h => ht ?_, fun h => hf ?_⟩
  · exact Classical.byContradiction fun hn => by simp [hn] at h
  · intro hp; simp [hp, IntKind.bits] at h

/-- `e1 && e2` given the truth values of both sides. -/
theorem if_logAnd {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {e1 e2 : CExpr} {P Q : Prop} [Decidable P] [Decidable Q]
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h1 : ∀ K', K' (.int .i32 (if P then 1 else 0)) (.int .i32) s [] [] →
      vcExprR prog cfg contracts baseEnv s [] [] e1 K')
    (h2 : ∀ K', K' (.int .i32 (if Q then 1 else 0)) (.int .i32) s [] [] →
      vcExprR prog cfg contracts baseEnv s [] [] e2 K')
    (hK : K (.int .i32 (if P ∧ Q then 1 else 0)) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.logAnd e1 e2) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_logAnd_mk]
  refine h1 _ (if_vcBranch_ite (fun hp => h2 _ (if_vcBranch_ite (fun hq => ?_) (fun hq => ?_))) (fun hp => ?_))
  · simpa [hp, hq] using hK
  · simpa [hp, hq] using hK
  · simpa [hp] using hK

/-- `e1 || e2` given the truth values of both sides. -/
theorem if_logOr {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {e1 e2 : CExpr} {P Q : Prop} [Decidable P] [Decidable Q]
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h1 : ∀ K', K' (.int .i32 (if P then 1 else 0)) (.int .i32) s [] [] →
      vcExprR prog cfg contracts baseEnv s [] [] e1 K')
    (h2 : ∀ K', K' (.int .i32 (if Q then 1 else 0)) (.int .i32) s [] [] →
      vcExprR prog cfg contracts baseEnv s [] [] e2 K')
    (hK : K (.int .i32 (if P ∨ Q then 1 else 0)) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.logOr e1 e2) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_logOr_mk]
  refine h1 _ (if_vcBranch_ite (fun hp => ?_) (fun hp => h2 _ (if_vcBranch_ite (fun hq => ?_) (fun hq => ?_))))
  · simpa [hp] using hK
  · simpa [hp, hq] using hK
  · simpa [hp, hq] using hK


theorem if_vcBinary_ne_u32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.int .u32 bv1) (.int .u32) (.int .u32 bv2) (.int .u32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .ne (bv1.toNat : Int) (bv2.toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb1 : (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat = bv1.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat = bv2.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .ne ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb1, hb2]

theorem if_vcBinary_ne_i32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.int .i32 bv1) (.int .i32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .ne bv1.toInt bv2.toInt then 1 else 0)) (.int .i32)) := by
  have hb1 : (BitVec.ofInt IntKind.i32.bits bv1.toInt).toInt = bv1.toInt := by
    rw [BitVec.ofInt_toInt]
  have hb2 : (BitVec.ofInt IntKind.i32.bits bv2.toInt).toInt = bv2.toInt := by
    rw [BitVec.ofInt_toInt]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .ne (BitVec.ofInt IntKind.i32.bits bv1.toInt).toInt
    (BitVec.ofInt IntKind.i32.bits bv2.toInt).toInt then 1 else 0)) (.int .i32)) = _
  rw [hb1, hb2]

theorem if_vcBinary_lt_mode_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .lt (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .lt (bv1.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .lt
    ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb]

/-- `state->mode < NAME` for an enum constant `NAME = v`. -/
theorem if_atom_mode_lt {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {sf : IfFields}
    {sv : IfStkVals} {s : SymState} {name : String} {v : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hlu_r : (mkIfRegs ctx rv).lookup name = none) (hlu_s : ctx.stkEnv.lookup name = none)
    (hlu_g : ctx.baseEnv.lookup name = none)
    (henum : Sem.enumConst? ctx.prog.tags name = some (v : Int)) :
    ∀ K', K' (.int .i32 (if Sem.cmpOrd .lt (sf.mode.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (v : Int)).toInt).toNat : Int)
        then 1 else 0)) (.int .i32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
        (.binary .lt (.arrow (.var "state") "mode") (.var name)) K' := by
  intro K' hK
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((8 : Nat) : Int)))
      (.typedef "inflate_mode" (.int .u32)) = some (.int .u32 sf.mode) := by
    simpa [Sem.readVal, CTy.unqual] using
      hc.state_at (8, 4, .int .u32, fun sf => .int .u32 sf.mode) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _⟩ := id hc.base.st_meta
  rw [vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  rw [vcExprR_var_mk, hlu_r, vcVarCont_none]
  rw [hlu_s, hlu_g, henum]
  dsimp only [Sem.ofIntCast, CTy.decay]
  erw [if_vcBinary_lt_mode_i32]
  exact ⟨trivial, hK⟩

/-- `out != strm->avail_out` after `RESTORE()`. -/
theorem if_atom_out_ne {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {sf : IfFields}
    {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) (hr : IfRestored ctx rv s.mem) :
    ∀ K', K' (.int .i32 (if Sem.cmpOrd .ne ((BitVec.ofNat 32 rv.out).toNat : Int)
        ((BitVec.ofNat 32 rv.left).toNat : Int) then 1 else 0)) (.int .i32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
        (.binary .ne (.var "out") (.arrow (.var "strm") "avail_out")) K' := by
  intro K' hK
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_o : (mkIfRegs ctx rv).lookup "out" = some (.int .u32 (BitVec.ofNat 32 rv.out), .int .u32) := rfl
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" =
      some (32, .typedef "uInt" (.int .u32)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  obtain ⟨sblk, hsb, _⟩ := hc.strm_bounds
  rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_o, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hr.2.1]
  refine ⟨rfl, ⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [CTy.decay]
  erw [if_vcBinary_ne_u32_u32]
  exact ⟨trivial, hK⟩

/-- `flush != 4`. -/
theorem if_atom_flush_ne {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {sf : IfFields}
    {sv : IfStkVals} {s : SymState} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hc : IfCore ctx rv sf sv s) :
    ∀ K', K' (.int .i32 (if Sem.cmpOrd .ne ctx.flush.toInt (BitVec.ofInt IntKind.i32.bits 4).toInt
        then 1 else 0)) (.int .i32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
        (.binary .ne (.var "flush") (.lit 4 .i32 sfx lb raw)) K' := by
  intro K' hK
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu : (mkIfRegs ctx rv).lookup "flush" = some (.int .i32 ctx.flush, .int .i32) := rfl
  rw [vcExprR_binary_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [if_vcBinary_ne_i32_i32]
  exact ⟨trivial, hK⟩


/-- `state->wsize` read. -/
theorem if_atom_wsize {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {sf : IfFields}
    {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) :
    ∀ K', K' (.int .u32 sf.wsize) (.int .u32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] (.arrow (.var "state") "wsize") K' := by
  intro K' hK
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wsize" = some (72, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wsize" = some _)
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((72 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.wsize) :=
    hc.state_at (72, 4, .int .u32, fun sf => .int .u32 sf.wsize) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _⟩ := id hc.base.st_meta
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK⟩

/-- Statement 25's guard: `if (state->wsize || (out != strm->avail_out && …)) body`. -/
theorem vc_leave_wincond {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {body : AnnStmt}
    (hc : IfCore ctx rv sf sv s) (hr : IfRestored ctx rv s.mem)
    (hT : IfWinCond ctx rv sf →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s body)
    (hF : ¬ IfWinCond ctx rv sf → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt ifWinCondE body none) := by
  have hO : (BitVec.ofNat 32 rv.out).toNat = rv.out := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc.out_le hc.out_lt)]
  have hL : (BitVec.ofNat 32 rv.left).toNat = rv.left := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hc.left_le hc.out_le) hc.out_lt)]
  have eB : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits ((16209 : Nat) : Int)).toInt).toNat = 16209 := by decide
  have eC : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits ((16206 : Nat) : Int)).toInt).toNat = 16206 := by decide
  have e4 : (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 := by decide
  have hb : ∀ x, x ≠ "order" → x ∉ allGlobalVarNames → ctx.baseEnv.lookup x = none :=
    fun x hx hg => ifCtx_baseEnv_lookup_none ctx x hx (ctx.h.base.gEnv_lookup_none x hg)
  have hBAD : Sem.enumConst? ctx.prog.tags "BAD" = some ((16209 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  have hCHK : Sem.enumConst? ctx.prog.tags "CHECK" = some ((16206 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_CHECK
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_ifStmt_none_mk]
  unfold ifWinCondE
  rw [vcExprR_logOr_mk]
  refine if_atom_wsize hc _ ?_
  unfold vcBranch vcTruthy
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · try dsimp only
    try unfold vcBranch vcTruthy
    exact ⟨fun _ => hT (Or.inl hw), fun h => absurd (show (1 : BitVec 32) ≠ 0 by decide) h⟩
  · rw [vcExprR_paren_mk]
    refine if_logAnd (fun K' hK' => if_logAnd (if_atom_out_ne hc hr)
        (if_atom_mode_lt hc rfl rfl (hb _ (by decide) (by decide)) hBAD) hK')
      (fun K' hK' => by
        rw [vcExprR_paren_mk]
        exact if_logOr (if_atom_mode_lt hc rfl rfl (hb _ (by decide) (by decide)) hCHK)
          (if_atom_flush_ne hc) hK') ?_
    refine if_vcBranch_ite (fun h => ?_) (fun h => ?_)
    · try dsimp only
      try unfold vcBranch vcTruthy
      refine ⟨fun _ => hT (Or.inr ?_), fun h => absurd (show (1 : BitVec 32) ≠ 0 by decide) h⟩
      rw [hO, hL, eB, eC, e4] at h
      simp [Sem.cmpOrd] at h
      omega
    · try dsimp only
      try unfold vcBranch vcTruthy
      refine ⟨fun h0 => absurd rfl h0, fun _ => hF ?_⟩
      rw [hO, hL, eB, eC, e4] at h
      simp [Sem.cmpOrd] at h
      intro hw'
      rcases hw' with hw' | hw'
      · exact hw hw'
      · omega

def ifUpdCallE : CExpr :=
  .call (.var "updatewindow")
    [.var "strm", .arrow (.var "strm") "next_out", .binary .sub (.var "out") (.arrow (.var "strm") "avail_out")]

theorem ifLeave_updcall_shape :
    ifLeaveNoLblRaw[1]! = .ifStmt ifWinCondE
      (.ifStmt ifUpdCallE
        (.block [.expr (.assign .eq (.arrow (.var "state") "mode") (.var "MEM")),
          .returnStmt (some (.paren (.unary .neg (.lit 4))))]) none) none := rfl

theorem if_bv_sub {x c : Nat} (hle : c ≤ x) (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x - BitVec.ofNat 32 c = BitVec.ofNat 32 (x - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hc : c < 2 ^ 32 := Nat.lt_of_le_of_lt hle hx
  have hxc : x - c < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxc]
  have he : 2 ^ 32 - c + x = (x - c) + 2 ^ 32 := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hxc]

/-- Arguments of the `updatewindow` call after `RESTORE()`. -/
def ifUpdArgs (ctx : IfCtx) (rv : IfRegs) : List Val :=
  [ctx.strm, rv.put, .int .u32 (BitVec.ofNat 32 (rv.out - rv.left))]

/-- `if (updatewindow(strm, strm->next_out, out - strm->avail_out)) body` against
`IfCtx.contracts`; the precondition at the concrete arguments is a hypothesis (`hpre`). -/
theorem vc_leave_updcall {ctx : IfCtx} {strict : Bool}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {body : AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hc : IfCore ctx rv sf sv s) (hr : IfRestored ctx rv s.mem)
    (hpre : UpdatewindowPre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv))
    (hfail : ∀ (r : BitVec 32) m' os',
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 →
      vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k
        { s with mem := m', os := os' } body)
    (hok : ∀ m' os',
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      k.normal { s with mem := m', os := os' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k s
      (.ifStmt ifUpdCallE body none) := by
  have hle : rv.left ≤ rv.out := hc.left_le
  have ho32 : rv.out < 2 ^ 32 := Nat.lt_of_le_of_lt hc.out_le hc.out_lt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hos0 : os = ctx.osIn := hc.frame.os_eq
  subst hos0
  obtain ⟨c, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    ctx.hasContract_updatewindow strict hbud
  have hfl_no : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  have hfl_ao : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" =
      some (32, .typedef "uInt" (.int .u32)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  obtain ⟨sblk, hsb, _⟩ := hc.strm_bounds
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hlu_o : (mkIfRegs ctx rv).lookup "out" = some (.int .u32 (BitVec.ofNat 32 rv.out), .int .u32) := rfl
  rw [vcStmtGen_ifStmt_none_mk]
  unfold ifUpdCallE
  unfold vcExprR
  have hproto : ctx.prog.fnProtos "updatewindow" = some (fnDefSig inflateTU_fn_updatewindow) :=
    (congrFun ctx.h.base.prog_fnProtos_eq "updatewindow").trans prog0_fnProtos_updatewindow
  refine if_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  try dsimp only [fnDefSig, CTy.unqual]
  have hc_lu' : ctx.contracts strict "updatewindow" = some c := hc_lu
  rw [hc_lu']
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys], hc_var.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl_no]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hr.1]
  refine ⟨rfl, ⟨sblk, hsb⟩, ?_, ?_⟩
  · intro _ hp; simp at hp
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_o, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl_ao]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hr.2.1]
  refine ⟨rfl, ⟨sblk, hsb⟩, ?_, ?_⟩
  · intro _ hp; simp at hp
  try dsimp only
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [if_bv_sub hle ho32]
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hc_ptys, hc_var]
  have hpre' := hpre
  obtain ⟨_, _, _, _, _, _, _, hargs, _, _, _, _, _, eb, eoff, hend, _⟩ := hpre
  simp only [ifUpdArgs, List.cons.injEq] at hargs
  obtain ⟨_, hput, _⟩ := hargs
  have hco : Sem.coerceCallArgs m (inflateTU_fn_updatewindow.params.map (·.ty))
      inflateTU_fn_updatewindow.variadic
      [(Val.ptr ctx.sb ctx.soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr),
        (rv.put, (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
        (.int .u32 (BitVec.ofNat 32 (rv.out - rv.left)), .int .u32)] = some (ifUpdArgs ctx rv) := by
    rw [hput, hend]
    simp [inflateTU_fn_updatewindow, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, bind, Option.bind, ifUpdArgs, IfCtx.strm]
    refine ⟨(hput.trans hend).symm, ?_⟩
    simp [Sem.ofIntCast, IntKind.signed, BitVec.ofInt_natCast]
    have e : BitVec.ofNat IntKind.u32.bits (BitVec.ofNat 32 (rv.out - rv.left)).toNat =
        BitVec.ofNat 32 (rv.out - rv.left) := by
      rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
    exact congrArg (Val.int IntKind.u32) e
  erw [hco]
  refine ⟨hc_pre m _ hpre', fun rv' m' os' hpo => ?_⟩
  rw [hc_post] at hpo
  have hpo' := hpo
  obtain ⟨⟨_, _, _, _, _, _, _, _, r, _, _, _, hret, _⟩, _⟩ := hpo
  subst hret
  unfold vcBranch vcTruthy
  refine ⟨fun h => hfail r m' os' hpo' h, fun h => ?_⟩
  have h0 : r = 0 := Classical.byContradiction h
  subst h0
  exact hok m' os' hpo'


/-! ## The `updatewindow` precondition at the leave state -/

theorem InflateStateInv.wbits_wsize {ctx : IfCtx} {m : Mem} {ws w : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hws : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some ws)
    (hne : ws ≠ 0)
    (hw : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" = some w) :
    8 ≤ w := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin, _⟩
  rcases hwin with ⟨rb, wb, ws', wh, wn, wr, rwr, md', _, hwb, hws', _, _, _, _, _, _, _, _, _, _, hmatch⟩
  rw [hws] at hws'; cases hws'
  rw [hw] at hwb; cases hwb
  cases hwin : ctx.iw.win? with
  | none => rw [hwin] at hmatch; exact absurd hmatch.2.1 hne
  | some _ => rw [hwin] at hmatch; exact hmatch.1

theorem IfStateAt.rdNat {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf)
    {fld : String} {off : Nat} {get : IfFields → BitVec 32}
    (hmem : (off, 4, CTy.int .u32, fun sf => Val.int .u32 (get sf)) ∈ ifFieldTable)
    (hf : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩) :
    readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld = some (get sf).toNat := by
  have hrd := h _ hmem
  unfold readNatField?
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) hf]
  dsimp only at hrd ⊢
  rw [hrd]; rfl

/-- Leave-state facts the `updatewindow` precondition needs beyond `IfLeavePost` (gap G26):
output was produced only after the header modes, and an empty output buffer is still a valid
zero-length range (`ctx.hout0` transported to the current memory). -/
def IfLeaveWin (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (m : Mem) : Prop :=
  (rv.left ≠ rv.out → 16181 ≤ sf.mode.toNat) ∧
  (ctx.availOut0 = 0 → sf.wsize ≠ 0 → Readable m ctx.nextOut0 0)

theorem if_upd_pre {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (hw : IfLeaveWin ctx rv sf s.mem) (hcond : IfWinCond ctx rv sf) :
    UpdatewindowPre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) := by
  have hle := hc.left_le
  have hoa := hc.out_le
  have hA32 := hc.out_lt
  have hwb_rd := hc.state_at.rdNat (fld := "wbits") (off := 68) (get := fun sf => sf.wbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hws_rd := hc.state_at.rdNat (fld := "wsize") (off := 72) (get := fun sf => sf.wsize)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hwb8 : 8 ≤ sf.wbits.toNat := by
    rcases hcond with h | ⟨hol, hmb, _⟩
    · exact InflateStateInv.wbits_wsize hinv hws_rd (fun h0 => h (BitVec.eq_of_toNat_eq h0)) hwb_rd
    · exact InflateStateInv.wbits8 hinv hc.readNat_mode ⟨hw.1 (Ne.symm hol), by omega⟩ hwb_rd
  obtain ⟨ob, oo, hno⟩ : ∃ ob oo, ctx.nextOut0 = .ptr ob oo := by
    rcases ctx.ptrShapes.2 with h | h
    · exact absurd h ctx.hnout_nn
    · exact h
  obtain ⟨hleA, hrel, hwr, hrd0⟩ := hc.out_buf
  -- bounds of the output block
  obtain ⟨oblk, hob, hoo0, hoosz⟩ : ∃ oblk, s.mem.blocks ob = some oblk ∧ 0 ≤ oo.toInt ∧
      oo.toInt.toNat + ctx.availOut0 ≤ oblk.size := by
    by_cases hA : ctx.availOut0 = 0
    · have hws0 : sf.wsize ≠ 0 := by
        rcases hcond with h | ⟨hol, _⟩
        · exact h
        · exact absurd (by omega) hol
      obtain ⟨b, off, blk, hp, hb, hin, _⟩ := hw.2 hA hws0
      rw [hno] at hp; injection hp with e1 e2; subst e1 e2
      obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
      exact ⟨blk, hb, h0, by omega⟩
    · rcases hwr with h | ⟨b, off, blk, hp, hb, _, hin⟩
      · exact absurd h hA
      · rw [hno] at hp; injection hp with e1 e2; subst e1 e2
        obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
        exact ⟨blk, hb, h0, hsz⟩
  have hlt63 := oblk.sizeLt
  rw [ptrDiffLimit_val] at hlt63
  -- the end pointer `put`
  obtain ⟨eo, hput, heo⟩ : ∃ eo : Int64, rv.put = .ptr ob eo ∧
      eo.toInt = oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int) := by
    rcases hrel with ⟨hl, hp⟩ | ⟨ob', oo', hno', hp⟩
    · exact ⟨oo, by rw [hp, hno], by rw [hl]; simp⟩
    · rw [hno] at hno'; injection hno' with e1 e2; subst e1 e2
      exact ⟨_, hp, int64_ofInt_toInt (by omega) (by omega)⟩
  have hcp : (BitVec.ofNat 32 (rv.out - rv.left)).toNat = rv.out - rv.left := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hst : (Int64.ofInt (eo.toInt - ((rv.out - rv.left : Nat) : Int))).toInt =
      oo.toInt + ((ctx.availOut0 - rv.out : Nat) : Int) := by
    rw [heo]
    have : oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int) - ((rv.out - rv.left : Nat) : Int) =
        oo.toInt + ((ctx.availOut0 - rv.out : Nat) : Int) := by omega
    rw [this]; exact int64_ofInt_toInt (by omega) (by omega)
  refine ⟨hc.frame.libOk, ctx.strm, ctx.sb, ctx.soff, rv.put, BitVec.ofNat 32 (rv.out - rv.left), ctx.iw,
    rfl, rfl, hinv, ⟨_, hwb_rd, hwb8⟩, ctx.hsb_not_own, ctx.hfresh, ob, eo, hput,
    by erw [hcp]; rw [heo]; omega, ?_, ?_, ?_⟩
  · erw [hcp]
    refine ⟨ob, _, oblk, rfl, hob, inBounds_iff.mpr ⟨by rw [hst]; omega, by rw [hst]; omega⟩,
      fun i hi => ?_⟩
    rcases hrd0 with hz | ⟨b, off, blk, hp, hb, _, hcon⟩
    · omega
    · rw [hno] at hp; injection hp with e1 e2; subst e1 e2
      rw [hob] at hb; cases hb
      have := hcon (ctx.availOut0 - rv.out + i) (by omega)
      have hidx : (Int64.ofInt (eo.toInt - ((rv.out - rv.left : Nat) : Int))).toInt.toNat + i =
          oo.toInt.toNat + (ctx.availOut0 - rv.out + i) := by rw [hst]; omega
      rw [hidx]; exact this
  · erw [hcp]
    by_cases hz : rv.out - rv.left = 0
    · exact Or.inl hz
    · exact Or.inr (ctx.out_foreign (by omega) ob (by rw [hno]; rfl)).1
  · erw [hcp]
    by_cases hz : rv.out - rv.left = 0
    · exact Or.inl hz
    · exact Or.inr (ctx.out_foreign (by omega) ob (by rw [hno]; rfl)).2.1


/-! ## The `Z_MEM_ERROR` block after a failed `updatewindow` -/

theorem StBlockMeta.of_localEffect {m m' : Mem} {os os' : OSState} {st : BlockId}
    {mr : List (BlockId × Nat × Nat)} {mb al fr : BlockId → Prop}
    (h : StBlockMeta m st) (heff : LocalEffect m m' os os' mr mb al fr) (hfr : ¬ fr st) :
    StBlockMeta m' st := by
  obtain ⟨blk, hb, hk, hp, hsz, hal, hba⟩ := h
  obtain ⟨_, _, hun, hmut, _, _⟩ := heff
  by_cases ht : TouchesBlock mr st ∨ mb st
  · obtain ⟨blk', hb', ⟨e1, e2, e3, e4, e5⟩, _⟩ := hmut st blk hb ht hfr
    exact ⟨blk', hb', e4.trans hk, e3.trans hp, by rw [e1]; exact hsz, by rw [e2]; exact hal,
      by rw [e5]; exact hba⟩
  · have := hun st (by rw [hb]; rfl) (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) hfr
    exact ⟨blk, this.trans hb, hk, hp, hsz, hal, hba⟩

/-- `state->mode = NAME;` on a raw state (no `IfCore`: after `updatewindow` the flat fields may
have changed); only the state block's metadata is needed. -/
theorem vc_set_mode_raw {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {s : SymState} {k : ContPost} {name : String} {mv : Nat}
    (hlu_st : s.regs.lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy))
    (hlu_r : s.regs.lookup name = none) (hlu_s : s.stack.lookup name = none)
    (hlu_g : ctx.baseEnv.lookup name = none)
    (henum : Sem.enumConst? ctx.prog.tags name = some (mv : Int)) (hmv : mv < 2 ^ 31)
    (hmeta : StBlockMeta s.mem ctx.iw.stBid)
    (hk : ∀ m3, MemMutRange s.mem m3 ctx.iw.stBid 8 (8 + 4) →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mv →
      k.normal { s with mem := m3 }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "mode") (.var name))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu_st hlu_r hlu_s hmeta hk
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_r, vcVarCont_none]
  rw [hlu_s, hlu_g, henum]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual,
    CTy.isVoid, CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
    Sem.ofIntCast]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
  rw [h8]
  have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (mv : Int)).toInt =
      BitVec.ofNat 32 mv := by
    change BitVec.ofInt 32 (BitVec.ofInt 32 (mv : Int)).toInt = BitVec.ofNat 32 mv
    rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  rw [hbv]
  obtain ⟨stblk2, hstb2, _⟩ := id hmeta
  have hsz_m : sizeofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal_m : alignofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  obtain ⟨m3, hwr_mode, hrd_mode, hmut_mode⟩ :=
    writeVal_st_scalar (m := m) hmeta 8 (.typedef "inflate_mode" (.int .u32))
      (.int .u32 (BitVec.ofNat 32 mv)) (by rw [hsz_m]; decide)
      ⟨2, by rw [hal_m]⟩ (by rw [hal_m]) rfl ⟨_, rfl⟩
  rw [hsz_m] at hmut_mode
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  change Sem.writeVal m ctx.iw.stBid 8 (.typedef "inflate_mode" (.int .u32))
    (.int .u32 (BitVec.ofNat 32 mv)) = some m3 at hwr_mode
  rw [hwr_mode]
  try dsimp only
  refine hk m3 hmut_mode ?_
  unfold readNatField?
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "mode")]
  dsimp only
  rw [hrd_mode]
  show some (BitVec.ofNat 32 mv).toNat = some mv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]


/-- `{ state->mode = MEM; return Z_MEM_ERROR; }` -/
theorem vc_leave_membl {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {k : ContPost} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hregs : s.regs = mkIfRegs ctx rv) (hstk : s.stack = ctx.stkEnv)
    (hmeta : StBlockMeta s.mem ctx.iw.stBid)
    (hret : ∀ m3, MemMutRange s.mem m3 ctx.iw.stBid 8 (8 + 4) →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16210 →
      k.onReturn (.int .i32 (BitVec.ofInt 32 (-((4 : Nat) : Int))))
        ({ s with mem := m3 } : SymState).exitFn s.os) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.block [.expr (.assign .eq (.arrow (.var "state") "mode") (.var "MEM")),
        .returnStmt (some (.paren (.unary .neg (.lit 4 .i32 sfx lb raw))))]) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hstk hmeta hret
  subst hregs hstk
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  have henum : Sem.enumConst? ctx.prog.tags "MEM" = some ((16210 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_MEM
  refine vc_set_mode_raw rfl rfl rfl
    (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
    henum (by decide) hmeta (fun m3 hmut hrd => ?_)
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  exact vc_return_neg_lit (n := 4) (by decide) (by decide) (hret m3 hmut hrd)

/-- Statement 25 (after `RESTORE()`): the `updatewindow` guard, the call, and its
`Z_MEM_ERROR` return; continuations: `hret` (the return, with the memory after the failed call and
the `MEM` store) and `hnorm` (guard false: state unchanged; call succeeded: its post). -/
theorem vc_leave_s25 {ctx : IfCtx} {strict : Bool}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hc : IfCore ctx rv sf sv s) (hr : IfRestored ctx rv s.mem)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (hw : IfLeaveWin ctx rv sf s.mem)
    (hret : ∀ (r : BitVec 32) m' os', IfWinCond ctx rv sf →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 → ∀ m3, MemMutRange m' m3 ctx.iw.stBid 8 (8 + 4) →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16210 →
      k.onReturn (.int .i32 (BitVec.ofInt 32 (-((4 : Nat) : Int))))
        ({ s with mem := m3, os := os' } : SymState).exitFn os')
    (hnorm : ∀ m' os', ((m' = s.mem ∧ os' = s.os ∧ ¬ IfWinCond ctx rv sf) ∨
        (IfWinCond ctx rv sf ∧
          FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')) →
      k.normal { s with mem := m', os := os' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k s
      (.ifStmt ifWinCondE (.ifStmt ifUpdCallE
        (.block [.expr (.assign .eq (.arrow (.var "state") "mode") (.var "MEM")),
          .returnStmt (some (.paren (.unary .neg (.lit 4 .i32 sfx lb raw))))]) none) none) := by
  refine vc_leave_wincond hc hr (fun hcnd => ?_) (fun hn => ?_)
  · refine vc_leave_updcall hbud hc hr (if_upd_pre hc hinv hw hcnd) (fun r m' os' hpo hr0 => ?_)
      (fun m' os' hpo => hnorm m' os' (Or.inr ⟨hcnd, hpo⟩))
    obtain ⟨_, _, _, _, _, _, _, _, heff, _, _⟩ := id hpo
    exact vc_leave_membl (s := { s with mem := m', os := os' }) hc.regs_eq hc.stack_eq
      (StBlockMeta.of_localEffect hc.base.st_meta heff id)
      (fun m3 hmut hrd => hret r m' os' hcnd hpo hr0 m3 hmut hrd)
  · rcases s with ⟨regs, stk, m, os⟩
    exact hnorm m os (Or.inl ⟨rfl, rfl, hn⟩)

/-! ## Statements 26..30: `in`/`out` deltas and the totals -/

theorem ifLeave_totals_shape :
    (ifLeaveNoLblRaw.drop 2).take 5 =
      [ .expr (.assign .subEq (.var "in") (.arrow (.var "strm") "avail_in")),
        .expr (.assign .subEq (.var "out") (.arrow (.var "strm") "avail_out")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_in") (.var "in")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_out") (.var "out")),
        .expr (.assign .addEq (.arrow (.var "state") "total") (.var "out")) ] := rfl

/-- `x -= strm->fld;` for a `u32` register `x` and a `uInt` stream field. -/
theorem vc_reg_sub_strmfld {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {s : SymState} {k : ContPost} {x fld : String} {off xv yv : Nat}
    (hlu_x : s.regs.lookup x = some (.int .u32 (BitVec.ofNat 32 xv), .int .u32))
    (hlu_strm : s.regs.lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy))
    (hsb : ∃ blk, s.mem.blocks ctx.sb = some blk)
    (hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + (off : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 yv)))
    (hle : yv ≤ xv) (hx : xv < 2 ^ 32)
    (hk : k.normal { s with regs := s.regs.set x (.int .u32 (BitVec.ofNat 32 (xv - yv))) (.int .u32) }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (.var x) (.arrow (.var "strm") fld))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu_x hlu_strm hsb hrd hk
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_x, vcDiscardAssignVarCont_some]
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  refine ⟨rfl, hsb, (fun _ hp => by cases hp), ?_⟩
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_x, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  erw [if_bv_sub hle hx]
  exact hk

theorem if_vcBinary_add_u64_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u64.bits) (bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u64 bv1) (.int .u64) (.int .u32 bv2) (.int .u32) K =
      ((false = true → IntKind.u64.inRange
        ((BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int)).toNat +
         (BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int)).toNat) = true) ∧
       K (.int .u64 (bv1 + BitVec.ofNat IntKind.u64.bits bv2.toNat)) (.int .u64)) := by
  have hb1 : BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int) = BitVec.ofNat IntKind.u64.bits bv2.toNat :=
    BitVec.ofInt_natCast _ _
  change ((false = true → IntKind.u64.inRange
      ((BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int)).toNat +
       (BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int)).toNat) = true) ∧
    K (.int .u64 (BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int) +
      BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int))) (.int .u64)) = _
  rw [hb1, hb2]

theorem if_vcBinary_add_uLong_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u64.bits) (bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u64 bv1) (.typedef "uLong" (.int .u64)) (.int .u32 bv2)
        (CTy.int .u32).decay K =
      ((false = true → IntKind.u64.inRange
        ((BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int)).toNat +
         (BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int)).toNat) = true) ∧
       K (.int .u64 (bv1 + BitVec.ofNat IntKind.u64.bits bv2.toNat)) (.int .u64)) :=
  if_vcBinary_add_u64_u32 (cfg := cfg) (tags := tags) (m := m) bv1 bv2

theorem if_vcCast_uLong {m : Mem} (bv : BitVec IntKind.u64.bits) {K : Val → CTy → Prop} :
    vcCast m (.typedef "uLong" (.int .u64)) (.int .u64 bv) K =
      K (.int .u64 bv) (.typedef "uLong" (.int .u64)) := by
  have hb : BitVec.ofInt IntKind.u64.bits (bv.toNat : Int) = bv := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change K (.int .u64 (BitVec.ofInt IntKind.u64.bits (bv.toNat : Int))) (.typedef "uLong" (.int .u64)) = _
  rw [hb]

/-- `strm->fld += x;` for a `uLong` stream field and a `u32` register `x`. -/
theorem vc_strm_add_reg {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {s : SymState} {k : ContPost} {x fld : String} {off : Nat} {xb : BitVec 32} {a : BitVec 64}
    {sblk : Block}
    (hlu_x : s.regs.lookup x = some (.int .u32 xb, .int .u32))
    (hlu_strm : s.regs.lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy))
    (hsb : s.mem.blocks ctx.sb = some sblk) (hperm : sblk.perm = .rw)
    (hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + (off : Int)))
      (sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true)
    (hal : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + (off : Int)))
      (alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true)
    (hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld =
      some (off, .typedef "uLong" (.int .u64)))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + (off : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 a))
    (hk : ∀ m', MemMutRange s.mem m' ctx.sb (Int64.ofInt (ctx.soff.toInt + (off : Int))).toInt.toNat
        ((Int64.ofInt (ctx.soff.toInt + (off : Int))).toInt.toNat +
          sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) →
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + (off : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 (a + BitVec.ofNat 64 xb.toNat)) →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.arrow (.var "strm") fld) (.var x))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu_x hlu_strm hsb hrd hk
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_x, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  try dsimp only
  erw [if_vcBinary_add_uLong_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [if_vcCast_uLong]
  refine ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m3, hwr, hrd3, hmut⟩ := Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut
    (tags := ctx.prog.tags) (ty := .typedef "uLong" (.int .u64))
    (v := .int .u64 (a + BitVec.ofNat 64 xb.toNat)) hsb hperm hin hal rfl ⟨_, rfl⟩
  erw [hwr]
  exact hk _ hmut hrd3

/-- `state->total += out;` (raw state: only the state block's metadata is needed). -/
theorem vc_st_total_add {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {s : SymState} {k : ContPost} {xb : BitVec 32} {a : BitVec 64}
    (hlu_x : s.regs.lookup "out" = some (.int .u32 xb, .int .u32))
    (hlu_st : s.regs.lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy))
    (hmeta : StBlockMeta s.mem ctx.iw.stBid)
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((48 : Nat) : Int)))
      (.int .u64) = some (.int .u64 a))
    (hk : ∀ m', MemMutRange s.mem m' ctx.iw.stBid 48 (48 + 8) →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 48) (.int .u64) =
        some (.int .u64 (a + BitVec.ofNat 64 xb.toNat)) →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.arrow (.var "state") "total") (.var "out"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu_x hlu_st hmeta hrd hk
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "total" = some (48, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "total" = some _)
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_x, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  try dsimp only
  erw [if_vcBinary_add_u64_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m2, hwr, hrd2, hmut⟩ := writeVal_st_scalar (m := m) hmeta 48 (.int .u64)
    (.int .u64 (a + BitVec.ofNat 64 xb.toNat))
    (by rw [sizeofTy_int]; decide) (by rw [alignofTy_int]; decide) (by rw [alignofTy_int]; decide)
    rfl ⟨_, rfl⟩
  rw [sizeofTy_int] at hmut
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((48 : Nat) : Int)) = Int64.ofNat 48 := rfl
  erw [h0, hwr]
  exact hk _ hmut hrd2

/-- The stream cell as a writable 112-byte, 8-aligned range. -/
def IfStrmBlk (ctx : IfCtx) (m : Mem) : Prop :=
  ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧
    0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ sblk.size ∧ Mem.isAligned sblk ctx.soff 8 = true

theorem IfStrmBlk.step {ctx : IfCtx} {m m' : Mem} {b : BlockId} {lo hi : Nat}
    (h : IfStrmBlk ctx m) (hmut : MemMutRange m m' b lo hi) : IfStrmBlk ctx m' := by
  obtain ⟨sblk, hsb, hp, h0, hsz, hal⟩ := h
  by_cases hb : ctx.sb = b
  · subst hb
    obtain ⟨blk', hb', ⟨e1, e2, e3, e4, e5⟩, _⟩ := hmut.2.2 sblk hsb
    refine ⟨blk', hb', e3.trans hp, h0, by rw [e1]; exact hsz, ?_⟩
    unfold Mem.isAligned at hal ⊢; rw [e5]; exact hal
  · exact ⟨sblk, (hmut.2.1 _ hb).trans hsb, hp, h0, hsz, hal⟩

theorem IfStrmBlk.u64_at {ctx : IfCtx} {m : Mem} (h : IfStrmBlk ctx m) {off : Nat}
    (hoff : off + 8 ≤ 112) (hal8 : off % 8 = 0) :
    ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧
      Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + (off : Int)))
        (sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true ∧
      Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + (off : Int)))
        (alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true ∧
      (Int64.ofInt (ctx.soff.toInt + (off : Int))).toInt.toNat = ctx.soff.toInt.toNat + off := by
  obtain ⟨sblk, hsb, hp, h0, hsz, hal⟩ := h
  have hlt := sblk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  have ho : (Int64.ofInt (ctx.soff.toInt + (off : Int))).toInt = ctx.soff.toInt + off :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz8 : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal8' : alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  refine ⟨sblk, hsb, hp, ?_, ?_, by rw [ho]; omega⟩
  · rw [inBounds_iff, ho, hsz8]; omega
  · rw [hal8']
    unfold Mem.isAligned at hal ⊢
    rw [ho]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    omega

/-- Registers after `in -= strm->avail_in; out -= strm->avail_out;` (`avail_in = have`,
`avail_out = left` after `RESTORE()`). -/
def tailRegs (rv : IfRegs) : IfRegs := { rv with in_ := rv.in_ - rv.have_, out := rv.out - rv.left }

/-- Statements 26..30 from a raw state after statement 25: the `in` / `out` deltas and the three
totals (`strm->total_in`, `strm->total_out`, `state->total`). -/
theorem vc_leave_totals {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {k : ContPost} {ti to_ tt : BitVec 64}
    (hregs : s.regs = mkIfRegs ctx rv)
    (hsb : IfStrmBlk ctx s.mem) (hmeta : StBlockMeta s.mem ctx.iw.stBid)
    (hin : Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + ((8 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 rv.have_)))
    (hout : Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + ((32 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 rv.left)))
    (hti : Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 ti))
    (hto : Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 to_))
    (htt : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((48 : Nat) : Int)))
      (.int .u64) = some (.int .u64 tt))
    (hhv : rv.have_ ≤ rv.in_) (hin32 : rv.in_ < 2 ^ 32) (hlo : rv.left ≤ rv.out) (hout32 : rv.out < 2 ^ 32)
    (hk : ∀ m', (∃ m1 m2, MemMutRange s.mem m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 m' ctx.iw.stBid 48 (48 + 8)) →
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 (ti + BitVec.ofNat 64 (rv.in_ - rv.have_))) →
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 (to_ + BitVec.ofNat 64 (rv.out - rv.left))) →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 48) (.int .u64) =
        some (.int .u64 (tt + BitVec.ofNat 64 (rv.out - rv.left))) →
      k.normal { s with regs := mkIfRegs ctx (tailRegs rv), mem := m' }) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .subEq (.var "in") (.arrow (.var "strm") "avail_in")),
        .expr (.assign .subEq (.var "out") (.arrow (.var "strm") "avail_out")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_in") (.var "in")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_out") (.var "out")),
        .expr (.assign .addEq (.arrow (.var "state") "total") (.var "out")) ] := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hsb hmeta hin hout hti hto htt hk ⊢
  subst hregs
  have hfl_ai : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
      some (8, .typedef "uInt" (.int .u32)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
  have hfl_ao : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" =
      some (32, .typedef "uInt" (.int .u32)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  have hfl_ti : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "total_in" =
      some (16, .typedef "uLong" (.int .u64)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "total_in" = some _)
  have hfl_to : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "total_out" =
      some (40, .typedef "uLong" (.int .u64)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "total_out" = some _)
  obtain ⟨sblk0, hsb0, _⟩ := id hsb
  have hsz8 : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hN : ∀ x, x < 2 ^ 32 → (BitVec.ofNat 32 x).toNat = x := fun x hx => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  -- in -= strm->avail_in
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_sub_strmfld (x := "in") (off := 8) (xv := rv.in_) (yv := rv.have_) rfl rfl ⟨_, hsb0⟩
    hfl_ai hin hhv hin32 ?_
  try dsimp only
  rw [show (mkIfRegs ctx rv).set "in" (.int .u32 (BitVec.ofNat 32 (rv.in_ - rv.have_))) (.int .u32) =
    mkIfRegs ctx { rv with in_ := rv.in_ - rv.have_ } from rfl]
  -- out -= strm->avail_out
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_sub_strmfld (x := "out") (off := 32) (xv := rv.out) (yv := rv.left) rfl rfl ⟨_, hsb0⟩
    hfl_ao hout hlo hout32 ?_
  try dsimp only
  rw [show (mkIfRegs ctx { rv with in_ := rv.in_ - rv.have_ }).set "out"
      (.int .u32 (BitVec.ofNat 32 (rv.out - rv.left))) (.int .u32) = mkIfRegs ctx (tailRegs rv) from rfl]
  -- strm->total_in += in
  obtain ⟨sb1, hsb1, hp1, hin1, hal1, ho1⟩ := hsb.u64_at (off := 16) (by decide) (by decide)
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_add_reg (x := "in") (xb := BitVec.ofNat 32 (rv.in_ - rv.have_)) rfl rfl hsb1 hp1 hin1 hal1
    hfl_ti hti (fun m1 hmut1 hrd1 => ?_)
  try dsimp only
  rw [hsz8, ho1] at hmut1
  have hsbm1 : IfStrmBlk ctx m1 := hsb.step hmut1
  obtain ⟨sb2, hsb2, hp2, hin2, hal2, ho2⟩ := hsbm1.u64_at (off := 40) (by decide) (by decide)
  have hto1 : Sem.readVal ctx.prog.tags m1 ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 to_) := by
    obtain ⟨sbA, hsbA, _, hinA, _, hoA⟩ := hsb.u64_at (off := 40) (by decide) (by decide)
    obtain ⟨hA0, hAsz⟩ := inBounds_iff.mp hinA
    rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut1 hsbA hA0 hAsz
      (Or.inl (by rw [hoA]; omega))]
    exact hto
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_add_reg (x := "out") (xb := BitVec.ofNat 32 (rv.out - rv.left)) rfl rfl hsb2 hp2 hin2 hal2
    hfl_to hto1 (fun m2 hmut2 hrd2 => ?_)
  try dsimp only
  rw [hsz8, ho2] at hmut2
  have hstne : ctx.iw.stBid ≠ ctx.sb := fun h => ctx.sb_ne_st h.symm
  have hst2 : m2.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid :=
    (hmut2.2.1 _ hstne).trans (hmut1.2.1 _ hstne)
  have htt2 : Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((48 : Nat) : Int)))
      (.int .u64) = some (.int .u64 tt) := by
    rw [readVal_of_blocks_eq hst2]; exact htt
  rw [vcStmtListGen_singleton_mk]
  refine vc_st_total_add (xb := BitVec.ofNat 32 (rv.out - rv.left)) rfl rfl (hmeta.congr hst2) htt2
    (fun m3 hmut3 hrd3 => ?_)
  -- the totals at the final memory
  have hti3 : Sem.readVal ctx.prog.tags m3 ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 (ti + BitVec.ofNat 64 (rv.in_ - rv.have_))) := by
    have hsb3 : m3.blocks ctx.sb = m2.blocks ctx.sb := hmut3.2.1 _ ctx.sb_ne_st
    obtain ⟨sbB, hsbB, _, hinB, _, hoB⟩ := hsbm1.u64_at (off := 16) (by decide) (by decide)
    obtain ⟨hB0, hBsz⟩ := inBounds_iff.mp hinB
    rw [readVal_of_blocks_eq hsb3,
      Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut2 hsbB hB0 hBsz (Or.inr (by rw [hoB]; omega)),
      hrd1, hN _ (by omega)]
  have hto3 : Sem.readVal ctx.prog.tags m3 ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 (to_ + BitVec.ofNat 64 (rv.out - rv.left))) := by
    rw [readVal_of_blocks_eq (hmut3.2.1 _ ctx.sb_ne_st), hrd2, hN _ (by omega)]
  rw [hN _ (by omega)] at hrd3
  exact hk m3 ⟨m1, m2, hmut1, hmut2, hmut3⟩ hti3 hto3 hrd3

/-! ## Statements 33..34: the `Z_BUF_ERROR` adjustment and `return ret;` -/

def ifRetAdjC : CExpr :=
  .logAnd (.paren (.logOr (.paren (.logAnd (.binary .eq (.var "in") (.lit 0)) (.binary .eq (.var "out") (.lit 0))))
      (.binary .eq (.var "flush") (.lit 4))))
    (.binary .eq (.var "ret") (.lit 0))

theorem ifLeave_ret_shape :
    ifLeaveNoLblRaw.drop 9 =
      [ .ifStmt ifRetAdjC (.expr (.assign .eq (.var "ret") (.paren (.unary .neg (.lit 5))))) none,
        .returnStmt (some (.var "ret")) ] := rfl

theorem if_atom_reg_eq0_u32 {ctx : IfCtx} {contracts : ContractEnv} {s : SymState} {x : String}
    {bv : BitVec 32} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hlu : s.regs.lookup x = some (.int .u32 bv, .int .u32)) :
    ∀ K', K' (.int .i32 (if Sem.cmpOrd .eq (bv.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat : Int)
        then 1 else 0)) (.int .i32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
        (.binary .eq (.var x) (.lit 0 .i32 sfx lb raw)) K' := by
  intro K' hK
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu
  rw [vcExprR_binary_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_u32_i32]
  exact ⟨trivial, hK⟩

theorem if_atom_reg_eq_i32 {ctx : IfCtx} {contracts : ContractEnv} {s : SymState} {x : String}
    {bv : BitVec 32} {n : Nat} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hlu : s.regs.lookup x = some (.int .i32 bv, .int .i32)) :
    ∀ K', K' (.int .i32 (if Sem.cmpOrd .eq bv.toInt (BitVec.ofInt IntKind.i32.bits (n : Int)).toInt
        then 1 else 0)) (.int .i32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
        (.binary .eq (.var x) (.lit n .i32 sfx lb raw)) K' := by
  intro K' hK
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu
  rw [vcExprR_binary_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32]
  exact ⟨trivial, hK⟩

/-- The truth value of the `Z_BUF_ERROR` condition. -/
def IfBufErr (ctx : IfCtx) (rv : IfRegs) (r : BitVec 32) : Prop :=
  ((rv.in_ = 0 ∧ rv.out = 0) ∨ ctx.flush.toInt = 4) ∧ r.toInt = 0

/-- Statements 33..34: `if (((in == 0 && out == 0) || flush == Z_FINISH) && ret == Z_OK)
ret = Z_BUF_ERROR; return ret;` -/
theorem vc_leave_ret {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {k : ContPost} {r : BitVec 32}
    (hregs : s.regs = mkIfRegs ctx rv) (hret : rv.ret = .int .i32 r)
    (hin32 : rv.in_ < 2 ^ 32) (hout32 : rv.out < 2 ^ 32)
    (hk : ∀ r' : BitVec 32, (IfBufErr ctx rv r → r'.toInt = -5) → (¬ IfBufErr ctx rv r → r' = r) →
      k.onReturn (.int .i32 r') s.exitFn s.os) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .ifStmt ifRetAdjC (.expr (.assign .eq (.var "ret") (.paren (.unary .neg (.lit 5))))) none,
        .returnStmt (some (.var "ret")) ] := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hk
  subst hregs
  have hlu_ret : (mkIfRegs ctx rv).lookup "ret" = some (.int .i32 r, .int .i32) := by
    show some (rv.ret, CTy.int .i32) = _; rw [hret]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold ifRetAdjC
  refine if_logAnd (fun K' hK' => by
      rw [vcExprR_paren_mk]
      exact if_logOr (fun K'' hK'' => by
          rw [vcExprR_paren_mk]
          exact if_logAnd (if_atom_reg_eq0_u32 rfl) (if_atom_reg_eq0_u32 rfl) hK'')
        (if_atom_reg_eq_i32 rfl) hK')
    (if_atom_reg_eq_i32 hlu_ret) ?_
  have hN : ∀ x, x < 2 ^ 32 → (BitVec.ofNat 32 x).toNat = x := fun x hx => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have e0 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := by decide
  have e4 : (BitVec.ofInt IntKind.i32.bits ((4 : Nat) : Int)).toInt = 4 := by decide
  have e00 : (BitVec.ofInt IntKind.i32.bits ((0 : Nat) : Int)).toInt = 0 := by decide
  refine if_vcBranch_ite (fun hc => ?_) (fun hc => ?_)
  · have hc' : IfBufErr ctx rv r := by
      rw [hN _ hin32, hN _ hout32, e0, e4, e00] at hc
      simp [Sem.cmpOrd] at hc
      exact ⟨by omega, hc.2⟩
    try dsimp only
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_ret, vcDiscardAssignVarCont_some]
    rw [vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
    dsimp only [Sem.ofIntCast]
    rw [vcUnary_int_mk]
    have hv : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 5) = 5 := by decide
    rw [hv]
    refine ⟨fun _ => by decide, by simp, rfl, ?_⟩
    rw [hlu_ret, vcDiscardAssignStepCont_some]
    refine ⟨rfl, ?_⟩
    dsimp only [Sem.assignOpToBin?]
    change vcCast _ (.int .i32) (.int .i32 (BitVec.ofInt 32 (-5))) _
    rw [vcCast_i32_id]
    refine ⟨⟨_, rfl⟩, vcBindVal_self ?_⟩
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_var_mk,
      RegEnv.lookup_set_eq _ hlu_ret, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    try dsimp only [CTy.isVoid, Bool.false_eq_true, ↓reduceIte]
    rw [vcCast_i32_id]
    exact hk _ (fun _ => by decide) (fun h => absurd hc' h)
  · have hc' : ¬ IfBufErr ctx rv r := by
      rw [hN _ hin32, hN _ hout32, e0, e4, e00] at hc
      simp [Sem.cmpOrd] at hc
      intro ⟨h1, h2⟩
      omega
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_var_mk, hlu_ret, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    try dsimp only [CTy.isVoid, Bool.false_eq_true, ↓reduceIte]
    rw [vcCast_i32_id]
    exact hk r (fun h => absurd h hc') (fun _ => rfl)

/-! ## The annotated epilogue in segment form -/

theorem ifLeaveAnn_segs :
    ifLeaveAnn.drop 1 =
      (.ifStmt ifWinCondE (.ifStmt ifUpdCallE
        (.block [.expr (.assign .eq (.arrow (.var "state") "mode") (.var "MEM")),
          .returnStmt (some (.paren (.unary .neg (.lit 4))))]) none) none) ::
      ([ .expr (.assign .subEq (.var "in") (.arrow (.var "strm") "avail_in")),
        .expr (.assign .subEq (.var "out") (.arrow (.var "strm") "avail_out")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_in") (.var "in")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_out") (.var "out")),
        .expr (.assign .addEq (.arrow (.var "state") "total") (.var "out")) ] ++
      ((ifLeaveAnn.drop 7).take 2 ++
      [ .ifStmt ifRetAdjC (.expr (.assign .eq (.var "ret") (.paren (.unary .neg (.lit 5))))) none,
        .returnStmt (some (.var "ret")) ])) := rfl

/-- `state->total` is readable as a `u64` value wherever `InflateStateInv` holds. -/
theorem if_total_rd {ctx : IfCtx} {m : Mem} {iw' : InflateWitness}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm iw') (hst : iw'.stBid = ctx.iw.stBid) :
    ∃ tt, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((48 : Nat) : Int)))
      (.int .u64) = some (.int .u64 tt) := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨tot, htot⟩, _⟩
  rw [hst] at htot
  unfold readNatField? at htot
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "total")] at htot
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((48 : Nat) : Int)) = Int64.ofNat 48 := rfl
  rw [h0]
  dsimp only at htot
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 48) (.int .u64) with
  | none => rw [hv] at htot; simp at htot
  | some v =>
    obtain ⟨bv, rfl⟩ := readVal_int_shape hv
    exact ⟨bv, rfl⟩

/-- The epilogue continuation of `IfLeaveTail`. -/
abbrev ifLeaveK (R : Val → Mem → OSState → Prop) : ContPost :=
  { normal := fun _ => False, onBreak := fun _ => False, onContinue := fun _ => False,
    onReturn := R, onGoto := fun _ _ => False }

/-- The ownership witness of `InflateStateInv` is determined by the memory. -/
theorem InflateStateInv.wit_eq {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {w1 w2 : InflateWitness}
    (h1 : InflateStateInv tags gEnv m p w1) (h2 : InflateStateInv tags gEnv m p w2) : w1 = w2 := by
  rcases h1 with ⟨_, _, hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw1, _⟩
  rcases h2 with ⟨_, _, hs2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw2, _⟩
  rcases hw1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1⟩
  rcases hw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2⟩
  rcases w1 with ⟨st1, win1⟩
  rcases w2 with ⟨st2, win2⟩
  dsimp only at hs1 hs2 hm1 hm2
  rw [hs1] at hs2
  injection hs2 with h
  injection h with hb _
  subst hb
  cases win1 <;> cases win2 <;> dsimp only at hm1 hm2
  · rfl
  · exact absurd (hm2.2.2.1.symm.trans hm1.1) (by simp)
  · exact absurd (hm1.2.2.1.symm.trans hm2.1) (by simp)
  · have h := hm1.2.2.1.symm.trans hm2.2.2.1
    simp at h
    rw [h]

/-- Memory facts after statement 25 (either branch). -/
theorem if_after25 {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {m' : Mem} {os' : OSState} (hc : IfCore ctx rv sf sv s)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (h25 : (m' = s.mem ∧ os' = s.os ∧ ¬ IfWinCond ctx rv sf) ∨
      (IfWinCond ctx rv sf ∧
        FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')) :
    m'.blocks ctx.sb = s.mem.blocks ctx.sb ∧ StBlockMeta m' ctx.iw.stBid ∧
      (∃ tt, Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((48 : Nat) : Int)))
        (.int .u64) = some (.int .u64 tt)) := by
  rcases h25 with ⟨rfl, _, _⟩ | ⟨_, hpo⟩
  · exact ⟨rfl, hc.base.st_meta, if_total_rd hinv rfl⟩
  · obtain ⟨⟨_, _, sp, _, _, _, _, iwU, r, hargs, _, hinvU, hret, _, hcase⟩,
      sb2, soff2, w, mb, _, hhd, hw, heff, hmb, _⟩ := hpo
    simp only [ifUpdArgs, List.head?_cons, Option.some.injEq] at hhd
    rw [← hhd] at hw
    have hw' : w = ctx.iw := InflateStateInv.wit_eq hw hinv
    subst hw'
    simp only [ifUpdArgs, List.cons.injEq] at hargs
    obtain ⟨hs1, _⟩ := hargs
    rw [← hs1] at hinvU
    have hiwU : iwU = ctx.iw := InflateStateInv.wit_eq hinvU hinv
    subst hiwU
    obtain ⟨mb, heff, hmb⟩ := ifuw_coarse heff hmb
    have hsbne : ¬ mb ctx.sb := fun h => ctx.hsb_not_own (hmb _ h)
    obtain ⟨sblk, hsbk, _⟩ := hc.strm_bounds
    obtain ⟨_, _, hun, _, _, _⟩ := id heff
    have hsbeq : m'.blocks ctx.sb = s.mem.blocks ctx.sb :=
      hun _ (by rw [hsbk]; rfl) (fun ⟨_, hr, _⟩ => by cases hr) hsbne id
    refine ⟨hsbeq, StBlockMeta.of_localEffect hc.base.st_meta heff id, ?_⟩
    injection hret with _ hr0
    subst hr0
    rcases hcase with ⟨_, iw', hst, _, hinv', _⟩ | ⟨h1, _⟩
    · rw [← hs1] at hinv'
      exact if_total_rd hinv' hst
    · exact absurd h1 (by decide)

/-- Remaining epilogue after the totals: statements 31..34 from the tail state. -/
def ifLeaveRest : List AnnStmt :=
  (ifLeaveAnn.drop 7).take 2 ++
    [ .ifStmt ifRetAdjC (.expr (.assign .eq (.var "ret") (.paren (.unary .neg (.lit 5))))) none,
      .returnStmt (some (.var "ret")) ]

/-- The epilogue after `RESTORE()` with the strengthened leave facts (`IfLeaveFacts`, for the
restored flat state). -/
def IfLeaveTailG (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv)
    (R : Val → Mem → OSState → Prop) : Prop :=
  ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s → IfRestored ctx rv s.mem →
    InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw →
    IfGhost ctx rv sf → IfMsgOk ctx s.mem → IfRetOk ctx rv →
    (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD →
      ctx.bits0 = 0 → rv.have_ < ctx.availIn0) →
    IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      (ifLeaveK R) s (ifLeaveAnn.drop 1)

/-- `IfLeaveTail` from its segments: statement 25 (`vc_leave_s25`) and 26..30 (`vc_leave_totals`)
are proved; the inputs are the G26 / G27 leave-state facts (`hwin`, `htot`), the `Z_MEM_ERROR`
post (`hmem`) and the rest of the epilogue (`hrest`, statements 31..34, cf. `vc_leave_ret`). -/

theorem if_leave_tail_of {ctx : IfCtx} {strict : Bool} {R : Val → Mem → OSState → Prop}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hwin : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s → IfRestored ctx rv s.mem →
      IfLeaveWin ctx rv (restoreFields rv sf) s.mem)
    (htot : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      (∃ ti, Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 ti)) ∧
      (∃ to_, Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 to_)))
    (hmem : ∀ s rv sf sv (r : BitVec 32) m' os' m3, IfCore ctx rv (restoreFields rv sf) sv s →
      IfWinCond ctx rv (restoreFields rv sf) →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 → MemMutRange m' m3 ctx.iw.stBid 8 (8 + 4) →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16210 →
      R (.int .i32 (BitVec.ofInt 32 (-((4 : Nat) : Int)))) ({ s with mem := m3, os := os' } : SymState).exitFn os')
    (hrest : ∀ s rv sf sv m' os' mF, IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      ((m' = s.mem ∧ os' = s.os ∧ ¬ IfWinCond ctx rv (restoreFields rv sf)) ∨
        (IfWinCond ctx rv (restoreFields rv sf) ∧
          FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')) →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
        (ifLeaveK R) { regs := mkIfRegs ctx (tailRegs rv), stack := ctx.stkEnv, mem := mF, os := os' }
        ifLeaveRest) :
    IfLeaveTail ctx strict (ctx.contracts strict) R := by
  intro s rv sf sv hc hr hinv _ _ hret _
  rw [ifLeaveAnn_segs]
  have hregs := hc.regs_eq
  have hstk := hc.stack_eq
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hstk hr hinv
  subst hregs hstk
  show vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) _ _
    (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  refine vc_leave_s25 hbud hc hr hinv (hwin _ _ _ _ hc hr)
    (fun r m' os' hcnd hpo hr0 m3 hmut hrd => hmem _ _ _ _ r m' os' m3 hc hcnd hpo hr0 hmut hrd)
    (fun m' os' h25 => ?_)
  try dsimp only
  change vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) _ _
    ([ .expr (.assign .subEq (.var "in") (.arrow (.var "strm") "avail_in")),
        .expr (.assign .subEq (.var "out") (.arrow (.var "strm") "avail_out")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_in") (.var "in")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_out") (.var "out")),
        .expr (.assign .addEq (.arrow (.var "state") "total") (.var "out")) ] ++ ifLeaveRest)
  obtain ⟨hsbeq, hmeta', tt, htt⟩ := if_after25 hc hinv h25
  obtain ⟨⟨ti, hti⟩, ⟨to_, hto⟩⟩ := htot _ _ _ _ hc
  have hsb' : IfStrmBlk ctx m' := by
    obtain ⟨sblk, hsb, rest⟩ := hc.strm_bounds
    exact ⟨sblk, hsbeq.trans hsb, rest⟩
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl)
    (J := fun s' => vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv
      (.int .i32) (ifLeaveK R) s' ifLeaveRest) ?_ (fun s' h => h)
  refine vc_leave_totals (rv := rv) (ti := ti) (to_ := to_) (tt := tt) rfl hsb' hmeta'
    (by rw [readVal_of_blocks_eq hsbeq]; exact hr.2.2.2)
    (by rw [readVal_of_blocks_eq hsbeq]; exact hr.2.1)
    (by rw [readVal_of_blocks_eq hsbeq]; exact hti)
    (by rw [readVal_of_blocks_eq hsbeq]; exact hto) htt
    (by rw [hc.in_eq]; exact hc.in_buf.1) (by rw [hc.in_eq]; exact hc.in_lt) hc.left_le
    (Nat.lt_of_le_of_lt hc.out_le hc.out_lt) (fun mF hch _ _ _ => ?_)
  exact hrest _ _ _ _ m' os' mF hc hret h25 hch

/-- Statements 31..34 from a spec of 31..32 (`UPDATE_CHECK`, `strm->data_type = …`: `hmid`, a
memory postcondition `Q`; registers unchanged) and the final post obligation `hpost`. -/
theorem if_leave_rest_of {ctx : IfCtx} {strict : Bool} {R : Val → Mem → OSState → Prop}
    {rv : IfRegs} {s : SymState} {r : BitVec 32} {Q : Mem → Prop}
    (hregs : s.regs = mkIfRegs ctx rv) (hret : rv.ret = .int .i32 r)
    (hin32 : rv.in_ < 2 ^ 32) (hout32 : rv.out < 2 ^ 32)
    (hmid : ∀ J : SymState → Prop, (∀ m', Q m' → J { s with mem := m' }) →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
        { ifLeaveK R with normal := J } s ((ifLeaveAnn.drop 7).take 2))
    (hpost : ∀ m' (r' : BitVec 32), Q m' → (IfBufErr ctx rv r → r'.toInt = -5) →
      (¬ IfBufErr ctx rv r → r' = r) → R (.int .i32 r') ({ s with mem := m' } : SymState).exitFn s.os) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
      (ifLeaveK R) s ifLeaveRest := by
  unfold ifLeaveRest
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl)
    (J := fun s' => ∃ m', Q m' ∧ s' = { s with mem := m' }) (hmid _ (fun m' hq => ⟨m', hq, rfl⟩)) ?_
  rintro s' ⟨m', hq, rfl⟩
  exact vc_leave_ret (s := { s with mem := m' }) hregs hret hin32 hout32
    (fun r' h1 h2 => hpost m' r' hq h1 h2)

theorem if_leave_tail_ofG {ctx : IfCtx} {strict : Bool} {R : Val → Mem → OSState → Prop}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hro0 : ∀ s rv sf sv, IfCore ctx rv sf sv s → ctx.availOut0 = 0 →
      Readable ctx.mIn ctx.nextOut0 0 → Readable s.mem ctx.nextOut0 0)
    (hmem : ∀ s rv sf sv (r : BitVec 32) m' os' m3, IfCore ctx rv (restoreFields rv sf) sv s →
      IfWinCond ctx rv (restoreFields rv sf) →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 → MemMutRange m' m3 ctx.iw.stBid 8 (8 + 4) →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16210 →
      R (.int .i32 (BitVec.ofInt 32 (-((4 : Nat) : Int)))) ({ s with mem := m3, os := os' } : SymState).exitFn os')
    (hrest : ∀ s rv sf sv m' os' mF, IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      ((m' = s.mem ∧ os' = s.os ∧ ¬ IfWinCond ctx rv (restoreFields rv sf)) ∨
        (IfWinCond ctx rv (restoreFields rv sf) ∧
          FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')) →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
        (ifLeaveK R) { regs := mkIfRegs ctx (tailRegs rv), stack := ctx.stkEnv, mem := mF, os := os' }
        ifLeaveRest) :
    IfLeaveTailG ctx strict (ctx.contracts strict) R := by
  intro s rv sf sv hc hr hinv _ hmsg hret hhd1 hlf
  have hwin : IfLeaveWin ctx rv (restoreFields rv sf) s.mem := by
    refine ⟨hlf.1.1, fun hA hws => ?_⟩
    have hw0 : ctx.wsize0 ≠ 0 := by
      rw [← hlf.2.1]; intro h; exact hws (BitVec.eq_of_toNat_eq h)
    rcases ctx.hout0 hA _ ctx.hwsize0 with h | h
    · exact absurd h hw0
    · exact hro0 _ _ _ _ hc hA h
  rw [ifLeaveAnn_segs]
  have hregs := hc.regs_eq
  have hstk := hc.stack_eq
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hstk hr hinv
  subst hregs hstk
  show vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) _ _
    (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  refine vc_leave_s25 hbud hc hr hinv hwin
    (fun r m' os' hcnd hpo hr0 m3 hmut hrd => hmem _ _ _ _ r m' os' m3 hc hcnd hinv hmsg hr hlf hpo hr0 hmut hrd)
    (fun m' os' h25 => ?_)
  try dsimp only
  change vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) _ _
    ([ .expr (.assign .subEq (.var "in") (.arrow (.var "strm") "avail_in")),
        .expr (.assign .subEq (.var "out") (.arrow (.var "strm") "avail_out")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_in") (.var "in")),
        .expr (.assign .addEq (.arrow (.var "strm") "total_out") (.var "out")),
        .expr (.assign .addEq (.arrow (.var "state") "total") (.var "out")) ] ++ ifLeaveRest)
  obtain ⟨hsbeq, hmeta', tt, htt⟩ := if_after25 hc hinv h25
  obtain ⟨⟨ti, hti⟩, ⟨to_, hto⟩, _⟩ := hlf.2.2
  have hsb' : IfStrmBlk ctx m' := by
    obtain ⟨sblk, hsb, rest⟩ := hc.strm_bounds
    exact ⟨sblk, hsbeq.trans hsb, rest⟩
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl)
    (J := fun s' => vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv
      (.int .i32) (ifLeaveK R) s' ifLeaveRest) ?_ (fun s' h => h)
  refine vc_leave_totals (rv := rv) (ti := ti) (to_ := to_) (tt := tt) rfl hsb' hmeta'
    (by rw [readVal_of_blocks_eq hsbeq]; exact hr.2.2.2)
    (by rw [readVal_of_blocks_eq hsbeq]; exact hr.2.1)
    (by rw [readVal_of_blocks_eq hsbeq]; exact hti)
    (by rw [readVal_of_blocks_eq hsbeq]; exact hto) htt
    (by rw [hc.in_eq]; exact hc.in_buf.1) (by rw [hc.in_eq]; exact hc.in_lt) hc.left_le
    (Nat.lt_of_le_of_lt hc.out_le hc.out_lt) (fun mF hch hr1 hr2 hr3 => ?_)
  exact hrest _ _ _ _ m' os' mF hc hret hinv hmsg hr hlf hhd1 h25 hch ⟨_, hr1⟩ ⟨_, hr2⟩ ⟨_, hr3⟩

/-- `RESTORE()` from the strengthened leave post (totals carried through `IfRestoreFrame`). -/
theorem if_leave_of_tailG {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {R : Val → Mem → OSState → Prop}
    (htail : IfLeaveTailG ctx strict contracts R) :
    ∀ s, IfLeavePostG ctx s →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) (ifLeaveK R) s ifLeaveAnn := by
  intro s ⟨rv, sf, sv, hc, hinv, hg, hmsg, hret, hr1, hlf⟩
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) _ _
    (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  have hshape := ctx.ptrShapes
  refine vc_restore_inv hc (hc.out_buf.shape hshape) (hc.in_buf.shape hshape) hinv
    (fun s' hc' _ _ _ hrest hinv' hfr => htail s' rv sf sv hc' hrest hinv' hg (hmsg.of_restore hc hfr)
      hret hr1 ⟨⟨hlf.1.1, hlf.1.2.1.of_oth (fun h => h) (fun b _ h1 h2 => hfr.others b h1 h2),
        hlf.1.2.2.1.of_oth hc (hfr.strm_hi "msg" _ (by zlib_schema_field_tac) (by decide))
          (fun b _ h1 h2 => hfr.others b h1 h2), hlf.1.2.2.2⟩, hlf.2.1, ?_⟩)
  obtain ⟨⟨ti, hti⟩, ⟨to_, hto⟩, hac⟩ := hlf.2.2
  have eA : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "adler" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "adler" :=
    hfr.strm_hi "adler" _ (by zlib_schema_field_tac) (by decide)
  have eD : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "data_type" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "data_type" :=
    hfr.strm_hi "data_type" _ (by zlib_schema_field_tac) (by decide)
  have eI : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "total_in" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "total_in" := hfr.strm_tin
  have eO : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "total_out" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "total_out" :=
    hfr.strm_hi "total_out" _ (by zlib_schema_field_tac) (by decide)
  have hac' : IfAccOk ctx s'.mem := fun h0 => by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc0⟩, ⟨d, hd⟩⟩ := hac h0
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
    · unfold readNatField? at ha ⊢; rw [eI]; exact ha
    · unfold readNatField? at hb ⊢; rw [eO]; exact hb
    · unfold readNatField? at hc0 ⊢; rw [eA]; exact hc0
    · unfold readIntField? at hd ⊢; rw [eD]; exact hd
  have e16 : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "total_in" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "total_in" := hfr.strm_tin
  have e40 : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "total_out" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "total_out" :=
    hfr.strm_hi "total_out" _ (by zlib_schema_field_tac) (by decide)
  rw [readField?_strm_eq (ctx := ctx) (fld := "total_in"), readField?_strm_eq (ctx := ctx) (fld := "total_in")] at e16
  rw [readField?_strm_eq (ctx := ctx) (fld := "total_out"), readField?_strm_eq (ctx := ctx) (fld := "total_out")] at e40
  exact ⟨⟨ti, by rw [show ((16 : Nat) : Int) = (16 : Nat) from rfl]; exact e16.trans hti⟩,
    ⟨to_, e40.trans hto⟩, hac'⟩

/-- **The epilogue** from the strengthened leave post (`hepi` of `if_main_tail`), with the open
inputs `hro0` (G28), `hmem` (post of the `Z_MEM_ERROR` return) and `hrest` (statements 31..34). -/
theorem if_epilogue {ctx : IfCtx} {strict : Bool} {R : Val → Mem → OSState → Prop}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hro0 : ∀ s rv sf sv, IfCore ctx rv sf sv s → ctx.availOut0 = 0 →
      Readable ctx.mIn ctx.nextOut0 0 → Readable s.mem ctx.nextOut0 0)
    (hmem : ∀ s rv sf sv (r : BitVec 32) m' os' m3, IfCore ctx rv (restoreFields rv sf) sv s →
      IfWinCond ctx rv (restoreFields rv sf) →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 → MemMutRange m' m3 ctx.iw.stBid 8 (8 + 4) →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16210 →
      R (.int .i32 (BitVec.ofInt 32 (-((4 : Nat) : Int)))) ({ s with mem := m3, os := os' } : SymState).exitFn os')
    (hrest : ∀ s rv sf sv m' os' mF, IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      ((m' = s.mem ∧ os' = s.os ∧ ¬ IfWinCond ctx rv (restoreFields rv sf)) ∨
        (IfWinCond ctx rv (restoreFields rv sf) ∧
          FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')) →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
        (ifLeaveK R) { regs := mkIfRegs ctx (tailRegs rv), stack := ctx.stkEnv, mem := mF, os := os' }
        ifLeaveRest) :
    ∀ s, IfLeavePostG ctx s →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
        (ifLeaveK R) s ifLeaveAnn :=
  if_leave_of_tailG (if_leave_tail_ofG hbud hro0 hmem hrest)

/-- `hro0` of `if_epilogue` from `IfFrame`, except for an output pointer into a caller header
block (G28: `IfFrame` does not record the metadata of the `gz_header` blocks). -/
theorem if_ro0_of {ctx : IfCtx}
    (hhb : ∀ s rv sf sv, IfCore ctx rv sf sv s → ∀ b, IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b →
      PreservesBlockMeta ctx.mIn s.mem b) :
    ∀ s rv sf sv, IfCore ctx rv sf sv s → ctx.availOut0 = 0 →
      Readable ctx.mIn ctx.nextOut0 0 → Readable s.mem ctx.nextOut0 0 := by
  intro s rv sf sv hc hA hrd
  obtain ⟨b, off, blk, hp, hb, hin, _⟩ := hrd
  have hmeta : ∃ blk', s.mem.blocks b = some blk' ∧ blk'.size = blk.size := by
    by_cases hmw : ctx.MayWrite b
    · rcases hmw with rfl | hown | ⟨hpos, _⟩ | hstk | hhd
      · obtain ⟨blk', hb', hsz, _⟩ := hc.frame.sb_range.1 blk hb
        exact ⟨blk', hb', hsz⟩
      · simp only [InflateWitness.ownedList, List.mem_cons] at hown
        rcases hown with rfl | hw
        · obtain ⟨blk', hb', hsz, _⟩ := hc.frame.st_meta blk hb
          exact ⟨blk', hb', hsz⟩
        · cases hwin : ctx.iw.win? with
          | none => rw [hwin] at hw; cases hw
          | some wb =>
            rw [hwin] at hw
            simp only [Option.toList, List.mem_cons, List.not_mem_nil, or_false] at hw
            subst hw
            exact ⟨blk, (hc.base.win_blk _ hwin).2.trans hb, rfl⟩
      · omega
      · exact absurd hstk (ctx.not_stk_of_mIn (by rw [hb]; rfl))
      · obtain ⟨blk', hb', hsz, _⟩ := hhb s rv sf sv hc b hhd blk hb
        exact ⟨blk', hb', hsz⟩
    · exact ⟨blk, (hc.frame.pres_other b (by rw [hb]; rfl) hmw).trans hb, rfl⟩
  obtain ⟨blk', hb', hsz⟩ := hmeta
  refine ⟨b, off, blk', hp, hb', ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [inBounds_iff] at hin ⊢; rw [hsz]; exact hin

end Zlib.Proof.InflateMain
