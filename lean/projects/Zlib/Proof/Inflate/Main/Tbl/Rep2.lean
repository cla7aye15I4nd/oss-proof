import Zlib.Proof.Inflate.Main.Tbl.Rep1
import Zlib.Proof.Infback.Modes.Table.Table30

/-!
# `Zlib.Proof.InflateMainTblRep2` — CODELENS repeat arms: `while (copy--) state->lens[state->have++] = (unsigned short)len;`

`tl_vc_fill`: the fill loop from the shared head in CODELENS with `copy = c ≥ 1`, `len = L ≤ 15`,
`have + c ≤ nlen + ndist`; every iteration re-establishes the head (`tl_lens_step_head`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

theorem tl_bv_succ32 (x : BitVec 32) (hx : x.toNat + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 (x.toNat + 1)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

def tlFillCond : CExpr := .incDec .postDec (.var "copy")
def tlFillBody : AnnStmt := tlLensHaveA (.cast (.int .u16) (.var "len"))

def tlCopyMeas (s : SymState) : Nat :=
  match s.regs.lookup "copy" with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

def tlFillInv (ctx : IfCtx) (strict : Bool) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (rv0 : IfRegs) (sf0 : IfFields) (sv0 : IfStkVals) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals)
    (c L : Nat), IfCore ctx rv0 sf0 sv0 s0 ∧ IfHead ctx rv sf sv s1 ∧ sf.mode.toNat = 16198 ∧
    rv.copy = .int .u32 (BitVec.ofNat 32 c) ∧ rv.len = .int .u32 (BitVec.ofNat 32 L) ∧ L ≤ 15 ∧
    sf.shave.toNat + c ≤ sf.nlen.toNat + sf.ndist.toNat ∧ sf0.shave.toNat < sf.shave.toNat + c ∧
    ifMeas ctx s1 ≤ ifMeas ctx s0 ∧ (strict = true → n = c)

def tlFillLoop (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .whileLoop tlFillCond tlFillBody (tlFillInv ctx strict) tlCopyMeas

theorem tlCopyMeas_eq {ctx : IfCtx} {rv : IfRegs} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {c : Nat} (hr : r = mkIfRegs ctx rv) (h : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc : c < 2 ^ 32) :
    tlCopyMeas ⟨r, stk, m, os⟩ = c := by
  subst hr
  have hlu : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  simp only [tlCopyMeas, hlu, h]
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hc)

theorem tl_vc_fill {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {c L : Nat}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16198)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc1 : 1 ≤ c)
    (hlen : rv.len = .int .u32 (BitVec.ofNat 32 L)) (hL : L ≤ 15)
    (hle : sf.shave.toNat + c ≤ sf.nlen.toNat + sf.ndist.toNat)
    (hk : ∀ rv' sf' sv' s', TlCdlHead ctx rv' sf' sv' s' → sf.shave.toNat < sf'.shave.toNat →
      ifMeas ctx s' ≤ ifMeas ctx s → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlFillLoop ctx strict) := by
  have hc := hh.core
  obtain ⟨_, b2, _, b4, _, _, _, _⟩ := tl_cdl_facts hh hmode
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlFillLoop
  rw [vcStmtGen_whileLoop_mk]
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · cases strict
    · exact ⟨rv, sf, sv, rv, sf, sv, c, L, hc, hh, hmode, hcopy, hlen, hL, hle, by omega, Nat.le_refl _,
        fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, rv, sf, sv, c, L, hc, hh, hmode, hcopy, hlen, hL, hle, by omega, Nat.le_refl _,
        fun _ => tlCopyMeas_eq rfl hcopy (by omega)⟩
  have hinv' : tlFillInv ctx strict ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ n s1 := by
    cases strict
    · obtain ⟨rfl, h⟩ := hinv; exact h
    · exact hinv
  obtain ⟨rv0, sf0, sv0, rv1, sf1, sv1, c1, L1, hc0, hh1, hm1, hcp1, hln1, hL1, hle1, hH1, hme1, hn1⟩ := hinv'
  have hsf0 : sf = sf0 := tl_stateAt_unique hc.state_at hc0.state_at
  subst hsf0
  have hrv0 : rv = rv0 := IfCore.regs_unique hc hc0
  subst hrv0
  have hc1' := hh1.core
  obtain ⟨_, b2', _, b4', _, _, _, _⟩ := tl_cdl_facts hh1 hm1
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  have hregs1 : regs1 = mkIfRegs ctx rv1 := hc1'.regs_eq
  have hstk1 : stk1 = ctx.stkEnv := hc1'.stack_eq
  subst hregs1 hstk1
  unfold tlFillCond
  rw [vcExprR_incDec_var_mk]
  have hlu1 : (mkIfRegs ctx rv1).lookup "copy" = some (rv1.copy, .int .u32) := rfl
  rw [hlu1, vcIncDecVarCont_some, hcp1]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bvn hbvn => ?_⟩
  subst hbvn
  try dsimp only
  unfold vcBranch vcTruthy
  try dsimp only
  have hc32 : c1 < 2 ^ 32 := by omega
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  rotate_left
  · -- loop exit: `copy == 0`
    have hc0 : c1 = 0 := by
      have h0 := congrArg BitVec.toNat (Classical.byContradiction heq)
      simp only [BitVec.toNat_ofNat] at h0
      rw [Nat.mod_eq_of_lt hc32] at h0
      exact h0
    let rv2 : IfRegs := { rv1 with copy := .int .u32 (BitVec.ofNat IntKind.u32.bits c1 +
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt) }
    have hc2 := hc1'.with_regs rv2 hc1'.ret_ty hc1'.len_ty hc1'.from_ty (Or.inl ⟨_, rfl⟩) hc1'.bits_le
      hc1'.hold_lt hc1'.in_eq hc1'.left_le hc1'.out_le hc1'.in_buf hc1'.out_buf
    have hh2 := tl_head_regs hh1 (by rw [hm1]; decide) hc2 (fun _ _ => rfl) rfl rfl (Nat.le_refl _) rfl
    refine hk _ _ _ _ ⟨hh2, hm1⟩ (by omega) ?_
    have e := hc2.ifMeas_eq'
    rw [hc1'.ifMeas_eq'] at hme1
    dsimp only at e
    show ifMeas ctx ⟨mkIfRegs ctx rv2, ctx.stkEnv, m1, os1⟩ ≤ _
    rw [e]; exact hme1
  have hc1pos : 1 ≤ c1 := by
    refine Nat.pos_of_ne_zero fun hz => hne ?_
    subst hz; rfl
  have hdec : (BitVec.ofNat IntKind.u32.bits c1 +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt) =
      BitVec.ofNat IntKind.u32.bits (c1 - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1' : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
    change (BitVec.ofNat 32 c1 + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat =
      (BitVec.ofNat 32 (c1 - 1)).toNat
    rw [BitVec.toNat_add, hm1', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
    have hsum : c1 + (2 ^ 32 - 1) = (c1 - 1) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  erw [hdec]
  let rv2 : IfRegs := { rv1 with copy := .int .u32 (BitVec.ofNat IntKind.u32.bits (c1 - 1)) }
  have hset : (mkIfRegs ctx rv1).set "copy" (.int .u32 (BitVec.ofNat IntKind.u32.bits (c1 - 1))) (.int .u32) =
      mkIfRegs ctx rv2 := rfl
  rw [hset]
  have hc2 : IfCore ctx rv2 sf1 sv1 { regs := mkIfRegs ctx rv2, stack := ctx.stkEnv, mem := m1, os := os1 } :=
    hc1'.with_regs rv2 hc1'.ret_ty hc1'.len_ty hc1'.from_ty (Or.inl ⟨_, rfl⟩) hc1'.bits_le
      hc1'.hold_lt hc1'.in_eq hc1'.left_le hc1'.out_le hc1'.in_buf hc1'.out_buf
  have hh2 := tl_head_regs hh1 (by rw [hm1]; decide) hc2 (fun _ _ => rfl) rfl rfl (Nat.le_refl _) rfl
  unfold tlFillBody
  refine tl_vc_lens_have_assign (ik := .u16)
    (bw := BitVec.ofInt IntKind.u16.bits (((BitVec.ofNat 32 L1).toNat : Nat) : Int)) hc2 (by omega)
    (fun s3 hc3 K mv mh hmv _ hK => ?_) (fun s' mA hc' hos hmA hmB hrd => ?_)
  · rcases s3 with ⟨r3, st3, m3, o3⟩
    have hr3 : r3 = mkIfRegs ctx rv2 := hc3.regs_eq
    subst hr3
    rw [vcExprR_cast_mk, vcExprR_var_mk]
    have hlul : (mkIfRegs ctx rv2).lookup "len" =
        some (.int .u32 (BitVec.ofNat 32 L1), .int .u32) := by
      rw [show (mkIfRegs ctx rv2).lookup "len" = some (rv1.len, .int .u32) from rfl, hln1]
    rw [hlul, vcVarCont_some]
    refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay]
    erw [Zlib.Proof.Infback.ib_cast_u32_u16]
    exact hK
  obtain ⟨hh', hme'⟩ := tl_lens_step_head hh2 hm1 (by omega) hc' hmA hmB hrd
    (Zlib.Proof.Infback.ib_u16_of_len hL1)
  rcases s' with ⟨r', st', m', o'⟩
  have hr' : r' = mkIfRegs ctx rv2 := hc'.regs_eq
  subst hr'
  have hmeq : tlCopyMeas { regs := mkIfRegs ctx rv2, stack := st', mem := m', os := o' } = c1 - 1 :=
    tlCopyMeas_eq rfl rfl (by omega)
  have hme2 : ifMeas ctx ⟨mkIfRegs ctx rv2, st', m', o'⟩ ≤ ifMeas ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ := by
    rw [hme', hc2.ifMeas_eq']; rw [hc1'.ifMeas_eq'] at hme1; exact hme1
  have hInv : ∀ n', (strict = true → n' = c1 - 1) →
      tlFillInv ctx strict ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ n' ⟨mkIfRegs ctx rv2, st', m', o'⟩ :=
    fun n' hn' => ⟨rv, sf, sv0, rv2, _, sv1, c1 - 1, L1, hc0, hh', hm1, rfl, hln1, hL1,
      by dsimp only; rw [tl_bv_succ32 sf1.shave (by omega)]; omega,
      by dsimp only; rw [tl_bv_succ32 sf1.shave (by omega)]; omega, hme2, hn'⟩
  cases strict
  · exact hInv 0 (fun h => Bool.noConfusion h)
  · refine ⟨by rw [hmeq, hn1 rfl]; omega, hInv _ (fun _ => hmeq)⟩

end Zlib.Proof.InflateMain.Tbl
