import Zlib.Proof.Inflate.Main.Tbl.Cl

/-!
# `Zlib.Proof.InflateMainTblZero` — LENLENS: the zero-fill loop (item 105)

`while (state->have < 19) state->lens[order[state->have++]] = 0;` (`tl_vc_zero_loop`).  Inside
this loop `have` exceeds `ncode`, so the mode-16197 clause of `InflateStateInv` does not hold; the
loop invariant `tlZeroInv` therefore keeps only `IfCore` (with the entry registers / fields up to
`have`), the write footprint `state[156, 1384)` since the loop entry, and the `lens[order[j]] ≤ 7`
facts.  At the exit all of `lens[0..18]` are `≤ 7` (`order` is a permutation).
Also: `tl_stateAt_unique` (the flat state table is determined by memory).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_val_int_inj {k : IntKind} {a b : BitVec k.bits} (h : Val.int k a = Val.int k b) :
    a = b := by
  injection h

theorem tl_stateAt_unique {ctx : IfCtx} {m : Mem} {sf sf' : IfFields}
    (h : IfStateAt ctx m sf) (h' : IfStateAt ctx m sf') : sf = sf' := by
  have e : ∀ x ∈ ifFieldTable, x.2.2.2 sf = x.2.2.2 sf' := fun x hx =>
    Option.some.inj ((h x hx).symm.trans (h' x hx))
  simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34⟩ := e
  cases sf; cases sf'
  dsimp only at *
  congr 1 <;> first
    | assumption
    | exact tl_val_int_inj (k := .u32) (by assumption)
    | exact tl_val_int_inj (k := .i32) (by assumption)
    | exact tl_val_int_inj (k := .u64) (by assumption)

theorem tl_order_surj : ∀ i < 19, ∃ j < 19, inflateOrder[j]?.getD 0 = i := by decide

/-! ## Annotated loop -/

def tlZeroCond : CExpr := .binary .lt (.arrow (.var "state") "have") (.lit 19)

/-- Loop invariant of the zero-fill loop (relative to the loop-entry state `s0`). -/
def tlZeroInv (ctx : IfCtx) (strict : Bool) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (x : BitVec 32), IfCore ctx rv sf sv s0 ∧ IfCore ctx rv { sf with shave := x } sv s1 ∧
    sf.shave.toNat ≤ x.toNat ∧ x.toNat ≤ 19 ∧
    MemMutRange s0.mem s1.mem ctx.iw.stBid 156 1384 ∧
    (∀ j < x.toNat, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s1.mem ctx.iw.stBid
        (Int64.ofNat (168 + 2 * inflateOrder[j]?.getD 0)) (.int .u16) = some (.int .u16 v) ∧
      v.toNat ≤ 7) ∧
    (strict = true → n = 19 - x.toNat)

noncomputable def tlZeroLoop (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .whileLoop tlZeroCond (tlLensOrderAnn (.lit 0)) (tlZeroInv ctx strict) (tlShaveMeas ctx)

theorem tl_erase_zeroLoop (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 105).take 1 = [(tlZeroLoop ctx strict).erase] := rfl

/-- Loop condition `state->have < 19`. -/
theorem tl_vc_have_lt_19 {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {Kt Kf : SymState → Prop}
    (hc : IfCore ctx rv sf sv s)
    (hT : sf.shave.toNat < 19 → Kt s) (hF : ¬ sf.shave.toNat < 19 → Kf s) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] tlZeroCond fun vc _ s2 _ _ =>
        vcBranch vc (Kt s2) (Kf s2) := by
  have r14 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((156 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.shave) :=
    hc.state_at (156, 4, .int .u32, fun sf => .int .u32 sf.shave) (by simp [ifFieldTable])
  rcases s with ⟨regs, stk, m, os⟩
  unfold tlZeroCond
  rw [vcExprR_binary_mk]
  refine if_read_state_u32 hc (if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_lt_u32_i32]
  refine ⟨trivial, ?_⟩
  have h19 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 19).toInt).toNat = 19 := rfl
  erw [h19]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => hT ?_, fun heq => hF ?_⟩
  · refine Classical.byContradiction fun hcon => ?_
    apply hne; simp [Sem.cmpOrd]; intro h; exact absurd (by exact_mod_cast h) hcon
  · intro hlt
    apply heq; simp [Sem.cmpOrd]; exact ⟨by exact_mod_cast hlt, by decide⟩

/-- The zero-fill loop (item 105), entered with `have ≥ ncode` from LENLENS. -/
theorem tl_vc_zero_loop {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16197)
    (hge : ¬ sf.shave.toNat < sf.ncode.toNat)
    (hk : ∀ (sv' : IfStkVals) (x : BitVec 32) s', IfCore ctx rv sf sv' s →
      IfCore ctx rv { sf with shave := x } sv' s' → x.toNat = 19 →
      MemMutRange s.mem s'.mem ctx.iw.stBid 156 1384 →
      (∀ i < 19, ∃ v : BitVec 16,
        Sem.readVal ctx.prog.tags s'.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
          some (.int .u16 v) ∧ v.toNat ≤ 7) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlZeroLoop ctx strict) := by
  have hc := hh.core
  obtain ⟨hnc19, hshnc, _, _, _, _⟩ := tl_lenlens_facts hh hmode
  have hmd0 : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16197 := by rw [hc.readNat_mode, hmode]
  obtain ⟨nc0, nl0, nd0, h0, e1, _, _, e4, _, _, _, _, _, _, hlens0⟩ :=
    (tlModeCl_of_inv hh.inv 16197 hmd0).1 rfl
  rw [IfStateAt.readNat_u32 hc.state_at (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at e4
  injection e4 with e4
  subst e4
  have hstb0 := hc.st_blk8328
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlZeroLoop
  rw [vcStmtGen_whileLoop_mk]
  have hsf_eq : { sf with shave := sf.shave } = sf := rfl
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · have hc' : IfCore ctx rv { sf with shave := sf.shave } sv _ := hc
    cases strict
    · exact ⟨rv, sf, sv, sf.shave, hc, hc', Nat.le_refl _, by omega, MemMutRange.refl _ _ _ _,
        hlens0, fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, sf.shave, hc, hc', Nat.le_refl _, by omega, MemMutRange.refl _ _ _ _,
        hlens0, fun _ => tlShaveMeas_eq hc⟩
  · have hinv' : tlZeroInv ctx strict ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ n s1 := by
      cases strict
      · obtain ⟨rfl, h⟩ := hinv; exact h
      · exact hinv
    obtain ⟨rv1, sf1, sv1, x, hc0, hc1, hx0, hx19, hmut1, hl1, hn1⟩ := hinv'
    have hrv : rv1 = rv := IfCore.regs_unique hc0 hc
    subst hrv
    have hsf : sf1 = sf := tl_stateAt_unique hc0.state_at hc.state_at
    subst hsf
    refine tl_vc_have_lt_19 hc1 (fun hlt => ?_) (fun hge' => ?_)
    · -- body: `state->lens[order[state->have++]] = 0;`
      have hlt' : x.toNat < 19 := hlt
      refine tl_vc_lens_order_assign (ik := .i32) (bw := BitVec.ofInt IntKind.i32.bits 0) hc1 hlt
        (fun s3 K mv mh _ _ hK => by rcases s3 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
        (fun o s3 mA ho hoeq hc3 hos3 hr3 hst3 hmutA hmutB hrd3 => ?_)
      have hc3' : IfCore ctx rv1 { sf1 with shave := BitVec.ofNat 32 (x.toNat + 1) } sv1 s3 := hc3
      have hstb1 : ∃ blk, s1.mem.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := hc1.st_blk8328
      obtain ⟨stblkA, hstbA⟩ : ∃ blk, mA.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := by
        obtain ⟨b1, hb1, hsz1⟩ := hstb1
        obtain ⟨bA, hbA, ⟨ms, _⟩, _⟩ := hmutA.2.2 b1 hb1
        exact ⟨bA, hbA, by rw [ms]; exact hsz1⟩
      have hsucc := tl_bv_succ_toNat x hlt'
      have hmut3 : MemMutRange m s3.mem ctx.iw.stBid 156 1384 :=
        hmut1.trans ((hmutA.widen (Nat.le_refl _) (by omega)).trans (hmutB.widen (by omega) (by omega)))
      have hl3 : ∀ j < (BitVec.ofNat 32 (x.toNat + 1)).toNat, ∃ v : BitVec 16,
          Sem.readVal ctx.prog.tags s3.mem ctx.iw.stBid
            (Int64.ofNat (168 + 2 * inflateOrder[j]?.getD 0)) (.int .u16) = some (.int .u16 v) ∧
          v.toNat ≤ 7 := by
        rw [hsucc]
        intro j hj
        have hoo : o = inflateOrder[x.toNat]?.getD 0 := by rw [hoeq]; exact tl_ordIdx_eq _ hlt
        by_cases hjx : j = x.toNat
        · subst hjx; rw [← hoo]; exact ⟨_, hrd3, by decide⟩
        · have hj' : j < x.toNat := by omega
          obtain ⟨w, hw, hwb⟩ := hl1 j hj'
          have hoj := inflateOrder_getD_le j
          have hne : inflateOrder[j]?.getD 0 ≠ o := by
            rw [hoo]; intro he; exact hjx (tl_order_inj j (by omega) x.toNat (by omega) he)
          refine ⟨w, ?_, hwb⟩
          rw [tl_st_readVal_disj' ⟨stblkA, hstbA⟩ hmutB _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
            (by rw [sizeofTy_int]; change _ + 2 ≤ _ ∨ _; omega)]
          rw [tl_st_readVal_disj' hstb1 hmutA _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
            (Or.inr (by omega))]
          exact hw
      have hmeas3 := tlShaveMeas_eq hc3
      have hinv3 : ∀ n', (strict = true → n' = tlShaveMeas ctx s3) →
          tlZeroInv ctx strict ⟨mkIfRegs ctx rv1, ctx.stkEnv, m, os⟩ n' s3 := fun n' hn' =>
        ⟨rv1, sf1, sv1, BitVec.ofNat 32 (x.toNat + 1), hc0, hc3', by rw [hsucc]; omega,
          by rw [hsucc]; omega, hmut3, hl3, fun hs => (hn' hs).trans hmeas3⟩
      cases strict
      · exact hinv3 0 (fun h => Bool.noConfusion h)
      · refine ⟨?_, hinv3 _ (fun _ => rfl)⟩
        rw [hmeas3, hn1 rfl]; dsimp only; rw [hsucc]; omega
    · -- exit: `have == 19`
      have hx : x.toNat = 19 := by dsimp only at hge'; omega
      refine hk sv1 x s1 hc0 hc1 hx hmut1 (fun i hi => ?_)
      obtain ⟨j, hj, hji⟩ := tl_order_surj i hi
      rw [← hji]; exact hl1 j (by omega)

end Zlib.Proof.InflateMain.Tbl
