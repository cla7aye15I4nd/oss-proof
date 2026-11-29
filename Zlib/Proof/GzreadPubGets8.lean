import Zlib.Proof.GzreadPubGets7

/-! # `gzgets` tail, segment 5: `if (left) do { … } while (left && eol == NULL);` and the final part;
continuation `GzrpGetsLoopHyp` (the do-while loop) (`Zlib.Proof.GzreadPubGets8`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- The loop statement (the then-branch of `if (left)`). -/
def gzrpGLoop (LA : LoopAnn) : AnnStmt :=
  match (gzrpGetsTail LA).drop 5 with
  | .ifStmt _ t none :: _ => t
  | _ => .block []

/-- Named: the do-while loop, from a reached state with `left = len - 1 ≠ 0`; its normal exits are reached
states with `j < len` bytes copied (`GzrpGetsMid`), registers `buf = str + j`, the other locals arbitrary. -/
def GzrpGetsLoopHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (b : BlockId) (o : Int64) (bv : BitVec 32) (K : ContPost)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    GzrpGetsBuf m os gw b o bv → 2 ≤ bv.toInt →
    (strict = true → os1.readBudget.isSome = true) →
    K.onReturn = (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv]).onReturn →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    (∀ m2 os2 gw2 j eolV nV leftV, GzrpGetsMid prog gEnv m0 os0 m os gw b o bv m2 os2 gw2 j →
      readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
      K.normal
        { regs := gzrpGRegsF gw.gzBid b o bv eolV nV leftV (Int64.ofNat (o.toInt.toNat + j)),
          stack := [], mem := m2, os := os2 }) →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr K
      { regs := gzrpGRegs5 gw.gzBid b o bv (bv.toInt.toNat - 1), stack := [], mem := m1, os := os1 } (gzrpGLoop LA)

/-- The entry of the loop is a `GzrpGetsMid` state with `j = 0`. -/
theorem gzrp_gets_mid0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {b : BlockId}
    {o : Int64} {bv : BitVec 32}
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1) (hbf : GzrpGetsBuf m os gw b o bv) :
    GzrpGetsMid prog gEnv m0 os0 m os gw b o bv m1 os1 gw1 0 := by
  obtain ⟨hlen, hW, hdE, hdO⟩ := hbf
  obtain ⟨b', o', bm, he, hbm, hbmrw, hin⟩ := hW
  injection he with e1 e2
  subst e1; subst e2
  rw [inBounds_iff] at hin
  have hcl : (Int32.ofBitVec bv).toNatClampNeg = bv.toInt.toNat := rfl
  rw [hcl] at hin
  have hbsome : (m.blocks b).isNone = false := by rw [hbm]; rfl
  have F := St.2.1
  have hbo1 : b ∉ gw1.ownedList := fun hm => by
    rcases Classical.em (b ∈ gw.ownedList) with h | h
    · exact hdO b rfl h
    · have := F.1.2.2.2.2.2.2.2.1 b hm h; rw [hbsome] at this; cases this
  have hstr1 : ¬ os1.strerrorBlk = some b := fun e =>
    (F.1.2.2.2.2.2.2.2.2.2.1 b e).elim (fun h => hdE b rfl (Or.inr h)) (fun h => by rw [hbsome] at h; cases h)
  have hkeep : m1.blocks b = m.blocks b := F.1.2.2.2.2.2.2.2.2.2.2.1.1 b (by rw [hbm]; rfl) (fun hc => by
    rcases hc with h | h | h | h | h | h
    · exact hdO b rfl h
    · exact hbo1 h
    · exact h
    · exact hdE b rfl (Or.inl h)
    · exact hdE b rfl (Or.inr h)
    · exact hstr1 h)
  exact ⟨gzra_rdSt_of_USt St, by omega, hin.1, bm, hkeep.trans hbm, hbmrw, hin.2⟩

theorem gzrp_gets_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn}
    (HL : GzrpGetsLoopHyp prog gEnv m0 os0 strict contracts LA) :
    GzrpGetsTail5Hyp prog gEnv m0 os0 strict contracts LA := by
  intro m os gw b o bv k m1 os1 gw1 hgw hmode St hbf hbud hk hsk
  have Mid0 := gzrp_gets_mid0 St hbf
  have ho0 := Mid0.2.2.1
  have HL' := HL m os gw b o bv
  unfold gzrpGLoop gzrpGetsTail at HL'
  unfold gzrpGetsTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HL' ⊢
  simp only [List.drop] at HL' ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR; try dsimp only [gzrpGRegs5, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  have hlt32 : bv.toInt.toNat - 1 < 2 ^ 32 := by
    have := BitVec.toInt_lt (x := bv); omega
  by_cases hL : bv.toInt.toNat - 1 = 0
  · rw [hL]
    refine vcBranch_int_eq_zero rfl ?_
    have e := gzrp_gets_final (strict := strict) (contracts := contracts) (LA := LA) (k := k) (j := 0) (boff := o)
      (eolV := .undef) (nV := .undef) (leftV := .int .u32 (BitVec.ofNat 32 0))
      (by rw [Nat.add_zero, gzrp_i64_ofNat_toNat ho0]) hgw hmode hbf hk Mid0 hsk
    unfold gzrpGetsTail at e
    dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at e
    simp only [List.drop] at e
    exact e
  · refine vcBranch_int_ne_zero (fun he => hL ?_) ?_
    · have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at this
      exact this
    refine HL' _ m1 os1 gw1 hgw hmode St hbf (by have := hbf.1; omega) hbud hk hsk
      (fun m2 os2 gw2 j eolV nV leftV hM hskM => ?_)
    have e := gzrp_gets_final (strict := strict) (contracts := contracts) (LA := LA) (k := k) (j := j)
      (eolV := eolV) (nV := nV) (leftV := leftV) rfl hgw hmode hbf hk hM hskM
    unfold gzrpGetsTail at e
    dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at e
    simp only [List.drop] at e
    exact e

end Zlib.Proof.GzreadPub
