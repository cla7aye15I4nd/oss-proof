import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc8
import Zlib.Proof.Gzread.Pub.Rest

/-! # `gzungetc` tail, segment 5: `if (c < 0) return -1;`; continuation `GzrpUngetcTail6Hyp`
(`Zlib.Proof.GzreadPubUngetc9`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_vcBinary_i32_cmp2 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .lt ∨ op = .eq) {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
    exact ⟨trivial, hk⟩

/-- Named continuation (segment 6 on): the buffer cases, the copy loop and the final stores, for `0 ≤ c`. -/
def GzrpUngetcTail6Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cb : BitVec 32) (gw : GzWitness) (k : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness),
    0 ≤ cb.toInt → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (∀ sz, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0) →
    (strict = true → os1.readBudget.isSome = true) →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os
      [.int .i32 cb, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw.gzBid (.int .i32 cb), stack := [], mem := m1, os := os1 } ((gzrpUngetcTail strict).drop 5)

theorem gzrp_ungetc_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv}
    (H6 : GzrpUngetcTail6Hyp prog gEnv m0 os0 strict contracts) :
    GzrpUngetcTail5Hyp prog gEnv m0 os0 strict contracts := by
  intro m os cv gw k m1 os1 gw1 hcv hgw hmode St hpos hbud hsk hk
  obtain ⟨cb, rfl⟩ := hcv
  have H6' := H6 m os cb gw k
  unfold gzrpUngetcTail at H6' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg] at H6' ⊢
  simp only [List.drop] at H6' ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  unfold vcExprR; try dsimp only [gzrpURegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcExprR_lit_mk]
  refine gzrp_vcBinary_i32_cmp2 (Or.inl rfl) ?_
  refine gzra_vcBranch_ite (fun hc => ?_) (fun hc => ?_)
  · rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    simp only [SymState.exitFn_of_stack_nil]
    rw [hk]
    exact gzrp_ungetc_retSt hgw hmode St _ (fun _ => gzrp_rest_of_skip0 hsk)
  · have hc0 : 0 ≤ cb.toInt := by
      refine Classical.byContradiction fun hn => hc ?_
      show cmpOrd .lt cb.toInt 0 = true
      simp [cmpOrd]; omega
    exact H6' m1 os1 gw1 hc0 hgw hmode St hpos hbud hsk hk

end Zlib.Proof.GzreadPub
