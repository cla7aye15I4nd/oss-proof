import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc9
import Zlib.Proof.Gzread.Pub.Ungetc.Inv

/-! # `gzungetc` tail, segment 6: `if (state->x.have == 0) { …empty case… }`; continuations
`GzrpUngetcEmptyHyp` (the then-block) and `GzrpUngetcTail7Hyp` (`x.have ≠ 0`) (`Zlib.Proof.GzreadPubUngetc10`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

abbrev gzrpUCond6 : CExpr :=
  CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "have") (CExpr.lit 0)

theorem gzrp_ungetc_if6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {pv cv : Val}
    {xHave : Nat} {thn : AnnStmt}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (hhv : readNatField? prog.tags m (.ptr gz 0) "gzFile_s" "have" = some xHave)
    (HT : xHave = 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } thn)
    (HF : xHave ≠ 0 → K.normal { regs := gzrpURegs gz cv, stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } (.ifStmt gzrpUCond6 thn none) := by
  have hok_x := gzFileLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  have hxlt : xHave < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hhv
  have hsx := (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gz 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhv).2
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hxlt (by decide) rfl ?_
  by_cases hx0 : xHave = 0
  · subst hx0
    exact vcBranch_int_ne_zero (by decide) (HT rfl)
  · have hcmp : Sem.cmpOrd .eq (xHave : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, hx0]
    rw [hcmp]
    exact vcBranch_int_eq_zero rfl (HF hx0)

/-- The then-block of segment 6. -/
def gzrpUThn6 (strict : Bool) : AnnStmt :=
  match (gzrpUngetcTail strict).drop 5 with
  | .ifStmt _ t none :: _ => t
  | _ => .block []

/-- Named: the empty case `x.have = 1; x.next = out + (size << 1) - 1; x.next[0] = c; x.pos--; past = 0;
return c;` at `x.have == 0`. -/
def GzrpUngetcEmptyHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cb : BitVec 32) (gw : GzWitness) (K : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness),
    0 ≤ cb.toInt → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (∀ sz, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0) →
    (strict = true → os1.readBudget.isSome = true) →
    readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    K.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os
      [.int .i32 cb, .ptr gw.gzBid 0]).onReturn →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gw.gzBid (.int .i32 cb), stack := [], mem := m1, os := os1 } (gzrpUThn6 strict)

/-- Named continuation (segment 7 on): `x.have ≠ 0`. -/
def GzrpUngetcTail7Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cb : BitVec 32) (gw : GzWitness) (k : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness),
    0 ≤ cb.toInt → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (∀ sz, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0) →
    (strict = true → os1.readBudget.isSome = true) →
    (∀ xh, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some xh → xh ≠ 0) →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os
      [.int .i32 cb, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw.gzBid (.int .i32 cb), stack := [], mem := m1, os := os1 } ((gzrpUngetcTail strict).drop 6)

theorem gzrp_ungetc_tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv}
    (HE : GzrpUngetcEmptyHyp prog gEnv m0 os0 strict contracts)
    (H7 : GzrpUngetcTail7Hyp prog gEnv m0 os0 strict contracts) :
    GzrpUngetcTail6Hyp prog gEnv m0 os0 strict contracts := by
  intro m os cb gw k m1 os1 gw1 hc0 hgw hmode St hpos hbud hsk hk
  have hg1 := St.2.2.2.1
  obtain ⟨hblk, hpath, _, _, _⟩ := gzrp_ungetc_fields St.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xh, _, _, _, _, _, _, _, _, _, _, _, _, f12, _⟩ := St.2.2.1
  rw [hg1] at hblk hpath f12
  have HE' := HE m os cb gw
  have H7' := H7 m os cb gw k m1 os1 gw1 hc0 hgw hmode St hpos hbud
  unfold gzrpUThn6 gzrpUngetcTail at HE'
  unfold gzrpUngetcTail at H7' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg] at HE' H7' ⊢
  simp only [List.drop] at HE' H7' ⊢
  rw [vcStmtListGen_cons_mk]
  refine gzrp_ungetc_if6 h hblk hpath f12 (fun hx0 => ?_) (fun hx0 => H7' (fun x hx => by
    rw [f12] at hx; cases hx; exact hx0) hsk hk)
  subst hx0
  exact HE' _ m1 os1 gw1 hc0 hgw hmode St hpos hbud f12 hsk hk

end Zlib.Proof.GzreadPub
