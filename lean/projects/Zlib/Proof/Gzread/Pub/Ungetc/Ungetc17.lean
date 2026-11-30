import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc16

/-! # `gzungetc` tail, segment 8: `if (state->x.next == state->out) { …move to the end… }` and the
final path; continuation `GzrpUngetcCopyHyp` (the then-block) (`Zlib.Proof.GzreadPubUngetc17`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

abbrev gzrpUCond8 : CExpr :=
  CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "next") ((CExpr.var "state").arrow "out")

theorem gzrp_ungetc_if8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz ob : BlockId} {pv cv : Val}
    {xOff : Nat} {thn : AnnStmt}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (hnx : readField? prog.tags m (.ptr gz 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)))
    (hof : readField? prog.tags m (.ptr gz 0) "gz_state" "out" = some (.ptr ob 0)) (hxlt : xOff < 2 ^ 63)
    (HT : xOff = 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } thn)
    (HF : xOff ≠ 0 → K.normal { regs := gzrpURegs gz cv, stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } (.ifStmt gzrpUCond8 thn none) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  have hsx := (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gz 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (readVal_of_readField?_schema hok_x rfl (by gz_schema_field_tac) hnx)
  have hsat := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hof)
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcBinary_ptr_ptr_eq]
  simp only [CTy.decay, CTy.isPtr, beq_self_eq_true, Bool.true_and]
  by_cases hx : xOff = 0
  · subst hx
    exact vcBranch_int_ne_zero (by decide) (HT rfl)
  · have hne : (Int64.ofNat xOff == (0 : Int64)) = false := by
      rw [beq_eq_false_iff_ne]; intro he
      have := congrArg Int64.toInt he
      have h0 : (0 : Int64).toInt = 0 := by decide
      rw [gzrp_i64_ofNat_toInt hxlt, h0] at this
      exact hx (by exact_mod_cast this)
    rw [hne]
    exact vcBranch_int_eq_zero rfl (HF hx)

/-- The then-block of segment 8. -/
def gzrpUThn8 (strict : Bool) : AnnStmt :=
  match (gzrpUngetcTail strict).drop 7 with
  | .ifStmt _ t none :: _ => t
  | _ => .block []

/-- Named: the move to the end (`src = out + have; dest = out + 2·size; while (src > out) *--dest = *--src;
x.next = dest;`) at `x.next == out`, `0 < x.have < 2·size`; its normal exit is any reached state with the same
`size`/`have` and `x.next = out + 2·size - have`. -/
def GzrpUngetcCopyHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cb : BitVec 32) (gw : GzWitness) (K : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness),
    0 ≤ cb.toInt → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (strict = true → os1.readBudget.isSome = true) →
    ∀ sz xh ob, readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh → 0 < xh → xh < 2 * sz →
    gw1.out? = some ob →
    readField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0) →
    readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0 →
    (∀ m1', GzrpUSt prog gEnv m0 os0 m os gw m1' os1 gw1 →
      readNatField? prog.tags m1' (.ptr gw1.gzBid 0) "gz_state" "size" = some sz →
      readNatField? prog.tags m1' (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh →
      readField? prog.tags m1' (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat (2 * sz - xh))) →
      readIntField? prog.tags m1' (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0 →
      K.normal { regs := gzrpURegs gw1.gzBid (.int .i32 cb), stack := [], mem := m1', os := os1 }) →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gw1.gzBid (.int .i32 cb), stack := [], mem := m1, os := os1 } (gzrpUThn8 strict)

theorem gzrp_ungetc_tail8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv}
    (HC : GzrpUngetcCopyHyp prog gEnv m0 os0 strict contracts) :
    GzrpUngetcTail8Hyp prog gEnv m0 os0 strict contracts := by
  intro m os cb gw k m1 os1 gw1 hc0 hgw hmode St hbud sz xh hsz hsz0 hhv hx0 hx2 hsk hk
  have hg1 := St.2.2.2.1
  have hinv1 := St.2.2.1
  have hmode1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 := St.1.2.2.1
  rw [← hg1] at hsz hhv hsk
  have hsz0' : 0 < sz := Nat.pos_of_ne_zero hsz0
  obtain ⟨ob, xOff, blk, hout, hnx, hof, hxr, hobb, hosz, hby⟩ := gzrp_next_of_inv hinv1 hsz hsz0' hmode1 hhv hx0
  obtain ⟨hblk, hpath, _, _, _⟩ := gzrp_ungetc_fields hinv1
  have hxlt : xOff < 2 ^ 63 := by have := gzrp_blk_size_lt blk; omega
  have HC' := HC m os cb gw
  unfold gzrpUThn8 gzrpUngetcTail at HC'
  unfold gzrpUngetcTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg] at HC' ⊢
  simp only [List.drop] at HC' ⊢
  rw [← hg1]
  rw [vcStmtListGen_cons_mk]
  refine gzrp_ungetc_if8 h hblk hpath hnx hof hxlt (fun hx => ?_) (fun hx => ?_)
  · subst hx
    refine HC' _ m1 os1 gw1 hc0 hgw hmode St hbud sz xh ob hsz hsz0' hhv (Nat.pos_of_ne_zero hx0) (by omega) hout
      (by simpa using hnx) hsk (fun m1' St' hsz' hhv' hnx' hsk' => ?_)
    have hinv' := St'.2.2.1
    have hmode' : readIntField? prog.tags m1' (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 := St'.1.2.2.1
    obtain ⟨ob', xOff', blk', hout', hnx'', _, hxr', hobb', hosz', hby'⟩ :=
      gzrp_next_of_inv hinv' hsz' hsz0' hmode' hhv' hx0
    rw [hout] at hout'; cases hout'
    have hbl' := gzrp_blk_size_lt blk'
    have hxlt' : xOff' < 2 ^ 63 := by omega
    rw [hnx''] at hnx'
    have e : Int64.ofNat xOff' = Int64.ofNat (2 * sz - xh) := by
      simp only [Option.some.injEq, Val.ptr.injEq, true_and] at hnx'; exact hnx'
    have e2 := congrArg Int64.toInt e
    rw [gzrp_i64_ofNat_toInt hxlt', gzrp_i64_ofNat_toInt (by omega)] at e2
    have e3 : xOff' = 2 * sz - xh := by exact_mod_cast e2
    exact gzrp_ungetc_finalPath h hgw hmode St' hk hsz' hsz0' hout hhv' (by omega) hnx'' (by omega) hxr' hobb'
      hosz' hby' hsk'
  · exact gzrp_ungetc_finalPath h hgw hmode St hk hsz hsz0' hout hhv (by omega) hnx (by omega) hxr hobb hosz hby hsk

end Zlib.Proof.GzreadPub
