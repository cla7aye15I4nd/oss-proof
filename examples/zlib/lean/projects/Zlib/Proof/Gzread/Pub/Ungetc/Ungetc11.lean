import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc10

/-! # `gzungetc` tail, segment 7: `if (state->x.have == (state->size << 1)) { …out of room… }`; continuations
`GzrpUngetcFullHyp` (the then-block) and `GzrpUngetcTail8Hyp` (`0 < x.have < 2·size`)
(`Zlib.Proof.GzreadPubUngetc11`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzrp_vcBinary_u32_eq {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 32}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .eq (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u32 a) (.int .u32) (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

abbrev gzrpUCond7 : CExpr :=
  CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "have")
    (CExpr.paren (CExpr.binary BinOp.shl ((CExpr.var "state").arrow "size") (CExpr.lit 1)))

theorem gzrp_ungetc_if7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {pv cv : Val}
    {xHave sz : Nat} {thn : AnnStmt}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (hhv : readNatField? prog.tags m (.ptr gz 0) "gzFile_s" "have" = some xHave)
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hsz31 : sz < 2 ^ 31)
    (HT : xHave = 2 * sz →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } thn)
    (HF : xHave ≠ 2 * sz → K.normal { regs := gzrpURegs gz cv, stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } (.ifStmt gzrpUCond7 thn none) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  have hxlt : xHave < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hhv
  have hsx := (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gz 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhv).2
  obtain ⟨_, hsrv⟩ := readVal_u32_of_readNatField?_schema hok_g rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz
  have hsat := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hsrv
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay]
  rw [show Sem.ofIntCast .i32 1 = .int .i32 (BitVec.ofInt IntKind.i32.bits 1) from rfl]; erw [gzLook_vcBinary_shl_u32]
  refine ⟨by decide, ?_⟩
  rw [show (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)).toNat = 1 from by decide]
  refine gzrp_vcBinary_u32_eq ?_
  have e1 : (BitVec.ofNat IntKind.u32.bits xHave).toNat = xHave := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hxlt
  have e2 : ((BitVec.ofNat IntKind.u32.bits sz) <<< 1).toNat = 2 * sz := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [IntKind.bits]
    rw [Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sz * 2 ^ 1 < 2 ^ 32)]
    omega
  erw [e1, e2]
  by_cases hx : xHave = 2 * sz
  · have hcmp : Sem.cmpOrd .eq (xHave : Int) ((2 * sz : Nat) : Int) = true := by simp [Sem.cmpOrd, hx]
    rw [hcmp]
    exact vcBranch_int_ne_zero (by decide) (HT hx)
  · have hcmp : Sem.cmpOrd .eq (xHave : Int) ((2 * sz : Nat) : Int) = false := by
      have hne : ((xHave : Int) == ((2 * sz : Nat) : Int)) = false := by
        rw [beq_eq_false_iff_ne]; intro he; exact hx (by exact_mod_cast he)
      simp only [Sem.cmpOrd, hne]; rfl
    rw [hcmp]
    exact vcBranch_int_eq_zero rfl (HF hx)

/-- The then-block of segment 7. -/
def gzrpUThn7 (strict : Bool) : AnnStmt :=
  match (gzrpUngetcTail strict).drop 6 with
  | .ifStmt _ t none :: _ => t
  | _ => .block []

/-- Named: the full case `if (err == Z_OK || err == Z_BUF_ERROR) gz_error(state, Z_DATA_ERROR, "out of room…");
return -1;` at `x.have == 2·size`. -/
def GzrpUngetcFullHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cb : BitVec 32) (gw : GzWitness) (K : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness),
    0 ≤ cb.toInt → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (strict = true → os1.readBudget.isSome = true) →
    ∀ sz, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
    readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some (2 * sz) →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    K.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os
      [.int .i32 cb, .ptr gw.gzBid 0]).onReturn →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gw.gzBid (.int .i32 cb), stack := [], mem := m1, os := os1 } (gzrpUThn7 strict)

/-- Named continuation (segment 8 on): `0 < x.have < 2·size` (`x.have ≤ 2·size` from the invariant). -/
def GzrpUngetcTail8Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cb : BitVec 32) (gw : GzWitness) (k : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness),
    0 ≤ cb.toInt → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (strict = true → os1.readBudget.isSome = true) →
    ∀ sz xh, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
    readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some xh → xh ≠ 0 → xh ≠ 2 * sz →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os
      [.int .i32 cb, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw.gzBid (.int .i32 cb), stack := [], mem := m1, os := os1 } ((gzrpUngetcTail strict).drop 7)

theorem gzrp_ungetc_tail7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv}
    (HF : GzrpUngetcFullHyp prog gEnv m0 os0 strict contracts)
    (H8 : GzrpUngetcTail8Hyp prog gEnv m0 os0 strict contracts) :
    GzrpUngetcTail7Hyp prog gEnv m0 os0 strict contracts := by
  intro m os cb gw k m1 os1 gw1 hc0 hgw hmode St hpos hbud hne0 hsk hk
  have hg1 := St.2.2.2.1
  obtain ⟨hblk, hpath, _, _, ⟨sz, hsz⟩⟩ := gzrp_ungetc_fields St.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xh, _, _, _, f3, f4, _, _, _, _, _, _, _, f12, _, _, _,
    b3, b4, b5, _⟩ := St.2.2.1
  rw [hg1] at hblk hpath hsz f3 f4 f12
  rw [hsz] at f3; cases f3
  have hsz31 : sz < 2 ^ 31 := by rcases b5 with h0 | h0 <;> omega
  have HF' := HF m os cb gw
  have H8' := H8 m os cb gw k m1 os1 gw1 hc0 hgw hmode St hbud sz xh hsz (hpos sz hsz) f12 (hne0 xh f12)
  unfold gzrpUThn7 gzrpUngetcTail at HF'
  unfold gzrpUngetcTail at H8' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg] at HF' H8' ⊢
  simp only [List.drop] at HF' H8' ⊢
  rw [vcStmtListGen_cons_mk]
  refine gzrp_ungetc_if7 h hblk hpath f12 hsz hsz31 (fun hx => ?_) (fun hx => H8' hx hsk hk)
  subst hx
  exact HF' _ m1 os1 gw1 hc0 hgw hmode St hbud sz hsz (hpos sz hsz) f12 hsk hk

end Zlib.Proof.GzreadPub
