import Zlib.Proof.GzreadPubGets14

/-! # `gzgets` loop body, statements 3–4: `n = state->x.have > left ? left : state->x.have;
n = gz_room(state, n);` (`Zlib.Proof.GzreadPubGets15`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_gets_room {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {c : CallContract} {c3 : CallContract}
    (hc : contracts "gz_room" = some c) (hsym : c.sym = "gz_room") (hret : c.retTy = .int .u32)
    (hpt : c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hva : c.variadic = false)
    (HCR : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzRoomPre prog gEnv m0 os0 mS osS args →
      c.pre mS osS args ∧ ∀ rv m2 os2, c.post mS osS args rv m2 os2 → GzRoomPostS prog mS osS args rv m2 os2)
    (hc3 : contracts "gz_error" = some c3) (hsym3 : c3.sym = "gz_error") (hret3 : c3.retTy = .void)
    (hpt3 : c3.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva3 : c3.variadic = false)
    (HC3 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 mS osS args →
      c3.pre mS osS args ∧ ∀ rv m'' os'', c3.post mS osS args rv m'' os'' →
        GzErrorCorePost prog gEnv m0 os0 mS osS args rv m'' os'')
    (HC : GzrpGSegCHyp prog gEnv m0 os0 strict contracts LA)
    (S0 : SymState) (gz b : BlockId) (o : Int64) (bv : BitVec 32) (j : Nat) (eolV : Val) (mm : Mem)
    (oss : OSState) (gw2 : GzWitness) (xh v : Nat) (kb : ContPost)
    (G : GzrpGI prog gEnv m0 os0 S0 gz b o bv j
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 v)) j [] mm oss) gw2)
    (hxh : readNatField? prog.tags mm (.ptr gz 0) "gzFile_s" "have" = some xh)
    (hv32 : v < 2 ^ 32) (hv1 : 1 ≤ v) (hvx : v ≤ xh) (hvl : v ≤ bv.toInt.toNat - 1 - j)
    (hbud : strict = true → oss.readBudget.isSome = true)
    (KB : GzrpGKb prog gEnv m0 os0 S0 gz b o bv j kb) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr kb
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 v)) j [] mm oss) ((gzrpGBL LA).drop 3) := by
  have HO := gzrp_gets_ovf (LA := LA) h hc3 hsym3 hret3 hpt3 hva3 HC3 HC S0 gz b o bv j eolV
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail at HO ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HO ⊢
  simp only [List.drop] at HO ⊢
  have S2 := G.2.2.2.2.2.1
  have hg2 : gw2.gzBid = gz := G.2.2.2.2.2.2.1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_room ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, coerceCallArgs_gz_room]
  dsimp only
  have hv' : (BitVec.ofNat 32 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]
  have hpre : GzRoomPre prog gEnv m0 os0 mm oss [.ptr gz 0, .int .u32 (BitVec.ofNat 32 v)] :=
    ⟨gw2, BitVec.ofNat 32 v, by rw [hg2], S2, by
      simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]; exact hv1⟩
  refine ⟨(HCR _ _ _ hbud hpre).1, fun rv m2 os2 hpo => ?_⟩
  obtain ⟨⟨⟨hnb, hbl⟩, hos, ⟨mx, r, htl, hrv, hle⟩, hpos⟩, hposS⟩ := (HCR _ _ _ hbud hpre).2 rv m2 os2 hpo
  simp only [List.tail_cons, List.cons.injEq, and_true] at htl
  cases htl
  subst rv; subst os2
  rw [hret]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  try simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine vcCast_u32 ⟨vst_int _, fun bv' hbv' => ?_⟩
  subst bv'
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  have er : r = BitVec.ofNat 32 r.toNat := BitVec.eq_of_toNat_eq (by
    simp only [IntKind.bits, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt r.isLt).symm)
  have hk32 : r.toNat < 2 ^ 32 := r.isLt
  have hrv : r.toNat ≤ v := by have := hle; simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32] at this; exact this
  have hxh2 : readNatField? prog.tags m2 (.ptr gz 0) "gzFile_s" "have" = some xh := by
    unfold readNatField?; rw [readField?_congr_block prog.tags (hbl gz)]; exact hxh
  have G2 := gzrp_GI_unch (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 r.toNat)) j [] m2 oss).regs G ⟨hnb, hbl⟩
  rw [er]
  exact HO m2 oss gw2 xh r.toNat kb G2 hxh2 hk32 (Nat.le_trans hrv hvx) (Nat.le_trans hrv hvl)
    (fun x hx => hpos gz r x rfl rfl hx)
    (fun h0 x hx => (hposS gz _ r x rfl rfl hx (by
      have := hv1; simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32] at *; omega)).1) hbud KB

theorem gzrp_gets_segB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {c : CallContract} {c3 : CallContract}
    (hc : contracts "gz_room" = some c) (hsym : c.sym = "gz_room") (hret : c.retTy = .int .u32)
    (hpt : c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hva : c.variadic = false)
    (HCR : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzRoomPre prog gEnv m0 os0 mS osS args →
      c.pre mS osS args ∧ ∀ rv m2 os2, c.post mS osS args rv m2 os2 → GzRoomPostS prog mS osS args rv m2 os2)
    (hc3 : contracts "gz_error" = some c3) (hsym3 : c3.sym = "gz_error") (hret3 : c3.retTy = .void)
    (hpt3 : c3.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva3 : c3.variadic = false)
    (HC3 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 mS osS args →
      c3.pre mS osS args ∧ ∀ rv m'' os'', c3.post mS osS args rv m'' os'' →
        GzErrorCorePost prog gEnv m0 os0 mS osS args rv m'' os'')
    (HC : GzrpGSegCHyp prog gEnv m0 os0 strict contracts LA) :
    GzrpGSegBHyp prog gEnv m0 os0 strict contracts LA := by
  intro S0 gz b o bv j eolV nV mm oss gw2 xh kb G hxh hx0 hbud KB
  have HR := gzrp_gets_room (LA := LA) h hc hsym hret hpt hva HCR hc3 hsym3 hret3 hpt3 hva3 HC3 HC S0 gz b o bv j eolV
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail at HR ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HR ⊢
  simp only [List.drop] at HR ⊢
  have S2 := G.2.2.2.2.2.1
  have hg2 : gw2.gzBid = gz := G.2.2.2.2.2.2.1
  obtain ⟨xh', hxh', hlt, hsx⟩ := gzrd_haveStruct h S2.2.1
  rw [hg2] at hxh' hsx
  rw [hxh] at hxh'; cases hxh'
  have hjL := G.2.1
  have hL32 : bv.toInt.toNat - 1 - j < 2 ^ 32 := by have := BitVec.toInt_lt (x := bv); omega
  have GG : ∀ v, v = min xh (bv.toInt.toNat - 1 - j) →
      GzrpGI prog gEnv m0 os0 S0 gz b o bv j
        (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 v)) j [] mm oss) gw2 := fun v _ => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := G
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_cond_mk, vcExprR_binary_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  refine vcBinary_u32_cmp_gr (Or.inl rfl) ?_
  have hxh32 : (BitVec.ofNat 32 xh).toNat = xh := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hL' : (BitVec.ofNat 32 (bv.toInt.toNat - 1 - j)).toNat = bv.toInt.toNat - 1 - j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL32]
  rw [hxh32, hL']
  by_cases hgt : xh > bv.toInt.toNat - 1 - j
  · rw [show Sem.cmpOrd BinOp.gt (xh : Int) ((bv.toInt.toNat - 1 - j : Nat) : Int) = true by
      simp only [Sem.cmpOrd, decide_eq_true_eq]; omega]
    simp only [↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    first
      | refine ⟨List.not_mem_nil, rfl, ?_⟩
      | refine ⟨rfl, ?_⟩
    try simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    try (rw [vcDiscardAssignStepCont_some]; refine ⟨rfl, ?_⟩)
    dsimp only [Sem.assignOpToBin?, CTy.decay]
    refine vcCast_u32 ⟨vst_int _, fun bv' hbv' => ?_⟩
    subst bv'
    simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    exact HR mm oss gw2 xh (bv.toInt.toNat - 1 - j) kb (GG _ (by omega)) hxh (by omega) (by omega) (by omega) (by omega) hbud KB
  · rw [show Sem.cmpOrd BinOp.gt (xh : Int) ((bv.toInt.toNat - 1 - j : Nat) : Int) = false by
      simp only [Sem.cmpOrd, decide_eq_false_iff_not]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx
      (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp)
      (by vc_field_vals_tac) ?_
    first
      | refine ⟨List.not_mem_nil, rfl, ?_⟩
      | refine ⟨rfl, ?_⟩
    try simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    try (rw [vcDiscardAssignStepCont_some]; refine ⟨rfl, ?_⟩)
    dsimp only [Sem.assignOpToBin?, CTy.decay]
    refine vcCast_u32 ⟨vst_int _, fun bv' hbv' => ?_⟩
    subst bv'
    simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    exact HR mm oss gw2 xh (xh) kb (GG _ (by omega)) hxh (by omega) (by omega) (by omega) (by omega) hbud KB

end Zlib.Proof.GzreadPub
