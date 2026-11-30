import Zlib.Proof.Gzread.Pub.Gets.Gets16
import Zlib.Proof.Gzread.Rd.Loop.Loop47
import Zlib.Proof.Gzlib.SeekBase
import Zlib.Proof.Inftrees.Stage2
import Zlib.Proof.Gzwrite.PtrArith

/-! # `gzgets` loop body, statements 6–7: `eol = (unsigned char *)memchr(state->x.next, '\n', n);
if (eol != NULL) n = (unsigned)(eol - state->x.next) + 1;` (`Zlib.Proof.GzreadPubGets17`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- Named: the body from statement 8 on (`memcpy(buf, state->x.next, n);` and the accounting), with
`n = k`, `1 ≤ k ≤ min(have, left)`, `pos + k ≤ GZ_OFF_MAX`, the tight invariant, `eol` null or a pointer. -/
def GzrpGSegDHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (S0 : SymState) (gz b : BlockId) (o : Int64) (bv : BitVec 32) (j : Nat) (eolV : Val) (mm : Mem)
    (oss : OSState) (gw2 : GzWitness) (xh k : Nat) (kb : ContPost),
    GzrpGI prog gEnv m0 os0 S0 gz b o bv j
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k)) j [] mm oss) gw2 →
    readNatField? prog.tags mm (.ptr gz 0) "gzFile_s" "have" = some xh →
    1 ≤ k → k ≤ xh → k ≤ bv.toInt.toNat - 1 - j →
    (∀ x, readIntField? prog.tags mm (.ptr gz 0) "gzFile_s" "pos" = some x → x + (k : Int) ≤ 2 ^ 63 - 1) →
    GzStateInv prog.tags gEnv mm gw2 →
    (eolV = .null ∨ ∃ eb eo, eolV = .ptr eb eo) →
    (strict = true → oss.readBudget.isSome = true) →
    GzrpGKb prog gEnv m0 os0 S0 gz b o bv j kb →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr kb
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k)) j [] mm oss) ((gzrpGBL LA).drop 7)

/-- `memchr` over bytes that are all initialized has a result. -/
theorem gzrp_memchrStep_some {m : Mem} {b : BlockId} {off : Int64} {t : UInt8} {n : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hin : off.toInt.toNat + n ≤ blk.size)
    (hby : ∀ i < n, ∃ u : UInt8, blk.bytes (off.toInt.toNat + i) = .byte u) :
    ∃ ret, Libc.memchrStep m b off t n = some ret := by
  have go : ∀ k i, n - i = k → ∃ ret, Libc.memchrStep.go b off t n blk off.toInt.toNat i = some ret := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Libc.memchrStep.go]
      have : ¬ i < n := by omega
      simp only [this, ↓reduceDIte]
      exact ⟨_, rfl⟩
    | succ k' ih =>
      intro i hi
      have hlt : i < n := by omega
      rw [Libc.memchrStep.go]
      simp only [hlt, ↓reduceDIte]
      obtain ⟨u, hu⟩ := hby i hlt
      rw [hu]
      dsimp only
      split
      · exact ⟨_, rfl⟩
      · exact ih (i + 1) (by omega)
  unfold Libc.memchrStep
  rw [hb]
  dsimp only [bind, Option.bind, guard, Pure.pure]
  have hcond : (0 ≤ off.toInt && off.toInt.toNat + n ≤ blk.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h0, hin⟩
  simp only [hcond, ↓reduceIte]
  exact go n 0 (Nat.sub_zero n)

theorem gzrp_coerceCallArgs_memchr {m : Mem} (ob : BlockId) (io : Int64) (c : BitVec 32) (w : BitVec 32)
    (t1 t2 t3 : CTy) :
    Sem.coerceCallArgs m [.ptr (.const_ .void), .int .i32, .int .u64] false
      [(.ptr ob io, t1), (.int .i32 c, t2), (.int .u32 w, t3)] =
      some [.ptr ob io, .int .i32 c, .int .u64 (BitVec.setWidth IntKind.u64.bits w)] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard]
  first
    | (show Val.int .i32 (BitVec.ofInt 32 c.toInt) = _; rw [BitVec.ofInt_toInt])
    | (refine ⟨?_, ?_⟩
       · show Val.int .i32 (BitVec.ofInt 32 c.toInt) = _; rw [BitVec.ofInt_toInt]
       · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl)

theorem gzrp_sub_cast {x i : Nat} (hi : i < 2 ^ 31) :
    BitVec.ofInt 32 (BitVec.ofInt 64 (((x + i : Nat) : Int) - (x : Int))).toInt = BitVec.ofNat 32 i := by
  have e : (((x + i : Nat) : Int) - (x : Int)) = (i : Int) := by omega
  rw [e, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

theorem gzrp_gets_segC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {cm : CallContract}
    (hcm : contracts "memchr" = some cm) (hsym : cm.sym = "memchr") (hret : cm.retTy = .ptr .void)
    (hpt : cm.paramTys = [.ptr (.const_ .void), .int .i32, .int .u64]) (hva : cm.variadic = false)
    (HCM : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → MemchrPre mS osS args →
      cm.pre mS osS args ∧ ∀ rv m' os', cm.post mS osS args rv m' os' → MemchrPost mS osS args rv m' os')
    (HD : GzrpGSegDHyp prog gEnv m0 os0 strict contracts LA) :
    GzrpGSegCHyp prog gEnv m0 os0 strict contracts LA := by
  intro S0 gz b o bv j eolV mm oss gw2 xh k kb G hxh hk1 hkx hkl hpos hinv hbud KB
  have HD' := HD S0 gz b o bv j
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail at HD' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HD' ⊢
  simp only [List.drop] at HD' ⊢
  have S2 := G.2.2.2.2.2.1
  have hg2 : gw2.gzBid = gz := G.2.2.2.2.2.2.1
  have hxh0 := hxh
  rw [← hg2] at hxh0
  obtain ⟨sz, ob, oblk, xOff, _, hsz31, hout, hob, hosz, hnxt, hxle, hbytes⟩ :=
    gzrd_xnext_facts S2.2.1 S2.2.2.1 hxh0 (by omega)
  have hok_x := gzFileLayoutOK_of_init h
  have hnrv := readVal_of_readField?_schema hok_x rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hnxt
  have hrwR := S2.2.1.2.1
  obtain ⟨_, _, _, hpathR⟩ := S2.2.1.2.2.1
  have hsat0 := gzState_to_structAt_empty h hrwR hpathR
  have hsx := (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags mm gw2.gzBid 0 gzFileSchema true
    FieldVals.empty).withField (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hnrv
  rw [hg2] at hsx
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_cast_mk]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memchr ?_
  simp only [CTy.unqual]; rw [hcm]
  refine ⟨hsym, by rw [hret], by rw [hpt], by rw [hva], ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (by decide) (fun _ hp => by cases hp) (by simp [FieldVals.set]; rfl) ?_
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk]
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay, Sem.ofIntCast]
  rw [hpt, hva]; erw [gzrp_coerceCallArgs_memchr]
  dsimp only
  have hxo : (Int64.ofNat xOff).toInt = (xOff : Int) := gzAv_i64_ofNat_toInt (by omega)
  have hk64 : (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 k)).toNat = k := by
    show (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  obtain ⟨ret0, hret0⟩ := gzrp_memchrStep_some (t := UInt8.ofNat ((BitVec.ofInt IntKind.i32.bits 10).toNat % 256))
    (n := (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 k)).toNat) hob (by rw [hxo]; omega)
    (by rw [hxo, hk64]; simp only [Int.toNat_natCast]; omega)
    (fun i hi => by rw [hxo]; simp only [Int.toNat_natCast]; exact hbytes i (by omega))
  have hpre : MemchrPre mm oss [.ptr ob (Int64.ofNat xOff), .int .i32 (BitVec.ofInt IntKind.i32.bits 10),
      .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 k))] := ⟨ob, _, _, _, ret0, rfl, hret0⟩
  refine ⟨(HCM _ _ _ hbud hpre).1, fun rv m' os' hpo => ?_⟩
  obtain ⟨hmem, hos, b', off', c', n', hargs, _, hshape⟩ := (HCM _ _ _ hbud hpre).2 rv m' os' hpo
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨⟨rfl, rfl⟩, h2, h3⟩ := hargs
  cases h2; cases h3
  subst os'
  have hu : MemBlocksUnchanged mm m' := ⟨hmem.1, hmem.2⟩
  rcases hshape with rfl | ⟨i, hi, rfl⟩
  · refine vcCast_ptr_null ?_
    first
      | refine ⟨List.not_mem_nil, rfl, ?_⟩
      | refine ⟨rfl, ?_⟩
    try simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    try (rw [vcDiscardAssignStepCont_some]; refine ⟨rfl, ?_⟩)
    dsimp only [Sem.assignOpToBin?, CTy.decay]
    refine vcCast_ptr_null ⟨vst_null, ?_⟩
    simp only [vcBindVal, RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    have G1 := gzrp_GI_unch (gzrpGSt gz b o bv .null (.int .u32 (BitVec.ofNat 32 k)) j [] m' oss).regs G hu
    have hxh1 : readNatField? prog.tags m' (.ptr gz 0) "gzFile_s" "have" = some xh := by
      unfold readNatField?; rw [readField?_congr_block prog.tags (hu.2 gz)]; exact hxh
    have hpos1 : ∀ x, readIntField? prog.tags m' (.ptr gz 0) "gzFile_s" "pos" = some x → x + (k : Int) ≤ 2 ^ 63 - 1 :=
      fun x hx => hpos x (by rw [readIntField?_congr_block prog.tags (hu.2 gz)] at hx; exact hx)
    have hinv1 : GzStateInv prog.tags gEnv m' gw2 :=
      GzStateInvBase.congr_blocks (fun x _ => hu.2 x) (fun x _ _ _ _ => hu.2 x) hinv
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine vcBinary_ptr_ne_null rfl (b := true) rfl ?_
    refine vcBranch_int_eq_zero rfl ?_
    exact HD' .null m' oss gw2 xh k kb G1 hxh1 hk1 hkx hkl hpos1 hinv1 (Or.inl rfl) hbud KB
  · refine vcCast_ptr_ptr ?_
    first
      | refine ⟨List.not_mem_nil, rfl, ?_⟩
      | refine ⟨rfl, ?_⟩
    try simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    try (rw [vcDiscardAssignStepCont_some]; refine ⟨rfl, ?_⟩)
    dsimp only [Sem.assignOpToBin?, CTy.decay]
    refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun o' ho' => ?_⟩
    subst o'
    simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    have hik : i < k := lt_of_lt_of_eq hi hk64
    have heol : Int64.ofInt ((Int64.ofNat xOff).toInt + (i : Int)) = Int64.ofNat (xOff + i) := by
      rw [hxo]; rfl
    rw [heol]
    have G1 := gzrp_GI_unch (gzrpGSt gz b o bv (.ptr ob (Int64.ofNat (xOff + i))) (.int .u32 (BitVec.ofNat 32 k)) j [] m' oss).regs G hu
    have hxh1 : readNatField? prog.tags m' (.ptr gz 0) "gzFile_s" "have" = some xh := by
      unfold readNatField?; rw [readField?_congr_block prog.tags (hu.2 gz)]; exact hxh
    have hpos1 : ∀ x, readIntField? prog.tags m' (.ptr gz 0) "gzFile_s" "pos" = some x → x + (k : Int) ≤ 2 ^ 63 - 1 :=
      fun x hx => hpos x (by rw [readIntField?_congr_block prog.tags (hu.2 gz)] at hx; exact hx)
    have hinv1 : GzStateInv prog.tags gEnv m' gw2 :=
      GzStateInvBase.congr_blocks (fun x _ => hu.2 x) (fun x _ _ _ _ => hu.2 x) hinv
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine vcBinary_ptr_ne_null rfl (b := false) rfl ?_
    refine vcBranch_int_ne_zero (by decide) ?_
    have hsx1 := hsx.of_blocks_eq (hu.2 gz)
    have hob1 : m'.blocks ob = some oblk := (hu.2 ob).trans hob
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk,
      vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx1
      (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (fun _ hp => by cases hp)
      (by simp [FieldVals.set]; rfl) ?_
    refine vcBinary_ptr_sub_byte (by simp [IntKind.bytes, IntKind.bits]) hob1 (by omega) (by omega) ?_
    refine vcCast_i64_to_u32' rfl ?_
    rw [vcExprR_lit_mk]
    have hk31 : k < 2 ^ 31 := by have := BitVec.toInt_lt (x := bv); omega
    rw [gzrp_sub_cast (by omega)]
    refine (vcBinary_u32_add_i32_one (a := i) (by omega)).mpr ?_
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
    have G2 := gzrp_GI_unch (gzrpGSt gz b o bv (.ptr ob (Int64.ofNat (xOff + i)))
      (.int .u32 (BitVec.ofNat 32 (i + 1))) j [] m' oss).regs G hu
    exact HD' (.ptr ob (Int64.ofNat (xOff + i))) m' oss gw2 xh (i + 1) kb G2 hxh1 (by omega) (by omega) (by omega)
      (fun x hx => by have := hpos1 x hx; omega) hinv1 (Or.inr ⟨_, _, rfl⟩) hbud KB

/-- **`H_gzgets`** from the inflate bundle and the named rest of the loop body (statement 8 on: `memcpy` and
the accounting), both modes. -/
theorem gzrp_gzgets_safeD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (HDS : GzrpGSegDHyp prog gEnv m0 os0 false (gzrpGetsSpecs h userExt hi).toContracts
      (gzrpGLA prog gEnv m0 os0 false))
    (HDT : GzrpGSegDHyp prog gEnv m0 os0 true (gzrpGetsSpecs h userExt hi).toTermSpecs.toContracts
      (gzrpGLA prog gEnv m0 os0 true)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract :=
  gzrp_gzgets_safeC h hi
    (gzrp_gets_segC h rfl rfl rfl rfl rfl (fun _ _ _ _ hp => ⟨hp, fun _ _ _ hq => hq⟩) HDS)
    (gzrp_gets_segC h rfl rfl rfl rfl rfl (fun _ _ _ hb hp => ⟨⟨hb rfl, hp⟩, fun _ _ _ hq => hq⟩) HDT)

end Zlib.Proof.GzreadPub
