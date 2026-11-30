import Zlib.Proof.Gzread.Api.Fread1
import Zlib.Proof.Gzwrite.Wr.Room

/-! # `gzfread` tail: `len = nitems * size;`, the overflow test, `return len ? gz_read(…) / size : 0;`
(`Zlib.Proof.GzreadApiFread2`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

theorem gzra_vcBinary_u64_div {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 64} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u64) (ht2 : t2.intKind? = some .u64) (hb : b.toNat ≠ 0) {K : Val → CTy → Prop}
    (hk : K (.int .u64 (BitVec.ofNat 64 (a.toNat / b.toNat))) (.int .u64)) :
    vcBinary cfg tags m .div (.int .u64 a) t1 (.int .u64 b) t2 K := by
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, false_implies, and_true]
  have e : ((a.toNat : Int).tdiv (b.toNat : Int)) = ((a.toNat / b.toNat : Nat) : Int) := rfl
  refine ⟨by exact_mod_cast hb, ?_⟩
  rw [e, BitVec.ofInt_natCast]; exact hk

theorem gzra_coerce_read64 {m : Mem} (gz : BlockId) {bufPtr : Val} (hbufT : ValScalarTyped gzraVoidpTy bufPtr)
    (len : BitVec 64) (t1 t2 t3 : CTy) :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_read.params.map (·.ty)) false
      [(.ptr gz 0, t1), (bufPtr, t2), (.int .u64 len, t3)] = some [.ptr gz 0, bufPtr, .int .u64 len] := by
  have h1 : Sem.castVal m (.typedef "gz_statep" (.ptr gzStateAnonTy)) (.ptr gz 0) = some (.ptr gz 0) :=
    (vst_ptr (ty := .typedef "gz_statep" (.ptr gzStateAnonTy)) gz 0).castVal_self m
  have h2 := hbufT.castVal_self m
  have h3 : Sem.castVal m (.typedef "z_size_t" (.int .u64)) (.int .u64 len) = some (.int .u64 len) :=
    ValScalarTyped.castVal_self m (ty := .typedef "z_size_t" (.int .u64)) (@Exists.intro (BitVec IntKind.u64.bits) _ len rfl)
  dsimp only [gzreadTU_fn_gz_read, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard,
    Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure, List.take, List.drop]
  rw [h1, h2, h3]; rfl

theorem gzra_freadExtra_get {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState} {file buf : Val}
    {size nitems : BitVec 64}
    (h : GzraFreadExtra prog gEnv m os [buf, .int .u64 size, .int .u64 nitems, file]) :
    (file = .null ∨ size.toNat * nitems.toNat = 0 ∨ size.toNat * nitems.toNat ≥ 1 <<< 64 ∨
      Writable m buf (size.toNat * nitems.toNat)) ∧
    DisjointFrom buf (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (∀ gw : GzWitness, file = .ptr gw.gzBid 0 → GzStateInv prog.tags gEnv m gw →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      DisjointFrom buf (fun b => b ∈ gw.ownedList)) := by
  obtain ⟨b', s', n', f', he, h1, h2, h3⟩ := h
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, hs, hn, rfl⟩ := he
  cases hs; cases hn
  exact ⟨h1, h2, h3⟩

/-- `return 0;` (as `z_size_t`) from a reached state of `gzfread`. -/
theorem gzra_fread_ret0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {k : ContPost}
    {m : Mem} {os : OSState} {buf : Val} {size nitems : BitVec 64} {gw : GzWitness} {m1 : Mem} {os1 : OSState}
    {gw1 : GzWitness}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (St : GzraRdStR prog gEnv m0 os0 (gzraBufSet m [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] 0)
      m os gw m1 os1 gw1)
    (hk : k.onReturn = (fnEntryPost gzreadTU_fn_gzfread (GzraPostWR gzraRetU64W 3 0 prog gEnv m0 os0) m os
      [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0]).onReturn)
    (v : Val) (hv : ∃ r : BitVec 64, v = .int .u64 r) :
    k.onReturn v m1 os1 := by
  obtain ⟨r, rfl⟩ := hv
  rw [hk]
  obtain ⟨_, F, hinv1, _, hb1, hb2, hR⟩ := St
  refine ⟨⟨⟨r, rfl⟩, hb1, hb2, Or.inr ⟨gw.gzBid, rfl, hmode, fun gwX hgX hiX _ => ?_⟩⟩, fun gb hg hr => ?_⟩
  · have e := GzStateInvBase.gzr_witness_unique hgw hiX hgX.symm hmode
    subst e
    exact ⟨gw1, F, hinv1⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at hg
    obtain ⟨rfl, -⟩ := hg; exact hR hr

theorem gzra_fread_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cE cR : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (hcR : contracts "gz_read" = some cR) (hsymR : cR.sym = "gz_read") (hretR : cR.retTy = gzreadTU_fn_gz_read.retTy)
    (hptR : cR.paramTys = gzreadTU_fn_gz_read.params.map (·.ty)) (hvaR : cR.variadic = false)
    (HR : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzReadPre prog gEnv m0 os0 m1 os1 args →
      cR.pre m1 os1 args ∧ ∀ rv m2 os2, cR.post m1 os1 args rv m2 os2 → FrozenGzReadPostCohSH prog gEnv m0 os0 m1 os1 args rv m2 os2) :
    GzraFreadTailHyp prog gEnv m0 os0 strict contracts := by
  intro m os buf size nitems gw k m1 gw1 hgw hmode hext St hsub hR hbufT hbud hk
  have St0 : GzraRdStR prog gEnv m0 os0 (gzraBufSet m [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] 0)
      m os gw m1 os gw1 := gzra_rdStR_of_USt St hR
  have hg1 : gw1.gzBid = gw.gzBid := St.2.2.2.1
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  obtain ⟨hwr, hdjE, hdjO⟩ := gzra_freadExtra_get hext
  have hdjO' := hdjO gw rfl hgw hmode
  have hfp := St.2.1.1.2.2.2.2.2.2.2.2.2.2.1
  unfold gzraFreadRest
  dsimp only [gzreadTU_fn_gzfread, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  -- `len = nitems * size;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBinary
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, vcIntBinOp, valIntNum, Sem.ofIntCast]
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, vcCast_int rfl ?_⟩
  simp only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨_, rfl⟩, vcBindVal_u64 fun bv hbv => ?_⟩
  subst hbv
  simp only [string_beq_eq_decide, decide_true, decide_false, ↓reduceIte, RegEnv.set, String.reduceEq,
    Bool.false_eq_true]
  have hsplit : ∀ b, (m.blocks b).isSome = true → b ∈ gw.ownedList ∨ b ∈ gw1.ownedList ∨ False ∨ b = os.errnoBlk ∨
      os.strerrorBlk = some b ∨ os.strerrorBlk = some b → ¬ (∃ o, buf = .ptr b o) := by
    intro b _ hbad ⟨o, ho⟩
    subst ho
    rcases hbad with h1 | h1 | h1 | h1 | h1 | h1
    · exact hdjO' b rfl h1
    · exact hdjO' b rfl (hsub b h1)
    · exact h1
    · exact hdjE b rfl (Or.inl h1)
    · exact hdjE b rfl (Or.inr h1)
    · exact hdjE b rfl (Or.inr h1)
  have hdj1 : DisjointFrom buf (fun b => b ∈ gw1.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) :=
    fun b hb hbad => hbad.elim (fun h1 => hdjO' b hb (hsub b h1)) (fun h2 => hdjE b hb h2)
  -- `return len ? gz_read(state, buf, len) / size : 0;` when the product does not wrap
  have HN : (size = 0 ∨ (BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat = nitems.toNat) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzraSizeTy k
        { regs := gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf (.int .u64 (nitems * size)) size nitems, stack := [], mem := m1, os := os }
        [.returnStmt (some (.cond (.var "len") (.binary .div (.call (.var "gz_read") [.var "state", .var "buf", .var "len"])
          (.var "size")) (.lit 0)))] := by
    intro hsafe
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_cond_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    by_cases hl0 : nitems * size = 0
    · rw [hl0]
      refine vcBranch_int_eq_zero rfl ?_
      rw [vcExprR_lit_mk]
      refine vcReturn_int (k := .u64) rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact gzra_fread_ret0 hgw hmode St0 hk _ ⟨_, rfl⟩
    refine vcBranch_int_ne_zero hl0 ?_
    have hsz0 : size.toNat ≠ 0 := fun h0 => hl0 (by
      have : size = 0 := BitVec.eq_of_toNat_eq (by simpa using h0)
      subst this; simp)
    have hq : (BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat = nitems.toNat := by
      rcases hsafe with h0 | h0
      · exact absurd (by rw [h0]; rfl) hsz0
      · exact h0
    have hx : (nitems * size).toNat = (nitems.toNat * size.toNat) % 2 ^ 64 := BitVec.toNat_mul _ _
    have hxl : (nitems * size).toNat < 2 ^ 64 := BitVec.isLt _
    have hdiv : (nitems * size).toNat / size.toNat = nitems.toNat := by
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxl)] at hq
    have h1 := Nat.div_mul_le_self ((nitems * size).toNat) size.toNat
    rw [hdiv] at h1
    have h2 : (nitems * size).toNat ≤ nitems.toNat * size.toNat := by rw [hx]; exact Nat.mod_le _ _
    have heq : (nitems * size).toNat = size.toNat * nitems.toNat := by
      rw [Nat.mul_comm]; exact Nat.le_antisymm h2 h1
    have hl0' : (nitems * size).toNat ≠ 0 := fun h0 => hl0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hWm : Writable m buf (nitems * size).toNat := by
      rw [heq]
      rcases hwr with hn | h0 | hge | hw
      · cases hn
      · exact absurd (heq.trans h0) hl0'
      · exfalso; simp only [Nat.reduceShiftLeft] at hge; omega
      · exact hw
    have hwr1 : (nitems * size).toNat = 0 ∨ Writable m1 buf (nitems * size).toNat := by
      right
      obtain ⟨bb, off, blk, rfl, hbm, hperm, hin⟩ := hWm
      have heq' : m1.blocks bb = m.blocks bb :=
        hfp.1 bb (by simp [hbm]) (fun hbad => hsplit bb (by simp [hbm]) hbad ⟨off, rfl⟩)
      exact ⟨bb, off, blk, rfl, heq'.trans hbm, hperm, hin⟩
    rw [vcExprR_binary_mk, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_read ?_
    (try dsimp only [CTy.unqual]); rw [hcR]
    refine ⟨hsymR, hretR.symm, by rw [hptR], hvaR.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, ?_, ?_⟩
    · rcases hbufT with h0 | ⟨b, o, h0⟩ <;> (subst h0; exact Val.noConfusion)
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hptR, hvaR, gzra_coerce_read64 gw.gzBid hbufT (nitems * size)]
    dsimp only
    have hpreR : GzReadPre prog gEnv m0 os0 m1 os [.ptr gw.gzBid 0, buf, .int .u64 (nitems * size)] :=
      ⟨gw1, buf, _, by rw [hg1], St.1, hwr1, hdj1⟩
    refine ⟨(HR _ _ _ hbud hpreR).1, fun rv m2 os2 hpo => ?_⟩
    have hpoSH := (HR _ _ _ hbud hpreR).2 rv m2 os2 hpo
    obtain ⟨r, gw2, hrv, _, hinvI, _, _, hb1, hb2, F2⟩ :=
      hpoSH.1 gw1 buf (nitems * size) (by rw [hg1]) St.1
    subst hrv
    rw [vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [hretR]
    refine gzra_vcBinary_u64_div rfl rfl hsz0 ?_
    refine vcReturn_int (k := .u64) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    have FT := gzrd_frozenStep_trans hown St.2.1 F2
    have FT' := gzrd_frozenStep_mono (Y := gzraBufSet m [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] 0)
      (fun b hb => by
        rcases hb with hf | ⟨_, hpb⟩
        · exact hf.elim
        · refine ⟨hpb, ?_⟩
          obtain ⟨bb, off, blk, hbq, hbm, hperm, _⟩ := hWm
          subst hbq
          simp only [PtrBlock, Option.some.injEq] at hpb
          subst hpb
          exact ⟨blk, hbm, hperm⟩) FT
    have St2 : GzraRdStR prog gEnv m0 os0 (gzraBufSet m [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] 0)
        m os gw m2 os2 gw2 :=
      ⟨gzrd_stepPre_of_post F2.1, FT', hinvI St.2.2.1, F2.1.2.2.1.trans hg1,
        fun rb h => let ⟨rb1, h1, l1⟩ := St.2.2.2.2.1 rb h; let ⟨rb2, h2, l2⟩ := hb1 rb1 h1; ⟨rb2, h2, Nat.le_trans l2 l1⟩,
        fun h => hb2 (St.2.2.2.2.2 h), fun hr => hpoSH.2 gw.gzBid buf _ rfl (hR hr)⟩
    exact gzra_fread_ret0 hgw hmode St2 hk _ ⟨_, rfl⟩
  -- the error block
  obtain ⟨hblk, hpath, ⟨err, herr⟩, _, _⟩ := gzrp_ungetc_fields St.2.2.1
  rw [hg1] at hblk hpath herr
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl herr
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv
  have HG : ∀ K' : ContPost, (∀ m'' gw3,
      GzraRdStR prog gEnv m0 os0 (gzraBufSet m [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] 0) m os gw m'' os gw3 →
      K'.normal { regs := gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf (.int .u64 (nitems * size)) size nitems, stack := [], mem := m'', os := os }) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv gzraSizeTy K'
        { regs := gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf (.int .u64 (nitems * size)) size nitems, stack := [], mem := m1, os := os }
        (.expr ((CExpr.var "gz_error").call [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 2)).paren,
          CExpr.strLit "request does not fit in a size_t"])) := by
    intro K' HK
    rw [vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    simp only [CTy.unqual]
    rw [hcE]
    refine ⟨hsymE, by rw [hretE]; rfl, by rw [hptE], by rw [hvaE]; rfl, ?_⟩
    unfold vcCallArgs
    unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    unfold vcCallArgs
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    unfold vcCallArgs
    rw [vcExprR_strLit_mk]
    refine ⟨by decide, fun sb hle base => ?_⟩
    unfold vcCallArgs
    simp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hptE, hvaE]; erw [gzra_coerce_gz_error_m2]
    dsimp only
    obtain ⟨hro, hcs⟩ := gzra_strLit_alloc (s := "request does not fit in a size_t") (by decide) (by decide)
      (base := base) hle (by decide)
    have hpreE := gzErrorCorePre_after_strLit
      (gzErrorCorePre_of_inv (BitVec.ofInt 32 (-2)) St.1.1 St.1.2.1 St.1.2.2.2.1) hro (m1.fresh sb hle) hcs
    rw [hg1] at hpreE
    obtain ⟨hp2, hk2⟩ := HE _ _ _ hbud hpreE
    refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
    try dsimp only
    have hpoE := hk2 rv2 m'' os'' hpo2
    rw [← hg1] at hpoE
    obtain ⟨gw3, hos, F, hp, hh⟩ := gzra_gzErrorStr_step h (s := "request does not fit in a size_t") (by decide)
      (by decide) (ev := BitVec.ofInt 32 (-2)) (by decide) St.1 (by decide) sb hle base hpoE
    subst hos
    have St3 := gzra_rdSt_step hown St0 F (GzStateInvBase.tighten St.2.2.1 F.1.2.2.2.2.1 hp hh)
      (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id
      (by
        rw [← hg1]
        obtain ⟨gb1, hgb1, _⟩ := St.2.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
        exact gzra_rest_gzErrorVia h (by rw [hgb1]; rfl) (hro.2.1 _ (lt_nextBlock_of_some hgb1))
          (by rw [St.1.1.2.2.errnoBlkEq]; exact (St.1.2.2.2.1 gw1.gzBid (by simp [GzWitness.ownedList])).2)
          hpoE F.1.2.2.2.2.1 F.1.2.2.1)
    exact HK m'' gw3 St3
  have HRet : ∀ (K : ContPost), K.onReturn = k.onReturn → ∀ m'' gw3,
      GzraRdStR prog gEnv m0 os0 (gzraBufSet m [buf, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] 0) m os gw m'' os gw3 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzraSizeTy
        { normal := fun s' => K.normal (s'.exitBlock (gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf (.int .u64 (nitems * size)) size nitems).length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock (gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf (.int .u64 (nitems * size)) size nitems).length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock (gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf (.int .u64 (nitems * size)) size nitems).length 0),
          onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock (gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf (.int .u64 (nitems * size)) size nitems).length 0) }
        { regs := gzraFreadRegs gw.gzBid (.ptr gw.gzBid 0) buf (.int .u64 (nitems * size)) size nitems, stack := [], mem := m'', os := os }
        [.returnStmt (some (CExpr.lit 0))] := fun K hK m'' gw3 St3 => by
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int (k := .u64) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact gzra_fread_ret0 hgw hmode St3 (hK.trans hk) _ ⟨_, rfl⟩
  -- `if (size && len / size != nitems) { … }`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  by_cases hs0 : size = 0
  · subst hs0
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HN (Or.inl rfl)))
  refine vcBranch_int_ne_zero hs0 ?_
  have hsz0 : size.toNat ≠ 0 := fun h0 => hs0 (BitVec.eq_of_toNat_eq (by simpa using h0))
  rw [vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine gzra_vcBinary_u64_div rfl rfl hsz0 ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine gzww_vcBinary_u64_cmp (Or.inr (Or.inl rfl)) rfl rfl ?_
  by_cases hq : (BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat = nitems.toNat
  · have hc : Sem.cmpOrd .ne ((BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat : Int)
        (nitems.toNat : Int) = false := by rw [hq]; unfold Sem.cmpOrd; simp
    erw [hc]
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HN (Or.inr hq)))
  have hc : Sem.cmpOrd .ne ((BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat : Int)
      (nitems.toNat : Int) = true := by
    have hq' : ((BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat : Int) ≠ (nitems.toNat : Int) := by
      exact_mod_cast hq
    unfold Sem.cmpOrd; exact decide_eq_true (by simpa using hq')
  erw [hc]
  refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq ?_
  rw [gzra_toInt32 he1 he2]
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have h5 : (BitVec.ofInt 32 (-5)).toInt = -5 := by decide
  rw [h0]
  refine gzra_vcBranch_ite (fun c1 => ?_) (fun c1 => ?_)
  · exact vcBranch_int_ne_zero (by decide) (HG _ (fun m'' gw3 St3 => by refine HRet _ ?_ m'' gw3 St3; rfl))
  · rw [vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    refine vcBinary_i32_eq ?_
    rw [gzra_toInt32 he1 he2, h5]
    refine gzra_vcBranch_ite (fun c2 => ?_) (fun c2 => ?_)
    · exact vcBranch_int_ne_zero (by decide) (HG _ (fun m'' gw3 St3 => by refine HRet _ ?_ m'' gw3 St3; rfl))
    · refine vcBranch_int_eq_zero rfl (HRet _ ?_ m1 gw1 St0); rfl

end Zlib.Proof.GzreadApi
