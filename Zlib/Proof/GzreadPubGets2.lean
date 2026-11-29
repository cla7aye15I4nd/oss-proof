import Zlib.Proof.GzreadPubGets1

/-! # `gzgets`: the body up to the mode test (`Zlib.Proof.GzreadPubGets2`)

The loop annotation `LA` (invariant and measure of the do-while loop) is a parameter: the tail
continuation `GzrpGetsTailHyp` is stated for it. -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

/-- Annotation of `gzgets` (its only loop is the do-while loop). -/
def gzrpGCfg (LA : LoopAnn) : AnnConfig := { loops := fun _ => some LA }

def gzrpGetsTail (LA : LoopAnn) : List AnnStmt :=
  match annotateCStmt (gzrpGCfg LA) gzreadTU_fn_gzgets.body with
  | .block ss => ss.drop 7
  | _ => []

theorem gzrp_vcBranch_ite {c : Prop} [Decidable c] {A B : Prop} (hA : c → A) (hB : ¬ c → B) :
    vcBranch (.int .i32 (if c then (1 : BitVec IntKind.i32.bits) else 0)) A B := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (hA hc)
  · simp only [hc, ↓reduceIte]; exact vcBranch_int_eq_zero rfl (hB hc)

theorem gzrp_gets_i32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .lt ∨ op = .eq) {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
    exact ⟨trivial, hk⟩

theorem gzrp_vcReturn_null {m : Mem} {ty : CTy} {onVoid : Prop} {K : Val → CTy → Prop}
    (hptr : ty.isPtr = true) (hnv : ty.isVoid = false) (hk : K .null ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.int .i32 0) K) := by
  rw [hnv]; exact vcCast_zero_ptr hptr hk

/-- Caller-buffer facts carried through the `gzgets` tail: `len ≥ 1`, the buffer writable for `len` bytes,
apart from `errno` / `strerror` and from the handle's owned blocks. -/
def GzrpGetsBuf (m : Mem) (os : OSState) (gw : GzWitness) (b : BlockId) (o : Int64)
    (bv : BitVec 32) : Prop :=
  1 ≤ bv.toInt ∧ Writable m (.ptr b o) (Int32.ofBitVec bv).toNatClampNeg ∧
    DisjointFrom (.ptr b o) (fun x => x = os.errnoBlk ∨ os.strerrorBlk = some x) ∧
    DisjointFrom (.ptr b o) (fun x => x ∈ gw.ownedList)

abbrev gzrpGRegs (gz b : BlockId) (o : Int64) (bv : BitVec 32) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("eol", .undef, (CTy.int IntKind.u8).ptr),
    ("str", .undef, (CTy.int IntKind.i8).ptr), ("n", .undef, CTy.int IntKind.u32),
    ("left", .undef, CTy.int IntKind.u32), ("len", .int .i32 bv, CTy.int IntKind.i32),
    ("buf", .ptr b o, (CTy.int IntKind.i8).ptr), ("file", .ptr gz 0, CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr)]

/-- Named continuation: `gzgets` after the argument and mode tests, for a read-mode handle, a non-null
writable buffer and `len ≥ 1`. -/
def GzrpGetsTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (b : BlockId) (o : Int64) (bv : BitVec 32) (k : ContPost),
    LibGlobalsOk prog gEnv m0 os0 m os → GzStateInv prog.tags gEnv m gw →
    HeapBlocksFreshFromLib m0 os0 gw.ownedList → OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) →
    GzStrmMsgSafe prog.tags m os gw.gzBid →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpGetsBuf m os gw b o bv →
    (strict = true → os.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr k
      { regs := gzrpGRegs gw.gzBid b o bv, stack := [], mem := m, os := os } (gzrpGetsTail LA)

theorem gzrp_gets_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn}
    (HT : GzrpGetsTailHyp prog gEnv m0 os0 strict contracts LA)
    {m : Mem} {os : OSState} {args : List Val}
    (hty : ∀ pv ∈ gzreadTU_fn_gzgets.params.zip (args.take gzreadTU_fn_gzgets.params.length),
      ValScalarTyped pv.1.ty pv.2)
    (hpre : GzrpGetsPre prog gEnv m0 os0 m os args)
    (hbud : strict = true → os.readBudget.isSome = true) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv gzreadTU_fn_gzgets.retTy
      (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os args)
      (fnEntryState gzreadTU_fn_gzgets m os args) (annotateCStmt (gzrpGCfg LA) gzreadTU_fn_gzgets.body) := by
  obtain ⟨hlib, ⟨file, buf, bv, rfl, hext, hdE, hdO⟩, file', hfile, hcase⟩ := hpre
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hfile
  subst hfile
  have hbuf : buf = .null ∨ ∃ b o, buf = .ptr b o := by
    have := hty ((gzreadTU_fn_gzgets.params)[1]'(by decide), buf) (by simp [gzreadTU_fn_gzgets])
    simp only [gzreadTU_fn_gzgets, ValScalarTyped] at this
    cases buf <;> first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ |
      (simp [CTy.unqual] at this)
  dsimp only [gzreadTU_fn_gzgets, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    gzrpGCfg]
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, List.any, Bool.false_eq_true, Bool.or_false, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  simp only [List.map, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  have hne : file ≠ .undef := by
    rcases hcase with rfl | ⟨_, rfl, _⟩ <;> exact fun h => Val.noConfusion h
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_logOr_mk, vcExprR_logOr_mk,
    vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hne, ?_⟩
  rw [vcExprR_lit_mk]
  rcases hcase with rfl | ⟨gw, rfl, hinv, hfresh, hsv, hsafe⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide)
      (vcBranch_int_ne_zero (by decide) ?_)))
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine gzrp_vcReturn_null rfl rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact ⟨⟨Or.inl rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩, fun _ _ hr => hr⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    have hbne : buf ≠ .undef := by rcases hbuf with rfl | ⟨_, _, rfl⟩ <;> exact fun h => Val.noConfusion h
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      vcVarCont_some, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨hbne, ?_⟩
    rw [vcExprR_lit_mk]
    rcases hbuf with rfl | ⟨b, o, rfl⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide)
        (vcBranch_int_ne_zero (by decide) ?_)))
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine gzrp_vcReturn_null rfl rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact ⟨⟨Or.inl rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩, fun _ _ hr => hr⟩
    refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_))
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine gzrp_gets_i32_cmp (Or.inl rfl) ?_
    have h1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
    erw [h1]
    refine gzrp_vcBranch_ite (fun c => ?_) (fun c => ?_)
    · refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine gzrp_vcReturn_null rfl rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact ⟨⟨Or.inl rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩, fun _ _ hr => hr⟩
    have hlen : 1 ≤ bv.toInt := by
      refine Classical.byContradiction fun hn => c ?_
      simp [Sem.cmpOrd]; omega
    have hwr : Writable m (.ptr b o) (Int32.ofBitVec bv).toNatClampNeg := by
      rcases hext with h1 | h1 | h1 | h1
      · exact absurd h1 (fun h => Val.noConfusion h)
      · exact absurd h1 (fun h => Val.noConfusion h)
      · rw [Int32.lt_iff_toInt_lt, Int32.toInt_ofBitVec] at h1
        exact absurd h1 (by simp; omega)
      · exact h1
    refine vcBranch_int_eq_zero rfl ?_
    gz_assign_state
    have hinv0 := hinv
    rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, _, _, _,
      f1, _, _, _, _, _, _, _, _, _, _, _, _, b1, _⟩
    have hok_g := gzStateLayoutOK_of_init h
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
        (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))) :=
      (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
        (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    gz_read h, hsat, "mode"
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_ne ?_
    rcases b1 with rfl | rfl
    · refine vcBranch_int_eq_zero rfl ?_
      exact HT m os gw b o bv _ hlib hinv0 hfresh hsv hsafe f1 ⟨hlen, hwr, hdE, hdO gw rfl hinv0 f1⟩ hbud rfl
    · refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine gzrp_vcReturn_null rfl rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact ⟨⟨Or.inl rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩, fun _ _ hr => hr⟩

end Zlib.Proof.GzreadPub

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi

theorem gzrp_gzgets_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (LAS LAT : LoopAnn)
    (HTS : GzrpGetsTailHyp prog gEnv m0 os0 false specs.toContracts LAS)
    (HTT : GzrpGetsTailHyp prog gEnv m0 os0 true specs.toTermSpecs.toContracts LAT) :
    vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gzgets
      (annotateCStmt (gzrpGCfg LAS) gzreadTU_fn_gzgets.body) (annotateCStmt (gzrpGCfg LAT) gzreadTU_fn_gzgets.body)
      (GzrpGetsPre prog gEnv m0 os0) (GzrpGetsPost prog gEnv m0 os0) := by
  intro m os args hty _ hpre
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig specs.toContracts
      (prog.fnStatics gzreadTU_fn_gzgets.name ++ prog.globalEnv) gzreadTU_fn_gzgets.retTy _
      (fnEntryState gzreadTU_fn_gzgets m os args) _
    rw [show prog.fnStatics gzreadTU_fn_gzgets.name = [] from h.prog_fnStatics_gzgets, List.nil_append,
      h.base.globalEnv_eq]
    exact gzrp_gets_body h HTS hty hpre (fun h => absurd h (by decide))
  · show vcStmtGen true prog zlibPointerConfig specs.toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gzgets.name ++ prog.globalEnv) gzreadTU_fn_gzgets.retTy _
      (fnEntryState gzreadTU_fn_gzgets m os args) _
    rw [show prog.fnStatics gzreadTU_fn_gzgets.name = [] from h.prog_fnStatics_gzgets, List.nil_append,
      h.base.globalEnv_eq]
    exact gzrp_gets_body h HTT hty hpre (fun _ => hbud)

/-- `H_gzgets` (`ContractSafe` of `gzgets`) from the tail continuation (both modes, for loop annotations
`LAS` / `LAT`) and W10. -/
theorem gzrp_gzgets_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (LAS LAT : LoopAnn)
    (HTS : GzrpGetsTailHyp prog gEnv m0 os0 false specs.toContracts LAS)
    (HTT : GzrpGetsTailHyp prog gEnv m0 os0 true specs.toTermSpecs.toContracts LAT) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract :=
  gzrp_gzgets_safeOfVC h hW10 (gzrp_gzgets_vc h specs LAS LAT HTS HTT)

end Zlib.Proof.GzreadPub
