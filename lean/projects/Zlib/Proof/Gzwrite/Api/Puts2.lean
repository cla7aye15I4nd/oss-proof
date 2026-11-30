import Zlib.Proof.Gzwrite.Api.Fwrite3

/-! # `gzputs` body, tail (`Zlib.Proof.GzwriteApiPuts2`)

`gzwa_puts_tail`: `len = strlen(s); if ((int)len < 0 || (unsigned)len != len) { gz_error(state, Z_STREAM_ERROR,
"string length does not fit in int"); return -1; }  put = gz_write(state, s, len);
return len && put == 0 ? -1 : (int)put;` (closes `GzwaPutsTailHyp`); `gzwaPutsSpecC`: the `gzputs` body spec. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_mem_clear_msg3' {gw : GzWitness} {b : BlockId}
    (h : b ∈ ({ gw with msg? := none } : GzWitness).ownedList) : b ∈ gw.ownedList := by
  dsimp only [GzWitness.ownedList] at h ⊢
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ List.mem_cons_self
  rcases List.mem_cons.mp h with h | h
  · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa using hx)))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

private theorem gzwa_strlen_go_bytes (blk : Block) (start : Nat) :
    ∀ k i len, blk.size - i = k → start ≤ i → Mem.strlenAt.go blk start i = some len →
      ∀ j, i ≤ j → j < start + len → ∃ u : UInt8, blk.bytes j = .byte u := by
  intro k
  induction k with
  | zero =>
    intro i len hk _ hgo
    have hge : ¬ (i < blk.size) := by omega
    rw [Mem.strlenAt.go] at hgo
    simp [hge] at hgo
  | succ k' ih =>
    intro i len hk hsi hgo j hij hj
    have hlt : i < blk.size := by omega
    rw [Mem.strlenAt.go] at hgo
    simp only [hlt, ↓reduceDIte] at hgo
    cases hcb : blk.bytes i with
    | byte u =>
      rw [hcb] at hgo
      split at hgo
      · cases hgo; omega
      · by_cases hje : j = i
        · subst hje; exact ⟨u, hcb⟩
        · exact ih (i + 1) len (by omega) (by omega) hgo j (by omega) hj
      · cases hgo
    | undef | ptrFrag _ _ _ | fnFrag _ _ => simp [hcb] at hgo

theorem gzwa_readable_of_strlen {m : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h : m.strlenAt b off = some len) : Readable m (.ptr b off) len := by
  obtain ⟨blk, hb, h0, hlt, _⟩ := strlenAt_spec h
  have h1 := h; unfold Mem.strlenAt at h1; rw [hb] at h1; dsimp only [Bind.bind, Option.bind] at h1
  have hle_sz : off.toInt.toNat ≤ blk.size := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  have hcond : (0 ≤ off.toInt && off.toInt.toNat ≤ blk.size) = true := by
    rw [decide_eq_true h0, decide_eq_true hle_sz]; rfl
  rw [hcond] at h1
  change Mem.strlenAt.go blk off.toInt.toNat off.toInt.toNat = some len at h1
  refine ⟨b, off, blk, rfl, hb, ?_, fun i hi => gzwa_strlen_go_bytes blk _ _ _ len rfl (Nat.le_refl _) h1 _
    (Nat.le_add_right _ _) (by omega)⟩
  unfold Mem.inBounds; rw [decide_eq_true h0, decide_eq_true (by omega : off.toInt.toNat + len ≤ blk.size)]; rfl

theorem gzwa_vcCast_u64_i32 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .i32) {a : BitVec 64}
    {K : Val → CTy → Prop} (hk : K (.int .i32 (BitVec.ofNat 32 a.toNat)) ty) : vcCast m ty (.int .u64 a) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true,
    ↓reduceIte, BitVec.ofInt_natCast] using hk)

theorem gzwa_vcCast_u64_u32 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .u32) {a : BitVec 64}
    {K : Val → CTy → Prop} (hk : K (.int .u32 (BitVec.ofNat 32 a.toNat)) ty) : vcCast m ty (.int .u64 a) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true,
    ↓reduceIte, BitVec.ofInt_natCast] using hk)

private theorem gzwa_vcBinary_i32_lt' {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .lt a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
  exact ⟨trivial, hk⟩

theorem gzwa_vcBinary_u32_u64_ne {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 32} {b : BitVec 64}
    {t2 : CTy} (ht2 : t2.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .ne (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .u32 a) (.int .u32) (.int .u64 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; rw [ht2]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

theorem gzwa_vcBinary_i32_lt0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 32}
    {K : Val → CTy → Prop} (h1 : a.toInt < 0 → K (.int .i32 1) (.int .i32))
    (h0 : ¬ a.toInt < 0 → K (.int .i32 0) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .i32 a) (.int .i32) (.int .i32 0) (.int .i32) K := by
  refine gzwa_vcBinary_i32_lt' (b := (0 : BitVec 32)) ?_
  have hz : (0 : BitVec 32).toInt = 0 := by decide
  by_cases h : a.toInt < 0
  · have hc : Sem.cmpOrd .lt a.toInt (0 : BitVec 32).toInt = true := by rw [hz]; simp [Sem.cmpOrd, h]
    rw [hc]; exact h1 h
  · have hc : Sem.cmpOrd .lt a.toInt (0 : BitVec 32).toInt = false := by rw [hz]; simp [Sem.cmpOrd, h]
    rw [hc]; exact h0 h

theorem gzwa_vcBinary_u32_u64_ne' {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 32} {b : BitVec 64}
    {t2 : CTy} (ht2 : t2.intKind? = some .u64) {K : Val → CTy → Prop}
    (h1 : a.toNat ≠ b.toNat → K (.int .i32 1) (.int .i32)) (h0 : a.toNat = b.toNat → K (.int .i32 0) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .u32 a) (.int .u32) (.int .u64 b) t2 K := by
  apply gzwa_vcBinary_u32_u64_ne ht2
  by_cases h : a.toNat = b.toNat
  · have hc : Sem.cmpOrd .ne (a.toNat : Int) (b.toNat : Int) = false := by rw [h]; unfold Sem.cmpOrd; simp
    rw [hc]; exact h0 h
  · have hc : Sem.cmpOrd .ne (a.toNat : Int) (b.toNat : Int) = true := by
      have hq' : (a.toNat : Int) ≠ (b.toNat : Int) := by exact_mod_cast h
      unfold Sem.cmpOrd; exact decide_eq_true (by simpa using hq')
    rw [hc]; exact h1 h

theorem gzwa_vcBinary_u64_eq0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {t1 : CTy}
    (ht1 : t1.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk0 : a = 0 → K (.int .i32 1) (.int .i32)) (hk1 : a ≠ 0 → K (.int .i32 0) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u64 a) t1 (Sem.ofIntCast .i32 0) (.int .i32) K := by
  have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, true_and]
  have h0 : (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toNat = 0 := by decide
  rw [h0]
  by_cases ha : a = 0
  · subst ha; exact hk0 rfl
  · have hc : Sem.cmpOrd BinOp.eq (a.toNat : Int) ((0 : Nat) : Int) = false := by
      unfold Sem.cmpOrd
      simp only [decide_eq_false_iff_not, beq_iff_eq]
      intro he; exact ha (BitVec.eq_of_toNat_eq (by simp at he; simp [he]))
    rw [hc]; exact hk1 ha

theorem gzwa_puts_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_write" = some Wc.spec.toCallContract)
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (hlu_s : contracts "strlen" = (gzlibLibcSpecEnv h userExt).toContracts "strlen") :
    GzwaPutsTailHyp prog gEnv m0 os0 contracts := by
  intro m os gw sPtr k m3 hpre hinv0 hmode hlib3 F he hrest3 hk
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  -- the string argument
  have hpre0 := hpre
  obtain ⟨_, file, hfile, hcase⟩ := hpre
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hfile; subst hfile
  rcases hcase with ⟨hn, _⟩ | ⟨gw', hgw', hinv', _, _, _, ⟨s', hargs', hdj, hcs⟩, _⟩
  · cases hn
  simp only [Val.ptr.injEq, and_true] at hgw'
  have hgg : gw' = gw := gzWitness_eq_of_inv hgw'.symm hinv' hinv0
  subst hgg
  simp only [List.cons.injEq, true_and, and_true] at hargs'
  subst hargs'
  rcases hcs with hn | ⟨sb, soff, slen, rfl, hsl⟩
  · cases hn
  have F0 := F
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, hfp, _, _, _⟩, _⟩ := F0
  have hsb3 : m3.blocks sb = m.blocks sb := by
    obtain ⟨blk, hbm, _⟩ := strlenAt_spec hsl
    exact hfp.1 sb (by simp [hbm]) (fun hbad => hdj sb rfl (by
      rcases hbad with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inl (gzwa_mem_clear_msg3' h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inr h1)))
  have hsl3 : m3.strlenAt sb soff = some slen := by rw [strlenAt_of_blocks_eq hsb3]; exact hsl
  have hdj3 : DisjointFrom (.ptr sb soff) (fun b => b ∈ ({ gw' with msg? := none } : GzWitness).ownedList ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b) := fun b hb hbad =>
    hdj b hb (hbad.elim (fun h1 => Or.inl (gzwa_mem_clear_msg3' h1)) Or.inr)
  dsimp only [gzwaPutsTail, gzwriteTU_fn_gzputs, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  -- len = strlen(s);
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard
  dsimp only [gzwaPutsRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  unfold vcExprR; unfold vcExprR
  dsimp only [gzwaPutsRegs, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_strlen ?_
  try dsimp only [CTy.unqual]
  rw [hlu_s]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [gzwaPutsRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [HAppend.hAppend, Append.append, List.append, List.reverse, List.reverseAux, CTy.decay,
    CallSpec.toCallContract, strlenSpec, CallSpec.of_ext, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, List.length,
    List.drop, List.map, bind, Option.bind, pure, Pure.pure, ↓reduceIte, gzlibLibcSpecEnv, SpecEnv.toContracts,
    Option.map]
  refine ⟨⟨sb, soff, slen, rfl, hsl3⟩, ?_⟩
  rintro rv_len m10 os10 ⟨hmu10, hos10, _, _, hargs10, _, hret10⟩
  subst os10; cases hargs10
  have := hret10 slen hsl3; subst this
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false,
    ↓reduceIte]
  refine ⟨by decide, rfl, rfl, ?_⟩
  apply vcCast_u64
  refine ⟨vst_int _, vcBindVal_u64 fun lenBv hlenBv => ?_⟩
  subst hlenBv
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  have F10 := F.post_ext hmu10.1 hmu10.2
  have hrest10 : GzwaRest prog.tags m10 gw'.gzBid := hrest3.congr_block (hmu10.2 _)
  have F10' := F10
  obtain ⟨⟨hlib10, _, _, _, _, hinv10, hmode10, hfresh10, _, hsv10, _, hfp10, _, _, hms10⟩, _⟩ := F10'
  have hstep10 : GzWriteStepPre prog gEnv m0 os0 m10 os { gw' with msg? := none } :=
    ⟨hlib10, hinv10, hmode10, hfresh10, hsv10, hms10⟩
  have hsl10 : m10.strlenAt sb soff = some slen := by rw [strlenAt_of_blocks_eq (hmu10.2 sb)]; exact hsl3
  have hslt : slen < 2 ^ 63 := by obtain ⟨_, _, _, _, h4⟩ := strlenAt_spec hsl; exact h4
  have hlN : (BitVec.ofNat 64 slen).toNat = slen := Nat.mod_eq_of_lt (by omega)

  -- the error block (any continuation with the same return)
  have HE : ∀ kk : ContPost, kk.onReturn = k.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) kk
        { regs := [("state", Val.ptr gw'.gzBid 0, CTy.typedef "gz_statep" gzStateAnonTy.ptr),
            ("put", Val.undef, CTy.typedef "z_size_t" (CTy.int IntKind.u64)),
            ("len", Val.int IntKind.u64 (BitVec.ofNat 64 slen), CTy.typedef "z_size_t" (CTy.int IntKind.u64)),
            ("s", Val.ptr sb soff, (CTy.int IntKind.i8).const_.ptr),
            ("file", Val.ptr gw'.gzBid 0, CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr)],
          stack := [], mem := m10, os := os }
        (AnnStmt.block
          [AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 2)).paren,
              CExpr.strLit "string length does not fit in int"]),
            AnnStmt.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))]) := by
    intro kk hkk
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    (try dsimp only [CTy.unqual]); rw [hlu_e]
    refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
      by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_cons_mk]
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]
    unfold vcStrLit
    refine ⟨by decide, fun sb' hle base => ?_⟩
    try dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [gzwa_coerce_gz_error h userExt gw'.gzBid sb']
    dsimp only
    rw [(gz_errorCoreSpec h userExt).pre_eq]
    obtain ⟨Hpre, Hpost⟩ := gzwa_errLit_step h hstep10 (ev := BitVec.ofInt 32 (-2)) (by decide) (by decide)
      "string length does not fit in int" (by decide) (by decide) sb' hle base
    refine ⟨Hpre, fun rv m4 os4 hpo => ?_⟩
    rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
    obtain ⟨hos4, nm, F4, _, hR4⟩ := Hpost rv m4 os4 hpo
    subst os4
    have Ff := gzw_frozenStepPost_trans F10 F4
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, freeStack_nil, List.map]
    rw [hkk, hk]
    try rw [hfs]
    exact ⟨⟨_, rfl⟩, Or.inr ⟨gw'.gzBid, rfl, fun gw0 hb0 hi0 => by
      cases gzWitness_eq_of_inv hb0 hi0 hinv0; exact ⟨_, Ff, hR4 hrest10⟩⟩⟩
  -- `put = gz_write(state, s, len); return len && put == 0 ? -1 : (int)put;`
  have HN : vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        { regs := [("state", Val.ptr gw'.gzBid 0, CTy.typedef "gz_statep" gzStateAnonTy.ptr),
            ("put", Val.undef, CTy.typedef "z_size_t" (CTy.int IntKind.u64)),
            ("len", Val.int IntKind.u64 (BitVec.ofNat 64 slen), CTy.typedef "z_size_t" (CTy.int IntKind.u64)),
            ("s", Val.ptr sb soff, (CTy.int IntKind.i8).const_.ptr),
            ("file", Val.ptr gw'.gzBid 0, CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr)],
          stack := [], mem := m10, os := os }
        [AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "put")
            ((CExpr.var "gz_write").call [CExpr.var "state", CExpr.var "s", CExpr.var "len"])),
          AnnStmt.returnStmt (some (((CExpr.var "len").logAnd (CExpr.binary BinOp.eq (CExpr.var "put") (CExpr.lit 0))).cond
            (CExpr.unary UnOp.neg (CExpr.lit 1)) (CExpr.cast (CTy.int IntKind.i32) (CExpr.var "put"))))] := by
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_write ?_
    (try dsimp only [CTy.unqual]); rw [hctr]
    refine ⟨Wc.sym_eq, Wc.retTy_eq.symm, by rw [Wc.paramTys_eq], Wc.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [gzwa_coerce_write64 Wc gw'.gzBid (Or.inr ⟨sb, soff, rfl⟩) (BitVec.ofNat 64 slen)]
    dsimp only
    rw [Wc.pre_eq]
    have hpreT := gzwa_preT_of_rest ⟨{ gw' with msg? := none }, .ptr sb soff, _, rfl, hstep10,
      Or.inr (hlN.symm ▸ gzwa_readable_of_strlen hsl10), hdj3⟩ hrest10
    refine ⟨hpreT, fun rv m4 os4 hpo => ?_⟩
    rw [Wc.post_eq] at hpo
    have hrest4 := HWr m10 os gw'.gzBid (.ptr sb soff) _ _ m4 os4 hpreT hpo hrest10
    obtain ⟨gw4, _, F4, _⟩ := hpo.2 { gw' with msg? := none } (.ptr sb soff) _ rfl hstep10
    have Ff := gzw_frozenStepPost_trans F10 F4
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 64, rv = .int .u64 r := by
      obtain ⟨⟨⟨_, _, _, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
    subst hrv
    have hpostF : ∀ x : BitVec 32, GzwaPost prog gEnv m0 os0 0 GzwaRetI32 m os [.ptr gw'.gzBid 0, .ptr sb soff]
        (.int .i32 x) m4 os4 := fun x => ⟨⟨_, rfl⟩, Or.inr ⟨gw'.gzBid, rfl, fun gw0 hb0 hi0 => by
          cases gzWitness_eq_of_inv hb0 hi0 hinv0; exact ⟨_, Ff, hrest4⟩⟩⟩
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
    refine ⟨rfl, ?_⟩
    apply vcCast_u64
    refine ⟨vst_int _, vcBindVal_u64 fun p hp => ?_⟩
    subst p
    dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_cond_mk, vcExprR_logAnd_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    have HC : vcExprR prog zlibPointerConfig contracts prog.globalEnv
        { regs := [("state", Val.ptr gw'.gzBid 0, CTy.typedef "gz_statep" gzStateAnonTy.ptr),
            ("put", Val.int IntKind.u64 r, CTy.typedef "z_size_t" (CTy.int IntKind.u64)),
            ("len", Val.int IntKind.u64 (BitVec.ofNat 64 slen), CTy.typedef "z_size_t" (CTy.int IntKind.u64)),
            ("s", Val.ptr sb soff, (CTy.int IntKind.i8).const_.ptr),
            ("file", Val.ptr gw'.gzBid 0, CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr)],
          stack := [], mem := m4, os := os4 } [] []
        (CExpr.cast (CTy.int IntKind.i32) (CExpr.var "put")) (fun rv _ s1 _ _ =>
          if (CTy.int IntKind.i32).isVoid then k.onReturn .void s1.exitFn s1.os
          else vcCast s1.mem (CTy.int IntKind.i32) rv fun cv _ => k.onReturn cv s1.exitFn s1.os) := by
      rw [vcExprR_cast_mk, vcExprR_var_mk]
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      refine gzwa_vcCast_u64_i32 rfl (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, freeStack_nil, List.map]
      rw [hk, hfs]
      exact hpostF _
    have HM : vcExprR prog zlibPointerConfig contracts prog.globalEnv
        { regs := [("state", Val.ptr gw'.gzBid 0, CTy.typedef "gz_statep" gzStateAnonTy.ptr),
            ("put", Val.int IntKind.u64 r, CTy.typedef "z_size_t" (CTy.int IntKind.u64)),
            ("len", Val.int IntKind.u64 (BitVec.ofNat 64 slen), CTy.typedef "z_size_t" (CTy.int IntKind.u64)),
            ("s", Val.ptr sb soff, (CTy.int IntKind.i8).const_.ptr),
            ("file", Val.ptr gw'.gzBid 0, CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr)],
          stack := [], mem := m4, os := os4 } [] []
        (CExpr.unary UnOp.neg (CExpr.lit 1)) (fun rv _ s1 _ _ =>
          if (CTy.int IntKind.i32).isVoid then k.onReturn .void s1.exitFn s1.os
          else vcCast s1.mem (CTy.int IntKind.i32) rv fun cv _ => k.onReturn cv s1.exitFn s1.os) := by
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, freeStack_nil, List.map]
      rw [hk, hfs]
      exact hpostF _
    by_cases hs0 : BitVec.ofNat 64 slen = 0
    · refine vcBranch_int_eq_zero hs0 (vcBranch_int_eq_zero rfl HC)
    refine vcBranch_int_ne_zero hs0 ?_
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine gzwa_vcBinary_u64_eq0 rfl (fun _ => ?_) (fun _ => ?_)
    · exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) HM)
    · exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl HC)
  -- if ((int)len < 0 || (unsigned)len != len) { … }
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk, vcExprR_cast_mk,
    vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine gzwa_vcCast_u64_i32 rfl ?_
  rw [vcExprR_lit_mk, show Sem.ofIntCast IntKind.i32 0 = Val.int IntKind.i32 0 from rfl]
  refine gzwa_vcBinary_i32_lt0
    (fun _ => vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (HE _ rfl))) (fun _ => ?_)
  refine vcBranch_int_eq_zero rfl ?_
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine gzwa_vcCast_u64_u32 rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  exact gzwa_vcBinary_u32_u64_ne' rfl
    (fun _ => vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (HE _ rfl)))
    (fun _ => vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl HN))

/-- Callee environment of `gzputs`: libc (`strlen`), `gz_error`, `gz_write`. -/
noncomputable def gzwaPutsSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (SpecEnv.insert (gzlibLibcSpecEnv h userExt) (gz_errorCoreSpec h userExt).spec) Wc.spec

theorem gzwa_extraPuts_mono {m_clean m : Mem} {os : OSState} {bs : List BlockId} (file : Val) (own : BlockSet)
    (args : List Val) (hslot : StackSlotExt bs m_clean m) (hx : GzwaExtraPuts file own m_clean os args) :
    GzwaExtraPuts file own m os args := by
  obtain ⟨sv, ha, hd, hc⟩ := hx
  refine ⟨sv, ha, hd, hc.imp id ?_⟩
  rintro ⟨b, off, len, rfl, hl⟩
  obtain ⟨blk, hb, _⟩ := strlenAt_spec hl
  exact ⟨b, off, len, rfl, by rw [strlenAt_of_blocks_eq ((hslot.blocks_eq_of_some hb).trans hb.symm)]; exact hl⟩

/-- **`gzputs` body spec, closed** (parameters: `hW3` and the corrected `gz_write` spec). -/
noncomputable def gzwaPutsSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputs
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPuts) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  have hw : (gzwaPutsSpecs h userExt Wc).toContracts "gz_write" = some Wc.spec.toCallContract := by
    have h1 : gzwaPutsSpecs h userExt Wc "gz_write" = some Wc.spec := Wc.insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have he : (gzwaPutsSpecs h userExt Wc).toContracts "gz_error" =
      some (gz_errorCoreSpec h userExt).spec.toCallContract := by
    have h1 : gzwaPutsSpecs h userExt Wc "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
      dsimp only [gzwaPutsSpecs]
      rw [SpecEnv.insert_ne _ _ (by rw [Wc.sym_eq]; decide)]
      exact (gz_errorCoreSpec h userExt).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hs : (gzwaPutsSpecs h userExt Wc).toContracts "strlen" = (gzlibLibcSpecEnv h userExt).toContracts "strlen" := by
    have h1 : gzwaPutsSpecs h userExt Wc "strlen" = gzlibLibcSpecEnv h userExt "strlen" := by
      dsimp only [gzwaPutsSpecs]
      rw [SpecEnv.insert_ne _ _ (by rw [Wc.sym_eq]; decide),
        SpecEnv.insert_ne _ _ (by rw [(gz_errorCoreSpec h userExt).sym_eq]; decide)]
    simp only [SpecEnv.toContracts, h1]
  gzwaSpecOfVC (gzwaPutsSpecs h userExt Wc) gzwriteTU_fn_gzputs {} h.prog_fns_gzputs
    (fun q hq => by simp only [gzwriteTU_fn_gzputs, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl)
    rfl (fun file own args hslot hx => gzwa_extraPuts_mono file own args hslot hx)
    (gzwa_puts_vc h userExt _ he (gzwa_puts_tail h userExt HWr Wc hw he hs))

end Zlib.Proof.GzwriteApi
