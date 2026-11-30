import Zlib.Proof.Gzwrite.Api.Fwrite2
import Zlib.Proof.Gzwrite.Wr.Room

/-! # `gzfwrite` body, segment 4 (`Zlib.Proof.GzwriteApiFwrite3`)

`gzwa_fwrite_if`: `if (size && len / size != nitems) { gz_error(state, Z_STREAM_ERROR, "request does not fit in a
size_t"); return 0; }  return len ? gz_write(state, buf, len) / size : 0;` (closes `GzwaFwriteIfHyp`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_mem_clear_msg3 {gw : GzWitness} {b : BlockId}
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

theorem gzwa_coerce_write64 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {m : Mem}
    {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (C : FrozenCallSpec prog cfg ext gzwriteTU_fn_gz_write Pre Post) (gz : BlockId) {bufPtr : Val}
    (hbufT : ValScalarTyped (.typedef "voidpc" CTy.void.const_.ptr) bufPtr) (len : BitVec 64) (t1 t2 t3 : CTy) :
    Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gz 0, t1), (bufPtr, t2), (.int .u64 len, t3)] =
      some [.ptr gz 0, bufPtr, .int .u64 len] := by
  have h1 : Sem.castVal m (.typedef "gz_statep" (.ptr gzStateAnonTy)) (.ptr gz 0) = some (.ptr gz 0) :=
    (vst_ptr (ty := .typedef "gz_statep" (.ptr gzStateAnonTy)) gz 0).castVal_self m
  have h2 := hbufT.castVal_self m
  have h3 : Sem.castVal m (.typedef "z_size_t" (.int .u64)) (.int .u64 len) = some (.int .u64 len) :=
    ValScalarTyped.castVal_self m (ty := .typedef "z_size_t" (.int .u64)) (@Exists.intro (BitVec IntKind.u64.bits) _ len rfl)
  rw [C.paramTys_eq, C.variadic_eq]
  dsimp only [gzwriteTU_fn_gz_write, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard,
    Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure, List.take, List.drop]
  rw [h1, h2, h3]; rfl

theorem gzwa_vcBinary_u64_div {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 64} {t1 t2 : CTy}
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

theorem gzwa_fwrite_if {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_write" = some Wc.spec.toCallContract)
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract) :
    GzwaFwriteIfHyp prog gEnv m0 os0 contracts := by
  intro m os gw bufPtr size nitems k m3 hpre hbufT hinv0 hmode hlib3 F he hrest3 hk
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have F0 := F
  obtain ⟨⟨hlib3', _, _, _, _, hinv3, hmode3, hfresh3, _, hsv3, _, hfp, _, _, hms3⟩, _⟩ := F0
  have hstep3 : GzWriteStepPre prog gEnv m0 os0 m3 os { gw with msg? := none } :=
    ⟨hlib3', hinv3, hmode3, hfresh3, hsv3, hms3⟩
  have hpost0 : ∀ r : BitVec 64, GzwaPost prog gEnv m0 os0 3 GzwaRetU64 m os
      [bufPtr, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] (.int .u64 r) m3 os :=
    fun r => ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => by
      cases gzWitness_eq_of_inv hb0 hi0 hinv0; exact ⟨_, F, hrest3⟩⟩⟩
  -- the user buffer
  obtain ⟨_, file, hfile, hcase⟩ := hpre
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hfile; subst hfile
  rcases hcase with ⟨hn, _⟩ | ⟨gw', hgw', hinv', _, _, _, ⟨b', s', n', hargs', hdj, hrd⟩, _⟩
  · cases hn
  simp only [Val.ptr.injEq, and_true] at hgw'
  have hgg : gw' = gw := gzWitness_eq_of_inv hgw'.symm hinv' hinv0
  subst hgg
  simp only [List.cons.injEq, and_true] at hargs'
  obtain ⟨hb', hs', hn'⟩ := hargs'
  subst hb'
  cases hs'; cases hn'
  have hdj3 : DisjointFrom bufPtr (fun b => b ∈ ({ gw' with msg? := none } : GzWitness).ownedList ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b) := fun b hb hbad =>
    hdj b hb (hbad.elim (fun h1 => Or.inl (gzwa_mem_clear_msg3 h1)) Or.inr)
  -- `return len ? gz_write(state, buf, len) / size : 0;` when the product does not wrap
  have HN : (size = 0 ∨ (BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat = nitems.toNat) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
        { regs := [("state", .ptr gw'.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
            ("len", .int .u64 (nitems * size), .typedef "z_size_t" (.int .u64)),
            ("file", .ptr gw'.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s"))),
            ("nitems", .int .u64 nitems, .typedef "z_size_t" (.int .u64)),
            ("size", .int .u64 size, .typedef "z_size_t" (.int .u64)),
            ("buf", bufPtr, .typedef "voidpc" CTy.void.const_.ptr)],
          stack := [], mem := m3, os := os }
        [.returnStmt (some (.cond (.var "len") (.binary .div (.call (.var "gz_write") [.var "state", .var "buf", .var "len"])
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
      dsimp only [SymState.exitFn, freeStack_nil, List.map]
      rw [hk, hfs]
      exact hpost0 _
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
    have hrd3 : (nitems * size).toNat = 0 ∨ Readable m3 bufPtr (nitems * size).toNat := by
      rw [heq]
      rcases hrd with hn | h0 | hge | ⟨bb, off, blk, rfl, hbm, hin, hby⟩
      · cases hn
      · exact Or.inl h0
      · exfalso; simp only [Nat.reduceShiftLeft] at hge; omega
      · right
        have heq' : m3.blocks bb = m.blocks bb := hfp.1 bb (by simp [hbm]) (fun hbad => hdj bb rfl (by
          rcases hbad with h1 | h1 | h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inl (gzwa_mem_clear_msg3 h1)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inr h1)))
        exact ⟨bb, off, blk, rfl, heq'.trans hbm, hin, hby⟩
    rw [vcExprR_binary_mk, vcExprR_call_mk]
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
    refine ⟨by decide, List.not_mem_nil, ?_, ?_⟩
    · rcases hbufT with h0 | ⟨b, o, h0⟩ <;> (subst h0; exact Val.noConfusion)
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [gzwa_coerce_write64 Wc gw'.gzBid hbufT (nitems * size)]
    dsimp only
    rw [Wc.pre_eq]
    have hpreT := gzwa_preT_of_rest ⟨{ gw' with msg? := none }, bufPtr, _, rfl, hstep3, hrd3, hdj3⟩ hrest3
    refine ⟨hpreT, fun rv m4 os4 hpo => ?_⟩
    rw [Wc.post_eq] at hpo
    have hrest4 := HWr m3 os gw'.gzBid bufPtr _ _ m4 os4 hpreT hpo hrest3
    obtain ⟨gw4, _, F4, _⟩ := hpo.2 { gw' with msg? := none } bufPtr _ rfl hstep3
    have Ff := gzw_frozenStepPost_trans F F4
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 64, rv = .int .u64 r := by
      obtain ⟨⟨⟨_, _, _, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
    subst hrv
    rw [vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [Wc.retTy_eq]
    refine gzwa_vcBinary_u64_div rfl rfl hsz0 ?_
    refine vcReturn_int (k := .u64) rfl ?_
    dsimp only [SymState.exitFn, freeStack_nil, List.map]
    rw [hk, hfs]
    exact ⟨⟨_, rfl⟩, Or.inr ⟨gw'.gzBid, rfl, fun gw0 hb0 hi0 => by
      cases gzWitness_eq_of_inv hb0 hi0 hinv0; exact ⟨_, Ff, hrest4⟩⟩⟩
  -- `if (size && len / size != nitems) { gz_error(...); return 0; }`
  dsimp only [gzwaFwriteTail2, gzwriteTU_fn_gzfwrite, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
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
  refine gzwa_vcBinary_u64_div rfl rfl hsz0 ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine gzww_vcBinary_u64_cmp (Or.inr (Or.inl rfl)) rfl rfl ?_
  by_cases hq : (BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat = nitems.toNat
  · have hc : Sem.cmpOrd .ne ((BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat : Int)
        (nitems.toNat : Int) = false := by rw [hq]; unfold Sem.cmpOrd; simp
    rw [hc]
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HN (Or.inr hq)))
  have hc : Sem.cmpOrd .ne ((BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat : Int)
      (nitems.toNat : Int) = true := by
    have hq' : ((BitVec.ofNat 64 ((nitems * size).toNat / size.toNat)).toNat : Int) ≠ (nitems.toNat : Int) := by
      exact_mod_cast hq
    unfold Sem.cmpOrd; exact decide_eq_true (by simpa using hq')
  rw [hc]
  refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
  -- gz_error(state, Z_STREAM_ERROR, "request does not fit in a size_t"); return 0;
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
  refine ⟨by decide, fun sb hle base => ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [gzwa_coerce_gz_error h userExt gw'.gzBid sb]
  dsimp only
  rw [(gz_errorCoreSpec h userExt).pre_eq]
  obtain ⟨Hpre, Hpost⟩ := gzwa_errLit_step h hstep3 (ev := BitVec.ofInt 32 (-2)) (by decide) (by decide)
    "request does not fit in a size_t" (by decide) (by decide) sb hle base
  refine ⟨Hpre, fun rv m4 os4 hpo => ?_⟩
  rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
  obtain ⟨hos4, nm, F4, _, hR4⟩ := Hpost rv m4 os4 hpo
  subst os4
  have Ff := gzw_frozenStepPost_trans F F4
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  refine vcReturn_int (k := .u64) rfl ?_
  dsimp only [SymState.exitFn, freeStack_nil, List.map]
  rw [hk]
  try rw [hfs]
  exact ⟨⟨_, rfl⟩, Or.inr ⟨gw'.gzBid, rfl, fun gw0 hb0 hi0 => by
    cases gzWitness_eq_of_inv hb0 hi0 hinv0; exact ⟨_, Ff, hR4 hrest3⟩⟩⟩

end Zlib.Proof.GzwriteApi
