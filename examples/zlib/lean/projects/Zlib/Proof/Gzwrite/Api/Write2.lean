import Zlib.Proof.Gzwrite.Api.Write
import Zlib.Proof.Gzwrite.Wr.Init

/-! # `gzwrite` body, segment 3 (`Zlib.Proof.GzwriteApiWrite2`) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_vcBinary_i32_lt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .lt a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
  exact ⟨trivial, hk⟩

theorem gzwa_toInt_nonneg {x : BitVec 32} (h : ¬ (BitVec.ofInt 32 (x.toNat : Int)).toInt < 0) :
    x.toNat < 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toInt_ofInt] at h
  have he : ((x.toNat : Int) % ((2 ^ 32 : Nat) : Int)) = x.toNat := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [Int.bmod] at h
  rw [he] at h
  have e : (((2 ^ 32 : Nat)) : Int) = 4294967296 := rfl
  rw [e] at h
  split at h <;> omega

theorem gzwa_coerce_write {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {m : Mem}
    {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (C : FrozenCallSpec prog cfg ext gzwriteTU_fn_gz_write Pre Post) (gz : BlockId) {bufPtr : Val}
    (hbufT : ValScalarTyped (.typedef "voidpc" CTy.void.const_.ptr) bufPtr) (len : BitVec 32) :
    Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gz 0, gzStateAnonTy.ptr), (bufPtr, CTy.void.const_.ptr), (.int .u32 len, .int .u32)] =
      some [.ptr gz 0, bufPtr, .int .u64 (BitVec.setWidth 64 len)] := by
  have h1 : Sem.castVal m (.typedef "gz_statep" (.ptr gzStateAnonTy)) (.ptr gz 0) = some (.ptr gz 0) :=
    (vst_ptr (ty := .typedef "gz_statep" (.ptr gzStateAnonTy)) gz 0).castVal_self m
  have h2 := hbufT.castVal_self m
  have h3 : Sem.castVal m (.typedef "z_size_t" (.int .u64)) (.int .u32 len) =
      some (.int .u64 (BitVec.setWidth 64 len)) := by
    first
    | rfl
    | (simp [Sem.castVal, CTy.unqual, IntKind.signed, Sem.ofIntCast, IntKind.bits]; done)
    | (simp [Sem.castVal, CTy.unqual, IntKind.signed, Sem.ofIntCast, IntKind.bits]; rfl)
  rw [C.paramTys_eq, C.variadic_eq]
  dsimp only [gzwriteTU_fn_gz_write, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard,
    Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure, List.take, List.drop]
  rw [h1, h2, h3]; rfl

/-- The `(int)len < 0` exit block of `gzwrite`. -/
def gzwaWriteLenErrBlock : AnnStmt :=
  match gzwaWriteTail with
  | .ifStmt _ t _ :: _ => t
  | _ => .block []

/-- Named continuation: `{ gz_error(state, Z_DATA_ERROR, "requested length does not fit in int"); return 0; }`
(the `gz_error` call with a string literal, from the state after the first `gz_error`). -/
def GzwaWriteLenErrHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 32) (k : ContPost) (m3 : Mem),
    GzStateInv prog.tags gEnv m gw → LibGlobalsOk prog gEnv m0 os0 m3 os →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } →
    GzwaRest prog.tags m3 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzwrite (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u32 len]).onReturn →
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaWriteRegs gw.gzBid bufPtr len, stack := [], mem := m3, os := os } gzwaWriteLenErrBlock

private theorem gzwa_mem_clear_msg' {gw : GzWitness} {b : BlockId}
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

/-- **`gzwrite` tail** (segment 3): `(int)len < 0` test, `return (int)gz_write(state, buf, len);`. -/
theorem gzwa_write_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_write" = some Wc.spec.toCallContract)
    (HE : GzwaWriteLenErrHyp prog gEnv m0 os0 contracts) :
    GzwaWriteTailHyp prog gEnv m0 os0 contracts := by
  intro m os gw bufPtr len k m3 hpre hbufT hinv0 hmode hlib3 F he hrest3 hk
  dsimp only [gzwaWriteTail, gzwriteTU_fn_gzwrite, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_int rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine gzwa_vcBinary_i32_lt ?_
  by_cases hneg : (BitVec.ofInt 32 (len.toNat : Int)).toInt < 0
  · have hc : Sem.cmpOrd .lt (BitVec.ofInt 32 (len.toNat : Int)).toInt (BitVec.ofInt 32 0).toInt = true := by
      simp only [Sem.cmpOrd, show (BitVec.ofInt 32 0).toInt = 0 from by decide, decide_eq_true_eq]; exact hneg
    rw [hc]
    refine vcBranch_int_ne_zero (by decide) ?_
    exact HE m os gw bufPtr len _ m3 hinv0 hlib3 F hrest3 hk
  · have hc : Sem.cmpOrd .lt (BitVec.ofInt 32 (len.toNat : Int)).toInt (BitVec.ofInt 32 0).toInt = false := by
      simp only [Sem.cmpOrd, show (BitVec.ofInt 32 0).toInt = 0 from by decide, decide_eq_false_iff_not]; exact hneg
    rw [hc]
    refine vcBranch_int_eq_zero rfl ?_
    have hlen : len.toNat < 2 ^ 31 := gzwa_toInt_nonneg hneg
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_cast_mk, vcExprR_call_mk]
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
    rw [gzwa_coerce_write Wc gw.gzBid hbufT len]
    dsimp only
    rw [Wc.pre_eq]
    have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
    have F0 := F
    obtain ⟨⟨hlib3', _, _, _, _, hinv3, hmode3, hfresh3, _, hsv3, _, hfp, _, _, hms3⟩, _⟩ := F0
    have hstep3 : GzWriteStepPre prog gEnv m0 os0 m3 os { gw with msg? := none } :=
      ⟨hlib3', hinv3, hmode3, hfresh3, hsv3, hms3⟩
    -- the buffer facts of the contract, for the handle's own witness
    obtain ⟨_, file, hfile, hcase⟩ := hpre
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hfile; subst hfile
    rcases hcase with ⟨hn, _⟩ | ⟨gw', hgw', hinv', _, _, _, ⟨b', l', hargs', hdj, hrd⟩, _⟩
    · cases hn
    simp only [Val.ptr.injEq, and_true] at hgw'
    have hgg : gw' = gw := gzWitness_eq_of_inv hgw'.symm hinv' hinv0
    subst hgg
    simp only [List.cons.injEq, true_and, and_true] at hargs'
    obtain ⟨hb', hl⟩ := hargs'
    subst hb'
    cases hl
    have hLn : (BitVec.setWidth 64 len).toNat = len.toNat := by have := len.isLt; simp; omega
    have hdj3 : DisjointFrom bufPtr (fun b => b ∈ ({ gw' with msg? := none } : GzWitness).ownedList ∨
        b = os.errnoBlk ∨ os.strerrorBlk = some b) := fun b hb hbad =>
      hdj b hb (hbad.elim (fun h1 => Or.inl (gzwa_mem_clear_msg' h1)) Or.inr)
    have hrd3 : (BitVec.setWidth 64 len).toNat = 0 ∨ Readable m3 bufPtr (BitVec.setWidth 64 len).toNat := by
      rw [hLn]
      rcases hrd with hn | h0 | hge | ⟨bb, off, blk, rfl, hbm, hin, hby⟩
      · cases hn
      · exact Or.inl h0
      · exfalso; simp only [Nat.reduceShiftLeft] at hge; omega
      · right
        have heq : m3.blocks bb = m.blocks bb := hfp.1 bb (by simp [hbm]) (fun hbad => hdj bb rfl (by
          rcases hbad with h1 | h1 | h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inl (gzwa_mem_clear_msg' h1)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inr h1)))
        exact ⟨bb, off, blk, rfl, heq.trans hbm, hin, hby⟩
    have hpreT := gzwa_preT_of_rest ⟨{ gw' with msg? := none }, bufPtr, _, rfl, hstep3, hrd3, hdj3⟩ hrest3
    refine ⟨hpreT, fun rv m4 os4 hpo => ?_⟩
    rw [Wc.post_eq] at hpo
    have hrest4 := HWr m3 os gw'.gzBid bufPtr _ _ m4 os4 hpreT hpo hrest3
    obtain ⟨gw4, _, F4, _⟩ := hpo.2 { gw' with msg? := none } bufPtr _ rfl hstep3
    have Ff := gzw_frozenStepPost_trans F F4
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 64, rv = .int .u64 r := by
      obtain ⟨⟨⟨_, _, _, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
    subst hrv
    refine vcCast_int rfl ?_
    refine vcReturn_int (k := .i32) rfl ?_
    rw [hk]
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    refine ⟨⟨_, rfl⟩, Or.inr ⟨gw'.gzBid, rfl, fun gw0 hb0 hi0 => ?_⟩⟩
    cases gzWitness_eq_of_inv hb0 hi0 hinv0
    exact ⟨_, Ff, hrest4⟩

end Zlib.Proof.GzwriteApi
