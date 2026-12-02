import Zlib.Proof.Gzread.Pub.Gets.Gets6
import Zlib.Proof.Gzread.Api.Read5
import Zlib.Proof.Gzread.Rd.Loop.Loop42
import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc12

/-! # `gzgets`: the state after the loop and the final `if (buf == str && len > 1) return NULL;
buf[0] = 0; return str;` (`Zlib.Proof.GzreadPubGets7`) -/

namespace Zlib.Proof.GzreadPub
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- The `gzgets` registers with `str = buf₀`, `buf = buf₀ + j` and the other locals arbitrary. -/
abbrev gzrpGRegsF (gz b : BlockId) (o : Int64) (bv : BitVec 32) (eolV nV leftV : Val) (boff : Int64) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("eol", eolV, (CTy.int IntKind.u8).ptr),
    ("str", .ptr b o, (CTy.int IntKind.i8).ptr), ("n", nV, CTy.int IntKind.u32),
    ("left", leftV, CTy.int IntKind.u32), ("len", .int .i32 bv, CTy.int IntKind.i32),
    ("buf", .ptr b boff, (CTy.int IntKind.i8).ptr),
    ("file", .ptr gz 0, CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr)]

/-- A reached state of `gzgets` (read steps with writes into the caller buffer only) with `j` bytes copied,
`j < len`. -/
def GzrpGetsMid (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (b : BlockId) (o : Int64) (bv : BitVec 32) (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) (j : Nat) : Prop :=
  GzraRdSt prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv] 1) m os gw m1 os1 gw1 ∧
    j + 1 ≤ bv.toInt.toNat ∧ 0 ≤ o.toInt ∧
    ∃ blk, m1.blocks b = some blk ∧ blk.perm = .rw ∧ o.toInt.toNat + bv.toInt.toNat ≤ blk.size

/-- A return from a reached state of `gzgets` meets the body post. -/
theorem gzrp_gets_rdSt_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {b : BlockId}
    {o : Int64} {bv : BitVec 32} {ret : Val}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (St : GzraRdSt prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv] 1) m os gw m1 os1 gw1)
    (hret : ret = .null ∨ (1 ≤ bv.toInt ∧ ret = .ptr b o))
    (hsk : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0) :
    GzrpGetsPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv] ret m1 os1 := by
  obtain ⟨_, F, hinv1, _, hb1, hb2⟩ := St
  refine ⟨⟨?_, hb1, hb2, Or.inr ⟨gw.gzBid, rfl, hmode, fun gwX hgX hiX _ => ?_⟩⟩, fun gb hgb _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq, and_true] at hgb
    subst hgb; exact gzrp_readRest_of_restOK (gzrp_rest_of_skip0 hsk)⟩
  · rcases hret with rfl | ⟨hge1, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨gw.gzBid, b, o, bv, rfl, hge1, rfl⟩
  have e := GzStateInvBase.gzr_witness_unique hgw hiX hgX.symm hmode
  subst e
  exact ⟨gw1, F, hinv1⟩

/-- One byte stored into the caller buffer keeps a reached state of `gzgets`. -/
theorem gzrp_gets_bufWrite_St {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {b : BlockId}
    {o : Int64} {bv : BitVec 32} {blk1 : Block} {off : Int64} {u : BitVec 8} {m2 : Mem}
    (hgw : GzStateInv prog.tags gEnv m gw) (hbf : GzrpGetsBuf m os gw b o bv)
    (St : GzraRdSt prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv] 1) m os gw m1 os1 gw1)
    (hb1 : m1.blocks b = some blk1) (hrw1 : blk1.perm = .rw)
    (hwr : Sem.writeVal m1 b off (.int .i8) (.int .i8 u) = some m2) :
    GzraRdSt prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv] 1) m os gw m2 os1 gw1 := by
  obtain ⟨S1, F1, hinv1, hg1, hbu1, hbu2⟩ := St
  obtain ⟨_, hW, hdE, hdO⟩ := hbf
  obtain ⟨b', o', bm, he, hbm, hbmrw, _⟩ := hW
  injection he with e1 _
  subst e1
  have hbo : b ∉ gw.ownedList := fun hm => hdO b rfl hm
  have hbsome : (m.blocks b).isNone = false := by rw [hbm]; rfl
  have hbo1 : b ∉ gw1.ownedList := fun hm => by
    rcases Classical.em (b ∈ gw.ownedList) with h | h
    · exact hbo h
    · have := F1.1.2.2.2.2.2.2.2.1 b hm h; rw [hbsome] at this; cases this
  have hne_err : b ≠ os1.errnoBlk := by rw [F1.1.2.1]; exact fun e => hdE b rfl (Or.inl e)
  have hstr1 : ¬ os1.strerrorBlk = some b := fun e =>
    (F1.1.2.2.2.2.2.2.2.2.2.1 b e).elim (fun h => hdE b rfl (Or.inr h)) (fun h => by rw [hbsome] at h; cases h)
  have hmut := memMutRange_of_writeVal_int hb1 hwr
  have E := (OSLocalEffect.refl_mr m1 os1 [(b, off.toInt.toNat, off.toInt.toNat + IntKind.i8.bytes)]).step_range_mem
    hmut (lo := off.toInt.toNat) (hi := off.toInt.toNat + IntKind.i8.bytes) (by rw [hb1]; rfl) (by simp)
    (Nat.le_refl _) (Nat.le_refl _)
  have hpres : ∀ x ∈ gw1.ownedList, m2.blocks x = m1.blocks x := fun x hx => hmut.2.1 x (fun e => hbo1 (e ▸ hx))
  have hroG : ∀ x blk, m1.blocks x = some blk → blk.kind = .global → blk.perm = .ro → m2.blocks x = m1.blocks x :=
    fun x blk hx _ hp => hmut.2.1 x (fun e => by subst e; rw [hb1] at hx; cases hx; rw [hrw1] at hp; cases hp)
  have hgzmem : gw1.gzBid ∈ gw1.ownedList := by simp [GzWitness.ownedList]
  have hinv2 := GzStateInvBase.congr_blocks hpres hroG hinv1
  have hmode2 : readIntField? prog.tags m2 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [readIntField?_congr_block prog.tags (hpres _ hgzmem)]; exact S1.2.2.1
  have hsafe2 : GzStrmMsgSafe prog.tags m2 os1 gw1.gzBid := S1.2.2.2.2.2.congr_block (hpres _ hgzmem) rfl
  have F2 := gzrd_frozenStep_of_gzBuf S1 E
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr rfl) ⟨blk1, hb1, hrw1⟩
    (fun hc => hc.elim hbo1 (fun hc => hc.elim hne_err hstr1))
    (GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hinv2) hmode2 hsafe2
  have hown : ∀ x ∈ gw.ownedList, (m.blocks x).isSome = true := fun x hx => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap x hx; rw [h1]; rfl
  exact ⟨gzrd_stepPre_of_post F2.1,
    gzrd_frozenStep_mono (fun x hx => hx.elim id (fun h => by subst h; exact ⟨rfl, bm, hbm, hbmrw⟩))
      (gzrd_frozenStep_trans hown F1 F2), hinv2, hg1, hbu1, hbu2⟩

theorem gzrp_gets_i32_gt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .gt a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
  exact ⟨trivial, hk⟩

theorem gzrp_vcReturn_ptr {m : Mem} {ty : CTy} [IsPtrTy ty] {onVoid : Prop} {K : Val → CTy → Prop} {b : BlockId}
    {o : Int64} (hnv : ty.isVoid = false) (hk : K (.ptr b o) ty) :
    (if ty.isVoid = true then onVoid else vcCast m ty (.ptr b o) K) := by
  rw [hnv]; exact vcCast_ptr_ptr hk

theorem gzrp_i64_ofNat_toNat {o : Int64} (h : 0 ≤ o.toInt) : Int64.ofNat o.toInt.toNat = o := by
  have h2 : o.toInt < 2 ^ 63 := BitVec.toInt_lt (x := o.toBitVec)
  apply Int64.toInt_inj.mp
  rw [gzrp_i64_ofNat_toInt (by omega)]
  omega

theorem gzrp_gets_final {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {k : ContPost}
    {m : Mem} {os : OSState} {gw : GzWitness} {b : BlockId} {o : Int64} {bv : BitVec 32}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {j : Nat} {eolV nV leftV : Val} {boff : Int64}
    (hboff : boff = Int64.ofNat (o.toInt.toNat + j))
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hbf : GzrpGetsBuf m os gw b o bv)
    (hk : k.onReturn = (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv]).onReturn)
    (Mid : GzrpGetsMid prog gEnv m0 os0 m os gw b o bv m1 os1 gw1 j)
    (hsk : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr k
      { regs := gzrpGRegsF gw.gzBid b o bv eolV nV leftV boff, stack := [], mem := m1, os := os1 }
      ((gzrpGetsTail LA).drop 6) := by
  obtain ⟨St, hj, ho0, blk1, hb1, hrw1, hsz1⟩ := Mid
  subst hboff
  unfold gzrpGetsTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨Val.noConfusion, ?_⟩
  rw [vcBinary_ptr_ptr_eq]
  simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, beq_self_eq_true, Bool.true_and]
  have hsz63 := gzrp_blk_size_lt blk1
  have hRetNull : ∀ (K' : ContPost), K'.onReturn = k.onReturn →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr K'
        { regs := gzrpGRegsF gw.gzBid b o bv eolV nV leftV (Int64.ofNat (o.toInt.toNat + j)), stack := [], mem := m1, os := os1 }
        (.returnStmt (some (CExpr.lit 0))) := fun K' hK' => by
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine gzrp_vcReturn_null rfl rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    rw [hK', hk]
    exact gzrp_gets_rdSt_ret hgw hmode St (Or.inl rfl) hsk
  have HStore : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr k
      { regs := gzrpGRegsF gw.gzBid b o bv eolV nV leftV (Int64.ofNat (o.toInt.toNat + j)), stack := [], mem := m1, os := os1 }
      [.expr (.assign .eq ((CExpr.var "buf").index (CExpr.lit 0)) (CExpr.lit 0)),
        .returnStmt (some (CExpr.var "str"))] := by
    have hob := hbf.2.2.2
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk, vcExprL_index_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, vcVarCont_some, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true,
      true_and]
    refine ⟨Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, CTy.unqual, Sem.valAsInt?, Sem.ofIntCast, Sem.evalPtrAdd, zlibPointerConfig]
    simp only [show ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt
        else ↑(BitVec.ofInt IntKind.i32.bits 0).toNat) == 0 && true) = true from by decide, ↓reduceIte]
    try dsimp only
    try simp only [isAggTy]
    rw [vcExprR_lit_mk]
    unfold vcAssignPlaceFinish
    refine ⟨⟨blk1, hb1⟩, ?_⟩
    dsimp only
    refine ⟨fun _ hp => absurd hp List.not_mem_nil, ?_⟩
    dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
    refine vcCast_int rfl ?_
    dsimp only [Sem.ofIntCast]
    refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
    have hxo : (Int64.ofNat (o.toInt.toNat + j)).toInt = ((o.toInt.toNat + j : Nat) : Int) :=
      gzrp_i64_ofNat_toInt (by omega)
    have hlt' : o.toInt.toNat + (j + 1) ≤ blk1.size := Nat.le_trans (Nat.add_le_add_left hj _) hsz1
    have hin : Mem.inBounds blk1 (Int64.ofNat (o.toInt.toNat + j)) (sizeofTy prog.tags (.int .i8)) = true := by
      rw [inBounds_iff, sizeofTy_int, hxo]
      simp only [Int.toNat_natCast, IntKind.bytes, IntKind.bits]
      constructor <;> omega
    have hal : Mem.isAligned blk1 (Int64.ofNat (o.toInt.toNat + j)) (alignofTy prog.tags (.int .i8)) = true := by
      rw [alignofTy_int]; unfold Mem.isAligned; rw [hxo]; simp [IntKind.align, IntKind.bytes, IntKind.bits, Nat.mod_one] <;> omega
    obtain ⟨m2, hwr, _, _⟩ := writeVal_scalar_some (tags := prog.tags) (ty := .int .i8)
      (v := .int .i8 (BitVec.ofInt IntKind.i8.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0))))
      rfl hb1 hrw1 hin hal (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
    rw [hwr]
    have St2 := gzrp_gets_bufWrite_St hgw hbf St hb1 hrw1 hwr
    -- return str;
    dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    try dsimp only
    refine gzrp_vcReturn_ptr rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    rw [hk]
    have hbgz : b ≠ gw.gzBid := fun e => hbf.2.2.2 b rfl (by rw [e]; simp [GzWitness.ownedList])
    have hsk2 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
      rw [readIntField?_congr_block prog.tags ((memMutRange_of_writeVal_int hb1 hwr).2.1 _ (Ne.symm hbgz))]; exact hsk
    exact gzrp_gets_rdSt_ret hgw hmode St2 (Or.inr ⟨by omega, rfl⟩) hsk2
  by_cases hj0 : j = 0
  · subst hj0
    have heq : (Int64.ofNat (o.toInt.toNat + 0) == o) = true := by
      rw [Nat.add_zero, gzrp_i64_ofNat_toNat ho0]; exact beq_self_eq_true _
    rw [heq]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine gzrp_gets_i32_gt ?_
    refine gzrp_vcBranch_ite (fun c => ?_) (fun c => ?_)
    · exact vcBranch_int_ne_zero (by decide) (hRetNull _ rfl)
    · exact vcBranch_int_eq_zero rfl HStore
  · have hne : (Int64.ofNat (o.toInt.toNat + j) == o) = false := by
      rw [beq_eq_false_iff_ne]; intro he
      have := congrArg Int64.toInt he
      rw [gzrp_i64_ofNat_toInt (by omega)] at this
      omega
    rw [hne]
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl HStore)

end Zlib.Proof.GzreadPub
