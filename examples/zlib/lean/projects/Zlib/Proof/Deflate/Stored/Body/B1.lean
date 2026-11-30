import Zlib.Proof.Deflate.Stored.Eval

/-!
# `deflate_stored` segment 2b-i: statement 11, `_tr_stored_block(s, (char *)0, 0L, last);`
(`Zlib.Proof.DeflateStoredBodyB1`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dsS11 : AnnStmt := .expr ((CExpr.var "_tr_stored_block").call
  [CExpr.var "s", CExpr.cast (CTy.int IntKind.i8).ptr (CExpr.lit 0), CExpr.lit 0 IntKind.i64 LitSuffix.L,
   CExpr.var "last"])

theorem dsBodyB_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsBodyB prog gEnv m0 os0 = dsS11 :: (dsBodyB prog gEnv m0 os0).drop 1 := rfl

/-- State after statement 11: a `DsMidA` state `sh` followed by the `_tr_stored_block` step. -/
def DsMidB1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  ∃ sh : SymState, DsMidA prog gEnv m0 os0 s0 n sh ∧
    s2.regs = sh.regs ∧ s2.stack = sh.stack ∧
    ∃ (stBid : BlockId) (sl : BitVec IntKind.u64.bits) (lastv : BitVec IntKind.i32.bits),
      sh.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
      sh.regs.lookup "last" = some (.int .i32 lastv, .int .i32) ∧ sl.toNat = 0 ∧
      FrozenTrStoredBlockPost prog gEnv m0 os0 sh.mem sh.os [.ptr stBid 0, .null, .int .u64 sl, .int .i32 lastv]
        .void s2.mem s2.os

/-- Obligation (segment 2b-ii): statements 12-18 from a `DsMidB1` state. -/
def DsBodyB2VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB1 prog gEnv m0 os0 s0 n s2 →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      StoredIterEnd prog gEnv m0 os0 s0 n s3 → K.normal s3) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s2 ((dsBodyB prog gEnv m0 os0).drop 1)

theorem dsSpecs_trStoredBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (dsSpecs h userExt).toContracts "_tr_stored_block" =
      some (TreesCore.trStoredBlockSpec' h userExt).spec.toCallContract := by
  have hsym : (TreesCore.trStoredBlockSpec' h userExt).spec.sym = "_tr_stored_block" :=
    (TreesCore.trStoredBlockSpec' h userExt).sym_eq
  dsimp only [dsSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(readBufSpec h userExt).sym_eq]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(flushPendingSpec h userExt).sym_eq]; decide), ← hsym,
    Zlib.Proof.SpecEnv.insert_self]; rfl

/-- `TrStoredBlockPre` for the header-only stored block of the first loop. -/
theorem ds_trStoredPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 sh : SymState} {n : Nat}
    {stBid : BlockId}
    {sl : BitVec IntKind.u64.bits} {lastv : BitVec IntKind.i32.bits}
    (hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hmid : DsMidA prog gEnv m0 os0 s0 n sh)
    (hlast : sh.regs.lookup "last" = some (.int .i32 lastv, .int .i32))
    (hsl : sl.toNat = 0) :
    TrStoredBlockPre prog gEnv m0 os0 sh.mem sh.os [.ptr stBid 0, .null, .int .u64 sl, .int .i32 lastv] := by
  obtain ⟨_, _, hregs, stB', fl', mb', sb, soff, len, left, hv, allv, lastv', bv, aIn, aOut, ss, bks, hs', _, _,
    _, _, _, _, hlast', hst, _, _, hbvN, _, _, _, _, _, _, _, _, _, _, _, hlastv⟩ := hmid
  rw [hs0s] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hs'
  subst hs'
  have e : lastv' = lastv := by
    have e0 := hlast'.symm.trans hlast
    cases e0; rfl
  rw [e] at hlastv
  obtain ⟨hlib, dw, sbL, soffL, _, _, _, _, _, _, _, _, hstd, _, _, _, _, _, _, _, hinvm, hx, hpo, hpend,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hst
  subst hstd
  have core := hinvm.1
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, _, _, _, _, _, _, _, _, biValid, _, _,
      _, r2, _, _, _, _, _, _, _, _, _, _, r13, _, k1, _, k3, _, _, _, k7, k8, _⟩
  have hbvN' := readNatField?_of_readIntField?_nonneg r13 k7
  have ebv : bv = biValid.toNat := Option.some.inj (hbvN.symm.trans hbvN')
  refine ⟨hlib, .ptr dw.stBid 0, .null, sl, lastv, .ptr sbL soffL, sbL, soffL, dw, 0, bv, pbs, rfl, ?_, rfl, rfl,
    hinvm, hsbo, hpo, hx.2.1, hpend, hbvN, r2, by omega, Or.inl hsl⟩
  rw [hlastv]
  split
  · right; decide
  · left; decide

theorem ds_s11_coerce (m : Mem) (stBid : BlockId) (lastv : BitVec IntKind.i32.bits) :
    Sem.coerceCallArgs m (Zlib.Trees.treesTU_fn__tr_stored_block.params.map (·.ty))
      Zlib.Trees.treesTU_fn__tr_stored_block.variadic
      ([] ++ [(Val.ptr stBid 0, dsSPtrTy.decay)] ++ [(Val.null, (CTy.int IntKind.i8).ptr)] ++
        [(Sem.ofIntCast .i64 0, .int .i64)] ++ [(.int .i32 lastv, (CTy.int IntKind.i32).decay)]) =
      some [.ptr stBid 0, .null, .int .u64 (BitVec.ofInt IntKind.u64.bits 0), .int .i32 lastv] := by
  simp only [List.nil_append, List.cons_append]
  refine coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
    (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
      (coerceCallArgs_cons_nonvariadic ?_
        (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_) (coerceCallArgs_nil m))))
  · unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩
  · unfold ValScalarTyped; exact Or.inl rfl
  · rfl
  · unfold ValScalarTyped; exact ⟨_, rfl⟩

/-- Statement 11, given the remaining statements 12-18 (`DsBodyB2VC`). -/
theorem dsBodyBVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hB2 : DsBodyB2VC h userExt) : DsBodyBVC h userExt := by
  intro K s0 s2 n stBid flush mb used hr0 hs0 hent hmid hN hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hmid' := hmid
  obtain ⟨hos, hstk, hregs, stB', fl', mb', sb, soff, len, left, hv, allv, lastv, bv, aIn, aOut, ss, bks, hs', _,
    _, _, _, _, _, hlast, _⟩ := hmid'
  have hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := (hregs "s" (by decide)).trans hs0s
  have hreg : r.lookup "_tr_stored_block" = none := (hregs _ (by decide)).trans (by rw [hr0]; rfl)
  have hstk0 : stk = [] := hstk.trans hs0
  subst hstk0
  let ftsb := TreesCore.trStoredBlockSpec' h userExt
  have hd : (dsBodyB prog gEnv m0 os0).drop 1 =
      (dsBodyB prog gEnv m0 os0).getD 1 .nop :: (dsBodyB prog gEnv m0 os0).drop 2 := rfl
  rw [dsBodyB_shape, hd, vcStmtListGen_cons_mk, ← hd]
  unfold dsS11
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos__tr_stored_block ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_trStoredBlock]; dsimp only [CallSpec.toCallContract]
  refine ⟨ftsb.sym_eq, ftsb.retTy_eq.symm, by rw [ftsb.paramTys_eq], ftsb.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hsr, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_cast_mk, vcExprR_lit_mk]
  refine vcCast_of_pure (rv := .null) rfl ?_
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_var_mk, hlast, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only
  rw [ftsb.paramTys_eq, ftsb.variadic_eq, ds_s11_coerce]
  dsimp only
  rw [ftsb.pre_eq]
  have hsl : (BitVec.ofInt IntKind.u64.bits 0).toNat = 0 := by decide
  refine ⟨ds_trStoredPre hs0s hmid hlast hsl, fun rv m1 os1 hp => ?_⟩
  rw [ftsb.post_eq] at hp
  have hrv : rv = .void := hp.1.1
  subst hrv
  exact hB2 K s0 _ n stBid flush mb used hr0 hs0 hent
    ⟨SymState.mk r [] m os, hmid, rfl, rfl, stBid, _, lastv, hsr, hlast, hsl, hp⟩ hN hR

end Zlib.Proof
