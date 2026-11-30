import Zlib.Proof.Deflate.Stored.Eval

/-!
# `deflate_stored` segment 3-i: the first statement after the loop, `used -= s->strm->avail_in;`
(`Zlib.Proof.DeflateStoredTail1`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dsTailS0 : AnnStmt :=
  .expr (.assign .subEq (.var "used") (((CExpr.var "s").arrow "strm").arrow "avail_in"))

theorem dsTail_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsTail prog gEnv m0 os0 = dsTailS0 :: dsTailRest prog gEnv m0 os0 := rfl

/-- `x -= e;` for an `unsigned` register `x` and a pure `unsigned` `e`. -/
theorem ds_subEq_u32_stmt {prog cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {e : CExpr} {old a : BitVec IntKind.u32.bits} {t : CTy} {Kc : ContPost}
    (hx : r.lookup x = some (.int .u32 old, .int .u32))
    (he : DsEval prog cfg contracts baseEnv (SymState.mk r stk m os) e (.int .u32 a) t)
    (ht : t.intKind? = some .u32)
    (hk : Kc.normal (SymState.mk (r.set x (.int .u32 (old - a)) (.int .u32)) stk m os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc (SymState.mk r stk m os)
      (.expr (.assign .subEq (.var x) e)) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hx, vcDiscardAssignVarCont_some]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht'⟩ => ?_) he
  subst hs hmv hmh hv ht'
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only
  rw [hx, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine ⟨Val.noConfusion, ?_⟩
  unfold vcBinary
  rw [ht]
  dsimp only [CTy.intKind?]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [show (vcIntBinOp .sub .u32 old .u32 a).2.1 = .int .u32 (old - a) from congrArg Prod.fst (ds_v_sub old a)]
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid, ofIntCast]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  rw [ds_u32_cast_id]
  exact hk

/-- State after `used -= s->strm->avail_in;`: a loop-exit state with `used` replaced by the number of
input bytes consumed by the first loop. -/
def DsTailM1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (s3 : SymState) : Prop :=
  ∃ s2 : SymState, StoredLoopExit prog gEnv m0 os0 s0 s2 ∧
    s3.mem = s2.mem ∧ s3.os = s2.os ∧ s3.stack = s2.stack ∧ s3.regs.length = s2.regs.length ∧
    (∀ x, x ≠ "used" → s3.regs.lookup x = s2.regs.lookup x) ∧
    ∃ (u0 u : BitVec IntKind.u32.bits) (aIn : Nat),
      s2.regs.lookup "used" = some (.int .u32 u0, .int .u32) ∧
      s3.regs.lookup "used" = some (.int .u32 u, .int .u32) ∧
      u = u0 - BitVec.ofNat IntKind.u32.bits aIn ∧
      (∃ stBid sb soff, s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
        readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn)

/-- Obligation (segment 3-ii): the rest of the tail from a `DsTailM1` state. -/
def DsTail2VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s3 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailM1 prog gEnv m0 os0 s0 s3 →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s3 (dsTailRest prog gEnv m0 os0)

theorem dsTailVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hT2 : DsTail2VC h userExt) : DsTailVC h userExt := by
  intro K s0 s2 stBid flush mb used hr0 hs0 hent hexit hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hexit' := hexit
  obtain ⟨⟨_, _, hregs, _, _⟩, l, stB', fl', mb', _, _, hs', _, _, hst, _⟩ := hexit'
  have hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  rw [hs0s] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hs'
  subst stB'
  have hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := (hregs "s" (by decide)).trans hs0s
  have hused : r.lookup "used" = some (.int .u32 used, .int .u32) :=
    (hregs "used" (by decide)).trans (by rw [hr0]; rfl)
  obtain ⟨_, dw, sb, soff, _, _, _, _, _, aIn, _, _, hstd, _, _, _, _, _, _, _, hinvm, _, _, _, _, _, _, rai, _⟩ :=
    hst
  have hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rw [hstd]; exact hinvm.1.2.2.2.2.2.2.2.1
  obtain ⟨_, hai_rf⟩ := ds_rf_u32 (zStreamLayoutOK_of_init h) rfl (by deflate_schema_field_tac) rfl rai
  have hd : dsTailRest prog gEnv m0 os0 =
      (dsTailRest prog gEnv m0 os0).getD 0 .nop :: (dsTailRest prog gEnv m0 os0).drop 1 := rfl
  rw [dsTail_shape, hd, vcStmtListGen_cons_mk, ← hd]
  unfold dsTailS0
  refine ds_subEq_u32_stmt hused (dsEval_arrow_strm_mk h hsr hstrm rfl (by decide) hai_rf) rfl ?_
  dsimp only
  exact hT2 K s0 _ stBid flush mb used hr0 hs0 hent
    ⟨_, hexit, rfl, rfl, rfl, by simp, fun x hx => RegEnv.lookup_set_ne _ _ _ (Ne.symm hx), used, _, aIn,
      hused, RegEnv.lookup_set_eq _ hused, rfl, stBid, sb, soff, hs0s, hstrm, rai⟩ hR

end Zlib.Proof
