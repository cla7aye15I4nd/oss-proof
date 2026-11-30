import Zlib.Proof.Deflate.Stored.Body.A1

/-!
# `deflate_stored` segment 2a-ii: statement 4 of the first loop (`have = s->strm->avail_out - have;`)
(`Zlib.Proof.DeflateStoredBodyA2`)

Hand-off: the next statement is 5, `left = (unsigned)(s->strstart - s->block_start);` (`u32 - i64`,
usual arithmetic `i64`, then a cast to `u32`). It needs `block_start` as a `readField?` value
`.int .i64 (BitVec.ofInt 64 bks)` (see `GzlibCore.readVal_i64_of_readIntField?_schema` for the proof
pattern; that module is not imported here) and `BitVec.toInt_sub` / `Int.bmod` arithmetic for the
value `(strstart - block_start)` (`0 ≤ · ≤ 2^30` from `DeflateStateInvCore`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def dsS4Expr : CExpr := .binary .sub (((CExpr.var "s").arrow "strm").arrow "avail_out") (.var "have")

theorem dsBodyA2_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsBodyATl prog gEnv m0 os0).drop 2 =
      .expr (.assign .eq (.var "have") dsS4Expr) :: (dsBodyATl prog gEnv m0 os0).drop 3 := rfl

theorem ds_sub_u32_val (a : Nat) (y : BitVec IntKind.u32.bits) (ha : a < 2 ^ 32) (hle : y.toNat ≤ a) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum (IntKind.usualArith .u32 .u32)
      (BitVec.ofInt (IntKind.usualArith .u32 .u32).bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits a)) -
        BitVec.ofInt (IntKind.usualArith .u32 .u32).bits (valIntNum .u32 y)))).toNat = a - y.toNat := by
  show (BitVec.ofInt IntKind.u32.bits (valIntNum .u32
      (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits a)) -
        BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y)))).toNat = _
  rw [show BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits a)) =
        BitVec.ofNat IntKind.u32.bits a from BitVec.eq_of_toNat_eq (ds_u32_cast_toNat _),
    show BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y) = y from BitVec.eq_of_toNat_eq (ds_u32_cast_toNat y),
    ds_u32_cast_toNat]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have e : (2 : Nat) ^ IntKind.u32.bits = 4294967296 := rfl
  have hy : y.toNat < 2 ^ IntKind.u32.bits := y.isLt
  have ha' : a < 4294967296 := ha
  rw [e] at hy ⊢
  omega

/-- State after statement 4: as `DsMidA0`, with `have = avail_out - (bi_valid + 42) / 8`. -/
def DsMidA1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ dsLoopLocals → s2.regs.lookup x = s0.regs.lookup x) ∧
  s2.regs.lookup "last" = some (.int .i32 0, .int .i32) ∧
  (∃ v, s2.regs.lookup "left" = some (v, .int .u32)) ∧
  (∃ v, s2.regs.lookup "all" = some (v, .int .i32)) ∧
  ∃ stBid flush sb soff, ∃ hout : BitVec IntKind.u32.bits, ∃ bv aOut : Nat,
    s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    s2.regs.lookup "len" = some (.int .u32 65535, .int .u32) ∧
    s2.regs.lookup "have" = some (.int .u32 hout, .int .u32) ∧
    StoredLoopState prog gEnv m0 os0 s0.mem s2.mem s2.os stBid flush ∧
    StoredStrict prog.tags s0.mem s2.mem stBid flush ∧
    storedLoopMeas prog.tags s2 = n ∧
    readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOut ∧
    (bv + 42) / 8 ≤ aOut ∧ hout.toNat = aOut - (bv + 42) / 8

/-- Obligation (segment 2a-iii): statements 5-10 from a `DsMidA1` state. -/
def DsBodyA3VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidA1 prog gEnv m0 os0 s0 n s2 →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      DsMidA prog gEnv m0 os0 s0 n s3 → K.normal s3) →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      StoredLoopExit prog gEnv m0 os0 s0 s3 → K.onBreak s3) →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s2 ((dsBodyATl prog gEnv m0 os0).drop 3)

theorem dsBodyA2VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hA3 : DsBodyA3VC h userExt) : DsBodyA2VC h userExt := by
  intro K s0 s2 n stBid flush mb used hr0 hs0 hent hmid hN hB
  obtain ⟨r, stk, m, os⟩ := s2
  obtain ⟨hos, hstk, hregs, hlast, hleft, hall, stB2, fl2, sb, soff, hv, bv, aOut, hs', hf', hlen,
    hhave, hst, hsx, hmeas, hstrm, hbvN, rao, hhv, hle⟩ := hmid
  have hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have hs0f : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) := by rw [hr0]; rfl
  rw [hs0s] at hs'; rw [hs0f] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, and_true,
    true_and] at hs' hf'
  subst hs' hf'
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hao32, hao_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl rao
  have hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := (hregs "s" (by decide)).trans hs0s
  have hdrop : (dsBodyATl prog gEnv m0 os0).drop 3 =
      (dsBodyATl prog gEnv m0 os0).getD 3 .nop :: (dsBodyATl prog gEnv m0 os0).drop 4 := rfl
  rw [dsBodyA2_shape, hdrop, vcStmtListGen_cons_mk, ← hdrop]
  unfold dsS4Expr
  refine ds_assign_u32_stmt hhave (dsEval_binary_int (op := .sub)
    (dsEval_arrow_strm_mk h hsr hstrm rfl (by decide) hao_rf) (dsEval_var_mk hhave rfl Val.noConfusion)
    rfl rfl (fun hc => absurd hc (by decide))) ?_
  dsimp only
  have hne : ∀ x, x ≠ "have" → (r.set "have" (.int .u32 (BitVec.ofInt IntKind.u32.bits
      (valIntNum (IntKind.usualArith .u32 .u32)
        (BitVec.ofInt (IntKind.usualArith .u32 .u32).bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits aOut)) -
          BitVec.ofInt (IntKind.usualArith .u32 .u32).bits (valIntNum .u32 hv))))) (.int .u32)).lookup x =
      r.lookup x := fun x hx => RegEnv.lookup_set_ne _ _ _ (Ne.symm hx)
  obtain ⟨vl, hvl⟩ := hleft
  obtain ⟨va, hva⟩ := hall
  refine hA3 K s0 _ n stBid flush mb used hr0 hs0 hent
    ⟨hos, hstk, fun x hx => (hne x (fun e => hx (by simp [dsLoopLocals, e]))).trans (hregs x hx),
      (hne "last" (by decide)).trans hlast, ⟨vl, (hne "left" (by decide)).trans hvl⟩,
      ⟨va, (hne "all" (by decide)).trans hva⟩, stBid, flush, sb, soff, _, bv, aOut, hs0s, hs0f,
      (hne "len" (by decide)).trans hlen, RegEnv.lookup_set_eq _ hhave, hst, hsx,
      by rw [← hmeas]; unfold storedLoopMeas; dsimp only; rw [hne "s" (by decide)],
      hstrm, hbvN, rao, by omega, ?_⟩
    (fun s3 hl hs hm => hN s3 (by rw [hl]; simp) hs hm) (fun s3 hl hs hx => hB s3 (by rw [hl]; simp) hs hx)
  rw [ds_sub_u32_val aOut hv hao32 (by omega), hhv]

end Zlib.Proof
