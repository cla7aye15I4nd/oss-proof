import Zlib.Proof.Deflate.Main.Gz.Seq
import Zlib.Proof.Deflate.Main.Trl.Rest

/-!
# `deflate()` gzip states — reusable statement lemmas (`Zlib.Proof.DeflateMainGzStw`)

* `dmg_status_write`: `s->status = K;` (a `MemMutRange` of bytes 8..12 of the state block).
* `dmg_lf_ret`: `{ s->last_flush = -1; return Z_OK; }`.
* `dmg_flush_ret`: `flush_pending(strm); if (s->pending != 0) { s->last_flush = -1; return Z_OK; }` (the
  flush-and-return pattern of the header states).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dmg_structAt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mm : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw) :
    StructAt prog.tags mm dw.stBid 0 internalStateSchema true FieldVals.empty := by
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hinv.1.2.1
  refine HeapRwBlock.to_structAt_of_aligned hok_d ⟨blk, hb, hk, hp, by exact hsz, by exact hal⟩ ?_
  intro blk' hb'
  have rStrm : readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    hinv.1.2.2.2.2.2.2.2.1
  have hrs := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rStrm
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 := by decide
  rw [h0] at hrs
  exact isAligned_8_of_readVal_ptr (tags := prog.tags) (el := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hb' hrs

theorem dmg_ofInt_bmod (k : Int) :
    BitVec.ofInt IntKind.i32.bits (k.bmod (2 ^ IntKind.i32.bits)) = BitVec.ofInt IntKind.i32.bits k := by
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt, Int.bmod_bmod]

theorem dmg_status_write {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} {k : Int}
    {suf : LitSuffix} {rad : LitRadix} {sym? : Option String}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hK : ∀ m', MemMutRange mm m' dw.stBid 8 12 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) →
      K.normal (dmS sb soff flush dw.stBid lf m' os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush dw.stBid lf mm os)
      (.expr (.assign .eq (.arrow (.var "s") "status") (.lit k .i32 suf rad sym?))) := by
  have hsa := dmg_structAt h hinv
  dsimp only [dmS, dmRegs3]
  rw [vcStmtGen_expr_mk]
  apply sh1_vcExprDiscard_assign_arrow hsa
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at (fd := ⟨"status", 8, .int .i32, 4, 4⟩) (fld := "status") hsa
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .i32 (BitVec.ofInt IntKind.i32.bits k))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
      dmg_ofInt_bmod]) ?_
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  have hm' : MemMutRange mm m' dw.stBid 8 12 := by
    have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut'
  have hrd : readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) :=
    structAt_readField?_eq hs' rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  first
    | exact hK m' hm' hrd
    | (vc_steps; exact hK m' hm' hrd)

/-- `flush_pending(strm);` -/
def dmgFpCall : AnnStmt := .expr ((CExpr.var "flush_pending").call [CExpr.var "strm"])

/-- `if (s->pending != 0) { s->last_flush = -1; return Z_OK; }` -/
def dmgIfPend : AnnStmt :=
  .ifStmt (.binary .ne (.arrow (.var "s") "pending") (.lit 0))
    (.block [.expr (.assign .eq (.arrow (.var "s") "last_flush") (.unary .neg (.lit 1))), .returnStmt (some (.lit 0))])
    none

theorem dmg_flush_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mA : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness}
    (hfpre : FlushPendingPre prog gEnv m0 os0 mA os [.ptr sb soff])
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hret : ∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 mA os [.ptr sb soff] .void mB os →
      ∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
      ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
      readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
      K.onReturn (.int .i32 0) mC os)
    (hnorm : ∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 mA os [.ptr sb soff] .void mB os →
      readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
      K.normal (dmS sb soff flush dw.stBid lf mB os)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush dw.stBid lf mA os) [dmgFpCall, dmgIfPend] := by
  have hok_d := internalStateLayoutOK_of_init h
  let fp := flushPendingSpec h userExt
  dsimp only [dmS, dmRegs3, dmgFpCall, dmgIfPend]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  rw [h.base.gEnv_lookup_none "flush_pending" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "flush_pending" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_flush_pending]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "flush_pending" with
    | none => False | some spec => _
  rw [dm_ctr_fp h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨fp.sym_eq, fp.retTy_eq.symm, by rw [fp.paramTys_eq]; rfl, fp.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : coerceCallArgs mA fp.spec.paramTys fp.spec.variadic
      [(.ptr sb soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] = some [.ptr sb soff] := by
    rw [fp.paramTys_eq, fp.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fp.pre_eq]
  refine ⟨hfpre, fun rv mB osB hpo => ?_⟩
  rw [fp.post_eq] at hpo
  have hpo0 := hpo
  obtain ⟨⟨hrv, hosB, _, sp2, sb2, soff2, dw2, _, _, _, _, _, pend', _, _, hargs2, hpt2, hinvA', hinvB, _, _, _, _,
    _, _, _, _, hpdB, _⟩, _⟩ := hpo
  subst hrv; subst osB
  injection hargs2 with e3 _; subst e3; injection hpt2 with e4 e5; subst e4 e5
  have e6 := deflateStateInv_unique_de hinvA hinvA'; subst e6
  vc_steps
  obtain ⟨hltB, _⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) rfl hpdB
  have rPB : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" =
      some (.int .u64 (BitVec.ofNat 64 pend')) := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpdB
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rPB
  rw [vcExprR_lit_mk]
  refine dm_ne0_64 hltB ?_
  by_cases hz : pend' = 0
  · subst hz
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    first
      | exact hnorm mB hpo0 hpdB
      | (vc_steps; exact hnorm mB hpo0 hpdB)
      | (simp only [SymState.exitBlock, freeStack_nil]; exact hnorm mB hpo0 hpdB)
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    have hsa := dmg_structAt h hinvB
    vc_steps
    apply sh1_vcExprDiscard_assign_arrow hsa
    focus reg_lookup_tac
    focus decide
    focus str_not_mem_tac
    focus rfl
    focus rfl
    focus deflate_schema_field_tac
    focus decide
    vc_steps
    have em1 : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt) = -1 := by decide
    rw [em1]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    refine StructAt.vc_write_match_at (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (fld := "last_flush") hsa
      (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (rv := .int .i32 (-1))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
    refine ⟨⟨_, rfl⟩, fun mC _ hsC hmutC => ?_⟩
    have hmC : MemMutRange mB mC dw.stBid 76 80 := by
      have h0 : (0 : Int64).toInt.toNat = 0 := by decide
      simpa only [h0, Nat.zero_add] using hmutC
    have hrdC : readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) :=
      structAt_readField?_eq hsC rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    vc_steps
    exact hret mB hpo0 pend' hpdB hz mC hmC hrdC

end Zlib.Proof.DeflateMainGz
