import Zlib.Proof.Deflate.Main.Pending
import Zlib.Proof.Deflate.Init.EndSafe
import Zlib.Proof.Gzlib.Core

/-!
# `deflate()` segment 2b-then (`Zlib.Proof.DeflateMainLeadThen`): `flush_pending(strm)` and the
`avail_out == 0` early return
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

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

def dmLeadRetBlk : AnnStmt :=
  match dmLeadThen with
  | .block [_, .ifStmt _ t _] => t
  | x => x

/-- Named hypothesis: `{ s->last_flush = -1; return Z_OK; }` after `flush_pending` drained into a full
output buffer (`avail_out == 0`). -/
def DMLeadRet {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 m4 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (K : ContPost) (dw : DeflateWitness),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os → MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0) →
    (∀ x, x ≠ st → m3.blocks x = m.blocks x) →
    FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os →
    readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
    K.onReturn = (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os }
      dmLeadRetBlk

theorem dm_toInt_small : ∀ k : Nat, k ≤ 16 → (BitVec.ofInt IntKind.i32.bits (k : Int)).toInt = k := by decide

theorem dm_toInt_small' : ∀ k : Nat, k ≤ 16 → (BitVec.ofNat IntKind.i32.bits k).toInt = k := by decide

theorem dmLeadThen_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hret : DMLeadRet h userExt B) : DMLeadThen h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 p hp hp0
  let fp := flushPendingSpec h userExt
  dsimp only [dmLeadThen, dmLeadIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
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
  have hok_d := internalStateLayoutOK_of_init h
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, _, ⟨to_, hto⟩, _, _, _, _,
    _, hsbo, hfr, _, _, _, _, hno0, hao0, _, hwro, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  subst hdw
  -- blocks other than the state block are unchanged from `m` to `m3`
  have hob : ∀ x, x ≠ dw0.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; simp [DeflateWitness.ownedList])
  have hS := hob sb hsbne
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList])
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hne_st : dw0.stBid ≠ os.errnoBlk := by
    rw [hlibc.2.2.errnoBlkEq]; exact (hfr dw0.stBid (by simp [DeflateWitness.ownedList])).2
  have hle3 := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstc])
  have hlib3 := LocalEffect.to_libGlobalsOk hlibc hle3 (fun b hb _ => ⟨fun ht => (by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp (hfr dw0.stBid (by simp [DeflateWitness.ownedList])).1] at hb; simp at hb),
    id, id⟩)
  -- `bi_valid < 8` (correction 10, from the `DeflatePreW` record)
  have hbv8 : ∀ bv, readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have hfl : fieldLayout? prog.tags (.structTy "internal_state") "bi_valid" = some (5940, .int .i32) :=
      hok_d.fieldLayoutSome ⟨"bi_valid", 5940, .int .i32, 4, 4⟩
        (StructSchema.field?_mem (fld := "bi_valid") (by deflate_schema_field_tac)).1
    have heq : readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" =
        readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" "bi_valid" := by
      rw [← readField?_congr_block _ (hmu.2 dw0.stBid)]
      unfold readField?; simp only [hfl, bind, Option.bind]
      exact GzlibCore.readVal_eq_of_memMutRange hmut hstc hne_st (by decide) (Or.inl (by decide))
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [heq, hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small k (by omega), dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  have hco : coerceCallArgs m3 fp.spec.paramTys fp.spec.variadic
      [(.ptr sb soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] = some [.ptr sb soff] := by
    rw [fp.paramTys_eq, fp.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fp.pre_eq]
  have htc3 : TypedCell prog.tags m3 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; cases hp; exact ⟨_, _, blk, rfl, hS.trans hb, h1, h2, h3⟩
  have hwr3 : aO = 0 ∨ (Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw0.ownedList ∨ b = sb)) := by
    refine hwro.imp id fun ⟨hw, hd⟩ => ⟨?_, hd⟩
    rcases hw with ⟨b, o, blk, rfl, hb, hp, hin⟩
    have hbne : b ≠ dw0.stBid := fun e => hd b rfl (Or.inl (by rw [e]; simp [DeflateWitness.ownedList]))
    exact ⟨b, o, blk, rfl, (hob b hbne).trans hb, hp, hin⟩
  refine ⟨⟨hlib3, .ptr sb soff, sb, soff, dw0, nO, aO, rfl, rfl, htc3, hinv3,
    ⟨to_, (readNatField?_congr_block _ hS).trans hto⟩, hsbo, (readField?_congr_block _ hS).trans hno0,
    (readNatField?_congr_block _ hS).trans hao0, hwr3, fun bv hbv h8 => absurd (hbv8 bv hbv) (by omega)⟩, ?_⟩
  intro rv m4 os4 hpo
  rw [fp.post_eq] at hpo
  have hpo0 := hpo
  obtain ⟨⟨hrv, hos4, _, sp2, sb2, soff2, dw2, _, _, _, aO2, _, _, _, _, hargs2, hpt2, _, _, _, _, _, _, _, _, hao2,
    _⟩, _⟩ := hpo
  subst hrv; subst os4
  injection hargs2 with e3 _; subst e3; injection hpt2 with e4 e5; subst e4 e5
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨hlt2, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hao2
  have rAO4 : readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" =
      some (.int .u32 (BitVec.ofNat 32 aO2)) := dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hao2
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_out") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAO4
  rw [vcExprR_lit_mk]
  refine dm_eq0 hlt2 ?_
  by_cases hz : aO2 = 0
  · subst hz
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    exact hret m mc m3 m4 os sb soff flush dw0.stBid lf _ dw0 hpre0 hx f1 f2 hao hmu hlibc hmut hrd rfl hinv hinv3
      ⟨p, hp, hp0⟩ hob hpo0 hao2 rfl
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    refine ⟨m4, Or.inr ⟨p, hp, hp0, hpo0, by rw [hao2]; exact fun h0 => hz (Option.some.inj h0)⟩, ?_⟩
    simp [SymState.exitBlock, freeStack_nil, dmRegs3]

end Zlib.Proof
