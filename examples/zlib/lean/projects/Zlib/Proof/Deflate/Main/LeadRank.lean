import Zlib.Proof.Deflate.Main.LeadElse
import Zlib.Proof.Deflate.Main.PreCongr
import Zlib.Proof.Deflate.Init.EndSafe

/-!
# `deflate()` segment 2b-rank (`Zlib.Proof.DeflateMainLeadRank`): `RANK(flush) <= RANK(old_flush)` when `avail_in == 0`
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

/-- Named hypothesis: `ERR_RETURN(strm, Z_BUF_ERROR)` at the post-`last_flush` memory (registers `dmRegs3`). -/
def DMRankErr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some 0 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0 →
    vcExprDiscard prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os }
      [] [] (dmErrExpr 5)
      (fun s1 _ _ => vcExprR prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv s1 [] []
        (CExpr.unary .neg (CExpr.lit 5)).paren.paren fun rv _ s1 _ _ =>
          vcCast s1.mem (.int .i32) rv fun cv _ =>
            (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn cv s1.exitFn s1.os)

theorem dm_k (x : BitVec IntKind.i32.bits) (h1 : -16 ≤ x.toInt) (h2 : x.toInt ≤ 16) :
    ∃ k : Nat, k ≤ 32 ∧ x = BitVec.ofInt IntKind.i32.bits ((k : Int) - 16) :=
  ⟨(x.toInt + 16).toNat, by omega, by
    rw [show ((x.toInt + 16).toNat : Int) - 16 = x.toInt by omega, BitVec.ofInt_toInt]⟩

theorem dm_ofInt_toInt (z : Int) (h1 : -16 ≤ z) (h2 : z ≤ 16) : (BitVec.ofInt IntKind.i32.bits z).toInt = z := by
  have hz : z = ((z + 16).toNat : Int) - 16 := by omega
  have := (by decide : ∀ k : Nat, k ≤ 32 → (BitVec.ofInt IntKind.i32.bits ((k : Int) - 16)).toInt = (k : Int) - 16)
    (z + 16).toNat (by omega)
  rw [hz]; exact this

theorem dm_mul2 (x : BitVec IntKind.i32.bits) (h1 : -16 ≤ x.toInt) (h2 : x.toInt ≤ 16) :
    (x * BitVec.ofInt IntKind.i32.bits 2).toInt = x.toInt * 2 := by
  obtain ⟨k, hk, rfl⟩ := dm_k x h1 h2
  exact (by decide : ∀ k : Nat, k ≤ 32 → (BitVec.ofInt IntKind.i32.bits ((k : Int) - 16) *
    BitVec.ofInt IntKind.i32.bits 2).toInt = (BitVec.ofInt IntKind.i32.bits ((k : Int) - 16)).toInt * 2) k hk

theorem dm_mul2s (x : BitVec IntKind.i32.bits) (c : Nat) (hc : c ≤ 9) (h1 : -16 ≤ x.toInt) (h2 : x.toInt ≤ 16) :
    (x * BitVec.ofInt IntKind.i32.bits 2 - BitVec.ofInt IntKind.i32.bits c).toInt = x.toInt * 2 - c := by
  obtain ⟨k, hk, rfl⟩ := dm_k x h1 h2
  exact (by decide : ∀ c : Nat, c ≤ 9 → ∀ k : Nat, k ≤ 32 → (BitVec.ofInt IntKind.i32.bits ((k : Int) - 16) *
    BitVec.ofInt IntKind.i32.bits 2 - BitVec.ofInt IntKind.i32.bits c).toInt =
      (BitVec.ofInt IntKind.i32.bits ((k : Int) - 16)).toInt * 2 - c) c hc k hk

theorem dm_c2 : (BitVec.ofInt IntKind.i32.bits 2).toInt = 2 := by decide
theorem dm_c4 : (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 := by decide
theorem dm_c9 : (BitVec.ofInt IntKind.i32.bits 9).toInt = 9 := by decide
theorem dm_c0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := by decide
theorem dm_minmax : IntKind.i32.minVal = -2147483648 ∧ IntKind.i32.maxVal = 2147483647 := by decide

theorem dmLeadRank_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (herr : DMRankErr h userExt B) : DMLeadRank h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 hp0 hai
  have herr' := herr m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    hp0 hai
  subst hdw
  have hlr := hx.lastFlushRange sb soff flush dw rfl hinv lf hlf
  dsimp only [dmLeadElse, dmLeadIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  have hok_s := zStreamLayoutOK_of_init h
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, _, _, _, _, _, _,
    _, hsbo, hfr, _, _, _, hai0, _, _, _, _, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; simp [DeflateWitness.ownedList])
  have hS : m3.blocks sb = m.blocks sb := (hmut.2.1 sb hsbne).trans (hmu.2 sb)
  have rAI : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat 32 0)) :=
    (readField?_congr_block _ hS).trans (dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hai)
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_in") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAI
  rw [vcExprR_lit_mk]
  refine dm_eq0 (by decide) ?_
  simp only [↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
    not_false_eq_true, true_implies]
  vc_steps
  have hF1 : -16 ≤ flush.toInt := by omega
  have hF2 : flush.toInt ≤ 16 := by omega
  have hL := dm_ofInt_toInt lf (by omega) (by omega)
  have hm9 := dm_mul2s flush 9 (by decide) hF1 hF2
  have hm2 := dm_mul2 flush hF1 hF2
  have hl2 := dm_mul2 (BitVec.ofInt IntKind.i32.bits lf) (by omega) (by omega)
  have hl9 := dm_mul2s (BitVec.ofInt IntKind.i32.bits lf) 9 (by decide) (by omega) (by omega)
  have hl0 := dm_mul2s (BitVec.ofInt IntKind.i32.bits lf) 0 (by decide) (by omega) (by omega)
  have hf0 := dm_mul2s flush 0 (by decide) hF1 hF2
  have hz0 : ∀ x : BitVec IntKind.i32.bits, x - 0 = x := fun x => by simp
  have hm9' : (flush * BitVec.ofInt IntKind.i32.bits 2 - BitVec.ofInt IntKind.i32.bits 9).toInt = flush.toInt * 2 - 9 := by
    simpa using hm9
  have hl9' : (BitVec.ofInt IntKind.i32.bits lf * BitVec.ofInt IntKind.i32.bits 2 - BitVec.ofInt IntKind.i32.bits 9).toInt =
      lf * 2 - 9 := by simpa [hL] using hl9
  have hl2' : (BitVec.ofInt IntKind.i32.bits lf * BitVec.ofInt IntKind.i32.bits 2).toInt = lf * 2 := by
    simpa [hL] using hl2
  simp only [dm_c2, dm_c4, dm_c9, dm_c0, dm_minmax.1, dm_minmax.2, hL, hm9, hm2, hl2, hl9, hl0, hf0,
    decide_eq_true_eq]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  by_cases hF4 : flush.toInt > 4
  · simp only [hF4, decide_true, ↓reduceIte, dm_one', not_false_eq_true, true_implies,
      not_true_eq_false, false_implies, and_true]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    vc_steps
    try simp only [dm_c2, dm_c4, dm_c9, dm_c0, dm_minmax.1, dm_minmax.2, hL, hm9, hm2, hl2, hl9, hl0, hf0, decide_eq_true_eq, ↓reduceIte, dm_one', dm_zero', not_true_eq_false, not_false_eq_true, true_implies, false_implies, and_true, true_and, bne_iff_ne, ne_eq, decide_not, Bool.not_eq_true']
    repeat (first
      | exact herr'
      | exact ⟨m3, Or.inl ⟨rfl, hp0, fun _ hlf h4 => by (try simp only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, bne_iff_ne, ne_eq, dm_c2, dm_c4, dm_c9, dm_c0, hL, hm9', hm2, hl2', hl9', hz0, dm_minmax.1, dm_minmax.2] at *); omega⟩, rfl⟩
      | (refine ⟨m3, Or.inl ⟨rfl, hp0, fun _ hlf h4 => by (try simp only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, bne_iff_ne, ne_eq, dm_c2, dm_c4, dm_c9, dm_c0, hL, hm9', hm2, hl2', hl9', hz0, dm_minmax.1, dm_minmax.2] at *); omega⟩, ?_⟩; simp [SymState.exitBlock, freeStack_nil, dmRegs3]; done)
      | (dsimp only [kJoinOf]; refine ⟨m3, Or.inl ⟨rfl, hp0, fun _ hlf h4 => by (try simp only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, bne_iff_ne, ne_eq, dm_c2, dm_c4, dm_c9, dm_c0, hL, hm9', hm2, hl2', hl9', hz0, dm_minmax.1, dm_minmax.2] at *); omega⟩, ?_⟩; simp [SymState.exitBlock, freeStack_nil, dmRegs3]; done)
      | (refine ⟨⟨by omega, by omega⟩, ?_⟩)
      | (refine ⟨by omega, by omega⟩)
      | (intro _)
      | (split <;> try simp only [dm_c2, dm_c4, dm_c9, dm_c0, dm_minmax.1, dm_minmax.2, hL, hm9, hm2, hl2, hl9, hl0, hf0, decide_eq_true_eq, ↓reduceIte, dm_one', dm_zero', not_true_eq_false, not_false_eq_true, true_implies, false_implies, and_true, true_and, bne_iff_ne, ne_eq, decide_not, Bool.not_eq_true'])
      | (apply And.intro))
  · simp only [hF4, decide_false, ↓reduceIte, dm_zero', not_false_eq_true, true_implies,
      not_true_eq_false, false_implies, true_and, Bool.false_eq_true]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    vc_steps
    try simp only [dm_c2, dm_c4, dm_c9, dm_c0, dm_minmax.1, dm_minmax.2, hL, hm9, hm2, hl2, hl9, hl0, hf0, decide_eq_true_eq, ↓reduceIte, dm_one', dm_zero', not_true_eq_false, not_false_eq_true, true_implies, false_implies, and_true, true_and, bne_iff_ne, ne_eq, decide_not, Bool.not_eq_true']
    repeat (first
      | exact herr'
      | exact ⟨m3, Or.inl ⟨rfl, hp0, fun _ hlf h4 => by (try simp only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, bne_iff_ne, ne_eq, dm_c2, dm_c4, dm_c9, dm_c0, hL, hm9', hm2, hl2', hl9', hz0, dm_minmax.1, dm_minmax.2] at *); omega⟩, rfl⟩
      | (refine ⟨m3, Or.inl ⟨rfl, hp0, fun _ hlf h4 => by (try simp only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, bne_iff_ne, ne_eq, dm_c2, dm_c4, dm_c9, dm_c0, hL, hm9', hm2, hl2', hl9', hz0, dm_minmax.1, dm_minmax.2] at *); omega⟩, ?_⟩; simp [SymState.exitBlock, freeStack_nil, dmRegs3]; done)
      | (dsimp only [kJoinOf]; refine ⟨m3, Or.inl ⟨rfl, hp0, fun _ hlf h4 => by (try simp only [decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, bne_iff_ne, ne_eq, dm_c2, dm_c4, dm_c9, dm_c0, hL, hm9', hm2, hl2', hl9', hz0, dm_minmax.1, dm_minmax.2] at *); omega⟩, ?_⟩; simp [SymState.exitBlock, freeStack_nil, dmRegs3]; done)
      | (refine ⟨⟨by omega, by omega⟩, ?_⟩)
      | (refine ⟨by omega, by omega⟩)
      | (intro _)
      | (split <;> try simp only [dm_c2, dm_c4, dm_c9, dm_c0, dm_minmax.1, dm_minmax.2, hL, hm9, hm2, hl2, hl9, hl0, hf0, decide_eq_true_eq, ↓reduceIte, dm_one', dm_zero', not_true_eq_false, not_false_eq_true, true_implies, false_implies, and_true, true_and, bne_iff_ne, ne_eq, decide_not, Bool.not_eq_true'])
      | (apply And.intro))

end Zlib.Proof
