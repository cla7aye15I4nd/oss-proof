import Zlib.Proof.Deflate.Main.Trl.Post

/-!
# `deflate()` trailer (`Zlib.Proof.DeflateMainTrl`)

`dmTrlStmts` = `if (flush != Z_FINISH) return Z_OK;` `if (s->wrap <= 0) return Z_STREAM_END;` ++ the write
part (`dmTrlStmts.drop 2`: the `wrap == 2` / `putShortMSB` trailer, `flush_pending`, `wrap = -wrap`, final
return). The two early returns are proved here (`dmt_if1`, `dmt_if2`); the write part is the named
hypothesis `DMTrlWrite`, entered with `DMTrlPreC`, `flush = Z_FINISH`, `wrap > 0`.
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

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

def dmtIf1 : AnnStmt := dmTrlStmts.headD (.block [])
def dmtIf2 : AnnStmt := (dmTrlStmts.drop 1).headD (.block [])

theorem dmt_split : dmTrlStmts = dmtIf1 :: dmtIf2 :: dmTrlStmts.drop 2 := by rfl

theorem dmt_lei {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if a.toInt ≤ b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .le (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .i32 .i32 = .i32 := rfl
  by_cases hab : a.toInt ≤ b.toInt
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk

/-- `avail_out ≠ 0` carried from the entry memory to `m3` (only `last_flush` changed). -/
theorem dmt_ao3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m mc m3 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hmu : MemBlocksUnchanged m mc) (hmut : MemMutRange mc m3 dw.stBid 76 80)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) :
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  rw [readNatField?_congr_block _ ((hmut.2.1 sb hsbne).trans (hmu.2 sb))]
  exact hao

/-- Named hypothesis: the trailer write part (`dmTrlStmts.drop 2`), entered with `Z_FINISH`, `wrap > 0`. -/
def DMTrlWrite {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ mm, DMTrlPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    flush.toInt = 4 →
    ∀ w, readIntField? prog.tags mm (.ptr st 0) "internal_state" "wrap" = some w → 0 < w →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      (dmS sb soff flush st lf mm os) (dmTrlStmts.drop 2)

/-- `DMTrailer` against the corrected entry predicate. -/
def DMTrailerC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ mm, DMTrlPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      (dmS sb soff flush st lf mm os) dmTrlStmts

theorem dmt_if1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {m3 mm : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} {N : SymState → Prop}
    (hret : flush.toInt ≠ 4 →
      DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) mm os)
    (hn : flush.toInt = 4 → N (dmS sb soff flush st lf mm os)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := N }
      (dmS sb soff flush st lf mm os) [dmtIf1] := by
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  dsimp only [dmtIf1, dmTrlStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  have h4 : (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 := by decide
  simp only [h4]
  refine ⟨fun hc => hret (fun e => hc (by rw [e]; decide)), fun hc => hn (Classical.byContradiction fun e => hc (by
    have hb : (flush.toInt != 4) = true := by simp [e]
    simp only [hb, decide_true, ↓reduceIte]; decide))⟩

theorem dmt_if2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {m3 mm : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} {N : SymState → Prop} {w : Int}
    (hw : readIntField? prog.tags mm (.ptr st 0) "internal_state" "wrap" = some w) (hwr : -2 ≤ w ∧ w ≤ 2)
    (hret : w ≤ 0 →
      DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 1) mm os)
    (hn : 0 < w → N (dmS sb soff flush st lf mm os)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := N }
      (dmS sb soff flush st lf mm os) [dmtIf2] := by
  have hok_d := internalStateLayoutOK_of_init h
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  dsimp only [dmtIf2, dmTrlStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  have rW : readField? prog.tags mm (.ptr st 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits w)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hw
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "wrap")
    (b := st) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rW
  rw [vcExprR_lit_mk]
  refine dmt_lei ?_
  have hwt : (BitVec.ofInt IntKind.i32.bits w).toInt = w := by
    obtain ⟨h1, h2⟩ := hwr
    obtain rfl | rfl | rfl | rfl | rfl : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
    all_goals decide
  have h0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := by decide
  vc_steps
  try simp only [hwt, h0]
  refine ⟨fun hc => hret ?_, fun hc => hn ?_⟩
  · by_cases hle : w ≤ 0
    · exact hle
    · exact (hc (by first | (simp only [hle, decide_false, ↓reduceIte, Bool.false_eq_true]) | simp [hle])).elim
  · by_cases hle : w ≤ 0
    · exact (hc (by first | (simp only [hle, decide_true, ↓reduceIte]; decide) | simp [hle, IntKind.bits])).elim
    · omega

/-- The trailer from the corrected entry predicate, modulo the write part. -/
theorem dmTrailerC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hw : DMTrlWrite h userExt B) : DMTrailerC h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
  have hw' := hw m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
  subst hdw
  have hA3 := dmt_ao3 hpre hmu hmut hinv hao
  obtain ⟨w, hwm, hwr1, hwr2⟩ := hd.1.1.2.2.1.1.2.2.2.2.2.2.2.2.2.1
  rw [show dmTrlStmts = [dmtIf1] ++ ([dmtIf2] ++ dmTrlStmts.drop 2) from dmt_split]
  refine vcStmtListGen_append (J := fun s' => s' = dmS sb soff flush dw.stBid lf mm os ∧ flush.toInt = 4)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact dmt_if1 h userExt B (fun hf => dmt_post_ret 0 hd.1 hd.2.1 hA3 (fun _ => hf) f1) (fun hf => ⟨rfl, hf⟩)
  rintro s' ⟨rfl, hf4⟩
  refine vcStmtListGen_append (J := fun s' => s' = dmS sb soff flush dw.stBid lf mm os ∧ 0 < w)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact dmt_if2 h userExt B hwm ⟨hwr1, hwr2.1⟩
      (fun _ => dmt_post_ret 1 hd.1 hd.2.1 hA3 (fun e => absurd e (by decide)) f1) (fun hp => ⟨rfl, hp⟩)
  rintro s' ⟨rfl, hwp⟩
  exact hw' hf4 w hwm hwp

/-- The extra clauses `DMTrlPreC` adds to the shared `DMTrlPre` (Z1–Z3), as a named hypothesis. -/
def DMTrlPreExtra (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m3 mm os sb soff flush dw lf, DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    dmtDrain prog mm sb soff ∧ dmtPend0 prog mm flush dw ∧ dmtLex prog m3 mm sb soff flush dw

theorem dmt_preExtra (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : DMTrlPreExtra prog gEnv m0 os0 :=
  fun _ _ _ _ _ _ _ _ hd => dmt_extra_of hd

theorem dmTrailer_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMTrlPreExtra prog gEnv m0 os0)
    (hw : DMTrlWrite h userExt B) : DMTrailer h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
  exact dmTrailerC_of h userExt B hw m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd
    dw hdw hinv hinv3 mm ⟨hd, hz _ _ _ _ _ _ _ _ hd⟩

end Zlib.Proof.DeflateMainTrl
