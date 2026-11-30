import Zlib.Proof.Deflate.Api.Params.Params3

/-!
# `deflateParams` segment 2b (`Zlib.Proof.DeflateApiParams4`): `s = strm->state`, `Z_DEFAULT_COMPRESSION`,
argument validation (`Z_STREAM_ERROR`)
-/

namespace Zlib.Proof.DeflateApiParams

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

/-- Registers after `s = strm->state;` and the `level` normalisation. -/
def dapRegs2 (sb : BlockId) (soff : Int64) (lv st : BitVec IntKind.i32.bits) (stB : BlockId) : RegEnv :=
  [("func", Val.undef, dapFuncTy),
   ("s", Val.ptr stB 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("strategy", Val.int IntKind.i32 st, CTy.int IntKind.i32),
   ("level", Val.int IntKind.i32 lv, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- Named hypothesis (segments 3–5): the body after the argument validation (`func = …` onward). -/
def DapTail2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits)
    (dw : DeflateWitness),
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      (dapKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
      { regs := dapRegs2 sb soff lv' st dw.stBid, stack := [], mem := mc, os := os } (dapStmts.drop 6)

set_option hygiene false in
local macro "ret_err" : tactic => `(tactic| (
  vc_steps
  try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq]
  exact ⟨⟨by decide, by decide⟩, dap_post_noop hpre0 (by decide) hmu hlibc⟩))

set_option hygiene false in
local macro "rng_part " L:term : tactic => `(tactic| (
  by_cases h1 : ($L).toInt < 0
  · try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq, h1]
    ret_err
  try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq, h1]
  by_cases h2 : 9 < ($L).toInt
  · try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq, h2]
    ret_err
  try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq, h2]
  by_cases h3 : st.toInt < 0
  · try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq, h3]
    ret_err
  try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq, h3]
  by_cases h4 : 4 < st.toInt
  · try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq, h4]
    ret_err
  try simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e0, e9, e4, gt_iff_lt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true, true_and, ne_eq, h4]
  first
    | exact ⟨$L, by omega, by omega, by omega, by omega, rfl⟩
    | (vc_steps; exact ⟨$L, by omega, by omega, by omega, by omega, rfl⟩)))

theorem dapTail1_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) (ht : DapTail2 h userExt fd) : DapTail1 h userExt fd := by
  intro m mc os sb soff lv st hpre hmu hlibc
  have hpre0 := hpre
  obtain ⟨_, sp, lv0, st0, hargs, hst⟩ := hpre
  injection hargs with e1 _
  rcases hst with hbad | ⟨sb', soff', dw, nextIn, nextOut, availIn, availOut, owned, hd, hpt, htc, hinv, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hok_s := zStreamLayoutOK_of_init h
  have hb := hmu.2
  have rState : readField? prog.tags mc (.ptr sb soff) "z_stream_s" "state" = some (.ptr dw.stBid 0) :=
    (readField?_congr_block _ (hb sb)).trans hinv.1.2.2.1
  have hsplit : dapStmts.drop 3 = (dapStmts.drop 3).take 3 ++ dapStmts.drop 6 := by
    have e6 : dapStmts.drop 6 = (dapStmts.drop 3).drop 3 := by rw [List.drop_drop]
    rw [e6]; exact (List.take_append_drop 3 _).symm
  rw [hsplit]
  refine vcStmtListGen_append (J := fun s' => ∃ lv' : BitVec IntKind.i32.bits, 0 ≤ lv'.toInt ∧ lv'.toInt ≤ 9 ∧
      0 ≤ st.toInt ∧ st.toInt ≤ 4 ∧
      s' = { regs := dapRegs2 sb soff lv' st dw.stBid, stack := [], mem := mc, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨lv', a1, a2, a3, a4, rfl⟩
    exact ht m mc os sb soff lv st lv' dw hpre0 hinv hmu hlibc a1 a2 a3 a4
  dsimp only [dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero]
  simp only [dapRegs1, List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  simp only [List.take, List.take_succ_cons, List.take_zero]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "state") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rState
  vc_steps
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
  vc_steps
  have e0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := by decide
  have e9 : (BitVec.ofInt IntKind.i32.bits 9).toInt = 9 := by decide
  have e4 : (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 := by decide
  refine ⟨⟨by decide, by decide⟩, fun hc => ⟨⟨_, rfl⟩, ?_⟩, fun hc => ?_⟩
  · vc_steps
    rng_part (BitVec.ofInt IntKind.i32.bits 6)
  · vc_steps
    rng_part lv

end Zlib.Proof.DeflateApiParams
