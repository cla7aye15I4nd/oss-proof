import Zlib.Proof.Deflate.Main.Gz.Bytes

/-!
# `deflate()` GZIP_STATE NULL branch — the 7 header bytes (`Zlib.Proof.DeflateMainGzNullB`)

`put_byte(s, 0)` × 5, `put_byte(s, s->level == 9 ? 2 : (s->strategy >= Z_HUFFMAN_ONLY || s->level < 2 ? 4 : 0))`,
`put_byte(s, OS_CODE)`. Proved: `dmg_val_level` (the value side condition of `BitStreamHeap.vc_put_byte` for the
level byte, from a `StructAt` carrying `level` / `strategy`). Still open: `DMGzNullBytes` itself — it needs the
`StructAt` of the post-`pending++` memory extended with `level`/`strategy` (`StructAt.withField` +
`GzlibCore.readVal_eq_of_memMutRange` over bytes 40..48), then five `dmg_val_lit`, `dmg_val_level`, `dmg_val_lit`
steps as in `dmGzMagic_of`, closed by `dmg_bytesOut_of_bsh (k := 7)` from `pending = 3`.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl
open Zlib.Proof.TreesCore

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

/-- The level-byte expression. -/
def dmgLevelExpr : CExpr :=
  match dmgNT.getD 5 (.block []) with
  | .block [.expr (.assign _ _ (.cast _ e))] => e
  | _ => .lit 0

theorem dmg_gei {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if a.toInt ≥ b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .ge (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .i32 .i32 = .i32 := rfl
  by_cases hab : a.toInt ≥ b.toInt
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk

theorem dmg_lti {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if a.toInt < b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .i32 .i32 = .i32 := rfl
  by_cases hab : a.toInt < b.toInt
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk

theorem dmg_val_level {prog : Prog} {gEnv : Env} {contracts : ContractEnv} {r : RegEnv} {mm : Mem} {os : OSState}
    {st pb : BlockId} {lv sg : Int} {vals : FieldVals}
    (hx : r.lookup "s" = some (.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr))
    (hs : StructAt prog.tags mm st 0 internalStateSchema true vals)
    (hlv : vals "level" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits lv)))
    (hsg : vals "strategy" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits sg))) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := mm, os := os } []
      [(st, Int64.ofInt 40, 8)] dmgLevelExpr
      (fun rv _ s2 _ mh2 => s2 = { regs := r, stack := [], mem := mm, os := os } ∧ (∀ p ∈ mh2, p.1 ≠ pb) ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  dsimp only [dmgLevelExpr, dmgNT, dmgNullThen, dmgNullIf, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts,
    deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq,
    List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_paren_mk]
  vc_steps
  refine sh1_vcExprR_arrow (fd := ⟨"level", 196, .int .i32, 4, 4⟩) hs hx (by decide) (by decide) rfl rfl
    (by deflate_schema_field_tac) (by decide)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inr (Or.inl (by dsimp only; decide)))
    hlv ?_
  rw [vcExprR_lit_mk]
  refine dm_eqi ?_
  simp only [vcBranch, vcTruthy]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [vcExprR_lit_mk]
    exact ⟨rfl, fun _ hp => (List.not_mem_nil hp).elim, IntKind.i32, _, rfl⟩
  rw [vcExprR_paren_mk]
  vc_steps
  refine sh1_vcExprR_arrow (fd := ⟨"strategy", 200, .int .i32, 4, 4⟩) hs hx (by decide) (by decide) rfl rfl
    (by deflate_schema_field_tac) (by decide) (fun _ hp => by cases hp) hsg ?_
  rw [vcExprR_lit_mk]
  refine dmg_gei ?_
  simp only [vcBranch, vcTruthy]
  refine ⟨fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ?_⟩
  rotate_left 2
  · vc_steps
    refine sh1_vcExprR_arrow (fd := ⟨"level", 196, .int .i32, 4, 4⟩) hs hx (by decide) (by decide) rfl rfl
      (by deflate_schema_field_tac) (by decide) (fun _ hp => by cases hp) hlv ?_
    rw [vcExprR_lit_mk]
    refine dmg_lti ?_
    simp only [vcBranch, vcTruthy]
    refine ⟨fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    all_goals (rw [vcExprR_lit_mk]; exact ⟨rfl, fun _ hp => (List.not_mem_nil hp).elim, IntKind.i32, _, rfl⟩)
  all_goals (rw [vcExprR_lit_mk]; exact ⟨rfl, fun _ hp => (List.not_mem_nil hp).elim, IntKind.i32, _, rfl⟩)

end Zlib.Proof.DeflateMainGz
