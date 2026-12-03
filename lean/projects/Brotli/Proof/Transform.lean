import Brotli.Code.c.common.«transform.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/common/transform.c`: `ToUpperCase`, `Shift`

`ToUpperCase(p, len)` upper-cases the UTF-8 sequence at `p` in place and returns its length;
`Shift(word, word_len, parameter)` adds `parameter` to the code point of the UTF-8 sequence at
`word` in place and returns its length. Both are called by `BrotliTransformDictionaryWord` on
`&dst[idx - len]`. `ToUpperCase_body` and `Shift_body` prove the bodies in `SepLogic.PCM`.

- `ToUpperCase` touches `p[i]` only for `i < min(len, 3)`, so it owns exactly those bytes
  (`UpBytes`, none when `len ≤ 0`, in which case `p` may be any value, NULL included).
- `Shift` reads `word[0]` before it looks at `word_len`, so it owns `word[0]` for every
  `word_len` and `word[1 .. min(word_len, 4))` besides (`ShBytes`). The first byte is a
  precondition even when `word_len ≤ 0`: in `BrotliTransformDictionaryWord` it is
  `dst[idx - len]`, the first byte of the word just copied into `dst`, or `dst[idx]` when
  nothing was copied; that the caller's buffer holds it is not proved here.
- The bytes are writable, at any offset of any block, and are given back each holding some
  value (`UpBytesOut`, `ShBytesOut`). `parameter` and the bytes' values are arbitrary; all of
  `Shift`'s arithmetic is unsigned.

Each proof splits on the number of bytes owned and runs `pcm_run` once per case, with
`byte_assist` where the stepper stops: a read `p[i]` of a byte held at its declared type
`uint8_t` (the stepper's index rule looks for the byte at the type without its typedefs), the
lvalue `p[i]` of a store (`wp_index_lval_rw`; the stepper has no rule for an index lvalue), and
a branch whose guard contradicts the case (`exfalso; pcm_bound`). `ex_close` hands the bytes
back without their values.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's `Goal.safety`.
-/


set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Brotli.Proof.Transform

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Brotli.Transform

/-- `uint8_t`, the element type of `p` and `word`. -/
abbrev u8Ty : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))

/-- The bytes `ToUpperCase(p, len)` may touch: `p[0 .. min(len, 3))` (none when `len ≤ 0`),
writable, byte `i` holding `cs i`. Indexed by `max(len, 0)`. -/
def UpBytes (tags : TypeEnv) (b : BlockId) (o : Nat) (cs : Nat → BitVec 8) : Nat → PProp
  | 0 => pemp
  | 1 => PointsToRW tags b (o + 0) u8Ty (.int .u8 (cs 0))
  | 2 =>
    PointsToRW tags b (o + 0) u8Ty (.int .u8 (cs 0)) ∗
    PointsToRW tags b (o + 1) u8Ty (.int .u8 (cs 1))
  | _ + 3 =>
    PointsToRW tags b (o + 0) u8Ty (.int .u8 (cs 0)) ∗
    PointsToRW tags b (o + 1) u8Ty (.int .u8 (cs 1)) ∗
    PointsToRW tags b (o + 2) u8Ty (.int .u8 (cs 2))

/-- The same bytes afterwards, each holding some value. -/
def UpBytesOut (tags : TypeEnv) (b : BlockId) (o : Nat) : Nat → PProp
  | 0 => pemp
  | 1 => pexists fun v => PointsToRW tags b (o + 0) u8Ty v
  | 2 =>
    (pexists fun v => PointsToRW tags b (o + 0) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 1) u8Ty v)
  | _ + 3 =>
    (pexists fun v => PointsToRW tags b (o + 0) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 1) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 2) u8Ty v)

/-- `ToUpperCase(p, len)`. Ghost: `p`, the block and offset it points at when `len > 0`, the
bytes, and `len`. -/
def upSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_ToUpperCase.params.map (·.ty)
  retTy := sourceTU_fn_ToUpperCase.retTy
  ghost := Val × BlockId × Nat × (Nat → BitVec 8) × BitVec 32
  pre := fun g args =>
    let (pv, b, o, cs, ln) := g
    ⌜args = [pv, .int .i32 ln] ∧
      (ln.toInt ≤ 0 ∨ (pv = .ptr b (Int64.ofInt (o : Int)) ∧ o + 3 < ptrDiffLimit))⌝ ∗
    UpBytes tags b o cs ln.toInt.toNat
  post := fun g _ rv =>
    let (_, b, o, _, ln) := g
    ⌜PCMRetCanon sourceTU_fn_ToUpperCase.retTy rv⌝ ∗ UpBytesOut tags b o ln.toInt.toNat

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {m : Mem}
  {os : OSState} {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx}
  {mods : ModSet} {k : Cont} {Φ : Val → Mem → OSState → Prop}

/-- The lvalue `p[i]` of a byte pointer, where the byte is held writable. -/
theorem wp_index_lval_rw {b o i : Nat} {pty el ity ty : CTy} {ik : IntKind} {bv : BitVec ik.bits}
    {v : Val} {R : PProp} {F : Heaplet}
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = .int .u8)
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hs : PCMSt m (PointsToRW prog.tags b (o + i) ty v ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + i : Nat) : Int)) el) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .lval (.ptr b (Int64.ofInt (o : Int))) pty :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hszEl : sizeofTy prog.tags el = 1 := by
    have hsk : scalarKind? el = some (.int .u8) := by unfold scalarKind?; rw [hel]
    rw [sizeofTy_scalar prog.tags hsk]; rfl
  obtain ⟨bm, hs1⟩ := PCMSt.elim_exists_sep hs
  have hs2 : PCMSt m (PointsTo prog.tags b (o + i) Frac.full ty v ∗
      (⌜bm.perm = .rw⌝ ∗ BlockInfo b bm ∗ R)) F := hs1.conseq (by pcm_cancel)
  obtain ⟨blk, hlive, hsz⟩ := PCMSt.pointsTo_live hs2
  exact WP.index_lval_byte (bm := BlockMeta.ofBlock blk) hpty hszEl hidx
    (by simp only [BlockMeta.ofBlock]; omega) ⟨blk, hlive, rfl⟩ hk

end

/-- The lvalue `p[i]` (`i < 4`) of a byte held writable. -/
macro "byte_lval" : tactic => `(tactic| first
  | refine wp_index_lval_rw (i := 0) rfl rfl rfl (by pcm_get_st) ?_
  | refine wp_index_lval_rw (i := 1) rfl rfl rfl (by pcm_get_st) ?_
  | refine wp_index_lval_rw (i := 2) rfl rfl rfl (by pcm_get_st) ?_
  | refine wp_index_lval_rw (i := 3) rfl rfl rfl (by pcm_get_st) ?_)

/-- Where `pcm_run` stops in these functions: a read `p[i]` (`i < 4`) of a byte held at the
declared element type `uint8_t`, the lvalue `p[i]`, and a branch whose guard contradicts the
case being proved. -/
macro "byte_assist" : tactic => `(tactic| first
  | (refine WP.index_read_pointsToRW (idx := 0) (sz := 1) (ty := u8Ty)
        rfl rfl rfl rfl (by decide) (by pcm_nomods) (by pcm_get_st) ?_
     intro _hcan
     try (obtain ⟨_rbv, _hveq⟩ := canon_int_eq _hcan; subst _hveq))
  | (refine WP.index_read_pointsToRW (idx := 1) (sz := 1) (ty := u8Ty)
        rfl rfl rfl rfl (by decide) (by pcm_nomods) (by pcm_get_st) ?_
     intro _hcan
     try (obtain ⟨_rbv, _hveq⟩ := canon_int_eq _hcan; subst _hveq))
  | (refine WP.index_read_pointsToRW (idx := 2) (sz := 1) (ty := u8Ty)
        rfl rfl rfl rfl (by decide) (by pcm_nomods) (by pcm_get_st) ?_
     intro _hcan
     try (obtain ⟨_rbv, _hveq⟩ := canon_int_eq _hcan; subst _hveq))
  | (refine WP.index_read_pointsToRW (idx := 3) (sz := 1) (ty := u8Ty)
        rfl rfl rfl rfl (by decide) (by pcm_nomods) (by pcm_get_st) ?_
     intro _hcan
     try (obtain ⟨_rbv, _hveq⟩ := canon_int_eq _hcan; subst _hveq))
  | byte_lval
  | (exfalso; pcm_bound))

/-- A written byte, handed back without its value. -/
theorem rw_ex {tags : TypeEnv} {b o : Nat} {ty : CTy} {v : Val} :
    PointsToRW tags b o ty v ⊢ pexists fun v => PointsToRW tags b o ty v :=
  pexists_intro v (Entails.refl _)

/-- Forget the value of every `PointsToRW` atom on the left of an entailment. -/
syntax "ex_weak" : tactic
macro_rules
  | `(tactic| ex_weak) => `(tactic| first
    | exact rw_ex
    | exact psep_mono (by ex_weak) (by ex_weak)
    | exact Entails.refl _)

/-- A postcondition that hands each byte back with some value: forget the values held, then
cancel the atoms up to order. -/
macro "ex_close" : tactic => `(tactic| (
  try simp only [u8Ty]
  exact Entails.trans (by ex_weak) (by pcm_cancel)))

theorem ToUpperCase_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ToUpperCase" sourceTU_fn_ToUpperCase (upSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨pv, b, o, cs, ln⟩
  have hpre := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hcase⟩, _hSt⟩ := hpre
  injection heq with hp t1
  injection t1 with hp2 _
  injection hp2 with _ hb
  have hb' := hb.symm
  subst hb' hp
  dsimp only at _hSt hk
  by_cases h0 : ln.toInt ≤ 0
  · have hn : ln.toInt.toNat = 0 := by omega
    simp only [hn, UpBytes, UpBytesOut] at _hSt hk
    pcm_run with byte_assist
    all_goals ex_close
  obtain ⟨hpv, hlo⟩ := hcase.resolve_left h0
  subst hpv
  by_cases h1 : ln.toInt = 1
  · have hn : ln.toInt.toNat = 1 := by omega
    simp only [hn, UpBytes, UpBytesOut, u8Ty] at _hSt hk
    have hln : ln = 1#32 := by apply BitVec.eq_of_toInt_eq; rw [h1]; decide
    subst hln
    pcm_run with byte_assist
    all_goals ex_close
  by_cases h2 : ln.toInt = 2
  · have hn : ln.toInt.toNat = 2 := by omega
    simp only [hn, UpBytes, UpBytesOut, u8Ty] at _hSt hk
    have hln : ln = 2#32 := by apply BitVec.eq_of_toInt_eq; rw [h2]; decide
    subst hln
    pcm_run with byte_assist
    all_goals ex_close
  obtain ⟨k, hk3⟩ : ∃ k, ln.toInt.toNat = k + 3 := ⟨ln.toInt.toNat - 3, by omega⟩
  simp only [hk3, UpBytes, UpBytesOut, u8Ty] at _hSt hk
  pcm_run with byte_assist
  all_goals ex_close


/-- info: 'Brotli.Proof.Transform.ToUpperCase_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ToUpperCase_body

/-- The bytes `Shift(word, word_len, parameter)` may touch: `word[0]` always (it is read before
`word_len` is looked at), and `word[1 .. min(word_len, 4))`; writable, byte `i` holding `cs i`.
Indexed by `max(word_len, 0)`. -/
def ShBytes (tags : TypeEnv) (b : BlockId) (o : Nat) (cs : Nat → BitVec 8) : Nat → PProp
  | 0 | 1 => PointsToRW tags b (o + 0) u8Ty (.int .u8 (cs 0))
  | 2 =>
    PointsToRW tags b (o + 0) u8Ty (.int .u8 (cs 0)) ∗
    PointsToRW tags b (o + 1) u8Ty (.int .u8 (cs 1))
  | 3 =>
    PointsToRW tags b (o + 0) u8Ty (.int .u8 (cs 0)) ∗
    PointsToRW tags b (o + 1) u8Ty (.int .u8 (cs 1)) ∗
    PointsToRW tags b (o + 2) u8Ty (.int .u8 (cs 2))
  | _ + 4 =>
    PointsToRW tags b (o + 0) u8Ty (.int .u8 (cs 0)) ∗
    PointsToRW tags b (o + 1) u8Ty (.int .u8 (cs 1)) ∗
    PointsToRW tags b (o + 2) u8Ty (.int .u8 (cs 2)) ∗
    PointsToRW tags b (o + 3) u8Ty (.int .u8 (cs 3))

/-- The same bytes afterwards, each holding some value. -/
def ShBytesOut (tags : TypeEnv) (b : BlockId) (o : Nat) : Nat → PProp
  | 0 | 1 => pexists fun v => PointsToRW tags b (o + 0) u8Ty v
  | 2 =>
    (pexists fun v => PointsToRW tags b (o + 0) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 1) u8Ty v)
  | 3 =>
    (pexists fun v => PointsToRW tags b (o + 0) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 1) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 2) u8Ty v)
  | _ + 4 =>
    (pexists fun v => PointsToRW tags b (o + 0) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 1) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 2) u8Ty v) ∗
    (pexists fun v => PointsToRW tags b (o + 3) u8Ty v)

/-- `Shift(word, word_len, parameter)`. Ghost: the block and offset of `word`, its bytes,
`word_len` and `parameter`. -/
def shiftSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_Shift.params.map (·.ty)
  retTy := sourceTU_fn_Shift.retTy
  ghost := BlockId × Nat × (Nat → BitVec 8) × BitVec 32 × BitVec 16
  pre := fun g args =>
    let (b, o, cs, wl, par) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 wl, .int .u16 par] ∧
      o + 4 < ptrDiffLimit⌝ ∗
    ShBytes tags b o cs wl.toInt.toNat
  post := fun g _ rv =>
    let (b, o, _, wl, _) := g
    ⌜PCMRetCanon sourceTU_fn_Shift.retTy rv⌝ ∗ ShBytesOut tags b o wl.toInt.toNat

theorem Shift_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "Shift" sourceTU_fn_Shift (shiftSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, cs, wl, par⟩
  have hpre := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hlo⟩, _hSt⟩ := hpre
  injection heq with hp t1
  injection t1 with hp2 t2
  injection t2 with hp3 _
  injection hp2 with _ hb
  have hb' := hb.symm
  cases hp3
  subst hb' hp
  dsimp only at _hSt hk
  by_cases h1 : wl.toInt ≤ 1
  · obtain ⟨j, hj⟩ : ∃ j, wl.toInt.toNat = j ∧ j ≤ 1 := ⟨_, rfl, by omega⟩
    obtain ⟨hj, hj1⟩ := hj
    rw [hj] at _hSt hk
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp only [ShBytes, ShBytesOut] at _hSt hk
    all_goals pcm_run with byte_assist
    all_goals ex_close
  by_cases h2 : wl.toInt = 2
  · have hn : wl.toInt.toNat = 2 := by omega
    simp only [hn, ShBytes, ShBytesOut] at _hSt hk
    have hwl : wl = 2#32 := by apply BitVec.eq_of_toInt_eq; rw [h2]; decide
    subst hwl
    pcm_run with byte_assist
    all_goals ex_close
  by_cases h3 : wl.toInt = 3
  · have hn : wl.toInt.toNat = 3 := by omega
    simp only [hn, ShBytes, ShBytesOut] at _hSt hk
    have hwl : wl = 3#32 := by apply BitVec.eq_of_toInt_eq; rw [h3]; decide
    subst hwl
    pcm_run with byte_assist
    all_goals ex_close
  obtain ⟨k, hk4⟩ : ∃ k, wl.toInt.toNat = k + 4 := ⟨wl.toInt.toNat - 4, by omega⟩
  simp only [hk4, ShBytes, ShBytesOut] at _hSt hk
  pcm_run with byte_assist
  all_goals ex_close


/-- info: 'Brotli.Proof.Transform.Shift_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shift_body

end Brotli.Proof.Transform
