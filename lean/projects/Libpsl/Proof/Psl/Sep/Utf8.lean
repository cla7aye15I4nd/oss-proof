import Libpsl.Proof.Psl.Sep.Specs

/-!
# `psl.c`: `utf8_to_utf32` (`Libpsl.Proofs.Psl.Utf8`)

`utf8_to_utf32`, verified against the automatic translation `Libpsl.Code.src.Psl`. The input
is a byte buffer of the caller's frame, read through an `unsigned char *` between `s` and
the end pointer `e`; the output is an owned array of `punycode_uint`, written with
`out[n++] = …`. Each of the four encodings is read only after the test on `inleft = e - s`
that shows its bytes to be inside the buffer, and `n < outlen - 1` at every write.

The body is one loop with an `else if` chain of five tests. The executor runs every path
through it; a path whose tests on `inleft` contradict each other is dropped at the next
`if` (`c_run_pruned`), and the run records no elaboration information (`c_quiet`), which
is what keeps one Lean process on this file within its memory budget.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- A byte buffer is shorter than the largest object. -/
theorem farr_bound {tags : TypeEnv} {F : PMem} {b : BlockId} {len : Nat}
    (h : FArr tags F b (.int .i8) len) : len < 9223372036854775808 := by
  obtain ⟨blk, _, hs, _⟩ := h
  have h2 := blk.sizeLt
  rw [ptrDiffLimit_val] at h2
  rw [ByteTy.sizeof tags ⟨rfl, rfl⟩] at hs
  omega

/-- The value of `return -1` in a function that returns `ssize_t`. -/
theorem ret_neg_one :
    (BitVec.ofInt 64 (BitVec.ofInt 32 (-(BitVec.ofInt 32 1).toInt)).toInt).toInt = -1 := by decide

/-- The value of `return n` for a `size_t` count that fits in `ssize_t`. -/
theorem ret_count (nv : BitVec 64) (h : nv.toNat < 9223372036854775808) :
    (BitVec.ofInt 64 (nv.toNat : Int)).toInt = nv.toNat := by
  rw [BitVec.toInt_ofInt]
  simp only [Nat.reducePow, bmod_18446744073709551616]
  omega

/-- `e - s` as a `size_t`, for two pointers into a buffer with `s` not after `e`. -/
theorem diff_toNat (d : Int) (h0 : 0 ≤ d) (h1 : d < 9223372036854775808) :
    ((BitVec.ofInt 64 (BitVec.ofInt 64 d).toInt).toNat : Int) = d := by
  rw [BitVec.ofInt_toInt, BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

/-- Writing element `n` of an array whose first `n` elements are initialised. -/
theorem init_step {vals : Nat → Option Val} {nv : BitVec 64} {y : BitVec 32}
    (hlt : nv.toNat < 18446744073709551615)
    (hinit : ∀ j, j < nv.toNat → ∃ x : BitVec 32, vals j = some (.int .u32 x)) :
    ∀ j, j < (nv + BitVec.ofInt 64 1).toNat →
      ∃ x : BitVec 32,
        setAt vals ((nv.toNat : Int).toNat) (some (.int .u32 y)) j = some (.int .u32 x) := by
  intro j hj
  rw [toNat_add_one64 nv hlt] at hj
  rw [Int.toNat_natCast]
  by_cases hji : j = nv.toNat
  · subst hji
    exact ⟨_, setAt_same vals _ _⟩
  · obtain ⟨x, hx⟩ := hinit j (by omega)
    exact ⟨x, (setAt_ne vals _ hji).trans hx⟩

/-- At the head of the loop of `utf8_to_utf32`: where `s` points (between `in` and `e`),
the number of elements written (at most `outlen - 1`, which is `ol`), and the contents of
the output array, whose first `n` elements are initialised. -/
structure U8V (oi : Int) (inlen ol : BitVec 64) where
  q : Int
  n : BitVec 64
  vals : Nat → Option Val
  hq : oi ≤ q ∧ q ≤ oi + inlen.toNat
  hn : n.toNat ≤ ol.toNat
  hinit : ∀ j, j < n.toNat → ∃ x : BitVec 32, vals j = some (.int .u32 x)

/-- `c_run`, except that a path whose conditions contradict each other is dropped when it
reaches the next `if` statement (the tests `inleft >= 1`, `inleft >= 2`, … of an
`else if` chain: without this the number of paths doubles at every test). -/
local macro "c_run_pruned" : tactic =>
  `(tactic| repeat (any_goals (first | (c_fail_at_if; c_step) | (exfalso; omega) | c_step)))

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

set_option maxHeartbeats 4000000 in
theorem utf8_to_utf32_body (n : Nat) :
    BodyValid prog strictC17 ext G n "utf8_to_utf32" pslTU_fn_utf8_to_utf32
      (utf8ToUtf32Spec prog.tags) := by
  c_intro
  obtain ⟨bi, oi, len, bo, kd, cap, vals0⟩ := g
  obtain ⟨⟨inlen, outlen, rfl, hoi, hin, hout⟩, hl⟩ := hpre
  have harr : FArr prog.tags F bi (.int .i8) len := hro
  dsimp only at hoi hin hout hl
  refine body_enter (atoms0 := [arr prog.tags kd bo (.int .u32) cap vals0]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  have hlen := farr_bound harr
  c_steps
  · -- `outlen == 0`
    exact body_exit hk hS (fun _ hl => ⟨_, ⟨_, rfl, by rw [ret_neg_one]; dsimp only; omega,
      fun j hj => by rw [ret_neg_one] at hj; omega⟩, hl⟩)
  · -- `outlen--`: the new value gets a name
    c_steps
    c_name 3 ol hol
    have hol1 : ol.toNat + 1 = outlen.toNat := by
      rw [hol, toNat_dec64 outlen (by omega)]; omega
    clear hol
    -- the output array is an object, so its capacity is far below `SSIZE_MAX`
    obtain ⟨blkO, _, hszO⟩ := hS.arr_block (i := 7) rfl
    have hcap : cap * 4 < 9223372036854775808 := by
      have h2 := blkO.sizeLt
      rw [ptrDiffLimit_val] at h2
      rw [sizeofTy_scalar prog.tags (sk := .int .u32) rfl] at hszO
      exact Nat.lt_of_le_of_lt hszO h2
    c_loop (fun (a : U8V oi inlen ol) =>
      [_, slot _ _ _ _ (some (.ptr bi (Int64.ofInt a.q))), slot _ _ _ _ (some (.int .u64 a.n)),
       _, _, _, _, arr _ _ _ _ _ a.vals])
      ⟨oi, 0, vals0, by omega, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    obtain ⟨q, nv, vals, ⟨hq0, hq1⟩, hn, hinit⟩ := a
    dsimp only at hS
    c_to_if
    · -- the body: `inleft` is the distance from `s` to `e`
      c_name 0 il hil
      have hil' : (il.toNat : Int) = oi + inlen.toNat - q := by
        rw [hil]; exact diff_toNat _ (by omega) (by omega)
      clear hil
      c_quiet c_run_pruned
      -- every path returns `-1`, leaves the loop at `break` and returns `n`, or has
      -- written one element and goes round again
      all_goals first
        | exact body_exit hk hS (fun _ hl => ⟨_, ⟨_, rfl, by rw [ret_neg_one]; dsimp only; omega,
            fun j hj => by rw [ret_neg_one] at hj; omega⟩, hl⟩)
        | exact body_exit hk hS (fun _ hl => ⟨_, ⟨_, rfl, by rw [ret_count nv (by omega)]; dsimp only; omega,
            fun j hj => by rw [ret_count nv (by omega)] at hj; exact hinit j (by omega)⟩, hl⟩)
        | (refine ih ⟨_, _, _, ?_, ?_, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
           · first | omega | (simp only [BitVec.reduceOfInt, BitVec.reduceToInt]; omega)
           · rw [toNat_add_one64 nv (by omega)]; omega
           · exact init_step (by omega) hinit)
    · -- `n == outlen`: `return n`
      c_steps
      exact body_exit hk hS (fun _ hl => ⟨_, ⟨_, rfl, by rw [ret_count nv (by omega)]; dsimp only; omega,
        fun j hj => by rw [ret_count nv (by omega)] at hj; exact hinit j (by omega)⟩, hl⟩)

end

end Libpsl.PslSafety
