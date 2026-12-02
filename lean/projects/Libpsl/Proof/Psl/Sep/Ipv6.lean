import Libpsl.Proof.Psl.Sep.Specs

/-!
# `psl.c`: `is_ip6` (`Libpsl.Proofs.Psl.Ipv6`)

`is_ip6`, verified against the automatic translation `Libpsl.Code.src.Psl`, for strings of any
length (see `isIp6Spec` for the source patch that makes this true). The string is only
read. The loop has no condition and is left by `break` from three places; the hexadecimal
digits of a group are read by an inner loop through `hexval`, whose spec says that it
rejects the terminator.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- Before the loop of `is_ip6` (after an optional leading colon): where `s` points. -/
structure Ip6S (o : Int) (sn : Nat) where
  q : Int
  hq : o ≤ q ∧ q ≤ o + sn

/-- At the top of the body of the loop of `is_ip6`: where `s` points, the group counter
`i` (at most 7: both ways round the loop test `i == 7` first), `brk`, and the contents of
the scratch variables. -/
structure Ip6V (o : Int) (sn : Nat) where
  q : Int
  i : BitVec 32
  brk : BitVec 32
  vj : Option Val
  vn : Option Val
  vd : Option Val
  hq : o ≤ q ∧ q ≤ o + sn
  hi : 0 ≤ i.toInt ∧ i.toInt ≤ 7

/-- After the loop of `is_ip6`: `s` still points into the string. -/
structure Ip6E (o : Int) (sn : Nat) where
  q : Int
  v4 : BitVec 32
  vi : Option Val
  vbrk : Option Val
  vj : Option Val
  vn : Option Val
  vd : Option Val
  hq : o ≤ q ∧ q ≤ o + sn

/-- The hexadecimal digits of one group of `is_ip6`: `j` of them have been read, `s + j`
is inside the string, and `n` is below `16 ^ j`. -/
structure Ip6H (o : Int) (sn : Nat) (q : Int) where
  j : BitVec 32
  n : BitVec 32
  vd : Option Val
  hj : 0 ≤ j.toInt ∧ j.toInt ≤ 4 ∧ q + j.toInt ≤ o + sn
  hn : 0 ≤ n.toInt ∧ ((j.toInt = 0 ∧ n.toInt = 0) ∨ (j.toInt = 1 ∧ n.toInt ≤ 15) ∨
    (j.toInt = 2 ∧ n.toInt ≤ 255) ∨ (j.toInt = 3 ∧ n.toInt ≤ 4095) ∨ 4 ≤ j.toInt)

/-- After the hexadecimal digits of one group. -/
structure Ip6G (o : Int) (sn : Nat) (q : Int) where
  j : BitVec 32
  vn : Option Val
  vd : Option Val
  hj : 0 ≤ j.toInt ∧ j.toInt ≤ 4 ∧ q + j.toInt ≤ o + sn

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

set_option maxHeartbeats 4000000 in
theorem is_ip6_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "is_ip6" pslTU_fn_is_ip6 (isIp6Spec prog.tags) := by
  have hp1 := hL.proto_hexval
  have hp2 := hL.proto_is_ip4
  have he1 := hL.no_enum "hexval" (by simp [callees])
  have he2 := hL.no_enum "is_ip4" (by simp [callees])
  have hu1 := hL.unbound "is_ip6" "hexval" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "is_ip6" "is_ip4" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨b, o, sn⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  have hstr : PslCStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_to_if
  c_join (fun (a : Ip6S o sn) =>
    [_, _, _, _, _, _, slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))]) ⟨o, by omega⟩
  · -- from the loop on
    obtain ⟨q0, hq0a, hq0b⟩ := a
    dsimp only at hS
    c_to_loop
    c_join (fun (a : Ip6E o sn) =>
      [slot _ _ _ _ (some (.int .i32 a.v4)), slot _ _ _ _ a.vbrk, slot _ _ _ _ a.vd,
       slot _ _ _ _ a.vn, slot _ _ _ _ a.vj, slot _ _ _ _ a.vi,
       slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))])
      ⟨q0, _, _, _, _, _, _, by omega⟩
    · -- after the loop
      obtain ⟨q, v4, vi, vbrk, vj, vn, vd, hq0, hq1⟩ := a
      dsimp only at hS
      c_steps
      · -- a dotted quad follows: `is_ip4(s)`
        c_fn_name []
        c_steps
        c_call [] (⟨b, q, (o + sn - q).toNat⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hs => (hstr.tail (o' := q) (n' := (o + sn - q).toNat) (by omega) (by omega)).mono hs)
        c_open ⟨⟨r, rfl⟩, hl⟩
        c_steps
        · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        · c_steps
          c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · c_steps
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · -- the loop
      c_steps
      c_inv (fun (a : Ip6V o sn) =>
        [_, slot _ _ _ _ (some (.int .i32 a.brk)), slot _ _ _ _ a.vd, slot _ _ _ _ a.vn,
         slot _ _ _ _ a.vj, slot _ _ _ _ (some (.int .i32 a.i)),
         slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))])
        ⟨q0, 0, _, none, none, none, by omega, ⟨by decide, by decide⟩⟩
      obtain ⟨q, iv, brk, vj, vn, vd, ⟨hq0, hq1⟩, hi0, hi1⟩ := a
      dsimp only at hS
      -- the paths through the first `if` that fall through meet again after it
      have hjoin0 := hjoin
      c_join (fun (_ : Unit) => _) ()
      rotate_left
      · -- `::` at the end of the string: `break`; `::` inside it: `continue`; otherwise the
        -- `if` is skipped; `::` at the eighth position: `return 0`
        c_run
        all_goals first
          | c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
          | c_joined_outer ⟨q + 1, _, _, _, _, _, _, by c_arith⟩
          | c_joined ()
          | (refine ih ⟨q + 1, BitVec.ofInt 32 (iv.toInt + 1), _, _, _, _, ?_, ?_⟩ _ _
               (St.pick_all hS (by c_pick_all))
             · c_arith
             · rw [ofInt32_toInt_of_range (by omega)]; omega)
      -- the group itself, whether or not a `::` has been seen
      · clear hjoin0
        c_to_loop
        c_join_via (fun (c : Option Val × Option Val × Option Val) =>
            [_, _, slot _ _ _ _ c.2.2, slot _ _ _ _ c.2.1, slot _ _ _ _ c.1, _, _])
          (vj, vn, vd)
          (fun (a : Ip6G o sn q) => (some (.int .i32 a.j), a.vn, a.vd))
        · -- after the digits of the group
          obtain ⟨jv, vn', vd', hj0, hj1, hj2⟩ := a
          dsimp only at hS
          c_steps
          · -- no digit
            c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
          -- every other path returns, leaves the loop with `s` unchanged, or goes round
          -- again with `s` after the colon that ended the group
          c_run
          all_goals first
            | c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            | c_joined ⟨q, _, _, _, _, _, _, by omega⟩
            | c_range
            | (refine ih ⟨_, BitVec.ofInt 32 (iv.toInt + 1), brk, _, _, _, ?_, ?_⟩ _ _
                (St.pick_all hS (by c_pick_all))
               · (try simp (disch := omega) only [ofInt32_toInt_of_range])
                 c_arith
               · (try simp (disch := omega) only [ofInt32_toInt_of_range])
                 c_arith)
        · -- the hexadecimal digits
          c_steps
          c_loop (fun (a : Ip6H o sn q) =>
            [_, _, slot _ _ _ _ a.vd, slot _ _ _ _ (some (.int .i32 a.n)),
             slot _ _ _ _ (some (.int .i32 a.j)), _, _])
            ⟨0, 0, vd, ⟨by decide, by decide, by show q + (0 : Int) ≤ o + sn; omega⟩,
              ⟨by decide, .inl ⟨by decide, by decide⟩⟩⟩
          obtain ⟨jv, nv, vd', ⟨hj0, hj1, hj2⟩, hn0, hn⟩ := a
          dsimp only at hS
          c_step_core
          c_steps
          · -- `j < 4`: `hexval(s[j])`
            c_fn_name []
            c_steps
            c_call [] (BitVec.ofInt 32 x.toInt : BitVec 32) (fun _ hl => ⟨rfl, hl⟩)
            c_open ⟨⟨r, rfl, hr0, hr1, hrz⟩, hl⟩
            c_steps
            · -- a digit: `s[j]` is not the terminator, and `n` stays below `16 ^ (j + 1)`
              have hxnz : x.toNat ≠ 0 := by
                intro h0
                have h1 : x.toInt = 0 := hxz.mpr h0
                have := hrz (by rw [h1]; rfl)
                omega
              c_name 3 n' hn'
              have hnb : nv.toInt * 16 + r.toInt ≤ n'.toInt ∧ n'.toInt ≤ nv.toInt * 16 + r.toInt := by
                rw [hn']; c_range
              clear hn'
              refine ih ⟨BitVec.ofInt 32 (jv.toInt + 1), n', _, ?_, ?_⟩ _ _
                (St.pick_all hS (by c_pick_all))
              · rw [ofInt32_toInt_of_range (by omega)]; omega
              · rw [ofInt32_toInt_of_range (by omega)]; omega
            · -- `n * 16 + d` fits in an `int`
              c_range
            · -- not a digit
              c_steps
              c_joined ⟨jv, _, _, ⟨hj0, hj1, hj2⟩⟩
          · -- four digits
            c_steps
            c_joined ⟨jv, _, _, ⟨hj0, hj1, hj2⟩⟩
  · -- an optional leading colon
    c_run
    all_goals first
      | c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      | c_joined ⟨o + 1, by c_arith⟩
      | c_joined ⟨o, by omega⟩

end

end Libpsl.PslSafety
