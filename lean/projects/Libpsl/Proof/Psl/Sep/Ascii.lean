import Libpsl.Proof.Psl.Sep.Specs

/-!
# `psl.c`, continued (`Libpsl.Proofs.Psl.Ascii`)

More functions of `psl.c`, verified against the automatic translation `Libpsl.Code.src.Psl`:

* the character and string predicates `isspace_ascii`, `str_is_ascii`, `mem_is_ascii`;
* the address parsers `hexval` and `is_ip4`;
* the Punycode helpers `encode_digit` and `adapt`.

Strings and buffers are only read; they live in the caller's frame (`C99.Logic.CStr`,
`C99.Logic.Bytes`). `is_ip6` is in `Libpsl.Proofs.Psl.Ipv6`; `isip` and the theorem about the
file are in `Libpsl.Proofs.Psl.Table`. (The split keeps each file within the memory budget of
one Lean process.)
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- A pointer that walks a string: where it points, between the start and the terminator. -/
structure WalkV (o : Int) (sn : Nat) where
  q : Int
  hq : o ≤ q ∧ q ≤ o + sn

/-- What changes while `mem_is_ascii` loops: where `s` points and how many bytes are left. -/
structure MemV (lo : Int) (len : Nat) where
  q : Int
  n : BitVec 64
  hq : lo ≤ q ∧ q + n.toNat ≤ len

/-- After the digits of one group of `is_ip4`: where `s` points and the character last
read into `c`. `s` is inside the string unless that character was the terminator. -/
structure Ip4J (o : Int) (sn : Nat) where
  q : Int
  cv : BitVec 8
  nv : BitVec 32
  hq : o ≤ q ∧ q ≤ o + sn + 1
  hz : cv.toNat ≠ 0 → q ≤ o + sn

/-- What changes while `is_ip4` loops: where `s` points, the group counter, and the
contents of `n` and `c`. While groups remain, `s` is inside the string; after the last
group it may be one past the terminator. `c` has been assigned once a group was read. -/
structure Ip4V (o : Int) (sn : Nat) where
  q : Int
  i : BitVec 32
  vn : Option Val
  vc : Option Val
  hi : 0 ≤ i.toInt ∧ i.toInt ≤ 4
  hq : o ≤ q ∧ q ≤ o + sn + 1 ∧ (i.toInt < 4 → q ≤ o + sn)
  hc : 0 < i.toInt → ∃ cv : BitVec 8, vc = some (.int .u8 cv)

set_option hygiene false in
/-- A path of `is_ip4` that has read `k` characters of a group and reached the statement
after its digits. -/
local macro "ip4_joined" : tactic =>
  `(tactic| (c_name 0 cj hcj
             refine hjoin ⟨_, cj, _, ?_, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
             · omega
             · intro hz
               rw [hcj, BitVec.ofInt_toInt] at hz
               omega))

/-- One more character of a group of `is_ip4`: run to the next `if`, and discharge the
range conditions of `n * 10 + c - '0'`. -/
local macro "ip4_next" : tactic => `(tactic| (c_step; c_to_if; any_goals c_range))

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

/-! ## Character and string predicates -/

theorem isspace_ascii_body (n : Nat) :
    BodyValid prog strictC17 ext G n "isspace_ascii" pslTU_fn_isspace_ascii
      isspaceAsciiSpec := by
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_run
  -- four exits; the result is non-zero only on the three where `c` equalled a character
  all_goals
    refine body_exit hk hS (fun _ hl => ⟨⟨_, rfl, ?_⟩, hl⟩)
    rintro rfl
    first
      | exact absurd ‹(BitVec.toInt (0 : BitVec 8)).bmod 4294967296 = 32› (by decide)
      | exact absurd ‹(BitVec.toInt (0 : BitVec 8)).bmod 4294967296 = 9› (by decide)
      | exact absurd ‹(BitVec.toInt (0 : BitVec 8)).bmod 4294967296 = 13› (by decide)
      | rfl

theorem str_is_ascii_body (n : Nat) :
    BodyValid prog strictC17 ext G n "str_is_ascii" pslTU_fn_str_is_ascii
      (strIsAsciiSpec prog.tags) := by
  c_intro
  obtain ⟨b, o, sn⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  have hstr : PslCStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : WalkV o sn) => [slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))]) ⟨o, by omega⟩
  obtain ⟨q, hq0, hq1⟩ := a
  dsimp only at hS
  c_step_core
  c_steps
  · -- both tests passed: `s++`
    c_continue ⟨q + 1, by omega⟩
  · -- a byte of 128 or more
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · -- the terminator
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem mem_is_ascii_body (n : Nat) :
    BodyValid prog strictC17 ext G n "mem_is_ascii" pslTU_fn_mem_is_ascii
      (memIsAsciiSpec prog.tags) := by
  c_intro
  obtain ⟨b, o, len⟩ := g
  obtain ⟨⟨n0, rfl, ho, hon⟩, hl⟩ := hpre
  have harr : FSlice F b o len := hro
  dsimp only at ho hon
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : MemV o len) =>
    [slot _ _ _ _ (some (.int .u64 a.n)), slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))])
    ⟨o, n0, Int.le_refl o, hon⟩
  obtain ⟨q, nv, hq0, hq1⟩ := a
  dsimp only at hS
  c_steps
  · -- a byte of 128 or more
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · -- `n--`
    c_steps
    refine ih ⟨q + 1, _, ?_, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
    · omega
    · rw [toNat_dec64 nv (by omega)]; omega
  · -- `n == 0`
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-! ## Address parsers -/

theorem hexval_body (n : Nat) :
    BodyValid prog strictC17 ext G n "hexval" pslTU_fn_hexval hexvalSpec := by
  intro args argVals (g : BitVec 32) h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_run
  all_goals
    refine body_exit hk hS (fun _ hl => ⟨⟨_, rfl, ?_⟩, hl⟩)
    clear hk hS hco hro
    have hg := g.isLt
    c_norm
  · -- a decimal digit
    refine ⟨?_, ?_, ?_⟩
    · c_arith
    · c_arith
    · rintro rfl
      exact absurd hc (by decide)
  · -- a letter `a`..`f`, in either case
    have hy := (g ||| 32#32).isLt
    refine ⟨?_, ?_, ?_⟩
    · c_arith
    · c_arith
    · rintro rfl
      exact absurd hc (by decide)

set_option maxHeartbeats 1000000 in
theorem is_ip4_body (n : Nat) :
    BodyValid prog strictC17 ext G n "is_ip4" pslTU_fn_is_ip4 (isIp4Spec prog.tags) := by
  c_intro
  obtain ⟨b, o, sn⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  have hstr : PslCStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : Ip4V o sn) =>
    [slot _ _ _ _ a.vc, slot _ _ _ _ a.vn, slot _ _ _ _ (some (.int .i32 a.i)),
     slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))])
    ⟨o, 0, none, none, by decide, by omega, by decide⟩
  obtain ⟨q, iv, vn, vc, ⟨hi0, hi1⟩, ⟨hq0, hq1, hq2⟩, hcv⟩ := a
  dsimp only at hS
  c_step_core
  c_steps
  · -- the terminator where a digit is expected
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · have hq3 : q ≤ o + sn := hq2 (by assumption)
    c_steps
    · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_steps
    · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_to_if
    have hq4 : q + 1 ≤ o + sn := by omega
    c_name 1 n1 hn1
    have hn1b : 0 ≤ n1.toInt ∧ n1.toInt ≤ 9 := by rw [hn1]; c_range
    c_name 0 c1 hc1
    clear hn1 hc1 hq2 hcv
    c_forget x
    c_join (fun (a : Ip4J o sn) =>
      [slot _ _ _ _ (some (.int .u8 a.cv)), slot _ _ _ _ (some (.int .i32 a.nv)), _,
       slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))])
      ⟨q + 1, _, _, by omega, fun _ => by omega⟩
    · -- after the digits of the group
      obtain ⟨q', cv, nv, ⟨hq0', hq1'⟩, hz⟩ := a
      dsimp only at hS
      c_steps
      · -- `n > 255`
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      c_steps
      · -- another group is expected, and the character is not a dot
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · -- a dot: the next group
        c_exec_step; c_exec_step; c_exec_step; c_exec_step; c_exec_step
        apply SafeN.i32_inc_dec (hS := hS) (i := 2) rfl rfl rfl rfl (by c_nomods)
          (rfl : (1 : Int) = _) rfl (by omega) (.inr ⟨rfl, rfl⟩)
        clear hS; intro _ hS
        c_steps
        refine ih ⟨q', BitVec.ofInt 32 (iv.toInt + 1), _, _, ?_, ?_, fun _ => ⟨cv, rfl⟩⟩ _ _ (St.pick_all hS (by c_pick_all))
        · rw [ofInt32_toInt_of_range (by omega)]; omega
        · rw [ofInt32_toInt_of_range (by omega)]
          have hcz : cv.toNat ≠ 0 := by
            simp only [bmod_4294967296] at hc
            omega
          have := hz hcz
          omega
      · -- the fourth group: the loop ends
        c_steps
        refine ih ⟨q', BitVec.ofInt 32 (iv.toInt + 1), _, _, ?_, ?_, fun _ => ⟨cv, rfl⟩⟩ _ _ (St.pick_all hS (by c_pick_all))
        · rw [ofInt32_toInt_of_range (by omega)]; omega
        · rw [ofInt32_toInt_of_range (by omega)]
          omega
    · -- up to three more digits
      ip4_next
      · -- a second digit
        have hq5 : q + 2 ≤ o + sn := by omega
        c_name 1 n2 hn2
        have hn2b : 0 ≤ n2.toInt ∧ n2.toInt ≤ 99 := by rw [hn2]; c_range
        c_name 0 c2 hc2
        clear hn2 hc2
        c_forget x
        ip4_next
        · -- a third digit
          have hq6 : q + 3 ≤ o + sn := by omega
          c_name 1 n3 hn3
          have hn3b : 0 ≤ n3.toInt ∧ n3.toInt ≤ 999 := by rw [hn3]; c_range
          c_name 0 c3 hc3
          clear hn3 hc3
          c_forget x
          ip4_next
          · -- a fourth digit, and the character after it
            ip4_joined
          all_goals
            c_steps
            ip4_joined
        all_goals
          c_steps
          ip4_joined
      all_goals
        c_steps
        ip4_joined
  · -- after the fourth group: `return !c`
    obtain ⟨cv, rfl⟩ := hcv (by omega)
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-! ## Punycode helpers -/

theorem encode_digit_body (n : Nat) :
    BodyValid prog strictC17 ext G n "encode_digit" pslTU_fn_encode_digit
      encodeDigitSpec := by
  c_intro
  obtain ⟨⟨d, rfl⟩, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · -- `75 * (d < 26)` is `0` or `75`
    generalize cmpOrd _ _ _ = c
    cases c <;> decide

/-- `adapt`: the divisions are by `damp`, by `numpoints` (not zero, by the spec), by
`base - tmin` and by `delta + skew` with `delta ≤ 455` after the loop. The Punycode
parameters are enumeration constants of the file (`Linked.punycode`). -/
theorem adapt_body (hL : Linked prog) (n : Nat) :
    BodyValid prog strictC17 ext G n "adapt" pslTU_fn_adapt adaptSpec := by
  have hE := hL.punycode
  have hu1 := hE.unbound "base" (by simp [punycodeConsts])
  have hu2 := hE.unbound "tmin" (by simp [punycodeConsts])
  have hu3 := hE.unbound "tmax" (by simp [punycodeConsts])
  have hu4 := hE.unbound "skew" (by simp [punycodeConsts])
  have hu5 := hE.unbound "damp" (by simp [punycodeConsts])
  have hv1 := hE.value "base" 36 (by simp [punycodeConsts])
  have hv2 := hE.value "tmin" 1 (by simp [punycodeConsts])
  have hv3 := hE.value "tmax" 26 (by simp [punycodeConsts])
  have hv4 := hE.value "skew" 38 (by simp [punycodeConsts])
  have hv5 := hE.value "damp" 700 (by simp [punycodeConsts])
  c_intro
  obtain ⟨⟨delta, np, ft, rfl, hnp⟩, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_run
  all_goals
    c_loop (fun (a : BitVec 32 × BitVec 32) =>
      [slot _ _ _ _ (some (.int .u32 a.1)), _, _, slot _ _ _ _ (some (.int .u32 a.2))]) (_, _)
    obtain ⟨kv, dv⟩ := a
    dsimp only at hS
    c_step_core
    c_run
    all_goals first
      | decide
      | exact ih (_, _) _ _ (St.pick_all hS (by c_pick_all))
      | c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

end

end Libpsl.PslSafety
