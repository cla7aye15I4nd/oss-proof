import Libpsl.Proof.Psl.Sep.Specs
import Libpsl.Proof.Psl.Sep.CallMacros

/-!
# `psl.c`: `domain_to_punycode` (`Libpsl.Proofs.Psl.DomainToPunycode`)

`domain_to_punycode` converts a domain label by label into an owned `char` array: an
ASCII label is copied with `memcpy`; any other label is decoded into a local array of code
points (`utf8_to_utf32`), prefixed with `"xn--"` and encoded by `punycode_encode`, which
writes through `out + outlen` and reports the length through `&labellen`. After each
label the array is terminated, so that when the function returns zero it holds a string.

The domain is a string of the caller's frame. The local array of code points and the
string literal are lent to the callees that read them.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- At the head of the loop of `domain_to_punycode`: where `label` points, what `e` holds,
how much has been written, and the two arrays. What was written is initialised; once `e`
is null the output is terminated. -/
structure D2P (b : BlockId) (o : Int) (sn : Nat) (osz : BitVec 64) where
  ol : Int
  ev : Val
  ov : BitVec 64
  lv : Option Val
  vals : Nat → Option Val
  ivals : Nat → Option Val
  hol : o ≤ ol ∧ ol ≤ o + sn
  hev : ev = .null ∨ ∃ q : Int, ev = .ptr b (Int64.ofInt q)
  hov : ov.toNat ≤ osz.toNat
  hinit : ∀ j, j < ov.toNat → ∃ x : BitVec 8, vals j = some (.int .i8 x)
  hfin : ev = .null → ov.toNat < osz.toNat ∧
    ∃ x : BitVec 8, vals ov.toNat = some (.int .i8 x) ∧ x.toNat = 0

/-- After `memcpy(out + outlen, label, labellen)`: what was initialised before, and what
was copied. -/
theorem init_copy {vals vals1 : Nat → Option Val} {ov ll : Nat}
    (hinit : ∀ j, j < ov → ∃ x : BitVec 8, vals j = some (.int .i8 x))
    (hcp : ∀ i : Nat, (0 : Int) + ov ≤ i → (i : Int) < 0 + ov + ll →
      ∃ x : BitVec 8, vals1 i = some (.int .i8 x))
    (hrest : ∀ i : Nat, ((i : Int) < 0 + ov ∨ (0 : Int) + ov + ll ≤ i) → vals1 i = vals i) :
    ∀ j, j < ov + ll → ∃ x : BitVec 8, vals1 j = some (.int .i8 x) := by
  intro j hj
  by_cases h : j < ov
  · rw [hrest j (.inl (by omega))]
    exact hinit j h
  · exact hcp j (by omega) (by omega)

/-- After `out[outlen++] = '.'; out[outlen] = 0;`: one more element is initialised. -/
theorem init_dot {vb : Nat → Option Val} {n k1 k2 : Nat} {x z : BitVec 8}
    (h : ∀ j, j < n → ∃ y : BitVec 8, vb j = some (.int .i8 y)) (hk1 : k1 = n) (hk2 : k2 = n + 1) :
    ∀ j, j < k2 → ∃ y : BitVec 8,
      setAt (setAt vb k1 (some (.int .i8 x))) k2 (some (.int .i8 z)) j = some (.int .i8 y) := by
  intro j hj
  rw [setAt_ne _ _ (by omega)]
  by_cases hjn : j = k1
  · subst hjn
    exact ⟨x, setAt_same _ _ _⟩
  · rw [setAt_ne _ _ hjn]
    exact h j (by omega)

/-- `e - label` as a `size_t`, for two pointers into the string with `label` not after `e`. -/
theorem ptrdiff_toNat (d : Int) (h0 : 0 ≤ d) (h1 : d < 9223372036854775808) :
    (BitVec.ofInt 64 ((BitVec.ofInt 64 (BitVec.ofInt 64 d).toInt).toNat : Int)).toNat =
      d.toNat := by
  rw [u64_arg', BitVec.ofInt_toInt, BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

set_option hygiene false in
/-- The ASCII test on the label and, for an ASCII label, the room check and the copy. Leaves
the state after `outlen += labellen` (first goal) and the non-ASCII branch (second goal). -/
local macro "d2p_ascii" : tactic =>
  `(tactic| (
    c_fn_name []
    c_steps
    c_call [] (⟨b, ol, L⟩ : BufG)
      (fun _ hl => ⟨⟨_, rfl, by dsimp only; omega, by c_arg_norm; omega⟩, hl⟩)
      (fun _ hs => (harr.shrink_lo (by omega)).mono hs)
    c_open ⟨⟨r1, rfl⟩, hl⟩
    c_steps
    · -- no room
      c_exit (fun _ hl => ⟨_, _, ⟨rfl, fun h0 => absurd h0 (by decide)⟩, hl⟩)))

set_option hygiene false in
/-- The copy of an ASCII label: `memcpy(out + outlen, label, labellen)`, up to the end of
`outlen += labellen`. -/
local macro "d2p_copy" : tactic =>
  `(tactic| (
    c_steps
    c_fn_name []
    c_steps
    c_oarr_add 0
    c_steps
    c_call [8] (⟨bo, kd, cap, vals, 0 + ↑ov.toNat, b, ol, L, BitVec.ofInt 64 ↑ll.toNat⟩ : MemcpyG)
      (fun _ hl => ⟨⟨rfl, by dsimp only; omega, by dsimp only; rw [u64_arg']; omega,
        by dsimp only; omega, by dsimp only; rw [u64_arg']; omega⟩, hl⟩)
      (fun _ hs => (harr.shrink_lo (by omega)).mono hs)
    c_open ⟨vals1, ⟨rfl, hcp, hrest⟩, hl⟩
    rw [u64_arg'] at hcp hrest
    c_steps))

set_option hygiene false in
/-- The start of the non-ASCII branch: the room check, up to the call of `utf8_to_utf32`. -/
local macro "d2p_utf8" : tactic =>
  `(tactic| (
    c_steps
    · -- no room
      c_exit (fun _ hl => ⟨_, _, ⟨rfl, fun h0 => absurd h0 (by decide)⟩, hl⟩)
    c_norm at hc
    c_steps
    c_fn_name []
    c_steps))

set_option hygiene false in
/-- Back at the head of the loop after the last label: `X` characters are written (all
initialised, `hb`), the terminator is at `X`, and `e` is null. -/
local macro "d2p_last" : tactic =>
  `(tactic| (c_continue ⟨ol, .null, X, _, _, _, ⟨hol0, hol1⟩, .inl rfl, by omega,
      fun j hj => by rw [setAt_ne _ _ (by omega)]; exact hb j (by omega),
      fun _ => ⟨by omega, BitVec.ofInt 8 (BitVec.ofInt 32 0).toInt, setAt_same _ _ _, by decide⟩⟩))

set_option hygiene false in
/-- Back at the head of the loop after a label that ends at a dot: `X` characters and the
dot are written, the terminator is after them, and `label` is after the dot. -/
local macro "d2p_next" : tactic =>
  `(tactic| (
    have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
    c_continue ⟨ol + ↑j + (BitVec.ofInt 32 1).toInt, .ptr b (Int64.ofInt (ol + ↑j)),
      X + BitVec.ofInt 64 1, _, _, _, ⟨by omega, by omega⟩, .inr ⟨_, rfl⟩,
      by rw [toNat_add_one64 X (by omega)]; omega,
      init_dot hb rfl (toNat_add_one64 X (by omega)), fun h => by cases h⟩))

set_option hygiene false in
/-- Name the number of characters written after an ASCII label was copied. -/
local macro "d2p_copied" : tactic =>
  `(tactic| (
    simp only [u64_arg', Int.toNat_natCast] at hS
    generalize hX : BitVec.ofInt 64 ((ov.toNat : Int) + (ll.toNat : Int)) = X at hS
    have hXn : X.toNat = ov.toNat + ll.toNat := by
      rw [← hX, BitVec.toNat_ofInt]
      simp only [Nat.reducePow]
      omega
    have hb : ∀ j, j < X.toNat → ∃ x : BitVec 8, vals1 j = some (.int .i8 x) := by
      rw [hXn]
      exact init_copy hinit hcp hrest))

/-- A non-negative `ssize_t` as a natural number. -/
theorem toNat_of_toInt_nonneg (r : BitVec 64) (h : 0 ≤ r.toInt) : (r.toNat : Int) = r.toInt := by
  have hlt := r.isLt
  rw [BitVec.toInt_eq_toNat_bmod] at h ⊢
  simp only [Nat.reducePow, bmod_18446744073709551616] at h ⊢
  omega

set_option hygiene false in
/-- The non-ASCII branch from the call of `utf8_to_utf32` to the call of `punycode_encode`
(its last argument evaluated): the label is decoded into the local array, `"xn--"` is
copied, and `labellen` is set to the room that is left. -/
local macro "d2p_decode" : tactic =>
  `(tactic| (
    simp only [bindingFn?, Option.map_none, Option.getD_none, hsz1, hsz2]
    c_steps
    c_call [3] (⟨b, ol, L, _, .stack, 256, ivals⟩ : Utf8G)
      (fun _ hl => ⟨⟨_, _, rfl, by dsimp only; omega, by c_arg_norm; omega,
        by dsimp only [IntKind.signed, IntKind.bits]; decide⟩, hl⟩)
      (fun _ hs => (harr.shrink_lo (by omega)).mono hs)
    c_open ⟨ivals1, ⟨r, rfl, hrcap, hrinit⟩, hl⟩
    c_steps
    · -- not UTF-8
      c_exit (fun _ hl => ⟨_, _, ⟨rfl, fun h0 => absurd h0 (by decide)⟩, hl⟩)
    c_steps
    c_fn_name []
    c_steps
    c_oarr_add 0
    c_step
    c_str_lit
    c_steps
    have h4 : (BitVec.ofInt 64 (BitVec.ofInt 32 4).toInt).toNat = 4 := by decide
    c_call_lend [10] (⟨bo, kd, cap, vals, 0 + ↑ov.toNat, _, 0, "xn--".utf8ByteSize + 1,
        BitVec.ofInt 64 (BitVec.ofInt 32 4).toInt⟩ : MemcpyG)
      (fun _ hl => ⟨⟨rfl, by dsimp only; omega, by dsimp only; rw [h4]; omega, Int.le_refl 0,
        by dsimp only; rw [h4]; decide⟩, hl⟩)
      (fun h2 hl2 _ => FSlice.of_farr (tags := prog.tags) (el := .int .i8) (k := .i8)
        (litStr_farr (tags := prog.tags) hl2 (i := 0) rfl ⟨rfl, rfl⟩
          (fun b' blk hb => PMem.union_some.mpr (.inl hb))) ⟨rfl, rfl⟩ (Int.le_refl 0))
    c_open ⟨vals1, ⟨rfl, hcp, hrest⟩, hl⟩
    rw [h4] at hcp hrest
    c_steps
    c_fn_name []
    c_steps))

/-- `outsize - outlen - (e != NULL) - 1` in `size_t`, when nothing wraps. -/
theorem room_sub (osz x4 : BitVec 64) (e one : Nat) (h : x4.toNat + e + one ≤ osz.toNat) :
    (BitVec.ofInt 64 (((BitVec.ofInt 64 (((BitVec.ofInt 64
        ((osz.toNat : Int) - (x4.toNat : Int))).toNat : Int) - (e : Int))).toNat : Int) -
          (one : Int))).toNat = osz.toNat - x4.toNat - e - one := by
  have h1 := osz.isLt
  simp only [BitVec.toNat_ofInt, Nat.reducePow]
  omega

/-- The room left for `punycode_encode`, as an equation between natural numbers; `e` is
`e != NULL` (0 or 1). -/
theorem room_rel (osz x4 lm : BitVec 64) (e : Nat)
    (hlm : lm = BitVec.ofInt 64 (((BitVec.ofInt 64 (((BitVec.ofInt 64
      ((osz.toNat : Int) - (x4.toNat : Int))).toNat : Int) - (e : Int))).toNat : Int) -
        ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int)))
    (h : x4.toNat + e + 1 ≤ osz.toNat) : lm.toNat + x4.toNat + e + 1 = osz.toNat := by
  have h1 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
  rw [hlm, h1, room_sub osz x4 e 1 h]
  omega

set_option hygiene false in
/-- Before the call of `punycode_encode`: name `outlen` (`X4`, which is `outlen + 4`) and
the room left in `labellen` (`lm`, with its defining equation `hlm`). -/
local macro "d2p_room" : tactic =>
  `(tactic| (
    have hr0 : 0 ≤ r.toInt := hc
    clear hc
    simp only [u64_arg', Int.toNat_natCast] at hS ⊢
    generalize hE4 : BitVec.ofInt 64 ((ov.toNat : Int) +
      ((BitVec.ofInt 64 (BitVec.ofInt 32 4).toInt).toNat : Int)) = X4 at hS ⊢
    have hX4 : X4.toNat = ov.toNat + 4 := by
      rw [← hE4, h4, BitVec.toNat_ofInt]
      simp only [Nat.reducePow]
      omega
    c_name 6 lm hlm))

set_option hygiene false in
/-- The call of `punycode_encode` and what follows it, up to the head of the loop: the
array of code points is lent, `labellen` and the output array are handed over. Leaves the
number of characters written as `X`, all of them initialised (`hb`). -/
local macro "d2p_encode" : tactic =>
  `(tactic| (
    have hrn : (r.toNat : Int) = r.toInt := toNat_of_toInt_nonneg r hr0
    c_oarr_add 0
    c_call_lend [6, 0] (⟨_, r.toNat, _, .stack, lm, bo, kd, cap, vals1, 0 + ↑X4.toNat⟩ : EncG)
      (fun _ hl => ⟨⟨_, rfl, by c_arg_norm; simp only [BitVec.ofInt_toInt]; omega,
        by c_arg_norm; simp only [BitVec.ofInt_toInt]; omega, by dsimp only; omega,
        by dsimp only; omega⟩, hl⟩)
      (fun h2 hl2 _ => (arr_farr hl2 (i := 1) rfl rfl (by omega : r.toNat ≤ 256)
        (fun j hj => let ⟨x, hx⟩ := hrinit j (by omega); ⟨_, hx⟩)
        (fun b' blk hb => PMem.union_some.mpr (.inl hb))).retype rfl)
    c_open ⟨r2, olv, vals2, ⟨rfl, holv, hkeep, hnew⟩, hl⟩
    c_steps))

set_option hygiene false in
/-- `punycode_encode` failed: `return 1`. The block of the string literal is given up. -/
local macro "d2p_encode_failed" : tactic =>
  `(tactic| (
    replace hS := hS.forget_at (i := 1) rfl
    c_norm_atoms
    c_exit (fun _ hl => ⟨_, _, ⟨rfl, fun h0 => absurd h0 (by decide)⟩, hl⟩)))

set_option hygiene false in
/-- `punycode_encode` succeeded: `outlen += labellen`, then the end of the loop body. Names
the number of characters written `X`, all of them initialised (`hb`). -/
local macro "d2p_encoded" : tactic =>
  `(tactic| (
    have hr2 : r2 = 0 := BitVec.eq_of_toNat_eq hc
    c_steps
    replace hS := hS.forget_at (i := 2) rfl
    c_norm_atoms
    simp only [u64_arg', Int.toNat_natCast] at hS
    generalize hX : BitVec.ofInt 64 ((X4.toNat : Int) + (olv.toNat : Int)) = X at hS
    have hXn : X.toNat = X4.toNat + olv.toNat := by
      rw [← hX, BitVec.toNat_ofInt]
      simp only [Nat.reducePow]
      omega
    have hb : ∀ j, j < X.toNat → ∃ x : BitVec 8, vals2 j = some (.int .i8 x) := by
      intro j hj
      by_cases hj4 : j < X4.toNat
      · rw [hkeep j (by omega)]
        exact init_copy hinit hcp hrest j (by omega)
      · exact hnew hr2 j (by omega) (by omega)))

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

set_option maxHeartbeats 8000000 in
theorem domain_to_punycode_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "domain_to_punycode" pslTU_fn_domain_to_punycode
      (domainToPunycodeSpec prog.tags) := by
  have hp1 := hL.proto_strchr
  have hp2 := hL.proto_strlen
  have hp3 := hL.proto_mem_is_ascii
  have hp4 := hL.proto_memcpy
  have hp5 := hL.proto_utf8_to_utf32
  have hp6 := hL.proto_punycode_encode
  have he1 := hL.no_enum "strchr" (by simp [callees])
  have he2 := hL.no_enum "strlen" (by simp [callees])
  have he3 := hL.no_enum "mem_is_ascii" (by simp [callees])
  have he4 := hL.no_enum "memcpy" (by simp [callees])
  have he5 := hL.no_enum "utf8_to_utf32" (by simp [callees])
  have he6 := hL.no_enum "punycode_encode" (by simp [callees])
  have hu1 := hL.unbound "domain_to_punycode" "strchr" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "domain_to_punycode" "strlen" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "domain_to_punycode" "mem_is_ascii" (by simp [callers]) (by simp [callees])
  have hu4 := hL.unbound "domain_to_punycode" "memcpy" (by simp [callers]) (by simp [callees])
  have hu5 := hL.unbound "domain_to_punycode" "utf8_to_utf32" (by simp [callers])
    (by simp [callees])
  have hu6 := hL.unbound "domain_to_punycode" "punycode_encode" (by simp [callers])
    (by simp [callees])
  c_intro
  obtain ⟨b, o, sn, bo, kd, cap, vals0⟩ := g
  obtain ⟨⟨osz, rfl, hosz, hsum⟩, hl⟩ := hpre
  have hstr : PslCStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  have hbound := hstr.fstr.bound
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  dsimp only at hosz hsum hl
  refine body_enter (atoms0 := [arr prog.tags kd bo (.int .i8) cap vals0]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_to_loop
  -- the local array of code points is used at the type `unsigned`
  replace hS := hS.weaken_at (i := 2) rfl
    (fun _ h => arr_retype (el := pcUint) (el' := .int .u32) rfl h)
  c_norm_atoms
  -- an object is smaller than `PTRDIFF_MAX`
  obtain ⟨blkO, _, hszO⟩ := hS.arr_block (i := 8) rfl
  have hcap : cap < 9223372036854775808 := by
    have h2 := blkO.sizeLt
    rw [ptrDiffLimit_val] at h2
    rw [ByteTy.sizeof prog.tags ⟨rfl, rfl⟩] at hszO
    omega
  clear hszO
  c_name 4 ov0 hov0
  have hov0' : ov0.toNat = 0 := by rw [hov0]; decide
  clear hov0
  have hsz1 : sizeofTy prog.tags (.array pcUint (some 256)) = 1024 := by
    rw [sizeofTy_array, sizeofTy_scalar prog.tags (sk := .int .u32) rfl]
    rfl
  have hsz2 : sizeofTy prog.tags pcUint = 4 := sizeofTy_scalar prog.tags (sk := .int .u32) rfl
  c_steps
  c_loop (fun (a : D2P b o sn osz) =>
    [slot _ _ _ _ (some a.ev), slot _ _ _ _ (some (.ptr b (Int64.ofInt a.ol))),
     arr _ _ _ _ _ a.ivals, slot _ _ _ _ a.lv, slot _ _ _ _ (some (.int .u64 a.ov)), _, _, _,
     arr _ _ _ _ _ a.vals])
    ⟨o, .ptr b (Int64.ofInt o), ov0, none, vals0, fun _ => none, ⟨by omega, by omega⟩,
      .inr ⟨o, rfl⟩, by omega, fun j hj => by omega, fun h => by cases h⟩
  obtain ⟨ol, ev, ov, lv, vals, ivals, ⟨hol0, hol1⟩, hev, hov, hinit, hfin⟩ := a
  dsimp only at hS
  rcases hev with rfl | ⟨q, rfl⟩
  · -- `e == NULL`: every label is converted and the output is terminated
    obtain ⟨hlt, x, hx, hx0⟩ := hfin rfl
    obtain ⟨n', hn', hz, hnz⟩ := first_zero (k := .i8) (vals := vals) ov.toNat
      (fun i hi => by
        by_cases hio : i = ov.toNat
        · subst hio
          exact ⟨x, hx⟩
        · exact hinit i (by omega))
      ⟨x, hx, hx0⟩
    c_steps
    c_exit (fun _ hl => ⟨_, _, ⟨rfl, fun _ => ⟨n', by show n' < cap; omega, hz, hnz⟩⟩, hl⟩)
  · -- one label: from `label` to the next dot or the end
    have htail : PslCStr prog.tags F b (.int .i8) ol (o + sn - ol).toNat :=
      hstr.tail (by omega) (by omega)
    c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨b, ol, (o + sn - ol).toNat, 46⟩ : StrChrG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hs => htail.fstr.mono hs)
    c_open ⟨hrv, hl⟩
    rcases hrv with rfl | ⟨j, rfl, hj, hj'⟩
    · -- the last label
      c_steps
      c_fn_name []
      c_steps
      c_call [] (⟨b, ol, (o + sn - ol).toNat⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hs => htail.fstr.mono hs)
      c_open ⟨⟨ll, rfl, hr⟩, hl⟩
      c_steps
      rw [u64_arg'] at hS
      have hll : ll.toNat ≤ (o + sn - ol).toNat := by omega
      d2p_ascii
      · d2p_copy
        d2p_copied
        d2p_last
      · d2p_utf8
        d2p_decode
        d2p_room
        obtain ⟨e, he, hlm'⟩ : ∃ e : Nat, e = 0 ∧ lm = BitVec.ofInt 64 (((BitVec.ofInt 64
            (((BitVec.ofInt 64 ((osz.toNat : Int) - (X4.toNat : Int))).toNat : Int) -
              (e : Int))).toNat : Int) -
            ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int)) := ⟨_, by decide, hlm⟩
        subst he
        have hroom := room_rel osz X4 lm 0 hlm' (by omega)
        clear hlm hlm'
        d2p_encode
        · d2p_encode_failed
        · d2p_encoded
          d2p_last
    · -- a label that ends at a dot
      have hjn := hj' (by decide)
      clear hj'
      c_steps
      c_name 3 ll hr
      replace hr : ll.toNat = j := by
        rw [hr, ptrdiff_toNat (ol + ↑j - ol) (by omega) (by omega)]
        omega
      have hll : ll.toNat ≤ (o + sn - ol).toNat := by omega
      d2p_ascii
      · d2p_copy
        d2p_copied
        d2p_next
      · d2p_utf8
        d2p_decode
        d2p_room
        obtain ⟨e, he, hlm'⟩ : ∃ e : Nat, e = 1 ∧ lm = BitVec.ofInt 64 (((BitVec.ofInt 64
            (((BitVec.ofInt 64 ((osz.toNat : Int) - (X4.toNat : Int))).toNat : Int) -
              (e : Int))).toNat : Int) -
            ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int)) := ⟨_, by decide, hlm⟩
        subst he
        have hroom := room_rel osz X4 lm 1 hlm' (by omega)
        clear hlm hlm'
        d2p_encode
        · d2p_encode_failed
        · d2p_encoded
          d2p_next

end

end Libpsl.PslSafety
