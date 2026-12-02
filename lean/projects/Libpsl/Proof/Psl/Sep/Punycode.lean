import Libpsl.Proof.Psl.Sep.Specs
import Libpsl.Proof.Psl.Sep.CallMacros

/-!
# `psl.c`: `punycode_encode` (`Libpsl.Proofs.Psl.Punycode`)

The Punycode encoder (RFC 3492, section 6.3). The code points are a readable buffer of the
caller's frame; the output is an owned `char` array, written through `output`, a pointer
that may point into the middle of it; `*output_length` is an object of the caller that
holds the room on entry and the number of characters written on success.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- What `punycode_encode` has done to the output array after writing `out` characters at
offset `oo`: nothing before `oo`, and those `out` elements are initialised. -/
def OutOk (vals0 vals : Nat → Option Val) (oo : Int) (out : Nat) : Prop :=
  (∀ i : Nat, (i : Int) < oo → vals i = vals0 i) ∧
  ∀ i : Nat, oo ≤ i → (i : Int) < oo + out → ∃ x : BitVec 8, vals i = some (.int .i8 x)

theorem OutOk.step {vals0 vals : Nat → Option Val} {oo : Int} {out out' j : Nat} {x : BitVec 8}
    (h : OutOk vals0 vals oo out) (hj : (j : Int) = oo + out) (ho : out' = out + 1) :
    OutOk vals0 (setAt vals j (some (.int .i8 x))) oo out' := by
  subst ho
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [setAt_ne _ _ (by omega)]
    exact h.1 i hi
  · intro i h1 h2
    by_cases hij : i = j
    · subst hij
      exact ⟨x, setAt_same _ _ _⟩
    · rw [setAt_ne _ _ hij]
      exact h.2 i h1 (by omega)

/-- The first loop of `punycode_encode` (the basic code points): the counter, the number of
characters written, and the output array. After a write there is still room for the
delimiter. -/
structure Enc1 (vals0 : Nat → Option Val) (oo : Int) (mo : BitVec 64) where
  j : BitVec 32
  out : BitVec 64
  vals : Nat → Option Val
  hout : out.toNat = 0 ∨ out.toNat + 1 ≤ mo.toNat
  hv : OutOk vals0 vals oo out.toNat

/-- After the delimiter: the number of characters written and the output array. -/
structure EncO (vals0 : Nat → Option Val) (oo : Int) (mo : BitVec 64) where
  out : BitVec 64
  vals : Nat → Option Val
  hout : out.toNat ≤ mo.toNat
  hv : OutOk vals0 vals oo out.toNat

/-- The main loop: everything it assigns. Nothing is needed of the numbers. -/
structure Enc2 (vals0 : Nat → Option Val) (oo : Int) (mo : BitVec 64) where
  tv : Option Val
  kv : Option Val
  qv : Option Val
  mv : Option Val
  j : BitVec 32
  bias : BitVec 32
  h : BitVec 32
  delta : BitVec 32
  n : BitVec 32
  out : BitVec 64
  vals : Nat → Option Val
  hout : out.toNat ≤ mo.toNat
  hv : OutOk vals0 vals oo out.toNat

/-- The pass over the input inside the main loop: `h` has grown by at most `j` since the
pass began with `h = h0`. -/
structure Enc4 (vals0 : Nat → Option Val) (oo : Int) (mo : BitVec 64) (h0 : BitVec 32) where
  tv : Option Val
  kv : Option Val
  qv : Option Val
  j : BitVec 32
  bias : BitVec 32
  h : BitVec 32
  delta : BitVec 32
  out : BitVec 64
  vals : Nat → Option Val
  hout : out.toNat ≤ mo.toNat
  hv : OutOk vals0 vals oo out.toNat
  hh : h.toNat ≤ h0.toNat + j.toNat

/-- The loop that emits the digits of one delta. -/
structure Enc5 (vals0 : Nat → Option Val) (oo : Int) (mo : BitVec 64) where
  tv : Option Val
  k : BitVec 32
  q : BitVec 32
  out : BitVec 64
  vals : Nat → Option Val
  hout : out.toNat ≤ mo.toNat
  hv : OutOk vals0 vals oo out.toNat

/-- After that loop: there is room for the last digit. -/
structure Enc5J (vals0 : Nat → Option Val) (oo : Int) (mo : BitVec 64) where
  t : BitVec 32
  k : BitVec 32
  q : BitVec 32
  out : BitVec 64
  vals : Nat → Option Val
  hout : out.toNat < mo.toNat
  hv : OutOk vals0 vals oo out.toNat

/-- The threshold `t` of a digit: between `tmin` and `tmax`. -/
structure EncT where
  t : BitVec 32
  ht : 1 ≤ t.toNat ∧ t.toNat ≤ 26

/-- An `unsigned` value converted to `unsigned`. -/
theorem u32_arg' (x : BitVec 32) : BitVec.ofInt 32 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `h + 1` is not zero when it does not wrap (the divisor in `adapt`). -/
theorem succ_ne_zero (h : BitVec 32) (hlt : h.toNat < 4294967295) :
    (BitVec.ofInt 32 ((h.toNat : Int) +
      ((BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat : Int))).toNat ≠ 0 := by
  have h1 : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
  rw [h1, BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

/-- The threshold `k - bias`, taken when `bias < k < bias + tmax` in `unsigned` arithmetic:
it lies between 1 and 25, whether or not `bias + tmax` wraps. -/
theorem thr_range (k b : BitVec 32) (h1 : b.toNat < k.toNat)
    (h2 : (k.toNat : Int) < ((b.toNat : Int) + 26) % 4294967296) :
    1 ≤ (BitVec.ofInt 32 ((BitVec.ofInt 32 (((BitVec.ofInt 32 (k.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 32 (b.toNat : Int)).toNat : Int))).toNat : Int)).toNat ∧
      (BitVec.ofInt 32 ((BitVec.ofInt 32 (((BitVec.ofInt 32 (k.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 32 (b.toNat : Int)).toNat : Int))).toNat : Int)).toNat ≤ 26 := by
  simp only [u32_arg']
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

/-- `input_length_orig` converted to `punycode_uint`, when it fits. -/
theorem len_u32 (il : BitVec 64) (h : (il.toNat : Int) ≤ 4294967295) :
    (BitVec.ofInt 32 ((BitVec.ofInt 32 (il.toNat : Int)).toNat : Int)).toNat = il.toNat := by
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.toNat_ofNat]
  omega

set_option hygiene false in
/-- Read `input[j]`: an element of the readable buffer, as a fresh `x`. -/
local macro "enc_rd" : tactic =>
  `(tactic| (c_index_frame hFi hiarr
             · c_arith
             · c_arith
             intro v hcan
             obtain ⟨x, rfl⟩ := hcan.int_cases))

set_option hygiene false in
/-- The same inside an expression that has already modified `out`. -/
local macro "enc_rd_mods" : tactic =>
  `(tactic| (c_index_frame_mods hFi hiarr
             · c_arith
             · c_arith
             intro v hcan
             obtain ⟨x, rfl⟩ := hcan.int_cases))

set_option hygiene false in
/-- A `return` of an error status from inside the loops: the array has only been written
from `output` on and `*output_length` is untouched. -/
local macro "enc_fail" : tactic =>
  `(tactic| (c_steps
             c_perm [1, 0]
             c_exit (fun _ hl => ⟨_, mo, _, ⟨rfl, Nat.le_refl _, hv.1,
               fun h0 => absurd h0 (by decide)⟩, hl⟩)))

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

set_option maxHeartbeats 8000000 in
theorem punycode_encode_body (hL : Linked prog) (hGl : Globals prog G I) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "punycode_encode" pslTU_fn_punycode_encode
      (punycodeEncodeSpec prog.tags) := by
  have hp1 := hL.proto_encode_digit
  have hp2 := hL.proto_adapt
  have he1 := hL.no_enum "encode_digit" (by simp [callees])
  have he2 := hL.no_enum "adapt" (by simp [callees])
  have hu1 := hL.unbound "punycode_encode" "encode_digit" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "punycode_encode" "adapt" (by simp [callers]) (by simp [callees])
  have hE := hL.encode_consts
  have hw1 := hE.unbound "base" (by simp [encodeConsts])
  have hw2 := hE.unbound "tmin" (by simp [encodeConsts])
  have hw3 := hE.unbound "tmax" (by simp [encodeConsts])
  have hw4 := hE.unbound "initial_bias" (by simp [encodeConsts])
  have hw5 := hE.unbound "initial_n" (by simp [encodeConsts])
  have hw6 := hE.unbound "delimiter" (by simp [encodeConsts])
  have hw7 := hE.unbound "punycode_success" (by simp [encodeConsts])
  have hw8 := hE.unbound "punycode_big_output" (by simp [encodeConsts])
  have hw9 := hE.unbound "punycode_overflow" (by simp [encodeConsts])
  have hv1 := hE.value "base" 36 (by simp [encodeConsts])
  have hv2 := hE.value "tmin" 1 (by simp [encodeConsts])
  have hv3 := hE.value "tmax" 26 (by simp [encodeConsts])
  have hv4 := hE.value "initial_bias" 72 (by simp [encodeConsts])
  have hv5 := hE.value "initial_n" 128 (by simp [encodeConsts])
  have hv6 := hE.value "delimiter" 45 (by simp [encodeConsts])
  have hv7 := hE.value "punycode_success" 0 (by simp [encodeConsts])
  have hv8 := hE.value "punycode_big_output" 2 (by simp [encodeConsts])
  have hv9 := hE.value "punycode_overflow" 3 (by simp [encodeConsts])
  obtain ⟨bm, hmlook, hmval⟩ := hGl.maxint
  c_intro
  obtain ⟨bi, ilen, sb, skd, mo, bo, kd, cap, vals0, oo⟩ := g
  obtain ⟨⟨il, rfl, hil, hil31, hoo, hroom⟩, hl⟩ := hpre
  have hin : FArr prog.tags F bi (.const_ pcUint) ilen := hro
  have hmax : FVal prog.tags F bm maxintTy (.int .u32 (BitVec.ofInt 32 (-1))) := hmval.mono hG
  dsimp only at hil hil31 hoo hroom hl
  refine body_enter
    (atoms0 := [slot prog.tags skd sb sizeT (some (.int .u64 mo)),
      arr prog.tags kd bo (.int .i8) cap vals0])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  -- nineteen atoms: the ones the first statements use go in front
  c_perm [16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 18]
  c_steps
  c_read_global hmax
  c_steps
  · -- more code points than `maxint`
    c_steps
    c_exit (fun _ hl => ⟨_, mo, _, ⟨rfl, Nat.le_refl _, fun _ _ => rfl,
      fun h0 => absurd h0 (by decide)⟩, hl⟩)
  · c_steps
    rw [u64_arg'] at hS
    c_name 14 ilv hilv
    have hilv' : ilv.toNat = il.toNat := by rw [hilv]; exact len_u32 il hc
    clear hilv
    obtain ⟨iblk, hFi, hiarr⟩ := hin
    c_name 3 ov0 hov0
    have hov0' : ov0.toNat = 0 := by rw [hov0]; decide
    clear hov0
    -- the atoms the loops use go in front
    c_perm [18, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 0, 1, 15]
    c_loop (fun (a : Enc1 vals0 oo mo) =>
      [arr _ _ _ _ _ a.vals, _, slot _ _ _ _ (some (.int .u64 a.out)), _, _, _, _,
       slot _ _ _ _ (some (.int .u32 a.j)), _, _, _, _, _, _, _, _, _, _, _])
      ⟨BitVec.ofInt 32 (BitVec.ofInt 32 0).toInt, ov0, vals0, .inl hov0',
        ⟨fun _ _ => rfl, fun i h1 h2 => by omega⟩⟩
    obtain ⟨jv, ov, vals, hout, hv⟩ := a
    dsimp only at hS
    c_step_core
    c_steps
    · -- `input[j]`
      enc_rd
      c_steps
      · -- a basic code point, and no room for it
        enc_fail
      · -- a basic code point
        c_steps
        c_oarr_lval oo
        c_steps
        enc_rd_mods
        c_steps
        exact ih ⟨_, _, _, .inr (by rw [toNat_add_one64 ov (by omega)]; omega),
          OutOk.step hv (by omega) (toNat_add_one64 ov (by omega))⟩ _ _ hS
      · c_steps
        exact ih ⟨_, ov, vals, hout, hv⟩ _ _ hS
    · -- the basic code points are copied: `h = b = out`, then the delimiter
      c_to_if
      c_join (fun (a : EncO vals0 oo mo) =>
        [arr _ _ _ _ _ a.vals, _, slot _ _ _ _ (some (.int .u64 a.out)), _, _, _, _, _, _, _, _, _,
         _, _, _, _, _, _, _])
        ⟨ov, vals, by omega, hv⟩
      · -- the main loop
        obtain ⟨ov, vals, hout, hv⟩ := a
        dsimp only at hS
        c_steps
        c_loop (fun (a : Enc2 vals0 oo mo) =>
          [arr _ _ _ _ _ a.vals, _, slot _ _ _ _ (some (.int .u64 a.out)), slot _ _ _ _ a.tv,
           slot _ _ _ _ a.kv, slot _ _ _ _ a.qv, slot _ _ _ _ a.mv,
           slot _ _ _ _ (some (.int .u32 a.j)), slot _ _ _ _ (some (.int .u32 a.bias)), _,
           slot _ _ _ _ (some (.int .u32 a.h)), slot _ _ _ _ (some (.int .u32 a.delta)),
           slot _ _ _ _ (some (.int .u32 a.n)), _, _, _, _, _, _])
          ⟨_, _, _, _, _, _, _, _, _, ov, vals, hout, hv⟩
        obtain ⟨tv, kv, qv, mv, jv, bv, hh, dv, nv, ov, vals, hout, hv⟩ := a
        dsimp only at hS
        have ih0 := ih
        c_step_core
        c_steps
        · -- one round: the smallest code point not yet handled
          have hlt : hh.toNat < ilv.toNat := hc
          clear hc
          c_read_global hmax
          c_steps
          c_loop (fun (a : BitVec 32 × BitVec 32) =>
            [_, _, _, _, _, _, slot _ _ _ _ (some (.int .u32 a.1)),
             slot _ _ _ _ (some (.int .u32 a.2)), _, _, _, _, _, _, _, _, _, _, _]) (_, _)
          obtain ⟨mv, jv⟩ := a
          dsimp only at hS
          c_step_core
          c_steps
          · enc_rd
            c_steps
            · enc_rd
              c_steps
              · enc_rd
                c_steps
                exact ih (_, _) _ _ hS
              · c_steps
                exact ih (_, _) _ _ hS
            · c_steps
              exact ih (_, _) _ _ hS
          · -- `delta` is advanced; a pass over the input emits the code points equal to `n`
            c_steps
            c_read_global hmax
            c_steps
            · -- `delta` would overflow
              enc_fail
            c_steps
            c_loop (fun (a : Enc4 vals0 oo mo hh) =>
              [arr _ _ _ _ _ a.vals, _, slot _ _ _ _ (some (.int .u64 a.out)), slot _ _ _ _ a.tv,
               slot _ _ _ _ a.kv, slot _ _ _ _ a.qv, _, slot _ _ _ _ (some (.int .u32 a.j)),
               slot _ _ _ _ (some (.int .u32 a.bias)), _, slot _ _ _ _ (some (.int .u32 a.h)),
               slot _ _ _ _ (some (.int .u32 a.delta)), _, _, _, _, _, _, _])
              ⟨_, _, _, BitVec.ofInt 32 (BitVec.ofInt 32 0).toInt, _, hh, _, ov, vals, hout, hv, by
                have : (BitVec.ofInt 32 (BitVec.ofInt 32 0).toInt).toNat = 0 := by decide
                omega⟩
            obtain ⟨tv, kv, qv, jv, bv, h4, dv, ov, vals, hout, hv, hh4⟩ := a
            dsimp only at hS
            c_step_core
            c_to_if
            · -- the body of the pass: first `if (input[j] < n)`, which may advance `delta`
              have hjl : jv.toNat < ilv.toNat := hc
              clear hc
              c_join (fun (d : BitVec 32) =>
                [_, _, _, _, _, _, _, _, _, _, _, slot _ _ _ _ (some (.int .u32 d)), _, _, _, _, _,
                 _, _]) dv
              · -- `if (input[j] == n)`: emit `delta` as a number in base 36
                c_steps
                enc_rd
                c_to_loop
                · -- the code point `n`: its `delta`, digit by digit
                  c_join_via
                    (fun (c : Option Val × Option Val × Option Val × BitVec 64 ×
                        (Nat → Option Val)) =>
                      [arr _ _ _ _ _ c.2.2.2.2, _, slot _ _ _ _ (some (.int .u64 c.2.2.2.1)),
                       slot _ _ _ _ c.1, slot _ _ _ _ c.2.1, slot _ _ _ _ c.2.2.1, _, _, _, _, _,
                       _, _, _, _, _, _, _, _])
                    (tv, kv, qv, ov, vals)
                    (fun (a : Enc5J vals0 oo mo) =>
                      (some (.int .u32 a.t), some (.int .u32 a.k), some (.int .u32 a.q), a.out,
                       a.vals))
                  · -- the last digit, then `bias`, `delta`, `h`
                    obtain ⟨t5, k5, q5, ov, vals, hout5, hv⟩ := a
                    dsimp only at hS
                    c_steps
                    c_oarr_lval oo
                    c_steps
                    c_fn_name []
                    c_steps
                    c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
                    c_open ⟨⟨r, rfl⟩, hl⟩
                    c_steps
                    c_fn_name []
                    c_steps
                    c_call [] () (fun _ hl => ⟨⟨_, _, _, rfl, by
                      c_arg_norm
                      simp only [u32_arg']
                      exact succ_ne_zero h4 (by omega)⟩, hl⟩)
                    c_open ⟨⟨r2, rfl⟩, hl⟩
                    c_steps
                    exact ih ⟨_, _, _, _, _, _, _, _, _,
                      by rw [toNat_add_one64 ov (by omega)]; omega,
                      OutOk.step hv (by omega) (toNat_add_one64 ov (by omega)),
                      by rw [toNat_add_one32 h4 (by omega), toNat_add_one32 jv (by omega)]; omega⟩
                      _ _ hS
                  · -- the digits
                    c_steps
                    c_inv (fun (a : Enc5 vals0 oo mo) =>
                      [arr _ _ _ _ _ a.vals, _, slot _ _ _ _ (some (.int .u64 a.out)),
                       slot _ _ _ _ a.tv, slot _ _ _ _ (some (.int .u32 a.k)),
                       slot _ _ _ _ (some (.int .u32 a.q)), _, _, _, _, _, _, _, _, _, _, _, _, _])
                      ⟨tv, _, _, ov, vals, hout, hv⟩
                    obtain ⟨tv, k5, q5, ov, vals, hout, hv⟩ := a
                    dsimp only at hS
                    c_steps
                    · -- no room for a digit
                      enc_fail
                    · have hom : ov.toNat < mo.toNat := by omega
                      clear hc
                      c_step
                      have hjoin0 := hjoin
                      c_join_via
                        (fun (c : Option Val) =>
                          [_, _, _, slot _ _ _ _ c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
                        tv (fun (a : EncT) => some (.int .u32 a.t))
                      · -- `if (q < t) break;`, else one digit
                        obtain ⟨t5, ht1, ht2⟩ := a
                        dsimp only at hS
                        c_steps
                        · exact hjoin ⟨t5, k5, q5, ov, vals, hom, hv⟩ _ _ hS
                        · c_steps
                          c_oarr_lval oo
                          c_steps
                          c_fn_name []
                          c_steps
                          c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
                          c_open ⟨⟨r1, rfl⟩, hl⟩
                          c_steps
                          exact ih ⟨_, _, _, _, _, by rw [toNat_add_one64 ov (by omega)]; omega,
                            OutOk.step hv (by omega) (toNat_add_one64 ov (by omega))⟩ _ _ hS
                      · -- the threshold: `tmin`, `tmax` or `k - bias`
                        c_steps
                        · exact hjoin ⟨_, by decide⟩ _ _ hS
                        · c_steps
                          · exact hjoin ⟨_, by decide⟩ _ _ hS
                          · c_steps
                            exact hjoin ⟨_, thr_range k5 bv (by omega) (by omega)⟩ _ _ hS
                · c_steps
                  exact ih ⟨_, _, _, _, _, _, _, ov, vals, hout, hv, by
                    rw [toNat_add_one32 jv (by omega)]; omega⟩ _ _ hS
              · c_steps
                enc_rd
                c_steps
                · enc_fail
                · c_steps
                  exact hjoin _ _ _ hS
                · c_steps
                  exact hjoin _ _ _ hS
            · -- the pass is over: `++delta, ++n`, and the next round
              c_steps
              exact ih0 ⟨_, _, _, _, _, _, _, _, _, ov, vals, hout, hv⟩ _ _ hS
        · -- every code point is handled: `*output_length = out`
          c_perm [17, 18, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
          c_steps
          rw [u64_arg'] at hS
          c_exit (fun _ hl => ⟨_, ov, vals, ⟨rfl, hout, hv.1, fun _ => hv.2⟩, hl⟩)
      · -- the delimiter
        c_steps
        · c_oarr_lval oo
          c_steps
          exact hjoin ⟨_, _, by rw [toNat_add_one64 ov (by omega)]; omega,
            OutOk.step hv (by omega) (toNat_add_one64 ov (by omega))⟩ _ _ hS
        · c_steps
          exact hjoin ⟨ov, vals, by omega, hv⟩ _ _ hS

end

end Libpsl.PslSafety
