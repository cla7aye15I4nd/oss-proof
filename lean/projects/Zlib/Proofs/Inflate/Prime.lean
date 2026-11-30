import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflatePrime` (`Zlib.Proofs.Inflate.Prime`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflatePrime`: after the stream check, either empties the bit accumulator or inserts
`bits` bits of `value`. The shifts are by symbolic counts: `1L << bits` with `bits` in
1 .. 16, and `(unsigned long)value << state->bits`, whose count is below 64 by the
invariant `state->bits ≤ 32` of the precondition (the guard before it wraps). -/
#[proved]
theorem inflatePrime_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflatePrime" inflateTU_fn_inflatePrime
      (inflatePrimeSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflatePrime" "inflateStateCheck" (by simp)
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨⟨bits, value, rfl⟩, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, hinv, ⟨hv, hhold⟩,
    hheap⟩ := hpre
  obtain ⟨sbv, hsb, hsble⟩ := hinv.bits
  dsimp only at hst hza hzf hsp hmd hhold hsb hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_call_lend [] (⟨b, sb, za, zf, .ptr sb 0, sp, md⟩ : StreamG) (fun _ hh => ⟨⟨_, rfl⟩, hh⟩)
    (fun _ hl _ => ⟨_, rfl, Or.inr ⟨rfl,
      FObj.of_rec (FObj.of_owned hl (by c_nth) _) (by exact ⟨hst, hza, hzf, trivial⟩),
      Or.inr ⟨rfl, FObj.of_rec (FObj.of_owned hl (by c_nth) _) (by exact ⟨hsp, hmd, trivial⟩)⟩⟩⟩)
  obtain ⟨_, ⟨rfl, hres⟩, hre⟩ := hS.head_elim
  replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
  rcases hres with rfl | ⟨rfl, _, harg, hvalid⟩
  · -- the check failed: nothing was touched
    c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, hl, hinv, by c_stays, fun _ _ _ => rfl⟩)
  · c_run
    · -- `bits == 0`
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, hl, hinv, by c_stays, fun _ _ _ => rfl⟩)
    · -- `bits < 0`: the accumulator is emptied
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, hl,
        hinv.set_bits ⟨_, rfl, by decide⟩ rfl, by c_stays,
        fun f h1 h2 => by simp [setFld, h1, h2]⟩)
    · -- `bits > 16`
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, hl, hinv, by c_stays, fun _ _ _ => rfl⟩)
    · -- more than 32 bits would be held
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, hl, hinv, by c_stays, fun _ _ _ => rfl⟩)
    · -- `bits` more bits: the new count passed the check, so it is at most 32
      have hbn := toNat_eq_toInt_of_nonneg32 bits (by assumption)
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, hl,
        hinv.set_bits ⟨_, rfl, by simp only [BitVec.toNat_ofInt, Nat.reducePow]; omega⟩ rfl,
        by c_stays, fun f h1 h2 => by simp [setFld, h1, h2]⟩)
    · -- `(1L << bits) - 1` is representable: `bits ≤ 16`
      have hp := two_pow_bounds (sh := bits.toInt.toNat) (N := 16) (by omega)
      have h1 : (BitVec.ofInt 64 1).toInt = 1 := by decide
      have h2 : (BitVec.ofInt 32 1).toInt = 1 := by decide
      dsimp only [IntKind.bits]
      rw [h1, h2, Int.one_mul, ofInt64_toInt_of_range (by omega)]
      omega

end

end Zlib.InflateSafety
