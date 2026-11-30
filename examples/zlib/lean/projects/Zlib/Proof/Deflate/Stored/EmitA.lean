import Zlib.Proof.Deflate.Stored.Tail.Q
import Zlib.Proof.Deflate.Stored.Tail.V
import Zlib.Proof.Deflate.Stored.Tail.W

/-!
# `deflate_stored` final block: the end state (`Zlib.Proof.DeflateStoredEmitA`)

Arithmetic of the final block (the loop's break reason, restated over the tail's conserved values, gives
`avail_out ≤ header + len`, so `flush_pending` leaves `avail_out = 0`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_emit_out (bv pbs wsz A ai lft hvN mbkN lenN M : Nat) (f : Int)
    (hbv : bv < 8) (hw0 : 0 < wsz) (hw32 : wsz ≤ 32768) (hpbs : 8 ≤ pbs)
    (hhv : hvN = min (pbs - (bv + 42) / 8) 65535) (hmbk : mbkN = min hvN wsz) (hlen : lenN = min lft hvN)
    (hM : M = min (pbs - 5) wsz)
    (hbrk : A < (bv + 42) / 8 ∨ (f = 0 ∧ ((lft : Int) + ai < M ∨ A - (bv + 42) / 8 < M)) ∨
      ((lft : Int) + ai = 0 ∧ f ≠ 4) ∨ (A - (bv + 42) / 8 < M ∧ ((A - (bv + 42) / 8 : Nat) : Int) < lft + ai))
    (hcond : mbkN ≤ lft ∨ ((((lft ≠ 0 ∨ f = 4) ∧ f ≠ 0) ∧ ai = 0) ∧ lft ≤ hvN))
    (hfill : 0 < ai → wsz ≤ lft) :
    (f = 4 → ai = 0 → lenN = lft → A ≤ (bv + 42) / 8 + lenN) ∧ (A ≤ (bv + 42) / 8 + lenN ∨ (ai = 0 ∧ f = 0)) := by
  have hH1 : 5 ≤ (bv + 42) / 8 := by omega
  have hH2 : (bv + 42) / 8 ≤ 6 := by omega
  constructor
  · intro h4 hai hl
    subst hai
    rcases hbrk with h | ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨_, h⟩
    · omega
    · omega
    · omega
    · omega
  · rcases hbrk with h | ⟨h0, h⟩ | ⟨h1, h0⟩ | ⟨h1, h2⟩
    · left; omega
    · rcases Nat.eq_zero_or_pos ai with hai | hai
      · right; exact ⟨hai, h0⟩
      · left
        have hf := hfill hai
        rcases hcond with hc | hc
        · rcases h with h | h <;> omega
        · omega
    · rcases hcond with hc | hc
      · left; omega
      · omega
    · left
      rcases hcond with hc | hc <;> omega

end Zlib.Proof
