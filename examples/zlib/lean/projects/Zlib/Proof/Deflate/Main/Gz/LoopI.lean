import Zlib.Proof.Deflate.Main.Gz.TopE

/-!
# `deflate()` NAME / COMMENT byte copy — string lemmas (`Zlib.Proof.DeflateMainGzLoopI`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

/-- Advancing into a NUL-terminated string. -/
theorem dmg_strlen_adv {m : Mem} {b : BlockId} {o : Int64} {len : Nat} (h : m.strlenAt b o = some len) :
    ∀ k, k ≤ len → m.strlenAt b (Int64.ofInt (o.toInt + k)) = some (len - k)
  | 0, _ => by
    have e : Int64.ofInt (o.toInt + ((0 : Nat) : Int)) = o := by simp
    rw [e]; simpa using h
  | k + 1, hk => by
    have ih := dmg_strlen_adv h k (by omega)
    obtain ⟨blk, hb, h0, hlt, hpl⟩ := strlenAt_spec h
    rw [ptrDiffLimit_val] at hpl
    have hblk := blk.sizeLt; rw [ptrDiffLimit_val] at hblk
    obtain ⟨_, u, _, _, _, _, hiff, hnext⟩ := Zlib.Proof.DeflateApi.strlenAt_step_bytef (tags := []) ih
    have hu : u ≠ 0 := fun e => by have := hiff.mpr e; omega
    have h1 := hnext hu
    have hk1 : (Int64.ofInt (o.toInt + k)).toInt = o.toInt + k := int64_ofInt_toInt (by omega) (by omega)
    rw [hk1] at h1
    have e : len - k - 1 = len - (k + 1) := by omega
    rw [e] at h1
    have e2 : o.toInt + (k : Int) + 1 = o.toInt + ((k + 1 : Nat) : Int) := by push_cast; omega
    rw [e2] at h1
    exact h1

end Zlib.Proof.DeflateMainGz
