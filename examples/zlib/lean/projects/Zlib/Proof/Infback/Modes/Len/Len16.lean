import Zlib.Proof.Infback.Modes.Len.Len15

/-!
# `Zlib.Proof.InfbackModesLen16` — second-level lookup arithmetic: the subtable index
`(hold % 2^(L+op)) >> L` and the prefix fact `PrefOKS` (pull / break)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Subtable index of `last.val + (BITS(last.bits + last.op) >> last.bits)` minus `last.val`. -/
def subIdx (L op hold : Nat) : Nat := (hold % 2 ^ (L + op)) / 2 ^ L

theorem subIdx_lt (L op hold : Nat) : subIdx L op hold < 2 ^ op := by
  unfold subIdx
  have h1 : hold % 2 ^ (L + op) < 2 ^ L * 2 ^ op := by
    rw [← Nat.pow_add]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact Nat.div_lt_of_lt_mul h1

theorem subIdx_mod_same {L op c x y : Nat} (h : x % 2 ^ (L + c) = y % 2 ^ (L + c)) :
    subIdx L op x % 2 ^ c = subIdx L op y % 2 ^ c := by
  unfold subIdx
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_add]
  congr 1
  by_cases hc : c ≤ op
  · rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega : L + c ≤ L + op)),
      Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (by omega : L + c ≤ L + op)), h]
  · have hle : 2 ^ (L + op) ≤ 2 ^ (L + c) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hle),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hle),
      ← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega : L + op ≤ L + c)), h,
      Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (by omega : L + op ≤ L + c))]

/-- Subtable prefix fact: `bits ≤ L + 7`, or every subtable slot agreeing with the current index
on the low `bits - 8 - L` bits has `.bits` above `bits - 8 - L`. -/
def PrefOKS (ctx : IbCtx) (m : Mem) (tb : BlockId) (soff : Int64) (L op bits hold : Nat) : Prop :=
  bits ≤ L + 7 ∨ ∀ j, j < 2 ^ op → j % 2 ^ (bits - 8 - L) = subIdx L op hold % 2 ^ (bits - 8 - L) →
    ∀ b8 : BitVec 8, Sem.readVal ctx.prog.tags m tb
      (Int64.ofInt (soff.toInt + 4 * (j : Int) + 1)) (.int .u8) = some (.int .u8 b8) →
      bits - 8 - L < b8.toNat

theorem PrefOKS.congr {ctx : IbCtx} {m m' : Mem} {tb : BlockId} {soff : Int64} {L op bits hold : Nat}
    (h : PrefOKS ctx m tb soff L op bits hold) (heq : m'.blocks tb = m.blocks tb) :
    PrefOKS ctx m' tb soff L op bits hold := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr fun r hr hm b8 hrd => h r hr hm b8 ((readVal_eq_of_blocks_eq _ heq _ _).symm.trans hrd)

theorem PrefOKS.brk {ctx : IbCtx} {m : Mem} {tb : BlockId} {soff : Int64} {L op bits hold : Nat}
    {b : BitVec 8} (h : PrefOKS ctx m tb soff L op bits hold)
    (hrd : Sem.readVal ctx.prog.tags m tb
      (Int64.ofInt (soff.toInt + 4 * ((subIdx L op hold : Nat) : Int) + 1)) (.int .u8) = some (.int .u8 b))
    (hb1 : 1 ≤ b.toNat) : bits < L + b.toNat + 8 := by
  rcases h with h | h
  · omega
  · have := h _ (subIdx_lt L op hold) rfl b hrd
    omega

theorem PrefOKS.pull {ctx : IbCtx} {m : Mem} {tb : BlockId} {soff : Int64} {L op bits hold byte : Nat}
    {cvb : BitVec 8}
    (hsub : SubtableBitsPrefix ctx.prog.tags m tb soff op)
    (hrd : Sem.readVal ctx.prog.tags m tb
      (Int64.ofInt (soff.toInt + 4 * ((subIdx L op hold : Nat) : Int) + 1)) (.int .u8) = some (.int .u8 cvb))
    (hgt : bits < L + cvb.toNat) (hL : L ≤ bits) :
    PrefOKS ctx m tb soff L op (bits + 8) (hold + byte * 2 ^ bits) := by
  refine Or.inr fun j hj hmod b8 hrb => ?_
  have hc : bits + 8 - 8 - L = bits - L := by omega
  rw [hc] at hmod ⊢
  refine Classical.byContradiction fun hcon => ?_
  have hle : b8.toNat ≤ bits - L := by omega
  have hmodc : (hold + byte * 2 ^ bits) % 2 ^ (L + (bits - L)) = hold % 2 ^ (L + (bits - L)) := by
    rw [show L + (bits - L) = bits by omega, Nat.add_mul_mod_self_right]
  have hs := subIdx_mod_same (op := op) hmodc
  have key : subIdx L op hold % 2 ^ b8.toNat = j % 2 ^ b8.toNat := by
    rw [← Nat.mod_mod_of_dvd (subIdx L op hold) (Nat.pow_dvd_pow 2 hle), ← hs, ← hmod,
      Nat.mod_mod_of_dvd j (Nat.pow_dvd_pow 2 hle)]
  have := hsub j hj (subIdx L op hold) (subIdx_lt L op hold) b8 cvb hrb hrd key
  omega

end Zlib.Proof.Infback
