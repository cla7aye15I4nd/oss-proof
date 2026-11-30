import Zlib.Proof.Gzread.Look.CopyAt
import Zlib.Proof.Gzread.Look.ResetRel

/-! # `gz_look` raw copy: memory steps (`memcpy` as a range mutation, read transfers)
(`Zlib.Proof.GzreadLookCopyMut`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_readBytes_length {m : Mem} {b : BlockId} {off : Int64} {n : Nat} {bs : List MemByte}
    (h : m.readBytes b off n = some bs) : bs.length = n := by
  unfold Mem.readBytes at h
  cases hb : m.blocks b with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb] at h
    by_cases hin : Mem.inBounds blk off n = true
    · simp [hin] at h; subst h; simp
    · simp [hin] at h
      rw [show (guard False : Option Unit) = none from rfl] at h; cases h

/-- `memcpy(out, next_in, n)` into `out + 0` is a range mutation of `out` writing `bytes`. -/
theorem gzr_memcpy_mut {m1 m2 : Mem} {os os2 : OSState} {rv : Val} {ob ib : BlockId} {io : Int64} {n : BitVec 64}
    {bytes : List MemByte} {blk : Block}
    (hp : MemcpyPost m1 os [.ptr ob 0, .ptr ib io, .int .u64 n] rv m2 os2) (hb : m1.blocks ob = some blk)
    (hrb : m1.readBytes ib io n.toNat = some bytes) :
    os2 = os ∧ MemMutRange m1 m2 ob 0 n.toNat ∧
      ∃ blk', m2.blocks ob = some blk' ∧ ∀ j < n.toNat, blk'.bytes j = bytes[j]?.getD .undef := by
  obtain ⟨bd, bs, od, os_, n', hargs, _, hos, hnb, hother, hw⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, _, rfl⟩ := hargs
  have hlen := gzr_readBytes_length hrb
  obtain ⟨blk', h1, hmeta, hby⟩ := hw blk bytes hb hrb
  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
  refine ⟨hos, ⟨hnb, hother, fun blk0 hb0 => ?_⟩, blk', h1, fun j hj => ?_⟩
  · rw [hb] at hb0; cases hb0
    refine ⟨blk', h1, hmeta, fun i hi => ?_⟩
    rw [hby i, h0, hlen]
    split
    · rename_i hc; omega
    · rfl
  · rw [hby j, h0, hlen]
    split
    · rw [Nat.sub_zero]
    · rename_i hc; omega

theorem gzr_mmr_of_unchanged {m m' : Mem} (h : MemBlocksUnchanged m m') (b : BlockId) :
    MemMutRange m m' b 0 0 :=
  ⟨h.1, fun x _ => h.2 x, fun blk hb => ⟨blk, (h.2 b).trans hb, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩⟩

end Zlib.Proof.Gzread
