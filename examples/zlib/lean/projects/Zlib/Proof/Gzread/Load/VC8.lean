import Zlib.Proof.Gzread.Load.VC7

/-! # `gz_load`: from the post-loop VC to `GzLoadRestVC` (`Zlib.Proof.GzreadLoadVC8`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem blocks_meta_of_writeVal {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (h : Sem.writeVal m b off ty v = some m') {x : BlockId} {blk : Block} (hx : m.blocks x = some blk) :
    ∃ blk', m'.blocks x = some blk' ∧ BlockMetaEq blk blk' := by
  by_cases hxb : x = b
  · subst hxb; obtain ⟨_, _, hb'⟩ := writeVal_blocks_eq hx h; exact ⟨_, hb', ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨blk, (writeVal_blocks_ne h hxb).trans hx, BlockMetaEq.refl _⟩

theorem blocks_meta_of_writeVal3 {m m1 m2 m3 : Mem} {b1 b2 b3 : BlockId} {o1 o2 o3 : Int64} {t1 t2 t3 : CTy}
    {v1 v2 v3 : Val} (h1 : Sem.writeVal m b1 o1 t1 v1 = some m1) (h2 : Sem.writeVal m1 b2 o2 t2 v2 = some m2)
    (h3 : Sem.writeVal m2 b3 o3 t3 v3 = some m3) {x : BlockId} {blk : Block} (hx : m.blocks x = some blk) :
    ∃ blk', m3.blocks x = some blk' ∧ BlockMetaEq blk blk' := by
  obtain ⟨a1, ha1, hm1⟩ := blocks_meta_of_writeVal h1 hx
  obtain ⟨a2, ha2, hm2⟩ := blocks_meta_of_writeVal h2 ha1
  obtain ⟨a3, ha3, hm3⟩ := blocks_meta_of_writeVal h3 ha2
  exact ⟨a3, ha3, hm1.trans (hm2.trans hm3)⟩

theorem int64_eq_ofNat_toNat {o : Int64} (h : 0 ≤ o.toInt) : o = Int64.ofNat o.toInt.toNat := by
  apply Int64.toInt_inj.mp
  have hlt := Int64.toInt_lt o
  have : (Int64.ofNat o.toInt.toNat).toInt = (o.toInt.toNat : Int) := by
    change (BitVec.ofNat 64 o.toInt.toNat).toInt = _
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [this]; omega

end Zlib.Proof
