import Zlib.Proof.GzwriteDirInv

/-! # Direct-mode invariant: the stores, the `write` pre, arithmetic (`Zlib.Proof.GzwriteDirInv2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem bv32_ofNat_sub_ofInt {a k : Nat} (ha : a < 2 ^ 32) (hk : k ≤ a) {wb : BitVec 32} (hw : wb.toInt = (k : Int)) :
    BitVec.ofNat 32 a - BitVec.ofInt 32 wb.toInt = BitVec.ofNat 32 (a - k) := by
  rw [hw, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a - k < 2 ^ 32)]
  omega

theorem gzw_readNat_of_vals {tags : TypeEnv} {m : Mem} {gz : BlockId} {vz : FieldVals} {fld : String} {a : Nat}
    (hs : StructAt tags m gz 136 zStreamSchema true vz) (hf : ∃ fd, zStreamSchema.field? fld = some fd)
    (hv : vz fld = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32) :
    readNatField? tags m (.ptr gz 136) "z_stream_s" fld = some a := by
  obtain ⟨fd, hf⟩ := hf
  have hr := structAt_readField?_eq_i hs rfl hf hv
  unfold readNatField?; rw [hr]
  simp only [bind, Option.bind]
  show some (BitVec.ofNat 32 a).toNat = some a
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem gzDirInvAt_writePre {prog : Prog} {os0 : OSState} {gz : BlockId} {m1 m : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ib : BlockId} {xo a : Nat} (hI : GzDirInvAt prog os0 gz m1 m os fd ib xo a)
    {pb : BitVec 32} (hpb : pb.toNat ≤ a) :
    WritePre m os [.int .i32 fd, .ptr ib (Int64.ofNat xo), .int .u64 (BitVec.ofInt 64 (pb.toNat : Int))] := by
  obtain ⟨vg, vz, iblk, eblk, _, _, _, _, _, _, hib, hle, _, _, _, hos, heb, hes, _, hep, hek, _, _⟩ := hI
  have hxo := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega : xo ≤ iblk.size) (block_size_lt_2_63 iblk))
  have hc : (BitVec.ofInt 64 (pb.toNat : Int)).toNat = pb.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := pb.isLt; omega)
  refine ⟨⟨eblk, by rw [hos]; exact heb, hep, hek, by omega⟩, fd, ib, Int64.ofNat xo, _, rfl, ?_⟩
  refine validReadableRange_iff.mpr ⟨iblk, hib, inBounds_iff.mpr ⟨by omega, ?_⟩⟩
  rw [hc, hxo]; simp only [Int.toNat_natCast]; omega

theorem gzDirInvAt_stores {prog : Prog} {os0 : OSState} {gz : BlockId} {m1 m3 m4 m5 : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ib : BlockId} {xo a k : Nat} {vz5 : FieldVals}
    (hI : GzDirInvAt prog os0 gz m1 m3 os fd ib xo a)
    (hmut4 : MemMutRange m3 m4 gz 144 148) (hs5 : StructAt prog.tags m5 gz 136 zStreamSchema true vz5)
    (hv5n : vz5 "next_in" = some (.ptr ib (Int64.ofNat (xo + k))))
    (hv5a : vz5 "avail_in" = some (.int .u32 (BitVec.ofNat 32 (a - k))))
    (hmut5 : MemMutRange m4 m5 gz 136 144) (hk : k ≤ a) :
    GzDirInvAt prog os0 gz m1 m5 os fd ib (xo + k) (a - k) := by
  obtain ⟨vg, vz, iblk, eblk, hsg, hvfd, _, _, _, halt, hib, hle, hibg, hibe, hne, hos, heb, hes, hea, hep,
    hek, hold, hfr⟩ := hI
  have hsg4 := hsg.of_memMut_field hmut4 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  have hsg5 := hsg4.of_memMut_field hmut5 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  have hbl : ∀ b, b ≠ gz → m5.blocks b = m3.blocks b := fun b hb => (hmut5.2.1 b hb).trans (hmut4.2.1 b hb)
  refine ⟨(vg.clear "strm").clear "strm", vz5, iblk, eblk, hsg5,
    by rw [FieldVals.clear_ne _ (by decide), FieldVals.clear_ne _ (by decide)]; exact hvfd, hs5, hv5n, hv5a,
    by omega, by rw [hbl ib hibg]; exact hib, by omega, hibg, hibe, hne, hos, by rw [hbl _ (Ne.symm hne)]; exact heb,
    hes, hea, hep, hek, ?_, ?_⟩
  · intro old ho
    obtain ⟨h1, h2, sblk, hsb, hsk⟩ := hold old ho
    exact ⟨h1, h2, sblk, by rw [hbl old h1]; exact hsb, hsk⟩
  · intro b hb1 hb2
    rw [hbl b hb1]; exact hfr b hb1 hb2

end Zlib.Proof
