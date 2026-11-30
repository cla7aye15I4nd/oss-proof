import Zlib.Proof.Gzwrite.DirInv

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

theorem gzDirInvAt_stores {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {m1 m3 m4 m5 : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ib : BlockId} {xo a k : Nat} {vz5 : FieldVals}
    (hI : GzDirInvAt prog os0 gz m1 m3 os fd ib xo a)
    (hmut4 : MemMutRange m3 m4 gz 144 148) (hs5 : StructAt prog.tags m5 gz 136 zStreamSchema true vz5)
    (hv5n : vz5 "next_in" = some (.ptr ib (Int64.ofNat (xo + k))))
    (hv5a : vz5 "avail_in" = some (.int .u32 (BitVec.ofNat 32 (a - k))))
    (hmut5 : MemMutRange m4 m5 gz 136 144) (hk : k ≤ a) :
    GzDirInvAt prog os0 gz m1 m5 os fd ib (xo + k) (a - k) := by
  obtain ⟨vg, vz, iblk, eblk, hsg, hvfd, _, _, _, halt, hib, hle, hibg, hibe, hne, hos, heb, hes, hea, hep,
    hek, hold, hfr, hnb, hgzF, herrF, ⟨v0, hag⟩, ⟨xo1, a1, hr1, hr2, hr3, hr4⟩⟩ := hI
  obtain ⟨gzb, hgzb, _⟩ := hsg.cell
  obtain ⟨gzb4, hgzb4, _, _⟩ := hmut4.2.2 gzb hgzb
  have hneo : gz ≠ os.errnoBlk := fun e => hne (e.trans hos)
  have E : OSLocalEffect m3 m5 os os [(gz, 144, 148), (gz, 136, 144)] (fun _ => False) (fun _ => False)
      (fun _ => False) :=
    ((OSLocalEffect.refl_mr m3 os _).step_range_mem hmut4 (by rw [hgzb]; rfl) (.head _) (Nat.le_refl _)
      (Nat.le_refl _)).step_range_mem hmut5 (by rw [hgzb4]; rfl) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)
  have hag5 : readIntField? prog.tags m5 (.ptr gz 0) "gz_state" "again" = some v0 := by
    unfold readIntField? at hag ⊢
    rw [readField?_gz_of_osLocalEffect h E hgzb hneo id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) (fun r hr _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (dsimp only; omega))]
    exact hag
  have hsg4 := hsg.of_memMut_field hmut4 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  have hsg5 := hsg4.of_memMut_field hmut5 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  have hbl : ∀ b, b ≠ gz → m5.blocks b = m3.blocks b := fun b hb => (hmut5.2.1 b hb).trans (hmut4.2.1 b hb)
  refine ⟨(vg.clear "strm").clear "strm", vz5, iblk, eblk, hsg5,
    by rw [FieldVals.clear_ne _ (by decide), FieldVals.clear_ne _ (by decide)]; exact hvfd, hs5, hv5n, hv5a,
    by omega, by rw [hbl ib hibg]; exact hib, by omega, hibg, hibe, hne, hos, by rw [hbl _ (Ne.symm hne)]; exact heb,
    hes, hea, hep, hek, ?_, ?_, Nat.le_trans hnb (Nat.le_trans hmut4.1 hmut5.1), fun blk1 hb1 => ?_,
    fun blk1 hb1 => by rw [hbl _ (Ne.symm hne)]; exact herrF blk1 hb1, ⟨v0, hag5⟩,
    ⟨xo1, a1, hr1, hr2, by omega, by omega⟩⟩
  · intro old ho
    obtain ⟨h1, h2, sblk, hsb, hsk⟩ := hold old ho
    exact ⟨h1, h2, sblk, by rw [hbl old h1]; exact hsb, hsk⟩
  · intro b hb1 hb2
    rw [hbl b hb1]; exact hfr b hb1 hb2
  · obtain ⟨blk, hb, hme, hby⟩ := hgzF blk1 hb1
    rw [hgzb] at hb; cases hb
    obtain ⟨b5, hb5, hme5, hby5⟩ := hmut5.2.2 gzb4 hgzb4
    obtain ⟨_, hgzb4', hme4, hby4⟩ := hmut4.2.2 gzb hgzb
    rw [hgzb4] at hgzb4'; cases hgzb4'
    exact ⟨b5, hb5, (hme.trans hme4).trans hme5, fun i h1 h2 => by
      rw [hby5 i (by omega), hby4 i (by omega), hby i h1 h2]⟩

end Zlib.Proof
