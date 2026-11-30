import Zlib.Proof.Gzwrite.DirInv2

/-! # `GzDirPt` / `GzDirStep` from the direct-mode invariant (`Zlib.Proof.GzwriteDirStep`)

The only obligation left is the `Z_ERRNO` exit (`GzDirErrExit`): the `gz_error` pre/post after a failed `write`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem encLen32 (v : BitVec 32) : (Mem.encodeInt IntKind.i32 v).length = 4 := encodeInt_length IntKind.i32 v

theorem writePost_k_pos {m m' : Mem} {os os' : OSState} {args : List Val} {fd : BitVec IntKind.i32.bits} {ib : BlockId}
    {io : Int64} {pb : BitVec 32} {k : Nat} (hargs : args = [.int .i32 fd, .ptr ib io, .int .u64 (BitVec.ofInt 64 (pb.toNat : Int))])
    (hpo : WritePost m os args (.int .i64 (BitVec.ofNat 64 k)) m' os') (hk : k ≤ 2 ^ 30) (hpb : 1 ≤ pb.toNat) :
    1 ≤ k := by
  obtain ⟨_, fd', b', off', cnt, ha, hrv⟩ := hpo
  rw [hargs] at ha
  simp only [List.cons.injEq, Val.ptr.injEq] at ha
  obtain ⟨_, _, hc, -⟩ := ha
  have hcnt : cnt = BitVec.ofInt 64 (pb.toNat : Int) := by cases hc; rfl
  have hct : cnt.toNat = pb.toNat := by
    rw [hcnt, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := pb.isLt; omega)
  have hk64 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rcases hrv with he | ⟨k', _, h1, he⟩
  · have h := congrArg (fun v => match v with | Val.int _ x => x.toNat | _ => 0) he
    have : (BitVec.ofInt 64 (-1) : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    simp only at h
    erw [hk64, this] at h; omega
  · obtain ⟨hk1, hk2⟩ := h1 (by omega)
    have h := congrArg (fun v => match v with | Val.int _ x => x.toNat | _ => 0) he
    have hk64' : (BitVec.ofNat 64 k').toNat = k' := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only at h
    erw [hk64, hk64'] at h
    omega

/-- The `Z_ERRNO` exit after `write` returned `-1`: from the invariant at the post-`write` state `m3`, the
possibly `again`-updated `m4` and the `strerror` post, the `gz_error` pre and the return continuation. -/
def GzDirErrExit (prog : Prog) (os0 : OSState) (c2 : CallContract) (kret : Val → Mem → OSState → Prop)
    (gz : BlockId) (m1 : Mem) (os1 : OSState) : Prop :=
  ∀ m3 os3 m4 (e : BitVec 32) sb m' os' fd ib xo a, GzDirInvAt prog os0 gz m1 m3 os3 fd ib xo a → os3 = os1 →
    (m4 = m3 ∨ (MemMutRange m3 m4 gz 76 80 ∧ readIntField? prog.tags m4 (.ptr gz 0) "gz_state" "again" = some 1)) →
    StrerrorPost m4 os3 [.int .i32 e] (.ptr sb 0) m' os' →
    c2.pre m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
    ∀ rv2 m'' os'', c2.post m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
      kret (.int .i32 (BitVec.ofInt 32 (-1))) m'' os''

theorem gzDirPt_of_inv {prog : Prog} {os0 : OSState} {gz : BlockId} {flush : BitVec 32} {m1 m : Mem} {os1 os : OSState}
    (hI : GzDirInv prog os0 gz flush m1 os1 m os) : GzDirPt prog os0 gz m := by
  obtain ⟨_, _, _, _, ⟨vg, vz, _, eblk, hsg, _, hsz, _, _, _, _, _, _, _, hne, _, heb, hes, hea, hep, _⟩, _⟩ := hI
  exact ⟨StructAt.weaken_empty hsg, StructAt.weaken_empty hsz, hne, eblk, heb, hes, hea, hep⟩

theorem gzDirInv_availIn {prog : Prog} {os0 : OSState} {gz : BlockId} {m1 m : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ib : BlockId} {xo a a' : Nat} (hI : GzDirInvAt prog os0 gz m1 m os fd ib xo a)
    (hav : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a') : a' = a := by
  obtain ⟨_, vz, _, _, _, _, hsz, _, hva, halt, _⟩ := hI
  rw [gzw_readNat_of_vals hsz ⟨_, by gz_schema_field_tac⟩ hva halt] at hav
  cases hav; rfl

theorem gzDirStep_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {c2 : CallContract} {kret : Val → Mem → OSState → Prop}
    {gz : BlockId} {flush : BitVec 32} {m1 m : Mem} {os1 os : OSState} {a : Nat}
    (hI : GzDirInv prog os0 gz flush m1 os1 m os)
    (hav : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a) (ha0 : a ≠ 0)
    (HErr : GzDirErrExit prog os0 c2 kret gz m1 os1) :
    GzDirStep prog os0 c2 kret (GzDirInv prog os0 gz flush m1 os1) gz m os a := by
  obtain ⟨fd, ib, xo, a0, hI, hos1⟩ := hI
  have ha := gzDirInv_availIn hI hav
  subst ha
  intro mA m2 hA hmut2 hag2
  have hI2 := gzDirInvAt_head hI hA hmut2 hag2
  have hI2c := hI2
  obtain ⟨vg, vz, iblk, eblk, hsg, hvfd, hsz, hvn, hva, halt, hib, hle, hibg, hibe, hne, hos, heb, hes, hea, hep,
    hek, hold, hfr⟩ := hI2c
  refine ⟨vg, vz, fd, ib, xo, hsg, hvfd, hsz, hvn, fun pb hpb => ?_⟩
  have hpba : pb.toNat ≤ a := by rw [hpb]; exact Nat.min_le_left _ _
  have hpb1 : 1 ≤ pb.toNat := by rw [hpb]; omega
  refine ⟨gzDirInvAt_writePre hI2 hpba, fun m3 os3 hpo => ?_, fun m3 os3 k hpo hk => ?_⟩
  · -- error path
    have hI3 := gzDirInvAt_errnoOnly hI2 hpo.1
    have hI3c := hI3
    obtain ⟨vg3, _, _, eblk3, hsg3, _, _, _, _, _, _, _, _, _, hne3, hos3, heb3, hes3, hea3, _, _, hold3, _⟩ := hI3c
    obtain ⟨_, _, _, hblk⟩ := hpo.1
    rw [hos] at hblk
    obtain ⟨eblk', ev, heb', hwa⟩ := hblk eblk heb
    rw [heb3] at heb'; cases heb'
    obtain ⟨e, hre⟩ := readVal_errno_of_encoded_w (v := BitVec.ofInt 32 ev.toInt) prog.tags heb3 hes3 hea3
      (fun i hi => by
        rw [hwa.2 i]; simp
        intro hl; rw [encLen32] at hl; omega)
    refine ⟨StructAt.weaken_empty hsg3, e, by rw [heb3]; rfl, hre, fun m4 hm4 => ?_⟩
    have hbl4 : ∀ b, b ≠ gz → m4.blocks b = m3.blocks b := by
      rcases hm4 with ⟨_, rfl⟩ | ⟨_, hmut4, _⟩
      · exact fun _ _ => rfl
      · exact fun b hb => hmut4.2.1 b hb
    refine ⟨by rw [hbl4 _ (Ne.symm hne3), heb3]; rfl, ?_, ?_, fun sb m' os' hsp => ?_⟩
    · rw [readVal_eq_of_blocks_eq prog.tags (hbl4 _ (Ne.symm hne3))]; exact hre
    · intro old ho
      obtain ⟨h1, _, sblk, hsb, hsk⟩ := hold3 old ho
      exact ⟨sblk, by rw [hbl4 old h1]; exact hsb, hsk⟩
    · refine HErr m3 os3 m4 e sb m' os' fd ib xo a hI3 (hpo.1.1.trans hos1) ?_ hsp
      rcases hm4 with ⟨_, rfl⟩ | ⟨_, hmut4, hag⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hmut4, hag⟩
  · -- normal path
    have hk1 : 1 ≤ k := writePost_k_pos rfl hpo (by rw [hpb] at hk; omega) hpb1
    have hI3 := gzDirInvAt_errnoOnly hI2 hpo.1
    have hI3c := hI3
    obtain ⟨_, vz3, iblk3, _, _, _, hsz3, hvn3, hva3, halt3, hib3, hle3, hibg3, _⟩ := hI3c
    refine ⟨vz3, iblk3, hsz3, hva3, hvn3, hib3, by omega, hibg3, fun wb m4 m5 hwb _ hmut4 hs5 hmut5 => ?_⟩
    have hka : k ≤ a := by omega
    have hX := bv32_ofNat_sub_ofInt halt3 hka hwb
    rw [hX] at hs5
    have hv5n : ((vz3.set "avail_in" (.int .u32 (BitVec.ofNat 32 (a - k)))).set "next_in"
        (.ptr ib (Int64.ofNat (xo + k)))) "next_in" = some (.ptr ib (Int64.ofNat (xo + k))) := FieldVals.set_self _ _ _
    have hv5a : ((vz3.set "avail_in" (.int .u32 (BitVec.ofNat 32 (a - k)))).set "next_in"
        (.ptr ib (Int64.ofNat (xo + k)))) "avail_in" = some (.int .u32 (BitVec.ofNat 32 (a - k))) := by
      rw [FieldVals.set_ne _ _ (by decide)]; exact FieldVals.set_self _ _ _
    have hI5 := gzDirInvAt_stores h hI3 hmut4 hs5 hv5n hv5a hmut5 hka
    exact ⟨a - k, ⟨fd, ib, xo + k, a - k, hI5, hpo.1.1.trans hos1⟩,
      gzw_readNat_of_vals hs5 ⟨_, by gz_schema_field_tac⟩ hv5a (by omega), by omega⟩

end Zlib.Proof
