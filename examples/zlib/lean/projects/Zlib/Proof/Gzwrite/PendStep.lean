import Zlib.Proof.Gzwrite.PendInv

/-! # `GzPendPt` / `GzPendHead` / `GzPendStep` from the pending-output invariant (`Zlib.Proof.GzwritePendStep`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- The `Z_ERRNO` exit of the pending-output loop. -/
def GzPendErrExit (prog : Prog) (os0 : OSState) (c2 : CallContract) (kret : Val → Mem → OSState → Prop)
    (gz : BlockId) (mS : Mem) (osS : OSState) : Prop :=
  ∀ m3 os3 m4 (e : BitVec 32) sb m' os' fd ob o1 o2, GzPendInvAt prog os0 gz mS m3 os3 fd ob o1 o2 → os3 = osS →
    (m4 = m3 ∨ (MemMutRange m3 m4 gz 76 80 ∧ readIntField? prog.tags m4 (.ptr gz 0) "gz_state" "again" = some 1)) →
    StrerrorPost m4 os3 [.int .i32 e] (.ptr sb 0) m' os' →
    c2.pre m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
    ∀ rv2 m'' os'', c2.post m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
      kret (.int .i32 (BitVec.ofInt 32 (-1))) m'' os''

theorem gzPendPt_of_invAt {prog : Prog} {os0 : OSState} {gz : BlockId} {mS m : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ob : BlockId} {o1 o2 : Nat} (hI : GzPendInvAt prog os0 gz mS m os fd ob o1 o2) :
    GzPendPt prog.tags m gz o1 o2 := by
  obtain ⟨_, vz, vx, _, _, oblk, _, _, _, _, _, hsz, hvn, _, _, hsx, hvx, h21, hob, hle, _⟩ := hI
  exact ⟨vz, vx, ob, oblk, hsz, hvn, hsx, hvx, hob, hle, by omega⟩

theorem gzPendHead_of_invAt {prog : Prog} {os0 : OSState} {gz : BlockId} {mS m : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ob : BlockId} {o1 o2 : Nat} (hI : GzPendInvAt prog os0 gz mS m os fd ob o1 o2) :
    GzPendHead prog os0 gz m o1 o2 := by
  obtain ⟨vg, vz, vx, _, _, oblk, eblk, hsg, _, _, _, hsz, hvn, _, _, hsx, hvx, h21, hob, hle, hobg, hobe,
    hne, _, heb, hes, hea, hep, _⟩ := hI
  exact ⟨StructAt.weaken_empty hsg, hne, ⟨eblk, heb, hes, hea, hep⟩, vz, vx, ob, oblk, hsz, hvn, hsx, hvx, hob, hle,
    by omega, hobg, hobe⟩

theorem gzw_int64_ofNat_inj_lt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : Int64.ofNat a = Int64.ofNat b) :
    a = b := by
  have h1 := int64_ofNat_toInt_of_lt ha
  have h2 := int64_ofNat_toInt_of_lt hb
  rw [h] at h1; omega

theorem gzPend_vals_unique {tags : TypeEnv} {m : Mem} {gz : BlockId} {schema : StructSchema} {st fld : String}
    {off : Int64} {fd : FieldDesc} {v1 v2 : FieldVals} {b1 b2 : BlockId} {x1 x2 : Int64}
    (hty : schema.ty = .structTy st) (hf : schema.field? fld = some fd)
    (h1 : StructAt tags m gz off schema true v1) (hv1 : v1 fld = some (.ptr b1 x1))
    (h2 : StructAt tags m gz off schema true v2) (hv2 : v2 fld = some (.ptr b2 x2)) : b1 = b2 ∧ x1 = x2 := by
  have r1 := structAt_readField?_eq_i h1 hty hf hv1
  have r2 := structAt_readField?_eq_i h2 hty hf hv2
  rw [r1] at r2
  cases r2; exact ⟨rfl, rfl⟩

theorem gzPendStep_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {c2 : CallContract} {kret : Val → Mem → OSState → Prop}
    {gz : BlockId} {flush : BitVec 32} {mS m : Mem} {osS os : OSState}
    {fd : BitVec IntKind.i32.bits} {ob : BlockId} {o1 o2 : Nat}
    (hI : GzPendInvAt prog os0 gz mS m os fd ob o1 o2) (hosS : os = osS) (hlt : o2 < o1)
    (HErr : GzPendErrExit prog os0 c2 kret gz mS osS) :
    GzPendStep prog os0 c2 kret (GzPendInv prog os0 gz flush mS osS) gz m os ob o1 o2 := by
  intro m2 ⟨mA, hA, hmut2⟩ hag
  have hI2 := gzPendInvAt_head hI hA hmut2 hag
  have hI2c := hI2
  obtain ⟨vg, vz, vx, w, ao, oblk, eblk, hsg, hvfd, _, _, _, _, _, _, hsx, hvx, h21, hob, hle, _, _,
    _, hos, heb, hes, _, hep, hek, _, _⟩ := hI2c
  refine ⟨vg, vx, fd, hsg, hvfd, hsx, hvx, fun pb hpb => ?_⟩
  have hpba : pb.toNat ≤ o1 - o2 := by rw [hpb]; exact Nat.min_le_left _ _
  have hpb1 : 1 ≤ pb.toNat := by rw [hpb]; omega
  refine ⟨?_, fun m3 os3 hpo => ?_, fun m3 os3 k hpo hk => ?_⟩
  · have hxo := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega : o2 ≤ oblk.size) (block_size_lt_2_63 oblk))
    have hc : (BitVec.ofInt 64 (pb.toNat : Int)).toNat = pb.toNat := by
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := pb.isLt; omega)
    refine ⟨⟨eblk, by rw [hos]; exact heb, hep, hek, by omega⟩, fd, ob, Int64.ofNat o2, _, rfl, ?_⟩
    refine validReadableRange_iff.mpr ⟨oblk, hob, inBounds_iff.mpr ⟨by omega, ?_⟩⟩
    rw [hc, hxo]; simp only [Int.toNat_natCast]; omega
  · have hI3 := gzPendInvAt_errnoOnly hI2 hpo.1
    have hI3c := hI3
    obtain ⟨vg3, _, _, _, _, _, eblk3, hsg3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne3, _, heb3, hes3, hea3,
      _, _, hold3, _⟩ := hI3c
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
    · refine HErr m3 os3 m4 e sb m' os' fd ob o1 o2 hI3 (hpo.1.1.trans hosS) ?_ hsp
      rcases hm4 with ⟨_, rfl⟩ | ⟨_, hmut4, hag⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hmut4, hag⟩
  · have hk1 : 1 ≤ k := writePost_k_pos rfl hpo (by rw [hpb] at hk; omega) hpb1
    have hI3 := gzPendInvAt_errnoOnly hI2 hpo.1
    have hI3c := hI3
    obtain ⟨_, _, vx3, _, _, oblk3, _, _, _, _, _, _, _, _, _, hsx3, hvx3, _, hob3, hle3, _⟩ := hI3c
    refine ⟨vx3, oblk3, hsx3, hvx3, hob3, by omega, fun m5 hs5 hmut5 => ?_⟩
    have hI5 := gzPendInvAt_store h hI3 hs5 (FieldVals.set_self _ _ _) hmut5 (by omega)
    exact ⟨o1, o2 + k, ⟨fd, ob, o1, o2 + k, hI5, hpo.1.1.trans hosS⟩, gzPendPt_of_invAt hI5, by omega⟩

end Zlib.Proof
