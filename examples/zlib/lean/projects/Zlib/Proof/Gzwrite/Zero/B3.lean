import Zlib.Proof.Gzwrite.Zero.B1

/-! # `gz_zero` loop body, part 2: `strm->avail_in = n; strm->next_in = state->in;`
(`Zlib.Proof.GzwriteZeroB3`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwZ3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (gz : BlockId) (mm : Mem) (osm : OSState)
    (sz : Nat) (ib : BlockId) (s0 : Int) (m : Mem) (os : OSState) (nb : BitVec 32) : Prop :=
  GzwZ2 prog gEnv m0 os0 gz mm osm sz ib s0 m os nb ∧
  readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some nb.toNat ∧
  readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib 0)

theorem gzw_ofIntCast_u32 (nb : BitVec 32) : Sem.ofIntCast .u32 (valIntNum .u32 nb) = .int .u32 nb := by
  show Val.int .u32 (BitVec.ofInt 32 (nb.toNat : Int)) = Val.int .u32 nb
  congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt nb.isLt

/-- The `gz_state` / `z_stream` cells of a `gz_zero` point. -/
theorem gzw_zb_structs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {mm : Mem} {osm : OSState} {sz : Nat} {ib : BlockId} {m : Mem} {os : OSState}
    (B : GzwZB prog gEnv m0 os0 gz mm osm sz ib m os) :
    StructAt prog.tags m gz 0 gzStateSchema true (FieldVals.empty.set "in" (.ptr ib 0)) ∧
    StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty ∧ gz ≠ ib := by
  obtain ⟨⟨_, _, _, hin, _⟩, W⟩ := B
  obtain ⟨gw, hg, hinw, hpre⟩ := gzw_wit_pre W
  subst hg
  have inv := hpre.2.1
  obtain ⟨_, _, _, hpath⟩ := inv.2.2.1
  have hS0 := gzState_to_structAt_empty h inv.2.1 hpath
  exact ⟨hS0.withField (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) hin),
    gzw_strm_structAt h inv, fun e => gzw_ne_in inv.1 hinw (b := gw.gzBid) (by simp [GzWitness.ownedList]) e⟩

theorem gzw_zero_H3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {mm : Mem} {osm : OSState} {sz : Nat} {ib : BlockId} {s0 : Int} {m : Mem} {os : OSState}
    {nb : BitVec 32}
    (Z : GzwZ2 prog gEnv m0 os0 gz mm osm sz ib s0 m os nb) :
    ∃ (vals vz : FieldVals) (ib' : BlockId),
      StructAt prog.tags m gz 0 gzStateSchema true vals ∧ vals "in" = some (.ptr ib' 0) ∧
      StructAt prog.tags m gz 136 zStreamSchema true vz ∧
      ∀ m1 (v : Val), StructAt prog.tags m1 gz 136 zStreamSchema true (vz.set "avail_in" v) →
        v = Sem.ofIntCast .u32 (valIntNum .u32 nb) → MemMutRange m m1 gz 144 148 →
        ∃ (vals1 vz1 : FieldVals), StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
          vals1 "in" = some (.ptr ib' 0) ∧ StructAt prog.tags m1 gz 136 zStreamSchema true vz1 ∧
          ∀ m2, StructAt prog.tags m2 gz 136 zStreamSchema true (vz1.set "next_in" (.ptr ib' 0)) →
            MemMutRange m1 m2 gz 136 144 → GzwZ3 prog gEnv m0 os0 gz mm osm sz ib s0 m2 os nb := by
  obtain ⟨B, hs0, h0, hnb, hII⟩ := Z
  obtain ⟨hS, hZ, hne⟩ := gzw_zb_structs h B
  refine ⟨_, _, ib, hS, by simp [FieldVals.set], hZ, fun m1 v hs1 hv hmut1 => ?_⟩
  obtain ⟨B1, hG1, _, hZ1, hoth1⟩ := gzw_zb_strm_step h B hmut1 (by decide) (by decide)
  obtain ⟨hS1, hZ1', _⟩ := gzw_zb_structs h B1
  have hav1 : readField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some (.int .u32 nb) := by
    rw [← gzw_ofIntCast_u32, ← hv]
    exact structAt_readField?_eq_i hs1 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
  refine ⟨_, _, hS1, by simp [FieldVals.set], hZ1', fun m2 hs2 hmut2 => ?_⟩
  obtain ⟨B2, hG2, _, hZ2, hoth2⟩ := gzw_zb_strm_step h B1 hmut2 (by decide) (by decide)
  refine ⟨⟨B2, ?_, h0, hnb, fun blk hb => hII blk (by rw [← hoth1 ib (Ne.symm hne), ← hoth2 ib (Ne.symm hne)]; exact hb)⟩,
    ?_, structAt_readField?_eq_i hs2 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])⟩
  · unfold readIntField? at hs0 ⊢
    rw [hG2 "skip" _ (by gz_schema_field_tac) (by decide), hG1 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hs0
  · unfold readNatField?
    rw [hZ2 "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide)), hav1]; rfl

end Zlib.Proof
