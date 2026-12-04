import Zlib.Proof.Gzwrite.Zero.Steps2

/-! # `gz_zero` loop body, part 1: `n = …; if (first) { memset(state->in, 0, n); first = 0; }`
(`Zlib.Proof.GzwriteZeroB1`) -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- After the `first` block: `nb = min(size, skip)` and the bytes `[0, nb)` of `in` initialised. -/
def GzwZ2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (gz : BlockId) (mm : Mem) (osm : OSState)
    (sz : Nat) (ib : BlockId) (s0 : Int) (m : Mem) (os : OSState) (nb : BitVec 32) : Prop :=
  GzwZB prog gEnv m0 os0 gz mm osm sz ib m os ∧
  readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some s0 ∧ 0 ≤ s0 ∧
  nb.toNat = min sz s0.toNat ∧ GzwInInit m ib (min sz s0.toNat)

theorem gzw_bv64_ofInt_nat {x : Nat} (hx : x < 2 ^ 63) : (BitVec.ofInt 64 (x : Int)).toNat = x := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem gzw_zero_H1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {mm : Mem} {osm : OSState} {sz : Nat} {ib : BlockId} {s0 : Int} {m : Mem} {os : OSState}
    {f : BitVec 32}
    (B : GzwZB prog gEnv m0 os0 gz mm osm sz ib m os)
    (hs0 : readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some s0)
    (hbytes : f = 0 → ∀ blk, m.blocks ib = some blk → ∀ s, readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some s →
      ∀ j : Nat, j < sz → (j : Int) < s → ∃ u : UInt8, blk.bytes j = .byte u) :
    ∃ (vals : FieldVals) (sz' s : Nat) (ib' : BlockId),
      StructAt prog.tags m gz 0 gzStateSchema true vals ∧ vals "size" = some (.int .u32 (BitVec.ofNat 32 sz')) ∧
      vals "skip" = some (.int .i64 (BitVec.ofInt 64 (s : Int))) ∧ vals "in" = some (.ptr ib' 0) ∧
      sz' < 2 ^ 32 ∧ s < 2 ^ 63 ∧
      ∀ nb : BitVec 32, nb.toNat = min sz' s →
        (f = 0 → GzwZ2 prog gEnv m0 os0 gz mm osm sz ib s0 m os nb) ∧
        (f ≠ 0 → MemsetPre m os [.ptr ib' 0, .int .i32 (BitVec.ofInt 32 0), .int .u64 (BitVec.ofInt 64 (nb.toNat : Int))] ∧
          ∀ rv' m' os', MemsetPost m os [.ptr ib' 0, .int .i32 (BitVec.ofInt 32 0),
            .int .u64 (BitVec.ofInt 64 (nb.toNat : Int))] rv' m' os' → GzwZ2 prog gEnv m0 os0 gz mm osm sz ib s0 m' os' nb) := by
  have B0 := B
  obtain ⟨⟨hsz, h8, hszM, hin, hfl⟩, W⟩ := B0
  obtain ⟨gw, hg, hinw, hpre⟩ := gzw_wit_pre W
  subst hg
  have inv := hpre.2.1
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨_, _, _, hpath⟩ := inv.2.2.1
  have hS0 := gzState_to_structAt_empty h inv.2.1 hpath
  have h0 : 0 ≤ s0 := gzw_skip_nonneg inv s0 hs0
  obtain ⟨_, hhi, hrk⟩ := readVal_i64_of_readIntField?_schema hok_g rfl
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) rfl hs0
  obtain ⟨hlt, hrs⟩ := readVal_u32_of_readNatField?_schema hok_g rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz
  have hri := readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) hin
  have hS := ((hS0.withField (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hrs).withField
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) hrk).withField
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) hri
  obtain ⟨_, inBlk, hin_m, _, hin_p, hin_sz⟩ := gzw_in_of_field inv hpre.2.2.1 hsz (by omega) hin
  have hgz_ne : gw.gzBid ≠ ib := fun e => gzw_ne_in inv.1 hinw (b := gw.gzBid) (by simp [GzWitness.ownedList]) e
  have hs0n : ((s0.toNat : Nat) : Int) = s0 := Int.toNat_of_nonneg h0
  refine ⟨_, sz, s0.toNat, ib, hS, by simp [FieldVals.set]; try rfl, by simp [FieldVals.set, hs0n]; try rfl, by simp [FieldVals.set],
    hlt, by omega, fun nb hnb => ⟨fun hf => ⟨B, hs0, h0, hnb, fun blk hb j hj => hbytes hf blk hb s0 hs0 j (by omega)
      (by omega)⟩, fun _ => ⟨(MemsetPre.ptr_args (os := os)).mpr ?_, fun rv' m' os' hpo => ?_⟩⟩⟩
  · have hnn : (BitVec.ofInt 64 (nb.toNat : Int)).toNat = nb.toNat := gzw_bv64_ofInt_nat (by have := nb.isLt; omega)
    unfold Libc.validWritableRange; rw [hin_m]
    simp only [hin_p, Mem.inBounds, hnn, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, by show (0 : Int64).toInt.toNat + nb.toNat ≤ inBlk.size; simp; omega⟩
  · obtain ⟨hos, hmut, hinit⟩ := gzw_memset_facts hpo
    subst hos
    have hnn : (BitVec.ofInt 64 (nb.toNat : Int)).toNat = nb.toNat := gzw_bv64_ofInt_nat (by have := nb.isLt; omega)
    have hgzeq : m'.blocks gw.gzBid = m.blocks gw.gzBid := hmut.2.1 _ hgz_ne
    refine ⟨⟨⟨by rw [readNatField?_congr_block prog.tags hgzeq]; exact hsz, h8, hszM,
      by rw [readField?_congr_block prog.tags hgzeq]; exact hin,
      fun fld hm => by rw [readField?_congr_block prog.tags hgzeq]; exact hfl fld hm⟩,
      gzw_wit_step_in W hmut hsz (by omega) hin⟩, by rw [readIntField?_congr_block prog.tags hgzeq]; exact hs0, h0, hnb,
      fun blk hb j hj => ?_⟩
    obtain ⟨blk', hb', hby⟩ := hinit inBlk hin_m
    rw [hb] at hb'; cases hb'
    exact hby j (by rw [hnn]; omega)

end Zlib.Proof
