import Zlib.Proof.Gzwrite.Zero.B4

/-! # `gz_zero` loop body, part 4: `state->x.pos += n; state->skip -= n;` (`Zlib.Proof.GzwriteZeroB5`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwZ5 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (gz : BlockId) (mm : Mem) (osm : OSState)
    (sz : Nat) (ib : BlockId) (s0 : Int) (m : Mem) (os : OSState) (n r : BitVec 32) : Prop :=
  GzwZB prog gEnv m0 os0 gz mm osm sz ib m os ∧
  readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some (s0 - n.toNat) ∧ (n.toNat : Int) ≤ s0 ∧
  GzwInInit m ib (min sz s0.toNat) ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
  (r.toInt = 0 → n.toNat = min sz s0.toNat ∧
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0 ∧
    readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat (min sz s0.toNat)))) ∧
  (r.toInt = -1 → ∃ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e ∧ e ≠ 0)

theorem gzw_pos_bounds {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153) :
    ∀ s p, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some s →
      readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p → p + s ≤ 2 ^ 63 - 1 ∧ 0 ≤ p := by
  intro s p hs hp
  obtain ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _⟩ := hinv
  rw [hmode] at f1; cases f1
  rw [f10] at hs; cases hs; rw [f13] at hp; cases hp
  exact ⟨b7, b10 rfl⟩

theorem gzw_pos_exists {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∃ p, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p := by
  obtain ⟨_, _, _, _, mode, fd, size_, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, _⟩ := hinv
  exact ⟨xPos, f13⟩

theorem gzw_toInt_ofInt64 {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) : (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzw_i64_inRange {v : Int} (h1 : -2 ^ 63 ≤ v) (h2 : v ≤ 2 ^ 63 - 1) : IntKind.i64.inRange v = true := by
  unfold IntKind.inRange
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by show -(2 ^ 63 : Int) ≤ v; omega, by show v ≤ (2 ^ 63 : Int) - 1; omega⟩

theorem gzw_ofIntCast_i64_add {p0 : Int} {n : Nat} :
    Sem.ofIntCast .i64 (valIntNum .i64 (BitVec.ofInt 64 p0 + BitVec.ofNat 64 n)) = .int .i64 (BitVec.ofInt 64 (p0 + n)) := by
  show Val.int .i64 (BitVec.ofInt 64 (BitVec.ofInt 64 p0 + BitVec.ofNat 64 n).toInt) = _
  rw [BitVec.ofInt_toInt, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]

theorem gzw_ofIntCast_i64_sub {s0 : Int} {n : Nat} :
    Sem.ofIntCast .i64 (valIntNum .i64 (BitVec.ofInt 64 s0 - BitVec.ofNat 64 n)) = .int .i64 (BitVec.ofInt 64 (s0 - n)) := by
  show Val.int .i64 (BitVec.ofInt 64 (BitVec.ofInt 64 s0 - BitVec.ofNat 64 n).toInt) = _
  rw [BitVec.ofInt_toInt, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg,
    BitVec.ofInt_natCast]

theorem gzw_readInt_i64 {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {z : Int}
    (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63)
    (hr : readField? tags m p st fld = some (.int .i64 (BitVec.ofInt 64 z))) : readIntField? tags m p st fld = some z := by
  unfold readIntField?; rw [hr]; show some (BitVec.ofInt 64 z).toInt = some z; rw [gzw_toInt_ofInt64 h1 h2]

theorem gzw_zero_H5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {mm : Mem} {osm : OSState} {sz : Nat} {ib : BlockId} {s0 : Int} {m : Mem} {os : OSState}
    {n r : BitVec 32}
    (Z : GzwZ4 prog gEnv m0 os0 gz mm osm sz ib s0 m os n r) :
    ∃ (vx : FieldVals) (p : BitVec 64),
      StructAt prog.tags m gz 0 gzFileSchema true vx ∧ vx "pos" = some (.int .i64 p) ∧
      IntKind.i64.inRange (p.toInt + n.toNat) = true ∧
      ∀ m1, StructAt prog.tags m1 gz 0 gzFileSchema true
          (vx.set "pos" (Sem.ofIntCast .i64 (valIntNum .i64 (p + BitVec.ofNat 64 n.toNat)))) →
        MemMutRange m m1 gz 16 24 →
        ∃ (vals : FieldVals) (sk : BitVec 64), StructAt prog.tags m1 gz 0 gzStateSchema true vals ∧
          vals "skip" = some (.int .i64 sk) ∧ IntKind.i64.inRange (sk.toInt - n.toNat) = true ∧
          ∀ m2, StructAt prog.tags m2 gz 0 gzStateSchema true
              (vals.set "skip" (Sem.ofIntCast .i64 (valIntNum .i64 (sk - BitVec.ofNat 64 n.toNat)))) →
            MemMutRange m1 m2 gz 112 120 → GzwZ5 prog gEnv m0 os0 gz mm osm sz ib s0 m2 os n r := by
  obtain ⟨B, hs0, h0, hII, hnle, hr, hr0, hr1⟩ := Z
  have B0 := B
  obtain ⟨_, W⟩ := B0
  obtain ⟨gw, hg, hinw, hpre⟩ := gzw_wit_pre W
  subst hg
  obtain ⟨hlib, inv, hmode, hfresh, _, _⟩ := hpre
  obtain ⟨xPos, hp0⟩ := gzw_pos_exists inv
  obtain ⟨hb7, hb10⟩ := gzw_pos_bounds inv hmode s0 xPos hs0 hp0
  have hn32 := n.isLt
  have hnle' : (n.toNat : Int) ≤ s0 := by
    have := Int.ofNat_le.mpr (Nat.le_trans hnle (Nat.min_le_right sz s0.toNat))
    rwa [Int.toNat_of_nonneg h0] at this
  have hne_ib : ib ≠ gw.gzBid := fun e => gzw_ne_in inv.1 hinw (b := gw.gzBid) (by simp [GzWitness.ownedList]) e.symm
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := inv.2.1
  obtain ⟨_, _, _, hpath⟩ := inv.2.2.1
  have hX0 : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned (gzFileLayoutOK_of_init h)
      ⟨gzb, hgzb, hgzk, hgzp, Nat.le_trans (by decide) hgzsz, hgzal⟩
      (fun _ hb => isAligned_8_of_readField?_gz_path h hb hpath)
  obtain ⟨_, _, hrp⟩ := readVal_i64_of_readIntField?_schema (gzFileLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) rfl hp0
  have hX := hX0.withField (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hrp
  have hpI : (BitVec.ofInt 64 xPos).toInt = xPos := gzw_toInt_ofInt64 (by omega) (by omega)
  have hne : gw.gzBid ≠ os.errnoBlk := fun e =>
    (hfresh _ (by simp [GzWitness.ownedList])).2 (e.trans hlib.2.2.errnoBlkEq)
  refine ⟨_, BitVec.ofInt 64 xPos, hX, by simp [FieldVals.set]; try rfl,
    by rw [hpI]; exact gzw_i64_inRange (by omega) (by omega), fun m1 hs1 hmut1 => ?_⟩
  have E1 : OSLocalEffect m m1 os os [(gw.gzBid, 16, 24)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m os _).step_range_mem hmut1 (by rw [hgzb]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have hp1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + n.toNat) := by
    have := structAt_readField?_eq_i hs1 rfl (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (by simp only [FieldVals.set, beq_self_eq_true, ite_true]; exact rfl)
    rw [gzw_ofIntCast_i64_add] at this
    exact gzw_readInt_i64 (by omega) (by omega) this
  have hG1 : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off →
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun fld fd hf h24 => readField?_gz_of_osLocalEffect h E1 hgzb hne id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inl (by dsimp only; omega))
  have hs1' : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some s0 := by
    unfold readIntField? at hs0 ⊢; rw [hG1 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hs0
  obtain ⟨gzb1, hgzb1, hmeta1, _⟩ := hmut1.2.2 gzb hgzb
  have hH1 : HeapRwBlock m1 gw.gzBid 248 8 :=
    ⟨gzb1, hgzb1, hmeta1.2.2.2.1.trans hgzk, hmeta1.2.2.1.trans hgzp, by rw [hmeta1.1]; exact hgzsz,
      by rw [hmeta1.2.1]; exact hgzal⟩
  have hS1 := gzState_to_structAt_empty h hH1 (by rw [hG1 "path" _ (by gz_schema_field_tac) (by decide)]; exact hpath)
  obtain ⟨hlo, hhi, hrk⟩ := readVal_i64_of_readIntField?_schema (gzStateLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) rfl hs1'
  have hS1' := hS1.withField (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) hrk
  have hsI : (BitVec.ofInt 64 s0).toInt = s0 := gzw_toInt_ofInt64 hlo hhi
  refine ⟨_, BitVec.ofInt 64 s0, hS1', by simp [FieldVals.set]; try rfl,
    by rw [hsI]; exact gzw_i64_inRange (by omega) (by omega), fun m2 hs2 hmut2 => ?_⟩
  have hsk2 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some (s0 - n.toNat) := by
    have := structAt_readField?_eq_i hs2 rfl (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
      (by simp only [FieldVals.set, beq_self_eq_true, ite_true]; exact rfl)
    rw [gzw_ofIntCast_i64_sub] at this
    exact gzw_readInt_i64 (by omega) (by omega) this
  have E2 : OSLocalEffect m1 m2 os os [(gw.gzBid, 112, 120)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m1 os _).step_range_mem hmut2 (by rw [hgzb1]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have hp2 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + n.toNat) := by
    unfold readIntField? at hp1 ⊢
    rw [(gzw_readField_x_of_eff h E2 hgzb1 hne).2 (fun r hr _ => by
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)]
    exact hp1
  obtain ⟨B2, hG2, hZ2, hoth2⟩ := gzw_zb_posskip_step h B hmut1 hmut2 hs0 hp0 hsk2 hp2 hnle'
  refine ⟨B2, hsk2, hnle', fun blk hb => hII blk (by rw [← hoth2 ib hne_ib]; exact hb), hr, fun h0' => ?_,
    fun h1' => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hr0 h0'
    refine ⟨e1, ?_, by rw [hZ2 "next_in" _ (by gz_schema_field_tac)]; exact e3⟩
    unfold readNatField? at e2 ⊢; rw [hZ2 "avail_in" _ (by gz_schema_field_tac)]; exact e2
  · obtain ⟨e, he, hne0⟩ := hr1 h1'
    refine ⟨e, ?_, hne0⟩
    unfold readIntField? at he ⊢; rw [hG2 "err" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact he

end Zlib.Proof
