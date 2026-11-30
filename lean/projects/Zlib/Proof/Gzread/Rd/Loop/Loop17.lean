import Zlib.Proof.Gzread.Rd.Loop.Loop16
import Zlib.Proof.Gzread.Look.VC.VC23

/-! # `gz_read` loop: the five-way dispatch `gzrdS5` reduced to one obligation per arm
(`Zlib.Proof.GzreadRdLoop17`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_shl1_toNat {w : Nat} (h : w < 2 ^ 31) : ((BitVec.ofNat 32 w) <<< (1 : Nat)).toNat = 2 * w := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- `x.have = 0` and not `eof ∧ avail_in = 0`. -/
abbrev GzrdNoData (tags : TypeEnv) (m : Mem) (gz : BlockId) : Prop :=
  readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some 0 ∧
  ¬ (readIntField? tags m (.ptr gz 0) "gz_state" "eof" ≠ some 0 ∧
    readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0)

/-- Facts of the `COPY` / `GZIP` arms: `how`, and `n ≥ 2 * size > 0`. -/
abbrev GzrdBigArm (tags : TypeEnv) (m : Mem) (gz : BlockId) (how : Int) (r : BitVec 32) : Prop :=
  GzrdNoData tags m gz ∧ readIntField? tags m (.ptr gz 0) "gz_state" "how" = some how ∧
  ∃ sz, readNatField? tags m (.ptr gz 0) "gz_state" "size" = some sz ∧ 0 < sz ∧ 2 * sz ≤ r.toNat

theorem gzrd_read_s5 {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (HC : GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => ∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0 ∧
        r.toNat ≠ 0) (gzrdCopyArm :: gzrdAcct))
    (HE : GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 _ => readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0 ∧
        (∃ e, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gz_state" "eof" = some e ∧ e ≠ 0) ∧
        readNatField? prog.tags mR (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some 0) (gzrdEofArm :: gzrdAcct))
    (HF : GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 _ => GzrdNoData prog.tags mR gw1.gzBid) (gzrdFetchArm :: gzrdAcct))
    (HL : GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 1 r) (gzrdLoadArm :: gzrdAcct))
    (HD : GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 2 r) (gzrdDecompArm :: gzrdAcct)) :
    GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => r = 0 → readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0)
      (gzrdS5 :: gzrdAcct) := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut hrR hle hpos hgz hP
  have A : ∀ {P : Mem → GzWitness → BitVec 32 → Prop} {arm : AnnStmt},
      GzrdArmObl strict prog contracts gEnv m0 os0 P (arm :: gzrdAcct) → P mR gw1 r →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy _
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := mR, os := os1 } (arm :: gzrdAcct) :=
    fun H hp => H m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut hrR hle
      hpos hgz hp
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_some_mk]
  have hinv := hHR.1.2.1
  have hmd := hHR.1.2.2.1
  obtain ⟨xh, hxh, hlt, hsx⟩ := gzrd_haveStruct h hinv
  have hsx' := hsx; rw [hgz] at hsx'
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx' (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases hx0 : xh = 0
  · subst hx0
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtGen_ifStmt_some_mk]
    obtain ⟨size, how, eof, a, hsz, hhow, he, ha, hszlt, hs0, hsp, h1⟩ := gzrd_readFields hinv hmd
    obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩ := hinv
    have hgz_blk' := hgz_blk; have hpath' := hpath_f; have he' := he; have ha' := ha
    rw [hgz] at hgz_blk' hpath' he' ha'
    refine gzrd_eofCondR h rfl hgz_blk' hpath' he' ha' (fun hne ha0 => ?_) (fun hq => ?_)
    · subst ha0
      have := A HE ⟨hxh, ⟨eof, he, hne⟩, ha⟩
      rw [vcStmtListGen_cons_mk] at this; exact this
    have hND : GzrdNoData prog.tags mR gw1.gzBid := ⟨hxh, by
      rintro ⟨h1', h2'⟩
      rcases hq with rfl | hq
      · exact h1' he
      · rw [ha] at h2'; exact hq (Option.some.inj h2')⟩
    have AF := A HF hND
    rw [vcStmtListGen_cons_mk] at AF
    rw [vcStmtGen_ifStmt_some_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
    have hok_g := gzStateLayoutOK_of_init h
    obtain ⟨_, _, hhrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hhow
    obtain ⟨_, hsrv⟩ := readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz
    rw [hgz] at hhrv hsrv
    have hsat := ((gzState_to_structAt_empty h hgz_blk' hpath').withField
        (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) hhrv).withField
        (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hsrv
    have hhi : (BitVec.ofInt 32 how).toInt = how := by
      have hb := hHR.1.2.1
      rw [BitVec.toInt_ofInt]
      rcases Nat.eq_zero_or_pos size with hz | hz
      · rw [hs0 hz]; rfl
      · rcases hsp hz with e | e | e <;> rw [e] <;> rfl
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_eq ?_
    rw [hhi, show (BitVec.ofInt 32 (Int.ofNat 0)).toInt = 0 by decide]
    by_cases hh0 : how = 0
    · simp only [show decide (how = 0) = true from decide_eq_true hh0, ↓reduceIte]
      exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) AF)
    simp only [show decide (how = 0) = false from decide_eq_false hh0, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcExprR_binary_mk]
    refine gzrd_nRead rfl (let ⟨blk, hb, _⟩ := hHR.2.2.2.2.2.2.2.2.2.2.2.2.1; ⟨blk, hb⟩) hrR ?_
    rw [vcExprR_paren_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay]
    rw [show Sem.ofIntCast .i32 (Int.ofNat 1) = .int .i32 (BitVec.ofInt IntKind.i32.bits 1) from rfl]; erw [gzLook_vcBinary_shl_u32]
    refine ⟨by decide, ?_⟩
    rw [show (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)).toNat = 1 from by decide]
    refine vcBinary_u32_u32_lt_look rfl rfl ?_
    erw [gzrd_shl1_toNat hszlt]
    have hpos0 : 0 < size := Nat.pos_of_ne_zero (fun hz => hh0 (hs0 hz))
    by_cases hlt2 : r.toNat < 2 * size
    · rw [show Sem.cmpOrd .lt (r.toNat : Int) ((2 * size : Nat) : Int) = true by simp [Sem.cmpOrd]; omega]
      exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) AF)
    rw [show Sem.cmpOrd .lt (r.toNat : Int) ((2 * size : Nat) : Int) = false by simp [Sem.cmpOrd]; omega]
    refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
    rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_eq ?_
    rw [hhi, show (BitVec.ofInt 32 (Int.ofNat 1)).toInt = 1 by decide]
    have hsz2 : ∃ sz, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz ∧
        2 * sz ≤ r.toNat := ⟨size, hsz, hpos0, by omega⟩
    by_cases hh1 : how = 1
    · simp only [show decide (how = 1) = true from decide_eq_true hh1, ↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) ?_
      subst hh1
      have := A HL ⟨hND, hhow, hsz2⟩; rw [vcStmtListGen_cons_mk] at this; exact this
    · simp only [show decide (how = 1) = false from decide_eq_false hh1, Bool.false_eq_true, ↓reduceIte]
      refine vcBranch_int_eq_zero rfl ?_
      have hh2 : how = 2 := by
        rcases hsp hpos0 with e | e | e
        · exact absurd e hh0
        · exact absurd e hh1
        · exact e
      subst hh2
      have := A HD ⟨hND, hhow, hsz2⟩; rw [vcStmtListGen_cons_mk] at this; exact this
  · have hne : BitVec.ofNat 32 xh ≠ 0 := fun hz => hx0 (by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simpa using this)
    refine vcBranch_int_ne_zero hne ?_
    have hr0 : r.toNat ≠ 0 := fun h0 => by
      have := hP (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)); rw [hxh] at this; exact hx0 (Option.some.inj this)
    have := A HC ⟨xh, hxh, hx0, hr0⟩; rw [vcStmtListGen_cons_mk] at this; exact this

end Zlib.Proof.GzreadRd
