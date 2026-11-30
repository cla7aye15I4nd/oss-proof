import Zlib.Proof.Gzread.Rd.Skip.VC3

/-! # `gz_skip`: the `eof && avail_in == 0` condition and one loop iteration (`Zlib.Proof.GzreadRdSkipVC4`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `eof` and `strm.avail_in` exist in a `GZ_READ` state. -/
theorem gzrd_eofAvail {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    ∃ eof a, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some eof ∧
      readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmr, _, hsz0, hread, _⟩
  rw [hmd] at f1; cases f1
  obtain ⟨_, _, _, eof, _, _, _, he, _⟩ := hmr rfl
  rcases Nat.eq_zero_or_pos size with h0 | hpos
  · subst h0
    exact ⟨eof, 0, he, (hsz0 rfl).2.2.2.2.2.1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, a, _, ha, _⟩, _⟩ :=
      hread ⟨hpos, rfl⟩
    exact ⟨eof, a, he, ha⟩

/-- `state->eof && state->strm.avail_in == 0` (pure). -/
theorem gzrd_eofCond {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId} {eof : Int} {a : Nat} {pv : Val}
    {P Q : SymState → Prop}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (he : readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some eof)
    (ha : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (HP : eof ≠ 0 → a = 0 → P { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os })
    (HQ : (eof = 0 ∨ a ≠ 0) → Q { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os }) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os } [] []
      gzrdSkipEofCond (fun vc _ s3 _ _ => vcBranch vc (P s3) (Q s3)) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hok_z := zStreamLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl he
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  have hsat := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) herv
  rw [vcExprR_logAnd_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases h0 : eof = 0
  · subst h0
    exact vcBranch_int_eq_zero (by decide) (vcBranch_int_eq_zero rfl (HQ (Or.inl rfl)))
  · have hne : BitVec.ofInt IntKind.i32.bits eof ≠ 0 := fun hz => h0 (by
      have := congrArg BitVec.toInt hz
      change (BitVec.ofInt 32 eof).toInt = (0 : BitVec 32).toInt at this
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this)
    refine vcBranch_int_ne_zero hne ?_
    have hsz1 : StructAt prog.tags m gz 136 zStreamSchema true (FieldVals.empty.set "avail_in" (.int .u32 (BitVec.ofNat 32 a))) :=
      (by simpa using gzState_strm_member hsat0 hok_z : StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty).withField
        (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl ha).2
    have ha32 : a < 2 ^ 32 := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl ha
    rw [vcExprR_binary_mk]
    refine vcExprR_member_arrow_strm_avail_in h rfl (by decide) hsz1 (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) ha32 (by decide) rfl ?_
    by_cases ha0 : a = 0
    · subst ha0
      exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (HP h0 rfl))
    · have hcmp : Sem.cmpOrd .eq (a : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, ha0]
      rw [hcmp]
      exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HQ (Or.inr ha0)))

end Zlib.Proof.GzreadRd
