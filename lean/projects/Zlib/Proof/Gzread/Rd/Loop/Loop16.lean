import Zlib.Proof.Gzread.Rd.Loop.Loop15

/-! # `gz_read` loop: state fields at a loop head and the `eof && avail_in == 0` test on the `gz_read`
registers (`Zlib.Proof.GzreadRdLoop16`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `size`, `how`, `eof`, `strm.avail_in` of a `GZ_READ` state. -/
theorem gzrd_readFields {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    ∃ size how eof a,
      readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some size ∧
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "how" = some how ∧
      readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some eof ∧
      readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a ∧
      size < 2 ^ 31 ∧ (size = 0 → how = 0) ∧ (0 < size → how = 0 ∨ how = 1 ∨ how = 2) ∧
      (how = 1 → a = 0) := by
  obtain ⟨eof0, a, he0, ha⟩ := gzrd_eofAvail hinv hmd
  rcases hinv with ⟨_, _, _, _, mode, _, size, want, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, b4, b5, _, _, _, _, _, hmr, _⟩
  rw [hmd] at f1; cases f1
  obtain ⟨_, how, _, eof, _, hhow, _, he, _, _, hs0, hsp, h1, _⟩ := hmr rfl
  refine ⟨size, how, eof, a, f3, hhow, he, ha, by rcases b5 with h | h <;> omega, hs0, hsp, fun hh => ?_⟩
  have := h1 hh; rw [ha] at this; exact Option.some.inj this

/-- `state->eof && state->strm.avail_in == 0` on any register file holding `state`. -/
theorem gzrd_eofCondR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {R : RegEnv} {stk : Env} {m : Mem} {os : OSState} {gz : BlockId} {eof : Int} {a : Nat}
    {pv : Val} {P Q : SymState → Prop}
    (hR : R.lookup "state" = some (.ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (he : readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some eof)
    (ha : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (HP : eof ≠ 0 → a = 0 → P { regs := R, stack := stk, mem := m, os := os })
    (HQ : (eof = 0 ∨ a ≠ 0) → Q { regs := R, stack := stk, mem := m, os := os }) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := R, stack := stk, mem := m, os := os } [] []
      gzrdSkipEofCond (fun vc _ s3 _ _ => vcBranch vc (P s3) (Q s3)) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hok_z := zStreamLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl he
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  have hsat := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) herv
  rw [vcExprR_logAnd_mk]
  refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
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
    refine vcExprR_member_arrow_strm_avail_in h hR (by decide) hsz1 (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) ha32 (by decide) rfl ?_
    by_cases ha0 : a = 0
    · subst ha0
      exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (HP h0 rfl))
    · have hcmp : Sem.cmpOrd .eq (a : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, ha0]
      rw [hcmp]
      exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HQ (Or.inr ha0)))

end Zlib.Proof.GzreadRd
