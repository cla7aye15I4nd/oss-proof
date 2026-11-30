import Zlib.Proof.Gzread.Dc.Tail
import Zlib.Proof.Gzread.Dc.InfPre

/-! # `gz_decomp`: field reads at a program point from the step precondition (`Zlib.Proof.GzreadDcReads`)

Discharges the read/`StructAt` parts of `GzdOblA` / `GzdOblB` (`avail_in`, `again`) and of `GzdOblE`
(`junk`, the `z_stream` view, `msg`) from `GzReadStepPre` with allocated buffers. -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_readU32_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {gz : BlockId} {fld : String} {a : Nat} (hf : fld = "avail_in" ∨ fld = "avail_out")
    (hrn : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" fld = some a) :
    readField? prog.tags m (.ptr gz gzdZ) "z_stream_s" fld = some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 := by
  show readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s" fld =
    some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32
  rw [gzd_h136]
  rcases hf with rfl | rfl
  · obtain ⟨h1, h2⟩ := gzd_readField_u32 (zStreamLayoutOK_of_init h) rfl
      (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) rfl hrn
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := gzd_readField_u32 (zStreamLayoutOK_of_init h) rfl
      (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl hrn
    exact ⟨h2, h1⟩

/-- The reads of `GzdOblB` from the step precondition. -/
theorem gzd_readsB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    {sz : Nat} (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ a vals ag, readField? prog.tags m (.ptr gw.gzBid gzdZ) "z_stream_s" "avail_in" =
        some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 ∧
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a ∧
      StructAt prog.tags m gw.gzBid 0 gzStateSchema true vals ∧
      vals "again" = some (.int .i32 (BitVec.ofInt 32 ag)) ∧ -2 ^ 31 ≤ ag ∧ ag < 2 ^ 31 ∧
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "again" = some ag := by
  obtain ⟨_, hinv, hmode, _, _, _⟩ := hstep
  rcases hinv with ⟨_, hgzb, ⟨_, _, _, hpath_f⟩, _, mode, _, size, _, _, again, _, _, _, _, _, _, _,
    r1, _, r3, _, _, r6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnext, _⟩ := c14 ⟨hpos, rfl⟩
  obtain ⟨_, availIn, _, hai, _⟩ := hnext
  obtain ⟨hr, ha⟩ := gzd_readU32_strm h (Or.inl rfl) hai
  obtain ⟨g1, g2, grv⟩ := readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) rfl r6
  have hsat := (gzState_to_structAt_empty h hgzb hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) grv
  exact ⟨availIn, _, again, hr, ha, hai, hsat, FieldVals.set_self _ _ _, g1, g2, r6⟩

end Zlib.Proof.GzreadDc
