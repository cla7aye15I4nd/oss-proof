import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc15

/-! # `gzungetc`: the final path `x.have++; x.next--;` + the store suffix (`Zlib.Proof.GzreadPubUngetc16`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

abbrev gzrpUFinal : List AnnStmt :=
  .expr (.incDec .postInc (((CExpr.var "state").arrow "x").member "have")) ::
  .expr (.incDec .postDec (((CExpr.var "state").arrow "x").member "next")) :: gzrpUSuffix

/-- The read-buffer facts of the invariant for a non-empty buffer. -/
theorem gzrp_next_of_inv {tP cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz xh : Nat}
    (h : GzStateInvBase tP true cI tags gEnv m gw)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hhv : readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xh) (hx0 : xh ≠ 0) :
    ∃ ob xOff blk, gw.out? = some ob ∧
      readField? tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)) ∧
      readField? tags m (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0) ∧
      xOff + xh ≤ 2 * sz ∧ m.blocks ob = some blk ∧ 2 * sz ≤ blk.size ∧
      ∀ j < xh, ∃ u : UInt8, blk.bytes (xOff + j) = .byte u := by
  rcases h with ⟨_, _, _, _, hrest⟩
  rcases hrest with ⟨mode, fd, size, want, direct, again, past, level, strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hszF] at f3; cases f3
  rw [hmodeF] at f1; cases f1
  rw [hhv] at f12; cases f12
  obtain ⟨_, inBid, outBid, _, _, outBlk, _, hout', _, _, _, _, _, _, _, hob, _, _, hosz, _, houf, _, _, _, _, _,
    hcx⟩ := hread ⟨hpos, rfl⟩
  obtain ⟨_, hcx2⟩ := hcx rfl
  rcases hcx2 with h0 | ⟨xOff, hnx, hxr, hby⟩
  · exact absurd h0 hx0
  exact ⟨outBid, xOff, outBlk, hout', hnx, houf, hxr, hob, hosz, hby⟩

theorem gzrp_toInt64 {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) : (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hm : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [hm]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzrp_u32_inc (xh : Nat) :
    BitVec.ofNat 32 xh + BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt = BitVec.ofNat 32 (xh + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem gzrp_ungetc_finalPath {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {cb : BitVec 32} {k : ContPost} {m1 : Mem} {os1 : OSState}
    {gw1 : GzWitness}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hk : k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os
      [.int .i32 cb, .ptr gw.gzBid 0]).onReturn)
    {sz xh xOff : Nat} {ob : BlockId} {blk : Block}
    (hszF : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz) (hsz0 : 0 < sz)
    (hout : gw1.out? = some ob)
    (hhv : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh) (hlt : xh + 1 ≤ 2 * sz)
    (hnx : readField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat xOff)))
    (hx1 : 1 ≤ xOff) (hxr : xOff + xh ≤ 2 * sz)
    (hobb : m1.blocks ob = some blk) (hosz : 2 * sz ≤ blk.size)
    (hby : ∀ j < xh, ∃ u : UInt8, blk.bytes (xOff + j) = .byte u)
    (hsk : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw1.gzBid (.int .i32 cb), stack := [], mem := m1, os := os1 } gzrpUFinal := by
  have hinv1 := St.2.2.1
  have hnd := hinv1.1
  have hok_x := gzFileLayoutOK_of_init h
  obtain ⟨hblk1, hpath1, _, _, _⟩ := gzrp_ungetc_fields hinv1
  have hsat0 := gzState_to_structAt_empty h hblk1 hpath1
  have hgo : gw1.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hog : ob ≠ gw1.gzBid := fun e => hgo e.symm
  have hsz31 : sz < 2 ^ 31 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f3, f4, _, _, _, _, _, _, _, _, _, _, _,
      b3, b4, b5, _⟩ := hinv1
    rw [hszF] at f3; cases f3
    rcases b5 with h0 | h0 <;> omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xh0, xP0, _, _, _, _, _, _, _, _, _, _, _, f12, f13,
    _, _, _, _, _, _, _, b8, _⟩ := hinv1
  rw [hhv] at f12; cases f12
  obtain ⟨hPlo, hPhi, hprv⟩ := readVal_i64_of_readIntField?_schema hok_x rfl
    (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) rfl f13
  have hPbv : (BitVec.ofInt IntKind.i64.bits xP0).toInt = xP0 := gzrp_toInt64 hPlo hPhi
  have hh32 : xh + 1 < 2 ^ 32 := by omega
  have hsx1 := (((by simpa using gzState_x_member hsat0 hok_x :
      StructAt prog.tags m1 gw1.gzBid 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhv).2).withField
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (readVal_of_readField?_schema hok_x rfl (by gz_schema_field_tac) hnx)).withField
    (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hprv
  -- x.have++;
  unfold gzrpUFinal
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrp_incDec_gzFile (op := .postInc) h rfl (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) hsx1
    (oldV := .int .u32 (BitVec.ofNat IntKind.u32.bits xh)) (by simp) (by decide)
    (newV := .int .u32 (BitVec.ofNat 32 (xh + 1))) (rt := .int .u32)
    (fun hq => by
      dsimp only
      refine gzrp_vcBinary_u32_add_i32 ?_
      erw [gzrp_u32_inc xh]; exact hq)
    (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩) (fun mA _ hsxA hmA => ?_)
  try dsimp only
  have hobA : mA.blocks ob = some blk := (hmA.2.1 ob hog).trans hobb
  -- x.next--;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrp_incDec_gzFile (op := .postDec) h rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hsxA
    (oldV := .ptr ob (Int64.ofNat xOff)) (by simp) (by decide)
    (newV := .ptr ob (Int64.ofNat (xOff - 1))) (rt := .ptr (.int .u8))
    (fun hq => by
      dsimp only
      exact gzrp_vcBinary_ptr_add_m1 hobA hx1 (by omega) hq)
    (vst_ptr (ty := .ptr (.int .u8)) _ _) (fun mB _ hsxB hmB => ?_)
  try dsimp only
  have hmAB : MemMutRange m1 mB gw1.gzBid 0 16 :=
    (hmA.widen (lo' := 0) (hi' := 16) (by decide) (by decide)).trans (hmB.widen (by decide) (by decide))
  refine gzrp_ungetc_suffix h hgw hmode St hk hszF hsz0 hout (h' := xh + 1) (o := xOff - 1) (Pbv := BitVec.ofInt IntKind.i64.bits xP0)
    (by simpa using hhv) (by omega) (by erw [hPbv]; exact f13) (fun blk' hb' j hj => ?_) (by omega) hmAB hsxB
    (by simp) (by simp) hh32 (by simp) hsk
  rw [hobb] at hb'; cases hb'
  obtain ⟨u, hu⟩ := hby j (by omega)
  exact ⟨u, by rw [show xOff - 1 + 1 + j = xOff + j by omega]; exact hu⟩

end Zlib.Proof.GzreadPub
