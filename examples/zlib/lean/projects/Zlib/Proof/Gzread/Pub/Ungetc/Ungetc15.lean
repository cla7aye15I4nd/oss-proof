import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc14
import Zlib.Proof.Gzread.Pub.Rest

/-! # `gzungetc`: the store suffix `x.next[0] = c; x.pos--; past = 0; return c;`
(`Zlib.Proof.GzreadPubUngetc15`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

abbrev gzrpUSuffix : List AnnStmt :=
  [.expr gzrpUStoreC,
   .expr (.incDec .postDec (((CExpr.var "state").arrow "x").member "pos")),
   .expr (.assign .eq ((CExpr.var "state").arrow "past") (CExpr.lit 0)),
   .returnStmt (some (CExpr.var "c"))]

theorem gzrp_i64_dec_inRange {x : Int} (h1 : -(2 ^ 63) + 1 ≤ x) (h2 : x < 2 ^ 63) :
    IntKind.i64.inRange (x + -1) = true := by
  have e1 : IntKind.i64.minVal = -(2 ^ 63) := by decide
  have e2 : IntKind.i64.maxVal = 2 ^ 63 - 1 := by decide
  unfold IntKind.inRange
  rw [e1, e2]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem gzrp_i64_toInt_dec {P : BitVec 64} (h1 : -(2 ^ 63) + 1 ≤ P.toInt) :
    (P + BitVec.ofInt 64 (-1)).toInt = P.toInt - 1 := by
  rw [BitVec.toInt_add, BitVec.toInt_ofInt]
  have e2 : ((-1 : Int)).bmod (2 ^ 64) = -1 := by decide
  rw [e2]
  have h2 : P.toInt < 2 ^ 63 := BitVec.toInt_lt
  have hm : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [hm]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzrp_dec_bound {P : Int} {n : Nat} (hb : 0 ≤ P + (n : Int)) (hn : n < 2 ^ 32) : -(2 ^ 63) + 1 ≤ P := by
  omega

theorem gzrp_ungetc_suffix {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {cb : BitVec 32} {k : ContPost} {m1 : Mem} {os1 : OSState}
    {gw1 : GzWitness}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hk : k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os
      [.int .i32 cb, .ptr gw.gzBid 0]).onReturn)
    {sz h' o : Nat} {ob : BlockId} {Pbv : BitVec 64} {m2 : Mem} {vals : FieldVals}
    (hszF : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz) (hsz0 : 0 < sz)
    (hout : gw1.out? = some ob)
    (hhave1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some (h' - 1)) (hh1 : 1 ≤ h')
    (hpos1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some Pbv.toInt)
    (hbytes : ∀ blk, m1.blocks ob = some blk → ∀ j, j + 1 < h' → ∃ u' : UInt8, blk.bytes (o + 1 + j) = .byte u')
    (hr : o + h' ≤ 2 * sz)
    (hm12 : MemMutRange m1 m2 gw1.gzBid 0 16)
    (hsx2 : StructAt prog.tags m2 gw1.gzBid 0 gzFileSchema true vals)
    (hvn : vals "next" = some (.ptr ob (Int64.ofNat o)))
    (hvh : vals "have" = some (.int .u32 (BitVec.ofNat 32 h'))) (hh32 : h' < 2 ^ 32)
    (hvp : vals "pos" = some (.int .i64 Pbv))
    (hsk : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw1.gzBid (.int .i32 cb), stack := [], mem := m2, os := os1 } gzrpUSuffix := by
  have hinv1 := St.2.2.1
  have hnd := hinv1.1
  have hmode1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 := St.1.2.2.1
  obtain ⟨hblk1, hpath1, _, _, _⟩ := gzrp_ungetc_fields hinv1
  have hsat1 := gzState_to_structAt_empty h hblk1 hpath1
  have hsat2 := hsat1.of_memMut_field hm12 (fld := "x") (by gz_schema_field_tac) (by decide) (by decide)
  have hgo : gw1.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hog : ob ≠ gw1.gzBid := fun e => hgo e.symm
  have hobmem : ob ∈ gw1.ownedList := by simp [GzWitness.ownedList, hout]
  obtain ⟨obk, hobk, _, hobp⟩ := hinv1.owned_heap _ hobmem
  obtain ⟨obk', hobk', hosz⟩ := gzrp_out_blk hinv1 hszF hsz0 hmode1 hout
  rw [hobk] at hobk'; cases hobk'
  have hob2 : m2.blocks ob = some obk := (hm12.2.1 ob hog).trans hobk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xh0, xP0, _, _, _, _, _, _, _, _, _, _, _, f12, f13,
    _, _, _, _, _, _, _, b8, _⟩ := hinv1
  rw [hhave1] at f12; cases f12
  rw [hpos1] at f13; cases f13
  have hPlo := BitVec.le_toInt Pbv
  have hPhi := BitVec.toInt_lt (x := Pbv)
  have hPdec : -(2 ^ 63) + 1 ≤ Pbv.toInt := gzrp_dec_bound b8 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hh32)
  have hPhi' : Pbv.toInt < 2 ^ 63 := hPhi
  -- x.next[0] = (unsigned char)c;
  unfold gzrpUSuffix
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrp_store_next0 h hsx2 hvn hob2 hobp (by omega) (fun u m3 _ hw23 => ?_)
  try dsimp only
  have hb3 : m3.blocks gw1.gzBid = m2.blocks gw1.gzBid :=
    writeBytes_blocks_ne (writeVal_int_writeBytes hob2 hw23) hgo
  have hsx3 := hsx2.of_blocks_eq hb3
  have hsat3 := hsat2.of_blocks_eq hb3
  -- x.pos--;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrp_incDec_gzFile (op := .postDec) h rfl (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hsx3 hvp
    (by decide) (newV := .int .i64 (Pbv + BitVec.ofInt 64 (BitVec.ofInt 32 (-1)).toInt)) (rt := .int .i64)
    (fun hq => by
      dsimp only
      refine vcBinary_i64_i32_addsub (Or.inl rfl) rfl rfl ?_ (by simp only [↓reduceIte]; exact hq)
      simp only [↓reduceIte]
      have e : (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 := by decide
      erw [e]; exact gzrp_i64_dec_inRange hPdec hPhi')
    (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩) (fun m4 _ hsx4 hm34 => ?_)
  try dsimp only
  have hm34' : MemMutRange m3 m4 gw1.gzBid 16 24 := hm34
  have hsat4 := hsat3.of_memMut_field hm34' (fld := "x") (by gz_schema_field_tac) (by decide) (by decide)
  -- past = 0;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "past" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat4
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "past" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32 ⟨vst_int _, fun m5 _ hsat5 hm45 => ?_⟩
  try dsimp only
  have hm45' : MemMutRange m4 m5 gw1.gzBid 92 96 := hm45
  have hsx5 := hsx4.of_memMut_disjoint hm45' (Or.inr (by decide))
  have hpast : readIntField? prog.tags m5 (.ptr gw1.gzBid 0) "gz_state" "past" = some 0 := by
    unfold readIntField?
    rw [gzL_structAt_readField? hsat5 rfl (by gz_schema_field_tac : gzStateSchema.field? "past" = some _)
      (FieldVals.set_self _ _ _)]
    rfl
  have hnext : readField? prog.tags m5 (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat o)) :=
    gzL_structAt_readField? hsx5 rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
      ((FieldVals.set_ne _ _ (by decide)).trans hvn)
  have hhave : readNatField? prog.tags m5 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some h' := by
    unfold readNatField?
    rw [gzL_structAt_readField? hsx5 rfl (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
      ((FieldVals.set_ne _ _ (by decide)).trans hvh)]
    show some (BitVec.ofNat 32 h').toNat = some h'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh32]
  have hposF : readIntField? prog.tags m5 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some (Pbv.toInt - 1) := by
    unfold readIntField?
    rw [gzL_structAt_readField? hsx5 rfl (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (FieldVals.set_self _ _ _)]
    have e : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    show some (Pbv + BitVec.ofInt 64 (BitVec.ofInt 32 (-1)).toInt).toInt = some (Pbv.toInt - 1)
    rw [e]
    simp only [Option.some.injEq]
    exact gzrp_i64_toInt_dec hPdec
  obtain ⟨St5, hsk5⟩ := gzrp_ungetc_final_St h hgw St hszF hsz0 hout hhave1 hh1 hpos1 hbytes hr hm12 hw23 hm34' hm45'
    hpast hnext hhave hposF
  have hsk5' : readIntField? prog.tags m5 (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0 := by
    unfold readIntField?; rw [hsk5]; exact hsk
  -- return c;
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  unfold vcExprR; try dsimp only [gzrpURegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  refine vcReturn_i32 ?_
  simp only [SymState.exitFn_of_stack_nil]
  rw [hk]
  have hg5 : gw1.gzBid = gw.gzBid := St5.2.2.2.1
  rw [hg5] at hsk5'
  exact St5.2.2.2.1 ▸ gzrp_ungetc_retSt hgw hmode St5 _ (fun _ => gzrp_rest_of_skip0 hsk5')

end Zlib.Proof.GzreadPub
