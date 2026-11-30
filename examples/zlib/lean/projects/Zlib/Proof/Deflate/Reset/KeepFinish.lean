import Zlib.Proof.Deflate.Reset.KeepTrInit

/-!
# `deflateResetKeep` body: the statements after the `matches` block and `return Z_OK`
(`Zlib.Proof.DeflateResetKeepFinish`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "lk_simp" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "cast_tac" : tactic => `(tactic|
  first
  | rfl
  | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]))

local macro "typed_tac" : tactic => `(tactic|
  (simp only [ValScalarTyped, CTy.unqual]
   first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro))

set_option hygiene false in
local macro "rk_eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply RKH.vc_eq1 $sh $fld
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (first
    | (intro _ hp; cases hp; done)
    | (intro _p _hp; simp only [List.mem_singleton] at _hp; subst _hp; dsimp only; right; right
       rw [mh_off_dr hsoff0 hsoffhi (by decide), mh_off_dr hsoff0 hsoffhi (by decide)]; omega))
  focus exact hsoff0
  focus decide
  focus cast_tac
  focus typed_tac))

local macro "rk_eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply RKH.vc_eq2 $sh $fld
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (first
    | (intro _ hp; cases hp; done)
    | (intro _p _hp; simp only [List.mem_singleton] at _hp; subst _hp; dsimp only; right; decide))
  focus decide
  focus cast_tac
  focus typed_tac))

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])


local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

/-- Postcondition assembly obligation for `deflateResetKeep`. -/
def RKAsm (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc mA mB mG : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (v1 v2 v4 : FieldVals) (w1 w2 w4 : List String) (w0 wv st : Int) (mv : BitVec 32) (ss : Nat),
    RKPhaseA prog gEnv m0 os0 m mc mA os sb soff dw v1 v2 w1 w2 w0 wv st mv →
    FrozenTrInitPost prog gEnv m0 os0 mA os [.ptr dw.stBid 0] .void mB os →
    RKH prog.tags mB os mG sb soff dw.stBid v1 [] v4 w4 →
    (∀ x ∈ w4, x = "matches" ∨ x = "block_start" ∨ x = "lookahead" ∨ x = "match_length" ∨
      x = "prev_length" ∨ x = "match_available") →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
    readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "matches" = some mv.toNat →
    readIntField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int) →
    readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 →
    readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "match_length" = some 2 →
    readNatField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "prev_length" = some 2 →
    readIntField? prog.tags mG (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 →
    FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os [.ptr sb soff] (.int .i32 0) mG os

theorem castI64_dr (ss : Nat) (h : ss < 2 ^ 32) :
    BitVec.ofInt IntKind.i64.bits ((ss : Int) % 4294967296) = BitVec.ofNat 64 ss := by
  show BitVec.ofInt 64 ((ss : Int) % 4294967296) = BitVec.ofNat 64 ss
  have h1 : ss < 4294967296 := h
  rw [Int.emod_eq_of_lt (by omega) (by omega), BitVec.ofInt_natCast]

theorem ofNat64_toInt_dr (ss : Nat) (h : ss < 2 ^ 32) : (BitVec.ofNat 64 ss).toInt = (ss : Int) := by
  have h1 : ss < 4294967296 := h
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have h2 : ss % 2 ^ 64 = ss := Nat.mod_eq_of_lt (by omega)
  rw [h2]; split <;> omega

theorem RKH.readField2 {tags : TypeEnv} {mI m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {stBid : BlockId} {v1 v2 : FieldVals} {w1 w2 : List String} {fld : String}
    (sh : RKH tags mI os m sb soff stBid v1 w1 v2 w2)
    (hcomp : StructSchemaComplete tags internalStateSchema) (hnw : fld ∉ w2) :
    readField? tags m (.ptr stBid 0) "internal_state" fld = readField? tags mI (.ptr stBid 0) "internal_state" fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    rcases p with ⟨foff, fty⟩
    simp only [bind, Option.bind]
    rw [sh.sh.readVal_unchanged2 hcomp hfl hnw]

theorem rkSeg6_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hasm : RKAsm prog gEnv m0 os0) :
    RKSeg6 h userExt := by
  intro m mc mA mB mF os sb soff dw v1 v2 v3 w1 w2 w3 w0 wv st mv k pa htr rkF hw3 hv3 hk
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp_d := internalStateSchemaComplete_of_init h
  -- `strstart` in `mB`
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, ss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_ss, _⟩⟩ := pa.alloc.2.2.2.2.2.2.1
  have hnw2 : "strstart" ∉ w2 := fun hm => by
    rcases pa.hw2 _ hm with e | e | e | e | e | e <;> exact absurd e (by decide)
  have r_ssB : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
    obtain ⟨_, _, _, sPtrT, stT, hargsT, _, _, _, _, hunchT, _⟩ := htr.1
    have hsT : sPtrT = .ptr dw.stBid 0 := by injection hargsT with e; exact e.symm
    subst hsT
    unfold readNatField?
    rw [hunchT "strstart" (by decide), pa.rk.readField2 hcomp_d hnw2,
      readField?_congr_block prog.tags (pa.mu.2 dw.stBid)]
    unfold readNatField? at r_ss; exact r_ss
  obtain ⟨hss_lt, hss_rv⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ssB
  have hfl_ss : fieldLayout? prog.tags internalStateSchema.ty "strstart" = some (172, .typedef "uInt" (.int .u32)) :=
    hok_d.fieldLayoutSome ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩
      (StructSchema.field?_mem (by deflate_schema_field_tac : internalStateSchema.field? "strstart" = some _)).1
  have hnw3 : "strstart" ∉ w3 := fun hm => by have := hw3 _ hm; exact absurd this (by decide)
  have hssF := (rkF.sh.readVal_unchanged2 hcomp_d hfl_ss hnw3).trans hss_rv
  have rkF' : RKH prog.tags mB os mF sb soff dw.stBid v1 []
      (v3.set "strstart" (.int .u32 (BitVec.ofNat IntKind.u32.bits ss))) w3 :=
    ⟨rkF.sh.withField2 (by deflate_schema_field_tac) (by exact hssF), rkF.p1, rkF.k2⟩
  rw [rkRest2]; dsimp only [List.tail, rkRegs]
  -- `s->block_start = (long)s->strstart;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rkF'.sh.s2
  rw [vcExprR_cast_mk]
  rd_arrow rkF'.sh.s2 , (FieldVals.set_self _ _ _)
  refine vcCast_of_pure (rv := .int .i64 (BitVec.ofNat 64 ss))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
        exact congrArg (Val.int IntKind.i64) (castI64_dr ss hss_lt)) ?_
  rk_eq2 rkF' , "block_start"
  intro mG1 rkG1
  dsimp only
  -- `s->lookahead = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rkG1.sh.s2
  rw [vcExprR_lit_mk]
  rk_eq2 rkG1 , "lookahead"
  intro mG2 rkG2
  dsimp only
  -- `s->match_length = s->prev_length = MIN_MATCH - 1;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rkG2.sh.s2
  apply vcExprR_assign_arrow_var_structAt (sty := .typedef "deflate_state" (.structTy "internal_state"))
    (by reg_lookup_tac) rkG2.sh.s2 (by decide) (by str_not_mem_tac) rfl rfl (by deflate_schema_field_tac)
  rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨by decide, ?_⟩
  rk_eq2 rkG2 , "prev_length"
  intro mG3 rkG3
  rk_eq2 rkG3 , "match_length"
  intro mG4 rkG4
  dsimp only
  -- `s->match_available = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rkG4.sh.s2
  rw [vcExprR_lit_mk]
  rk_eq2 rkG4 , "match_available"
  intro mG rkG
  dsimp only
  -- `return Z_OK;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast, CTy.isVoid]
  simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine vcCast_of_pure (rv := .int .i32 0) (by cast_tac) ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  refine hk _ (hasm m mc mA mB mG os sb soff dw v1 v2 _ w1 w2 _ w0 wv st mv ss pa htr rkG ?_ r_ss ?_ ?_ ?_ ?_ ?_ ?_)
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | hx
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact Or.inl (hw3 x hx)
  · exact rkG.sh.s2.readNatField?_u32 (fld := "matches") rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide),
        fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide),
        fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide)]; exact hv3) rfl
  · unfold readIntField?
    rw [rkG.sh.s2.readField?_eq (fld := "block_start") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)]
    show some (BitVec.ofInt 64 (BitVec.ofNat 64 ss).toInt).toInt = some (ss : Int)
    rw [BitVec.ofInt_toInt, ofNat64_toInt_dr ss hss_lt]
  · exact rkG.sh.s2.readNatField?_u32 (fld := "lookahead") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
  · exact rkG.sh.s2.readNatField?_u32 (fld := "match_length") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
  · exact rkG.sh.s2.readNatField?_u32 (fld := "prev_length") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
  · exact rkG.sh.s2.readIntField?_i32 (fld := "match_available") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)

end Zlib.Proof
