import Zlib.Proof.Deflate.Reset.KeepAdler

/-!
# `deflateResetKeep` body: `last_flush`, `gzhead`, and entry of the `matches` block
(`Zlib.Proof.DeflateResetKeepBlock`)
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

/-- Everything known right before `_tr_init(s)` in `deflateResetKeep`. -/
structure RKPhaseA (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m mc mA : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (v1 v2 : FieldVals) (w1 w2 : List String)
    (w0 wv st : Int) (mv : BitVec 32) : Prop where
  lib : LibGlobalsOk prog gEnv m0 os0 m os
  tc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")
  alloc : DeflateAllocInv prog.tags m (.ptr sb soff) dw
  sbn : sb ∉ dw.ownedList
  fresh : HeapBlocksFreshFromLib m0 os0 dw.ownedList
  mu : MemBlocksUnchanged m mc
  libc : LibGlobalsOk prog gEnv m0 os0 mc os
  rw0 : readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w0
  rk : RKH prog.tags mc os mA sb soff dw.stBid v1 w1 v2 w2
  hw1 : ∀ x ∈ w1, x = "data_type" ∨ x = "msg" ∨ x = "total_in" ∨ x = "total_out" ∨ x = "adler"
  hw2 : ∀ x ∈ w2, x = "pending" ∨ x = "pending_out" ∨ x = "wrap" ∨ x = "status" ∨ x = "last_flush" ∨
    x = "gzhead"
  vad : ∃ ad, v1 "adler" = some (.int .u64 ad)
  vals1 : RKVals1 v1 dw.stBid
  vals2 : RKVals2 v2 dw.pbufBid
  vwrap : v2 "wrap" = some (.int .i32 (BitVec.ofInt 32 wv))
  hwv : wv = if w0 < 0 then -w0 else w0
  vstat : v2 "status" = some (.int .i32 (BitVec.ofInt 32 st))
  hst : st = if wv = 2 then 57 else 42
  vlf : v2 "last_flush" = some (.int .i32 (BitVec.ofInt 32 (-2)))
  vgz : v2 "gzhead" = some .null
  hmv : ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
    (lvl = 0 → mv.toNat = mt) ∧ (lvl ≠ 0 → mv.toNat = 0)

def rkMatchesRegs (sb : BlockId) (soff : Int64) (stBid : BlockId) (mv : BitVec 32) : RegEnv :=
  ("matches", Val.int IntKind.u32 mv, CTy.typedef "uInt" (CTy.int IntKind.u32)) :: rkRegs sb soff stBid

def rkBlockTail : List AnnStmt :=
  [AnnStmt.expr ((CExpr.var "_tr_init").call [CExpr.var "s"]),
   AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "matches") (CExpr.var "matches"))]

/-- `_tr_init(s); s->matches = matches;` inside the `matches` block. -/
def RKSeg5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m mc mA : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (v1 v2 : FieldVals) (w1 w2 : List String) (w0 wv st : Int) (mv : BitVec 32) (kB : ContPost),
    RKPhaseA prog gEnv m0 os0 m mc mA os sb soff dw v1 v2 w1 w2 w0 wv st mv →
    (∀ (mB mF : Mem) (v3 : FieldVals) (w3 : List String),
      FrozenTrInitPost prog gEnv m0 os0 mA os [.ptr dw.stBid 0] .void mB os →
      RKH prog.tags mB os mF sb soff dw.stBid v1 [] v3 w3 →
      (∀ x ∈ w3, x = "matches") → v3 "matches" = some (.int .u32 mv) →
      kB.normal { regs := rkMatchesRegs sb soff dw.stBid mv, stack := [], mem := mF, os := os }) →
    vcStmtListGen true prog zlibPointerConfig (deflateResetKeepSpecs h userExt).toContracts gEnv (.int .i32) kB
      { regs := rkMatchesRegs sb soff dw.stBid mv, stack := [], mem := mA, os := os } rkBlockTail

/-- Statements after the `matches` block, `return Z_OK`, and the postcondition. -/
def RKSeg6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m mc mA mB mF : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (v1 v2 v3 : FieldVals) (w1 w2 w3 : List String) (w0 wv st : Int) (mv : BitVec 32) (k : ContPost),
    RKPhaseA prog gEnv m0 os0 m mc mA os sb soff dw v1 v2 w1 w2 w0 wv st mv →
    FrozenTrInitPost prog gEnv m0 os0 mA os [.ptr dw.stBid 0] .void mB os →
    RKH prog.tags mB os mF sb soff dw.stBid v1 [] v3 w3 →
    (∀ x ∈ w3, x = "matches") → v3 "matches" = some (.int .u32 mv) →
    (∀ m', FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os [.ptr sb soff] (.int .i32 0) m' os →
      k.onReturn (.int .i32 0) m' os) →
    vcStmtListGen true prog zlibPointerConfig (deflateResetKeepSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := rkRegs sb soff dw.stBid, stack := [], mem := mF, os := os }
      rkRest2.tail.tail.tail.tail.tail

def rkLfVal : Val := Sem.ofIntCast .i32 (valIntNum IntKind.i32.promote
  (BitVec.ofInt IntKind.i32.promote.bits (-valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2))))

def rkV2F (v2 : FieldVals) (lvl : Int) (mt : Nat) : FieldVals :=
  (((v2.set "last_flush" rkLfVal).set "gzhead" .null).set "level" (.int .i32 (BitVec.ofInt IntKind.i32.bits lvl))).set
    "matches" (.int .u32 (BitVec.ofNat IntKind.u32.bits mt))

theorem vi32_lvl_dr (w : Int) (h0 : 0 ≤ w) (h9 : w ≤ 9) :
    valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits w))) = w := by
  show (BitVec.ofInt 32 (BitVec.ofInt 32 w).toInt).toInt = w
  rw [BitVec.ofInt_toInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem rkSeg4_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hseg5 : RKSeg5 h userExt) (hseg6 : RKSeg6 h userExt) : RKSeg4 h userExt := by
  intro m mc m6 os sb soff dw k v1 v2 w1 w2 w0 wv st hlib htc halloc hsb hfresh hmu hlibc r_w0 rk hw1 hvad hw2
    hv1 hv2 hv_wrap hwv hv_stat hst hk
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp_d := internalStateSchemaComplete_of_init h
  rw [rkRest2]; dsimp only [List.tail, rkRegs]
  -- `s->last_flush = -2;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk.sh.s2
  rw [vcExprR_unary_mk, vcExprR_lit_mk]
  unfold vcUnary vcIntUnOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  refine ⟨fun _ => by decide, ?_⟩
  rk_eq2 rk , "last_flush"
  intro m7 rk7
  dsimp only
  -- `s->gzhead = Z_NULL;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk7.sh.s2
  rw [vcExprR_lit_mk]
  rk_eq2 rk7 , "gzhead"
  intro m8 rk8
  dsimp only
  -- read `level` / `matches` into the symbolic heap
  obtain ⟨_, _, _, lvl, _, _, _, _, _, r_lvl, hl0, hl9, _⟩ := halloc.2.2.2.2.2.1
  obtain ⟨_, _, _, mt, _, _, _, _, _, _, r_mt, _⟩ := halloc.2.2.2.2.2.2.2.1
  have r_lvl_c := (readIntField?_congr_block prog.tags (hmu.2 dw.stBid)).trans r_lvl
  have r_mt_c := (readNatField?_congr_block prog.tags (hmu.2 dw.stBid)).trans r_mt
  obtain ⟨_, _, hlvl_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_lvl_c
  obtain ⟨hmt_lt, hmt_rv⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_mt_c
  have hnw8 : ∀ fld, fld ≠ "gzhead" → fld ≠ "last_flush" → fld ≠ "pending" → fld ≠ "pending_out" →
      fld ≠ "wrap" → fld ≠ "status" → fld ∉ "gzhead" :: "last_flush" :: w2 := by
    intro fld h1 h2 h3 h4 h5 h6 hm
    rcases List.mem_cons.mp hm with e | hm
    · exact h1 e
    rcases List.mem_cons.mp hm with e | hm
    · exact h2 e
    rcases hw2 _ hm with e | e | e | e <;> contradiction
  have hfl_lvl : fieldLayout? prog.tags internalStateSchema.ty "level" = some (196, .int .i32) :=
    hok_d.fieldLayoutSome ⟨"level", 196, .int .i32, 4, 4⟩
      (StructSchema.field?_mem (by deflate_schema_field_tac : internalStateSchema.field? "level" = some _)).1
  have hfl_mt : fieldLayout? prog.tags internalStateSchema.ty "matches" = some (5928, .typedef "uInt" (.int .u32)) :=
    hok_d.fieldLayoutSome ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩
      (StructSchema.field?_mem (by deflate_schema_field_tac : internalStateSchema.field? "matches" = some _)).1
  have hlvl8 := (rk8.sh.readVal_unchanged2 hcomp_d hfl_lvl
    (hnw8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hlvl_rv
  have hmt8 := (rk8.sh.readVal_unchanged2 hcomp_d hfl_mt
    (hnw8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hmt_rv
  have rk8' : RKH prog.tags mc os m8 sb soff dw.stBid v1 w1 (rkV2F v2 lvl mt) ("gzhead" :: "last_flush" :: w2) :=
    ⟨(rk8.sh.withField2 (by deflate_schema_field_tac) (by exact hlvl8)).withField2
      (by deflate_schema_field_tac) (by exact hmt8), rk8.p1, rk8.k2⟩
  have hw2' : ∀ x ∈ "gzhead" :: "last_flush" :: w2, x = "pending" ∨ x = "pending_out" ∨ x = "wrap" ∨
      x = "status" ∨ x = "last_flush" ∨ x = "gzhead" := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    rcases hw2 x hx with e | e | e | e <;> simp [e]
  have hv2' : RKVals2 (rkV2F v2 lvl mt) dw.pbufBid :=
    (((hv2.set (fld := "last_flush") _ (by decide) (by decide) (by decide)).set (fld := "gzhead") _
      (by decide) (by decide) (by decide)).set (fld := "level") _ (by decide) (by decide) (by decide)).set
      (fld := "matches") _ (by decide) (by decide) (by decide)
  have mkA : ∀ mv : BitVec 32, ((lvl = 0 → mv.toNat = mt) ∧ (lvl ≠ 0 → mv.toNat = 0)) →
      RKPhaseA prog gEnv m0 os0 m mc m8 os sb soff dw v1 (rkV2F v2 lvl mt) w1 ("gzhead" :: "last_flush" :: w2)
        w0 wv st mv := fun mv hmvP =>
    ⟨hlib, htc, halloc, hsb, hfresh, hmu, hlibc, r_w0, rk8', hw1, hw2', hvad, hv1, hv2',
      by unfold rkV2F; rw [fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide),
        fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide)]; exact hv_wrap, hwv,
      by unfold rkV2F; rw [fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide),
        fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide)]; exact hv_stat, hst,
      by unfold rkV2F; rw [fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide),
        fieldVals_set_ne_dw _ _ (by decide), FieldVals.set_self]; decide,
      by unfold rkV2F; rw [fieldVals_set_ne_dw _ _ (by decide), fieldVals_set_ne_dw _ _ (by decide), FieldVals.set_self],
      fun lvl' mt' h1 h2 => by
        have e1 : lvl' = lvl := Option.some.inj (h1.symm.trans r_lvl)
        have e2 : mt' = mt := Option.some.inj (h2.symm.trans r_mt)
        subst e1 e2; exact hmvP⟩
  -- `{ uInt matches = s->level == 0 ? s->matches : 0; ... }`
  rw [vcStmtListGen_cons_mk, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk,
    vcDeclList_reg_expr_mk]
  rw [vcExprR_cond_mk, vcExprR_binary_mk]
  rd_arrow rk8'.sh.s2 , (by dsimp only [rkV2F]; vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [vi32_lvl_dr lvl hl0 hl9,
    show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0
      by decide]
  have hdsz : max 1 (sizeofTy prog.tags (CTy.typedef "uInt" (CTy.int IntKind.u32))) < ptrDiffLimit ∧
      0 < max 1 (alignofTy prog.tags (CTy.typedef "uInt" (CTy.int IntKind.u32))) :=
    ⟨by rw [sizeofTy_typedef, sizeofTy_int, ptrDiffLimit_val]; decide, by omega⟩
  have hmtv : (BitVec.ofNat IntKind.u32.bits mt).toNat = mt := by
    show (BitVec.ofNat 32 mt).toNat = mt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hmt_lt
  by_cases hl : lvl = 0
  · rw [Zlib.Proof.TreesCore.cmpOrd_eq_true hl]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rd_arrow rk8'.sh.s2 , (by dsimp only [rkV2F]; vc_field_vals_tac)
    refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits mt)) (vcPureCast_u32_self _) ?_
    refine ⟨hdsz.1, hdsz.2, rfl, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
    subst hv0
    rw [vcDeclList_nil_mk]
    exact hseg5 m mc m8 os sb soff dw v1 (rkV2F v2 lvl mt) w1 _ w0 wv st _ _
      (mkA _ ⟨fun _ => hmtv, fun hne => absurd hl hne⟩)
      (fun mB mF v3 w3 htr rkF hw3 hv3 => by
        dsimp only [SymState.exitBlock]
        simp only [List.length, Nat.sub_self, List.drop_zero, List.take_zero,
          List.map_nil, freeStack_nil]
        exact hseg6 m mc m8 mB mF os sb soff dw v1 (rkV2F v2 lvl mt) v3 w1 _ w3 w0 wv st _ k
          (mkA _ ⟨fun _ => hmtv, fun hne => absurd hl hne⟩) htr rkF hw3 hv3 hk)
  · rw [Zlib.Proof.TreesCore.cmpOrd_eq_false hl]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcExprR_lit_mk]
    refine vcCast_of_pure (rv := .int .u32 0) (by cast_tac) ?_
    refine ⟨hdsz.1, hdsz.2, rfl, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
    subst hv0
    rw [vcDeclList_nil_mk]
    exact hseg5 m mc m8 os sb soff dw v1 (rkV2F v2 lvl mt) w1 _ w0 wv st _ _
      (mkA _ ⟨fun h0 => absurd h0 hl, fun _ => rfl⟩)
      (fun mB mF v3 w3 htr rkF hw3 hv3 => by
        dsimp only [SymState.exitBlock]
        simp only [List.length, Nat.sub_self, List.drop_zero, List.take_zero,
          List.map_nil, freeStack_nil]
        exact hseg6 m mc m8 mB mF os sb soff dw v1 (rkV2F v2 lvl mt) v3 w1 _ w3 w0 wv st _ k
          (mkA _ ⟨fun h0 => absurd h0 hl, fun _ => rfl⟩) htr rkF hw3 hv3 hk)

end Zlib.Proof
