import Zlib.Proof.Deflate.Main.Init.If

/-!
# `deflate()` segment 3b body, part 1 (`Zlib.Proof.DeflateMainInitHdr`): the zlib header word
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "sz_tac" : tactic => `(tactic| (first | decide | (simp [sizeofTy, alignofTy, ptrDiffLimit_val, ValScalarTyped, CTy.unqual]; done) |
  (simp [sizeofTy, alignofTy, ptrDiffLimit_val, ValScalarTyped, CTy.unqual] <;> decide)))

local macro "nrm" : tactic => `(tactic| (iterate 4 (try dsimp only [CTy.intKind?, CTy.unqual, ofIntCast, CTy.decay,
  dm_ua1, dm_ua2, dm_ua3, dm_ua4, dm_pr1, dm_pr2, dm_sg1, dm_sg2]; try simp only [Bool.false_eq_true, false_implies,
  true_and, ↓reduceIte, valIntNum, dm_sg1, dm_sg2, BitVec.ofInt_toInt, Bool.true_eq_false, true_implies])))

local macro "binop" : tactic => `(tactic| (
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?, CTy.unqual, ofIntCast, CTy.decay]
  iterate 3 (try simp only [dm_ua1, dm_ua2, dm_ua3, dm_ua4, dm_pr1, dm_pr2, dm_sg1, dm_sg2, ↓reduceIte,
    Bool.false_eq_true, false_implies, true_and, valIntNum])))

def dmInitStmts : List AnnStmt := match dmInitThen with | .block l => l | _ => []

/-- Block-exit continuation of the INIT_STATE block (4 outer registers). -/
def dmBlkK (k : ContPost) : ContPost :=
  { normal := fun s' => k.normal (s'.exitBlock 4 0)
    onBreak := fun s' => k.onBreak (s'.exitBlock 4 0)
    onContinue := fun s' => k.onContinue (s'.exitBlock 4 0)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 4 0) }

/-- Named hypothesis: the INIT_STATE block from `putShortMSB(s, header)` on. -/
def DMInitRest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" = some 42 →
    ∀ (hv lfv : BitVec IntKind.u32.bits),
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmBlkK (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => ∃ m6, DMGzPre prog gEnv m0 os0 m3 m6 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧ s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os })))
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m5, os := os } (dmInitStmts.drop 6)

theorem dm_ua1 : IntKind.usualArith .u32 .i32 = .u32 := rfl
theorem dm_ua2 : IntKind.usualArith .i32 .u32 = .u32 := rfl
theorem dm_ua3 : IntKind.usualArith .u32 .u32 = .u32 := rfl
theorem dm_ua4 : IntKind.usualArith .i32 .i32 = .i32 := rfl
theorem dm_pr1 : IntKind.promote .u32 = .u32 := rfl
theorem dm_pr2 : IntKind.promote .i32 = .i32 := rfl
theorem dm_sg1 : IntKind.signed .u32 = false := rfl
theorem dm_sg2 : IntKind.signed .i32 = true := rfl

theorem vcPureCast_uInt (bv : BitVec IntKind.u32.bits) :
    vcPureCast? (.typedef "uInt" (.int .u32)) (.int .u32 bv) = some (.int .u32 bv) := by
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
    valIntNum, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem dm_gei {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if b.toInt ≤ a.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .ge (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .i32 .i32 = .i32 := rfl
  simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt] using hk

theorem dm_lti {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if a.toInt < b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .lt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .i32 .i32 = .i32 := rfl
  simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt] using hk

theorem dm_u32_shl {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.u32.bits}
    {n : Nat} {K : Val → CTy → Prop} (hn : n < 32)
    (hk : ∀ r : BitVec IntKind.u32.bits, K (.int .u32 r) (.int .u32)) :
    vcBinary cfg tags m .shl (.int .u32 a) (.int .u32) (.int .i32 (BitVec.ofInt IntKind.i32.bits n)) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  have hn' := (by decide : ∀ k : Nat, k < 32 → 0 ≤ (BitVec.ofNat 32 k).toInt ∧
    (BitVec.ofNat 32 k).toInt < 32) n hn
  refine ⟨?_, hk _⟩
  simp [valIntNum, IntKind.signed, IntKind.bits, IntKind.promote, IntKind.rank]
  omega

theorem dm_u32_or {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.u32.bits} {t1 : CTy}
    {K : Val → CTy → Prop} (ht : t1.intKind? = some .u32)
    (hk : ∀ r : BitVec IntKind.u32.bits, K (.int .u32 r) (.int .u32)) :
    vcBinary cfg tags m .bitOr (.int .u32 a) t1 (.int .u32 b) (.int .u32) K := by
  unfold vcBinary
  rw [ht]
  exact ⟨trivial, hk _⟩

theorem dm_u32_or_i {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.u32.bits}
    {b : BitVec IntKind.i32.bits} {t1 : CTy}
    {K : Val → CTy → Prop} (ht : t1.intKind? = some .u32)
    (hk : ∀ r : BitVec IntKind.u32.bits, K (.int .u32 r) (.int .u32)) :
    vcBinary cfg tags m .bitOr (.int .u32 a) t1 (.int .i32 b) (.int .i32) K := by
  unfold vcBinary
  rw [ht]
  exact ⟨trivial, hk _⟩

theorem dm_u32_mod_i {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.u32.bits}
    {t1 : CTy} {K : Val → CTy → Prop} (ht : t1.intKind? = some .u32)
    (hk : ∀ r : BitVec IntKind.u32.bits, K (.int .u32 r) (.int .u32)) :
    vcBinary cfg tags m .mod (.int .u32 a) t1 (.int .i32 (BitVec.ofInt IntKind.i32.bits 31)) (.int .i32) K := by
  unfold vcBinary
  rw [ht]
  exact ⟨⟨(by decide), (fun h => by cases h)⟩, hk _⟩

theorem dm_i_sub_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.i32.bits}
    {b : BitVec IntKind.u32.bits} {t2 : CTy} {K : Val → CTy → Prop} (ht : t2.intKind? = some .u32)
    (hk : ∀ r : BitVec IntKind.u32.bits, K (.int .u32 r) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .i32 a) (.int .i32) (.int .u32 b) t2 K := by
  unfold vcBinary
  rw [ht]
  exact ⟨(fun h => by cases h), hk _⟩

theorem dm_u32_add {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.u32.bits}
    {t1 t2 : CTy} {K : Val → CTy → Prop} (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u32)
    (hk : ∀ r : BitVec IntKind.u32.bits, K (.int .u32 r) (.int .u32)) :
    vcBinary cfg tags m .add (.int .u32 a) t1 (.int .u32 b) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  exact ⟨(fun h => by cases h), hk _⟩

def dmHdrTail : List AnnStmt := (dmInitStmts.drop 3).take 3

/-- `header |= (level_flags << 6); if (s->strstart != 0) header |= PRESET_DICT; header += 31 - (header % 31);`
for any register values (the header word's value is irrelevant to safety). -/
theorem dm_hdr_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m5 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} {ss : Nat}
    (hss : readNatField? prog.tags m5 (.ptr st 0) "internal_state" "strstart" = some ss)
    (hK : ∀ hv lfv : BitVec IntKind.u32.bits, K.normal
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m5, os := os })
    (hv lfv : BitVec IntKind.u32.bits) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m5, os := os } dmHdrTail := by
  have hok_d := internalStateLayoutOK_of_init h
  dsimp only [dmHdrTail, dmInitStmts, dmInitThen, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  obtain ⟨hss32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hss
  have rSS : readField? prog.tags m5 (.ptr st 0) "internal_state" "strstart" =
      some (.int .u32 (BitVec.ofNat 32 ss)) := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl hss
  iterate 200 (first
    | exact hK _ _
    | (apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "strstart")
        (b := st) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
        (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
       exact rSS)
    | (rw [vcExprR_lit_mk])
    | (refine dm_ne0 hss32 ?_)
    | (refine dm_u32_shl (n := 6) (by decide) (fun r => ?_))
    | (refine dm_u32_or rfl (fun r2 => ?_))
    | (refine dm_u32_or_i rfl (fun r2 => ?_))
    | (refine dm_u32_mod_i rfl (fun r => ?_))
    | (refine dm_i_sub_u32 rfl (fun r2 => ?_))
    | (refine dm_u32_add rfl rfl (fun r3 => ?_))
    | (refine vcCast_of_pure (vcPureCast_uInt _) ?_)
    | (refine ⟨by decide, ?_⟩)
    | (refine ⟨(fun hh => by cases hh), ?_⟩)
    | (refine ⟨⟨_, rfl⟩, ?_⟩)
    | (intro _)
    | (apply And.intro)
    | (simp only [vcBranch, vcTruthy, vcBindVal])
    | vc_steps)

theorem dmInitBlk_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr : DMInitRest h userExt B) : DMInitBlk h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5 hs42
  have hr' := hr m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5 hs42
  have hblk : dmInitThen = .block (dmInitStmts.take 6 ++ dmInitStmts.drop 6) := by rfl
  rw [hblk, vcStmtGen_block_cons_mk' (by decide)]
  refine vcStmtListGen_append (J := fun s' => ∃ hv lfv : BitVec IntKind.u32.bits,
      s' = { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m5, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨hv, lfv, rfl⟩; exact hr' hv lfv
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, _, _, lvl, sg, _, _, _, _, hlv, hl0, hl9, hsg, hs0, hs4⟩ := hinv5.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨wb, _, _, _, hwb, _, _, _, hw9, hw15, _⟩ := hinv5.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rWB : readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "w_bits" =
      some (.int .u32 (BitVec.ofNat 32 wb)) := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl hwb
  have rSG : readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strategy" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits sg)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsg
  have rLV : readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "level" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits lvl)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlv
  dsimp only [dmInitStmts, dmInitThen, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "w_bits")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rWB
  simp only [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  iterate 4 (try dsimp only [CTy.intKind?, CTy.unqual, ofIntCast, CTy.decay, dm_ua1, dm_ua2, dm_ua3, dm_ua4,
    dm_pr1, dm_pr2, dm_sg1, dm_sg2]; try simp only [Bool.false_eq_true, false_implies, true_and, ↓reduceIte])
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  refine vcCast_of_pure (vcPureCast_uInt _) ?_
  refine ⟨by sz_tac, by sz_tac, rfl, by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun hv0 _ => ⟨by sz_tac, by sz_tac, rfl, ?_⟩⟩
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "strategy")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rSG
  rw [vcExprR_lit_mk]
  simp only [CTy.intKind?, CTy.unqual, ofIntCast, CTy.decay]
  dsimp only [dm_ua4, dm_pr2, dm_sg2]
  simp only [↓reduceIte, valIntNum, dm_sg2, BitVec.ofInt_toInt, decide_eq_true_eq, true_implies]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv5.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
  obtain ⟨hss32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl q5
  have rSS := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl q5
  iterate 400 (first
    | exact dm_hdr_tail h userExt B q5 (fun hv lfv => ⟨hv, lfv, rfl⟩) _ _
    | exact ⟨_, _, rfl⟩
    | (apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "strstart")
        (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
        (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
       exact rSS)
    | (refine dm_ne0 hss32 ?_)
    | (apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "level")
        (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
        (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
       exact rLV)
    | (rw [vcExprR_lit_mk])
    | (refine dm_lti ?_) | (refine dm_eqi ?_) | (refine dm_gei ?_)
    | (refine vcCast_of_pure (vcPureCast_uInt _) ?_)
    | (refine ⟨by decide, ?_⟩)
    | (refine ⟨⟨_, rfl⟩, ?_⟩)
    | (intro _)
    | (apply And.intro)
    | (simp only [vcBranch, vcTruthy, vcBindVal])
    | vc_steps)
  done

end Zlib.Proof
