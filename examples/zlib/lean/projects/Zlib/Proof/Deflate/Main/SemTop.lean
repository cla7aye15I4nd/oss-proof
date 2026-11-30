import Zlib.Proof.Deflate.Main.SemChain
import Zlib.Proof.Deflate.Main.Gz.Ann
import Zlib.Proof.Deflate.Main.Entry2

/-!
# `deflate()` — the operational top (`Zlib.Proof.DeflateMainSemTop`)

`DMDispatchE` / `DMTrailerE`: the dispatch and trailer obligations with the annotation existential (as the
second agent's `DMGzStatesE`); `dm7TailS_of_parts` glues the three segments, each with its own annotation;
the chain is continued up to the body obligation `DMBodyObl` and the `FrozenCallSpec`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain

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

def DMDispatchE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ mm, DMDispPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    ∃ ann : List AnnStmt, AnnStmt.eraseList ann = AnnStmt.eraseList dmDispStmts ∧
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMTrlPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) ann

def DMTrailerE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ mm, DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    ∃ ann : List AnnStmt, AnnStmt.eraseList ann = AnnStmt.eraseList dmTrlStmts ∧
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      (dmS sb soff flush st lf mm os) ann

theorem dmDispatchE_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hd : DMDispatch h userExt B) : DMDispatchE h userExt B :=
  fun m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16 =>
    ⟨dmDispStmts, rfl, hd m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16⟩

theorem dmTrailerE_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (ht : DMTrailer h userExt B) : DMTrailerE h userExt B :=
  fun m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16 =>
    ⟨dmTrlStmts, rfl, ht m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16⟩

/-- The glue of the three post-INIT segments, each with its own annotation. -/
theorem dm7TailS_of_parts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (hdisp : DMDispatchE h userExt B) (htrl : DMTrailerE h userExt B) :
    DM7TailS h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5 m6 h7 hinv6
  have hgz' := hgz m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  have hdisp' := hdisp m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv
    hinv3
  have htrl' := htrl m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  have e1 : dmStmts.drop 12 = dmGzStmts ++ (dmDispStmts ++ dmTrlStmts) := by
    unfold dmGzStmts dmDispStmts dmTrlStmts
    rw [show dmStmts.drop 17 = (dmStmts.drop 12).drop 5 by rw [List.drop_drop],
      show dmStmts.drop 18 = ((dmStmts.drop 12).drop 5).drop 1 by rw [List.drop_drop, List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  rw [e1, dm_eraseList_append, dm_eraseList_append]
  refine dmSemL_append_ex _ _ _ (dmCHasL_of_ann (fun _ => rfl))
    (dmNoLbl_append (fun _ => rfl) (dmNoLbl_of_ann (fun _ => rfl))) ?_ (hgz' m6 h7)
  rintro s' ⟨mm', hd, rfl⟩
  refine dmSemL_append_ex _ _ _ (dmCHasL_of_ann (fun _ => rfl)) (dmNoLbl_of_ann (fun _ => rfl)) ?_ (hdisp' mm' hd)
  rintro s' ⟨mm'', ht, rfl⟩
  have := dmSemL_of_vc (dmCHasL_of_ann (fun _ => rfl)) (htrl' mm'' ht)
  exact this

def DM2TailS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKBC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
      { regs := dmRegs2 sb soff flush st, stack := [], mem := mc, os := os } (AnnStmt.eraseList (dmStmts.drop 6))

theorem dm2TailS_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM3TailS h userExt B) : DM2TailS h userExt B := by
  intro m mc os sb soff flush st hpre hx f1 f2 hmu hlibc hst hno hao
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw, nI, nO, aI, aO, owned, hd, hpt, htc, hinv, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have est : dw.stBid = st := by
    have := hinv.1.2.2.1; rw [hst] at this; injection this with this; injection this with this; exact this.symm
  subst est
  have hok_d := internalStateLayoutOK_of_init h
  have hT := hmu.2 dw.stBid
  obtain ⟨_, _, lf0, _, _, _, _, _, hlf, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hlo, hhi, hrvlf⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hlf
  have rLF : readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "last_flush" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits lf0)) :=
    (readField?_congr_block _ hT).trans (dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlf)
  have hsa : StructAt prog.tags mc dw.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hinv.1.2.1
    refine HeapRwBlock.to_structAt_of_aligned hok_d ⟨blk, hT.trans hb, hk, hp, by exact hsz, by exact hal⟩ ?_
    intro blk' hb'
    have rStrm : readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
      (readField?_congr_block _ hT).trans hinv.1.2.2.2.2.2.2.2.1
    have hrs := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rStrm
    have h0 : Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 := by decide
    rw [h0] at hrs
    exact isAligned_8_of_readVal_ptr (tags := prog.tags) (el := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hb' hrs
  rw [(List.take_append_drop 2 (dmStmts.drop 6)).symm]
  rw [dm_eraseList_append]
  refine dmSemL_append (J := fun s' => ∃ m3, MemMutRange mc m3 dw.stBid 76 80 ∧
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 flush) ∧
      s' = { regs := dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf0),
             stack := [], mem := m3, os := os })
    _ (dmNoLbl_of_ann (fun _ => rfl)) ?_ _ _ (fun _ => rfl) ?_
  · rintro s' ⟨m3, hmut, hrd, rfl⟩
    simp only [List.drop_drop, Nat.reduceAdd]
    exact ht m mc m3 os sb soff flush dw.stBid lf0 hpre0 hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd
  dsimp only [dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [dmRegs2, List.drop, List.take, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "last_flush")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rLF
  vc_steps
  refine ⟨⟨_, rfl⟩, ?_⟩
  apply sh1_vcExprDiscard_assign_arrow hsa
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_write_match_at (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (fld := "last_flush") hsa
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .i32 flush)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun m3 _ hs3 hmut => ⟨m3, ?_, ?_, ?_⟩⟩
  · have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut
  · exact structAt_readField?_eq hs3 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  · simp only [dmRegs3]

set_option hygiene false in
local macro "rdz " f:term " , " hh:term : tactic => `(tactic| (
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := $f) (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact $hh))

set_option hygiene false in
local macro "rds " f:term " , " hh:term : tactic => `(tactic| (
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := $f) (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact $hh))

set_option hygiene false in
local macro "dm_clean" : tactic => `(tactic| (
  try simp only [dm_one, dm_one', dm_zero, dm_zero', not_true_eq_false, not_false_eq_true, false_implies,
    true_implies, and_true, true_and, ↓reduceIte]))

def DM1TailS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
      { regs := dmRegs1 sb soff flush, stack := [], mem := mc, os := os } (AnnStmt.eraseList (dmStmts.drop 3))

set_option hygiene false in
local macro "ao_part" : tactic => `(tactic| (
  rdz "avail_out" , rAO
  rw [vcExprR_lit_mk]
  refine dm_eq0 hao32 ?_
  have hfact : ∀ sb' soff' (fl : BitVec IntKind.i32.bits) dw',
      [Val.ptr sb soff, Val.int IntKind.i32 flush] = [.ptr sb' soff', .int .i32 fl] →
      DeflateStateInv prog.tags gEnv m (.ptr sb' soff') dw' →
      readIntField? prog.tags m (.ptr dw'.stBid 0) "internal_state" "status" = some 666 → fl.toInt = 4 := by
    intro sb' soff' fl dw' ha hi h6
    injection ha with e1 e2; injection e1 with e3 e4; subst e3 e4
    injection e2 with e5 _; injection e5 with _ e6; subst e6
    have e7 := deflateStateInv_unique_de hinv hi; subst e7
    first
      | (rw [hF]; decide)
      | (exfalso; rw [hstv] at h6; injection h6 with e8; subst e8; exact hS rfl)
  by_cases hz0 : availOut = 0
  · subst hz0
    try simp only [↓reduceIte, vcBranch, vcTruthy, dm_one']
    dm_clean
    vc_steps
    dm_clean
    exact herr m mc os sb soff flush dw.stBid 5 hpre0 hx hmu hlibc (Or.inr ⟨rfl, hao⟩) (fun _ => hfact)
  · try simp only [hz0, ↓reduceIte, vcBranch, vcTruthy, dm_zero']
    dm_clean
    subst hJ
    exact dmSemL_mono (dm_kbc_le hfact) (ht m mc os sb soff flush dw.stBid hpre0 hx f1 f2 hmu hlibc
      hinv.1.2.2.1 (by rw [hno]; intro h0; cases h0) (by rw [hao]; exact fun h0 => hz0 (Option.some.inj h0)))))

set_option hygiene false in
local macro "status_part" : tactic => `(tactic| (
  rds "status" , rST
  vc_steps
  by_cases hS : (BitVec.ofInt IntKind.i32.bits stv).toInt = (BitVec.ofInt IntKind.i32.bits 666).toInt
  · try simp only [hS, decide_true, ↓reduceIte]
    dm_clean
    try vc_steps
    by_cases hF : flush.toInt = (BitVec.ofInt IntKind.i32.bits 4).toInt
    · try simp only [hF, bne_self_eq_false, Bool.false_eq_true, decide_false, ↓reduceIte]
      dm_clean
      ao_part
    · try simp only [bne_iff_ne, ne_eq, hF, not_false_eq_true, decide_true, ↓reduceIte]
      dm_clean
      vc_steps
      dm_clean
      exact herr m mc os sb soff flush dw.stBid 2 hpre0 hx hmu hlibc (Or.inl rfl) (fun h => absurd h (by decide))
  · try simp only [dm_ite_f (show ¬ (((BitVec.ofInt IntKind.i32.bits stv).toInt ==
        (BitVec.ofInt IntKind.i32.bits 666).toInt) = true) by simpa using hS)]
    try simp only [hS, decide_false, Bool.false_eq_true, ↓reduceIte]
    dm_clean
    ao_part))

theorem dm1TailS_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (herr : DMErr h userExt B) (ht : DM2TailS h userExt B) :
    DM1TailS h userExt B := by
  intro m mc os sb soff flush hpre hx f1 f2 hmu hlibc
  rw [show dmStmts.drop 3 = (dmStmts.drop 3).take 3 ++ dmStmts.drop 6 by rfl, dm_eraseList_append]
  refine dmSemL_append (J := fun s' => DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush]) s' (AnnStmt.eraseList (dmStmts.drop 6)))
    _ (dmNoLbl_of_ann (fun _ => rfl)) (fun _ h => h) _ _ (fun _ => rfl) ?_
  generalize hJ : (fun s' => DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush]) s' (AnnStmt.eraseList (dmStmts.drop 6))) = J
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hst⟩ := hpre
  injection hargs with e1 _
  rcases hst with hbad | ⟨sb', soff', dw, nextIn, nextOut, availIn, availOut, owned, hd, hpt, htc, hinv, _, _, _,
    _, hhd, _, _, hsbo, _, _, _, hni, hai, hno, hao, hrdi, hwro, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hok_s := zStreamLayoutOK_of_init h
  have hb := hmu.2
  have rS : ∀ fld, readField? prog.tags mc (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ (hb sb)
  dsimp only [dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  simp only [dmRegs1, List.drop, List.take, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  have rState : readField? prog.tags mc (.ptr sb soff) "z_stream_s" "state" = some (.ptr dw.stBid 0) :=
    (rS _).trans hinv.1.2.2.1
  have hok_d := internalStateLayoutOK_of_init h
  have rNI := (rS "next_in").trans hni
  have hsNI := dm_ptr_shape (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hni)
  obtain ⟨hao32, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hao
  have rAO : readField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_out" =
      some (.int .u32 (BitVec.ofNat 32 availOut)) :=
    (rS _).trans (dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hao)
  obtain ⟨stv, hstv, _⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  have rST : readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits stv)) :=
    (readField?_congr_block _ (hb _)).trans (dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hstv)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "state") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rState
  vc_steps
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
  have rNO := (rS "next_out").trans hno
  have hsNO := dm_ptr_shape (readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hno)
  rdz "next_out" , rNO
  rcases hsNO with rfl | ⟨ob, oo, rfl⟩
  · vc_steps
    simp only [dm_one, dm_one', dm_zero, dm_zero', not_true_eq_false, not_false_eq_true, false_implies,
      true_implies, and_true, true_and]
    exact herr m mc os sb soff flush dw.stBid 2 hpre0 hx hmu hlibc (Or.inl rfl) (fun h => absurd h (by decide))
  · vc_steps
    simp only [dm_one, dm_one', dm_zero, dm_zero', not_true_eq_false, not_false_eq_true, false_implies,
      true_implies, and_true, true_and]
    obtain ⟨hai32, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hai
    have rAI : readField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" =
        some (.int .u32 (BitVec.ofNat 32 availIn)) :=
      (rS _).trans (dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hai)
    rdz "avail_in" , rAI
    by_cases hz : availIn = 0
    · subst hz
      vc_steps
      refine dm_ne0 (n := 0) (by decide) ?_
      vc_steps
      dm_clean
      status_part
    · vc_steps
      refine dm_ne0 hai32 ?_
      vc_steps
      simp only [hz, ↓reduceIte]
      dm_clean
      rdz "next_in" , rNI
      rcases hsNI with rfl | ⟨ib, io, rfl⟩
      · vc_steps
        dm_clean
        exact herr m mc os sb soff flush dw.stBid 2 hpre0 hx hmu hlibc (Or.inl rfl) (fun h => absurd h (by decide))
      · vc_steps
        dm_clean
        status_part

/-- The body obligation of `deflate()` (operational top of the chain). -/
theorem dmBodyObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM1TailS h userExt B) :
    DMBodyObl prog (zlibExt userExt) deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0)
      (DeflatePostWFT prog gEnv m0 os0) := by
  intro m os args hpreW W hm Q cur' callEnv callBlks m' k hr hk
  let fchk := deflateStateCheckSpec h userExt
  obtain ⟨hpre, hx⟩ := hpreW
  have hpre0 := hpre
  obtain ⟨hlib, strmPtr, flush, rfl, hst⟩ := hpre
  have hbe : prog.fnStatics deflateTU_fn_deflate.name ++ prog.globalEnv = gEnv := by
    show prog.fnStatics "deflate" ++ prog.globalEnv = gEnv
    rw [h.prog_fnStatics_deflate, List.nil_append, h.globalEnv_eq]
  rw [hbe] at hr hk
  rw [← deflateMainAnn_erase, show deflateMainAnn = .block (dmStmts.take 3 ++ dmStmts.drop 3) from by
    rw [List.take_append_drop]; rfl]
  have hvc : vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { normal := fun s' => ∃ sb soff mc, strmPtr = .ptr sb soff ∧ 0 ≤ flush.toInt ∧
          flush.toInt ≤ 5 ∧ MemBlocksUnchanged m mc ∧ LibGlobalsOk prog gEnv m0 os0 mc os ∧
          s' = { regs := dmRegs1 sb soff flush, stack := [], mem := mc, os := os }
        onBreak := fun s' => (fnEntryPost deflateTU_fn_deflate (DeflatePostWFT prog gEnv m0 os0) m os
          [strmPtr, .int .i32 flush]).onBreak (s'.exitBlock 2 0)
        onContinue := fun s' => (fnEntryPost deflateTU_fn_deflate (DeflatePostWFT prog gEnv m0 os0) m os
          [strmPtr, .int .i32 flush]).onContinue (s'.exitBlock 2 0)
        onReturn := (fnEntryPost deflateTU_fn_deflate (DeflatePostWFT prog gEnv m0 os0) m os
          [strmPtr, .int .i32 flush]).onReturn
        onGoto := fun lbl s' => (fnEntryPost deflateTU_fn_deflate (DeflatePostWFT prog gEnv m0 os0) m os
          [strmPtr, .int .i32 flush]).onGoto lbl (s'.exitBlock 2 0) }
      (fnEntryState deflateTU_fn_deflate m os [strmPtr, .int .i32 flush]) (dmStmts.take 3) := by
    show vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) _
      { regs := [("flush", Val.int IntKind.i32 flush, CTy.int IntKind.i32),
          ("strm", strmPtr, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)],
        stack := [], mem := m, os := os } (dmStmts.take 3)
    dsimp only [fnEntryPost, deflateTU_fn_deflate]
    dsimp only [dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
    rw [vcStmtListGen_cons_mk]
    try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
    simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
    refine ⟨by decide, by decide, rfl, ?_⟩
    rw [vcStmtListGen_cons_mk]
    try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
    simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
    refine ⟨by decide, by decide, rfl, ?_⟩
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_logOr_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateStateCheck ?_
    dsimp only [CTy.unqual]; rw [dm_ctr_chk h userExt B]; dsimp only [CallSpec.toCallContract]
    refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
    vc_steps
    rcases hst with rfl | ⟨sb, soff, dw, nextIn, nextOut, availIn, availOut, owned, hd, rfl, htc, hdw, _⟩
    · refine ⟨Val.noConfusion, ?_⟩
      have hco : coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
          [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
        rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
      rw [hco]; dsimp only; rw [fchk.pre_eq]
      refine ⟨⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
      intro rv_chk m_chk os_chk hpo_chk
      rw [fchk.post_eq] at hpo_chk
      rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
      injection hargs' with hp'; subst hp'
      have hrv1 : rv_chk = .int .i32 1 := by
        rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
        · exact hr
        · simp [DeflateStateCheckReady, readField?] at hbad
      subst hrv1
      simp only [vcBranch, vcTruthy, dm_one, dm_one', not_true_eq_false, false_implies, true_implies, and_true]
      exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePost_noop' hpre0 (by decide) hmu hlib').toC, dmX_null⟩, dmXET_r2 (by decide), fun h => h.congr (hmu.2 _)⟩
    · refine ⟨Val.noConfusion, ?_⟩
      have hco : coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
          [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
        rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
      rw [hco]; dsimp only; rw [fchk.pre_eq]
      refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
      intro rv_chk m_chk os_chk hpo_chk
      rw [fchk.post_eq] at hpo_chk
      rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
      injection hargs' with hp'; subst hp'
      have hrv0 : rv_chk = .int .i32 0 := by
        rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
        · rcases hbad with hbad | hbad | hbad | hbad
          · cases hbad
          · rw [hdw.1.2.2.2.1] at hbad; cases hbad
          · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
          · rw [hdw.1.2.2.1] at hbad; cases hbad
        · exact hr
      subst hrv0
      have e5 : (BitVec.ofInt IntKind.i32.bits 5).toInt = 5 := by decide
      have e0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := by decide
      by_cases hf1 : 5 < flush.toInt
      · simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e5, e0, gt_iff_lt, decide_true, decide_false,
          ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true,
          true_and, hf1]
        vc_steps
        exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePost_noop' hpre0 (by decide) hmu hlib').toC, dmX_noOut rfl rfl (by decide) (readNatField?_congr_block _ (hmu.2 _)) (fun _ h => absurd (by decide) h) (fun h => absurd (by decide) h)⟩, dmXET_r2 (by decide), fun h => h.congr (hmu.2 _)⟩
      by_cases hf2 : flush.toInt < 0
      · simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e5, e0, gt_iff_lt, decide_true, decide_false,
          ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true,
          true_and, hf1, hf2]
        vc_steps
        exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePost_noop' hpre0 (by decide) hmu hlib').toC, dmX_noOut rfl rfl (by decide) (readNatField?_congr_block _ (hmu.2 _)) (fun _ h => absurd (by decide) h) (fun h => absurd (by decide) h)⟩, dmXET_r2 (by decide), fun h => h.congr (hmu.2 _)⟩
      simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e5, e0, gt_iff_lt, decide_true, decide_false,
          ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true,
          true_and, hf1, hf2]
      exact ⟨sb, soff, m_chk, rfl, by omega, by omega, hmu, hlib', rfl⟩
  obtain ⟨a, b, bs, e3⟩ : ∃ a b bs, dmStmts.take 3 = a :: b :: bs := ⟨_, _, _, rfl⟩
  rw [e3] at hvc
  have hno : ∀ lbl, AnnStmt.annHasLabelList lbl (a :: b :: bs) = false := by rw [← e3]; exact fun _ => rfl
  have := dmSem_block hm hk hr a b bs (AnnStmt.eraseList (dmStmts.drop 3)) _ hno (dmNoLbl_of_ann (fun _ => rfl)) hvc
    (fun s' hs => by
      obtain ⟨sb, soff, mc, rfl, f1, f2, hmu, hlibc, rfl⟩ := hs
      exact ht m mc os sb soff flush hpre0 hx f1 f2 hmu hlibc)
  rw [← e3, ← dm_eraseList_append] at this
  exact this

/-- `deflate` against `DeflatePreW` / `DeflatePostW` from the operational body obligation. -/
noncomputable def deflateMainSpecWS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (_B : DeflateBlockFns prog gEnv m0 os0 userExt) (hframe : DeflateMainFrameW prog gEnv m0 os0)
    (hmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → DeflatePre prog gEnv m0 os0 m_clean os args →
      DeflatePre prog gEnv m0 os0 m os args)
    (hxmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → DeflatePre prog gEnv m0 os0 m_clean os args →
      DMExtra prog gEnv m0 m_clean args → DMExtra prog gEnv m0 m args)
    (hb : DMBodyObl prog (zlibExt userExt) deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0)
      (DeflatePostWFT prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  dmFrozenSpecOfBody deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0)
    h.prog_fns_deflate
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> rfl)
    rfl (fun hs hp hpo => hframe.heff hs hp.1 hpo) hframe.ext
    (fun hs hp => ⟨hmono hs hp.1, hxmono hs hp.1 hp.2⟩)
    (fun hs hk hp hpo => hframe.drop hs hk hp.1 hpo) hb

end Zlib.Proof
