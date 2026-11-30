import Zlib.Proof.Deflate.Init.Init2Seg4
import Zlib.Proof.Deflate.Init.Init2Seg3b

/-!
# `deflateInit2_` segment 5 dispatch (`Zlib.Proof.DeflateInit2Seg5`): the four-way `NULL` test
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem d5_one : ((1 : BitVec 32) ≠ 0) = True := by decide
theorem d5_zero : ((0 : BitVec 32) ≠ 0) = False := by decide
theorem d5_one' : ((1 : BitVec IntKind.i32.bits) ≠ 0) = True := by decide
theorem d5_zero' : ((0 : BitVec IntKind.i32.bits) ≠ 0) = False := by decide

local macro "d5_step" : tactic => `(tactic| (
  vc_steps
  try simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and, and_true,
    imp_false, reduceCtorEq, Classical.not_not, d5_one, d5_zero, d5_one', d5_zero', not_true, not_false_iff]))

local macro "set_simp_r" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "cast_r" : tactic => `(tactic|
  first
  | rfl
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
      dend_ofInt_bmod]))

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

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq2 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq1 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))



/-- The allocation-failure `if` statement of `deflateInit2_`. -/
def di2IfStmt : AnnStmt :=
  match ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 7) with
  | s :: _ => s
  | [] => .block []

/-- Its condition. -/
def di2IfCond : CExpr :=
  match di2IfStmt with
  | .ifStmt c _ _ => c
  | _ => .lit 0

/-- Its `then` block (`status = FINISH_STATE; msg = ...; deflateEnd(strm); return Z_MEM_ERROR;`). -/
def di2FailBlock : AnnStmt :=
  match di2IfStmt with
  | .ifStmt _ t _ => t
  | x => x

/-- Named hypothesis (segment 5 body): the failure block, when some buffer is `NULL`. -/
def DI2Fail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m2 m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat) (op1 hsv : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (stBlk : Block)
    (mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz : Mem) (wv pv hv bv : Val),
    LibGlobalsOk prog gEnv m0 os0 m os →
    m.strlenAt vb voff = some vlen →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    (m0.blocks sb).isNone = true → sb ≠ os0.errnoBlk →
    (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) →
    LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun b => b = stBid) (fun _ => False) →
    DI2FP prog.tags m m2 sb soff →
    (m.blocks stBid).isNone = true → (m0.blocks stBid).isNone = true → stBid ≠ os0.errnoBlk → stBid ≠ sb →
    m2.blocks stBid = some stBlk → stBlk.kind = .heap → stBlk.perm = .rw → 5968 ≤ stBlk.size →
    8 ≤ stBlk.align → stBlk.baseAddr.toNat % 8 = 0 → (∀ i < 5968, stBlk.bytes i = .byte 0) →
    1 ≤ ml.toInt → ml.toInt ≤ 9 → me.toInt = 8 → 9 ≤ wb'.toInt → wb'.toInt ≤ 15 →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    wr.toInt = (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) →
    hsv = .int .u32 (BitVec.ofNat 32 ((ml.toInt.toNat + 7 + 2) / 3)) →
    SymHeap2 prog.tags m2 os m3 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) ["state"] stBid 0 internalStateSchema
      (d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv) d3W (fun _ => False) →
    DI2AllocFact m3 mw1 os wv (2 * 2 ^ wb'.toInt.toNat) →
    SymHeap2 prog.tags mw1 os mw2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv)
      ["window"] (fun _ => False) →
    DI2AllocFact mw2 mp1 os pv (2 * 2 ^ wb'.toInt.toNat) →
    SymHeap2 prog.tags mp1 os mp2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      (((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv) ["prev"] (fun _ => False) →
    DI2AllocFact mp2 mh1 os hv (2 * 2 ^ (ml.toInt + 7).toNat) →
    SymHeap2 prog.tags mh1 os mh2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv) ["head"] (fun _ => False) →
    SymHeap2 prog.tags mh1 os mx os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set
        "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat))))
      ["lit_bufsize", "high_water", "head"] (fun _ => False) →
    DI2AllocFact mx mb1 os bv (4 * 2 ^ (ml.toInt + 6).toNat) →
    SymHeap2 prog.tags mb1 os mz os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set
        "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)))).set "pending_buf" bv).set
        "pending_buf_size" (.int .u64 (BitVec.ofNat 64 (4 * 2 ^ (ml.toInt + 6).toNat))))
      ["pending_buf_size", "pending_buf"] (fun _ => False) →
    DZ mz stBid →
    (wv = .null ∨ pv = .null ∨ hv = .null ∨ bv = .null) →
    ∀ J : SymState → Prop,
    vcStmtGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (kJoinOf (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss]) J)
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mz, os := os }
      di2FailBlock

/-- Named hypothesis (segment 6): the body after the failure check, all buffers non-`NULL`. -/
def DI2Tail7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m2 m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat) (op1 hsv : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (stBlk : Block)
    (mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz : Mem) (wv pv hv bv : Val),
    LibGlobalsOk prog gEnv m0 os0 m os →
    m.strlenAt vb voff = some vlen →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    (m0.blocks sb).isNone = true → sb ≠ os0.errnoBlk →
    (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) →
    LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun b => b = stBid) (fun _ => False) →
    DI2FP prog.tags m m2 sb soff →
    (m.blocks stBid).isNone = true → (m0.blocks stBid).isNone = true → stBid ≠ os0.errnoBlk → stBid ≠ sb →
    m2.blocks stBid = some stBlk → stBlk.kind = .heap → stBlk.perm = .rw → 5968 ≤ stBlk.size →
    8 ≤ stBlk.align → stBlk.baseAddr.toNat % 8 = 0 → (∀ i < 5968, stBlk.bytes i = .byte 0) →
    1 ≤ ml.toInt → ml.toInt ≤ 9 → me.toInt = 8 → 9 ≤ wb'.toInt → wb'.toInt ≤ 15 →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    wr.toInt = (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) →
    hsv = .int .u32 (BitVec.ofNat 32 ((ml.toInt.toNat + 7 + 2) / 3)) →
    SymHeap2 prog.tags m2 os m3 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) ["state"] stBid 0 internalStateSchema
      (d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv) d3W (fun _ => False) →
    DI2AllocFact m3 mw1 os wv (2 * 2 ^ wb'.toInt.toNat) →
    SymHeap2 prog.tags mw1 os mw2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv)
      ["window"] (fun _ => False) →
    DI2AllocFact mw2 mp1 os pv (2 * 2 ^ wb'.toInt.toNat) →
    SymHeap2 prog.tags mp1 os mp2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      (((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv) ["prev"] (fun _ => False) →
    DI2AllocFact mp2 mh1 os hv (2 * 2 ^ (ml.toInt + 7).toNat) →
    SymHeap2 prog.tags mh1 os mh2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv) ["head"] (fun _ => False) →
    SymHeap2 prog.tags mh1 os mx os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set
        "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat))))
      ["lit_bufsize", "high_water", "head"] (fun _ => False) →
    DI2AllocFact mx mb1 os bv (4 * 2 ^ (ml.toInt + 6).toNat) →
    SymHeap2 prog.tags mb1 os mz os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set
        "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)))).set "pending_buf" bv).set
        "pending_buf_size" (.int .u64 (BitVec.ofNat 64 (4 * 2 ^ (ml.toInt + 6).toNat))))
      ["pending_buf_size", "pending_buf"] (fun _ => False) →
    DZ mz stBid →
    wv ≠ .null → pv ≠ .null → hv ≠ .null → bv ≠ .null →
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss])
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mz, os := os }
      ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 8)

theorem di2Tail6_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hf : DI2Fail h userExt) (ht7 : DI2Tail7 h userExt) : DI2Tail6 h userExt := by
  intro m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz wv pv hv bv hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz
  have hf' := hf m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz wv pv hv bv hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz
  have ht7' := ht7 m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz wv pv hv bv hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz
  have hsplit : (((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 7 = di2IfStmt :: (((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 8 := by
    rfl
  have hif : di2IfStmt = .ifStmt di2IfCond di2FailBlock none := by rfl
  rw [hsplit, hif]
  refine vcStmtListGen_if_join (J := fun s' =>
      s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mz, os := os } ∧ wv ≠ .null ∧ pv ≠ .null ∧ hv ≠ .null ∧ bv ≠ .null) ?_ ?_
  rotate_left
  · rintro s' ⟨rfl, n1, n2, n3, n4⟩; exact ht7' n1 n2 n3 n4
  have hcond : di2IfCond = ((((CExpr.binary BinOp.eq ((CExpr.var "s").arrow "window") (CExpr.lit 0 .i32 .none .dec none)).logOr
      (CExpr.binary BinOp.eq ((CExpr.var "s").arrow "prev") (CExpr.lit 0 .i32 .none .dec none))).logOr
      (CExpr.binary BinOp.eq ((CExpr.var "s").arrow "head") (CExpr.lit 0 .i32 .none .dec none))).logOr
      (CExpr.binary BinOp.eq ((CExpr.var "s").arrow "pending_buf") (CExpr.lit 0 .i32 .none .dec none))) := by rfl
  rw [hcond, vcExprR_logOr_mk, vcExprR_logOr_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  rd_arrow shz.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  rcases hfw with ⟨rfl, _⟩ | ⟨wbk, wblk, rfl, _⟩
  · d5_step; exact hf' (Or.inl rfl) _
  d5_step
  rd_arrow shz.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  rcases hfp with ⟨rfl, _⟩ | ⟨pbk, pblk, rfl, _⟩
  · d5_step; exact hf' (Or.inr (Or.inl rfl)) _
  d5_step
  rd_arrow shz.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  rcases hfh with ⟨rfl, _⟩ | ⟨hbk, hblk, rfl, _⟩
  · d5_step; exact hf' (Or.inr (Or.inr (Or.inl rfl))) _
  d5_step
  rd_arrow shz.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  rcases hfb with ⟨rfl, _⟩ | ⟨bbk, bblk, rfl, _⟩
  · d5_step; exact hf' (Or.inr (Or.inr (Or.inr rfl))) _
  d5_step

end Zlib.Proof
