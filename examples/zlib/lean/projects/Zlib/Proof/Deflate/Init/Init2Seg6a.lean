import Zlib.Proof.Deflate.Init.Init2Seg5b

/-!
# `deflateInit2_` segment 6a (`Zlib.Proof.DeflateInit2Seg6a`): `sym_buf`, `sym_end`, `level`, `strategy`, `method`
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

theorem d6_one : ((1 : BitVec 32) ≠ 0) = True := by decide
theorem d6_zero : ((0 : BitVec 32) ≠ 0) = False := by decide
theorem d6_one' : ((1 : BitVec IntKind.i32.bits) ≠ 0) = True := by decide
theorem d6_zero' : ((0 : BitVec IntKind.i32.bits) ≠ 0) = False := by decide

local macro "d6_step" : tactic => `(tactic| (
  vc_steps
  try simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and, and_true,
    imp_false, reduceCtorEq, Classical.not_not, d6_one, d6_zero, d6_one', d6_zero', not_true, not_false_iff]))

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

local macro "eq2z " sh:term " , " fld:term " , " hz:term : tactic => `(tactic| (
  apply d3_eq2Z $sh $hz (fld := $fld)
  focus deflate_schema_field_tac
  focus dz_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1z " sh:term " , " fld:term " , " hz:term : tactic => `(tactic| (
  apply d3_eq1Z $sh $hz (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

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




theorem d6_vcadd {tags : TypeEnv} {m : Mem} {pbk : BlockId} {blk : Block} {n : Nat}
    {K : Val → CTy → Prop}
    (hb : m.blocks pbk = some blk) (hsz : blk.size = 4 * 2 ^ n) (hn : n ≤ 16)
    (hk : K (.ptr pbk (Int64.ofInt (2 ^ n))) (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr) :
    vcBinary zlibPointerConfig tags m .add (.ptr pbk 0)
      (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr
      (.int .u32 (BitVec.ofNat 32 (2 ^ n))) (.int .u32) K := by
  have hlt : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hp : (0 : Int) < 2 ^ n := by have := Int.natCast_pos.mpr hpos; simpa using this
  have hle4 : (2 : Int) ^ n ≤ 4 * 2 ^ n := by have := hp; omega
  have h8 : sizeofTy tags (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) = 1 := by
    simp [sizeofTy]; rfl
  unfold vcBinary
  simp [Sem.applyBinary, evalPtrAdd, hb, hsz, CTy.isPtr, CTy.unqual, Sem.valAsInt?, h8,
    isFnCTy, Nat.mod_eq_of_lt hlt, IntKind.signed, Int.le_of_lt hp, hle4, (Int.ne_of_lt hp).symm]
  first | exact hk | simpa using hk

theorem d6_symend {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {n : Nat} {K : Val → CTy → Prop}
    (hn : n ≤ 16) (hk : K (.int .u32 (BitVec.ofNat 32 ((2 ^ n - 1) * 3))) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 (BitVec.ofNat 32 (2 ^ n))) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) (fun rv rt =>
        vcBinary cfg tags m .mul rv rt (.int .i32 (BitVec.ofInt IntKind.i32.bits 3)) (.int .i32) K) := by
  match n, hn with
  | 0, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 1, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 2, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 3, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 4, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 5, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 6, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 7, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 8, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 9, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 10, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 11, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 12, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 13, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 14, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 15, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | 16, _ => exact And.intro (fun hs => absurd hs (by decide)) (And.intro (fun hs => absurd hs (by decide)) hk)
  | k + 17, h => exact absurd h (by omega)

/-- Named hypothesis (segments 6b–6c): `return deflateReset(strm);` after the final field writes
(all four buffers non-`NULL`). -/
def DI2Tail8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m2 m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat) (op1 hsv : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (stBlk : Block)
    (mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz : Mem) (owin opv ohd : Option BlockId) (pbk : BlockId) (q5 : Mem),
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
    DI2AllocFact m3 mw1 os (optPtr owin) (2 * 2 ^ wb'.toInt.toNat) →
    SymHeap2 prog.tags mw1 os mw2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" (optPtr owin))
      ["window"] (fun _ => False) →
    DI2AllocFact mw2 mp1 os (optPtr opv) (2 * 2 ^ wb'.toInt.toNat) →
    SymHeap2 prog.tags mp1 os mp2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      (((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" (optPtr owin)).set
        "prev" (optPtr opv)) ["prev"] (fun _ => False) →
    DI2AllocFact mp2 mh1 os (optPtr ohd) (2 * 2 ^ (ml.toInt + 7).toNat) →
    SymHeap2 prog.tags mh1 os mh2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" (optPtr owin)).set
        "prev" (optPtr opv)).set "head" (optPtr ohd)) ["head"] (fun _ => False) →
    SymHeap2 prog.tags mh1 os mx os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" (optPtr owin)).set
        "prev" (optPtr opv)).set "head" (optPtr ohd)).set "high_water" (.int .u64 0)).set
        "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat))))
      ["lit_bufsize", "high_water", "head"] (fun _ => False) →
    DI2AllocFact mx mb1 os (optPtr (some pbk)) (4 * 2 ^ (ml.toInt + 6).toNat) →
    SymHeap2 prog.tags mb1 os mz os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" (optPtr owin)).set
        "prev" (optPtr opv)).set "head" (optPtr ohd)).set "high_water" (.int .u64 0)).set
        "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)))).set "pending_buf" (optPtr (some pbk))).set
        "pending_buf_size" (.int .u64 (BitVec.ofNat 64 (4 * 2 ^ (ml.toInt + 6).toNat))))
      ["pending_buf_size", "pending_buf"] (fun _ => False) →
    DZ mz stBid →
    optPtr owin ≠ .null → optPtr opv ≠ .null → optPtr ohd ≠ .null →
    SymHeap2 prog.tags mb1 os q5 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      (((((((((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window"
        (optPtr owin)).set "prev" (optPtr opv)).set "head" (optPtr ohd)).set "high_water" (Val.int IntKind.u64 0)).set
        "lit_bufsize" (Val.int IntKind.u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)))).set
        "pending_buf" (optPtr (some pbk))).set
        "pending_buf_size" (Val.int IntKind.u64 (BitVec.ofNat 64 (4 * 2 ^ (ml.toInt + 6).toNat)))).set
        "sym_buf" (Val.ptr pbk (Int64.ofInt (2 ^ (ml.toInt + 6).toNat)))).set
        "sym_end" (ofIntCast IntKind.u32
          (valIntNum IntKind.u32 (BitVec.ofNat 32 ((2 ^ (ml.toInt + 6).toNat - 1) * 3))))).set
        "level" (ofIntCast IntKind.i32 (valIntNum IntKind.i32 lv'))).set
        "strategy" (ofIntCast IntKind.i32 (valIntNum IntKind.i32 st))).set
        "method" (ofIntCast IntKind.u8 (valIntNum IntKind.u8 (BitVec.ofInt IntKind.u8.bits me.toInt))))
      ["method", "strategy", "level", "sym_end", "sym_buf", "pending_buf_size", "pending_buf"] (fun _ => False) →
    DZ q5 stBid →
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss])
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := q5, os := os }
      ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 13)

theorem di2Tail7_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (ht8 : DI2Tail8 h userExt) :
    DI2Tail7 h userExt := by
  intro m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz wv pv hv bv hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz nw np nh nb
  obtain ⟨owin, rfl⟩ := d5_opt_of_alloc hfw
  obtain ⟨opv, rfl⟩ := d5_opt_of_alloc hfp
  obtain ⟨ohd, rfl⟩ := d5_opt_of_alloc hfh
  obtain ⟨opb, rfl⟩ := d5_opt_of_alloc hfb
  cases opb with
  | none => exact absurd rfl nb
  | some pbk =>
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  simp only [di2Regs3]
  -- `s->sym_buf = s->pending_buf + s->lit_bufsize;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow shz.s2
  rw [vcExprR_binary_mk]
  rd_arrow shz.s2 , (by vc_field_vals_tac)
  rd_arrow shz.s2 , (by vc_field_vals_tac)
  have hn6 : (ml.toInt + 6).toNat ≤ 16 := by omega
  obtain ⟨pblk, hpblk, hpsz⟩ : ∃ pblk, mz.blocks pbk = some pblk ∧ pblk.size = 4 * 2 ^ (ml.toInt + 6).toNat := by
    rcases hfb with ⟨hh, _⟩ | ⟨b, blk, hb, _, _, hs, _, _, hsz, _⟩
    · simp [optPtr] at hh
    · simp only [optPtr, Val.ptr.injEq] at hb; obtain ⟨rfl, -⟩ := hb
      obtain ⟨blk', hb', hmeta⟩ := d5_keep shz.eff hs
      exact ⟨blk', hb', hmeta.1.trans hsz⟩
  dsimp only [optPtr]
  refine d6_vcadd hpblk hpsz hn6 ?_
  eq2z shz , "sym_buf" , zzz
  intro q1 sq1 zq1
  dsimp only
  -- `s->sym_end = (s->lit_bufsize - 1) * 3;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sq1.s2
  vc_steps
  rd_arrow sq1.s2 , (by vc_field_vals_tac)
  vc_steps
  refine d6_symend hn6 ?_
  eq2z sq1 , "sym_end" , zq1
  intro q2 sq2 zq2
  dsimp only
  -- `s->level = level;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sq2.s2
  rw [vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  eq2z sq2 , "level" , zq2
  intro q3 sq3 zq3
  dsimp only
  -- `s->strategy = strategy;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sq3.s2
  rw [vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  eq2z sq3 , "strategy" , zq3
  intro q4 sq4 zq4
  dsimp only
  -- `s->method = (Byte)method;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow sq4.s2
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  vc_steps
  eq2z sq4 , "method" , zq4
  intro q5 sq5 zq5
  dsimp only at sq5
  exact ht8 m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz owin opv ohd pbk q5 hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz
    nw np nh sq5 zq5

end Zlib.Proof
