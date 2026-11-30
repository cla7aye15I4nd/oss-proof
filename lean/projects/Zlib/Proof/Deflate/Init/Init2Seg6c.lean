import Zlib.Proof.Deflate.Init.Init2Seg6a

/-!
# `deflateInit2_` segment 6c (`Zlib.Proof.DeflateInit2Seg6c`): `return deflateReset(strm);`

Reduces `DI2Tail8` to the pure memory-level obligation `DI2Tail9`: the final memory satisfies
`DeflateResetLivePre`, and every `deflateReset` post yields the success branch of `DeflateInit2Post2`.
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


local macro "d6c_step" : tactic => `(tactic| (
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




/-- Named hypothesis (segments 6b + success-post assembly), memory level only. -/
def DI2Tail9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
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
    DeflateResetLivePre prog gEnv m0 os0 q5 os [.ptr sb soff] ∧
    ∀ rv m' os', FrozenDeflateResetLivePost prog gEnv m0 os0 q5 os [.ptr sb soff] rv m' os' →
      DeflateInit2Post2 prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss] rv m' os'

theorem di2Tail8_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (ht9 : DI2Tail9 h userExt) :
    DI2Tail8 h userExt := by
  intro m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz owin opv ohd pbk q5 hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz
    nw np nh sq5 zq5
  obtain ⟨hpre, hpost⟩ := ht9 m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz owin opv ohd pbk q5 hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz
    nw np nh sq5 zq5
  have hsym_r : (deflateResetSpec h userExt).spec.sym = "deflateReset" := (deflateResetSpec h userExt).sym_eq
  have hctr_r : (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "deflateReset" =
      some (deflateResetSpec h userExt).spec.toCallContract := by
    dsimp only [deflateInit2Specs]
    rw [SpecEnv.toContracts_apply, ← hsym_r, Zlib.Proof.SpecEnv.insert_self]; rfl
  dsimp only [di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  obtain ⟨b_mv, blk_mv, hstat, _⟩ := h.deflateInit2_statics_prop
  rw [hstat, h.globalEnv_eq]
  simp only [di2Regs3]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_call_mk]
  vc_steps
  rw [h.base.gEnv_lookup_none "deflateReset" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "deflateReset" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_deflateReset]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "deflateReset" with
    | none => False | some spec => _
  rw [hctr_r]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_r, (deflateResetSpec h userExt).retTy_eq.symm,
    by rw [(deflateResetSpec h userExt).paramTys_eq]; rfl, (deflateResetSpec h userExt).variadic_eq.symm, ?_⟩
  vc_steps
  have hco : coerceCallArgs q5 (deflateResetSpec h userExt).spec.paramTys
      (deflateResetSpec h userExt).spec.variadic
      [(Val.ptr sb soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] = some [.ptr sb soff] := by
    rw [(deflateResetSpec h userExt).paramTys_eq, (deflateResetSpec h userExt).variadic_eq]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, deflateTU_fn_deflateReset]
  rw [hco]; dsimp only; rw [(deflateResetSpec h userExt).pre_eq]
  refine ⟨hpre, ?_⟩
  intro rv m' os' hpo
  rw [(deflateResetSpec h userExt).post_eq] at hpo
  have hrv : rv = .int .i32 0 := hpo.1.1
  subst hrv
  vc_steps
  exact hpost _ m' os' hpo

end Zlib.Proof
