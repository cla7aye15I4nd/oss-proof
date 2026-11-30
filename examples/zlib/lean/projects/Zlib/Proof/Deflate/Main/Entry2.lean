import Zlib.Proof.Deflate.Main.Entry
import Zlib.Proof.Deflate.Main.Err

/-!
# `deflate()` segment 1b (`Zlib.Proof.DeflateMainEntry2`): `s = strm->state` and the two
`ERR_RETURN` checks (`Z_STREAM_ERROR` on bad pointers / finished stream, `Z_BUF_ERROR` on
`avail_out == 0`)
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

theorem dm_rf_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {stg fld : String}
    {schema : StructSchema} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stg) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32) (h : readNatField? tags m (.ptr b off) stg fld = some n) :
    readField? tags m (.ptr b off) stg fld = some (.int .u32 (BitVec.ofNat 32 n)) := by
  obtain ⟨_, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stg) fld = some (fd.off, fd.ty) := by
    rw [← hname, ← hty]; exact hok.fieldLayoutSome fd hmem
  unfold readField?; simp only [hfl, bind, Option.bind]; exact hrv

theorem dm_rf_i32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {stg fld : String}
    {schema : StructSchema} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stg) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32) (h : readIntField? tags m (.ptr b off) stg fld = some z) :
    readField? tags m (.ptr b off) stg fld = some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok hty hf hfty h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stg) fld = some (fd.off, fd.ty) := by
    rw [← hname, ← hty]; exact hok.fieldLayoutSome fd hmem
  unfold readField?; simp only [hfl, bind, Option.bind]; exact hrv

/-- Registers after `s = strm->state`. -/
def dmRegs2 (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) : RegEnv :=
  [("s", Val.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("old_flush", Val.undef, CTy.int IntKind.i32),
   ("flush", Val.int IntKind.i32 flush, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- The `strm->msg = ERR_MSG(-n)` half of `return ERR_RETURN(strm, -n)`. -/
def dmErrExpr (n : Int) : CExpr :=
  .assign .eq ((CExpr.var "strm").paren.arrow "msg")
    ((CExpr.var "z_errmsg").index
      (((CExpr.binary .lt (CExpr.unary .neg (CExpr.lit n)).paren.paren (CExpr.unary .neg (CExpr.lit 6))).logOr
          (CExpr.binary .gt (CExpr.unary .neg (CExpr.lit n)).paren.paren (CExpr.lit 2))).cond
        (CExpr.lit 9) (CExpr.binary .sub (CExpr.lit 2) (CExpr.unary .neg (CExpr.lit n)).paren.paren)))

/-- Named hypothesis: the `ERR_RETURN` bodies (`n = 2`: `Z_STREAM_ERROR`, `n = 5`: `Z_BUF_ERROR` with
`avail_out == 0`).  Not derivable from the frozen `DeflatePre` alone (correction 9): the post's
`msg` clause needs the `z_errmsg` strings to be read-only global blocks distinct from `errno`
(`ZErrmsgReady … m0`), which `ZlibInv` carries but `LibGlobalsOk` does not. -/
def DMErr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (n : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    (n = 2 ∨ (n = 5 ∧ readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some 0)) →
    (n = 5 → DeflateMain.DeflateEntryFin prog gEnv m [.ptr sb soff, .int .i32 flush]) →
    vcExprDiscard prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv
      { regs := dmRegs2 sb soff flush st, stack := [], mem := mc, os := os } [] [] (dmErrExpr n)
      (fun s1 _ _ => vcExprR prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv s1 [] []
        (CExpr.unary .neg (CExpr.lit n)).paren.paren fun rv _ s1 _ _ =>
          vcCast s1.mem (.int .i32) rv fun cv _ =>
            (dmKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush]).onReturn cv s1.exitFn s1.os)

theorem dm_ne0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {n : Nat} {K : Val → CTy → Prop}
    (hn : n < 2 ^ 32) (hk : K (.int .i32 (if n = 0 then 0 else 1)) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .u32 (BitVec.ofNat 32 n)) (.int .u32) (.int .i32 0) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .u32 .i32 = .u32 := rfl
  simp only [e, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Sem.cmpOrd]
  by_cases hz : n = 0
  · subst hz; simpa using hk
  · simp only [hz, ↓reduceIte] at hk
    have hm : ((n : Int) % 2 ^ 32) = n := Int.emod_eq_of_lt (by omega) (by omega)
    simpa [e, IntKind.bits, hm, hz, Nat.mod_eq_of_lt hn] using hk

/-- Named hypothesis (segments 1c–5): the body after the entry checks. -/
def DM2Tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
      { regs := dmRegs2 sb soff flush st, stack := [], mem := mc, os := os } (dmStmts.drop 6)

theorem dm_ite_f {P : Prop} [Decidable P] (h : ¬P) :
    (if decide P = true then (1 : BitVec IntKind.i32.bits) else 0) = 0 := by simp [h]

theorem dm_ite_t {P : Prop} [Decidable P] (h : P) :
    (if decide P = true then (1 : BitVec IntKind.i32.bits) else 0) = 1 := by simp [h]

theorem dm_eq0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {n : Nat} {K : Val → CTy → Prop}
    (hn : n < 2 ^ 32) (hk : K (.int .i32 (if n = 0 then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u32 (BitVec.ofNat 32 n)) (.int .u32) (.int .i32 0) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .u32 .i32 = .u32 := rfl
  simp only [e, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Sem.cmpOrd]
  by_cases hz : n = 0
  · subst hz; simpa using hk
  · simp only [hz, ↓reduceIte] at hk
    have hm : ((n : Int) % 2 ^ 32) = n := Int.emod_eq_of_lt (by omega) (by omega)
    simpa [e, IntKind.bits, hm, hz, Nat.mod_eq_of_lt hn] using hk

theorem dm_eqi {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if a.toInt = b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .i32 .i32 = .i32 := rfl
  simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt] using hk

theorem dm_nei {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if a.toInt = b.toInt then 0 else 1)) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .i32 .i32 = .i32 := rfl
  by_cases hab : a.toInt = b.toInt
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk

theorem dm_ptr_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {inner : CTy} {v : Val}
    (hr : Sem.readVal tags m b off (.ptr inner) = some v) : v = .null ∨ ∃ pb po, v = .ptr pb po := by
  unfold Sem.readVal at hr; simp only [CTy.unqual, bind, Option.bind, pure, Pure.pure] at hr
  cases hb : m.blocks b with | none => simp [hb] at hr | some blk =>
  simp only [hb] at hr; cases hal : Mem.isAligned blk off 8 with | false => simp [hal, guard] at hr | true =>
  simp only [hal, guard, ↓reduceIte] at hr; cases hrb : m.readBytes b off 8 with | none => simp [hrb] at hr | some bs =>
  simp only [hrb] at hr
  cases hdp : Mem.decodePtr bs with
  | none => simp [hdp] at hr
  | some dp =>
    simp only [hdp] at hr
    cases dp with
    | null => cases hr; exact Or.inl rfl
    | ptr pb poff => cases hr; exact Or.inr ⟨pb, poff, rfl⟩
    | fnPtr _ => cases hr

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

theorem dm_kbc_le {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val}
    (hfact : ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some 666 → flush.toInt = 4) :
    (dmKBC prog gEnv m0 os0 m os args).Le (dmKB prog gEnv m0 os0 m os args) :=
  ⟨fun _ hs => ⟨⟨hs.1.1, hs.1.2.toX hfact⟩, hs.2.1.toT hfact, hs.2.2⟩, fun _ hs => hs, fun _ hs => hs,
    fun _ _ _ hs => ⟨⟨hs.1.1, hs.1.2.toX hfact⟩, hs.2.1.toT hfact, hs.2.2⟩, fun _ _ hs => hs⟩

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
    exact vcStmtListGen_mono (dm_kbc_le hfact) (ht m mc os sb soff flush dw.stBid hpre0 hx f1 f2 hmu hlibc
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

theorem dm1Tail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (herr : DMErr h userExt B) (ht : DM2Tail h userExt B) :
    DM1Tail h userExt B := by
  intro m mc os sb soff flush hpre hx f1 f2 hmu hlibc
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
  simp only [dmRegs1, List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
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

end Zlib.Proof
