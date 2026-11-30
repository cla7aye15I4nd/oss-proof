import Zlib.Proof.Deflate.Stored.Body.Basic

/-!
# `deflate_stored` segment 2a: pure-expression evaluation framework for the length computation
(`Zlib.Proof.DeflateStoredBodyA`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Pure evaluation of `e` at `s` to the value `v` of type `t` (no state change, no mod-set entries). -/
def DsEval (prog : Prog) (cfg : PointerConfig) (contracts : ContractEnv) (baseEnv : Env)
    (s : SymState) (e : CExpr) (v : Val) (t : CTy) : Prop :=
  vcExprR prog cfg contracts baseEnv s [] [] e (fun rv rt s1 mv1 mh1 =>
    s1 = s ∧ mv1 = [] ∧ mh1 = [] ∧ rv = v ∧ rt = t)

theorem dsEval_lit {prog cfg contracts baseEnv} {s : SymState} {n : Int} :
    DsEval prog cfg contracts baseEnv s (.lit n) (ofIntCast .i32 n) (.int .i32) := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval; rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem dsEval_paren {prog cfg contracts baseEnv} {s : SymState} {e : CExpr} {v : Val} {t : CTy}
    (h : DsEval prog cfg contracts baseEnv s e v t) :
    DsEval prog cfg contracts baseEnv s (.paren e) v t := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at h ⊢; rw [vcExprR_paren_mk]; exact h

theorem dsEval_var {prog cfg contracts baseEnv} {s : SymState} {x : String} {v : Val} {t : CTy}
    (hl : s.regs.lookup x = some (v, t)) (hsc : isScalarPlaceTy t = true) (hv : v ≠ .undef) :
    DsEval prog cfg contracts baseEnv s (.var x) v t.decay := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval; rw [vcExprR_var_mk]; simp only at hl; rw [hl, vcVarCont_some]
  exact ⟨hsc, List.not_mem_nil, hv, rfl, rfl, rfl, rfl, rfl⟩

theorem dsEval_binary_int {prog cfg contracts baseEnv} {s : SymState} {op : BinOp} {e1 e2 : CExpr}
    {k1 k2 : IntKind} {a : BitVec k1.bits} {b : BitVec k2.bits} {t1 t2 : CTy} {i1 i2 : IntKind}
    (h1 : DsEval prog cfg contracts baseEnv s e1 (.int k1 a) t1)
    (h2 : DsEval prog cfg contracts baseEnv s e2 (.int k2 b) t2)
    (ht1 : t1.intKind? = some i1) (ht2 : t2.intKind? = some i2)
    (hside : (vcIntBinOp op k1 a k2 b).1) :
    DsEval prog cfg contracts baseEnv s (.binary op e1 e2)
      (vcIntBinOp op k1 a k2 b).2.1 (vcIntBinOp op k1 a k2 b).2.2 := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at h1 h2 ⊢
  rw [vcExprR_binary_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h1
  subst hs hmv hmh hv ht
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h2
  subst hs hmv hmh hv ht
  unfold vcBinary
  rw [ht1, ht2]
  refine ⟨hside, ?_⟩; simp

theorem dsEval_cast_int {prog cfg contracts baseEnv} {s : SymState} {e : CExpr}
    {k : IntKind} {a : BitVec k.bits} {t : CTy} {tk : IntKind}
    (h : DsEval prog cfg contracts baseEnv s e (.int k a) t) :
    DsEval prog cfg contracts baseEnv s (.cast (.int tk) e) (ofIntCast tk (valIntNum k a)) (.int tk) := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at h ⊢
  rw [vcExprR_cast_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h
  subst hs hmv hmh hv ht
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid]
  simp only [Bool.false_eq_true, ↓reduceIte, and_self]

theorem dsEval_arrow {prog : Prog} {cfg contracts baseEnv} {s : SymState} {x stTag fld : String}
    {b : BlockId} {off : Int64} {pty sty : CTy} {schema : StructSchema} {fd : FieldDesc} {v : Val}
    (hok : StructLayoutOK prog.tags schema)
    (hx : s.regs.lookup x = some (.ptr b off, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = .structTy stTag)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hrf : readField? prog.tags s.mem (.ptr b off) stTag fld = some v) :
    DsEval prog cfg contracts baseEnv s (.arrow (.var x) fld) v fd.ty.decay :=
  vcExprR_arrow_readField?_schema hok hx hpty List.not_mem_nil hptr hu hty hf hnonAgg hrf
    ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem dsEval_arrow_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg contracts baseEnv} {s : SymState}
    {stBid sb : BlockId} {soff : Int64} {fld : String} {fd : FieldDesc} {v : Val}
    (hs_r : s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hstrm : readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hf : zStreamSchema.field? fld = some fd) (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hrf : readField? prog.tags s.mem (.ptr sb soff) "z_stream_s" fld = some v) :
    DsEval prog cfg contracts baseEnv s (.arrow (.arrow (.var "s") "strm") fld) v fd.ty.decay := by
  obtain ⟨r, stk, m, os⟩ := s
  exact vcExprR_arrow_strm_ds h hs_r List.not_mem_nil hstrm hf hnonAgg hrf ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem dsEval_arrow_mk {prog : Prog} {cfg contracts baseEnv} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x stTag fld : String}
    {b : BlockId} {off : Int64} {pty sty : CTy} {schema : StructSchema} {fd : FieldDesc} {v : Val}
    (hok : StructLayoutOK prog.tags schema)
    (hx : r.lookup x = some (.ptr b off, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = .structTy stTag)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hrf : readField? prog.tags m (.ptr b off) stTag fld = some v) :
    DsEval prog cfg contracts baseEnv (SymState.mk r stk m os) (.arrow (.var x) fld) v fd.ty.decay :=
  dsEval_arrow (s := SymState.mk r stk m os) hok hx hpty hptr hu hty hf hnonAgg hrf

theorem dsEval_var_mk {prog cfg contracts baseEnv} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {v : Val} {t : CTy}
    (hl : r.lookup x = some (v, t)) (hsc : isScalarPlaceTy t = true) (hv : v ≠ .undef) :
    DsEval prog cfg contracts baseEnv (SymState.mk r stk m os) (.var x) v t.decay :=
  dsEval_var (s := SymState.mk r stk m os) hl hsc hv

theorem dsEval_arrow_strm_mk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg contracts baseEnv} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {stBid sb : BlockId} {soff : Int64} {fld : String} {fd : FieldDesc} {v : Val}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hf : zStreamSchema.field? fld = some fd) (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hrf : readField? prog.tags m (.ptr sb soff) "z_stream_s" fld = some v) :
    DsEval prog cfg contracts baseEnv (SymState.mk r stk m os) (.arrow (.arrow (.var "s") "strm") fld) v
      fd.ty.decay :=
  dsEval_arrow_strm (s := SymState.mk r stk m os) h hs_r hstrm hf hnonAgg hrf

/-- `x = e;` for a register `x` of type `unsigned`, `e` pure with an integer value. -/
theorem ds_assign_u32_stmt {prog cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {e : CExpr} {ov : Val} {k : IntKind} {a : BitVec k.bits} {t : CTy}
    {Kc : ContPost}
    (hx : r.lookup x = some (ov, .int .u32))
    (he : DsEval prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } e (.int k a) t)
    (hk : Kc.normal (SymState.mk (r.set x (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum k a))) (.int .u32))
      stk m os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc { regs := r, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var x) e)) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hx, vcDiscardAssignVarCont_some]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) he
  subst hs hmv hmh hv ht
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only
  rw [hx, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.assignOpToBin?, ofIntCast]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv; exact hk

/-- `x = e;` for a register `x` of type `int`, `e` pure with an integer value. -/
theorem ds_assign_i32_stmt {prog cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {e : CExpr} {ov : Val} {k : IntKind} {a : BitVec k.bits} {t : CTy}
    {Kc : ContPost}
    (hx : r.lookup x = some (ov, .int .i32))
    (he : DsEval prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } e (.int k a) t)
    (hk : Kc.normal (SymState.mk (r.set x (.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum k a))) (.int .i32))
      stk m os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc { regs := r, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var x) e)) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hx, vcDiscardAssignVarCont_some]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) he
  subst hs hmv hmh hv ht
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only
  rw [hx, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.assignOpToBin?, ofIntCast]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv; exact hk

/-- `if (c) break;` with a pure `int`-valued condition. -/
theorem ds_if_break_stmt {prog cfg contracts baseEnv retTy} {s : SymState} {c : CExpr}
    {bc : BitVec IntKind.i32.bits} {Kc : ContPost}
    (hc : DsEval prog cfg contracts baseEnv s c (.int .i32 bc) (.int .i32))
    (hT : bc ≠ 0 → Kc.onBreak s) (hF : bc = 0 → Kc.normal s) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc s (.ifStmt c .breakStmt none) := by
  obtain ⟨r, stk, m, os⟩ := s
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) hc
  subst hs hmv hmh hv ht
  unfold vcBranch vcTruthy
  refine ⟨fun h => ?_, fun h => hF (Classical.byContradiction h)⟩
  rw [vcStmtGen_breakStmt_mk]; exact hT h

/-! ## Statements 1-3: `len = MAX_STORED; have = (bi_valid + 42) >> 3; if (avail_out < have) break;` -/

def dsS2Expr : CExpr :=
  .binary .shr (CExpr.binary .add (.cast (.int .u32) ((CExpr.var "s").arrow "bi_valid")) (.lit 42)).paren (.lit 3)

def dsS3Cond : CExpr := .binary .lt (((CExpr.var "s").arrow "strm").arrow "avail_out") (.var "have")

theorem dsBodyA_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsBodyHd prog gEnv m0 os0 :: dsBodyATl prog gEnv m0 os0 =
      .expr (.assign .eq (.var "len") (.lit 65535)) ::
      .expr (.assign .eq (.var "have") dsS2Expr) ::
      .ifStmt dsS3Cond .breakStmt none ::
      (dsBodyATl prog gEnv m0 os0).drop 2 := rfl

/-- State after statement 3 (no `break`): `len = 65535`, `have = (bi_valid + 42) >> 3 ≤ avail_out`. -/
def DsMidA0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ dsLoopLocals → s2.regs.lookup x = s0.regs.lookup x) ∧
  s2.regs.lookup "last" = some (.int .i32 0, .int .i32) ∧
  (∃ v, s2.regs.lookup "left" = some (v, .int .u32)) ∧
  (∃ v, s2.regs.lookup "all" = some (v, .int .i32)) ∧
  ∃ stBid flush sb soff, ∃ hv : BitVec IntKind.u32.bits, ∃ bv aOut : Nat,
    s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    s2.regs.lookup "len" = some (.int .u32 65535, .int .u32) ∧
    s2.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    StoredLoopState prog gEnv m0 os0 s0.mem s2.mem s2.os stBid flush ∧
    StoredStrict prog.tags s0.mem s2.mem stBid flush ∧
    storedLoopMeas prog.tags s2 = n ∧
    readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOut ∧
    hv.toNat = (bv + 42) / 8 ∧ hv.toNat ≤ aOut

/-- Obligation (segment 2a-ii): statements 4-10 from a `DsMidA0` state. -/
def DsBodyA2VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidA0 prog gEnv m0 os0 s0 n s2 →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      DsMidA prog gEnv m0 os0 s0 n s3 → K.normal s3) →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      StoredLoopExit prog gEnv m0 os0 s0 s3 → K.onBreak s3) →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s2 ((dsBodyATl prog gEnv m0 os0).drop 2)

theorem ds_rf_i32_nat {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 31 ∧
      readField? tags m (.ptr b off) stTag fld = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (n : Int))) := by
  obtain ⟨hlt, hrv⟩ := TreesCore.readVal_i32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

theorem ds_hdr_val (bv : Nat) (h16 : bv ≤ 16) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum .u32
      ((BitVec.ofInt IntKind.u32.bits (valIntNum .u32
        (BitVec.ofInt IntKind.u32.bits (valIntNum .u32
          (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (bv : Int))))) +
         BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 42))))) >>>
        (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 3)).toNat))).toNat = (bv + 42) / 8 := by
  have hb : bv < 17 := by omega
  revert bv
  decide

end Zlib.Proof
