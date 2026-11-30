import Zlib.Proof.Deflate.Stored.Tail.E

/-!
# `deflate_stored` tail segment C2a: the final-section register computations (`Zlib.Proof.DeflateStoredTailF`)

Statements 9-12 of the tail (`have = (bi_valid + 42) >> 3; have = MIN(pending_buf_size - have, MAX_STORED);
min_block = MIN(have, w_size); left = strstart - block_start;`), ending in `DsTailF`; statement 13 (the final
`if`) is the narrower obligation `DsTailC2bVC`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsT9 : AnnStmt := .expr (.assign .eq (.var "have") dsS2Expr)

def dsT10Sub : CExpr := CExpr.binary .sub ((CExpr.var "s").arrow "pending_buf_size") (.var "have")

def dsT10 : AnnStmt := .expr (.assign .eq (.var "have") (.cast (.int .u32)
  (CExpr.cond (CExpr.binary .gt dsT10Sub.paren.paren (CExpr.lit 65535).paren)
    (CExpr.lit 65535).paren dsT10Sub.paren.paren).paren))

def dsT11 : AnnStmt := .expr (.assign .eq (.var "min_block")
  (CExpr.cond (CExpr.binary .gt (CExpr.var "have").paren ((CExpr.var "s").arrow "w_size").paren)
    ((CExpr.var "s").arrow "w_size").paren (CExpr.var "have").paren).paren)

theorem dsTailF_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    [(dsTailRest prog gEnv m0 os0).getD 9 .nop, (dsTailRest prog gEnv m0 os0).getD 10 .nop,
       (dsTailRest prog gEnv m0 os0).getD 11 .nop, (dsTailRest prog gEnv m0 os0).getD 12 .nop,
       (dsTailRest prog gEnv m0 os0).getD 13 .nop] =
      [dsT9, dsT10, dsT11, dsS5] ++ [(dsTailRest prog gEnv m0 os0).getD 13 .nop] := rfl

/-! ## Generic conditional-expression evaluation -/

theorem dsEval_cond_t {prog cfg contracts baseEnv} {s : SymState} {c e1 e2 : CExpr}
    {a : BitVec IntKind.i32.bits} {tc : CTy} {v : Val} {t : CTy}
    (hc : DsEval prog cfg contracts baseEnv s c (.int .i32 a) tc) (ha : a ≠ 0)
    (h1 : DsEval prog cfg contracts baseEnv s e1 v t) :
    DsEval prog cfg contracts baseEnv s (.cond c e1 e2) v t := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at hc h1 ⊢
  rw [vcExprR_cond_mk]
  refine vcExprR_mono (fun v' t' s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) hc
  subst hs hmv hmh hv ht
  unfold vcBranch vcTruthy
  exact ⟨fun _ => h1, fun hn => absurd ha hn⟩

theorem dsEval_cond_f {prog cfg contracts baseEnv} {s : SymState} {c e1 e2 : CExpr}
    {a : BitVec IntKind.i32.bits} {tc : CTy} {v : Val} {t : CTy}
    (hc : DsEval prog cfg contracts baseEnv s c (.int .i32 a) tc) (ha : a = 0)
    (h2 : DsEval prog cfg contracts baseEnv s e2 v t) :
    DsEval prog cfg contracts baseEnv s (.cond c e1 e2) v t := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at hc h2 ⊢
  rw [vcExprR_cond_mk]
  refine vcExprR_mono (fun v' t' s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) hc
  subst hs hmv hmh hv ht
  unfold vcBranch vcTruthy
  exact ⟨fun hn => absurd ha hn, fun _ => h2⟩

/-! ## Value lemmas -/

theorem ds_v_sub_64_32 (x : BitVec IntKind.u64.bits) (y : BitVec IntKind.u32.bits) (h : y.toNat ≤ x.toNat) :
    (vcIntBinOp .sub .u64 x .u32 y).2 = (.int .u64 (BitVec.ofNat IntKind.u64.bits (x.toNat - y.toNat)), .int .u64) := by
  show (Val.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 x) -
      BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y)), CTy.int .u64) = _
  have hy := y.isLt
  have hx := x.isLt
  have e1 : valIntNum .u64 x = (x.toNat : Int) := rfl
  have e2 : valIntNum .u32 y = (y.toNat : Int) := rfl
  rw [e1, e2, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx' : x.toNat < 2 ^ 64 := hx
  have hy' : y.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hy (by decide)
  show (2 ^ 64 - y.toNat % 2 ^ 64 + x.toNat % 2 ^ 64) % 2 ^ 64 = (x.toNat - y.toNat) % 2 ^ 64
  rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy', Nat.mod_eq_of_lt (by omega : x.toNat - y.toNat < 2 ^ 64),
    show 2 ^ 64 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem ds_s_sub_64_32 (x : BitVec IntKind.u64.bits) (y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .sub .u64 x .u32 y).1 := fun hc => absurd hc (by decide)

theorem ds_v_gt_64_lit (d : BitVec IntKind.u64.bits) :
    (vcIntBinOp .gt .u64 d .i32 (BitVec.ofInt IntKind.i32.bits 65535)).2 =
      (.int .i32 (if 65535 < d.toNat then 1 else 0), .int .i32) := by
  have hd : BitVec.ofInt IntKind.u64.bits (valIntNum .u64 d) = d := by
    simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show (Val.int .i32 (if cmpOrd .gt (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 d)))
      (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 65535))))
      then 1 else 0), CTy.int .i32) = _
  rw [hd]
  have h65 : valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 65535)))
      = 65535 := by decide
  rw [h65]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, cmpOrd, decide_eq_true_eq]
  split <;> split <;> first | rfl | (exfalso; omega)

theorem ds_v_gt_u32' (x y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .gt .u32 x .u32 y).2 = (.int .i32 (if y.toNat < x.toNat then 1 else 0), .int .i32) :=
  ds_v_gt x y

theorem ds_ite01_ne {P : Prop} [Decidable P] (h : P) : (if P then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0 := by
  simp only [h, ↓reduceIte, ne_eq]; decide

theorem ds_ite01_eq {P : Prop} [Decidable P] (h : ¬ P) : (if P then (1 : BitVec IntKind.i32.bits) else 0) = 0 := by
  simp only [h, ↓reduceIte]

theorem ds_cast_u64_u32_small (d : BitVec IntKind.u64.bits) (h : d.toNat < 2 ^ 32) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u64 d)))).toNat =
      d.toNat := by
  rw [ds_u32_cast_toNat]
  show (BitVec.ofInt IntKind.u32.bits (d.toNat : Int)).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-! ## The state after statements 9-12 -/

theorem ds_tailB_regs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 : SymState} {stBid : BlockId}
    {flush : BitVec IntKind.i32.bits} {r r' : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    (hd : DsTailB prog gEnv m0 os0 s0 stBid flush (SymState.mk r stk m os))
    (e : ∀ y, y ≠ "have" → y ≠ "min_block" → y ≠ "left" → r'.lookup y = r.lookup y)
    (hn : ∀ x, x ∈ (["have", "min_block", "left"] : List String) →
      ∃ v : Val, r'.lookup x = some (v, .int .u32)) :
    DsTailB prog gEnv m0 os0 s0 stBid flush (SymState.mk r' stk m os) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨l, hl, hl2, hl3⟩, h8, h9, h10, h11, h12, h13, h15, h16, h17, h18, h19, h20, h21⟩ := hd
  have eL : r'.lookup "last" = r.lookup "last" := e _ (by decide) (by decide) (by decide)
  refine ⟨h1, h2, (e _ (by decide) (by decide) (by decide)).trans h3, (e _ (by decide) (by decide) (by decide)).trans h4,
    (e _ (by decide) (by decide) (by decide)).trans h5, (e _ (by decide) (by decide) (by decide)).trans h6,
    ⟨l, eL.trans hl, hl2, hl3⟩, h8, h9, h10, h11,
    fun l' dw sb soff aInE aOE aOut hl' => h12 l' dw sb soff aInE aOE aOut (eL.symm.trans hl'), h13, fun x hx => ?_,
    (e _ (by decide) (by decide) (by decide)).trans h16, (e _ (by decide) (by decide) (by decide)).trans h17,
    fun x hx => (e x (fun h => hx (by simp [h])) (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))).trans
      (h18 x hx), h19, fun l' hl' => h20 l' (eL.symm.trans hl'), fun l' mbv hl' => h21 l' mbv (eL.symm.trans hl')⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hn _ (by simp)
  · exact hn _ (by simp)
  · exact hn _ (by simp)
  · obtain ⟨v, hv⟩ := h15 "len" (by simp)
    exact ⟨v, (e _ (by decide) (by decide) (by decide)).trans hv⟩

/-- `DsTailD` with only `have`, `min_block` and `left` changed among the registers. -/
theorem ds_tailD_regs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 : SymState} {stBid : BlockId}
    {flush : BitVec IntKind.i32.bits} {r r' : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    (hd : DsTailD prog gEnv m0 os0 s0 stBid flush (SymState.mk r stk m os))
    (e : ∀ y, y ≠ "have" → y ≠ "min_block" → y ≠ "left" → r'.lookup y = r.lookup y)
    (hn : ∀ x, x ∈ (["have", "min_block", "left"] : List String) →
      ∃ v : Val, r'.lookup x = some (v, .int .u32)) :
    DsTailD prog gEnv m0 os0 s0 stBid flush (SymState.mk r' stk m os) := by
  obtain ⟨hb, h14, h15, h16⟩ := hd
  have eL : r'.lookup "last" = r.lookup "last" := e _ (by decide) (by decide) (by decide)
  refine ⟨ds_tailB_regs hb e hn, eL.trans h14, fun x hx => ?_, h16⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hn _ (by simp)
  · exact hn _ (by simp)
  · exact hn _ (by simp)
  · obtain ⟨v, hv⟩ := h15 "len" (by simp)
    exact ⟨v, (e _ (by decide) (by decide) (by decide)).trans hv⟩

/-- State before the final `if (left >= min_block || ...)`: `DsTailD` plus the values of `have`, `min_block`
and `left`. -/
def DsTailF (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  DsTailD prog gEnv m0 os0 s0 stBid flush s ∧
  ∃ hv mbk lft : BitVec IntKind.u32.bits,
    s.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    s.regs.lookup "min_block" = some (.int .u32 mbk, .int .u32) ∧
    s.regs.lookup "left" = some (.int .u32 lft, .int .u32) ∧
    ∃ (bv pbs wsz ss : Nat) (bs : Int),
      readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "bi_valid" = some bv ∧
      readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "pending_buf_size" = some pbs ∧
      readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz ∧
      readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some bs ∧
      hv.toNat = min (pbs - (bv + 42) / 8) 65535 ∧ mbk.toNat = min hv.toNat wsz ∧ (lft.toNat : Int) = ss - bs

/-- Obligation (tail segment C2b): the final `if` (`_tr_stored_block`, `block_start += len`,
`flush_pending`), from `DsTailF` to `DsTailE`. -/
def DsTailC2bVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailF prog gEnv m0 os0 s0 stBid flush s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailE prog gEnv m0 os0 s0 stBid flush } s [(dsTailRest prog gEnv m0 os0).getD 13 .nop]

/-- Statements 9-12. -/
theorem ds_tailF_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {K : ContPost} {s0 s : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hd : DsTailD prog gEnv m0 os0 s0 stBid flush s) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailF prog gEnv m0 os0 s0 stBid flush } s [dsT9, dsT10, dsT11, dsS5] := by
  obtain ⟨r, stk, m, os⟩ := s
  have hd0 := hd
  obtain ⟨⟨hstk, _, hsr, _, _, _, _, hst, _, _, _, _, _⟩, _, hregs, _⟩ := hd
  simp only at hstk hsr hst
  subst hstk
  obtain ⟨_, dw, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut', hstd, _, _, _, _, _, _, _,
    hinvm, _⟩ := hst
  subst hstd
  have core := hinvm.1
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsz, _, _, _, w2, _, _, _, w6, w7, _, _, _, _, _, _, _, _, _,
    bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, e5, e6, _⟩
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, _, _, _, _, _, _, _, _, biValid, _, _,
      _, r2, _, _, _, _, _, _, _, _, _, _, r13, _, k1, k2, k3, _, _, _, k7, k8, _⟩
  have hbvN := readNatField?_of_readIntField?_nonneg r13 k7
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨_, hbv_rf⟩ := ds_rf_i32_nat hok rfl (by deflate_schema_field_tac) rfl hbvN
  obtain ⟨hpbs64, hpbs_rf⟩ := ds_rf_u64 hok rfl (by deflate_schema_field_tac) rfl r2
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl w2
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl q5
  obtain ⟨hb1, hb2, hbs_rf⟩ := ds_rf_i64 hok rfl (by deflate_schema_field_tac) rfl q1
  obtain ⟨v0, hhave0⟩ := hregs "have" (by simp)
  have hpbsT : (BitVec.ofNat IntKind.u64.bits pbs).toNat = pbs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hpbs64
  have hwsT : (BitVec.ofNat IntKind.u32.bits wsz).toNat = wsz := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hws32
  -- the final register environment
  have hfin : ∀ (w9 w10 w11 w12 : BitVec IntKind.u32.bits), w10.toNat = min (pbs - (biValid.toNat + 42) / 8) 65535 →
      w11.toNat = min w10.toNat wsz → (w12.toNat : Int) = ssS - bsS →
      DsTailF prog gEnv m0 os0 s0 dw.stBid flush (SymState.mk
        ((((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).set "min_block"
          (.int .u32 w11) (.int .u32)).set "left" (.int .u32 w12) (.int .u32)) [] m os) := by
    intro w9 w10 w11 w12 e10 e11 e12
    obtain ⟨vm, hm0⟩ := hregs "min_block" (by simp)
    obtain ⟨vl, hl0⟩ := hregs "left" (by simp)
    have l1 : (((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).set "min_block"
          (.int .u32 w11) (.int .u32)).lookup "left" = some (vl, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide),
        RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hl0
    have hL : (((((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).set "min_block"
          (.int .u32 w11) (.int .u32)).set "left" (.int .u32 w12) (.int .u32))).lookup "left" =
          some (.int .u32 w12, .int .u32) := RegEnv.lookup_set_eq _ l1
    have hM : (((((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).set "min_block"
          (.int .u32 w11) (.int .u32)).set "left" (.int .u32 w12) (.int .u32))).lookup "min_block" =
          some (.int .u32 w11, .int .u32) := by
      have hm1 : ((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).lookup
          "min_block" = some (vm, .int .u32) := by
        rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hm0
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
      exact RegEnv.lookup_set_eq _ hm1
    have hH : (((((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).set "min_block"
          (.int .u32 w11) (.int .u32)).set "left" (.int .u32 w12) (.int .u32))).lookup "have" =
          some (.int .u32 w10, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]
      exact RegEnv.lookup_set_eq _ (RegEnv.lookup_set_eq _ hhave0)
    refine ⟨ds_tailD_regs hd0 (fun y a b c => ?_) (fun x hx => ?_), w10, w11, w12, hH, hM, hL,
      biValid.toNat, pbs, wsz, ssS, bsS, hbvN, r2, w2, q5, q1, e10, e11, e12⟩
    · rw [RegEnv.lookup_set_ne _ _ _ (Ne.symm c), RegEnv.lookup_set_ne _ _ _ (Ne.symm b),
        RegEnv.lookup_set_ne _ _ _ (Ne.symm a), RegEnv.lookup_set_ne _ _ _ (Ne.symm a)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨_, hH⟩
      · exact ⟨_, hM⟩
      · exact ⟨_, hL⟩
  have hbv16 : biValid.toNat ≤ 16 := by omega
  have hpbs6 : (biValid.toNat + 42) / 8 ≤ pbs := by omega
  rw [vcStmtListGen_cons_mk]
  -- statement 9: `have = ((unsigned)s->bi_valid + 42) >> 3;`
  refine ds_assign_u32_q hhave0
    (dsEval_binary_int (op := .shr) (dsEval_paren (dsEval_binary_int (op := .add) (dsEval_cast_int (tk := .u32)
      (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hbv_rf))
      (dsEval_lit (n := 42)) rfl rfl (fun hc => absurd hc (by decide)))) (dsEval_lit (n := 3)) rfl rfl
      (by exact (⟨by decide, by decide⟩ : (0 : Int) ≤ valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 3) ∧
        valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 3) <
          (((IntKind.u32.usualArith .i32).promote).bits : Int)))) ?_
  intro w9 hw9
  have e9 : w9.toNat = (biValid.toNat + 42) / 8 := by rw [hw9]; exact ds_hdr_val biValid.toNat hbv16
  dsimp only
  rw [vcStmtListGen_cons_mk]
  have hsr1 : (r.set "have" (.int .u32 w9) (.int .u32)).lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
  have hh1 : (r.set "have" (.int .u32 w9) (.int .u32)).lookup "have" = some (.int .u32 w9, .int .u32) :=
    RegEnv.lookup_set_eq _ hhave0
  -- the rest, for any value of `have` after statement 10
  have hrest : ∀ w10 : BitVec IntKind.u32.bits, w10.toNat = min (pbs - (biValid.toNat + 42) / 8) 65535 →
      vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
        { K with normal := DsTailF prog gEnv m0 os0 s0 dw.stBid flush }
        (SymState.mk ((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)) [] m os)
        [dsT11, dsS5] := by
    intro w10 e10
    have hsr2 : ((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).lookup "s" =
        some (.ptr dw.stBid 0, dsSPtrTy) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr1
    have hh2 : ((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).lookup "have" =
        some (.int .u32 w10, .int .u32) := RegEnv.lookup_set_eq _ hh1
    obtain ⟨vm, hm0⟩ := hregs "min_block" (by simp)
    have hm2 : ((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).lookup
        "min_block" = some (vm, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hm0
    rw [vcStmtListGen_cons_mk]
    have hgt := dsEval_bin (op := .gt) (prog := prog) (cfg := zlibPointerConfig)
      (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv)
      (s := SymState.mk ((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)) [] m os)
      (dsEval_paren (dsEval_var_mk hh2 rfl Val.noConfusion))
      (dsEval_paren (dsEval_arrow_mk hok hsr2 (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hws_rf))
      rfl rfl trivial (ds_v_gt _ _)
    -- statement 12 for any value of `min_block`
    have hrest2 : ∀ w11 : BitVec IntKind.u32.bits, w11.toNat = min w10.toNat wsz →
        vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
          { K with normal := DsTailF prog gEnv m0 os0 s0 dw.stBid flush }
          (SymState.mk (((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).set
            "min_block" (.int .u32 w11) (.int .u32)) [] m os) [dsS5] := by
      intro w11 e11
      rw [vcStmtListGen_singleton_mk]
      obtain ⟨vl, hl0⟩ := hregs "left" (by simp)
      have hl3 : (((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).set
          "min_block" (.int .u32 w11) (.int .u32)).lookup "left" = some (vl, .int .u32) := by
        rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide),
          RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hl0
      have hsr3 : (((r.set "have" (.int .u32 w9) (.int .u32)).set "have" (.int .u32 w10) (.int .u32)).set
          "min_block" (.int .u32 w11) (.int .u32)).lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by
        rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr2
      unfold dsS5
      refine ds_assign_u32_q hl3 (dsEval_cast_int (tk := .u32) (dsEval_paren (dsEval_bin (op := .sub)
        (dsEval_arrow_mk hok hsr3 (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hss_rf)
        (dsEval_arrow_mk hok hsr3 (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hbs_rf)
        rfl rfl (ds_s5_side ssS bsS hss32 hb1 hb2 e5 e6) (ds_v_sub_ui64 ssS bsS hss32 hb1 hb2 e5 e6)))) ?_
      intro w12 hw12
      have e12 : (w12.toNat : Int) = ssS - bsS := by rw [hw12]; exact ds_s5_toNat _ e5 e6
      exact hfin w9 w10 w11 w12 e10 e11 e12
    unfold dsT11
    by_cases hc : (BitVec.ofNat IntKind.u32.bits wsz).toNat < w10.toNat
    · refine ds_assign_u32_q hm2 (dsEval_paren (dsEval_cond_t hgt (ds_ite01_ne hc)
        (dsEval_paren (dsEval_arrow_mk hok hsr2 (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide)
          hws_rf)))) ?_
      intro w11 hw11
      refine hrest2 w11 ?_
      rw [hw11, ds_u32_cast_toNat, hwsT]; rw [hwsT] at hc; omega
    · refine ds_assign_u32_q hm2 (dsEval_paren (dsEval_cond_f hgt (ds_ite01_eq hc)
        (dsEval_paren (dsEval_var_mk hh2 rfl Val.noConfusion)))) ?_
      intro w11 hw11
      refine hrest2 w11 ?_
      rw [hw11, ds_u32_cast_toNat]; rw [hwsT] at hc; omega
  -- statement 10: `have = (unsigned)MIN(s->pending_buf_size - have, MAX_STORED);`
  have hle9 : w9.toNat ≤ (BitVec.ofNat IntKind.u64.bits pbs).toNat := by rw [hpbsT, e9]; exact hpbs6
  have hsub := dsEval_bin (op := .sub) (prog := prog) (cfg := zlibPointerConfig)
      (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv)
      (s := SymState.mk (r.set "have" (.int .u32 w9) (.int .u32)) [] m os)
      (dsEval_arrow_mk hok hsr1 (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hpbs_rf)
      (dsEval_var_mk hh1 rfl Val.noConfusion) rfl rfl (ds_s_sub_64_32 _ _) (ds_v_sub_64_32 _ _ hle9)
  have hgt := dsEval_bin (op := .gt) (dsEval_paren (dsEval_paren hsub)) (dsEval_paren (dsEval_lit (n := 65535)))
    rfl rfl trivial (ds_v_gt_64_lit _)
  have hdT : (BitVec.ofNat IntKind.u64.bits ((BitVec.ofNat IntKind.u64.bits pbs).toNat - w9.toNat)).toNat =
      pbs - (biValid.toNat + 42) / 8 := by
    rw [hpbsT, e9, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold dsT10
  by_cases hc : 65535 < (BitVec.ofNat IntKind.u64.bits ((BitVec.ofNat IntKind.u64.bits pbs).toNat - w9.toNat)).toNat
  · refine ds_assign_u32_q hh1 (dsEval_cast_int (tk := .u32) (dsEval_paren (dsEval_cond_t hgt (ds_ite01_ne hc)
      (dsEval_paren (dsEval_lit (n := 65535)))))) ?_
    intro w10 hw10
    refine hrest w10 ?_
    have : w10.toNat = 65535 := by rw [hw10]; decide
    rw [this]; rw [hdT] at hc; omega
  · refine ds_assign_u32_q hh1 (dsEval_cast_int (tk := .u32) (dsEval_paren (dsEval_cond_f hgt (ds_ite01_eq hc)
      (dsEval_paren (dsEval_paren hsub))))) ?_
    intro w10 hw10
    refine hrest w10 ?_
    rw [hw10, ds_cast_u64_u32_small _ (by omega), hdT]; rw [hdT] at hc; omega

/-- Segment C2a from the narrower final-`if` obligation C2b. -/
theorem dsTailC2aVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hC2b : DsTailC2bVC h userExt) : DsTailC2aVC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent hd hR
  rw [dsTailF_shape]
  exact vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) (ds_tailF_vc h userExt hd)
    (fun s' hs' => hC2b K s0 s' stBid flush mb used hr0 hs0 hent hs' hR)

/-! ## Statement 13: the final `if` -/

def dsT13Cond : CExpr := (CExpr.binary .ge (.var "left") (.var "min_block")).logOr
  (((((CExpr.var "left").logOr (CExpr.binary .eq (.var "flush") (.lit 4))).paren.logAnd
      (CExpr.binary .ne (.var "flush") (.lit 0))).logAnd
    (CExpr.binary .eq (((CExpr.var "s").arrow "strm").arrow "avail_in") (.lit 0))).logAnd
    (CExpr.binary .le (.var "left") (.var "have"))).paren

/-- The body of the final `if` (`len = MIN(left, have); last = ...; _tr_stored_block(...);
s->block_start += len; flush_pending(s->strm);`). -/
def dsT13Body (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match (dsTailRest prog gEnv m0 os0).getD 13 .nop with
  | .ifStmt _ b _ => b
  | _ => .nop

theorem dsT13_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsTailRest prog gEnv m0 os0).getD 13 .nop = .ifStmt dsT13Cond (dsT13Body prog gEnv m0 os0) none := rfl

/-- The value of the final `if`'s condition, in terms of the register and field values. -/
def DsT13CondP (lft mbk hv : BitVec IntKind.u32.bits) (flush : BitVec IntKind.i32.bits) (ai : Nat) : Prop :=
  mbk.toNat ≤ lft.toNat ∨
    ((((lft ≠ 0 ∨ flush.toInt = 4) ∧ flush.toInt ≠ 0) ∧ ai = 0) ∧ lft.toNat ≤ hv.toNat)

/-- The condition's value at a state (for all readings of the registers and `avail_in`). -/
def DsT13At (prog : Prog) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (b : Bool) (s : SymState) : Prop :=
  ∀ (hv mbk lft : BitVec IntKind.u32.bits) sb soff ai,
    s.regs.lookup "have" = some (.int .u32 hv, .int .u32) →
    s.regs.lookup "min_block" = some (.int .u32 mbk, .int .u32) →
    s.regs.lookup "left" = some (.int .u32 lft, .int .u32) →
    readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
    (DsT13CondP lft mbk hv flush ai ↔ b = true)

/-- Obligation (tail segment C2b-then): the body of the final `if`, from `DsTailF` with the condition true. -/
def DsTailThenVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailF prog gEnv m0 os0 s0 stBid flush s → DsT13At prog stBid flush true s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailE prog gEnv m0 os0 s0 stBid flush } s (dsT13Body prog gEnv m0 os0)

/-- Obligation (tail segment C2b-else, a pure state implication): with the final condition false the
state already satisfies `DsTailE` (the `need_more` facts). -/
def DsTailElseOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailF prog gEnv m0 os0 s0 stBid flush s → DsT13At prog stBid flush false s →
    DsTailE prog gEnv m0 os0 s0 stBid flush s

theorem dsEval_logOr_k {prog cfg contracts baseEnv} {s : SymState} {e1 e2 : CExpr}
    {k : IntKind} {a : BitVec k.bits} {t1 : CTy} {c : Bool}
    (h1 : DsEval prog cfg contracts baseEnv s e1 (.int k a) t1)
    (h0 : a ≠ 0 → c = true)
    (h2 : a = 0 → ∃ b : BitVec IntKind.i32.bits, ∃ t2,
      DsEval prog cfg contracts baseEnv s e2 (.int .i32 b) t2 ∧ (b ≠ 0 ↔ c = true)) :
    DsEval prog cfg contracts baseEnv s (.logOr e1 e2) (.int .i32 (if c then 1 else 0)) (.int .i32) := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at h1 ⊢
  rw [vcExprR_logOr_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h1
  subst hs hmv hmh hv ht
  unfold vcBranch vcTruthy
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [h0 ha]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨b, t2, he2, hbc⟩ := h2 (Classical.byContradiction ha)
    unfold DsEval at he2
    refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) he2
    subst hs hmv hmh hv ht
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hbc.1 hb]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [Bool.eq_false_iff.mpr (fun hc => hb (hbc.2 hc))]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ds_v_le (x y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .le .u32 x .u32 y).2 = (.int .i32 (if x.toNat ≤ y.toNat then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .le (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)))
      (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y))) then 1 else 0), CTy.int .i32) = _
  rw [ds_u32_cast_id, ds_u32_cast_id]
  simp [valIntNum, IntKind.signed, cmpOrd]

theorem ds_ite01_iff {P : Prop} [Decidable P] {c : Bool} (h : P ↔ c = true) :
    (if P then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0 ↔ c = true := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, ne_eq]; exact ⟨fun _ => h.1 hp, fun _ => by decide⟩
  · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]; exact fun hc => hp (h.2 hc)

theorem ds_reg_u32_uniq {r : RegEnv} {x : String} {a b : BitVec IntKind.u32.bits} {t t' : CTy}
    (h1 : r.lookup x = some (.int .u32 a, t)) (h2 : r.lookup x = some (.int .u32 b, t')) : a = b := by
  rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and] at h2
  exact h2.1

/-- Segment C2b: the condition of the final `if`, from the then-body obligation and the else implication. -/
theorem dsTailC2bVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hT : DsTailThenVC h userExt) (hE : DsTailElseOk prog gEnv m0 os0) : DsTailC2bVC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent hf hR
  obtain ⟨r, stk, m, os⟩ := s
  have hf0 := hf
  obtain ⟨hd, hv, mbk, lft, hH, hM, hL, _⟩ := hf
  obtain ⟨⟨hstk, _, hsr, hfr, _, _, _, hst, _⟩, _⟩ := hd
  simp only at hstk hsr hfr hst hH hM hL
  subst hstk
  obtain ⟨_, dw, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut', hstd, _, _, _, _, _, _, _,
    hinvm, _, aiR, _⟩ := hst
  subst hstd
  have hstrm_m := hinvm.1.2.2.2.2.2.2.2.1
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hai32, hai_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl aiR
  have hAt : (BitVec.ofNat IntKind.u32.bits aIn).toNat = aIn := ds_toNat_ofNat32 aIn hai32
  rw [vcStmtListGen_singleton_mk, dsT13_shape, vcStmtGen_ifStmt_none_mk]
  have hc := dsEval_logOr_dec (prog := prog) (cfg := zlibPointerConfig)
    (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv) (s := SymState.mk r [] m os)
    (dsEval_bin (op := .ge) (dsEval_var_mk hL rfl Val.noConfusion) (dsEval_var_mk hM rfl Val.noConfusion)
      rfl rfl trivial (ds_v_ge _ _))
    (fun _ => dsEval_paren (dsEval_logAnd_dec (dsEval_logAnd_dec (dsEval_logAnd_dec
      (dsEval_paren (dsEval_congr (dsEval_logOr_k (c := decide (lft ≠ 0 ∨ flush.toInt = 4))
        (dsEval_var_mk hL rfl Val.noConfusion) (fun hl => decide_eq_true (Or.inl hl))
        (fun hl => ⟨_, _, dsEval_bin (op := .eq) (dsEval_var_mk hfr rfl Val.noConfusion) (dsEval_lit (n := 4))
          rfl rfl trivial (ds_v_eq_i32 flush 4 (by decide) (by decide)), ds_ite01_iff (by simp [hl])⟩))
        (v' := .int .i32 (if (lft ≠ 0 ∨ flush.toInt = 4) then 1 else 0)) (by simp only [decide_eq_true_eq]) rfl))
      (fun _ => dsEval_bin (op := .ne) (dsEval_var_mk hfr rfl Val.noConfusion) (dsEval_lit (n := 0))
          rfl rfl trivial (ds_v_ne_i32 flush 0 (by decide) (by decide))))
      (fun _ => dsEval_bin (op := .eq) (dsEval_arrow_strm_mk h hsr hstrm_m rfl (by decide) hai_rf)
          (dsEval_lit (n := 0)) rfl rfl trivial (ds_v_eq0 _)))
      (fun _ => dsEval_bin (op := .le) (dsEval_var_mk hL rfl Val.noConfusion) (dsEval_var_mk hH rfl Val.noConfusion)
          rfl rfl trivial (ds_v_le _ _))))
  unfold dsT13Cond
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_) hc
  subst hs hmv hmh hv' ht
  have key : ∀ (hv' mbk' lft' : BitVec IntKind.u32.bits) sb soff ai,
      r.lookup "have" = some (.int .u32 hv', .int .u32) →
      r.lookup "min_block" = some (.int .u32 mbk', .int .u32) →
      r.lookup "left" = some (.int .u32 lft', .int .u32) →
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
      hv' = hv ∧ mbk' = mbk ∧ lft' = lft ∧ ai = aIn := by
    intro hv' mbk' lft' sb soff ai e1 e2 e3 e4 e5
    have es := e4.symm.trans hstrm_m
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    exact ⟨ds_reg_u32_uniq e1 hH, ds_reg_u32_uniq e2 hM, ds_reg_u32_uniq e3 hL, Option.some.inj (e5.symm.trans aiR)⟩
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hx := ds_ite_ne' hb
    refine hT K s0 _ dw.stBid flush mb used hr0 hs0 hent hf0 ?_ hR
    intro hv' mbk' lft' sb soff ai e1 e2 e3 e4 e5
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key hv' mbk' lft' sb soff ai e1 e2 e3 e4 e5
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    unfold DsT13CondP; rw [← hAt]; exact hx
  · have hx := ds_ite_eq' hb
    refine hE s0 _ dw.stBid flush mb used hr0 hs0 hent hf0 ?_
    intro hv' mbk' lft' sb soff ai e1 e2 e3 e4 e5
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key hv' mbk' lft' sb soff ai e1 e2 e3 e4 e5
    refine ⟨fun hp => absurd (by unfold DsT13CondP at hp; rw [← hAt] at hp; exact hp) hx,
      fun hf => absurd hf (by decide)⟩

end Zlib.Proof
