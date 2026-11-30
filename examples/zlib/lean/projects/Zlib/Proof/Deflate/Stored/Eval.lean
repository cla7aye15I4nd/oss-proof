import Zlib.Proof.Deflate.Stored.Body.A

/-!
# `deflate_stored`: normalized evaluation lemmas for `u32`/`i32` comparisons, arithmetic, logical
operators, `?:`, and the `if (c) x = e;` / quantified assignment statement forms (`Zlib.Proof.DeflateStoredEval`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem ds_u32_cast_id (x : BitVec IntKind.u32.bits) : BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x) = x :=
  BitVec.eq_of_toNat_eq (ds_u32_cast_toNat x)

theorem ds_i32_cast_id (x : BitVec IntKind.i32.bits) : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 x) = x := by
  simp [valIntNum, IntKind.signed, BitVec.ofInt_toInt]

theorem ds_vin_i32_ofInt (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) :
    valIntNum .i32 (BitVec.ofInt IntKind.i32.bits c) = c := by
  simp only [valIntNum, IntKind.signed, ↓reduceIte]
  exact BitVec.toInt_ofInt_eq_self (by decide) h1 h2

theorem dsEval_congr {prog cfg contracts baseEnv} {s : SymState} {e : CExpr} {v v' : Val} {t t' : CTy}
    (h : DsEval prog cfg contracts baseEnv s e v t) (hv : v = v') (ht : t = t') :
    DsEval prog cfg contracts baseEnv s e v' t' := by
  subst hv ht; exact h

theorem dsEval_bin {prog cfg contracts baseEnv} {s : SymState} {op : BinOp} {e1 e2 : CExpr}
    {k1 k2 : IntKind} {a : BitVec k1.bits} {b : BitVec k2.bits} {t1 t2 : CTy} {i1 i2 : IntKind}
    {v : Val} {t : CTy}
    (h1 : DsEval prog cfg contracts baseEnv s e1 (.int k1 a) t1)
    (h2 : DsEval prog cfg contracts baseEnv s e2 (.int k2 b) t2)
    (ht1 : t1.intKind? = some i1) (ht2 : t2.intKind? = some i2)
    (hside : (vcIntBinOp op k1 a k2 b).1) (hv : (vcIntBinOp op k1 a k2 b).2 = (v, t)) :
    DsEval prog cfg contracts baseEnv s (.binary op e1 e2) v t :=
  dsEval_congr (dsEval_binary_int h1 h2 ht1 ht2 hside) (congrArg Prod.fst hv) (congrArg Prod.snd hv)

/-! ## Values of the binary operators used by the loop body -/

theorem ds_v_lt (x y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .lt .u32 x .u32 y).2 = (.int .i32 (if x.toNat < y.toNat then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .lt (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)))
      (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y))) then 1 else 0), CTy.int .i32) = _
  rw [ds_u32_cast_id, ds_u32_cast_id]
  simp [valIntNum, IntKind.signed, cmpOrd]

theorem ds_v_gt (x y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .gt .u32 x .u32 y).2 = (.int .i32 (if y.toNat < x.toNat then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .gt (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)))
      (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y))) then 1 else 0), CTy.int .i32) = _
  rw [ds_u32_cast_id, ds_u32_cast_id]
  simp [valIntNum, IntKind.signed, cmpOrd]

theorem ds_v_ge (x y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .ge .u32 x .u32 y).2 = (.int .i32 (if y.toNat ≤ x.toNat then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .ge (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)))
      (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y))) then 1 else 0), CTy.int .i32) = _
  rw [ds_u32_cast_id, ds_u32_cast_id]
  simp [valIntNum, IntKind.signed, cmpOrd]

theorem ds_v_eq (x y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .eq .u32 x .u32 y).2 = (.int .i32 (if x.toNat = y.toNat then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .eq (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)))
      (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y))) then 1 else 0), CTy.int .i32) = _
  rw [ds_u32_cast_id, ds_u32_cast_id]
  simp [valIntNum, IntKind.signed, cmpOrd, Int.natCast_inj]

theorem ds_v_sub (x y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .sub .u32 x .u32 y).2 = (.int .u32 (x - y), .int .u32) := by
  show (Val.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x) -
      BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y)), CTy.int .u32) = _
  rw [ds_u32_cast_id, ds_u32_cast_id]

theorem ds_v_add (x y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .add .u32 x .u32 y).2 = (.int .u32 (x + y), .int .u32) := by
  show (Val.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x) +
      BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y)), CTy.int .u32) = _
  rw [ds_u32_cast_id, ds_u32_cast_id]

theorem ds_s_u32 (op : BinOp) (x y : BitVec IntKind.u32.bits) (hop : op = .sub ∨ op = .add) :
    (vcIntBinOp op .u32 x .u32 y).1 := by
  rcases hop with rfl | rfl <;> exact fun hc => absurd hc (by decide)

theorem ds_v_eq0 (x : BitVec IntKind.u32.bits) :
    (vcIntBinOp .eq .u32 x .i32 (BitVec.ofInt IntKind.i32.bits 0)).2 =
      (.int .i32 (if x.toNat = 0 then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .eq (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)))
      (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))))
      then 1 else 0), CTy.int .i32) = _
  rw [ds_u32_cast_id, show valIntNum .u32 (BitVec.ofInt IntKind.u32.bits
    (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 by decide]
  simp [valIntNum, IntKind.signed, cmpOrd]

theorem ds_v_eq_i32 (f : BitVec IntKind.i32.bits) (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) :
    (vcIntBinOp .eq .i32 f .i32 (BitVec.ofInt IntKind.i32.bits c)).2 =
      (.int .i32 (if f.toInt = c then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .eq (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 f)))
      (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits c))))
      then 1 else 0), CTy.int .i32) = _
  rw [ds_i32_cast_id, ds_i32_cast_id, ds_vin_i32_ofInt c h1 h2]
  simp [valIntNum, IntKind.signed, cmpOrd]

theorem ds_v_ne_i32 (f : BitVec IntKind.i32.bits) (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) :
    (vcIntBinOp .ne .i32 f .i32 (BitVec.ofInt IntKind.i32.bits c)).2 =
      (.int .i32 (if f.toInt ≠ c then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .ne (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 f)))
      (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits c))))
      then 1 else 0), CTy.int .i32) = _
  rw [ds_i32_cast_id, ds_i32_cast_id, ds_vin_i32_ofInt c h1 h2]
  simp [valIntNum, IntKind.signed, cmpOrd]

/-! ## Logical operators and `?:` -/

theorem dsEval_logAnd {prog cfg contracts baseEnv} {s : SymState} {e1 e2 : CExpr}
    {a : BitVec IntKind.i32.bits} {t1 : CTy} {c : Bool}
    (h1 : DsEval prog cfg contracts baseEnv s e1 (.int .i32 a) t1)
    (h2 : a ≠ 0 → ∃ b : BitVec IntKind.i32.bits, ∃ t2,
      DsEval prog cfg contracts baseEnv s e2 (.int .i32 b) t2 ∧ (b ≠ 0 ↔ c = true))
    (h0 : a = 0 → c = false) :
    DsEval prog cfg contracts baseEnv s (.logAnd e1 e2) (.int .i32 (if c then 1 else 0)) (.int .i32) := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at h1 ⊢
  rw [vcExprR_logAnd_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h1
  subst hs hmv hmh hv ht
  unfold vcBranch vcTruthy
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨b, t2, he2, hbc⟩ := h2 ha
    unfold DsEval at he2
    refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) he2
    subst hs hmv hmh hv ht
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hbc.1 hb]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [Bool.eq_false_iff.mpr (fun hc => hb (hbc.2 hc))]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [h0 (Classical.byContradiction ha)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem dsEval_logOr {prog cfg contracts baseEnv} {s : SymState} {e1 e2 : CExpr}
    {a : BitVec IntKind.i32.bits} {t1 : CTy} {c : Bool}
    (h1 : DsEval prog cfg contracts baseEnv s e1 (.int .i32 a) t1)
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

theorem dsEval_logNot {prog cfg contracts baseEnv} {s : SymState} {e : CExpr}
    {a : BitVec IntKind.i32.bits} {t : CTy}
    (h : DsEval prog cfg contracts baseEnv s e (.int .i32 a) t) :
    DsEval prog cfg contracts baseEnv s (.unary .logNot e) (.int .i32 (if a == 0 then 1 else 0)) (.int .i32) := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at h ⊢
  rw [vcExprR_unary_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h
  subst hs hmv hmh hv ht
  exact ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩

theorem dsEval_cond {prog cfg contracts baseEnv} {s : SymState} {c e1 e2 : CExpr}
    {a : BitVec IntKind.i32.bits} {tc : CTy} {b1 b2 : BitVec IntKind.i32.bits}
    (hc : DsEval prog cfg contracts baseEnv s c (.int .i32 a) tc)
    (h1 : DsEval prog cfg contracts baseEnv s e1 (.int .i32 b1) (.int .i32))
    (h2 : DsEval prog cfg contracts baseEnv s e2 (.int .i32 b2) (.int .i32)) :
    DsEval prog cfg contracts baseEnv s (.cond c e1 e2) (.int .i32 (if a ≠ 0 then b1 else b2)) (.int .i32) := by
  obtain ⟨r, stk, m, os⟩ := s
  unfold DsEval at hc h1 h2 ⊢
  rw [vcExprR_cond_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) hc
  subst hs hmv hmh hv ht
  unfold vcBranch vcTruthy
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h1
    subst hs hmv hmh hv ht
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
  · refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) h2
    subst hs hmv hmh hv ht
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    simp only [ha, ↓reduceIte]

/-! ## Statement forms with a universally quantified new value -/

theorem ds_assign_u32_q {prog cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {e : CExpr} {ov : Val} {k : IntKind} {a : BitVec k.bits} {t : CTy}
    {Kc : ContPost}
    (hx : r.lookup x = some (ov, .int .u32))
    (he : DsEval prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } e (.int k a) t)
    (hk : ∀ w : BitVec IntKind.u32.bits, w = BitVec.ofInt IntKind.u32.bits (valIntNum k a) →
      Kc.normal (SymState.mk (r.set x (.int .u32 w) (.int .u32)) stk m os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc { regs := r, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var x) e)) :=
  ds_assign_u32_stmt hx he (hk _ rfl)

theorem ds_assign_i32_q {prog cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {e : CExpr} {ov : Val} {k : IntKind} {a : BitVec k.bits} {t : CTy}
    {Kc : ContPost}
    (hx : r.lookup x = some (ov, .int .i32))
    (he : DsEval prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } e (.int k a) t)
    (hk : ∀ w : BitVec IntKind.i32.bits, w = BitVec.ofInt IntKind.i32.bits (valIntNum k a) →
      Kc.normal (SymState.mk (r.set x (.int .i32 w) (.int .i32)) stk m os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc { regs := r, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var x) e)) :=
  ds_assign_i32_stmt hx he (hk _ rfl)

/-- `if (c) x = e;` for an `unsigned` register `x`. -/
theorem ds_if_assign_u32_q {prog cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {c e : CExpr} {old : BitVec IntKind.u32.bits}
    {bc : BitVec IntKind.i32.bits} {tc : CTy} {Kc : ContPost}
    (hx : r.lookup x = some (.int .u32 old, .int .u32))
    (hc : DsEval prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } c (.int .i32 bc) tc)
    (he : bc ≠ 0 → ∃ k : IntKind, ∃ a : BitVec k.bits, ∃ t,
      DsEval prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } e (.int k a) t ∧
      ∀ w : BitVec IntKind.u32.bits, w = BitVec.ofInt IntKind.u32.bits (valIntNum k a) →
        Kc.normal (SymState.mk (r.set x (.int .u32 w) (.int .u32)) stk m os))
    (hk0 : bc = 0 → Kc.normal (SymState.mk (r.set x (.int .u32 old) (.int .u32)) stk m os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc { regs := r, stack := stk, mem := m, os := os }
      (.ifStmt c (.expr (.assign .eq (.var x) e)) none) := by
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht⟩ => ?_) hc
  subst hs hmv hmh hv ht
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨k, a, t, he', hk⟩ := he hb
    exact ds_assign_u32_q hx he' hk
  · have := hk0 (Classical.byContradiction hb)
    rwa [RegEnv.set_self_of_lookup hx] at this

end Zlib.Proof
