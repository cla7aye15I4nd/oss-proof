import Zlib.Proof.Deflate.LongestMatchFn

/-!
# `longest_match`: declaration prologue helpers (`Zlib.Proof.DeflateLongestMatchSpec`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Declarations -/

theorem lm_sz_int {tags : TypeEnv} {ty : CTy} {k : IntKind} (h : ty.unqual = .int k) :
    max 1 (sizeofTy tags ty) < ptrDiffLimit := by
  rw [← sizeofTy_unqual, h, sizeofTy_int, ptrDiffLimit_val]; cases k <;> decide

theorem lm_al_int {tags : TypeEnv} {ty : CTy} {k : IntKind} (h : ty.unqual = .int k) :
    0 < max 1 (alignofTy tags ty) := by
  rw [← alignofTy_unqual, h, alignofTy_int]; cases k <;> decide

theorem lm_sz_ptr {tags : TypeEnv} {ty el : CTy} (h : ty.unqual = .ptr el) :
    max 1 (sizeofTy tags ty) < ptrDiffLimit := by
  rw [← sizeofTy_unqual, h, sizeofTy_ptr, ptrDiffLimit_val]; decide

theorem lm_al_ptr {tags : TypeEnv} {ty el : CTy} (h : ty.unqual = .ptr el) :
    0 < max 1 (alignofTy tags ty) := by
  rw [← alignofTy_unqual, h, alignofTy_ptr]; decide

theorem lm_decl_expr {strict : Bool} {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {nm : String} {ty : CTy} {e : CExpr} {rv cv : Val} {rty : CTy}
    (hrhs : ∀ K' : LmK, K' rv rty { regs := r, stack := stk, mem := m, os := os } [] [] →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] [] e K')
    (hcast : vcPureCast? ty.stripConst rv = some cv)
    (hsz : max 1 (sizeofTy prog.tags ty) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags ty))
    (hstk : stk.lookup nm = none) (hvt : ValScalarTyped ty cv)
    (hK : k.normal { regs := (nm, cv, ty) :: r, stack := stk, mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy k
      { regs := r, stack := stk, mem := m, os := os } (.decl { name := nm, ty := ty, init? := some (.expr e) }) := by
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine hrhs _ (vcCast_of_pure hcast ⟨hsz, hal, hstk, hvt, lm_vcBindVal_intro ?_⟩)
  rw [vcDeclList_nil_mk]; exact hK

theorem lm_decl_u8 {strict : Bool} {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {nm : String} {e : CExpr}
    (hrhs : ∀ K' : LmK, (∀ v : BitVec 8, K' (.int .u8 v) (.int .u8) { regs := r, stack := stk, mem := m, os := os } [] []) →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] [] e K')
    (hstk : stk.lookup nm = none)
    (hK : ∀ a : BitVec 8, k.normal { regs := (nm, .int .u8 a, byteCTy) :: r, stack := stk, mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy k
      { regs := r, stack := stk, mem := m, os := os } (.decl { name := nm, ty := byteCTy, init? := some (.expr e) }) := by
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine hrhs _ (fun v => vcCast_of_pure (lm_pureCast_int rfl) ⟨lm_sz_int rfl, lm_al_int rfl, hstk, ⟨_, rfl⟩,
    lm_vcBindVal_intro ?_⟩)
  rw [vcDeclList_nil_mk]; exact hK _

theorem lm_decl_none {strict : Bool} {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {nm : String} {ty : CTy}
    (hsz : max 1 (sizeofTy prog.tags ty) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags ty))
    (hstk : stk.lookup nm = none)
    (hK : k.normal { regs := (nm, .undef, ty) :: r, stack := stk, mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy k
      { regs := r, stack := stk, mem := m, os := os } (.decl { name := nm, ty := ty, init? := none }) := by
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  exact ⟨hsz, hal, hstk, by rw [vcDeclList_nil_mk]; exact hK⟩

/-! ## 2. Small integer evaluators -/

theorem lm_vcBinary_i32_add {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {x y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .i32) (ht2 : t2.intKind? = some .i32)
    (hrng : -2147483648 ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt ≤ 2147483647)
    {K : Val → CTy → Prop} (hK : K (.int .i32 (x + y)) (.int .i32)) :
    vcBinary cfg tags m .add (.int .i32 x) t1 (.int .i32 y) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  dsimp only
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl, lm_i32_id, lm_i32_id]
  refine ⟨fun _ => ?_, hK⟩
  show IntKind.i32.inRange (x.toInt + y.toInt) = true
  unfold IntKind.inRange
  rw [show IntKind.i32.minVal = -2147483648 from rfl, show IntKind.i32.maxVal = 2147483647 from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem lm_vcBinary_u32_sub_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {x y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .i32)
    {K : Val → CTy → Prop} (hK : K (.int .u32 (x - y)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 x) t1 (.int .i32 y) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  dsimp only
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl, lm_bv32_ofInt_valIntNum]
  have hy : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 y) = y := by
    show BitVec.ofInt 32 y.toInt = y; exact BitVec.ofInt_toInt
  rw [hy]
  exact ⟨fun h => absurd h (by decide), hK⟩

theorem lm_vcBinary_u32_sub_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {x y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u32)
    {K : Val → CTy → Prop} (hK : K (.int .u32 (x - y)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 x) t1 (.int .u32 y) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  dsimp only
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl, lm_bv32_ofInt_valIntNum, lm_bv32_ofInt_valIntNum]
  exact ⟨fun h => absurd h (by decide), hK⟩

theorem lm_vcBinary_u32_shr_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {x : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .i32)
    {K : Val → CTy → Prop} (hK : ∀ z : BitVec 32, K (.int .u32 z) (.int .u32)) :
    vcBinary cfg tags m .shr (.int .u32 x) t1 (.int .i32 (BitVec.ofInt 32 2)) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  dsimp only
  split <;> exact ⟨⟨by decide, by decide⟩, hK _⟩

theorem lm_262 : (BitVec.ofInt 32 258 + BitVec.ofInt 32 3) + BitVec.ofInt 32 1 = BitVec.ofNat 32 262 := by
  decide

theorem lm_sub262 {ws : Nat} (h1 : 262 ≤ ws) :
    BitVec.ofNat 32 ws - BitVec.ofNat 32 262 = BitVec.ofNat 32 (ws - 262) :=
  BitVec.ofNat_sub_ofNat_of_le ws 262 (by decide) h1

theorem lm_subss {ss d : Nat} (h1 : d ≤ ss) (h3 : d < 2 ^ 32) :
    BitVec.ofNat 32 ss - BitVec.ofNat 32 d = BitVec.ofNat 32 (ss - d) :=
  BitVec.ofNat_sub_ofNat_of_le ss d h3 h1

/-! ## 3. `IPos limit = s->strstart > MAX_DIST(s) ? s->strstart - MAX_DIST(s) : NIL;` -/

def lmMaxDistE : CExpr :=
  .cast iposCTy (.paren (.binary .sub (.arrow (.paren (.var "s")) "w_size")
    (.paren (.binary .add (.binary .add (.lit 258) (.lit 3)) (.lit 1)))))

def lmLimitE : CExpr :=
  .cond (.binary .gt (.arrow (.var "s") "strstart") lmMaxDistE)
    (.binary .sub (.arrow (.var "s") "strstart") lmMaxDistE) (.lit 0)

theorem lm_maxdist {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {stBid : BlockId} {vals : FieldVals} {ws : Nat}
    (hs : StructAt prog.tags m stBid 0 internalStateSchema true vals)
    (hx : r.lookup "s" = some (.ptr stBid 0, .ptr defStateCTy)) (hmv : "s" ∉ mv)
    (hws : vals "w_size" = some (.int .u32 (BitVec.ofNat 32 ws))) (hw1 : 262 ≤ ws) :
    ∀ K' : LmK, K' (.int .u32 (BitVec.ofNat 32 (ws - 262))) iposCTy
        { regs := r, stack := stk, mem := m, os := os } mv [] →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
        lmMaxDistE K' := by
  intro K' hk
  unfold lmMaxDistE
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  have harr : ∀ K2, vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.arrow (.paren (.var "s")) "w_size") K2 =
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.arrow (.var "s") "w_size") K2 := by
    intro K2; rw [vcExprR_arrow_mk, vcExprR_arrow_mk, vcExprR_paren_mk]
  rw [harr]
  refine lm_pure_arrow hs hx hmv (by deflate_schema_field_tac) rfl hws _ ?_
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  refine lm_vcBinary_i32_add rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk]
  refine lm_vcBinary_i32_add rfl rfl (by decide) ?_
  first | rw [lm_262] | erw [lm_262]
  refine lm_vcBinary_u32_sub_i32 rfl rfl ?_
  first | rw [lm_sub262 hw1] | erw [lm_sub262 hw1]
  refine vcCast_of_pure (lm_pureCast_int rfl) ?_
  first | rw [lm_bv32_ofInt_valIntNum] | erw [lm_bv32_ofInt_valIntNum]
  exact hk

theorem lm_decl_limit {strict : Bool} {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {r : RegEnv} {m : Mem} {os : OSState}
    {stBid : BlockId} {vals : FieldVals} {ws ss : Nat}
    (hs : StructAt prog.tags m stBid 0 internalStateSchema true vals)
    (hx : r.lookup "s" = some (.ptr stBid 0, .ptr defStateCTy))
    (hws : vals "w_size" = some (.int .u32 (BitVec.ofNat 32 ws))) (hw1 : 262 ≤ ws) (hw2 : ws < 2 ^ 32)
    (hss : vals "strstart" = some (.int .u32 (BitVec.ofNat 32 ss))) (hss2 : ss < 2 ^ 32)
    (hK : k.normal { regs := ("limit", .int .u32 (BitVec.ofNat 32 (lmLimit ss ws)), iposCTy) :: r, stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy k
      { regs := r, stack := [], mem := m, os := os }
      (.decl { name := "limit", ty := iposCTy, init? := some (.expr lmLimitE) }) := by
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  unfold lmLimitE
  rw [vcExprR_cond_mk, vcExprR_binary_mk]
  refine lm_pure_arrow hs hx List.not_mem_nil (by deflate_schema_field_tac) rfl hss _ ?_
  refine lm_maxdist hs hx List.not_mem_nil hws hw1 _ ?_
  refine lm_vcBinary_u32_cmp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_
  have hssn : (BitVec.ofNat 32 ss).toNat = ss := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hss2
  have hwsn : (BitVec.ofNat 32 (ws - 262)).toNat = ws - 262 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hssn, hwsn]
  by_cases hgt : ws - 262 < ss
  · have hc : Sem.cmpOrd .gt (ss : Int) ((ws - 262 : Nat) : Int) = true := by
      unfold Sem.cmpOrd; exact decide_eq_true (by omega)
    rw [hc]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcExprR_binary_mk]
    refine lm_pure_arrow hs hx List.not_mem_nil (by deflate_schema_field_tac) rfl hss _ ?_
    refine lm_maxdist hs hx List.not_mem_nil hws hw1 _ ?_
    refine lm_vcBinary_u32_sub_u32 rfl rfl ?_
    rw [lm_subss (by omega) (by omega)]
    refine vcCast_of_pure (lm_pureCast_int rfl) ⟨lm_sz_int rfl, lm_al_int rfl, rfl, ⟨_, rfl⟩,
      lm_vcBindVal_intro ?_⟩
    rw [vcDeclList_nil_mk]
    have hl : lmLimit ss ws = ss - (ws - 262) := by unfold lmLimit; simp [hgt]
    rw [hl] at hK
    first | (rw [lm_bv32_ofInt_valIntNum]; exact hK) | (erw [lm_bv32_ofInt_valIntNum]; exact hK)
  · have hc : Sem.cmpOrd .gt (ss : Int) ((ws - 262 : Nat) : Int) = false := by
      unfold Sem.cmpOrd; exact decide_eq_false (by omega)
    rw [hc]
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcExprR_lit_mk]
    refine vcCast_of_pure (lm_pureCast_int rfl) ⟨lm_sz_int rfl, lm_al_int rfl, rfl, ⟨_, rfl⟩,
      lm_vcBindVal_intro ?_⟩
    rw [vcDeclList_nil_mk]
    have hl : lmLimit ss ws = 0 := by unfold lmLimit; simp [hgt]
    rw [hl] at hK
    have h0 : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)) =
        BitVec.ofNat 32 0 := by rfl
    first | (rw [h0]; exact hK) | (erw [h0]; exact hK) | exact hK

end Zlib.Proof
