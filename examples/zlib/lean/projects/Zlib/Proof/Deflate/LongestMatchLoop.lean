import Zlib.Proof.Deflate.LongestMatch

/-!
# `longest_match`: outer loop body statements (`Zlib.Proof.DeflateLongestMatchLoop`)

Continuation of `Zlib.Proof.DeflateLongestMatch`: VC lemmas for the remaining statements of the
outer `do { ... } while` body of `longest_match`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Generic helpers -/

theorem lm_vcBindVal_intro {v : Val} {K : Val → Prop} (h : K v) : vcBindVal v K := by
  cases v <;> first | exact h | (intro _ h'; subst h'; exact h)

theorem lm_pureCast_int {target : CTy} {k k1 : IntKind} {bv : BitVec k1.bits}
    (ht : target.unqual = .int k) :
    vcPureCast? target (.int k1 bv) = some (.int k (BitVec.ofInt k.bits (valIntNum k1 bv))) := by
  unfold vcPureCast?
  simp [ht, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, valIntNum]

theorem lm_pureCast_ptr {target el : CTy} {b : BlockId} {off : Int64}
    (ht : target.unqual = .ptr el) :
    vcPureCast? target (.ptr b off) = some (.ptr b off) := by
  unfold vcPureCast?
  simp [ht, CTy.unqual, CTy.isVoid, CTy.intKind?]

theorem lm_pure_var {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {y : String} {v : Val} {ty : CTy}
    (hl : r.lookup y = some (v, ty)) (hsc : isScalarPlaceTy ty = true) (hy : y ∉ mv)
    (hv : v ≠ .undef) :
    ∀ K' : LmK, K' v ty.decay { regs := r, stack := stk, mem := m, os := os } mv mh →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
        (.var y) K' := by
  intro K' hK'
  rw [vcExprR_var_mk, hl]
  exact ⟨hsc, hy, hv, hK'⟩

theorem lm_pure_arrow {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {stBid : BlockId} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt prog.tags m stBid 0 internalStateSchema true vals)
    (hx : r.lookup "s" = some (.ptr stBid 0, .ptr defStateCTy)) (hmv : "s" ∉ mv)
    (hf : internalStateSchema.field? fld = some fd) (hna : isNonAggRvalTy fd.ty = true)
    (hv : vals fld = some v) :
    ∀ K' : LmK, K' v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv [] →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
        (.arrow (.var "s") fld) K' :=
  fun _ hk => sh1_vcExprR_arrow (s := { regs := r, stack := stk, mem := m, os := os }) hs hx rfl hmv rfl rfl
    hf hna (fun _ hp => absurd hp List.not_mem_nil) hv hk

/-- `x = rhs;` for a register `x` when `rhs` evaluates purely. -/
theorem lm_assign_pure {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {x : String} {rhs : CExpr} {oldV rv cv : Val} {lty rty : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : r.lookup x = some (oldV, lty)) (hnc : lty.isConst = false) (hx : x ∉ mv)
    (hrhs : ∀ K' : LmK, K' rv rty { regs := r, stack := stk, mem := m, os := os } mv [] →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
        rhs K')
    (hcast : vcPureCast? lty rv = some cv) (hst : ValScalarTyped lty cv)
    (hK : K { regs := r.set x cv lty, stack := stk, mem := m, os := os } (x :: mv) []) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os }
      mv [] (.assign .eq (.var x) rhs) K := by
  rw [vcExprDiscard_assign_var_mk, hl]
  refine hrhs _ ⟨hx, hnc, ?_⟩
  rw [hl, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  exact vcCast_of_pure hcast ⟨hst, lm_vcBindVal_intro hK⟩

/-! ## 2. `match = s->window + cur_match;` -/

def lmStmtMatchE : CExpr :=
  .assign .eq (.var "match") (.binary .add (.arrow (.var "s") "window") (.var "cur_match"))

theorem lm_st_match {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {stBid winBid : BlockId} {wblk : Block} {vals : FieldVals} {cm : Nat} {mt : Val}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hls : r.lookup "s" = some (.ptr stBid 0, .ptr defStateCTy))
    (hlm : r.lookup "match" = some (mt, .ptr bytefCTy))
    (hlc : r.lookup "cur_match" = some (.int .u32 (BitVec.ofNat 32 cm), iposCTy))
    (hs : StructAt prog.tags m stBid 0 internalStateSchema true vals)
    (hwin : vals "window" = some (.ptr winBid 0))
    (hb : m.blocks winBid = some wblk) (hcm : cm ≤ wblk.size) (hcm32 : cm < 2 ^ 32)
    (hK : K { regs := r.set "match" (.ptr winBid (Int64.ofNat cm)) (.ptr bytefCTy), stack := stk, mem := m, os := os } ["match"] []) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os }
      [] [] lmStmtMatchE K := by
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  unfold lmStmtMatchE
  refine lm_assign_pure (rv := .ptr winBid (Int64.ofNat cm)) (rty := .ptr bytefCTy) hlm rfl
    List.not_mem_nil ?_ (lm_pureCast_ptr rfl) (Or.inr ⟨_, _, rfl⟩) hK
  intro K' hK'
  rw [vcExprR_binary_mk]
  refine lm_pure_arrow hs hls List.not_mem_nil (by deflate_schema_field_tac) rfl hwin _ ?_
  refine lm_pure_var hlc rfl List.not_mem_nil Val.noConfusion _ ?_
  have h0 : (0 : Int64) = Int64.ofNat 0 := rfl
  rw [h0]
  refine lm_vcBinary_ptrAdd (d := cm) (o' := cm) hb (Nat.zero_le _) ?_ (by omega) (by omega)
    (by omega) hK'
  have : (BitVec.ofNat 32 cm).toNat = cm := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun n : Nat => (n : Int)) this

/-! ## 3. `scan += 2, match++;` -/

def lmStmtAdvE : CExpr :=
  .comma (.assign .addEq (.var "scan") (.lit 2)) (.incDec .postInc (.var "match"))

theorem lm_st_adv {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {wb : BlockId} {wblk : Block} {ss c : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlsc : r.lookup "scan" = some (.ptr wb (Int64.ofNat ss), .ptr bytefCTy))
    (hlm : r.lookup "match" = some (.ptr wb (Int64.ofNat c), .ptr bytefCTy))
    (hb : m.blocks wb = some wblk) (hss : ss + 2 ≤ wblk.size) (hc : c + 1 ≤ wblk.size)
    (hK : ∀ mv, K { regs := (r.set "scan" (.ptr wb (Int64.ofNat (ss + 2))) (.ptr bytefCTy)).set "match" (.ptr wb (Int64.ofNat (c + 1))) (.ptr bytefCTy), stack := stk, mem := m, os := os } mv []) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os }
      [] [] lmStmtAdvE K := by
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  unfold lmStmtAdvE
  rw [vcExprDiscard_comma_mk, vcExprDiscard_assign_var_mk, hlsc]
  try dsimp only [vcDiscardAssignVarCont]
  rw [vcExprR_lit_mk]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hlsc, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine ⟨Val.noConfusion, ?_⟩
  refine lm_vcBinary_ptrAdd (d := 2) (o' := ss + 2) hb (by omega) (by decide) (by omega) (by omega)
    (by omega) ?_
  refine vcCast_of_pure (lm_pureCast_ptr rfl) ⟨Or.inr ⟨_, _, rfl⟩, lm_vcBindVal_intro ?_⟩
  try dsimp only
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk,
    RegEnv.lookup_set_ne _ _ _ (by decide), hlm, vcIncDecVarCont_some]
  refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
  refine lm_vcBinary_ptrAdd (d := 1) (o' := c + 1) hb (by omega) (by decide) (by omega) (by omega)
    (by omega) ?_
  refine vcCast_of_pure (lm_pureCast_ptr rfl) ⟨Or.inr ⟨_, _, rfl⟩, lm_vcBindVal_intro ?_⟩
  exact hK _

/-! ## 4. `len = MAX_MATCH - (int)(strend - scan);` and `scan = strend - MAX_MATCH;` -/

def lmStmtLenE : CExpr :=
  .assign .eq (.var "len") (.binary .sub (.lit 258)
    (.cast (.int .i32) (.paren (.binary .sub (.var "strend") (.var "scan")))))

def lmStmtResetE : CExpr :=
  .assign .eq (.var "scan") (.binary .sub (.var "strend") (.lit 258))

theorem lm_vcBinary_ptrDiff {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {x y : Nat}
    {K : Val → CTy → Prop}
    (hb : m.blocks b = some blk) (hx : x ≤ blk.size) (hy : y ≤ blk.size) (hxy : y ≤ x)
    (hk : K (.int .i64 (BitVec.ofInt 64 ((x : Int) - y))) (.int .i64)) :
    vcBinary zlibPointerConfig tags m .sub (.ptr b (Int64.ofNat x)) (.ptr bytefCTy)
      (.ptr b (Int64.ofNat y)) (.ptr bytefCTy) K := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hxi := lm_ofNat_toInt (n := x) (by omega)
  have hyi := lm_ofNat_toInt (n := y) (by omega)
  change match Option.map (·, CTy.int .i64) (Sem.evalPtrDiff zlibPointerConfig tags m
      (.ptr b (Int64.ofNat x)) (.ptr b (Int64.ofNat y)) bytefCTy) with
    | some (rv, rt) => K rv rt | none => False
  have hsz : sizeofTy tags bytefCTy = 1 := by
    rw [← sizeofTy_unqual, show bytefCTy.unqual = .int .u8 from rfl, sizeofTy_int]; decide
  unfold Sem.evalPtrDiff
  simp only [beq_self_eq_true, guard_true, hb, bind, Option.bind, hxi, hyi, hsz]
  have hg2 : (decide (0 ≤ (x : Int)) && decide ((x : Int) ≤ (blk.size : Int)) &&
      decide (0 ≤ (y : Int)) && decide ((y : Int) ≤ (blk.size : Int))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hmax : max (1 : Int) ((1 : Nat) : Int) = 1 := by decide
  simp only [hg2, guard, ↓reduceIte, hmax, Int.emod_one, Int.ediv_one, beq_self_eq_true]
  have hrng : IntKind.i64.inRange ((x : Int) - y) = true := by
    unfold IntKind.inRange
    rw [show IntKind.i64.minVal = -9223372036854775808 from rfl,
      show IntKind.i64.maxVal = 9223372036854775807 from rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [Sem.ofIntExact, IntKind.signed, hrng, ↓reduceIte, Option.map]
  exact hk

theorem lm_i32_of_small_i64 {d : Nat} (hd : d ≤ 255) :
    BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i64 (BitVec.ofInt 64 (d : Int))) =
      BitVec.ofNat 32 d := by
  show BitVec.ofInt 32 (BitVec.ofInt 64 (d : Int)).toInt = BitVec.ofNat 32 d
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega), BitVec.ofInt_natCast]

theorem lm_len_bv {d : Nat} (hd : d ≤ 255) :
    BitVec.ofInt 32 258 - BitVec.ofNat 32 d = BitVec.ofNat 32 (258 - d) := by
  rw [show BitVec.ofInt 32 258 = BitVec.ofNat 32 258 from rfl]
  exact BitVec.ofNat_sub_ofNat_of_le 258 d (by omega) (by omega)

theorem lm_st_len {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {wb : BlockId} {wblk : Block} {x y : Nat} {lnv : Val}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlstr : r.lookup "strend" = some (.ptr wb (Int64.ofNat y), .ptr bytefCTy))
    (hlsc : r.lookup "scan" = some (.ptr wb (Int64.ofNat x), .ptr bytefCTy))
    (hll : r.lookup "len" = some (lnv, .int .i32))
    (hb : m.blocks wb = some wblk) (hy : y ≤ wblk.size) (hxy : x ≤ y) (hd : y - x ≤ 255)
    (hK : K { regs := r.set "len" (.int .i32 (BitVec.ofNat 32 (258 - (y - x)))) (.int .i32), stack := stk, mem := m, os := os } ["len"] []) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os }
      [] [] lmStmtLenE K := by
  unfold lmStmtLenE
  refine lm_assign_pure (rv := .int .i32 (BitVec.ofNat 32 (258 - (y - x)))) (rty := .int .i32) hll rfl
    List.not_mem_nil ?_ (lm_pureCast_int rfl) ⟨_, rfl⟩ ?_
  · intro K' hK'
    rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
    refine lm_pure_var hlstr rfl List.not_mem_nil Val.noConfusion _ ?_
    refine lm_pure_var hlsc rfl List.not_mem_nil Val.noConfusion _ ?_
    refine lm_vcBinary_ptrDiff hb hy (by omega) hxy ?_
    refine vcCast_of_pure (lm_pureCast_int rfl) ?_
    dsimp only
    rw [show ((y : Int) - x) = ((y - x : Nat) : Int) by omega, lm_i32_of_small_i64 hd]
    refine lm_vcBinary_i32_sub rfl rfl ?_ ?_
    · have h1 : (BitVec.ofInt IntKind.i32.bits 258).toInt = 258 := rfl
      have h2 := lm_toInt_ofNat_small (bl := y - x) (by omega)
      first | (erw [h1, h2]; omega) | (simp only [h1, h2]; omega) | (rw [h2]; erw [h1]; omega)
    · first | (erw [lm_len_bv hd]; exact hK') | (rw [show (BitVec.ofInt IntKind.i32.bits 258) = BitVec.ofInt 32 258 from rfl, lm_len_bv hd]; exact hK')
  · have hcv : BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofNat 32 (258 - (y - x)))) =
        BitVec.ofNat 32 (258 - (y - x)) := by
      show BitVec.ofInt 32 (BitVec.ofNat 32 (258 - (y - x))).toInt = _
      exact BitVec.ofInt_toInt
    rw [hcv]; exact hK

theorem lm_st_reset {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {wb : BlockId} {wblk : Block} {ss x : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlstr : r.lookup "strend" = some (.ptr wb (Int64.ofNat (ss + 258)), .ptr bytefCTy))
    (hlsc : r.lookup "scan" = some (.ptr wb (Int64.ofNat x), .ptr bytefCTy))
    (hb : m.blocks wb = some wblk) (hy : ss + 258 ≤ wblk.size)
    (hK : K { regs := r.set "scan" (.ptr wb (Int64.ofNat ss)) (.ptr bytefCTy), stack := stk, mem := m, os := os } ["scan"] []) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os }
      [] [] lmStmtResetE K := by
  unfold lmStmtResetE
  refine lm_assign_pure (rv := .ptr wb (Int64.ofNat ss)) (rty := .ptr bytefCTy) hlsc rfl
    List.not_mem_nil ?_ (lm_pureCast_ptr rfl) (Or.inr ⟨_, _, rfl⟩) hK
  intro K' hK'
  rw [vcExprR_binary_mk]
  refine lm_pure_var hlstr rfl List.not_mem_nil Val.noConfusion _ ?_
  rw [vcExprR_lit_mk]
  exact lm_vcBinary_ptrSub (d := 258) (o' := ss) hb hy rfl (by decide) (by omega) (by omega)
    (by omega) hK'

/-! ## 5. Comparisons on `int` -/

theorem lm_vcBinary_i32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    {x y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .i32) (ht2 : t2.intKind? = some .i32)
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {K : Val → CTy → Prop}
    (hK : K (.int .i32 (if Sem.cmpOrd op x.toInt y.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i32 x) t1 (.int .i32 y) t2 K := by
  have hid : ∀ z : BitVec 32, BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 z) = z := fun z => by
    show BitVec.ofInt 32 z.toInt = z
    exact BitVec.ofInt_toInt
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only
    rw [show IntKind.i32.usualArith .i32 = .i32 from rfl, hid, hid]
    exact ⟨trivial, hK⟩

/-! ## 6. `if (len > best_len) { s->match_start = cur_match; best_len = len; ... }` -/

theorem lm_exitBlock_same (s : SymState) {n l : Nat} (hn : s.regs.length = n) (hl : s.stack.length = l) :
    s.exitBlock n l = s := by
  obtain ⟨regs, stk, mem, os⟩ := s
  simp only at hn hl
  subst hn hl
  simp [SymState.exitBlock]

theorem lm_i32_id (z : BitVec 32) : BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 z) = z := by
  show BitVec.ofInt 32 z.toInt = z
  exact BitVec.ofInt_toInt

theorem lm_shb_block_eq {tags : TypeEnv} {mI m : Mem} {osI os : OSState} {b x : BlockId}
    {schema : StructSchema} {vals : FieldVals} {written : List String}
    (shb : SymHeap1B tags mI osI m os b 0 schema vals written) (hne : x ≠ b)
    (hx : (mI.blocks x).isSome = true) : m.blocks x = mI.blocks x := by
  refine shb.sh.eff.2.2.1 x hx ?_ id id
  rintro ⟨r, hr, hrb⟩
  simp only [List.mem_singleton] at hr
  subst hr
  exact hne hrb.symm

/-- `x = <u8 read>;` for a `Byte` register `x`. -/
theorem lm_assign_u8 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {x : String} {rhs : CExpr} {oldV : Val}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : r.lookup x = some (oldV, byteCTy)) (hx : x ∉ mv)
    (hrhs : ∀ K' : LmK, (∀ v : BitVec 8, K' (.int .u8 v) (.int .u8) { regs := r, stack := stk, mem := m, os := os } mv []) →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
        rhs K')
    (hK : ∀ a : BitVec 8, K { regs := r.set x (.int .u8 a) byteCTy, stack := stk, mem := m, os := os } (x :: mv) []) :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os }
      mv [] (.assign .eq (.var x) rhs) K := by
  rw [vcExprDiscard_assign_var_mk, hl]
  refine hrhs _ (fun v => ⟨hx, rfl, ?_⟩)
  rw [hl, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  exact vcCast_of_pure (lm_pureCast_int rfl) ⟨⟨_, rfl⟩, lm_vcBindVal_intro (hK _)⟩

def lmUpdBlock : List AnnStmt :=
  [.expr (.assign .eq (.arrow (.var "s") "match_start") (.var "cur_match")),
   .expr (.assign .eq (.var "best_len") (.var "len")),
   .ifStmt (.binary .ge (.var "len") (.var "nice_match")) .breakStmt none,
   .expr (.assign .eq (.var "scan_end1") (.index (.var "scan") (.binary .sub (.var "best_len") (.lit 1)))),
   .expr (.assign .eq (.var "scan_end") (.index (.var "scan") (.var "best_len")))]

def lmUpdAnn : AnnStmt :=
  .ifStmt (.binary .gt (.var "len") (.var "best_len")) (.block lmUpdBlock) none

theorem lm_st_upd {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {stk : Env} {m mI : Mem} {os osI : OSState}
    {stBid winBid : BlockId} {wblk : Block} {vals : FieldVals} {written : List String}
    {cm L bl ss lim : Nat} {nv : BitVec 32} {e1 e0 : Val}
    (hls : r.lookup "s" = some (.ptr stBid 0, .ptr defStateCTy))
    (hlc : r.lookup "cur_match" = some (.int .u32 (BitVec.ofNat 32 cm), iposCTy))
    (hll : r.lookup "len" = some (.int .i32 (BitVec.ofNat 32 L), .int .i32))
    (hlb : r.lookup "best_len" = some (.int .i32 (BitVec.ofNat 32 bl), .int .i32))
    (hln : r.lookup "nice_match" = some (.int .i32 nv, .int .i32))
    (hlsc : r.lookup "scan" = some (.ptr winBid (Int64.ofNat ss), .ptr bytefCTy))
    (hlse1 : r.lookup "scan_end1" = some (e1, byteCTy))
    (hlse : r.lookup "scan_end" = some (e0, byteCTy))
    (shb : SymHeap1B prog.tags mI osI m os stBid 0 internalStateSchema vals written)
    (hb : mI.blocks winBid = some wblk) (hne : winBid ≠ stBid)
    (hlim : lim ≤ wblk.size) (hinit : ∀ j < lim, ∃ u : UInt8, wblk.bytes j = .byte u)
    (hL : L ≤ 258) (hL3 : 1 ≤ L) (hbl : bl ≤ 258) (hss : ss + 259 ≤ lim)
    (hle : ¬ bl < L → k.normal { regs := r, stack := stk, mem := m, os := os })
    (hgt : bl < L → ∀ m', SymHeap1B prog.tags mI osI m' os stBid 0 internalStateSchema
        (vals.set "match_start" (.int .u32 (BitVec.ofNat 32 cm))) ("match_start" :: written) →
      MemMutRange m m' stBid 176 180 →
      k.onBreak { regs := r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32), stack := stk, mem := m', os := os } ∧
      ∀ a b : BitVec 8, k.normal { regs := ((r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32)).set "scan_end1" (.int .u8 a) byteCTy).set "scan_end" (.int .u8 b) byteCTy, stack := stk, mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy k
      { regs := r, stack := stk, mem := m, os := os } lmUpdAnn := by
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  unfold lmUpdAnn
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine lm_pure_var hll rfl List.not_mem_nil Val.noConfusion _ ?_
  refine lm_pure_var hlb rfl List.not_mem_nil Val.noConfusion _ ?_
  refine lm_vcBinary_i32_cmp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_
  rw [lm_toInt_ofNat_small hL, lm_toInt_ofNat_small hbl]
  by_cases hcn : ¬ bl < L
  · have hc := hcn
    have hcf : Sem.cmpOrd .gt (L : Int) (bl : Int) = false := by
      unfold Sem.cmpOrd; exact decide_eq_false (by omega)
    rw [hcf]
    exact vcBranch_int_eq_zero rfl (hle hc)
  have hc : bl < L := Classical.not_not.mp hcn
  have hct : Sem.cmpOrd .gt (L : Int) (bl : Int) = true := by
    unfold Sem.cmpOrd; exact decide_eq_true (by omega)
  rw [hct]
  refine vcBranch_int_ne_zero (by decide) ?_
  have hrl := RegEnv.length_set r "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32)
  unfold lmUpdBlock
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  -- s->match_start = cur_match;
  refine sh1_vcExprDiscard_assign_arrow (s := { regs := r, stack := stk, mem := m, os := os })
    shb.sh.sAt hls rfl List.not_mem_nil rfl rfl (by deflate_schema_field_tac) rfl ?_
  refine lm_pure_var hlc rfl List.not_mem_nil Val.noConfusion _ ?_
  have hc32 : vcPureCast? (.typedef "uInt" (.int .u32)) (.int .u32 (BitVec.ofNat 32 cm)) =
      some (.int .u32 (BitVec.ofNat 32 cm)) := by
    refine (lm_pureCast_int (target := .typedef "uInt" (.int .u32)) (k := .u32) (k1 := .u32)
      (bv := BitVec.ofNat 32 cm) rfl).trans ?_
    rw [lm_bv32_ofInt_valIntNum]
  have hfield : internalStateSchema.field? "match_start" =
      some ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩ := by deflate_schema_field_tac
  refine shb.sh.sAt.vc_write_match_at hfield rfl (by decide) (fun _ hm => nomatch hm) ?_
  unfold vcCast
  rw [hc32]
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hwrite => ?_⟩
  have shb' := shb.step_writeField hfield hs' hwrite
  obtain ⟨hbrk, hnorm⟩ := hgt hc m' shb' hwrite
  have hbw : m'.blocks winBid = some wblk := (lm_shb_block_eq shb' hne (by simp [hb])).trans hb
  dsimp only
  -- best_len = len;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine lm_assign_pure hlb rfl List.not_mem_nil (lm_pure_var hll rfl List.not_mem_nil Val.noConfusion)
    (lm_pureCast_int rfl) ⟨_, rfl⟩ ?_
  rw [lm_i32_id]
  dsimp only
  -- if (len >= nice_match) break;
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  have hll' := RegEnv.lookup_set_ne r (x := "best_len") (y := "len") (.int .i32 (BitVec.ofNat 32 L)) (.int .i32) (by decide)
  have hln' := RegEnv.lookup_set_ne r (x := "best_len") (y := "nice_match") (.int .i32 (BitVec.ofNat 32 L)) (.int .i32) (by decide)
  rw [hll] at hll'
  rw [hln] at hln'
  refine lm_pure_var hll' rfl List.not_mem_nil Val.noConfusion _ ?_
  refine lm_pure_var hln' rfl List.not_mem_nil Val.noConfusion _ ?_
  refine lm_vcBinary_int_cmp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (fun bv => ?_)
  refine lm_vcBranch_both rfl ?_ ?_
  · rw [vcStmtGen_breakStmt_mk]
    dsimp only
    rw [lm_exitBlock_same _ (by simp) rfl]
    exact hbrk
  dsimp only
  -- scan_end1 = scan[best_len - 1];
  have hlb2 : (r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32)).lookup "best_len" =
      some (.int .i32 (BitVec.ofNat 32 L), .int .i32) := RegEnv.lookup_set_eq _ hlb
  have hlsc2 : (r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32)).lookup "scan" =
      some (.ptr winBid (Int64.ofNat ss), .ptr bytefCTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlsc
  have hlse12 : (r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32)).lookup "scan_end1" =
      some (e1, byteCTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlse1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨u1, hu1⟩ := hinit (ss + L - 1) (by omega)
  obtain ⟨u2, hu2⟩ := hinit (ss + L) (by omega)
  refine lm_assign_u8 hlse12 List.not_mem_nil (fun K' hK' => lm_vc_index_u8 hlsc2 List.not_mem_nil
    (lm_idx_sub_one hlb2 hL) (lm_toInt_sub_one hL) hbw (by omega) (by omega) (by omega)
    (by rw [show ((ss : Int) + ((L : Int) - 1)).toNat = ss + L - 1 by omega]; exact hu1) hK') ?_
  intro a
  dsimp only
  -- scan_end = scan[best_len];
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  have hlb3 := RegEnv.lookup_set_ne (r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32))
    (x := "scan_end1") (y := "best_len") (.int .u8 a) byteCTy (by decide)
  have hlsc3 := RegEnv.lookup_set_ne (r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32))
    (x := "scan_end1") (y := "scan") (.int .u8 a) byteCTy (by decide)
  have hlse3 := RegEnv.lookup_set_ne (r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32))
    (x := "scan_end1") (y := "scan_end") (.int .u8 a) byteCTy (by decide)
  rw [hlb2] at hlb3
  rw [hlsc2] at hlsc3
  have hlse_b : (r.set "best_len" (.int .i32 (BitVec.ofNat 32 L)) (.int .i32)).lookup "scan_end" =
      some (e0, byteCTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlse
  rw [hlse_b] at hlse3
  refine lm_assign_u8 hlse3 List.not_mem_nil (fun K' hK' => lm_vc_index_u8 hlsc3 List.not_mem_nil
    (lm_idx_var_i32 hlb3 List.not_mem_nil) (lm_toInt_ofNat_small hL) hbw (by omega) (by omega) (by omega)
    (by rw [show ((ss : Int) + (L : Int)).toNat = ss + L by omega]; exact hu2) hK') ?_
  intro b
  dsimp only
  rw [lm_exitBlock_same _ (by simp [hrl]) rfl]
  exact hnorm a b

/-! ## 7. Loop context, iteration state and outer invariant -/

/-- Register file of `longest_match` after its 12 declarations. -/
def lmRegs (se se1 strend wmask prev limit nice bl len mt scan ch cur sp : Val) : RegEnv :=
  [("scan_end", se, byteCTy), ("scan_end1", se1, byteCTy), ("strend", strend, .ptr bytefCTy),
   ("wmask", wmask, uIntCTy), ("prev", prev, .ptr posfCTy), ("limit", limit, iposCTy),
   ("nice_match", nice, .int .i32), ("best_len", bl, .int .i32), ("len", len, .int .i32),
   ("match", mt, .ptr bytefCTy), ("scan", scan, .ptr bytefCTy), ("chain_length", ch, .int .u32),
   ("cur_match", cur, iposCTy), ("s", sp, .ptr defStateCTy)]

local macro "lm_reg_tac" : tactic => `(tactic|
  (simp only [lmRegs, lmSetSM, RegEnv.lookup_cons, RegEnv.set_cons, RegEnv.lookup_nil,
     string_beq_eq_decide, String.reduceEq, decide_true, decide_false, beq_self_eq_true,
     Bool.false_eq_true, ↓reduceIte]; try rfl))

structure LmCtx where
  stBid : BlockId
  winBid : BlockId
  prevBid : BlockId
  headBid : BlockId
  wblk : Block
  pblk : Block
  ss : Nat
  wb : Nat
  lim : Nat
  hsize : Nat
  prevLen : Nat
  look : Nat
  nv : BitVec 32
  m0 : Mem
  os0 : OSState
  fv0 : FieldVals

def LmCtxOk (prog : Prog) (c : LmCtx) : Prop :=
  c.m0.blocks c.winBid = some c.wblk ∧ c.lim ≤ c.wblk.size ∧
  (∀ j < c.lim, ∃ u : UInt8, c.wblk.bytes j = .byte u) ∧ c.ss + 259 ≤ c.lim ∧
  c.m0.blocks c.prevBid = some c.pblk ∧ 2 * 2 ^ c.wb ≤ c.pblk.size ∧ 9 ≤ c.wb ∧ c.wb ≤ 15 ∧
  c.winBid ≠ c.stBid ∧ c.prevBid ≠ c.stBid ∧ c.ss < 2 ^ 31 ∧ c.prevLen ≤ 258 ∧
  (∀ p, PrevReachable prog.tags c.m0 c.headBid c.prevBid c.hsize (2 ^ c.wb) c.ss p →
    ∃ pv : BitVec 16, Sem.readVal prog.tags c.m0 c.prevBid (Int64.ofNat (2 * (p % 2 ^ c.wb))) (.int .u16) =
      some (.int .u16 pv) ∧ pv.toNat < p) ∧
  StructAt prog.tags c.m0 c.stBid 0 internalStateSchema true c.fv0 ∧
  c.fv0 "window" = some (.ptr c.winBid 0) ∧
  readNatField? prog.tags c.m0 (.ptr c.stBid 0) "internal_state" "strstart" = some c.ss ∧
  readNatField? prog.tags c.m0 (.ptr c.stBid 0) "internal_state" "prev_length" = some c.prevLen ∧
  readNatField? prog.tags c.m0 (.ptr c.stBid 0) "internal_state" "w_size" = some (2 ^ c.wb) ∧
  readNatField? prog.tags c.m0 (.ptr c.stBid 0) "internal_state" "lookahead" = some c.look ∧
  c.fv0 "lookahead" = some (.int .u32 (BitVec.ofNat 32 c.look)) ∧
  (∃ ms0, c.fv0 "match_start" = some (.int .u32 (BitVec.ofNat 32 ms0)))

def lmCRegs (c : LmCtx) (se se1 : BitVec 8) (bl : Nat) (ln mt : Val) (ch : BitVec 32) (cm : Nat) : RegEnv :=
  lmRegs (.int .u8 se) (.int .u8 se1) (.ptr c.winBid (Int64.ofNat (c.ss + 258)))
    (.int .u32 (BitVec.ofNat 32 (2 ^ c.wb - 1))) (.ptr c.prevBid 0)
    (.int .u32 (BitVec.ofNat 32 (lmLimit c.ss (2 ^ c.wb)))) (.int .i32 c.nv)
    (.int .i32 (BitVec.ofNat 32 bl)) ln mt (.ptr c.winBid (Int64.ofNat c.ss)) (.int .u32 ch)
    (.int .u32 (BitVec.ofNat 32 cm)) (.ptr c.stBid 0)

/-- State at the head of / after one iteration of the outer loop. -/
def LmIter (prog : Prog) (c : LmCtx) (bl cm : Nat) (s : SymState) : Prop :=
  ∃ (se se1 : BitVec 8) (ln mt : Val) (ch : BitVec 32) (fv : FieldVals) (written : List String),
    s.regs = lmCRegs c se se1 bl ln mt ch cm ∧ s.stack = [] ∧ s.os = c.os0 ∧
    MemMutRange c.m0 s.mem c.stBid 176 180 ∧
    SymHeap1B prog.tags c.m0 c.os0 s.mem c.os0 c.stBid 0 internalStateSchema fv written ∧
    (∀ f, f ≠ "match_start" → fv f = c.fv0 f) ∧
    c.prevLen ≤ bl ∧ bl ≤ 258 ∧
    (c.prevLen < bl → ∃ ms, fv "match_start" = some (.int .u32 (BitVec.ofNat 32 ms)) ∧
      0 < ms ∧ ms < c.ss ∧ c.ss - ms ≤ 2 ^ c.wb - 262) ∧
    (∃ ms, fv "match_start" = some (.int .u32 (BitVec.ofNat 32 ms))) ∧
    (∀ w ∈ written, w = "match_start")

def LmChain (prog : Prog) (c : LmCtx) (cm : Nat) : Prop :=
  PrevReachable prog.tags c.m0 c.headBid c.prevBid c.hsize (2 ^ c.wb) c.ss cm ∧
  0 < cm ∧ cm < c.ss ∧ c.ss - cm ≤ 2 ^ c.wb - 262

def lmOuterMeas (s : SymState) : Nat :=
  match s.regs.lookup "cur_match" with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

def lmOuterInv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ c : LmCtx, LmCtxOk prog c ∧ c.m0 = s0.mem ∧ c.os0 = s0.os ∧
    s0.regs.lookup "s" = some (.ptr c.stBid 0, .ptr defStateCTy) ∧
    LmChain prog c n ∧ ∃ bl, LmIter prog c bl n s1

def LmDone (prog : Prog) (s0 : SymState) (s : SymState) : Prop :=
  ∃ c : LmCtx, LmCtxOk prog c ∧ c.m0 = s0.mem ∧ c.os0 = s0.os ∧
    s0.regs.lookup "s" = some (.ptr c.stBid 0, .ptr defStateCTy) ∧ ∃ bl cm, LmIter prog c bl cm s

theorem lm_lmLimit_lt {ss w : Nat} (hss : ss < 2 ^ 31) : lmLimit ss w < 2 ^ 32 := by
  unfold lmLimit; split <;> omega

theorem lm_outerMeas_eq {c : LmCtx} {se se1 : BitVec 8} {bl : Nat} {ln mt : Val} {ch : BitVec 32} {cm : Nat}
    {stk : Env} {m : Mem} {os : OSState} (hcm : cm < 2 ^ 32) :
    lmOuterMeas { regs := lmCRegs c se se1 bl ln mt ch cm, stack := stk, mem := m, os := os } = cm := by
  unfold lmOuterMeas lmCRegs
  simp only [lmRegs, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mod_eq_of_lt hcm

theorem lm_pow_wb_facts {wb : Nat} (h9 : 9 ≤ wb) (h15 : wb ≤ 15) :
    512 ≤ 2 ^ wb ∧ 2 ^ wb ≤ 32768 := by
  constructor
  · calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ wb := Nat.pow_le_pow_right (by decide) h9
  · calc 2 ^ wb ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
      _ = 32768 := by decide

/-- The outer loop condition, re-establishing the invariant on a chain step. -/
theorem lm_after_body {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {k : ContPost}
    {s0 : SymState} {c : LmCtx} {bl cm : Nat} {m : Mem} {r : RegEnv}
    (hc : LmCtxOk prog c) (hm0 : c.m0 = s0.mem) (hos0 : c.os0 = s0.os)
    (hsr : s0.regs.lookup "s" = some (.ptr c.stBid 0, .ptr defStateCTy))
    (hch : LmChain prog c cm) (hit : LmIter prog c bl cm { regs := r, stack := [], mem := m, os := c.os0 })
    (hpost : ∀ s, LmDone prog s0 s → k.normal s) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := [], mem := m, os := c.os0 } [] []
      (lmOuterCondE (.lit 0))
      (lmKB (fun s3 => lmOuterMeas s3 < cm ∧ lmOuterInv prog s0 (lmOuterMeas s3) s3) k.normal) := by
  obtain ⟨hwb, hlimsz, hinit, hsslim, hpb, hpsz, hw9, hw15, hnew, hnep, hss31, hpl, hvalid, _⟩ := hc
  obtain ⟨se, se1, ln, mt, ch, fv, written, hr, -, -, hrange, shb, hfv, hbl0, hbl1, hms⟩ := hit
  simp only at hr
  subst hr
  obtain ⟨hreach, hcm0, hcmss, hcmd⟩ := hch
  obtain ⟨pv, hrd0, hpvlt⟩ := hvalid cm hreach
  have hpw := lm_pow_wb_facts hw9 hw15
  have hpbm : m.blocks c.prevBid = some c.pblk :=
    (lm_shb_block_eq shb hnep (by simp [hpb])).trans hpb
  have hrd : Sem.readVal prog.tags m c.prevBid (Int64.ofNat (2 * (cm % 2 ^ c.wb))) (.int .u16) =
      some (.int .u16 pv) := by
    rw [readVal_eq_of_blocks_eq prog.tags ((lm_shb_block_eq shb hnep (by simp [hpb])))]; exact hrd0
  have hpv32 : pv.toNat < 2 ^ 32 := Nat.lt_trans pv.isLt (by decide)
  refine lm_outer_cond (prevBid := c.prevBid) (pblk := c.pblk) (cm := cm) (wb := c.wb)
    (lim := lmLimit c.ss (2 ^ c.wb)) (pv := pv) (ch := ch)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    (by omega) (by omega) (lm_lmLimit_lt hss31) hpbm hpsz hrd ?_ ?_
  · intro hle
    apply hpost
    refine ⟨c, ⟨hwb, hlimsz, hinit, hsslim, hpb, hpsz, hw9, hw15, hnew, hnep, hss31, hpl, hvalid, ?_⟩,
      hm0, hos0, hsr, bl, pv.toNat, se, se1, ln, mt, ch, fv, written, ?_, rfl, rfl, hrange, shb, hfv, hbl0, hbl1, hms⟩
    · assumption
    · unfold lmCRegs; lm_reg_tac
  · intro hgt ch'
    have hstep := lm_chain_step hreach hrd0 hpvlt (by omega) hgt
    have hmeas : lmOuterMeas { regs := (lmCRegs c se se1 bl ln mt ch cm |>.set "cur_match"
        (.int .u32 (BitVec.ofNat 32 pv.toNat)) iposCTy).set "chain_length" (.int .u32 ch') (.int .u32), stack := [], mem := m, os := c.os0 } = pv.toNat := by
      have he : (lmCRegs c se se1 bl ln mt ch cm |>.set "cur_match"
          (.int .u32 (BitVec.ofNat 32 pv.toNat)) iposCTy).set "chain_length" (.int .u32 ch') (.int .u32) =
          lmCRegs c se se1 bl ln mt ch' pv.toNat := by unfold lmCRegs; lm_reg_tac
      rw [he]; exact lm_outerMeas_eq hpv32
    have he2 : (lmCRegs c se se1 bl ln mt ch cm |>.set "cur_match"
        (.int .u32 (BitVec.ofNat 32 pv.toNat)) iposCTy).set "chain_length" (.int .u32 ch') (.int .u32) =
        lmCRegs c se se1 bl ln mt ch' pv.toNat := by unfold lmCRegs; lm_reg_tac
    refine ⟨⟨by rw [hmeas]; omega, ?_⟩, ?_⟩
    · rw [hmeas]
      refine ⟨c, ⟨hwb, hlimsz, hinit, hsslim, hpb, hpsz, hw9, hw15, hnew, hnep, hss31, hpl, hvalid, ?_⟩,
        hm0, hos0, hsr, ⟨hstep.1, hstep.2⟩, bl, se, se1, ln, mt, ch', fv, written, he2, rfl, rfl, hrange, shb, hfv,
        hbl0, hbl1, hms⟩
      assumption
    · apply hpost
      refine ⟨c, ⟨hwb, hlimsz, hinit, hsslim, hpb, hpsz, hw9, hw15, hnew, hnep, hss31, hpl, hvalid, ?_⟩,
        hm0, hos0, hsr, bl, pv.toNat, se, se1, ln, mt, ch', fv, written, he2, rfl, rfl, hrange, shb, hfv, hbl0, hbl1, hms⟩
      assumption

/-! ## 8. Outer loop body and the outer `do-while` -/

def lmBodyAnn : AnnStmt :=
  .block [.expr lmStmtMatchE, .ifStmt lmContTestE .continueStmt none, .expr lmStmtAdvE,
    .doWhileLoop (.block []) lmInnerCondE lmInnerInv lmInnerMeas, .expr lmStmtLenE,
    .expr lmStmtResetE, lmUpdAnn]

theorem lm_body {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {kb : ContPost}
    {c : LmCtx} {bl cm : Nat} {r : RegEnv} {m : Mem}
    (hc : LmCtxOk prog c) (hch : LmChain prog c cm)
    (hit : LmIter prog c bl cm { regs := r, stack := [], mem := m, os := c.os0 })
    (hnext : ∀ bl' s, LmIter prog c bl' cm s → kb.normal s ∧ kb.onContinue s)
    (hbrk : ∀ bl' cm' s, LmIter prog c bl' cm' s → kb.onBreak s) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy kb
      { regs := r, stack := [], mem := m, os := c.os0 } lmBodyAnn := by
  obtain ⟨hwb, hlimsz, hinit, hsslim, hpb, hpsz, hw9, hw15, hnew, hnep, hss31, hpl, hvalid, hst0,
    hwinf, _⟩ := hc
  obtain ⟨se, se1, ln, mt, ch, fv, written, hr, -, -, hrange, shb, hfv, hbl0, hbl1, hms, hex, hwr⟩ := hit
  simp only at hr
  subst hr
  obtain ⟨hreach, hcm0, hcmss, hcmd⟩ := hch
  have hszlt := c.wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hwm : m.blocks c.winBid = some c.wblk := (lm_shb_block_eq shb hnew (by simp [hwb])).trans hwb
  have hwin : fv "window" = some (.ptr c.winBid 0) := (hfv "window" (by decide)).trans hwinf
  have hnN : ∀ bl' s, LmIter prog c bl' cm s → kb.normal s := fun bl' s hs => (hnext bl' s hs).1
  have hnC : ∀ bl' s, LmIter prog c bl' cm s → kb.onContinue s := fun bl' s hs => (hnext bl' s hs).2
  unfold lmBodyAnn
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine lm_st_match (stBid := c.stBid) (winBid := c.winBid) (cm := cm)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    shb.sh.sAt hwin hwm (by omega) (by omega) ?_
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine lm_cont_test (wb := c.winBid) (ss := c.ss) (cm := cm) (bl := bl) (lim := c.lim)
    (se := se) (se1 := se1)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    hwm hlimsz hinit (by omega) hcmss hbl1 hsslim ?_ ?_ ?_
  · dsimp only
    rw [vcStmtGen_continueStmt_mk]
    dsimp only
    rw [lm_exitBlock_same _ (by simp [lmCRegs, lmRegs]) rfl]
    refine hnC bl _ ⟨se, se1, ln, .ptr c.winBid (Int64.ofNat cm), ch, fv, written, ?_, rfl, rfl, hrange, shb,
      hfv, hbl0, hbl1, hms, hex, hwr⟩
    unfold lmCRegs; lm_reg_tac
  · dsimp only [lmStM]
    rw [vcStmtGen_continueStmt_mk]
    dsimp only
    rw [lm_exitBlock_same _ (by simp [lmCRegs, lmRegs]) rfl]
    refine hnC bl _ ⟨se, se1, ln, .ptr c.winBid (Int64.ofNat (cm + 1)), ch, fv, written, ?_, rfl, rfl, hrange,
      shb, hfv, hbl0, hbl1, hms, hex, hwr⟩
    unfold lmCRegs; lm_reg_tac
  dsimp only [lmStM]
  -- scan += 2, match++;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine lm_st_adv (wb := c.winBid) (ss := c.ss) (c := cm + 1)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac) hwm (by omega) (by omega)
    (fun mv => ?_)
  dsimp only
  rw [vcStmtListGen_cons_mk]
  -- inner loop
  refine lm_inner_doWhile (wb := c.winBid) (wblk := c.wblk) (a := c.ss + 2) (c := cm + 1 + 1)
    (lim := c.lim) (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    (by rw [show c.ss + 2 + 256 = c.ss + 258 by omega]; unfold lmCRegs; lm_reg_tac)
    hwm hlimsz hinit (by omega) (by omega) (fun i hi1 hi2 => ?_)
  dsimp only
  -- len = MAX_MATCH - (int)(strend - scan);
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine lm_st_len (wb := c.winBid) (x := c.ss + 2 + i) (y := c.ss + 258) (lnv := ln)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    hwm (by omega) (by omega) (by omega) ?_
  dsimp only
  -- scan = strend - MAX_MATCH;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine lm_st_reset (wb := c.winBid) (ss := c.ss) (x := c.ss + 2 + i)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac) hwm (by omega) ?_
  dsimp only
  -- if (len > best_len) { ... }
  rw [vcStmtListGen_singleton_mk]
  have hLeq : 258 - (c.ss + 258 - (c.ss + 2 + i)) = i + 2 := by omega
  rw [hLeq]
  refine lm_st_upd (stBid := c.stBid) (winBid := c.winBid) (cm := cm) (L := i + 2) (bl := bl)
    (ss := c.ss) (lim := c.lim) (nv := c.nv)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    (by unfold lmCRegs; lm_reg_tac) (by unfold lmCRegs; lm_reg_tac)
    shb hwb hnew hlimsz hinit (by omega) (by omega) hbl1 hsslim ?_ ?_
  · intro _
    dsimp only
    rw [lm_exitBlock_same _ (by simp [lmCRegs, lmRegs, lmSetSM]) rfl]
    refine hnN bl _ ⟨se, se1, .int .i32 (BitVec.ofNat 32 (i + 2)),
      .ptr c.winBid (Int64.ofNat (cm + 1 + 1 + i)), ch, fv, written, ?_, rfl, rfl, hrange, shb,
      hfv, hbl0, hbl1, hms, hex, hwr⟩
    unfold lmCRegs; lm_reg_tac
  · intro hlt m' shb' hwrite
    have hfv' : ∀ f, f ≠ "match_start" →
        (fv.set "match_start" (.int .u32 (BitVec.ofNat 32 cm))) f = c.fv0 f := fun f hf =>
      (fieldVals_set_ne_dw fv _ hf).trans (hfv f hf)
    have hms' : c.prevLen < i + 2 → ∃ ms, (fv.set "match_start" (.int .u32 (BitVec.ofNat 32 cm)))
        "match_start" = some (.int .u32 (BitVec.ofNat 32 ms)) ∧ 0 < ms ∧ ms < c.ss ∧
        c.ss - ms ≤ 2 ^ c.wb - 262 := fun _ => ⟨cm, FieldVals.set_self _ _ _, hcm0, hcmss, hcmd⟩
    refine ⟨?_, fun a b => ?_⟩
    · dsimp only
      rw [lm_exitBlock_same _ (by simp [lmCRegs, lmRegs, lmSetSM]) rfl]
      refine hbrk (i + 2) cm _ ⟨se, se1, .int .i32 (BitVec.ofNat 32 (i + 2)),
        .ptr c.winBid (Int64.ofNat (cm + 1 + 1 + i)), ch, _, _, ?_, rfl, rfl, hrange.trans hwrite, shb',
        hfv', by omega, by omega, hms', ⟨cm, FieldVals.set_self _ _ _⟩,
        fun w hw => by rcases List.mem_cons.mp hw with h | h; exact h; exact hwr w h⟩
      unfold lmCRegs; lm_reg_tac
    · dsimp only
      rw [lm_exitBlock_same _ (by simp [lmCRegs, lmRegs, lmSetSM]) rfl]
      refine hnN (i + 2) _ ⟨b, a, .int .i32 (BitVec.ofNat 32 (i + 2)),
        .ptr c.winBid (Int64.ofNat (cm + 1 + 1 + i)), ch, _, _, ?_, rfl, rfl, hrange.trans hwrite, shb',
        hfv', by omega, by omega, hms', ⟨cm, FieldVals.set_self _ _ _⟩,
        fun w hw => by rcases List.mem_cons.mp hw with h | h; exact h; exact hwr w h⟩
      unfold lmCRegs; lm_reg_tac

theorem lm_outer_doWhile {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {k : ContPost} {r : RegEnv} {m : Mem} {os : OSState}
    (hinit : lmOuterInv prog { regs := r, stack := [], mem := m, os := os }
      (lmOuterMeas { regs := r, stack := [], mem := m, os := os }) { regs := r, stack := [], mem := m, os := os })
    (hpost : ∀ s, LmDone prog { regs := r, stack := [], mem := m, os := os } s → k.normal s) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy k
      { regs := r, stack := [], mem := m, os := os }
      (.doWhileLoop lmBodyAnn (lmOuterCondE (.lit 0)) (lmOuterInv prog) lmOuterMeas) := by
  rw [vcStmtGen_doWhileLoop_mk]
  simp only [↓reduceIte]
  refine ⟨hinit, fun n s1 hinv => ?_⟩
  obtain ⟨c, hc, hm0, hos0, hsr, hch, bl, hit⟩ := hinv
  obtain ⟨regs1, stk1, mem1, os1⟩ := s1
  have hstk1 : stk1 = [] := by obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hit; exact h
  have hos1 : os1 = c.os0 := by obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hit; exact h
  subst hstk1 hos1
  refine lm_body hc hch hit (fun bl' s hs => ?_) (fun bl' cm' s hs => ?_)
  · obtain ⟨regs2, stk2, mem2, os2⟩ := s
    have hstk2 : stk2 = [] := by obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hs; exact h
    have hos2 : os2 = c.os0 := by obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hs; exact h
    subst hstk2 hos2
    have := lm_after_body (contracts := contracts) (baseEnv := baseEnv) (k := k) hc hm0 hos0 hsr hch hs hpost
    exact ⟨this, this⟩
  · exact hpost s ⟨c, hc, hm0, hos0, hsr, bl', cm', hs⟩

/-! ## 9. Frame: only `match_start` of the state block changes -/

theorem lm_core_frame {tags : TypeEnv} {gEnv : Env}
    {mInit m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInvCore tags gEnv mInit (.ptr sb soff) dw)
    (hsb_eq : m.blocks sb = mInit.blocks sb)
    (hwin_eq : m.blocks dw.winBid = mInit.blocks dw.winBid)
    (hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid)
    (hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid)
    (hpbuf_eq : m.blocks dw.pbufBid = mInit.blocks dw.pbufBid)
    (hst_meta : ∀ s0, mInit.blocks dw.stBid = some s0 →
      ∃ s1, m.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hrf_un : ∀ fld, fld ≠ "match_start" →
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags mInit (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ off ty, 180 ≤ off → off < 2 ^ 62 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) ty =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) ty)
    (hms : ∃ ms, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_start" = some ms)
    (hma : ∀ ma ml,
      readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" "match_available" = some ma →
      readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" "match_length" = some ml →
      ma = 1 → ml < 3) :
    DeflateStateInvCore tags gEnv m (.ptr sb soff) dw := by
  have hrn_un : ∀ fld, fld ≠ "match_start" →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readNatField?; rw [hrf_un fld hnf]
  have hri_un : ∀ fld, fld ≠ "match_start" →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readIntField?; rw [hrf_un fld hnf]
  have r212 : ∀ off ty, 212 ≤ off → off ≤ 6000 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) ty =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) ty :=
    fun off ty h1 h2 => hrv off ty (by omega) (by omega)
  refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rcases hinv.2.1 with ⟨sb0, hsb0, hk0, hp0, hsz0, hal0⟩
    obtain ⟨sb1, hsb1, hsz1, hal1, hp1, hk1⟩ := hst_meta sb0 hsb0
    exact ⟨sb1, hsb1, hk1.trans hk0, hp1.trans hp0, hsz1 ▸ hsz0, hal1 ▸ hal0⟩
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.1
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.2.1
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.2.2.1
  · rcases hinv.2.2.2.2.2.1 with ⟨op, hop, h⟩; exact ⟨op, (readField?_congr_block tags hsb_eq).trans hop, h⟩
  · rcases hinv.2.2.2.2.2.2.1 with ⟨ad, had⟩; exact ⟨ad, (readNatField?_congr_block tags hsb_eq).trans had⟩
  · exact (hrf_un "strm" (by decide)).trans hinv.2.2.2.2.2.2.2.1
  · rcases hinv.2.2.2.2.2.2.2.2.1 with ⟨st, hst, hm⟩; exact ⟨st, (hri_un "status" (by decide)).trans hst, hm⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.1 with ⟨w, hw1, hlo, hhi, hng⟩
    exact ⟨w, (hri_un "wrap" (by decide)).trans hw1, hlo, hhi, fun h => (hri_un "status" (by decide)).trans (hng h)⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.1 with ⟨g, hg, h⟩; exact ⟨g, (hrf_un "gzhead" (by decide)).trans hg, h⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gi, me, lf, lv, st, h1, h2, h2e, h3, h4, h4l, h4h, h5, h5l, h5h⟩
    exact ⟨gi, me, lf, lv, st, (hrn_un "gzindex" (by decide)).trans h1, (hrn_un "method" (by decide)).trans h2, h2e,
      (hri_un "last_flush" (by decide)).trans h3, (hri_un "level" (by decide)).trans h4, h4l, h4h,
      (hri_un "strategy" (by decide)).trans h5, h5l, h5h⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm, hwins, hwinp, hwinH, hprevp, hprevH, hprevBA, hprevNP, hhash, hmatch⟩
    refine ⟨wb, ws, wm, wins,
      (hrn_un "w_bits" (by decide)).trans hw1, (hrn_un "w_size" (by decide)).trans hw2,
      (hrn_un "w_mask" (by decide)).trans hw3, (hrn_un "window_size" (by decide)).trans hw4,
      hwb1, hwb2, hws, hwm, hwins,
      (hrf_un "window" (by decide)).trans hwinp, hwinH.congr_blocks hwin_eq,
      (hrf_un "prev" (by decide)).trans hprevp, hprevH.congr_blocks hprev_eq,
      fun blk hb => hprevBA blk (hprev_eq ▸ hb), hprevNP.congr_block hprev_eq, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, hi1, hi2, hi3, hi4, hi5, hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih, hhp, hhb, hhk, hhpr, hhsz, hhal, hhba, hhrd⟩
      refine ⟨ih, hb, hs, hm, hsh, hblk,
        (hrn_un "ins_h" (by decide)).trans hi1, (hrn_un "hash_bits" (by decide)).trans hi2,
        (hrn_un "hash_size" (by decide)).trans hi3, (hrn_un "hash_mask" (by decide)).trans hi4,
        (hrn_un "hash_shift" (by decide)).trans hi5,
        hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
        (hrf_un "head" (by decide)).trans hhp, hhead_eq.trans hhb, hhk, hhpr, hhsz, hhal, hhba, ?_⟩
      intro i hi; rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hhrd i hi
    · rcases hmatch with ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwb_eq, hwcon⟩
      obtain ⟨ms', hms'⟩ := hms
      refine ⟨bs, ml, pm, ma, ss, ms', la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        (hri_un "block_start" (by decide)).trans f1, (hrn_un "match_length" (by decide)).trans f2,
        (hrn_un "prev_match" (by decide)).trans f3, (hri_un "match_available" (by decide)).trans f4,
        (hrn_un "strstart" (by decide)).trans f5, hms',
        (hrn_un "lookahead" (by decide)).trans f7, (hrn_un "prev_length" (by decide)).trans f8,
        (hrn_un "max_chain_length" (by decide)).trans f9, (hrn_un "max_lazy_match" (by decide)).trans f10,
        (hrn_un "good_match" (by decide)).trans f11, (hri_un "nice_match" (by decide)).trans f12,
        (hrn_un "insert" (by decide)).trans f13, (hri_un "slid" (by decide)).trans f14,
        (hrn_un "high_water" (by decide)).trans f15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_, hwin_eq.trans hwb_eq, hwcon⟩
      intro hc
      exact absurd (hma ma ml f4 f2 hc.1) (by omega)
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd,
      optLen, staticLen, matches_, biBuf, biValid, biUsed, pblk, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10,
      p11, p12, p13, p14, rest⟩
    refine ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf,
      biValid, biUsed, pblk,
      (hrn_un "lit_bufsize" (by decide)).trans p1, (hrn_un "pending_buf_size" (by decide)).trans p2,
      (hrf_un "pending_buf" (by decide)).trans p3, (hrf_un "pending_out" (by decide)).trans p4,
      (hrn_un "pending" (by decide)).trans p5, (hrf_un "sym_buf" (by decide)).trans p6,
      (hrn_un "sym_next" (by decide)).trans p7, (hrn_un "sym_end" (by decide)).trans p8,
      (hrn_un "opt_len" (by decide)).trans p9, (hrn_un "static_len" (by decide)).trans p10,
      (hrn_un "matches" (by decide)).trans p11, (hrn_un "bi_buf" (by decide)).trans p12,
      (hri_un "bi_valid" (by decide)).trans p13, (hri_un "bi_used" (by decide)).trans p14, ?_⟩
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, hpb, rest2⟩ := rest
    exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, hpbuf_eq.trans hpb, rest2⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨b1, b2, b3, g1, g2, g3, r1, r2, r3, r4, r5, r6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (r212 2904 _ (by decide) (by decide)).trans r1, (r212 2920 _ (by decide) (by decide)).trans r2,
      (r212 2928 _ (by decide) (by decide)).trans r3, (r212 2944 _ (by decide) (by decide)).trans r4,
      (r212 2952 _ (by decide) (by decide)).trans r5, (r212 2968 _ (by decide) (by decide)).trans r6⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lm, dm, bm, hl, hm, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩
    exact ⟨lm, dm, bm, hl, hm,
      (r212 2912 _ (by decide) (by decide)).trans r1, (r212 2936 _ (by decide) (by decide)).trans r2,
      (r212 2960 _ (by decide) (by decide)).trans r3,
      (hri_un "heap_len" (by decide)).trans r4, (hri_un "heap_max" (by decide)).trans r5, c1, c2, c3, c4⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, (r212 _ _ (by omega) (by omega)).trans h1, (r212 _ _ (by omega) (by omega)).trans h2⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, (r212 _ _ (by omega) (by omega)).trans h1, (r212 _ _ (by omega) (by omega)).trans h2⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨fc, dl, h1, h2⟩
    exact ⟨fc, dl, (r212 _ _ (by omega) (by omega)).trans h1, (r212 _ _ (by omega) (by omega)).trans h2⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (r212 (2976 + 2 * i) _ (by omega) (by omega)).trans hb⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (r212 (5308 + i) _ (by omega) (by omega)).trans hb⟩
  · intro level matches_ wsize hsize strstart insert hl hm hws hhs hss hins
    rw [hri_un "level" (by decide)] at hl; rw [hrn_un "matches" (by decide)] at hm
    rw [hrn_un "w_size" (by decide)] at hws; rw [hrn_un "insert" (by decide)] at hins
    rw [hrn_un "hash_size" (by decide)] at hhs; rw [hrn_un "strstart" (by decide)] at hss
    rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 level matches_ wsize hsize strstart insert
      hl hm hws hhs hss hins with ⟨c2, c3⟩
    exact ⟨fun h => ValidPrevChain.congr_blocks hhead_eq hprev_eq (c2 h),
      fun h => SlidOnceValid.congr_blocks hhead_eq hprev_eq (c3 h)⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨litBuf, symNext, optLen, staticLen, pblk,
      h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt, hdt, hblt⟩
    exact ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hrn_un "lit_bufsize" (by decide)).trans h1, (hrn_un "sym_next" (by decide)).trans h2,
      (hrn_un "opt_len" (by decide)).trans h3, (hrn_un "static_len" (by decide)).trans h4,
      hpbuf_eq.trans hp, ho, hs, hm, hd,
      fun i hi => (r212 _ _ (by omega) (by omega)).trans (hlt i hi),
      fun i hi => (r212 _ _ (by omega) (by omega)).trans (hdt i hi),
      fun i hi => (r212 _ _ (by omega) (by omega)).trans (hblt i hi)⟩

theorem lm_extras_frame {tags : TypeEnv} {mInit m : Mem} {dw : DeflateWitness}
    (hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid)
    (hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid)
    (hrf_un : ∀ fld, fld ≠ "match_start" →
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags mInit (.ptr dw.stBid 0) "internal_state" fld) :
    (DeflateBaseRestExtra tags mInit dw → DeflateBaseRestExtra tags m dw) ∧
    (DeflateIdleLookExtra tags mInit dw → DeflateIdleLookExtra tags m dw) ∧
    (DeflateStrictHeadExtra tags mInit dw → DeflateStrictHeadExtra tags m dw) := by
  have hrn : ∀ fld, fld ≠ "match_start" →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readNatField?; rw [hrf_un fld hnf]
  have hri : ∀ fld, fld ≠ "match_start" →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readIntField?; rw [hrf_un fld hnf]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨hbi, hgz, hmatch⟩
    refine ⟨?_, ?_, ?_⟩
    · intro st bv h1 h2; rw [hri _ (by decide)] at h1 h2; exact hbi st bv h1 h2
    · intro hn st h1; rw [hrf_un _ (by decide)] at hn; rw [hri _ (by decide)] at h1; exact hgz hn st h1
    · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
      rw [hrn _ (by decide)] at f1 f3 f8 f9
      rw [hri _ (by decide)] at f2 f4 f5 f6 f7
      exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hrn _ (by decide)] at f1 f5
    rw [hri _ (by decide)] at f2 f3 f4
    exact h lk lv lf bs ss f1 f2 f3 f4 f5
  · refine ⟨?_, DeflateHeadHorizon.of_reads (hri _ (by decide)) (hrn _ (by decide)) (hrn _ (by decide)) (hrn _ (by decide)) (hrn _ (by decide)) (hrn _ (by decide)) hhead_eq h.2⟩
    intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    rw [hri _ (by decide)] at f1
    rw [hrn _ (by decide)] at f2 f3 f4 f5 f6
    obtain ⟨hh1, hh2⟩ := h.1 lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi => ?_, fun ha => (hh2 ha).congr_blocks hhead_eq hprev_eq⟩
    obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hrv, hlt⟩

/-! ## 10. Epilogue `if ((uInt)best_len <= s->lookahead) return (uInt)best_len; return s->lookahead;` -/

def lmEpiAnn : List AnnStmt :=
  [.ifStmt (.binary .le (.cast uIntCTy (.var "best_len")) (.arrow (.var "s") "lookahead"))
      (.returnStmt (some (.cast uIntCTy (.var "best_len")))) none,
   .returnStmt (some (.arrow (.var "s") "lookahead"))]

theorem lm_u32_of_i32_small {bl : Nat} (h : bl ≤ 258) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofNat 32 bl)) = BitVec.ofNat 32 bl := by
  show BitVec.ofInt 32 (BitVec.ofNat 32 bl).toInt = BitVec.ofNat 32 bl
  rw [lm_toInt_ofNat_small h, BitVec.ofInt_natCast]

theorem lm_epilogue {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {k : ContPost}
    {c : LmCtx} {bl cm : Nat} {r : RegEnv} {m : Mem}
    (hc : LmCtxOk prog c) (hit : LmIter prog c bl cm { regs := r, stack := [], mem := m, os := c.os0 })
    (hlook32 : c.look < 2 ^ 32)
    (hR : ∀ v, ((v = bl ∧ bl ≤ c.look) ∨ (v = c.look ∧ c.look < bl)) →
      k.onReturn (.int .u32 (BitVec.ofNat 32 v)) m c.os0) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv uIntCTy k
      { regs := r, stack := [], mem := m, os := c.os0 } lmEpiAnn := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlk0, _⟩ := hc
  obtain ⟨se, se1, ln, mt, ch, fv, written, hr, -, -, hrange, shb, hfv, hbl0, hbl1, hms⟩ := hit
  simp only at hr
  subst hr
  have hlk : fv "lookahead" = some (.int .u32 (BitVec.ofNat 32 c.look)) :=
    (hfv "lookahead" (by decide)).trans hlk0
  have hvoid : uIntCTy.isVoid = false := rfl
  have hbln : (BitVec.ofNat 32 bl).toNat = bl := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlkn : (BitVec.ofNat 32 c.look).toNat = c.look := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlook32
  unfold lmEpiAnn
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk]
  refine lm_pure_var (by unfold lmCRegs; lm_reg_tac) rfl List.not_mem_nil Val.noConfusion _ ?_
  refine vcCast_of_pure (lm_pureCast_int rfl) ?_
  rw [lm_u32_of_i32_small hbl1]
  refine lm_pure_arrow shb.sh.sAt (by unfold lmCRegs; lm_reg_tac) List.not_mem_nil
    (by deflate_schema_field_tac) rfl hlk _ ?_
  refine lm_vcBinary_u32_cmp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ?_
  rw [hbln, hlkn]
  by_cases hle : bl ≤ c.look
  · have hct : Sem.cmpOrd .le (bl : Int) (c.look : Int) = true := by
      unfold Sem.cmpOrd; exact decide_eq_true (by omega)
    rw [hct]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_cast_mk]
    refine lm_pure_var (by unfold lmCRegs; lm_reg_tac) rfl List.not_mem_nil Val.noConfusion _ ?_
    refine vcCast_of_pure (lm_pureCast_int rfl) ?_
    rw [lm_u32_of_i32_small hbl1]
    simp only [hvoid, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (lm_pureCast_int rfl) ?_
    rw [lm_bv32_ofInt_valIntNum]
    simp only [SymState.exitFn_of_stack_nil]
    exact hR bl (Or.inl ⟨rfl, hle⟩)
  · have hcf : Sem.cmpOrd .le (bl : Int) (c.look : Int) = false := by
      unfold Sem.cmpOrd; exact decide_eq_false (by omega)
    rw [hcf]
    refine vcBranch_int_eq_zero rfl ?_
    dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine lm_pure_arrow shb.sh.sAt (by unfold lmCRegs; lm_reg_tac) List.not_mem_nil
      (by deflate_schema_field_tac) rfl hlk _ ?_
    simp only [hvoid, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (lm_pureCast_int rfl) ?_
    rw [lm_bv32_ofInt_valIntNum]
    simp only [SymState.exitFn_of_stack_nil]
    exact hR c.look (Or.inr ⟨rfl, by omega⟩)

end Zlib.Proof
