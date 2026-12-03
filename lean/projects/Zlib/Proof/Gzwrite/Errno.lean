import Zlib.Proof.Gzwrite.Base

/-! # `errno` / `strerror` / `BLOCKED(errno)` VC helpers for gzwrite (`Zlib.Proof.GzwriteErrno`)

Local copies (suffix `_w`) of the corresponding `gzread` helpers. -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_i32_cmp2_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .lt ∨ op = .eq) {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
    exact ⟨trivial, hk⟩

theorem vcExprR_var_errno_w {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hreg : s.regs.lookup "errno" = none) (hstk : s.stack.lookup "errno" = none)
    (hblk : (s.mem.blocks os0.errnoBlk).isSome = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ os0.errnoBlk)
    (hrd : Sem.readVal prog.tags s.mem os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hk : K (.int .i32 e) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts gEnv s mv mh (.var "errno") K := by
  unfold vcExprR
  rw [hreg, hstk, h.base.errno_env]
  unfold vcReadHeapPlace
  simp only [CTy.unqual]
  refine ⟨rfl, Option.isSome_iff_exists.mp hblk, fun p hp => Or.inl (hmh p hp), ?_⟩
  rw [hrd]; exact hk

/-- `vcExprR` of `(errno)` (the `BLOCKED(errno)` macro parenthesises its argument). -/
theorem vcExprR_paren_var_errno_w {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hreg : s.regs.lookup "errno" = none) (hstk : s.stack.lookup "errno" = none)
    (hblk : (s.mem.blocks os0.errnoBlk).isSome = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ os0.errnoBlk)
    (hrd : Sem.readVal prog.tags s.mem os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hk : K (.int .i32 e) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts gEnv s mv mh (.paren (.var "errno")) K := by
  unfold vcExprR; exact vcExprR_var_errno_w h hreg hstk hblk hmh hrd hk

theorem coerceCallArgs_strerror_w (m : Mem) (e : BitVec IntKind.i32.bits) :
    Sem.coerceCallArgs m [.int .i32] false [(.int .i32 e, .int .i32)] = some [.int .i32 e] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast,
    IntKind.signed, guard]

/-- `vcExprR` of the call `strerror(errno)` against any contract with the `strerrorSpec`
signature, precondition `StrerrorPre`, and postcondition `StrerrorPost`. -/
theorem vcExprR_call_strerror_errno_w {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv} {c : CallContract}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hc : contracts "strerror" = some c) (hsym : c.sym = "strerror") (hret : c.retTy = .ptr (.int .i8))
    (hpt : c.paramTys = [.int .i32]) (hva : c.variadic = false)
    (hpre : c.pre = StrerrorPre) (hpost : c.post = StrerrorPost)
    (hreg : s.regs.lookup "strerror" = none) (hstk : s.stack.lookup "strerror" = none)
    (hreg_e : s.regs.lookup "errno" = none) (hstk_e : s.stack.lookup "errno" = none)
    (hblk : (s.mem.blocks os0.errnoBlk).isSome = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ os0.errnoBlk)
    (hrd : Sem.readVal prog.tags s.mem os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hold : ∀ old, s.os.strerrorBlk = some old → ∃ sblk, s.mem.blocks old = some sblk ∧ sblk.kind ≠ .stack)
    (hk : ∀ rv m' os', StrerrorPost s.mem s.os [.int .i32 e] rv m' os' →
      K rv (.ptr (.int .i8)) { s with mem := m', os := os' } [] []) :
    vcExprR prog cfg contracts gEnv s mv mh (.call (.var "strerror") [.var "errno"]) K := by
  unfold vcExprR
  refine vcExprR_var_fnProto h.base hreg hstk (by decide) (by decide) h.prog_fnProtos_strerror ?_
  simp only [CTy.unqual]
  rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  unfold vcCallArgs
  refine vcExprR_var_errno_w h hreg_e hstk_e hblk hmh hrd ?_
  unfold vcCallArgs
  simp only [List.nil_append]
  rw [hpt, hva]; erw [coerceCallArgs_strerror_w]
  dsimp only
  rw [hpre, hpost, hret]
  exact ⟨⟨⟨e, rfl⟩, hold⟩, hk⟩

/-- `BLOCKED(errno)` for a readable `errno`. -/
theorem vcExprR_gzw_blocked {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {s : SymState} {e : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup "errno" = none) (hstk : s.stack.lookup "errno" = none)
    (hblk : (s.mem.blocks os0.errnoBlk).isSome = true)
    (hrd : Sem.readVal prog.tags s.mem os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hk : K (.int .i32 (if e.toInt = 11 then 1 else 0)) (.int .i32) s [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv s [] []
      (.paren (.logOr (.binary .eq (.paren (.var "errno")) (.lit 11 .i32 .none .dec (some "EAGAIN")))
        (.binary .eq (.paren (.var "errno")) (.lit 11 .i32 .none .dec (some "EWOULDBLOCK"))))) K := by
  have hErrnoLit : (BitVec.ofInt 32 11 : BitVec 32).toInt = 11 := by decide
  unfold vcExprR; unfold vcExprR
  unfold vcExprR
  refine vcExprR_paren_var_errno_w h hreg hstk hblk (fun _ hp => by cases hp) hrd ?_
  unfold vcExprR
  simp only [Sem.ofIntCast]
  refine vcBinary_i32_cmp2_w (Or.inr rfl) ?_
  split
  · rename_i hc
    have he : e.toInt = 11 := by
      simp only [Sem.cmpOrd, decide_eq_true_eq] at hc
      change (e.toInt == (BitVec.ofInt 32 11 : BitVec 32).toInt) = true at hc
      rw [hErrnoLit] at hc; exact beq_iff_eq.mp hc
    refine vcBranch_int_ne_zero (by decide) ?_
    simp only [he, ↓reduceIte] at hk; exact hk
  · rename_i hc
    have he : ¬ e.toInt = 11 := by
      simp only [Sem.cmpOrd, decide_eq_true_eq] at hc
      change ¬ (e.toInt == (BitVec.ofInt 32 11 : BitVec 32).toInt) = true at hc
      rw [hErrnoLit] at hc; exact fun h' => hc (beq_iff_eq.mpr h')
    refine vcBranch_int_eq_zero rfl ?_
    unfold vcExprR
    refine vcExprR_paren_var_errno_w (mh := []) h hreg hstk hblk (fun _ hp => by cases hp) hrd ?_
    unfold vcExprR
    simp only [Sem.ofIntCast]
    refine vcBinary_i32_cmp2_w (Or.inr rfl) ?_
    split
    · rename_i hc'
      exfalso; apply he
      simp only [Sem.cmpOrd, decide_eq_true_eq] at hc'
      change (e.toInt == (BitVec.ofInt 32 11 : BitVec 32).toInt) = true at hc'
      rw [hErrnoLit] at hc'; exact beq_iff_eq.mp hc'
    · refine vcBranch_int_eq_zero rfl ?_
      simp only [he, ↓reduceIte] at hk; exact hk


theorem coerceCallArgs_gz_error_ptr_w {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32), (.ptr sb 0, .ptr (.int .i8))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

end Zlib.Proof
