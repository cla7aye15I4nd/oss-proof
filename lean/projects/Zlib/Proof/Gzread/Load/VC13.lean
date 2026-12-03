import Zlib.Proof.Gzread.Load.VC12

/-! # `gz_load` error block (`Zlib.Proof.GzreadLoadVC13`) -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `BLOCKED(errno)` for a readable `errno`. -/
theorem vcExprR_gz_blocked {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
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
  refine vcExprR_paren_var_errno h hreg hstk hblk (fun _ hp => by cases hp) hrd ?_
  unfold vcExprR
  simp only [Sem.ofIntCast]
  refine vcBinary_i32_cmp2_gr (Or.inr rfl) ?_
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
    refine vcExprR_paren_var_errno (mh := []) h hreg hstk hblk (fun _ hp => by cases hp) hrd ?_
    unfold vcExprR
    simp only [Sem.ofIntCast]
    refine vcBinary_i32_cmp2_gr (Or.inr rfl) ?_
    split
    · rename_i hc'
      exfalso; apply he
      simp only [Sem.cmpOrd, decide_eq_true_eq] at hc'
      change (e.toInt == (BitVec.ofInt 32 11 : BitVec 32).toInt) = true at hc'
      rw [hErrnoLit] at hc'; exact beq_iff_eq.mp hc'
    · refine vcBranch_int_eq_zero rfl ?_
      simp only [he, ↓reduceIte] at hk; exact hk

end Zlib.Proof
