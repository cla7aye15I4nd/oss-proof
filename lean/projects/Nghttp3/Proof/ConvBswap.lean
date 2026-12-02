import Nghttp3.Proof.ConvArith

/-!
# Fast, Exact `WP` Evaluators for `bswap16`, `bswap32`, `bswap64` (`Nghttp3.Proof.ConvBswap`)

Evaluates the `bswap16(x)`, `bswap32(x)`, and `bswap64(x)` macro expansions directly to
`bswap16BV v`, `bswap32BV v`, and `bswap64BV v` without triggering `AutoPCM`'s AST-size
abstraction (`maybeAbstractInt`), keeping proofs tiny, exact, and low-RSS across both
`ConvPut` and `ConvGet`.
-/

namespace Nghttp3.Proof.Conv

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Spec Nghttp3.Conv Nghttp3.Str Nghttp3.Proof Nghttp3.Proof.PCM

/-! ## Small Exact `applyBinary` & `castVal` Lemmas for Unsigned Bitwise & Shift Ops -/

private theorem decay_unqual_int {ty : CTy} {ik : IntKind} (hu : ty.unqual = .int ik) :
    ty.decay.unqual = .int ik := by
  match ty with
  | .const_ t => exact decay_unqual_int (ty := t) hu
  | .typedef _ t => exact decay_unqual_int (ty := t) hu
  | .array _ _ => simp [CTy.unqual] at hu
  | .int _ => exact hu
  | .void | .ptr _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _ => simp [CTy.unqual] at hu
termination_by sizeOf ty

private theorem castVal_uint_self {m : Mem} {ty : CTy} {ik : IntKind}
    (hu : ty.unqual = .int ik) (huns : ik.signed = false) (v : BitVec ik.bits) :
    castVal m ty (.int ik v) = some (.int ik v) := by
  unfold castVal; rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, huns, ofIntCast, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 2 ^ ik.bits := v.isLt
  simp only [BitVec.toNat_ofInt]
  exact Nat.mod_eq_of_lt hlt

private theorem bv32_ofInt_toNat (a : BitVec 32) : BitVec.ofInt 32 (a.toNat : Int) = a := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := a.isLt; omega

private theorem bv64_ofInt_toNat (a : BitVec 64) : BitVec.ofInt 64 (a.toNat : Int) = a := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := a.isLt; omega

private theorem applyBinary_u32_bitAnd (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (t1 t2 : CTy) (ht1 : t1.unqual = .int .u32) (ht2 : t2.unqual = .int .u32)
    (a b : BitVec 32) :
    applyBinary cfg tags m .bitAnd (.int .u32 a) t1 (.int .u32 b) t2 =
      some (.int .u32 (a &&& b), .int .u32) := by
  unfold applyBinary evalIntBinary valAsInt?
  simp only [CTy.isPtr, ht1, ht2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change some (Val.int .u32 (BitVec.ofInt 32 (a.toNat : Int) &&& BitVec.ofInt 32 (b.toNat : Int)), CTy.int .u32) = _
  rw [bv32_ofInt_toNat a, bv32_ofInt_toNat b]

private theorem applyBinary_u32_bitOr (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (t1 t2 : CTy) (ht1 : t1.unqual = .int .u32) (ht2 : t2.unqual = .int .u32)
    (a b : BitVec 32) :
    applyBinary cfg tags m .bitOr (.int .u32 a) t1 (.int .u32 b) t2 =
      some (.int .u32 (a ||| b), .int .u32) := by
  unfold applyBinary evalIntBinary valAsInt?
  simp only [CTy.isPtr, ht1, ht2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change some (Val.int .u32 (BitVec.ofInt 32 (a.toNat : Int) ||| BitVec.ofInt 32 (b.toNat : Int)), CTy.int .u32) = _
  rw [bv32_ofInt_toNat a, bv32_ofInt_toNat b]

private theorem applyBinary_u32_shift (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (op : BinOp) (hop : op = .shr ∨ op = .shl)
    (t1 t2 : CTy) (ht1 : t1.unqual = .int .u32) (ht2 : t2.unqual = .int .i32)
    (a : BitVec 32) (sh : Nat) (hsh : sh < 32) :
    applyBinary cfg tags m op (.int .u32 a) t1 (.int .i32 (BitVec.ofInt 32 (sh : Int))) t2 =
      some (.int .u32 (if op == .shl then a <<< sh else a >>> sh), .int .u32) := by
  have hshInt : (BitVec.ofInt 32 (sh : Int)).toInt = (sh : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hp : IntKind.u32.promote = .u32 := rfl
  have h1 : (0 : Int) ≤ (sh : Int) := by omega
  have h2 : (sh : Int) < ((32 : Nat) : Int) := by omega
  rcases hop with rfl | rfl <;> {
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, ht1, ht2, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hp, IntKind.signed, IntKind.bits, hshInt, h1, h2, decide_true, Bool.and_self,
      guard_true, bind, Option.bind, pure, Pure.pure, Int.toNat_natCast]
    change some (Val.int .u32 (if _ then BitVec.ofInt 32 (a.toNat : Int) <<< sh else BitVec.ofInt 32 (a.toNat : Int) >>> sh), CTy.int .u32) = _
    rw [bv32_ofInt_toNat a]
    rfl
  }

private theorem applyBinary_u64_bitAnd (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (t1 t2 : CTy) (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .u64)
    (a b : BitVec 64) :
    applyBinary cfg tags m .bitAnd (.int .u64 a) t1 (.int .u64 b) t2 =
      some (.int .u64 (a &&& b), .int .u64) := by
  unfold applyBinary evalIntBinary valAsInt?
  simp only [CTy.isPtr, ht1, ht2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change some (Val.int .u64 (BitVec.ofInt 64 (a.toNat : Int) &&& BitVec.ofInt 64 (b.toNat : Int)), CTy.int .u64) = _
  rw [bv64_ofInt_toNat a, bv64_ofInt_toNat b]

private theorem applyBinary_u64_bitOr (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (t1 t2 : CTy) (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .u64)
    (a b : BitVec 64) :
    applyBinary cfg tags m .bitOr (.int .u64 a) t1 (.int .u64 b) t2 =
      some (.int .u64 (a ||| b), .int .u64) := by
  unfold applyBinary evalIntBinary valAsInt?
  simp only [CTy.isPtr, ht1, ht2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change some (Val.int .u64 (BitVec.ofInt 64 (a.toNat : Int) ||| BitVec.ofInt 64 (b.toNat : Int)), CTy.int .u64) = _
  rw [bv64_ofInt_toNat a, bv64_ofInt_toNat b]

private theorem applyBinary_u64_shift (cfg : PointerConfig) (tags : TypeEnv) (m : Mem)
    (op : BinOp) (hop : op = .shr ∨ op = .shl)
    (t1 t2 : CTy) (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .i32)
    (a : BitVec 64) (sh : Nat) (hsh : sh < 64) :
    applyBinary cfg tags m op (.int .u64 a) t1 (.int .i32 (BitVec.ofInt 32 (sh : Int))) t2 =
      some (.int .u64 (if op == .shl then a <<< sh else a >>> sh), .int .u64) := by
  have hshInt : (BitVec.ofInt 32 (sh : Int)).toInt = (sh : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hp : IntKind.u64.promote = .u64 := rfl
  have h1 : (0 : Int) ≤ (sh : Int) := by omega
  have h2 : (sh : Int) < ((64 : Nat) : Int) := by omega
  rcases hop with rfl | rfl <;> {
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, ht1, ht2, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hp, IntKind.signed, IntKind.bits, hshInt, h1, h2, decide_true, Bool.and_self,
      guard_true, bind, Option.bind, pure, Pure.pure, Int.toNat_natCast]
    change some (Val.int .u64 (if _ then BitVec.ofInt 64 (a.toNat : Int) <<< sh else BitVec.ofInt 64 (a.toNat : Int) >>> sh), CTy.int .u64) = _
    rw [bv64_ofInt_toNat a]
    rfl
  }

/-! ## Reusable `WP` Stepping Combinators for `bswap16`, `bswap32`, `bswap64` -/

private theorem wp_step_u32_term {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 32} {R : PProp} {F : Heaplet}
    {op : BinOp} {mask : Int} {sh : Nat} {s1 s2 : LitSuffix} {r1 r2 : LitRadix} {o1 o2 : Option String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hop : op = .shr ∨ op = .shl) (hsh : sh < 32)
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u32)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u32 v) ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32
        (if op == .shl then (v &&& BitVec.ofInt 32 mask) <<< sh else (v &&& BitVec.ofInt 32 mask) >>> sh))
        (.int .u32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval
        (.paren (.binary op
          (.paren (.binary .bitAnd (.paren (.var x)) (.lit mask .u32 s1 r1 o1)))
          (.lit (sh : Int) .i32 s2 r2 o2))) fs) ctx mods) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u32) := by unfold scalarKind?; rw [hu]
  have hdec : ty.decay.unqual = .int .u32 := decay_unqual_int hu
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.read_var_stackSlot hlook rfl hsk hmods hs (fun _ => ?_)
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, ofIntCast]
    exact congrArg (Option.map _) (applyBinary_u32_bitAnd cfg prog.tags m ty.decay (.int .u32) hdec rfl v _)) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, ofIntCast]
    exact congrArg (Option.map _) (applyBinary_u32_shift cfg prog.tags m op hop (.int .u32) (.int .i32) rfl rfl _ sh hsh)) hk

private theorem wp_step_u64_term {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 64} {R : PProp} {F : Heaplet}
    {op : BinOp} {mask : Int} {sh : Nat} {s1 s2 : LitSuffix} {r1 r2 : LitRadix} {o1 o2 : Option String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hop : op = .shr ∨ op = .shl) (hsh : sh < 64)
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u64)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u64 v) ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64
        (if op == .shl then (v &&& BitVec.ofInt 64 mask) <<< sh else (v &&& BitVec.ofInt 64 mask) >>> sh))
        (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval
        (.paren (.binary op
          (.paren (.binary .bitAnd (.paren (.var x)) (.lit mask .u64 s1 r1 o1)))
          (.lit (sh : Int) .i32 s2 r2 o2))) fs) ctx mods) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u64) := by unfold scalarKind?; rw [hu]
  have hdec : ty.decay.unqual = .int .u64 := decay_unqual_int hu
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.read_var_stackSlot hlook rfl hsk hmods hs (fun _ => ?_)
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, ofIntCast]
    exact congrArg (Option.map _) (applyBinary_u64_bitAnd cfg prog.tags m ty.decay (.int .u64) hdec rfl v _)) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, ofIntCast]
    exact congrArg (Option.map _) (applyBinary_u64_shift cfg prog.tags m op hop (.int .u64) (.int .i32) rfl rfl _ sh hsh)) hk

/-- Exact `WP` evaluation of `bswap16(x)` for a `uint16_t` variable `x`. -/
theorem wp_eval_bswap16 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty toTy : CTy} {v : BitVec 16} {R : PProp} {F : Heaplet}
    {s1 s2 s3 s4 : LitSuffix} {r1 r2 r3 r4 : LitRadix} {o1 o2 o3 o4 : Option String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u16) (hto : toTy.unqual = .int .u16)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u16 v) ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u16 (bswap16BV v)) toTy) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval
        (.cast toTy (.paren (.binary .bitOr
          (.paren (.binary .bitAnd
            (.paren (.binary .shr (.paren (.var x)) (.lit 8 .i32 s1 r1 o1)))
            (.lit 255 .u32 s2 r2 o2)))
          (.paren (.binary .shl
            (.paren (.binary .bitAnd (.paren (.var x)) (.lit 255 .u32 s3 r3 o3)))
            (.lit 8 .i32 s4 r4 o4)))))) fs) ctx mods) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u16) := by unfold scalarKind?; rw [hu]
  have hdec : ty.decay.unqual = .int .u16 := decay_unqual_int hu
  have hshr : applyBinary cfg prog.tags m .shr (.int .u16 v) ty.decay (.int .i32 (BitVec.ofInt 32 8)) (.int .i32) =
      some (.int .i32 ((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 8), .int .i32) := by
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, hdec, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hand1 : applyBinary cfg prog.tags m .bitAnd
      (.int .i32 ((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 8)) (.int .i32)
      (.int .u32 (BitVec.ofInt 32 255)) (.int .u32) =
      some (.int .u32 (BitVec.ofInt 32 (((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 8).toInt) &&& 255#32), .int .u32) := by
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hand2 : applyBinary cfg prog.tags m .bitAnd (.int .u16 v) ty.decay (.int .u32 (BitVec.ofInt 32 255)) (.int .u32) =
      some (.int .u32 (BitVec.ofInt 32 (v.toNat : Int) &&& 255#32), .int .u32) := by
    unfold applyBinary evalIntBinary valAsInt?
    simp only [CTy.isPtr, hdec, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hshl2 := applyBinary_u32_shift cfg prog.tags m .shl (Or.inr rfl) (.int .u32) (.int .i32) rfl rfl
    (BitVec.ofInt 32 (v.toNat : Int) &&& 255#32) 8 (by decide)
  have hor := applyBinary_u32_bitOr cfg prog.tags m (.int .u32) (.int .u32) rfl rfl
    (BitVec.ofInt 32 (((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 8).toInt) &&& 255#32)
    ((BitVec.ofInt 32 (v.toNat : Int) &&& 255#32) <<< 8)
  have hcast : castVal m toTy (.int .u32
      ((BitVec.ofInt 32 (((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 8).toInt) &&& 255#32) |||
       ((BitVec.ofInt 32 (v.toNat : Int) &&& 255#32) <<< 8))) =
      some (.int .u16 (bswap16BV v)) := by
    unfold castVal; rw [hto]
    simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, IntKind.signed, ofIntCast, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq]
    congr 1; exact c_bswap16_eq v
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.read_var_stackSlot hlook rfl hsk hmods hs (fun _ => ?_)
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, ofIntCast]; exact congrArg (Option.map _) hshr) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, ofIntCast]; exact congrArg (Option.map _) hand1) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.read_var_stackSlot hlook rfl hsk hmods hs (fun _ => ?_)
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, ofIntCast]; exact congrArg (Option.map _) hand2) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, ofIntCast]; exact congrArg (Option.map _) hshl2) ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) hor) ?_
  exact WP.cast_pcm hcast hk

/-- Exact `WP` evaluation of `bswap32(x)` for a `uint32_t` variable `x`. -/
theorem wp_eval_bswap32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 32} {R : PProp} {F : Heaplet}
    {s1 s2 s3 s4 s5 s6 s7 s8 : LitSuffix} {r1 r2 r3 r4 r5 r6 r7 r8 : LitRadix}
    {o1 o2 o3 o4 o5 o6 o7 o8 : Option String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u32)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u32 v) ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u32 (bswap32BV v)) (.int .u32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval
        (.paren (.binary .bitOr
          (.binary .bitOr
            (.binary .bitOr
              (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0xFF000000 .u32 s1 r1 o1))) (.lit 24 .i32 s2 r2 o2)))
              (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x00FF0000 .u32 s3 r3 o3))) (.lit 8 .i32 s4 r4 o4))))
            (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x0000FF00 .u32 s5 r5 o5))) (.lit 8 .i32 s6 r6 o6))))
          (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x000000FF .u32 s7 r7 o7))) (.lit 24 .i32 s8 r8 o8))))) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u32_term (Or.inl rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u32_term (Or.inl rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u32_bitOr cfg prog.tags m (.int .u32) (.int .u32) rfl rfl _ _)) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u32_term (Or.inr rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u32_bitOr cfg prog.tags m (.int .u32) (.int .u32) rfl rfl _ _)) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u32_term (Or.inr rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u32_bitOr cfg prog.tags m (.int .u32) (.int .u32) rfl rfl _ _)) ?_
  exact (congrArg (fun bv : BitVec 32 =>
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u32 bv) (.int .u32)) fs) ctx mods) env blks m os k) Φ)
    (c_bswap32_eq v)).mpr hk

/-- Exact `WP` evaluation of `bswap64(x)` for a `uint64_t` variable `x`. -/
theorem wp_eval_bswap64 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 64} {R : PProp} {F : Heaplet}
    {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 : LitSuffix}
    {r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 : LitRadix}
    {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 : Option String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u64)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u64 v) ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (bswap64BV v)) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval
        (.paren (.binary .bitOr
          (.binary .bitOr
            (.binary .bitOr
              (.binary .bitOr
                (.binary .bitOr
                  (.binary .bitOr
                    (.binary .bitOr
                      (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0xFF00000000000000 .u64 s1 r1 o1))) (.lit 56 .i32 s2 r2 o2)))
                      (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x00FF000000000000 .u64 s3 r3 o3))) (.lit 40 .i32 s4 r4 o4))))
                    (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x0000FF0000000000 .u64 s5 r5 o5))) (.lit 24 .i32 s6 r6 o6))))
                  (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x000000FF00000000 .u64 s7 r7 o7))) (.lit 8 .i32 s8 r8 o8))))
                (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x00000000FF000000 .u64 s9 r9 o9))) (.lit 8 .i32 s10 r10 o10))))
              (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x0000000000FF0000 .u64 s11 r11 o11))) (.lit 24 .i32 s12 r12 o12))))
            (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x000000000000FF00 .u64 s13 r13 o13))) (.lit 40 .i32 s14 r14 o14))))
          (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x00000000000000FF .u64 s15 r15 o15))) (.lit 56 .i32 s16 r16 o16))))) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u64_term (Or.inl rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u64_term (Or.inl rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u64_bitOr cfg prog.tags m (.int .u64) (.int .u64) rfl rfl _ _)) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u64_term (Or.inl rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u64_bitOr cfg prog.tags m (.int .u64) (.int .u64) rfl rfl _ _)) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u64_term (Or.inl rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u64_bitOr cfg prog.tags m (.int .u64) (.int .u64) rfl rfl _ _)) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u64_term (Or.inr rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u64_bitOr cfg prog.tags m (.int .u64) (.int .u64) rfl rfl _ _)) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u64_term (Or.inr rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u64_bitOr cfg prog.tags m (.int .u64) (.int .u64) rfl rfl _ _)) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u64_term (Or.inr rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u64_bitOr cfg prog.tags m (.int .u64) (.int .u64) rfl rfl _ _)) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_step_u64_term (Or.inr rfl) (by decide) hlook hu hmods hs ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; exact congrArg (Option.map _) (applyBinary_u64_bitOr cfg prog.tags m (.int .u64) (.int .u64) rfl rfl _ _)) ?_
  exact (congrArg (fun bv : BitVec 64 =>
    WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u64 bv) (.int .u64)) fs) ctx mods) env blks m os k) Φ)
    (c_bswap64_eq v)).mpr hk

/-! ## One-Shot Statement Wrappers for `x = bswap{16,32,64}(x);` -/

theorem wp_stmt_assign_bswap16 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty toTy : CTy} {v : BitVec 16} {R : PProp} {F : Heaplet}
    {s1 s2 s3 s4 : LitSuffix} {r1 r2 r3 r4 : LitRadix} {o1 o2 o3 o4 : Option String}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u16)
    (hnc : ty.isConst = false) (hto : toTy.unqual = .int .u16)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u16 v) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty (.int .u16 (bswap16BV v)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.expr (.assign .eq (.var x)
        (.cast toTy (.paren (.binary .bitOr
          (.paren (.binary .bitAnd
            (.paren (.binary .shr (.paren (.var x)) (.lit 8 .i32 s1 r1 o1)))
            (.lit 255 .u32 s2 r2 o2)))
          (.paren (.binary .shl
            (.paren (.binary .bitAnd (.paren (.var x)) (.lit 255 .u32 s3 r3 o3)))
            (.lit 8 .i32 s4 r4 o4))))))))) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u16) := by unfold scalarKind?; rw [hu]
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_eval_bswap16 hlook hu hto rfl hs ?_
  refine WP.assign_stackSlot rfl hnc hsk rfl (castVal_uint_self hu rfl _) hs ?_
  intro m' hs'
  exact WP.of_det rfl (hk m' hs')

theorem wp_stmt_assign_bswap32 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 32} {R : PProp} {F : Heaplet}
    {s1 s2 s3 s4 s5 s6 s7 s8 : LitSuffix} {r1 r2 r3 r4 r5 r6 r7 r8 : LitRadix}
    {o1 o2 o3 o4 o5 o6 o7 o8 : Option String}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u32) (hnc : ty.isConst = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u32 v) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty (.int .u32 (bswap32BV v)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.expr (.assign .eq (.var x)
        (.paren (.binary .bitOr
          (.binary .bitOr
            (.binary .bitOr
              (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0xFF000000 .u32 s1 r1 o1))) (.lit 24 .i32 s2 r2 o2)))
              (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x00FF0000 .u32 s3 r3 o3))) (.lit 8 .i32 s4 r4 o4))))
            (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x0000FF00 .u32 s5 r5 o5))) (.lit 8 .i32 s6 r6 o6))))
          (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x000000FF .u32 s7 r7 o7))) (.lit 24 .i32 s8 r8 o8)))))))) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u32) := by unfold scalarKind?; rw [hu]
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_eval_bswap32 hlook hu rfl hs ?_
  refine WP.assign_stackSlot rfl hnc hsk rfl (castVal_uint_self hu rfl _) hs ?_
  intro m' hs'
  exact WP.of_det rfl (hk m' hs')

theorem wp_stmt_assign_bswap64 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {b : BlockId} {ty : CTy} {v : BitVec 64} {R : PProp} {F : Heaplet}
    {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 : LitSuffix}
    {r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 : LitRadix}
    {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 : Option String}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, ty)) (hu : ty.unqual = .int .u64) (hnc : ty.isConst = false)
    (hs : PCMSt m (StackSlot prog.tags b ty (.int .u64 v) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b ty (.int .u64 (bswap64BV v)) ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.stmt (.expr (.assign .eq (.var x)
        (.paren (.binary .bitOr
          (.binary .bitOr
            (.binary .bitOr
              (.binary .bitOr
                (.binary .bitOr
                  (.binary .bitOr
                    (.binary .bitOr
                      (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0xFF00000000000000 .u64 s1 r1 o1))) (.lit 56 .i32 s2 r2 o2)))
                      (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x00FF000000000000 .u64 s3 r3 o3))) (.lit 40 .i32 s4 r4 o4))))
                    (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x0000FF0000000000 .u64 s5 r5 o5))) (.lit 24 .i32 s6 r6 o6))))
                  (.paren (.binary .shr (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x000000FF00000000 .u64 s7 r7 o7))) (.lit 8 .i32 s8 r8 o8))))
                (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x00000000FF000000 .u64 s9 r9 o9))) (.lit 8 .i32 s10 r10 o10))))
              (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x0000000000FF0000 .u64 s11 r11 o11))) (.lit 24 .i32 s12 r12 o12))))
            (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x000000000000FF00 .u64 s13 r13 o13))) (.lit 40 .i32 s14 r14 o14))))
          (.paren (.binary .shl (.paren (.binary .bitAnd (.paren (.var x)) (.lit 0x00000000000000FF .u64 s15 r15 o15))) (.lit 56 .i32 s16 r16 o16)))))))) env blks m os k) Φ := by
  have hsk : scalarKind? ty = some (.int .u64) := by unfold scalarKind?; rw [hu]
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hlook]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine wp_eval_bswap64 hlook hu rfl hs ?_
  refine WP.assign_stackSlot rfl hnc hsk rfl (castVal_uint_self hu rfl _) hs ?_
  intro m' hs'
  exact WP.of_det rfl (hk m' hs')

end Nghttp3.Proof.Conv
