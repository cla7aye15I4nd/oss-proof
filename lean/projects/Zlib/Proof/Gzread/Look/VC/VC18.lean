import Zlib.Proof.Gzread.Look.VC.VC7

/-! # `gz_look`, `size != 0`: the gzip magic-header test (`Zlib.Proof.GzreadLookVC18`)

`if (strm->avail_in > 3 && next_in[0] == 31 && next_in[1] == 139 && next_in[2] == 8 && next_in[3] < 32)`.
The `&&` chain, the `avail_in > 3` atom and the branch split are proved; each byte comparison is a
pure-evaluation premise (`HB0`..`HB3`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Pure evaluation of a condition to `P` without touching the state. -/
abbrev gzPure (s : SymState) (P : Bool) : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop :=
  fun v _ s1 _ _ => v = .int .i32 (if P then 1 else 0) ∧ s1 = s

theorem gzL_pure_logAnd {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {l rr : CExpr} {P Q : Bool}
    (hl : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] [] l
      (gzPure { regs := r, stack := stk, mem := m, os := os } P))
    (hr : P = true → vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] [] rr
      (gzPure { regs := r, stack := stk, mem := m, os := os } Q)) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] [] (.logAnd l rr)
      (gzPure { regs := r, stack := stk, mem := m, os := os } (P && Q)) := by
  rw [vcExprR_logAnd_mk]
  refine vcExprR_mono (fun v _ s1 _ _ ⟨hv, hs1⟩ => ?_) hl
  subst hv hs1
  cases P
  · exact vcBranch_int_eq_zero rfl ⟨by simp, rfl⟩
  · refine vcBranch_int_ne_zero (by decide) ?_
    refine vcExprR_mono (fun v _ s2 _ _ ⟨hv, hs2⟩ => ?_) (hr rfl)
    subst hv hs2
    cases Q
    · exact vcBranch_int_eq_zero rfl ⟨by simp, rfl⟩
    · exact vcBranch_int_ne_zero (by decide) ⟨by simp, rfl⟩

theorem vcBinary_u32_lit_gt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : Nat} (ha : a < 2 ^ 32)
    {n : Nat} (hn : n < 2 ^ 31) {t1 : CTy} (ht1 : t1.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .gt (a : Int) (n : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .u32 (BitVec.ofNat 32 a)) t1 (Sem.ofIntCast .i32 (n : Int)) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  have hsz : (BitVec.ofNat 32 a).toNat = a := by simp [Nat.mod_eq_of_lt ha]
  have hnn : (BitVec.ofInt 32 (BitVec.ofNat 32 n).toInt).toNat = n := by
    rw [BitVec.ofInt_toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, hsz]
  refine ⟨trivial, ?_⟩
  rw [hnn]; exact hk

abbrev gzLookByteAtom (op : BinOp) (i n : Int) : CExpr :=
  .binary op (.index (.arrow (.var "strm") "next_in") (.lit i)) (.lit n)

/-- The magic-header `if` statement (`gzLookBodyList.drop 5`, head). -/
def gzLookMagicStmt : AnnStmt :=
  match gzLookBodyList.drop 5 with
  | st :: _ => st
  | _ => .nop

/-- The `then` block of the magic-header test. -/
def gzLookMagicBlock : AnnStmt :=
  match gzLookBodyList.drop 5 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzLook_magic {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {kNorm kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop}
    {kg : String → SymState → Prop} {gz : BlockId} {mm : Mem} {osm : OSState}
    {a : Nat} {B0 B1 B2 B3 : Bool}
    (hav : readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (HB0 : decide (3 < a) = true → vcExprR prog zlibPointerConfig contracts gEnv
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } [] [] (gzLookByteAtom .eq 0 31)
      (gzPure { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } B0))
    (HB1 : (decide (3 < a) && B0) = true → vcExprR prog zlibPointerConfig contracts gEnv
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } [] [] (gzLookByteAtom .eq 1 139)
      (gzPure { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } B1))
    (HB2 : (decide (3 < a) && B0 && B1) = true → vcExprR prog zlibPointerConfig contracts gEnv
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } [] [] (gzLookByteAtom .eq 2 8)
      (gzPure { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } B2))
    (HB3 : (decide (3 < a) && B0 && B1 && B2) = true → vcExprR prog zlibPointerConfig contracts gEnv
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } [] [] (gzLookByteAtom .lt 3 32)
      (gzPure { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } B3))
    (HT : (decide (3 < a) && B0 && B1 && B2) = true → B3 = true →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } gzLookMagicBlock)
    (HE : ((decide (3 < a) && B0 && B1 && B2) = false ∨ B3 = false) →
      kNorm { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg }
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } gzLookMagicStmt := by
  dsimp only [gzLookMagicStmt, gzLookMagicBlock, gzLookByteAtom, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look] at HB0 HB1 HB2 HB3 HT HE ⊢
  simp only [List.drop] at HT ⊢
  refine vcStmt_if_logAnd_pure ?_ HB3 HT HE
  refine gzL_pure_logAnd (gzL_pure_logAnd (gzL_pure_logAnd ?_ HB0) HB1) HB2
  unfold vcExprR
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
    (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_gt (n := 3) ha (by decide) rfl ?_
  refine ⟨?_, rfl⟩
  by_cases h3 : 3 < a <;> simp [h3, Sem.cmpOrd] <;> omega

end Zlib.Proof
