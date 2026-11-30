import Zlib.Proof.Gzread.Look.VC.VC19
import Zlib.Proof.Gzread.Look.VC.VC7

/-! # `gz_look`, `direct == -1 || junk == 0` branch (`Zlib.Proof.GzreadLookVC25`)

`if (junk == 0 && avail_in == 0) {...}` (the test; the inner block is a premise) and the tail
`inflateReset(strm); how = GZIP; junk = junk != -1; direct = 0; return 0;`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzLookDJList : List AnnStmt :=
  match gzLookDJBlock with
  | .block l => l
  | _ => []

def gzLookDJIf : AnnStmt :=
  match gzLookDJList with
  | st :: _ => st
  | _ => .nop

def gzLookDJInner : AnnStmt :=
  match gzLookDJIf with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem gzLook_dj_block {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {K : ContPost}
    {s0 : SymState} (hregs : s0.regs.length = 2) (hstk : s0.stack.length = 0)
    (HB : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK K) s0 gzLookDJList) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s0 gzLookDJBlock := by
  rcases s0 with ⟨r, stk, m, os⟩
  dsimp only at hregs hstk
  dsimp only [gzLookDJList, gzLookDJBlock, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look] at HB ⊢
  simp only [List.drop] at HB ⊢
  rw [vcStmtGen_block_cons_mk, hregs, hstk]
  exact HB

theorem gzLook_djIf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {kNorm kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop}
    {kg : String → SymState → Prop} {gz : BlockId} {m : Mem} {os : OSState} {vals : FieldVals} {j : Int} {a : Nat}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvj : vals "junk" = some (.int .i32 (BitVec.ofInt 32 j))) (hj1 : -2 ^ 31 ≤ j) (hj2 : j < 2 ^ 31)
    (hav : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (HT : j = 0 → a = 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookDJInner)
    (HE : (j ≠ 0 ∨ a ≠ 0) →
      kNorm { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg }
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookDJIf := by
  have hjj : (BitVec.ofInt 32 j).toInt = j := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  dsimp only [gzLookDJInner, gzLookDJIf, gzLookDJList, gzLookDJBlock, gzLookBodyList, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at HT ⊢
  simp only [List.drop] at HT ⊢
  refine vcStmt_if_logAnd_pure (P := decide (j = 0)) (Q := decide (a = 0)) ?_ ?_
    (fun hP hQ => HT (of_decide_eq_true hP) (of_decide_eq_true hQ)) (fun hPQ => HE ?_)
  · unfold vcExprR
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _)
      (by decide) (fun _ hp => by cases hp) hvj ?_
    rw [vcExprR_lit_mk, show Sem.ofIntCast .i32 0 = .int .i32 (BitVec.ofInt IntKind.i32.bits 0) from rfl]
    refine vcBinary_i32_eq (a' := BitVec.ofInt 32 j) (ha := ⟨rfl⟩) ⟨?_, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · simp [hj0]
      intro hc
      rw [Int.bmod_eq_of_le (by omega) (by omega)] at hc
      exact absurd hc hj0
  · intro _
    unfold vcExprR
    refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
      (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
      (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
      (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) ha (by decide) rfl ⟨?_, rfl⟩
    by_cases h0 : a = 0 <;> simp [h0, Sem.cmpOrd]
  · rcases hPQ with h1 | h1
    · exact Or.inl (by simpa using h1)
    · exact Or.inr (by simpa using h1)

end Zlib.Proof
