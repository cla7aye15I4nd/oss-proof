import Zlib.Proof.Gzread.Look.VC.VC6

/-! # `gz_look`: `if (strm->avail_in == 0 || (state->again && strm->avail_in < 4)) return 0;`
(`Zlib.Proof.GzreadLookVC7`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_u32_lit_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .eq ∨ op = .lt) {a : Nat} (ha : a < 2 ^ 32) {n : Nat} (hn : n < 2 ^ 31) {t1 : CTy}
    (ht1 : t1.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op (a : Int) (n : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .u32 (BitVec.ofNat 32 a)) t1 (Sem.ofIntCast .i32 (n : Int)) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  have hsz : (BitVec.ofNat 32 a).toNat = a := by simp [Nat.mod_eq_of_lt ha]
  have hnn : (BitVec.ofInt 32 (BitVec.ofNat 32 n).toInt).toNat = n := by
    rw [BitVec.ofInt_toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
    rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, hsz]
    refine ⟨trivial, ?_⟩
    rw [hnn]; exact hk

theorem gzLook_main_zero {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {gz : BlockId} {mm : Mem} {osm : OSState}
    {vals : FieldVals} {ag : Int} {a : Nat}
    (hsat : StructAt prog.tags mm gz 0 gzStateSchema true vals)
    (hvag : vals "again" = some (.int .i32 (BitVec.ofInt 32 ag))) (hag1 : -2 ^ 31 ≤ ag) (hag2 : ag < 2 ^ 31)
    (hav : readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (HZ : (a = 0 ∨ (ag ≠ 0 ∧ a < 4)) → k.onReturn (.int .i32 (BitVec.ofInt 32 0)) mm osm)
    (HN : a ≠ 0 → (ag = 0 ∨ 4 ≤ a) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } (gzLookBodyList.drop 5)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } (gzLookBodyList.drop 4) := by
  dsimp only [gzLookBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at HN ⊢
  simp only [List.drop] at HN ⊢
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_if_logOr_pure (P := decide (a = 0)) (Q := decide (ag ≠ 0 ∧ a < 4)) ?_ ?_ ?_ ?_
  · unfold vcExprR
    refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
      (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
      (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
      (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) ha (by decide) rfl ?_
    refine ⟨?_, rfl⟩
    by_cases h0 : a = 0 <;> simp [h0, Sem.cmpOrd]
  · intro _
    rw [vcExprR_paren_mk, vcExprR_logAnd_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
      (by decide) (fun _ hp => by cases hp) hvag ?_
    by_cases hag : ag = 0
    · subst hag
      refine vcBranch_int_eq_zero rfl ⟨by simp, rfl⟩
    · have hne : BitVec.ofInt 32 ag ≠ 0 := fun h0 => hag (by
        have := congrArg BitVec.toInt h0
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this)
      refine vcBranch_int_ne_zero hne ?_
      unfold vcExprR
      refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
        (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
        (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
        (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
      rw [vcExprR_lit_mk]
      refine vcBinary_u32_lit_cmp (n := 4) (Or.inr rfl) ha (by decide) rfl ?_
      by_cases h4 : a < 4
      · refine vcBranch_int_ne_zero (by simp [Sem.cmpOrd]; exact ⟨by omega, by decide⟩) ⟨by simp [hag, h4], rfl⟩
      · refine vcBranch_int_eq_zero (by simp [Sem.cmpOrd]; omega) ⟨by simp [hag, h4], rfl⟩
  · intro hPQ
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_i32 ?_
    simp only [SymState.exitFn_of_stack_nil]
    refine HZ ?_
    rcases hPQ with h1 | h1
    · exact Or.inl (of_decide_eq_true h1)
    · exact Or.inr (of_decide_eq_true h1)
  · intro hP hQ
    refine HN (by simpa using hP) ?_
    have := of_decide_eq_false hQ
    by_cases hag : ag = 0
    · exact Or.inl hag
    · exact Or.inr (by omega)

end Zlib.Proof
