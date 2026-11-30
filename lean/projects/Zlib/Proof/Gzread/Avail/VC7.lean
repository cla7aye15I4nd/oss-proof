import Zlib.Proof.Gzread.Avail.VC6

/-! # `gz_avail`: the byte-copy loop `do { *p++ = *q++; } while (--n);` (`Zlib.Proof.GzreadAvailVC7`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAvail_bv32_ofNat_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.ofNat IntKind.u32.bits a = BitVec.ofNat IntKind.u32.bits b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

theorem gzAvail_u32_dec {n : Nat} (hn : 1 ≤ n) (hn32 : n < 2 ^ 32) :
    vcIntBinOp .add .u32 (BitVec.ofNat IntKind.u32.bits n) .i32 (BitVec.ofInt IntKind.i32.bits (-1)) =
      (True, .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 1)), .int .u32) := by
  unfold vcIntBinOp
  rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  dsimp only [valIntNum, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofNat IntKind.u32.bits n).toNat +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl, Nat.mod_eq_of_lt hn32,
      show (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 from by decide]
    omega
  exact Prod.ext (propext ⟨fun _ => trivial, fun _ h => False.elim h⟩)
    (Prod.ext (congrArg (Val.int .u32) hbv) rfl)

theorem gzAvail_u32_cast {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits n)) =
      BitVec.ofNat IntKind.u32.bits n := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [valIntNum, IntKind.signed]
  rw [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl, Nat.mod_eq_of_lt hn, BitVec.toNat_ofInt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (↑(2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((n : Nat) : Int) < (2 ^ 32 : Int)), Int.toNat_natCast]

abbrev gzAvailCopyBody : AnnStmt :=
  AnnStmt.block [AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.incDec IncDecOp.postInc (CExpr.var "p")).deref
    (CExpr.incDec IncDecOp.postInc (CExpr.var "q")).deref)]

/-- One loop iteration: the body and the `--n` test. -/
theorem gzAvail_copy_iter {strict : Bool} {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {b : BlockId} {A Q j : Nat} {rest : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {T D : SymState → Prop} {B : SymState → Prop} {R : Val → Mem → OSState → Prop} {G : String → SymState → Prop}
    (hcb : CursorBuf m b 0 j A) (hj : j < A) (hA : A < 2 ^ 32) (hro : ROByteBuf m b Q (Q + A)) (hQ : Q + A < 2 ^ 63)
    (hT : ∀ m', j + 1 < A → CursorBuf m' b 0 (j + 1) A → MemMutRange m m' b j (j + 1) → ROByteBuf m' b Q (Q + A) →
      T { regs := ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits (A - (j + 1))), .int .u32) ::
            ("q", .ptr b (Int64.ofNat (Q + (j + 1))), (CTy.int IntKind.u8).const_.ptr) ::
            ("p", .ptr b (Int64.ofNat (j + 1)), (CTy.int IntKind.u8).ptr) :: rest,
          stack := stk, mem := m', os := os })
    (hD : ∀ m', j + 1 = A → CursorBuf m' b 0 (j + 1) A → MemMutRange m m' b j (j + 1) → ROByteBuf m' b Q (Q + A) →
      D { regs := ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits (A - (j + 1))), .int .u32) ::
            ("q", .ptr b (Int64.ofNat (Q + (j + 1))), (CTy.int IntKind.u8).const_.ptr) ::
            ("p", .ptr b (Int64.ofNat (j + 1)), (CTy.int IntKind.u8).ptr) :: rest,
          stack := stk, mem := m', os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy
      { normal := fun s2 => vcExprR prog zlibPointerConfig contracts baseEnv s2 [] [] (.incDec .preDec (.var "n"))
          fun vc _ s3 _ _ => vcBranch vc (T s3) (D s3),
        onBreak := B,
        onContinue := fun s2 => vcExprR prog zlibPointerConfig contracts baseEnv s2 [] [] (.incDec .preDec (.var "n"))
          fun vc _ s3 _ _ => vcBranch vc (T s3) (D s3),
        onReturn := R, onGoto := G }
      { regs := ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits (A - j)), .int .u32) ::
          ("q", .ptr b (Int64.ofNat (Q + j)), (CTy.int IntKind.u8).const_.ptr) ::
          ("p", .ptr b (Int64.ofNat j), (CTy.int IntKind.u8).ptr) :: rest,
        stack := stk, mem := m, os := os }
      gzAvailCopyBody := by
  rw [gzAvailCopyBody, vcStmtGen_block_cons_mk]
  refine gzAvail_copy_byte hcb hj hro hQ fun m' hcb' hmut' hro' => ?_
  rw [vcStmtListGen_nil_mk]
  simp only [symState_exitBlock_mk, List.length_cons, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil,
    freeStack_nil]
  rw [vcExprR_incDec_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, decide_true, ↓reduceIte]
  rw [vcIncDecVarCont_some]
  simp only [List.not_mem_nil, val_int_ne_undef, CTy.isConst, not_false_eq_true, true_and, ne_eq]
  dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ↓reduceDIte]
  rw [gzAvail_u32_dec (by omega) (by omega)]
  dsimp only [vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨trivial, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  simp only [RegEnv.set_cons, string_beq_eq_decide, decide_true, ↓reduceIte]
  rw [gzAvail_u32_cast (by omega)]
  rw [show A - j - 1 = A - (j + 1) by omega, show Q + j + 1 = Q + (j + 1) by omega]
  dsimp only [vcBranch_int]
  by_cases hd : j + 1 = A
  · have hbv0 : BitVec.ofNat IntKind.u32.bits (A - (j + 1)) = 0 := by rw [hd, Nat.sub_self]; rfl
    have hDv := hD m' hd hcb' hmut' hro'
    rw [hbv0] at hDv ⊢
    exact ⟨fun hnz => False.elim (hnz rfl), fun _ => hDv⟩
  · have hne0 : BitVec.ofNat IntKind.u32.bits (A - (j + 1)) ≠ 0 := by
      intro h0
      have := gzAvail_bv32_ofNat_inj (a := A - (j + 1)) (b := 0) (by omega) (by omega) h0
      omega
    exact ⟨fun _ => hT m' (by omega) hcb' hmut' hro', fun h0 => False.elim (h0 hne0)⟩

end Zlib.Proof
