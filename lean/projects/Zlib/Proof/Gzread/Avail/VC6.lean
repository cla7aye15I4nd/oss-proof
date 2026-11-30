import Zlib.Proof.Gzread.Avail.VC5

/-! # `gz_avail`: the byte-copy step `*p++ = *q++` (`Zlib.Proof.GzreadAvailVC6`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAvail_stmtList_expr {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState}
    {e : CExpr} {tl : List AnnStmt} :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (AnnStmt.expr e :: tl) =
      vcExprDiscard prog cfg contracts baseEnv s [] [] e (fun s1 _ _ =>
        vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 tl) := by
  cases tl <;> simp [vcStmtListGen, vcStmtGen]

theorem gzAvail_roByteBuf_mut {m m' : Mem} {ob fb : BlockId} {outPos1 outPos2 outCap lo hi : Nat}
    (hcb' : CursorBuf m' ob 0 outPos2 outCap) (hmut : MemMutRange m m' ob outPos1 outPos2)
    (hro : ROByteBuf m fb lo hi) : ROByteBuf m' fb lo hi := by
  by_cases hfeq : fb = ob
  · subst hfeq
    rcases hro with ⟨blk, hb, h1, h2, hbytes⟩
    obtain ⟨blk', hb', hmeta, hkeep⟩ := hmut.2.2 blk hb
    rcases hcb' with ⟨blk'', hb'', _, _, _, _, hbytes'⟩
    rw [hb'] at hb''; cases hb''
    refine ⟨blk', hb', h1, hmeta.1.symm ▸ h2, fun i hlo hhi => ?_⟩
    by_cases hin : outPos1 ≤ i ∧ i < outPos2
    · exact hbytes' i (by omega) hin.2
    · rw [hkeep i (by omega)]
      exact hbytes i hlo hhi
  · exact ROByteBuf.of_memMut_ne hro hmut hfeq

theorem gzAvail_ofNat_add1 {n : Nat} (h : n + 1 < 2 ^ 63) :
    (Int64.ofNat n).toInt = n ∧ Int64.ofInt ((Int64.ofNat n).toInt + 1) = Int64.ofNat (n + 1) := by
  have h1 : (Int64.ofNat n).toInt = n := by
    change (BitVec.ofNat 64 n).toInt = (n : Int)
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨h1, ?_⟩
  rw [h1, show ((n : Int) + 1) = ((n + 1 : Nat) : Int) by omega]
  exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)

theorem gzAvail_copy_byte {strict : Bool} {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {k : ContPost} {b : BlockId} {A Q j : Nat} {nv : Val} {rest : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {tl : List AnnStmt}
    (hcb : CursorBuf m b 0 j A) (hj : j < A) (hro : ROByteBuf m b Q (Q + A)) (hQ : Q + A < 2 ^ 63)
    (hk : ∀ m', CursorBuf m' b 0 (j + 1) A → MemMutRange m m' b j (j + 1) → ROByteBuf m' b Q (Q + A) →
      vcStmtListGen strict prog zlibPointerConfig contracts baseEnv retTy k
        { regs := ("n", nv, .int .u32) :: ("q", .ptr b (Int64.ofNat (Q + j + 1)), (CTy.int IntKind.u8).const_.ptr) ::
            ("p", .ptr b (Int64.ofNat (j + 1)), (CTy.int IntKind.u8).ptr) :: rest,
          stack := stk, mem := m', os := os } tl) :
    vcStmtListGen strict prog zlibPointerConfig contracts baseEnv retTy k
      { regs := ("n", nv, .int .u32) :: ("q", .ptr b (Int64.ofNat (Q + j)), (CTy.int IntKind.u8).const_.ptr) ::
          ("p", .ptr b (Int64.ofNat j), (CTy.int IntKind.u8).ptr) :: rest,
        stack := stk, mem := m, os := os }
      (AnnStmt.expr (.assign .eq (.deref (.incDec .postInc (.var "p"))) (.deref (.incDec .postInc (.var "q")))) :: tl) := by
  obtain ⟨hj64, hj1⟩ := gzAvail_ofNat_add1 (n := j) (by omega)
  obtain ⟨hq64, hq1⟩ := gzAvail_ofNat_add1 (n := Q + j) (by omega)
  rw [gzAvail_stmtList_expr]; vc_unfold_to_loop
  rw [vcIncDecVarCont_some]
  simp only [List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, CTy.isConst, true_and]
  dsimp only [vcBinary, CTy.isPtr, CTy.unqual, isFnCTy]
  simp only [Bool.or_false, Bool.true_and,
    show (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, CTy.isPtr, CTy.unqual,
    Bool.true_or, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 1).toInt = (1 : Int) from rfl]
  have hpadd := hcb.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags) (el := .int .u8) (k := 1)
    hj64 (by omega) rfl
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, hpadd, show (↑(1 : Nat) : Int) = (1 : Int) from rfl, hj1]
  dsimp only [Option.map_some, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨b, _, rfl⟩, ?_⟩
  intro off' hoff'; subst hoff'
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  vc_unfold_to_loop
  rw [vcIncDecVarCont_some]
  simp only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, reduceCtorEq, CTy.isConst, String.reduceEq,
    not_false_eq_true, true_and]
  dsimp only [vcBinary, CTy.isPtr, CTy.unqual, isFnCTy]
  simp only [Bool.or_false, Bool.true_and,
    show (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, CTy.isPtr, CTy.unqual,
    Bool.true_or, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 1).toInt = (1 : Int) from rfl]
  have hqadd := hro.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags) (el := (CTy.int IntKind.u8).const_)
    (k := 1) hq64 (by omega) rfl
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, hqadd, show (↑(1 : Nat) : Int) = (1 : Int) from rfl, hq1]
  dsimp only [Option.map_some, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨b, _, rfl⟩, ?_⟩
  intro qoff' hqoff'; subst hqoff'
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  obtain ⟨u, hread_u⟩ := hro.readByte (tags := prog.tags) (el := (CTy.int IntKind.u8).const_) hq64
    (by omega) (by omega) rfl
  obtain ⟨blk_q, hb_q, _⟩ := hro
  dsimp only [vcReadDerefPlace, isNonAggRvalTy, CTy.unqual]
  refine ⟨rfl, ⟨blk_q, hb_q⟩, (fun _ h => by cases h), ?_⟩
  rw [hread_u]
  dsimp only [vcAssignPlaceFinish, sizeofTy, IntKind.bytes, Sem.assignOpToBin?, vcCast, vcPureCast?, ValScalarTyped]
  have hcb_c := hcb; rcases hcb_c with ⟨blk_o, hb_o, _, _, _, _, _⟩
  obtain ⟨m', hwr', hcb', hmut'⟩ := hcb.writeByte_advance (el := .int .u8) hj64 hj rfl rfl u.toBitVec
  refine ⟨⟨blk_o, hb_o⟩, (fun _ h => by cases h), ⟨_, rfl⟩, ?_⟩
  have hu_id : ofIntCast IntKind.u8 (valIntNum IntKind.u8 u.toBitVec) = .int .u8 u.toBitVec := by
    dsimp only [ofIntCast, valIntNum, IntKind.signed]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    change BitVec.ofInt 8 ↑u.toBitVec.toNat = u.toBitVec
    apply BitVec.eq_of_toNat_eq
    have := u.toBitVec.isLt
    simp
  change match Sem.writeVal m b (Int64.ofNat j) (.int .u8)
      (ofIntCast IntKind.u8 (valIntNum IntKind.u8 u.toBitVec)) with
    | some m' => _ | none => False
  rw [hu_id, hwr']
  exact hk m' hcb' hmut' (gzAvail_roByteBuf_mut hcb' hmut' ⟨blk_q, hb_q, by assumption⟩)

end Zlib.Proof
