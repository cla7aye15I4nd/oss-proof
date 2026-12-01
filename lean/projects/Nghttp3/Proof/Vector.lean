import Nghttp3.Safety
import Nghttp3.Code.lib.«nghttp3_vec.c»
import VCGen.Call
import VCGen.AutoCore

namespace Nghttp3.Proof.Vector

open C99 C99.Sem C99.Spec C99.Proof Machine VCGen VCGen.Call Nghttp3.Spec Nghttp3.Vec

private abbrev vecTy := CTy.typedef "nghttp3_vec" (.structTy "nghttp3_vec")
private abbrev sizeTy := CTy.typedef "size_t" (.int .u64)
private abbrev resultTy := CTy.typedef "uint64_t" (.int .u64)
private abbrev params (p : Val) (n : BitVec IntKind.u64.bits) : RegEnv :=
  [("n", .int .u64 n, sizeTy), ("vec", p, .ptr (.const_ vecTy))]

private def measure (s : SymState) : Nat :=
  match s.regs.lookup "n", s.regs.lookup "i" with
  | some (.int .u64 n, _), some (.int .u64 i, _) => n.toNat - i.toNat
  | _, _ => 0

private def sumVal (m : Mem) (p : Val) (i : Nat) : BitVec IntKind.u64.bits :=
  vecSum m p i

private def invariant (m : Mem) (os : OSState) (p : Val) (n : BitVec IntKind.u64.bits)
    (_ : SymState) (remaining : Nat) (s : SymState) : Prop :=
  ∃ i ≤ n.toNat, remaining = n.toNat - i ∧ s = {
    mem := m, os := os, regs := [
      ("res", .int .u64 (sumVal m p i), resultTy),
      ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy)] ++ params p n }

private def config (m : Mem) (os : OSState) (p : Val) (n : BitVec IntKind.u64.bits) : AnnConfig where
  loops := fun _ => some ⟨invariant m os p n, measure⟩

private theorem vcIntBinOp_u64_add (a b : BitVec IntKind.u64.bits) :
    (vcIntBinOp .add .u64 a .u64 b).1 ∧
    (vcIntBinOp .add .u64 a .u64 b).2 = (.int .u64 (a + b), .int .u64) := by
  unfold vcIntBinOp
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat]
  exact ⟨False.elim, trivial⟩

private theorem vcIntBinOp_u64_add_one (a : BitVec IntKind.u64.bits) :
    (vcIntBinOp .add .u64 a .i32 (BitVec.ofInt IntKind.i32.bits 1)).1 ∧
    (vcIntBinOp .add .u64 a .i32 (BitVec.ofInt IntKind.i32.bits 1)).2 = (.int .u64 (a + 1), .int .u64) := by
  unfold vcIntBinOp
  rw [show IntKind.usualArith .u64 .i32 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat]
  exact ⟨False.elim, rfl⟩

private theorem vcCast_u64 (m : Mem) (ty : CTy) (hty : ty.unqual = .int .u64)
    (v : BitVec IntKind.u64.bits) (K : Val → CTy → Prop) :
    vcCast m ty (.int .u64 v) K ↔ K (.int .u64 v) ty := by
  unfold vcCast vcPureCast?
  simp only [hty, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
    ofIntCast, valIntNum, IntKind.signed, bitVec_ofInt_toNat]

private theorem evalPtrAdd_vec {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {i n : Nat}
    (hb : m.blocks b = some blk)
    (hsz : sizeofTy tags (.const_ vecTy) = 16)
    (hbd : Mem.inBounds blk off (16 * n) = true)
    (hi : i < n) :
    evalPtrAdd strict tags m (.ptr b off) (.const_ vecTy) (i : Int) =
      some (.ptr b (Int64.ofInt (off.toInt + (16 * i : Nat)))) := by
  rw [inBounds_iff] at hbd
  unfold evalPtrAdd strict
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hsz, bind, Option.bind]
  have hmul : (i : Int) * max 1 ((16 : Nat) : Int) = ((16 * i : Nat) : Int) := by
    change (i : Int) * 16 = ((16 * i : Nat) : Int)
    omega
  have hlo : 0 ≤ off.toInt + ((16 * i : Nat) : Int) := by omega
  have hhi : off.toInt + ((16 * i : Nat) : Int) ≤ blk.size := by omega
  simp only [hmul, hlo, hhi, decide_true, Bool.and_self, guard_true, pure, Pure.pure]

private theorem vecLenAt_some {m : Mem} {b : BlockId} {off : Int64} {i : Nat}
    (h : (vecLenAt m (.ptr b off) i).isSome) :
    ∃ v : BitVec IntKind.u64.bits,
      readVal [] m b (Int64.ofInt (off.toInt + (16 * i : Nat) + 8)) (.int .u64) = some (.int .u64 v) ∧
      vecLenAt m (.ptr b off) i = some v := by
  unfold vecLenAt at h ⊢
  dsimp only [bind, Option.bind] at h ⊢
  cases hr : readVal [] m b (Int64.ofInt (off.toInt + (16 * i : Nat) + 8)) (.int .u64) with
  | none => rw [hr] at h; cases h
  | some val =>
    rw [hr] at h
    cases val with
    | «int» k v =>
      cases k with
      | u64 => exact ⟨v, rfl, rfl⟩
      | _ => cases h
    | _ => cases h

theorem body (prog : Prog) (p : Val) (n : BitVec IntKind.u64.bits) (mem : Mem) (os0 : OSState)
    (valid : ValidVec mem p (UInt64.ofBitVec n))
    (size : sizeofTy prog.tags (.const_ vecTy) = 16)
    (layout : fieldLayout? prog.tags (.const_ vecTy) "len" = some (8, sizeTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) vecTU_fn_nghttp3_vec_len
      (annotateCStmt (config mem os0 p n) vecTU_fn_nghttp3_vec_len.body)
      (fun m os args => m = mem ∧ os = os0 ∧ args = [p, .int .u64 n])
      (fun _ _ _ rv m' _ => rv = .int .u64 (vecSum mem p n.toNat) ∧ ∀ b, m'.blocks b = mem.blocks b) := by
  rintro m os args _ _ ⟨rfl, rfl, rfl⟩
  dsimp only [vecTU_fn_nghttp3_vec_len, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, config,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  iterate 8 vc_unfold
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits],
    by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], ⟨_, rfl⟩, ?_⟩
  rintro _ rfl
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rintro _ rfl
    exact ⟨0, Nat.zero_le _, rfl, rfl⟩
  · rintro _ _ ⟨i, hi, rfl, rfl⟩
    simp only [params]
    iterate 7 vc_unfold
    have hi64 : i < 2 ^ IntKind.u64.bits := Nat.lt_of_le_of_lt hi n.isLt
    have ui : (BitVec.ofNat IntKind.u64.bits i).toNat = i := Nat.mod_eq_of_lt hi64
    rw [ui]
    by_cases hilt : i < n.toNat
    · have hcmp : decide ((i : Int) < (n.toNat : Int)) = true := by simp [hilt]
      rw [hcmp]
      refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
      have hne0 : (UInt64.ofBitVec n).toNat ≠ 0 := by
        change n.toNat ≠ 0
        omega
      rcases valid with h0 | ⟨b, off, blk, rfl, hb, hbd, _, hlen⟩
      · exact absurd h0 hne0
      refine ⟨Val.noConfusion, ?_⟩
      vc_unfold
      rw [ui]
      rw [evalPtrAdd_vec hb size hbd hilt, layout]
      dsimp only
      have hbd' := inBounds_iff.mp hbd
      have hnt : (UInt64.ofBitVec n).toNat = n.toNat := rfl
      rw [hnt] at hbd'
      have hlt63 : off.toInt + ((16 * i : Nat) : Int) < 2 ^ 63 := by
        have := blk.sizeLt
        rw [ptrDiffLimit_val] at this
        omega
      have hoff : (Int64.ofInt (off.toInt + ((16 * i : Nat) : Int))).toInt =
          off.toInt + ((16 * i : Nat) : Int) :=
        int64_ofInt_toInt (by omega) hlt63
      obtain ⟨v, hread, hv⟩ := vecLenAt_some (hlen i hilt)
      have hread' : readVal prog.tags m b
          (Int64.ofInt ((Int64.ofInt (off.toInt + ((16 * i : Nat) : Int))).toInt + (8 : Nat))) sizeTy =
          some (.int .u64 v) := by
        rw [hoff]
        exact hread
      rw [hread']
      unfold vcDiscardAssignStepCont
      dsimp only [Sem.assignOpToBin?, CTy.decay]
      refine ⟨rfl, ⟨blk, hb⟩, rfl, Val.noConfusion, ?_⟩
      unfold vcBinary
      dsimp only [CTy.intKind?, CTy.unqual]
      obtain ⟨hadd1, hadd2⟩ := vcIntBinOp_u64_add (sumVal m (.ptr b off) i) v
      refine ⟨hadd1, ?_⟩
      rw [hadd2]
      dsimp only
      apply (vcCast_u64 m resultTy rfl _ _).mpr
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro _ rfl
      have hexit :
          ({ regs := RegEnv.set [("res", .int .u64 (sumVal m (.ptr b off) i), resultTy),
                       ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
                       ("n", .int .u64 n, sizeTy),
                       ("vec", .ptr b off, vecTy.const_.ptr)] "res"
              (.int .u64 (sumVal m (.ptr b off) i + v)) resultTy,
             stack := [], mem := m, os := os } : SymState).exitBlock 4 0 =
          { regs := [("res", .int .u64 (sumVal m (.ptr b off) i + v), resultTy),
                     ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
                     ("n", .int .u64 n, sizeTy),
                     ("vec", .ptr b off, vecTy.const_.ptr)],
            stack := [], mem := m, os := os } := by
        simp [SymState.exitBlock, RegEnv.set]
      rw [hexit]
      unfold vcExprDiscard vcExprR
      simp only [RegEnv.lookup, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
      unfold vcBinary
      dsimp only [CTy.intKind?, CTy.unqual]
      obtain ⟨hinc1, hinc2⟩ := vcIntBinOp_u64_add_one (BitVec.ofNat IntKind.u64.bits i)
      refine ⟨hinc1, ?_⟩
      rw [hinc2]
      dsimp only
      apply (vcCast_u64 m sizeTy rfl _ _).mpr
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro _ rfl
      have hsum : sumVal m (.ptr b off) (i + 1) = sumVal m (.ptr b off) i + v :=
        congrArg (fun x => vecSum m (.ptr b off) i + Option.getD x 0) hv
      have hstep : BitVec.ofNat IntKind.u64.bits i + (1 : BitVec IntKind.u64.bits) =
          BitVec.ofNat IntKind.u64.bits (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
      have ui1 : (BitVec.ofNat IntKind.u64.bits (i + 1)).toNat = i + 1 :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hilt n.isLt)
      have hnext :
          RegEnv.set [("res", .int .u64 (sumVal m (.ptr b off) i + v), resultTy),
            ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
            ("n", .int .u64 n, sizeTy),
            ("vec", .ptr b off, vecTy.const_.ptr)] "i"
              (.int .u64 (BitVec.ofNat IntKind.u64.bits i + 1)) sizeTy =
          [("res", .int .u64 (sumVal m (.ptr b off) (i + 1)), resultTy),
           ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits (i + 1)), sizeTy)] ++ params (.ptr b off) n := by
        simp [RegEnv.set, hsum, params]
        exact hstep
      rw [hnext]
      have hmeas : measure {
          regs := [("res", .int .u64 (sumVal m (.ptr b off) (i + 1)), resultTy),
                   ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits (i + 1)), sizeTy)] ++ params (.ptr b off) n,
          stack := [], mem := m, os := os } = n.toNat - (i + 1) := by
        simp [measure, params, ui1]
      rw [hmeas]
      exact ⟨by omega, i + 1, hilt, rfl, rfl⟩
    · have hcmp : decide ((i : Int) < (n.toNat : Int)) = false := by simp; omega
      rw [hcmp]
      refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
      have hieq : i = n.toNat := by omega
      subst hieq
      rfl

end Nghttp3.Proof.Vector
