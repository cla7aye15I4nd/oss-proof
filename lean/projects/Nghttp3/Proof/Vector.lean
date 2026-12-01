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

/-! ## Internal Helper: `nghttp3_vec_len_uvarint` -/

def varintMax : Nat := 2 ^ 62 - 1

def vecNatSum (m : Mem) (p : Val) : Nat → Nat
  | 0 => 0
  | i + 1 => vecNatSum m p i + ((vecLenAt m p i).getD 0).toNat

private theorem vecNatSum_mono {m : Mem} {p : Val} {i j : Nat} (hij : i ≤ j) :
    vecNatSum m p i ≤ vecNatSum m p j := by
  induction j with
  | zero =>
    have h0 : i = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ k ih =>
    by_cases h : i ≤ k
    · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    · have heq : i = k + 1 := by omega
      subst heq
      exact Nat.le_refl _

private abbrev uvarintParams (dest p : Val) (n : BitVec IntKind.u64.bits) : RegEnv :=
  [("n", .int .u64 n, sizeTy), ("vec", p, .ptr (.const_ vecTy)), ("dest", dest, .ptr resultTy)]

private def uvarintInv (m : Mem) (os : OSState) (dest p : Val) (n : BitVec IntKind.u64.bits)
    (_ : SymState) (remaining : Nat) (s : SymState) : Prop :=
  ∃ i ≤ n.toNat, vecNatSum m p i ≤ varintMax ∧ remaining = n.toNat - i ∧
    ∃ lenVal, s = {
      mem := m, os := os, regs := [
        ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
        ("len", lenVal, sizeTy),
        ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m p i)), resultTy)] ++
        uvarintParams dest p n }

private def uvarintConfig (m : Mem) (os : OSState) (dest p : Val) (n : BitVec IntKind.u64.bits) :
    AnnConfig where
  loops := fun _ => some ⟨uvarintInv m os dest p n, measure⟩

private theorem writeVal_u64_some {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hbd : Mem.inBounds blk off 8 = true) (hal : Mem.isAligned blk off 8 = true)
    (v : BitVec IntKind.u64.bits) :
    ∃ m', writeVal m b off resultTy (.int .u64 v) = some m' := by
  unfold writeVal
  have hal' : Mem.isAligned blk off IntKind.u64.align = true := hal
  simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?,
    hal', valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  unfold Mem.writeBytes
  split
  · next h => rw [hb] at h; cases h
  · next blk' h =>
    rw [hb] at h; cases h
    split
    · exact ⟨_, rfl⟩
    · next hc =>
      exact absurd (by rw [hrw, show (Mem.encodeInt .u64 _).length = 8 from rfl, hbd]; rfl) hc

private theorem uvarint_diff_toNat (s : Nat) (hs : s ≤ varintMax) :
    (((BitVec.ofInt IntKind.u64.bits 1 <<< 62) - BitVec.ofNat IntKind.u64.bits 1) -
      BitVec.ofNat IntKind.u64.bits s).toNat = varintMax - s := by
  have hlim : (BitVec.ofInt IntKind.u64.bits 1 <<< 62) - BitVec.ofNat IntKind.u64.bits 1 =
      BitVec.ofNat IntKind.u64.bits varintMax := by decide
  rw [hlim]
  have hvlt : varintMax < 2 ^ IntKind.u64.bits := by decide
  have hslt : s < 2 ^ IntKind.u64.bits := Nat.lt_of_le_of_lt hs hvlt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hslt]
  have hpow : (2 ^ IntKind.u64.bits - s + varintMax) % 2 ^ IntKind.u64.bits = varintMax - s := by
    have h1 : 2 ^ IntKind.u64.bits - s + varintMax = (varintMax - s) + 2 ^ IntKind.u64.bits := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact hpow

private theorem i32_ofInt_toInt_small (k : Int) (hlo : -(2 ^ 31 : Int) ≤ k) (hhi : k < 2 ^ 31) :
    (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
  rw [BitVec.toInt_ofInt]
  change Int.bmod k (2 ^ 32) = k
  rw [Int.bmod_def]
  rw [show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl]
  by_cases h0 : 0 ≤ k
  · have hm : k % (2 ^ 32 : Int) = k := Int.emod_eq_of_lt h0 (by omega)
    rw [hm]
    split <;> omega
  · have hm : k % (2 ^ 32 : Int) = k + 2 ^ 32 := by
      have h2 : (k + 2 ^ 32) % (2 ^ 32 : Int) = k + 2 ^ 32 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [← h2, Int.add_emod_right]
    rw [hm]
    split <;> omega

private theorem vcIntBinOp_u64_shl_62 :
    (vcIntBinOp .shl .u64 (BitVec.ofInt IntKind.u64.bits 1) .i32 (BitVec.ofInt IntKind.i32.bits 62)).1 ∧
    (vcIntBinOp .shl .u64 (BitVec.ofInt IntKind.u64.bits 1) .i32 (BitVec.ofInt IntKind.i32.bits 62)).2 =
      (.int .u64 (BitVec.ofInt IntKind.u64.bits 1 <<< 62), .int .u64) := by
  unfold vcIntBinOp
  rw [show IntKind.promote .u64 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    i32_ofInt_toInt_small 62 (by omega) (by omega), bitVec_ofInt_toNat]
  exact ⟨⟨by omega, by decide⟩, rfl⟩

private theorem vcIntBinOp_u64_sub_one (a : BitVec IntKind.u64.bits) :
    (vcIntBinOp .sub .u64 a .i32 (BitVec.ofInt IntKind.i32.bits 1)).1 ∧
    (vcIntBinOp .sub .u64 a .i32 (BitVec.ofInt IntKind.i32.bits 1)).2 =
      (.int .u64 (a - BitVec.ofNat IntKind.u64.bits 1), .int .u64) := by
  unfold vcIntBinOp
  rw [show IntKind.usualArith .u64 .i32 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    i32_ofInt_toInt_small 1 (by omega) (by omega), bitVec_ofInt_toNat]
  exact ⟨False.elim, rfl⟩

private theorem vcIntBinOp_u64_sub (a b : BitVec IntKind.u64.bits) :
    (vcIntBinOp .sub .u64 a .u64 b).1 ∧
    (vcIntBinOp .sub .u64 a .u64 b).2 = (.int .u64 (a - b), .int .u64) := by
  unfold vcIntBinOp
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat]
  exact ⟨False.elim, trivial⟩

private theorem vcIntBinOp_u64_gt (a b : BitVec IntKind.u64.bits) :
    (vcIntBinOp .gt .u64 a .u64 b).1 ∧
    (vcIntBinOp .gt .u64 a .u64 b).2 =
      (.int .i32 (if decide ((a.toNat : Int) > (b.toNat : Int)) then 1 else 0), .int .i32) := by
  unfold vcIntBinOp
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat, Sem.cmpOrd]
  exact ⟨trivial, trivial⟩

private theorem eval_uvarint_cond (prog : Prog) (m : Mem) (os : OSState)
    (dest p : Val) (n v : BitVec IntKind.u64.bits) (i s_nat : Nat)
    (hle : s_nat ≤ varintMax)
    (T F : SymState → Prop) :
    let st : SymState := {
      regs := [("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
        ("len", .int .u64 v, sizeTy),
        ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits s_nat), resultTy),
        ("n", .int .u64 n, sizeTy), ("vec", p, vecTy.const_.ptr),
        ("dest", dest, resultTy.ptr)],
      mem := m, os := os }
    ((varintMax < s_nat + v.toNat → T st) ∧ (¬ varintMax < s_nat + v.toNat → F st)) →
    vcExprR prog strict (SpecEnv.empty prog strict Libc.ExtStep).toContracts
      (prog.fnStatics "nghttp3_vec_len_uvarint" ++ prog.globalEnv) st [] []
      (CExpr.binary BinOp.gt (CExpr.var "len")
        (CExpr.binary BinOp.sub
          (CExpr.binary BinOp.sub
              (CExpr.binary BinOp.shl (CExpr.lit 1 IntKind.u64 LitSuffix.ULL) (CExpr.lit 62)).paren
              (CExpr.lit 1)).paren
          (CExpr.var "res")))
      (fun vc _ s1 _ _ => vcBranch vc (T s1) (F s1)) := by
  intro st ⟨hT, hF⟩
  dsimp only [st]
  simp only [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_var_mk, vcExprR_lit_mk,
    RegEnv.lookup, String.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, ofIntCast, CTy.decay, isScalarPlaceTy_typedef, isScalarPlaceTy_int,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
  unfold vcBinary
  dsimp only [CTy.intKind?, CTy.unqual]
  obtain ⟨hshl1, hshl2⟩ := vcIntBinOp_u64_shl_62
  refine ⟨hshl1, ?_⟩
  rw [hshl2]
  dsimp only [CTy.intKind?, CTy.unqual]
  obtain ⟨hsub1a, hsub1b⟩ := vcIntBinOp_u64_sub_one (BitVec.ofInt IntKind.u64.bits 1 <<< 62)
  refine ⟨hsub1a, ?_⟩
  rw [hsub1b]
  dsimp only [CTy.intKind?, CTy.unqual]
  obtain ⟨hsub2a, hsub2b⟩ := vcIntBinOp_u64_sub
    ((BitVec.ofInt IntKind.u64.bits 1 <<< 62) - BitVec.ofNat IntKind.u64.bits 1)
    (BitVec.ofNat IntKind.u64.bits s_nat)
  refine ⟨hsub2a, ?_⟩
  rw [hsub2b]
  dsimp only [CTy.intKind?, CTy.unqual]
  obtain ⟨hgta, hgtb⟩ := vcIntBinOp_u64_gt v
    (((BitVec.ofInt IntKind.u64.bits 1 <<< 62) - BitVec.ofNat IntKind.u64.bits 1) -
      BitVec.ofNat IntKind.u64.bits s_nat)
  refine ⟨hgta, ?_⟩
  rw [hgtb]
  dsimp only
  rw [vcBranch_int, uvarint_diff_toNat s_nat hle]
  by_cases hovf : varintMax < s_nat + v.toNat
  · have hlt : varintMax - s_nat < v.toNat := Nat.sub_lt_left_of_lt_add hle hovf
    have hgt : decide ((v.toNat : Int) > ((varintMax - s_nat : Nat) : Int)) = true :=
      decide_eq_true (Int.ofNat_lt.mpr hlt)
    rw [hgt]
    exact ⟨fun _ => hT hovf, fun h => absurd (by decide) h⟩
  · have hgt : decide ((v.toNat : Int) > ((varintMax - s_nat : Nat) : Int)) = false := by
      apply decide_eq_false
      intro hlt
      have hlt' : varintMax - s_nat < v.toNat := Int.ofNat_lt.mp hlt
      have h1 := Nat.add_lt_add_left hlt' s_nat
      rw [Nat.add_sub_of_le hle] at h1
      exact hovf h1
    rw [hgt]
    exact ⟨fun h => absurd rfl h, fun _ => hF hovf⟩

theorem uvarint_body (prog : Prog) (dest p : Val) (n : BitVec IntKind.u64.bits)
    (mem : Mem) (os0 : OSState)
    (valid : ValidVec mem p (UInt64.ofBitVec n))
    (hdest : vecNatSum mem p n.toNat ≤ varintMax →
      ∃ db doff dblk, dest = .ptr db doff ∧ mem.blocks db = some dblk ∧
        dblk.perm = .rw ∧ Mem.inBounds dblk doff 8 = true ∧ Mem.isAligned dblk doff 8 = true)
    (size : sizeofTy prog.tags (.const_ vecTy) = 16)
    (layout : fieldLayout? prog.tags (.const_ vecTy) "len" = some (8, sizeTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) vecTU_fn_nghttp3_vec_len_uvarint
      (annotateCStmt (uvarintConfig mem os0 dest p n) vecTU_fn_nghttp3_vec_len_uvarint.body)
      (fun m os args => m = mem ∧ os = os0 ∧ args = [dest, p, .int .u64 n])
      (fun _ _ _ rv m' _ =>
        (vecNatSum mem p n.toNat ≤ varintMax ∧ rv = .int .i32 0 ∧
          ∃ db doff m1, dest = .ptr db doff ∧
            writeVal mem db doff resultTy (.int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum mem p n.toNat))) = some m1 ∧
            ∀ b, m'.blocks b = m1.blocks b) ∨
        (varintMax < vecNatSum mem p n.toNat ∧ rv = .int .i32 (BitVec.ofInt IntKind.i32.bits (-1)) ∧
          ∀ b, m'.blocks b = mem.blocks b)) := by
  rintro m os args _ _ ⟨rfl, rfl, rfl⟩
  dsimp only [vecTU_fn_nghttp3_vec_len_uvarint, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    uvarintConfig, fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  iterate 12 vc_unfold
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], ⟨_, rfl⟩, ?_⟩
  rintro _ rfl
  iterate 6 vc_unfold
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits],
    by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits],
    ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro _ rfl
    exact ⟨0, Nat.zero_le _, Nat.zero_le _, rfl, .undef, rfl⟩
  · rintro _ _ ⟨i, hi, hle, rfl, lenVal, rfl⟩
    simp only [uvarintParams]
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
      refine ⟨rfl, ⟨blk, hb⟩, ?_⟩
      unfold vcDiscardAssignStepCont
      dsimp only [Sem.assignOpToBin?]
      refine ⟨rfl, ?_⟩
      apply (vcCast_u64 m sizeTy rfl _ _).mpr
      refine ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
      have hsetLen :
          RegEnv.set [("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
            ("len", lenVal, sizeTy),
            ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) i)), resultTy),
            ("n", .int .u64 n, sizeTy), ("vec", .ptr b off, vecTy.const_.ptr),
            ("dest", dest, resultTy.ptr)] "len" (.int .u64 v) sizeTy =
          [("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
           ("len", .int .u64 v, sizeTy),
           ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) i)), resultTy),
           ("n", .int .u64 n, sizeTy), ("vec", .ptr b off, vecTy.const_.ptr),
           ("dest", dest, resultTy.ptr)] := by
        simp [RegEnv.set]
      rw [hsetLen, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
      have hnextSum : vecNatSum m (.ptr b off) (i + 1) = vecNatSum m (.ptr b off) i + v.toNat := by
        change vecNatSum m (.ptr b off) i + ((vecLenAt m (.ptr b off) i).getD 0).toNat = _
        rw [hv]
        rfl
      apply eval_uvarint_cond prog m os dest (.ptr b off) n v i (vecNatSum m (.ptr b off) i) hle
      refine ⟨fun hovf => ?_, fun hnot => ?_⟩
      · rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
        dsimp only
        simp only [vcExprR_unary_mk, vcExprR_lit_mk, vcUnary_int_mk, vcUnBody_i32,
          promote_i32, isVoid_int, Bool.false_eq_true, ↓reduceIte,
          vcCast_int, vcPureCast?, ofIntCast, valIntNum, IntKind.signed,
          SymState.exitFn_of_stack_nil]
        have hgtN : varintMax < vecNatSum m (.ptr b off) n.toNat :=
          Nat.lt_of_lt_of_le (hnextSum ▸ hovf) (vecNatSum_mono hilt)
        have hrange : IntKind.i32.inRange (-(BitVec.ofInt IntKind.i32.bits 1).toInt) = true := by
          rw [i32_ofInt_toInt_small 1 (by omega) (by omega)]
          decide
        have hneg1 : BitVec.ofInt IntKind.i32.bits
            (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt)).toInt =
            BitVec.ofInt IntKind.i32.bits (-1) := by
          rw [i32_ofInt_toInt_small 1 (by omega) (by omega),
              i32_ofInt_toInt_small (-1) (by omega) (by omega)]
        exact ⟨hrange, Or.inr ⟨hgtN, congrArg (Val.int .i32) hneg1, fun _ => trivial⟩⟩
      · dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
        dsimp only
        rw [vcExprDiscard_assign_var_mk]
        simp only [RegEnv.lookup, String.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          vcDiscardAssignVarCont_some, vcExprR_var_mk, vcVarCont_some]
        unfold vcDiscardAssignStepCont
        dsimp only [Sem.assignOpToBin?, CTy.decay]
        unfold vcBinary
        dsimp only [CTy.intKind?, CTy.unqual]
        obtain ⟨hadd1, hadd2⟩ := vcIntBinOp_u64_add (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) i)) v
        rw [hadd2]
        dsimp only
        refine ⟨rfl, List.not_mem_nil, Val.noConfusion, List.not_mem_nil, rfl, rfl, Val.noConfusion, hadd1, ?_⟩
        apply (vcCast_u64 m resultTy rfl _ _).mpr
        refine ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
        have hle1 : vecNatSum m (.ptr b off) (i + 1) ≤ varintMax := hnextSum ▸ Nat.le_of_not_lt hnot
        have hsumBv :
            BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) i) + v =
              BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) (i + 1)) := by
          apply BitVec.eq_of_toNat_eq
          have hlt1 : vecNatSum m (.ptr b off) (i + 1) < 2 ^ IntKind.u64.bits :=
            Nat.lt_of_le_of_lt hle1 (by decide)
          have hlt0 : vecNatSum m (.ptr b off) i < 2 ^ IntKind.u64.bits :=
            Nat.lt_of_le_of_lt hle (by decide)
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1, hnextSum, Nat.mod_eq_of_lt (hnextSum ▸ hlt1)]
        have hexit :
            ({ regs := RegEnv.set [("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
                 ("len", .int .u64 v, sizeTy),
                 ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) i)), resultTy),
                 ("n", .int .u64 n, sizeTy), ("vec", .ptr b off, vecTy.const_.ptr),
                 ("dest", dest, resultTy.ptr)] "res"
                 (.int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) i) + v)) resultTy,
               stack := [], mem := m, os := os } : SymState).exitBlock 6 0 =
            { regs := [("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
                ("len", .int .u64 v, sizeTy),
                ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) (i + 1))), resultTy),
                ("n", .int .u64 n, sizeTy), ("vec", .ptr b off, vecTy.const_.ptr),
                ("dest", dest, resultTy.ptr)],
              stack := [], mem := m, os := os } := by
          simp [SymState.exitBlock, RegEnv.set, hsumBv]
        rw [hexit]
        unfold vcExprDiscard vcExprR
        simp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
        refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
        unfold vcBinary
        dsimp only [CTy.intKind?, CTy.unqual]
        obtain ⟨hinc1, hinc2⟩ := vcIntBinOp_u64_add_one (BitVec.ofNat IntKind.u64.bits i)
        refine ⟨hinc1, ?_⟩
        rw [hinc2]
        dsimp only
        apply (vcCast_u64 m sizeTy rfl _ _).mpr
        refine ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
        have hstep : BitVec.ofNat IntKind.u64.bits i + (1 : BitVec IntKind.u64.bits) =
            BitVec.ofNat IntKind.u64.bits (i + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add]
        have ui1 : (BitVec.ofNat IntKind.u64.bits (i + 1)).toNat = i + 1 :=
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hilt n.isLt)
        have hnext :
            RegEnv.set [("i", .int .u64 (BitVec.ofNat IntKind.u64.bits i), sizeTy),
              ("len", .int .u64 v, sizeTy),
              ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) (i + 1))), resultTy),
              ("n", .int .u64 n, sizeTy), ("vec", .ptr b off, vecTy.const_.ptr),
              ("dest", dest, resultTy.ptr)] "i"
                (.int .u64 (BitVec.ofNat IntKind.u64.bits i + 1)) sizeTy =
            [("i", .int .u64 (BitVec.ofNat IntKind.u64.bits (i + 1)), sizeTy),
             ("len", .int .u64 v, sizeTy),
             ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) (i + 1))), resultTy)] ++
              uvarintParams dest (.ptr b off) n := by
          simp [RegEnv.set, uvarintParams]
          exact hstep
        rw [hnext]
        have hmeas : measure {
            regs := [("i", .int .u64 (BitVec.ofNat IntKind.u64.bits (i + 1)), sizeTy),
              ("len", .int .u64 v, sizeTy),
              ("res", .int .u64 (BitVec.ofNat IntKind.u64.bits (vecNatSum m (.ptr b off) (i + 1))), resultTy)] ++
              uvarintParams dest (.ptr b off) n,
            stack := [], mem := m, os := os } = n.toNat - (i + 1) := by
          simp [measure, uvarintParams, ui1]
        rw [hmeas]
        exact ⟨Nat.sub_lt_sub_left hilt (Nat.lt_succ_self i), i + 1, hilt, hle1, rfl, .int .u64 v, rfl⟩
    · have hcmp : decide ((i : Int) < (n.toNat : Int)) = false := by simp; omega
      rw [hcmp]
      refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
      have hieq : i = n.toNat := by omega
      subst hieq
      obtain ⟨db, doff, dblk, rfl, hdb, hrw, hdbd, hdal⟩ := hdest hle
      obtain ⟨m1, hm1⟩ := writeVal_u64_some hdb hrw hdbd hdal
        (BitVec.ofNat IntKind.u64.bits (vecNatSum m p n.toNat))
      refine ⟨Val.noConfusion, ?_⟩
      simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte, CTy.isVoid, CTy.intKind?, bitVec_ofInt_toNat]
      refine ⟨⟨dblk, hdb⟩, ⟨_, rfl⟩, ?_⟩
      rw [hm1]
      exact Or.inl ⟨hle, db, doff, m1, rfl, hm1, fun _ => by simp [SymState.exitFn_of_stack_nil]⟩

end Nghttp3.Proof.Vector
