import Zlib.Proof.Deflate.Stored.Body.A2
import Zlib.Proof.Deflate.Stored.Eval

/-!
# `deflate_stored` segment 2a-iii: statements 5-10 of the first loop (`Zlib.Proof.DeflateStoredBodyA3`)

`left = (unsigned)(strstart - block_start)`, the two `len` clamps, `all`, the second `break`, `last`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-! ## Statement shapes -/

def dsS5 : AnnStmt := .expr (.assign .eq (.var "left") (.cast (.int .u32)
  (CExpr.binary .sub ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "block_start")).paren))

def dsS6 : AnnStmt := .ifStmt ((CExpr.binary .lt (.var "left") (.var "len")).logAnd
    (CExpr.binary .lt (((CExpr.var "s").arrow "strm").arrow "avail_in") (CExpr.binary .sub (.var "len") (.var "left"))))
  (.expr (.assign .eq (.var "len") (CExpr.binary .add (.var "left") (((CExpr.var "s").arrow "strm").arrow "avail_in"))))
  none

def dsS7 : AnnStmt := .ifStmt (.binary .gt (.var "len") (.var "have"))
  (.expr (.assign .eq (.var "len") (.var "have"))) none

def dsS8 : AnnStmt := .expr (.assign .eq (.var "all") ((CExpr.binary .ge (.var "len") (.var "left")).logAnd
  (CExpr.binary .eq (CExpr.binary .sub (.var "len") (.var "left")) (((CExpr.var "s").arrow "strm").arrow "avail_in"))))

def dsS9Cond : CExpr := (CExpr.binary .lt (.var "len") (.var "min_block")).logAnd
  ((((CExpr.binary .eq (.var "len") (.lit 0)).logAnd (CExpr.binary .ne (.var "flush") (.lit 4))).paren.logOr
    (CExpr.binary .eq (.var "flush") (.lit 0))).logOr (CExpr.unary .logNot (.var "all"))).paren

def dsS10 : AnnStmt := .expr (.assign .eq (.var "last")
  (((CExpr.binary .eq (.var "flush") (.lit 4)).logAnd (.var "all")).cond (.lit 1) (.lit 0)))

theorem dsBodyA3_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsBodyATl prog gEnv m0 os0).drop 3 = [dsS5, dsS6, dsS7, dsS8, .ifStmt dsS9Cond .breakStmt none, dsS10] := rfl

/-! ## Arithmetic -/

theorem ds_vin_i64_ofInt (c : Int) (h1 : -2 ^ 63 ≤ c) (h2 : c < 2 ^ 63) :
    valIntNum .i64 (BitVec.ofInt IntKind.i64.bits c) = c := by
  simp only [valIntNum, IntKind.signed, ↓reduceIte]
  exact BitVec.toInt_ofInt_eq_self (by decide) h1 h2

theorem ds_rf_i64 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .i64)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    -2 ^ 63 ≤ z ∧ z < 2 ^ 63 ∧
      readField? tags m (.ptr b off) stTag fld = some (.int .i64 (BitVec.ofInt IntKind.i64.bits z)) := by
  obtain ⟨h1, h2, hrv⟩ := readVal_i64_of_readIntField?_dw hok hty hf hfty hri
  refine ⟨h1, h2, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

theorem ds_s5_side (ss : Nat) (bks : Int) (hss : ss < 2 ^ 32) (hb1 : -2 ^ 63 ≤ bks) (hb2 : bks < 2 ^ 63)
    (h0 : 0 ≤ (ss : Int) - bks) (h30 : (ss : Int) - bks ≤ 2 ^ 30) :
    (vcIntBinOp .sub .u32 (BitVec.ofNat IntKind.u32.bits ss) .i64 (BitVec.ofInt IntKind.i64.bits bks)).1 := by
  show IntKind.i64.signed = true → IntKind.i64.inRange
    (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ss))) -
      valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks)))) = true
  intro _
  rw [ds_vin_u32_ofNat ss hss, ds_vin_i64_ofInt bks hb1 hb2, ds_vin_i64_ofInt _ (by omega) (by omega),
    ds_vin_i64_ofInt bks hb1 hb2]
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq]
  show -(2 ^ 63 : Int) ≤ _ ∧ _ ≤ (2 ^ 63 : Int) - 1
  omega

theorem ds_v_sub_ui64 (ss : Nat) (bks : Int) (hss : ss < 2 ^ 32) (hb1 : -2 ^ 63 ≤ bks) (hb2 : bks < 2 ^ 63)
    (h0 : 0 ≤ (ss : Int) - bks) (h30 : (ss : Int) - bks ≤ 2 ^ 30) :
    (vcIntBinOp .sub .u32 (BitVec.ofNat IntKind.u32.bits ss) .i64 (BitVec.ofInt IntKind.i64.bits bks)).2 =
      (.int .i64 (BitVec.ofInt IntKind.i64.bits ((ss : Int) - bks)), .int .i64) := by
  show (Val.int .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ss)) -
      BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks))), CTy.int .i64) = _
  rw [ds_vin_u32_ofNat ss hss, ds_vin_i64_ofInt bks hb1 hb2]
  congr 2
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega),
    BitVec.toInt_ofInt_eq_self (by decide) hb1 hb2,
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega), ← BitVec.toInt_ofInt,
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)]

theorem ds_s5_toNat (x : Int) (h0 : 0 ≤ x) (h30 : x ≤ 2 ^ 30) :
    ((BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits
      (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits x))))).toNat : Int) = x := by
  rw [ds_u32_cast_id, ds_vin_i64_ofInt x (by omega) (by omega), BitVec.toNat_ofInt]
  have : x % ((2 ^ IntKind.u32.bits : Nat) : Int) = x := Int.emod_eq_of_lt h0 (by simp; omega)
  rw [this]; omega

theorem ds_ite_ne' {P : Prop} [Decidable P] (h : (if P then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte] at h; exact absurd rfl h

theorem ds_ite_eq' {P : Prop} [Decidable P] (h : ¬ (if P then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0) : ¬ P := by
  intro hp; simp only [hp, ↓reduceIte] at h; exact h (by decide)

theorem ds_ite_iff {P : Prop} [Decidable P] {c : Bool} (hc : c = decide P) :
    ((if P then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0 ↔ c = true) := by
  subst hc
  by_cases hp : P
  · simp only [hp, ↓reduceIte, decide_true]; constructor <;> intro <;> first | trivial | rfl | decide
  · simp only [hp, ↓reduceIte, decide_false]
    constructor
    · intro h; exact absurd rfl h
    · intro h; exact absurd h (by decide)

/-- Break-reason arithmetic for the second `break` (statement 9). -/
theorem ds_break_arith (L A H M aOut hdr : Nat) (f0 f4 : Prop)
    (hH : H = aOut - hdr) (_hle : hdr ≤ aOut) (hM : M ≤ 32768)
    (hlt : min (if L < 65535 ∧ A < 65535 - L then L + A else 65535) H < M)
    (hc : ((min (if L < 65535 ∧ A < 65535 - L then L + A else 65535) H = 0 ∧ ¬ f4) ∨ f0) ∨
      ¬ (L ≤ min (if L < 65535 ∧ A < 65535 - L then L + A else 65535) H ∧
        min (if L < 65535 ∧ A < 65535 - L then L + A else 65535) H - L = A)) :
    aOut < hdr ∨ (f0 ∧ (L + A < M ∨ aOut - hdr < M)) ∨ (L + A = 0 ∧ ¬ f4) ∨
      (aOut - hdr < M ∧ aOut - hdr < L + A) := by
  by_cases hf0 : f0
  · right; left; refine ⟨hf0, ?_⟩; split at hlt <;> omega
  · rcases hc with (⟨h0, hf4⟩ | h) | h
    · by_cases hz : L + A = 0
      · right; right; left; exact ⟨hz, hf4⟩
      · right; right; right; split at h0 <;> split at hlt <;> omega
    · exact absurd h hf0
    · right; right; right; split at h <;> split at hlt <;> omega

end Zlib.Proof
