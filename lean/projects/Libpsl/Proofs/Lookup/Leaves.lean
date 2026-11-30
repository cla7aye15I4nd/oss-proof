import C99.Proof.VCGen.Solve
import C99.Policy
import Libpsl.Code.Component
import Libpsl.Code.src.Lookup

/-!
# Safety & Termination Proofs for `Libpsl.Code.src.Lookup` (`lookup_string_in_fixed_set.c`)

Proves safety, bounded termination, and frame preservation under strict
`C99.Policy.strictC17` (`allowAddZeroAny = false`, `allowNullDiffNull = false`)
for all functions in `Libpsl.Code.src.Lookup`.
-/

namespace Libpsl.LookupProof

open C99 C99.Sem C99.Proof C99.Proof.VCGen
open _root_.Spec C99.Policy Libpsl.Code.src.Lookup

/-! ## 1. Reusable Slice, Cell & Table Invariants -/

/-- Global `multibyte_length_table[16]` is initialized, read-only, and holds lengths in `{0,2,3,4}`. -/
def MultibyteTableReady (tags : TypeEnv) (m : Mem) (env : Env) : Prop :=
  ∃ bt blk,
    env.lookup "multibyte_length_table" = some (bt, .array (.const_ (.int .i8)) (some 16)) ∧
    m.blocks bt = some blk ∧ blk.perm = .ro ∧ blk.kind = .global ∧ blk.size = 16 ∧
    ∀ idx : Nat, idx < 16 → ∃ bval : BitVec IntKind.i8.bits,
      Sem.readVal tags m bt (Int64.ofNat idx) (.const_ (.int .i8)) = some (.int .i8 bval) ∧
      (bval.toInt = 0 ∨ bval.toInt = 2 ∨ bval.toInt = 3 ∨ bval.toInt = 4)

/-- Pointer `p` lies at index `idx ≤ len` within readable byte slice `BufSlice m b off0 len`. -/
def SlicePtr (m : Mem) (b : BlockId) (off0 : Int64) (len : Nat) (p : Val) (idx : Nat) : Prop :=
  BufSlice m b off0 len ∧ idx ≤ len ∧ p = .ptr b (Int64.ofInt (off0.toInt + idx))

/-- Mutable cell (`*p`) holding an `int` at aligned offset in a `.rw` block. -/
def IntCell (m : Mem) (cell : Val) (cb : BlockId) (coff : Int64) : Prop :=
  ∃ blk,
    cell = .ptr cb coff ∧ m.blocks cb = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk coff 4 = true ∧ Mem.isAligned blk coff 4 = true

/-- Empty `SpecEnv` for leaf functions making no calls. -/
def emptySpecEnv (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) :
    SpecEnv prog cfg ext := fun _ => none

/-- Existing blocks keep their kind (`.stack`, `.global`, etc.) across a memory transition. -/
def KindPreserved (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = blk.kind

namespace KindPreserved

theorem refl (m : Mem) : KindPreserved m m := fun _ blk hb => ⟨blk, hb, rfl⟩

theorem trans {m1 m2 m3 : Mem} (h12 : KindPreserved m1 m2) (h23 : KindPreserved m2 m3) :
    KindPreserved m1 m3 := fun b blk hb => by
  obtain ⟨blk2, h2, hk2⟩ := h12 b blk hb
  obtain ⟨blk3, h3, hk3⟩ := h23 b blk2 h2
  exact ⟨blk3, h3, hk3.trans hk2⟩

theorem of_blocks_eq {m m' : Mem} (heq : ∀ b, m'.blocks b = m.blocks b) : KindPreserved m m' :=
  fun b blk hb => ⟨blk, (heq b).trans hb, rfl⟩

theorem of_writeVal {m m' : Mem} {b0 : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hwr : Sem.writeVal m b0 off ty v = some m') : KindPreserved m m' := by
  intro b blk hb
  by_cases hbe : b = b0
  · subst hbe
    obtain ⟨_, _, hbw⟩ := writeVal_blocks_eq hb hwr
    exact ⟨_, hbw, rfl⟩
  · exact ⟨blk, (writeVal_blocks_ne hwr hbe).trans hb, rfl⟩

end KindPreserved

/-! ### Helper Lemmas for Frame Preservation & Pointer Comparisons -/

theorem multibyteTable_mono {tags : TypeEnv} {baseEnv : Env} {m_clean m : Mem}
    (bs : List BlockId)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (htab : MultibyteTableReady tags m_clean baseEnv) :
    MultibyteTableReady tags m baseEnv := by
  rcases htab with ⟨bt, blk, hlu, hbm, hperm, hkind, hsz, hent⟩
  have hnot : bt ∉ bs := fun hin => by have := habs bt hin; rw [hbm] at this; cases this
  have heq : m.blocks bt = some blk := (hagree bt hnot).trans hbm
  refine ⟨bt, blk, hlu, heq, hperm, hkind, hsz, fun idx hi => ?_⟩
  obtain ⟨bval, hrd, hrng⟩ := hent idx hi
  refine ⟨bval, ?_, hrng⟩
  unfold Sem.readVal Mem.readBytes at hrd ⊢
  simp only [CTy.unqual] at hrd ⊢
  rw [heq]; rw [hbm] at hrd; exact hrd

private theorem readOnly_stack {m m' : Mem}
    (hle : m.nextBlock ≤ m'.nextBlock) (heq : ∀ b, m'.blocks b = m.blocks b) :
    m.nextBlock ≤ m'.nextBlock ∧ ∀ b _blk, m.blocks b = some _blk → _blk.kind = .stack → m'.blocks b = some _blk :=
  ⟨hle, fun b _ hm _ => (heq b).trans hm⟩

private theorem readOnly_drop {m_clean m m_after : Mem} {bs : List BlockId}
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (hleA : m.nextBlock ≤ m_after.nextBlock)
    (heqA : ∀ b, m_after.blocks b = m.blocks b) :
    m_clean.nextBlock ≤ (dropBlks m_after bs).nextBlock ∧
    ∀ b, (dropBlks m_after bs).blocks b = m_clean.blocks b := by
  refine ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hle hleA, fun b => ?_⟩
  by_cases hmem : b ∈ bs
  · rw [dropBlks_blocks_mem _ _ hmem, habs b hmem]
  · rw [dropBlks_blocks_not_mem _ _ hmem, heqA b, hagree b hmem]

private theorem slicePtr_ge_cmp {m : Mem} {b : BlockId} {off0 : Int64} {len i j : Nat}
    (hsp1 : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + i))) i)
    (hsp2 : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + j))) j) :
    Sem.evalPtrCmp m .ge
      (.ptr b (Int64.ofInt (off0.toInt + i)))
      (.ptr b (Int64.ofInt (off0.toInt + j))) =
      some (.int .i32 (if i ≥ j then 1 else 0)) := by
  rcases hsp1 with ⟨⟨blk, hbm, hin, _⟩, hi, _⟩
  have hj : j ≤ len := hsp2.2.1
  obtain ⟨h0, hbd⟩ := inBounds_iff.mp hin
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hoi : (Int64.ofInt (off0.toInt + i)).toInt = off0.toInt + i :=
    int64_ofInt_toInt (by omega) (by omega)
  have hoj : (Int64.ofInt (off0.toInt + j)).toInt = off0.toInt + j :=
    int64_ofInt_toInt (by omega) (by omega)
  unfold Sem.evalPtrCmp Sem.cmpOrd
  simp only [hbm, beq_self_eq_true, guard_true, bind, Option.bind, pure, Pure.pure, hoi]
  have hoj' : (Int64.ofInt (off0.toInt + ↑j)).toInt = off0.toInt + ↑j := hoj
  rw [hoj']
  have h1 : decide (0 ≤ off0.toInt + ↑i) = true := decide_eq_true (by omega)
  have h2 : decide (off0.toInt + ↑i ≤ ↑blk.size) = true := decide_eq_true (by omega)
  have h3 : decide (0 ≤ off0.toInt + ↑j) = true := decide_eq_true (by omega)
  have h4 : decide (off0.toInt + ↑j ≤ ↑blk.size) = true := decide_eq_true (by omega)
  simp only [h1, h2, h3, h4, Bool.and_true]
  by_cases hij : i ≥ j
  · have : (off0.toInt + ↑j ≤ off0.toInt + ↑i) := by omega
    simp [hij]
  · have : ¬ (off0.toInt + ↑j ≤ off0.toInt + ↑i) := by omega
    simp [hij, this]

private theorem slicePtr_lt_read_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off0 : Int64} {len i : Nat}
    (hsp : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + i))) i) (hlt : i < len) :
    ∃ (blk : Block) (bv : BitVec IntKind.u8.bits),
      m.blocks b = some blk ∧
      Sem.readVal tags m b (Int64.ofInt (off0.toInt + i)) (.const_ (.int .u8)) =
        some (.int .u8 bv) := by
  rcases hsp with ⟨⟨blk, hbm, hin, hbytes⟩, _, _⟩
  obtain ⟨u, _, hrv⟩ := BufSlice.read_byte_at (cfg := cfg) (tags := tags)
    ⟨blk, hbm, hin, hbytes⟩ hlt (el := .const_ (.int .u8)) rfl
  exact ⟨blk, u.toBitVec, hbm, hrv⟩

private theorem slicePtr_lt_read_i8 {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off0 : Int64} {len i : Nat}
    (hsp : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + i))) i) (hlt : i < len) :
    ∃ (blk : Block) (bv : BitVec IntKind.i8.bits),
      m.blocks b = some blk ∧
      Sem.readVal tags m b (Int64.ofInt (off0.toInt + i)) (.const_ (.int .i8)) =
        some (.int .i8 bv) := by
  rcases hsp with ⟨⟨blk, hbm, hin, hconcr⟩, _, _⟩
  obtain ⟨h0, hlen⟩ := inBounds_iff.mp hin
  have hlt63 : off0.toInt + (i : Int) < 2 ^ 63 := by
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hal : Mem.isAligned blk (Int64.ofInt (off0.toInt + i)) 1 = true := by
    apply isAligned_one
    rw [int64_ofInt_toInt (by omega) hlt63]; omega
  have hin1 : Mem.inBounds blk (Int64.ofInt (off0.toInt + i)) 1 = true :=
    inBounds_add hin (by omega)
  obtain ⟨byte, hbyte⟩ := hconcr i hlt
  have hoff : (Int64.ofInt (off0.toInt + i)).toInt.toNat = off0.toInt.toNat + i := by
    rw [int64_ofInt_toInt (by omega) hlt63]; omega
  have hrd : m.readBytes b (Int64.ofInt (off0.toInt + i)) 1 = some [.byte byte] := by
    rw [readBytes_of_bounds hbm hin1, hoff]
    apply congrArg some
    change [blk.bytes (off0.toInt.toNat + i + 0)] = [.byte byte]
    rw [Nat.add_zero, hbyte]
  let bv8 : BitVec IntKind.i8.bits := byte.toBitVec
  have hbyte_i8 : Mem.decodeInt .i8 [.byte byte] = some bv8 := by
    have hgd : (([MemByte.byte byte].length == IntKind.i8.bytes) = true) := rfl
    simp only [Mem.decodeInt, Mem.decodeInt.go, hgd, guard_true,
      Nat.shiftLeft_zero, Nat.zero_or, bind, Option.bind, pure, Pure.pure]
    apply congrArg some
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have hbv8 : bv8.toNat = byte.toNat := rfl
    rw [hbv8]
    exact Nat.mod_eq_of_lt byte.toBitVec.isLt
  refine ⟨blk, bv8, hbm, ?_⟩
  unfold Sem.readVal
  rw [show (CTy.const_ (.int .i8)).unqual = .int .i8 from rfl]
  dsimp only
  rw [show (CTy.int .i8).intKind? = some .i8 from rfl]
  have hal_i8 : IntKind.i8.align = 1 := rfl
  have hby_i8 : IntKind.i8.bytes = 1 := rfl
  simp only [hbm, hal_i8, hal, guard_true, hby_i8, hrd, hbyte_i8, bind, Option.bind, pure, Pure.pure]

theorem sliceOff_beq_iff {m : Mem} {b : BlockId} {off0 : Int64} {len i j : Nat}
    (hb : BufSlice m b off0 len) (hi : i ≤ len) (hj : j ≤ len) :
    (Int64.ofInt (off0.toInt + i) == Int64.ofInt (off0.toInt + j)) = decide (i = j) := by
  rcases hb with ⟨blk, _, hin, _⟩
  obtain ⟨h0, hbd⟩ := inBounds_iff.mp hin
  have hsz := blk.sizeLt; rw [ptrDiffLimit_val] at hsz
  have hoi : (Int64.ofInt (off0.toInt + i)).toInt = off0.toInt + i :=
    int64_ofInt_toInt (by omega) (by omega)
  have hoj : (Int64.ofInt (off0.toInt + j)).toInt = off0.toInt + j :=
    int64_ofInt_toInt (by omega) (by omega)
  by_cases hij : i = j
  · subst hij; simp
  · have hneq : Int64.ofInt (off0.toInt + i) ≠ Int64.ofInt (off0.toInt + j) := by
      intro heq
      have hti : (Int64.ofInt (off0.toInt + i)).toInt = (Int64.ofInt (off0.toInt + j)).toInt :=
        congrArg Int64.toInt heq
      rw [hoi, hoj] at hti; omega
    rw [beq_false_of_ne hneq, decide_eq_false hij]

theorem slicePtr_mono {m1 m2 : Mem} {b : BlockId} {off0 : Int64} {len : Nat} {p : Val} {i : Nat}
    (heq : m2.blocks b = m1.blocks b) (hsp : SlicePtr m1 b off0 len p i) :
    SlicePtr m2 b off0 len p i :=
  ⟨hsp.1.of_blocks_eq heq, hsp.2⟩

theorem slicePtr_of_writeVal_ne {m m' : Mem} {b b' : BlockId} {off0 off' : Int64}
    {len i : Nat} {p : Val} {ty : CTy} {v : Val}
    (hsp : SlicePtr m b off0 len p i) (hwr : Sem.writeVal m b' off' ty v = some m') (hne : b ≠ b') :
    SlicePtr m' b off0 len p i :=
  slicePtr_mono (writeVal_blocks_ne hwr hne) hsp

theorem slicePtr_add_nat {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off0 : Int64} {len i k : Nat} {el : CTy}
    (hsp : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + i))) i)
    (hk : i + k ≤ len) (hel : el.unqual = .int .u8 ∨ el.unqual = .int .i8) :
    Sem.evalPtrAdd strictC17 tags m (.ptr b (Int64.ofInt (off0.toInt + i))) el (k : Int) =
      some (.ptr b (Int64.ofInt (off0.toInt + ↑(i + k)))) ∧
    SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + ↑(i + k)))) (i + k) := by
  rcases hsp with ⟨hb, hi, _⟩
  rcases hb with ⟨blk, hbm, hin, hbytes⟩
  have hsz_ty : sizeofTy tags el = 1 := by
    rw [← sizeofTy_unqual]
    rcases hel with h | h <;> (rw [h, sizeofTy_int]; decide)
  obtain ⟨h0, hlen⟩ := inBounds_iff.mp hin
  have hsz := blk.sizeLt; rw [ptrDiffLimit_val] at hsz
  have hlt63 : off0.toInt + (i : Int) < 2 ^ 63 := by omega
  have hoi : (Int64.ofInt (off0.toInt + i)).toInt = off0.toInt + i :=
    int64_ofInt_toInt (by omega) hlt63
  have hmax1 : max (1 : Int) (↑(sizeofTy tags el) : Int) = 1 := by rw [hsz_ty]; decide
  have hallow : strictC17.allowAddZeroAny = false := rfl
  have hsum : off0.toInt + (i : Int) + (k : Int) = off0.toInt + ↑(i + k) := by omega
  have hgb : (decide (0 ≤ off0.toInt + ↑i + ↑k * max 1 ↑(sizeofTy tags el)) &&
      decide (off0.toInt + ↑i + ↑k * max 1 ↑(sizeofTy tags el) ≤ ↑blk.size)) = true := by
    rw [hmax1, Int.mul_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨?_, ⟨blk, hbm, hin, hbytes⟩, hk, rfl⟩
  unfold Sem.evalPtrAdd
  simp only [hallow, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbm, hoi]
  simp only [guard, hgb, ↓reduceIte, bind, Option.bind, pure, Pure.pure]
  rw [hmax1, Int.mul_one, hsum]

private theorem slicePtr_sub_eq {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off0 : Int64} {len i j : Nat} {el : CTy}
    (hsp1 : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + i))) i)
    (hsp2 : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + j))) j)
    (hel : el.unqual = .int .u8 ∨ el.unqual = .int .i8) :
    Sem.evalPtrDiff strictC17 tags m
      (.ptr b (Int64.ofInt (off0.toInt + i)))
      (.ptr b (Int64.ofInt (off0.toInt + j))) el =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((i : Int) - j))) := by
  rcases hsp1 with ⟨⟨blk, hbm, hin, _⟩, hi, _⟩
  have hj := hsp2.2.1
  obtain ⟨h0, hbd⟩ := inBounds_iff.mp hin
  have hsz := blk.sizeLt; rw [ptrDiffLimit_val] at hsz
  have hoi : (Int64.ofInt (off0.toInt + i)).toInt = off0.toInt + i :=
    int64_ofInt_toInt (by omega) (by omega)
  have hoj : (Int64.ofInt (off0.toInt + j)).toInt = off0.toInt + j :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz_ty : sizeofTy tags el = 1 := by
    rw [← sizeofTy_unqual]
    rcases hel with h | h <;> (rw [h, sizeofTy_int]; decide)
  have hmax1 : (max 1 (sizeofTy tags el) : Int) = 1 := by rw [hsz_ty]; decide
  have hr : IntKind.i64.inRange ((i : Int) - j) = true := by
    have hmin64 : (IntKind.minVal .i64 : Int) = -9223372036854775808 := by decide
    have hmax64 : (IntKind.maxVal .i64 : Int) = 9223372036854775807 := by decide
    simp only [IntKind.inRange, hmin64, hmax64, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hrange_eq : Sem.ofIntExact .i64 ((i : Int) - j) =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((i : Int) - j))) := by
    unfold Sem.ofIntExact
    simp [hr]
  have hlo1 : (0 : Int) ≤ (Int64.ofInt (off0.toInt + i)).toInt := by rw [hoi]; omega
  have hhi1 : (Int64.ofInt (off0.toInt + i)).toInt ≤ ↑blk.size := by rw [hoi]; omega
  have hlo2 : (0 : Int) ≤ (Int64.ofInt (off0.toInt + j)).toInt := by rw [hoj]; omega
  have hhi2 : (Int64.ofInt (off0.toInt + j)).toInt ≤ ↑blk.size := by rw [hoj]; omega
  have h12 : (decide (0 ≤ (Int64.ofInt (off0.toInt + ↑i)).toInt) &&
      decide ((Int64.ofInt (off0.toInt + ↑i)).toInt ≤ ↑blk.size) &&
      decide (0 ≤ (Int64.ofInt (off0.toInt + ↑j)).toInt) &&
      decide ((Int64.ofInt (off0.toInt + ↑j)).toInt ≤ ↑blk.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlo1, hhi1⟩, hlo2⟩, hhi2⟩
  have hmod0 : ((0 : Int) == 0) = true := rfl
  unfold Sem.evalPtrDiff
  simp only [beq_self_eq_true, guard_true, hbm, h12, hmax1, bind, Option.bind]
  rw [hoi, hoj, show (off0.toInt + ↑i) - (off0.toInt + ↑j) = (i : Int) - j by omega,
    Int.emod_one, hmod0]
  simp only [guard, ↓reduceIte, Int.ediv_one]
  exact hrange_eq

/-- Mutable cell holding a scalar pointer value at an aligned 8-byte RW location. -/
def PtrCell (tags : TypeEnv) (m : Mem) (cell : Val) (cb : BlockId) (coff : Int64)
    (ty : CTy) (v : Val) : Prop :=
  cell = .ptr cb coff ∧
  ∃ blk, m.blocks cb = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk coff 8 = true ∧ Mem.isAligned blk coff 8 = true ∧
    Sem.readVal tags m cb coff ty = some v

theorem PtrCell.of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem}
    {cell : Val} {cb : BlockId} {coff : Int64} {ty : CTy} {v : Val}
    (heq : m2.blocks cb = m1.blocks cb) (hpc : PtrCell tags m1 cell cb coff ty v) :
    PtrCell tags m2 cell cb coff ty v := by
  rcases hpc with ⟨hcell, blk, hbm, hrw, hin, hal, hrd⟩
  refine ⟨hcell, blk, heq ▸ hbm, hrw, hin, hal, ?_⟩
  rwa [readVal_of_blocks_eq heq]

theorem PtrCell.of_writeVal_ne {tags : TypeEnv} {m m' : Mem}
    {cell : Val} {cb cb' : BlockId} {coff coff' : Int64} {ty ty' : CTy} {v v' : Val}
    (hpc : PtrCell tags m cell cb coff ty v) (hwr : Sem.writeVal m cb' coff' ty' v' = some m')
    (hne : cb ≠ cb') :
    PtrCell tags m' cell cb coff ty v :=
  hpc.of_blocks_eq (writeVal_blocks_ne hwr hne)

theorem PtrCell.writeVal {tags : TypeEnv} {m : Mem}
    {cell : Val} {cb : BlockId} {coff : Int64} {ty el : CTy} {v0 v' : Val}
    (hpc : PtrCell tags m cell cb coff ty v0)
    (hnc : ty.isConst = false) (hptr : ty.unqual = .ptr el)
    (ht : ValScalarTyped ty v') :
    ∃ m', Sem.writeVal m cb coff ty v' = some m' ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ b, b ≠ cb → m'.blocks b = m.blocks b) ∧
      PtrCell tags m' cell cb coff ty v' := by
  rcases hpc with ⟨rfl, blk, hbm, hrw, hin, hal, _⟩
  have hsz : sizeofTy tags ty = 8 := by rw [← sizeofTy_unqual, hptr, sizeofTy_ptr]
  have hal_eq : alignofTy tags ty = 8 := by rw [← alignofTy_unqual, hptr, alignofTy_ptr]
  obtain ⟨m', hwr, ⟨bs, hbs_len, hwb⟩, hrd'⟩ :=
    writeVal_scalar_some hnc hbm hrw (hsz ▸ hin) (hal_eq ▸ hal) ht
  obtain ⟨_, hm'wb, hm'eq⟩ := writeVal_blocks_eq hbm hwr
  refine ⟨m', hwr, writeVal_nextBlock hwr, fun b hne => writeVal_blocks_ne hwr hne, rfl, ?_⟩
  exact ⟨_, hm'eq, hrw, hin, hal, hrd'⟩

theorem IntCell.of_blocks_eq {m1 m2 : Mem}
    {cell : Val} {cb : BlockId} {coff : Int64}
    (heq : m2.blocks cb = m1.blocks cb) (hic : IntCell m1 cell cb coff) :
    IntCell m2 cell cb coff := by
  rcases hic with ⟨blk, hcell, hbm, hrw, hin, hal⟩
  exact ⟨blk, hcell, heq ▸ hbm, hrw, hin, hal⟩

theorem IntCell.of_writeVal_ne {m m' : Mem}
    {cell : Val} {cb cb' : BlockId} {coff coff' : Int64} {ty' : CTy} {v' : Val}
    (hic : IntCell m cell cb coff) (hwr : Sem.writeVal m cb' coff' ty' v' = some m')
    (hne : cb ≠ cb') :
    IntCell m' cell cb coff :=
  hic.of_blocks_eq (writeVal_blocks_ne hwr hne)

private theorem IntCell.writeVal {tags : TypeEnv} {m : Mem}
    {cell : Val} {cb : BlockId} {coff : Int64} {x : BitVec IntKind.i32.bits}
    (hic : IntCell m cell cb coff) :
    ∃ m', Sem.writeVal m cb coff (.int .i32) (.int .i32 x) = some m' ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ b, b ≠ cb → m'.blocks b = m.blocks b) ∧
      IntCell m' cell cb coff ∧
      Sem.readVal tags m' cb coff (.int .i32) = some (.int .i32 x) := by
  rcases hic with ⟨blk, rfl, hbm, hrw, hin, hal⟩
  have hsz : sizeofTy tags (.int .i32) = 4 := by rw [sizeofTy_int]; decide
  have hal_eq : alignofTy tags (.int .i32) = 4 := by rw [alignofTy_int]; decide
  have ht : ValScalarTyped (.int .i32) (.int .i32 x) := ⟨x, rfl⟩
  obtain ⟨m', hwr, _, hrd'⟩ :=
    writeVal_scalar_some rfl hbm hrw (hsz ▸ hin) (hal_eq ▸ hal) ht
  obtain ⟨_, _, hm'eq⟩ := writeVal_blocks_eq hbm hwr
  exact ⟨m', hwr, writeVal_nextBlock hwr, fun b hne => writeVal_blocks_ne hwr hne,
    ⟨_, rfl, hm'eq, hrw, hin, hal⟩, hrd'⟩

/-! ## 2. `GetUtfMode` -/

def GetUtfModePre (m : Mem) (args : List Val) : Prop :=
  ∃ (graph : Val) (length : BitVec IntKind.u64.bits),
    args = [graph, .int .u64 length] ∧
    (length.toNat = 0 ∨ ∃ b off0, graph = .ptr b off0 ∧ BufSlice m b off0 length.toNat)

def GetUtfModePost (m : Mem) (_args : List Val) (rv : Val) (m' : Mem) : Prop :=
  (m.nextBlock ≤ m'.nextBlock ∧ ∀ b, m'.blocks b = m.blocks b) ∧
  ∃ b : BitVec IntKind.i32.bits, rv = .int .i32 b ∧ (b.toNat = 0 ∨ b.toNat = 1)

theorem GetUtfMode_vc {prog : Prog} {ext : ExtHandler}
    (specs : SpecEnv prog strictC17 ext) :
    vcFn prog strictC17 specs lookupTU_fn_GetUtfMode
      (AnnStmt.ofCStmt lookupTU_fn_GetUtfMode.body)
      (fun m _ args => GetUtfModePre m args)
      (fun m _ args rv m' _ => GetUtfModePost m args rv m') := by
  intro m _ args _ _ hpre
  rcases hpre with ⟨graph, length, rfl, hbuf⟩
  dsimp [lookupTU_fn_GetUtfMode]
  vc_unfold
  constructor
  · intro hne
    have hgt : 0 < length.toNat := by
      by_cases hz : length.toNat > 0
      · exact hz
      · simp [hz] at hne
    rcases hbuf with h0 | ⟨b, off0, rfl, hbs⟩
    · omega
    · have hlt : length.toNat - 1 < length.toNat := by omega
      obtain ⟨bv, hadd, hrv⟩ := hbs.read_byte_at (cfg := strictC17) (tags := prog.tags)
        (el := .const_ (.int .u8)) hlt rfl
      have h1_eq : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
          (1 : BitVec IntKind.u64.bits) := by decide
      have hsub : (length - BitVec.ofInt IntKind.u64.bits
          (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = length.toNat - 1 := by
        rw [h1_eq]
        have hle1 : (1 : BitVec IntKind.u64.bits) ≤ length := by
          change (1 : BitVec 64).toNat ≤ length.toNat
          have h1n : (1 : BitVec 64).toNat = 1 := by decide
          omega
        rw [BitVec.toNat_sub_of_le hle1]
        have h164 : (1 : BitVec IntKind.u64.bits).toNat = 1 := by decide
        rw [h164]
      rw [hsub, hadd]
      dsimp only
      rcases hbs with ⟨blk, hbm, _⟩
      refine ⟨by simp, ⟨blk, hbm⟩, ?_⟩
      rw [hrv]
      have hcmp : vcBinary strictC17 prog.tags m .lt
          (Val.int .u8 bv.toBitVec) (CTy.const_ (.int .u8)).decay
          (Val.int .i32 (BitVec.ofInt IntKind.i32.bits 128)) (.int .i32)
          (fun rv _ => vcBranch rv
            (GetUtfModePost m [.ptr b off0, .int .u64 length] (.int .i32 1) m)
            (GetUtfModePost m [.ptr b off0, .int .u64 length] (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) m)) := by
        let bv8 : BitVec IntKind.u8.bits := bv.toBitVec
        change vcBinary strictC17 prog.tags m .lt
          (.int .u8 bv8) (CTy.const_ (.int .u8)).decay
          (.int .i32 (BitVec.ofInt IntKind.i32.bits 128)) (.int .i32) _
        vc_unfold
        have h128 : (BitVec.ofInt IntKind.i32.bits 128).toInt = 128 := by decide
        have hpow32n : (2 : Nat) ^ IntKind.i32.bits = 4294967296 := by decide
        have hbv8 : bv8.toNat < 256 := BitVec.isLt _
        have hbv_eq : (BitVec.ofInt IntKind.i32.bits (bv8.toNat : Int)).toInt = (bv8.toNat : Int) := by
          rw [BitVec.toInt_ofInt, hpow32n]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        rw [h128, hbv_eq]
        by_cases hlt128 : bv8.toNat < 128
        · have hdec : decide ((bv8.toNat : Int) < 128) = true := decide_eq_true (by omega)
          simp only [hdec, ↓reduceIte]
          constructor
          · intro _; exact ⟨⟨Nat.le_refl _, fun _ => rfl⟩, 1, rfl, Or.inr rfl⟩
          · intro hbad; exfalso; exact hbad (by decide)
        · have hdec : decide ((bv8.toNat : Int) < 128) = false := decide_eq_false (by omega)
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hbad; exfalso; simp at hbad
          · intro _; exact ⟨⟨Nat.le_refl _, fun _ => rfl⟩, 0, rfl, Or.inl rfl⟩
      exact hcmp
  · intro _
    exact ⟨⟨Nat.le_refl _, fun _ => rfl⟩, 0, rfl, Or.inl rfl⟩

theorem GetUtfMode_safe {prog : Prog} {gEnv : Env} {ext : ExtHandler}
    (hfn : prog.fns "GetUtfMode" = some lookupTU_fn_GetUtfMode)
    (hproto : prog.fnProtos "GetUtfMode" = some (.int .i32, [.ptr (.const_ (.int .u8)), .typedef "size_t" (.int .u64)], false))
    {m : Mem} {os : OSState} {graph : Val} {length : BitVec IntKind.u64.bits} {s0 : RunState}
    (hvt : ValScalarTyped (.ptr (.const_ (.int .u8))) graph)
    (hcall : callEntryState prog gEnv m os "GetUtfMode" [graph, .int .u64 length] = some s0)
    (hbuf : length.toNat = 0 ∨ ∃ b off0, graph = .ptr b off0 ∧ BufSlice m b off0 length.toNat) :
    WPTerm prog strictC17 ext
      (fun rv m' _ => GetUtfModePost m [graph, .int .u64 length] rv m') s0 := by
  refine vcFn_callState (specs := emptySpecEnv prog strictC17 ext)
    hfn hproto rfl rfl (by simp [lookupTU_fn_GetUtfMode, isScalarPlaceTy, CTy.unqual]) rfl
    (GetUtfMode_vc _) ?_ ?_ hcall rfl ?_ ⟨graph, length, rfl, hbuf⟩
  · intro _ _ _ _ m1 m2 _ hle heq ⟨⟨hle1, heq1⟩, b, hrv, hb⟩
    exact ⟨⟨Nat.le_trans hle1 hle, fun x => (heq x).trans (heq1 x)⟩, b, hrv, hb⟩
  · intro _ _ _ rv _ _ ⟨_, b, hrv, _⟩
    subst hrv; simp [lookupTU_fn_GetUtfMode, ValScalarTyped, CTy.unqual]
  · intro pv hpv
    simp [lookupTU_fn_GetUtfMode] at hpv
    rcases hpv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvt
    · unfold ValScalarTyped; simp [CTy.unqual]

/-! ## 3. `GetMultibyteLength` -/

def GetMultibyteLengthPre (tags : TypeEnv) (baseEnv : Env) (m : Mem) (args : List Val) : Prop :=
  MultibyteTableReady tags m baseEnv ∧ ∃ c : BitVec IntKind.i8.bits, args = [.int .i8 c]

def GetMultibyteLengthPost (m : Mem) (_args : List Val) (rv : Val) (m' : Mem) : Prop :=
  (m.nextBlock ≤ m'.nextBlock ∧ ∀ b, m'.blocks b = m.blocks b) ∧
  ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧
    (r.toInt = 0 ∨ r.toInt = 2 ∨ r.toInt = 3 ∨ r.toInt = 4)

private theorem evalPtrAdd_table {tags : TypeEnv} {m : Mem} {bt : BlockId} {blk : Block} {q : Nat}
    (hbm : m.blocks bt = some blk) (hsz : blk.size = 16) (hq : q < 16) :
    Sem.evalPtrAdd strictC17 tags m (.ptr bt 0) (.const_ (.int .i8)) (q : Int) =
      some (.ptr bt (Int64.ofNat q)) := by
  unfold Sem.evalPtrAdd
  have hszel : sizeofTy tags (.const_ (.int .i8)) = 1 := by
    simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have hallow : strictC17.allowAddZeroAny = false := rfl
  have hmax : max (1 : Int) (↑(1 : Nat) : Int) = 1 := by decide
  have hgb : (decide ((0 : Int) ≤ (q : Int)) && decide ((q : Int) ≤ ↑(16 : Nat))) = true :=
    decide_eq_true (by omega)
  simp only [hallow, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbm, hszel,
    Int64.toInt_zero, Int.zero_add, bind, Option.bind]
  rw [hmax, Int.mul_one, hsz, hgb]
  simp only [guard, ↓reduceIte, pure, Pure.pure, Val.ptr.injEq, true_and, Option.some.injEq]
  have hqeq : Int64.ofInt (q : Int) = Int64.ofNat q := by
    apply congrArg (fun x => ({ toUInt64 := { toBitVec := x } } : Int64))
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hp64n : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    have hp64i : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
    omega
  exact hqeq


theorem GetMultibyteLength_vc {prog : Prog} {ext : ExtHandler}
    (specs : SpecEnv prog strictC17 ext)
    (hstatic : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, ty)) :
    vcFn prog strictC17 specs lookupTU_fn_GetMultibyteLength
      (AnnStmt.ofCStmt lookupTU_fn_GetMultibyteLength.body)
      (fun m _ args => GetMultibyteLengthPre prog.tags prog.globalEnv m args)
      (fun m _ args rv m' _ => GetMultibyteLengthPost m args rv m') := by
  intro m _ args _ _ hpre
  rcases hpre with ⟨⟨bt, blk, hlu, hbm, _, _, hsz, hentries⟩, c, rfl⟩
  dsimp [lookupTU_fn_GetMultibyteLength]
  have hbase := hstatic bt (.array (.const_ (.int .i8)) (some 16)) hlu
  vc_unfold
  rw [hbase]
  vc_unfold
  have hc8 : (BitVec.ofInt IntKind.u8.bits c.toInt).toNat < 256 := BitVec.isLt _
  have hpow4 : (2 : Int) ^ (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat = 16 := by decide
  have hpow4n : (2 : Nat) ^ (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat = 16 := by decide
  have hlt16 : ((BitVec.ofInt IntKind.u8.bits c.toInt).toNat /
      2 ^ (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat) < 16 := by
    rw [hpow4n]; omega
  have hdiv0 : (0 : Int) ≤ ↑(BitVec.ofInt IntKind.u8.bits c.toInt).toNat /
      (2 : Int) ^ (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat := by
    rw [hpow4]; exact Int.ediv_nonneg (Int.natCast_nonneg _) (by decide)
  have hdiv16 : (↑(BitVec.ofInt IntKind.u8.bits c.toInt).toNat /
      (2 : Int) ^ (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat : Int) < 16 := by
    rw [hpow4]; omega
  have hmin32 : (IntKind.minVal .i32 : Int) = -2147483648 := by decide
  have hmax32 : (IntKind.maxVal .i32 : Int) = 2147483647 := by decide
  have hpow32 : (2 : Nat) ^ IntKind.i32.bits = 4294967296 := by decide
  refine ⟨⟨by decide, by decide, Int.natCast_nonneg _, ?_, ?_⟩, ?_⟩
  · exact decide_eq_true (by rw [hmin32]; omega)
  · exact decide_eq_true (by rw [hmax32]; omega)
  · obtain ⟨bval, hrd, hrange⟩ := hentries _ hlt16
    let q : Nat := (BitVec.ofInt IntKind.u8.bits c.toInt).toNat / 16
    have hq_eq : (BitVec.ofInt IntKind.u8.bits c.toInt).toNat /
        2 ^ (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat = q := by rw [hpow4n]
    have hq : q < 16 := hq_eq ▸ hlt16
    have hidx_eq : (BitVec.ofInt IntKind.i32.bits
        (↑(BitVec.ofInt IntKind.u8.bits c.toInt).toNat /
          (2 : Int) ^ (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat)).toInt = (q : Int) := by
      rw [hpow4, BitVec.toInt_ofInt, hpow32]
      change Int.bmod (q : Int) 4294967296 = (q : Int)
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hadd : Sem.evalPtrAdd strictC17 prog.tags m (.ptr bt 0) (.const_ (.int .i8))
        (BitVec.ofInt IntKind.i32.bits
          (↑(BitVec.ofInt IntKind.u8.bits c.toInt).toNat /
            (2 : Int) ^ (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat)).toInt =
        some (.ptr bt (Int64.ofNat q)) := by
      rw [hidx_eq]
      exact evalPtrAdd_table hbm hsz hq
    rw [hq_eq] at hrd
    rw [hadd]
    dsimp only
    refine ⟨⟨blk, hbm⟩, ?_⟩
    rw [hrd]
    dsimp only
    vc_unfold
    refine ⟨⟨Nat.le_refl _, fun _ => rfl⟩, BitVec.ofInt IntKind.i32.bits bval.toInt, rfl, ?_⟩
    rcases hrange with h | h | h | h <;> simp [h] <;> decide

def getMultibyteLengthCallSpec (prog : Prog) (ext : ExtHandler)
    (hfn : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength)
    (hstatic : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, ty)) :
    CallSpec prog strictC17 ext :=
  @CallSpec.of_vcFn ext prog strictC17 (emptySpecEnv prog strictC17 ext)
    lookupTU_fn_GetMultibyteLength (AnnStmt.ofCStmt lookupTU_fn_GetMultibyteLength.body)
    (fun m _ args => GetMultibyteLengthPre prog.tags prog.globalEnv m args)
    (fun m _ args rv m' _ => GetMultibyteLengthPost m args rv m')
    hfn rfl (.inl rfl) (by simp [lookupTU_fn_GetMultibyteLength, isScalarPlaceTy, CTy.unqual]) rfl
    (GetMultibyteLength_vc _ hstatic)
    (fun bs _ habs hagree ⟨htab, c, hc⟩ => ⟨multibyteTable_mono bs habs hagree htab, c, hc⟩)
    (fun ⟨⟨hle, heq⟩, _⟩ => readOnly_stack hle heq)
    (fun bs hle habs hagree ⟨⟨hleA, heqA⟩, r, hrv, hrng⟩ =>
      ⟨readOnly_drop hle habs hagree hleA heqA, r, hrv, hrng⟩)
    (fun _ _ _ _ _ _ _ hle heq ⟨⟨hle1, heq1⟩, r, hrv, hrng⟩ =>
      ⟨⟨Nat.le_trans hle1 hle, fun b => (heq b).trans (heq1 b)⟩, r, hrv, hrng⟩)

/-! ## 4. `IsEOL` -/

def IsEOLPre (m : Mem) (args : List Val) : Prop :=
  ∃ (gb : BlockId) (goff0 : Int64) (glen oidx : Nat),
    let offp := Val.ptr gb (Int64.ofInt (goff0.toInt + oidx))
    let endp := Val.ptr gb (Int64.ofInt (goff0.toInt + glen))
    args = [offp, endp] ∧ SlicePtr m gb goff0 glen offp oidx ∧ SlicePtr m gb goff0 glen endp glen

def IsEOLPost (m : Mem) (args : List Val) (rv : Val) (m' : Mem) : Prop :=
  (m.nextBlock ≤ m'.nextBlock ∧ ∀ b, m'.blocks b = m.blocks b) ∧
  ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1) ∧
    (r.toNat ≠ 0 → ∀ p q, args = [p, q] → p ≠ q)

theorem IsEOL_vc {prog : Prog} {ext : ExtHandler}
    (specs : SpecEnv prog strictC17 ext) :
    vcFn prog strictC17 specs lookupTU_fn_IsEOL
      (AnnStmt.ofCStmt lookupTU_fn_IsEOL.body)
      (fun m _ args => IsEOLPre m args)
      (fun m _ args rv m' _ => IsEOLPost m args rv m') := by
  intro m _ args _ _ hpre
  rcases hpre with ⟨gb, goff0, glen, oidx, rfl, hsp_o, hsp_e⟩
  dsimp [lookupTU_fn_IsEOL]
  vc_unfold
  rw [slicePtr_ge_cmp hsp_o hsp_e]
  dsimp only
  constructor
  · intro hge
    vc_unfold
    refine ⟨⟨Nat.le_refl _, fun _ => rfl⟩, 0, rfl, Or.inl rfl, ?_⟩
    intro hne; exact absurd rfl hne
  · intro hnge
    have hlt : oidx < glen := by
      by_cases h : oidx ≥ glen
      · exfalso; apply hnge; simp only [h, ↓reduceIte]
        intro heq; exact absurd (congrArg BitVec.toNat heq) (by decide)
      · omega
    have hneq_pq : Val.ptr gb (Int64.ofInt (goff0.toInt + oidx)) ≠
        Val.ptr gb (Int64.ofInt (goff0.toInt + glen)) := by
      intro heq
      have ho : Int64.ofInt (goff0.toInt + oidx) = Int64.ofInt (goff0.toInt + glen) := by
        injection heq
      have hb := sliceOff_beq_iff hsp_o.1 hsp_o.2.1 (Nat.le_refl glen)
      have hne_o : (oidx = glen) → False := fun h => by omega
      rw [decide_eq_false hne_o] at hb
      rw [beq_iff_eq.mpr ho] at hb; cases hb
    obtain ⟨blk, bv, hbm, hrd⟩ := slicePtr_lt_read_u8 (cfg := strictC17) hsp_o hlt
    refine ⟨⟨blk, hbm⟩, ?_⟩
    rw [hrd]; dsimp only
    vc_unfold
    by_cases hnz : decide (((BitVec.ofInt IntKind.i32.bits (bv.toNat : Int) &&&
        BitVec.ofInt IntKind.i32.bits 128).toInt !=
        (BitVec.ofInt IntKind.i32.bits 0).toInt) = true) = true
    · simp only [hnz, ↓reduceIte]
      refine ⟨⟨Nat.le_refl _, fun _ => rfl⟩, 1, rfl, Or.inr rfl, ?_⟩
      intro _ p q heq
      rcases List.cons.inj heq with ⟨rfl, h2⟩
      cases (List.cons.inj h2).1
      exact hneq_pq
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨Nat.le_refl _, fun _ => rfl⟩, 0, rfl, Or.inl rfl, ?_⟩
      intro hbad; exact absurd rfl hbad

def isEOLCallSpec (prog : Prog) (ext : ExtHandler)
    (hfn : prog.fns "IsEOL" = some lookupTU_fn_IsEOL) :
    CallSpec prog strictC17 ext :=
  @CallSpec.of_vcFn ext prog strictC17 (emptySpecEnv prog strictC17 ext)
    lookupTU_fn_IsEOL (AnnStmt.ofCStmt lookupTU_fn_IsEOL.body)
    (fun m _ args => IsEOLPre m args)
    (fun m _ args rv m' _ => IsEOLPost m args rv m')
    hfn rfl (.inl rfl) (by simp [lookupTU_fn_IsEOL, isScalarPlaceTy, CTy.unqual]) rfl
    (IsEOL_vc _)
    (fun bs _ habs hagree ⟨gb, goff0, glen, oidx, ha, h1, h2⟩ => by
      have hnb : gb ∉ bs := fun hin => by
        rcases h1 with ⟨⟨blk, hbm, _⟩, _⟩; exact absurd hbm (by rw [habs gb hin]; simp)
      exact ⟨gb, goff0, glen, oidx, ha, slicePtr_mono (hagree gb hnb) h1, slicePtr_mono (hagree gb hnb) h2⟩)
    (fun ⟨⟨hle, heq⟩, _⟩ => readOnly_stack hle heq)
    (fun bs hle habs hagree ⟨⟨hleA, heqA⟩, r, hrv, hrng, himp⟩ =>
      ⟨readOnly_drop hle habs hagree hleA heqA, r, hrv, hrng, himp⟩)
    (fun _ _ _ _ _ _ _ hle heq ⟨⟨hle1, heq1⟩, r, hrv, hrng, himp⟩ =>
      ⟨⟨Nat.le_trans hle1 hle, fun b => (heq b).trans (heq1 b)⟩, r, hrv, hrng, himp⟩)

/-! ## 5. `IsMatchUnchecked` -/

def IsMatchUncheckedPre (tags : TypeEnv) (baseEnv : Env) (m : Mem) (args : List Val) : Prop :=
  MultibyteTableReady tags m baseEnv ∧
  ∃ (matcher : BitVec IntKind.u8.bits) (kb : BlockId) (koff0 : Int64) (klen kidx : Nat) (mb : Val),
    let keyp := Val.ptr kb (Int64.ofInt (koff0.toInt + kidx))
    args = [.int .u8 matcher, keyp, mb] ∧
    SlicePtr m kb koff0 klen keyp kidx ∧ kidx < klen ∧
    (mb = .null ∨ ∃ mbidx, mbidx ≤ kidx ∧
      mb = .ptr kb (Int64.ofInt (koff0.toInt + mbidx)) ∧
      SlicePtr m kb koff0 klen mb mbidx)

def IsMatchUncheckedPost (m : Mem) (_args : List Val) (rv : Val) (m' : Mem) : Prop :=
  (m.nextBlock ≤ m'.nextBlock ∧ ∀ b, m'.blocks b = m.blocks b) ∧
  ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1)

private theorem ite_01_nat (b : Bool) :
    (if b = true then (1 : BitVec IntKind.i32.bits) else 0).toNat = 0 ∨
    (if b = true then (1 : BitVec IntKind.i32.bits) else 0).toNat = 1 := by
  cases b <;> decide

theorem IsMatchUnchecked_vc {prog : Prog} {ext : ExtHandler}
    {hfn_ml : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength}
    {hstat_ml : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, ty)}
    (hnstat_ml : (prog.fnStatics "IsMatchUnchecked" ++ prog.globalEnv).lookup "GetMultibyteLength" = none)
    (henum_ml : Sem.enumConst? prog.tags "GetMultibyteLength" = none)
    (hproto_ml : prog.fnProtos "GetMultibyteLength" = some (.int .i32, [.int .i8], false))
    (specs : SpecEnv prog strictC17 ext)
    (hspec_ml : specs "GetMultibyteLength" = some (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml)) :
    vcFn prog strictC17 specs lookupTU_fn_IsMatchUnchecked
      (AnnStmt.ofCStmt lookupTU_fn_IsMatchUnchecked.body)
      (fun m _ args => IsMatchUncheckedPre prog.tags prog.globalEnv m args)
      (fun m _ args rv m' _ => IsMatchUncheckedPost m args rv m') := by
  intro m _ args _ _ ⟨htab, matcher, kb, koff0, klen, kidx, mb, hargs, hsp_k, hklt, hmb⟩
  subst hargs
  dsimp [lookupTU_fn_IsMatchUnchecked]
  rcases hmb with rfl | ⟨mbidx, hmb_le, rfl, hsp_mb⟩
  · -- multibyte_start == NULL: vcBranch .null jumps to else
    vc_unfold
    rw [hspec_ml]; dsimp only
    rw [show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).sym = "GetMultibyteLength" from rfl,
      show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).retTy = .int .i32 from rfl,
      show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).paramTys = [.int .i8] from rfl]
    obtain ⟨kblk, kbv, hkbm, hkrd⟩ := slicePtr_lt_read_i8 hsp_k hklt
    refine ⟨rfl, hnstat_ml, henum_ml, hproto_ml, ⟨kblk, hkbm⟩, ?_⟩
    rw [hkrd]; dsimp only
    have hcoerce : Sem.coerceCallArgs m [CTy.int .i8] false [(.int .i8 kbv, CTy.int .i8)] =
        some [Val.int .i8 kbv] := by
      simp [Sem.coerceCallArgs, Sem.castVal, Sem.ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, bind, Option.bind, pure, Pure.pure, BitVec.ofInt_toInt]
    rw [hcoerce]
    dsimp only
    refine ⟨⟨htab, kbv, rfl⟩, ?_⟩
    intro rv_ml m1 os1 ⟨⟨hle1, heq1⟩, rml, hrvm, _⟩
    subst hrvm
    vc_unfold
    by_cases hml_nz : rml ≠ 0
    · constructor
      · intro _
        exact ⟨⟨hle1, heq1⟩, _, rfl, ite_01_nat _⟩
      · intro hbad; exfalso; exact hbad hml_nz
    · constructor
      · intro hbad; exfalso; exact hml_nz hbad
      · intro _
        have hkbm1 : m1.blocks kb = some kblk := (heq1 kb).trans hkbm
        have hkrd1 : Sem.readVal prog.tags m1 kb (Int64.ofInt (koff0.toInt + kidx)) (.const_ (.int .i8)) =
            some (.int .i8 kbv) := by
          rwa [readVal_of_blocks_eq (heq1 kb)]
        refine ⟨⟨kblk, hkbm1⟩, ?_⟩
        rw [hkrd1]; dsimp only
        vc_unfold
        exact ⟨⟨hle1, heq1⟩, _, rfl, ite_01_nat _⟩
  · -- multibyte_start != NULL
    vc_unfold
    refine ⟨?_, fun hbad => absurd trivial hbad⟩
    rw [sliceOff_beq_iff hsp_k.1 (Nat.le_trans hmb_le (Nat.le_of_lt hklt)) (Nat.le_of_lt hklt)]
    obtain ⟨kblk, kbv, hkbm, hkrd⟩ := slicePtr_lt_read_i8 hsp_k hklt
    by_cases hsame : mbidx = kidx
    · subst hsame; simp only [decide_true, ↓reduceIte]
      constructor
      · intro _
        refine ⟨⟨kblk, hkbm⟩, ?_⟩
        rw [hkrd]; dsimp only
        vc_unfold
        exact ⟨⟨Nat.le_refl _, fun _ => rfl⟩, _, rfl, ite_01_nat _⟩
      · intro hbad; exfalso; apply hbad; decide
    · have hdecf : decide (mbidx = kidx) = false := decide_eq_false hsame
      simp only [hdecf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hbad; exfalso; simp at hbad
      · intro _
        refine ⟨⟨kblk, hkbm⟩, ?_⟩
        rw [hkrd]; dsimp only
        vc_unfold
        exact ⟨⟨Nat.le_refl _, fun _ => rfl⟩, _, rfl, ite_01_nat _⟩

def getMultibyteLengthSpecEnv (prog : Prog) (ext : ExtHandler)
    (hfn_ml : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength)
    (hstat_ml : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, ty)) : SpecEnv prog strictC17 ext :=
  fun s => if s == "GetMultibyteLength" then some (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml) else none

def isMatchUncheckedCallSpec (prog : Prog) (ext : ExtHandler)
    (hfn_ml : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength)
    (hstat_ml : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, ty))
    (hnstat_ml : (prog.fnStatics "IsMatchUnchecked" ++ prog.globalEnv).lookup "GetMultibyteLength" = none)
    (henum_ml : Sem.enumConst? prog.tags "GetMultibyteLength" = none)
    (hproto_ml : prog.fnProtos "GetMultibyteLength" = some (.int .i32, [.int .i8], false))
    (hfn : prog.fns "IsMatchUnchecked" = some lookupTU_fn_IsMatchUnchecked) :
    CallSpec prog strictC17 ext :=
  @CallSpec.of_vcFn ext prog strictC17 (getMultibyteLengthSpecEnv prog ext hfn_ml hstat_ml)
    lookupTU_fn_IsMatchUnchecked (AnnStmt.ofCStmt lookupTU_fn_IsMatchUnchecked.body)
    (fun m _ args => IsMatchUncheckedPre prog.tags prog.globalEnv m args)
    (fun m _ args rv m' _ => IsMatchUncheckedPost m args rv m')
    hfn rfl (.inl rfl) (by simp [lookupTU_fn_IsMatchUnchecked, isScalarPlaceTy, CTy.unqual]) rfl
    (IsMatchUnchecked_vc hnstat_ml henum_ml hproto_ml (getMultibyteLengthSpecEnv prog ext hfn_ml hstat_ml) rfl)
    (fun bs _ habs hagree ⟨htab, matcher, kb, koff0, klen, kidx, mb, ha, hsp_k, hklt, hmb⟩ => by
      have hnb : kb ∉ bs := fun hin => by
        rcases hsp_k with ⟨⟨blk, hbm, _⟩, _⟩; exact absurd hbm (by rw [habs kb hin]; simp)
      refine ⟨multibyteTable_mono bs habs hagree htab, matcher, kb, koff0, klen, kidx, mb, ha,
        slicePtr_mono (hagree kb hnb) hsp_k, hklt, ?_⟩
      rcases hmb with rfl | ⟨mbidx, hle, hmb_eq, hsp_mb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨mbidx, hle, hmb_eq, slicePtr_mono (hagree kb hnb) hsp_mb⟩)
    (fun ⟨⟨hle, heq⟩, _⟩ => readOnly_stack hle heq)
    (fun bs hle habs hagree ⟨⟨hleA, heqA⟩, r, hrv, hrng⟩ =>
      ⟨readOnly_drop hle habs hagree hleA heqA, r, hrv, hrng⟩)
    (fun _ _ _ _ _ _ _ hle heq ⟨⟨hle1, heq1⟩, r, hrv, hrng⟩ =>
      ⟨⟨Nat.le_trans hle1 hle, fun b => (heq b).trans (heq1 b)⟩, r, hrv, hrng⟩)

/-! ## 6. `IsMatch` & 7. `IsEndCharMatch` -/

def IsMatchPre (tags : TypeEnv) (baseEnv : Env) (m : Mem) (args : List Val) : Prop :=
  MultibyteTableReady tags m baseEnv ∧
  ∃ (gb : BlockId) (goff0 : Int64) (glen oidx : Nat)
    (kb : BlockId) (koff0 : Int64) (klen kidx : Nat) (mb : Val),
    let offp := Val.ptr gb (Int64.ofInt (goff0.toInt + oidx))
    let endp := Val.ptr gb (Int64.ofInt (goff0.toInt + glen))
    let keyp := Val.ptr kb (Int64.ofInt (koff0.toInt + kidx))
    args = [offp, endp, keyp, mb] ∧
    SlicePtr m gb goff0 glen offp oidx ∧ SlicePtr m gb goff0 glen endp glen ∧
    SlicePtr m kb koff0 klen keyp kidx ∧ kidx < klen ∧
    (mb = .null ∨ ∃ mbidx, mbidx ≤ kidx ∧
      mb = .ptr kb (Int64.ofInt (koff0.toInt + mbidx)) ∧
      SlicePtr m kb koff0 klen mb mbidx)

def IsMatchPost (m : Mem) (args : List Val) (rv : Val) (m' : Mem) : Prop :=
  (m.nextBlock ≤ m'.nextBlock ∧ ∀ b, m'.blocks b = m.blocks b) ∧
  ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1) ∧
    (r.toNat ≠ 0 → ∀ op ep kp mp, args = [op, ep, kp, mp] → op ≠ ep)

private theorem coerce_imu_args {m : Mem} {matcher : BitVec IntKind.u8.bits}
    {kb : BlockId} {koff : Int64} {mb : Val}
    (hmb : mb = .null ∨ ∃ b o, mb = .ptr b o) :
    Sem.coerceCallArgs m
      [.const_ (.int .u8), .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))] false
      [(.int .u8 matcher, .int .u8),
       (.ptr kb koff, .ptr (.const_ (.int .i8))),
       (mb, .ptr (.const_ (.int .i8)))] =
      some [.int .u8 matcher, .ptr kb koff, mb] := by
  unfold Sem.coerceCallArgs Sem.castVal Sem.ofIntCast
  have hlt : matcher.toNat < 256 := BitVec.isLt _
  have hm_eq : BitVec.ofInt IntKind.u8.bits ↑matcher.toNat = matcher := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, show (2 ^ IntKind.u8.bits : Nat) = 256 from by decide]
    omega
  have husig : IntKind.u8.signed = false := rfl
  rcases hmb with rfl | ⟨_, _, rfl⟩ <;>
    simp [CTy.unqual, CTy.isVoid, CTy.intKind?, husig, hm_eq]

private theorem coerce_imu_i32_args {m : Mem} {v : BitVec IntKind.i32.bits}
    {kb : BlockId} {koff : Int64} {mb : Val}
    (hmb : mb = .null ∨ ∃ b o, mb = .ptr b o) :
    Sem.coerceCallArgs m
      [.const_ (.int .u8), .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))] false
      [(.int .i32 v, .int .i32),
       (.ptr kb koff, .ptr (.const_ (.int .i8))),
       (mb, .ptr (.const_ (.int .i8)))] =
      some [.int .u8 (BitVec.ofInt IntKind.u8.bits v.toInt), .ptr kb koff, mb] := by
  unfold Sem.coerceCallArgs Sem.castVal Sem.ofIntCast
  have hisig : IntKind.i32.signed = true := rfl
  rcases hmb with rfl | ⟨_, _, rfl⟩ <;>
    simp [CTy.unqual, CTy.isVoid, CTy.intKind?, hisig]

theorem IsMatch_vc {prog : Prog} {ext : ExtHandler}
    {hfn_ml : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength}
    {hstat_ml : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, ty)}
    {hnstat_ml : (prog.fnStatics "IsMatchUnchecked" ++ prog.globalEnv).lookup "GetMultibyteLength" = none}
    {henum_ml : Sem.enumConst? prog.tags "GetMultibyteLength" = none}
    {hproto_ml : prog.fnProtos "GetMultibyteLength" = some (.int .i32, [.int .i8], false)}
    {hspec_ml_fn : prog.fns "IsMatchUnchecked" = some lookupTU_fn_IsMatchUnchecked}
    (hnstat_imu : (prog.fnStatics "IsMatch" ++ prog.globalEnv).lookup "IsMatchUnchecked" = none)
    (henum_imu : Sem.enumConst? prog.tags "IsMatchUnchecked" = none)
    (hproto_imu : prog.fnProtos "IsMatchUnchecked" =
      some (.int .i32, [.const_ (.int .u8), .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))], false))
    (specs : SpecEnv prog strictC17 ext)
    (hspec_imu : specs "IsMatchUnchecked" =
      some (isMatchUncheckedCallSpec prog ext hfn_ml hstat_ml hnstat_ml henum_ml hproto_ml hspec_ml_fn)) :
    vcFn prog strictC17 specs lookupTU_fn_IsMatch
      (AnnStmt.ofCStmt lookupTU_fn_IsMatch.body)
      (fun m _ args => IsMatchPre prog.tags prog.globalEnv m args)
      (fun m _ args rv m' _ => IsMatchPost m args rv m') := by
  intro m _ args _ _ ⟨htab, gb, goff0, glen, oidx, kb, koff0, klen, kidx, mb, hargs,
    hsp_o, hsp_e, hsp_k, hklt, hmb⟩
  subst hargs
  dsimp [lookupTU_fn_IsMatch]
  vc_unfold
  rw [slicePtr_ge_cmp hsp_o hsp_e]
  dsimp only
  constructor
  · intro _
    vc_unfold
    refine ⟨⟨Nat.le_refl _, fun _ => rfl⟩, 0, rfl, Or.inl rfl, ?_⟩
    intro hne; exact absurd rfl hne
  · intro hnge
    have hlt : oidx < glen := by
      by_cases h : oidx ≥ glen
      · exfalso; apply hnge; simp only [h, ↓reduceIte]
        intro heq; exact absurd (congrArg BitVec.toNat heq) (by decide)
      · omega
    have hneq_pq : Val.ptr gb (Int64.ofInt (goff0.toInt + oidx)) ≠
        Val.ptr gb (Int64.ofInt (goff0.toInt + glen)) := by
      intro heq
      have ho : Int64.ofInt (goff0.toInt + oidx) = Int64.ofInt (goff0.toInt + glen) := by injection heq
      have hb := sliceOff_beq_iff hsp_o.1 hsp_o.2.1 (Nat.le_refl glen)
      have hne_o : (oidx = glen) → False := fun h => by omega
      rw [decide_eq_false hne_o] at hb
      rw [beq_iff_eq.mpr ho] at hb; cases hb
    obtain ⟨blk, bv, hbm, hrd⟩ := slicePtr_lt_read_u8 (cfg := strictC17) hsp_o hlt
    rw [hspec_imu]; dsimp only
    have hmb_ne : mb ≠ .undef := by rcases hmb with rfl | ⟨_, _, rfl, _⟩ <;> simp
    have hpt_eq : (isMatchUncheckedCallSpec prog ext hfn_ml hstat_ml hnstat_ml henum_ml hproto_ml hspec_ml_fn).paramTys =
        [.const_ (.int .u8), .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))] := rfl
    have hrt_eq : (isMatchUncheckedCallSpec prog ext hfn_ml hstat_ml hnstat_ml henum_ml hproto_ml hspec_ml_fn).retTy =
        .int .i32 := rfl
    have hsym_eq : (isMatchUncheckedCallSpec prog ext hfn_ml hstat_ml hnstat_ml henum_ml hproto_ml hspec_ml_fn).sym =
        "IsMatchUnchecked" := rfl
    rw [hsym_eq, hpt_eq, hrt_eq]
    refine ⟨rfl, hnstat_imu, henum_imu, hproto_imu, ⟨blk, hbm⟩, ?_⟩
    rw [hrd]; dsimp only
    refine ⟨hmb_ne, ?_⟩
    have hmb_ptr : mb = .null ∨ ∃ b o, mb = .ptr b o := by
      rcases hmb with rfl | ⟨mbidx, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_, _, rfl⟩
    rw [coerce_imu_args hmb_ptr]; dsimp only
    refine ⟨⟨htab, bv, kb, koff0, klen, kidx, mb, rfl, hsp_k, hklt, hmb⟩, ?_⟩
    intro rv m' _ ⟨hm', r, hrv, hr⟩
    subst hrv
    vc_unfold
    refine ⟨hm', _, rfl, by simpa [valIntNum, IntKind.signed, BitVec.ofInt_toInt] using hr, ?_⟩
    intro _ op ep _ _ heq
    rcases List.cons.inj heq with ⟨rfl, h2⟩
    cases (List.cons.inj h2).1
    exact hneq_pq

theorem IsEndCharMatch_vc {prog : Prog} {ext : ExtHandler}
    {hfn_ml : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength}
    {hstat_ml : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, ty)}
    {hnstat_ml : (prog.fnStatics "IsMatchUnchecked" ++ prog.globalEnv).lookup "GetMultibyteLength" = none}
    {henum_ml : Sem.enumConst? prog.tags "GetMultibyteLength" = none}
    {hproto_ml : prog.fnProtos "GetMultibyteLength" = some (.int .i32, [.int .i8], false)}
    {hspec_ml_fn : prog.fns "IsMatchUnchecked" = some lookupTU_fn_IsMatchUnchecked}
    (hnstat_imu : (prog.fnStatics "IsEndCharMatch" ++ prog.globalEnv).lookup "IsMatchUnchecked" = none)
    (henum_imu : Sem.enumConst? prog.tags "IsMatchUnchecked" = none)
    (hproto_imu : prog.fnProtos "IsMatchUnchecked" =
      some (.int .i32, [.const_ (.int .u8), .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))], false))
    (specs : SpecEnv prog strictC17 ext)
    (hspec_imu : specs "IsMatchUnchecked" =
      some (isMatchUncheckedCallSpec prog ext hfn_ml hstat_ml hnstat_ml henum_ml hproto_ml hspec_ml_fn)) :
    vcFn prog strictC17 specs lookupTU_fn_IsEndCharMatch
      (AnnStmt.ofCStmt lookupTU_fn_IsEndCharMatch.body)
      (fun m _ args => IsMatchPre prog.tags prog.globalEnv m args)
      (fun m _ args rv m' _ => IsMatchPost m args rv m') := by
  intro m _ args _ _ ⟨htab, gb, goff0, glen, oidx, kb, koff0, klen, kidx, mb, hargs,
    hsp_o, hsp_e, hsp_k, hklt, hmb⟩
  subst hargs
  dsimp [lookupTU_fn_IsEndCharMatch]
  vc_unfold
  rw [slicePtr_ge_cmp hsp_o hsp_e]
  dsimp only
  constructor
  · intro _
    vc_unfold
    refine ⟨⟨Nat.le_refl _, fun _ => rfl⟩, 0, rfl, Or.inl rfl, ?_⟩
    intro hne; exact absurd rfl hne
  · intro hnge
    have hlt : oidx < glen := by
      by_cases h : oidx ≥ glen
      · exfalso; apply hnge; simp only [h, ↓reduceIte]
        intro heq; exact absurd (congrArg BitVec.toNat heq) (by decide)
      · omega
    have hneq_pq : Val.ptr gb (Int64.ofInt (goff0.toInt + oidx)) ≠
        Val.ptr gb (Int64.ofInt (goff0.toInt + glen)) := by
      intro heq
      have ho : Int64.ofInt (goff0.toInt + oidx) = Int64.ofInt (goff0.toInt + glen) := by injection heq
      have hb := sliceOff_beq_iff hsp_o.1 hsp_o.2.1 (Nat.le_refl glen)
      have hne_o : (oidx = glen) → False := fun h => by omega
      rw [decide_eq_false hne_o] at hb
      rw [beq_iff_eq.mpr ho] at hb; cases hb
    obtain ⟨blk, bv, hbm, hrd⟩ := slicePtr_lt_read_u8 (cfg := strictC17) hsp_o hlt
    rw [hspec_imu]; dsimp only
    have hmb_ne : mb ≠ .undef := by rcases hmb with rfl | ⟨_, _, rfl, _⟩ <;> simp
    have hpt_eq : (isMatchUncheckedCallSpec prog ext hfn_ml hstat_ml hnstat_ml henum_ml hproto_ml hspec_ml_fn).paramTys =
        [.const_ (.int .u8), .ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))] := rfl
    have hrt_eq : (isMatchUncheckedCallSpec prog ext hfn_ml hstat_ml hnstat_ml henum_ml hproto_ml hspec_ml_fn).retTy =
        .int .i32 := rfl
    have hsym_eq : (isMatchUncheckedCallSpec prog ext hfn_ml hstat_ml hnstat_ml henum_ml hproto_ml hspec_ml_fn).sym =
        "IsMatchUnchecked" := rfl
    rw [hsym_eq, hpt_eq, hrt_eq]
    refine ⟨rfl, hnstat_imu, henum_imu, hproto_imu, ⟨blk, hbm⟩, ?_⟩
    rw [hrd]; dsimp only
    vc_unfold
    refine ⟨hmb_ne, ?_⟩
    have hmb_ptr : mb = .null ∨ ∃ b o, mb = .ptr b o := by
      rcases hmb with rfl | ⟨mbidx, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_, _, rfl⟩
    rw [coerce_imu_i32_args hmb_ptr]; dsimp only
    refine ⟨⟨htab, _, kb, koff0, klen, kidx, mb, rfl, hsp_k, hklt, hmb⟩, ?_⟩
    intro rv m' _ ⟨hm', r, hrv, hr⟩
    subst hrv
    vc_unfold
    refine ⟨hm', _, rfl, by simpa [valIntNum, IntKind.signed, BitVec.ofInt_toInt] using hr, ?_⟩
    intro _ op ep _ _ heq
    rcases List.cons.inj heq with ⟨rfl, h2⟩
    cases (List.cons.inj h2).1
    exact hneq_pq

/-! ## 8. `GetReturnValue` -/

def GetReturnValuePre (m : Mem) (args : List Val) : Prop :=
  ∃ (gb : BlockId) (goff0 : Int64) (glen oidx : Nat) (mb rvp : Val) (rvb : BlockId) (rvoff : Int64),
    let offp := Val.ptr gb (Int64.ofInt (goff0.toInt + oidx))
    let endp := Val.ptr gb (Int64.ofInt (goff0.toInt + glen))
    args = [offp, endp, mb, rvp] ∧
    SlicePtr m gb goff0 glen offp oidx ∧ SlicePtr m gb goff0 glen endp glen ∧
    (mb = .null ∨ ∃ b' o', mb = .ptr b' o') ∧
    IntCell m rvp rvb rvoff

def GetReturnValuePost (tags : TypeEnv) (m : Mem) (args : List Val) (rv : Val) (m' : Mem) : Prop :=
  KindPreserved m m' ∧
  m.nextBlock ≤ m'.nextBlock ∧
  (∀ op ep mb rvp rvb rvoff, args = [op, ep, mb, rvp] → IntCell m rvp rvb rvoff →
    (∀ b, b ≠ rvb → m'.blocks b = m.blocks b) ∧ IntCell m' rvp rvb rvoff ∧
    (rv ≠ .int .i32 0 → ∃ v : BitVec IntKind.i32.bits,
      Sem.readVal tags m' rvb rvoff (.int .i32) = some (.int .i32 v))) ∧
  ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1)

theorem GetReturnValue_vc {prog : Prog} {ext : ExtHandler}
    (specs : SpecEnv prog strictC17 ext) :
    vcFn prog strictC17 specs lookupTU_fn_GetReturnValue
      (AnnStmt.ofCStmt lookupTU_fn_GetReturnValue.body)
      (fun m _ args => GetReturnValuePre m args)
      (fun m _ args rv m' _ => GetReturnValuePost prog.tags m args rv m') := by
  intro m _ args _ _ ⟨gb, goff0, glen, oidx, mb, rvp, rvb, rvoff, hargs, hsp_o, hsp_e, hmb, hic⟩
  subst hargs
  dsimp [lookupTU_fn_GetReturnValue]
  vc_unfold
  rw [slicePtr_ge_cmp hsp_o hsp_e]
  dsimp only
  constructor
  · intro _
    vc_unfold
    refine ⟨KindPreserved.refl m, Nat.le_refl _,
      fun _ _ _ rvp1 rvb1 rvoff1 h1 hc1 => ?_, 0, rfl, Or.inl rfl⟩
    exact ⟨fun _ _ => rfl, hc1, fun h => absurd rfl h⟩
  · intro hnge
    have hlt : oidx < glen := by
      by_cases h : oidx ≥ glen
      · exfalso; apply hnge; simp only [h, ↓reduceIte]
        intro heq; exact absurd (congrArg BitVec.toNat heq) (by decide)
      · omega
    rcases hmb with rfl | ⟨b', o', rfl⟩
    · -- !multibyte_start is true (`!null` = `1`)
      vc_unfold
      refine ⟨?_, fun hbad => absurd (by decide) hbad⟩
      intro _
      obtain ⟨blk, bv, hbm, hrd⟩ := slicePtr_lt_read_u8 (cfg := strictC17) hsp_o hlt
      refine ⟨⟨blk, hbm⟩, ?_⟩
      rw [hrd]; dsimp only
      vc_unfold
      by_cases heq128 : ((BitVec.ofInt IntKind.i32.bits ↑bv.toNat &&&
          BitVec.ofInt IntKind.i32.bits 224).toInt ==
          (BitVec.ofInt IntKind.i32.bits 128).toInt) = true
      · simp only [heq128]
        refine ⟨?_, fun hbad => absurd (by decide) hbad⟩
        intro _
        have hic' := hic
        rcases hic with ⟨rvblk, rfl, hrvbm, hrvrw, hrvin, hrval⟩
        let res : BitVec IntKind.i32.bits :=
          BitVec.ofInt IntKind.i32.bits ↑bv.toNat &&& BitVec.ofInt IntKind.i32.bits 15
        obtain ⟨m', hwr, hnb', hne', hic'', hrd''⟩ := hic'.writeVal (tags := prog.tags) (x := res)
        refine ⟨?_, fun hbad => absurd (by decide) hbad⟩
        intro _
        refine ⟨by simp, ⟨blk, hbm⟩, ⟨rvblk, hrvbm⟩, ?_⟩
        have hif : (if (CTy.int .i32).unqual.isVoid = true then some Val.void
            else match (CTy.int .i32).unqual.intKind? with
            | some k => some (Val.int k (BitVec.ofInt k.bits res.toInt))
            | _ => match (CTy.int .i32).unqual, Val.int .i32 res with
              | .ptr _, .null => some Val.null
              | .ptr _, .ptr b off => some (.ptr b off)
              | .ptr _, .int _ bv => if (bv.toNat == 0) = true then some Val.null else none
              | .fnPtr _ _ _, .null => some Val.null
              | .fnPtr _ _ _, .fnPtr s => some (.fnPtr s)
              | .fnPtr _ _ _, .int _ bv => if (bv.toNat == 0) = true then some Val.null else none
              | .vaList, .vaList true => some (.vaList true)
              | _, _ => none) = some (.int .i32 res) := by
          simp [CTy.unqual, CTy.isVoid, CTy.intKind?, BitVec.ofInt_toInt]
        have hvt : ValScalarTyped (.int .i32) (.int .i32 res) := ⟨res, rfl⟩
        clear hif
        simp only [CTy.unqual, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, CTy.intKind?,
          BitVec.ofInt_toInt]
        refine ⟨hvt, ?_⟩
        rw [hwr]; dsimp only
        refine ⟨KindPreserved.of_writeVal hwr, hnb' ▸ Nat.le_refl _,
          fun _ _ _ rvp1 rvb1 rvoff1 h1 hc1 => ?_, 1, rfl, Or.inr rfl⟩
        have hrpeq : rvp1 = .ptr rvb rvoff := by
          cases (List.cons.inj (List.cons.inj (List.cons.inj h1).2).2).2
          rfl
        subst hrpeq
        rcases hc1 with ⟨_, hc1eq, _⟩
        cases hc1eq
        exact ⟨hne', hic'', fun _ => ⟨res, hrd''⟩⟩
      · have hf : (((BitVec.ofInt IntKind.i32.bits ↑bv.toNat &&&
            BitVec.ofInt IntKind.i32.bits 224).toInt ==
            (BitVec.ofInt IntKind.i32.bits 128).toInt)) = false := Bool.eq_false_iff.mpr heq128
        simp only [hf, Bool.false_eq_true]
        refine ⟨fun hbad => absurd rfl hbad, ?_⟩
        intro _
        refine ⟨fun hbad => absurd rfl hbad, ?_⟩
        intro _
        exact ⟨KindPreserved.refl m, Nat.le_refl _,
          fun _ _ _ _ _ _ _ hc1 => ⟨fun _ _ => rfl, hc1, fun h => absurd rfl h⟩,
          0, rfl, Or.inl rfl⟩
    · -- !multibyte_start is false (`!ptr` = `0`)
      vc_unfold
      refine ⟨fun hbad => absurd rfl hbad, ?_⟩
      intro _
      refine ⟨fun hbad => absurd rfl hbad, ?_⟩
      intro _
      exact ⟨KindPreserved.refl m, Nat.le_refl _,
        fun _ _ _ _ _ _ _ hc1 => ⟨fun _ _ => rfl, hc1, fun h => absurd rfl h⟩,
        0, rfl, Or.inl rfl⟩

/-! ### Shared Pointer-Add & Disjointness Helpers for `NextPos` & `GetNextOffset` -/

private theorem ne_of_ro_rw {m : Mem} {b1 b2 : BlockId} {blk1 blk2 : Block}
    (hb1 : m.blocks b1 = some blk1) (hro : blk1.perm = .ro)
    (hb2 : m.blocks b2 = some blk2) (hrw : blk2.perm = .rw) : b1 ≠ b2 := by
  intro h; subst h; rw [hb1] at hb2; cases hb2; rw [hro] at hrw; cases hrw

private theorem applyBinary_ptr_add_one {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off0 : Int64} {len i : Nat} {el : CTy}
    (hsp : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + i))) i)
    (hlt : i < len) (hel : el.unqual = .int .u8 ∨ el.unqual = .int .i8) :
    Sem.applyBinary strictC17 tags m .add
      (.ptr b (Int64.ofInt (off0.toInt + i))) (.ptr el)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
      some (.ptr b (Int64.ofInt (off0.toInt + ↑(i + 1))), .ptr el) := by
  obtain ⟨hadd, _⟩ := slicePtr_add_nat (tags := tags) (k := 1) hsp (by omega) hel
  unfold Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, Sem.valAsInt?,
    show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from by decide]
  exact congrArg (Option.map (·, (CTy.ptr el))) hadd

theorem applyBinary_ptr_add_u64 {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off0 : Int64} {len i : Nat} {step : BitVec IntKind.u64.bits} {el t2 : CTy}
    (hsp : SlicePtr m b off0 len (.ptr b (Int64.ofInt (off0.toInt + i))) i)
    (hle : i + step.toNat ≤ len) (hel : el.unqual = .int .u8 ∨ el.unqual = .int .i8) :
    Sem.applyBinary strictC17 tags m .add
      (.ptr b (Int64.ofInt (off0.toInt + i))) (.ptr el)
      (.int .u64 step) t2 =
      some (.ptr b (Int64.ofInt (off0.toInt + ↑(i + step.toNat))), .ptr el) := by
  obtain ⟨hadd, _⟩ := slicePtr_add_nat (tags := tags) (k := step.toNat) hsp hle hel
  have hsig : IntKind.u64.signed = false := rfl
  unfold Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, Sem.valAsInt?,
    hsig, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (Option.map (·, (CTy.ptr el))) hadd

/-! ## 9. `NextPos` -/

def keyMeasure (klen kidx : Nat) (mb : Val) : Nat :=
  2 * (klen - kidx) + (if mb = .null then 1 else 0)

def NextPosPre (tags : TypeEnv) (baseEnv : Env)
    (posB keyB mbB : BlockId) (posoff keyoff mboff : Int64)
    (gb : BlockId) (goff0 : Int64) (glen oidx : Nat)
    (kb : BlockId) (koff0 : Int64) (klen kidx : Nat) (mb : Val)
    (m : Mem) (args : List Val) : Prop :=
  MultibyteTableReady tags m baseEnv ∧
  args = [.ptr posB posoff, .ptr keyB keyoff, .ptr mbB mboff] ∧
  posB ≠ keyB ∧ posB ≠ mbB ∧ keyB ≠ mbB ∧
  gb ≠ posB ∧ gb ≠ keyB ∧ gb ≠ mbB ∧
  kb ≠ posB ∧ kb ≠ keyB ∧ kb ≠ mbB ∧
  oidx < glen ∧ kidx < klen ∧
  PtrCell tags m (.ptr posB posoff) posB posoff (.ptr (.const_ (.int .u8)))
    (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) ∧
  SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) oidx ∧
  PtrCell tags m (.ptr keyB keyoff) keyB keyoff (.ptr (.const_ (.int .i8)))
    (.ptr kb (Int64.ofInt (koff0.toInt + kidx))) ∧
  SlicePtr m kb koff0 klen (.ptr kb (Int64.ofInt (koff0.toInt + kidx))) kidx ∧
  PtrCell tags m (.ptr mbB mboff) mbB mboff (.ptr (.const_ (.int .i8))) mb ∧
  (mb = .null ∨ ∃ mbidx, mbidx ≤ kidx ∧
    mb = .ptr kb (Int64.ofInt (koff0.toInt + mbidx)) ∧
    SlicePtr m kb koff0 klen mb mbidx)

def NextPosPost (tags : TypeEnv)
    (posB keyB mbB : BlockId) (posoff keyoff mboff : Int64)
    (gb : BlockId) (goff0 : Int64) (glen oidx : Nat)
    (kb : BlockId) (koff0 : Int64) (klen kidx : Nat) (mb : Val)
    (m : Mem) (rv : Val) (m' : Mem) : Prop :=
  rv = .void ∧
  KindPreserved m m' ∧
  m.nextBlock ≤ m'.nextBlock ∧
  (∀ b, b ≠ posB → b ≠ keyB → b ≠ mbB → m'.blocks b = m.blocks b) ∧
  PtrCell tags m' (.ptr posB posoff) posB posoff (.ptr (.const_ (.int .u8)))
    (.ptr gb (Int64.ofInt (goff0.toInt + ↑(oidx + 1)))) ∧
  SlicePtr m' gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + ↑(oidx + 1)))) (oidx + 1) ∧
  ∃ (kidx' : Nat) (mb' : Val),
    kidx' ≤ klen ∧
    PtrCell tags m' (.ptr keyB keyoff) keyB keyoff (.ptr (.const_ (.int .i8)))
      (.ptr kb (Int64.ofInt (koff0.toInt + kidx'))) ∧
    SlicePtr m' kb koff0 klen (.ptr kb (Int64.ofInt (koff0.toInt + kidx'))) kidx' ∧
    PtrCell tags m' (.ptr mbB mboff) mbB mboff (.ptr (.const_ (.int .i8))) mb' ∧
    (mb' = .null ∨ ∃ mbidx', mbidx' ≤ kidx' ∧
      mb' = .ptr kb (Int64.ofInt (koff0.toInt + mbidx')) ∧
      SlicePtr m' kb koff0 klen mb' mbidx') ∧
    keyMeasure klen kidx' mb' < keyMeasure klen kidx mb

theorem NextPos_vc {prog : Prog} {ext : ExtHandler}
    {hfn_ml : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength}
    {hstat_ml : ∀ bt ty, prog.globalEnv.lookup "multibyte_length_table" = some (bt, ty) →
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, ty)}
    (hnstat_ml : (prog.fnStatics "NextPos" ++ prog.globalEnv).lookup "GetMultibyteLength" = none)
    (henum_ml : Sem.enumConst? prog.tags "GetMultibyteLength" = none)
    (hproto_ml : prog.fnProtos "GetMultibyteLength" = some (.int .i32, [.int .i8], false))
    (specs : SpecEnv prog strictC17 ext)
    (hspec_ml : specs "GetMultibyteLength" = some (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml))
    (posB keyB mbB : BlockId) (posoff keyoff mboff : Int64)
    (gb : BlockId) (goff0 : Int64) (glen oidx : Nat)
    (kb : BlockId) (koff0 : Int64) (klen kidx : Nat) (mb : Val) :
    vcFn prog strictC17 specs lookupTU_fn_NextPos
      (AnnStmt.ofCStmt lookupTU_fn_NextPos.body)
      (fun m _ args => NextPosPre prog.tags prog.globalEnv posB keyB mbB posoff keyoff mboff
        gb goff0 glen oidx kb koff0 klen kidx mb m args)
      (fun m _ _ rv m' _ => NextPosPost prog.tags posB keyB mbB posoff keyoff mboff
        gb goff0 glen oidx kb koff0 klen kidx mb m rv m') := by
  intro m _ args _ _ ⟨htab, hargs, hpk, hpm, hkm, hgp, hgk, hgm, hkp, hkk, hkm_kb,
    holt, hklt, hpc_pos, hsp_o, hpc_key, hsp_k, hpc_mb, hmb⟩
  subst hargs
  dsimp [lookupTU_fn_NextPos]
  -- Step 1: ++*pos
  have hpc_pos' := hpc_pos
  rcases hpc_pos with ⟨_, posblk, hposbm, hposrw, _, _, hposrd⟩
  have hadd_pos := applyBinary_ptr_add_one (tags := prog.tags) (el := .const_ (.int .u8))
    hsp_o holt (.inl rfl)
  have hvt_o' : ValScalarTyped (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + ↑(oidx + 1)))) :=
    Or.inr ⟨gb, _, rfl⟩
  obtain ⟨m1, hwr1, hnb1, hne1, hpc_pos1⟩ := hpc_pos'.writeVal rfl rfl hvt_o'
  have htab_preserve : ∀ {ma mb' : Mem} (wB : BlockId) (wblk : Block),
      ma.blocks wB = some wblk → wblk.perm = .rw →
      (∀ b, b ≠ wB → mb'.blocks b = ma.blocks b) →
      MultibyteTableReady prog.tags ma prog.globalEnv →
      MultibyteTableReady prog.tags mb' prog.globalEnv := by
    intro ma mb' wB wblk hwbm hwrw hneq ⟨bt, tblk, hlu, hbm, hro, hkind, hsz, hent⟩
    have hbtne : bt ≠ wB := ne_of_ro_rw hbm hro hwbm hwrw
    have hmeq : mb'.blocks bt = some tblk := (hneq bt hbtne).trans hbm
    refine ⟨bt, tblk, hlu, hmeq, hro, hkind, hsz, fun idx hi => ?_⟩
    obtain ⟨bval, hrd, hrng⟩ := hent idx hi
    exact ⟨bval, (readVal_of_blocks_eq (hneq bt hbtne)).symm ▸ hrd, hrng⟩
  have htab1 := htab_preserve posB posblk hposbm hposrw hne1 htab
  have hsp_o1 := slicePtr_of_writeVal_ne
    (slicePtr_add_nat (tags := prog.tags) hsp_o (k := 1) (el := .const_ (.int .u8)) (by omega) (.inl rfl)).2 hwr1 hgp
  have hpc_key1 := hpc_key.of_writeVal_ne hwr1 hpk.symm
  have hsp_k1 := slicePtr_of_writeVal_ne hsp_k hwr1 hkp
  have hpc_mb1 := hpc_mb.of_writeVal_ne hwr1 hpm.symm
  vc_unfold
  refine ⟨⟨posblk, hposbm⟩, ?_⟩
  rw [hposrd]; dsimp only
  vc_unfold
  rw [hadd_pos]; dsimp only
  vc_unfold
  refine ⟨hvt_o', ?_⟩
  rintro _ rfl
  rw [hwr1]; dsimp only
  -- Step 2: if (*multibyte_start)
  have hpc_mb1' := hpc_mb1
  rcases hpc_mb1 with ⟨_, mbblk1, hmbbm1, hmbrw1, _, _, hmbrd1⟩
  refine ⟨⟨mbblk1, hmbbm1⟩, ?_⟩
  rw [hmbrd1]; dsimp only
  rcases hmb with rfl | ⟨mbidx, hmb_le, rfl, hsp_mb⟩
  · -- *multibyte_start == NULL: vcBranch .null -> else
    vc_unfold
    rcases hpc_key1 with ⟨_, keyblk1, hkeybm1, hkeyrw1, _, _, hkeyrd1⟩
    obtain ⟨kblk1, kbv1, hkbm1, hkrd1⟩ := slicePtr_lt_read_i8 hsp_k1 hklt
    rw [hspec_ml]; dsimp only
    rw [show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).sym = "GetMultibyteLength" from rfl,
      show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).retTy = .int .i32 from rfl,
      show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).paramTys = [.int .i8] from rfl]
    refine ⟨rfl, hnstat_ml, henum_ml, hproto_ml, ⟨keyblk1, hkeybm1⟩, ?_⟩
    rw [hkeyrd1]; dsimp only
    vc_unfold
    refine ⟨⟨kblk1, hkbm1⟩, ?_⟩
    rw [hkrd1]; dsimp only
    have hcoerce : Sem.coerceCallArgs m1 [.int .i8] false [(.int .i8 kbv1, .int .i8)] =
        some [.int .i8 kbv1] := by
      simp [Sem.coerceCallArgs, Sem.castVal, Sem.ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, bind, Option.bind, pure, Pure.pure, BitVec.ofInt_toInt]
    rw [hcoerce]; dsimp only
    refine ⟨⟨htab1, kbv1, rfl⟩, ?_⟩
    intro rv_ml m2 os2 ⟨⟨hle2, heq2⟩, rml, hrvm, _⟩
    subst hrvm
    have hpc_pos2 := hpc_pos1.of_blocks_eq (heq2 posB)
    have hsp_o2 := slicePtr_mono (heq2 gb) hsp_o1
    have hpc_key2 : PtrCell prog.tags m2 (.ptr keyB keyoff) keyB keyoff (.ptr (.const_ (.int .i8)))
        (.ptr kb (Int64.ofInt (koff0.toInt + kidx))) :=
      ⟨rfl, keyblk1, (heq2 keyB).trans hkeybm1, hkeyrw1,
        ‹_›, ‹_›, (readVal_of_blocks_eq (heq2 keyB)).symm ▸ hkeyrd1⟩
    have hsp_k2 := slicePtr_mono (heq2 kb) hsp_k1
    have hpc_mb2 : PtrCell prog.tags m2 (.ptr mbB mboff) mbB mboff (.ptr (.const_ (.int .i8))) .null :=
      ⟨rfl, mbblk1, (heq2 mbB).trans hmbbm1, hmbrw1,
        ‹_›, ‹_›, (readVal_of_blocks_eq (heq2 mbB)).symm ▸ hmbrd1⟩
    vc_unfold
    by_cases hml_nz : rml ≠ 0
    · constructor
      · intro _
        -- *multibyte_start = *key
        have hvt_k : ValScalarTyped (.ptr (.const_ (.int .i8)))
            (.ptr kb (Int64.ofInt (koff0.toInt + kidx))) := Or.inr ⟨kb, _, rfl⟩
        obtain ⟨m3, hwr3, hnb3, hne3, hpc_mb3⟩ := hpc_mb2.writeVal rfl rfl hvt_k
        refine ⟨⟨keyblk1, (heq2 keyB).trans hkeybm1⟩, ?_⟩
        rw [hpc_key2.2.choose_spec.2.2.2.2]; dsimp only
        refine ⟨⟨mbblk1, (heq2 mbB).trans hmbbm1⟩, ?_⟩
        vc_unfold
        refine ⟨hvt_k, ?_⟩
        rw [hwr3]; dsimp only
        refine ⟨rfl, KindPreserved.trans (KindPreserved.of_writeVal hwr1)
            (KindPreserved.trans (KindPreserved.of_blocks_eq heq2) (KindPreserved.of_writeVal hwr3)),
          Nat.le_trans (hnb1 ▸ hle2) (hnb3 ▸ Nat.le_refl _), ?_,
          hpc_pos2.of_blocks_eq (hne3 posB hpm),
          slicePtr_of_writeVal_ne hsp_o2 hwr3 hgm, kidx,
          .ptr kb (Int64.ofInt (koff0.toInt + kidx)), Nat.le_of_lt hklt,
          hpc_key2.of_blocks_eq (hne3 keyB hkm),
          slicePtr_of_writeVal_ne hsp_k2 hwr3 hkm_kb, hpc_mb3,
          Or.inr ⟨kidx, Nat.le_refl _, rfl, slicePtr_of_writeVal_ne hsp_k2 hwr3 hkm_kb⟩, ?_⟩
        · intro b hb1 hb2 hb3; rw [hne3 b hb3, heq2 b, hne1 b hb1]
        · unfold keyMeasure; simp; try omega
      · intro hbad; exfalso; exact hbad hml_nz
    · constructor
      · intro hbad; exfalso; exact hml_nz hbad
      · intro _
        -- ++*key
        have hadd_key := applyBinary_ptr_add_one (tags := prog.tags) (el := .const_ (.int .i8))
          hsp_k2 hklt (.inr rfl)
        have hvt_k' : ValScalarTyped (.ptr (.const_ (.int .i8)))
            (.ptr kb (Int64.ofInt (koff0.toInt + ↑(kidx + 1)))) := Or.inr ⟨kb, _, rfl⟩
        obtain ⟨m3, hwr3, hnb3, hne3, hpc_key3⟩ := hpc_key2.writeVal rfl rfl hvt_k'
        refine ⟨⟨keyblk1, (heq2 keyB).trans hkeybm1⟩, ?_⟩
        rw [hpc_key2.2.choose_spec.2.2.2.2]; dsimp only
        vc_unfold
        rw [hadd_key]; dsimp only
        vc_unfold
        refine ⟨hvt_k', ?_⟩
        rintro _ rfl
        rw [hwr3]; dsimp only
        have hsp_k3 := slicePtr_of_writeVal_ne
          (slicePtr_add_nat (tags := prog.tags) hsp_k2 (k := 1) (el := .const_ (.int .i8)) (by omega) (.inr rfl)).2 hwr3 hkk
        refine ⟨rfl, KindPreserved.trans (KindPreserved.of_writeVal hwr1)
            (KindPreserved.trans (KindPreserved.of_blocks_eq heq2) (KindPreserved.of_writeVal hwr3)),
          Nat.le_trans (hnb1 ▸ hle2) (hnb3 ▸ Nat.le_refl _), ?_,
          hpc_pos2.of_blocks_eq (hne3 posB hpk),
          slicePtr_of_writeVal_ne hsp_o2 hwr3 hgk, kidx + 1, .null, by omega,
          hpc_key3, hsp_k3, hpc_mb2.of_blocks_eq (hne3 mbB hkm.symm), Or.inl rfl, ?_⟩
        · intro b hb1 hb2 hb3; rw [hne3 b hb2, heq2 b, hne1 b hb1]
        · unfold keyMeasure; simp; try omega
  · -- *multibyte_start != NULL
    have hsp_mb1 := slicePtr_of_writeVal_ne hsp_mb hwr1 hkp
    vc_unfold
    refine ⟨?_, fun hbad => absurd trivial hbad⟩
    -- ++*key
    have hadd_key := applyBinary_ptr_add_one (tags := prog.tags) (el := .const_ (.int .i8))
      hsp_k1 hklt (.inr rfl)
    have hvt_k' : ValScalarTyped (.ptr (.const_ (.int .i8)))
        (.ptr kb (Int64.ofInt (koff0.toInt + ↑(kidx + 1)))) := Or.inr ⟨kb, _, rfl⟩
    have hpc_key1' := hpc_key1
    obtain ⟨_, keyblk1, hkeybm1, hkeyrw1, _, _, hkeyrd1⟩ := hpc_key1
    obtain ⟨m2, hwr2, hnb2, hne2, hpc_key2⟩ := hpc_key1'.writeVal rfl rfl hvt_k'
    have hsp_k2 := slicePtr_of_writeVal_ne
      (slicePtr_add_nat (tags := prog.tags) hsp_k1 (k := 1) (el := .const_ (.int .i8)) (by omega) (.inr rfl)).2 hwr2 hkk
    have hsp_o2 := slicePtr_of_writeVal_ne hsp_o1 hwr2 hgk
    have hpc_pos2 := hpc_pos1.of_blocks_eq (hne2 posB hpk)
    have hpc_mb2 := hpc_mb1'.of_blocks_eq (hne2 mbB hkm.symm)
    have hsp_mb2 := slicePtr_of_writeVal_ne hsp_mb1 hwr2 hkk
    have htab2 := htab_preserve keyB keyblk1 hkeybm1 hkeyrw1 hne2 htab1
    refine ⟨⟨keyblk1, hkeybm1⟩, ?_⟩
    rw [hkeyrd1]; dsimp only
    vc_unfold
    rw [hadd_key]; dsimp only
    vc_unfold
    refine ⟨hvt_k', ?_⟩
    rintro _ rfl
    rw [hwr2]; dsimp only
    -- *key - *multibyte_start == GetMultibyteLength(**multibyte_start)
    have hmblt : mbidx < klen := Nat.lt_of_le_of_lt hmb_le hklt
    obtain ⟨kblk2, mbbv, hmb_kbm, hmbb_rd⟩ := slicePtr_lt_read_i8 (tags := prog.tags) hsp_mb2 hmblt
    have hpc_mb2' := hpc_mb2
    obtain ⟨_, mbblk2, hmbbm2, hmbrw2, _, _, hmbrd2⟩ := hpc_mb2
    rw [hspec_ml]; dsimp only
    rw [show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).sym = "GetMultibyteLength" from rfl,
      show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).retTy = .int .i32 from rfl,
      show (getMultibyteLengthCallSpec prog ext hfn_ml hstat_ml).paramTys = [.int .i8] from rfl]
    refine ⟨⟨_, hpc_key2.2.choose_spec.1⟩, ?_⟩
    rw [hpc_key2.2.choose_spec.2.2.2.2]; dsimp only
    refine ⟨⟨mbblk2, hmbbm2⟩, ?_⟩
    rw [hmbrd2]; dsimp only
    vc_unfold
    rw [slicePtr_sub_eq hsp_k2 hsp_mb2 (.inr rfl)]; dsimp only
    refine ⟨hnstat_ml, henum_ml, hproto_ml, ⟨mbblk2, hmbbm2⟩, ⟨kblk2, hmb_kbm⟩, ?_⟩
    rw [hmbb_rd]; dsimp only
    have hcoerce : Sem.coerceCallArgs m2 [.int .i8] false [(.int .i8 mbbv, .int .i8)] =
        some [.int .i8 mbbv] := by
      simp [Sem.coerceCallArgs, Sem.castVal, Sem.ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, bind, Option.bind, pure, Pure.pure, BitVec.ofInt_toInt]
    rw [hcoerce]; dsimp only
    refine ⟨⟨htab2, mbbv, rfl⟩, ?_⟩
    intro rv_ml m3 os3 ⟨⟨hle3, heq3⟩, rml, hrvm, _⟩
    subst hrvm
    have hpc_pos3 := hpc_pos2.of_blocks_eq (heq3 posB)
    have hsp_o3 := slicePtr_mono (heq3 gb) hsp_o2
    have hpc_key3 := hpc_key2.of_blocks_eq (heq3 keyB)
    have hsp_k3 := slicePtr_mono (heq3 kb) hsp_k2
    have hpc_mb3 := hpc_mb2'.of_blocks_eq (heq3 mbB)
    have hsp_mb3 := slicePtr_mono (heq3 kb) hsp_mb2
    vc_unfold
    by_cases hdone : ((BitVec.ofInt IntKind.i64.bits (↑(kidx + 1) - ↑mbidx)).toInt ==
        (BitVec.ofInt IntKind.i64.bits rml.toInt).toInt) = true
    · -- equality true -> *multibyte_start = 0
      simp only [hdone]
      refine ⟨fun _ => ?_, fun hbad => absurd (by decide) hbad⟩
      have hvt_null : ValScalarTyped (.ptr (.const_ (.int .i8))) .null := Or.inl rfl
      obtain ⟨m4, hwr4, hnb4, hne4, hpc_mb4⟩ := hpc_mb3.writeVal rfl rfl hvt_null
      refine ⟨⟨mbblk2, (heq3 mbB).trans hmbbm2⟩, hvt_null, ?_⟩
      rw [hwr4]; dsimp only
      refine ⟨rfl, KindPreserved.trans (KindPreserved.of_writeVal hwr1)
          (KindPreserved.trans (KindPreserved.of_writeVal hwr2)
            (KindPreserved.trans (KindPreserved.of_blocks_eq heq3) (KindPreserved.of_writeVal hwr4))),
        Nat.le_trans (Nat.le_trans (hnb1 ▸ (hnb2 ▸ Nat.le_refl _)) hle3) (hnb4 ▸ Nat.le_refl _),
        ?_, hpc_pos3.of_blocks_eq (hne4 posB hpm), slicePtr_of_writeVal_ne hsp_o3 hwr4 hgm,
        kidx + 1, .null, by omega, hpc_key3.of_blocks_eq (hne4 keyB hkm),
        slicePtr_of_writeVal_ne hsp_k3 hwr4 hkm_kb, hpc_mb4, Or.inl rfl, ?_⟩
      · intro b hb1 hb2 hb3; rw [hne4 b hb3, heq3 b, hne2 b hb2, hne1 b hb1]
      · unfold keyMeasure; simp; try omega
    · have hf : (((BitVec.ofInt IntKind.i64.bits (↑(kidx + 1) - ↑mbidx)).toInt ==
          (BitVec.ofInt IntKind.i64.bits rml.toInt).toInt)) = false := Bool.eq_false_iff.mpr hdone
      simp only [hf, Bool.false_eq_true]
      refine ⟨fun hbad => absurd rfl hbad, fun _ => ?_⟩
      refine ⟨rfl, KindPreserved.trans (KindPreserved.of_writeVal hwr1)
          (KindPreserved.trans (KindPreserved.of_writeVal hwr2) (KindPreserved.of_blocks_eq heq3)),
        Nat.le_trans (hnb1 ▸ (hnb2 ▸ Nat.le_refl _)) hle3, ?_,
        hpc_pos3, hsp_o3, kidx + 1, .ptr kb (Int64.ofInt (koff0.toInt + mbidx)), by omega,
        hpc_key3, hsp_k3, hpc_mb3, Or.inr ⟨mbidx, by omega, rfl, hsp_mb3⟩, ?_⟩
      · intro b hb1 hb2 _; rw [heq3 b, hne2 b hb2, hne1 b hb1]
      · unfold keyMeasure; simp; try omega

/-! ## 10. `GetNextOffset` -/

def GetNextOffsetPre (tags : TypeEnv)
    (posB offB : BlockId) (posoff offoff : Int64)
    (gb : BlockId) (goff0 : Int64) (glen pidx oidx : Nat)
    (m : Mem) (args : List Val) : Prop :=
  args = [.ptr posB posoff, .ptr gb (Int64.ofInt (goff0.toInt + glen)), .ptr offB offoff] ∧
  posB ≠ offB ∧ gb ≠ posB ∧ gb ≠ offB ∧ pidx ≤ glen ∧ oidx ≤ glen ∧
  PtrCell tags m (.ptr posB posoff) posB posoff (.ptr (.const_ (.int .u8)))
    (.ptr gb (Int64.ofInt (goff0.toInt + pidx))) ∧
  SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + pidx))) pidx ∧
  SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + glen))) glen ∧
  PtrCell tags m (.ptr offB offoff) offB offoff (.ptr (.const_ (.int .u8)))
    (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) ∧
  SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) oidx

def GetNextOffsetPost (tags : TypeEnv)
    (posB offB : BlockId) (posoff offoff : Int64)
    (gb : BlockId) (goff0 : Int64) (glen pidx oidx : Nat)
    (m : Mem) (rv : Val) (m' : Mem) : Prop :=
  KindPreserved m m' ∧
  m.nextBlock ≤ m'.nextBlock ∧
  (∀ b, b ≠ posB → b ≠ offB → m'.blocks b = m.blocks b) ∧
  ∃ r : BitVec IntKind.i32.bits, rv = .int .i32 r ∧ (r.toNat = 0 ∨ r.toNat = 1) ∧
  ∃ (pidx' oidx' : Nat), pidx' ≤ glen ∧ oidx' ≤ glen ∧ oidx ≤ oidx' ∧ (r.toNat ≠ 0 → pidx < pidx') ∧
    PtrCell tags m' (.ptr posB posoff) posB posoff (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + pidx'))) ∧
    SlicePtr m' gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + pidx'))) pidx' ∧
    PtrCell tags m' (.ptr offB offoff) offB offoff (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + oidx'))) ∧
    SlicePtr m' gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + oidx'))) oidx'

private def getNextOffsetTailStmts : List AnnStmt :=
  [ AnnStmt.ifStmt
      (CExpr.binary BinOp.gt (CExpr.var "step")
        (CExpr.cast (CTy.typedef "size_t" (CTy.int IntKind.u64))
          (CExpr.binary BinOp.sub (CExpr.var "end")
              (CExpr.var "offset").deref).paren))
      (AnnStmt.returnStmt (some (CExpr.lit 0))) none,
    AnnStmt.expr
      (CExpr.assign AssignOp.addEq (CExpr.var "offset").deref
        (CExpr.var "step")),
    AnnStmt.ifStmt
      (CExpr.binary BinOp.ne
        (CExpr.binary BinOp.bitAnd (CExpr.var "pos").deref.deref
            (CExpr.lit 128)).paren
        (CExpr.lit 0))
      (AnnStmt.block
        [AnnStmt.expr
            (CExpr.assign AssignOp.eq (CExpr.var "pos").deref
              (CExpr.var "end"))])
      (some
        (AnnStmt.block
          [AnnStmt.expr
              (CExpr.assign AssignOp.addEq (CExpr.var "pos").deref
                (CExpr.var "bytes_consumed"))])),
    AnnStmt.returnStmt (some (CExpr.lit 1)) ]

private def getNextOffsetTailK (prog : Prog) {ext : ExtHandler}
    (specs : SpecEnv prog strictC17 ext)
    (posB offB : BlockId) (posoff offoff : Int64)
    (gb : BlockId) (goff0 : Int64) (glen pidx oidx : Nat) (m : Mem) (s1 : SymState) : Prop :=
  vcStmtList prog strictC17 specs (prog.fnStatics "GetNextOffset" ++ prog.globalEnv) (.int .i32)
    { normal := fun s' => GetNextOffsetPost prog.tags posB offB posoff offoff gb goff0 glen pidx oidx m .undef s'.mem
      onBreak := fun _ => False
      onContinue := fun _ => False
      onReturn := fun rv m' _ => GetNextOffsetPost prog.tags posB offB posoff offoff gb goff0 glen pidx oidx m rv m' }
    s1 getNextOffsetTailStmts

private theorem getNextOffset_tail_vc {prog : Prog} {ext : ExtHandler}
    {specs : SpecEnv prog strictC17 ext} {baseEnv : Env}
    {posB offB : BlockId} {posoff offoff : Int64}
    {gb : BlockId} {goff0 : Int64} {glen pidx oidx : Nat}
    {m : Mem} {os : OSState}
    {stepBv bcBv : BitVec IntKind.u64.bits}
    (hpo : posB ≠ offB) (hgp : gb ≠ posB) (hgo : gb ≠ offB)
    (hp3 : pidx + 3 ≤ glen) (ho : oidx ≤ glen)
    (hbc1 : 1 ≤ bcBv.toNat) (hbc3 : bcBv.toNat ≤ 3)
    (hpc_pos : PtrCell prog.tags m (.ptr posB posoff) posB posoff (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + pidx))))
    (hsp_p : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + pidx))) pidx)
    (hsp_e : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + glen))) glen)
    (hpc_off : PtrCell prog.tags m (.ptr offB offoff) offB offoff (.ptr (.const_ (.int .u8)))
      (.ptr gb (Int64.ofInt (goff0.toInt + oidx))))
    (hsp_o : SlicePtr m gb goff0 glen (.ptr gb (Int64.ofInt (goff0.toInt + oidx))) oidx) :
    vcStmtList prog strictC17 specs baseEnv (.int .i32)
      { normal := fun s' => GetNextOffsetPost prog.tags posB offB posoff offoff gb goff0 glen pidx oidx m .undef s'.mem
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' _ => GetNextOffsetPost prog.tags posB offB posoff offoff gb goff0 glen pidx oidx m rv m' }
      { regs :=
          [("step", .int .u64 stepBv, .typedef "size_t" (.int .u64)),
           ("bytes_consumed", .int .u64 bcBv, .typedef "size_t" (.int .u64)),
           ("offset", .ptr offB offoff, CTy.ptr (CTy.ptr (CTy.const_ (.int .u8)))),
           ("end", .ptr gb (Int64.ofInt (goff0.toInt + glen)), CTy.ptr (CTy.const_ (.int .u8))),
           ("pos", .ptr posB posoff, CTy.ptr (CTy.ptr (CTy.const_ (.int .u8))))]
        mem := m
        os := os }
      getNextOffsetTailStmts := by
  dsimp [getNextOffsetTailStmts]
  vc_unfold
  have hpc_off' := hpc_off
  rcases hpc_off with ⟨_, offblk, hoffbm, _, _, _, hoffrd⟩
  refine ⟨⟨offblk, hoffbm⟩, ?_⟩
  rw [hoffrd]; dsimp only
  vc_unfold
  rw [slicePtr_sub_eq hsp_e hsp_o (.inl rfl)]; dsimp only
  vc_unfold
  have hdiff_eq : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i64.bits (↑glen - ↑oidx)).toInt).toNat =
      glen - oidx := by
    have h63 : (2 : Int) ^ 63 = 9223372036854775808 := by decide
    have h64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
    have hsz : glen < 2 ^ 63 := by
      rcases hsp_e with ⟨⟨eblk, _, hin, _⟩, _⟩
      have h0 := (inBounds_iff.mp hin).1
      have hbd := (inBounds_iff.mp hin).2
      have hlt := eblk.sizeLt; rw [ptrDiffLimit_val] at hlt; omega
    have hbv64 : (BitVec.ofInt IntKind.i64.bits (↑glen - ↑oidx)).toInt = ↑glen - ↑oidx := by
      rw [BitVec.toInt_ofInt, show (2 : Nat) ^ IntKind.i64.bits = 2 ^ 64 from by decide]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hbv64, BitVec.toNat_ofInt, show (2 : Nat) ^ IntKind.u64.bits = 2 ^ 64 from by decide]
    omega
  rw [hdiff_eq]
  by_cases hgt : glen - oidx < stepBv.toNat
  · have hgt' : decide ((stepBv.toNat : Int) > ((glen - oidx : Nat) : Int)) = true :=
      decide_eq_true (by omega)
    simp only [hgt', ↓reduceIte]
    constructor
    · intro _
      exact ⟨KindPreserved.refl m, Nat.le_refl _, fun _ _ _ => rfl, 0, rfl, Or.inl rfl,
        pidx, oidx, by omega, ho, Nat.le_refl _, fun h => absurd rfl h,
        hpc_pos, hsp_p, hpc_off', hsp_o⟩
    · intro hbad; exfalso; exact hbad (by decide)
  · have hle : stepBv.toNat ≤ glen - oidx := by omega
    have hgtf : decide ((stepBv.toNat : Int) > ((glen - oidx : Nat) : Int)) = false :=
      decide_eq_false (by omega)
    simp only [hgtf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hbad => absurd rfl hbad, fun _ => ?_⟩
    -- *offset += step
    have hadd_off := applyBinary_ptr_add_u64 (tags := prog.tags) (step := stepBv)
      (el := .const_ (.int .u8)) (t2 := .int .u64)
      hsp_o (by omega) (.inl rfl)
    have hvt_o' : ValScalarTyped (.ptr (.const_ (.int .u8)))
        (.ptr gb (Int64.ofInt (goff0.toInt + ↑(oidx + stepBv.toNat)))) := Or.inr ⟨gb, _, rfl⟩
    obtain ⟨m1, hwr1, hnb1, hne1, hpc_off1⟩ := hpc_off'.writeVal rfl rfl hvt_o'
    have hsp_o1 := slicePtr_of_writeVal_ne
      (slicePtr_add_nat (tags := prog.tags) hsp_o (k := stepBv.toNat) (el := .const_ (.int .u8))
        (by omega) (.inl rfl)).2 hwr1 hgo
    have hpc_pos1 := hpc_pos.of_writeVal_ne hwr1 hpo
    have hsp_p1 := slicePtr_of_writeVal_ne hsp_p hwr1 hgo
    refine ⟨⟨offblk, hoffbm⟩, ?_⟩
    rw [hadd_off]; dsimp only
    vc_unfold
    refine ⟨Or.inr ⟨gb, _, rfl⟩, ?_⟩
    change match Sem.writeVal m offB offoff (.ptr (.const_ (.int .u8))) _ with
      | some m' => _ | none => False
    rw [hwr1]; dsimp only
    -- if ((**pos & 128) != 0)
    have hpc_pos1' := hpc_pos1
    obtain ⟨_, posblk1, hposbm1, _, _, _, hposrd1⟩ := hpc_pos1
    obtain ⟨gblk1, b0, hgbm1, hgrd1⟩ := slicePtr_lt_read_u8 (cfg := strictC17) hsp_p1 (by omega)
    refine ⟨⟨posblk1, hposbm1⟩, ?_⟩
    rw [hposrd1]; dsimp only
    vc_unfold
    refine ⟨⟨gblk1, hgbm1⟩, ?_⟩
    rw [hgrd1]; dsimp only
    vc_unfold
    constructor
    · -- *pos = end
      intro _
      have hvt_end : ValScalarTyped (.ptr (.const_ (.int .u8)))
          (.ptr gb (Int64.ofInt (goff0.toInt + ↑glen))) := Or.inr ⟨gb, _, rfl⟩
      obtain ⟨m2, hwr2, hnb2, hne2, hpc_pos2⟩ := hpc_pos1'.writeVal rfl rfl hvt_end
      refine ⟨⟨posblk1, hposbm1⟩, hvt_end, ?_⟩
      change match Sem.writeVal m1 posB posoff (.ptr (.const_ (.int .u8))) _ with
        | some m' => _ | none => False
      rw [hwr2]; dsimp only
      exact ⟨(KindPreserved.of_writeVal hwr1).trans (KindPreserved.of_writeVal hwr2),
        by rw [hnb2, hnb1]; exact Nat.le_refl _,
        fun b hb1 hb2 => (hne2 b hb1).trans (hne1 b hb2),
        1, rfl, Or.inr rfl, glen, oidx + stepBv.toNat, Nat.le_refl _, by omega, by omega,
        fun _ => by omega, hpc_pos2,
        slicePtr_of_writeVal_ne (slicePtr_mono (hne1 gb hgo) hsp_e) hwr2 hgp,
        hpc_off1.of_blocks_eq (hne2 offB hpo.symm),
        slicePtr_of_writeVal_ne hsp_o1 hwr2 hgp⟩
    · -- *pos += bytes_consumed
      intro _
      have hadd_pos := applyBinary_ptr_add_u64 (tags := prog.tags) (step := bcBv)
        (el := .const_ (.int .u8)) (t2 := .int .u64)
        hsp_p1 (by omega) (.inl rfl)
      have hvt_p' : ValScalarTyped (.ptr (.const_ (.int .u8)))
          (.ptr gb (Int64.ofInt (goff0.toInt + ↑(pidx + bcBv.toNat)))) := Or.inr ⟨gb, _, rfl⟩
      obtain ⟨m2, hwr2, hnb2, hne2, hpc_pos2⟩ := hpc_pos1'.writeVal rfl rfl hvt_p'
      refine ⟨⟨posblk1, hposbm1⟩, ?_⟩
      rw [hadd_pos]; dsimp only
      vc_unfold
      refine ⟨Or.inr ⟨gb, _, rfl⟩, ?_⟩
      change match Sem.writeVal m1 posB posoff (.ptr (.const_ (.int .u8))) _ with
        | some m' => _ | none => False
      rw [hwr2]; dsimp only
      exact ⟨(KindPreserved.of_writeVal hwr1).trans (KindPreserved.of_writeVal hwr2),
        by rw [hnb2, hnb1]; exact Nat.le_refl _,
        fun b hb1 hb2 => (hne2 b hb1).trans (hne1 b hb2),
        1, rfl, Or.inr rfl, pidx + bcBv.toNat, oidx + stepBv.toNat, by omega, by omega, by omega,
        fun _ => by omega, hpc_pos2,
        slicePtr_of_writeVal_ne
          (slicePtr_add_nat (tags := prog.tags) hsp_p1 (k := bcBv.toNat) (el := .const_ (.int .u8))
            (by omega) (.inl rfl)).2 hwr2 hgp,
        hpc_off1.of_blocks_eq (hne2 offB hpo.symm),
        slicePtr_of_writeVal_ne hsp_o1 hwr2 hgp⟩

private theorem bv32_toInt_of_toNat_lt {v : BitVec IntKind.i32.bits} (hlt : v.toNat < 2147483648) :
    v.toInt = (v.toNat : Int) := by
  have hpow : (2 : Nat) ^ IntKind.i32.bits = 4294967296 := by decide
  rw [BitVec.toInt_eq_toNat_cond]
  have hc : 2 * v.toNat < 2 ^ IntKind.i32.bits := by omega
  simp [hc]

private theorem bv32_u8_toNat (n : Nat) (hn : n < 256) :
    (BitVec.ofInt IntKind.i32.bits (n : Int)).toNat = n := by
  rw [BitVec.toNat_ofInt, show (2 ^ IntKind.i32.bits : Nat) = 4294967296 from by decide]
  omega

private theorem bv32_and_u8 (b0 : BitVec IntKind.u8.bits) (k : Nat) (hk : k ≤ 255) :
    (BitVec.ofInt IntKind.i32.bits (b0.toNat : Int) &&& BitVec.ofInt IntKind.i32.bits k).toInt =
      ((b0.toNat &&& k : Nat) : Int) ∧ (b0.toNat &&& k) ≤ k := by
  have hb0 : b0.toNat < 256 := BitVec.isLt _
  have hand : b0.toNat &&& k ≤ k := Nat.and_le_right
  have htn : (BitVec.ofInt IntKind.i32.bits (b0.toNat : Int) &&&
      BitVec.ofInt IntKind.i32.bits k).toNat = b0.toNat &&& k := by
    rw [BitVec.toNat_and, bv32_u8_toNat b0.toNat hb0]
    have hk_eq : (BitVec.ofInt IntKind.i32.bits k).toNat = k := by
      have : (k : Int) = ((k : Nat) : Int) := rfl
      rw [BitVec.toNat_ofInt, show (2 ^ IntKind.i32.bits : Nat) = 4294967296 from by decide]
      omega
    rw [hk_eq]
  refine ⟨?_, hand⟩
  rw [bv32_toInt_of_toNat_lt (by omega), htn]

private theorem size_t_layout_bounds (tags : TypeEnv) :
    max 1 (sizeofTy tags (.typedef "size_t" (.int .u64))) < ptrDiffLimit ∧
    0 < max 1 (alignofTy tags (.typedef "size_t" (.int .u64))) := by
  constructor
  · rw [ptrDiffLimit_val]; simp [sizeofTy, IntKind.bytes, IntKind.bits]
  · simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]

theorem GetNextOffset_vc {prog : Prog} {ext : ExtHandler}
    (specs : SpecEnv prog strictC17 ext)
    (posB offB : BlockId) (posoff offoff : Int64)
    (gb : BlockId) (goff0 : Int64) (glen pidx oidx : Nat) :
    vcFn prog strictC17 specs lookupTU_fn_GetNextOffset
      (AnnStmt.ofCStmt lookupTU_fn_GetNextOffset.body)
      (fun m _ args => GetNextOffsetPre prog.tags posB offB posoff offoff gb goff0 glen pidx oidx m args)
      (fun m _ _ rv m' _ => GetNextOffsetPost prog.tags posB offB posoff offoff gb goff0 glen pidx oidx m rv m') := by
  intro m _ args _ _ ⟨hargs, hpo, hgp, hgo, hp_le, ho_le, hpc_pos, hsp_p, hsp_e, hpc_off, hsp_o⟩
  subst hargs
  dsimp [lookupTU_fn_GetNextOffset]
  have hpc_pos' := hpc_pos
  rcases hpc_pos with ⟨_, posblk, hposbm, _, _, _, hposrd⟩
  vc_unfold
  -- if (*pos == end) return 0;
  refine ⟨(size_t_layout_bounds prog.tags).1, (size_t_layout_bounds prog.tags).2,
    (size_t_layout_bounds prog.tags).1, (size_t_layout_bounds prog.tags).2, ⟨posblk, hposbm⟩, ?_⟩
  rw [hposrd]; dsimp only
  vc_unfold
  rw [sliceOff_beq_iff hsp_p.1 hp_le (Nat.le_refl _)]
  by_cases hpe : pidx = glen
  · subst hpe; simp only [decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hbad => absurd (by decide) hbad⟩
    exact ⟨KindPreserved.refl m, Nat.le_refl _, fun _ _ _ => rfl, 0, rfl, Or.inl rfl,
      pidx, oidx, Nat.le_refl _, ho_le, Nat.le_refl _, fun h => absurd rfl h,
      hpc_pos', hsp_p, hpc_off, hsp_o⟩
  · have hpef : decide (pidx = glen) = false := decide_eq_false hpe
    simp only [hpef, Bool.false_eq_true]
    refine ⟨fun hbad => absurd rfl hbad, fun _ => ?_⟩
    -- if ((size_t)(end - *pos) < 3) return 0;
    refine ⟨⟨posblk, hposbm⟩, ?_⟩
    rw [slicePtr_sub_eq hsp_e hsp_p (.inl rfl)]; dsimp only
    vc_unfold
    have hdiff_eq : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i64.bits (↑glen - ↑pidx)).toInt).toNat =
        glen - pidx := by
      have h63 : (2 : Int) ^ 63 = 9223372036854775808 := by decide
      have h64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
      have hsz : glen < 2 ^ 63 := by
        rcases hsp_e with ⟨⟨eblk, _, hin, _⟩, _⟩
        have h0 := (inBounds_iff.mp hin).1
        have hbd := (inBounds_iff.mp hin).2
        have hlt := eblk.sizeLt; rw [ptrDiffLimit_val] at hlt; omega
      have hbv64 : (BitVec.ofInt IntKind.i64.bits (↑glen - ↑pidx)).toInt = ↑glen - ↑pidx := by
        rw [BitVec.toInt_ofInt, show (2 : Nat) ^ IntKind.i64.bits = 2 ^ 64 from by decide]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [hbv64, BitVec.toNat_ofInt, show (2 : Nat) ^ IntKind.u64.bits = 2 ^ 64 from by decide]
      omega
    have h3_64 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 3).toInt).toNat = 3 := by decide
    rw [hdiff_eq, h3_64]
    by_cases hlt3 : glen - pidx < 3
    · have hlt3t : decide ((↑(glen - pidx) : Int) < ↑(3 : Nat)) = true := decide_eq_true (by omega)
      simp only [hlt3t, ↓reduceIte]
      refine ⟨fun _ => ?_, fun hbad => absurd (by decide) hbad⟩
      exact ⟨KindPreserved.refl m, Nat.le_refl _, fun _ _ _ => rfl, 0, rfl, Or.inl rfl,
        pidx, oidx, hp_le, ho_le, Nat.le_refl _, fun h => absurd rfl h,
        hpc_pos', hsp_p, hpc_off, hsp_o⟩
    · have hp3 : pidx + 3 ≤ glen := by omega
      have hlt3f : decide ((↑(glen - pidx) : Int) < ↑(3 : Nat)) = false := decide_eq_false (by omega)
      simp only [hlt3f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hbad => absurd rfl hbad, fun _ => ?_⟩
      -- switch (**pos & 96)
      obtain ⟨gblk, b0, hgbm, hrd0⟩ := slicePtr_lt_read_u8 (cfg := strictC17) hsp_p (by omega)
      refine ⟨⟨posblk, hposbm⟩, ⟨gblk, hgbm⟩, ?_⟩
      rw [hrd0]; dsimp only
      vc_unfold
      have hand96_eq : (BitVec.ofInt IntKind.i32.bits ↑b0.toNat &&& BitVec.ofInt IntKind.i32.bits 96).toInt =
          ↑(b0.toNat &&& 96) := (bv32_and_u8 b0 96 (by decide)).1
      have hb0_31 : (BitVec.ofInt IntKind.i32.bits ↑b0.toNat &&& BitVec.ofInt IntKind.i32.bits 31).toInt =
          ((b0.toNat &&& 31 : Nat) : Int) ∧ (b0.toNat &&& 31) ≤ 31 := bv32_and_u8 b0 31 (by decide)
      have hb0_63 : (BitVec.ofInt IntKind.i32.bits ↑b0.toNat &&& BitVec.ofInt IntKind.i32.bits 63).toInt =
          ((b0.toNat &&& 63 : Nat) : Int) ∧ (b0.toNat &&& 63) ≤ 63 := bv32_and_u8 b0 63 (by decide)
      have hbv16 : (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 := by decide
      have hbv8 : (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 := by decide
      have hbv1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
      have hbv2 : (BitVec.ofInt IntKind.i32.bits 2).toInt = 2 := by decide
      have hbv3_64 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 3).toInt = 3 := by decide
      have hbv2_64 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 2).toInt = 2 := by decide
      have hbv1_64 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
      obtain ⟨hadd0, _⟩ := slicePtr_add_nat (tags := prog.tags) hsp_p (k := 0) (el := .const_ (.int .u8)) (by omega) (.inl rfl)
      have hadd0' : Sem.evalPtrAdd strictC17 prog.tags m
          (.ptr gb (Int64.ofInt (goff0.toInt + ↑pidx))) (.const_ (.int .u8)) (0 : Int) =
          some (.ptr gb (Int64.ofInt (goff0.toInt + ↑pidx))) := by simpa using hadd0
      obtain ⟨hadd1, hsp_p1⟩ := slicePtr_add_nat (tags := prog.tags) hsp_p (k := 1) (el := .const_ (.int .u8)) (by omega) (.inl rfl)
      have hadd1' : Sem.evalPtrAdd strictC17 prog.tags m
          (.ptr gb (Int64.ofInt (goff0.toInt + ↑pidx))) (.const_ (.int .u8)) (1 : Int) =
          some (.ptr gb (Int64.ofInt (goff0.toInt + ↑(pidx + 1)))) := by simpa using hadd1
      obtain ⟨hadd2, hsp_p2⟩ := slicePtr_add_nat (tags := prog.tags) hsp_p (k := 2) (el := .const_ (.int .u8)) (by omega) (.inl rfl)
      have hadd2' : Sem.evalPtrAdd strictC17 prog.tags m
          (.ptr gb (Int64.ofInt (goff0.toInt + ↑pidx))) (.const_ (.int .u8)) (2 : Int) =
          some (.ptr gb (Int64.ofInt (goff0.toInt + ↑(pidx + 2)))) := by simpa using hadd2
      have hi32_shl : ∀ (a s : Nat), a ≤ 255 → s ≤ 16 →
          decide (IntKind.i32.minVal ≤ (a : Int) * 2 ^ (s : Int).toNat) = true ∧
          decide ((a : Int) * 2 ^ (s : Int).toNat ≤ IntKind.i32.maxVal) = true := by
        intro a s ha hs
        rw [Int.toNat_natCast]
        have hmin : IntKind.i32.minVal = -2147483648 := by decide
        have hmax : IntKind.i32.maxVal = 2147483647 := by decide
        have h2p : (2 : Int) ^ s ≤ 65536 := by
          have hp : (2 : Nat) ^ s ≤ 65536 := Nat.le_trans (Nat.pow_le_pow_right (by decide) hs) (by decide)
          have : ((2 ^ s : Nat) : Int) = (2 : Int) ^ s := by push_cast; rfl
          omega
        have hnn : 0 ≤ (2 : Int) ^ s := Int.pow_nonneg (by omega)
        have hpos : 0 ≤ (a : Int) * (2 : Int) ^ s := Int.mul_nonneg (Int.natCast_nonneg a) hnn
        have hmul : (a : Int) * (2 : Int) ^ s ≤ 255 * 65536 :=
          Int.mul_le_mul (by omega) h2p hnn (by omega)
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      -- Split switch scrutinizing (b0.toNat &&& 96)
      refine ⟨.i32, _, rfl, ?_⟩
      rw [hand96_eq]
      change vcSwitchCont prog strictC17 specs (prog.fnStatics "GetNextOffset" ++ prog.globalEnv) (.int .i32)
        { normal := getNextOffsetTailK prog specs posB offB posoff offoff gb goff0 glen pidx oidx m
          onBreak := fun _ => False
          onContinue := fun _ => False
          onReturn := fun rv m' _ => GetNextOffsetPost prog.tags posB offB posoff offoff gb goff0 glen pidx oidx m rv m' }
        _ _ _ _
      have h4 : b0.toNat &&& 96 = 96 ∨ b0.toNat &&& 96 = 64 ∨
          b0.toNat &&& 96 = 32 ∨ b0.toNat &&& 96 = 0 := by
        have hb : ∀ x : BitVec IntKind.u8.bits,
            x.toNat &&& 96 = 96 ∨ x.toNat &&& 96 = 64 ∨ x.toNat &&& 96 = 32 ∨ x.toNat &&& 96 = 0 := by
          decide
        exact hb b0
      rcases h4 with h96 | h64 | h32 | h0
      · -- case 96
        rw [h96]
        dsimp [vcSwitchCont]
        refine ⟨rfl, ?_⟩
        vc_unfold
        obtain ⟨gblk1, b1, hgbm1, hrd1⟩ := slicePtr_lt_read_u8 (tags := prog.tags) (cfg := strictC17) hsp_p1 (by omega)
        obtain ⟨gblk2, b2, hgbm2, hrd2⟩ := slicePtr_lt_read_u8 (tags := prog.tags) (cfg := strictC17) hsp_p2 (by omega)
        refine ⟨⟨posblk, hposbm⟩, ?_⟩
        rw [hposrd]; dsimp only
        rw [hadd0']; dsimp only
        refine ⟨⟨gblk, hgbm⟩, ?_⟩
        rw [hrd0]; dsimp only
        vc_unfold
        rw [hb0_31.1, hbv16]
        refine ⟨⟨by decide, by decide, Int.natCast_nonneg _, hi32_shl (b0.toNat &&& 31) 16 (by omega) (by decide)⟩,
          ⟨posblk, hposbm⟩, ?_⟩
        rw [hbv1, hadd1']; dsimp only
        refine ⟨⟨gblk1, hgbm1⟩, ?_⟩
        rw [hrd1]; dsimp only
        vc_unfold
        rw [hbv8]
        have hb1_le : b1.toNat ≤ 255 := by
          have hlt := BitVec.isLt b1
          change b1.toNat < 2 ^ 8 at hlt
          omega
        refine ⟨⟨by decide, by decide, Int.natCast_nonneg _, hi32_shl b1.toNat 8 hb1_le (by decide)⟩,
          ⟨posblk, hposbm⟩, ?_⟩
        rw [hbv2, hadd2']; dsimp only
        refine ⟨⟨gblk2, hgbm2⟩, ?_⟩
        rw [hrd2]; dsimp only
        vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ rfl
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ rfl
        rw [hbv3_64]
        dsimp [getNextOffsetTailK]
        exact getNextOffset_tail_vc (bcBv := 3) hpo hgp hgo hp3 ho_le (by decide) (by decide) hpc_pos' hsp_p hsp_e hpc_off hsp_o
      · -- case 64
        rw [h64]
        dsimp [vcSwitchCont]
        refine ⟨rfl, ?_⟩
        vc_unfold
        obtain ⟨gblk1, b1, hgbm1, hrd1⟩ := slicePtr_lt_read_u8 (tags := prog.tags) (cfg := strictC17) hsp_p1 (by omega)
        refine ⟨⟨posblk, hposbm⟩, ?_⟩
        rw [hposrd]; dsimp only
        rw [hadd0']; dsimp only
        refine ⟨⟨gblk, hgbm⟩, ?_⟩
        rw [hrd0]; dsimp only
        vc_unfold
        rw [hb0_31.1, hbv8]
        refine ⟨⟨by decide, by decide, Int.natCast_nonneg _, hi32_shl (b0.toNat &&& 31) 8 (by omega) (by decide)⟩,
          ⟨posblk, hposbm⟩, ?_⟩
        rw [hbv1, hadd1']; dsimp only
        refine ⟨⟨gblk1, hgbm1⟩, ?_⟩
        rw [hrd1]; dsimp only
        vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ rfl
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ rfl
        rw [hbv2_64]
        dsimp [getNextOffsetTailK]
        exact getNextOffset_tail_vc (bcBv := 2) hpo hgp hgo hp3 ho_le (by decide) (by decide) hpc_pos' hsp_p hsp_e hpc_off hsp_o
      · -- default (32)
        rw [h32]
        dsimp [vcSwitchCont]
        refine ⟨rfl, ?_⟩
        vc_unfold
        refine ⟨⟨posblk, hposbm⟩, ?_⟩
        rw [hposrd]; dsimp only
        rw [hadd0']; dsimp only
        refine ⟨⟨gblk, hgbm⟩, ?_⟩
        rw [hrd0]; dsimp only
        vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ rfl
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ rfl
        rw [hbv1_64]
        dsimp [getNextOffsetTailK]
        exact getNextOffset_tail_vc (bcBv := 1) hpo hgp hgo hp3 ho_le (by decide) (by decide) hpc_pos' hsp_p hsp_e hpc_off hsp_o
      · -- default (0)
        rw [h0]
        dsimp [vcSwitchCont]
        refine ⟨rfl, ?_⟩
        vc_unfold
        refine ⟨⟨posblk, hposbm⟩, ?_⟩
        rw [hposrd]; dsimp only
        rw [hadd0']; dsimp only
        refine ⟨⟨gblk, hgbm⟩, ?_⟩
        rw [hrd0]; dsimp only
        vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ rfl
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro _ rfl
        rw [hbv1_64]
        dsimp [getNextOffsetTailK]
        exact getNextOffset_tail_vc (bcBv := 1) hpo hgp hgo hp3 ho_le (by decide) (by decide) hpc_pos' hsp_p hsp_e hpc_off hsp_o

end Libpsl.LookupProof
