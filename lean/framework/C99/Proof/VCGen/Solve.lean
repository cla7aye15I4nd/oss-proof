import C99.Proof.VCGen.VCGen

/-!
# Functional VCGen Simplification & SMT-Style Leaf Tactics (`C99.Proof.VCGen.Solve`)

Provides constructive byte-slice lookup (`BufSlice.read_byte_fn`), `ROExt` framing
combinators, and Verus-style VC unfolding + SMT-style leaf tactics (`vc_unfold`,
`vc_leaf`). Strictly 100% zlib-agnostic.
-/

namespace C99.Proof.VCGen

open C99 C99.Sem C99.Proof

@[simp] theorem string_beq_eq_decide (a b : String) : (a == b) = decide (a = b) := by
  cases h : (a == b) <;> simp_all

/-! ## Constructive Byte-Slice Lookup (`BufSlice.read_byte_fn`) -/

/-- Byte value at offset `off + k` inside memory block `blk`, defaulting to `0` if uninitialized. -/
def blockByteAt (blk : Block) (off : Int64) (k : Nat) : BitVec 8 :=
  match blk.bytes (off.toInt.toNat + k) with
  | .byte b => b.toBitVec
  | _ => 0

/-- Deterministic pointer-arithmetic and byte-read elimination for valid `BufSlice` buffers. -/
theorem BufSlice.read_byte_fn {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {len : Nat} {el : CTy}
    (hb : BufSlice m b off len) (hel : el.unqual = .int .u8) :
    ∃ blk, m.blocks b = some blk ∧
      ∀ k : Nat, k < len →
        Sem.evalPtrAdd cfg tags m (.ptr b off) el k = some (.ptr b (Int64.ofInt (off.toInt + k))) ∧
        Sem.readVal tags m b (Int64.ofInt (off.toInt + k)) el = some (.int .u8 (blockByteAt blk off k)) := by
  rcases hb with ⟨blk, hblk, hin, hconcr⟩
  refine ⟨blk, hblk, fun k hk => ?_⟩
  obtain ⟨u, hadd, hrd⟩ :=
    BufSlice.read_byte_at (cfg := cfg) (tags := tags) ⟨blk, hblk, hin, hconcr⟩ hk hel
  refine ⟨hadd, ?_⟩
  obtain ⟨byte, hbyte⟩ := hconcr k hk
  obtain ⟨h0, hlen⟩ := inBounds_iff.mp hin
  have hlt63 : off.toInt + (k : Int) < 2 ^ 63 := by
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hin1 : Mem.inBounds blk (Int64.ofInt (off.toInt + k)) 1 = true :=
    inBounds_add hin (by omega)
  have hoff : (Int64.ofInt (off.toInt + k)).toInt.toNat = off.toInt.toNat + k := by
    rw [int64_ofInt_toInt (by omega) hlt63]; omega
  have hrbytes : m.readBytes b (Int64.ofInt (off.toInt + k)) 1 = some [.byte byte] := by
    rw [readBytes_of_bounds hblk hin1, hoff]
    apply congrArg some
    change [blk.bytes (off.toInt.toNat + k + 0)] = [.byte byte]
    rw [Nat.add_zero, hbyte]
  have hdec : Mem.decodeInt .u8 [.byte byte] = some byte.toBitVec := by
    have hgd : (([MemByte.byte byte].length == IntKind.u8.bytes) = true) := rfl
    simp only [Mem.decodeInt, Mem.decodeInt.go, hgd, guard_true,
      Nat.shiftLeft_zero, Nat.zero_or, bind, Option.bind, pure, Pure.pure]
    apply congrArg some
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, UInt8.toNat_toBitVec, IntKind.bits]
    exact Nat.mod_eq_of_lt byte.toBitVec.isLt
  have hrd_byte : Sem.readVal tags m b (Int64.ofInt (off.toInt + k)) el = some (.int .u8 byte.toBitVec) := by
    unfold Sem.readVal
    rw [← cty_unqual_idem el, hel]
    have hal1 : Mem.isAligned blk (Int64.ofInt (off.toInt + k)) 1 = true := by
      apply isAligned_one
      rw [int64_ofInt_toInt (by omega) hlt63]; omega
    change (do let blk ← m.blocks b
               let _ ← guard (Mem.isAligned blk (Int64.ofInt (off.toInt + (k : Int))) 1 = true)
               let bs ← m.readBytes b (Int64.ofInt (off.toInt + (k : Int))) 1
               let v ← Mem.decodeInt .u8 bs
               pure (Val.int .u8 v)) = _
    simp only [hblk, hal1, guard_true, hrbytes, hdec, bind, Option.bind, pure, Pure.pure]
  unfold blockByteAt
  rw [hbyte]
  exact hrd_byte

/-! ## Generic Read-Only / Stack Frame Helpers -/

theorem roExt_of_blocks_eq_next {m m' : Mem}
    (hle : m.nextBlock ≤ m'.nextBlock) (heq : ∀ b, m'.blocks b = m.blocks b) :
    ROExt m m' := by
  refine ⟨hle, fun b _ => heq b, fun b _ hge hbm' => ?_⟩
  have hf := m.fresh b hge
  rw [heq b, hf] at hbm'
  cases hbm'

theorem roExt_dropBlks_blocks_eq {m_clean m m_after : Mem} {bs : List BlockId}
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (heq : ∀ b, m_after.blocks b = m.blocks b) :
    ∀ b, (dropBlks m_after bs).blocks b = m_clean.blocks b := by
  intro b
  by_cases hbs : b ∈ bs
  · rw [dropBlks_blocks_mem _ _ hbs, habs b hbs]
  · rw [dropBlks_blocks_not_mem _ _ hbs, heq b, hagree b hbs]

theorem blocks_eq_dropBlks_id {m_clean m m_after : Mem} {bs : List BlockId}
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (heq : ∀ b, m_after.blocks b = m.blocks b) :
    (∀ b, (dropBlks m_after bs).blocks b = m_clean.blocks b) ∧
    (m.nextBlock ≤ m_after.nextBlock → m_clean.nextBlock ≤ m.nextBlock →
      m_clean.nextBlock ≤ (dropBlks m_after bs).nextBlock) :=
  ⟨roExt_dropBlks_blocks_eq habs hagree heq, fun h1 h2 => by
    rw [dropBlks_nextBlock]; exact Nat.le_trans h2 h1⟩

theorem post_stack_of_blocks_eq {m m' : Mem}
    (hle : m.nextBlock ≤ m'.nextBlock) (heq : ∀ b, m'.blocks b = m.blocks b) :
    m.nextBlock ≤ m'.nextBlock ∧ ∀ b blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk :=
  ⟨hle, fun b _ hb _ => (heq b).trans hb⟩

/-- Read-only state-preservation witness across a call (no heap/globals allocated/modified). -/
def MemUnchanged (m0 m1 : Mem) : Prop :=
  m0.nextBlock ≤ m1.nextBlock ∧ ∀ b, m1.blocks b = m0.blocks b

theorem MemUnchanged.refl (m : Mem) : MemUnchanged m m :=
  ⟨Nat.le_refl _, fun _ => rfl⟩

theorem MemUnchanged.trans {m0 m1 m2 : Mem} (h1 : MemUnchanged m0 m1) (h2 : MemUnchanged m1 m2) :
    MemUnchanged m0 m2 :=
  ⟨Nat.le_trans h1.1 h2.1, fun b => (h2.2 b).trans (h1.2 b)⟩

theorem MemUnchanged.roExt {m0 m1 : Mem} (h : MemUnchanged m0 m1) : ROExt m0 m1 :=
  roExt_of_blocks_eq_next h.1 h.2

theorem MemUnchanged.post_stack {m0 m1 : Mem} (h : MemUnchanged m0 m1) :
    m0.nextBlock ≤ m1.nextBlock ∧ ∀ b blk, m0.blocks b = some blk → blk.kind = .stack → m1.blocks b = some blk :=
  post_stack_of_blocks_eq h.1 h.2

theorem MemUnchanged.post_drop {m_clean m m_after : Mem} {bs : List BlockId}
    (hle : m_clean.nextBlock ≤ m.nextBlock)
    (habs : ∀ b ∈ bs, m_clean.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (h : MemUnchanged m m_after) :
    MemUnchanged m_clean (dropBlks m_after bs) :=
  ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hle h.1,
   roExt_dropBlks_blocks_eq habs hagree h.2⟩

theorem BufSlice.read_byte_0 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {len : Nat} {el : CTy} (hb : BufSlice m b off len) (hlen : 0 < len) (hel : el.unqual = .int .u8) :
    ∃ blk, m.blocks b = some blk ∧
      Sem.readVal tags m b off el = some (.int .u8 (blockByteAt blk off 0)) := by
  obtain ⟨blk, hblk, hfn⟩ := BufSlice.read_byte_fn (cfg := {}) (tags := tags) hb hel
  have h0 := (hfn 0 hlen).2
  have hoff : Int64.ofInt (off.toInt + (0 : Nat)) = off := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  rw [hoff] at h0
  exact ⟨blk, hblk, h0⟩

theorem BufSlice.applyBinary_add_nat {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {len k : Nat} {pty el : CTy}
    (hb : BufSlice m b off len) (hk : k ≤ len)
    (hptr : pty.unqual = .ptr el) (hel : el.unqual = .int .u8) (hk31 : k < 2 ^ 31) :
    Sem.applyBinary cfg tags m .add (.ptr b off) pty (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32) =
      some (.ptr b (Int64.ofInt (off.toInt + k)), pty.unqual) := by
  have hadv := (BufSlice.advance (cfg := cfg) (tags := tags) hb hk hel).1
  have hptr_b : pty.isPtr = true := by unfold CTy.isPtr; rw [hptr]
  have hi2 : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) = some (IntKind.i32, (k : Int)) := by
    change some (IntKind.i32, (BitVec.ofInt 32 (k : Int)).toInt) = some (IntKind.i32, (k : Int))
    congr 2
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold Sem.applyBinary
  simp only [hptr_b, Bool.true_or, ↓reduceIte, hptr, hi2, hadv, Option.map_some]

theorem coerceCallArgs_singleton_scalar {m : Mem} {ty rty : CTy} {v : Val}
    (hv : ValScalarTyped ty v) :
    Sem.coerceCallArgs m [ty] false [(v, rty)] = some [v] := by
  unfold Sem.coerceCallArgs
  simp [hv.castVal_self]

/-! ## Kernel-Reducible Tag Env, Enum, and Type Layout Helpers -/

theorem collectTagEnv_append (a b : List TopItem) :
    collectTagEnv (a ++ b) = collectTagEnv a ++ collectTagEnv b := by
  simp [collectTagEnv, List.filterMap_append]

theorem list_lookup_append {α β : Type} [BEq α] (xs ys : List (α × β)) (k : α) :
    (xs ++ ys).lookup k = (xs.lookup k).or (ys.lookup k) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup]
    cases (k == a)
    · exact ih
    · rfl

def enumScanEval (name : String) : Int → List (String × Option Int) → Option Int
  | _, [] => none
  | nextVal, (k, v?) :: tl =>
    let v := v?.getD nextVal
    if k == name then some v else enumScanEval name (v + 1) tl

def enumConstEval : TypeEnv → String → Option Int
  | [], _ => none
  | (_, .enumDef items _) :: rest, name =>
    match enumScanEval name 0 items with
    | some v => some v
    | none => enumConstEval rest name
  | _ :: rest, name => enumConstEval rest name

private theorem enumConst?_scan_eq (rest : TypeEnv) (name : String) (n : Int)
    (items : List (String × Option Int)) (hrest : Sem.enumConst? rest name = enumConstEval rest name) :
    Sem.enumConst?.scan rest name n items =
      (enumScanEval name n items).or (enumConstEval rest name) := by
  induction items generalizing n with
  | nil => simp [Sem.enumConst?.scan, enumScanEval, hrest]
  | cons hd tl ih =>
    rcases hd with ⟨k, v?⟩
    simp only [Sem.enumConst?.scan, enumScanEval]
    by_cases hk : (k == name) = true
    · simp [hk]
    · have hkf : (k == name) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      exact ih _

theorem enumConst?_eq_eval (tags : TypeEnv) (name : String) :
    Sem.enumConst? tags name = enumConstEval tags name := by
  induction tags with
  | nil => simp [Sem.enumConst?, enumConstEval]
  | cons hd tl ih =>
    rcases hd with ⟨k, td⟩
    cases td with
    | structDef _ _ => simp only [Sem.enumConst?, enumConstEval, ih]
    | unionDef _ _ => simp only [Sem.enumConst?, enumConstEval, ih]
    | enumDef items u =>
      simp only [Sem.enumConst?, enumConstEval]
      rw [enumConst?_scan_eq tl name 0 items ih]
      cases enumScanEval name 0 items <;> rfl

theorem enumConst?_append (a b : TypeEnv) (name : String) :
    Sem.enumConst? (a ++ b) name = (Sem.enumConst? a name).or (Sem.enumConst? b name) := by
  induction a with
  | nil => simp [Sem.enumConst?]
  | cons hd tl ih =>
    rcases hd with ⟨k, td⟩
    cases td with
    | structDef _ _ => simp only [List.cons_append, Sem.enumConst?, ih]
    | unionDef _ _ => simp only [List.cons_append, Sem.enumConst?, ih]
    | enumDef items u =>
      simp only [List.cons_append, Sem.enumConst?]
      suffices ∀ n xs,
          Sem.enumConst?.scan (tl ++ b) name n xs =
          (Sem.enumConst?.scan tl name n xs).or (Sem.enumConst? b name) from this 0 items
      intro n xs
      induction xs generalizing n with
      | nil => simp [Sem.enumConst?.scan, ih]
      | cons x rest ihr =>
        rcases x with ⟨kn, v?⟩
        simp only [Sem.enumConst?.scan]
        by_cases hkn : (kn == name) = true
        · simp [hkn]
        · have hknf : (kn == name) = false := Bool.eq_false_iff.mpr hkn
          simp only [hknf, Bool.false_eq_true, ↓reduceIte]
          exact ihr _

def alignofFlatAux : Nat → CTy → Option Nat
  | 0, _ => none
  | _, .void => some 1
  | _, .int k => some k.align
  | n + 1, .const_ t => alignofFlatAux n t
  | _, .ptr _ => some 8
  | n + 1, .array elem _ => alignofFlatAux n elem
  | _, .enumTy _ _ => some 4
  | _, .fnPtr _ _ _ => some 8
  | _, .vaList => some 8
  | n + 1, .typedef _ t => alignofFlatAux n t
  | _, _ => none

def sizeofFlatAux : Nat → CTy → Option Nat
  | 0, _ => none
  | _, .void => some 0
  | _, .int k => some k.bytes
  | n + 1, .const_ t => sizeofFlatAux n t
  | _, .ptr _ => some 8
  | n + 1, .array elem (some cnt) => (sizeofFlatAux n elem).map (cnt * ·)
  | _, .array _ none => some 0
  | _, .enumTy _ _ => some 4
  | _, .fnPtr _ _ _ => some 8
  | _, .vaList => some 24
  | n + 1, .typedef _ t => sizeofFlatAux n t
  | _, _ => none

theorem alignofFlatAux_eq {f : Nat} {ty : CTy} {n : Nat}
    (h : alignofFlatAux f ty = some n) (env : TypeEnv) :
    ∀ fuel, alignofAux env fuel ty = n := by
  induction f generalizing ty n with
  | zero => cases h
  | succ f ih =>
    intro fuel
    cases ty with
    | void => cases h; cases fuel <;> simp [alignofAux]
    | int k => cases h; cases fuel <;> simp [alignofAux]
    | const_ t => cases fuel <;> simp [alignofAux, ih h]
    | ptr _ => cases h; cases fuel <;> simp [alignofAux]
    | array elem _ => cases fuel <;> simp [alignofAux, ih h]
    | enumTy _ _ => cases h; cases fuel <;> simp [alignofAux]
    | fnPtr _ _ _ => cases h; cases fuel <;> simp [alignofAux]
    | vaList => cases h; cases fuel <;> simp [alignofAux]
    | typedef _ t => cases fuel <;> simp [alignofAux, ih h]
    | anonStruct _ | anonUnion _ | structTy _ | unionTy _ | bitField _ _ _ | bool | flt _
    | aligned _ _ | atomic _ | int128 _ | vector _ _ => cases h

theorem sizeofFlatAux_eq {f : Nat} {ty : CTy} {n : Nat}
    (h : sizeofFlatAux f ty = some n) (env : TypeEnv) :
    ∀ fuel, sizeofAux env fuel ty = n := by
  induction f generalizing ty n with
  | zero => cases h
  | succ f ih =>
    intro fuel
    cases ty with
    | void => cases h; cases fuel <;> simp [sizeofAux]
    | int k => cases h; cases fuel <;> simp [sizeofAux]
    | const_ t => cases fuel <;> simp [sizeofAux, ih h]
    | ptr _ => cases h; cases fuel <;> simp [sizeofAux]
    | array elem cnt? =>
      cases cnt? with
      | none => cases h; cases fuel <;> simp [sizeofAux]
      | some cnt =>
        simp only [sizeofFlatAux] at h
        cases hs : sizeofFlatAux f elem with
        | none => rw [hs] at h; cases h
        | some s =>
          rw [hs] at h
          cases h
          cases fuel <;> simp [sizeofAux, ih hs]
    | enumTy _ _ => cases h; cases fuel <;> simp [sizeofAux]
    | fnPtr _ _ _ => cases h; cases fuel <;> simp [sizeofAux]
    | vaList => cases h; cases fuel <;> simp [sizeofAux]
    | typedef _ t => cases fuel <;> simp [sizeofAux, ih h]
    | anonStruct _ | anonUnion _ | structTy _ | unionTy _ | bitField _ _ _ | bool | flt _
    | aligned _ _ | atomic _ | int128 _ | vector _ _ => cases h

theorem alignofFlat_ty_eq {ty : CTy} {n : Nat} (h : alignofFlatAux 16 ty = some n) (env : TypeEnv) :
    alignofTy env ty = n := alignofFlatAux_eq h env _

theorem sizeofFlat_ty_eq {ty : CTy} {n : Nat} (h : sizeofFlatAux 16 ty = some n) (env : TypeEnv) :
    sizeofTy env ty = n := sizeofFlatAux_eq h env _

@[simp] theorem alignofAux_void (tags : TypeEnv) (f : Nat) : alignofAux tags f .void = 1 := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_int (tags : TypeEnv) (f : Nat) (k : IntKind) :
    alignofAux tags f (.int k) = k.align := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_const (tags : TypeEnv) (f : Nat) (t : CTy) :
    alignofAux tags f (.const_ t) = alignofAux tags f t := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_ptr (tags : TypeEnv) (f : Nat) (t : CTy) :
    alignofAux tags f (.ptr t) = 8 := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_array (tags : TypeEnv) (f : Nat) (el : CTy) (n? : Option Nat) :
    alignofAux tags f (.array el n?) = alignofAux tags f el := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_enumTy (tags : TypeEnv) (f : Nat) (tag : String) (isU : Bool) :
    alignofAux tags f (.enumTy tag isU) = 4 := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_fnPtr (tags : TypeEnv) (f : Nat) (r : CTy) (ps : List CTy) (v : Bool) :
    alignofAux tags f (.fnPtr r ps v) = 8 := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_vaList (tags : TypeEnv) (f : Nat) :
    alignofAux tags f .vaList = 8 := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_typedef (tags : TypeEnv) (f : Nat) (n : String) (t : CTy) :
    alignofAux tags f (.typedef n t) = alignofAux tags f t := by
  cases f <;> simp [alignofAux]
@[simp] theorem alignofAux_anonStruct (tags : TypeEnv) (f : Nat) (flds : List (String × CTy)) :
    alignofAux tags f (.anonStruct flds) = alignofFields tags f flds 1 := by
  cases f <;> simp [alignofAux]

@[simp] theorem sizeofAux_void (tags : TypeEnv) (f : Nat) : sizeofAux tags f .void = 0 := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_int (tags : TypeEnv) (f : Nat) (k : IntKind) :
    sizeofAux tags f (.int k) = k.bytes := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_const (tags : TypeEnv) (f : Nat) (t : CTy) :
    sizeofAux tags f (.const_ t) = sizeofAux tags f t := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_ptr (tags : TypeEnv) (f : Nat) (t : CTy) :
    sizeofAux tags f (.ptr t) = 8 := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_array_some (tags : TypeEnv) (f : Nat) (el : CTy) (n : Nat) :
    sizeofAux tags f (.array el (some n)) = n * sizeofAux tags f el := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_array_none (tags : TypeEnv) (f : Nat) (el : CTy) :
    sizeofAux tags f (.array el none) = 0 := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_enumTy (tags : TypeEnv) (f : Nat) (tag : String) (isU : Bool) :
    sizeofAux tags f (.enumTy tag isU) = 4 := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_fnPtr (tags : TypeEnv) (f : Nat) (r : CTy) (ps : List CTy) (v : Bool) :
    sizeofAux tags f (.fnPtr r ps v) = 8 := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_vaList (tags : TypeEnv) (f : Nat) :
    sizeofAux tags f .vaList = 24 := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_typedef (tags : TypeEnv) (f : Nat) (n : String) (t : CTy) :
    sizeofAux tags f (.typedef n t) = sizeofAux tags f t := by
  cases f <;> simp [sizeofAux]
@[simp] theorem sizeofAux_anonStruct (tags : TypeEnv) (f : Nat) (flds : List (String × CTy)) :
    sizeofAux tags f (.anonStruct flds) = sizeofStructFields tags f 0 1 flds := by
  cases f <;> simp [sizeofAux]

theorem alignofFields_cons (tags : TypeEnv) (fuel : Nat) (nm : String) (fty : CTy)
    (rest : List (String × CTy)) (acc : Nat) (hbf : fty.bitWidth? = none) :
    alignofFields tags fuel ((nm, fty) :: rest) acc =
      alignofFields tags fuel rest (max acc (alignofAux tags fuel fty)) := by
  cases fuel <;> simp [alignofFields, hbf]

theorem alignofFields_nil (tags : TypeEnv) (fuel : Nat) (acc : Nat) :
    alignofFields tags fuel [] acc = acc := by
  cases fuel <;> simp [alignofFields]

/-- An ordinary member starts at the next byte aligned for it; `bo` counts bits. -/
theorem sizeofStructFields_cons (tags : TypeEnv) (fuel bo al : Nat) (nm : String)
    (fty : CTy) (rest : List (String × CTy)) (hbf : fty.bitWidth? = none) :
    sizeofStructFields tags fuel bo al ((nm, fty) :: rest) =
      let fa := max 1 (alignofAux tags fuel fty)
      sizeofStructFields tags fuel
        (8 * alignUp ((bo + 7) / 8) fa + 8 * sizeofAux tags fuel fty) (max al fa) rest := by
  cases fuel <;> simp [sizeofStructFields, memberBit, hbf]

theorem sizeofStructFields_nil (tags : TypeEnv) (fuel bo al : Nat) :
    sizeofStructFields tags fuel bo al [] = alignUp ((bo + 7) / 8) al := by
  cases fuel <;> simp [sizeofStructFields]

/-! ## Concrete-Head Equational Algebra & VC Tactics (`vc_unfold`, `vc_leaf`) -/

@[simp] theorem dite_true_prop {α : Sort _} {t : True → α} {e : ¬ True → α} :
    (dite True t e) = t trivial := rfl

@[simp] theorem val_int_ne_undef {k : IntKind} {bv : BitVec k.bits} :
    (Val.int k bv ≠ .undef) = True := by simp
@[simp] theorem val_ptr_ne_undef {b : BlockId} {off : Int64} :
    (Val.ptr b off ≠ .undef) = True := by simp
@[simp] theorem val_null_ne_undef :
    (Val.null ≠ .undef) = True := by simp
@[simp] theorem val_fnPtr_ne_undef {s : String} :
    (Val.fnPtr s ≠ .undef) = True := by simp

theorem vcBranch_int (k : IntKind) (bv : BitVec k.bits) (Kt Kf : Prop) :
    vcBranch (.int k bv) Kt Kf = ((bv ≠ 0 → Kt) ∧ (¬ (bv ≠ 0) → Kf)) := rfl
theorem vcBranch_ptr (b : BlockId) (off : Int64) (Kt Kf : Prop) :
    vcBranch (.ptr b off) Kt Kf = ((True → Kt) ∧ (¬ True → Kf)) := rfl
theorem vcBranch_null (Kt Kf : Prop) :
    vcBranch .null Kt Kf = ((False → Kt) ∧ (¬ False → Kf)) := rfl
theorem vcBranch_fnPtr (s : String) (Kt Kf : Prop) :
    vcBranch (.fnPtr s) Kt Kf = ((True → Kt) ∧ (¬ True → Kf)) := rfl

theorem vcBindVal_int (k : IntKind) (bv : BitVec k.bits) (K : Val → Prop) :
    vcBindVal (.int k bv) K = (∀ bv' : BitVec k.bits, bv' = bv → K (.int k bv')) := rfl
theorem vcBindVal_ptr (b : BlockId) (off : Int64) (K : Val → Prop) :
    vcBindVal (.ptr b off) K = (∀ off' : Int64, off' = off → K (.ptr b off')) := rfl
theorem vcBindVal_null (K : Val → Prop) : vcBindVal .null K = K .null := rfl
theorem vcBindVal_fnPtr (s : String) (K : Val → Prop) : vcBindVal (.fnPtr s) K = K (.fnPtr s) := rfl

def vcUnBody (op : UnOp) (lk : IntKind) (iv : Int) (isZero : Bool) : Prop × Val × CTy :=
  match op with
  | .plus => (lk.signed = true → lk.inRange iv = true, .int lk (BitVec.ofInt lk.bits iv), .int lk)
  | .neg => (lk.signed = true → lk.inRange (-iv) = true, .int lk (BitVec.ofInt lk.bits (-iv)), .int lk)
  | .bitNot => (True, .int lk (~~~BitVec.ofInt lk.bits iv), .int lk)
  | .logNot => (True, .int .i32 (if isZero then 1 else 0), .int .i32)

theorem vcUnary_int_mk (op : UnOp) (k : IntKind) (bv : BitVec k.bits) (K : Val → CTy → Prop) :
    vcUnary op (.int k bv) K =
      let u := vcUnBody op k.promote (valIntNum k bv) (bv == 0)
      u.1 ∧ K u.2.1 u.2.2 := by
  unfold vcUnary vcIntUnOp
  cases op <;> rfl

theorem vcUnary_ptr_logNot (b : BlockId) (off : Int64) (K : Val → CTy → Prop) :
    vcUnary .logNot (.ptr b off) K = K (.int .i32 0) (.int .i32) := rfl
theorem vcUnary_null_logNot (K : Val → CTy → Prop) :
    vcUnary .logNot .null K = K (.int .i32 1) (.int .i32) := rfl
theorem vcUnary_fnPtr_logNot (s : String) (K : Val → CTy → Prop) :
    vcUnary .logNot (.fnPtr s) K = K (.int .i32 0) (.int .i32) := rfl

theorem vcCast_int (m : Mem) (target : CTy) (k : IntKind) (bv : BitVec k.bits) (K : Val → CTy → Prop) :
    vcCast m target (.int k bv) K =
      match vcPureCast? target (.int k bv) with
      | some rv => K rv target
      | none => match Sem.castVal m target (.int k bv) with | some rv => K rv target | none => False := rfl

theorem vcCast_null (m : Mem) (target : CTy) (K : Val → CTy → Prop) :
    vcCast m target .null K =
      match vcPureCast? target .null with
      | some rv => K rv target
      | none => match Sem.castVal m target .null with | some rv => K rv target | none => False := rfl

theorem vcCast_ptr (m : Mem) (target : CTy) (b : BlockId) (off : Int64) (K : Val → CTy → Prop) :
    vcCast m target (.ptr b off) K =
      match vcPureCast? target (.ptr b off) with
      | some rv => K rv target
      | none => match Sem.castVal m target (.ptr b off) with | some rv => K rv target | none => False := rfl

theorem vcCast_fnPtr (m : Mem) (target : CTy) (s : String) (K : Val → CTy → Prop) :
    vcCast m target (.fnPtr s) K =
      match vcPureCast? target (.fnPtr s) with
      | some rv => K rv target
      | none => match Sem.castVal m target (.fnPtr s) with | some rv => K rv target | none => False := rfl

def vcArithBody (op : BinOp) (ck : IntKind) (i1 i2 : Int) : Prop × Val × CTy :=
  let c1 := BitVec.ofInt ck.bits i1
  let c2 := BitVec.ofInt ck.bits i2
  let n1 := valIntNum ck c1
  let n2 := valIntNum ck c2
  match op with
  | .add => (ck.signed = true → ck.inRange (n1 + n2) = true, .int ck (c1 + c2), .int ck)
  | .sub => (ck.signed = true → ck.inRange (n1 - n2) = true, .int ck (c1 - c2), .int ck)
  | .mul => (ck.signed = true → ck.inRange (n1 * n2) = true, .int ck (c1 * c2), .int ck)
  | .div => (n2 ≠ 0 ∧ (ck.signed = true → ck.inRange (Int.tdiv n1 n2) = true),
             .int ck (BitVec.ofInt ck.bits (Int.tdiv n1 n2)), .int ck)
  | .mod => (n2 ≠ 0 ∧ (ck.signed = true → ck.inRange (Int.tmod n1 n2) = true),
             .int ck (BitVec.ofInt ck.bits (Int.tmod n1 n2)), .int ck)
  | .bitAnd => (True, .int ck (c1 &&& c2), .int ck)
  | .bitOr => (True, .int ck (c1 ||| c2), .int ck)
  | .bitXor => (True, .int ck (c1 ^^^ c2), .int ck)
  | .eq | .ne | .lt | .le | .gt | .ge =>
    (True, .int .i32 (if Sem.cmpOrd op n1 n2 then 1 else 0), .int .i32)
  | .shl | .shr => (True, .int ck c1, .int ck)

def vcShiftBody (isShl : Bool) (lk : IntKind) (i1 i2 : Int) : Prop × Val × CTy :=
  let sh := i2.toNat
  if lk.signed then
    let raw := if isShl then i1 * (2 ^ sh : Int) else i1 / (2 ^ sh : Int)
    (0 ≤ i2 ∧ i2 < (lk.bits : Int) ∧ 0 ≤ i1 ∧ lk.inRange raw = true,
     .int lk (BitVec.ofInt lk.bits raw), .int lk)
  else
    (0 ≤ i2 ∧ i2 < (lk.bits : Int),
     .int lk (if isShl then BitVec.ofInt lk.bits i1 <<< sh else BitVec.ofInt lk.bits i1 >>> sh), .int lk)

theorem vcUnBody_i32 (op : UnOp) (iv : Int) (z : Bool) :
    vcUnBody op .i32 iv z =
      match op with
      | .plus => (IntKind.i32.inRange iv = true, .int .i32 (BitVec.ofInt IntKind.i32.bits iv), .int .i32)
      | .neg => (IntKind.i32.inRange (-iv) = true, .int .i32 (BitVec.ofInt IntKind.i32.bits (-iv)), .int .i32)
      | .bitNot => (True, .int .i32 (~~~BitVec.ofInt IntKind.i32.bits iv), .int .i32)
      | .logNot => (True, .int .i32 (if z then 1 else 0), .int .i32) := by
  cases op <;> simp [vcUnBody, IntKind.signed]

theorem vcUnBody_u32 (op : UnOp) (iv : Int) (z : Bool) :
    vcUnBody op .u32 iv z =
      match op with
      | .plus => (True, .int .u32 (BitVec.ofInt IntKind.u32.bits iv), .int .u32)
      | .neg => (True, .int .u32 (BitVec.ofInt IntKind.u32.bits (-iv)), .int .u32)
      | .bitNot => (True, .int .u32 (~~~BitVec.ofInt IntKind.u32.bits iv), .int .u32)
      | .logNot => (True, .int .i32 (if z then 1 else 0), .int .i32) := by
  cases op <;> simp [vcUnBody, IntKind.signed]

theorem vcUnBody_i64 (op : UnOp) (iv : Int) (z : Bool) :
    vcUnBody op .i64 iv z =
      match op with
      | .plus => (IntKind.i64.inRange iv = true, .int .i64 (BitVec.ofInt IntKind.i64.bits iv), .int .i64)
      | .neg => (IntKind.i64.inRange (-iv) = true, .int .i64 (BitVec.ofInt IntKind.i64.bits (-iv)), .int .i64)
      | .bitNot => (True, .int .i64 (~~~BitVec.ofInt IntKind.i64.bits iv), .int .i64)
      | .logNot => (True, .int .i32 (if z then 1 else 0), .int .i32) := by
  cases op <;> simp [vcUnBody, IntKind.signed]

theorem vcUnBody_u64 (op : UnOp) (iv : Int) (z : Bool) :
    vcUnBody op .u64 iv z =
      match op with
      | .plus => (True, .int .u64 (BitVec.ofInt IntKind.u64.bits iv), .int .u64)
      | .neg => (True, .int .u64 (BitVec.ofInt IntKind.u64.bits (-iv)), .int .u64)
      | .bitNot => (True, .int .u64 (~~~BitVec.ofInt IntKind.u64.bits iv), .int .u64)
      | .logNot => (True, .int .i32 (if z then 1 else 0), .int .i32) := by
  cases op <;> simp [vcUnBody, IntKind.signed]

theorem vcArithBody_i32 (op : BinOp) (i1 i2 : Int) :
    vcArithBody op .i32 i1 i2 =
      (let c1 := BitVec.ofInt IntKind.i32.bits i1
       let c2 := BitVec.ofInt IntKind.i32.bits i2
       let n1 := c1.toInt
       let n2 := c2.toInt
       match op with
       | .add => (IntKind.i32.inRange (n1 + n2) = true, .int .i32 (c1 + c2), .int .i32)
       | .sub => (IntKind.i32.inRange (n1 - n2) = true, .int .i32 (c1 - c2), .int .i32)
       | .mul => (IntKind.i32.inRange (n1 * n2) = true, .int .i32 (c1 * c2), .int .i32)
       | .div => (n2 ≠ 0 ∧ IntKind.i32.inRange (Int.tdiv n1 n2) = true,
                  .int .i32 (BitVec.ofInt IntKind.i32.bits (Int.tdiv n1 n2)), .int .i32)
       | .mod => (n2 ≠ 0 ∧ IntKind.i32.inRange (Int.tmod n1 n2) = true,
                  .int .i32 (BitVec.ofInt IntKind.i32.bits (Int.tmod n1 n2)), .int .i32)
       | .bitAnd => (True, .int .i32 (c1 &&& c2), .int .i32)
       | .bitOr => (True, .int .i32 (c1 ||| c2), .int .i32)
       | .bitXor => (True, .int .i32 (c1 ^^^ c2), .int .i32)
       | .eq | .ne | .lt | .le | .gt | .ge =>
         (True, .int .i32 (if Sem.cmpOrd op n1 n2 then 1 else 0), .int .i32)
       | .shl | .shr => (True, .int .i32 c1, .int .i32)) := by
  cases op <;> simp [vcArithBody, valIntNum, IntKind.signed]

theorem vcArithBody_u32 (op : BinOp) (i1 i2 : Int) :
    vcArithBody op .u32 i1 i2 =
      (let c1 := BitVec.ofInt IntKind.u32.bits i1
       let c2 := BitVec.ofInt IntKind.u32.bits i2
       let n1 : Int := c1.toNat
       let n2 : Int := c2.toNat
       match op with
       | .add => (True, .int .u32 (c1 + c2), .int .u32)
       | .sub => (True, .int .u32 (c1 - c2), .int .u32)
       | .mul => (True, .int .u32 (c1 * c2), .int .u32)
       | .div => (n2 ≠ 0, .int .u32 (BitVec.ofInt IntKind.u32.bits (Int.tdiv n1 n2)), .int .u32)
       | .mod => (n2 ≠ 0, .int .u32 (BitVec.ofInt IntKind.u32.bits (Int.tmod n1 n2)), .int .u32)
       | .bitAnd => (True, .int .u32 (c1 &&& c2), .int .u32)
       | .bitOr => (True, .int .u32 (c1 ||| c2), .int .u32)
       | .bitXor => (True, .int .u32 (c1 ^^^ c2), .int .u32)
       | .eq | .ne | .lt | .le | .gt | .ge =>
         (True, .int .i32 (if Sem.cmpOrd op n1 n2 then 1 else 0), .int .i32)
       | .shl | .shr => (True, .int .u32 c1, .int .u32)) := by
  cases op <;> simp [vcArithBody, valIntNum, IntKind.signed]

theorem vcArithBody_i64 (op : BinOp) (i1 i2 : Int) :
    vcArithBody op .i64 i1 i2 =
      (let c1 := BitVec.ofInt IntKind.i64.bits i1
       let c2 := BitVec.ofInt IntKind.i64.bits i2
       let n1 := c1.toInt
       let n2 := c2.toInt
       match op with
       | .add => (IntKind.i64.inRange (n1 + n2) = true, .int .i64 (c1 + c2), .int .i64)
       | .sub => (IntKind.i64.inRange (n1 - n2) = true, .int .i64 (c1 - c2), .int .i64)
       | .mul => (IntKind.i64.inRange (n1 * n2) = true, .int .i64 (c1 * c2), .int .i64)
       | .div => (n2 ≠ 0 ∧ IntKind.i64.inRange (Int.tdiv n1 n2) = true,
                  .int .i64 (BitVec.ofInt IntKind.i64.bits (Int.tdiv n1 n2)), .int .i64)
       | .mod => (n2 ≠ 0 ∧ IntKind.i64.inRange (Int.tmod n1 n2) = true,
                  .int .i64 (BitVec.ofInt IntKind.i64.bits (Int.tmod n1 n2)), .int .i64)
       | .bitAnd => (True, .int .i64 (c1 &&& c2), .int .i64)
       | .bitOr => (True, .int .i64 (c1 ||| c2), .int .i64)
       | .bitXor => (True, .int .i64 (c1 ^^^ c2), .int .i64)
       | .eq | .ne | .lt | .le | .gt | .ge =>
         (True, .int .i32 (if Sem.cmpOrd op n1 n2 then 1 else 0), .int .i32)
       | .shl | .shr => (True, .int .i64 c1, .int .i64)) := by
  cases op <;> simp [vcArithBody, valIntNum, IntKind.signed]

theorem vcArithBody_u64 (op : BinOp) (i1 i2 : Int) :
    vcArithBody op .u64 i1 i2 =
      (let c1 := BitVec.ofInt IntKind.u64.bits i1
       let c2 := BitVec.ofInt IntKind.u64.bits i2
       let n1 : Int := c1.toNat
       let n2 : Int := c2.toNat
       match op with
       | .add => (True, .int .u64 (c1 + c2), .int .u64)
       | .sub => (True, .int .u64 (c1 - c2), .int .u64)
       | .mul => (True, .int .u64 (c1 * c2), .int .u64)
       | .div => (n2 ≠ 0, .int .u64 (BitVec.ofInt IntKind.u64.bits (Int.tdiv n1 n2)), .int .u64)
       | .mod => (n2 ≠ 0, .int .u64 (BitVec.ofInt IntKind.u64.bits (Int.tmod n1 n2)), .int .u64)
       | .bitAnd => (True, .int .u64 (c1 &&& c2), .int .u64)
       | .bitOr => (True, .int .u64 (c1 ||| c2), .int .u64)
       | .bitXor => (True, .int .u64 (c1 ^^^ c2), .int .u64)
       | .eq | .ne | .lt | .le | .gt | .ge =>
         (True, .int .i32 (if Sem.cmpOrd op n1 n2 then 1 else 0), .int .i32)
       | .shl | .shr => (True, .int .u64 c1, .int .u64)) := by
  cases op <;> simp [vcArithBody, valIntNum, IntKind.signed]

theorem vcShiftBody_i32 (isShl : Bool) (i1 i2 : Int) :
    vcShiftBody isShl .i32 i1 i2 =
      (let raw := if isShl then i1 * (2 ^ i2.toNat : Int) else i1 / (2 ^ i2.toNat : Int)
       (0 ≤ i2 ∧ i2 < 32 ∧ 0 ≤ i1 ∧ IntKind.i32.inRange raw = true,
        .int .i32 (BitVec.ofInt IntKind.i32.bits raw), .int .i32)) := rfl

theorem vcShiftBody_u32 (isShl : Bool) (i1 i2 : Int) :
    vcShiftBody isShl .u32 i1 i2 =
      (0 ≤ i2 ∧ i2 < 32,
       .int .u32 (if isShl then BitVec.ofInt IntKind.u32.bits i1 <<< i2.toNat
                  else BitVec.ofInt IntKind.u32.bits i1 >>> i2.toNat), .int .u32) := rfl

theorem vcShiftBody_i64 (isShl : Bool) (i1 i2 : Int) :
    vcShiftBody isShl .i64 i1 i2 =
      (let raw := if isShl then i1 * (2 ^ i2.toNat : Int) else i1 / (2 ^ i2.toNat : Int)
       (0 ≤ i2 ∧ i2 < 64 ∧ 0 ≤ i1 ∧ IntKind.i64.inRange raw = true,
        .int .i64 (BitVec.ofInt IntKind.i64.bits raw), .int .i64)) := rfl

theorem vcShiftBody_u64 (isShl : Bool) (i1 i2 : Int) :
    vcShiftBody isShl .u64 i1 i2 =
      (0 ≤ i2 ∧ i2 < 64,
       .int .u64 (if isShl then BitVec.ofInt IntKind.u64.bits i1 <<< i2.toNat
                  else BitVec.ofInt IntKind.u64.bits i1 >>> i2.toNat), .int .u64) := rfl

theorem bv_toInt_zero (k : IntKind) : (0 : BitVec k.bits).toInt = 0 := by simp

theorem bv_ofInt_valIntNum (k : IntKind) (v : BitVec k.bits) :
    BitVec.ofInt k.bits (valIntNum k v) = v := by
  cases hs : k.signed <;> simp [valIntNum, hs]

theorem intKind_beq_eq_decide (a b : IntKind) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

def vcBinaryIntCont (op : BinOp) (k1 : IntKind) (bv1 : BitVec k1.bits)
    (k2 : IntKind) (bv2 : BitVec k2.bits) (K : Val → CTy → Prop) (fallback : Prop) :
    Option IntKind → Option IntKind → Prop
  | some k1', some k2' =>
    if k1 == k1' && k2 == k2' then
      let b :=
        if op == .shl || op == .shr then
          vcShiftBody (op == .shl) k1.promote (valIntNum k1 bv1) (valIntNum k2 bv2)
        else
          vcArithBody op (IntKind.usualArith k1 k2) (valIntNum k1 bv1) (valIntNum k2 bv2)
      b.1 ∧ K b.2.1 b.2.2
    else False
  | _, _ => fallback

theorem vcBinaryIntCont_some (op k1 bv1 k2 bv2 K fallback k1' k2') :
    vcBinaryIntCont op k1 bv1 k2 bv2 K fallback (some k1') (some k2') =
      (if k1 == k1' && k2 == k2' then
        let b :=
          if op == .shl || op == .shr then
            vcShiftBody (op == .shl) k1.promote (valIntNum k1 bv1) (valIntNum k2 bv2)
          else
            vcArithBody op (IntKind.usualArith k1 k2) (valIntNum k1 bv1) (valIntNum k2 bv2)
        b.1 ∧ K b.2.1 b.2.2
      else False) := rfl

theorem vcBinary_int_mk {cfg tags m op k1 k2} {bv1 : BitVec k1.bits} {t1 : CTy}
    {bv2 : BitVec k2.bits} {t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) t2 K =
      vcBinaryIntCont op k1 bv1 k2 bv2 K
        (if (t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne) then
          match vcPtrEqBool? (.int k1 bv1) (.int k2 bv2) with
          | some eq =>
            K (.int .i32 (if (if op == .eq then eq else !eq) then 1 else 0)) (.int .i32)
          | none => False
        else
          match Sem.applyBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) t2 with
          | some (rv, rt) => K rv rt
          | none => False)
        t1.intKind? t2.intKind? := by
  unfold vcBinary vcBinaryIntCont
  cases t1.intKind? with
  | none => rfl
  | some k1' =>
    cases t2.intKind? with
    | none => rfl
    | some k2' =>
      dsimp only
      by_cases hkk : k1 = k1' ∧ k2 = k2'
      · rcases hkk with ⟨rfl, rfl⟩
        have hkb : (k1 == k1 && k2 == k2) = true := by simp
        simp only [hkb, ↓reduceIte]
        cases op <;> (unfold vcIntBinOp vcShiftBody vcArithBody; rfl)
      · have hkf : (k1 == k1' && k2 == k2') = false := by
          cases k1 <;> cases k1' <;> cases k2 <;> cases k2' <;>
            simp_all [intKind_beq_eq_decide]
        simp only [hkk, ↓reduceDIte, hkf, Bool.false_eq_true, ↓reduceIte]

private theorem vcBinary_ptrCmp_aux {cfg tags m} (op : BinOp) (v1 v2 : Val)
    {t1 t2 : CTy} {K : Val → CTy → Prop} {res : Bool}
    (hv1 : match v1 with | .ptr _ _ | .null | .fnPtr _ => True | _ => False)
    (hop : (op == .eq || op == .ne) = true)
    (hptr : vcPtrEqBool? v1 v2 = some res) :
    vcBinary cfg tags m op v1 t1 v2 t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then
        K (.int .i32 (if (if op == .eq then res else !res) then 1 else 0)) (.int .i32)
      else False := by
  have hint : Sem.evalIntBinary op v1 v2 = none := by
    cases v1 with
    | ptr _ _ | null | fnPtr _ => rfl
    | _ => simp at hv1
  have hsplit : vcBinary cfg tags m op v1 t1 v2 t2 K =
      (if (t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) && (op == .eq || op == .ne) then
        match vcPtrEqBool? v1 v2 with
        | some eq => K (.int .i32 (if (if op == .eq then eq else !eq) then 1 else 0)) (.int .i32)
        | none => False
      else
        match Sem.applyBinary cfg tags m op v1 t1 v2 t2 with
        | some (rv, rt) => K rv rt
        | none => False) := by
    unfold vcBinary
    cases v1 with
    | ptr _ _ | null | fnPtr _ =>
      cases v2 <;> cases t1.intKind? <;> cases t2.intKind? <;> rfl
    | _ => simp at hv1
  rw [hsplit]
  by_cases hpt : (t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) = true
  · simp only [hpt, hop, Bool.and_self, ↓reduceIte, hptr]
  · have hptf : (t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) = false := Bool.eq_false_iff.mpr hpt
    have h1f : t1.isPtr = false := by revert hptf; cases t1.isPtr <;> simp
    have h2f : t2.isPtr = false := by revert hptf; cases t2.isPtr <;> simp
    have hf1 : isFnCTy t1 = false := by revert hptf; cases isFnCTy t1 <;> simp
    have hf2 : isFnCTy t2 = false := by revert hptf; cases isFnCTy t2 <;> simp
    dsimp only [isFnCTy] at hf1 hf2
    simp only [hptf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold Sem.applyBinary
    simp only [h1f, h2f, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases hq1 : t1.unqual <;>
      first | (rw [hq1] at hf1; contradiction) |
        (cases hq2 : t2.unqual <;> first | (rw [hq2] at hf2; contradiction) |
          (dsimp only; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hint]))

theorem vcBinary_ptr_ptr_eq {cfg tags m b1 o1 b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.ptr b1 o1) t1 (.ptr b2 o2) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then
        K (.int .i32 (if (b1 == b2 && o1 == o2) then 1 else 0)) (.int .i32)
      else False :=
  vcBinary_ptrCmp_aux .eq (.ptr b1 o1) (.ptr b2 o2) trivial rfl rfl

theorem vcBinary_ptr_ptr_ne {cfg tags m b1 o1 b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.ptr b1 o1) t1 (.ptr b2 o2) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then
        K (.int .i32 (if !(b1 == b2 && o1 == o2) then 1 else 0)) (.int .i32)
      else False :=
  vcBinary_ptrCmp_aux .ne (.ptr b1 o1) (.ptr b2 o2) trivial rfl rfl

theorem vcBinary_ptr_null_eq {cfg tags m b1 o1} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.ptr b1 o1) t1 .null t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 0) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .eq (.ptr b1 o1) .null trivial rfl rfl

theorem vcBinary_ptr_null_ne {cfg tags m b1 o1} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.ptr b1 o1) t1 .null t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 1) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .ne (.ptr b1 o1) .null trivial rfl rfl

theorem vcBinary_null_ptr_eq {cfg tags m b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq .null t1 (.ptr b2 o2) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 0) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .eq .null (.ptr b2 o2) trivial rfl rfl

theorem vcBinary_null_ptr_ne {cfg tags m b2 o2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne .null t1 (.ptr b2 o2) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 1) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .ne .null (.ptr b2 o2) trivial rfl rfl

theorem vcBinary_fnPtr_null_eq {cfg tags m s1} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.fnPtr s1) t1 .null t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 0) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .eq (.fnPtr s1) .null trivial rfl rfl

theorem vcBinary_fnPtr_null_ne {cfg tags m s1} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.fnPtr s1) t1 .null t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 1) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .ne (.fnPtr s1) .null trivial rfl rfl

theorem vcBinary_null_null_eq {cfg tags m} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq .null t1 .null t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 1) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .eq .null .null trivial rfl rfl

theorem vcBinary_null_null_ne {cfg tags m} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne .null t1 .null t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 0) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .ne .null .null trivial rfl rfl

theorem bv_ofInt_zero (k : IntKind) : BitVec.ofInt k.bits 0 = 0 := by simp
theorem bv_toNat_zero (k : IntKind) : (0 : BitVec k.bits).toNat = 0 := by simp

theorem vcBinary_ptr_zero_eq {cfg tags m b1 o1} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.ptr b1 o1) t1 (.int .i32 0) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 0) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .eq (.ptr b1 o1) (.int .i32 0) trivial rfl rfl

theorem vcBinary_ptr_zero_ne {cfg tags m b1 o1} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.ptr b1 o1) t1 (.int .i32 0) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 1) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .ne (.ptr b1 o1) (.int .i32 0) trivial rfl rfl

theorem vcBinary_null_zero_eq {cfg tags m} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq .null t1 (.int .i32 0) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 1) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .eq .null (.int .i32 0) trivial rfl rfl

theorem vcBinary_null_zero_ne {cfg tags m} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne .null t1 (.int .i32 0) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 0) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .ne .null (.int .i32 0) trivial rfl rfl

theorem vcBinary_fnPtr_zero_eq {cfg tags m s1} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.fnPtr s1) t1 (.int .i32 0) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 0) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .eq (.fnPtr s1) (.int .i32 0) trivial rfl rfl

theorem vcBinary_fnPtr_zero_ne {cfg tags m s1} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.fnPtr s1) t1 (.int .i32 0) t2 K =
      if t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2 then K (.int .i32 1) (.int .i32) else False :=
  vcBinary_ptrCmp_aux .ne (.fnPtr s1) (.int .i32 0) trivial rfl rfl

theorem vcBinary_ptr_add_int {cfg tags m b o k2 bv2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.ptr b o) t1 (.int k2 bv2) t2 K =
      match Sem.applyBinary cfg tags m .add (.ptr b o) t1 (.int k2 bv2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.add == .eq || BinOp.add == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

private theorem vcBinary_ptr_ptr_rel_aux {cfg tags m b1 o1 b2 o2 el1 el2 op}
    {K : Val → CTy → Prop}
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    vcBinary cfg tags m op (.ptr b1 o1) (.ptr el1) (.ptr b2 o2) (.ptr el2) K =
      match Sem.evalPtrCmp m op (.ptr b1 o1) (.ptr b2 o2) with
      | some rv => K rv (.int .i32)
      | none => False := by
  unfold vcBinary Sem.applyBinary
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp [CTy.isPtr, CTy.unqual] <;>
    cases Sem.evalPtrCmp m _ (.ptr b1 o1) (.ptr b2 o2) <;> rfl

theorem vcBinary_ptr_ptr_lt {cfg tags m b1 o1 b2 o2 el1 el2} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .lt (.ptr b1 o1) (.ptr el1) (.ptr b2 o2) (.ptr el2) K =
      match Sem.evalPtrCmp m .lt (.ptr b1 o1) (.ptr b2 o2) with
      | some rv => K rv (.int .i32)
      | none => False :=
  vcBinary_ptr_ptr_rel_aux (.inl rfl)

theorem vcBinary_ptr_ptr_le {cfg tags m b1 o1 b2 o2 el1 el2} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .le (.ptr b1 o1) (.ptr el1) (.ptr b2 o2) (.ptr el2) K =
      match Sem.evalPtrCmp m .le (.ptr b1 o1) (.ptr b2 o2) with
      | some rv => K rv (.int .i32)
      | none => False :=
  vcBinary_ptr_ptr_rel_aux (.inr (.inl rfl))

theorem vcBinary_ptr_ptr_gt {cfg tags m b1 o1 b2 o2 el1 el2} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .gt (.ptr b1 o1) (.ptr el1) (.ptr b2 o2) (.ptr el2) K =
      match Sem.evalPtrCmp m .gt (.ptr b1 o1) (.ptr b2 o2) with
      | some rv => K rv (.int .i32)
      | none => False :=
  vcBinary_ptr_ptr_rel_aux (.inr (.inr (.inl rfl)))

theorem vcBinary_ptr_ptr_ge {cfg tags m b1 o1 b2 o2 el1 el2} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ge (.ptr b1 o1) (.ptr el1) (.ptr b2 o2) (.ptr el2) K =
      match Sem.evalPtrCmp m .ge (.ptr b1 o1) (.ptr b2 o2) with
      | some rv => K rv (.int .i32)
      | none => False :=
  vcBinary_ptr_ptr_rel_aux (.inr (.inr (.inr rfl)))

theorem vcBinary_ptr_ptr_sub {cfg tags m b1 o1 b2 o2 el1 el2} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.ptr b1 o1) (.ptr el1) (.ptr b2 o2) (.ptr el2) K =
      match Sem.evalPtrDiff cfg tags m (.ptr b1 o1) (.ptr b2 o2) el1 with
      | some rv => K rv (.int .i64)
      | none => False := by
  unfold vcBinary Sem.applyBinary
  simp [CTy.isPtr, CTy.unqual]
  cases Sem.evalPtrDiff cfg tags m (.ptr b1 o1) (.ptr b2 o2) el1 <;> rfl

theorem vcFn_nonVoid {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {fn : FnDef} {annBody : AnnStmt} {pre post}
    {ty : CTy} (hret : fn.retTy = ty) (hvoid : ty.isVoid = false) :
    vcFn prog cfg specs fn annBody pre post =
      ∀ m os args,
        (∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2) →
        args.length = fn.params.length →
        pre m os args →
        vcStmt prog cfg specs (prog.fnStatics fn.name ++ prog.globalEnv) ty
          { normal := fun s' => post m os args .undef s'.mem s'.os
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' => post m os args rv m' os' }
          { regs := (fn.params.zip args).reverse.map (fun (p, v) => (p.name, v, p.ty))
            mem := m
            os := os }
          annBody := by
  unfold vcFn
  rw [hret]
  simp only [hvoid, Bool.false_eq_true, ↓reduceIte]

theorem binOp_beq_shl (op : BinOp) :
    (op == BinOp.shl) = match op with | .shl => true | _ => false := by cases op <;> rfl
theorem binOp_beq_shr (op : BinOp) :
    (op == BinOp.shr) = match op with | .shr => true | _ => false := by cases op <;> rfl
theorem binOp_beq_eq (op : BinOp) :
    (op == BinOp.eq) = match op with | .eq => true | _ => false := by cases op <;> rfl
theorem binOp_beq_ne (op : BinOp) :
    (op == BinOp.ne) = match op with | .ne => true | _ => false := by cases op <;> rfl

theorem bv64_ofNat_toNat (n : Nat) (h : n < 18446744073709551616) :
    (BitVec.ofNat IntKind.u64.bits n).toNat = n := by
  change n % 2 ^ 64 = n
  exact Nat.mod_eq_of_lt h

theorem regEnv_set_nil (x : String) (v : Val) (ty : CTy) :
    RegEnv.set [] x v ty = [] := rfl

theorem ofIntCast_valIntNum (k : IntKind) (v : BitVec k.bits) :
    Sem.ofIntCast k (valIntNum k v) = .int k v := by
  unfold Sem.ofIntCast
  rw [bv_ofInt_valIntNum]

theorem symState_regs_mk (r : RegEnv) (m : Mem) (os : OSState) :
    ({ regs := r, mem := m, os := os } : SymState).regs = r := rfl
theorem symState_mem_mk (r : RegEnv) (m : Mem) (os : OSState) :
    ({ regs := r, mem := m, os := os } : SymState).mem = m := rfl
theorem symState_os_mk (r : RegEnv) (m : Mem) (os : OSState) :
    ({ regs := r, mem := m, os := os } : SymState).os = os := rfl

theorem contPost_normal_mk (kn kb kc : SymState → Prop) (kr : Val → Mem → OSState → Prop) :
    ({ normal := kn, onBreak := kb, onContinue := kc, onReturn := kr } : ContPost).normal = kn := rfl
theorem contPost_onBreak_mk (kn kb kc : SymState → Prop) (kr : Val → Mem → OSState → Prop) :
    ({ normal := kn, onBreak := kb, onContinue := kc, onReturn := kr } : ContPost).onBreak = kb := rfl
theorem contPost_onContinue_mk (kn kb kc : SymState → Prop) (kr : Val → Mem → OSState → Prop) :
    ({ normal := kn, onBreak := kb, onContinue := kc, onReturn := kr } : ContPost).onContinue = kc := rfl
theorem contPost_onReturn_mk (kn kb kc : SymState → Prop) (kr : Val → Mem → OSState → Prop) :
    ({ normal := kn, onBreak := kb, onContinue := kc, onReturn := kr } : ContPost).onReturn = kr := rfl

section ConcreteVC

theorem vcDeclList_nil_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcDeclList prog cfg specs baseEnv k [] { regs := r, mem := m, os := os } =
      k.normal { regs := r, mem := m, os := os } := rfl

theorem vcDeclList_none_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {k : ContPost}
    {nm : String} {ty : CTy} {rest : List VarDecl}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcDeclList prog cfg specs baseEnv k
        ({ name := nm, ty := ty, isStatic := false, init? := none } :: rest)
        { regs := r, mem := m, os := os } =
      (max 1 (sizeofTy prog.tags ty) < ptrDiffLimit ∧
       0 < max 1 (alignofTy prog.tags ty) ∧
       vcDeclList prog cfg specs baseEnv k rest { regs := (nm, .undef, ty) :: r, mem := m, os := os }) := rfl

theorem vcDeclList_expr_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {k : ContPost}
    {nm : String} {ty : CTy} {e : CExpr} {rest : List VarDecl}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcDeclList prog cfg specs baseEnv k
        ({ name := nm, ty := ty, isStatic := false, init? := some (.expr e) } :: rest)
        { regs := r, mem := m, os := os } =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] e fun rv _ s1 _ _ =>
        vcCast s1.mem ty.stripConst rv fun cv _ =>
          max 1 (sizeofTy prog.tags ty) < ptrDiffLimit ∧
          0 < max 1 (alignofTy prog.tags ty) ∧
          ValScalarTyped ty cv ∧
          vcBindVal cv fun v0 =>
            vcDeclList prog cfg specs baseEnv k rest { regs := (nm, v0, ty) :: s1.regs, mem := s1.mem, os := s1.os } := rfl

theorem vcStmtList_nil_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcStmtList prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } [] =
      k.normal { regs := r, mem := m, os := os } := by
  conv => lhs; unfold vcStmtList

theorem vcStmtList_singleton_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {hd : AnnStmt} :
    vcStmtList prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } [hd] =
      vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } hd := by
  conv => lhs; unfold vcStmtList

theorem vcStmtList_cons_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {hd hd2 : AnnStmt} {tl : List AnnStmt} :
    vcStmtList prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (hd :: hd2 :: tl) =
      vcStmt prog cfg specs baseEnv retTy
        { k with normal := fun s1 => vcStmtList prog cfg specs baseEnv retTy k s1 (hd2 :: tl) }
        { regs := r, mem := m, os := os } hd := by
  conv => lhs; unfold vcStmtList

theorem vcStmt_nop_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } .nop =
      k.normal { regs := r, mem := m, os := os } := by
  conv => lhs; unfold vcStmt

theorem vcStmt_expr_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {e : CExpr} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.expr e) =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] e fun _ _ s1 _ _ => k.normal s1 := by
  conv => lhs; unfold vcStmt

theorem vcStmt_decl_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {d : VarDecl} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.decl d) =
      vcDeclList prog cfg specs baseEnv k [d] { regs := r, mem := m, os := os } := by
  conv => lhs; unfold vcStmt

theorem vcStmt_decls_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {ds : List VarDecl} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.decls ds) =
      vcDeclList prog cfg specs baseEnv k ds { regs := r, mem := m, os := os } := by
  conv => lhs; unfold vcStmt

theorem vcStmt_block_nil_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.block []) =
      k.normal { regs := r, mem := m, os := os } := by
  conv => lhs; unfold vcStmt

theorem vcStmt_block_cons_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {hd : AnnStmt} {tl : List AnnStmt} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.block (hd :: tl)) =
      vcStmtList prog cfg specs baseEnv retTy
        { normal := fun s' => k.normal { regs := s'.regs.drop (s'.regs.length - r.length), mem := s'.mem, os := s'.os }
          onBreak := fun s' => k.onBreak { regs := s'.regs.drop (s'.regs.length - r.length), mem := s'.mem, os := s'.os }
          onContinue := fun s' => k.onContinue { regs := s'.regs.drop (s'.regs.length - r.length), mem := s'.mem, os := s'.os }
          onReturn := k.onReturn }
        { regs := r, mem := m, os := os } (hd :: tl) := by
  conv =>
    lhs
    unfold vcStmt
    simp only [symState_regs_mk]

theorem vcStmt_ifStmt_none_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {c : CExpr} {t : AnnStmt} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.ifStmt c t none) =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] c fun vc _ s1 _ _ =>
        vcBranch vc (vcStmt prog cfg specs baseEnv retTy k s1 t) (k.normal s1) := by
  conv => lhs; unfold vcStmt

theorem vcStmt_ifStmt_some_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {c : CExpr} {t f : AnnStmt} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.ifStmt c t (some f)) =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] c fun vc _ s1 _ _ =>
        vcBranch vc (vcStmt prog cfg specs baseEnv retTy k s1 t) (vcStmt prog cfg specs baseEnv retTy k s1 f) := by
  conv => lhs; unfold vcStmt

theorem vcStmt_ifJoin_none_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {c : CExpr} {t : AnnStmt} {J : SymState → Prop} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.ifJoin c t none J) =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] c fun vc _ s1 _ _ =>
        vcBranch vc (vcStmt prog cfg specs baseEnv retTy { k with normal := J } s1 t) (J s1) ∧
        (∀ s2, J s2 → k.normal s2) := by
  conv => lhs; unfold vcStmt

theorem vcStmt_ifJoin_some_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {c : CExpr} {t f : AnnStmt} {J : SymState → Prop} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.ifJoin c t (some f) J) =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] c fun vc _ s1 _ _ =>
        let kJoin : ContPost := { k with normal := J }
        vcBranch vc (vcStmt prog cfg specs baseEnv retTy kJoin s1 t) (vcStmt prog cfg specs baseEnv retTy kJoin s1 f) ∧
        (∀ s2, J s2 → k.normal s2) := by
  conv => lhs; unfold vcStmt

theorem vcStmt_whileLoop_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {c : CExpr} {body : AnnStmt}
    {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.whileLoop c body Inv meas) =
      (Inv { regs := r, mem := m, os := os } (meas { regs := r, mem := m, os := os }) { regs := r, mem := m, os := os } ∧
       ∀ n s1, Inv { regs := r, mem := m, os := os } n s1 →
         vcExprR prog cfg specs baseEnv s1 [] [] c fun vc _ s2 _ _ =>
           vcBranch vc
             (vcStmt prog cfg specs baseEnv retTy
               { normal := fun s3 => meas s3 < n ∧ Inv { regs := r, mem := m, os := os } (meas s3) s3
                 onBreak := k.normal
                 onContinue := fun s3 => meas s3 < n ∧ Inv { regs := r, mem := m, os := os } (meas s3) s3
                 onReturn := k.onReturn } s2 body)
             (k.normal s2)) := by
  conv => lhs; unfold vcStmt

theorem vcStmt_doWhileLoop_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {body : AnnStmt} {c : CExpr}
    {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.doWhileLoop body c Inv meas) =
      (Inv { regs := r, mem := m, os := os } (meas { regs := r, mem := m, os := os }) { regs := r, mem := m, os := os } ∧
       ∀ n s1, Inv { regs := r, mem := m, os := os } n s1 →
         let afterBody := fun s2 =>
           vcExprR prog cfg specs baseEnv s2 [] [] c fun vc _ s3 _ _ =>
             vcBranch vc (meas s3 < n ∧ Inv { regs := r, mem := m, os := os } (meas s3) s3) (k.normal s3)
         vcStmt prog cfg specs baseEnv retTy
           { normal := afterBody
             onBreak := k.normal
             onContinue := afterBody
             onReturn := k.onReturn } s1 body) := by
  conv => lhs; unfold vcStmt

theorem vcStmt_forLoop_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {init? cond? step? : Option CExpr} {body : AnnStmt}
    {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.forLoop init? cond? step? body Inv meas) =
      (let loopFrom := fun (s0 : SymState) =>
         Inv s0 (meas s0) s0 ∧
         ∀ n s1, Inv s0 n s1 →
           let stepCheck := fun (s3 : SymState) =>
             match step? with
             | none => meas s3 < n ∧ Inv s0 (meas s3) s3
             | some stp =>
               vcExprR prog cfg specs baseEnv s3 [] [] stp fun _ _ s4 _ _ =>
                 meas s4 < n ∧ Inv s0 (meas s4) s4
           let kBody : ContPost :=
             { normal := stepCheck
               onBreak := k.normal
               onContinue := stepCheck
               onReturn := k.onReturn }
           match cond? with
           | none => vcStmt prog cfg specs baseEnv retTy kBody s1 body
           | some c =>
             vcExprR prog cfg specs baseEnv s1 [] [] c fun vc _ s2 _ _ =>
               vcBranch vc
                 (vcStmt prog cfg specs baseEnv retTy kBody s2 body)
                 (k.normal s2)
       match init? with
       | none => loopFrom { regs := r, mem := m, os := os }
       | some init => vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] init fun _ _ s0 _ _ => loopFrom s0) := by
  conv =>
    lhs
    unfold vcStmt
    dsimp only
  rfl

def vcSwitchCont {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig)
    (specs : SpecEnv prog cfg ext) (baseEnv : Env) (retTy : CTy)
    (k : ContPost) (s1 : SymState) (iv : Int) (body : AnnStmt) :
    Option AnnStmt → Prop
  | none => Sem.findSwitchTarget iv body.erase = none ∧ k.normal s1
  | some tgt =>
    Sem.findSwitchTarget iv body.erase = some tgt.erase ∧
    vcStmt prog cfg specs baseEnv retTy { k with onBreak := k.normal } s1 tgt

theorem vcStmt_switchStmt_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {scrut : CExpr} {body : AnnStmt} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.switchStmt scrut body) =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] scrut fun v _ s1 _ _ =>
        ∃ k_int iv, Sem.valAsInt? v = some (k_int, iv) ∧
          vcSwitchCont prog cfg specs baseEnv retTy k s1 iv body (AnnStmt.findSwitchAnnTarget iv body) := by
  conv => lhs; unfold vcStmt
  congr 1; funext v _ s1 _ _
  apply propext
  apply exists_congr; intro k_int
  apply exists_congr; intro iv
  apply and_congr_right; intro _
  split
  · rename_i hnone; (conv => rhs; rw [hnone]); rfl
  · rename_i tgt hsome; (conv => rhs; rw [hsome]); rfl

theorem vcStmt_caseStmt_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {v : Int} {body : AnnStmt} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.caseStmt v body) =
      vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } body := by
  conv => lhs; unfold vcStmt

theorem vcStmt_defaultStmt_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {body : AnnStmt} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.defaultStmt body) =
      vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } body := by
  conv => lhs; unfold vcStmt

theorem vcStmt_breakStmt_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } .breakStmt =
      k.onBreak { regs := r, mem := m, os := os } := by
  conv => lhs; unfold vcStmt

theorem vcStmt_continueStmt_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } .continueStmt =
      k.onContinue { regs := r, mem := m, os := os } := by
  conv => lhs; unfold vcStmt

theorem vcStmt_returnStmt_none_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.returnStmt none) =
      (retTy.isVoid = true ∧ k.onReturn .void m os) := by
  conv => lhs; unfold vcStmt

theorem vcStmt_returnStmt_some_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {e : CExpr} :
    vcStmt prog cfg specs baseEnv retTy k { regs := r, mem := m, os := os } (.returnStmt (some e)) =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } [] [] e fun rv _ s1 _ _ =>
        if retTy.isVoid then k.onReturn .void s1.mem s1.os
        else vcCast s1.mem retTy rv fun cv _ => k.onReturn cv s1.mem s1.os := by
  conv => lhs; unfold vcStmt

theorem vcExprR_paren_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {e : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.paren e) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh e K := by
  conv => lhs; unfold vcExprR

theorem vcExprR_lit_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {val : Int} {k : IntKind} {suf : LitSuffix} {rad : LitRadix} {sym? : Option String} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.lit val k suf rad sym?) K =
      K (Sem.ofIntCast k val) (.int k) { regs := r, mem := m, os := os } mv mh := by
  conv => lhs; unfold vcExprR

theorem vcExprR_sizeOfTy_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {ty : CTy} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.sizeOfTy ty) K =
      K (.int .u64 (BitVec.ofNat IntKind.u64.bits (sizeofTy prog.tags ty))) (.int .u64)
        { regs := r, mem := m, os := os } mv mh := by
  conv => lhs; unfold vcExprR

def vcVarCont (prog : Prog) (baseEnv : Env) (r : RegEnv) (m : Mem) (os : OSState)
    (mv : List String) (mh : List (BlockId × Int64 × Nat)) (x : String)
    (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) :
    Option (Val × CTy) → Prop
  | some (v, ty) =>
    isScalarPlaceTy ty ∧ x ∉ mv ∧ v ≠ .undef ∧
    K v ty.decay { regs := r, mem := m, os := os } mv mh
  | none =>
    match baseEnv.lookup x with
    | some (b, ty) => vcReadHeapPlace prog { regs := r, mem := m, os := os } mv mh b 0 ty K
    | none =>
      match Sem.enumConst? prog.tags x with
      | some ev => baseEnv.lookup x = none ∧
          K (Sem.ofIntCast .i32 ev) (.int .i32) { regs := r, mem := m, os := os } mv mh
      | none =>
        match prog.fnProtos x with
        | some (ret, ps, va) => baseEnv.lookup x = none ∧
            K (.fnPtr x) (.fnPtr ret ps va) { regs := r, mem := m, os := os } mv mh
        | none => False

theorem vcVarCont_some {prog baseEnv r m os mv mh x K v ty} :
    vcVarCont prog baseEnv r m os mv mh x K (some (v, ty)) =
      (isScalarPlaceTy ty ∧ x ∉ mv ∧ v ≠ .undef ∧
       K v ty.decay { regs := r, mem := m, os := os } mv mh) := rfl

theorem vcVarCont_none {prog baseEnv r m os mv mh x K} :
    vcVarCont prog baseEnv r m os mv mh x K none =
      (match baseEnv.lookup x with
       | some (b, ty) => vcReadHeapPlace prog { regs := r, mem := m, os := os } mv mh b 0 ty K
       | none =>
         match Sem.enumConst? prog.tags x with
         | some ev => baseEnv.lookup x = none ∧
             K (Sem.ofIntCast .i32 ev) (.int .i32) { regs := r, mem := m, os := os } mv mh
         | none =>
           match prog.fnProtos x with
           | some (ret, ps, va) => baseEnv.lookup x = none ∧
               K (.fnPtr x) (.fnPtr ret ps va) { regs := r, mem := m, os := os } mv mh
           | none => False) := rfl

theorem vcExprR_var_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {x : String} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.var x) K =
      vcVarCont prog baseEnv r m os mv mh x K (r.lookup x) := by
  conv =>
    lhs
    unfold vcExprR
    simp only [symState_regs_mk]
  cases r.lookup x <;> rfl

theorem vcExprR_unary_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {op : UnOp} {e : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.unary op e) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh e fun v _ s1 mv1 mh1 =>
        vcUnary op v fun rv rt => K rv rt s1 mv1 mh1 := by
  conv => lhs; unfold vcExprR

theorem vcExprR_cast_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {target : CTy} {e : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.cast target e) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh e fun v _ s1 mv1 mh1 =>
        vcCast s1.mem target v fun cv _ => K cv target s1 mv1 mh1 := by
  conv => lhs; unfold vcExprR

theorem vcExprR_binary_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {op : BinOp} {l rhs : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.binary op l rhs) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh l fun v1 t1 s1 mv1 mh1 =>
        vcExprR prog cfg specs baseEnv s1 mv1 mh1 rhs fun v2 t2 s2 mv2 mh2 =>
          vcBinary cfg prog.tags s2.mem op v1 t1 v2 t2 fun rv rt => K rv rt s2 mv2 mh2 := by
  conv => lhs; unfold vcExprR

theorem vcExprR_logAnd_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {l rhs : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.logAnd l rhs) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh l fun v1 _ s1 mv1 mh1 =>
        vcBranch v1
          (vcExprR prog cfg specs baseEnv s1 [] [] rhs fun v2 _ s2 mv2 mh2 =>
            vcBranch v2 (K (.int .i32 1) (.int .i32) s2 mv2 mh2) (K (.int .i32 0) (.int .i32) s2 mv2 mh2))
          (K (.int .i32 0) (.int .i32) s1 mv1 mh1) := by
  conv => lhs; unfold vcExprR

theorem vcExprR_logOr_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {l rhs : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.logOr l rhs) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh l fun v1 _ s1 mv1 mh1 =>
        vcBranch v1
          (K (.int .i32 1) (.int .i32) s1 mv1 mh1)
          (vcExprR prog cfg specs baseEnv s1 [] [] rhs fun v2 _ s2 mv2 mh2 =>
            vcBranch v2 (K (.int .i32 1) (.int .i32) s2 mv2 mh2) (K (.int .i32 0) (.int .i32) s2 mv2 mh2)) := by
  conv => lhs; unfold vcExprR

theorem vcExprR_cond_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {c t f : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.cond c t f) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh c fun vc _ s1 _ _ =>
        vcBranch vc (vcExprR prog cfg specs baseEnv s1 [] [] t K) (vcExprR prog cfg specs baseEnv s1 [] [] f K) := by
  conv => lhs; unfold vcExprR

theorem vcExprR_comma_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {l rhs : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.comma l rhs) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh l fun _ _ s1 _ _ =>
        vcExprR prog cfg specs baseEnv s1 [] [] rhs K := by
  conv => lhs; unfold vcExprR

theorem vcExprR_deref_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {e : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.deref e) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh e fun p pty s1 mv1 mh1 =>
        match pty.unqual, p with
        | .ptr el, .ptr b off => vcReadHeapPlace prog s1 mv1 mh1 b off el K
        | _, _ => False := by
  conv => lhs; unfold vcExprR
  rfl

theorem vcExprR_index_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {base idx : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.index base idx) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        vcExprR prog cfg specs baseEnv s1 mv1 mh1 idx fun iv _ s2 mv2 mh2 =>
          match pty.unqual, Sem.valAsInt? iv with
          | .ptr el, some (_, idxInt) =>
            match Sem.evalPtrAdd cfg prog.tags s2.mem p el idxInt with
            | some (.ptr b off) => vcReadHeapPlace prog s2 mv2 mh2 b off el K
            | _ => False
          | _, _ => False := by
  conv => lhs; unfold vcExprR
  rfl

theorem vcExprR_arrow_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {base : CExpr} {fld : String} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.arrow base fld) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        match pty.unqual, p with
        | .ptr sty, .ptr b off =>
          match fieldLayout? prog.tags sty fld with
          | some (foff, fty) =>
            vcReadHeapPlace prog s1 mv1 mh1 b (Int64.ofInt (off.toInt + foff)) fty K
          | none => False
        | _, _ => False := by
  conv => lhs; unfold vcExprR
  rfl

def vcIncDecVarCont (prog : Prog) (cfg : PointerConfig) (r : RegEnv) (m : Mem) (os : OSState)
    (mv : List String) (mh : List (BlockId × Int64 × Nat)) (op : IncDecOp) (x : String)
    (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) :
    Option (Val × CTy) → Prop
  | some (oldV, lty) =>
    let d : Int := match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1
    x ∉ mv ∧ oldV ≠ .undef ∧ lty.isConst = false ∧
    vcBinary cfg prog.tags m .add oldV lty (.int .i32 (BitVec.ofInt IntKind.i32.bits d)) (.int .i32) fun newV _ =>
      ValScalarTyped lty newV ∧
      vcBindVal newV fun nv =>
        let retV := match op with | .preInc | .preDec => nv | _ => oldV
        K retV lty { regs := r.set x nv lty, mem := m, os := os } (x :: mv) mh
  | none => False

theorem vcIncDecVarCont_some {prog cfg r m os mv mh op x K oldV lty} :
    vcIncDecVarCont prog cfg r m os mv mh op x K (some (oldV, lty)) =
      (let d : Int := match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1
       x ∉ mv ∧ oldV ≠ .undef ∧ lty.isConst = false ∧
       vcBinary cfg prog.tags m .add oldV lty (.int .i32 (BitVec.ofInt IntKind.i32.bits d)) (.int .i32) fun newV _ =>
         ValScalarTyped lty newV ∧
         vcBindVal newV fun nv =>
           let retV := match op with | .preInc | .preDec => nv | _ => oldV
           K retV lty { regs := r.set x nv lty, mem := m, os := os } (x :: mv) mh) := rfl

theorem vcIncDecVarCont_none {prog cfg r m os mv mh op x K} :
    vcIncDecVarCont prog cfg r m os mv mh op x K none = False := rfl

theorem vcExprR_incDec_var_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {op : IncDecOp} {x : String} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.incDec op (.var x)) K =
      vcIncDecVarCont prog cfg r m os mv mh op x K (r.lookup x) := by
  conv =>
    lhs
    unfold vcExprR
    simp only [symState_regs_mk, symState_mem_mk, symState_os_mk]
  cases r.lookup x <;> rfl

def vcAssignStepCont (prog : Prog) (cfg : PointerConfig) (op : AssignOp) (x : String)
    (mv1 : List String) (mh1 : List (BlockId × Int64 × Nat)) (s1 : SymState)
    (lty : CTy) (rval : Val) (rty : CTy)
    (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) :
    Option (Val × CTy) → Prop
  | none => False
  | some (oldV, lty1) =>
    lty1 = lty ∧
    match Sem.assignOpToBin? op with
    | none =>
      vcCast s1.mem lty rval fun cv _ =>
        ValScalarTyped lty cv ∧
        vcBindVal cv fun nv =>
          K nv lty { regs := s1.regs.set x nv lty, mem := s1.mem, os := s1.os } (x :: mv1) mh1
    | some bop =>
      oldV ≠ .undef ∧
      vcBinary cfg prog.tags s1.mem bop oldV lty rval rty fun rawV _ =>
        vcCast s1.mem lty rawV fun cv _ =>
          ValScalarTyped lty cv ∧
          vcBindVal cv fun nv =>
            K nv lty { regs := s1.regs.set x nv lty, mem := s1.mem, os := s1.os } (x :: mv1) mh1

theorem vcAssignStepCont_some {prog cfg op x mv1 mh1 s1 lty rval rty K oldV lty1} :
    vcAssignStepCont prog cfg op x mv1 mh1 s1 lty rval rty K (some (oldV, lty1)) =
      (lty1 = lty ∧
       match Sem.assignOpToBin? op with
       | none =>
         vcCast s1.mem lty rval fun cv _ =>
           ValScalarTyped lty cv ∧
           vcBindVal cv fun nv =>
             K nv lty { regs := s1.regs.set x nv lty, mem := s1.mem, os := s1.os } (x :: mv1) mh1
       | some bop =>
         oldV ≠ .undef ∧
         vcBinary cfg prog.tags s1.mem bop oldV lty rval rty fun rawV _ =>
           vcCast s1.mem lty rawV fun cv _ =>
             ValScalarTyped lty cv ∧
             vcBindVal cv fun nv =>
               K nv lty { regs := s1.regs.set x nv lty, mem := s1.mem, os := s1.os } (x :: mv1) mh1) := rfl

theorem vcAssignStepCont_none {prog cfg op x mv1 mh1 s1 lty rval rty K} :
    vcAssignStepCont prog cfg op x mv1 mh1 s1 lty rval rty K none = False := rfl

def vcAssignVarCont {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig) (specs : SpecEnv prog cfg ext)
    (baseEnv : Env) (r : RegEnv) (m : Mem) (os : OSState)
    (mv : List String) (mh : List (BlockId × Int64 × Nat)) (op : AssignOp) (x : String) (rhs : CExpr)
    (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) :
    Option (Val × CTy) → Prop
  | none => False
  | some (_, lty) =>
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh rhs fun rval rty s1 mv1 mh1 =>
      x ∉ mv1 ∧ lty.isConst = false ∧
      vcAssignStepCont prog cfg op x mv1 mh1 s1 lty rval rty K (s1.regs.lookup x)

theorem vcAssignVarCont_some {ext : ExtHandler} {prog cfg} {specs : SpecEnv prog cfg ext}
    {baseEnv r m os mv mh op x rhs K oldV0 lty} :
    vcAssignVarCont prog cfg specs baseEnv r m os mv mh op x rhs K (some (oldV0, lty)) =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh rhs fun rval rty s1 mv1 mh1 =>
        x ∉ mv1 ∧ lty.isConst = false ∧
        vcAssignStepCont prog cfg op x mv1 mh1 s1 lty rval rty K (s1.regs.lookup x) := rfl

theorem vcAssignVarCont_none {ext : ExtHandler} {prog cfg} {specs : SpecEnv prog cfg ext}
    {baseEnv r m os mv mh op x rhs K} :
    vcAssignVarCont prog cfg specs baseEnv r m os mv mh op x rhs K none = False := rfl

theorem vcExprR_assign_var_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {op : AssignOp} {x : String} {rhs : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.assign op (.var x) rhs) K =
      vcAssignVarCont prog cfg specs baseEnv r m os mv mh op x rhs K (r.lookup x) := by
  conv =>
    lhs
    unfold vcExprR
    simp only [symState_regs_mk]
  cases hl : r.lookup x with
  | none => rfl
  | some p =>
    rcases p with ⟨oldV0, lty⟩
    dsimp only [vcAssignVarCont]
    rfl

theorem vcExprR_incDec_deref_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {op : IncDecOp} {base : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.incDec op (.deref base)) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        match pty.unqual, p with
        | .ptr el, .ptr b off =>
          isNonAggRvalTy el ∧ el.isConst = false ∧ vcIncDecHeapFinish prog cfg op s1 mv1 mh1 b off el K
        | _, _ => False := by
  conv => lhs; unfold vcExprR
  rfl

theorem vcExprR_assign_deref_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {op : AssignOp} {base rhs : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.assign op (.deref base) rhs) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        match pty.unqual, p with
        | .ptr el, .ptr b off =>
          vcExprR prog cfg specs baseEnv s1 mv1 mh1 rhs fun rval rty s2 mv2 mh2 =>
            vcAssignArrowFinish prog cfg op s2 mv2 mh2 b off el rval rty K
        | _, _ => False := by
  conv => lhs; unfold vcExprR
  rfl

theorem vcExprR_assign_arrow_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {op : AssignOp} {base : CExpr} {fld : String} {rhs : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.assign op (.arrow base fld) rhs) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        match pty.unqual, p with
        | .ptr sty, .ptr b off =>
          match fieldLayout? prog.tags sty fld with
          | some (foff, fty) =>
            vcExprR prog cfg specs baseEnv s1 mv1 mh1 rhs fun rval rty s2 mv2 mh2 =>
              vcAssignArrowFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (off.toInt + foff)) fty rval rty K
          | none => False
        | _, _ => False := by
  conv => lhs; unfold vcExprR
  rfl

theorem vcExprR_call_var_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {fnName : String} {args : List CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.call (.var fnName) args) K =
      match specs fnName with
      | none => False
      | some spec =>
        spec.sym = fnName ∧
        r.lookup fnName = none ∧
        baseEnv.lookup fnName = none ∧
        Sem.enumConst? prog.tags fnName = none ∧
        prog.fnProtos fnName = some (spec.retTy, spec.paramTys, false) ∧
        vcCallArgs prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh args [] fun sArgs argVals =>
          match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
          | some coerced =>
            spec.pre sArgs.mem sArgs.os coerced ∧
            ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
              K rv spec.retTy { regs := sArgs.regs, mem := m', os := os' } [] []
          | none => False := by
  conv =>
    lhs
    unfold vcExprR
    simp only [symState_regs_mk]
  rfl

theorem vcExprR_strLit_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {str : String} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.strLit str) K =
      (str.utf8ByteSize + 1 < ptrDiffLimit ∧
       ∀ (bid : BlockId) (m1 : Mem),
         StrLitPost str m bid m1 →
         K (.ptr bid 0) (.ptr (.const_ (.int .i8))) { regs := r, mem := m1, os := os } mv mh) := by
  conv => lhs; unfold vcExprR

theorem vcExprR_addrOf_var_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {x : String} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.addrOf (.var x)) K =
      (match r.lookup x with
       | none =>
         match baseEnv.lookup x with
         | some (b, ty) => K (.ptr b 0) (.ptr ty) { regs := r, mem := m, os := os } mv mh
         | none => False
       | some _ => False) := by
  conv => lhs; unfold vcExprR; simp only [symState_regs_mk]
  rfl

theorem vcExprR_addrOf_deref_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {e : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.addrOf (.deref e)) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh e fun p pty s1 mv1 mh1 =>
        match pty.unqual, p with
        | .ptr el, .ptr b off => K (.ptr b off) (.ptr el) s1 mv1 mh1
        | _, _ => False := by
  conv =>
    lhs
    unfold vcExprR
  rfl

theorem vcExprR_addrOf_index_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {base idx : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.addrOf (.index base idx)) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        vcExprR prog cfg specs baseEnv s1 mv1 mh1 idx fun iv _ s2 mv2 mh2 =>
          match pty.unqual, Sem.valAsInt? iv with
          | .ptr el, some (_, idxInt) =>
            match Sem.evalPtrAdd cfg prog.tags s2.mem p el idxInt with
            | some (.ptr b off) => K (.ptr b off) (.ptr el) s2 mv2 mh2
            | _ => False
          | _, _ => False := by
  conv =>
    lhs
    unfold vcExprR
  rfl

theorem vcExprR_addrOf_arrow_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {base : CExpr} {fld : String} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.addrOf (.arrow base fld)) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        match pty.unqual, p with
        | .ptr sty, .ptr b off =>
          match fieldLayout? prog.tags sty fld with
          | some (foff, fty) => K (.ptr b (Int64.ofInt (off.toInt + foff))) (.ptr fty) s1 mv1 mh1
          | none => False
        | _, _ => False := by
  conv =>
    lhs
    unfold vcExprR
  rfl

theorem vcExprR_incDec_index_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {op : IncDecOp} {base idx : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.incDec op (.index base idx)) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        vcExprR prog cfg specs baseEnv s1 mv1 mh1 idx fun iv _ s2 mv2 mh2 =>
          match pty.unqual, Sem.valAsInt? iv with
          | .ptr el, some (_, idxInt) =>
            match Sem.evalPtrAdd cfg prog.tags s2.mem p el idxInt with
            | some (.ptr b off) =>
              isNonAggRvalTy el ∧ el.isConst = false ∧ vcIncDecHeapFinish prog cfg op s2 mv2 mh2 b off el K
            | _ => False
          | _, _ => False := by
  conv =>
    lhs
    unfold vcExprR
  rfl

theorem vcExprR_incDec_arrow_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {op : IncDecOp} {base : CExpr} {fld : String} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.incDec op (.arrow base fld)) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        match pty.unqual, p with
        | .ptr sty, .ptr b off =>
          match fieldLayout? prog.tags sty fld with
          | some (foff, fty) =>
            isNonAggRvalTy fty ∧ fty.isConst = false ∧
            vcIncDecHeapFinish prog cfg op s1 mv1 mh1 b (Int64.ofInt (off.toInt + foff)) fty K
          | none => False
        | _, _ => False := by
  conv =>
    lhs
    unfold vcExprR
  rfl

theorem vcExprR_assign_index_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {op : AssignOp} {base idx rhs : CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.assign op (.index base idx) rhs) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh base fun p pty s1 mv1 mh1 =>
        vcExprR prog cfg specs baseEnv s1 mv1 mh1 idx fun iv _ s2 mv2 mh2 =>
          match pty.unqual, Sem.valAsInt? iv with
          | .ptr el, some (_, idxInt) =>
            match Sem.evalPtrAdd cfg prog.tags s2.mem p el idxInt with
            | some (.ptr b off) =>
              vcExprR prog cfg specs baseEnv s2 mv2 mh2 rhs fun rval rty s3 mv3 mh3 =>
                vcAssignArrowFinish prog cfg op s3 mv3 mh3 b off el rval rty K
            | _ => False
          | _, _ => False := by
  conv =>
    lhs
    unfold vcExprR
  rfl

theorem vcExprR_call_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {fn : CExpr} {args : List CExpr} {K} (hnot : ∀ x, fn ≠ .var x) :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.call fn args) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh fn fun fv fty s1 mv1 mh1 =>
        match fv with
        | .fnPtr sym =>
          match specs sym with
          | none => False
          | some spec =>
            spec.sym = sym ∧
            fty.unqual = .fnPtr spec.retTy spec.paramTys false ∧
            vcCallArgs prog cfg specs baseEnv s1 mv1 mh1 args [] fun sArgs argVals =>
              match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
              | some coerced =>
                spec.pre sArgs.mem sArgs.os coerced ∧
                ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
                  K rv spec.retTy { sArgs with mem := m', os := os' } [] []
              | none => False
        | _ => False := by
  cases fn with
  | var x => exact False.elim (hnot x rfl)
  | _ =>
    conv =>
      lhs
      unfold vcExprR
    rfl

theorem vcExprR_call_arrow_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {base : CExpr} {fld : String} {args : List CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.call (.arrow base fld) args) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.arrow base fld) fun fv fty s1 mv1 mh1 =>
        match fv with
        | .fnPtr sym =>
          match specs sym with
          | none => False
          | some spec =>
            spec.sym = sym ∧
            fty.unqual = .fnPtr spec.retTy spec.paramTys false ∧
            vcCallArgs prog cfg specs baseEnv s1 mv1 mh1 args [] fun sArgs argVals =>
              match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
              | some coerced =>
                spec.pre sArgs.mem sArgs.os coerced ∧
                ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
                  K rv spec.retTy { sArgs with mem := m', os := os' } [] []
              | none => False
        | _ => False :=
  vcExprR_call_mk (fun _ h => by cases h)

theorem vcExprR_call_deref_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh}
    {fn : CExpr} {args : List CExpr} {K} :
    vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.call (.deref fn) args) K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (.deref fn) fun fv fty s1 mv1 mh1 =>
        match fv with
        | .fnPtr sym =>
          match specs sym with
          | none => False
          | some spec =>
            spec.sym = sym ∧
            fty.unqual = .fnPtr spec.retTy spec.paramTys false ∧
            vcCallArgs prog cfg specs baseEnv s1 mv1 mh1 args [] fun sArgs argVals =>
              match Sem.coerceCallArgs sArgs.mem spec.paramTys false argVals with
              | some coerced =>
                spec.pre sArgs.mem sArgs.os coerced ∧
                ∀ rv m' os', spec.post sArgs.mem sArgs.os coerced rv m' os' →
                  K rv spec.retTy { sArgs with mem := m', os := os' } [] []
              | none => False
        | _ => False :=
  vcExprR_call_mk (fun _ h => by cases h)

theorem vcCallArgs_nil_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh done K} :
    vcCallArgs prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh [] done K =
      K { regs := r, mem := m, os := os } done := by
  conv => lhs; unfold vcCallArgs

theorem vcCallArgs_cons_mk {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {mv mh} {arg : CExpr} {rest : List CExpr} {done K} :
    vcCallArgs prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh (arg :: rest) done K =
      vcExprR prog cfg specs baseEnv { regs := r, mem := m, os := os } mv mh arg fun v ty s1 mv1 mh1 =>
        vcCallArgs prog cfg specs baseEnv s1 mv1 mh1 rest (done ++ [(v, ty)]) K := by
  conv => lhs; unfold vcCallArgs

theorem vcSwitch_target_some {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy}
    {kn kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop}
    {s1 : SymState} {iv : Int} {body tgt : AnnStmt}
    (htgt : AnnStmt.findSwitchAnnTarget iv body = some tgt)
    (herase : Sem.findSwitchTarget iv body.erase = some tgt.erase)
    (hbody : vcStmt prog cfg specs baseEnv retTy
      { normal := kn, onBreak := kn, onContinue := kc, onReturn := kr } s1 tgt) :
    vcSwitchCont prog cfg specs baseEnv retTy
      { normal := kn, onBreak := kb, onContinue := kc, onReturn := kr } s1 iv body
      (AnnStmt.findSwitchAnnTarget iv body) := by
  rw [htgt]; exact ⟨herase, hbody⟩

theorem usualArith_u64_l (b : IntKind) : IntKind.usualArith .u64 b = .u64 := by cases b <;> rfl
theorem usualArith_u64_r (a : IntKind) : IntKind.usualArith a .u64 = .u64 := by cases a <;> rfl
theorem usualArith_i64_i64 : IntKind.usualArith .i64 .i64 = .i64 := rfl
theorem usualArith_i64_i32 : IntKind.usualArith .i64 .i32 = .i64 := rfl
theorem usualArith_i32_i64 : IntKind.usualArith .i32 .i64 = .i64 := rfl
theorem usualArith_i64_u32 : IntKind.usualArith .i64 .u32 = .i64 := rfl
theorem usualArith_u32_i64 : IntKind.usualArith .u32 .i64 = .i64 := rfl
theorem usualArith_u32_u32 : IntKind.usualArith .u32 .u32 = .u32 := rfl
theorem usualArith_u32_i32 : IntKind.usualArith .u32 .i32 = .u32 := rfl
theorem usualArith_i32_u32 : IntKind.usualArith .i32 .u32 = .u32 := rfl
theorem usualArith_i32_i32 : IntKind.usualArith .i32 .i32 = .i32 := rfl
theorem usualArith_i8_l (b : IntKind) : IntKind.usualArith .i8 b = IntKind.usualArith .i32 b := by cases b <;> rfl
theorem usualArith_i8_r (a : IntKind) : IntKind.usualArith a .i8 = IntKind.usualArith a .i32 := by cases a <;> rfl
theorem usualArith_u8_l (b : IntKind) : IntKind.usualArith .u8 b = IntKind.usualArith .i32 b := by cases b <;> rfl
theorem usualArith_u8_r (a : IntKind) : IntKind.usualArith a .u8 = IntKind.usualArith a .i32 := by cases a <;> rfl
theorem usualArith_i16_l (b : IntKind) : IntKind.usualArith .i16 b = IntKind.usualArith .i32 b := by cases b <;> rfl
theorem usualArith_i16_r (a : IntKind) : IntKind.usualArith a .i16 = IntKind.usualArith a .i32 := by cases a <;> rfl
theorem usualArith_u16_l (b : IntKind) : IntKind.usualArith .u16 b = IntKind.usualArith .i32 b := by cases b <;> rfl
theorem usualArith_u16_r (a : IntKind) : IntKind.usualArith a .u16 = IntKind.usualArith a .i32 := by cases a <;> rfl

theorem intKind?_int (k : IntKind) : CTy.intKind? (.int k) = some k := rfl
theorem intKind?_typedef (n : String) (t : CTy) : CTy.intKind? (.typedef n t) = t.intKind? := rfl
theorem intKind?_const (t : CTy) : CTy.intKind? (.const_ t) = t.intKind? := rfl
theorem intKind?_enum (tag : String) (isU : Bool) :
    CTy.intKind? (.enumTy tag isU) = some (if isU then .u32 else .i32) := rfl
theorem intKind?_ptr (t : CTy) : CTy.intKind? (.ptr t) = none := rfl
theorem intKind?_fnPtr (r : CTy) (ps : List CTy) (va : Bool) : CTy.intKind? (.fnPtr r ps va) = none := rfl
theorem intKind?_void : CTy.intKind? .void = none := rfl

theorem isVoid_void : CTy.isVoid .void = true := rfl
theorem isVoid_int (k : IntKind) : CTy.isVoid (.int k) = false := rfl
theorem isVoid_typedef (n : String) (t : CTy) : CTy.isVoid (.typedef n t) = t.isVoid := rfl
theorem isVoid_const (t : CTy) : CTy.isVoid (.const_ t) = t.isVoid := rfl
theorem isVoid_ptr (t : CTy) : CTy.isVoid (.ptr t) = false := rfl
theorem isVoid_enum (tag : String) (isU : Bool) : CTy.isVoid (.enumTy tag isU) = false := rfl
theorem isVoid_fnPtr (r : CTy) (ps : List CTy) (va : Bool) : CTy.isVoid (.fnPtr r ps va) = false := rfl

theorem isPtr_ptr (t : CTy) : CTy.isPtr (.ptr t) = true := rfl
theorem isPtr_typedef (n : String) (t : CTy) : CTy.isPtr (.typedef n t) = t.isPtr := rfl
theorem isPtr_const (t : CTy) : CTy.isPtr (.const_ t) = t.isPtr := rfl
theorem isPtr_int (k : IntKind) : CTy.isPtr (.int k) = false := rfl
theorem isPtr_enum (tag : String) (isU : Bool) : CTy.isPtr (.enumTy tag isU) = false := rfl
theorem isPtr_fnPtr (r : CTy) (ps : List CTy) (va : Bool) : CTy.isPtr (.fnPtr r ps va) = false := rfl
theorem isPtr_void : CTy.isPtr .void = false := rfl

theorem isFnCTy_fnPtr (r : CTy) (ps : List CTy) (va : Bool) : isFnCTy (.fnPtr r ps va) = true := rfl
theorem isFnCTy_typedef (n : String) (t : CTy) : isFnCTy (.typedef n t) = isFnCTy t := rfl
theorem isFnCTy_const (t : CTy) : isFnCTy (.const_ t) = isFnCTy t := rfl
theorem isFnCTy_ptr (t : CTy) : isFnCTy (.ptr t) = false := rfl
theorem isFnCTy_int (k : IntKind) : isFnCTy (.int k) = false := rfl
theorem isFnCTy_enum (tag : String) (isU : Bool) : isFnCTy (.enumTy tag isU) = false := rfl
theorem isFnCTy_void : isFnCTy .void = false := rfl

theorem isScalarPlaceTy_int (k : IntKind) : isScalarPlaceTy (.int k) = true := rfl
theorem isScalarPlaceTy_typedef (n : String) (t : CTy) : isScalarPlaceTy (.typedef n t) = isScalarPlaceTy t := rfl
theorem isScalarPlaceTy_const (t : CTy) : isScalarPlaceTy (.const_ t) = isScalarPlaceTy t := rfl
theorem isScalarPlaceTy_ptr (t : CTy) : isScalarPlaceTy (.ptr t) = true := rfl
theorem isScalarPlaceTy_enum (tag : String) (isU : Bool) : isScalarPlaceTy (.enumTy tag isU) = true := rfl
theorem isScalarPlaceTy_fnPtr (r : CTy) (ps : List CTy) (va : Bool) :
    isScalarPlaceTy (.fnPtr r ps va) = true := rfl

end ConcreteVC

set_option maxRecDepth 2048 in
macro "vc_unfold" : tactic => `(tactic| (
  try dsimp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [
    symState_regs_mk, symState_mem_mk, symState_os_mk,
    contPost_normal_mk, contPost_onBreak_mk, contPost_onContinue_mk, contPost_onReturn_mk,
    vcDeclList_nil_mk, vcDeclList_none_mk, vcDeclList_expr_mk,
    vcStmtList_nil_mk, vcStmtList_singleton_mk, vcStmtList_cons_mk,
    vcStmt_nop_mk, vcStmt_expr_mk, vcStmt_decl_mk, vcStmt_decls_mk,
    vcStmt_block_nil_mk, vcStmt_block_cons_mk,
    vcStmt_ifStmt_none_mk, vcStmt_ifStmt_some_mk,
    vcStmt_ifJoin_none_mk, vcStmt_ifJoin_some_mk,
    vcStmt_whileLoop_mk, vcStmt_doWhileLoop_mk, vcStmt_forLoop_mk,
    vcStmt_switchStmt_mk, vcStmt_caseStmt_mk, vcStmt_defaultStmt_mk,
    vcStmt_breakStmt_mk, vcStmt_continueStmt_mk,
    vcStmt_returnStmt_none_mk, vcStmt_returnStmt_some_mk,
    vcExprR_paren_mk, vcExprR_lit_mk, vcExprR_strLit_mk, vcExprR_sizeOfTy_mk,
    vcExprR_var_mk, vcVarCont_some, vcVarCont_none,
    vcExprR_unary_mk, vcExprR_cast_mk, vcExprR_binary_mk,
    vcExprR_logAnd_mk, vcExprR_logOr_mk, vcExprR_cond_mk, vcExprR_comma_mk,
    vcExprR_deref_mk, vcExprR_index_mk, vcExprR_arrow_mk,
    vcExprR_addrOf_var_mk, vcExprR_addrOf_deref_mk, vcExprR_addrOf_index_mk, vcExprR_addrOf_arrow_mk,
    vcExprR_incDec_var_mk, vcIncDecVarCont_some, vcIncDecVarCont_none,
    vcExprR_incDec_deref_mk, vcExprR_incDec_index_mk, vcExprR_incDec_arrow_mk,
    vcExprR_assign_var_mk, vcAssignVarCont_some, vcAssignVarCont_none,
    vcAssignStepCont_some, vcAssignStepCont_none,
    vcExprR_assign_deref_mk, vcExprR_assign_index_mk, vcExprR_assign_arrow_mk,
    vcExprR_call_var_mk, vcExprR_call_arrow_mk, vcExprR_call_deref_mk,
    vcCallArgs_nil_mk, vcCallArgs_cons_mk,
    AnnStmt.ofCStmt, AnnStmt.ofCStmtList,
    vcBranch_int, vcBranch_ptr, vcBranch_null, vcBranch_fnPtr,
    vcUnary_int_mk, vcUnary_ptr_logNot, vcUnary_null_logNot, vcUnary_fnPtr_logNot,
    vcUnBody_i32, vcUnBody_u32, vcUnBody_i64, vcUnBody_u64,
    vcCast_int, vcCast_null, vcCast_ptr, vcCast_fnPtr, vcPureCast?,
    vcBinary_int_mk, vcBinaryIntCont_some, intKind_beq_eq_decide, bv_ofInt_valIntNum,
    vcArithBody_i32, vcArithBody_u32, vcArithBody_i64, vcArithBody_u64,
    vcShiftBody_i32, vcShiftBody_u32, vcShiftBody_i64, vcShiftBody_u64,
    binOp_beq_shl, binOp_beq_shr, binOp_beq_eq, binOp_beq_ne,
    vcBinary_ptr_ptr_eq, vcBinary_ptr_ptr_ne, vcBinary_ptr_null_eq, vcBinary_ptr_null_ne,
    vcBinary_null_ptr_eq, vcBinary_null_ptr_ne, vcBinary_fnPtr_null_eq, vcBinary_fnPtr_null_ne,
    vcBinary_null_null_eq, vcBinary_null_null_ne, vcBinary_ptr_add_int,
    vcBinary_ptr_ptr_lt, vcBinary_ptr_ptr_le, vcBinary_ptr_ptr_gt, vcBinary_ptr_ptr_ge,
    vcBinary_ptr_ptr_sub,
    vcBinary_ptr_zero_eq, vcBinary_ptr_zero_ne, vcBinary_null_zero_eq, vcBinary_null_zero_ne,
    vcBinary_fnPtr_zero_eq, vcBinary_fnPtr_zero_ne, bv_ofInt_zero, bv_toNat_zero,
    vcBindVal_int, vcBindVal_ptr, vcBindVal_null, vcBindVal_fnPtr,
    vcReadHeapPlace, vcAssignArrowFinish, vcIncDecHeapFinish, isNonAggRvalTy,
    isScalarPlaceTy_int, isScalarPlaceTy_typedef, isScalarPlaceTy_const,
    isScalarPlaceTy_ptr, isScalarPlaceTy_enum, isScalarPlaceTy_fnPtr,
    isFnCTy_fnPtr, isFnCTy_typedef, isFnCTy_const, isFnCTy_ptr, isFnCTy_int, isFnCTy_enum, isFnCTy_void,
    promote_i8, promote_u8, promote_i16, promote_u16, promote_i32, promote_u32, promote_i64, promote_u64,
    usualArith_u64_l, usualArith_u64_r, usualArith_i64_i64, usualArith_i64_i32, usualArith_i32_i64,
    usualArith_i64_u32, usualArith_u32_i64, usualArith_u32_u32, usualArith_u32_i32, usualArith_i32_u32,
    usualArith_i32_i32, usualArith_i8_l, usualArith_i8_r, usualArith_u8_l, usualArith_u8_r,
    usualArith_i16_l, usualArith_i16_r, usualArith_u16_l, usualArith_u16_r,
    intKind?_int, intKind?_typedef, intKind?_const, intKind?_enum, intKind?_ptr, intKind?_fnPtr, intKind?_void,
    isVoid_void, isVoid_int, isVoid_typedef, isVoid_const, isVoid_ptr, isVoid_enum, isVoid_fnPtr,
    isPtr_ptr, isPtr_typedef, isPtr_const, isPtr_int, isPtr_enum, isPtr_fnPtr, isPtr_void,
    ofIntCast_valIntNum, valIntNum, valAsInt?_eq_int, Sem.ofIntCast, Sem.assignOpToBin?, Sem.cmpOrd,
    CTy.decay, CTy.unqual, CTy.stripConst, CTy.isConst,
    IntKind.bytes, IntKind.align, IntKind.signed, IntKind.inRange,
    RegEnv.lookup_nil, RegEnv.lookup_cons, RegEnv.set_cons, regEnv_set_nil,
    string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
    Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
    Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.not_true, Bool.not_false, ↓reduceIte, beq_self_eq_true, and_true, true_and
  ]
  try simp only [
    val_int_ne_undef, val_ptr_ne_undef, val_null_ne_undef, val_fnPtr_ne_undef,
    List.length_nil, List.length_cons, List.drop_zero, List.drop_succ_cons,
    List.not_mem_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    not_false_eq_true, false_implies, true_implies, implies_true, forall_const,
    ite_one_zero_ne_zero, bv32_ne_zero_iff, bitVec_ofInt_toNat, bitVec_ofInt_toInt, bv64_ofNat_toNat, bv_toInt_zero,
    decide_true, decide_false, exists_eq',
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceMod, Int.reduceNeg,
    Int.reduceLT, Int.reduceLE,
    Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, Bool.true_eq_false,
    Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
    Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.not_true, Bool.not_false,
    ↓reduceIte, beq_self_eq_true, and_true, true_and,
    Option.map_some, Option.map_none
  ]))

macro "vc_leaf" : tactic => `(tactic|
  first | trivial | rfl | decide | omega | bv_omega | grind)

end C99.Proof.VCGen
