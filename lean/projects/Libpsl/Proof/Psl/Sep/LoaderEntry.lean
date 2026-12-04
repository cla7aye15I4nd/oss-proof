import Libpsl.Proof.Psl.Sep.LoaderExterns
import Libpsl.Proof.Psl.Sep.LookupSuffix

/-!
# Owned `psl_entry_t` Abstraction & `suffix_init` (`Libpsl.Proof.Psl.Sep.LoaderEntry`)

Provides the byte-and-field ownership abstraction for `psl_entry_t` (size 144, align 8:
`label_buf[128]` at 0..127, `label` at 128..135, `length` at 136..137, `nlabels` at 138,
`flags` at 139) and proves:
- low-level member-access and field-update lemmas on owned `psl_entry_t` blocks,
- raw `memcpy` transfer of `EntryInit`,
- conversion to `CStr`, `EntryRO`, `EntryKeyRO`, and `Libpsl.Contract.entryReadable`,
- `suffix_init_body` (`BodyValid` for `pslTU_fn_suffix_init`).
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-! ## 1. Field Layouts for `psl_entry_t` -/

theorem entryT_sizeof (tags : TypeEnv) : sizeofTy tags entryT = 144 := by
  have hs := hasSize_entryL tags
  exact hs.size

theorem entryT_alignof (tags : TypeEnv) : alignofTy tags entryT = 8 := by
  have hs := hasSize_entryL tags
  exact hs.align

theorem entryT_field_label_buf (tags : TypeEnv) :
    fieldLayout? tags entryT "label_buf" = some (0, .array (.int .i8) (some 128)) := by
  have ha0 : alignofTy tags (.array (.int .i8) (some 128)) = 1 := by
    rw [alignofTy_array, alignofTy_scalar tags (sk := .int .i8) rfl]; rfl
  simp [fieldLayout?, CTy.unqual, findStructField, ha0, memberBit, alignUp, CTy.bitWidth?]

theorem entryT_field_label (tags : TypeEnv) :
    fieldLayout? tags entryT "label" = some (128, strP) :=
  (hasLayout_entryL tags).field (f := "label") (o := 128) (ty := strP) rfl

theorem entryT_field_length (tags : TypeEnv) :
    fieldLayout? tags entryT "length" = some (136, .int .u16) :=
  (hasLayout_entryL tags).field (f := "length") (o := 136) (ty := .int .u16) rfl

theorem entryT_field_nlabels (tags : TypeEnv) :
    fieldLayout? tags entryT "nlabels" = some (138, .int .u8) :=
  (hasLayout_entryL tags).field (f := "nlabels") (o := 138) (ty := .int .u8) rfl

theorem entryT_field_flags (tags : TypeEnv) :
    fieldLayout? tags entryT "flags" = some (139, .int .u8) :=
  (hasLayout_entryL tags).field (f := "flags") (o := 139) (ty := .int .u8) rfl

/-! ## 2. Block Predicates for `psl_entry_t` -/

/-- Byte-level predicate for a raw `psl_entry_t` block (optionally with initialized `flags`). -/
structure EntryRawBlk (flags? : Option (BitVec 8)) (blk : Block) : Prop where
  size : blk.size = 144
  align : blk.baseAddr.toNat % 8 = 0
  fl : ∀ fl, flags? = some fl → blk.bytes 139 = .byte (UInt8.ofNat fl.toNat)

/-- Owned `psl_entry_t` block, not yet necessarily initialized by `suffix_init`. -/
def EntryRaw (kd : AllocKind) (b : BlockId) (flags? : Option (BitVec 8)) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = kd ∧ blk.perm = .rw ∧ EntryRawBlk flags? blk

theorem isBlock_entryRaw {kd : AllocKind} {b : BlockId} {flags? : Option (BitVec 8)} :
    IsBlock b (EntryRaw kd b flags?) := by
  rintro h ⟨blk, rfl, _⟩; exact ⟨blk, rfl⟩

theorem entryRaw_nonGlobal {kd : AllocKind} {b : BlockId} {flags? : Option (BitVec 8)}
    (hk : kd ≠ .global) : NonGlobalAtom (EntryRaw kd b flags?) := by
  rintro h ⟨blk, rfl, hkind, _⟩ b' blk' hb
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; exact hkind ▸ hk
  · simp [PMem.single, hEq] at hb

theorem slot_to_entryRaw {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {h : PMem}
    (hs : slot tags kd b entryT none h) : EntryRaw kd b none h := by
  unfold slot at hs
  obtain ⟨blk, rfl, hsz, hperm, hkind, hba, _⟩ := hs
  rw [entryT_sizeof] at hsz
  rw [entryT_alignof] at hba
  refine ⟨blk, rfl, hkind, hperm, hsz, hba, fun _ hnone => by cases hnone⟩

theorem entryRaw_to_slot {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {fl? : Option (BitVec 8)}
    {h : PMem} (he : EntryRaw kd b fl? h) : slot tags kd b entryT none h := by
  obtain ⟨blk, rfl, hkind, hperm, hsz, hba, _⟩ := he
  unfold slot
  refine ⟨blk, rfl, ?_, hperm, hkind, ?_, fun _ hnone => by cases hnone⟩
  · rw [entryT_sizeof]; exact hsz
  · rw [entryT_alignof]; exact hba

/-- An initialized `psl_entry_t` block: `label_buf` holds a NUL-terminated string of length
`len < 127`, `label`/`length`/`nlabels` are initialized (with `label == label_buf` when
`selfLabel = true`), and `flags` is initialized if `flags? = some fl`. -/
structure EntryInitBlk (tags : TypeEnv) (b : BlockId) (selfLabel : Bool)
    (flags? : Option (BitVec 8)) (blk : Block) where
  size : blk.size = 144
  align : blk.baseAddr.toNat % 8 = 0
  len : Nat
  hlen : len < 127
  nul : blk.bytes len = .byte 0
  nonnul : ∀ j, j < len → ∃ u : UInt8, blk.bytes j = .byte u ∧ u ≠ 0
  labelVal : Val
  readLabel : ∀ m, m.blocks b = some blk →
    readVal tags m b (Int64.ofInt 128) strP = some labelVal
  selfLbl : selfLabel = true → labelVal = .ptr b 0
  readLen : ∀ m, m.blocks b = some blk →
    readVal tags m b (Int64.ofInt 136) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 len))
  nl : BitVec 8
  readNl : ∀ m, m.blocks b = some blk →
    readVal tags m b (Int64.ofInt 138) (.int .u8) = some (.int .u8 nl)
  fl : ∀ fl, flags? = some fl → blk.bytes 139 = .byte (UInt8.ofNat fl.toNat)

/-- Owned initialized `psl_entry_t` block. -/
def EntryInit (tags : TypeEnv) (kd : AllocKind) (b : BlockId) (selfLabel : Bool)
    (flags? : Option (BitVec 8)) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = kd ∧ blk.perm = .rw ∧
    Nonempty (EntryInitBlk tags b selfLabel flags? blk)

/-- A heap-allocated self-consistent `psl_entry_t` (`label == label_buf`, `flags` initialized). -/
def OwnedEntry (tags : TypeEnv) (b : BlockId) : HProp := fun h =>
  ∃ fl : BitVec 8, EntryInit tags .heap b true (some fl) h

/-- A heap-allocated `psl_entry_t` freshly copied by `vector_add` (before `label = label_buf`). -/
def OwnedEntryAny (tags : TypeEnv) (b : BlockId) : HProp := fun h =>
  ∃ fl : BitVec 8, EntryInit tags .heap b false (some fl) h

theorem isBlock_entryInit {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {sl : Bool}
    {fl? : Option (BitVec 8)} : IsBlock b (EntryInit tags kd b sl fl?) := by
  rintro h ⟨blk, rfl, _⟩; exact ⟨blk, rfl⟩

theorem entryInit_nonGlobal {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {sl : Bool}
    {fl? : Option (BitVec 8)} (hk : kd ≠ .global) :
    NonGlobalAtom (EntryInit tags kd b sl fl?) := by
  rintro h ⟨blk, rfl, hkind, _⟩ b' blk' hb
  by_cases hEq : b' = b
  · subst hEq; rw [PMem.single_self] at hb; cases hb; exact hkind ▸ hk
  · simp [PMem.single, hEq] at hb

theorem ownedEntry_nonGlobal {tags : TypeEnv} {b : BlockId} :
    NonGlobalAtom (OwnedEntry tags b) := by
  rintro h ⟨_, he⟩; exact entryInit_nonGlobal (by decide) h he

theorem ownedEntryAny_nonGlobal {tags : TypeEnv} {b : BlockId} :
    NonGlobalAtom (OwnedEntryAny tags b) := by
  rintro h ⟨_, he⟩; exact entryInit_nonGlobal (by decide) h he

theorem EntryInit.toEntryRaw {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {sl : Bool}
    {fl? : Option (BitVec 8)} {h : PMem} (he : EntryInit tags kd b sl fl? h) :
    EntryRaw kd b fl? h := by
  obtain ⟨blk, rfl, hkind, hperm, ⟨hob⟩⟩ := he
  exact ⟨blk, rfl, hkind, hperm, hob.size, hob.align, hob.fl⟩

theorem EntryInit.toFalse {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {sl : Bool}
    {fl? : Option (BitVec 8)} {h : PMem} (he : EntryInit tags kd b sl fl? h) :
    EntryInit tags kd b false fl? h := by
  obtain ⟨blk, rfl, hkind, hperm, ⟨hob⟩⟩ := he
  exact ⟨blk, rfl, hkind, hperm, ⟨{ hob with selfLbl := fun hf => by cases hf }⟩⟩

theorem OwnedEntry.toHeapBlock {tags : TypeEnv} {b : BlockId} {h : PMem}
    (he : OwnedEntry tags b h) : heapBlock b 144 h := by
  obtain ⟨_, blk, rfl, hkind, hperm, ⟨hob⟩⟩ := he
  exact ⟨blk, rfl, hkind, hperm, hob.size⟩

theorem OwnedEntryAny.toHeapBlock {tags : TypeEnv} {b : BlockId} {h : PMem}
    (he : OwnedEntryAny tags b h) : heapBlock b 144 h := by
  obtain ⟨_, blk, rfl, hkind, hperm, ⟨hob⟩⟩ := he
  exact ⟨blk, rfl, hkind, hperm, hob.size⟩

/-! ## 3. Low-Level Read/Write & Byte-Preservation Helpers -/

theorem readVal_u8_of_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} {u : UInt8} (hb : m.blocks b = some blk) (hfit : o + 1 ≤ blk.size)
    (hby : blk.bytes o = .byte u) :
    readVal tags m b (Int64.ofInt (o : Int)) (.int .u8) = some (.int .u8 (BitVec.ofNat 8 u.toNat)) := by
  have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    ofInt_off_toInt (Int.natCast_nonneg o) (by omega) blk.sizeLt
  have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) 1 = true := by
    rw [inBounds_iff, hto]; exact ⟨Int.natCast_nonneg o, by omega⟩
  have hrb : m.readBytes b (Int64.ofInt (o : Int)) 1 = some [.byte u] := by
    rw [readBytes_of_bounds hb hin]
    simp [hto, hby]
  exact readVal_u8_of_readBytes (ty := .int .u8) rfl hb (by rw [hto]; omega) hrb

theorem readVal_i8_of_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} {u : UInt8} (hb : m.blocks b = some blk) (hfit : o + 1 ≤ blk.size)
    (hby : blk.bytes o = .byte u) :
    readVal tags m b (Int64.ofInt (o : Int)) (.int .i8) = some (.int .i8 (BitVec.ofNat 8 u.toNat)) := by
  have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    ofInt_off_toInt (Int.natCast_nonneg o) (by omega) blk.sizeLt
  have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) 1 = true := by
    rw [inBounds_iff, hto]; exact ⟨Int.natCast_nonneg o, by omega⟩
  have hal : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.i8.align = true :=
    isAligned_one (by rw [hto]; omega)
  have hrb : m.readBytes b (Int64.ofInt (o : Int)) IntKind.i8.bytes = some [.byte u] := by
    change m.readBytes b (Int64.ofInt (o : Int)) 1 = some [.byte u]
    rw [readBytes_of_bounds hb hin]
    simp [hto, hby]
  have hdec : Mem.decodeInt .i8 [.byte u] = some (BitVec.ofNat 8 u.toNat) := by
    simp [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits, guard, pure, Pure.pure,
      bind, Option.bind]
  unfold readVal
  simp only [CTy.intKind?, CTy.unqual, hb, hal, hrb, hdec, guard_true, bind, Option.bind,
    pure, Pure.pure]

theorem readVal_u8_of_entryFl {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {fl : BitVec 8} (hb : m.blocks b = some blk) (hsz : blk.size = 144)
    (hfl : blk.bytes 139 = .byte (UInt8.ofNat fl.toNat)) :
    readVal tags m b (Int64.ofInt 139) (.int .u8) = some (.int .u8 fl) := by
  have h := readVal_u8_of_byte (tags := tags) hb (o := 139) (by omega) hfl
  have hnat : (UInt8.ofNat fl.toNat).toNat = fl.toNat := by
    simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt fl.isLt
  rw [hnat, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h

/-- `readVal` depends only on the block's size, 8-byte base alignment, and bytes in `[o, o + sz)`. -/
theorem readVal_transfer_bytes {tags : TypeEnv} {m1 m2 : Mem} {b1 b2 : BlockId}
    {blk1 blk2 : Block} {o sz : Nat} {ty : CTy} {v : Val}
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hsz1 : blk1.size = 144) (hsz2 : blk2.size = 144)
    (hal1 : blk1.baseAddr.toNat % 8 = 0) (hal2 : blk2.baseAddr.toNat % 8 = 0)
    (hfit : o + sz ≤ 144)
    (hsty : sizeofTy tags ty = sz)
    (hkind : (∃ k, ty.unqual = .int k) ∨ (∃ inner, ty.unqual = .ptr inner))
    (hbytes : ∀ i, o ≤ i → i < o + sz → blk2.bytes i = blk1.bytes i)
    (hrd : readVal tags m1 b1 (Int64.ofInt (o : Int)) ty = some v) :
    readVal tags m2 b2 (Int64.ofInt (o : Int)) ty = some v := by
  have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    ofInt_off_toInt (Int.natCast_nonneg o) (by omega) blk1.sizeLt
  have hrb_eq : ∀ n, n ≤ sz →
      m2.readBytes b2 (Int64.ofInt (o : Int)) n = m1.readBytes b1 (Int64.ofInt (o : Int)) n := by
    intro n hn
    have hin1 : Mem.inBounds blk1 (Int64.ofInt (o : Int)) n = true := by
      rw [inBounds_iff, hto]; exact ⟨Int.natCast_nonneg o, by omega⟩
    have hin2 : Mem.inBounds blk2 (Int64.ofInt (o : Int)) n = true := by
      rw [inBounds_iff, hto]; exact ⟨Int.natCast_nonneg o, by omega⟩
    rw [readBytes_of_bounds hb1 hin1, readBytes_of_bounds hb2 hin2]
    congr 1; apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, hto, Int.toNat_natCast]
      have hin_i : i < n := by simpa using hi1
      exact hbytes (o + i) (by omega) (by omega)
  have hal_eq : ∀ a, a ∣ 8 →
      Mem.isAligned blk2 (Int64.ofInt (o : Int)) a = Mem.isAligned blk1 (Int64.ofInt (o : Int)) a := by
    intro a ⟨q, hq⟩
    have ha1 : blk1.baseAddr.toNat % a = 0 := by
      have : a ∣ blk1.baseAddr.toNat := Nat.dvd_trans ⟨q, hq⟩ (Nat.dvd_of_mod_eq_zero hal1)
      exact Nat.mod_eq_zero_of_dvd this
    have ha2 : blk2.baseAddr.toNat % a = 0 := by
      have : a ∣ blk2.baseAddr.toNat := Nat.dvd_trans ⟨q, hq⟩ (Nat.dvd_of_mod_eq_zero hal2)
      exact Nat.mod_eq_zero_of_dvd this
    simp only [Mem.isAligned, hto, Int.toNat_natCast]
    have hm1 : (blk1.baseAddr.toNat + o) % a = o % a := by rw [Nat.add_mod, ha1, Nat.zero_add, Nat.mod_mod]
    have hm2 : (blk2.baseAddr.toNat + o) % a = o % a := by rw [Nat.add_mod, ha2, Nat.zero_add, Nat.mod_mod]
    rw [hm1, hm2]
  rcases hkind with ⟨k, hu⟩ | ⟨inner, hu⟩
  · have hkb : k.bytes = sz := by
      have h1 : sizeofTy tags ty = k.bytes := by
        rw [← sizeofTy_unqual, hu]; exact sizeofTy_int tags k
      omega
    have hkd : k.align ∣ 8 := by cases k <;> decide
    have hrb := hrb_eq k.bytes (by omega)
    have hal := hal_eq k.align hkd
    rw [← readVal_unqual, hu] at hrd ⊢
    unfold readVal at hrd ⊢
    simp only [CTy.intKind?, CTy.unqual, hb1, hb2, bind, Option.bind] at hrd ⊢
    rw [hal, hrb]; exact hrd
  · have h8 : sz = 8 := by
      have h1 : sizeofTy tags ty = 8 := by
        rw [← sizeofTy_unqual, hu]; exact sizeofTy_scalar tags (sk := .ptr) rfl
      omega
    have hrb := hrb_eq 8 (by omega)
    have hal := hal_eq 8 ⟨1, rfl⟩
    rw [← readVal_unqual, hu] at hrd ⊢
    unfold readVal at hrd ⊢
    simp only [CTy.unqual, hb1, hb2, bind, Option.bind] at hrd ⊢
    rw [hal, hrb]; exact hrd

/-- Transfer `EntryInitBlk` across a raw 144-byte copy (e.g. `memcpy(elemp, elem, 144)`). -/
def EntryInitBlk.of_bytes_eq {tags : TypeEnv} {b1 b2 : BlockId} {blk1 blk2 : Block}
    {sl : Bool} {fl? : Option (BitVec 8)}
    (h1 : EntryInitBlk tags b1 sl fl? blk1)
    (hsz2 : blk2.size = 144) (hal2 : blk2.baseAddr.toNat % 8 = 0)
    (hbytes : ∀ i, i < 144 → blk2.bytes i = blk1.bytes i) :
    EntryInitBlk tags b2 false fl? blk2 := {
  size := hsz2
  align := hal2
  len := h1.len
  hlen := h1.hlen
  nul := by have hlen := h1.hlen; rw [hbytes h1.len (by omega)]; exact h1.nul
  nonnul := fun j hj => by have hlen := h1.hlen; rw [hbytes j (by omega)]; exact h1.nonnul j hj
  labelVal := h1.labelVal
  readLabel := fun m2 hm2 =>
    readVal_transfer_bytes (m1 := memOfBlock b1 blk1) (m2 := m2) (o := 128) (sz := 8)
      (memOfBlock_blocks b1 blk1) hm2 h1.size hsz2 h1.align hal2 (by omega)
      (sizeofTy_scalar tags (sk := .ptr) rfl) (.inr ⟨_, rfl⟩) (fun i _ hi => hbytes i (by omega))
      (h1.readLabel _ (memOfBlock_blocks b1 blk1))
  selfLbl := fun hf => by cases hf
  readLen := fun m2 hm2 =>
    readVal_transfer_bytes (m1 := memOfBlock b1 blk1) (m2 := m2) (o := 136) (sz := 2)
      (memOfBlock_blocks b1 blk1) hm2 h1.size hsz2 h1.align hal2 (by omega)
      (sizeofTy_scalar tags (sk := .int .u16) rfl) (.inl ⟨.u16, rfl⟩) (fun i _ hi => hbytes i (by omega))
      (h1.readLen _ (memOfBlock_blocks b1 blk1))
  nl := h1.nl
  readNl := fun m2 hm2 =>
    readVal_transfer_bytes (m1 := memOfBlock b1 blk1) (m2 := m2) (o := 138) (sz := 1)
      (memOfBlock_blocks b1 blk1) hm2 h1.size hsz2 h1.align hal2 (by omega)
      (sizeofTy_scalar tags (sk := .int .u8) rfl) (.inl ⟨.u8, rfl⟩) (fun i _ hi => hbytes i (by omega))
      (h1.readNl _ (memOfBlock_blocks b1 blk1))
  fl := fun fl hfl => by rw [hbytes 139 (by omega)]; exact h1.fl fl hfl
}

/-! ## 4. Conversions to `CStr`, `EntryRO`, `EntryKeyRO`, and `Contract.entryReadable` -/

theorem EntryInitBlk.toFStr {tags : TypeEnv} {F : PMem} {b : BlockId} {sl : Bool}
    {fl? : Option (BitVec 8)} {blk : Block}
    (hF : F b = some blk) (he : EntryInitBlk tags b sl fl? blk) :
    FStr F b 0 he.len := by
  have hlen := he.hlen
  have hsz := he.size
  refine ⟨Int.le_refl 0, blk, hF, by omega, ?_, ?_⟩
  · intro j hj; simpa [Int.toNat_zero, Nat.zero_add] using he.nonnul j hj
  · simpa [Int.toNat_zero, Nat.zero_add] using he.nul

theorem EntryInitBlk.toCStr {tags : TypeEnv} {F : PMem} {b : BlockId} {sl : Bool}
    {fl? : Option (BitVec 8)} {blk : Block}
    (hF : F b = some blk) (he : EntryInitBlk tags b sl fl? blk) :
    CStr tags F b (.int .i8) 0 he.len := by
  have hlen := he.hlen
  have hsz := he.size
  refine ⟨?_, he.toFStr hF⟩
  refine ⟨blk, hF, ?_, ?_⟩
  · rw [ByteTy.sizeof tags ⟨rfl, rfl⟩, Nat.mul_one]; simp only [Int.toNat_zero, Nat.zero_add]; omega
  · intro i hi m' b' hm'
    rw [ByteTy.sizeof tags ⟨rfl, rfl⟩, Int.ofNat_one, Int.mul_one]
    simp only [Int.toNat_zero, Nat.zero_add] at hi
    by_cases hlt : i < he.len
    · obtain ⟨u, hu, _⟩ := he.nonnul i hlt
      exact ⟨_, readVal_i8_of_byte hm' (by omega) hu⟩
    · have hiEq : i = he.len := by omega
      subst hiEq
      exact ⟨_, readVal_i8_of_byte hm' (by omega) he.nul⟩

theorem EntryInitBlk.toFBytes {tags : TypeEnv} {F : PMem} {b : BlockId} {sl : Bool}
    {fl? : Option (BitVec 8)} {blk : Block}
    (hF : F b = some blk) (he : EntryInitBlk tags b sl fl? blk) :
    FBytes F b 0 (he.len + 1) := by
  have hlen := he.hlen
  have hsz := he.size
  refine ⟨Int.le_refl 0, blk, hF, by omega, fun j hj => ?_⟩
  simp only [Int.toNat_zero, Nat.zero_add]
  by_cases hlt : j < he.len
  · obtain ⟨u, hu, _⟩ := he.nonnul j hlt; exact ⟨u, hu⟩
  · have hjEq : j = he.len := by omega
    subst hjEq; exact ⟨0, he.nul⟩

theorem EntryInitBlk.toEntryRO {tags : TypeEnv} {F : PMem} {b : BlockId} {fl : BitVec 8}
    {blk : Block} (hF : F b = some blk) (he : EntryInitBlk tags b true (some fl) blk) :
    EntryRO tags F b := by
  have hlen := he.hlen
  let evals : String → Option Val := recOf [
    ("label", .ptr b 0),
    ("length", .int .u16 (BitVec.ofNat 16 he.len)),
    ("nlabels", .int .u8 he.nl),
    ("flags", .int .u8 fl)
  ]
  have hobj : FObj tags F b entryL evals := by
    refine ⟨blk, hF, by rw [he.size]; decide, he.align, by decide, ?_⟩
    intro o f ty x hc hx m' hm'
    simp only [SLayout.cellAt, entryL, cellAtList] at hc
    split at hc
    · next ho =>
      cases hc; subst o
      simp only [evals, recOf, List.lookup, beq_self_eq_true, Option.some.injEq] at hx
      rw [← hx]
      simpa [he.selfLbl rfl] using he.readLabel m' hm'
    · split at hc
      · next ho =>
        cases hc; subst o
        have hEq : evals "length" = some (.int .u16 (BitVec.ofNat 16 he.len)) := rfl
        rw [hEq, Option.some.injEq] at hx
        rw [← hx]
        exact he.readLen m' hm'
      · split at hc
        · next ho =>
          cases hc; subst o
          have hEq : evals "nlabels" = some (.int .u8 he.nl) := rfl
          rw [hEq, Option.some.injEq] at hx
          rw [← hx]
          exact he.readNl m' hm'
        · split at hc
          · next ho =>
            cases hc; subst o
            have hEq : evals "flags" = some (.int .u8 fl) := rfl
            rw [hEq, Option.some.injEq] at hx
            rw [← hx]
            exact readVal_u8_of_entryFl hm' he.size (he.fl fl rfl)
          · cases hc
  have hfb : FBytes F b 0 (BitVec.ofNat 16 he.len).toNat := by
    have hto : (BitVec.ofNat 16 he.len).toNat = he.len := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hto]
    obtain ⟨ho, blk', hF', hsz', hby'⟩ := he.toFBytes hF
    exact ⟨ho, blk', hF', by omega, fun j hj => hby' j (by omega)⟩
  exact ⟨evals, b, 0, BitVec.ofNat 16 he.len, he.nl, fl, hobj, rfl, rfl, rfl, rfl, hfb⟩

theorem EntryInitBlk.toContractEntryReadable {tags : TypeEnv} {m : Mem} {b : BlockId} {fl : BitVec 8}
    {blk : Block} (hm : m.blocks b = some blk) (hkind : blk.kind = .heap)
    (he : EntryInitBlk tags b true (some fl) blk) :
    Libpsl.Contract.entryReadable tags m (.ptr b 0) := by
  have hlen := he.hlen
  have hsz : sizeofTy tags Libpsl.Contract.entryTy = 144 := entryT_sizeof tags
  have hal : alignofTy tags Libpsl.Contract.entryTy = 8 := entryT_alignof tags
  have hbounds : Libpsl.Contract.heapObjectBounds tags m (.ptr b 0) Libpsl.Contract.entryTy := by
    refine ⟨b, blk, rfl, hm, hkind, ?_, ?_⟩
    · rw [inBounds_iff, hsz, he.size]; simp
    · rw [isAligned_iff, hal]; exact ⟨Int.le_refl 0, by decide, by simpa using he.align⟩
  have hflLbl : fieldLayout? tags Libpsl.Contract.entryTy "label" = some (128, strP) :=
    entryT_field_label tags
  have hflLen : fieldLayout? tags Libpsl.Contract.entryTy "length" = some (136, .int .u16) :=
    entryT_field_length tags
  have hflNl : fieldLayout? tags Libpsl.Contract.entryTy "nlabels" = some (138, .int .u8) :=
    entryT_field_nlabels tags
  have hflFl : fieldLayout? tags Libpsl.Contract.entryTy "flags" = some (139, .int .u8) :=
    entryT_field_flags tags
  refine ⟨hbounds, .ptr b 0, he.len, .int .u8 he.nl, .int .u8 fl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Libpsl.Contract.field?, hflLbl, Int64.toInt_zero, Int.zero_add,
      bind, Option.bind]
    simpa [he.selfLbl rfl] using he.readLabel m hm
  · simp only [Libpsl.Contract.natField?, Libpsl.Contract.field?, hflLen,
      Int64.toInt_zero, Int.zero_add, bind, Option.bind]
    have hrl : readVal tags m b (Int64.ofInt ((136 : Nat) : Int)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 he.len)) := he.readLen m hm
    rw [hrl]
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
    exact Nat.mod_eq_of_lt (by omega)
  · refine ⟨b, 0, blk, rfl, hm, ?_, ?_⟩
    · rw [inBounds_iff, he.size]; simp; omega
    · intro i hi
      simp only [Int64.toInt_zero, Int.toNat_zero, Nat.zero_add]
      by_cases hlt : i < he.len
      · obtain ⟨u, hu, _⟩ := he.nonnul i hlt; rw [hu]; simp
      · have hiEq : i = he.len := by omega
        subst hiEq; rw [he.nul]; simp
  · simp only [Libpsl.Contract.field?, hflNl, Int64.toInt_zero, Int.zero_add,
      bind, Option.bind]
    exact he.readNl m hm
  · simp only [Libpsl.Contract.field?, hflFl, Int64.toInt_zero, Int.zero_add,
      bind, Option.bind]
    exact readVal_u8_of_entryFl hm he.size (he.fl fl rfl)

/-! ## 5. Low-Level Stepping Lemmas on Owned `psl_entry_t` Blocks -/

private theorem writeBytes_preserves_other {blk blk' : Block} {m m' : Mem} {b : BlockId}
    {o : Nat} {bs : List MemByte}
    (hb : m.blocks b = some blk)
    (hwr : m.writeBytes b (Int64.ofInt (o : Int)) bs = some m')
    (hb' : m'.blocks b = some blk') (hfit : o ≤ blk.size) :
    blk'.size = blk.size ∧ blk'.align = blk.align ∧ blk'.perm = blk.perm ∧
    blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr ∧
    (∀ i, o ≤ i → i < o + bs.length → blk'.bytes i = bs[i - o]?.getD .undef) ∧
    (∀ i, (i < o ∨ o + bs.length ≤ i) → blk'.bytes i = blk.bytes i) := by
  have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    ofInt_off_toInt (Int.natCast_nonneg o) (Int.ofNat_le.mpr hfit) blk.sizeLt
  have htoNat : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [hto]; simp
  have heq := writeBytes_blocks_eq hb hwr
  rw [hb', Option.some.injEq] at heq
  subst heq
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hlo hhi
    dsimp only
    rw [htoNat]; simp [hlo, hhi]
  · intro i hout
    dsimp only
    rw [htoNat]
    have hnot : ¬ (o ≤ i ∧ i < o + bs.length) := by omega
    simp [hnot]

/-- Write a scalar value `v` to a field at offset `o` (type `fty`) in a `psl_entry_t` block `b`. -/
theorem writeVal_entry_field {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} {fty : CTy} {v : Val}
    (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (hsz : blk.size = 144) (hba : blk.baseAddr.toNat % 8 = 0)
    (hcases : (o = 128 ∧ fty = strP ∧ ∃ pb po, v = .ptr pb po) ∨
              (o = 136 ∧ fty = .int .u16 ∧ ∃ x : BitVec 16, v = .int .u16 x) ∨
              (o = 138 ∧ fty = .int .u8 ∧ ∃ x : BitVec 8, v = .int .u8 x) ∨
              (o = 139 ∧ fty = .int .u8 ∧ ∃ x : BitVec 8, v = .int .u8 x) ∨
              (o < 128 ∧ fty = .int .i8 ∧ ∃ x : BitVec 8, v = .int .i8 x)) :
    ∃ m' blk', writeVal m b (Int64.ofInt (o : Int)) fty v = some m' ∧
      m'.blocks b = some blk' ∧
      blk'.size = 144 ∧ blk'.align = blk.align ∧ blk'.perm = .rw ∧
      blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      (∀ m1, m1.blocks b = some blk' → readVal tags m1 b (Int64.ofInt (o : Int)) fty = some v) ∧
      (∀ i, (i < o ∨ o + sizeofTy tags fty ≤ i) → blk'.bytes i = blk.bytes i) ∧
      (∀ (x : BitVec 8), fty = .int .u8 → v = .int .u8 x → blk'.bytes o = .byte (UInt8.ofNat x.toNat)) ∧
      (∀ (x : BitVec 8), fty = .int .i8 → v = .int .i8 x → blk'.bytes o = .byte (UInt8.ofNat x.toNat)) := by
  have hto : ∀ k : Nat, k ≤ 144 → (Int64.ofInt (k : Int)).toInt = (k : Int) := fun k hk =>
    ofInt_off_toInt (Int.natCast_nonneg k) (by omega) blk.sizeLt
  rcases hcases with ⟨rfl, rfl, pb, po, rfl⟩ | ⟨rfl, rfl, x, rfl⟩ |
      ⟨rfl, rfl, x, rfl⟩ | ⟨rfl, rfl, x, rfl⟩ | ⟨ho, rfl, x, rfl⟩
  · -- `label` at 128, `strP` (8 bytes)
    have hto128 : (Int64.ofInt 128).toInt = 128 := by decide
    have hal : Mem.isAligned blk (Int64.ofInt 128) 8 = true := by
      rw [isAligned_iff, hto128]; exact ⟨by omega, by decide, by change (blk.baseAddr.toNat + 128) % 8 = 0; omega⟩
    have hencLen : (Mem.encodePtr pb po).length = 8 := by simp [Mem.encodePtr]
    have hin : Mem.inBounds blk (Int64.ofInt 128) 8 = true := by
      rw [inBounds_iff, hto128, hsz]; exact ⟨by omega, by decide⟩
    have hwb : ∃ m', m.writeBytes b (Int64.ofInt 128) (Mem.encodePtr pb po) = some m' := by
      unfold Mem.writeBytes; split
      · next h => rw [h] at hb; cases hb
      · next blk0 h => rw [hb] at h; cases h; simp only [hperm, hencLen, hin, beq_self_eq_true, Bool.and_true, ↓reduceIte, Option.some.injEq, exists_eq']
    obtain ⟨m', hwr⟩ := hwb
    have hwv : writeVal m b (Int64.ofInt 128) strP (.ptr pb po) = some m' := by
      unfold writeVal
      simp only [CTy.unqual, CTy.isConst, Bool.not_false, hb, hal, guard_true, pointerValueBytes, bind, Option.bind, hwr]
    have hb' := writeBytes_blocks_eq hb hwr
    obtain ⟨blk', hbm'⟩ : ∃ blk', m'.blocks b = some blk' := ⟨_, hb'⟩
    obtain ⟨hsz', hal', hp', hk', hba', hinB, houtB⟩ :=
      writeBytes_preserves_other hb hwr hbm' (o := 128) (by omega)
    refine ⟨m', blk', hwv, hbm', hsz ▸ hsz', hal', hperm ▸ hp', hk', hba',
      fun x hne => writeBytes_blocks_ne hwr hne, ?_, ?_, fun _ h _ => (by cases h), fun _ h _ => (by cases h)⟩
    · intro m1 hm1
      have hrb : m1.readBytes b (Int64.ofInt 128) 8 = some (Mem.encodePtr pb po) := by
        have hin' : Mem.inBounds blk' (Int64.ofInt 128) 8 = true := by
          rw [inBounds_iff, hto128, hsz', hsz]; exact ⟨by omega, by decide⟩
        rw [readBytes_of_bounds hm1 hin']
        congr 1; apply List.ext_getElem
        · simp [hencLen]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_range, hto128]
          have hi8 : i < 8 := by simpa [hencLen] using hi2
          change blk'.bytes (128 + i) = (Mem.encodePtr pb po)[i]
          rw [hinB (128 + i) (by omega) (by rw [hencLen]; omega), show 128 + i - 128 = i by omega]
          rw [List.getElem?_eq_getElem (by omega)]; rfl
      have hal'8 : Mem.isAligned blk' (Int64.ofInt 128) 8 = true := by
        rw [isAligned_iff, hto128, hba']; exact ⟨by omega, by decide, by change (blk.baseAddr.toNat + 128) % 8 = 0; omega⟩
      change m1.readBytes b (Int64.ofInt ((128 : Nat) : Int)) 8 = some (Mem.encodePtr pb po) at hrb
      change Mem.isAligned blk' (Int64.ofInt ((128 : Nat) : Int)) 8 = true at hal'8
      unfold readVal
      simp only [CTy.unqual, hm1, hal'8, hrb, decodePtr_encodePtr, guard_true, bind, Option.bind, pure, Pure.pure]
    · intro i hout
      have hsz8 : sizeofTy tags strP = 8 := sizeofTy_scalar tags (sk := .ptr) rfl
      rw [hsz8] at hout; exact houtB i (by rw [hencLen]; omega)
  · -- `length` at 136, `u16` (2 bytes)
    have hto136 : (Int64.ofInt 136).toInt = 136 := by decide
    have hal : Mem.isAligned blk (Int64.ofInt 136) IntKind.u16.align = true := by
      rw [isAligned_iff, hto136]; exact ⟨by omega, by decide, by change (blk.baseAddr.toNat + 136) % 2 = 0; omega⟩
    have hencLen : (Mem.encodeInt .u16 x).length = 2 := C99.Proof.encodeInt_length .u16 x
    have hin : Mem.inBounds blk (Int64.ofInt 136) 2 = true := by
      rw [inBounds_iff, hto136, hsz]; exact ⟨by omega, by decide⟩
    have hwb : ∃ m', m.writeBytes b (Int64.ofInt 136) (Mem.encodeInt .u16 x) = some m' := by
      unfold Mem.writeBytes; split
      · next h => rw [h] at hb; cases hb
      · next blk0 h => rw [hb] at h; cases h; simp only [hperm, hencLen, hin, beq_self_eq_true, Bool.and_true, ↓reduceIte, Option.some.injEq, exists_eq']
    obtain ⟨m', hwr⟩ := hwb
    have hwv : writeVal m b (Int64.ofInt 136) (.int .u16) (.int .u16 x) = some m' := by
      unfold writeVal
      simp only [CTy.unqual, CTy.isConst, Bool.not_false, CTy.intKind?, hb, hal, guard_true, bind, Option.bind,
        valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, hwr]
    have hb' := writeBytes_blocks_eq hb hwr
    obtain ⟨blk', hbm'⟩ : ∃ blk', m'.blocks b = some blk' := ⟨_, hb'⟩
    obtain ⟨hsz', hal', hp', hk', hba', hinB, houtB⟩ :=
      writeBytes_preserves_other hb hwr hbm' (o := 136) (by omega)
    refine ⟨m', blk', hwv, hbm', hsz ▸ hsz', hal', hperm ▸ hp', hk', hba',
      fun y hne => writeBytes_blocks_ne hwr hne, ?_, ?_, fun _ h _ => (by cases h), fun _ h _ => (by cases h)⟩
    · intro m1 hm1
      have hrb : m1.readBytes b (Int64.ofInt 136) IntKind.u16.bytes = some (Mem.encodeInt .u16 x) := by
        have hin' : Mem.inBounds blk' (Int64.ofInt 136) 2 = true := by
          rw [inBounds_iff, hto136, hsz', hsz]; exact ⟨by omega, by decide⟩
        change m1.readBytes b (Int64.ofInt 136) 2 = some (Mem.encodeInt .u16 x)
        rw [readBytes_of_bounds hm1 hin']
        congr 1; apply List.ext_getElem
        · simp [hencLen]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_range, hto136]
          have hi2' : i < 2 := by simpa [hencLen] using hi2
          change blk'.bytes (136 + i) = (Mem.encodeInt .u16 x)[i]
          rw [hinB (136 + i) (by omega) (by rw [hencLen]; omega), show 136 + i - 136 = i by omega]
          rw [List.getElem?_eq_getElem (by omega)]; rfl
      have hal'2 : Mem.isAligned blk' (Int64.ofInt 136) IntKind.u16.align = true := by
        rw [isAligned_iff, hto136, hba']; exact ⟨by omega, by decide, by change (blk.baseAddr.toNat + 136) % 2 = 0; omega⟩
      change m1.readBytes b (Int64.ofInt ((136 : Nat) : Int)) IntKind.u16.bytes = some (Mem.encodeInt .u16 x) at hrb
      change Mem.isAligned blk' (Int64.ofInt ((136 : Nat) : Int)) IntKind.u16.align = true at hal'2
      unfold readVal
      simp only [CTy.unqual, CTy.intKind?, hm1, hal'2, hrb,
        guard_true, bind, Option.bind, pure, Pure.pure]
      rw [C99.Proof.decodeInt_encodeInt .u16 x]
    · intro i hout
      have hsz2 : sizeofTy tags (.int .u16) = 2 := sizeofTy_scalar tags (sk := .int .u16) rfl
      rw [hsz2] at hout; exact houtB i (by rw [hencLen]; omega)
  · -- `nlabels` at 138, `u8` (1 byte)
    have hto138 : (Int64.ofInt 138).toInt = 138 := by decide
    have hal : Mem.isAligned blk (Int64.ofInt 138) IntKind.u8.align = true :=
      isAligned_one (by rw [hto138]; omega)
    have henc : Mem.encodeInt .u8 x = [.byte (UInt8.ofNat x.toNat)] := by
      simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range_succ, List.range_zero,
        List.nil_append, List.map_cons, List.map_nil, Nat.mul_zero, Nat.shiftRight_zero,
        Nat.mod_eq_of_lt x.isLt]
    have hin : Mem.inBounds blk (Int64.ofInt 138) 1 = true := by
      rw [inBounds_iff, hto138, hsz]; exact ⟨by omega, by decide⟩
    have hwb : ∃ m', m.writeBytes b (Int64.ofInt 138) [.byte (UInt8.ofNat x.toNat)] = some m' := by
      unfold Mem.writeBytes; split
      · next h => rw [h] at hb; cases hb
      · next blk0 h => rw [hb] at h; cases h; simp only [hperm, List.length_singleton, hin, beq_self_eq_true, Bool.and_true, ↓reduceIte, Option.some.injEq, exists_eq']
    obtain ⟨m', hwr⟩ := hwb
    have hwv : writeVal m b (Int64.ofInt 138) (.int .u8) (.int .u8 x) = some m' := by
      unfold writeVal
      simp only [CTy.unqual, CTy.isConst, Bool.not_false, CTy.intKind?, hb, hal, guard_true, bind, Option.bind,
        valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, henc, hwr]
    have hb' := writeBytes_blocks_eq hb hwr
    obtain ⟨blk', hbm'⟩ : ∃ blk', m'.blocks b = some blk' := ⟨_, hb'⟩
    obtain ⟨hsz', hal', hp', hk', hba', hinB, houtB⟩ :=
      writeBytes_preserves_other hb hwr hbm' (o := 138) (by omega)
    have hby138 : blk'.bytes 138 = .byte (UInt8.ofNat x.toNat) := by
      simpa using hinB 138 (by omega) (by simp)
    refine ⟨m', blk', hwv, hbm', hsz ▸ hsz', hal', hperm ▸ hp', hk', hba',
      fun y hne => writeBytes_blocks_ne hwr hne, ?_, ?_, ?_, fun _ h _ => (by cases h)⟩
    · intro m1 hm1
      have h := readVal_u8_of_byte (tags := tags) hm1 (o := 138) (by omega) hby138
      have hnat : (UInt8.ofNat x.toNat).toNat = x.toNat := by
        simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt
      simpa [hnat, BitVec.ofNat_toNat, BitVec.setWidth_eq] using h
    · intro i hout
      have hsz1 : sizeofTy tags (.int .u8) = 1 := sizeofTy_scalar tags (sk := .int .u8) rfl
      rw [hsz1] at hout; exact houtB i (by simpa using hout)
    · intro x' _ hv; cases hv; exact hby138
  · -- `flags` at 139, `u8` (1 byte)
    have hto139 : (Int64.ofInt 139).toInt = 139 := by decide
    have hal : Mem.isAligned blk (Int64.ofInt 139) IntKind.u8.align = true :=
      isAligned_one (by rw [hto139]; omega)
    have henc : Mem.encodeInt .u8 x = [.byte (UInt8.ofNat x.toNat)] := by
      simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range_succ, List.range_zero,
        List.nil_append, List.map_cons, List.map_nil, Nat.mul_zero, Nat.shiftRight_zero,
        Nat.mod_eq_of_lt x.isLt]
    have hin : Mem.inBounds blk (Int64.ofInt 139) 1 = true := by
      rw [inBounds_iff, hto139, hsz]; exact ⟨by omega, by decide⟩
    have hwb : ∃ m', m.writeBytes b (Int64.ofInt 139) [.byte (UInt8.ofNat x.toNat)] = some m' := by
      unfold Mem.writeBytes; split
      · next h => rw [h] at hb; cases hb
      · next blk0 h => rw [hb] at h; cases h; simp only [hperm, List.length_singleton, hin, beq_self_eq_true, Bool.and_true, ↓reduceIte, Option.some.injEq, exists_eq']
    obtain ⟨m', hwr⟩ := hwb
    have hwv : writeVal m b (Int64.ofInt 139) (.int .u8) (.int .u8 x) = some m' := by
      unfold writeVal
      simp only [CTy.unqual, CTy.isConst, Bool.not_false, CTy.intKind?, hb, hal, guard_true, bind, Option.bind,
        valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, henc, hwr]
    have hb' := writeBytes_blocks_eq hb hwr
    obtain ⟨blk', hbm'⟩ : ∃ blk', m'.blocks b = some blk' := ⟨_, hb'⟩
    obtain ⟨hsz', hal', hp', hk', hba', hinB, houtB⟩ :=
      writeBytes_preserves_other hb hwr hbm' (o := 139) (by omega)
    have hby139 : blk'.bytes 139 = .byte (UInt8.ofNat x.toNat) := by
      simpa using hinB 139 (by omega) (by simp)
    refine ⟨m', blk', hwv, hbm', hsz ▸ hsz', hal', hperm ▸ hp', hk', hba',
      fun y hne => writeBytes_blocks_ne hwr hne, ?_, ?_, ?_, fun _ h _ => (by cases h)⟩
    · intro m1 hm1
      exact readVal_u8_of_entryFl hm1 (hsz ▸ hsz') hby139
    · intro i hout
      have hsz1 : sizeofTy tags (.int .u8) = 1 := sizeofTy_scalar tags (sk := .int .u8) rfl
      rw [hsz1] at hout; exact houtB i (by simpa using hout)
    · intro x' _ hv; cases hv; exact hby139
  · -- `label_buf[o]` at `o < 128`, `i8` (1 byte)
    have htoo := hto o (by omega)
    have hal : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.i8.align = true :=
      isAligned_one (by rw [htoo]; omega)
    have henc : Mem.encodeInt .i8 x = [.byte (UInt8.ofNat x.toNat)] := by
      simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range_succ, List.range_zero,
        List.nil_append, List.map_cons, List.map_nil, Nat.mul_zero, Nat.shiftRight_zero,
        Nat.mod_eq_of_lt x.isLt]
    have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) 1 = true := by
      rw [inBounds_iff, htoo, hsz]; exact ⟨Int.natCast_nonneg o, by omega⟩
    have hwb : ∃ m', m.writeBytes b (Int64.ofInt (o : Int)) [.byte (UInt8.ofNat x.toNat)] = some m' := by
      unfold Mem.writeBytes; split
      · next h => rw [h] at hb; cases hb
      · next blk0 h => rw [hb] at h; cases h; simp only [hperm, List.length_singleton, hin, beq_self_eq_true, Bool.and_true, ↓reduceIte, Option.some.injEq, exists_eq']
    obtain ⟨m', hwr⟩ := hwb
    have hwv : writeVal m b (Int64.ofInt (o : Int)) (.int .i8) (.int .i8 x) = some m' := by
      unfold writeVal
      have hof : BitVec.ofInt 8 x.toInt = x := BitVec.ofInt_toInt
      simp only [CTy.unqual, CTy.isConst, Bool.not_false, CTy.intKind?, hb, hal, guard_true, bind, Option.bind,
        valAsInt?, IntKind.signed, ↓reduceIte, IntKind.bits, hof, henc, hwr]
    have hb' := writeBytes_blocks_eq hb hwr
    obtain ⟨blk', hbm'⟩ : ∃ blk', m'.blocks b = some blk' := ⟨_, hb'⟩
    obtain ⟨hsz', hal', hp', hk', hba', hinB, houtB⟩ :=
      writeBytes_preserves_other hb hwr hbm' (o := o) (by omega)
    have hbyo : blk'.bytes o = .byte (UInt8.ofNat x.toNat) := by
      simpa using hinB o (by omega) (by simp)
    refine ⟨m', blk', hwv, hbm', hsz ▸ hsz', hal', hperm ▸ hp', hk', hba',
      fun y hne => writeBytes_blocks_ne hwr hne, ?_, ?_, fun _ h _ => (by cases h), ?_⟩
    · intro m1 hm1
      have h := readVal_i8_of_byte (tags := tags) hm1 (o := o) (by omega) hbyo
      have hnat : (UInt8.ofNat x.toNat).toNat = x.toNat := by
        simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt
      simpa [hnat, BitVec.ofNat_toNat, BitVec.setWidth_eq] using h
    · intro i hout
      have hsz1 : sizeofTy tags (.int .i8) = 1 := sizeofTy_scalar tags (sk := .int .i8) rfl
      rw [hsz1] at hout; exact houtB i (by simpa using hout)
    · intro x' _ hv; cases hv; exact hbyo

theorem st_block_ne {m : Mem} {atoms : List HProp} {F : PMem} {i j : Nat} {A B : HProp} {bi bj : BlockId}
    (hS : St m atoms F) (hi : nth? atoms i = some A) (hj : nth? atoms j = some B)
    (hA : IsBlock bi A) (hB : IsBlock bj B) (hne : i ≠ j) : bi ≠ bj :=
  let ⟨_, hl, _⟩ := hS
  sepList_blocks_ne hl hne hi hj hA hB

theorem st_block_ne_frame {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    {bi bf : BlockId} {blk : Block}
    (hS : St m atoms F) (hi : nth? atoms i = some A) (hA : IsBlock bi A) (hF : F bf = some blk) :
    bi ≠ bf := by
  obtain ⟨_, hl, hH⟩ := hS
  obtain ⟨blk', hb⟩ := sepList_dom hl hi hA
  intro hEq; rcases hH.1 bi with h1 | h1
  · rw [hb] at h1; cases h1
  · rw [hEq, hF] at h1; cases h1

/-- Frame-preserving `St` update from an already-focused single block `(b, blk)`. -/
theorem St.of_replace_single {m m' : Mem} {atoms : List HProp} {F h2 : PMem} {i : Nat}
    {A A' : HProp} {b : BlockId} {blk blk' : Block}
    (hi : nth? atoms i = some A)
    (hrest : sepList (removeAt atoms i) h2)
    (hd : PMem.Disj (PMem.single b blk) h2)
    (hH : Holds m (PMem.union (PMem.single b blk) h2) F)
    (hother : ∀ x, x ≠ b → m'.blocks x = m.blocks x)
    (hb' : m'.blocks b = some blk')
    (hA' : A' (PMem.single b blk')) :
    St m' (replaceAt atoms i A') F := by
  have hd' : PMem.Disj (PMem.single b blk') h2 := by
    intro x
    rcases hd x with hl | hr
    · left; by_cases hEq : x = b
      · subst hEq; simp [PMem.single] at hl
      · simp [PMem.single, hEq]
    · exact .inr hr
  have hH' : Holds m' (PMem.union (PMem.single b blk') h2) F := by
    refine ⟨fun x => ?_, fun x bx hx => ?_⟩
    · rcases hH.1 x with hl | hr
      · left
        rcases PMem.union_none.mp hl with ⟨h1n, h2n⟩
        apply PMem.union_none.mpr
        refine ⟨?_, h2n⟩
        by_cases hEq : x = b
        · subst hEq; simp [PMem.single] at h1n
        · simp [PMem.single, hEq]
      · exact .inr hr
    · rcases hx with hU | hF
      · rcases PMem.union_some.mp hU with h1s | ⟨_, h2s⟩
        · by_cases hEq : x = b
          · subst hEq; rw [PMem.single_self] at h1s; cases h1s; exact hb'
          · simp [PMem.single, hEq] at h1s
        · have hne : x ≠ b := by
            intro hEq; subst x
            rcases hd b with h1n | h2n
            · simp [PMem.single] at h1n
            · rw [h2n] at h2s; cases h2s
          exact (hother x hne).trans (hH.2 x bx (.inl (PMem.union_some.mpr (.inr ⟨by
            simp [PMem.single, hne], h2s⟩))))
      · have hne : x ≠ b := by
          intro hEq; subst x
          rcases hH.1 b with hl | hr
          · have h1n := (PMem.union_none.mp hl).1
            simp [PMem.single] at h1n
          · rw [hr] at hF; cases hF
        exact (hother x hne).trans (hH.2 x bx (.inr hF))
  exact St.of_replace hi hA' hrest hd' hH'

/-- Step `p->field` in lvalue position on `.ptr b 0` (`psl_entry_t *`). -/
theorem SafeN.entry_arrow {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {f : String} {fo : Nat} {fty pty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hpty : pty.unqual = .ptr entryT)
    (hfl : fieldLayout? prog.tags entryT f = some (fo, fty))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (fo : Int)) fty) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) pty) (.arrowF .lval f :: fs)) ctx mods)
        env blks m os k) := by
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.ptr b 0) pty) (.arrowF .lval f :: fs)) =
      some (.ret (.lval b (Int64.ofInt (fo : Int)) fty) fs, m, mods) := by
    simp [stepExprPure, hpty, hfl, readPlace, Int64.toInt_zero, bind, Option.bind]
  exact SafeN.of_exprPure hstep hk

/-- Step `p->label_buf` (rvalue, decaying `char[128]` to `char *` at `.ptr b 0`). -/
theorem SafeN.entry_arrow_label_buf {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {pty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hpty : pty.unqual = .ptr entryT)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) (.ptr (.int .i8))) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) pty) (.arrowF .rval "label_buf" :: fs)) ctx mods)
        env blks m os k) := by
  have hfl := entryT_field_label_buf prog.tags
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.ptr b 0) pty) (.arrowF .rval "label_buf" :: fs)) =
      some (.ret (.rval (.ptr b 0) (.ptr (.int .i8))) fs, m, mods) := by
    simp only [stepExprPure, hpty, hfl, readPlace, CTy.unqual, CTy.decay, Int64.toInt_zero,
      Int.zero_add, bind, Option.bind, pure, Pure.pure]; rfl
  exact SafeN.of_exprPure hstep hk

/-- Step `s.field` (dot member, lvalue) on a local `psl_entry_t` lvalue `(b, 0, entryT)`. -/
theorem SafeN.entry_dot_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {f : String} {fo : Nat} {fty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hfl : fieldLayout? prog.tags entryT f = some (fo, fty))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (fo : Int)) fty) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 entryT) (.memberF .lval f :: fs)) ctx mods)
        env blks m os k) := by
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.lval b 0 entryT) (.memberF .lval f :: fs)) =
      some (.ret (.lval b (Int64.ofInt (fo : Int)) fty) fs, m, mods) := by
    simp only [stepExprPure, hfl, readPlace, Int64.toInt_zero, Int.zero_add, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure hstep hk

/-- Step `sizeof(p->label_buf)` to `128`. -/
theorem SafeN.sizeof_entry_label_buf {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {e : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hty : exprType? prog.tags env prog.fnProtos e = some (.array (.int .i8) (some 128)))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 128)) (.int .u64)) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.eval .rval (.sizeOfExpr e) fs) ctx mods) env blks m os k) := by
  have hsz : sizeofTy prog.tags (.array (.int .i8) (some 128)) = 128 := by
    rw [sizeofTy_array, sizeofTy_scalar prog.tags (sk := .int .i8) rfl]; rfl
  have hstep : stepExprPure prog cfg env m mods (.eval .rval (.sizeOfExpr e) fs) =
      some (.ret (.rval (.int .u64 (BitVec.ofNat 64 128)) (.int .u64)) fs, m, mods) := by
    simp only [stepExprPure, hty, hsz, Option.map_some]
  exact SafeN.of_exprPure hstep hk

/-- Assign `flags` on `EntryRaw kd b oldFl?`, yielding `EntryRaw kd b (some newFl)`. -/
theorem SafeN.entryRaw_assign_flags {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd : AllocKind} {b : BlockId} {oldFl? : Option (BitVec 8)}
    {v : Val} {vty : CTy} {newFl : BitVec 8}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (EntryRaw kd b oldFl?))
    (hcast : castVal m (.int .u8) v = some (.int .u8 newFl))
    (hmods : mods.conflicts b (Int64.ofInt 139) 1 = false)
    (hk : ∀ m', St m' (replaceAt atoms i (EntryRaw kd b (some newFl))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 newFl) (.int .u8)) fs) ctx
          (⟨b, Int64.ofInt 139, 1⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty)
        (.assignRhsF .eq b (Int64.ofInt 139) (.int .u8) :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨h1, h2, ⟨blk, rfl, hkind, hperm, hraw⟩, hrest, hd, hH⟩ := hS.focus hi
  have hbm : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  obtain ⟨m', blk', hwv, hbm', hsz', _, hperm', hkind', hba', hother, _, _, hby139, _⟩ :=
    writeVal_entry_field (tags := prog.tags) hbm hperm hraw.size hraw.align
      (.inr (.inr (.inr (.inl ⟨rfl, rfl, newFl, rfl⟩))))
  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  change writeVal m b (Int64.ofInt 139) (.int .u8) (.int .u8 newFl) = some m' at hwv
  have hwp : writePlace prog.tags m b (Int64.ofInt 139) (.int .u8) (.rval v vty) =
      some (.rval (.int .u8 newFl) (.int .u8), m') := by
    simp only [writePlace, CTy.unqual, hcast, hwv, bind, Option.bind, pure, Pure.pure]
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval v vty) (.assignRhsF .eq b (Int64.ofInt 139) (.int .u8) :: fs)) =
      some (.ret (.rval (.int .u8 newFl) (.int .u8)) fs, m',
        ⟨b, Int64.ofInt 139, 1⟩ :: mods) := by
    simp only [stepExprPure, assignOpToBin?, hsz1, hmods, Bool.not_false, guard_true, hwp, bind, Option.bind, pure, Pure.pure]
  have hA' : EntryRaw kd b (some newFl) (PMem.single b blk') := by
    refine ⟨blk', rfl, hkind' ▸ hkind, hperm', hsz', hba' ▸ hraw.align, fun fl hfl => ?_⟩
    cases hfl; exact hby139 _ rfl rfl
  exact SafeN.of_exprPure hstep
    (hk m' (St.of_replace_single hi hrest hd hH hother hbm' hA'))

/-- Assign `flags` on `EntryInit`, preserving all other fields and updating `flags?` to `some newFl`. -/
theorem SafeN.entryInit_assign_flags {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {kd : AllocKind} {b : BlockId} {sl : Bool} {oldFl? : Option (BitVec 8)}
    {v : Val} {vty : CTy} {newFl : BitVec 8}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (EntryInit prog.tags kd b sl oldFl?))
    (hcast : castVal m (.int .u8) v = some (.int .u8 newFl))
    (hmods : mods.conflicts b (Int64.ofInt 139) 1 = false)
    (hk : ∀ m', St m' (replaceAt atoms i (EntryInit prog.tags kd b sl (some newFl))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 newFl) (.int .u8)) fs) ctx
          (⟨b, Int64.ofInt 139, 1⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty)
        (.assignRhsF .eq b (Int64.ofInt 139) (.int .u8) :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨h1, h2, ⟨blk, rfl, hkind, hperm, ⟨hob⟩⟩, hrest, hd, hH⟩ := hS.focus hi
  have hbm : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  obtain ⟨m', blk', hwv, hbm', hsz', _, hperm', hkind', hba', hother, _, hout, hby139, _⟩ :=
    writeVal_entry_field (tags := prog.tags) hbm hperm hob.size hob.align
      (.inr (.inr (.inr (.inl ⟨rfl, rfl, newFl, rfl⟩))))
  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  change writeVal m b (Int64.ofInt 139) (.int .u8) (.int .u8 newFl) = some m' at hwv
  have hwp : writePlace prog.tags m b (Int64.ofInt 139) (.int .u8) (.rval v vty) =
      some (.rval (.int .u8 newFl) (.int .u8), m') := by
    simp only [writePlace, CTy.unqual, hcast, hwv, bind, Option.bind, pure, Pure.pure]
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval v vty) (.assignRhsF .eq b (Int64.ofInt 139) (.int .u8) :: fs)) =
      some (.ret (.rval (.int .u8 newFl) (.int .u8)) fs, m',
        ⟨b, Int64.ofInt 139, 1⟩ :: mods) := by
    simp only [stepExprPure, assignOpToBin?, hsz1, hmods, Bool.not_false, guard_true, hwp, bind, Option.bind, pure, Pure.pure]
  have hlen := hob.hlen
  have hne139 : ∀ k, k < 139 → blk'.bytes k = blk.bytes k := fun k hk =>
    hout k (.inl hk)
  have hA' : EntryInit prog.tags kd b sl (some newFl) (PMem.single b blk') := by
    refine ⟨blk', rfl, hkind' ▸ hkind, hperm', ⟨{
      size := hsz'
      align := hba' ▸ hob.align
      len := hob.len
      hlen := hlen
      nul := by rw [hne139 hob.len (by omega)]; exact hob.nul
      nonnul := fun j hj => by rw [hne139 j (by omega)]; exact hob.nonnul j hj
      labelVal := hob.labelVal
      readLabel := fun m1 hm1 =>
        readVal_transfer_bytes (m1 := memOfBlock b blk) (m2 := m1) (o := 128) (sz := 8)
          (memOfBlock_blocks b blk) hm1 hob.size hsz' hob.align (hba' ▸ hob.align) (by omega)
          (sizeofTy_scalar prog.tags (sk := .ptr) rfl) (.inr ⟨_, rfl⟩) (fun j _ hj => hne139 j (by omega))
          (hob.readLabel _ (memOfBlock_blocks b blk))
      selfLbl := hob.selfLbl
      readLen := fun m1 hm1 =>
        readVal_transfer_bytes (m1 := memOfBlock b blk) (m2 := m1) (o := 136) (sz := 2)
          (memOfBlock_blocks b blk) hm1 hob.size hsz' hob.align (hba' ▸ hob.align) (by omega)
          (sizeofTy_scalar prog.tags (sk := .int .u16) rfl) (.inl ⟨.u16, rfl⟩) (fun j _ hj => hne139 j (by omega))
          (hob.readLen _ (memOfBlock_blocks b blk))
      nl := hob.nl
      readNl := fun m1 hm1 =>
        readVal_transfer_bytes (m1 := memOfBlock b blk) (m2 := m1) (o := 138) (sz := 1)
          (memOfBlock_blocks b blk) hm1 hob.size hsz' hob.align (hba' ▸ hob.align) (by omega)
          (sizeofTy_scalar prog.tags (sk := .int .u8) rfl) (.inl ⟨.u8, rfl⟩) (fun j _ hj => hne139 j (by omega))
          (hob.readNl _ (memOfBlock_blocks b blk))
      fl := fun fl hfl => by cases hfl; exact hby139 _ rfl rfl
    }⟩⟩
  exact SafeN.of_exprPure hstep
    (hk m' (St.of_replace_single hi hrest hd hH hother hbm' hA'))

/-- Assign `e->label = e->label_buf` on `OwnedEntryAny prog.tags b`, upgrading it to `OwnedEntry`. -/
theorem SafeN.ownedEntryAny_set_label_self {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {vty : CTy}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (OwnedEntryAny prog.tags b))
    (hmods : mods.conflicts b (Int64.ofInt 128) 8 = false)
    (hk : ∀ m', St m' (replaceAt atoms i (OwnedEntry prog.tags b)) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr b 0) strP) fs) ctx
          (⟨b, Int64.ofInt 128, 8⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) vty)
        (.assignRhsF .eq b (Int64.ofInt 128) strP :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨h1, h2, ⟨fl, blk, rfl, hkind, hperm, ⟨hob⟩⟩, hrest, hd, hH⟩ := hS.focus hi
  have hbm : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  obtain ⟨m', blk', hwv, hbm', hsz', _, hperm', hkind', hba', hother, hrdL, hout, _, _⟩ :=
    writeVal_entry_field (tags := prog.tags) hbm hperm hob.size hob.align
      (.inl ⟨rfl, rfl, b, 0, rfl⟩)
  have hsz8 : sizeofTy prog.tags strP = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  change writeVal m b (Int64.ofInt 128) strP (.ptr b 0) = some m' at hwv
  have hcast : castVal m strP (.ptr b 0) = some (.ptr b 0) := by
    simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  have hwp : writePlace prog.tags m b (Int64.ofInt 128) strP (.rval (.ptr b 0) vty) =
      some (.rval (.ptr b 0) strP, m') := by
    simp only [writePlace, CTy.unqual, hcast, hwv, bind, Option.bind, pure, Pure.pure]
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.ptr b 0) vty) (.assignRhsF .eq b (Int64.ofInt 128) strP :: fs)) =
      some (.ret (.rval (.ptr b 0) strP) fs, m', ⟨b, Int64.ofInt 128, 8⟩ :: mods) := by
    simp only [stepExprPure, assignOpToBin?, hsz8, hmods, Bool.not_false, guard_true, hwp, bind, Option.bind, pure, Pure.pure]
  have hlen := hob.hlen
  have hA' : OwnedEntry prog.tags b (PMem.single b blk') := by
    refine ⟨fl, blk', rfl, hkind' ▸ hkind, hperm', ⟨{
      size := hsz'
      align := hba' ▸ hob.align
      len := hob.len
      hlen := hlen
      nul := by rw [hout hob.len (.inl (by omega))]; exact hob.nul
      nonnul := fun j hj => by rw [hout j (.inl (by omega))]; exact hob.nonnul j hj
      labelVal := .ptr b 0
      readLabel := hrdL
      selfLbl := fun _ => rfl
      readLen := fun m1 hm1 =>
        readVal_transfer_bytes (m1 := memOfBlock b blk) (m2 := m1) (o := 136) (sz := 2)
          (memOfBlock_blocks b blk) hm1 hob.size hsz' hob.align (hba' ▸ hob.align) (by omega)
          (sizeofTy_scalar prog.tags (sk := .int .u16) rfl) (.inl ⟨.u16, rfl⟩)
          (fun j hj _ => hout j (.inr (by rw [hsz8]; omega)))
          (hob.readLen _ (memOfBlock_blocks b blk))
      nl := hob.nl
      readNl := fun m1 hm1 =>
        readVal_transfer_bytes (m1 := memOfBlock b blk) (m2 := m1) (o := 138) (sz := 1)
          (memOfBlock_blocks b blk) hm1 hob.size hsz' hob.align (hba' ▸ hob.align) (by omega)
          (sizeofTy_scalar prog.tags (sk := .int .u8) rfl) (.inl ⟨.u8, rfl⟩)
          (fun j hj _ => hout j (.inr (by rw [hsz8]; omega)))
          (hob.readNl _ (memOfBlock_blocks b blk))
      fl := fun fl' hfl' => by
        rw [hout 139 (.inr (by rw [hsz8]; omega))]; exact hob.fl fl' hfl'
    }⟩⟩
  exact SafeN.of_exprPure hstep
    (hk m' (St.of_replace_single hi hrest hd hH hother hbm' hA'))

/-- Read `e->flags` (rvalue) from an `OwnedEntry` block at index `i` of `atoms`. -/
theorem SafeN.ownedEntry_arrow_flags {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {pty : CTy} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (OwnedEntry prog.tags b))
    (hpty : pty.unqual = .ptr entryT)
    (hmods : mods.conflicts b (Int64.ofInt 139) 1 = false)
    (hk : ∀ fl : BitVec 8, SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u8 fl) (.int .u8)) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) pty) (.arrowF .rval "flags" :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨_, _, ⟨fl, blk, rfl, _, _, ⟨hob⟩⟩, _, _, hH⟩ := hS.focus hi
  have hbm : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  have hfl := entryT_field_flags prog.tags
  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  have hrd := readVal_u8_of_entryFl (tags := prog.tags) hbm hob.size (hob.fl fl rfl)
  change readVal prog.tags m b (Int64.ofInt ((139 : Nat) : Int)) (.int .u8) = some (.int .u8 fl) at hrd
  change mods.conflicts b (Int64.ofInt ((139 : Nat) : Int)) 1 = false at hmods
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.ptr b 0) pty) (.arrowF .rval "flags" :: fs)) =
      some (.ret (.rval (.int .u8 fl) (.int .u8)) fs, m, mods) := by
    simp only [stepExprPure, hpty, hfl, Int64.toInt_zero, Int.zero_add, readPlace, CTy.unqual,
      CTy.decay, hsz1, hmods, Bool.not_false, guard_true, hrd, Option.map_some, bind, Option.bind, pure, Pure.pure]
  exact SafeN.of_exprPure hstep (hk fl)

private theorem replaceAt_eq_self : ∀ {α : Type} {xs : List α} {i : Nat} {a : α},
    nth? xs i = some a → replaceAt xs i a = xs
  | _, [], _, _, h => by cases h
  | _, x :: xs, 0, a, h => by cases h; rfl
  | _, x :: xs, i + 1, a, h => by rw [replaceAt, replaceAt_eq_self (xs := xs) (i := i) h]

/-- Compound bitwise-OR assign `e->flags |= v` on `OwnedEntry prog.tags b`, preserving `OwnedEntry`. -/
theorem SafeN.ownedEntry_bitor_flags {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {v : BitVec 8}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (OwnedEntry prog.tags b))
    (hmods : mods.conflicts b (Int64.ofInt 139) 1 = false)
    (hk : ∀ (fl' : BitVec 8) (m' : Mem), St m' atoms F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 fl') (.int .u8)) fs) ctx
          (⟨b, Int64.ofInt 139, 1⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u8 v) (.int .u8))
        (.assignRhsF .orEq b (Int64.ofInt 139) (.int .u8) :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨_, h2, ⟨fl, blk, rfl, hkind, hperm, ⟨hob⟩⟩, hrest, hd, hH⟩ := hS.focus hi
  have hbm : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  have hrd := readVal_u8_of_entryFl (tags := prog.tags) hbm hob.size (hob.fl fl rfl)
  let res32 : BitVec 32 := BitVec.ofInt 32 (fl.toNat ||| v.toNat)
  let newFl : BitVec 8 := BitVec.ofInt 8 res32.toInt
  have hbin : applyBinary cfg prog.tags m .bitOr (.int .u8 fl) (.int .u8) (.int .u8 v) (.int .u8) =
      some (.int .i32 res32, .int .i32) := by
    have hflLt := fl.isLt
    have hvLt := v.isLt
    have horLt : (fl.toNat ||| v.toNat) < 256 := by
      have : (BitVec.ofNat 8 fl.toNat ||| BitVec.ofNat 8 v.toNat).toNat < 256 :=
        BitVec.isLt _
      simpa [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hflLt, Nat.mod_eq_of_lt hvLt] using this
    have hv_eq : (BitVec.ofInt 32 (fl.toNat : Int) ||| BitVec.ofInt 32 (v.toNat : Int)) = res32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [res32, BitVec.toNat_or, BitVec.toNat_ofInt, Nat.reducePow]
      have h1 : ((fl.toNat : Int) % ((4294967296 : Nat) : Int)).toNat = fl.toNat := by omega
      have h2 : ((v.toNat : Int) % ((4294967296 : Nat) : Int)).toNat = v.toNat := by omega
      have h3 : (((fl.toNat ||| v.toNat : Nat) : Int) % ((4294967296 : Nat) : Int)).toNat = fl.toNat ||| v.toNat := by omega
      rw [h1, h2, h3]
    have hua : IntKind.usualArith .u8 .u8 = .i32 := rfl
    unfold applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      evalIntBinary, valAsInt?, IntKind.signed, bind, Option.bind, pure, Pure.pure]
    rw [hua]; exact congrArg (fun x => some (Val.int .i32 x, CTy.int .i32)) hv_eq
  obtain ⟨m', blk', hwv, hbm', hsz', _, hperm', hkind', hba', hother, _, hout, hby139, _⟩ :=
    writeVal_entry_field (tags := prog.tags) hbm hperm hob.size hob.align
      (.inr (.inr (.inr (.inl ⟨rfl, rfl, newFl, rfl⟩))))
  change writeVal m b (Int64.ofInt 139) (.int .u8) (.int .u8 newFl) = some m' at hwv
  have hcast : castVal m (.int .u8) (.int .i32 res32) = some (.int .u8 newFl) := by
    simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits,
      Bool.false_eq_true, ↓reduceIte, ofIntCast, newFl]
  have hwp : writePlace prog.tags m b (Int64.ofInt 139) (.int .u8) (.rval (.int .i32 res32) (.int .u8)) =
      some (.rval (.int .u8 newFl) (.int .u8), m') := by
    simp only [writePlace, CTy.unqual, hcast, hwv, bind, Option.bind, pure, Pure.pure]
  have hstep : stepExprPure prog cfg env m mods
      (.ret (.rval (.int .u8 v) (.int .u8)) (.assignRhsF .orEq b (Int64.ofInt 139) (.int .u8) :: fs)) =
      some (.ret (.rval (.int .u8 newFl) (.int .u8)) fs, m', ⟨b, Int64.ofInt 139, 1⟩ :: mods) := by
    simp only [stepExprPure, assignOpToBin?, hsz1, hmods, Bool.not_false, guard_true, hrd, hbin, hwp, bind, Option.bind, pure, Pure.pure]
  have hlen := hob.hlen
  have hne139 : ∀ k, k < 139 → blk'.bytes k = blk.bytes k := fun k hk => hout k (.inl hk)
  have hA' : OwnedEntry prog.tags b (PMem.single b blk') := by
    refine ⟨newFl, blk', rfl, hkind' ▸ hkind, hperm', ⟨{
      size := hsz'
      align := hba' ▸ hob.align
      len := hob.len
      hlen := hlen
      nul := by rw [hne139 hob.len (by omega)]; exact hob.nul
      nonnul := fun j hj => by rw [hne139 j (by omega)]; exact hob.nonnul j hj
      labelVal := hob.labelVal
      readLabel := fun m1 hm1 =>
        readVal_transfer_bytes (m1 := memOfBlock b blk) (m2 := m1) (o := 128) (sz := 8)
          (memOfBlock_blocks b blk) hm1 hob.size hsz' hob.align (hba' ▸ hob.align) (by omega)
          (sizeofTy_scalar prog.tags (sk := .ptr) rfl) (.inr ⟨_, rfl⟩) (fun j _ hj => hne139 j (by omega))
          (hob.readLabel _ (memOfBlock_blocks b blk))
      selfLbl := hob.selfLbl
      readLen := fun m1 hm1 =>
        readVal_transfer_bytes (m1 := memOfBlock b blk) (m2 := m1) (o := 136) (sz := 2)
          (memOfBlock_blocks b blk) hm1 hob.size hsz' hob.align (hba' ▸ hob.align) (by omega)
          (sizeofTy_scalar prog.tags (sk := .int .u16) rfl) (.inl ⟨.u16, rfl⟩) (fun j _ hj => hne139 j (by omega))
          (hob.readLen _ (memOfBlock_blocks b blk))
      nl := hob.nl
      readNl := fun m1 hm1 =>
        readVal_transfer_bytes (m1 := memOfBlock b blk) (m2 := m1) (o := 138) (sz := 1)
          (memOfBlock_blocks b blk) hm1 hob.size hsz' hob.align (hba' ▸ hob.align) (by omega)
          (sizeofTy_scalar prog.tags (sk := .int .u8) rfl) (.inl ⟨.u8, rfl⟩) (fun j _ hj => hne139 j (by omega))
          (hob.readNl _ (memOfBlock_blocks b blk))
      fl := fun fl' hfl' => by cases hfl'; exact hby139 _ rfl rfl
    }⟩⟩
  have hS' : St m' atoms F := by
    have hrep := St.of_replace_single hi hrest hd hH hother hbm' hA'
    rwa [replaceAt_eq_self hi] at hrep
  exact SafeN.of_exprPure hstep (hk newFl m' hS')

private theorem writeVal_slot_ptr {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {pty : CTy}
    {el : CTy} (hpty : pty.unqual = .ptr el) (hnc : pty.isConst = false)
    (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (hsz : blk.size = max 1 (sizeofTy tags pty)) (hba : blk.baseAddr.toNat % max 1 (alignofTy tags pty) = 0)
    (pb : BlockId) (po : Int64) :
    ∃ m' blk', writeVal m b 0 pty (.ptr pb po) = some m' ∧
      m'.blocks b = some blk' ∧
      blk'.size = max 1 (sizeofTy tags pty) ∧ blk'.align = blk.align ∧ blk'.perm = .rw ∧
      blk'.kind = blk.kind ∧ blk'.baseAddr.toNat % max 1 (alignofTy tags pty) = 0 ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
      (∀ m1, m1.blocks b = some blk' → readVal tags m1 b 0 pty = some (.ptr pb po)) := by
  have hsz8 : sizeofTy tags pty = 8 := by
    rw [← sizeofTy_unqual, hpty]; exact sizeofTy_scalar tags (sk := .ptr) rfl
  have hal8 : alignofTy tags pty = 8 := by
    rw [← alignofTy_unqual, hpty]; exact alignofTy_scalar tags (sk := .ptr) rfl
  have hszEq : blk.size = 8 := by rw [hsz, hsz8]; rfl
  have hba8 : blk.baseAddr.toNat % 8 = 0 := by rw [hal8] at hba; simpa using hba
  have hal : Mem.isAligned blk 0 8 = true := by
    rw [isAligned_iff]; exact ⟨Int.le_refl 0, by decide, by simpa using hba8⟩
  have hencLen : (Mem.encodePtr pb po).length = 8 := by simp [Mem.encodePtr]
  have hin : Mem.inBounds blk 0 8 = true := by
    rw [inBounds_iff, hszEq]; simp
  have hwb : ∃ m', m.writeBytes b 0 (Mem.encodePtr pb po) = some m' := by
    unfold Mem.writeBytes; split
    · next h => rw [h] at hb; cases hb
    · next blk0 h => rw [hb] at h; cases h; simp [hperm, hencLen, hin]
  obtain ⟨m', hwr⟩ := hwb
  have hwv : writeVal m b 0 pty (.ptr pb po) = some m' := by
    unfold writeVal
    simp only [hpty, hnc, Bool.not_false, hb, hal, guard_true, pointerValueBytes, bind, Option.bind, hwr]
  have hb' := writeBytes_blocks_eq hb hwr
  obtain ⟨blk', hbm'⟩ : ∃ blk', m'.blocks b = some blk' := ⟨_, hb'⟩
  obtain ⟨hsz', hal', hp', hk', hba', hinB, _⟩ :=
    writeBytes_preserves_other hb hwr hbm' (o := 0) (by omega)
  refine ⟨m', blk', hwv, hbm', hsz ▸ hsz', hal', hperm ▸ hp', hk', hba' ▸ hba,
    fun x hne => writeBytes_blocks_ne hwr hne, ?_⟩
  intro m1 hm1
  have hrb : m1.readBytes b 0 8 = some (Mem.encodePtr pb po) := by
    have hin' : Mem.inBounds blk' 0 8 = true := by
      rw [inBounds_iff, hsz', hszEq]; simp
    rw [readBytes_of_bounds hm1 hin']
    congr 1; apply List.ext_getElem
    · simp [hencLen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Int64.toInt_zero, Int.toNat_zero, Nat.zero_add]
      have hi8 : i < 8 := by simpa [hencLen] using hi2
      rw [hinB i (Nat.zero_le i) (by omega), Nat.sub_zero, List.getElem?_eq_getElem (by omega)]; rfl
  have hal'8 : Mem.isAligned blk' 0 8 = true := by
    rw [isAligned_iff, hba']; exact ⟨Int.le_refl 0, by decide, by simpa using hba8⟩
  unfold readVal
  simp only [hpty, hm1, hal'8, hrb, decodePtr_encodePtr, guard_true, bind, Option.bind, pure, Pure.pure]

/-! ## 6. `suffix_init` Specification & Body Proof -/

structure SuffixInitG where
  sb : BlockId
  skd : AllocKind
  fl? : Option (BitVec 8)
  rb : BlockId
  ro : Int
  rlen : Nat

/-- `suffix_init(suffix, rule, length)`: `suffix` is an owned `psl_entry_t` (possibly with
`flags` already set); `rule` is a frame C string of length `rlen`; `length` equals `rlen`.
On return `0`, `suffix` is an initialized `EntryInit` with `selfLabel = true` and `flags`
preserved; on return `-1`, `suffix` remains `EntryRaw` with `flags` preserved. -/
def suffixInitSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr entryT, strP, sizeT]
  retTy := .int .i32
  ghost := SuffixInitG
  pre := fun g args h =>
    (∃ len : BitVec 64, args = [.ptr g.sb 0, .ptr g.rb (Int64.ofInt g.ro), .int .u64 len] ∧
      len.toNat = g.rlen) ∧
    sepList [EntryRaw g.skd g.sb g.fl?] h
  ro := fun g _ F => FStr F g.rb g.ro g.rlen
  post := fun g _ rv h =>
    (rv = .int .i32 0 ∧ sepList [EntryInit tags g.skd g.sb true g.fl?] h) ∨
    (∃ r : BitVec 32, rv = .int .i32 r ∧ r ≠ 0 ∧ sepList [EntryRaw g.skd g.sb g.fl?] h)

/-- Loop-invariant block predicate during `suffix_init`'s copy loop at index `idx ≤ rlen < 127`. -/
private structure EntryLoopBlk (tags : TypeEnv) (b : BlockId) (rlen idx : Nat)
    (fl? : Option (BitVec 8)) (blk : Block) where
  size : blk.size = 144
  align : blk.baseAddr.toNat % 8 = 0
  nonnul : ∀ j, j < idx → ∃ u : UInt8, blk.bytes j = .byte u ∧ u ≠ 0
  readLabel : ∀ m, m.blocks b = some blk →
    readVal tags m b (Int64.ofInt 128) strP = some (.ptr b 0)
  readLen : ∀ m, m.blocks b = some blk →
    readVal tags m b (Int64.ofInt 136) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 rlen))
  nl : BitVec 8
  readNl : ∀ m, m.blocks b = some blk →
    readVal tags m b (Int64.ofInt 138) (.int .u8) = some (.int .u8 nl)
  fl : ∀ fl, fl? = some fl → blk.bytes 139 = .byte (UInt8.ofNat fl.toNat)

private def EntryLoop (tags : TypeEnv) (kd : AllocKind) (b : BlockId) (rlen idx : Nat)
    (fl? : Option (BitVec 8)) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ blk.kind = kd ∧ blk.perm = .rw ∧
    Nonempty (EntryLoopBlk tags b rlen idx fl? blk)

private def EntryLoop.toEntryInit {tags : TypeEnv} {b : BlockId}
    {rlen : Nat} {fl? : Option (BitVec 8)} {blk : Block}
    (hlen : rlen < 127) (hl : EntryLoopBlk tags b rlen rlen fl? blk)
    (hnul : blk.bytes rlen = .byte 0) :
    EntryInitBlk tags b true fl? blk := {
  size := hl.size
  align := hl.align
  len := rlen
  hlen := hlen
  nul := hnul
  nonnul := hl.nonnul
  labelVal := .ptr b 0
  readLabel := hl.readLabel
  selfLbl := fun _ => rfl
  readLen := hl.readLen
  nl := hl.nl
  readNl := hl.readNl
  fl := hl.fl
}

private structure SiLoop (rlen : Nat) where
  idx : Nat
  hidx : idx ≤ rlen

set_option maxHeartbeats 500000 in
theorem suffix_init_body {prog : Prog} {ext : ExtHandler} {G : PMem} (n : Nat) :
    BodyValid prog strictC17 ext G n "suffix_init" pslTU_fn_suffix_init
      (suffixInitSpec prog.tags) := by
  have hszArr : sizeofTy prog.tags ((CTy.int .i8).array (some 128)) = 128 := by
    rw [sizeofTy_array, sizeofTy_scalar prog.tags (sk := .int .i8) rfl]; rfl
  have halArr : alignofTy prog.tags ((CTy.int .i8).array (some 128)) = 1 := by
    rw [alignofTy_array, alignofTy_scalar prog.tags (sk := .int .i8) rfl]; rfl
  have hszPtr : sizeofTy prog.tags (CTy.int .i8).const_.ptr = 8 :=
    sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have halPtr : alignofTy prog.tags (CTy.int .i8).const_.ptr = 8 :=
    alignofTy_scalar prog.tags (sk := .ptr) rfl
  have hszU16 : sizeofTy prog.tags (.int .u16) = 2 :=
    sizeofTy_scalar prog.tags (sk := .int .u16) rfl
  have halU16 : alignofTy prog.tags (.int .u16) = 2 :=
    alignofTy_scalar prog.tags (sk := .int .u16) rfl
  have hszU8 : sizeofTy prog.tags (.int .u8) = 1 :=
    sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  have halU8 : alignofTy prog.tags (.int .u8) = 1 :=
    alignofTy_scalar prog.tags (sk := .int .u8) rfl
  c_intro
  obtain ⟨sb, skd, fl?, rb, ro, rlen⟩ := g
  obtain ⟨⟨len, rfl, hlenEq⟩, hl⟩ := hpre
  dsimp only at hlenEq
  have hstr : FStr F rb ro rlen := hro
  have hro0 : 0 ≤ ro := hstr.1
  obtain ⟨rblk, hFr, hrSz, hrNonNul, hrNul⟩ := hstr.2
  refine body_enter (atoms0 := [EntryRaw skd sb fl?]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  -- Allocate `src`, `dst` and step `suffix->label = suffix->label_buf;`
  c_steps
  rename_i mSrcA mDstA
  let bSrc : BlockId := m1.nextBlock
  let bDst : BlockId := mSrcA.nextBlock
  simp only [hszArr, halArr, halPtr, CTy.bitWidth?, Option.getD, memberBit, alignUp, CTy.decay,
    Int64.toInt_zero, Int.zero_add, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.max_self,
    Nat.zero_add]
  change SafeN _ _ _ _ (.running (.expr (.ret (.rval (.ptr sb 0) (.ptr (.int .i8)))
    (.assignRhsF .eq sb (Int64.ofInt 128) strP :: _)) _ _) _ _ _ _ _)
  -- Assign `suffix->label = .ptr sb 0` on `EntryRaw skd sb fl?`
  have hstepLbl : ∀ {mA : Mem} {atomsA : List HProp} {iA : Nat}
      {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
      {os : OSState} {kc : Cont}
      (hSA : St mA atomsA F) (hiA : nth? atomsA iA = some (EntryRaw skd sb fl?))
      (hmodsA : mods.conflicts sb (Int64.ofInt 128) 8 = false),
      (∀ mB blkB, St mB (replaceAt atomsA iA (fun h => h = PMem.single sb blkB ∧
        blkB.kind = skd ∧ blkB.perm = .rw ∧ EntryRawBlk fl? blkB ∧
        ∀ m1, m1.blocks sb = some blkB → readVal prog.tags m1 sb (Int64.ofInt 128) strP = some (.ptr sb 0))) F →
        SafeN prog strictC17 ext n
          (.running (.expr (.ret (.rval (.ptr sb 0) strP) fs) ctx
            (⟨sb, Int64.ofInt 128, 8⟩ :: mods)) env blks mB os kc)) →
      SafeN prog strictC17 ext n
        (.running (.expr (.ret (.rval (.ptr sb 0) (.ptr (.int .i8)))
          (.assignRhsF .eq sb (Int64.ofInt 128) strP :: fs)) ctx mods) env blks mA os kc) := by
    intro mA atomsA iA fs ctx mods env blks os kc hSA hiA hmodsA hkA
    obtain ⟨_, h2, ⟨blk, rfl, hkind, hperm, hraw⟩, hrest, hd, hHA⟩ := hSA.focus hiA
    have hbm : mA.blocks sb = some blk :=
      hHA.block (PMem.union_some.mpr (.inl (PMem.single_self sb blk)))
    obtain ⟨mB, blkB, hwv, hbmB, hszB, _, hpermB, hkindB, hbaB, hother, hrdL, hout, _, _⟩ :=
      writeVal_entry_field (tags := prog.tags) hbm hperm hraw.size hraw.align
        (.inl ⟨rfl, rfl, sb, 0, rfl⟩)
    have hsz8 : sizeofTy prog.tags strP = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
    change writeVal mA sb (Int64.ofInt 128) strP (.ptr sb 0) = some mB at hwv
    have hcast : castVal mA strP (.ptr sb 0) = some (.ptr sb 0) := by
      simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
    have hwp : writePlace prog.tags mA sb (Int64.ofInt 128) strP (.rval (.ptr sb 0) (.ptr (.int .i8))) =
        some (.rval (.ptr sb 0) strP, mB) := by
      simp only [writePlace, CTy.unqual, hcast, hwv, bind, Option.bind, pure, Pure.pure]
    have hstep : stepExprPure prog strictC17 env mA mods
        (.ret (.rval (.ptr sb 0) (.ptr (.int .i8)))
          (.assignRhsF .eq sb (Int64.ofInt 128) strP :: fs)) =
        some (.ret (.rval (.ptr sb 0) strP) fs, mB, ⟨sb, Int64.ofInt 128, 8⟩ :: mods) := by
      simp only [stepExprPure, assignOpToBin?, hsz8, hmodsA, Bool.not_false, guard_true, hwp,
        bind, Option.bind, pure, Pure.pure]
    have hA' : (fun h => h = PMem.single sb blkB ∧
        blkB.kind = skd ∧ blkB.perm = .rw ∧ EntryRawBlk fl? blkB ∧
        ∀ m1, m1.blocks sb = some blkB → readVal prog.tags m1 sb (Int64.ofInt 128) strP = some (.ptr sb 0))
        (PMem.single sb blkB) :=
      ⟨rfl, hkindB ▸ hkind, hpermB, ⟨hszB, hbaB ▸ hraw.align, fun fl hfl => by
        rw [hout 139 (.inr (by rw [hsz8]; omega))]; exact hraw.fl fl hfl⟩, hrdL⟩
    exact SafeN.of_exprPure hstep
      (hkA mB blkB (St.of_replace_single hiA hrest hd hHA hother hbmB hA'))
  refine hstepLbl hS (by c_nth) rfl ?_
  intro m2 blk2 hS
  c_steps
  · -- Branch: `length >= 127` → `suffix->nlabels = 0; return -1;`
    simp only [hszArr, halArr, hszPtr, halPtr, hszU16, halU16, hszU8, halU8]
    change SafeN _ _ _ _ (.running (.expr (.ret _ (.assignRhsF .eq sb (Int64.ofInt 138) (.int .u8) :: _)) _ _) _ _ _ _ _)
    obtain ⟨_, h2, ⟨rfl, hkind, hperm, hraw, _⟩, hrest, hd, hH2⟩ := hS.focus (i := 5) rfl
    have hbm : m2.blocks sb = some blk2 :=
      hH2.block (PMem.union_some.mpr (.inl (PMem.single_self sb blk2)))
    obtain ⟨m3, blk3, hwv, hbm3, hsz3, _, hperm3, hkind3, hba3, hother, _, hout, _, _⟩ :=
      writeVal_entry_field (tags := prog.tags) hbm hperm hraw.size hraw.align
        (.inr (.inr (.inl ⟨rfl, rfl, 0, rfl⟩)))
    have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
    change writeVal m2 sb (Int64.ofInt 138) (.int .u8) (.int .u8 0) = some m3 at hwv
    have hcast : castVal m2 (.int .u8) (.int .i32 (BitVec.ofInt 32 0)) = some (.int .u8 0) := by
      simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
        IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast]; rfl
    have hwp : writePlace prog.tags m2 sb (Int64.ofInt 138) (.int .u8) (.rval (.int .i32 (BitVec.ofInt 32 0)) (.int .i32)) =
        some (.rval (.int .u8 0) (.int .u8), m3) := by
      simp only [writePlace, CTy.unqual, hcast, hwv, bind, Option.bind, pure, Pure.pure]
    have hstep : ∀ env' fs', stepExprPure prog strictC17 env' m2 []
        (.ret (.rval (.int .i32 (BitVec.ofInt 32 0)) (.int .i32))
          (.assignRhsF .eq sb (Int64.ofInt 138) (.int .u8) :: fs')) =
        some (.ret (.rval (.int .u8 0) (.int .u8)) fs', m3, [⟨sb, Int64.ofInt 138, 1⟩]) := fun _ _ => by
      simp only [stepExprPure, assignOpToBin?, hsz1, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, hwp, bind, Option.bind, pure, Pure.pure]
    have hA' : EntryRaw skd sb fl? (PMem.single sb blk3) :=
      ⟨blk3, rfl, hkind3 ▸ hkind, hperm3, hsz3, hba3 ▸ hraw.align, fun fl hfl => by
        rw [hout 139 (.inr (by rw [hsz1]; omega))]; exact hraw.fl fl hfl⟩
    refine SafeN.of_exprPure (hstep _ _) ?_
    have hS : St m3 _ F := St.of_replace_single (i := 5) rfl hrest hd hH2 hother hbm3 hA'
    c_steps
    c_exit (fun _ hl => .inr ⟨BitVec.ofInt 32 (-1), rfl, by decide, hl⟩)
  · -- Branch: `length < 127`
    have hlen127 : rlen < 127 := by
      rw [hszArr] at hc; omega
    -- `suffix->length = (unsigned char)length;`
    c_steps
    simp only [hszArr, halArr, hszPtr, halPtr, hszU16, halU16]
    change SafeN _ _ _ _ (.running (.expr (.ret _ (.assignRhsF .eq sb (Int64.ofInt 136) (.int .u16) :: _)) _ _) _ _ _ _ _)
    have hlenVal : BitVec.ofInt 16 (BitVec.ofInt 8 (len.toNat : Int)).toNat = BitVec.ofNat 16 rlen := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.reducePow]
      omega
    obtain ⟨_, h2, ⟨rfl, hkind, hperm, hraw, hrdLbl2⟩, hrest, hd, hH2⟩ := hS.focus (i := 5) rfl
    have hbm2 : m2.blocks sb = some blk2 :=
      hH2.block (PMem.union_some.mpr (.inl (PMem.single_self sb blk2)))
    obtain ⟨m3, blk3, hwv3, hbm3, hsz3, _, hperm3, hkind3, hba3, hother3, hrdLen3, hout3, _, _⟩ :=
      writeVal_entry_field (tags := prog.tags) hbm2 hperm hraw.size hraw.align
        (.inr (.inl ⟨rfl, rfl, BitVec.ofNat 16 rlen, rfl⟩))
    have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_scalar prog.tags (sk := .int .u16) rfl
    change writeVal m2 sb (Int64.ofInt 136) (.int .u16) (.int .u16 (BitVec.ofNat 16 rlen)) = some m3 at hwv3
    have hcastLen : castVal m2 (.int .u16) (.int .u8 (BitVec.ofInt 8 (len.toNat : Int))) =
        some (.int .u16 (BitVec.ofNat 16 rlen)) := by
      simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
        IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast, hlenVal]
    have hwp3 : writePlace prog.tags m2 sb (Int64.ofInt 136) (.int .u16)
        (.rval (.int .u8 (BitVec.ofInt 8 (len.toNat : Int))) (.int .u8)) =
        some (.rval (.int .u16 (BitVec.ofNat 16 rlen)) (.int .u16), m3) := by
      simp only [writePlace, CTy.unqual, hcastLen, hwv3, bind, Option.bind, pure, Pure.pure]
    have hstep3 : ∀ env' fs', stepExprPure prog strictC17 env' m2 []
        (.ret (.rval (.int .u8 (BitVec.ofInt 8 (len.toNat : Int))) (.int .u8))
          (.assignRhsF .eq sb (Int64.ofInt 136) (.int .u16) :: fs')) =
        some (.ret (.rval (.int .u16 (BitVec.ofNat 16 rlen)) (.int .u16)) fs', m3,
          [⟨sb, Int64.ofInt 136, 2⟩]) := fun _ _ => by
      simp only [stepExprPure, assignOpToBin?, hsz2, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, hwp3, bind, Option.bind, pure, Pure.pure]
    have hrdLbl3 : ∀ m1, m1.blocks sb = some blk3 →
        readVal prog.tags m1 sb (Int64.ofInt 128) strP = some (.ptr sb 0) := fun m1 hm1 =>
      readVal_transfer_bytes (m1 := memOfBlock sb blk2) (m2 := m1) (o := 128) (sz := 8)
        (memOfBlock_blocks sb blk2) hm1 hraw.size hsz3 hraw.align (hba3 ▸ hraw.align) (by omega)
        (sizeofTy_scalar prog.tags (sk := .ptr) rfl) (.inr ⟨_, rfl⟩) (fun j _ hj => hout3 j (.inl (by omega)))
        (hrdLbl2 _ (memOfBlock_blocks sb blk2))
    have hraw3 : EntryRawBlk fl? blk3 :=
      ⟨hsz3, hba3 ▸ hraw.align, fun fl hfl => by
        rw [hout3 139 (.inr (by rw [hsz2]; omega))]; exact hraw.fl fl hfl⟩
    refine SafeN.of_exprPure (hstep3 _ _) ?_
    have hS : St m3 _ F := St.of_replace_single (i := 5) rfl hrest hd hH2 hother3 hbm3
      (A' := fun h => h = PMem.single sb blk3 ∧ blk3.kind = skd ∧ blk3.perm = .rw ∧
        EntryRawBlk fl? blk3 ∧
        (∀ m1, m1.blocks sb = some blk3 → readVal prog.tags m1 sb (Int64.ofInt 128) strP = some (.ptr sb 0)) ∧
        (∀ m1, m1.blocks sb = some blk3 → readVal prog.tags m1 sb (Int64.ofInt 136) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 rlen))))
      ⟨rfl, hkind3 ▸ hkind, hperm3, hraw3, hrdLbl3, hrdLen3⟩
    c_steps
    -- `suffix->nlabels = 1;`
    simp only [hszArr, halArr, hszPtr, halPtr, hszU16, halU16, hszU8, halU8]
    change SafeN _ _ _ _ (.running (.expr (.ret _ (.assignRhsF .eq sb (Int64.ofInt 138) (.int .u8) :: _)) _ _) _ _ _ _ _)
    obtain ⟨_, h2, ⟨rfl, hkind3', hperm3', hraw3', hrdLbl3', hrdLen3'⟩, hrest, hd, hH3⟩ :=
      hS.focus (i := 5) rfl
    have hbm3' : m3.blocks sb = some blk3 :=
      hH3.block (PMem.union_some.mpr (.inl (PMem.single_self sb blk3)))
    obtain ⟨m4, blk4, hwv4, hbm4, hsz4, _, hperm4, hkind4, hba4, hother4, hrdNl4, hout4, _, _⟩ :=
      writeVal_entry_field (tags := prog.tags) hbm3' hperm3' hraw3'.size hraw3'.align
        (.inr (.inr (.inl ⟨rfl, rfl, 1, rfl⟩)))
    have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
    change writeVal m3 sb (Int64.ofInt 138) (.int .u8) (.int .u8 1) = some m4 at hwv4
    have hcast1 : castVal m3 (.int .u8) (.int .i32 (BitVec.ofInt 32 1)) = some (.int .u8 1) := by
      simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
        IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast]; rfl
    have hwp4 : writePlace prog.tags m3 sb (Int64.ofInt 138) (.int .u8)
        (.rval (.int .i32 (BitVec.ofInt 32 1)) (.int .i32)) =
        some (.rval (.int .u8 1) (.int .u8), m4) := by
      simp only [writePlace, CTy.unqual, hcast1, hwv4, bind, Option.bind, pure, Pure.pure]
    have hstep4 : ∀ env' fs', stepExprPure prog strictC17 env' m3 []
        (.ret (.rval (.int .i32 (BitVec.ofInt 32 1)) (.int .i32))
          (.assignRhsF .eq sb (Int64.ofInt 138) (.int .u8) :: fs')) =
        some (.ret (.rval (.int .u8 1) (.int .u8)) fs', m4, [⟨sb, Int64.ofInt 138, 1⟩]) := fun _ _ => by
      simp only [stepExprPure, assignOpToBin?, hsz1, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, hwp4, bind, Option.bind, pure, Pure.pure]
    have hLoop0 : EntryLoop prog.tags skd sb rlen 0 fl? (PMem.single sb blk4) := by
      refine ⟨blk4, rfl, hkind4 ▸ hkind3', hperm4, ⟨{
        size := hsz4
        align := hba4 ▸ hraw3'.align
        nonnul := fun _ hj => by omega
        readLabel := fun m1 hm1 =>
          readVal_transfer_bytes (m1 := memOfBlock sb blk3) (m2 := m1) (o := 128) (sz := 8)
            (memOfBlock_blocks sb blk3) hm1 hraw3'.size hsz4 hraw3'.align (hba4 ▸ hraw3'.align) (by omega)
            (sizeofTy_scalar prog.tags (sk := .ptr) rfl) (.inr ⟨_, rfl⟩) (fun j _ hj => hout4 j (.inl (by omega)))
            (hrdLbl3' _ (memOfBlock_blocks sb blk3))
        readLen := fun m1 hm1 =>
          readVal_transfer_bytes (m1 := memOfBlock sb blk3) (m2 := m1) (o := 136) (sz := 2)
            (memOfBlock_blocks sb blk3) hm1 hraw3'.size hsz4 hraw3'.align (hba4 ▸ hraw3'.align) (by omega)
            (sizeofTy_scalar prog.tags (sk := .int .u16) rfl) (.inl ⟨.u16, rfl⟩) (fun j _ hj => hout4 j (.inl (by omega)))
            (hrdLen3' _ (memOfBlock_blocks sb blk3))
        nl := 1
        readNl := hrdNl4
        fl := fun fl hfl => by rw [hout4 139 (.inr (by rw [hsz1]; omega))]; exact hraw3'.fl fl hfl
      }⟩⟩
    refine SafeN.of_exprPure (hstep4 _ _) ?_
    have hS : St m4 _ F := St.of_replace_single (i := 5) rfl hrest hd hH3 hother4 hbm4 hLoop0
    -- Enter `for (dst = suffix->label_buf, src = rule; *src; )`
    c_steps
    simp only [hszArr, halArr] at hS ⊢
    -- Normalize `dst = .ptr sb (Int64.ofInt 0)`, `src = .ptr rb (Int64.ofInt (ro + 0))`
    have hroZero : ro + ((0 : Nat) : Int) = ro := by omega
    change St _ [slot _ _ bDst _ (some (.ptr sb (Int64.ofInt ((0 : Nat) : Int)))),
      slot _ _ bSrc _ (some (.ptr rb (Int64.ofInt ro))), _, _, _,
      EntryLoop prog.tags skd sb rlen 0 fl?] F at hS
    rw [← hroZero] at hS
    c_loop (fun (a : SiLoop rlen) =>
      [slot prog.tags .stack bDst (.ptr (.int .i8)) (some (.ptr sb (Int64.ofInt (a.idx : Int)))),
       slot prog.tags .stack bSrc strP (some (.ptr rb (Int64.ofInt (ro + (a.idx : Int))))),
       _, _, _, EntryLoop prog.tags skd sb rlen a.idx fl?])
      ⟨0, Nat.zero_le rlen⟩
    rename_i mL osL
    obtain ⟨idx, hidx⟩ := a
    dsimp only at hS
    -- Evaluate loop condition `*src`
    c_step_core
    c_steps
    -- Read `*src` from `FStr F rb ro rlen` at `ro + idx`
    have hbmR : mL.blocks rb = some rblk := hS.frame_block hFr
    by_cases hdone : idx = rlen
    · -- `*src == 0`: exit loop, execute `*dst = 0; return 0;`
      subst idx
      have hrd0 : readVal prog.tags mL rb (Int64.ofInt (ro + (rlen : Int))) (.const_ (.int .i8)) =
          some (.int .i8 0) := by
        rw [← readVal_unqual]; change readVal prog.tags mL rb (Int64.ofInt (ro + (rlen : Int))) (.int .i8) = some (.int .i8 0)
        have hby : rblk.bytes (ro.toNat + rlen) = .byte 0 := hrNul
        have heq : (ro + (rlen : Int)) = ((ro.toNat + rlen : Nat) : Int) := by omega
        rw [heq]
        exact readVal_i8_of_byte (tags := prog.tags) hbmR (o := ro.toNat + rlen) (by omega) hby
      have hstepRd : ∀ env' fs', stepExprPure prog strictC17 env' mL []
          (.ret (.rval (.ptr rb (Int64.ofInt (ro + (rlen : Int)))) strP) (.derefF .rval :: fs')) =
          some (.ret (.rval (.int .i8 0) (.int .i8)) fs', mL, []) := fun _ _ => by
        simp only [stepExprPure, CTy.unqual, readPlace, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, hrd0, CTy.decay, Option.map_some, bind, Option.bind,
          pure, Pure.pure]
      refine SafeN.of_exprPure (hstepRd _ _) ?_
      c_steps
      -- Now at `*dst = 0;` where `dst = .ptr sb (Int64.ofInt rlen)`
      obtain ⟨_, h2, ⟨blkE, rfl, hkindE, hpermE, ⟨hloopE⟩⟩, hrest, hd, hHE⟩ := hS.focus (i := 5) rfl
      have hbmE : mL.blocks sb = some blkE :=
        hHE.block (PMem.union_some.mpr (.inl (PMem.single_self sb blkE)))
      obtain ⟨mF, blkF, hwvF, hbmF, hszF, _, hpermF, hkindF, hbaF, hotherF, _, houtF, _, hbyF⟩ :=
        writeVal_entry_field (tags := prog.tags) (o := rlen) hbmE hpermE hloopE.size hloopE.align
          (.inr (.inr (.inr (.inr ⟨by omega, rfl, 0, rfl⟩))))
      have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_scalar prog.tags (sk := .int .i8) rfl
      change writeVal mL sb (Int64.ofInt (rlen : Int)) (.int .i8) (.int .i8 0) = some mF at hwvF
      have hcast0 : castVal mL (.int .i8) (.int .i32 (BitVec.ofInt 32 0)) = some (.int .i8 0) := by
        simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
          IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast]; rfl
      have hwpF : writePlace prog.tags mL sb (Int64.ofInt (rlen : Int)) (.int .i8)
          (.rval (.int .i32 (BitVec.ofInt 32 0)) (.int .i32)) =
          some (.rval (.int .i8 0) (.int .i8), mF) := by
        simp only [writePlace, CTy.unqual, hcast0, hwvF, bind, Option.bind, pure, Pure.pure]
      have hstepF : ∀ env' fs', stepExprPure prog strictC17 env' mL []
          (.ret (.rval (.int .i32 (BitVec.ofInt 32 0)) (.int .i32))
            (.assignRhsF .eq sb (Int64.ofInt (rlen : Int)) (.int .i8) :: fs')) =
          some (.ret (.rval (.int .i8 0) (.int .i8)) fs', mF, [⟨sb, Int64.ofInt (rlen : Int), 1⟩]) := fun _ _ => by
        simp only [stepExprPure, assignOpToBin?, hsz1, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, hwpF, bind, Option.bind, pure, Pure.pure]
      have hLoopF : EntryLoopBlk prog.tags sb rlen rlen fl? blkF := {
        size := hszF
        align := hbaF ▸ hloopE.align
        nonnul := fun j hj => by rw [houtF j (.inl (by omega))]; exact hloopE.nonnul j hj
        readLabel := fun m1 hm1 =>
          readVal_transfer_bytes (m1 := memOfBlock sb blkE) (m2 := m1) (o := 128) (sz := 8)
            (memOfBlock_blocks sb blkE) hm1 hloopE.size hszF hloopE.align (hbaF ▸ hloopE.align) (by omega)
            (sizeofTy_scalar prog.tags (sk := .ptr) rfl) (.inr ⟨_, rfl⟩)
            (fun j hj _ => houtF j (.inr (by rw [hsz1]; omega)))
            (hloopE.readLabel _ (memOfBlock_blocks sb blkE))
        readLen := fun m1 hm1 =>
          readVal_transfer_bytes (m1 := memOfBlock sb blkE) (m2 := m1) (o := 136) (sz := 2)
            (memOfBlock_blocks sb blkE) hm1 hloopE.size hszF hloopE.align (hbaF ▸ hloopE.align) (by omega)
            (sizeofTy_scalar prog.tags (sk := .int .u16) rfl) (.inl ⟨.u16, rfl⟩)
            (fun j hj _ => houtF j (.inr (by rw [hsz1]; omega)))
            (hloopE.readLen _ (memOfBlock_blocks sb blkE))
        nl := hloopE.nl
        readNl := fun m1 hm1 =>
          readVal_transfer_bytes (m1 := memOfBlock sb blkE) (m2 := m1) (o := 138) (sz := 1)
            (memOfBlock_blocks sb blkE) hm1 hloopE.size hszF hloopE.align (hbaF ▸ hloopE.align) (by omega)
            (sizeofTy_scalar prog.tags (sk := .int .u8) rfl) (.inl ⟨.u8, rfl⟩)
            (fun j hj _ => houtF j (.inr (by rw [hsz1]; omega)))
            (hloopE.readNl _ (memOfBlock_blocks sb blkE))
        fl := fun fl hfl => by rw [houtF 139 (.inr (by rw [hsz1]; omega))]; exact hloopE.fl fl hfl
      }
      have hInit : EntryInit prog.tags skd sb true fl? (PMem.single sb blkF) :=
        ⟨blkF, rfl, hkindF ▸ hkindE, hpermF, ⟨EntryLoop.toEntryInit hlen127 hLoopF (by simpa using hbyF 0 rfl rfl)⟩⟩
      refine SafeN.of_exprPure (hstepF _ _) ?_
      have hS : St mF _ F := St.of_replace_single (i := 5) rfl hrest hd hHE hotherF hbmF hInit
      c_steps
      c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
    · -- `idx < rlen`: `*src = u ≠ 0`
      have hidxLt : idx < rlen := by omega
      obtain ⟨u, huBy, huNe⟩ := hrNonNul idx hidxLt
      let c8 : BitVec 8 := BitVec.ofNat 8 u.toNat
      have hc8Nat : c8.toNat ≠ 0 := by
        intro hc0
        simp only [c8, BitVec.toNat_ofNat] at hc0
        have huLt := u.toBitVec.isLt
        rw [Nat.mod_eq_of_lt (by simpa using huLt)] at hc0
        exact huNe (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using hc0)))
      have hrdU : ∀ mA, mA.blocks rb = some rblk →
          readVal prog.tags mA rb (Int64.ofInt (ro + (idx : Int))) (.const_ (.int .i8)) =
            some (.int .i8 c8) := by
        intro mA hmA
        rw [← readVal_unqual]; change readVal prog.tags mA rb (Int64.ofInt (ro + (idx : Int))) (.int .i8) = some (.int .i8 c8)
        have heq : (ro + (idx : Int)) = ((ro.toNat + idx : Nat) : Int) := by omega
        rw [heq]
        exact readVal_i8_of_byte (tags := prog.tags) hmA (o := ro.toNat + idx) (by omega) huBy
      have hstepRd1 : ∀ env' fs', stepExprPure prog strictC17 env' mL []
          (.ret (.rval (.ptr rb (Int64.ofInt (ro + (idx : Int)))) strP) (.derefF .rval :: fs')) =
          some (.ret (.rval (.int .i8 c8) (.int .i8)) fs', mL, []) := fun _ _ => by
        simp only [stepExprPure, CTy.unqual, readPlace, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, hrdU mL hbmR, CTy.decay, Option.map_some, bind, Option.bind,
          pure, Pure.pure]
      refine SafeN.of_exprPure (hstepRd1 _ _) ?_
      c_to_if
      · -- `*src != 0`: enter loop body
        c_join (fun (_ : Unit) => [_, _, _, _, _, EntryLoop prog.tags skd sb rlen idx fl?]) ()
        · -- After `if (*src == '.')`: step `*dst++ = *src++;`
          rename_i mJ osJ
          simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
          c_steps
          -- `dst++`: pointer add +1 on `sb` (which has size 144 ≥ idx + 1)
          obtain ⟨_, _, ⟨blkB, rfl, _, _, ⟨hloopB⟩⟩, _, _, hHB⟩ := hS.focus (i := 5) rfl
          have hbmSb : mJ.blocks sb = some blkB :=
            hHB.block (PMem.union_some.mpr (.inl (PMem.single_self sb blkB)))
          have hsz1i : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_scalar prog.tags (sk := .int .i8) rfl
          have haddDst : evalPtrAdd strictC17 prog.tags mJ (.ptr sb (Int64.ofInt (idx : Int))) (.int .i8) 1 =
              some (.ptr sb (Int64.ofInt ((idx + 1 : Nat) : Int))) := by
            have h := evalPtrAdd_bytes (cfg := strictC17) (tags := prog.tags) (el := .int .i8)
              (o := (idx : Int)) (idx := 1)
              hbmSb hsz1i (Nat.le_of_eq hloopB.size.symm) (Int.natCast_nonneg idx) (by omega) (by omega) (by omega)
            simpa [Int.natCast_add] using h
          -- Step `dst++` directly via `SafeN.of_exprPure`
          obtain ⟨_, h2d, hdsl, hrestd, hdd, hHd⟩ := hS.focus (i := 0) rfl
          unfold slot at hdsl
          obtain ⟨dblk, rfl, hdsz, hdperm, hdkind, hdba, hdrd⟩ := hdsl
          have hdmb : mJ.blocks bDst = some dblk := hHd.block (PMem.union_some.mpr (.inl (PMem.single_self bDst dblk)))
          have hrdDst := hdrd (.ptr sb (Int64.ofInt (idx : Int))) rfl mJ hdmb
          obtain ⟨mB1, dblk1, hwvD, hdmb1, hdsz1, _, hdperm1, hdkind1, hdba1, hotherD, hdrd1⟩ :=
            writeVal_slot_ptr (tags := prog.tags) (pty := .ptr (.int .i8)) rfl rfl hdmb hdperm hdsz hdba
              sb (Int64.ofInt ((idx + 1 : Nat) : Int))
          have hszPtr8 : sizeofTy prog.tags (.ptr (.int .i8)) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
          have hbinDst : applyBinary strictC17 prog.tags mJ .add
              (.ptr sb (Int64.ofInt (idx : Int))) (.ptr (.int .i8))
              (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
              some (.ptr sb (Int64.ofInt ((idx + 1 : Nat) : Int)), .ptr (.int .i8)) := by
            have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
            unfold applyBinary
            simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, valAsInt?, IntKind.signed]
            change Option.map (fun x => (x, (CTy.int IntKind.i8).ptr))
              (evalPtrAdd strictC17 prog.tags mJ (.ptr sb (Int64.ofInt (idx : Int))) (.int .i8)
                (BitVec.ofInt 32 1).toInt) = _
            rw [h1, haddDst]; rfl
          have hstepDst : ∀ env' fs', stepExprPure prog strictC17 env' mJ []
              (.ret (.lval bDst 0 (.ptr (.int .i8))) (.incDecF .postInc :: fs')) =
              some (.ret (.rval (.ptr sb (Int64.ofInt (idx : Int))) (.ptr (.int .i8))) fs', mB1,
                [⟨bDst, 0, 8⟩]) := fun _ _ => by
            simp only [stepExprPure, hszPtr8, ModSet.conflicts, List.any_nil, Bool.not_false,
              guard_true, hrdDst, hbinDst, hwvD, bind, Option.bind, pure, Pure.pure]
          refine SafeN.of_exprPure (hstepDst _ _) ?_
          have hSlotD1 : slot prog.tags .stack bDst (.ptr (.int .i8)) (some (.ptr sb (Int64.ofInt ((idx + 1 : Nat) : Int))))
              (PMem.single bDst dblk1) := by
            unfold slot
            exact ⟨dblk1, rfl, hdsz1, hdperm1, hdkind1.trans hdkind, hdba1, fun v hv m1 hm1 => by cases hv; exact hdrd1 m1 hm1⟩
          have hS : St mB1 _ F := St.of_replace_single (i := 0) rfl hrestd hdd hHd hotherD hdmb1 hSlotD1
          c_steps
          -- `src++`: pointer add +1 on `rb` (size ≥ ro.toNat + rlen + 1)
          have hbmRb1 : mB1.blocks rb = some rblk := hS.frame_block hFr
          have haddSrc : evalPtrAdd strictC17 prog.tags mB1 (.ptr rb (Int64.ofInt (ro + (idx : Int)))) (.const_ (.int .i8)) 1 =
              some (.ptr rb (Int64.ofInt (ro + ((idx + 1 : Nat) : Int)))) := by
            have hsz1c : sizeofTy prog.tags (.const_ (.int .i8)) = 1 := by
              rw [← sizeofTy_unqual]; exact sizeofTy_scalar prog.tags (sk := .int .i8) rfl
            have h := evalPtrAdd_bytes (cfg := strictC17) (tags := prog.tags) (el := .const_ (.int .i8))
              (o := ro + (idx : Int)) (idx := 1)
              hbmRb1 hsz1c (Nat.le_of_eq rfl) (by omega) (by omega) (by omega) (by omega)
            have heq : ro + (idx : Int) + 1 = ro + ((idx + 1 : Nat) : Int) := by omega
            rwa [heq] at h
          obtain ⟨_, h2s, hssl, hrests, hds, hHs⟩ := hS.focus (i := 1) rfl
          unfold slot at hssl
          obtain ⟨sblk, rfl, hssz, hsperm, hskind, hsba, hsrd⟩ := hssl
          have hsmb : mB1.blocks bSrc = some sblk := hHs.block (PMem.union_some.mpr (.inl (PMem.single_self bSrc sblk)))
          have hrdSrc := hsrd (.ptr rb (Int64.ofInt (ro + (idx : Int)))) rfl mB1 hsmb
          obtain ⟨mB2, sblk2, hwvS, hsmb2, hssz2, _, hsperm2, hskind2, hsba2, hotherS, hsrd2⟩ :=
            writeVal_slot_ptr (tags := prog.tags) (pty := strP) rfl rfl hsmb hsperm hssz hsba
              rb (Int64.ofInt (ro + ((idx + 1 : Nat) : Int)))
          have hneDS : bDst ≠ bSrc :=
            st_block_ne hS (i := 0) (j := 1) rfl rfl isBlock_slot isBlock_slot (by decide)
          have hconfSrc : ModSet.conflicts [⟨bDst, 0, 8⟩] bSrc 0 8 = false := by
            simp [ModSet.conflicts, hneDS]
          have hszStrP : sizeofTy prog.tags strP = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
          have hbinSrc : applyBinary strictC17 prog.tags mB1 .add
              (.ptr rb (Int64.ofInt (ro + (idx : Int)))) strP
              (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
              some (.ptr rb (Int64.ofInt (ro + ((idx + 1 : Nat) : Int))), strP) := by
            have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
            unfold applyBinary
            simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, valAsInt?, IntKind.signed]
            change Option.map (fun x => (x, strP))
              (evalPtrAdd strictC17 prog.tags mB1 (.ptr rb (Int64.ofInt (ro + (idx : Int))))
                (.const_ (.int .i8)) (BitVec.ofInt 32 1).toInt) = _
            rw [h1, haddSrc]; rfl
          have hstepSrc : ∀ env' fs', stepExprPure prog strictC17 env' mB1 [⟨bDst, 0, 8⟩]
              (.ret (.lval bSrc 0 strP) (.incDecF .postInc :: fs')) =
              some (.ret (.rval (.ptr rb (Int64.ofInt (ro + (idx : Int)))) strP) fs', mB2,
                [⟨bSrc, 0, 8⟩, ⟨bDst, 0, 8⟩]) := fun _ _ => by
            simp only [stepExprPure, hszStrP, hconfSrc, Bool.not_false, guard_true, hrdSrc, hbinSrc,
              hwvS, bind, Option.bind, pure, Pure.pure]
          refine SafeN.of_exprPure (hstepSrc _ _) ?_
          have hSlotS2 : slot prog.tags .stack bSrc strP (some (.ptr rb (Int64.ofInt (ro + ((idx + 1 : Nat) : Int)))))
              (PMem.single bSrc sblk2) := by
            unfold slot
            exact ⟨sblk2, rfl, hssz2, hsperm2, hskind2.trans hskind, hsba2, fun v hv m1 hm1 => by cases hv; exact hsrd2 m1 hm1⟩
          have hS : St mB2 _ F := St.of_replace_single (i := 1) rfl hrests hds hHs hotherS hsmb2 hSlotS2
          -- Read `*src` = `c8`
          have hbmRb2 : mB2.blocks rb = some rblk := hS.frame_block hFr
          have hneDR : bDst ≠ rb := st_block_ne_frame hS (i := 0) rfl isBlock_slot hFr
          have hneSR : bSrc ≠ rb := st_block_ne_frame hS (i := 1) rfl isBlock_slot hFr
          have hconfRd : ModSet.conflicts [⟨bSrc, 0, 8⟩, ⟨bDst, 0, 8⟩] rb
              (Int64.ofInt (ro + (idx : Int))) (sizeofTy prog.tags (.const_ (.int .i8))) = false := by
            simp [ModSet.conflicts, hneDR, hneSR]
          have hstepDerefSrc : ∀ env' fs', stepExprPure prog strictC17 env' mB2 [⟨bSrc, 0, 8⟩, ⟨bDst, 0, 8⟩]
              (.ret (.rval (.ptr rb (Int64.ofInt (ro + (idx : Int)))) strP) (.derefF .rval :: fs')) =
              some (.ret (.rval (.int .i8 c8) (.int .i8)) fs', mB2, [⟨bSrc, 0, 8⟩, ⟨bDst, 0, 8⟩]) := fun _ _ => by
            simp only [stepExprPure, CTy.unqual, readPlace, hconfRd, Bool.not_false, guard_true,
              hrdU mB2 hbmRb2, CTy.decay, Option.map_some, bind, Option.bind, pure, Pure.pure]
          refine SafeN.of_exprPure (hstepDerefSrc _ _) ?_
          -- Write `c8` to `(sb, idx)` on `EntryLoop`
          obtain ⟨_, h2e, ⟨blkE2, rfl, hkindE2, hpermE2, ⟨hloopE2⟩⟩, hreste, hde, hHe⟩ := hS.focus (i := 5) rfl
          have hbmE2 : mB2.blocks sb = some blkE2 :=
            hHe.block (PMem.union_some.mpr (.inl (PMem.single_self sb blkE2)))
          have hneDE : bDst ≠ sb :=
            st_block_ne hS (i := 0) (j := 5) rfl rfl isBlock_slot
              (fun _ ⟨blk0, h0, _⟩ => ⟨blk0, h0⟩) (by decide)
          have hneSE : bSrc ≠ sb :=
            st_block_ne hS (i := 1) (j := 5) rfl rfl isBlock_slot
              (fun _ ⟨blk0, h0, _⟩ => ⟨blk0, h0⟩) (by decide)
          have hconfWr : ModSet.conflicts [⟨bSrc, 0, 8⟩, ⟨bDst, 0, 8⟩] sb
              (Int64.ofInt (idx : Int)) 1 = false := by
            simp [ModSet.conflicts, hneDE, hneSE]
          obtain ⟨mB3, blkE3, hwvE3, hbmE3, hszE3, _, hpermE3, hkindE3, hbaE3, hotherE3, _, houtE3, _, hbyE3⟩ :=
            writeVal_entry_field (tags := prog.tags) (o := idx) hbmE2 hpermE2 hloopE2.size hloopE2.align
              (.inr (.inr (.inr (.inr ⟨by omega, rfl, c8, rfl⟩))))
          have hcastC8 : castVal mB2 (.int .i8) (.int .i8 c8) = some (.int .i8 c8) := by
            simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
              IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast, BitVec.ofInt_toInt]
          have hwpE3 : writePlace prog.tags mB2 sb (Int64.ofInt (idx : Int)) (.int .i8)
              (.rval (.int .i8 c8) (.int .i8)) = some (.rval (.int .i8 c8) (.int .i8), mB3) := by
            simp only [writePlace, CTy.unqual, hcastC8, hwvE3, bind, Option.bind, pure, Pure.pure]
          have hstepWr : ∀ env' fs', stepExprPure prog strictC17 env' mB2 [⟨bSrc, 0, 8⟩, ⟨bDst, 0, 8⟩]
              (.ret (.rval (.int .i8 c8) (.int .i8))
                (.assignRhsF .eq sb (Int64.ofInt (idx : Int)) (.int .i8) :: fs')) =
              some (.ret (.rval (.int .i8 c8) (.int .i8)) fs', mB3,
                ⟨sb, Int64.ofInt (idx : Int), 1⟩ :: [⟨bSrc, 0, 8⟩, ⟨bDst, 0, 8⟩]) := fun _ _ => by
            simp only [stepExprPure, assignOpToBin?, hsz1i, hconfWr, Bool.not_false, guard_true,
              hwpE3, bind, Option.bind, pure, Pure.pure]
          have hLoopNext : EntryLoop prog.tags skd sb rlen (idx + 1) fl? (PMem.single sb blkE3) := by
            refine ⟨blkE3, rfl, hkindE3 ▸ hkindE2, hpermE3, ⟨{
              size := hszE3
              align := hbaE3 ▸ hloopE2.align
              nonnul := fun j hj => by
                by_cases hjEq : j = idx
                · subst hjEq
                  have huEq : UInt8.ofNat c8.toNat = u := by
                    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    simp only [c8, UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
                    have huLt := u.toBitVec.isLt
                    simp only [Nat.mod_eq_of_lt huLt]
                  exact ⟨u, by rw [← huEq]; exact hbyE3 c8 rfl rfl, huNe⟩
                · rw [houtE3 j (by rw [hsz1i]; omega)]; exact hloopE2.nonnul j (by omega)
              readLabel := fun m1 hm1 =>
                readVal_transfer_bytes (m1 := memOfBlock sb blkE2) (m2 := m1) (o := 128) (sz := 8)
                  (memOfBlock_blocks sb blkE2) hm1 hloopE2.size hszE3 hloopE2.align (hbaE3 ▸ hloopE2.align) (by omega)
                  (sizeofTy_scalar prog.tags (sk := .ptr) rfl) (.inr ⟨_, rfl⟩)
                  (fun j hj _ => houtE3 j (.inr (by rw [hsz1i]; omega)))
                  (hloopE2.readLabel _ (memOfBlock_blocks sb blkE2))
              readLen := fun m1 hm1 =>
                readVal_transfer_bytes (m1 := memOfBlock sb blkE2) (m2 := m1) (o := 136) (sz := 2)
                  (memOfBlock_blocks sb blkE2) hm1 hloopE2.size hszE3 hloopE2.align (hbaE3 ▸ hloopE2.align) (by omega)
                  (sizeofTy_scalar prog.tags (sk := .int .u16) rfl) (.inl ⟨.u16, rfl⟩)
                  (fun j hj _ => houtE3 j (.inr (by rw [hsz1i]; omega)))
                  (hloopE2.readLen _ (memOfBlock_blocks sb blkE2))
              nl := hloopE2.nl
              readNl := fun m1 hm1 =>
                readVal_transfer_bytes (m1 := memOfBlock sb blkE2) (m2 := m1) (o := 138) (sz := 1)
                  (memOfBlock_blocks sb blkE2) hm1 hloopE2.size hszE3 hloopE2.align (hbaE3 ▸ hloopE2.align) (by omega)
                  (sizeofTy_scalar prog.tags (sk := .int .u8) rfl) (.inl ⟨.u8, rfl⟩)
                  (fun j hj _ => houtE3 j (.inr (by rw [hsz1i]; omega)))
                  (hloopE2.readNl _ (memOfBlock_blocks sb blkE2))
              fl := fun fl hfl => by rw [houtE3 139 (.inr (by rw [hsz1i]; omega))]; exact hloopE2.fl fl hfl
            }⟩⟩
          refine SafeN.of_exprPure (hstepWr _ _) ?_
          have hS : St mB3 _ F := St.of_replace_single (i := 5) rfl hreste hde hHe hotherE3 hbmE3 hLoopNext
          c_steps
          exact ih ⟨idx + 1, by omega⟩ _ _ (St.pick_all hS (by c_pick_all))
        -- Step the `if (*src == '.')` branch
        c_steps
        have hstepRd2 : ∀ env' fs', stepExprPure prog strictC17 env' mL []
            (.ret (.rval (.ptr rb (Int64.ofInt (ro + (idx : Int)))) strP) (.derefF .rval :: fs')) =
            some (.ret (.rval (.int .i8 c8) (.int .i8)) fs', mL, []) := fun _ _ => by
          simp only [stepExprPure, CTy.unqual, readPlace, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, hrdU mL hbmR, CTy.decay, Option.map_some, bind, Option.bind,
            pure, Pure.pure]
        refine SafeN.of_exprPure (hstepRd2 _ _) ?_
        c_steps
        · -- `*src == '.'`: execute `suffix->nlabels++;`
          simp only [hszArr, halArr, hszPtr, halPtr, hszU16, halU16, hszU8, halU8]
          change SafeN _ _ _ _ (.running (.expr (.ret (.lval sb (Int64.ofInt 138) (.int .u8)) (.incDecF .postInc :: _)) _ _) _ _ _ _ _)
          obtain ⟨_, h2, ⟨blkN, rfl, hkindN, hpermN, ⟨hloopN⟩⟩, hrest, hd, hHN⟩ := hS.focus (i := 5) rfl
          have hbmN : mL.blocks sb = some blkN :=
            hHN.block (PMem.union_some.mpr (.inl (PMem.single_self sb blkN)))
          have hrdNl := hloopN.readNl mL hbmN
          change readVal prog.tags mL sb (Int64.ofInt 138) (.int .u8) = some (.int .u8 hloopN.nl) at hrdNl
          let nl' : BitVec 8 := BitVec.ofInt 8 ((hloopN.nl.toNat : Int) + 1)
          obtain ⟨mN1, blkN1, hwvN, hbmN1, hszN1, _, hpermN1, hkindN1, hbaN1, hotherN, hrdNl1, houtN, _, _⟩ :=
            writeVal_entry_field (tags := prog.tags) hbmN hpermN hloopN.size hloopN.align
              (.inr (.inr (.inl ⟨rfl, rfl, nl', rfl⟩)))
          have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
          change writeVal mL sb (Int64.ofInt 138) (.int .u8) (.int .u8 nl') = some mN1 at hwvN
          have hbinNl : applyBinary strictC17 prog.tags mL .add (.int .u8 hloopN.nl) (.int .u8)
              (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
              some (.int .i32 (BitVec.ofInt 32 ((hloopN.nl.toNat : Int) + 1)), .int .i32) := by
            have hlt := hloopN.nl.isLt
            have hnl32 : (BitVec.ofInt 32 (hloopN.nl.toNat : Int)).toInt = (hloopN.nl.toNat : Int) :=
              ofInt32_toInt_of_range (by omega)
            have h1' : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toInt = 1 := by decide
            have hrng : IntKind.i32.inRange ((hloopN.nl.toNat : Int) + 1) = true := by
              simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
                Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]; omega
            change (ofIntExact .i32 ((BitVec.ofInt 32 (hloopN.nl.toNat : Int)).toInt +
                (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toInt)).bind
                (fun v => some (v, CTy.int .i32)) = _
            rw [hnl32, h1']
            simp only [ofIntExact, IntKind.signed, hrng, ↓reduceIte, Option.bind_some]; rfl
          have hwvN' : writeVal mL sb (Int64.ofInt 138) (.int .u8)
              (.int .i32 (BitVec.ofInt 32 ((hloopN.nl.toNat : Int) + 1))) = some mN1 := by
            have hlt := hloopN.nl.isLt
            have hto : (BitVec.ofInt 32 ((hloopN.nl.toNat : Int) + 1)).toInt = (hloopN.nl.toNat : Int) + 1 :=
              ofInt32_toInt_of_range (by omega)
            have hnlEq : BitVec.ofInt 8 (nl'.toNat : Int) = nl' := by
              rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            have hto138 : (Int64.ofInt 138).toInt = 138 := by decide
            have hal : Mem.isAligned blkN (Int64.ofInt 138) IntKind.u8.align = true :=
              isAligned_one (by rw [hto138]; omega)
            unfold writeVal at hwvN ⊢
            simp only [CTy.isConst, CTy.unqual, CTy.intKind?, hbmN, hal, valAsInt?, IntKind.signed,
              Bool.not_false, Bool.false_eq_true, ↓reduceIte, guard_true, bind, Option.bind] at hwvN ⊢
            change mL.writeBytes sb (Int64.ofInt 138) (Mem.encodeInt .u8 (BitVec.ofInt 8 (nl'.toNat : Int))) = some mN1 at hwvN
            change mL.writeBytes sb (Int64.ofInt 138) (Mem.encodeInt .u8 (BitVec.ofInt 8 (BitVec.ofInt 32 ((hloopN.nl.toNat : Int) + 1)).toInt)) = some mN1
            rw [hnlEq] at hwvN; rw [hto]; exact hwvN
          have hstepNl : ∀ env' fs', stepExprPure prog strictC17 env' mL []
              (.ret (.lval sb (Int64.ofInt 138) (.int .u8)) (.incDecF .postInc :: fs')) =
              some (.ret (.rval (.int .u8 hloopN.nl) (.int .u8)) fs', mN1, [⟨sb, Int64.ofInt 138, 1⟩]) := fun _ _ => by
            simp only [stepExprPure, hsz1, ModSet.conflicts, List.any_nil, Bool.not_false,
              guard_true, hrdNl, hbinNl, hwvN', bind, Option.bind, pure, Pure.pure]
          have hLoopN1 : EntryLoop prog.tags skd sb rlen idx fl? (PMem.single sb blkN1) := by
            refine ⟨blkN1, rfl, hkindN1 ▸ hkindN, hpermN1, ⟨{
              size := hszN1
              align := hbaN1 ▸ hloopN.align
              nonnul := fun j hj => by rw [houtN j (.inl (by omega))]; exact hloopN.nonnul j hj
              readLabel := fun m1 hm1 =>
                readVal_transfer_bytes (m1 := memOfBlock sb blkN) (m2 := m1) (o := 128) (sz := 8)
                  (memOfBlock_blocks sb blkN) hm1 hloopN.size hszN1 hloopN.align (hbaN1 ▸ hloopN.align) (by omega)
                  (sizeofTy_scalar prog.tags (sk := .ptr) rfl) (.inr ⟨_, rfl⟩) (fun j _ hj => houtN j (.inl (by omega)))
                  (hloopN.readLabel _ (memOfBlock_blocks sb blkN))
              readLen := fun m1 hm1 =>
                readVal_transfer_bytes (m1 := memOfBlock sb blkN) (m2 := m1) (o := 136) (sz := 2)
                  (memOfBlock_blocks sb blkN) hm1 hloopN.size hszN1 hloopN.align (hbaN1 ▸ hloopN.align) (by omega)
                  (sizeofTy_scalar prog.tags (sk := .int .u16) rfl) (.inl ⟨.u16, rfl⟩) (fun j _ hj => houtN j (.inl (by omega)))
                  (hloopN.readLen _ (memOfBlock_blocks sb blkN))
              nl := nl'
              readNl := hrdNl1
              fl := fun fl hfl => by rw [houtN 139 (.inr (by rw [hsz1]; omega))]; exact hloopN.fl fl hfl
            }⟩⟩
          refine SafeN.of_exprPure (hstepNl _ _) ?_
          have hS : St mN1 _ F := St.of_replace_single (i := 5) rfl hrest hd hHN hotherN hbmN1 hLoopN1
          c_steps
          exact hjoin () _ _ (St.pick_all hS (by c_pick_all))
        · -- `*src != '.'`
          c_steps
          exact hjoin () _ _ (St.pick_all hS (by c_pick_all))
      · -- Dead branch `*src == 0` (contradicts `hc8Nat`)
        exfalso; exact hc8Nat (by omega)

end Libpsl.PslSafety
