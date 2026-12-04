import SepLogic.Struct

/-!
# Bit-Field Members (`SepLogic.BitField`)

A bit-field is not a cell of its own: it is a view of the bytes it lives in, and those
bytes are what the object owns. In a layout, each byte that holds bit-fields is an
ordinary cell of type `unsigned char`, and `vals` records its content `.int .u8 x`. Two
bit-fields that share a byte (`unsigned a:1, b:3;`) read and write the same cell, so
nothing has to be said about how they overlap.

Reading the member `f` at bit `sh`, width `w`, of the byte `x` yields
`bitFieldVal base w (bfGet x sh w)`; assigning to it replaces the byte by
`bfSet x sh w bits`. The byte must be initialised for either (the semantics reads it
even for a write), which is what the cell having a value says.

This file covers bit-fields that lie inside one byte (`sh + w ≤ 8`).
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- The bits `[sh, sh + w)` of a byte. -/
def bfGet (x : BitVec 8) (sh w : Nat) : Nat := (x.toNat >>> sh) % 2 ^ w

/-- The byte `x` with its bits `[sh, sh + w)` replaced by `bits`. -/
def bfSet (x : BitVec 8) (sh w bits : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (replaceFieldBits x.toNat w sh bits)

/-- A bit-field takes `(sh + w + 7) / 8` bytes of storage in `main`'s semantics. -/
theorem sizeofTy_bitField (tags : TypeEnv) (base : CTy) (w sh : Nat) :
    sizeofTy tags (.bitField base w sh) = (sh + w + 7) / 8 := by
  simp [sizeofTy, sizeofAux]

private theorem alignUp_pos {o : Nat} (ho : 0 < o) (a : Nat) : 0 < alignUp o a := by
  unfold alignUp
  split
  · exact ho
  · next h => exact Nat.mul_pos (Nat.div_pos (by omega) (by omega)) (by omega)

private theorem memberBit_pos {o : Nat} (ho : 0 < o) (s a : Nat) (width : Option Nat) :
    0 < memberBit o s a width := by
  have h := Nat.mul_pos (by decide : 0 < 8) (alignUp_pos (o := (o+7)/8) (by omega) a)
  cases width with
  | none => exact h
  | some w => cases w with
    | zero => exact h
    | succ w => dsimp only [memberBit]; split <;> assumption

private theorem sizeofStructFields_bitField (env : TypeEnv) (depth : Nat) :
    ∀ (fields : List (String × CTy)) (bo a : Nat),
    0 < bo ∨ (∃ f ∈ fields, 0 < f.2.bitWidth?.getD 0) → 0 < sizeofStructFields env depth bo a fields
  | [], bo, a, h => by
    have : 0 < bo := by simpa using h
    rw [sizeofStructFields]
    exact alignUp_pos (o := (bo + 7) / 8) (by omega) a
  | (name, ty) :: tail, bo, a, h => by
    rw [sizeofStructFields]
    apply sizeofStructFields_bitField env depth tail
    rcases h with hb | ⟨f, hf, hw⟩
    · left
      have := memberBit_pos hb (if ty.bitWidth?.isSome then max 1 (alignofAux env depth ty) else sizeofAux env depth ty)
        (max 1 (alignofAux env depth ty)) ty.bitWidth?
      omega
    · rcases List.mem_cons.mp hf with rfl | ht
      · left
        cases he : ty.bitWidth? <;> simp_all [Option.getD]
        omega
      · exact Or.inr ⟨f, ht, hw⟩

private theorem findStructField_width (env : TypeEnv) (target : String) (base : CTy) (w sh off : Nat)
    (hw : 0 < w) : ∀ (fields : List (String × CTy)) bo,
    findStructField env bo target fields = some (off, .bitField base w sh) →
    ∃ f ∈ fields, 0 < f.2.bitWidth?.getD 0
  | [], _, h => by cases h
  | (name, ty) :: tail, bo, h => by
    unfold findStructField at h
    dsimp only at h
    split at h
    · have ht := (Prod.mk.inj (Option.some.inj h)).2
      refine ⟨(name, ty), List.mem_cons_self, ?_⟩
      cases ty <;> cases ht
      exact hw
    · obtain ⟨f, hf, hpos⟩ := findStructField_width env target base w sh off hw tail _ h
      exact ⟨f, List.mem_cons_of_mem _ hf, hpos⟩

/-- A named, positive-width bit-field forces its containing structure to occupy at least one byte. -/
theorem sizeof_struct_pos_of_bitField {env : TypeEnv} {tag name : String} {off w sh : Nat} {base : CTy}
    (h : fieldLayout? env (.structTy tag) name = some (off, .bitField base w sh)) (hw : 0 < w) :
    0 < sizeofTy env (.structTy tag) := by
  cases he : env.lookup tag with
  | none => simp [fieldLayout?, CTy.unqual, he] at h
  | some td =>
    cases td <;> simp [fieldLayout?, CTy.unqual, he] at h
    rw [sizeofTy, sizeofAux, he]
    exact sizeofStructFields_bitField env _ _ _ _ (.inr (findStructField_width env name base w sh off hw _ _ h))

/-! ## One byte of memory -/

/-- An `unsigned char` object that reads as `x` is one concrete byte. -/
theorem readBytes_of_readVal_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {x : BitVec 8} (hu : ty.unqual = .int .u8)
    (h : readVal tags m b off ty = some (.int .u8 x)) :
    ∃ u : UInt8, m.readBytes b off 1 = some [.byte u] ∧ u.toNat = x.toNat := by
  rw [← readVal_unqual, hu] at h
  simp only [readVal, CTy.intKind?, CTy.unqual, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h
  obtain ⟨_, rfl, blk, _, _, _, bs, hrb, bv, hdec, heq⟩ := h
  cases heq
  have hrb' : m.readBytes b off 1 = some bs := hrb
  have hlen : bs.length = 1 := by
    apply Classical.byContradiction
    intro hne
    have hf : (bs.length == IntKind.u8.bytes) = false := by
      simpa [IntKind.bytes, IntKind.bits] using hne
    simp [Mem.decodeInt, hf, guard, bind, Option.bind] at hdec
  match bs, hlen with
  | [mb], _ =>
    cases mb with
    | byte u =>
      refine ⟨u, hrb', ?_⟩
      rw [decodeInt_u8_byte] at hdec
      cases hdec
      rfl
    | _ => simp [Mem.decodeInt, Mem.decodeInt.go, guard, bind, Option.bind, IntKind.bytes, IntKind.bits] at hdec

/-- One concrete byte reads as an `unsigned char`. -/
theorem readVal_u8_of_readBytes {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {blk : Block} {u : UInt8} (hu : ty.unqual = .int .u8)
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt)
    (hrb : m.readBytes b off 1 = some [.byte u]) :
    readVal tags m b off ty = some (.int .u8 (BitVec.ofNat 8 u.toNat)) := by
  rw [← readVal_unqual, hu]
  have hal : Mem.isAligned blk off IntKind.u8.align = true := isAligned_one h0
  have hrb' : m.readBytes b off IntKind.u8.bytes = some [.byte u] := hrb
  unfold readVal
  simp [CTy.intKind?, CTy.unqual, hb, hal, hrb', bind, Option.bind]

/-- A bit-field inside one byte touches that byte only. -/
private theorem bf_bytes {sh w : Nat} (hw : 0 < w) (hfit : sh + w ≤ 8) : (sh + w + 7) / 8 = 1 := by
  omega

private theorem intKind_bits_ge8 (k : IntKind) : 8 ≤ k.bits := by
  cases k <;> decide

private theorem base_intKind_of_bitFieldVal {base : CTy} {w raw : Nat} {v : Val}
    (h : bitFieldVal base w raw = some v) :
    ∃ k, (if base.unqual matches .bool then some IntKind.u8 else base.intKind?) = some k := by
  unfold bitFieldVal at h
  cases hbu : base.unqual with
  | bool => exact ⟨IntKind.u8, by simp⟩
  | _ =>
    simp only [hbu, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hk : base.intKind? with
    | none => simp [hk] at h
    | some k => exact ⟨k, rfl⟩

/-- Reading a bit-field inside the byte `u`. -/
theorem readVal_bitField_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {base : CTy} {w sh : Nat} {u : UInt8} {k : IntKind}
    (hk : (if base.unqual matches .bool then some IntKind.u8 else base.intKind?) = some k)
    (hrb : m.readBytes b off 1 = some [.byte u]) (hw : 0 < w) (hfit : sh + w ≤ 8) :
    readVal tags m b off (.bitField base w sh) =
      bitFieldVal base w ((u.toNat >>> sh) % 2 ^ w) := by
  have hbits := intKind_bits_ge8 k
  have hgd : sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits := ⟨by omega, hw, by omega⟩
  cases hbu : base.unqual with
  | bool =>
    simp only [hbu, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    unfold readVal
    simp [CTy.unqual, hbu, hgd, bf_bytes hw hfit, hrb, Mem.decodeInt.go, fieldBits, bind, Option.bind]
  | _ =>
    simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hk
    unfold readVal
    simp [CTy.unqual, hbu, hk, hgd, bf_bytes hw hfit, hrb, Mem.decodeInt.go, fieldBits, bind, Option.bind]

/-- Writing a bit-field inside the byte `u` stores one byte. -/
theorem writeVal_bitField_byte {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {base : CTy} {w sh : Nat} {u : UInt8} {v : Val} {k kk : IntKind} {iv : Int}
    (hb : m.blocks b = some blk)
    (hk : (if base.unqual matches .bool then some IntKind.u8 else base.intKind?) = some k)
    (hnc : base.isConst = false)
    (hrb : m.readBytes b off 1 = some [.byte u]) (hw : 0 < w) (hfit : sh + w ≤ 8)
    (hiv : valAsInt? v = some (kk, iv)) :
    writeVal m b off (.bitField base w sh) v =
      m.writeBytes b off [.byte (UInt8.ofNat (replaceFieldBits u.toNat w sh (bitFieldBits base w iv)))] := by
  have hbits := intKind_bits_ge8 k
  have hgd : sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits := ⟨by omega, hw, by omega⟩
  cases hbu : base.unqual with
  | bool =>
    simp only [hbu, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    unfold writeVal encodedBitField
    simp [CTy.unqual, CTy.isConst, hb, hbu, hnc, hgd, hiv, bf_bytes hw hfit, hrb, Mem.decodeInt.go,
      bind, Option.bind, List.range_succ]
  | _ =>
    simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hk
    unfold writeVal encodedBitField
    simp [CTy.unqual, CTy.isConst, hb, hbu, hk, hnc, hgd, hiv, bf_bytes hw hfit, hrb, Mem.decodeInt.go,
      bind, Option.bind, List.range_succ]

theorem readPlace_bitField {tags : TypeEnv} {m : Mem} {mods : ModSet} {b : BlockId} {off : Int64}
    {base : CTy} {w sh : Nat} {v : Val}
    (hmods : mods.conflicts b off (sizeofTy tags (.bitField base w sh)) = false)
    (hrd : readVal tags m b off (.bitField base w sh) = some v) :
    readPlace tags m mods .rval b off (.bitField base w sh) =
      some (.rval v (CTy.bitField base w sh).decay) := by
  simp [readPlace, CTy.unqual, hmods, hrd]

theorem writePlace_bitField {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {base vty : CTy} {w sh : Nat} {v cv : Val} {kk : IntKind} {iv : Int}
    (hiv : valAsInt? v = some (kk, iv))
    (hcv : bitFieldVal base w (bitFieldBits base w iv) = some cv)
    (hwr : writeVal m b off (.bitField base w sh) cv = some m') :
    writePlace tags m b off (.bitField base w sh) (.rval v vty) =
      some (.rval cv (.bitField base w sh), m') := by
  simp [writePlace, CTy.unqual, hiv, hcv, hwr, bind, Option.bind]

/-! ## Reading a bit-field of an object -/

/-- The place of a bit-field member: the byte cell it lives in must be initialised. The
type is a variable with an equation so that the lemma, tried on a member of another type,
fails on that equation before anything is unfolded. -/
theorem ObjIn.readPlace_bf {tags : TypeEnv} {m : Mem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {o : Nat} {f : String} {ty cty base : CTy} {w sh : Nat}
    {x : BitVec 8} {v : Val} {mods : ModSet}
    (h : ObjIn tags m b L vals) (hty : ty = .bitField base w sh)
    (hc : L.cellAt o = some (f, cty)) (hu : cty.unqual = .int .u8)
    (hv : vals f = some (.int .u8 x)) (hw : 0 < w) (hfit : sh + w ≤ 8)
    (hval : bitFieldVal base w (bfGet x sh w) = some v)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy tags ty) = false) :
    Sem.readPlace tags m mods .rval b (Int64.ofInt (o : Int)) ty = some (.rval v ty.decay) := by
  subst hty
  obtain ⟨kb, hkb⟩ := base_intKind_of_bitFieldVal hval
  obtain ⟨u, hrb, hux⟩ := readBytes_of_readVal_u8 hu (h.read hc hv)
  refine readPlace_bitField hmods ?_
  rw [readVal_bitField_byte hkb hrb hw hfit, hux]
  exact hval

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-! ## Writing a bit-field of an owned object -/

/-- `p->bf = v` (or `s.bf = v`): the byte the bit-field lives in gets the new bits; the
value of the assignment is what the bit-field then holds. -/
theorem SafeN.bf_assign {n : Nat} {b : BlockId} {lty vty cty base : CTy} {w sh : Nat}
    {kd : AllocKind} {L : SLayout} {vals : String → Option Val} {f : String} {o : Nat}
    {off : Int64} {v cv : Val} {kk kk' : IntKind} {iv iv' : Int} {x : BitVec 8}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hoff : off = Int64.ofInt (o : Int)) (hlty : lty = .bitField base w sh)
    (hS : St m atoms F) (hi : nth? atoms i = some (sobj prog.tags kd b L vals))
    (hc : L.cellAt o = some (f, cty)) (hu : cty.unqual = .int .u8)
    (hnc : base.isConst = false)
    (hv : vals f = some (.int .u8 x)) (hw : 0 < w) (hfit : sh + w ≤ 8)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hiv : valAsInt? v = some (kk, iv))
    (hcv : bitFieldVal base w (bitFieldBits base w iv) = some cv)
    (hiv' : valAsInt? cv = some (kk', iv'))
    (hk : ∀ m', St m' (replaceAt atoms i (sobj prog.tags kd b L
        (setFld vals f (some (.int .u8 (bfSet x sh w (bitFieldBits base w iv'))))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b off lty :: fs)) ctx mods)
        env blks m os k) := by
  subst hoff hlty
  obtain ⟨kb, hkb⟩ := base_intKind_of_bitFieldVal hcv
  obtain ⟨h1, h2, ⟨blk, rfl, hperm, _, hob⟩, _, _, hH⟩ := hS.focus hi
  have hb : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  have hobj := hS.sobj_in hi
  obtain ⟨u, hrb, hux⟩ := readBytes_of_readVal_u8 hu (hobj.read hc hv)
  have hsk : scalarKind? cty = some (.int .u8) := by unfold scalarKind?; rw [hu]
  obtain ⟨sk', hsk', _, _, hend⟩ := hob.cell hc
  have hske : sk' = .int .u8 := Option.some.inj (hsk'.symm.trans hsk)
  subst hske
  have hsz := hob.size
  have hend' : o + 1 ≤ L.size := hend
  have hoff : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    ofNat_off_toInt (n := blk.size) (by omega) blk.sizeLt
  have hoffn : (Int64.ofInt (o : Int)).toInt.toNat = o := by
    rw [hoff]; exact Int.toNat_natCast _
  -- the write stores one byte
  have hwv := writeVal_bitField_byte (base := base) (w := w) (sh := sh) hb hkb hnc hrb hw hfit hiv'
  have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) [MemByte.byte (UInt8.ofNat
      (replaceFieldBits u.toNat w sh (bitFieldBits base w iv')))].length = true := by
    rw [inBounds_iff, hoffn, hoff]
    exact ⟨Int.natCast_nonneg _, by simp; omega⟩
  obtain ⟨m', hwb⟩ := writeBytes_eq_some hb hperm hin
  have hwr : writeVal m b (Int64.ofInt (o : Int)) (.bitField base w sh) cv = some m' :=
    hwv.trans hwb
  -- and the byte cell then reads as the new byte
  have hb' := writeBytes_blocks_eq hb hwb
  have hrb2 := readBytes_writeBytes_same hb hwb
  have hrd : readVal prog.tags m' b (Int64.ofInt (o : Int)) cty =
      some (.int .u8 (bfSet x sh w (bitFieldBits base w iv'))) := by
    rw [readVal_u8_of_readBytes hu hb' (by rw [hoff]; exact Int.natCast_nonneg _) hrb2]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [bfSet, BitVec.toNat_ofNat, UInt8.toNat_ofNat', ← hux, Nat.mod_mod]
  have hS' := hS.sobj_store hi hc hsk hwb rfl hrd
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_bitField hiv hcv hwr]

end

end C99.Logic
