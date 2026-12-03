import Libpsl.Proof.Basic

/-!
# Shared Definitions of the libpsl Proof (`Libpsl.Proof.Spec`)

- Byte access: in-bounds pointer arithmetic on a one-byte element type (`evalPtrAdd_byte`) and
  reads of an initialised byte as `char` / `unsigned char` (`readVal_byte`).
- Regions: `Region m b o0 len` (the readable bytes of the graph or of the key) and `bp b o0 i`,
  the pointer to byte `i` of a region; arithmetic, differences and comparisons of such pointers.
- Cells: `Cell m cb ty v`, a pointer variable whose address is passed to a callee (`&pos`), and
  `ICell m cb`, the `int` variable `return_value`.
- `Frame m m' cs`: only the blocks `cs` changed, keeping their metadata.
- `TableReady m bt`: the block of `multibyte_length_table` holds 16 initialised bytes.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec

/-! ## 1. Bytes -/

/-- `p + n` for a pointer `p` and a `size_t` `n`. -/
theorem applyBinary_add_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p : Val} {t el : CTy}
    {N : BitVec IntKind.u64.bits} (ht : t.unqual = .ptr el) :
    Sem.applyBinary cfg tags m .add p t (.int .u64 N) (.int .u64) =
      (evalPtrAdd cfg tags m p el N.toNat).map (·, t.unqual) := by
  have htp : t.isPtr = true := by unfold CTy.isPtr; rw [ht]
  unfold Sem.applyBinary
  simp [htp, ht, Sem.valAsInt?, IntKind.signed]

/-- In-bounds pointer arithmetic on a one-byte element type. -/
theorem evalPtrAdd_byte {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {el : CTy} {idx : Int} (hsz : sizeofTy tags el = 1) (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ blk.size) :
    evalPtrAdd cfg tags m (.ptr b off) el idx = some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  have hsz' : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz]; rfl
  unfold evalPtrAdd
  by_cases h0 : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [h0, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, Int.add_zero, Int64.ofInt_toInt]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, hb, hsz', Int.mul_one, bind, Option.bind]
    simp only [hlo, hhi, decide_true, Bool.and_self, guard, ↓reduceIte, pure, Pure.pure]

theorem sizeofTy_const_byte (tags : TypeEnv) (k : IntKind) (hk : k.bytes = 1) :
    sizeofTy tags (CTy.int k).const_ = 1 := by
  rw [← sizeofTy_unqual]
  simp only [CTy.unqual, sizeofTy_int, hk]

/-- Reading an initialised byte as a one-byte integer type. -/
theorem readVal_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {el : CTy} {k : IntKind} (hel : el.unqual = .int k) (hk : k.bytes = 1) (ha : k.align = 1)
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hlt : off.toInt < blk.size)
    (hbyte : ∃ u, blk.bytes off.toInt.toNat = .byte u) :
    ∃ bv, Sem.readVal tags m b off el = some (.int k bv) := by
  have heq : Sem.readVal tags m b off el = Sem.readVal tags m b off (.int k) := by
    unfold Sem.readVal; rw [hel]; rfl
  rw [heq]
  refine readVal_int_of_bytes tags hb (by rw [ha]; exact isAligned_one h0)
    (by rw [inBounds_iff, hk]; omega) ?_
  intro i hi
  rw [hk] at hi
  have hi0 : i = 0 := by omega
  subst hi0
  simpa using hbyte

/-! ## 2. Regions of Bytes and Pointers into Them -/

/-- Pointer to byte `i` of the region starting at offset `o0` of block `b`. -/
def bp (b : BlockId) (o0 : Int64) (i : Nat) : Val := .ptr b (Int64.ofInt (o0.toInt + i))

/-- `len` readable, initialised bytes at offset `o0` of block `b`. -/
def Region (m : Mem) (b : BlockId) (o0 : Int64) (len : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ 0 ≤ o0.toInt ∧ o0.toInt + len ≤ blk.size ∧
    ∀ i < len, ∃ u, blk.bytes (o0.toInt.toNat + i) = .byte u

theorem Region.of_readable {m : Mem} {p : Val} {len : Nat} (h : Readable m p len) :
    ∃ b o0, p = .ptr b o0 ∧ Region m b o0 len := by
  obtain ⟨b, o0, blk, rfl, hb, hin, hby⟩ := h
  rw [inBounds_iff] at hin
  exact ⟨b, o0, rfl, blk, hb, hin.1, by omega, hby⟩

theorem Region.of_blocks_eq {m m' : Mem} {b : BlockId} {o0 : Int64} {len : Nat}
    (heq : m'.blocks b = m.blocks b) (h : Region m b o0 len) : Region m' b o0 len := by
  obtain ⟨blk, hb, h1⟩ := h
  exact ⟨blk, heq.trans hb, h1⟩

theorem Region.isSome {m : Mem} {b : BlockId} {o0 : Int64} {len : Nat} (h : Region m b o0 len) :
    (m.blocks b).isSome = true := by
  obtain ⟨blk, hb, _⟩ := h
  simp [hb]

theorem Region.toInt {m : Mem} {b : BlockId} {o0 : Int64} {len i : Nat} (h : Region m b o0 len)
    (hi : i ≤ len) : (Int64.ofInt (o0.toInt + i)).toInt = o0.toInt + i := by
  obtain ⟨blk, _, h0, hle, _⟩ := h
  have := blk.sizeLt
  rw [ptrDiffLimit_val] at this
  exact int64_ofInt_toInt (by omega) (by omega)

theorem Region.ptrAdd {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o0 : Int64}
    {len i d : Nat} {el : CTy} (h : Region m b o0 len) (hsz : sizeofTy tags el = 1)
    (hid : i + d ≤ len) :
    evalPtrAdd cfg tags m (bp b o0 i) el d = some (bp b o0 (i + d)) := by
  have hti := h.toInt (i := i) (by omega)
  obtain ⟨blk, hb, h0, hle, _⟩ := h
  unfold bp
  rw [evalPtrAdd_byte hsz hb (by rw [hti]; omega) (by rw [hti]; omega), hti, Int.natCast_add,
    Int.add_assoc]

theorem ptrDiff_raw {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {o1 o2 : Int64} {el : CTy} (hb : m.blocks b = some blk) (hsz : sizeofTy tags el = 1)
    (h1 : 0 ≤ o1.toInt) (h1' : o1.toInt ≤ blk.size) (h2 : 0 ≤ o2.toInt) (h2' : o2.toInt ≤ blk.size) :
    evalPtrDiff cfg tags m (.ptr b o1) (.ptr b o2) el =
      some (.int .i64 (BitVec.ofInt 64 (o1.toInt - o2.toInt))) := by
  have hsl := blk.sizeLt
  rw [ptrDiffLimit_val] at hsl
  have hsz' : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz]; rfl
  unfold evalPtrDiff
  simp only [beq_self_eq_true, guard_true, hb, hsz', bind, Option.bind, Int.emod_one, Int.ediv_one]
  have hc : (0 ≤ o1.toInt ∧ o1.toInt ≤ blk.size ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ blk.size) :=
    ⟨h1, h1', h2, h2'⟩
  simp only [hc, decide_true, Bool.and_self, guard_true]
  rw [ofIntExact_signed rfl]
  · rfl
  · simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits, IntKind.signed]
    simp
    omega

theorem ptrCmp_raw {m : Mem} {b : BlockId} {blk : Block}
    {o1 o2 : Int64} {op : BinOp} (hb : m.blocks b = some blk)
    (h1 : 0 ≤ o1.toInt) (h1' : o1.toInt ≤ blk.size) (h2 : 0 ≤ o2.toInt) (h2' : o2.toInt ≤ blk.size)
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    evalPtrCmp m op (.ptr b o1) (.ptr b o2) =
      some (.int .i32 (if cmpOrd op o1.toInt o2.toInt then 1 else 0)) := by
  have hc : (0 ≤ o1.toInt ∧ o1.toInt ≤ blk.size ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ blk.size) :=
    ⟨h1, h1', h2, h2'⟩
  rcases hop with rfl | rfl | rfl | rfl <;>
  · unfold evalPtrCmp
    simp only [beq_self_eq_true, guard_true, hb, bind, Option.bind, hc, decide_true,
      Bool.and_self, pure]

theorem Region.ptrDiff {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o0 : Int64}
    {len i j : Nat} {el : CTy} (h : Region m b o0 len) (hsz : sizeofTy tags el = 1)
    (hi : i ≤ len) (hj : j ≤ len) :
    evalPtrDiff cfg tags m (bp b o0 i) (bp b o0 j) el =
      some (.int .i64 (BitVec.ofInt 64 ((i : Int) - j))) := by
  have hti := h.toInt hi
  have htj := h.toInt hj
  obtain ⟨blk, hb, h0, hle, _⟩ := h
  unfold bp
  rw [ptrDiff_raw hb hsz (by omega) (by omega) (by omega) (by omega), hti, htj]
  congr 3
  omega

theorem Region.ptrCmp {m : Mem} {b : BlockId} {o0 : Int64} {len i j : Nat} {op : BinOp}
    (h : Region m b o0 len) (hi : i ≤ len) (hj : j ≤ len)
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    evalPtrCmp m op (bp b o0 i) (bp b o0 j) =
      some (.int .i32 (if cmpOrd op (i : Int) j then 1 else 0)) := by
  have hti := h.toInt hi
  have htj := h.toInt hj
  obtain ⟨blk, hb, h0, hle, _⟩ := h
  unfold bp
  rw [ptrCmp_raw hb (by omega) (by omega) (by omega) (by omega) hop, hti, htj]
  have hcmp : cmpOrd op (o0.toInt + i) (o0.toInt + j) = cmpOrd op (i : Int) j := by
    rcases hop with rfl | rfl | rfl | rfl <;> simp [cmpOrd]
  rw [hcmp]

theorem Region.bp_beq {m : Mem} {b : BlockId} {o0 : Int64} {len i j : Nat} (h : Region m b o0 len)
    (hi : i ≤ len) (hj : j ≤ len) :
    (Int64.ofInt (o0.toInt + i) == Int64.ofInt (o0.toInt + j)) = decide (i = j) := by
  have hti := h.toInt hi
  have htj := h.toInt hj
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Int64.ofInt (o0.toInt + i) ≠ Int64.ofInt (o0.toInt + j) := by
      intro heq
      have := congrArg Int64.toInt heq
      rw [hti, htj] at this
      omega
    rw [beq_false_of_ne hne]
    simp [hij]

theorem Region.readByte {tags : TypeEnv} {m : Mem} {b : BlockId} {o0 : Int64} {len i : Nat}
    {el : CTy} {k : IntKind} (h : Region m b o0 len) (hi : i < len)
    (hel : el.unqual = .int k) (hk : k.bytes = 1) (ha : k.align = 1) :
    ∃ bv, Sem.readVal tags m b (Int64.ofInt (o0.toInt + i)) el = some (.int k bv) := by
  have hti := h.toInt (Nat.le_of_lt hi)
  obtain ⟨blk, hb, h0, hle, hby⟩ := h
  obtain ⟨u, hu⟩ := hby i hi
  refine readVal_byte hel hk ha hb (by rw [hti]; omega) (by rw [hti]; omega) ⟨u, ?_⟩
  rw [hti, ← hu]
  congr 1
  omega

/-! ### VC Steps on Pointers -/

theorem vcBinary_ptrCmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp} {p q v : Val}
    {t1 t2 : CTy} {K : Val → CTy → Prop} (ht : t1.isPtr = true)
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) (hc : evalPtrCmp m op p q = some v)
    (hp : ∃ b o, p = .ptr b o) :
    vcBinary cfg tags m op p t1 q t2 K = K v (.int .i32) := by
  obtain ⟨b, o, rfl⟩ := hp
  have hne : (op == .eq || op == .ne) = false := by
    rcases hop with rfl | rfl | rfl | rfl <;> rfl
  unfold vcBinary
  have happ : Sem.applyBinary cfg tags m op (.ptr b o) t1 q t2 = some (v, .int .i32) := by
    unfold Sem.applyBinary
    simp only [ht, Bool.true_or, ↓reduceIte]
    rcases hop with rfl | rfl | rfl | rfl <;> simp [hc]
  cases t1.intKind? <;> cases t2.intKind? <;>
    simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, happ]

theorem vcBinary_ptrDiff {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p q v : Val}
    {t1 t2 el : CTy} {K : Val → CTy → Prop} (ht1 : t1.unqual = .ptr el) (ht2 : t2.isPtr = true)
    (hd : evalPtrDiff cfg tags m p q el = some v) (hp : ∃ b o, p = .ptr b o) :
    vcBinary cfg tags m .sub p t1 q t2 K = K v (.int .i64) := by
  obtain ⟨b, o, rfl⟩ := hp
  have ht1p : t1.isPtr = true := by
    unfold CTy.isPtr; rw [ht1]
  unfold vcBinary
  have happ : Sem.applyBinary cfg tags m .sub (.ptr b o) t1 q t2 = some (v, .int .i64) := by
    unfold Sem.applyBinary
    simp [ht1p, ht2, ht1, hd]
  have hne : (BinOp.sub == .eq || BinOp.sub == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;>
    simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, happ]

/-- The function name `x` in a call: not a variable, not an enumerator, a prototype. -/
theorem vcVarCont_fn {prog : Prog} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {ret : CTy} {ps : List CTy} {va : Bool}
    (hstk : stk.lookup x = none) (hb : baseEnv.lookup x = none)
    (he : Sem.enumConst? prog.tags x = none) (hp : prog.fnProtos x = some (ret, ps, va)) :
    vcVarCont prog baseEnv r stk m os mv mh x K none =
      K (.fnPtr x) (.fnPtr ret ps va) { regs := r, stack := stk, mem := m, os := os } mv mh := by
  rw [vcVarCont_none]
  simp only [hstk, hb, he, hp]

/-! ## 3. Cells -/

/-- An 8-byte, aligned, writable variable at offset 0 of block `cb` holding the pointer `v`. -/
def Cell (m : Mem) (cb : BlockId) (ty : CTy) (v : Val) : Prop :=
  ∃ blk, m.blocks cb = some blk ∧ blk.perm = .rw ∧ Mem.inBounds blk 0 8 = true ∧
    Mem.isAligned blk 0 8 = true ∧ ∀ tags, Sem.readVal tags m cb 0 ty = some v

/-- A 4-byte, aligned, writable `int` variable at offset 0 of block `cb`. -/
def ICell (m : Mem) (cb : BlockId) : Prop :=
  ∃ blk, m.blocks cb = some blk ∧ blk.perm = .rw ∧ Mem.inBounds blk 0 4 = true ∧
    Mem.isAligned blk 0 4 = true

theorem Cell.of_blocks_eq {m m' : Mem} {cb : BlockId} {ty : CTy} {v : Val}
    (heq : m'.blocks cb = m.blocks cb) (h : Cell m cb ty v) : Cell m' cb ty v := by
  obtain ⟨blk, hb, hp, hin, hal, hrd⟩ := h
  exact ⟨blk, heq.trans hb, hp, hin, hal, fun tags => by rw [readVal_of_blocks_eq heq]; exact hrd tags⟩

theorem Cell.isSome {m : Mem} {cb : BlockId} {ty : CTy} {v : Val} (h : Cell m cb ty v) :
    (m.blocks cb).isSome = true := by
  obtain ⟨blk, hb, _⟩ := h
  simp [hb]

theorem ICell.of_blocks_eq {m m' : Mem} {cb : BlockId}
    (heq : m'.blocks cb = m.blocks cb) (h : ICell m cb) : ICell m' cb := by
  obtain ⟨blk, hb, h1⟩ := h
  exact ⟨blk, heq.trans hb, h1⟩

theorem ICell.isSome {m : Mem} {cb : BlockId} (h : ICell m cb) : (m.blocks cb).isSome = true := by
  obtain ⟨blk, hb, _⟩ := h
  simp [hb]

/-- Storing a pointer into a cell. -/
theorem Cell.write {m : Mem} {cb : BlockId} {ty el : CTy} {v : Val} {pb : BlockId} {po : Int64}
    (h : Cell m cb ty v) (hty : ty.unqual = .ptr el) (hnc : ty.isConst = false) :
    ∃ m', Sem.writeVal m cb 0 ty (.ptr pb po) = some m' ∧ Cell m' cb ty (.ptr pb po) ∧
      m'.nextBlock = m.nextBlock ∧ (∀ b, b ≠ cb → m'.blocks b = m.blocks b) ∧
      ∀ blk, m.blocks cb = some blk → ∃ blk', m'.blocks cb = some blk' ∧ BlockMetaEq blk blk' := by
  obtain ⟨blk, hb, hp, hin, hal, _⟩ := h
  obtain ⟨m', hw⟩ := writeVal_ptr_some hnc hty hb hp hal hin (Or.inr ⟨pb, po, rfl⟩)
  have hwb : m.writeBytes cb 0 (Mem.encodePtr pb po) = some m' := by
    unfold Sem.writeVal at hw
    simpa [hnc, hb, hty, hal, bind, Option.bind] using hw
  have hblk' := writeBytes_blocks_eq hb hwb
  refine ⟨m', hw, ⟨_, hblk', hp, ?_, ?_, fun tags => ?_⟩, writeBytes_nextBlock hwb,
    fun b hne => writeBytes_blocks_ne hwb hne, fun blk0 hb0 => ?_⟩
  · simpa [Mem.inBounds] using hin
  · simpa [Mem.isAligned] using hal
  · have hrd := readBytes_writeBytes_same hb hwb
    have hlen : (Mem.encodePtr pb po).length = 8 := rfl
    rw [hlen] at hrd
    unfold Sem.readVal
    rw [hty]
    simp only [hblk', bind, Option.bind, hrd, decodePtr_encodePtr, pure]
    have hal' : Mem.isAligned { blk with bytes := (fun i =>
        if (0 : Int64).toInt.toNat ≤ i ∧ i < (0 : Int64).toInt.toNat + (Mem.encodePtr pb po).length then
          (Mem.encodePtr pb po)[i - (0 : Int64).toInt.toNat]?.getD .undef
        else blk.bytes i) } 0 8 = true := by
      simpa [Mem.isAligned] using hal
    simp only [hal', guard_true]
  · rw [hb] at hb0
    cases hb0
    exact ⟨_, hblk', rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Frames -/

/-- Only the blocks `cs` changed (keeping their metadata); no block was freed or reused. -/
def Frame (m m' : Mem) (cs : List BlockId) : Prop :=
  m.nextBlock ≤ m'.nextBlock ∧ (∀ b, b ∉ cs → m'.blocks b = m.blocks b) ∧
  ∀ b ∈ cs, ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk'

theorem Frame.refl (m : Mem) (cs : List BlockId) : Frame m m cs :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ blk hb => ⟨blk, hb, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Frame.of_memUnchanged {m m' : Mem} (cs : List BlockId) (h : MemUnchanged m m') :
    Frame m m' cs :=
  ⟨h.1, fun b _ => h.2 b, fun b _ blk hb => ⟨blk, (h.2 b).trans hb, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Frame.mono {m m' : Mem} {cs cs' : List BlockId} (hsub : ∀ b ∈ cs, b ∈ cs')
    (h : Frame m m' cs) : Frame m m' cs' := by
  refine ⟨h.1, fun b hb => h.2.1 b (fun hm => hb (hsub b hm)), fun b _ blk hb => ?_⟩
  by_cases hm : b ∈ cs
  · exact h.2.2 b hm blk hb
  · exact ⟨blk, (h.2.1 b hm).trans hb, rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.trans {m1 m2 m3 : Mem} {cs : List BlockId} (h12 : Frame m1 m2 cs)
    (h23 : Frame m2 m3 cs) : Frame m1 m3 cs := by
  refine ⟨Nat.le_trans h12.1 h23.1, fun b hb => (h23.2.1 b hb).trans (h12.2.1 b hb),
    fun b hb blk h1 => ?_⟩
  obtain ⟨blk2, h2, hm2⟩ := h12.2.2 b hb blk h1
  obtain ⟨blk3, h3, hm3⟩ := h23.2.2 b hb blk2 h2
  exact ⟨blk3, h3, hm3.1.trans hm2.1, hm3.2.1.trans hm2.2.1, hm3.2.2.1.trans hm2.2.2.1,
    hm3.2.2.2.1.trans hm2.2.2.2.1, hm3.2.2.2.2.trans hm2.2.2.2.2⟩

theorem Frame.of_write {m m' : Mem} {cb : BlockId} {cs : List BlockId} (hcb : cb ∈ cs)
    (hnext : m'.nextBlock = m.nextBlock) (hne : ∀ b, b ≠ cb → m'.blocks b = m.blocks b)
    (hmeta : ∀ blk, m.blocks cb = some blk → ∃ blk', m'.blocks cb = some blk' ∧ BlockMetaEq blk blk') :
    Frame m m' cs := by
  refine ⟨Nat.le_of_eq hnext.symm, fun b hb => hne b (fun h => hb (h ▸ hcb)), fun b _ blk hb => ?_⟩
  by_cases h : b = cb
  · subst h; exact hmeta blk hb
  · exact ⟨blk, (hne b h).trans hb, rfl, rfl, rfl, rfl, rfl⟩

/-- `Frame` after dropping the caller's register blocks (`CallContract.post_drop`). -/
theorem Frame.drop {m_clean m m_after : Mem} {bs cs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hcs : ∀ c ∈ cs, (m_clean.blocks c).isSome = true)
    (h : Frame m m_after cs) : Frame m_clean (dropBlks m_after bs) cs := by
  refine ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hslot.next_le h.1, fun b hb => ?_,
    fun b hb blk hbc => ?_⟩
  · by_cases hm : b ∈ bs
    · rw [dropBlks_blocks_mem _ _ hm, hslot.abs_clean b hm]
    · rw [dropBlks_blocks_not_mem _ _ hm, h.2.1 b hb, hslot.agree b hm]
  · have hnot := hslot.not_mem_of_isSome (hcs b hb)
    rw [dropBlks_blocks_not_mem _ _ hnot]
    exact h.2.2 b hb blk (hslot.blocks_eq_of_some hbc)

/-! ## 5. The Table -/

/-- The type of `multibyte_length_table`. -/
def tblTy : CTy := .array (.const_ (.int .i8)) (some 16)

/-- The block `bt` of `multibyte_length_table` holds 16 initialised bytes from offset 0. -/
def TableReady (m : Mem) (bt : BlockId) : Prop := Region m bt 0 16

/-! ## 6. The Program -/

/-- Function and prototype names needed by the lookup proof. -/
def lookupFunctionNames : List String :=
  ["GetMultibyteLength", "NextPos", "GetNextOffset", "IsEOL", "IsMatchUnchecked",
    "IsMatch", "IsEndCharMatch", "GetReturnValue", "LookupStringInFixedSet", "GetUtfMode"]

/-- Facts needed by lookup proofs, independent of unrelated linked globals. -/
structure ProgFacts (prog : Prog) (bt : BlockId) : Prop where
  fns : ∀ s, s ∈ lookupFunctionNames →
    prog.fns s = (progOfTUs Libpsl.lookupFiles).fns s
  protos : ∀ s, s ∈ lookupFunctionNames →
    prog.fnProtos s = (progOfTUs Libpsl.lookupFiles).fnProtos s
  enumNone : ∀ s, s ∈ lookupFunctionNames → Sem.enumConst? prog.tags s = none
  statics : ∀ s, prog.fnStatics s = []
  table : prog.globalEnv.lookup "multibyte_length_table" = some (bt, tblTy)
  errno : ∃ eb, prog.globalEnv.lookup "errno" = some (eb, .int .i32)
  noFunctionShadow : ∀ name, name ∈ lookupFunctionNames → prog.globalEnv.lookup name = none

theorem ProgFacts.fn_of_mem {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {name : String} (hname : name ∈ lookupFunctionNames) :
    prog.fns name = (progOfTUs Libpsl.lookupFiles).fns name := hP.fns name hname

theorem ProgFacts.proto_of_mem {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {name : String} (hname : name ∈ lookupFunctionNames) :
    prog.fnProtos name = (progOfTUs Libpsl.lookupFiles).fnProtos name := hP.protos name hname

theorem ProgFacts.enum_none_of_mem {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {name : String} (hname : name ∈ lookupFunctionNames) : Sem.enumConst? prog.tags name = none :=
  hP.enumNone name hname

/-! ## 7. Function Specifications -/

/-- `const unsigned char *` and `const char *`. -/
abbrev u8p : CTy := (CTy.int .u8).const_.ptr
abbrev i8p : CTy := (CTy.int .i8).const_.ptr

def NullOrPtr (v : Val) : Prop := v = .null ∨ ∃ b o, v = .ptr b o

/-- `multibyte_start`: null, or a byte of the key before its end. -/
def MbOk (kb : BlockId) (k0 : Int64) (KL : Nat) (v : Val) : Prop :=
  v = .null ∨ ∃ jm, jm < KL ∧ v = bp kb k0 jm

/-- A function returning `int` that changes no memory. -/
def PureIntPost (m : Mem) (rv : Val) (m' : Mem) : Prop :=
  MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r

def gmlPre (bt : BlockId) (m : Mem) (args : List Val) : Prop :=
  TableReady m bt ∧ ∃ c, args = [.int .i8 c]

def isEOLPre (m : Mem) (args : List Val) : Prop :=
  ∃ gb g0 L i, Region m gb g0 L ∧ i ≤ L ∧ args = [bp gb g0 i, bp gb g0 L]

def imuPre (bt : BlockId) (m : Mem) (args : List Val) : Prop :=
  TableReady m bt ∧ ∃ c kb k0 KL j mb, args = [.int .u8 c, bp kb k0 j, mb] ∧
    Region m kb k0 KL ∧ j < KL ∧ NullOrPtr mb

/-- `IsMatch` and `IsEndCharMatch`. -/
def matchPre (bt : BlockId) (m : Mem) (args : List Val) : Prop :=
  TableReady m bt ∧ ∃ gb g0 L i kb k0 KL j mb, args = [bp gb g0 i, bp gb g0 L, bp kb k0 j, mb] ∧
    Region m gb g0 L ∧ i ≤ L ∧ Region m kb k0 KL ∧ j < KL ∧ NullOrPtr mb

/-- A nonzero result means `offset < end`. -/
def matchPost (m : Mem) (args : List Val) (rv : Val) (m' : Mem) : Prop :=
  MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r ∧
    (r ≠ 0 → ∃ b o e rest, args = .ptr b o :: .ptr b e :: rest ∧ o.toInt < e.toInt)

def grvPre (m : Mem) (args : List Val) : Prop :=
  ∃ gb g0 L i mb rb, args = [bp gb g0 i, bp gb g0 L, mb, .ptr rb 0] ∧
    Region m gb g0 L ∧ i ≤ L ∧ NullOrPtr mb ∧ ICell m rb

/-- Only `*return_value` changes; a nonzero result means it was set. -/
def grvPost (m : Mem) (args : List Val) (rv : Val) (m' : Mem) : Prop :=
  ∃ r, rv = .int .i32 r ∧ ∀ a1 a2 a3 rb, args = [a1, a2, a3, .ptr rb 0] →
    Frame m m' [rb] ∧ (ICell m rb → ICell m' rb) ∧
    (r ≠ 0 → ∃ v, ∀ tags, Sem.readVal tags m' rb 0 (.int .i32) = some (.int .i32 v))

/-- The state `NextPos(&offset, &key, &multibyte_start)` reads. -/
def NPShape (m : Mem) (bt oB kB mB gb : BlockId) (g0 : Int64) (L i : Nat) (kb : BlockId)
    (k0 : Int64) (KL j : Nat) (mbv : Val) : Prop :=
  Region m gb g0 L ∧ i < L ∧ Region m kb k0 KL ∧ j < KL ∧
  Cell m oB u8p (bp gb g0 i) ∧ Cell m kB i8p (bp kb k0 j) ∧ Cell m mB i8p mbv ∧ MbOk kb k0 KL mbv ∧
  oB ≠ kB ∧ oB ≠ mB ∧ kB ≠ mB ∧
  (∀ c ∈ [oB, kB, mB], c ≠ gb ∧ c ≠ kb ∧ c ≠ bt)

def nextPosPre (bt : BlockId) (m : Mem) (args : List Val) : Prop :=
  TableReady m bt ∧ ∃ oB kB mB, args = [.ptr oB 0, .ptr kB 0, .ptr mB 0] ∧
    ∃ gb g0 L i kb k0 KL j mbv, NPShape m bt oB kB mB gb g0 L i kb k0 KL j mbv

/-- `offset` moves one byte; `key` stays within the key; `multibyte_start` stays valid. -/
def nextPosPost (bt : BlockId) (m : Mem) (args : List Val) (rv : Val) (m' : Mem) : Prop :=
  rv = .void ∧ ∀ oB kB mB, args = [.ptr oB 0, .ptr kB 0, .ptr mB 0] →
    Frame m m' [oB, kB, mB] ∧
    ∀ gb g0 L i kb k0 KL j mbv, NPShape m bt oB kB mB gb g0 L i kb k0 KL j mbv →
      ∃ j' mbv', j' ≤ KL ∧ Cell m' oB u8p (bp gb g0 (i + 1)) ∧ Cell m' kB i8p (bp kb k0 j') ∧
        Cell m' mB i8p mbv' ∧ MbOk kb k0 KL mbv'

/-- The state `GetNextOffset(&pos, end, &offset)` reads. -/
def GNOShape (m : Mem) (pB oB gb : BlockId) (g0 : Int64) (L p o : Nat) : Prop :=
  pB ≠ oB ∧ pB ≠ gb ∧ oB ≠ gb ∧ Region m gb g0 L ∧ p ≤ L ∧ o ≤ L ∧
  Cell m pB u8p (bp gb g0 p) ∧ Cell m oB u8p (bp gb g0 o)

def gnoPre (m : Mem) (args : List Val) : Prop :=
  ∃ pB oB gb g0 L p o, args = [.ptr pB 0, bp gb g0 L, .ptr oB 0] ∧ GNOShape m pB oB gb g0 L p o

/-- `offset` only grows and `pos` grows when an offset was read; both stay in `[graph, end]`. -/
def gnoPost (m : Mem) (args : List Val) (rv : Val) (m' : Mem) : Prop :=
  ∃ r, rv = .int .i32 r ∧ ∀ pB oB e, args = [.ptr pB 0, e, .ptr oB 0] →
    Frame m m' [pB, oB] ∧
    ∀ gb g0 L p o, e = bp gb g0 L → GNOShape m pB oB gb g0 L p o →
      ∃ p' o', p' ≤ L ∧ o ≤ o' ∧ o' ≤ L ∧ (r ≠ 0 → p < p') ∧
        Cell m' pB u8p (bp gb g0 p') ∧ Cell m' oB u8p (bp gb g0 o')

/-! ## 8. From a Function VC to a `CallSpec` -/

/-- A `CallSpec` from a discharged `vcFn` VC with precondition `P`, postcondition `Q` (the OS state
is unchanged) and footprint `cs args`: the three stack-slot obligations of `CallContract` reduce
to `P` and `Q` surviving the addition and removal of the caller's register blocks. -/
def mkSpec {prog : Prog} {ext : ExtHandler} {specs : SpecEnv prog strictPointerConfig ext} (fn : FnDef)
    (ann : AnnStmt) (P : Mem → List Val → Prop) (Q : Mem → List Val → Val → Mem → Prop)
    (cs : List Val → List BlockId)
    (hfn : prog.fns fn.name = some fn) (herase : ann.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret : fn.retTy.isVoid = false ∨ (fn.retTy = .void ∧ ∀ m args rv m', Q m args rv m' → rv = .void))
    (hQext : ∀ m args rv m1 m2, m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      Q m args rv m1 → Q m args rv m2)
    (hPmono : ∀ bs m_clean m args, StackSlotExt bs m_clean m → P m_clean args → P m args)
    (hQdrop : ∀ bs m_clean m m_after args rv, StackSlotExt bs m_clean m → P m_clean args →
      Q m args rv m_after → Q m_clean args rv (dropBlks m_after bs))
    (hframe : ∀ m args rv m', P m args → Q m args rv m' → Frame m m' (cs args))
    (hcs : ∀ m args, P m args → ∀ c ∈ cs args, (m.blocks c).isSome = true)
    (hvc : vcFn prog strictPointerConfig specs fn ann (fun m _ args => P m args)
      (fun m os args rv m' os' => os' = os ∧ Q m args rv m'))
    (signature : internalContractOK fn = true := by rfl) :
    CallSpec prog strictPointerConfig ext :=
  CallSpec.of_vcFn_frame specs fn ann (fun m _ args => P m args)
    (fun m os args rv m' os' => os' = os ∧ Q m args rv m') hfn herase hsc
    (by
      rcases hret with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, fun _ _ _ _ _ _ hp => h2 _ _ _ _ hp.2⟩)
    (fun _ _ _ _ _ _ _ hle hblks hp => ⟨hp.1, hQext _ _ _ _ _ hle hblks hp.2⟩)
    (fun bs hnb habs hag hlt hstk hp => hPmono bs _ _ _ ⟨hnb, habs, hag, hlt, hstk⟩ hp)
    (@fun _ _ _ _ _ args _ bs hnb habs hag hlt hstk hp hq => by
      have hslot : StackSlotExt bs _ _ := ⟨hnb, habs, hag, hlt, hstk⟩
      have hfr := hframe _ _ _ _ (hPmono bs _ _ _ hslot hp) hq.2
      have hcs' := hcs _ _ hp
      refine ⟨hfr.1, fun b hb blk hbm _ => ?_, fun b blk hbm hk => ?_⟩
      · have hnot : b ∉ cs args := fun hm => by
          have := hcs' b hm
          rw [habs b hb] at this
          cases this
        rw [hfr.2.1 b hnot, hbm]
      · by_cases hm : b ∈ cs args
        · obtain ⟨blk', h1, h2⟩ := hfr.2.2 b hm blk hbm
          exact ⟨blk', h1, h2.2.2.2.1.trans hk⟩
        · exact ⟨blk, (hfr.2.1 b hm).trans hbm, hk⟩)
    (fun bs hnb habs hag hlt hstk hp hq =>
      ⟨hq.1, hQdrop bs _ _ _ _ _ ⟨hnb, habs, hag, hlt, hstk⟩ hp hq.2⟩)
    hvc signature

/-- `sp` is the spec of `fn` with precondition `P` and postcondition `Q` (OS state unchanged). A
caller's VC is proved against any spec environment with such entries for its callees. -/
def SpecIs {prog : Prog} {ext : ExtHandler} (sp : CallSpec prog strictPointerConfig ext) (fn : FnDef)
    (P : Mem → List Val → Prop) (Q : Mem → List Val → Val → Mem → Prop) : Prop :=
  sp.sym = fn.name ∧ sp.paramTys = fn.params.map (·.ty) ∧ sp.retTy = fn.retTy ∧
  sp.variadic = fn.variadic ∧ sp.pre = (fun m _ args => P m args) ∧
  sp.post = (fun m os args rv m' os' => os' = os ∧ Q m args rv m')

/-- `mkSpec` for a function that changes no memory and whose result is described by `R`. -/
def mkPureSpec {prog : Prog} {ext : ExtHandler} {specs : SpecEnv prog strictPointerConfig ext} (fn : FnDef)
    (ann : AnnStmt) (P : Mem → List Val → Prop) (R : List Val → Val → Prop)
    (hfn : prog.fns fn.name = some fn) (herase : ann.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true) (hret : fn.retTy.isVoid = false)
    (hPmono : ∀ bs m_clean m args, StackSlotExt bs m_clean m → P m_clean args → P m args)
    (hvc : vcFn prog strictPointerConfig specs fn ann (fun m _ args => P m args)
      (fun m os args rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ R args rv)))
    (signature : internalContractOK fn = true := by rfl) :
    CallSpec prog strictPointerConfig ext :=
  mkSpec fn ann P (fun m args rv m' => MemUnchanged m m' ∧ R args rv) (fun _ => []) hfn herase hsc
    (Or.inl hret)
    (fun _ _ _ _ _ hle hblks hq => ⟨⟨Nat.le_trans hq.1.1 hle, fun b => (hblks b).trans (hq.1.2 b)⟩, hq.2⟩)
    hPmono
    (fun _ _ _ _ _ _ hslot _ hq =>
      ⟨MemUnchanged.post_drop hslot.next_le hslot.abs_clean hslot.agree hq.1, hq.2⟩)
    (fun _ _ _ _ _ hq => Frame.of_memUnchanged _ hq.1)
    (fun _ _ _ _ h => by cases h)
    hvc signature

theorem Region.of_slot {bs : List BlockId} {m_clean m : Mem} {b : BlockId} {o0 : Int64} {len : Nat}
    (hslot : StackSlotExt bs m_clean m) (h : Region m_clean b o0 len) : Region m b o0 len := by
  obtain ⟨blk, hb, h1⟩ := h
  exact ⟨blk, hslot.blocks_eq_of_some hb, h1⟩

theorem Cell.of_slot {bs : List BlockId} {m_clean m : Mem} {cb : BlockId} {ty : CTy} {v : Val}
    (hslot : StackSlotExt bs m_clean m) (h : Cell m_clean cb ty v) : Cell m cb ty v :=
  Cell.of_blocks_eq (hslot.agree cb (hslot.not_mem_of_isSome h.isSome)) h

theorem ICell.of_slot {bs : List BlockId} {m_clean m : Mem} {cb : BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : ICell m_clean cb) : ICell m cb := by
  obtain ⟨blk, hb, h1⟩ := h
  exact ⟨blk, hslot.blocks_eq_of_some hb, h1⟩

/-- A block the caller's memory has keeps its contents when the caller's register blocks go. -/
theorem dropBlks_blocks_of_isSome {bs : List BlockId} {m_clean m m_after : Mem} {b : BlockId}
    (hslot : StackSlotExt bs m_clean m) (h : (m_clean.blocks b).isSome = true) :
    (dropBlks m_after bs).blocks b = m_after.blocks b :=
  dropBlks_blocks_not_mem _ _ (hslot.not_mem_of_isSome h)

theorem mkSpec_is {prog : Prog} {ext : ExtHandler} {specs : SpecEnv prog strictPointerConfig ext} {fn : FnDef}
    {ann : AnnStmt} {P : Mem → List Val → Prop} {Q : Mem → List Val → Val → Mem → Prop}
    {cs : List Val → List BlockId} {hfn herase hsc hret hQext hPmono hQdrop hframe hcs hvc signature} :
    SpecIs (@mkSpec prog ext specs fn ann P Q cs hfn herase hsc hret hQext hPmono hQdrop hframe hcs hvc signature)
      fn P Q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mkPureSpec_is {prog : Prog} {ext : ExtHandler} {specs : SpecEnv prog strictPointerConfig ext} {fn : FnDef}
    {ann : AnnStmt} {P : Mem → List Val → Prop} {R : List Val → Val → Prop}
    {hfn herase hsc hret hPmono hvc signature} :
    SpecIs (@mkPureSpec prog ext specs fn ann P R hfn herase hsc hret hPmono hvc signature)
      fn P (fun m args rv m' => MemUnchanged m m' ∧ R args rv) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Libpsl.Proof
