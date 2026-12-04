import SepLogic.Rules

/-!
# Read-Only Byte Buffers (`SepLogic.Bytes`)

A buffer that a function only reads is not owned by it: it stays in the caller's frame
(`FnSpec.ro`), where it cannot change and may be shared freely. `FArr tags F b el len`
records that block `b` of the frame starts with `len` readable elements of type `el`.

The rules below cover pointers into such a buffer whose elements are one byte wide
(`char`, `unsigned char`, …): arithmetic, comparison, difference, dereference and
indexing. The pointer may point to any one-byte integer type, whatever the element type
the buffer is described with (a `char` buffer read through an `unsigned char *`). A pointer is always written `.ptr b (Int64.ofInt o)` with the byte offset
`o : Int`, and every side condition is linear arithmetic over `o`.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- Block `b` of the frame starts with `len` readable elements of type `el`. -/
def FArr (tags : TypeEnv) (F : PMem) (b : BlockId) (el : CTy) (len : Nat) : Prop :=
  ∃ blk, F b = some blk ∧ ArrBlk tags el len blk

theorem FArr.mono {tags : TypeEnv} {F F' : PMem} {b : BlockId} {el : CTy} {len : Nat}
    (h : FArr tags F b el len) (hsub : PMem.Sub F F') : FArr tags F' b el len := by
  obtain ⟨blk, hF, harr⟩ := h
  exact ⟨blk, hsub b blk hF, harr⟩

/-- A scalar type whose objects are one byte wide. -/
def ByteTy (el : CTy) (k : IntKind) : Prop := scalarKind? el = some (.int k) ∧ k.bytes = 1

theorem ByteTy.sizeof {el : CTy} {k : IntKind} (tags : TypeEnv) (h : ByteTy el k) :
    sizeofTy tags el = 1 := by
  rw [sizeofTy_scalar tags h.1]; exact h.2

theorem ByteTy.of_unqual {el ael : CTy} {k : IntKind} (h : ByteTy ael k)
    (hel : el.unqual = ael.unqual) : ByteTy el k := by
  refine ⟨?_, h.2⟩
  have := h.1
  unfold scalarKind? at this ⊢
  rw [hel]; exact this

theorem ofInt_off_toInt {o : Int} {n : Nat} (h0 : 0 ≤ o) (h1 : o ≤ n) (hn : n < ptrDiffLimit) :
    (Int64.ofInt o).toInt = o := by
  have : (n : Int) < 2 ^ 63 := by
    have := Int.ofNat_lt.mpr hn
    simpa [ptrDiffLimit] using this
  exact int64_ofInt_toInt (by omega) (by omega)

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- What the frame fact gives in the current memory. -/
theorem FArr.block {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {len : Nat} {m : Mem}
    {atoms : List HProp} (h : FArr tags F b el len) (hS : St m atoms F) :
    ∃ blk, m.blocks b = some blk ∧ ArrBlk tags el len blk := by
  obtain ⟨blk, hF, harr⟩ := h
  exact ⟨blk, hS.frame_block hF, harr⟩

/-- Reading a buffer of the frame does not conflict with modifications of owned atoms. -/
theorem FArr.no_conflict {tags : TypeEnv} {F : PMem} {b : BlockId} {el : CTy} {len : Nat} {m : Mem}
    {atoms : List HProp} {mods : ModSet} (h : FArr tags F b el len) (hS : St m atoms F)
    (hm : ModsOwned atoms mods) (off : Int64) (n : Nat) : mods.conflicts b off n = false := by
  obtain ⟨blk, hF, _⟩ := h
  exact hS.no_conflict_frame hF hm off n

/-! ## Pure facts about pointers into a byte buffer -/

theorem evalPtrAdd_bytes {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {el : CTy}
    {o idx : Int} {len : Nat}
    (hb : m.blocks b = some blk) (hsz : sizeofTy tags el = 1) (hlen : len ≤ blk.size)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + idx) (h3 : o + idx ≤ len) :
    evalPtrAdd cfg tags m (.ptr b (Int64.ofInt o)) el idx = some (.ptr b (Int64.ofInt (o + idx))) := by
  have hto : (Int64.ofInt o).toInt = o := ofInt_off_toInt h0 (by omega) blk.sizeLt
  have hle : o + idx ≤ (blk.size : Int) := by omega
  unfold evalPtrAdd
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · have hidx : idx = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hz).1
    subst hidx
    have ha : cfg.allowAddZeroAny = true := by simpa using hz
    simp [ha]
  · have hz' : (idx == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hz
    simp [hz', hb, hto, hsz, h2, hle, PtrOrigin.covers, bind, Option.bind]

theorem applyBinary_bptr_add {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {el pty ity : CTy} {iv : Val} {kk : IntKind} {o idx : Int} {len : Nat}
    (hb : m.blocks b = some blk) (hpty : pty.unqual = .ptr el) (hsz : sizeofTy tags el = 1)
    (hidx : valAsInt? iv = some (kk, idx)) (hlen : len ≤ blk.size)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + idx) (h3 : o + idx ≤ len) :
    applyBinary cfg tags m .add (.ptr b (Int64.ofInt o)) pty iv ity =
      some (.ptr b (Int64.ofInt (o + idx)), pty.unqual) := by
  have hp : pty.isPtr = true := by simp [CTy.isPtr, hpty]
  unfold applyBinary
  simp [hp, hpty, hidx, evalPtrAdd_bytes (cfg := cfg) hb hsz hlen h0 h1 h2 h3]

/-- The pointer comparison operators. -/
def isCmpOp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

theorem applyBinary_bptr_cmp {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {t1 t2 : CTy} {op : BinOp} {o1 o2 : Int} {len : Nat}
    (hb : m.blocks b = some blk) (ht1 : t1.isPtr = true) (hop : isCmpOp op = true)
    (hlen : len ≤ blk.size)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ len) (h2 : 0 ≤ o2) (h2' : o2 ≤ len) :
    applyBinary cfg tags m op (.ptr b (Int64.ofInt o1)) t1 (.ptr b (Int64.ofInt o2)) t2 =
      some (.int .i32 (if cmpOrd op o1 o2 then 1 else 0), .int .i32) := by
  have ht1' : (Int64.ofInt o1).toInt = o1 := ofInt_off_toInt h1 (by omega) blk.sizeLt
  have ht2' : (Int64.ofInt o2).toInt = o2 := ofInt_off_toInt h2 (by omega) blk.sizeLt
  have hl1 : o1 ≤ (blk.size : Int) := by omega
  have hl2 : o2 ≤ (blk.size : Int) := by omega
  have heq : (Int64.ofInt o1 == Int64.ofInt o2) = decide (o1 = o2) := by
    by_cases h : o1 = o2
    · subst h; simp
    · have : Int64.ofInt o1 ≠ Int64.ofInt o2 := by
        intro hc
        have := congrArg Int64.toInt hc
        rw [ht1', ht2'] at this
        exact h this
      simp [this, h]
  unfold applyBinary
  cases op <;> simp [isCmpOp] at hop <;>
    simp [ht1, evalPtrCmp, hb, ht1', ht2', h1, h2, hl1, hl2, heq, cmpOrd, bind, Option.bind]

theorem applyBinary_bptr_diff {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {el t1 t2 : CTy} {o1 o2 : Int} {len : Nat}
    (hb : m.blocks b = some blk) (ht1 : t1.unqual = .ptr el) (ht2 : t2.isPtr = true)
    (hsz : sizeofTy tags el = 1) (hlen : len ≤ blk.size)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ len) (h2 : 0 ≤ o2) (h2' : o2 ≤ len) :
    applyBinary cfg tags m .sub (.ptr b (Int64.ofInt o1)) t1 (.ptr b (Int64.ofInt o2)) t2 =
      some (.int .i64 (BitVec.ofInt 64 (o1 - o2)), .int .i64) := by
  have ht1' : (Int64.ofInt o1).toInt = o1 := ofInt_off_toInt h1 (by omega) blk.sizeLt
  have ht2' : (Int64.ofInt o2).toInt = o2 := ofInt_off_toInt h2 (by omega) blk.sizeLt
  have hp : t1.isPtr = true := by simp [CTy.isPtr, ht1]
  have hl1 : o1 ≤ (blk.size : Int) := by omega
  have hl2 : o2 ≤ (blk.size : Int) := by omega
  have hsl : (blk.size : Int) < 9223372036854775808 := by
    have := Int.ofNat_lt.mpr blk.sizeLt
    simpa [ptrDiffLimit] using this
  have hr : IntKind.i64.inRange (o1 - o2) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  unfold applyBinary
  simp [hp, ht2, ht1, evalPtrDiff, PtrOrigin.covers, hb, ht1', ht2', h1, h2, hl1, hl2, hsz, ofIntExact, hr,
    IntKind.signed, IntKind.bits, bind, Option.bind]

/-- Reading a one-byte integer object whose byte is concrete: the value is zero exactly
when the byte is. -/
theorem readVal_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {ty : CTy}
    {k : IntKind} {o : Int} {u : UInt8}
    (hb : m.blocks b = some blk) (hby : ByteTy ty k) (h0 : 0 ≤ o) (h1 : o.toNat < blk.size)
    (hu : blk.bytes o.toNat = .byte u) :
    ∃ x : BitVec k.bits, readVal tags m b (Int64.ofInt o) ty = some (.int k x) ∧
      (x.toNat = 0 ↔ u = 0) := by
  obtain ⟨hsk, hk1⟩ := hby
  have hty : ty.unqual = .int k := by
    unfold scalarKind? at hsk
    cases hu' : ty.unqual <;> rw [hu'] at hsk <;> simp at hsk
    · rw [hsk]
    · -- an enumeration type is four bytes wide, not one
      rename_i isU
      subst hsk
      cases isU <;> exact absurd hk1 (by decide)
  have hto : (Int64.ofInt o).toInt = o :=
    ofInt_off_toInt (n := blk.size) h0 (by omega) blk.sizeLt
  have hin : o.toNat + 1 ≤ blk.size := by omega
  have hrb : m.readBytes b (Int64.ofInt o) 1 = some [.byte u] := by
    simp [Mem.readBytes, hb, Mem.inBounds, hto, h0, hin, hu, List.range_succ]
  have hal : Mem.isAligned blk (Int64.ofInt o) k.align = true := by
    simp [Mem.isAligned, IntKind.align, hk1, hto, h0, Nat.mod_one]
  refine ⟨BitVec.ofNat k.bits u.toNat, ?_, ?_⟩
  · unfold readVal
    simp [hty, CTy.intKind?, CTy.unqual, hb, hal, hrb, Mem.decodeInt, Mem.decodeInt.go, hk1, bind,
      Option.bind]
  · have hbits : k.bits = 8 := by
      cases k <;> simp [IntKind.bytes, IntKind.bits] at hk1 ⊢
    have hlt : u.toNat < 2 ^ k.bits := by rw [hbits]; exact u.toNat_lt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    constructor
    · intro h; exact UInt8.toNat_inj.mp (by simpa using h)
    · intro h; subst h; rfl

/-- A byte that can be read as a one-byte integer is a concrete byte. -/
theorem byte_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {ty : CTy}
    {k : IntKind} {o : Int} {v : Val}
    (hb : m.blocks b = some blk) (hby : ByteTy ty k) (h0 : 0 ≤ o) (h1 : o.toNat < blk.size)
    (hrd : readVal tags m b (Int64.ofInt o) ty = some v) :
    ∃ u : UInt8, blk.bytes o.toNat = .byte u := by
  obtain ⟨hsk, hk1⟩ := hby
  have hty : ty.unqual = .int k := by
    unfold scalarKind? at hsk
    cases hu' : ty.unqual <;> rw [hu'] at hsk <;> simp at hsk
    · rw [hsk]
    · -- an enumeration type is four bytes wide, not one
      rename_i isU
      subst hsk
      cases isU <;> exact absurd hk1 (by decide)
  have hto : (Int64.ofInt o).toInt = o :=
    ofInt_off_toInt (n := blk.size) h0 (by omega) blk.sizeLt
  have hin : o.toNat + 1 ≤ blk.size := by omega
  have hrb : m.readBytes b (Int64.ofInt o) 1 = some [blk.bytes o.toNat] := by
    simp [Mem.readBytes, hb, Mem.inBounds, hto, h0, hin, List.range_succ]
  cases hbyte : blk.bytes o.toNat with
  | byte u => exact ⟨u, rfl⟩
  | undef | ptrFrag _ _ _ | fnFrag _ _ =>
    exfalso
    unfold readVal at hrd
    simp [hty, CTy.intKind?, CTy.unqual, hb, hrb, hbyte, Mem.decodeInt, Mem.decodeInt.go, hk1, bind,
      Option.bind] at hrd
    generalize (guard (Mem.isAligned blk (Int64.ofInt o) k.align = true) : Option Unit) = gd at hrd
    cases gd <;> simp at hrd

/-- Reading the byte at offset `o`, through any one-byte integer type. -/
theorem readVal_bytes {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {el ael : CTy}
    {ka k : IntKind} {o : Int} {len : Nat}
    (hb : m.blocks b = some blk) (harr : ArrBlk tags ael len blk) (hby : ByteTy ael ka)
    (hel : ByteTy el k) (h0 : 0 ≤ o) (h1 : o < len) :
    ∃ x : BitVec k.bits, readVal tags m b (Int64.ofInt o) el = some (.int k x) := by
  obtain ⟨v, hrd⟩ := harr.2 o.toNat (by omega) m b hb
  rw [hby.sizeof tags, Int.toNat_of_nonneg h0] at hrd
  have hsz : o.toNat < blk.size := by have := harr.1; rw [hby.sizeof] at this; omega
  obtain ⟨u, hu⟩ := byte_of_readVal hb hby h0 hsz (by simpa using hrd)
  obtain ⟨x, hx, _⟩ := readVal_byte (tags := tags) hb hel h0 hsz hu
  exact ⟨x, hx⟩

/-- The integer an operand denotes, stated so that the answer is a plain term. -/
def IntOf (kk : IntKind) (bv : BitVec kk.bits) (idx : Int) : Prop :=
  (kk.signed = true ∧ idx = bv.toInt) ∨ (kk.signed = false ∧ idx = (bv.toNat : Int))

theorem IntOf.valAsInt {kk : IntKind} {bv : BitVec kk.bits} {idx : Int} (h : IntOf kk bv idx) :
    valAsInt? (.int kk bv) = some (kk, idx) := by
  rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> simp [valAsInt?, hs]

/-! ## Rules -/

/-- `p + i` and `p - i` are not distinguished by the rule: `idx` is the signed number of
elements added. -/
theorem SafeN.bptr_add {n : Nat} {ity pty el ael : CTy} {b : BlockId} {len : Nat}
    {kk ka k : IntKind} {bv : BitVec kk.bits} {o idx : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FArr prog.tags F b ael len) (hby : ByteTy ael ka)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + idx) (h3 : o + idx ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o + idx))) pty.unqual) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.binRhsF .add (.ptr b (Int64.ofInt o)) pty :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hab⟩ := harr.block hS
  have hlen : len ≤ blk.size := by have := hab.1; rw [hby.sizeof] at this; omega
  exact SafeN.binop
    (applyBinary_bptr_add hb hpty (hel.sizeof _) hidx.valAsInt hlen h0 h1 h2 h3) hk

/-- Comparison of two pointers into the same buffer. -/
theorem SafeN.bptr_cmp {n : Nat} {t1 t2 ael : CTy} {op : BinOp} {b : BlockId} {len : Nat}
    {k : IntKind} {o1 o2 : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FArr prog.tags F b ael len) (hby : ByteTy ael k)
    (ht1 : t1.isPtr = true) (hop : isCmpOp op = true)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ len) (h2 : 0 ≤ o2) (h2' : o2 ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if cmpOrd op o1 o2 then 1 else 0)) (.int .i32)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt o2)) t2)
        (.binRhsF op (.ptr b (Int64.ofInt o1)) t1 :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hab⟩ := harr.block hS
  have hlen : len ≤ blk.size := by have := hab.1; rw [hby.sizeof] at this; omega
  exact SafeN.binop (applyBinary_bptr_cmp hb ht1 hop hlen h1 h1' h2 h2') hk

/-- Difference of two pointers into the same buffer. -/
theorem SafeN.bptr_diff {n : Nat} {t1 t2 el ael : CTy} {b : BlockId} {len : Nat}
    {ka k : IntKind} {o1 o2 : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FArr prog.tags F b ael len) (hby : ByteTy ael ka)
    (ht1 : t1.unqual = .ptr el) (ht2 : t2.isPtr = true) (hel : ByteTy el k)
    (h1 : 0 ≤ o1) (h1' : o1 ≤ len) (h2 : 0 ≤ o2) (h2' : o2 ≤ len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i64 (BitVec.ofInt 64 (o1 - o2))) (.int .i64)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt o2)) t2)
        (.binRhsF .sub (.ptr b (Int64.ofInt o1)) t1 :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hab⟩ := harr.block hS
  have hlen : len ≤ blk.size := by have := hab.1; rw [hby.sizeof] at this; omega
  exact SafeN.binop
    (applyBinary_bptr_diff hb ht1 ht2 (hel.sizeof _) hlen h1 h1' h2 h2') hk

/-- `*p` for a pointer into a byte buffer of the frame. -/
theorem SafeN.bptr_deref {n : Nat} {pty el ael : CTy} {b : BlockId} {len : Nat}
    {ka k : IntKind} {o : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FArr prog.tags F b ael len) (hby : ByteTy ael ka)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hmods : mods.conflicts b (Int64.ofInt o) (sizeofTy prog.tags el) = false)
    (h0 : 0 ≤ o) (h1 : o < len)
    (hk : ∀ x : BitVec k.bits, SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt o)) pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨blk, hb, hab⟩ := harr.block hS
  obtain ⟨x, hrd⟩ := readVal_bytes hb hab hby hel h0 h1
  refine SafeN.of_exprPure ?_ (hk x)
  unfold stepExprPure
  simp [hpty, readSelection_scalar hel.1 hmods hrd]

/-- `p[i]` for a pointer into a byte buffer of the frame. -/
theorem SafeN.bptr_index {n : Nat} {ity pty el ael : CTy} {b : BlockId} {len : Nat}
    {kk ka k : IntKind} {bv : BitVec kk.bits} {o idx : Int} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (harr : FArr prog.tags F b ael len) (hby : ByteTy ael ka)
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : IntOf kk bv idx)
    (hmods : mods.conflicts b (Int64.ofInt (o + idx)) (sizeofTy prog.tags el) = false)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + idx) (h3 : o + idx < len)
    (hk : ∀ x : BitVec k.bits, SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) ity) (.indexIdxF .rval (.ptr b (Int64.ofInt o)) pty :: fs))
        ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hab⟩ := harr.block hS
  have hlen : len ≤ blk.size := by have := hab.1; rw [hby.sizeof] at this; omega
  obtain ⟨x, hrd⟩ := readVal_bytes hb hab hby hel h2 h3
  have hadd := evalPtrAdd_bytes (cfg := cfg) (tags := prog.tags) (el := el) hb
    (hel.sizeof _) hlen h0 h1 h2 (by omega : o + idx ≤ len)
  refine SafeN.of_exprPure ?_ (hk x)
  unfold stepExprPure
  simp only [hpty, hidx.valAsInt, hadd, readSelection_scalar hel.1 hmods hrd, bind,
    Option.bind]
  rfl

end

end C99.Logic
