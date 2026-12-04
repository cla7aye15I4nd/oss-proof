import SepLogic.PCM.AutoArith
import SepLogic.PCM.AutoStepExt

/-!
# Array Elements at a Computed Index (`SepLogic.PCM.AutoIndex`)

`pcm_step` reads `a[i]` only when `i` is a literal: the element is then a cell of the
assertion at a known offset. `pcm_step_index` steps `a[i]` where `i` is a value (a parameter, a
mask `x & 0x0F`, a shift `x >> 4`, a conversion `(unsigned char)c`, a sum `i + 1`), when the
assertion owns the array as a whole. It leaves goals of the shape `pcm_step` leaves (the new
assertion as `_hSt`, the continuation untouched) and fails at once anywhere but at the
positions below.

How an array is owned:

- **A byte array** (`unsigned char` / `char` elements): `BlockInfo b bm ∗ BytesAt b o q bs`, for
  a pointer `.ptr b (Int64.ofInt o)` at any offset and for a global table, whose address is
  `.ptr b 0` (the block of a global comes from a hypothesis
  `(prog.fnStatics "f" ++ prog.globalEnv).lookup "x" = some (b, ty)`). The element read is
  `bs.getD i 0` (`WP.index_read_bytes`). `BlockInfo` is what makes the address arithmetic
  defined: it gives the block's size (`PCMSt.bytesAt_bound`).
- **An array of wider scalars or of pointers**: `ArrayAt tags b o q ty vs` (`Atoms.lean`), the
  existing predicate whose `i`-th element is a `PointsTo` cell at `o + i * sizeof ty`; each
  cell carries its block's metadata, so no `BlockInfo` is needed. The element read is
  `vs.getD i .undef`, with `Canon` of it (`WP.index_read_arrayAt`).
- **A store `a[i] = v`** into a byte array owned as `BlockInfo b bm ∗ BytesAt b o Frac.full bs`
  with `bm.perm = .rw` in the context: the lvalue `a[i]` is `(b, o + i)`
  (`WP.index_lval_bytes`, which also hands the bound `i < bs.length` to the continuation) and
  the store replaces the byte (`WP.assign_bytes_u8`, the assertion then owns
  `bs.set i (UInt8.ofBitVec c)`; only `unsigned char` elements).
- **A store into an array of wider scalars or of pointers**, owned as
  `BlockInfo b bm ∗ ArrayAt tags b o Frac.full ty vs` with `bm.perm = .rw`: the lvalue is
  `(b, o + i * sizeof ty)` (`WP.index_lval_arrayAt`), the store gives `vs.set i cv`
  (`WP.assign_arrayAt`). `BlockInfo` is needed here, for the permission of the block.

After a store the assertion is the rule's result and the frame, which keeps its own copy of
`BlockInfo b bm`; the copy is removed, so that the paths of an `if` that do and do not store
own the same atoms where they join.

The index is the value `bv` of an integer kind `ik`: `i = bv.toNat` when `ik` is unsigned,
`i = bv.toInt.toNat` with `0 ≤ bv.toInt` when it is signed. The bound `i < length` (and
`0 ≤ bv.toInt`) is proved by `pcm_bound` from the context: a guard, a precondition, a mask, the
range of a converted `unsigned char`, a signed shift `x >> 4` (as floor division), a bound
computed from constants (`sizeof(a) / sizeof(a[0])`, folded to its value first). When it cannot
be proved the tactic fails with a message naming the bound it needs.

`sizeof` of an expression is stepped too (`WP.sizeof_expr`): the size of the type the semantics
gives the expression (`exprType?`), the type of a global taken from its `lookup` hypothesis.

Not covered: a pointer into the middle of an owned slice (the pointer must be at the offset the
`BytesAt` / `ArrayAt` atom starts at), a store of a `char` (`i8`) element into `BytesAt`, compound
assignments `a[i] op= v` and `a[i]++` (they read the place: the stepper's rules for those want a
cell).

`pcm_run` tries it where `pcm_step` fails.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

/-! ## 1. The size of the block from `BlockInfo` and an owned slice -/

/-- An owned non-empty slice lies inside its block: `o + bs.length ≤ bm.size`. -/
theorem PCMSt.raw_bound {m : Mem} {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List MemByte}
    {R : PProp} {F : Heaplet}
    (hne : 0 < bs.length)
    (hs : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o q bs ∗ R) F) :
    o + bs.length ≤ bm.size := by
  obtain ⟨_, ⟨_, hBR, hcM, rfl, rfl, _, hR, hcBR, rfl, rfl, _⟩, hH⟩ := hs
  have h1 := (hH.drop_right hcM).2.2.1 b bm (by simp [Heaplet.op, Heaplet.metaOnly])
  have ⟨hcMB, hcMBR⟩ := Heaplet.compat_op_right hcBR hcM
  have hHB : Heaplet.Holds m (Heaplet.bytesSlice b o q bs)
      (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.op hR F)) := by
    rw [← Heaplet.op_assoc] at hH
    have ht := hH.assoc_in hcMBR
    rw [Heaplet.op_comm hcMB] at ht
    exact ht.assoc_in hcMB.symm
  have e0 : (Heaplet.bytesSlice b o q bs).bytes (b, o + (bs.length - 1)) =
      some (q, bs[bs.length - 1]'(by omega)) := by
    unfold Heaplet.bytesSlice; dsimp only
    split
    · congr 2; simp
    · next h => exact absurd ⟨rfl, by omega, by omega⟩ h
  obtain ⟨blk, hlive, hlt, _⟩ := hHB.byte e0
  have hbm := h1.2 blk hlive
  have hsz : blk.size = bm.size := by
    have := congrArg BlockMeta.size hbm; simpa [BlockMeta.ofBlock] using this
  omega

theorem PCMSt.bytesAt_bound {m : Mem} {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hne : 0 < bs.length)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F) :
    o + bs.length ≤ bm.size := by
  have h := PCMSt.raw_bound (bs := bs.map .byte) (by simpa using hne) hs
  simpa using h

theorem list_getD_eq_getElem {α : Type _} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

section Index
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- Pointer arithmetic to element `i` of an array whose element `i` is owned. -/
theorem evalPtrAdd_elem {m : Mem} {b o i sz : Nat} {el : CTy} {blk : Block} {origin : Option PtrOrigin}
    (hszEl : sizeofTy prog.tags el = sz) (hszPos : 0 < sz)
    (hblk : m.blocks b = some blk) (hbound : o + i * sz + sz ≤ blk.size)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true := by first | rfl | assumption)
    (hend : PtrOrigin.covers origin ((o + i * sz : Nat) : Int) 0 = true := by first | rfl | assumption) :
    evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (o : Int)) origin) el (i : Int) =
      some (.ptr b (Int64.ofInt ((o + i * sz : Nat) : Int)) origin) := by
  have hoLt : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (sz : Int) := by rw [hszEl]; omega
  have ho : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofInt_nat_toInt hoLt
  have hcast : (o : Int) + (i : Int) * (sz : Int) = ((o + i * sz : Nat) : Int) := by push_cast; rfl
  unfold evalPtrAdd
  split
  · rename_i hz
    have hi : i = 0 := by simpa [Bool.and_eq_true] using ((Bool.and_eq_true _ _).mp hz).1
    subst i
    simp
  · have hphys : ((o + i * sz : Nat) : Int) ≤ blk.size := by omega
    have hlo : (0 : Int) ≤ ((o + i * sz : Nat) : Int) := by omega
    simp only [hblk, bind, Option.bind, ho, hmaxSz, hcast, hlo, hphys, decide_true, hstart,
      hend, Bool.and_self, guard_true, pure]

private theorem subscript_elem {m : Mem} {b o i sz : Nat} {el : CTy} {blk : Block} {origin bound}
    (hsz : sizeofTy prog.tags el = sz) (hpos : 0 < sz) (hblk : m.blocks b = some blk)
    (hphys : o + i * sz + sz ≤ blk.size) (hindex : SubscriptBound.containsIndex bound i)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true)
    (helem : PtrOrigin.covers origin ((o + i * sz : Nat) : Int) sz = true) :
    evalSubscript cfg prog.tags m (.ptr b (Int64.ofInt (o : Int)) origin) el (i : Int) bound false =
      some (.ptr b (Int64.ofInt ((o + i * sz : Nat) : Int)) origin) ∧
    PtrOrigin.covers origin (Int64.ofInt ((o + i * sz : Nat) : Int)).toInt (sizeofTy prog.tags el) = true := by
  refine ⟨?_, ?_⟩
  · rw [evalSubscript_of_containsIndex hindex]
    exact evalPtrAdd_elem hsz hpos hblk hphys hstart (covers_address_of_value helem)
  · rwa [int64_ofInt_nat_toInt (Nat.lt_of_le_of_lt (by omega) blk.sizeLt), hsz]

private theorem byte_subscript {m : Mem} {b o i : Nat} {bm : BlockMeta} {q bs R F el origin bound}
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F) (hi : i < bs.length)
    (hsz : sizeofTy prog.tags el = 1) (hindex : SubscriptBound.containsIndex bound i)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true)
    (helem : PtrOrigin.covers origin ((o + i : Nat) : Int) 1 = true) :
    evalSubscript cfg prog.tags m (.ptr b (Int64.ofInt (o : Int)) origin) el (i : Int) bound false =
      some (.ptr b (Int64.ofInt ((o + i : Nat) : Int)) origin) ∧
    PtrOrigin.covers origin (Int64.ofInt ((o + i : Nat) : Int)).toInt (sizeofTy prog.tags el) = true := by
  have hpos : 0 < bs.length := by omega
  have hphys := PCMSt.bytesAt_bound hpos hs
  obtain ⟨blk, hb, rfl⟩ := PCMSt.bytesAt_live hpos hs
  change o + bs.length ≤ blk.size at hphys
  simpa only [Nat.mul_one] using subscript_elem (cfg := cfg) hsz (by decide) hb
    (by simpa only [Nat.mul_one] using (show o + i + 1 ≤ blk.size by omega)) hindex hstart
    (by simpa only [Nat.mul_one] using helem)

/-! ## 2. Byte arrays: `BlockInfo b bm ∗ BytesAt b o q bs` -/

/-- **`a[i]` read from a byte array** (`unsigned char` or `char` elements) owned as
`BlockInfo b bm ∗ BytesAt b o q bs`, at an index `i` that is a value. -/
theorem WP.index_read_bytes {n : Nat} {b o i : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {origin : Option PtrOrigin} {bound : SubscriptBound} {off : Int64} {pty el ity : CTy} {ik k : IntKind} {bv : BitVec ik.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kc : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hel : el.unqual = .int k)
    (hk1 : k = .u8 ∨ k = .i8)
    (hs : PCMSt m ((BlockInfo b bm ∗ BytesAt b o q bs) ∗ R) F)
    (hoff : off = Int64.ofInt (o : Int))
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hi : i < bs.length)
    (hnomod : mods.conflicts b (Int64.ofInt ((o + i : Nat) : Int)) 1 = false)
    (hk : i < bs.length →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int k (BitVec.ofNat k.bits (bs.getD i 0).toNat)) el.decay) fs)
          ctx mods) env blks m os kc) Φ)
    (hindex : SubscriptBound.containsIndex bound i := by first | trivial | assumption | decide)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true := by first | rfl | assumption)
    (helem : PtrOrigin.covers origin ((o + i : Nat) : Int) 1 = true := by first | rfl | assumption) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .rval (.ptr b off origin) pty bound :: fs)) ctx mods)
        env blks m os kc) Φ := by
  subst hoff
  have hs := hs.conseq (psep_assoc _ _ _).mp
  have hsk : scalarKind? el = some (.int k) := by unfold scalarKind?; rw [hel]
  have hsz : sizeofTy prog.tags el = 1 := by
    rw [sizeofTy_scalar prog.tags hsk]; rcases hk1 with rfl | rfl <;> rfl
  obtain ⟨hsub, hfield⟩ := byte_subscript (cfg := cfg) hs hi hsz hindex hstart helem
  have hrd : readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
      some (.int k (BitVec.ofNat k.bits (bs[i]'hi).toNat)) := by
    have hEq : readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) el =
        readVal prog.tags m b (Int64.ofInt ((o + i : Nat) : Int)) (.int k) := by unfold readVal; dsimp only; rw [hel]; rfl
    rw [hEq]
    rcases hk1 with rfl | rfl
    · exact PCMSt.read_u8_bytesAt (prog := prog) hi hs.drop_left
    · exact PCMSt.read_i8_bytesAt (prog := prog) hi hs.drop_left
  have hk' := hk hi
  rw [list_getD_eq_getElem hi] at hk'
  refine WP.of_exprPure ?_ hk'
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, subscriptAddress, hsub, readSelection_scalar_of_covers (isArray_of_scalar hsk) hfield,
    readPlace_scalar hsk (hsz ▸ hnomod) hrd, bind, Option.bind, pure]

/-- **The lvalue `a[i]`** in a byte array owned as `BlockInfo b bm ∗ BytesAt b o q bs`: the
place `(b, o + i)`. The continuation keeps the bound. -/
theorem WP.index_lval_bytes {n : Nat} {b o i : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {origin : Option PtrOrigin} {bound : SubscriptBound} {off : Int64} {pty el ity : CTy} {ik k : IntKind} {bv : BitVec ik.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kc : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hel : el.unqual = .int k)
    (hk1 : k = .u8 ∨ k = .i8)
    (hs : PCMSt m ((BlockInfo b bm ∗ BytesAt b o q bs) ∗ R) F)
    (hoff : off = Int64.ofInt (o : Int))
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hi : i < bs.length)
    (hk : i < bs.length →
      WP prog cfg ext n
        (.running (.expr (.ret (.lval b (Int64.ofInt ((o + i : Nat) : Int)) el origin) fs)
          ctx mods) env blks m os kc) Φ)
    (hindex : SubscriptBound.containsIndex bound i := by first | trivial | assumption | decide)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true := by first | rfl | assumption)
    (helem : PtrOrigin.covers origin ((o + i : Nat) : Int) 1 = true := by first | rfl | assumption) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .lval (.ptr b off origin) pty bound :: fs)) ctx mods)
        env blks m os kc) Φ := by
  subst hoff
  have hs := hs.conseq (psep_assoc _ _ _).mp
  have hszEl : sizeofTy prog.tags el = 1 := by
    have hsk : scalarKind? el = some (.int k) := by unfold scalarKind?; rw [hel]
    rw [sizeofTy_scalar prog.tags hsk]
    rcases hk1 with rfl | rfl <;> rfl
  obtain ⟨hsub, hfield⟩ := byte_subscript (cfg := cfg) hs hi hszEl hindex hstart helem
  refine WP.of_exprPure ?_ (hk hi)
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, evalSubscript_of_access hsub, readSelection_lval_of_covers hfield, bind, Option.bind, pure]

/-- **`a[i] = v` into a byte array** owned as `BlockInfo b bm ∗ BytesAt b o Frac.full bs`
(writable block), at the place `(b, o + i)` that `WP.index_lval_bytes` gives. -/
theorem WP.assign_bytes_u8 {n : Nat} {b o i : Nat} {bm : BlockMeta} {bs : List UInt8}
    {lty vty : CTy} {v : Val} {c : BitVec 8}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kc : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = .int .u8)
    (hnc : lty.isConst = false)
    (hs : PCMSt m ((BlockInfo b bm ∗ BytesAt b o Frac.full bs) ∗ R) F)
    (hrw : bm.perm = .rw)
    (hi : i < bs.length)
    (hmods : mods.conflicts b (Int64.ofInt ((o + i : Nat) : Int)) (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some (.int .u8 c))
    (hk : ∀ m', PCMSt m' ((BlockInfo b bm ∗ BytesAt b o Frac.full (bs.set i (UInt8.ofBitVec c))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 c) lty) fs) ctx
          (⟨b, Int64.ofInt ((o + i : Nat) : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os kc) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty)
        (.assignRhsF .eq b (Int64.ofInt ((o + i : Nat) : Int)) lty :: fs)) ctx mods)
        env blks m os kc) Φ := by
  obtain ⟨m', hwr, hs'⟩ := PCMSt.write_u8_bytesAt (v := c) hrw hi (hs.conseq (psep_assoc _ _ _).mp)
  have hs' := hs'.conseq (psep_assoc _ _ _).mpr
  have hsk : scalarKind? lty = some (.int .u8) := by unfold scalarKind?; rw [hu]
  have hwr' : writeVal m b (Int64.ofInt ((o + i : Nat) : Int)) lty (.int .u8 c) = some m' := by
    rw [← writeVal_unqual hnc, hu]; exact hwr
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp only [hmods, Bool.not_false, guard_true, assignOpToBin?,
    writePlace_scalar hsk hcast hwr', bind, Option.bind, pure]

/-! ## 3. Arrays of scalars and of pointers: `ArrayAt tags b o q ty vs` -/

/-- **`a[i]` read from an array of scalars or pointers** owned as `ArrayAt tags b o q ty vs`. -/
theorem WP.index_read_arrayAt {n : Nat} {b o i : Nat} {q : Frac} {vs : List Val}
    {origin : Option PtrOrigin} {bound : SubscriptBound} {off : Int64} {pty el ty ity : CTy} {ik : IntKind} {bv : BitVec ik.bits} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kc : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = ty.unqual)
    (hsk : scalarKind? el = some sk)
    (hs : PCMSt m (ArrayAt prog.tags b o q ty vs ∗ R) F)
    (hoff : off = Int64.ofInt (o : Int))
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hi : i < vs.length)
    (hnomod : mods.conflicts b (Int64.ofInt ((o + i * sizeofTy prog.tags ty : Nat) : Int))
      (sizeofTy prog.tags el) = false)
    (hk : i < vs.length → Canon sk (vs.getD i .undef) →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (vs.getD i .undef) el.decay) fs) ctx mods) env blks m os kc) Φ)
    (hindex : SubscriptBound.containsIndex bound i := by first | trivial | assumption | decide)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true := by first | rfl | assumption)
    (helem : PtrOrigin.covers origin ((o + i * sizeofTy prog.tags ty : Nat) : Int) (sizeofTy prog.tags ty) = true := by first | rfl | assumption) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .rval (.ptr b off origin) pty bound :: fs)) ctx mods)
        env blks m os kc) Φ := by
  subst hoff
  have hszTy : sizeofTy prog.tags ty = sk.bytes := by
    rw [← sizeofTy_unqual, ← hu, sizeofTy_unqual, sizeofTy_scalar prog.tags hsk]
  have hs' : PCMSt m (PointsTo prog.tags b (o + i * sk.bytes) q ty (vs[i]'hi) ∗
      ((pforall fun v' => PointsTo prog.tags b (o + i * sizeofTy prog.tags ty) q ty v' -∗
        ArrayAt prog.tags b o q ty (vs.set i v')) ∗ R)) F := by
    have h := hs.conseq ((psep_mono_left (ArrayAt_focus_wand hi)).trans (psep_assoc _ _ _).mp)
    rw [hszTy] at h
    rw [hszTy]
    exact h
  rw [hszTy] at hnomod
  have hk' := hk hi
  rw [list_getD_eq_getElem hi] at hk'
  obtain ⟨blk, hb, hbound⟩ := PCMSt.pointsTo_live hs'
  rw [hszTy] at hbound helem
  obtain ⟨hsub, hfield⟩ := subscript_elem (cfg := cfg) (sizeofTy_scalar prog.tags hsk)
    (ScalarKind.bytes_pos sk) hb hbound hindex hstart helem
  have hrd := PCMSt.readVal_unqual hu hs'
  refine WP.of_exprPure ?_ (hk' (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, subscriptAddress, hsub, readSelection_scalar_of_covers (isArray_of_scalar hsk) hfield,
    readPlace_scalar hsk hnomod hrd, bind, Option.bind, pure]

/-- **The lvalue `a[i]`** in an array owned as `ArrayAt tags b o q ty vs`: the place
`(b, o + i * sizeof ty)`. The continuation keeps the bound. -/
theorem WP.index_lval_arrayAt {n : Nat} {b o i : Nat} {q : Frac} {vs : List Val}
    {origin : Option PtrOrigin} {bound : SubscriptBound} {off : Int64} {pty el ty ity : CTy} {ik : IntKind} {bv : BitVec ik.bits} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kc : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = ty.unqual)
    (hsk : scalarKind? el = some sk)
    (hs : PCMSt m (ArrayAt prog.tags b o q ty vs ∗ R) F)
    (hoff : off = Int64.ofInt (o : Int))
    (hidx : (if ik.signed then bv.toInt else (bv.toNat : Int)) = (i : Int))
    (hi : i < vs.length)
    (hk : i < vs.length →
      WP prog cfg ext n
        (.running (.expr (.ret (.lval b (Int64.ofInt ((o + i * sizeofTy prog.tags ty : Nat) : Int)) el origin) fs)
          ctx mods) env blks m os kc) Φ)
    (hindex : SubscriptBound.containsIndex bound i := by first | trivial | assumption | decide)
    (hstart : PtrOrigin.covers origin (o : Int) 0 = true := by first | rfl | assumption)
    (helem : PtrOrigin.covers origin ((o + i * sizeofTy prog.tags ty : Nat) : Int) (sizeofTy prog.tags ty) = true := by first | rfl | assumption) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int ik bv) ity)
        (.indexIdxF .lval (.ptr b off origin) pty bound :: fs)) ctx mods)
        env blks m os kc) Φ := by
  subst hoff
  have hszEl : sizeofTy prog.tags el = sk.bytes := sizeofTy_scalar prog.tags hsk
  have hszTy : sizeofTy prog.tags ty = sk.bytes := by
    rw [← sizeofTy_unqual, ← hu, sizeofTy_unqual, hszEl]
  have hs' := hs.conseq ((psep_mono_left (ArrayAt_focus_wand hi)).trans (psep_assoc _ _ _).mp)
  obtain ⟨blk, hblk, hbound⟩ := PCMSt.pointsTo_live hs'
  rw [hszTy] at hbound helem
  obtain ⟨hsub, hfield⟩ := subscript_elem (cfg := cfg) hszEl (ScalarKind.bytes_pos sk) hblk hbound hindex hstart helem
  have hk' := hk hi
  rw [hszTy] at hk'
  refine WP.of_exprPure ?_ hk'
  unfold stepExprPure
  simp only [hpty, valAsInt?, hidx, evalSubscript_of_access hsub, readSelection_lval_of_covers hfield, bind, Option.bind, pure]

/-- **`a[i] = v` into an array of scalars or pointers** owned as
`BlockInfo b bm ∗ ArrayAt tags b o Frac.full ty vs` (writable block), at the place
`(b, o + i * sizeof ty)` that `WP.index_lval_arrayAt` gives. -/
theorem WP.assign_arrayAt {n : Nat} {b o i : Nat} {bm : BlockMeta} {vs : List Val}
    {ty lty vty : CTy} {v cv : Val} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kc : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (hsk : scalarKind? lty = some sk)
    (hs : PCMSt m ((BlockInfo b bm ∗ ArrayAt prog.tags b o Frac.full ty vs) ∗ R) F)
    (hrw : bm.perm = .rw)
    (hi : i < vs.length)
    (hmods : mods.conflicts b (Int64.ofInt ((o + i * sizeofTy prog.tags ty : Nat) : Int))
      (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hk : ∀ m', PCMSt m' ((BlockInfo b bm ∗ ArrayAt prog.tags b o Frac.full ty (vs.set i cv)) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt ((o + i * sizeofTy prog.tags ty : Nat) : Int), sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os kc) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty)
        (.assignRhsF .eq b (Int64.ofInt ((o + i * sizeofTy prog.tags ty : Nat) : Int)) lty :: fs))
        ctx mods) env blks m os kc) Φ := by
  have hskT : scalarKind? ty = some sk := by unfold scalarKind? at hsk ⊢; rw [← hu]; exact hsk
  have hcan : Canon sk cv := castVal_canon hsk hcast
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskT hcan
  -- the element as a writable cell, the rest of the array as a wand
  let oi := o + i * sizeofTy prog.tags ty
  let W : PProp := pforall fun v' => PointsTo prog.tags b oi Frac.full ty v' -∗
    ArrayAt prog.tags b o Frac.full ty (vs.set i v')
  have hrwI : BlockInfo b bm ∗ PointsTo prog.tags b oi Frac.full ty (vs[i]'hi) ⊢
      PointsToRW prog.tags b oi ty (vs[i]'hi) :=
    pexists_intro bm (psep_pure_intro_left hrw (Entails.refl _))
  have hsplit : (BlockInfo b bm ∗ ArrayAt prog.tags b o Frac.full ty vs) ∗ R ⊢
      PointsToRW prog.tags b oi ty (vs[i]'hi) ∗ (W ∗ (BlockInfo b bm ∗ R)) := by
    refine (psep_mono_left (psep_mono_left (duplicable_dup (BlockInfo b bm)))).trans ?_
    refine (psep_mono_left (psep_mono_right (ArrayAt_focus_wand (el := ty) (q := Frac.full) hi))).trans ?_
    refine Entails.trans ?_ (psep_mono_left hrwI)
    pcm_cancel
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW (hs.conseq hsplit) hu hnc henc'
  -- give the cell back to the array
  obtain ⟨bm', hs1⟩ := PCMSt.elim_exists_sep hs'
  obtain ⟨_, hs2⟩ := (hs1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs3 := (hs2.conseq (psep_assoc _ _ _).mp).drop_left
  have hclose : PointsTo prog.tags b oi Frac.full ty cv ∗ (W ∗ (BlockInfo b bm ∗ R)) ⊢
      (BlockInfo b bm ∗ ArrayAt prog.tags b o Frac.full ty (vs.set i cv)) ∗ R := by
    have hw : PointsTo prog.tags b oi Frac.full ty cv ∗ W ⊢
        ArrayAt prog.tags b o Frac.full ty (vs.set i cv) :=
      (psep_mono_right (pforall_elim (P := fun v' => PointsTo prog.tags b oi Frac.full ty v' -∗
        ArrayAt prog.tags b o Frac.full ty (vs.set i v')) cv)).trans (pwand_mp_left _ _)
    refine ((psep_assoc _ _ _).mpr).trans ?_
    refine (psep_mono_left hw).trans ?_
    pcm_cancel
  have hwr' : writeVal m b (Int64.ofInt ((o + i * sizeofTy prog.tags ty : Nat) : Int)) lty cv =
      some m' := hwr
  refine WP.of_exprPure ?_ (hk m' (hs3.conseq hclose))
  unfold stepExprPure
  simp only [hmods, Bool.not_false, guard_true, assignOpToBin?,
    writePlace_scalar hsk hcast hwr', bind, Option.bind, pure]

/-! ## 4. `sizeof` of an expression -/

/-- **`sizeof e`**: the size of the type the semantics gives `e` (`exprType?`); `e` is not
evaluated. -/
theorem WP.sizeof_expr {n : Nat} {e : CExpr} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kc : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hty : exprType? prog.tags env prog.fnProtos e = some ty)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 (sizeofTy prog.tags ty))) (.int .u64))
        fs) ctx mods) env blks m os kc) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.sizeOfExpr e) fs) ctx mods) env blks m os kc) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hty, Option.map_some]

end Index

/-! ## 5. Tactic -/

open Lean Meta Elab Tactic

namespace Index

/-- While set, `closeSides` records the index conditions it could not prove in `bounds`. -/
initialize recordBounds : IO.Ref Bool ← IO.mkRef false

/-- The index conditions `closeSides` could not prove (`i < length`, or `0 ≤ i` for a signed
index), as stated in the context of the goal the step was tried on. The footprint inference
(`AutoInfer.lean`) reads them. -/
initialize bounds : IO.Ref (Array Expr) ← IO.mkRef #[]

/-- The offset `o` of a pointer offset `Int64.ofInt (o : Int)` (or the literal `0`). -/
def natOffset? (off : Expr) : MetaM (Option Expr) := do
  let off := (← instantiateMVars off).consumeMData
  if off.isAppOfArity ``Int64.ofInt 1 then
    let a := off.appArg!.consumeMData
    if a.isAppOfArity ``Nat.cast 3 then return some a.appArg!
    if a.isAppOfArity ``Int.ofNat 1 then return some a.appArg!
  if off.isAppOfArity ``OfNat.ofNat 3 then
    match off.getAppArgs[1]!.consumeMData with
    | .lit (.natVal 0) => return some (mkNatLit 0)
    | _ => pure ()
  return none

/-- Split `o + i` (a `Nat` sum) into its two summands. -/
def natSum? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 then some (e.getAppArgs[4]!, e.getAppArgs[5]!) else none

/-- Is the integer kind signed? (`none` if it is not a constructor.) -/
def signed? (ik : Expr) : MetaM (Option Bool) := do
  let r ← whnfD (mkApp (mkConst ``Machine.IntKind.signed) ik)
  if r.isConstOf ``Bool.true then return some true
  if r.isConstOf ``Bool.false then return some false
  return none

/-- The element type of the pointer type `pty` (after `unqual`), and that element's `unqual`. -/
def elemOf? (pty : Expr) : MetaM (Option (Expr × Expr)) := do
  let pu ← Meta.reduce (mkApp (mkConst ``C99.CTy.unqual) pty)
  unless pu.isAppOfArity ``C99.CTy.ptr 1 do return none
  let el := pu.appArg!
  let elu ← Meta.reduce (mkApp (mkConst ``C99.CTy.unqual) el)
  return some (el, elu)

/-- Is `t` the type `CTy.int k` for `k` one of the given kinds? -/
def isIntOf (t : Expr) (ks : List Name) : Bool :=
  let t := t.consumeMData
  t.isAppOfArity ``C99.CTy.int 1 && ks.any fun k => t.appArg!.consumeMData.isConstOf k

/-- The value of a closed natural number or integer term, as a literal (`none` if it does not
evaluate to one by reduction). -/
partial def evalClosed? (e : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType e)
  let natLit? (x : Expr) : MetaM (Option Nat) := do
    let x ← whnf x
    match x with
    | .lit (.natVal k) => return some k
    | _ => return none
  if ty.isConstOf ``Nat then
    return (← natLit? e).map mkNatLit
  if ty.isConstOf ``Int then
    let r ← whnf e
    if r.isAppOfArity ``Int.ofNat 1 then
      return (← natLit? r.appArg!).map fun k => toExpr (k : Int)
    if r.isAppOfArity ``Int.negSucc 1 then
      return (← natLit? r.appArg!).map fun k => toExpr (-((k : Int) + 1))
  return none

/-- Replace the closed `Nat` / `Int` subterms of `e` that are not literals (`24 / 8` as the
semantics computes it on `unsigned long`) by their values. -/
def foldClosed (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    if x.hasFVar || x.hasMVar || x.hasLooseBVars || x.isLit then return .continue
    if x.isAppOfArity ``OfNat.ofNat 3 then return .done x
    let ty ← try whnfR (← inferType x) catch _ => return .continue
    unless ty.isConstOf ``Nat || ty.isConstOf ``Int do return .continue
    match ← (try evalClosed? x catch _ => pure none) with
    | some v => return .done v
    | none => return .continue)

open Lean Elab Tactic in
/-- Fold the closed arithmetic of the goal and of the hypotheses that are not assertions. -/
elab "pcm_index_fold" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if (ty.find? fun x => x.isConstOf ``SepLogic.PCM.WP || x.isConstOf ``SepLogic.PCM.PCMSt).isSome then
      continue
    let ty' ← foldClosed ty
    if ty' != ty then g ← g.replaceLocalDeclDefEq d.fvarId ty'
  let tgt ← instantiateMVars (← g.getType)
  replaceMainGoal [← g.replaceTargetDefEq (← foldClosed tgt)]

/-- A bound on an index: `pcm_bound`, after the length of an updated list
(`(bs.set i x).length`), the projections of the ghost tuple, a signed shift (`x >> 4` on an
`int`, as floor division) and closed arithmetic (the bound `sizeof(a) / sizeof(a[0])` of a
guard) are put in a form it reads. -/
macro "pcm_index_bound" : tactic => `(tactic| first
  | pcm_guarded assumption
  | pcm_bound
  | (try dsimp only
     try simp only [List.length_set, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
     pcm_bound)
  | (try dsimp only
     try simp only [List.length_set, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
     pcm_index_fold
     pcm_bound))

/-- Close the side goals a rule leaves, by their statements: the offset (`off = Int64.ofInt o`),
the index (`(if ik.signed then … else …) = i`), the bound (`i < length`), the absence of a
conflict with the objects already modified, the permission of the block. The remaining goal
(the continuation) is returned. -/
def closeSides (gs : List MVarId) : TacticM (List MVarId) := do
  let mut rest : List MVarId := []
  for g in gs do
    if ← g.isAssigned then continue
    let ty ← instantiateMVars (← g.getType)
    let ty := ty.consumeMData
    let solve (tac : TSyntax `tactic) (what : MessageData) (need? : Option Expr := none) :
        TacticM Unit := do
      setGoals [g]
      try
        withoutRecover <| evalTactic tac
        unless (← getGoals).isEmpty do throwError "open"
      catch _ =>
        if let some need := need? then
          if ← recordBounds.get then bounds.modify (·.push need)
        -- the statement as the user reads it: the projections of the ghost tuple reduced
        let shown ← g.withContext do
          let t ← mkFreshExprSyntheticOpaqueMVar ty
          let s ← saveState
          let r ← try
              setGoals [t.mvarId!]
              evalTactic (← `(tactic| dsimp only))
              match (← getGoals).head? with
              | some t' => instantiateMVars (← t'.getType)
              | none => pure ty
            catch _ => pure ty
          s.restore
          pure r
        throwError m!"pcm_step_index: cannot prove {what}: {shown}"
    if ty.isAppOf ``C99.Sem.SubscriptBound.containsIndex then
      solve (← `(tactic| first | trivial | assumption | (change _ < _; pcm_index_bound)))
        "the declared array bound" (some ty)
    else if ty.isAppOfArity ``LT.lt 4 then
      solve (← `(tactic| pcm_index_bound)) "the index bound" (some ty)
    else if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.getAppArgs[1]!.consumeMData
      if lhs.isAppOf ``ite then
        -- `… = ((x.toNat : Nat) : Int)` for a signed index `x`: what is needed is `0 ≤ x`
        let rhs := ty.getAppArgs[2]!.consumeMData
        let need? ← g.withContext do
          if rhs.isAppOfArity ``Nat.cast 3 && rhs.appArg!.consumeMData.isAppOfArity ``Int.toNat 1 then
            try some <$> mkAppM ``LE.le #[toExpr (0 : Int), rhs.appArg!.consumeMData.appArg!]
            catch _ => pure none
          else pure none
        solve (← `(tactic| first
          | pcm_guarded rfl
          | (rw [SepLogic.PCM.Arith.ite_pos (by decide)]
             exact (Int.toNat_of_nonneg (by pcm_index_bound)).symm)))
          "that the index is not negative" need?
      else if lhs.isAppOf ``Machine.PtrOrigin.covers then
        solve (← `(tactic| first | rfl | assumption | decide | (simp [PtrOrigin.covers] <;> omega)))
          "the pointer's subobject bounds" (some ty)
      else if lhs.isAppOf ``C99.ModSet.conflicts then
        solve (← `(tactic| first | pcm_nomods | pcm_ext_mods)) "the absence of a conflicting store"
      else
        solve (← `(tactic| first | rfl | assumption | decide)) "a side condition"
    else
      rest := rest ++ [g]
  return rest

/-- The atoms of an assertion with a second copy of a `BlockInfo` atom removed. -/
def dedupAtoms (atoms : Array Expr) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for a in atoms do
    if a.isAppOf ``SepLogic.PCM.BlockInfo then
      if ← out.anyM (fun x => isDefEq x a) then continue
    out := out.push a
  return out

set_option hygiene false in
/-- After a store, the assertion `_hSt` holds `BlockInfo b bm` twice: once in the rule's
result, once in the frame (the frame search keeps a copy of a duplicable atom). Keep one, so
that paths that did and did not store own the same atoms where they join. -/
def dedupSt : TacticM Unit := withMainContext do
  let some d := (← getLCtx).findFromUserName? `_hSt | return
  let ty := (← instantiateMVars d.type).consumeMData
  unless ty.isAppOfArity ``SepLogic.PCM.PCMSt 3 do return
  let P := ty.getAppArgs[1]!
  let atoms := extAtoms P
  let kept ← dedupAtoms atoms
  if kept.size == atoms.size || kept.isEmpty then return
  let Q := kept[:kept.size - 1].foldr (fun a acc => mkApp2 (mkConst ``SepLogic.PCM.psep) a acc)
    kept[kept.size - 1]!
  let QS ← Term.exprToSyntax Q
  let s ← saveState
  try
    evalTactic (← `(tactic|
      replace _hSt := SepLogic.PCM.PCMSt.conseq _hSt (Q := $QS) (by pcm_cancel)))
  catch _ => s.restore

/-- Try the rules in order, each followed by `closeSides` and what introduces its results; on
failure report the most telling error (a bound that cannot be proved rather than a frame search
that found nothing). -/
def runAlts (alts : Array (TSyntax `tactic × TSyntax `tactic)) : TacticM Unit := do
  if alts.isEmpty then
    throwError "pcm_step_index: no array in the assertion for this element type"
  let mut err : Option Exception := none
  for (rule, after) in alts do
    let s ← saveState
    try
      evalTactic rule
      let rest ← closeSides (← getGoals)
      setGoals rest
      evalTactic after
      dedupSt
      return
    catch e =>
      if err.isNone || (← e.toMessageData.toString).startsWith "pcm_step_index" then err := some e
      s.restore
  match err with
  | some e => throw e
  | none => throwError "pcm_step_index: no rule"

end Index

set_option hygiene false in
/-- One step at an array element whose index is a value (see the module header). Fails, leaving
the goal unchanged, anywhere else. -/
elab "pcm_step_index" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let args := target.getAppArgs
  unless target.isAppOf ``WP && args.size ≥ 5 do throwError "pcm_step_index: expected `WP` goal"
  let rs := (← instantiateMVars args[4]!).consumeMData
  unless rs.isAppOf ``C99.Sem.RunState.running && rs.getAppArgs.size ≥ 6 do
    throwError "pcm_step_index: expected `RunState.running`"
  let ctrl := (← instantiateMVars rs.getAppArgs[0]!).consumeMData
  unless ctrl.isAppOf ``C99.Sem.Control.expr && ctrl.getAppArgs.size == 3 do
    throwError "pcm_step_index: not at an expression"
  let es := (← instantiateMVars ctrl.getAppArgs[0]!).consumeMData
  -- `sizeof e`
  if es.isAppOfArity ``C99.Sem.ExprState.eval 3 then
    let e := (← instantiateMVars es.getAppArgs[1]!).consumeMData
    unless e.isAppOf ``C99.CExpr.sizeOfExpr do throwError "pcm_step_index: no rule"
    -- the blocks of globals: hypotheses `(prog.fnStatics "f" ++ prog.globalEnv).lookup "x" = some _`
    let mut lookups : Array Ident := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``Eq 3 && ty.getAppArgs[1]!.consumeMData.isAppOf ``List.lookup then
        lookups := lookups.push (mkIdent d.userName)
    evalTactic (← `(tactic| apply SepLogic.PCM.WP.sizeof_expr))
    let gs ← getGoals
    let some hty ← gs.findM? (fun g => return (← instantiateMVars (← g.getType)).isAppOfArity ``Eq 3)
      | throwError "pcm_step_index: no goal"
    setGoals [hty]
    evalTactic (← `(tactic|
      simp only [C99.Sem.exprType?, List.lookup, C99.CTy.decay, C99.CTy.unqual,
        bind, Option.bind, pure, beq_iff_eq, String.reduceEq, ↓reduceIte, reduceCtorEq,
        Option.map_some]))
    for h in lookups do
      unless (← getGoals).isEmpty do
        evalTactic (← `(tactic| try simp only [$h:ident, Option.map_some, C99.CTy.decay, C99.CTy.unqual, bind, Option.bind, pure]))
    unless (← getGoals).isEmpty do evalTactic (← `(tactic| rfl))
    setGoals (← gs.filterM fun g => return !(← g.isAssigned))
    evalTactic (← `(tactic| try simp only [C99.sizeofTy, C99.sizeofAux, Nat.reduceMul] ))
    return
  unless es.isAppOfArity ``C99.Sem.ExprState.ret 2 do throwError "pcm_step_index: no rule"
  let er := (← instantiateMVars es.getAppArgs[0]!).consumeMData
  let fs := (← instantiateMVars es.getAppArgs[1]!).consumeMData
  unless fs.isAppOfArity ``List.cons 3 do throwError "pcm_step_index: no rule"
  let f := (← instantiateMVars fs.getAppArgs[1]!).consumeMData
  let atoms ← extStateAtoms
  let has (h : Name) : Bool := extHasAtom atoms h false
  let ba := ``SepLogic.PCM.BytesAt
  let aa := ``SepLogic.PCM.ArrayAt
  -- `a[i] = v`, at the place `(b, o + i)` (bytes) or `(b, o + i * sizeof ty)` (`ArrayAt`)
  if f.isAppOfArity ``C99.Sem.ExprFrame.assignRhsF 4 then
    unless has ba || has aa do throwError "pcm_step_index: no array in the assertion"
    let op := f.getAppArgs[0]!.consumeMData
    unless op.isConstOf ``C99.AssignOp.eq do throwError "pcm_step_index: no rule"
    let lty := f.getAppArgs[3]!
    let ltyU ← Meta.reduce (mkApp (mkConst ``C99.CTy.unqual) lty)
    let some oi ← Index.natOffset? f.getAppArgs[2]! | throwError "pcm_step_index: no rule"
    let some (o, d) := Index.natSum? oi | throwError "pcm_step_index: no rule"
    let oS ← Term.exprToSyntax o
    let d := d.consumeMData
    let mut alts : Array (TSyntax `tactic × TSyntax `tactic) := #[]
    if d.isAppOfArity ``HMul.hMul 6 && has aa then
      let iS ← Term.exprToSyntax d.getAppArgs[4]!
      alts := alts.push (← `(tactic|
        refine SepLogic.PCM.WP.assign_arrayAt (o := $oS) (i := $iS) ?_ rfl rfl (by pcm_get_st)
          ?_ ?_ ?_ (by pcm_cast) ?_), ← `(tactic| intro _mW _hSt))
    if Index.isIntOf ltyU [``Machine.IntKind.u8] && has ba then
      let iS ← Term.exprToSyntax d
      alts := alts.push (← `(tactic|
        refine SepLogic.PCM.WP.assign_bytes_u8 (o := $oS) (i := $iS) rfl rfl (by pcm_get_st)
          ?_ ?_ ?_ (by pcm_cast) ?_), ← `(tactic| intro _mW _hSt))
    Index.runAlts alts
    return
  unless f.isAppOfArity ``C99.Sem.ExprFrame.indexIdxF 4 do throwError "pcm_step_index: no rule"
  unless er.isAppOfArity ``C99.Sem.ExprRes.rval 2 do throwError "pcm_step_index: no rule"
  let v := er.getAppArgs[0]!.consumeMData
  unless v.isAppOfArity ``Machine.Val.int 2 do throwError "pcm_step_index: the index is not an integer"
  let ik := v.getAppArgs[0]!
  let bv := v.getAppArgs[1]!
  let want := f.getAppArgs[0]!.consumeMData
  let p := (← instantiateMVars f.getAppArgs[1]!).consumeMData
  unless p.isAppOfArity ``Machine.Val.ptr 3 do throwError "pcm_step_index: the base is not a pointer"
  let some (_, elu) ← Index.elemOf? f.getAppArgs[2]! | throwError "pcm_step_index: no rule"
  let some sg ← Index.signed? ik | throwError "pcm_step_index: unknown integer kind"
  let bvS ← Term.exprToSyntax bv
  let iS ← if sg then `(Int.toNat (BitVec.toInt $bvS)) else `(BitVec.toNat $bvS)
  let o? ← Index.natOffset? p.getAppArgs[1]!
  let oS ← match o? with
    | some o => Term.exprToSyntax o
    | none => `(_)
  let byteEl := Index.isIntOf elu [``Machine.IntKind.u8, ``Machine.IntKind.i8]
  -- the rules that apply, each with what it leaves to introduce
  let mut alts : Array (TSyntax `tactic × TSyntax `tactic) := #[]
  if want.isConstOf ``C99.Sem.Want.lval then
    if byteEl && has ba then
      alts := alts.push (← `(tactic|
        refine SepLogic.PCM.WP.index_lval_bytes (o := $oS) (i := $iS) rfl rfl
          (by first | exact Or.inl rfl | exact Or.inr rfl) (by pcm_get_st) ?_ ?_ ?_ ?_ ?_ ?_ ?_),
        ← `(tactic| intro _hib))
    if has aa then
      alts := alts.push (← `(tactic|
        refine SepLogic.PCM.WP.index_lval_arrayAt (o := $oS) (i := $iS) rfl ?_ rfl (by pcm_get_st)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_),
        ← `(tactic| intro _hib))
  else
    if byteEl && has ba then
      alts := alts.push (← `(tactic|
        refine SepLogic.PCM.WP.index_read_bytes (o := $oS) (i := $iS) rfl rfl
          (by first | exact Or.inl rfl | exact Or.inr rfl) (by pcm_get_st) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_),
        ← `(tactic| intro _hib))
    if has aa then
      alts := alts.push (← `(tactic|
        refine SepLogic.PCM.WP.index_read_arrayAt (o := $oS) (i := $iS) rfl ?_ rfl (by pcm_get_st)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_),
        ← `(tactic| (
          intro _hib _hcan
          try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; rw [_hveq]))))
  Index.runAlts alts

end SepLogic.PCM
