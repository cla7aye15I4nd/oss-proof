import SepLogic.PCM.AutoPCM
import SepLogic.PCM.AutoArith

/-!
# Stepper Extensions (`SepLogic.PCM.AutoStepExt`)

`pcm_step_ext` advances a goal `WP prog cfg ext n (.running …) Φ` at positions the single-step
tactic `pcm_step` has no rule for, and leaves goals of the shape `pcm_step` leaves (the new
assertion as `_hSt`, the continuation untouched). `pcm_run` tries it before `pcm_step` at
every step (it fails at once anywhere but at the positions below); `pcm_big with pcm_step_ext`
calls it only where `pcm_step` fails:

1. **Member of a struct lvalue** (`s.f`, `p->s.f`): the frame `memberF`. The lvalue of the
   struct is `(b, o, sty)`; the member is at `o + foff` with the type `fty` of
   `fieldLayout? prog.tags sty "f" = some (foff, fty)`, which must be a hypothesis. As an lvalue
   (`p->s.f = …`, `&p->s.f`, `p->s.t.f`) it is `(b, o + foff, fty)`
   (`WP.member_lval`); as an rvalue it is read from a `PointsTo` / `PointsToRW` cell there
   (`WP.member_read_pointsTo`, `WP.member_read_pointsToRW`), and an array member decays to a
   pointer (`WP.member_read_array`, `WP.arrow_read_array`).
2. **`_Bool` objects.** The atoms cannot hold a `_Bool` under its own type
   (`scalarKind? .bool = none`, so `encodeTyped? .bool v = none` and `PointsTo … .bool v` is
   unsatisfiable). A `_Bool` object is owned as its one byte instead:
   `PointsTo tags b o q (.int .u8) (.int .u8 bv)` with `bv.toNat ≤ 1` (the semantics reads a
   `_Bool` as that byte and is undefined on any other value). Reads through `p->f`, `s.f`, `*p`
   and writes through any lvalue of type `_Bool` are stepped by the `*_bool` lemmas below.
3. **A store after a store of the same full expression** (`p->a = p->b = 0`), when the two
   objects are scalars at offsets that make them disjoint (`ModSet.conflicts_cons_scalar`);
   `pcm_step` proves the absence of a conflict only when nothing has been modified yet.
4. **`p == q`, `p != q` on two pointers**, each `NULL` or a pointer into a block, one of them
   possibly the value of a pointer cell that nothing else is known about (`WP.cmp_ptr_canon`):
   the comparison is defined, and the run goes on once with `p = q` and once with `p ≠ q`.
   `pcm_step` knows the comparison with `NULL`; `p == 0`, `p != 0` with `NULL` written as the
   integer zero is `WP.cmp_ptr_int_zero`.
5. **`++x`, `x++`, `--x`, `x--` on a cell owned for writing** (`++p->n`, `(*p)--`):
   `WP.incDec_pointsToRW`. The sum is shown defined by computation or, for a signed integer,
   from the bounds in the context (`pcm_arith`); the same for a local variable whose increment
   `pcm_step` cannot compute. A pointer is not incremented here.
6. **A comparison with a large numeral that is about to be tested** (`if (uc < 55296)`,
   `uc < 55296 || …`, `?:`, a loop condition), where reducing the value runs out of
   recursion depth: the value of the comparison gets a name (`_abv`, with
   `_habv : _abv = …`, which `pcm_bound` puts back) before `pcm_step` splits on it. Unnamed,
   `pcm_step` and `contradiction` unfold the comparison down to the numeral.

Not covered: a struct-typed local accessed member by member (its slot is one object).
Bit-field members are stepped by `pcm_step_bits` (`AutoBitField.lean`), an index that is not a
literal and `sizeof` of an expression by `pcm_step_index` (`AutoIndex.lean`); a body with
`_Bool` parameters is entered with `pcm_enter_ext` (`AutoBoolParam.lean`).
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

section StepExt
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-! ## 1. Members of a struct lvalue (`memberF`) -/

/-- **Member lvalue (`s.f`, `p->s.f` as an lvalue)**: the struct lvalue at offset `o` of block
`b` gives the member lvalue at `o + foff`. -/
theorem WP.member_lval {n : Nat} {b o foff : Nat} {sty fty : CTy} {fld : String}
    {parent origin : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty origin) fs) ctx mods)
        env blks m os k) Φ)
    (hsel : selectionOrigin prog.tags m .lval false b (Int64.ofInt ((o + foff : Nat) : Int)) fty parent (some fld) = some origin := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty parent) (.memberF .lval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho, readSelection_lval_of_selection hsel, bind, Option.bind, pure]

/-- **Member read (`s.f`, `p->s.f`)** of a scalar member from `PointsTo` at `o + foff`. -/
theorem WP.member_read_pointsTo {n : Nat} {b o foff : Nat} {q : Frac} {sty fty tyA : CTy}
    {fld : String} {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = tyA.unqual)
    (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q tyA v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt (sizeofTy prog.tags fty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty parent) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho, readSelection_scalar_of_covers (isArray_of_scalar hsk) hcover, readPlace_scalar hsk hmods hrd, bind, Option.bind, pure]

/-- **Member read (`s.f`, `p->s.f`)** of a scalar member from `PointsToRW` at `o + foff`. -/
theorem WP.member_read_pointsToRW {n : Nat} {b o foff : Nat} {sty fty tyA : CTy}
    {fld : String} {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = tyA.unqual)
    (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b (o + foff) tyA v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt (sizeofTy prog.tags fty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty parent) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readPointsToRW hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho, readSelection_scalar_of_covers (isArray_of_scalar hsk) hcover, readPlace_scalar hsk hmods hrd, bind, Option.bind, pure]

/-- **Array member as an rvalue (`s.buf`, `p->s.buf`)**: decays to a pointer to its first
element; nothing is read. -/
theorem WP.member_read_array {n : Nat} {b o foff : Nat} {sty fty el : CTy} {len? : Option Nat}
    {fld : String}
    {parent origin : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (harr : fty.unqual = .array el len?)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((o + foff : Nat) : Int)) origin) fty.decay) fs)
        ctx mods) env blks m os k) Φ)
    (hsel : selectionOrigin prog.tags m .rval false b (Int64.ofInt ((o + foff : Nat) : Int)) fty parent (some fld) = some origin := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty parent) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho, readSelection, subscriptAddress, hsel, CTy.isArray, harr, bind, Option.bind, pure]
  rfl

/-- **Array member through a pointer as an rvalue (`p->buf`)**: decays to a pointer. -/
theorem WP.arrow_read_array {n : Nat} {b o foff : Nat} {pty sty fty el : CTy} {len? : Option Nat}
    {fld : String}
    {parent origin : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (harr : fty.unqual = .array el len?)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((o + foff : Nat) : Int)) origin) fty.decay) fs)
        ctx mods) env blks m os k) Φ)
    (hsel : selectionOrigin prog.tags m .rval false b (Int64.ofInt ((o + foff : Nat) : Int)) fty parent (some fld) = some origin := by pcm_subobject_bounds)
    (hstruct : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags sty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hstruct, guard_true, hfl', int64_ofInt_add_nat ho, readSelection, subscriptAddress, hsel, CTy.isArray, harr, bind, Option.bind, pure]
  rfl

/-! ## 2. `_Bool` objects, owned as their byte -/

theorem readVal_bool_of_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    {bv : BitVec 8} (hu : ty.unqual = .bool)
    (h : readVal tags m b off (.int .u8) = some (.int .u8 bv)) (hv : bv.toNat ≤ 1) :
    readVal tags m b off ty = some (.int .u8 bv) := by
  rw [← readVal_unqual, hu]
  simp only [readVal, CTy.unqual, CTy.intKind?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, rfl, blk, _, _, _, bs, hr, x, hd, hx⟩ := h
  injection hx with _ hx
  subst hx
  exact ⟨bs, hr, x, hd, (), by rw [guard, ite_eq_left (show x.toNat ≤ 1 from hv)]; rfl, rfl⟩

theorem isAligned_one (blk : Block) (off : Int64) (h : 0 ≤ off.toInt) :
    Mem.isAligned blk off 1 = true := by
  simp [Mem.isAligned, h, Nat.mod_one]

/-- Storing `0` or `1` into a `_Bool` object writes the same byte as storing it as a `u8`. -/
theorem writeVal_bool_eq {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {c : BitVec 8}
    (hu : ty.unqual = .bool) (hnc : ty.isConst = false) (hc : c.toNat ≤ 1) (hoff : 0 ≤ off.toInt) :
    writeVal m b off ty (.int .u8 c) = writeVal m b off (.int .u8) (.int .u8 c) := by
  have h01 : c = 0 ∨ c = 1 := by
    rcases Nat.lt_or_ge c.toNat 1 with h | h
    · left; apply BitVec.eq_of_toNat_eq; simp; omega
    · right; apply BitVec.eq_of_toNat_eq; simp; omega
  unfold writeVal
  cases m.blocks b with
  | none => simp [hnc, CTy.isConst]
  | some blk =>
    have hal : Mem.isAligned blk off IntKind.u8.align = true := isAligned_one blk off hoff
    rcases h01 with rfl | rfl <;>
      simp [hnc, hu, hal, CTy.isConst, CTy.unqual, CTy.intKind?, valAsInt?, IntKind.signed] <;> rfl

/-- A conversion to `_Bool` yields the byte `0` or `1`. -/
theorem castVal_bool {m : Mem} {ty : CTy} {v cv : Val} (hu : ty.unqual = .bool)
    (h : castVal m ty v = some cv) : ∃ c : BitVec 8, cv = .int .u8 c ∧ c.toNat ≤ 1 := by
  unfold castVal at h
  rw [hu] at h
  cases v <;> simp [CTy.unqual, CTy.isVoid, CTy.intKind?] at h <;> subst h
  · rename_i _ bv
    refine ⟨_, rfl, ?_⟩
    split <;> decide
  all_goals exact ⟨_, rfl, by decide⟩

/-- A conversion to `_Bool` does not look at memory. -/
theorem castVal_bool_mem {m m' : Mem} {ty : CTy} {v : Val} (hu : ty.unqual = .bool) :
    castVal m ty v = castVal m' ty v := by
  unfold castVal
  rw [hu]
  simp [CTy.unqual, CTy.isVoid, CTy.intKind?]

theorem readPlace_bool {tags : TypeEnv} {m : Mem} {mods : ModSet} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val} (hu : ty.unqual = .bool)
    (hmods : mods.conflicts b off (sizeofTy tags ty) = false)
    (hrd : readVal tags m b off ty = some v) :
    readPlace tags m mods .rval b off ty = some (.rval v ty.decay) := by
  unfold readPlace
  rw [hu]
  simp [hmods, hrd]

theorem writePlace_bool {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {ty vty : CTy} {v : Val} {c : BitVec 8} (hu : ty.unqual = .bool)
    (hcast : castVal m ty v = some (.int .u8 c))
    (hwr : writeVal m b off ty (.int .u8 c) = some m') :
    writePlace tags m b off ty (.rval v vty) = some (.rval (.int .u8 c) ty, m') := by
  unfold writePlace
  rw [hu]
  simp [hcast, hwr]

theorem PCMSt.readBool {m : Mem} {tags : TypeEnv} {b o : Nat} {q : Frac} {ty : CTy}
    {bv : BitVec 8} {R : PProp} {F : Heaplet} (hu : ty.unqual = .bool)
    (hs : PCMSt m (PointsTo tags b o q (.int .u8) (.int .u8 bv) ∗ R) F) (hv : bv.toNat ≤ 1) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) ty = some (.int .u8 bv) :=
  readVal_bool_of_u8 hu (PCMSt.readVal hs) hv

theorem PCMSt.readBoolRW {m : Mem} {tags : TypeEnv} {b o : Nat} {ty : CTy}
    {bv : BitVec 8} {R : PProp} {F : Heaplet} (hu : ty.unqual = .bool)
    (hs : PCMSt m (PointsToRW tags b o (.int .u8) (.int .u8 bv) ∗ R) F) (hv : bv.toNat ≤ 1) :
    Sem.readVal tags m b (Int64.ofInt (o : Int)) ty = some (.int .u8 bv) :=
  readVal_bool_of_u8 hu (PCMSt.readPointsToRW rfl hs) hv

/-- **`_Bool` member read through a pointer (`p->f`)**. -/
theorem WP.arrow_read_bool {n : Nat} {b o foff : Nat} {q : Frac} {pty sty fty : CTy}
    {fld : String} {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = .bool)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) fty.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt (sizeofTy prog.tags fty) = true := by pcm_subobject_bounds)
    (hstruct : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags sty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hstruct, guard_true, hfl', int64_ofInt_add_nat ho,
    readSelection_scalar_of_covers (ty := fty) (by simp [CTy.isArray, hu]) hcover, readPlace_bool hu hmods (PCMSt.readBool hu hs hv), bind, Option.bind, pure]

theorem WP.arrow_read_boolRW {n : Nat} {b o foff : Nat} {pty sty fty : CTy}
    {fld : String} {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = .bool)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b (o + foff) (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) fty.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt (sizeofTy prog.tags fty) = true := by pcm_subobject_bounds)
    (hstruct : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags sty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hstruct, guard_true, hfl', int64_ofInt_add_nat ho,
    readSelection_scalar_of_covers (ty := fty) (by simp [CTy.isArray, hu]) hcover, readPlace_bool hu hmods (PCMSt.readBoolRW hu hs hv), bind, Option.bind, pure]

/-- **`_Bool` member read (`s.f`, `p->s.f`)**. -/
theorem WP.member_read_bool {n : Nat} {b o foff : Nat} {q : Frac} {sty fty : CTy}
    {fld : String} {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = .bool)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) fty.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt (sizeofTy prog.tags fty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty parent) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho,
    readSelection_scalar_of_covers (ty := fty) (by simp [CTy.isArray, hu]) hcover, readPlace_bool hu hmods (PCMSt.readBool hu hs hv), bind, Option.bind, pure]

theorem WP.member_read_boolRW {n : Nat} {b o foff : Nat} {sty fty : CTy}
    {fld : String} {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = .bool)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b (o + foff) (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) fty.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt ((o + foff : Nat) : Int)).toInt (sizeofTy prog.tags fty) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty parent) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho,
    readSelection_scalar_of_covers (ty := fty) (by simp [CTy.isArray, hu]) hcover, readPlace_bool hu hmods (PCMSt.readBoolRW hu hs hv), bind, Option.bind, pure]

/-- **`_Bool` read through a pointer (`*p`)**. -/
theorem WP.deref_read_bool {n : Nat} {b o : Nat} {q : Frac} {pty el : CTy}
    {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = .bool)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (PointsTo prog.tags b o q (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) el.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags el) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readSelection_scalar_of_covers (ty := el) (by simp [CTy.isArray, hu]) hcover, readPlace_bool hu hmods (PCMSt.readBool hu hs hv)]

theorem WP.deref_read_boolRW {n : Nat} {b o : Nat} {pty el : CTy}
    {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {parent : Option PtrOrigin} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = .bool)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (PointsToRW prog.tags b o (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) el.decay) fs) ctx mods)
      env blks m os k) Φ)
    (hcover : PtrOrigin.covers parent (Int64.ofInt (o : Int)).toInt (sizeofTy prog.tags el) = true := by pcm_subobject_bounds) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int)) parent) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readSelection_scalar_of_covers (ty := el) (by simp [CTy.isArray, hu]) hcover, readPlace_bool hu hmods (PCMSt.readBoolRW hu hs hv)]

/-- **Store into a `_Bool` object (`*p = e`, `p->f = e`, `s.f = e`)** owned as a writable byte. -/
theorem WP.assign_bool_pointsToRW {n : Nat} {b o : Nat} {lty vty : CTy}
    {vOld v : Val} {c : BitVec 8} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = .bool)
    (hnc : lty.isConst = false)
    (ho : o < ptrDiffLimit)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some (.int .u8 c))
    (hs : PCMSt m (PointsToRW prog.tags b o (.int .u8) vOld ∗ R) F)
    (hk : ∀ m' (c' : BitVec 8), c' = c → PCMSt m' (PointsToRW prog.tags b o (.int .u8) (.int .u8 c') ∗ R) F → c'.toNat ≤ 1 →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 c') lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b (Int64.ofInt (o : Int)) lty :: fs))
        ctx mods) env blks m os k) Φ := by
  obtain ⟨c', hc'eq, hc⟩ := castVal_bool hu hcast
  injection hc'eq with _ hc'eq
  subst hc'eq
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW (lty := .int .u8) hs rfl rfl (encodeTyped?_int .u8 c)
  have hoff : 0 ≤ (Int64.ofInt (o : Int)).toInt := by
    rw [int64_ofInt_nat_toInt ho]; omega
  have hwr' : writeVal m b (Int64.ofInt (o : Int)) lty (.int .u8 c) = some m' := by
    rw [writeVal_bool_eq hu hnc hc hoff]; exact hwr
  refine WP.of_exprPure ?_ (hk m' c rfl hs' hc)
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_bool (tags := prog.tags) (vty := vty) hu hcast hwr']

theorem WP.assign_bool_pointsToAny {n : Nat} {b o : Nat} {lty vty : CTy}
    {v : Val} {c : BitVec 8} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = .bool)
    (hnc : lty.isConst = false)
    (ho : o < ptrDiffLimit)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some (.int .u8 c))
    (hs : PCMSt m (PointsToAny prog.tags b o (.int .u8) ∗ R) F)
    (hk : ∀ m' (c' : BitVec 8), c' = c → PCMSt m' (PointsToRW prog.tags b o (.int .u8) (.int .u8 c') ∗ R) F → c'.toNat ≤ 1 →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 c') lty) fs) ctx
          (⟨b, Int64.ofInt (o : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b (Int64.ofInt (o : Int)) lty :: fs))
        ctx mods) env blks m os k) Φ := by
  obtain ⟨c', hc'eq, hc⟩ := castVal_bool hu hcast
  injection hc'eq with _ hc'eq
  subst hc'eq
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToAny (lty := .int .u8) hs rfl rfl (encodeTyped?_int .u8 c)
  have hoff : 0 ≤ (Int64.ofInt (o : Int)).toInt := by
    rw [int64_ofInt_nat_toInt ho]; omega
  have hwr' : writeVal m b (Int64.ofInt (o : Int)) lty (.int .u8 c) = some m' := by
    rw [writeVal_bool_eq hu hnc hc hoff]; exact hwr
  refine WP.of_exprPure ?_ (hk m' c rfl hs' hc)
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_bool (tags := prog.tags) (vty := vty) hu hcast hwr']

/-! ### `_Bool` locals: a stack slot holding a byte -/

theorem sizeofTy_bool_eq {tags : TypeEnv} {ty : CTy} (hu : ty.unqual = .bool) :
    sizeofTy tags ty = sizeofTy tags (.int .u8) := by
  rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; rfl

theorem alignofTy_bool_eq {tags : TypeEnv} {ty : CTy} (hu : ty.unqual = .bool) :
    alignofTy tags ty = alignofTy tags (.int .u8) := by
  rw [← alignofTy_unqual, hu]; unfold alignofTy alignofAux; rfl

/-- **Read a `_Bool` local (`x`)** whose slot holds the byte `bv ≤ 1`. -/
theorem WP.read_var_bool {n : Nat} {x : String} {b : BlockId} {lty : CTy}
    {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlook : env.lookup x = some (b, lty))
    (hu : lty.unqual = .bool)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hs : PCMSt m (StackSlot prog.tags b (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) lty.decay) fs) ctx mods)
      env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  subst hveq
  have hrd : readVal prog.tags m b 0 lty = some (.int .u8 bv) :=
    readVal_bool_of_u8 hu (PCMSt.read_stackSlot rfl hs) hv
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, readPlace_bool hu hmods hrd]

/-- **Store into a `_Bool` local (`x = e`)**. -/
theorem WP.assign_bool_stackSlot {n : Nat} {b : BlockId} {lty vty : CTy}
    {vOld v : Val} {c : BitVec 8} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = .bool)
    (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some (.int .u8 c))
    (hs : PCMSt m (StackSlot prog.tags b (.int .u8) vOld ∗ R) F)
    (hk : ∀ m' (c' : BitVec 8), c' = c → PCMSt m' (StackSlot prog.tags b (.int .u8) (.int .u8 c') ∗ R) F → c'.toNat ≤ 1 →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u8 c') lty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b 0 lty :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨c', hc'eq, hc⟩ := castVal_bool hu hcast
  injection hc'eq with _ hc'eq
  subst hc'eq
  obtain ⟨m', hwr, hs'⟩ :=
    PCMSt.write_stackSlot (lty := .int .u8) hs rfl rfl (encodeTyped?_int .u8 c)
  have hwr' : writeVal m b 0 lty (.int .u8 c) = some m' := by
    rw [writeVal_bool_eq hu hnc hc (by decide)]; exact hwr
  refine WP.of_exprPure ?_ (hk m' c rfl hs' hc)
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_bool (tags := prog.tags) (vty := vty) hu hcast hwr']

/-- **`_Bool x = e;`**: the local's slot holds the converted byte. -/
theorem WP.localDecl_init_bool {n : Nat} {d : VarDecl} {rest : List VarDecl}
    {v : Val} {vty : CTy} {c : BitVec 8} {mods : ModSet} {P : PProp} {F : Heaplet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : d.ty.unqual = .bool)
    (hcast : castVal m d.ty.stripConst v = some (.int .u8 c))
    (hs : PCMSt m P F)
    (hk : ∀ bid m2 (c' : BitVec 8), c' = c → PCMSt m2 (StackSlot prog.tags bid (.int .u8) (.int .u8 c') ∗ P) F → c'.toNat ≤ 1 →
      WP prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m2 os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) (.varInit d rest) mods) env blks m os k) Φ := by
  have huS : d.ty.stripConst.unqual = .bool := by rw [stripConst_unqual]; exact hu
  obtain ⟨c', hc'eq, hc⟩ := castVal_bool huS hcast
  injection hc'eq with _ hc'eq
  subst hc'eq
  have hszE := sizeofTy_bool_eq (tags := prog.tags) hu
  have halE := alignofTy_bool_eq (tags := prog.tags) hu
  have hsz1 : sizeofTy prog.tags d.ty = 1 := by rw [hszE]; unfold sizeofTy sizeofAux; rfl
  have hal1 : alignofTy prog.tags d.ty = 1 := by rw [halE]; unfold alignofTy alignofAux; rfl
  have hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    rw [hsz1, ptrDiffLimit_val]; decide
  have hal : 0 < max 1 (alignofTy prog.tags d.ty) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have halPos : 0 < alignofTy prog.tags d.ty := by rw [hal1]; decide
  refine WP.of_localDecl_some (d := d) (rv := .rval v vty) (rest := rest)
    (env := env) (blks := blks) (m := m) (os := os) (k := k)
    (by cases v <;> rfl) hsz hal ?_
  intro base bid m1 hba halloc
  have hsU := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := d.ty) hs hsz hal hba halPos
  rw [halloc] at hsU
  have hU : StackSlotUninit prog.tags bid d.ty = StackSlotUninit prog.tags bid (.int .u8) := by
    unfold StackSlotUninit; rw [hszE, halE]
  have hsU : PCMSt m1 (StackSlotUninit prog.tags bid (.int .u8) ∗ P) F := by
    have h0 : PCMSt m1 (StackSlotUninit prog.tags bid d.ty ∗ P) F := hsU
    rw [hU] at h0; exact h0
  obtain ⟨m2, hwr, hs2⟩ := PCMSt.write_stackSlotUninit (lty := .int .u8) hsU rfl rfl
    (encodeTyped?_int .u8 c)
  have hwr' : writeVal m1 bid 0 d.ty.stripConst (.int .u8 c) = some m2 := by
    rw [writeVal_bool_eq huS (isConst_stripConst d.ty) hc (by decide)]; exact hwr
  have hcast1 : castVal m1 d.ty.stripConst v = some (.int .u8 c) := by
    rw [castVal_bool_mem huS]; exact hcast
  exact ⟨_, m2, writePlace_bool (vty := vty) huS hcast1 hwr', hk bid m2 c rfl hs2 hc⟩

/-! ## 4. Comparison of two pointers for equality -/

/-- C equality and inequality compare the addresses of canonical pointers. -/
theorem WP.cmp_ptr_canon {n : Nat} {op : BinOp} {p q : Val} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.isPtr = true) (ht2 : t2.isPtr = true)
    (hp : Canon .ptr p) (hq : Canon .ptr q)
    (hop : op = .eq ∨ op = .ne)
    (heq : p.address? = q.address? → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if op == .eq then 1 else 0)) (.int .i32)) fs)
        ctx mods) env blks m os k) Φ)
    (hne : p.address? ≠ q.address? → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if op == .eq then 0 else 1)) (.int .i32)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval q t2) (.binRhsF op p t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  cases p with
  | null =>
    cases q with
    | null =>
      rcases hop with rfl | rfl
      · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2]) (heq rfl)
      · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2]) (heq rfl)
    | ptr b off origin =>
      rcases hop with rfl | rfl
      · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2])
          (hne (by simp [Val.address?]))
      · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2])
          (hne (by simp [Val.address?]))
    | _ => simp [Canon] at hq
  | ptr b1 o1 origin1 =>
    cases q with
    | null =>
      rcases hop with rfl | rfl
      · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2])
          (hne (by simp [Val.address?]))
      · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2])
          (hne (by simp [Val.address?]))
    | ptr b2 o2 origin2 =>
      by_cases h : b1 = b2 ∧ o1 = o2
      · obtain ⟨rfl, rfl⟩ := h
        rcases hop with rfl | rfl
        · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2]) (heq rfl)
        · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2]) (heq rfl)
      · have hneq : (Val.ptr b1 o1 origin1).address? ≠ (Val.ptr b2 o2 origin2).address? := by
          simpa [Val.address?] using h
        have hb : (b1 == b2 && o1 == o2) = false := by
          cases hbb : (b1 == b2 && o1 == o2) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hbb
            exact absurd hbb h
        rcases hop with rfl | rfl
        · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2, hb]) (hne hneq)
        · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, ht2, hb]) (hne hneq)
    | _ => simp [Canon] at hq
  | _ => simp [Canon] at hp

/-- `p == 0` / `p != 0` on a canonical pointer and an integer zero (`NULL` written as `0`). -/
theorem WP.cmp_ptr_int_zero {n : Nat} {op : BinOp} {p : Val} {kz : IntKind} {bv : BitVec kz.bits}
    {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.isPtr = true)
    (hp : Canon .ptr p)
    (hz : bv.toNat = 0)
    (hop : op = .eq ∨ op = .ne)
    (hnull : p = .null → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if op == .eq then 1 else 0)) (.int .i32)) fs)
        ctx mods) env blks m os k) Φ)
    (hptr : ∀ b off origin, p = .ptr b off origin → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if op == .eq then 0 else 1)) (.int .i32)) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kz bv) t2) (.binRhsF op p t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  cases p with
  | null =>
    rcases hop with rfl | rfl
    · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, hz]) (hnull rfl)
    · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, hz]) (hnull rfl)
  | ptr b off origin =>
    rcases hop with rfl | rfl
    · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, hz]) (hptr b off origin rfl)
    · exact WP.of_exprPure (by unfold stepExprPure applyBinary evalPtrCmp; simp [ht1, hz]) (hptr b off origin rfl)
  | _ => simp [Canon] at hp

/-! ## 5. Increment and decrement of a cell -/

/-- `++x`, `x++`, `--x`, `x--` on a cell owned for writing, at any offset. The value read is
canonical; the sum must be defined and canonical for the cell's type. -/
theorem WP.incDec_pointsToRW {n : Nat} {op : IncDecOp} {b : BlockId} {o : Nat} {ty lty : CTy}
    {origin : Option PtrOrigin} {oldV : Val} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hu : lty.unqual = ty.unqual)
    (hsk : scalarKind? lty = some sk)
    (hnc : lty.isConst = false)
    (hnomod : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags lty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b o ty oldV ∗ R) F)
    (hk : Canon sk oldV → ∃ newV rt,
      applyBinary cfg prog.tags m .add oldV lty
        (.int .i32 (BitVec.ofInt 32
          (match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)))
        (.int .i32) = some (newV, rt) ∧
      Canon sk newV ∧
      ∀ m', PCMSt m' (PointsToRW prog.tags b o ty newV ∗ R) F →
        WP prog cfg ext n
          (.running (.expr (.ret (.rval
            (match op with | .preInc | .preDec => newV | _ => oldV) lty) fs) ctx
            ({ bid := b, off := Int64.ofInt (o : Int), len := sizeofTy prog.tags lty } :: mods))
            env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) lty origin) (.incDecF op :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hread : Sem.readVal prog.tags m b (Int64.ofInt (o : Int)) lty = some oldV :=
    PCMSt.readPointsToRW hu hs
  obtain ⟨newV, rt, hbin, hcanNew, hk⟩ := hk (readVal_canon hsk hread)
  have hskT : scalarKind? ty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [← hu]; exact hsk
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon hskT hcanNew
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs hu hnc henc'
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp only [hnomod, Bool.not_false, guard_true, hread, bind, Option.bind, pure]
  cases op <;> simp only [hbin, hwr]

/-- `p + k` on a pointer into a live block, `k` a `size_t` value, the element type one byte wide,
the result at most one past the end. -/
theorem WP.ptr_add_u64 {n : Nat}
    {b o : Nat} {bm : BlockMeta} {t1 t2 el : CTy} {nv : BitVec 64}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .ptr el)
    (hsz : sizeofTy prog.tags el = 1)
    (hlive : 0 < nv.toNat → ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm)
    (hzero : nv.toNat = 0 → cfg.allowAddZeroAny = true)
    (hbound : 0 < nv.toNat → o + nv.toNat ≤ bm.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((o + nv.toNat : Nat) : Int))) t1.unqual) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 nv) t2)
        (.binRhsF .add (.ptr b (Int64.ofInt (o : Int))) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  have h1 : t1.isPtr = true := by unfold CTy.isPtr; rw [ht1]
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure applyBinary
  have hs : IntKind.u64.signed = false := rfl
  simp only [h1, Bool.true_or, ↓reduceIte, ht1, valAsInt?, hs, Bool.false_eq_true]
  by_cases h0 : nv.toNat = 0
  · have hc := hzero h0
    have hn : (nv.toNat : Int) = 0 := by rw [h0]; rfl
    erw [hn]
    simp only [evalPtrAdd, hc, h0, Nat.add_zero, BEq.beq, decide_true, Bool.and_self, ↓reduceIte,
      Option.map_some]
  · erw [evalPtrAdd_byte (cfg := cfg) hsz (hbound (Nat.pos_of_ne_zero h0))
      (hlive (Nat.pos_of_ne_zero h0))]
    rfl

end StepExt

/-! ## Tactic -/

/-- `Canon .ptr v`: a hypothesis (the value of a pointer cell or of a pointer argument), or
true by the form of `v` (`NULL`, a pointer into a block). -/
macro "pcm_ext_canon_ptr" : tactic => `(tactic| first | assumption | exact True.intro)

open Lean Meta Elab Tactic in
/-- Close `fieldLayout? tags ty "f" = some (?off, ?ty)` with a hypothesis about field `"f"`
(newest first), else by evaluation (`rfl`). -/
elab "pcm_ext_field" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let fldOf (e : Expr) : Option String :=
    let e := e.consumeMData
    if e.isAppOfArity ``Eq 3 then
      let lhs := e.getAppArgs[1]!.consumeMData
      if lhs.isAppOfArity ``C99.fieldLayout? 3 then
        match lhs.getAppArgs[2]!.consumeMData with
        | .lit (.strVal s) => some s
        | _ => none
      else none
    else none
  let some want := fldOf tgt | throwError "pcm_ext_field: not a `fieldLayout?` goal"
  let decls := (← getLCtx).decls.toArray.filterMap id |>.reverse
  for d in decls do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if fldOf ty != some want then continue
    let s ← saveState
    try
      if ← isDefEq ty tgt then
        g.assign (← mkExpectedTypeHint d.toExpr tgt)
        replaceMainGoal []
        return
      s.restore
    catch _ => s.restore
  evalTactic (← `(tactic| rfl))

/-- Raw natural-number literals (as `rfl`-derived layout facts leave them) in `OfNat` form, which
`omega` understands. -/
def ofNatLits (e : Lean.Expr) : Lean.Expr :=
  e.replace fun x =>
    if x.isAppOfArity ``OfNat.ofNat 3 then some x
    else match x with
      | .lit (.natVal k) => some (Lean.mkNatLit k)
      | _ => none

open Lean Meta Elab Tactic in
/-- Close an arithmetic side goal of a step (`o + foff < ptrDiffLimit`): by a hypothesis, else by
`omega` after the raw literals of the goal and of the hypotheses are put in `OfNat` form. -/
elab "pcm_ext_bound" : tactic => withMainContext do
  let s ← saveState
  try
    evalTactic (← `(tactic| assumption))
    return
  catch _ => s.restore
  let g ← getMainGoal
  let g ← g.replaceTargetDefEq (ofNatLits (← instantiateMVars (← g.getType)))
  replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

set_option hygiene false in
/-- The validity of a `_Bool` byte (`bv.toNat ≤ 1`): a hypothesis, or by evaluation. -/
macro "pcm_ext_boolv" : tactic => `(tactic| first
  | assumption
  | decide
  | omega
  | (simp only [C99.Sem.ofIntCast]; split <;> decide))

/-- The atoms of a separating conjunction. -/
partial def extAtoms (e : Lean.Expr) (acc : Array Lean.Expr := #[]) : Array Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``SepLogic.PCM.psep 2 then extAtoms e.appArg! (extAtoms e.appFn!.appArg! acc)
  else acc.push e

open Lean Meta in
/-- The atoms of the current assertion (the newest `PCMSt` hypothesis, `_hSt` preferred). -/
def extStateAtoms : MetaM (Array Expr) := do
  let mut named : Option Expr := none
  let mut any : Option Expr := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``SepLogic.PCM.PCMSt 3 then
      any := some ty.getAppArgs[1]!
      if d.userName == `_hSt then named := any
  match named <|> any with
  | some a => return extAtoms a
  | none => return #[]

/-- Is there an atom with head `h` whose type argument (if `u8`) is `CTy.int .u8`? -/
def extHasAtom (atoms : Array Lean.Expr) (h : Lean.Name) (u8 : Bool) : Bool :=
  atoms.any fun a =>
    a.isAppOf h && (!u8 ||
      let idx := if h == ``SepLogic.PCM.PointsTo then 4
        else if h == ``SepLogic.PCM.StackSlot then 2 else 3
      match a.getAppArgs[idx]? with
      | some t => t.consumeMData.isAppOfArity ``C99.CTy.int 1 &&
          t.consumeMData.appArg!.consumeMData.isConstOf ``Machine.IntKind.u8
      | none => false)

/-! ## A store after a store of the same full expression

`p->a = p->b = 0`: when the outer store is made, the set of objects the full expression has
modified holds the inner one, and the store must not conflict with it. The two ranges are
disjoint by their offsets. -/

theorem ModSet.conflicts_cons_disjoint {ms : ModSet} {b b' : BlockId} {o o' n n' : Nat}
    (hd : o' + n' ≤ o ∨ o + n ≤ o')
    (ho : o < ptrDiffLimit) (ho' : o' < ptrDiffLimit)
    (hms : ModSet.conflicts ms b (Int64.ofInt (o : Int)) n = false) :
    ModSet.conflicts (⟨b', Int64.ofInt (o' : Int), n'⟩ :: ms) b (Int64.ofInt (o : Int)) n =
      false := by
  have e1 : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
    rw [ptrDiffLimit_val] at ho
    exact int64_ofInt_toInt (by omega) (by omega)
  have e2 : (Int64.ofInt (o' : Int)).toInt = (o' : Int) := by
    rw [ptrDiffLimit_val] at ho'
    exact int64_ofInt_toInt (by omega) (by omega)
  unfold ModSet.conflicts at hms ⊢
  rw [List.any_cons, hms, Bool.or_false]
  simp only [e1, e2, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true,
    decide_eq_true_eq]
  right
  omega

/-- `ModSet.conflicts_cons_disjoint` for two scalar objects, as the store rules state it. -/
theorem ModSet.conflicts_cons_scalar {tags : TypeEnv} {ms : ModSet} {b b' : BlockId}
    {o o' : Nat} {ty ty' : CTy} {sk sk' : ScalarKind}
    (hsk : scalarKind? ty = some sk) (hsk' : scalarKind? ty' = some sk')
    (hd : o' + sk'.bytes ≤ o ∨ o + sk.bytes ≤ o')
    (ho : o < ptrDiffLimit) (ho' : o' < ptrDiffLimit)
    (hms : ModSet.conflicts ms b (Int64.ofInt (o : Int)) (sizeofTy tags ty) = false) :
    ModSet.conflicts (⟨b', Int64.ofInt (o' : Int), sizeofTy tags ty'⟩ :: ms) b
      (Int64.ofInt (o : Int)) (sizeofTy tags ty) = false := by
  simp only [sizeofTy_scalar tags hsk, sizeofTy_scalar tags hsk'] at hms ⊢
  exact ModSet.conflicts_cons_disjoint hd ho ho' hms

/-- No conflict with the objects the full expression has modified: none so far, or scalar
objects at other offsets. -/
syntax "pcm_ext_mods" : tactic
macro_rules
  | `(tactic| pcm_ext_mods) => `(tactic| first
      | rfl
      | (refine SepLogic.PCM.ModSet.conflicts_cons_scalar rfl rfl ?_ (by pcm_ext_bound)
          (by pcm_ext_bound) (by pcm_ext_mods)
         simp only [C99.Logic.ScalarKind.bytes, Machine.IntKind.bytes, Machine.IntKind.bits]
         omega))

open Lean Elab Tactic in
/-- Try the alternatives in order; one whose atom is absent from the current assertion is
skipped (a frame search for an atom that is not there can cost seconds). The rules that read a
`_Bool` take the value of the cell from the frame search and only then show it to be a byte:
with the shape `.int .u8 ?bv` fixed beforehand the search compares encodings instead of atoms. -/
def extFirst (alts : List (Option (Name × Bool) × TSyntax `tactic)) : TacticM Unit := do
  let atoms ← withMainContext extStateAtoms
  let mut err : Option Exception := none
  for (need, tac) in alts do
    if let some (h, u8) := need then
      unless extHasAtom atoms h u8 do continue
    let s ← saveState
    try
      evalTactic tac
      pruneSolvedGoals
      return
    catch e =>
      err := some e
      s.restore
  match err with
  | some e => throw e
  | none => throwError "pcm_step_ext: no atom for this step"

set_option hygiene false in
open Lean Meta Elab Tactic in
/-- One step at a position `pcm_step` has no rule for (see the module header). Fails, leaving
the goal unchanged, anywhere else. -/
elab "pcm_step_ext" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let args := target.getAppArgs
  unless target.isAppOf ``WP && args.size ≥ 5 do throwError "pcm_step_ext: expected `WP` goal"
  let rs := (← instantiateMVars args[4]!).consumeMData
  unless rs.isAppOf ``C99.Sem.RunState.running && rs.getAppArgs.size ≥ 6 do
    throwError "pcm_step_ext: expected `RunState.running`"
  let ctrl := (← instantiateMVars rs.getAppArgs[0]!).consumeMData
  unless ctrl.isAppOf ``C99.Sem.Control.expr && ctrl.getAppArgs.size == 3 do
    throwError "pcm_step_ext: no rule for a statement"
  let es := (← instantiateMVars ctrl.getAppArgs[0]!).consumeMData
  let pt := ``SepLogic.PCM.PointsTo
  let rw := ``SepLogic.PCM.PointsToRW
  let any := ``SepLogic.PCM.PointsToAny
  let slot := ``SepLogic.PCM.StackSlot
  if es.isAppOf ``C99.Sem.ExprState.ret && es.getAppArgs.size == 2 then
    let fs := (← instantiateMVars es.getAppArgs[1]!).consumeMData
    -- A comparison with a large numeral that is about to be tested (`if`, `&&`, `||`, `?:`, a
    -- loop condition): `pcm_step` tries to close each side of the test by reflexivity, and
    -- `contradiction` later looks at the hypothesis of the side; both unfold the comparison
    -- down to the numeral (`uc < 55296` on an unsigned `uc` is `Nat.sub (uc + 1) 55296`, one
    -- unfolding per unit) and run out of recursion depth. Such a value gets a name first.
    let er0 := (← instantiateMVars es.getAppArgs[0]!).consumeMData
    let ctx0 := (← instantiateMVars ctrl.getAppArgs[1]!).consumeMData
    let tested : Bool :=
      if fs.isAppOf ``List.cons && fs.getAppArgs.size == 3 then
        let f := fs.getAppArgs[1]!.consumeMData
        f.isAppOf ``C99.Sem.ExprFrame.logAndF || f.isAppOf ``C99.Sem.ExprFrame.logOrF ||
        f.isAppOf ``C99.Sem.ExprFrame.logAndEndF || f.isAppOf ``C99.Sem.ExprFrame.logOrEndF ||
        f.isAppOf ``C99.Sem.ExprFrame.condF
      else
        fs.isAppOf ``List.nil &&
          (ctx0.isAppOf ``C99.Sem.ExprCtx.branch || ctx0.isAppOf ``C99.Sem.ExprCtx.whileCond ||
           ctx0.isAppOf ``C99.Sem.ExprCtx.forCond || ctx0.isAppOf ``C99.Sem.ExprCtx.doWhileCond)
    if tested && er0.isAppOf ``C99.Sem.ExprRes.rval && er0.getAppArgs.size == 2 then
      let v := er0.getAppArgs[0]!.consumeMData
      if v.isAppOf ``Machine.Val.int && v.getAppArgs.size == 2 then
        let bv := v.getAppArgs[1]!.consumeMData
        let large := (bv.find? fun e =>
          match e with
          | .lit (.natVal n) => n ≥ 4096
          | _ => false).isSome
        if bv.hasFVar && bv.isAppOf ``ite && large then
          -- only where reducing the value does run out: any other comparison is left alone
          let runsOut ← tryCatchRuntimeEx
            (do
              let _ ← withTheReader Core.Context
                (fun c => { c with maxRecDepth := c.currRecDepth + 2048 }) (whnf bv)
              pure false)
            (fun ex => do
              if ex.isRuntime then pure true else throw ex)
          if runsOut then
            evalTactic (← `(tactic| (
              refine SepLogic.PCM.WP.abstract_rval_int_def ?_
              intro _abv _habv)))
            return
    if fs.isAppOf ``List.cons && fs.getAppArgs.size == 3 then
      let f := (← instantiateMVars fs.getAppArgs[1]!).consumeMData
      if f.isAppOf ``C99.Sem.ExprFrame.binRhsF && f.getAppArgs.size == 3 then
        let op := (← instantiateMVars f.getAppArgs[0]!).consumeMData
        let er := (← instantiateMVars es.getAppArgs[0]!).consumeMData
        unless (op.isConstOf ``C99.BinOp.eq || op.isConstOf ``C99.BinOp.ne) &&
            er.isAppOf ``C99.Sem.ExprRes.rval && er.getAppArgs.size == 2 do
          throwError "pcm_step_ext: no rule for this operator"
        -- not an integer comparison, and not the comparison with `NULL` the stepper knows
        let v1 := (← instantiateMVars f.getAppArgs[1]!).consumeMData
        let v2 := (← instantiateMVars er.getAppArgs[0]!).consumeMData
        if v1.isAppOf ``Machine.Val.int || v2.isConstOf ``Machine.Val.null then
          throwError "pcm_step_ext: no rule for this comparison"
        -- `p != 0`: `NULL` written as the integer zero
        if v2.isAppOf ``Machine.Val.int then
          evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.cmp_ptr_int_zero rfl (by pcm_ext_canon_ptr)
              (by first | rfl | decide) (by decide) ?_ ?_ <;>
            first | (intro _bp _op _origin _hptr; try subst _hptr) | (intro _hnull; try subst _hnull))))
          return
        evalTactic (← `(tactic| (
          refine SepLogic.PCM.WP.cmp_ptr_canon rfl rfl (by pcm_ext_canon_ptr)
            (by pcm_ext_canon_ptr) (by decide) ?_ ?_ <;>
            (intro _hpq; try subst _hpq))))
        return
      if f.isAppOf ``C99.Sem.ExprFrame.incDecF && f.getAppArgs.size == 1 then
        let er := (← instantiateMVars es.getAppArgs[0]!).consumeMData
        unless er.isAppOf ``C99.Sem.ExprRes.lval && er.getAppArgs.size == 4 do
          throwError "pcm_step_ext: no rule for this increment"
        -- a local variable (its slot is in the assertion), or a cell
        let blk := (← instantiateMVars er.getAppArgs[0]!).consumeMData
        let atoms ← extStateAtoms
        let isSlot := atoms.any fun a =>
          a.isAppOf slot && a.getAppArgs.size == 4 && a.getAppArgs[1]!.consumeMData == blk
        if isSlot then
          evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.incDec_stackSlot rfl rfl (by pcm_nomods) (by pcm_get_st)
              (by first | (pcm_binop; done) | pcm_arith) (by first | rfl | trivial | assumption) ?_
            intro _mW _hSt)))
        else
          evalTactic (← `(tactic| (
            refine SepLogic.PCM.WP.incDec_pointsToRW rfl rfl rfl
              (by first | pcm_nomods | pcm_ext_mods) (by pcm_get_st) ?_
            intro _hcan
            try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq)
            refine ⟨_, _, by first | (pcm_binop; done) | pcm_arith, by first | rfl | trivial, ?_⟩
            intro _mW _hSt)))
        return
      if f.isAppOf ``C99.Sem.ExprFrame.memberF && f.getAppArgs.size == 2 then
        let want := (← instantiateMVars f.getAppArgs[0]!).consumeMData
        if want.isAppOf ``C99.Sem.Want.lval then
          evalTactic (← `(tactic|
            refine SepLogic.PCM.WP.member_lval (by pcm_ext_field) (by pcm_ext_bound) ?_))
        else
          extFirst [
            (some (pt, false), ← `(tactic| (
              refine SepLogic.PCM.WP.member_read_pointsTo (by pcm_ext_field) (by pcm_ext_bound) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
              intro _hcan
              try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq)))),
            (some (rw, false), ← `(tactic| (
              refine SepLogic.PCM.WP.member_read_pointsToRW (by pcm_ext_field) (by pcm_ext_bound) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_
              intro _hcan
              try (obtain ⟨_rbv, _hveq⟩ := SepLogic.PCM.canon_int_eq _hcan; subst _hveq)))),
            (none, ← `(tactic|
              refine SepLogic.PCM.WP.member_read_array (by pcm_ext_field) (by pcm_ext_bound) rfl ?_)),
            (some (pt, true), ← `(tactic| (
              refine SepLogic.PCM.WP.member_read_bool (bv := ?_) (by pcm_ext_field) (by pcm_ext_bound) rfl (by pcm_nomods) (by pcm_get_st) ?_ ?_ ?_
              any_goals (show _ = Machine.Val.int _ _; rfl)
              any_goals (show BitVec.toNat _ ≤ 1; pcm_ext_boolv)))),
            (some (rw, true), ← `(tactic| (
              refine SepLogic.PCM.WP.member_read_boolRW (bv := ?_) (by pcm_ext_field) (by pcm_ext_bound) rfl (by pcm_nomods) (by pcm_get_st) ?_ ?_ ?_
              any_goals (show _ = Machine.Val.int _ _; rfl)
              any_goals (show BitVec.toNat _ ≤ 1; pcm_ext_boolv))))]
        return
      if f.isAppOf ``C99.Sem.ExprFrame.arrowF && f.getAppArgs.size == 2 then
        extFirst [
          (none, ← `(tactic|
            refine SepLogic.PCM.WP.arrow_read_array rfl (by pcm_ext_field) (by pcm_ext_bound) rfl ?_)),
          (some (pt, true), ← `(tactic| (
            refine SepLogic.PCM.WP.arrow_read_bool (bv := ?_) rfl (by pcm_ext_field) (by pcm_ext_bound) rfl (by pcm_nomods) (by pcm_get_st) ?_ ?_ ?_
            any_goals (show _ = Machine.Val.int _ _; rfl)
            any_goals (show BitVec.toNat _ ≤ 1; pcm_ext_boolv)))),
          (some (rw, true), ← `(tactic| (
            refine SepLogic.PCM.WP.arrow_read_boolRW (bv := ?_) rfl (by pcm_ext_field) (by pcm_ext_bound) rfl (by pcm_nomods) (by pcm_get_st) ?_ ?_ ?_
            any_goals (show _ = Machine.Val.int _ _; rfl)
            any_goals (show BitVec.toNat _ ≤ 1; pcm_ext_boolv))))]
        return
      if f.isAppOf ``C99.Sem.ExprFrame.derefF && f.getAppArgs.size == 1 then
        extFirst [
          (some (pt, true), ← `(tactic| (
            refine SepLogic.PCM.WP.deref_read_bool (bv := ?_) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_ ?_ ?_
            any_goals (show _ = Machine.Val.int _ _; rfl)
            any_goals (show BitVec.toNat _ ≤ 1; pcm_ext_boolv)))),
          (some (rw, true), ← `(tactic| (
            refine SepLogic.PCM.WP.deref_read_boolRW (bv := ?_) rfl rfl (by pcm_nomods) (by pcm_get_st) ?_ ?_ ?_
            any_goals (show _ = Machine.Val.int _ _; rfl)
            any_goals (show BitVec.toNat _ ≤ 1; pcm_ext_boolv))))]
        return
      if f.isAppOf ``C99.Sem.ExprFrame.assignRhsF then
        let mods := (← instantiateMVars ctrl.getAppArgs[2]!).consumeMData
        let chained ←
          if mods.isAppOf ``List.cons then pure [
            (some (rw, false), ← `(tactic| (
              refine SepLogic.PCM.WP.assign_pointsToRW rfl rfl rfl (by pcm_ext_mods) (by pcm_cast) (by pcm_get_st) ?_
              intro _mW _hSt
              try dsimp only [C99.Sem.ofIntCast] at _hSt ⊢))),
            (some (any, false), ← `(tactic| (
              refine SepLogic.PCM.WP.assign_pointsToAny rfl rfl rfl (by pcm_ext_mods) (by pcm_cast) (by pcm_get_st) ?_
              intro _mW _hSt
              try dsimp only [C99.Sem.ofIntCast] at _hSt ⊢)))]
          else pure []
        extFirst <| chained ++ [
          (some (slot, true), ← `(tactic| (
            refine SepLogic.PCM.WP.assign_bool_stackSlot rfl rfl (by pcm_nomods) (by pcm_cast) (by pcm_get_st) ?_
            intro _mW _bb _hbb _hSt _hbool
            try simp (config := { decide := true }) only [↓reduceIte] at _hbb))),
          (some (rw, true), ← `(tactic| (
            refine SepLogic.PCM.WP.assign_bool_pointsToRW rfl rfl (by pcm_ext_bound) (by pcm_nomods) (by pcm_cast) (by pcm_get_st) ?_
            intro _mW _bb _hbb _hSt _hbool
            try simp (config := { decide := true }) only [↓reduceIte] at _hbb))),
          (some (any, true), ← `(tactic| (
            refine SepLogic.PCM.WP.assign_bool_pointsToAny rfl rfl (by pcm_ext_bound) (by pcm_nomods) (by pcm_cast) (by pcm_get_st) ?_
            intro _mW _bb _hbb _hSt _hbool
            try simp (config := { decide := true }) only [↓reduceIte] at _hbb)))]
        return
    if fs.isAppOf ``List.nil then
      let ctx := (← instantiateMVars ctrl.getAppArgs[1]!).consumeMData
      if ctx.isAppOf ``C99.Sem.ExprCtx.varInit then
        evalTactic (← `(tactic| (
          refine SepLogic.PCM.WP.localDecl_init_bool rfl (by pcm_cast) (by assumption) ?_
          intro _bid _mLocal _bb _hbb _hSt _hbool
          try simp (config := { decide := true }) only [↓reduceIte] at _hbb)))
        return
  if es.isAppOf ``C99.Sem.ExprState.eval && es.getAppArgs.size == 3 then
    let e := (← instantiateMVars es.getAppArgs[1]!).consumeMData
    let want := (← instantiateMVars es.getAppArgs[0]!).consumeMData
    if e.isAppOf ``C99.CExpr.var && want.isAppOf ``C99.Sem.Want.rval then
      extFirst [(some (slot, true), ← `(tactic| (
        refine SepLogic.PCM.WP.read_var_bool (bv := ?_) (by pcm_lookup) rfl (by pcm_nomods) (by pcm_get_st) ?_ ?_ ?_
        any_goals (show _ = Machine.Val.int _ _; rfl)
        any_goals (show BitVec.toNat _ ≤ 1; pcm_ext_boolv))))]
      return
  throwError "pcm_step_ext: no rule"

end SepLogic.PCM
