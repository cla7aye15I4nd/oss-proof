import SepLogic.PCM.AutoPCM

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
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .lval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho, readPlace, bind, Option.bind, pure]

/-- **Member read (`s.f`, `p->s.f`)** of a scalar member from `PointsTo` at `o + foff`. -/
theorem WP.member_read_pointsTo {n : Nat} {b o foff : Nat} {q : Frac} {sty fty tyA : CTy}
    {fld : String} {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = tyA.unqual)
    (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q tyA v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho, readPlace_scalar hsk hmods hrd, bind, Option.bind, pure]

/-- **Member read (`s.f`, `p->s.f`)** of a scalar member from `PointsToRW` at `o + foff`. -/
theorem WP.member_read_pointsToRW {n : Nat} {b o foff : Nat} {sty fty tyA : CTy}
    {fld : String} {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = tyA.unqual)
    (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsToRW prog.tags b (o + foff) tyA v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readPointsToRW hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho, readPlace_scalar hsk hmods hrd, bind, Option.bind, pure]

/-- **Array member as an rvalue (`s.buf`, `p->s.buf`)**: decays to a pointer to its first
element; nothing is read. -/
theorem WP.member_read_array {n : Nat} {b o foff : Nat} {sty fty el : CTy} {len? : Option Nat}
    {fld : String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (harr : fty.unqual = .array el len?)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((o + foff : Nat) : Int))) fty.decay) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho, readPlace, harr, bind, Option.bind, pure]

/-- **Array member through a pointer as an rvalue (`p->buf`)**: decays to a pointer. -/
theorem WP.arrow_read_array {n : Nat} {b o foff : Nat} {pty sty fty el : CTy} {len? : Option Nat}
    {fld : String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty.unqual fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (harr : fty.unqual = .array el len?)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt ((o + foff : Nat) : Int))) fty.decay) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int))) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hfl', int64_ofInt_add_nat ho, readPlace, harr, bind, Option.bind, pure]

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
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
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
      env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int))) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hfl', int64_ofInt_add_nat ho,
    readPlace_bool hu hmods (PCMSt.readBool hu hs hv), bind, Option.bind, pure]

theorem WP.arrow_read_boolRW {n : Nat} {b o foff : Nat} {pty sty fty : CTy}
    {fld : String} {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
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
      env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int))) pty) (.arrowF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hfl', int64_ofInt_add_nat ho,
    readPlace_bool hu hmods (PCMSt.readBoolRW hu hs hv), bind, Option.bind, pure]

/-- **`_Bool` member read (`s.f`, `p->s.f`)**. -/
theorem WP.member_read_bool {n : Nat} {b o foff : Nat} {q : Frac} {sty fty : CTy}
    {fld : String} {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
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
      env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho,
    readPlace_bool hu hmods (PCMSt.readBool hu hs hv), bind, Option.bind, pure]

theorem WP.member_read_boolRW {n : Nat} {b o foff : Nat} {sty fty : CTy}
    {fld : String} {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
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
      env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  have hfl' : fieldLayout? prog.tags sty fld = some (foff, fty) := by
    rw [← fieldLayout?_unqual_eq]; exact hfl
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hfl', int64_ofInt_add_nat ho,
    readPlace_bool hu hmods (PCMSt.readBoolRW hu hs hv), bind, Option.bind, pure]

/-- **`_Bool` read through a pointer (`*p`)**. -/
theorem WP.deref_read_bool {n : Nat} {b o : Nat} {q : Frac} {pty el : CTy}
    {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = .bool)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (PointsTo prog.tags b o q (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) el.decay) fs) ctx mods)
      env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int))) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readPlace_bool hu hmods (PCMSt.readBool hu hs hv)]

theorem WP.deref_read_boolRW {n : Nat} {b o : Nat} {pty el : CTy}
    {bv : BitVec 8} {v : Val} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hu : el.unqual = .bool)
    (hmods : mods.conflicts b (Int64.ofInt (o : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (PointsToRW prog.tags b o (.int .u8) v ∗ R) F)
    (hveq : v = .int .u8 bv)
    (hv : bv.toNat ≤ 1)
    (hk : WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u8 bv) el.decay) fs) ctx mods)
      env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o : Int))) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  subst hveq
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readPlace_bool hu hmods (PCMSt.readBoolRW hu hs hv)]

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

end StepExt

/-! ## Tactic -/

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
    if fs.isAppOf ``List.cons && fs.getAppArgs.size == 3 then
      let f := (← instantiateMVars fs.getAppArgs[1]!).consumeMData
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
