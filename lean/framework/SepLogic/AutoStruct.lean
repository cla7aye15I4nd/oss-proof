import Lean
import SepLogic.AutoSmall
import SepLogic.Global
import SepLogic.Members
import SepLogic.Buf
import SepLogic.ObjPtr

/-!
# Automated Accessor & Struct Tactics (`SepLogic.AutoStruct`)

Class 1 deterministic tactics for step-indexed separation logic (`C99.Logic`) that discharge
small-footprint specifications for single-struct field getters, field setters, null-guarded
struct field accessors (`if (!p) return def; return p->field;`), struct zero-initializers,
single-pointer scalar accessors, and static global scalar/pointer/address/array getters in
1–3 lines:

- `OptFObj` / `OptFVal`: optional read-only frame representation predicates for null-guarded APIs.
- `RetCanon`: canonical return-value predicate matching `C99.Sem.castVal` and `SepLogic.Adequacy`.
- `c_enter_atoms`: enters `BodyValid` with empty, singleton, or arbitrary spatial `sepList`
  preconditions (splitting `orNull` / `OptFObj` / `OptFVal` cases automatically).
- `c_struct_step` / `c_struct_steps`: unified symbolic execution stepper covering struct
  representation predicates (`sobj`/`FObj`), global scalar/pointer/array reads, `&global`,
  single-pointer dereferences, null guards, switches, and scalar arithmetic.
- `c_struct_get`, `c_struct_set`, `c_null_struct_get`, `c_global_get`, `c_accessor`:
  one-line compound provers for Class 1 functions.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## Canonical casts, return values, and singleton heaplets -/

theorem castVal_void_any {m : Mem} {ty : CTy} (hv : ty.isVoid = true) (v : Val) :
    castVal m ty v = some .void := by
  unfold CTy.isVoid at hv
  unfold castVal
  cases hu : ty.unqual <;> simp [hu] at hv
  simp [CTy.isVoid, CTy.unqual]

/-- Any value canonical for a scalar type passes through `castVal` to that type unchanged. -/
theorem castVal_canon_self {m : Mem} {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk) (hcan : Canon sk v) :
    castVal m ty v = some v := by
  unfold scalarKind? at hsk
  unfold castVal
  cases hu : ty.unqual <;> rw [hu] at hsk <;> simp only [Option.some.injEq, reduceCtorEq] at hsk
  · subst hsk
    obtain ⟨bv, rfl⟩ := hcan.int_cases
    rename_i k
    simp only [CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte, CTy.intKind?, ofIntCast]
    by_cases hs : k.signed
    · simp [hs, BitVec.ofInt_toInt]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Val.int.injEq, heq_eq_eq,
        true_and]
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · subst hsk
    rcases hcan.ptr_cases with rfl | ⟨b, o, origin, rfl⟩ <;>
      simp [CTy.isVoid, CTy.unqual, CTy.intKind?]
  · subst hsk
    obtain ⟨bv, rfl⟩ := hcan.int_cases
    rename_i tag isU
    cases isU with
    | false =>
      simp [CTy.isVoid, CTy.unqual, CTy.intKind?, ofIntCast, IntKind.signed, BitVec.ofInt_toInt]
    | true =>
      have hbv : BitVec.ofInt IntKind.u32.bits (bv.toNat : Int) = bv := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt]
        have hmod : (bv.toNat : Int) % ((2 ^ IntKind.u32.bits : Nat) : Int) = (bv.toNat : Int) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr bv.isLt)
        rw [hmod]; rfl
      simp only [CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte, CTy.intKind?,
        ofIntCast, IntKind.signed]
      rw [hbv]; rfl
  · subst hsk
    rcases hcan.fn_cases with rfl | ⟨sym, rfl⟩ <;>
      simp [CTy.isVoid, CTy.unqual, CTy.intKind?]

/-- Canonical return-value postcondition for any C return type `ty`:
`void` returns `.void`, scalar/pointer/enum/fnPtr returns satisfy `Canon sk rv`. -/
def RetCanon (ty : CTy) (rv : Val) : Prop :=
  if ty.isVoid then rv = .void
  else match scalarKind? ty with
    | some sk => Canon sk rv
    | none => True

theorem RetCanon.of_void {ty : CTy} (hv : ty.isVoid = true) : RetCanon ty .void := by
  simp [RetCanon, hv]

theorem RetCanon.of_canon {ty : CTy} {sk : ScalarKind} {rv : Val}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some sk) (hc : Canon sk rv) :
    RetCanon ty rv := by
  simp [RetCanon, hv, hsk, hc]

theorem RetCanon.of_int {ty : CTy} {k : IntKind} (bv : BitVec k.bits)
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some (.int k)) :
    RetCanon ty (.int k bv) := by
  simp [RetCanon, hv, hsk, Canon]

theorem RetCanon.of_ptr_null {ty : CTy}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some .ptr) :
    RetCanon ty .null := by
  simp [RetCanon, hv, hsk, Canon]

theorem RetCanon.of_ptr {ty : CTy} {b : BlockId} {o : Int64}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some .ptr) :
    RetCanon ty (.ptr b o) := by
  simp [RetCanon, hv, hsk, Canon]

theorem RetCanon.of_fn_null {ty : CTy}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some .fn) :
    RetCanon ty .null := by
  simp [RetCanon, hv, hsk, Canon]

theorem RetCanon.of_fn {ty : CTy} {sym : String}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some .fn) :
    RetCanon ty (.fnPtr sym) := by
  simp [RetCanon, hv, hsk, Canon]

theorem RetCanon.void_elim {ty : CTy} {rv : Val} (hv : ty.isVoid = true) (h : RetCanon ty rv) :
    rv = .void := by
  simpa [RetCanon, hv] using h

theorem RetCanon.canon_elim {ty : CTy} {sk : ScalarKind} {rv : Val}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some sk) (h : RetCanon ty rv) :
    Canon sk rv := by
  simpa [RetCanon, hv, hsk] using h

theorem RetCanon.int_elim {ty : CTy} {k : IntKind} {rv : Val}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some (.int k)) (h : RetCanon ty rv) :
    ∃ bv : BitVec k.bits, rv = .int k bv :=
  (h.canon_elim hv hsk).int_cases

theorem RetCanon.ptr_elim {ty : CTy} {rv : Val}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some .ptr) (h : RetCanon ty rv) :
    Canon .ptr rv :=
  h.canon_elim hv hsk

theorem RetCanon.castVal_self {m : Mem} {ty : CTy} {sk : ScalarKind} {rv : Val}
    (hv : ty.isVoid = false) (hsk : scalarKind? ty = some sk) (h : RetCanon ty rv) :
    castVal m ty rv = some rv :=
  castVal_canon_self hsk (h.canon_elim hv hsk)

/-- Adequacy return-cast obligation discharged from `RetCanon` for any void or scalar return type. -/
theorem RetCanon.hret {m : Mem} {ty : CTy} {rv : Val}
    (hty : ty.isVoid = true ∨ ∃ sk, scalarKind? ty = some sk) (h : RetCanon ty rv) :
    ty.isVoid = true ∨ ∃ cv, castVal m ty rv = some cv := by
  rcases hty with hv | ⟨sk, hsk⟩
  · exact .inl hv
  · by_cases hv : ty.isVoid = true
    · exact .inl hv
    · have hvf : ty.isVoid = false := Bool.eq_false_iff.mpr hv
      exact .inr ⟨rv, h.castVal_self hvf hsk⟩

theorem sepList_singleton_intro {A : HProp} {h : PMem} (hA : A h) : sepList [A] h :=
  ⟨h, PMem.empty, PMem.disj_empty_right h, (PMem.union_empty_right h).symm, hA, rfl⟩

theorem sepList_singleton_elim {A : HProp} {h : PMem} (hA : sepList [A] h) : A h := by
  obtain ⟨h1, h2, _, rfl, h1A, rfl⟩ := hA
  simpa using h1A

/-! ## Optional frame objects & frame-value canonicality -/

/-- A read-only frame scalar holds a canonical value for its type. -/
theorem FVal.canon {tags : TypeEnv} {F : PMem} {b : BlockId} {ty : CTy} {v : Val} {sk : ScalarKind}
    (h : FVal tags F b ty v) (hsk : scalarKind? ty = some sk) : Canon sk v := by
  obtain ⟨blk, _, hrd⟩ := h
  exact readVal_canon hsk (hrd (memOfBlock b blk) (memOfBlock_blocks b blk))

/-- Optional read-only struct pointer in the caller's frame: either `NULL` or a pointer to
a frame object laid out as `L`. -/
def OptFObj (tags : TypeEnv) (F : PMem) (p : Val) (L : SLayout)
    (vals : String → Option Val) : Prop :=
  p = .null ∨ ∃ b, p = .ptr b 0 ∧ FObj tags F b L vals

theorem OptFObj.of_null {tags : TypeEnv} {F : PMem} {L : SLayout} {vals : String → Option Val} :
    OptFObj tags F .null L vals := .inl rfl

theorem OptFObj.of_fobj {tags : TypeEnv} {F : PMem} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} (h : FObj tags F b L vals) :
    OptFObj tags F (.ptr b 0) L vals := .inr ⟨b, rfl, h⟩

theorem OptFObj.mono {tags : TypeEnv} {F F' : PMem} {p : Val} {L : SLayout}
    {vals : String → Option Val} (h : OptFObj tags F p L vals) (hsub : PMem.Sub F F') :
    OptFObj tags F' p L vals := by
  rcases h with rfl | ⟨b, rfl, hobj⟩
  · exact .inl rfl
  · exact .inr ⟨b, rfl, hobj.mono hsub⟩

theorem OptFObj.canon {tags : TypeEnv} {F : PMem} {p : Val} {L : SLayout}
    {vals : String → Option Val} (h : OptFObj tags F p L vals) : Canon .ptr p := by
  rcases h with rfl | ⟨b, rfl, _⟩ <;> trivial

/-- Optional read-only scalar pointer in the caller's frame: either `NULL` or a pointer to
a frame scalar of type `ty` holding `v`. -/
def OptFVal (tags : TypeEnv) (F : PMem) (p : Val) (ty : CTy) (v : Val) : Prop :=
  p = .null ∨ ∃ b, p = .ptr b 0 ∧ FVal tags F b ty v

theorem OptFVal.mono {tags : TypeEnv} {F F' : PMem} {p : Val} {ty : CTy} {v : Val}
    (h : OptFVal tags F p ty v) (hsub : PMem.Sub F F') : OptFVal tags F' p ty v := by
  rcases h with rfl | ⟨b, rfl, hv⟩
  · exact .inl rfl
  · exact .inr ⟨b, rfl, hv.mono hsub⟩

theorem OptFVal.canon {tags : TypeEnv} {F : PMem} {p : Val} {ty : CTy} {v : Val}
    (h : OptFVal tags F p ty v) : Canon .ptr p := by
  rcases h with rfl | ⟨b, rfl, _⟩ <;> trivial

theorem orNull_sobj_null {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} :
    orNull .null (.ptr b 0) (sobj tags kd b L vals) PMem.empty :=
  .inl ⟨rfl, rfl⟩

theorem orNull_sobj_ptr {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {L : SLayout}
    {vals : String → Option Val} {h : PMem} (hs : sobj tags kd b L vals h) :
    orNull (.ptr b 0) (.ptr b 0) (sobj tags kd b L vals) h :=
  .inr ⟨rfl, hs⟩

/-! ## Additional `SafeN` rules for globals, single pointers, and struct fields -/

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- Read a scalar variable from the frame, also exposing `Canon sk v` to the continuation so
subsequent returns/casts of abstract pointer or integer globals discharge automatically. -/
theorem SafeN.read_var_frame_canon {n : Nat} {x : String} {b : BlockId} {ty : CTy}
    {v : Val} {sk : ScalarKind} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hlook : env.lookup x = some (b, ty))
    (hS : St m atoms F)
    (hF : FVal prog.tags F b ty v)
    (hsk : scalarKind? ty = some sk)
    (hmods : ModsOwned atoms mods)
    (hk : Canon sk v →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval v ty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) :=
  SafeN.read_var_frame hlook hS hF hsk hmods (hk (hF.canon hsk))

/-- Read `*p` through a pointer to a read-only frame scalar (`FVal`), up to qualifiers/typedefs,
and expose `Canon sk v` to the continuation. -/
theorem SafeN.read_deref_frame {n : Nat} {b : BlockId} {pty el fty : CTy}
    {v : Val} {sk : ScalarKind} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hpty : pty.unqual = .ptr el)
    (hS : St m atoms F)
    (hF : FVal prog.tags F b fty v)
    (hel : el.unqual = fty.unqual)
    (hsk : scalarKind? fty = some sk)
    (hmods : ModsOwned atoms mods)
    (hk : Canon sk v →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os k) := by
  obtain ⟨blk, hFb, hrd⟩ := hF
  have hske : scalarKind? el = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hel]; exact hsk
  have hrde : readVal prog.tags m b 0 el = some v := by
    rw [← readVal_unqual, hel, readVal_unqual]
    exact hrd m (hS.frame_block hFb)
  refine SafeN.of_exprPure ?_ (hk (readVal_canon hske hrde))
  unfold stepExprPure
  simp [hpty, readSelection_scalar hske (hS.no_conflict_frame hFb hmods _ _) hrde]

/-- Read `p->f` from an owned or frame object, also exposing `Canon sk x` for scalar fields. -/
theorem SafeN.arrow_read_canon {n : Nat} {pty sty fty cty : CTy} {b : BlockId} {p : Val}
    {L : SLayout} {vals : String → Option Val} {fld : String} {foff : Nat} {x : Val}
    {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hp : p = .ptr b 0)
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hobj : ObjIn prog.tags m b L vals)
    (hc : L.cellAt foff = some (fld, cty))
    (hty : fty.unqual = cty.unqual)
    (hv : vals fld = some x)
    (hsk : scalarKind? cty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt (foff : Int)) (sizeofTy prog.tags fty) = false)
    (hk : Canon sk x →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval x fty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval p pty) (.arrowF .rval fld :: fs)) ctx mods) env blks m os k) :=
  SafeN.arrow_read hp hpty hfl (by
    have hskt : scalarKind? fty = some sk := by unfold scalarKind? at *; simpa [hty] using hsk
    rw [readSelection_scalar_root (isArray_of_scalar hskt)]
    exact hobj.readPlace hc hty hv hmods) (hk (hobj.canon hc hv hsk))

/-- Assign `*p = v` to an owned scalar slot, allowing qualifier/typedef differences between the
lvalue type and the slot's declared type. -/
theorem SafeN.assign_slot_unqual {n : Nat} {b : BlockId} {lty ty vty : CTy} {kd : AllocKind}
    {v0 : Option Val} {v cv : Val} {sk : ScalarKind} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty v0))
    (hsk : scalarKind? ty = some sk)
    (hlty : lty.unqual = ty.unqual)
    (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i (slot prog.tags kd b ty (some cv))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b 0 lty :: fs)) ctx mods)
        env blks m os k) := by
  have hskl : scalarKind? lty = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hlty]; exact hsk
  have hcan := castVal_canon hskl hcast
  obtain ⟨m', hwr, hS', _⟩ := hS.slot_write hi hsk hlty hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hskl hcast hwr]

/-- Compare `.ptr b1 0 == .ptr b2 0` (e.g. `if (psl == &builtin_psl)`) by splitting `b1 = b2`. -/
theorem SafeN.ptr0_eq_ptr0 {n : Nat} {b1 b2 : BlockId} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (ht1 : t1.isPtr = true)
    (heq : b1 = b2 → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k))
    (hne : b1 ≠ b2 → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b2 0) t2) (.binRhsF .eq (.ptr b1 0) t1 :: fs)) ctx mods)
        env blks m os k) := by
  by_cases h : b1 = b2
  · subst h
    refine SafeN.binop (rv := .int .i32 1) (rt := .int .i32) ?_ (heq rfl)
    simp [applyBinary, ht1, evalPtrCmp]
  · refine SafeN.binop (rv := .int .i32 0) (rt := .int .i32) ?_ (hne h)
    simp [applyBinary, ht1, evalPtrCmp, beq_false_of_ne h]

/-- Compare `.ptr b1 0 != .ptr b2 0` by splitting `b1 = b2`. -/
theorem SafeN.ptr0_ne_ptr0 {n : Nat} {b1 b2 : BlockId} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (ht1 : t1.isPtr = true)
    (heq : b1 = b2 → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k))
    (hne : b1 ≠ b2 → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b2 0) t2) (.binRhsF .ne (.ptr b1 0) t1 :: fs)) ctx mods)
        env blks m os k) := by
  by_cases h : b1 = b2
  · subst h
    refine SafeN.binop (rv := .int .i32 0) (rt := .int .i32) ?_ (heq rfl)
    simp [applyBinary, ht1, evalPtrCmp]
  · refine SafeN.binop (rv := .int .i32 1) (rt := .int .i32) ?_ (hne h)
    simp [applyBinary, ht1, evalPtrCmp, beq_false_of_ne h]

end

/-! ## Enhanced stepping and discharge tactics for Class 1 accessors -/

set_option hygiene false in
/-- Extended `castVal` discharger covering void casts, canonical values, integers, and pointers. -/
macro "c_cast_auto" : tactic => `(tactic| first
  | assumption
  | (exact castVal_void_any rfl _)
  | (exact castVal_canon_self rfl (by assumption))
  | (exact castVal_int_self _ rfl)
  | (exact castVal_ptr_null rfl)
  | (exact castVal_ptr_ptr rfl)
  | (exact castVal_ptr_zero rfl (by decide))
  | (exact castVal_ptr_canon rfl (by assumption))
  | rfl
  | (exact castVal_int_int _ rfl)
  | (simp [castVal, ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?]))

/-- Prove `vals f = some x`, simplifying through `setFld` writes and `recOf` tables. -/
macro "c_fld_auto" : tactic => `(tactic| first
  | rfl
  | assumption
  | (simp only [setFld_same, setFld_ne _ _ (by decide), recOf, List.lookup]
     first | rfl | assumption))

set_option hygiene false in
/-- Find an `ObjIn` witness from either an owned `sobj`, a caller frame `FObj`, or a global `FObj`. -/
macro "c_obj_in_auto" : tactic => `(tactic| first
  | exact St.sobj_in hS (by c_nth)
  | exact FObj.objIn (by assumption) hS
  | exact FObj.objIn (FObj.mono (by assumption) hG) hS)

set_option hygiene false in
/-- Prove non-conflict for a member read on either an owned or frame struct object. -/
macro "c_nomods_member_auto" : tactic => `(tactic| first
  | rfl
  | c_nomods_obj
  | (refine FObj.no_conflict (by assumption) hS ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned)))
  | (refine FObj.no_conflict (FObj.mono (by assumption) hG) hS ?_ _ _
     repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned))))

set_option hygiene false in
/-- Read a struct member place (owned or frame/global), with `setFld`/`recOf` support. -/
macro "c_cell_read_auto_place" : tactic => `(tactic| first
  | exact readPlace_array (by rfl)
  | exact ObjIn.readPlace (St.sobj_in hS (by c_nth)) (by rfl) (by rfl) (by c_fld_auto) (by c_nomods_obj)
  | exact ObjIn.readPlace (FObj.objIn (by assumption) hS) (by rfl) (by rfl) (by c_fld_auto)
      (by c_nomods_fobj)
  | exact ObjIn.readPlace (FObj.objIn (FObj.mono (by assumption) hG) hS) (by rfl) (by rfl)
      (by c_fld_auto) (by c_nomods_member_auto)
  | exact ObjIn.readPlace_bf (St.sobj_in hS (by c_nth)) (by with_reducible rfl) (by rfl) (by rfl)
      (by c_fld_auto) (by decide) (by decide) (by rfl) (by c_nomods_obj)
  | exact ObjIn.readPlace_bf (FObj.objIn (by assumption) hS) (by with_reducible rfl) (by rfl)
      (by rfl) (by c_fld_auto) (by decide) (by decide) (by rfl) (by c_nomods_fobj))

set_option hygiene false in
macro "c_cell_read_auto" : tactic => `(tactic|
  first
  | exact readSelection_of_array_extent (by rfl) (by first | rfl | assumption)
  | (try (first | rw [readSelection_scalar_root (by rfl)] | rw [readSelection_of_scalar_extent (by rfl) (by first | rfl | assumption)]); c_cell_read_auto_place))

set_option hygiene false in
/-- Prove `ModsOwned atoms mods` for frame reads. -/
macro "c_mods_owned_auto" : tactic => `(tactic| first
  | exact trivial
  | (repeat (first | exact trivial | (refine ⟨?_, ?_⟩; c_mod_owned))))

set_option hygiene false in
/-- Step a read of a global scalar/pointer variable whose `FVal` lives in `F` or `G`. -/
macro "c_global_read_step" : tactic => `(tactic| first
  | (apply SafeN.read_var_frame_canon (hS := hS) (hF := by assumption)
     · c_lookup
     · rfl
     · c_mods_owned_auto
     intro _hcan_glob)
  | (apply SafeN.read_var_frame_canon (hS := hS) (hF := FVal.mono (by assumption) hG)
     · c_lookup
     · rfl
     · c_mods_owned_auto
     intro _hcan_glob))

set_option hygiene false in
/-- Step `*p` on a read-only frame scalar whose `FVal` lives in `F` or `G`. -/
macro "c_deref_frame_step" : tactic => `(tactic| first
  | (apply SafeN.read_deref_frame (hS := hS) (hF := by assumption)
     · rfl
     · rfl
     · rfl
     · c_mods_owned_auto
     intro _hcan_deref)
  | (apply SafeN.read_deref_frame (hS := hS) (hF := FVal.mono (by assumption) hG)
     · rfl
     · rfl
     · rfl
     · c_mods_owned_auto
     intro _hcan_deref))

set_option hygiene false in
/-- Step `p->f` exposing `Canon` for scalar fields when possible, or falling back to `arrow_read`. -/
macro "c_arrow_read_step" : tactic => `(tactic| first
  | (apply SafeN.arrow_read_canon
     · (with_reducible rfl)
     · rfl
     · c_field
     · c_obj_in_auto
     · rfl
     · rfl
     · c_fld_auto
     · rfl
     · c_nomods_member_auto
     intro _hcan_fld)
  | (refine SafeN.arrow_read (by with_reducible rfl) (by rfl) (by c_field)
      (by c_cell_read_auto) ?_ (by first | rfl | assumption)))

open Lean Elab Tactic in
set_option hygiene false in
/-- One step of the Class 1 struct/global/pointer symbolic executor. -/
elab "c_struct_step" : tactic => do
  let alternatives : Array (Array (TSyntax `tactic)) := #[
    #[← `(tactic| c_switch_step)],
    #[← `(tactic| apply SafeN.branch_int),
      ← `(tactic| all_goals (intro hc; c_small_norm_hc))],
    #[← `(tactic| apply SafeN.cond_int),
      ← `(tactic| all_goals (intro hc; c_small_norm_hc))],
    #[← `(tactic| apply SafeN.log_or_int),
      ← `(tactic| all_goals (intro hc; c_small_norm_hc))],
    #[← `(tactic| apply SafeN.log_and_int),
      ← `(tactic| all_goals (intro hc; c_small_norm_hc))],
    #[← `(tactic| c_arrow_read_step)],
    #[← `(tactic| refine SafeN.arrow_lval (by with_reducible rfl) (by rfl) (by c_field)
      ?_ (by first | rfl | assumption) (by first | rfl | assumption))],
    #[← `(tactic| refine SafeN.member_lval0 (by with_reducible rfl) (by c_field)
      ?_ (by first | rfl | assumption))],
    #[← `(tactic| refine SafeN.member_lval (by with_reducible rfl) (by c_field) (by decide)
      ?_ (by first | rfl | assumption))],
    #[← `(tactic| apply SafeN.member_read0), ← `(tactic| (with_reducible rfl)),
      ← `(tactic| c_field), ← `(tactic| c_cell_read_auto)],
    #[← `(tactic| apply SafeN.member_read), ← `(tactic| (with_reducible rfl)),
      ← `(tactic| c_field), ← `(tactic| decide), ← `(tactic| c_cell_read_auto)],
    #[← `(tactic| apply SafeN.cell_deref), ← `(tactic| (with_reducible rfl)),
      ← `(tactic| rfl), ← `(tactic| c_cell_read_auto)],
    #[← `(tactic| apply SafeN.cell_assign (hS := hS)), ← `(tactic| (with_reducible rfl)),
      ← `(tactic| c_nth), ← `(tactic| rfl), ← `(tactic| rfl), ← `(tactic| rfl),
      ← `(tactic| c_nomods_obj), ← `(tactic| c_cast_auto),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.cell_assign_op (hS := hS)), ← `(tactic| (with_reducible rfl)),
      ← `(tactic| rfl), ← `(tactic| c_nth), ← `(tactic| rfl), ← `(tactic| rfl),
      ← `(tactic| rfl), ← `(tactic| c_fld_auto), ← `(tactic| c_nomods_obj),
      ← `(tactic| rfl), ← `(tactic| c_cast_auto),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.cell_u32_inc_dec (hS := hS)), ← `(tactic| (with_reducible rfl)),
      ← `(tactic| c_nth), ← `(tactic| rfl), ← `(tactic| rfl), ← `(tactic| rfl),
      ← `(tactic| rfl), ← `(tactic| c_fld_auto), ← `(tactic| c_nomods_obj),
      ← `(tactic| first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _)),
      ← `(tactic| rfl),
      ← `(tactic| first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.cell_u64_inc_dec (hS := hS)), ← `(tactic| (with_reducible rfl)),
      ← `(tactic| c_nth), ← `(tactic| rfl), ← `(tactic| rfl), ← `(tactic| rfl),
      ← `(tactic| rfl), ← `(tactic| c_fld_auto), ← `(tactic| c_nomods_obj),
      ← `(tactic| first | exact (rfl : (1 : Int) = _) | exact (rfl : (-1 : Int) = _)),
      ← `(tactic| rfl),
      ← `(tactic| first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.bf_assign (hS := hS)), ← `(tactic| (with_reducible rfl)),
      ← `(tactic| (with_reducible rfl)), ← `(tactic| c_nth), ← `(tactic| rfl),
      ← `(tactic| rfl), ← `(tactic| c_fld_auto), ← `(tactic| decide), ← `(tactic| decide),
      ← `(tactic| c_nomods_obj), ← `(tactic| rfl), ← `(tactic| rfl), ← `(tactic| rfl),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| c_decl_struct), ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.read_var (hS := hS)), ← `(tactic| c_lookup),
      ← `(tactic| c_nth), ← `(tactic| first | assumption | rfl),
      ← `(tactic| c_nomods)],
    #[← `(tactic| apply SafeN.read_deref (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| c_nth), ← `(tactic| rfl), ← `(tactic| rfl), ← `(tactic| c_nomods)],
    #[← `(tactic| c_deref_frame_step)],
    #[← `(tactic| c_global_read_step)],
    #[← `(tactic| apply SafeN.var_array), ← `(tactic| c_lookup), ← `(tactic| rfl)],
    #[← `(tactic| apply SafeN.var_lval), ← `(tactic| c_lookup)],
    #[← `(tactic| apply SafeN.enum_const), ← `(tactic| c_lookup),
      ← `(tactic| first | rfl | assumption | (rw [enumConst?_eq_C]; decide))],
    #[← `(tactic| apply SafeN.assign (hS := hS)), ← `(tactic| c_nth),
      ← `(tactic| first | assumption | rfl), ← `(tactic| first | assumption | rfl),
      ← `(tactic| c_nomods), ← `(tactic| c_cast_auto),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.assign_slot_unqual (hS := hS)), ← `(tactic| c_nth),
      ← `(tactic| first | assumption | rfl), ← `(tactic| rfl), ← `(tactic| rfl),
      ← `(tactic| c_nomods), ← `(tactic| c_cast_auto),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.assign_op (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| c_nth), ← `(tactic| rfl), ← `(tactic| rfl), ← `(tactic| c_nomods),
      ← `(tactic| rfl), ← `(tactic| c_cast_auto),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.decl_none (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.decl_some (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| (intro; c_cast_auto)),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.decl_storage (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | (simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux]; decide)),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.str_lit (hS := hS)), ← `(tactic| decide),
      ← `(tactic| (clear hS; intro _ _ hS))],
    #[← `(tactic| apply SafeN.break_stmt (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| c_pop), ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.return_void (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| c_pop),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.return_val (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| c_cast_auto),
      ← `(tactic| c_pop), ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.fall_off (hS := hS)), ← `(tactic| c_pop),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.block_end (hS := hS)), ← `(tactic| c_pop),
      ← `(tactic| (clear hS; intro _ hS))],
    #[← `(tactic| apply SafeN.size_of), ← `(tactic| rfl)],
    #[← `(tactic| apply SafeN.discard)],
    #[← `(tactic| apply SafeN.bin_lhs)],
    #[← `(tactic| apply SafeN.call_arg_next)],
    #[← `(tactic| apply SafeN.cast), ← `(tactic| c_cast_auto)],
    #[← `(tactic| apply SafeN.unop), ← `(tactic| rfl)],
    #[← `(tactic| apply SafeN.binop), ← `(tactic| rfl)],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_mul_ite))],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_ite_mul))],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_add (by first | c_arith | (simp only [ite_bitvec_toInt]; constructor <;> (try split) <;> c_arith))))],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_sub (by first | c_arith | (simp only [ite_bitvec_toInt]; constructor <;> (try split) <;> c_arith))))],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_mul (by first | c_arith | (simp only [ite_bitvec_toInt]; constructor <;> (try split) <;> c_arith))))],
    #[← `(tactic| apply SafeN.ptr0_eq_ptr0), ← `(tactic| rfl),
      ← `(tactic| all_goals (intro hptr_cmp))],
    #[← `(tactic| apply SafeN.ptr0_ne_ptr0), ← `(tactic| rfl),
      ← `(tactic| all_goals (intro hptr_cmp))],
    #[← `(tactic| apply SafeN.of_exprPure rfl)],
    #[← `(tactic| apply SafeN.of_det rfl)],
    #[← `(tactic| c_null_split_step)]]
  for tac in alternatives do
    let saved ← saveState
    try
      focus do
        for step in tac do
          evalTactic step
          if (← getGoals).isEmpty then return
        evalTactic (← `(tactic| all_goals (c_val; c_norm_atoms)))
      return
    catch _ =>
      saved.restore
  throwError "c_struct_step: no SafeN struct/global step applies at the current goal"

/-- Repeat `c_struct_step` across all open subgoals. -/
macro "c_struct_steps" : tactic => `(tactic| repeat (any_goals c_struct_step))

/-! ## General function-body entry & exit for owned / frame objects -/

open Lean Elab Tactic Meta in
/-- Reduce a named local hypothesis to weak head normal form (unfolding `FnSpec.pre`, `FnSpec.ro`,
`hpure`, `OptFObj`, `OptFVal`, `orNull`, etc. without unfolding irreducible heap atoms). -/
elab "c_whnf_hyp " h:ident : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? h.getId | return
  let ty ← instantiateMVars decl.type
  let ty' ← whnf ty
  if ty' != ty then
    let g ← getMainGoal
    let g' ← g.changeLocalDecl decl.fvarId ty'
    replaceMainGoal [g']

open Lean Elab Tactic Meta in
/-- Reduce the current goal to weak head normal form (unfolding `FnSpec.post`, `hpure`, etc.). -/
elab "c_whnf_goal" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let ty' ← whnf ty
  if ty' != ty then
    let g' ← g.change ty'
    replaceMainGoal [g']

set_option hygiene false in
/-- Prove `AllSet vals l` after field writes, reducing `l` in WHNF so named field lists unfold. -/
macro "c_all_set" : tactic => `(tactic| (
  repeat (
    c_whnf_goal
    first
      | exact True.intro
      | (refine ⟨?_, ?_⟩; c_fld_auto))))

set_option hygiene false in
/-- Prove `RetCanon ty rv` automatically for concrete/canonical return values. -/
macro "c_ret_canon" : tactic => `(tactic| first
  | exact RetCanon.of_void rfl
  | exact RetCanon.of_int _ rfl rfl
  | exact RetCanon.of_ptr_null rfl rfl
  | exact RetCanon.of_ptr rfl rfl
  | exact RetCanon.of_fn_null rfl rfl
  | exact RetCanon.of_fn rfl rfl
  | exact RetCanon.of_canon rfl rfl (by assumption)
  | (simp only [RetCanon, CTy.isVoid, CTy.unqual, scalarKind?, Canon, Bool.false_eq_true, ↓reduceIte];
     first | trivial | rfl | assumption | exact ⟨_, rfl⟩))

set_option hygiene false in
/-- Discharge a pure proposition conjunct in a postcondition (`rfl`, `Canon`, `RetCanon`,
`c_arith`, or Lean's built-in `grind` fallback). -/
macro "c_post_pure" : tactic => `(tactic| first
  | exact True.intro
  | rfl
  | assumption
  | c_ret_canon
  | exact ⟨_, rfl⟩
  | c_arith
  | (refine ⟨_, rfl, ?_⟩; first
      | exact ⟨by c_arith, by c_arith⟩
      | (constructor <;> intro h <;> first | cases h | exact absurd h (by decide) | c_arith)
      | (first | exact .inl (by c_arith) | exact .inr (by c_arith))
      | c_arith)
  | grind)

set_option hygiene false in
/-- Discharge a spatial entailment conjunct in a postcondition (`howned : sepList atoms h'`),
resolving the updated heap atom before existential field/monotonicity witnesses so metavariables
unify deterministically. -/
macro "c_post_heap" : tactic => `(tactic| (
  try c_whnf_goal
  first
    | exact howned
    | exact sepList_singleton_elim howned
    | exact sepList_singleton_intro howned
    | exact sobj_of_rec (sepList_singleton_elim howned) (by c_all_set)
    | exact sepList_singleton_intro (sobj_of_rec (sepList_singleton_elim howned) (by c_all_set))
    | exact orNull.intro (sepList_singleton_elim howned)
    | exact orNull.intro (sobj_of_rec (sepList_singleton_elim howned) (by c_all_set))
    | exact Or.inl ⟨by first | rfl | assumption, howned⟩
    | exact Or.inr ⟨by first | rfl | assumption, sepList_singleton_elim howned⟩
    | exact Or.inr ⟨by first | rfl | assumption, sobj_of_rec (sepList_singleton_elim howned) (by c_all_set)⟩
    | exact ⟨_, howned⟩
    | exact ⟨_, sepList_singleton_elim howned⟩
    | exact ⟨_, sepList_singleton_intro (sepList_singleton_elim howned)⟩
    | (refine ⟨_, ?_, sepList_singleton_elim howned⟩; c_stays)
    | (refine ⟨_, ?_, howned⟩; c_stays)
    | (refine ⟨_, ?_, ?_, sepList_singleton_elim howned⟩
       · c_stays
       · first | c_fld_auto | c_post_pure)
    | (refine ⟨_, ?_, ?_, howned⟩
       · c_stays
       · first | c_fld_auto | c_post_pure)
    | exact sepList_pick_all howned (by c_pick_all)))

set_option hygiene false in
/-- Finish a Class 1 body exit, handling empty heaps, `RetCanon`, owned `sobj`/`slot`, `orNull`,
`sobj_of_rec`, and `StaysInit` postconditions automatically. -/
syntax "c_struct_exit" (colGt term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_struct_exit $post:term) => `(tactic| c_exit $post)
  | `(tactic| c_struct_exit) => `(tactic| (
      try dsimp only [paramSlotsC, removeAt, replaceAt] at *
      try simp only [CTy.isVoid, CTy.unqual, ↓reduceIte]
      refine body_exit hk hS (fun h' howned => ?_)
      c_whnf_goal
      first
        | c_post_heap
        | (refine ⟨?_, ?_⟩
           · c_post_pure
           · c_post_heap)
        | (refine ⟨_, ?_, ?_⟩
           · c_post_pure
           · c_post_heap)
        | (refine ⟨_, by c_stays, ?_⟩
           c_post_heap)
        | (refine ⟨_, by c_stays, ?_, ?_⟩
           · c_post_pure
           · c_post_heap)
        | (try simp only [sepList, emp, Canon, removeAt, replaceAt] at howned ⊢
           first
             | exact howned
             | exact ⟨by c_post_pure, howned⟩
             | exact ⟨rfl, howned⟩
             | exact ⟨trivial, howned⟩
             | exact ⟨by c_arith, howned⟩
             | exact Or.inl ⟨rfl, howned⟩
             | exact Or.inr ⟨rfl, howned⟩)))

set_option hygiene false in
/-- Helper that calls `body_enter` from `hl`, supporting `h = PMem.empty` (`atoms0 := []`),
`sepList atoms0 h`, and singleton `A h`, then unfolds the function body and normalizes atoms. -/
macro "c_body_enter_hl" : tactic => `(tactic| (
  first
    | refine body_enter (atoms0 := []) rfl rfl (allScalar_of_allScalarB rfl) hco hH hl ?_
    | refine body_enter (atoms0 := _) rfl rfl (allScalar_of_allScalarB rfl) hco hH hl ?_
    | refine body_enter (atoms0 := [_]) rfl rfl (allScalar_of_allScalarB rfl) hco hH
        (sepList_singleton_intro hl) ?_
  intro m1 hS
  c_unfold_body_fn
  c_norm_atoms))

set_option hygiene false in
/-- Enter a `BodyValid` proof with an arbitrary owned precondition heap (`emp`, `sepList atoms0 h`,
singleton `A h`, or `orNull ...`), automatically unpacking coerced parameters and unfolding the
body and parameter slots. -/
syntax "c_enter_atoms" (colGt rcasesPat)? : tactic

set_option hygiene false in
/-- Rewrite an equation `heq` (possibly on a projection like `g.1 = .null`) across the local
context without failing on dependent hypotheses. -/
macro "c_subst_or_simp " h:ident : tactic => `(tactic| (
  first
    | subst $h
    | (try simp only [$h:ident] at hco
       try simp only [$h:ident] at hro
       try simp only [$h:ident] at hH
       try simp only [$h:ident] at hk
       try simp only [$h:ident] at hS
       try simp only [$h:ident])))

set_option hygiene false in
macro_rules
  | `(tactic| c_enter_atoms $pat:rcasesPat) => `(tactic| (
      c_intro
      c_whnf_hyp hpre
      obtain ⟨$pat:rcasesPat, hl⟩ := hpre
      c_body_enter_hl))
  | `(tactic| c_enter_atoms) => `(tactic| (
      c_intro
      c_whnf_hyp hpre
      first
        | (have hl : sepList [] h := hpre
           try c_unpack_coerced
           c_body_enter_hl)
        | (obtain ⟨hargs_eq, hl⟩ := hpre
           try (subst hargs_eq)
           try c_unpack_coerced
           c_whnf_hyp hl
           first
             | (rcases hl with ⟨hnull_eq, hnull_h⟩ | ⟨hptr_eq, hptr_atom⟩
                · try (subst hnull_h)
                  c_subst_or_simp hnull_eq
                  have hl : sepList [] PMem.empty := rfl
                  c_body_enter_hl
                · c_subst_or_simp hptr_eq
                  have hl := sepList_singleton_intro hptr_atom
                  c_body_enter_hl)
             | c_body_enter_hl)
        | (have hl := sepList_singleton_intro hpre
           try c_unpack_coerced
           c_body_enter_hl)))

/-! ## Top-level Class 1 compound tactics -/

set_option hygiene false in
/-- Discharge a single-struct field getter (`FObj` read-only or `sobj` owned). -/
syntax "c_struct_get" (colGt rcasesPat)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_struct_get) => `(tactic| (
      c_enter_atoms
      c_struct_steps
      all_goals c_struct_exit))
  | `(tactic| c_struct_get returning $post:term) => `(tactic| (
      c_enter_atoms
      c_struct_steps
      all_goals c_exit $post))
  | `(tactic| c_struct_get $pat:rcasesPat) => `(tactic| (
      c_enter_atoms $pat
      c_struct_steps
      all_goals c_struct_exit))
  | `(tactic| c_struct_get $pat:rcasesPat returning $post:term) => `(tactic| (
      c_enter_atoms $pat
      c_struct_steps
      all_goals c_exit $post))

set_option hygiene false in
/-- Discharge a single-struct field setter or struct zero-initializer (with or without null guard). -/
syntax "c_struct_set" (colGt rcasesPat)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_struct_set) => `(tactic| (
      c_enter_atoms
      all_goals (c_struct_steps; all_goals c_struct_exit)))
  | `(tactic| c_struct_set returning $post:term) => `(tactic| (
      c_enter_atoms
      all_goals (c_struct_steps; all_goals c_exit $post)))
  | `(tactic| c_struct_set $pat:rcasesPat) => `(tactic| (
      c_enter_atoms $pat
      all_goals (c_struct_steps; all_goals c_struct_exit)))
  | `(tactic| c_struct_set $pat:rcasesPat returning $post:term) => `(tactic| (
      c_enter_atoms $pat
      all_goals (c_struct_steps; all_goals c_exit $post)))

set_option hygiene false in
/-- Discharge a null-guarded struct or scalar field accessor (`if (!p) return def; return p->field;`,
`if (p) return p->field; else return def;`, `return p ? p->field : def;`) for either `OptFObj`,
`OptFVal`, or owned `orNull` struct preconditions. -/
syntax "c_null_struct_get" (colGt rcasesPat)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_null_struct_get) => `(tactic| (
      c_intro
      c_whnf_hyp hpre
      c_whnf_hyp hro
      first
        | (obtain ⟨hargs_eq, hl⟩ := hpre
           try (subst hargs_eq)
           try c_unpack_coerced
           c_whnf_hyp hl
           first
             | (rcases hl with ⟨hnull_eq, hnull_h⟩ | ⟨hptr_eq, hptr_atom⟩
                · try (subst hnull_h)
                  c_subst_or_simp hnull_eq
                  have hl : sepList [] PMem.empty := rfl
                  c_body_enter_hl
                  c_struct_steps
                  all_goals c_struct_exit
                · c_subst_or_simp hptr_eq
                  have hl := sepList_singleton_intro hptr_atom
                  c_body_enter_hl
                  c_struct_steps
                  all_goals c_struct_exit)
             | (rcases hro with hnull_eq | ⟨_b_opt, hptr_eq, hobj_opt⟩
                · c_subst_or_simp hnull_eq
                  c_body_enter_hl
                  c_struct_steps
                  all_goals c_struct_exit
                · c_subst_or_simp hptr_eq
                  c_body_enter_hl
                  c_struct_steps
                  all_goals c_struct_exit)
             | (c_body_enter_hl
                c_struct_steps
                all_goals c_struct_exit))
        | (have hl : sepList [] h := hpre
           try c_unpack_coerced
           first
             | (rcases hro with hnull_eq | ⟨_b_opt, hptr_eq, hobj_opt⟩
                · c_subst_or_simp hnull_eq
                  c_body_enter_hl
                  c_struct_steps
                  all_goals c_struct_exit
                · c_subst_or_simp hptr_eq
                  c_body_enter_hl
                  c_struct_steps
                  all_goals c_struct_exit)
             | (c_body_enter_hl
                c_struct_steps
                all_goals c_struct_exit))))
  | `(tactic| c_null_struct_get returning $post:term) => `(tactic| (
      c_intro
      c_whnf_hyp hpre
      c_whnf_hyp hro
      obtain ⟨hargs_eq, hl⟩ := hpre
      try (subst hargs_eq)
      try c_unpack_coerced
      c_whnf_hyp hl
      first
        | (rcases hro with hnull_eq | ⟨_b_opt, hptr_eq, hobj_opt⟩
           · c_subst_or_simp hnull_eq
             c_body_enter_hl; c_struct_steps; all_goals c_exit $post
           · c_subst_or_simp hptr_eq
             c_body_enter_hl; c_struct_steps; all_goals c_exit $post)
        | (rcases hl with ⟨hnull_eq, hnull_h⟩ | ⟨hptr_eq, hptr_atom⟩
           · try (subst hnull_h)
             c_subst_or_simp hnull_eq
             have hl : sepList [] PMem.empty := rfl
             c_body_enter_hl; c_struct_steps; all_goals c_exit $post
           · c_subst_or_simp hptr_eq
             have hl := sepList_singleton_intro hptr_atom
             c_body_enter_hl; c_struct_steps; all_goals c_exit $post)))
  | `(tactic| c_null_struct_get $pat:rcasesPat) => `(tactic| (
      c_enter_atoms $pat
      c_whnf_hyp hro
      try (rcases hro with hnull_eq | ⟨_b_opt, hptr_eq, hobj_opt⟩
           · c_subst_or_simp hnull_eq
           · c_subst_or_simp hptr_eq)
      all_goals (c_struct_steps; all_goals c_struct_exit)))
  | `(tactic| c_null_struct_get $pat:rcasesPat returning $post:term) => `(tactic| (
      c_enter_atoms $pat
      c_whnf_hyp hro
      try (rcases hro with hnull_eq | ⟨_b_opt, hptr_eq, hobj_opt⟩
           · c_subst_or_simp hnull_eq
           · c_subst_or_simp hptr_eq)
      all_goals (c_struct_steps; all_goals c_exit $post)))

set_option hygiene false in
/-- Discharge a static global scalar, pointer, `&global`, or array getter (with optional guard). -/
syntax "c_global_get" (colGt rcasesPat)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_global_get) => `(tactic| (
      c_enter_atoms
      c_struct_steps
      all_goals c_struct_exit))
  | `(tactic| c_global_get returning $post:term) => `(tactic| (
      c_enter_atoms
      c_struct_steps
      all_goals c_exit $post))
  | `(tactic| c_global_get $pat:rcasesPat) => `(tactic| (
      c_enter_atoms $pat
      c_struct_steps
      all_goals c_struct_exit))
  | `(tactic| c_global_get $pat:rcasesPat returning $post:term) => `(tactic| (
      c_enter_atoms $pat
      c_struct_steps
      all_goals c_exit $post))

set_option hygiene false in
/-- Unified Class 1 prover: discharges single-struct getters, setters, null-guarded struct
accessors, struct zero-initializers, single-pointer deref accessors, and static global getters
in one line. -/
syntax "c_accessor" (colGt rcasesPat)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_accessor) => `(tactic| first
      | c_null_struct_get
      | c_struct_get
      | c_struct_set
      | c_global_get)
  | `(tactic| c_accessor returning $post:term) => `(tactic| first
      | c_null_struct_get returning $post
      | c_struct_get returning $post
      | c_struct_set returning $post
      | c_global_get returning $post)
  | `(tactic| c_accessor $pat:rcasesPat) => `(tactic| first
      | c_null_struct_get $pat
      | c_struct_get $pat
      | c_struct_set $pat
      | c_global_get $pat)
  | `(tactic| c_accessor $pat:rcasesPat returning $post:term) => `(tactic| first
      | c_null_struct_get $pat returning $post
      | c_struct_get $pat returning $post
      | c_struct_set $pat returning $post
      | c_global_get $pat returning $post)

/-! ## Self-Contained Verification Tests (Class 1 Patterns) -/

section SelfTests

/-- Test struct `struct Ctx { int count; unsigned flags; const char *name; };` (16 bytes, align 8). -/
private def testCtxTy : CTy := .structTy "Ctx"

private def testCtxLayout : SLayout where
  size := 16
  align := 8
  cells := [
    ("count", 0, .int .i32),
    ("flags", 4, .int .u32),
    ("name",  8, .ptr (.const_ (.int .i8)))
  ]

/-- 1. Single-struct read-only field getter (`FObj`): `int ctx_count(const struct Ctx *p) { return p->count; }` -/
private def testStructGetFn : FnDef where
  name := "ctx_count"
  retTy := .int .i32
  params := [{ name := "p", ty := .ptr (.const_ testCtxTy) }]
  body := .block [.returnStmt (some (.arrow (.var "p") "count"))]

private def testStructGetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ testCtxTy)]
  retTy := .int .i32
  ghost := BlockId × BitVec 32
  pre := fun g args => hpure (args = [.ptr g.1 0])
  ro := fun g _ F => FObj tags F g.1 testCtxLayout (recOf [("count", .int .i32 g.2)])
  post := fun g _ rv => hpure (rv = .int .i32 g.2)

private theorem test_struct_get_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hL : HasLayout prog.tags testCtxTy testCtxLayout) :
    BodyValid prog cfg ext G n "ctx_count" testStructGetFn (testStructGetSpec prog.tags) := by
  c_struct_get

/-- 2. Single-struct owned field getter (`sobj`): `const char *ctx_name(struct Ctx *p) { return p->name; }` -/
private def testOwnedGetFn : FnDef where
  name := "ctx_name"
  retTy := .ptr (.const_ (.int .i8))
  params := [{ name := "p", ty := .ptr testCtxTy }]
  body := .block [.returnStmt (some (.arrow (.var "p") "name"))]

private def testOwnedGetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr testCtxTy]
  retTy := .ptr (.const_ (.int .i8))
  ghost := AllocKind × BlockId × Val
  pre := fun g args h =>
    args = [.ptr g.2.1 0] ∧ sobj tags g.1 g.2.1 testCtxLayout (recOf [("name", g.2.2)]) h
  post := fun g _ rv h =>
    rv = g.2.2 ∧ sobj tags g.1 g.2.1 testCtxLayout (recOf [("name", g.2.2)]) h

private theorem test_owned_struct_get_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hL : HasLayout prog.tags testCtxTy testCtxLayout) :
    BodyValid prog cfg ext G n "ctx_name" testOwnedGetFn (testOwnedGetSpec prog.tags) := by
  c_accessor

/-- 3. Single-struct field setter (`sobj` + `StaysInit`):
`void ctx_set_count(struct Ctx *p, int v) { p->count = v; }` -/
private def testStructSetFn : FnDef where
  name := "ctx_set_count"
  retTy := .void
  params := [{ name := "p", ty := .ptr testCtxTy }, { name := "v", ty := .int .i32 }]
  body := .block [.expr (.assign .eq (.arrow (.var "p") "count") (.var "v"))]

private def testStructSetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr testCtxTy, .int .i32]
  retTy := .void
  ghost := AllocKind × BlockId × (String → Option Val) × BitVec 32
  pre := fun g args h =>
    args = [.ptr g.2.1 0, .int .i32 g.2.2.2] ∧ sobj tags g.1 g.2.1 testCtxLayout g.2.2.1 h
  post := fun g _ rv h =>
    rv = .void ∧ ∃ vals', StaysInit g.2.2.1 vals' ∧ vals' "count" = some (.int .i32 g.2.2.2) ∧
      sobj tags g.1 g.2.1 testCtxLayout vals' h

private theorem test_struct_set_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hL : HasLayout prog.tags testCtxTy testCtxLayout) :
    BodyValid prog cfg ext G n "ctx_set_count" testStructSetFn (testStructSetSpec prog.tags) := by
  c_struct_set

/-- 4. Null-guarded struct field accessor (`OptFObj`):
`int ctx_count_or_neg1(const struct Ctx *p) { if (!p) return -1; return p->count; }` -/
private def testNullStructGetFn : FnDef where
  name := "ctx_count_or_neg1"
  retTy := .int .i32
  params := [{ name := "p", ty := .ptr (.const_ testCtxTy) }]
  body := .block [
    .ifStmt (.unary .logNot (.var "p")) (.returnStmt (some (.unary .neg (.lit 1)))) none,
    .returnStmt (some (.arrow (.var "p") "count"))
  ]

private def testNullStructGetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ testCtxTy)]
  retTy := .int .i32
  ghost := Val × BitVec 32
  pre := fun g args => hpure (args = [g.1])
  ro := fun g _ F => OptFObj tags F g.1 testCtxLayout (recOf [("count", .int .i32 g.2)])
  post := fun g _ rv => hpure (RetCanon (.int .i32) rv ∧
    (g.1 = .null → rv = .int .i32 (BitVec.ofInt 32 (-1))) ∧
    (g.1 ≠ .null → rv = .int .i32 g.2))

private theorem test_null_struct_get_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hL : HasLayout prog.tags testCtxTy testCtxLayout) :
    BodyValid prog cfg ext G n "ctx_count_or_neg1" testNullStructGetFn
      (testNullStructGetSpec prog.tags) := by
  c_null_struct_get returning (fun _ hl => by
    refine ⟨⟨?_, ?_, ?_⟩, hl⟩
    · c_ret_canon
    · intro h; first | rfl | grind
    · intro h; first | rfl | grind)

/-- 4b. Null-guarded struct field accessor with canonical safety spec (zero manual postcondition!): -/
private def testNullStructSafeSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ testCtxTy)]
  retTy := .int .i32
  ghost := Val × BitVec 32
  pre := fun g args => hpure (args = [g.1])
  ro := fun g _ F => OptFObj tags F g.1 testCtxLayout (recOf [("count", .int .i32 g.2)])
  post := fun _ _ rv => hpure (RetCanon (.int .i32) rv)

private theorem test_null_struct_safe_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hL : HasLayout prog.tags testCtxTy testCtxLayout) :
    BodyValid prog cfg ext G n "ctx_count_or_neg1" testNullStructGetFn
      (testNullStructSafeSpec prog.tags) := by
  c_accessor

/-- 5. Null-guarded struct zero-initializer (`orNull` + `sobj_of_rec`):
`int ctx_init(struct Ctx *p) { if (!p) return -1; p->count = 0; p->flags = 0; p->name = (void*)0; return 0; }` -/
private def testStructZeroInitFn : FnDef where
  name := "ctx_init"
  retTy := .int .i32
  params := [{ name := "p", ty := .ptr testCtxTy }]
  body := .block [
    .ifStmt (.unary .logNot (.var "p")) (.returnStmt (some (.unary .neg (.lit 1)))) none,
    .expr (.assign .eq (.arrow (.var "p") "count") (.lit 0)),
    .expr (.assign .eq (.arrow (.var "p") "flags") (.lit 0)),
    .expr (.assign .eq (.arrow (.var "p") "name") (.cast (.ptr .void) (.lit 0))),
    .returnStmt (some (.lit 0))
  ]

private def testCtxZeroVals : List (String × Val) :=
  [("count", .int .i32 0), ("flags", .int .u32 0), ("name", .null)]

private def testStructZeroInitSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr testCtxTy]
  retTy := .int .i32
  ghost := AllocKind × BlockId × Val × (String → Option Val)
  pre := fun g args h =>
    args = [g.2.2.1] ∧ orNull g.2.2.1 (.ptr g.2.1 0) (sobj tags g.1 g.2.1 testCtxLayout g.2.2.2) h
  post := fun g _ rv h =>
    RetCanon (.int .i32) rv ∧
    orNull g.2.2.1 (.ptr g.2.1 0) (sobj tags g.1 g.2.1 testCtxLayout (recOf testCtxZeroVals)) h

private theorem test_struct_zero_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hL : HasLayout prog.tags testCtxTy testCtxLayout) :
    BodyValid prog cfg ext G n "ctx_init" testStructZeroInitFn
      (testStructZeroInitSpec prog.tags) := by
  c_accessor

/-- 6. Static global scalar getter (modeled after `psl_builtin_file_time`):
`long get_file_time(void) { return _g_time; }` -/
private def testGlobalScalarFn : FnDef where
  name := "get_file_time"
  retTy := .int .i64
  params := []
  body := .block [.returnStmt (some (.var "_g_time"))]

private def testGlobalScalarSpec : FnSpec where
  paramTys := []
  retTy := .int .i64
  post := fun _ _ rv => hpure (RetCanon (.int .i64) rv)
  pre := fun _ _ => emp

private theorem test_global_scalar_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} {bg : BlockId} {v : Val}
    (_hbind : (prog.fnStatics "get_file_time" ++ prog.globalEnv).lookup "_g_time" = some (bg, .int .i64))
    (_hfval : FVal prog.tags G bg (.int .i64) v) :
    BodyValid prog cfg ext G n "get_file_time" testGlobalScalarFn testGlobalScalarSpec := by
  c_global_get

/-- 7. Static global pointer getter (modeled after `libssh2_build_options`):
`const char *get_opts(void) { return g_opts; }` -/
private def testGlobalPtrFn : FnDef where
  name := "get_opts"
  retTy := .ptr (.const_ (.int .i8))
  params := []
  body := .block [.returnStmt (some (.var "g_opts"))]

private def testGlobalPtrSpec : FnSpec where
  paramTys := []
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (RetCanon (.ptr (.const_ (.int .i8))) rv)

private theorem test_global_ptr_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} {bg : BlockId} {v : Val}
    (_hbind : (prog.fnStatics "get_opts" ++ prog.globalEnv).lookup "g_opts" =
      some (bg, .ptr (.const_ (.int .i8))))
    (_hfval : FVal prog.tags G bg (.ptr (.const_ (.int .i8))) v) :
    BodyValid prog cfg ext G n "get_opts" testGlobalPtrFn testGlobalPtrSpec := by
  c_accessor

/-- 8. Static global address-of getter with guard (modeled after `nghttp3_version`):
`const struct Ctx *get_info(int min_ver) { if (min_ver > 100) return (void*)0; return &g_info; }` -/
private def testGlobalAddrFn : FnDef where
  name := "get_info"
  retTy := .ptr (.const_ testCtxTy)
  params := [{ name := "min_ver", ty := .int .i32 }]
  body := .block [
    .ifStmt (.binary .gt (.var "min_ver") (.lit 100))
      (.returnStmt (some (.cast (.ptr .void) (.lit 0)))) none,
    .returnStmt (some (.addrOf (.var "g_info")))
  ]

private def testGlobalAddrSpec : FnSpec where
  paramTys := [.int .i32]
  retTy := .ptr (.const_ testCtxTy)
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (RetCanon (.ptr (.const_ testCtxTy)) rv)

private theorem test_global_addr_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} {bg : BlockId}
    (_hbind : (prog.fnStatics "get_info" ++ prog.globalEnv).lookup "g_info" = some (bg, testCtxTy)) :
    BodyValid prog cfg ext G n "get_info" testGlobalAddrFn testGlobalAddrSpec := by
  c_global_get

/-- 9. Static global array getter (modeled after `psl_builtin_sha1sum`):
`const char *get_sha1(void) { return g_sha1; }` -/
private def testGlobalArrFn : FnDef where
  name := "get_sha1"
  retTy := .ptr (.const_ (.int .i8))
  params := []
  body := .block [.returnStmt (some (.var "g_sha1"))]

private def testGlobalArrSpec : FnSpec where
  paramTys := []
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (RetCanon (.ptr (.const_ (.int .i8))) rv)

private theorem test_global_arr_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} {bg : BlockId}
    (_hbind : (prog.fnStatics "get_sha1" ++ prog.globalEnv).lookup "g_sha1" =
      some (bg, .array (.const_ (.int .i8)) (some 41))) :
    BodyValid prog cfg ext G n "get_sha1" testGlobalArrFn testGlobalArrSpec := by
  c_global_get

/-- 10. Single-pointer scalar getter & setter (`FVal` and `slot`): -/
private def testDerefGetFn : FnDef where
  name := "deref_get"
  retTy := .int .i32
  params := [{ name := "p", ty := .ptr (.const_ (.int .i32)) }]
  body := .block [.returnStmt (some (.deref (.var "p")))]

private def testDerefGetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i32))]
  retTy := .int .i32
  ghost := BlockId × Val
  pre := fun g args => hpure (args = [.ptr g.1 0])
  ro := fun g _ F => FVal tags F g.1 (.int .i32) g.2
  post := fun g _ rv => hpure (rv = g.2)

private theorem test_deref_get_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "deref_get" testDerefGetFn (testDerefGetSpec prog.tags) := by
  c_accessor

private def testDerefSetFn : FnDef where
  name := "deref_set"
  retTy := .void
  params := [{ name := "p", ty := .ptr (.int .i32) }, { name := "v", ty := .int .i32 }]
  body := .block [.expr (.assign .eq (.deref (.var "p")) (.var "v"))]

private def testDerefSetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .i32), .int .i32]
  retTy := .void
  ghost := AllocKind × BlockId × Option Val × BitVec 32
  pre := fun g args h =>
    args = [.ptr g.2.1 0, .int .i32 g.2.2.2] ∧ slot tags g.1 g.2.1 (.int .i32) g.2.2.1 h
  post := fun g _ rv h =>
    rv = .void ∧ slot tags g.1 g.2.1 (.int .i32) (some (.int .i32 g.2.2.2)) h

private theorem test_deref_set_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "deref_set" testDerefSetFn (testDerefSetSpec prog.tags) := by
  c_accessor

end SelfTests

end C99.Logic
