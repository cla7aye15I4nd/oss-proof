import Lean
import Logic.Interface.WPRules
import Logic.Interface.VCGen
import Logic.Interface.LibcAxioms

/-!
# Heap-Aware Separation-Logic & WP Proof Automation Engine (`Logic.Interface.Auto`)

0-TCB proof-producing automation built strictly above the opaque abstraction barrier:
- NEVER imports `Semantics`, `Libc`, `Spec`, or `Logic.Soundness` (audited by `check-arch`).
- Every tactic emits kernel-typechecked proof terms via `SepExpr.cancel_eq` / `WPRules`.

Exports:
1. Framed state-transforming WP lemmas (`wp_load_field_framed`, `wp_store_field_framed`,
   `wp_load_global_framed`, `wp_store_global_framed`, `wp_load_ptr_framed`,
   `wp_store_ptr_framed`, `wp_load_byte_framed`, `wp_store_byte_framed`,
   `wp_call_ext_framed`, `wp_call_internal_framed`).
2. `sep_cancel` — automatic reflective AC separation-logic cancellation & wildcard framing.
3. `wp_eval` — automatic pure-expression & `castLocal` VC discharger (`@[c_vc]` + `omega`).
4. `wp_step` / `wp_auto` — heap-aware symbolic execution over Core-IR statements (`skip`,
   `label`, `seq`, `do {} while (0)`, `scope`, `setLocal`, `load`/`store` on struct fields &
   globals, `return`), updating spatial heap hypotheses in place.
-/

namespace Logic.Interface

/-! ## 0. Extra `@[c_vc]` Pure-Eval Simplification Lemmas -/

@[c_vc] theorem evalCast_const (ty : Core.CTy) (v : AbsVal) :
    PureEval.evalCast (.const_ ty) v = PureEval.evalCast ty v := by
  simp [PureEval.evalCast, Core.CTy.unqual]

@[c_vc] theorem evalCast_ptr_null (ty : Core.CTy) :
    PureEval.evalCast (.ptr ty) .null = some .null := rfl

@[c_vc] theorem evalCast_ptr_ptr (ty : Core.CTy) (b : Nat) (off : Int) (lo hi : Nat) :
    PureEval.evalCast (.ptr ty) (.ptr b off lo hi) = some (.ptr b off lo hi) := rfl

@[c_vc] theorem evalCast_fnPtr_same (rty : Core.CTy) (ptys : List Core.CTy) (va : Bool)
    (sym : Core.SymRef) :
    PureEval.evalCast (.fnPtr rty ptys va) (.fnPtr sym (.fnPtr rty ptys va)) =
      some (.fnPtr sym (.fnPtr rty ptys va)) := by
  simp [PureEval.evalCast, Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?]

@[c_vc] theorem isTruthy_null : PureEval.isTruthy .null = some false := rfl

@[c_vc] theorem isTruthy_ptr (b : Nat) (off : Int) (lo hi : Nat) :
    PureEval.isTruthy (.ptr b off lo hi) = some true := rfl

@[c_vc] theorem isTruthy_int (k : Core.IntKind) (v : Int) :
    PureEval.isTruthy (.int k v) = some (v != 0) := rfl

@[c_vc high] theorem isTruthy_ite_i32 (P : Prop) [Decidable P] :
    PureEval.isTruthy (.int .i32 (if P then 1 else 0)) = some (decide P) := by
  by_cases h : P <;> simp [h, PureEval.isTruthy]

@[c_vc high] theorem isTruthy_ite_logNot (b : Bool) :
    PureEval.isTruthy (.int .i32 (if b = true then 0 else 1)) = some (!b) := by
  cases b <;> rfl

/-- Build an initial parameter environment directly via nested `AbsEnv.update`s (no `List.zip`/
`List.take`/`List.lookup`), so parameter lookups reduce in O(1) during `wp_eval`. -/
def AbsEnv.ofParams : List String → List AbsVal → AbsEnv
  | [], _ => AbsEnv.ofFn (fun _ => none)
  | _, [] => AbsEnv.ofFn (fun _ => none)
  | k :: ks, v :: vs => (AbsEnv.ofParams ks vs).update k v

theorem AbsEnv.ofParams_eq_ofFn :
    ∀ (ks : List String) (vs : List AbsVal),
      AbsEnv.ofParams ks vs =
        AbsEnv.ofFn (fun name => List.lookup name (ks.zip (vs.take ks.length)))
  | [], _ => by simp [AbsEnv.ofParams, AbsEnv.ofFn]
  | _ :: _, [] => by simp [AbsEnv.ofParams, AbsEnv.ofFn]
  | k :: ks, v :: vs => by
    have ih := AbsEnv.ofParams_eq_ofFn ks vs
    simp only [AbsEnv.ofParams, ih, AbsEnv.update, AbsEnv.ofFn, List.length_cons]
    congr 1
    funext name
    rw [List.take_succ_cons, List.zip_cons_cons, List.lookup]
    cases (name == k) <;> simp

@[c_vc] theorem absEnv_update_vals (env : AbsEnv) (k : String) (v : AbsVal) (y : String) :
    (env.update k v).vals y = if y = k then some v else env.vals y := by
  simp [AbsEnv.update]

@[c_vc] theorem absEnv_ofParams_cons_vals (k : String) (ks : List String)
    (v : AbsVal) (vs : List AbsVal) (y : String) :
    (AbsEnv.ofParams (k :: ks) (v :: vs)).vals y =
      if y = k then some v else (AbsEnv.ofParams ks vs).vals y := by
  simp [AbsEnv.ofParams, AbsEnv.update]

@[c_vc] theorem absEnv_ofParams_nil_vals (vs : List AbsVal) (y : String) :
    (AbsEnv.ofParams [] vs).vals y = none := rfl

@[c_vc] theorem absEnv_ofFn_vals (f : String → Option AbsVal) (y : String) :
    (AbsEnv.ofFn f).vals y = f y := rfl

@[c_vc] theorem absEnv_clearVals_vals (env : AbsEnv) (names : List String) (y : String) :
    (env.clearVals names).vals y = if names.contains y then none else env.vals y := rfl

@[c_vc] theorem absEnv_restoreScope_vals (outer inner : AbsEnv) (names : List String) (y : String) :
    (AbsEnv.restoreScope outer inner names).vals y =
      if names.contains y then outer.vals y else inner.vals y := rfl

/-- One-line helper for evaluating `base + idx` (`char *` / `uint8_t *`) in `PureEval.evalRichExpr`. -/
theorem evalRichExpr_ptrAdd_byte (tags : Core.TypeEnv) (env : AbsEnv) (base idx : Core.Expr)
    (b lo hi : Nat) (off idxV : Int) (k : Core.IntKind)
    (hBase : PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hIdx : PureEval.evalExpr env idx = some (.int k idxV))
    (h0 : 0 ≤ off + idxV) (h63 : off + idxV < 2 ^ 63)
    (hlo : lo ≤ (off + idxV).toNat) (hhi : (off + idxV).toNat ≤ hi) :
    PureEval.evalRichExpr tags env [] (.ptrAdd base (.int .i8) idx) =
      some (.ptr b (off + idxV) lo hi, [.ptr b off lo hi], []) := by
  simp [PureEval.evalRichExpr, PureEval.evalRichExpr_of_evalExpr tags env [] hBase,
    PureEval.evalRichExpr_of_evalExpr tags env [] hIdx, PureEval.asInt?,
    VCGen.evalPtrAdd_byte tags h0 h63 hlo hhi]

/-! ## 1. Framed Algebraic & State-Transforming WP Lemmas (0 TCB) -/

namespace IProp

/-- Any `IProp` entails `fun _ => True`. -/
theorem entails_true {H : Type u} (P : IProp H) : P ⊢ (fun _ => True) := fun _ _ => trivial

variable {H : Type u} [SepAlg H]

/-- Absorb an arbitrary right-hand frame into `fun _ => True`. -/
theorem sep_entails_true_right (P Q : IProp H) : (P ∗ Q) ⊢ (P ∗ fun _ => True) :=
  sep_mono (entails_refl P) (entails_true Q)

/-- Introduce a trivial `fun _ => True` frame alongside any assertion `P`. -/
theorem sep_true_of_atom (P : IProp H) : P ⊢ (P ∗ fun _ => True) :=
  entails_trans (sep_emp_right_inv P) (sep_mono (entails_refl P) (entails_true emp))

/-- Combine two compatible heaplets satisfying `P` and `Q` into `(P ∗ Q) (op h1 h2)`. -/
theorem sep_combine {P Q : IProp H} {h1 h2 : H} (hc : SepAlg.compat h1 h2)
    (hP : P h1) (hQ : Q h2) : (P ∗ Q) (SepAlg.op h1 h2) :=
  ⟨h1, h2, hc, rfl, hP, hQ⟩

/-- Absorb an arbitrary separating conjunction of remaining atoms into `fun _ => True`. -/
theorem sep_absorb_true_left (A B : IProp H) : (A ∗ B) ⊢ (fun _ => True) :=
  fun _ _ => trivial

end IProp

section FramedWP

open Core

namespace CProgramLogic

/-- Framed struct-field load: preserves `(ValidPtr ∗ (PointsTo ∗ Rest)) h` untouched. -/
theorem wp_load_field_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst : String) (base : Expr) (tag fld : String)
    (ty : CTy) (b : Nat) (off : Int) (lo hi : Nat) (fl : FieldLayout)
    (v v' : AbsVal) (Rest : IProp L.Heap) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap)
    (env : AbsEnv) (h : L.Heap)
    (hBase : PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hFl : fieldLayout? prog.tags tag fld = some fl)
    (hNotBf : fl.bitOffset? = none)
    (hOff : 0 ≤ off)
    (hLo : lo ≤ off.toNat + fl.offset)
    (hHi : off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi)
    (hSz : sizeofTy prog.tags ty.unqual ≤ sizeofTy prog.tags fl.ty)
    (hCast : castLocal (fnLocalTys fn) dst v = some v')
    (hH : (@IProp.sep L.Heap L.sepAlg (L.ValidPtr (.ptr b off lo hi))
      (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b (off + fl.offset) ty (some v)) Rest)) h)
    (hNext : Q (env.update dst v') h) :
    L.wp prog fn (.load dst (.fieldAddr base tag fld) ty) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_load_field prog fn dst base tag fld ty b off lo hi fl v v' Q R env
    hBase hFl hNotBf hOff hLo hHi hSz hCast h
  refine ⟨?_, hNext⟩
  exact IProp.sep_mono (IProp.entails_refl _) (IProp.sep_entails_true_right _ _) h hH

/-- Framed `const`-qualified struct-field load from a mutable `PointsTo` (for `const struct *` getters):
preserves the mutable `(ValidPtr ∗ (PointsTo ... ty ∗ Rest)) h` untouched! -/
theorem wp_load_field_framed_const (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst : String) (base : Expr) (tag fld : String)
    (ty : CTy) (b : Nat) (off : Int) (lo hi : Nat) (fl : FieldLayout)
    (v v' : AbsVal) (Rest : IProp L.Heap) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap)
    (env : AbsEnv) (h : L.Heap)
    (hBase : PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hFl : fieldLayout? prog.tags tag fld = some fl)
    (hNotBf : fl.bitOffset? = none)
    (hOff : 0 ≤ off)
    (hLo : lo ≤ off.toNat + fl.offset)
    (hHi : off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi)
    (hSz : sizeofTy prog.tags ty.unqual ≤ sizeofTy prog.tags fl.ty)
    (hCast : castLocal (fnLocalTys fn) dst v = some v')
    (hH : (@IProp.sep L.Heap L.sepAlg (L.ValidPtr (.ptr b off lo hi))
      (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b (off + fl.offset) ty (some v)) Rest)) h)
    (hNext : Q (env.update dst v') h) :
    L.wp prog fn (.load dst (.fieldAddr base tag fld) (.const_ ty)) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_load_field prog fn dst base tag fld (.const_ ty) b off lo hi fl v v' Q R env
    hBase hFl hNotBf hOff hLo hHi (by simpa [CTy.unqual] using hSz) hCast h
  refine ⟨?_, hNext⟩
  exact IProp.sep_mono (IProp.entails_refl _)
    (IProp.sep_mono (L.pointsTo_weaken_const _ _ _ _ _) (IProp.entails_true _)) h hH

/-- Framed struct-field store: updates `PointsTo ... oldV?` to `PointsTo ... (some v')` in place
while keeping `ValidPtr ∗ Rest` intact. -/
theorem wp_store_field_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (base : Expr) (tag fld : String)
    (ty : CTy) (val : Expr) (b : Nat) (off : Int) (lo hi : Nat) (fl : FieldLayout)
    (oldV? : Option AbsVal) (v v' : AbsVal) (Rest : IProp L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) (h : L.Heap)
    (hBase : PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hVal : PureEval.evalExpr env val = some v)
    (hCast : PureEval.evalCast ty v = some v')
    (hNotF32 : ∀ bits, v' ≠ .flt .f32 bits)
    (hMutTy : !ty.isConst = true)
    (hFl : fieldLayout? prog.tags tag fld = some fl)
    (hNotBf : fl.bitOffset? = none)
    (hMutFl : !fl.ty.isConst = true)
    (hOff : 0 ≤ off)
    (hLo : lo ≤ off.toNat + fl.offset)
    (hHi : off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi)
    (hSz : sizeofTy prog.tags ty.unqual ≤ sizeofTy prog.tags fl.ty)
    (hH : (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b (off + fl.offset) ty oldV?)
      (@IProp.sep L.Heap L.sepAlg (L.ValidPtr (.ptr b off lo hi)) Rest)) h)
    (hNext : ∀ h',
      (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b (off + fl.offset) ty (some v'))
        (@IProp.sep L.Heap L.sepAlg (L.ValidPtr (.ptr b off lo hi)) Rest)) h' → Q env h') :
    L.wp prog fn (.store (.fieldAddr base tag fld) ty val) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_store_field prog fn base tag fld ty val b off lo hi fl oldV? v v' Q R env
    hBase hVal hCast hNotF32 hMutTy hFl hNotBf hMutFl hOff hLo hHi hSz h
  refine IProp.sep_mono (IProp.entails_refl _) ?_ h hH
  intro hk hVR
  refine ⟨IProp.sep_entails_true_right _ _ hk hVR, ?_⟩
  intro hp hc hPt
  exact hNext (L.sepAlg.op hk hp)
    (IProp.sep_comm _ _ _ ⟨hk, hp, hc, rfl, hVR, hPt⟩)

/-- Framed global-variable load: preserves `(GlobalPointsTo ∗ Rest) h` untouched. -/
theorem wp_load_global_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst : String) (sym : SymRef) (gty ty : CTy)
    (v v' : AbsVal) (Rest : IProp L.Heap) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap)
    (env : AbsEnv) (h : L.Heap)
    (hCast : castLocal (fnLocalTys fn) dst v = some v')
    (hH : (@IProp.sep L.Heap L.sepAlg (L.GlobalPointsTo prog.tags sym ty (some v)) Rest) h)
    (hNext : Q (env.update dst v') h) :
    L.wp prog fn (.load dst (.addrOfGlobal sym gty) ty) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_load_global prog fn dst sym gty ty v v' Q R env hCast h
  exact ⟨IProp.sep_entails_true_right _ _ h hH, hNext⟩

/-- Framed global-variable store: updates `GlobalPointsTo ... oldV?` to `some v'` in place. -/
theorem wp_store_global_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (sym : SymRef) (gty ty : CTy) (val : Expr)
    (oldV? : Option AbsVal) (v v' : AbsVal) (Rest : IProp L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) (h : L.Heap)
    (hVal : PureEval.evalExpr env val = some v)
    (hCast : PureEval.evalCast ty v = some v')
    (hNotF32 : ∀ bits, v' ≠ .flt .f32 bits)
    (hMutTy : !ty.isConst = true)
    (hH : (@IProp.sep L.Heap L.sepAlg (L.GlobalPointsTo prog.tags sym ty oldV?) Rest) h)
    (hNext : ∀ h',
      (@IProp.sep L.Heap L.sepAlg (L.GlobalPointsTo prog.tags sym ty (some v')) Rest) h' → Q env h') :
    L.wp prog fn (.store (.addrOfGlobal sym gty) ty val) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_store_global prog fn sym gty ty val oldV? v v' Q R env hVal hCast hNotF32 hMutTy h
  refine IProp.sep_mono (IProp.entails_refl _) ?_ h hH
  intro hk hR hp hc hG
  exact hNext (L.sepAlg.op hk hp) (IProp.sep_comm _ _ _ ⟨hk, hp, hc, rfl, hR, hG⟩)

/-- Framed typed pointer load: preserves `(PointsTo ∗ Rest) h` untouched. -/
theorem wp_load_ptr_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst : String) (addr : Expr) (ty : CTy)
    (b : Nat) (off : Int) (lo hi : Nat) (v v' : AbsVal) (Rest : IProp L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) (h : L.Heap)
    (hAddr : PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hOff : 0 ≤ off)
    (hLo : lo ≤ off.toNat)
    (hHi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi)
    (hCast : castLocal (fnLocalTys fn) dst v = some v')
    (hLive : L.LivePtr (.ptr b off lo hi) h)
    (hH : (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b off ty (some v)) Rest) h)
    (hNext : Q (env.update dst v') h) :
    L.wp prog fn (.load dst addr ty) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_load_ptr prog fn dst addr [] [] [] ty b off lo hi v v' Q R env
    (PureEval.evalRichExpr_of_evalExpr prog.tags env [] hAddr) hOff hLo hHi hCast h
  exact ⟨(fun _ hm => by cases hm), (fun _ _ hm => by cases hm), (fun _ _ hm => by cases hm),
    hLive, IProp.sep_entails_true_right _ _ h hH, hNext⟩

/-- Framed typed pointer store: updates `PointsTo ... oldV?` to `some v'` in place. -/
theorem wp_store_ptr_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (addr : Expr) (ty : CTy) (val : Expr)
    (b : Nat) (off : Int) (lo hi : Nat) (oldV? : Option AbsVal) (v v' : AbsVal)
    (Rest : IProp L.Heap) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap)
    (env : AbsEnv) (h : L.Heap)
    (hAddr : PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hVal : PureEval.evalExpr env val = some v)
    (hCast : PureEval.evalCast ty v = some v')
    (hNotF32 : ∀ bits, v' ≠ .flt .f32 bits)
    (hMutTy : !ty.isConst = true)
    (hOff : 0 ≤ off)
    (hLo : lo ≤ off.toNat)
    (hHi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi)
    (hLive : L.LivePtr (.ptr b off lo hi) h)
    (hH : (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b off ty oldV?) Rest) h)
    (hNext : ∀ h',
      (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b off ty (some v')) Rest) h' → Q env h') :
    L.wp prog fn (.store addr ty val) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_store_ptr prog fn addr [] [] [] ty val b off lo hi oldV? v v' Q R env
    (PureEval.evalRichExpr_of_evalExpr prog.tags env [] hAddr) hVal hCast hNotF32 hMutTy hOff hLo hHi h
  refine ⟨(fun _ hm => by cases hm), (fun _ _ hm => by cases hm), (fun _ _ hm => by cases hm), hLive, ?_⟩
  refine IProp.sep_mono (IProp.entails_refl _) ?_ h hH
  intro hk hR hp hc hPt
  exact hNext (L.sepAlg.op hk hp) (IProp.sep_comm _ _ _ ⟨hk, hp, hc, rfl, hR, hPt⟩)

/-- Framed typed pointer store backed by `ValidPtr` (derives `LivePtr` automatically). -/
theorem wp_store_ptr_valid_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (addr : Expr) (ty : CTy) (val : Expr)
    (b : Nat) (off : Int) (lo hi : Nat) (oldV? : Option AbsVal) (v v' : AbsVal)
    (Rest : IProp L.Heap) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap)
    (env : AbsEnv) (h : L.Heap)
    (hAddr : PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hVal : PureEval.evalExpr env val = some v)
    (hCast : PureEval.evalCast ty v = some v')
    (hNotF32 : ∀ bits, v' ≠ .flt .f32 bits)
    (hMutTy : !ty.isConst = true)
    (hOff : 0 ≤ off)
    (hLo : lo ≤ off.toNat)
    (hHi : off.toNat + sizeofTy prog.tags ty.unqual ≤ hi)
    (hH : (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b off ty oldV?)
      (@IProp.sep L.Heap L.sepAlg (L.ValidPtr (.ptr b off lo hi)) Rest)) h)
    (hNext : ∀ h',
      (@IProp.sep L.Heap L.sepAlg (L.PointsTo prog.tags b off ty (some v'))
        (@IProp.sep L.Heap L.sepAlg (L.ValidPtr (.ptr b off lo hi)) Rest)) h' → Q env h') :
    L.wp prog fn (.store addr ty val) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  have hLive : L.LivePtr (.ptr b off lo hi) h := by
    rcases hH with ⟨h1, h2, hc1, rfl, _, h2a, h2b, hc2, rfl, hVP, _⟩
    exact L.livePtr_mono_right _ h1 _ hc1
      (L.livePtr_mono_left _ h2a h2b hc2 (L.validPtr_livePtr _ h2a hVP))
  exact L.wp_store_ptr_framed prog fn addr ty val b off lo hi oldV? v v'
    (L.ValidPtr (.ptr b off lo hi) ∗ Rest) Q R env h
    hAddr hVal hCast hNotF32 hMutTy hOff hLo hHi hLive hH hNext

/-- Framed byte-level store (`i8`/`u8`): updates `ByteSlice b off [oldB?]` in place. -/
theorem wp_store_byte_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (addr : Expr) (strs : List (List UInt8 × AbsVal))
    (livePtrs : List AbsVal) (exactBlks : List (Nat × Nat))
    (k : IntKind) (val : Expr) (b : Nat) (off : Int) (lo hi sz : Nat)
    (oldByte? : Option UInt8) (v : AbsVal) (iv : Int) (Rest : IProp L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) (h : L.Heap)
    (hk : k = .i8 ∨ k = .u8)
    (hAddr : PureEval.evalRichExpr prog.tags env strs addr = some (.ptr b off lo hi, livePtrs, exactBlks))
    (hVal : PureEval.evalExpr env val = some v)
    (hCast : PureEval.evalCast (.int k) v = some (.int k iv))
    (hOff : 0 ≤ off) (hLo : lo ≤ off.toNat) (hHi : off.toNat + 1 ≤ hi) (hSz : hi ≤ sz)
    (hLive : ∀ p ∈ livePtrs, L.LivePtr p h)
    (hBlks : ∀ b' sz', (b', sz') ∈ exactBlks → L.ReadableBlock b' sz' h)
    (hStrs : ∀ bs sv, (bs, sv) ∈ strs → (@IProp.sep L.Heap L.sepAlg (L.IsRoCStr sv bs) (fun _ => True)) h)
    (hWr : L.WritableBlock b sz h)
    (hH : (@IProp.sep L.Heap L.sepAlg (L.ByteSlice b off [oldByte?]) Rest) h)
    (hNext : ∀ h',
      (@IProp.sep L.Heap L.sepAlg (L.ByteSlice b off [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)]) Rest) h' →
      Q env h') :
    L.wp prog fn (.store addr (.int k) val) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_store_byte prog fn addr strs livePtrs exactBlks k val b off lo hi sz oldByte? v iv Q R env
    hk hAddr hVal hCast hOff hLo hHi hSz h
  refine ⟨hLive, hBlks, hStrs, hWr, ?_⟩
  refine IProp.sep_mono (IProp.entails_refl _) ?_ h hH
  intro hRem hR hp hc hBs
  exact hNext (L.sepAlg.op hRem hp) (IProp.sep_comm _ _ _ ⟨hRem, hp, hc, rfl, hR, hBs⟩)

/-- Framed single-byte store into an owned `BlockOwned b dom sz ∗ ByteSlice b 0 fullBs` at
index `idx < fullBs.length`: automatically splits via `byteSlice_focus_at`, derives `WritableBlock`
and `LivePtr` for base pointers into `b`, writes the byte, and splices it back in place! -/
theorem wp_store_byte_in_slice (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (addr : Expr)
    (k : IntKind) (val : Expr) (b : Nat) (dom : AllocDomain) (idx sz : Nat)
    (fullBs : List (Option UInt8)) (v : AbsVal) (iv : Int) (Rest : IProp L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) (h : L.Heap)
    (hk : k = .i8 ∨ k = .u8)
    (hAddr : PureEval.evalRichExpr prog.tags env [] addr =
      some (.ptr b idx 0 sz, [.ptr b 0 0 sz], []))
    (hVal : PureEval.evalExpr env val = some v)
    (hCast : PureEval.evalCast (.int k) v = some (.int k iv))
    (hIdx : idx + 1 ≤ fullBs.length) (hLen : fullBs.length = sz)
    (hH : (@IProp.sep L.Heap L.sepAlg (L.BlockOwned b dom sz)
      (@IProp.sep L.Heap L.sepAlg (L.ByteSlice b 0 fullBs) Rest)) h)
    (hNext : ∀ h',
      (@IProp.sep L.Heap L.sepAlg (L.BlockOwned b dom sz)
        (@IProp.sep L.Heap L.sepAlg
          (L.ByteSlice b 0 (fullBs.take idx ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)] ++ fullBs.drop (idx + 1)))
          Rest)) h' → Q env h') :
    L.wp prog fn (.store addr (.int k) val) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  have hWr : L.WritableBlock b sz h := by
    rcases hH with ⟨hb, hr, hc, rfl, hOwn, _⟩
    exact L.writable_mono_left b sz hb hr hc (L.blockOwned_writable b dom sz hb hOwn)
  have hLiveBase : L.LivePtr (.ptr b 0 0 sz) h :=
    L.readable_livePtr b sz 0 0 sz (by omega) (by omega) (by omega) (by omega) h
      (L.writable_readable b sz h hWr)
  have hElemLen : ((fullBs.drop idx).take 1).length = 1 := by simp; omega
  obtain ⟨oldB?, hSingle⟩ : ∃ oldB?, (fullBs.drop idx).take 1 = [oldB?] := by
    cases hdrop : (fullBs.drop idx).take 1 with
    | nil => simp [hdrop] at hElemLen
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp [hdrop] at hElemLen
  have hFocus := VCGen.byteSlice_focus_at L b 0 fullBs idx 1 hIdx
  rw [hSingle, Int.zero_add] at hFocus
  let Cont : IProp L.Heap := fun hk => ∀ newMid hp, newMid.length = 1 → L.sepAlg.compat hk hp →
    L.ByteSlice b idx newMid hp →
    L.ByteSlice b 0 (fullBs.take idx ++ newMid ++ fullBs.drop (idx + 1)) (L.sepAlg.op hk hp)
  have hH1 : (L.ByteSlice b idx [oldB?] ∗ (Cont ∗ (L.BlockOwned b dom sz ∗ Rest))) h := by
    have hStep1 : (L.BlockOwned b dom sz ∗ ((L.ByteSlice b idx [oldB?] ∗ Cont) ∗ Rest)) h :=
      IProp.sep_mono (IProp.entails_refl _) (IProp.sep_mono hFocus (IProp.entails_refl _)) h hH
    exact SepExpr.cancel_eq
      (fun (i : Nat) => match i with
        | 0 => L.BlockOwned b dom sz
        | 1 => L.ByteSlice b idx [oldB?]
        | 2 => Cont
        | _ => Rest)
      (.sep (.atom 0) (.sep (.sep (.atom 1) (.atom 2)) (.atom 3)))
      (.sep (.atom 1) (.sep (.atom 2) (.sep (.atom 0) (.atom 3))))
      (by decide) h hStep1
  apply L.wp_store_byte_framed prog fn addr [] [.ptr b 0 0 sz] [] k val b idx 0 sz sz oldB? v iv
    _ Q R env h hk hAddr hVal hCast (by omega) (by omega) (by omega) (by omega)
    (by intro p hp; simp at hp; subst hp; exact hLiveBase)
    (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm) hWr hH1
  intro h' hPost
  apply hNext h'
  have hReord : ((L.BlockOwned b dom sz ∗ Rest) ∗
      (Cont ∗ L.ByteSlice b idx [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)])) h' :=
    SepExpr.cancel_eq
      (fun (i : Nat) => match i with
        | 0 => L.ByteSlice b idx [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)]
        | 1 => Cont
        | _ => (L.BlockOwned b dom sz ∗ Rest))
      (.sep (.atom 0) (.sep (.atom 1) (.atom 2)))
      (.sep (.atom 2) (.sep (.atom 1) (.atom 0)))
      (by decide) h' hPost
  have hMerged : ((L.BlockOwned b dom sz ∗ Rest) ∗
      L.ByteSlice b 0 (fullBs.take idx ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)] ++ fullBs.drop (idx + 1))) h' := by
    refine IProp.sep_mono (IProp.entails_refl _) ?_ h' hReord
    intro hS ⟨hk, hp, hc, hEq, hCont, hB⟩
    rw [hEq]
    exact hCont _ hp rfl hc hB
  exact SepExpr.cancel_eq
    (fun (i : Nat) => match i with
      | 0 => L.BlockOwned b dom sz
      | 1 => Rest
      | _ => L.ByteSlice b 0 (fullBs.take idx ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)] ++ fullBs.drop (idx + 1)))
    (.sep (.sep (.atom 0) (.atom 1)) (.atom 2))
    (.sep (.atom 0) (.sep (.atom 2) (.atom 1)))
    (by decide) h' hMerged

/-- Framed external call (direct or indirect fnPtr): transforms `(S.pre argVals ∗ Rest) h` directly
into `(S.post argVals rv ∗ Rest) h'` without manual `compat`/`op` plumbing. -/
theorem wp_call_ext_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst? : Option String) (callee : Expr)
    (sym : SymRef) (rty : CTy) (ptys : List CTy) (va : Bool)
    (args : List Expr) (strs : List (List UInt8 × AbsVal)) (argVals : List AbsVal)
    (livePtrs : List AbsVal) (exactBlks : List (Nat × Nat))
    (S : FnSummary L.Heap) (Rest : IProp L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) (h : L.Heap)
    (hnfn : prog.findFn? sym = none) (hext : L.ExtValid sym.name S)
    (hptys : S.paramTys = ptys) (hrty : S.retTy = rty) (hva : S.variadic = va)
    (hcal : PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (heargs : PureEval.evalRichExprList prog.tags env strs args = some (argVals, livePtrs, exactBlks))
    (hlen : if va then ptys.length ≤ argVals.length else argVals.length = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) → PureEval.evalCast t v = some v)
    (hdst : ∀ d, dst? = some d → ∀ rv h', S.post argVals rv h' → castLocal (fnLocalTys fn) d rv = some rv)
    (hLive : ∀ p ∈ livePtrs, L.LivePtr p h)
    (hBlks : ∀ b' sz', (b', sz') ∈ exactBlks → L.ReadableBlock b' sz' h)
    (hStrs : ∀ bs sv, (bs, sv) ∈ strs → (@IProp.sep L.Heap L.sepAlg (L.IsRoCStr sv bs) (fun _ => True)) h)
    (hH : (@IProp.sep L.Heap L.sepAlg (S.pre argVals) Rest) h)
    (hNext : ∀ rv h',
      (@IProp.sep L.Heap L.sepAlg (S.post argVals rv) Rest) h' →
      match dst? with | none => Q env h' | some d => Q (env.update d rv) h') :
    L.wp prog fn (.call dst? callee args) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_call_ext prog fn dst? callee sym rty ptys va args strs argVals livePtrs exactBlks S Q R env
    hnfn hext hptys hrty hva hcal heargs hlen hcast hdst h
  refine ⟨hLive, hBlks, hStrs, ?_⟩
  refine IProp.sep_mono (IProp.entails_refl _) ?_ h hH
  intro hk hR rv h' hc hPost
  cases dst? with
  | none => exact hNext rv (L.sepAlg.op hk h') (IProp.sep_comm _ _ _ ⟨hk, h', hc, rfl, hR, hPost⟩)
  | some d => exact hNext rv (L.sepAlg.op hk h') (IProp.sep_comm _ _ _ ⟨hk, h', hc, rfl, hR, hPost⟩)

/-- Framed internal call (direct or indirect fnPtr): transforms `(StackFuel 1 ∗ (S.pre argVals ∗ Rest)) h`
directly into `(StackFuel 1 ∗ (S.post argVals rv ∗ Rest)) h'`. -/
theorem wp_call_internal_framed (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst? : Option String) (callee : Expr)
    (sym : SymRef) (rty : CTy) (ptys : List CTy) (va : Bool)
    (args : List Expr) (strs : List (List UInt8 × AbsVal)) (argVals : List AbsVal)
    (livePtrs : List AbsVal) (exactBlks : List (Nat × Nat))
    (S : FnSummary L.Heap) (Rest : IProp L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) (h : L.Heap)
    (hfn : L.FnValid prog sym S)
    (hptys : S.paramTys = ptys) (hrty : S.retTy = rty) (hva : S.variadic = va)
    (hcal : PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (heargs : PureEval.evalRichExprList prog.tags env strs args = some (argVals, livePtrs, exactBlks))
    (hlen : if va then ptys.length ≤ argVals.length else argVals.length = ptys.length)
    (hvoid : rty.isVoid = true → dst? = none)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) → PureEval.evalCast t v = some v)
    (hdst : ∀ d, dst? = some d → ∀ rv h', S.post argVals rv h' → castLocal (fnLocalTys fn) d rv = some rv)
    (hLive : ∀ p ∈ livePtrs, L.LivePtr p h)
    (hBlks : ∀ b' sz', (b', sz') ∈ exactBlks → L.ReadableBlock b' sz' h)
    (hStrs : ∀ bs sv, (bs, sv) ∈ strs → (@IProp.sep L.Heap L.sepAlg (L.IsRoCStr sv bs) (fun _ => True)) h)
    (hH : (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1)
      (@IProp.sep L.Heap L.sepAlg (S.pre argVals) Rest)) h)
    (hNext : ∀ rv h',
      (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1)
        (@IProp.sep L.Heap L.sepAlg (S.post argVals rv) Rest)) h' →
      match dst? with | none => Q env h' | some d => Q (env.update d rv) h') :
    L.wp prog fn (.call dst? callee args) Q R env h := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.wp_call_internal prog fn dst? callee sym rty ptys va args strs argVals livePtrs exactBlks S Q R env
    hfn hptys hrty hva hcal heargs hlen hvoid hcast hdst h
  refine ⟨hLive, hBlks, hStrs, ?_⟩
  refine IProp.sep_mono (IProp.entails_refl _) (IProp.sep_mono (IProp.entails_refl _) ?_) h hH
  intro hk hR rv h' hc hPost
  have hReord : (L.StackFuel 1 ∗ (S.post argVals rv ∗ Rest)) (L.sepAlg.op hk h') := by
    have h1 : (Rest ∗ (L.StackFuel 1 ∗ S.post argVals rv)) (L.sepAlg.op hk h') :=
      ⟨hk, h', hc, rfl, hR, hPost⟩
    have h2 : ((L.StackFuel 1 ∗ S.post argVals rv) ∗ Rest) (L.sepAlg.op hk h') :=
      IProp.sep_comm _ _ _ h1
    exact IProp.sep_assoc_l (L.StackFuel 1) (S.post argVals rv) Rest _ h2
  cases dst? with
  | none => exact hNext rv (L.sepAlg.op hk h') hReord
  | some d => exact hNext rv (L.sepAlg.op hk h') hReord

/-- Clean entry point for proving non-void `FnValid`: eliminates the redundant `variadic`/`evalCast`
hypotheses and replaces `fn.params.map Prod.fst` with `AbsEnv.ofParams paramNames args`
so every parameter lookup reduces in O(1) via `AbsEnv.update` without `List.zip`/`List.take`/`tu.fns[k]!`. -/
theorem fnValid_of_wp_clean (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (S : FnSummary L.Heap)
    (paramNames : List String)
    (hFind : prog.findFn? fn.sym = some fn)
    (hVa : S.variadic = fn.variadic)
    (hNoAddr : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hParams : S.paramTys = fn.params.map (·.2))
    (hRet : S.retTy = fn.retTy)
    (hNames : fn.params.map (·.1) = paramNames)
    (hBody : ∀ args h,
      S.pre args h →
      L.wp prog fn fn.body (fun _ _ => False) (S.post args)
        (AbsEnv.ofParams paramNames args) h) :
    L.FnValid prog fn.sym S := by
  apply L.fnValid_of_wp prog fn S hFind hVa hNoAddr hParams hRet
  intro args _ _ initEnv h hPre
  have hLen : fn.params.length = paramNames.length := by
    rw [← List.length_map (f := (·.1)), hNames]
  have hEnv : initEnv = AbsEnv.ofParams paramNames args := by
    simp only [initEnv, hNames, hLen, AbsEnv.ofParams_eq_ofFn]
  rw [hEnv]
  exact hBody args h hPre

/-- Clean entry point for proving `void` `FnValid`: uses `AbsEnv.ofParams paramNames args`
for O(1) parameter lookup. -/
theorem fnValid_of_wp_void_clean (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (S : FnSummary L.Heap)
    (paramNames : List String)
    (hFind : prog.findFn? fn.sym = some fn)
    (hVoid : fn.retTy.isVoid = true)
    (hVa : S.variadic = fn.variadic)
    (hNoAddr : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hParams : S.paramTys = fn.params.map (·.2))
    (hRet : S.retTy = fn.retTy)
    (hNames : fn.params.map (·.1) = paramNames)
    (hBody : ∀ args h,
      S.pre args h →
      L.wp prog fn fn.body (fun _ => S.post args .void) (S.post args)
        (AbsEnv.ofParams paramNames args) h) :
    L.FnValid prog fn.sym S := by
  apply L.fnValid_of_wp_void prog fn S hFind hVoid hVa hNoAddr hParams hRet
  intro args _ _ initEnv h hPre
  have hLen : fn.params.length = paramNames.length := by
    rw [← List.length_map (f := (·.1)), hNames]
  have hEnv : initEnv = AbsEnv.ofParams paramNames args := by
    simp only [initEnv, hNames, hLen, AbsEnv.ofParams_eq_ofFn]
  rw [hEnv]
  exact hBody args h hPre

end CProgramLogic

end FramedWP

/-! ## 2. MetaM Reflective Separation-Logic Engine (`sep_cancel`, `wp_step`, `wp_auto`) -/

namespace Auto

open Lean Meta Elab Tactic

initialize registerTraceClass `wp_auto

/-- Internal AST mirroring `SepExpr Nat` for MetaM reflection. -/
private inductive MetaSep where
  | emp
  | atom (idx : Nat)
  | sep (l r : MetaSep)

private def MetaSep.toExpr : MetaSep → Lean.Expr
  | .emp => mkApp (mkConst ``SepExpr.emp [Level.zero]) (mkConst ``Nat)
  | .atom i => mkApp2 (mkConst ``SepExpr.atom [Level.zero]) (mkConst ``Nat) (mkNatLit i)
  | .sep l r => mkApp3 (mkConst ``SepExpr.sep [Level.zero]) (mkConst ``Nat) l.toExpr r.toExpr

private def MetaSep.flatten : MetaSep → List Nat
  | .emp => []
  | .atom i => [i]
  | .sep l r => l.flatten ++ r.flatten

/-- Check if `e` is `fun _ => True`. -/
private def isTruePred (e : Lean.Expr) : Bool :=
  match e with
  | .lam _ _ body _ => body.isConstOf ``True
  | _ => false

/-- Check if `fn` refers to field `shortName` of `CProgramLogic` (either as `CProgramLogic.<field> L`
or after projection reduction as `Expr.proj ``CProgramLogic idx L`). Returns `some (L, restArgs)`. -/
private def matchLogicApp (fullName : Name) (shortName : Name) (expectedArgs : Nat) (e : Lean.Expr) :
    MetaM (Option (Lean.Expr × Array Lean.Expr)) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf fullName && args.size == expectedArgs + 1 then
    return some (args[0]!, args.extract 1 args.size)
  match fn with
  | .proj ``CProgramLogic idx L =>
    if args.size == expectedArgs then
      if let some info := getStructureInfo? (← getEnv) ``CProgramLogic then
        if info.fieldNames[idx]? == some shortName then
          return some (L, args)
  | _ => pure ()
  return none

/-- Parse an `IProp H` expression into `(MetaSep, atoms)` matching atoms via reducible `isDefEq`. -/
private partial def parseSep (e : Lean.Expr) (atoms : Array Lean.Expr) : MetaM (MetaSep × Array Lean.Expr) := do
  let e' ← if e.isAppOfArity ``IProp.sep 4 || e.isAppOfArity ``IProp.emp 2 then pure e
            else withTransparency .reducible (whnf e)
  if e'.isAppOfArity ``IProp.sep 4 then
    let args := e'.getAppArgs
    let (l, atoms1) ← parseSep args[2]! atoms
    let (r, atoms2) ← parseSep args[3]! atoms1
    return (.sep l r, atoms2)
  else if e'.isAppOfArity ``IProp.emp 2 then
    return (.emp, atoms)
  else
    for h : i in [:atoms.size] do
      if ← withTransparency .reducible (isDefEq atoms[i] e) then
        return (.atom i, atoms)
      if atoms[i].getAppFn == e.getAppFn then
        if ← isDefEq atoms[i] e then
          return (.atom i, atoms)
    let idx := atoms.size
    return (.atom idx, atoms.push e)

/-- Build `interp : Nat → IProp H` mapping `0 ↦ atoms[0]`, `1 ↦ atoms[1]`, ... -/
private def buildInterp (heapTy sepInst : Lean.Expr) (atoms : Array Lean.Expr) : MetaM Lean.Expr := do
  let u ← getLevel heapTy
  let uPred ← decLevel u
  let empExpr := mkApp2 (mkConst ``IProp.emp [uPred]) heapTy sepInst
  let propFnTy := mkForall `_ BinderInfo.default heapTy (mkSort Level.zero)
  withLocalDeclD `k (mkConst ``Nat) fun kVar => do
    let mut body := empExpr
    for revIdx in [:atoms.size] do
      let idx := atoms.size - 1 - revIdx
      let atom := atoms[idx]!
      let cond := mkApp2 (mkConst ``Nat.beq) kVar (mkNatLit idx)
      let condEq := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) cond (mkConst ``Bool.true)
      let decInst := mkApp2 (mkConst ``instDecidableEqBool) cond (mkConst ``Bool.true)
      body := mkApp5 (mkConst ``ite [Level.succ Level.zero]) propFnTy condEq decInst atom body
    mkLambdaFVars #[kVar] body

/-- Construct kernel proof of `IProp.entails lhs rhs` when `lhs` and `rhs` have the exact same
multiset of `∗`-atoms (using `SepExpr.cancel_eq` + `Eq.refl`). -/
private def mkCancelEqProof (heapTy sepInst lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  let u ← getLevel heapTy
  let uPred ← decLevel u
  let (lAst, atoms1) ← parseSep lhs #[]
  let (rAst, atoms2) ← parseSep rhs atoms1
  let (remL, remR) := SepExpr.cancelLists lAst.flatten rAst.flatten
  if !remL.isEmpty || !remR.isEmpty then
    throwError "sep_cancel: unmatched atoms (lhs rem={remL}, rhs rem={remR})"
  let interp ← buildInterp heapTy sepInst atoms2
  let nilNat := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  let listNat := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let nilPair := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) listNat listNat nilNat nilNat
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) listNat listNat
  let hEq := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) pairTy nilPair
  return mkAppN (mkConst ``SepExpr.cancel_eq [uPred, Level.zero])
    #[heapTy, sepInst, mkConst ``Nat, mkConst ``instDecidableEqNat, interp, lAst.toExpr, rAst.toExpr, hEq]

/-- Build an `IProp.sep` tree from a list of atoms. -/
private def mkSepTree (heapTy sepInst : Lean.Expr) (atoms : List Lean.Expr) : MetaM Lean.Expr := do
  let u ← getLevel heapTy
  let uPred ← decLevel u
  match atoms with
  | [] => return mkApp2 (mkConst ``IProp.emp [uPred]) heapTy sepInst
  | [a] => return a
  | a :: rest =>
    let r ← mkSepTree heapTy sepInst rest
    return mkApp4 (mkConst ``IProp.sep [uPred]) heapTy sepInst a r

/-- Construct a proof of `lhs ⊢ rhs` supporting BOTH exact AC permutation AND RHS wildcard
`fun _ => True` absorption (if RHS contains `fun _ => True`, all leftover LHS atoms are absorbed). -/
private def mkSepEntailsProof (heapTy sepInst lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  let u ← getLevel heapTy
  let uPred ← decLevel u
  let (lAst, atoms1) ← parseSep lhs #[]
  let (rAst, atoms2) ← parseSep rhs atoms1
  let (remL, remR) := SepExpr.cancelLists lAst.flatten rAst.flatten
  if remL.isEmpty && remR.isEmpty then
    mkCancelEqProof heapTy sepInst lhs rhs
  else
    match remR with
    | [rIdx] =>
      if isTruePred atoms2[rIdx]! then
        let interp ← buildInterp heapTy sepInst atoms2
        let evalListC := mkConst ``SepExpr.evalList [uPred, Level.zero]
        let remLListE := remL.foldr
          (fun i acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit i) acc)
          (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))
        let lhsEv := mkApp5 evalListC heapTy sepInst (mkConst ``Nat) interp remLListE
        let empPred := mkApp2 (mkConst ``IProp.emp [uPred]) heapTy sepInst
        let trueAtom := atoms2[rIdx]!
        let hres ← withLocalDeclD `h heapTy fun hVar =>
          withLocalDeclD `hL (mkApp lhsEv hVar) fun hLVar => do
            let empE := mkApp2 (mkConst ``SepAlg.emp [uPred]) heapTy sepInst
            let compatE := mkApp3 (mkConst ``SepAlg.compat_emp_right [uPred]) heapTy sepInst hVar
            let opEq := mkApp4 (mkConst ``Eq.symm [u]) heapTy
              (mkApp4 (mkConst ``SepAlg.op [uPred]) heapTy sepInst hVar empE)
              hVar (mkApp3 (mkConst ``SepAlg.op_emp_right [uPred]) heapTy sepInst hVar)
            let empRefl := mkApp2 (mkConst ``Eq.refl [u]) heapTy empE
            let pInner ← mkLambdaFVars #[] (mkApp5 (mkConst ``IProp.sep [uPred]) heapTy sepInst trueAtom empPred hVar)
            let _ := pInner
            let innerAnd := mkApp4 (mkConst ``And.intro) (mkConst ``True)
              (mkApp3 (mkConst ``Eq [u]) heapTy empE empE) (mkConst ``True.intro) empRefl
            let midAnd := mkApp4 (mkConst ``And.intro)
              (mkApp3 (mkConst ``Eq [u]) heapTy hVar (mkApp4 (mkConst ``SepAlg.op [uPred]) heapTy sepInst hVar empE))
              (mkApp2 (mkConst ``And) (mkConst ``True) (mkApp3 (mkConst ``Eq [u]) heapTy empE empE))
              opEq innerAnd
            let outerAnd := mkApp4 (mkConst ``And.intro)
              (mkApp4 (mkConst ``SepAlg.compat [uPred]) heapTy sepInst hVar empE)
              (← inferType midAnd) compatE midAnd
            let ex2 ← withLocalDeclD `h2 heapTy fun h2 => do
              let body := mkApp2 (mkConst ``And)
                (mkApp4 (mkConst ``SepAlg.compat [uPred]) heapTy sepInst hVar h2)
                (mkApp2 (mkConst ``And)
                  (mkApp3 (mkConst ``Eq [u]) heapTy hVar (mkApp4 (mkConst ``SepAlg.op [uPred]) heapTy sepInst hVar h2))
                  (mkApp2 (mkConst ``And) (mkApp trueAtom hVar) (mkApp empPred h2)))
              let pred ← mkLambdaFVars #[h2] body
              return mkApp4 (mkConst ``Exists.intro [u]) heapTy pred empE outerAnd
            let ex1 ← withLocalDeclD `h1 heapTy fun h1 => do
              let body ← withLocalDeclD `h2 heapTy fun h2 => do
                let b := mkApp2 (mkConst ``And)
                  (mkApp4 (mkConst ``SepAlg.compat [uPred]) heapTy sepInst h1 h2)
                  (mkApp2 (mkConst ``And)
                    (mkApp3 (mkConst ``Eq [u]) heapTy hVar (mkApp4 (mkConst ``SepAlg.op [uPred]) heapTy sepInst h1 h2))
                    (mkApp2 (mkConst ``And) (mkApp trueAtom h1) (mkApp empPred h2)))
                return mkApp2 (mkConst ``Exists [u]) heapTy (← mkLambdaFVars #[h2] b)
              let pred ← mkLambdaFVars #[h1] body
              return mkApp4 (mkConst ``Exists.intro [u]) heapTy pred hVar ex2
            mkLambdaFVars #[hVar, hLVar] ex1
        return mkAppN (mkConst ``SepExpr.cancel_sound [uPred, Level.zero])
          #[heapTy, sepInst, mkConst ``Nat, mkConst ``instDecidableEqNat, interp, lAst.toExpr, rAst.toExpr, hres]
      else
        throwError "sep_cancel: residual lhs={remL}, rhs={remR}"
    | _ =>
      throwError "sep_cancel: residual lhs={remL}, rhs={remR}"

/-- Find the `SepAlg` instance for a given heap type `heapTy`. -/
private def findSepAlg (heapTy : Lean.Expr) : MetaM Lean.Expr := do
  let u ← decLevel (← getLevel heapTy)
  if let some inst ← synthInstance? (mkApp (mkConst ``SepAlg [u]) heapTy) then
    return inst
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if ldecl.type.isConstOf ``CProgramLogic then
      let lHeap := mkApp (mkConst ``CProgramLogic.Heap) ldecl.toExpr
      if ← isDefEq lHeap heapTy then
        return mkApp (mkConst ``CProgramLogic.sepAlg) ldecl.toExpr
  throwError "sep_cancel: could not synthesize `SepAlg` for `{heapTy}`"

/-- Strip any outer metadata and `let` bindings (e.g. `letI : SepAlg L.Heap := L.sepAlg`) from `e`. -/
private partial def stripOuterLets (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData
  match e with
  | .letE _ _ v body _ => stripOuterLets (body.instantiate1 v)
  | _ => e

/-- Find all spatial hypotheses `hH : P h` in local context for heap variable `hVar`,
ordered with `IProp.sep` hypotheses first (newest first), then fallback non-`sep` atoms. -/
private def findHeapHyps (hVar : Lean.Expr) : MetaM (Array (FVarId × Lean.Expr)) := do
  let mut sepHyps : Array (FVarId × Lean.Expr) := #[]
  let mut atomHyps : Array (FVarId × Lean.Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty := stripOuterLets (← instantiateMVars ldecl.type)
    if ty.isApp then
      let arg := ty.appArg!
      if ← isDefEq arg hVar then
        let fn := ty.appFn!
        let fnWhnf ← withTransparency .reducible (whnf fn)
        if fnWhnf.isAppOf ``IProp.sep then
          sepHyps := sepHyps.push (ldecl.fvarId, fn)
        else
          let head := fnWhnf.getAppFn
          if !head.isConstOf ``CProgramLogic.wp && !head.isConstOf ``Eq &&
             !head.isConstOf ``SepAlg.compat then
            atomHyps := atomHyps.push (ldecl.fvarId, fn)
  return sepHyps.reverse ++ atomHyps.reverse

/-- Reflective AC separation-logic cancellation tactic.
Closes goals of the form `P ⊢ Q` or `Q h` (automatically matching `hH : P h` in context),
supporting arbitrary AC permutations of `∗`, `emp`, and RHS `fun _ => True` wildcard absorption. -/
elab "sep_cancel" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := stripOuterLets (← instantiateMVars (← goal.getType))
  let target' ← withTransparency .reducible (whnf target)
  if target'.isAppOfArity ``IProp.entails 3 then
    let args := target'.getAppArgs
    let heapTy := args[0]!; let lhs := args[1]!; let rhs := args[2]!
    let sepInst ← findSepAlg heapTy
    let prf ← mkSepEntailsProof heapTy sepInst lhs rhs
    goal.assign prf
    return
  if target.isApp then
    let hVar := target.appArg!
    let rhs := target.appFn!
    let heapTy ← inferType hVar
    let sepInst ← findSepAlg heapTy
    let hyps ← findHeapHyps hVar
    let mut lastErr? : Option MessageData := none
    for (hFvar, lhs) in hyps do
      try
        let ent ← mkSepEntailsProof heapTy sepInst lhs rhs
        goal.assign (mkApp2 ent hVar (mkFVar hFvar))
        return
      catch e =>
        lastErr? := some e.toMessageData
        trace[wp_auto] "sep_cancel hyp failed: {e.toMessageData}"
        continue
    if let some err := lastErr? then
      throwError "sep_cancel: failed on goal `{target}`:\n{err}"
  throwError "sep_cancel: goal `{target}` is neither `P ⊢ Q` nor `Q h` with a matching heap hypothesis"

/-- Rearrange a spatial hypothesis `hH : P h` so that atoms matching `match1` (and optionally
`match2`) are brought to the front: `(A1 ∗ Rest) h` or `(A1 ∗ (A2 ∗ Rest)) h`. -/
private def focusAtoms (heapTy sepInst hVar hHyp P : Lean.Expr)
    (match1 : Lean.Expr → MetaM Bool) (match2? : Option (Lean.Expr → MetaM Bool) := none) :
    MetaM (Lean.Expr × Option Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (ast, atoms) ← parseSep P #[]
  let flat := ast.flatten
  let mut idx1? : Option Nat := none
  for pos in [:flat.length] do
    if ← match1 atoms[flat[pos]!]! then
      idx1? := some pos; break
  let some pos1 := idx1? | throwError "wp_step: required spatial atom not found in heap `{P}`"
  let a1 := atoms[flat[pos1]!]!
  let rem1 := flat.eraseIdx pos1
  let uPred ← decLevel (← getLevel heapTy)
  match match2? with
  | none =>
    let restExpr ← mkSepTree heapTy sepInst (rem1.map (atoms[·]!))
    let newP := mkApp4 (mkConst ``IProp.sep [uPred]) heapTy sepInst a1 restExpr
    let ent ← mkCancelEqProof heapTy sepInst P newP
    return (a1, none, restExpr, mkApp2 ent hVar hHyp, mkApp newP hVar)
  | some match2 =>
    let mut idx2? : Option Nat := none
    for pos in [:rem1.length] do
      if ← match2 atoms[rem1[pos]!]! then
        idx2? := some pos; break
    let some pos2 := idx2? | throwError "wp_step: second required spatial atom not found in heap `{P}`"
    let a2 := atoms[rem1[pos2]!]!
    let rem2 := rem1.eraseIdx pos2
    let restExpr ← mkSepTree heapTy sepInst (rem2.map (atoms[·]!))
    let inner := mkApp4 (mkConst ``IProp.sep [uPred]) heapTy sepInst a2 restExpr
    let newP := mkApp4 (mkConst ``IProp.sep [uPred]) heapTy sepInst a1 inner
    let ent ← mkCancelEqProof heapTy sepInst P newP
    return (a1, some a2, restExpr, mkApp2 ent hVar hHyp, mkApp newP hVar)

/-- Discharge pure expression / `castLocal` / integer-bounds side conditions via `@[c_vc]` + `omega`.
First simplifies using `@[c_vc]` (keeping `PureEval.evalCast` intact so local cast hyps match and
`ofIntCast`/`normInt` reduce cleanly to `.int k v`), then falls back to full unfolding or `rfl`. -/
macro "wp_eval" : tactic =>
  `(tactic| (
    first
    | with_reducible assumption
    | decide
    | omega
    | ((try simp (discharger := first | with_reducible assumption | omega | decide) only
          [PureEval.evalExpr, PureEval.evalExprList,
           castLocal, fnLocalTys, fnScope,
           Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?, Core.CTy.isConst,
           Core.sizeofTy, Core.IntKind.bits, Core.IntKind.bytes, Core.FloatKind.bytes,
           Core.FieldLayout.offset, Core.FieldLayout.ty, Core.FieldLayout.bitOffset?,
           List.lookup, List.map, List.zip, List.append, List.contains, List.elem,
           bind, Option.bind, pure, Pure.pure,
           String.reduceEq, beq_iff_eq, decide_eq_true_eq, Bool.not_false, Bool.not_true,
           Bool.false_eq_true, ↓reduceIte,
           Int.ofNat_eq_natCast, Int.natCast_zero, Int.natCast_one, Int.add_zero, Int.zero_add, c_vc]);
        first | with_reducible assumption | rfl | decide | omega | trivial)
    | ((try simp (discharger := first | with_reducible assumption | omega | decide) only
          [PureEval.evalExpr, PureEval.evalExprList, PureEval.evalCast, PureEval.isTruthy,
           PureEval.asInt?, PureEval.ofIntCast, PureEval.ofIntExact, PureEval.normInt,
           castLocal, fnLocalTys, fnScope,
           Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?, Core.CTy.isConst,
           Core.sizeofTy, Core.IntKind.bits, Core.IntKind.bytes, Core.IntKind.signed,
           Core.IntKind.minVal, Core.IntKind.maxVal, Core.FloatKind.bytes,
           Core.FieldLayout.offset, Core.FieldLayout.ty, Core.FieldLayout.bitOffset?,
           List.lookup, List.map, List.zip, List.append, List.contains, List.elem,
           bind, Option.bind, pure, Pure.pure,
           String.reduceEq, beq_iff_eq, decide_eq_true_eq, Bool.not_false, Bool.not_true,
           Bool.false_eq_true, ↓reduceIte,
           Int.ofNat_eq_natCast, Int.natCast_zero, Int.natCast_one, Int.add_zero, Int.zero_add, c_vc]);
        first | with_reducible assumption | rfl | decide | omega | trivial)
    | rfl))

/-- Check if `stmt` is the empty `do {} while (0)` `DEBUGASSERT` loop emitted by `c2lean`. -/
private def isNoopDoWhileZero (stmt : Lean.Expr) : MetaM Bool := do
  let s ← whnf stmt
  if s.isAppOfArity ``Core.Stmt.whileLoop 2 then
    let c ← whnf s.appFn!.appArg!
    let b ← whnf s.appArg!
    let patC := mkApp2 (mkConst ``Core.Expr.intLit) (mkConst ``Core.IntKind.i32) (mkIntLit 1)
    let patCond := mkApp3 (mkConst ``Core.Expr.unary) (mkConst ``Core.UnOp.logNot)
      (mkApp2 (mkConst ``Core.Expr.intLit) (mkConst ``Core.IntKind.i32) (mkIntLit 0))
      (mkApp (mkConst ``Core.CTy.int) (mkConst ``Core.IntKind.i32))
    let patB := mkApp3 (mkConst ``Core.Stmt.ifElse) patCond (mkConst ``Core.Stmt.breakStmt) (mkConst ``Core.Stmt.skip)
    return (← isDefEq c patC) && (← isDefEq b patB)
  return false

/-- Check if `stmt` is `do { body } while (0)` (`whileLoop 1 (seq body (ifElse (!0) break skip))`). -/
private def isDoWhileZeroBody (stmt : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let s ← whnf stmt
  if s.isAppOfArity ``Core.Stmt.whileLoop 2 then
    let c ← whnf s.appFn!.appArg!
    let b ← whnf s.appArg!
    let patC := mkApp2 (mkConst ``Core.Expr.intLit) (mkConst ``Core.IntKind.i32) (mkIntLit 1)
    if !(← isDefEq c patC) then return none
    if b.isAppOfArity ``Core.Stmt.seq 2 then
      let body := b.appFn!.appArg!
      let tail ← whnf b.appArg!
      let patCond := mkApp3 (mkConst ``Core.Expr.unary) (mkConst ``Core.UnOp.logNot)
        (mkApp2 (mkConst ``Core.Expr.intLit) (mkConst ``Core.IntKind.i32) (mkIntLit 0))
        (mkApp (mkConst ``Core.CTy.int) (mkConst ``Core.IntKind.i32))
      let patTail := mkApp3 (mkConst ``Core.Stmt.ifElse) patCond (mkConst ``Core.Stmt.breakStmt) (mkConst ``Core.Stmt.skip)
      if ← isDefEq tail patTail then
        return some body
  return none

/-- Reduce `castLocal (fnLocalTys fn) dst v = rhs` or `PureEval.evalCast fn.retTy v = rhs`
to `PureEval.evalCast concreteTy v = rhs` in MetaM so `simp`/`omega` never traverse `tu.fns[k]!`. -/
private def normalizeCastSide (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | return g
  if lhs.isAppOfArity ``castLocal 3 then
    let a := lhs.getAppArgs
    let tysE := a[0]!; let nameE := a[1]!; let valE := a[2]!
    let lookupApp ← mkAppM ``List.lookup #[nameE, tysE]
    let optTy ← whnf lookupApp
    if optTy.isAppOfArity ``Option.some 2 then
      let concreteTy := optTy.appArg!
      let newLhs := mkApp2 (mkConst ``PureEval.evalCast) concreteTy valE
      let newTy ← mkEq newLhs rhs
      if ← isDefEq ty newTy then
        return ← g.replaceTargetDefEq newTy
  if lhs.isAppOfArity ``PureEval.evalCast 2 then
    let tyArg := lhs.appFn!.appArg!
    let valE := lhs.appArg!
    if tyArg.isAppOf ``Core.FnDef.retTy || tyArg.isProj then
      let concreteTy ← whnf tyArg
      let newLhs := mkApp2 (mkConst ``PureEval.evalCast) concreteTy valE
      let newTy ← mkEq newLhs rhs
      if ← isDefEq ty newTy then
        return ← g.replaceTargetDefEq newTy
  return g

/-- Check if `g` is a direct `PureEval.evalExpr env e = some rhs` for a leaf expression
(`.var`, `.nullPtr`, `.addrOfFn`) that reduces cleanly by `rfl` to an already-normalized value,
avoiding large `simp` proof terms over nested `AbsEnv.update` chains. -/
private def tryCloseLeafEvalByRfl (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := ty.eq? | return false
  if lhs.isAppOfArity ``PureEval.evalExpr 2 then
    let e := lhs.appArg!
    if e.isAppOf ``Core.Expr.var || e.isAppOf ``Core.Expr.nullPtr || e.isAppOf ``Core.Expr.addrOfFn then
      let saved ← saveState
      try
        g.refl
        return true
      catch _ =>
        restoreState saved
        return false
  return false

/-- Collect local hypotheses of the exact shape `env.vals k = some v` so `tryCloseSide` can
automatically evaluate compound expressions (e.g. `idx + len`, `a * 2`, `a != __t12`) over an
abstract `env : AbsEnv` inside `while` loop invariants and helper lemmas. -/
private def collectEnvLookupHyps (g : MVarId) : MetaM (Array Name) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := ty.eq? | return #[]
  if !(lhs.isAppOf ``PureEval.evalExpr || lhs.isAppOf ``PureEval.evalExprList) then
    return #[]
  let mut names : Array Name := #[]
  for decl in ← getLCtx do
    if decl.isAuxDecl || decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if let some (_, hl, hr) := dty.eq? then
      let isEnvLookup :=
        hl.isAppOfArity ``AbsEnv.vals 2 ||
        (hl.isApp && match hl.appFn! with | .proj ``AbsEnv 0 _ => true | _ => false)
      if isEnvLookup && hr.isAppOfArity ``Option.some 2 then
        names := names.push decl.userName
  return names

/-- Try solving a subgoal silently with `wp_eval` (returns true iff closed, preserving outer goals). -/
private def tryCloseSide (g : MVarId) : TacticM Bool := do
  if ← tryCloseLeafEvalByRfl g then
    return true
  let origGoals ← getGoals
  let saved ← saveState
  try
    let g ← normalizeCastSide g
    let envHyps ← collectEnvLookupHyps g
    setGoals [g]
    if !envHyps.isEmpty then
      let idents : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← envHyps.mapM fun n =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      evalTactic (← `(tactic|
        try simp only [PureEval.evalExpr, PureEval.evalExprList,
          absEnv_update_vals, absEnv_ofParams_cons_vals, absEnv_ofParams_nil_vals,
          absEnv_ofFn_vals, absEnv_clearVals_vals, absEnv_restoreScope_vals,
          List.contains, List.elem, String.reduceEq, beq_iff_eq, ↓reduceIte, $idents,*]))
    if !(← getGoals).isEmpty then
      evalTactic (← `(tactic| wp_eval))
    if (← getGoals).isEmpty then
      setGoals origGoals
      return true
    else
      restoreState saved
      return false
  catch _ =>
    restoreState saved
    return false

/-- Match `PointsTo` offset against `offVal + Int.ofNat flOff` (handling `flOff = 0` cleanly). -/
private def matchesFieldOffset (ptOff offVal flOff : Lean.Expr) : MetaM Bool := do
  let offN ← whnf flOff
  if offN.rawNatLit? == some 0 then
    if ← withTransparency .reducible (isDefEq ptOff offVal) then return true
  let expectedOff ← mkAppM ``HAdd.hAdd #[offVal, mkApp (mkConst ``Int.ofNat) offN]
  if ← isDefEq ptOff expectedOff then return true
  let expectedOff2 ← mkAppM ``HAdd.hAdd #[offVal, mkApp (mkConst ``Int.ofNat) flOff]
  isDefEq ptOff expectedOff2

/-- Assign `hHGoal` from `hFocused`, adjusting `off + ↑0 = off` if needed (preserving outer goals). -/
private def assignFocusedHyp (hHGoal : MVarId) (hFocused : Lean.Expr) (focusedTy : Lean.Expr) : TacticM Bool := do
  let gTy ← instantiateMVars (← hHGoal.getType)
  if ← isDefEq focusedTy gTy then
    hHGoal.assign hFocused
    return true
  let origGoals ← getGoals
  let saved ← saveState
  try
    let (hTmpFvar, g1) ← (← hHGoal.assert `hAutoTmp focusedTy hFocused).intro1P
    let hTmpName ← g1.withContext do hTmpFvar.getUserName
    setGoals [g1]
    evalTactic (← `(tactic| (
      dsimp only [Core.FieldLayout.offset] at *
      simp only [Int.ofNat_zero, Int.add_zero] at *
      exact $(mkIdent hTmpName))))
    if (← getGoals).isEmpty then
      setGoals origGoals
      return true
    trace[wp_auto] "assignFocusedHyp leftover: {← (← getMainGoal).getType}"
    restoreState saved
    return false
  catch e =>
    trace[wp_auto] "assignFocusedHyp failed: {e.toMessageData}\n  fTy={focusedTy}\n  gTy={gTy}"
    restoreState saved
    return false

/-- Extract components of `L.wp prog fn stmt Q R env h` from the current goal type. -/
private def matchWpGoal (target : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  if let some (L, a) ← matchLogicApp ``CProgramLogic.wp `wp 7 target then
    return some (L, a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!)
  let t ← withTransparency .reducible (whnf target)
  if let some (L, a) ← matchLogicApp ``CProgramLogic.wp `wp 7 t then
    return some (L, a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!)
  return none

/-- Single symbolic-execution step over a `L.wp prog fn stmt Q R env h` goal. -/
private def wpStepCore : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (L, prog, fn, stmt, Q, R, env, hVar) ← matchWpGoal target | return false
  let s ← whnf stmt
  trace[wp_auto] "wpStepCore: {s.getAppFn}"
  -- 1. `skip`
  if s.isConstOf ``Core.Stmt.skip then
    let gs ← goal.apply (mkApp6 (mkConst ``CProgramLogic.wp_skip) L prog fn Q R env)
    replaceMainGoal gs
    return true
  -- 2. `labelStmt`
  if s.isAppOfArity ``Core.Stmt.labelStmt 2 then
    let a := s.getAppArgs
    let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_label) #[L, prog, fn, a[0]!, a[1]!, Q, R, env])
    replaceMainGoal gs
    return true
  -- 3. `seq`
  if s.isAppOfArity ``Core.Stmt.seq 2 then
    let s1 := s.appFn!.appArg!
    let s2 := s.appArg!
    if ← isNoopDoWhileZero s1 then
      let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_do_while_zero_seq) #[L, prog, fn, s2, Q, R, env])
      replaceMainGoal gs
      return true
    else
      let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_seq) #[L, prog, fn, s1, s2, Q, R, env])
      replaceMainGoal gs
      return true
  -- 4. `whileLoop` (`do {} while (0)` or `do { body } while (0)`)
  if ← isNoopDoWhileZero s then
    let gs ← goal.apply (mkApp6 (mkConst ``CProgramLogic.wp_do_while_zero_skip) L prog fn Q R env)
    replaceMainGoal gs
    return true
  if let some body ← isDoWhileZeroBody s then
    let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_do_while_zero_body) #[L, prog, fn, body, Q, R, env])
    replaceMainGoal gs
    return true
  -- 5. `scope` (non-address-taken)
  if s.isAppOfArity ``Core.Stmt.scope 2 then
    let a := s.getAppArgs
    let saved ← saveState
    try
      let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_scope) #[L, prog, fn, a[0]!, a[1]!, Q, R, env])
      if let gCheck :: rest := gs then
        if ← tryCloseSide gCheck then
          replaceMainGoal rest
          return true
      restoreState saved
    catch _ => restoreState saved
    return false
  -- 6. `returnStmt`
  if s.isAppOfArity ``Core.Stmt.returnStmt 1 then
    let valOpt ← whnf s.appArg!
    if valOpt.isAppOfArity ``Option.none 1 then
      let saved ← saveState
      let gs ← goal.apply (mkApp6 (mkConst ``CProgramLogic.wp_return_void) L prog fn Q R env)
      if let gVoid :: rest := gs then
        if ← tryCloseSide gVoid then
          replaceMainGoal rest
          return true
      restoreState saved
      return false
    if valOpt.isAppOfArity ``Option.some 2 then
      let e := valOpt.appArg!
      let saved ← saveState
      try
        let vM ← mkFreshExprMVar (mkConst ``AbsVal)
        let rvM ← mkFreshExprMVar (mkConst ``AbsVal)
        let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_return_expr) #[L, prog, fn, e, vM, rvM, Q, R, env])
        if let gEv :: gCast :: rest := gs then
          if (← tryCloseSide gEv) && (← tryCloseSide gCast) then
            let rest' ← rest.filterM fun g => do pure !(← g.isAssigned)
            replaceMainGoal rest'
            return true
        restoreState saved
      catch _ => restoreState saved
      return false
  -- 7. `setLocal`
  if s.isAppOfArity ``Core.Stmt.setLocal 2 then
    let name := s.appFn!.appArg!
    let rhs := s.appArg!
    let saved ← saveState
    try
      let vM ← mkFreshExprMVar (mkConst ``AbsVal)
      let v'M ← mkFreshExprMVar (mkConst ``AbsVal)
      let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_setLocal) #[L, prog, fn, name, rhs, vM, v'M, Q, R, env])
      if let gEv :: gCast :: rest := gs then
        if (← tryCloseSide gEv) && (← tryCloseSide gCast) then
          let rest' ← rest.filterM fun g => do pure !(← g.isAssigned)
          replaceMainGoal rest'
          return true
      restoreState saved
    catch _ => restoreState saved
    return false
  -- 7b. `ifElse` when condition evaluates to `true` or `false` (statically OR from local hypotheses via `omega`)
  if s.isAppOfArity ``Core.Stmt.ifElse 3 then
    let a := s.getAppArgs
    let cond := a[0]!; let tBr := a[1]!; let eBr := a[2]!
    let saved ← saveState
    try
      let vM ← mkFreshExprMVar (mkConst ``AbsVal)
      let bM ← mkFreshExprMVar (mkConst ``Bool)
      let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_if) #[L, prog, fn, cond, tBr, eBr, vM, bM, Q, R, env])
      if let gEv :: gTr :: rest := gs then
        let okEv ← tryCloseSide gEv
        if !okEv then
          trace[wp_auto] "ifElse: gEv failed: {← instantiateMVars (← gEv.getType)}"
          restoreState saved; return false
        let okTr ← tryCloseSide gTr
        if !okTr then
          trace[wp_auto] "ifElse: gTr failed: {← instantiateMVars (← gTr.getType)}"
          restoreState saved; return false
        let bInst ← instantiateMVars bM
        trace[wp_auto] "ifElse: bInst={bInst}"
        let rest' ← rest.filterM fun g => do pure !(← g.isAssigned)
        if bInst.isConstOf ``Bool.true || bInst.isConstOf ``Bool.false then
          let origGoals ← getGoals
          setGoals rest'
          evalTactic (← `(tactic| dsimp only [↓reduceIte]))
          let newRest ← getGoals
          setGoals (newRest ++ origGoals.tail!)
          return true
        -- Otherwise try proving `bInst = true` or `bInst = false` from local context (`omega`/`decide`)
        let tryBranchBool (targetBool : Lean.Expr) : TacticM (Option Lean.Expr) := do
          let eqTy ← mkEq bInst targetBool
          let eqM ← mkFreshExprMVar eqTy
          let origG ← getGoals
          let sB ← saveState
          try
            setGoals [eqM.mvarId!]
            evalTactic (← `(tactic| (
              try simp only [decide_eq_true_eq, decide_eq_false_iff_not,
                Bool.not_eq_true, Bool.not_eq_false,
                bne_iff_ne, beq_iff_eq, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
                Bool.not_eq_true', Bool.not_eq_false']
              all_goals first
              | with_reducible assumption
              | decide
              | omega
              | (split <;> first | with_reducible assumption | decide | omega))))
            if (← getGoals).isEmpty then
              setGoals origG
              return some (← instantiateMVars eqM)
            restoreState sB
            return none
          catch _ =>
            restoreState sB
            return none
        if let some hEq ← tryBranchBool (mkConst ``Bool.true) then
          let g0 := rest'.head!
          let (hEqFvar, g1) ← (← g0.assert `hAutoIf (← inferType hEq) hEq).intro1P
          let hEqName ← g1.withContext do hEqFvar.getUserName
          let origGoals ← getGoals
          setGoals [g1]
          evalTactic (← `(tactic| (
            simp only [$(mkIdent hEqName):ident, ↓reduceIte]
            clear $(mkIdent hEqName):ident)))
          let newRest ← getGoals
          setGoals (newRest ++ rest'.tail! ++ origGoals.tail!)
          return true
        if let some hEq ← tryBranchBool (mkConst ``Bool.false) then
          let g0 := rest'.head!
          let (hEqFvar, g1) ← (← g0.assert `hAutoIf (← inferType hEq) hEq).intro1P
          let hEqName ← g1.withContext do hEqFvar.getUserName
          let origGoals ← getGoals
          setGoals [g1]
          evalTactic (← `(tactic| (
            simp only [$(mkIdent hEqName):ident, Bool.false_eq_true, ↓reduceIte]
            clear $(mkIdent hEqName):ident)))
          let newRest ← getGoals
          setGoals (newRest ++ rest'.tail! ++ origGoals.tail!)
          return true
      restoreState saved
    catch e =>
      trace[wp_auto] "ifElse err: {e.toMessageData}"
      restoreState saved
    return false
  -- 8. `load` on struct field (`fieldAddr`), global (`addrOfGlobal`), or typed pointer
  if s.isAppOfArity ``Core.Stmt.load 3 then
    let a := s.getAppArgs
    let dst := a[0]!; let addr ← whnf a[1]!; let ty ← whnf a[2]!
    let heapTy := mkApp (mkConst ``CProgramLogic.Heap) L
    let sepInst := mkApp (mkConst ``CProgramLogic.sepAlg) L
    let heapHyps ← findHeapHyps hVar
    -- 8a. Struct field load (supports both mutable `ty` and `const_ ty` from mutable `PointsTo`!)
    if addr.isAppOfArity ``Core.Expr.fieldAddr 3 then
      let fa := addr.getAppArgs
      let base := fa[0]!; let tag := fa[1]!; let fld := fa[2]!
      for (hFvar, P) in heapHyps do
        let saved ← saveState
        try
          let bM ← mkFreshExprMVar (mkConst ``Nat)
          let offM ← mkFreshExprMVar (mkConst ``Int)
          let loM ← mkFreshExprMVar (mkConst ``Nat)
          let hiM ← mkFreshExprMVar (mkConst ``Nat)
          let ptrE := mkApp4 (mkConst ``AbsVal.ptr) bM offM loM hiM
          let baseEqTy ← mkEq (mkApp2 (mkConst ``PureEval.evalExpr) env base)
            (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``AbsVal) ptrE)
          let hBaseM ← mkFreshExprMVar baseEqTy
          if !(← tryCloseSide hBaseM.mvarId!) then
            trace[wp_auto] "load_field: hBase failed: {baseEqTy}"
            restoreState saved; continue
          let bVal ← instantiateMVars bM
          let offVal ← instantiateMVars offM
          let loVal ← instantiateMVars loM
          let hiVal ← instantiateMVars hiM
          let flM ← mkFreshExprMVar (mkConst ``Core.FieldLayout)
          let tagsE := mkApp (mkConst ``Core.Program.tags) prog
          let flEqTy ← mkEq (mkApp3 (mkConst ``Core.fieldLayout?) tagsE tag fld)
            (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Core.FieldLayout) flM)
          let hFlM ← mkFreshExprMVar flEqTy
          if !(← tryCloseSide hFlM.mvarId!) then
            trace[wp_auto] "load_field: hFl failed: {flEqTy}"
            restoreState saved; continue
          let flVal ← instantiateMVars flM
          let flOff := mkApp (mkConst ``Core.FieldLayout.offset) flVal
          let targetVP := mkApp2 (mkConst ``CProgramLogic.ValidPtr) L
            (mkApp4 (mkConst ``AbsVal.ptr) bVal offVal loVal hiVal)
          let matchVP : Lean.Expr → MetaM Bool := fun atom => withTransparency .reducible (isDefEq atom targetVP)
          let isConstLoad := ty.isAppOfArity ``Core.CTy.const_ 1
          let innerTy := if isConstLoad then ty.appArg! else ty
          let matchPt (wantTy : Lean.Expr) : Lean.Expr → MetaM Bool := fun atom => do
            let ptRes ← matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 atom
            let ptRes ← match ptRes with
              | some r => pure (some r)
              | none => matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 (← withTransparency .reducible (whnf atom))
            if let some (_, pa) := ptRes then
              let valOpt ← withTransparency .reducible (whnf pa[4]!)
              if valOpt.isAppOfArity ``Option.some 2 then
                if (← withTransparency .reducible (isDefEq pa[1]! bVal)) &&
                   (← withTransparency .reducible (isDefEq pa[3]! wantTy)) then
                  return ← matchesFieldOffset pa[2]! offVal flOff
            return false
          let (useConstLemma, focusedRes) ←
            try
              let res ← focusAtoms heapTy sepInst hVar (mkFVar hFvar) P matchVP (some (matchPt ty))
              pure (false, res)
            catch _ =>
              if isConstLoad then
                let res ← focusAtoms heapTy sepInst hVar (mkFVar hFvar) P matchVP (some (matchPt innerTy))
                pure (true, res)
              else
                throwError "wp_step: PointsTo not found"
          let (_, ptAtom?, restE, hFocused, focusedTy) := focusedRes
          let some ptAtom := ptAtom? | restoreState saved; continue
          let some (_, ptArgs) ← (do
            match ← matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 ptAtom with
            | some r => pure (some r)
            | none => matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 (← withTransparency .reducible (whnf ptAtom)))
            | restoreState saved; continue
          let vVal := (← withTransparency .reducible (whnf ptArgs[4]!)).appArg!
          let v'M ← mkFreshExprMVar (mkConst ``AbsVal)
          let lemmaName := if useConstLemma then ``CProgramLogic.wp_load_field_framed_const else ``CProgramLogic.wp_load_field_framed
          let lemmaTy := if useConstLemma then innerTy else ty
          let gs ← goal.apply (mkAppN (mkConst lemmaName)
            #[L, prog, fn, dst, base, tag, fld, lemmaTy, bVal, offVal, loVal, hiVal, flVal, vVal, v'M, restE, Q, R, env, hVar])
          trace[wp_auto] "load_field: apply returned {gs.length} subgoals"
          if gs.length ≥ 10 then
            gs[0]!.assign hBaseM
            gs[1]!.assign hFlM
            let mut ok := true
            for idx in [2, 3, 4, 5, 6, 7] do
              if ok then
                trace[wp_auto] "load_field: trying side {idx}: {← instantiateMVars (← gs[idx]!.getType)}"
                ok ← tryCloseSide gs[idx]!
                if !ok then trace[wp_auto] "load_field: side goal {idx} failed: {← gs[idx]!.getType}"
            trace[wp_auto] "load_field: after sides ok={ok}"
            if ok && (← assignFocusedHyp gs[8]! hFocused focusedTy) then
              if ← v'M.mvarId!.isAssigned then
                replaceMainGoal [gs[9]!]
                return true
              else
                trace[wp_auto] "load_field: v'M unassigned"
          restoreState saved
        catch e =>
          trace[wp_auto] "load_field err: {e.toMessageData}"
          restoreState saved
      return false
    -- 8b. Global load
    if addr.isAppOfArity ``Core.Expr.addrOfGlobal 2 then
      let ga := addr.getAppArgs
      let sym := ga[0]!; let gty := ga[1]!
      for (hFvar, P) in heapHyps do
        let saved ← saveState
        try
          let matchG : Lean.Expr → MetaM Bool := fun atom => do
            let gRes ← matchLogicApp ``CProgramLogic.GlobalPointsTo `GlobalPointsTo 4 atom
            let gRes ← match gRes with
              | some r => pure (some r)
              | none => matchLogicApp ``CProgramLogic.GlobalPointsTo `GlobalPointsTo 4 (← withTransparency .reducible (whnf atom))
            if let some (_, pa) := gRes then
              let valOpt ← withTransparency .reducible (whnf pa[3]!)
              if valOpt.isAppOfArity ``Option.some 2 then
                return (← isDefEq pa[1]! sym) && (← isDefEq pa[2]! ty)
            return false
          let (gAtom, _, restE, hFocused, _) ← focusAtoms heapTy sepInst hVar (mkFVar hFvar) P matchG none
          let some (_, gArgs) ← (do
            match ← matchLogicApp ``CProgramLogic.GlobalPointsTo `GlobalPointsTo 4 gAtom with
            | some r => pure (some r)
            | none => matchLogicApp ``CProgramLogic.GlobalPointsTo `GlobalPointsTo 4 (← withTransparency .reducible (whnf gAtom)))
            | restoreState saved; continue
          let vVal := (← withTransparency .reducible (whnf gArgs[3]!)).appArg!
          let v'M ← mkFreshExprMVar (mkConst ``AbsVal)
          let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_load_global_framed)
            #[L, prog, fn, dst, sym, gty, ty, vVal, v'M, restE, Q, R, env, hVar])
          if gs.length ≥ 3 then
            if ← tryCloseSide gs[0]! then
              if ← v'M.mvarId!.isAssigned then
                gs[1]!.assign hFocused
                replaceMainGoal [gs[2]!]
                return true
          restoreState saved
        catch _ => restoreState saved
      return false
  -- 9. `store` on struct field (`fieldAddr`), global (`addrOfGlobal`), or typed pointer
  if s.isAppOfArity ``Core.Stmt.store 3 then
    let a := s.getAppArgs
    let addr ← whnf a[0]!; let ty := a[1]!; let val := a[2]!
    let heapTy := mkApp (mkConst ``CProgramLogic.Heap) L
    let sepInst := mkApp (mkConst ``CProgramLogic.sepAlg) L
    let heapHyps ← findHeapHyps hVar
    -- 9a. Struct field store
    if addr.isAppOfArity ``Core.Expr.fieldAddr 3 then
      let fa := addr.getAppArgs
      let base := fa[0]!; let tag := fa[1]!; let fld := fa[2]!
      for (hFvar, P) in heapHyps do
        let saved ← saveState
        try
          let bM ← mkFreshExprMVar (mkConst ``Nat)
          let offM ← mkFreshExprMVar (mkConst ``Int)
          let loM ← mkFreshExprMVar (mkConst ``Nat)
          let hiM ← mkFreshExprMVar (mkConst ``Nat)
          let ptrE := mkApp4 (mkConst ``AbsVal.ptr) bM offM loM hiM
          let baseEqTy ← mkEq (mkApp2 (mkConst ``PureEval.evalExpr) env base)
            (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``AbsVal) ptrE)
          let hBaseM ← mkFreshExprMVar baseEqTy
          if !(← tryCloseSide hBaseM.mvarId!) then
            trace[wp_auto] "store_field: hBase failed: {baseEqTy}"
            restoreState saved; continue
          let bVal ← instantiateMVars bM
          let offVal ← instantiateMVars offM
          let loVal ← instantiateMVars loM
          let hiVal ← instantiateMVars hiM
          let flM ← mkFreshExprMVar (mkConst ``Core.FieldLayout)
          let tagsE := mkApp (mkConst ``Core.Program.tags) prog
          let flEqTy ← mkEq (mkApp3 (mkConst ``Core.fieldLayout?) tagsE tag fld)
            (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Core.FieldLayout) flM)
          let hFlM ← mkFreshExprMVar flEqTy
          if !(← tryCloseSide hFlM.mvarId!) then
            trace[wp_auto] "store_field: hFl failed: {flEqTy}"
            restoreState saved; continue
          let flVal ← instantiateMVars flM
          let flOff := mkApp (mkConst ``Core.FieldLayout.offset) flVal
          let targetVP := mkApp2 (mkConst ``CProgramLogic.ValidPtr) L
            (mkApp4 (mkConst ``AbsVal.ptr) bVal offVal loVal hiVal)
          let matchVP : Lean.Expr → MetaM Bool := fun atom => withTransparency .reducible (isDefEq atom targetVP)
          let matchPt : Lean.Expr → MetaM Bool := fun atom => do
            let ptRes ← matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 atom
            let ptRes ← match ptRes with
              | some r => pure (some r)
              | none => matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 (← withTransparency .reducible (whnf atom))
            if let some (_, pa) := ptRes then
              if (← withTransparency .reducible (isDefEq pa[1]! bVal)) &&
                 (← withTransparency .reducible (isDefEq pa[3]! ty)) then
                return ← matchesFieldOffset pa[2]! offVal flOff
            return false
          let (ptAtom, _, restE, hFocused, focusedTy) ← focusAtoms heapTy sepInst hVar (mkFVar hFvar) P matchPt (some matchVP)
          let some (_, ptArgs) ← (do
            match ← matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 ptAtom with
            | some r => pure (some r)
            | none => matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 (← withTransparency .reducible (whnf ptAtom)))
            | restoreState saved; continue
          let oldVOpt := ptArgs[4]!
          let vM ← mkFreshExprMVar (mkConst ``AbsVal)
          let v'M ← mkFreshExprMVar (mkConst ``AbsVal)
          let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_store_field_framed)
            #[L, prog, fn, base, tag, fld, ty, val, bVal, offVal, loVal, hiVal, flVal, oldVOpt, vM, v'M, restE, Q, R, env, hVar])
          trace[wp_auto] "store_field: apply returned {gs.length} subgoals"
          if gs.length ≥ 14 then
            gs[0]!.assign hBaseM
            gs[5]!.assign hFlM
            let mut ok := true
            for idx in [1, 2, 4, 6, 7, 8, 9, 10, 11] do
              if ok then
                ok ← tryCloseSide gs[idx]!
                if !ok then trace[wp_auto] "store_field: side goal {idx} failed: {← gs[idx]!.getType}"
            if ok then
              let origGoals ← getGoals
              let savedF ← saveState
              setGoals [gs[3]!]
              try
                evalTactic (← `(tactic| (intro _ h; cases h)))
                ok := (← getGoals).isEmpty
                if ok then setGoals origGoals
              catch _ => restoreState savedF; ok := false
              if !ok then trace[wp_auto] "store_field: hNotF32 failed: {← instantiateMVars (← gs[3]!.getType)}"
            if ok && (← vM.mvarId!.isAssigned) && (← v'M.mvarId!.isAssigned) &&
               (← assignFocusedHyp gs[12]! hFocused focusedTy) then
              let (newFvars, gNext) ← gs[13]!.introNP 2
              let hH'Fvar := newFvars[1]!
              let gNext ← try gNext.clear hFvar catch _ => pure gNext
              let gNext ← match hVar with
                | .fvar hf => try gNext.clear hf catch _ => pure gNext
                | _ => pure gNext
              let origGoals ← getGoals
              let savedNorm ← saveState
              let gFinal ← try
                let hH'Name ← gNext.withContext do hH'Fvar.getUserName
                setGoals [gNext]
                evalTactic (← `(tactic| (
                  dsimp only [Core.FieldLayout.offset] at $(mkIdent hH'Name):ident
                  try simp only [Int.ofNat_zero, Int.add_zero] at $(mkIdent hH'Name):ident)))
                let gs' ← getGoals
                setGoals origGoals
                pure gs'.head!
              catch _ =>
                restoreState savedNorm
                pure gNext
              replaceMainGoal [gFinal]
              return true
            else
              trace[wp_auto] "store_field final check failed: ok={ok} vM={← vM.mvarId!.isAssigned} v'M={← v'M.mvarId!.isAssigned}"
          restoreState saved
        catch e =>
          trace[wp_auto] "store_field err: {e.toMessageData}"
          restoreState saved
      return false
    -- 9b. Global store
    if addr.isAppOfArity ``Core.Expr.addrOfGlobal 2 then
      let ga := addr.getAppArgs
      let sym := ga[0]!; let gty := ga[1]!
      for (hFvar, P) in heapHyps do
        let saved ← saveState
        try
          let matchG : Lean.Expr → MetaM Bool := fun atom => do
            let gRes ← matchLogicApp ``CProgramLogic.GlobalPointsTo `GlobalPointsTo 4 atom
            let gRes ← match gRes with
              | some r => pure (some r)
              | none => matchLogicApp ``CProgramLogic.GlobalPointsTo `GlobalPointsTo 4 (← withTransparency .reducible (whnf atom))
            if let some (_, pa) := gRes then
              return (← isDefEq pa[1]! sym) && (← isDefEq pa[2]! ty)
            return false
          let (gAtom, _, restE, hFocused, _) ← focusAtoms heapTy sepInst hVar (mkFVar hFvar) P matchG none
          let some (_, gArgs) ← (do
            match ← matchLogicApp ``CProgramLogic.GlobalPointsTo `GlobalPointsTo 4 gAtom with
            | some r => pure (some r)
            | none => matchLogicApp ``CProgramLogic.GlobalPointsTo `GlobalPointsTo 4 (← withTransparency .reducible (whnf gAtom)))
            | restoreState saved; continue
          let oldVOpt := gArgs[3]!
          let vM ← mkFreshExprMVar (mkConst ``AbsVal)
          let v'M ← mkFreshExprMVar (mkConst ``AbsVal)
          let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_store_global_framed)
            #[L, prog, fn, sym, gty, ty, val, oldVOpt, vM, v'M, restE, Q, R, env, hVar])
          if gs.length ≥ 6 then
            let mut ok := true
            for idx in [0, 1, 3] do
              if ok then ok ← tryCloseSide gs[idx]!
            if ok then
              let origGoals ← getGoals
              let savedF ← saveState
              setGoals [gs[2]!]
              try
                evalTactic (← `(tactic| (intro _ h; cases h)))
                ok := (← getGoals).isEmpty
                if ok then setGoals origGoals
              catch _ => restoreState savedF; ok := false
            if ok && (← vM.mvarId!.isAssigned) && (← v'M.mvarId!.isAssigned) then
              gs[4]!.assign hFocused
              let (_, gNext) ← gs[5]!.introNP 2
              let gNext ← try gNext.clear hFvar catch _ => pure gNext
              let gNext ← match hVar with
                | .fvar hf => try gNext.clear hf catch _ => pure gNext
                | _ => pure gNext
              replaceMainGoal [gNext]
              return true
          restoreState saved
        catch _ => restoreState saved
      return false
    -- 9c. Typed pointer store (`*p = val`, e.g., `*plen = s->leng`), backed by `PointsTo ∗ ValidPtr`
    -- Skip `.ptrAdd` addresses (which require `evalRichExpr` / byte-slice rules, never `evalExpr`).
    if addr.isAppOf ``Core.Expr.ptrAdd then return false
    for (hFvar, P) in heapHyps do
      let saved ← saveState
      try
        let bM ← mkFreshExprMVar (mkConst ``Nat)
        let offM ← mkFreshExprMVar (mkConst ``Int)
        let loM ← mkFreshExprMVar (mkConst ``Nat)
        let hiM ← mkFreshExprMVar (mkConst ``Nat)
        let ptrE := mkApp4 (mkConst ``AbsVal.ptr) bM offM loM hiM
        let addrEqTy ← mkEq (mkApp2 (mkConst ``PureEval.evalExpr) env addr)
          (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``AbsVal) ptrE)
        let hAddrM ← mkFreshExprMVar addrEqTy
        if !(← tryCloseSide hAddrM.mvarId!) then restoreState saved; continue
        let bVal ← instantiateMVars bM
        let offVal ← instantiateMVars offM
        let loVal ← instantiateMVars loM
        let hiVal ← instantiateMVars hiM
        let targetVP := mkApp2 (mkConst ``CProgramLogic.ValidPtr) L
          (mkApp4 (mkConst ``AbsVal.ptr) bVal offVal loVal hiVal)
        let matchVP : Lean.Expr → MetaM Bool := fun atom => withTransparency .reducible (isDefEq atom targetVP)
        let matchPt : Lean.Expr → MetaM Bool := fun atom => do
          let ptRes ← matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 atom
          let ptRes ← match ptRes with
            | some r => pure (some r)
            | none => matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 (← withTransparency .reducible (whnf atom))
          if let some (_, pa) := ptRes then
            return (← withTransparency .reducible (isDefEq pa[1]! bVal)) &&
                   (← withTransparency .reducible (isDefEq pa[2]! offVal)) &&
                   (← withTransparency .reducible (isDefEq pa[3]! ty))
          return false
        let (ptAtom, _, restE, hFocused, focusedTy) ←
          focusAtoms heapTy sepInst hVar (mkFVar hFvar) P matchPt (some matchVP)
        let some (_, ptArgs) ← (do
          match ← matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 ptAtom with
          | some r => pure (some r)
          | none => matchLogicApp ``CProgramLogic.PointsTo `PointsTo 5 (← withTransparency .reducible (whnf ptAtom)))
          | restoreState saved; continue
        let oldVOpt := ptArgs[4]!
        let vM ← mkFreshExprMVar (mkConst ``AbsVal)
        let v'M ← mkFreshExprMVar (mkConst ``AbsVal)
        let gs ← goal.apply (mkAppN (mkConst ``CProgramLogic.wp_store_ptr_valid_framed)
          #[L, prog, fn, addr, ty, val, bVal, offVal, loVal, hiVal, oldVOpt, vM, v'M, restE, Q, R, env, hVar])
        if gs.length ≥ 10 then
          gs[0]!.assign hAddrM
          let mut ok := true
          for idx in [1, 2, 4, 5, 6, 7] do
            if ok then ok ← tryCloseSide gs[idx]!
          if ok then
            let origGoals ← getGoals
            let savedF ← saveState
            setGoals [gs[3]!]
            try
              evalTactic (← `(tactic| (intro _ h; cases h)))
              ok := (← getGoals).isEmpty
              if ok then setGoals origGoals
            catch _ => restoreState savedF; ok := false
          if ok && (← vM.mvarId!.isAssigned) && (← v'M.mvarId!.isAssigned) &&
             (← assignFocusedHyp gs[8]! hFocused focusedTy) then
            let (_, gNext) ← gs[9]!.introNP 2
            let gNext ← try gNext.clear hFvar catch _ => pure gNext
            let gNext ← match hVar with
              | .fvar hf => try gNext.clear hf catch _ => pure gNext
              | _ => pure gNext
            replaceMainGoal [gNext]
            return true
        restoreState saved
      catch _ => restoreState saved
    return false
  return false

/-- Execute one heap-aware symbolic execution step on a `L.wp` goal. -/
elab "wp_step" : tactic => do
  let ok ← wpStepCore
  if !ok then
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    throwError "wp_step: no applicable rule for current goal:\n{target}"

/-- Repeatedly apply `wp_step` until reaching a branch, loop invariant, external/internal call,
or closing the WP goal completely. -/
elab "wp_auto" : tactic => do
  let mut steps : Nat := 0
  while steps < 200 do
    if (← getGoals).isEmpty then break
    let ok ← wpStepCore
    if !ok then break
    steps := steps + 1

end Auto

end Logic.Interface
