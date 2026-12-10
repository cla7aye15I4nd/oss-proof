import Logic.WP.Abs

/-!
# Fields of a struct (`Logic.WP.Field`)

`fieldPt` is the points-to assertion of one field of a struct reached through a pointer
`(b, off)` with bounds `lo`, `hi`: it carries the layout of the field and the fact that the field
lies inside the bounds, so that an access through `&base->fld` needs no side condition about the
layout. A struct predicate is a separating conjunction of `fieldPt`s and one
`lift (c99LivePtr …)` for the pointer.

* `wpA_load_field` — `dst = base->fld`;
* `wpA_store_field` — `base->fld = val`.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv castLocal)

local stepindex Nat

private theorem sizeofTy_unqual (tags : TypeEnv) :
    ∀ ty : CTy, sizeofTy tags ty.unqual = sizeofTy tags ty
  | .const_ t => sizeofTy_unqual tags t
  | .void | .bool | .int _ | .flt _ | .ptr _ | .fnPtr _ _ _ | .array _ _ | .structTy _
  | .unionTy _ => rfl

/-- A typed read does not depend on the qualifiers of the type. -/
theorem readsTyped_unqual {prog : Program} {tags : TypeEnv} {b : Nat} {off : Int} {ty fty : CTy}
    {v : AbsVal} {σ : CState prog} (hty : ty.unqual = fty.unqual)
    (h : ReadsTyped tags b off fty v σ) :
    ReadsTyped tags b off ty v σ := by
  intro so sub hso hlo hhi hlive
  obtain ⟨sv, hr, ht⟩ := h so sub hso hlo (by rw [← hty]; exact hhi) hlive
  refine ⟨sv, ?_, ht⟩
  simp only [Mem.readTyped, hty] at hr ⊢
  exact hr

/-- What `fieldPt` knows about the field: its layout `fl`, and that it lies inside the bounds. -/
def FieldOk (tags : TypeEnv) (off : Int) (lo hi : Nat) (tag fld : String) (fty : CTy)
    (fl : FieldLayout) : Prop :=
  fieldLayout? tags tag fld = some fl ∧ fl.bitOffset? = none ∧ fl.ty = fty ∧ 0 ≤ off ∧
    lo ≤ off.toNat + fl.offset ∧ off.toNat + fl.offset + sizeofTy tags fty ≤ hi

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

/-- Field `fld` (of type `fty`) of the `struct tag` at `(b, off)`, reached through a pointer with
bounds `lo`, `hi`, holds `v?` (`none`: not initialised). -/
def fieldPt (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (tag fld : String) (fty : CTy)
    (v? : Option AbsVal) : IProp GF :=
  iprop(∃ fl : FieldLayout, ⌜FieldOk tags off lo hi tag fld fty fl⌝ ∗
    lift (c99PointsTo tags b ((off.toNat + fl.offset : Nat) : Int) fty v?))

/-- The layout of the field, with the size of its type positive. -/
theorem fieldPt_ok {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat} {tag fld : String}
    {fty : CTy} {v? : Option AbsVal} :
    fieldPt (GF := GF) tags b off lo hi tag fld fty v? ⊢
      iprop(⌜∃ fl, FieldOk tags off lo hi tag fld fty fl ∧ 0 < sizeofTy tags fty⌝) := by
  unfold fieldPt
  iintro ⟨%fl, %hfl, Hp⟩
  ihave %hpos := (lift_pure (φ := 0 < sizeofTy tags fty)
    (fun x hx => by have := hx.2.1; rwa [sizeofTy_unqual] at this)) $$ Hp
  ipureintro; exact ⟨fl, hfl, hpos⟩

/-- The points-to assertion of the field, at the offset of the layout. -/
theorem fieldPt_elim {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat} {tag fld : String}
    {fty : CTy} {v? : Option AbsVal} {fl : FieldLayout}
    (hfl : FieldOk tags off lo hi tag fld fty fl) :
    fieldPt (GF := GF) tags b off lo hi tag fld fty v? ⊢
      lift (c99PointsTo tags b ((off.toNat + fl.offset : Nat) : Int) fty v?) := by
  unfold fieldPt
  iintro ⟨%fl', %hfl', Hp⟩
  obtain rfl : fl' = fl := Option.some.inj (hfl'.1.symm.trans hfl.1)
  iexact Hp

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {env : AbsEnv}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-- `dst = base->fld`, for a base pointer that does not read memory. The live pointer and the
field are only read: they stay with the rest of the proof. -/
theorem wpA_load_field {dst : String} {base : Expr} {tag fld : String} {ty fty : CTy} {b : Nat}
    {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hty : ty.unqual = fty.unqual) (hc : castLocal tysL dst v = some v') :
    iprop((lift (c99LivePtr (.ptr b off lo hi)) ∧
        fieldPt prog.tags b off lo hi tag fld fty (some v)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst (.fieldAddr base tag fld) ty) k tysL env blks Q := by
  iintro H
  ihave %hf : ⌜∃ fl, FieldOk prog.tags off lo hi tag fld fty fl ∧ 0 < sizeofTy prog.tags fty⌝
    $$ [H]
  · icases H with ⟨⟨-, Hp⟩, -⟩
    iapply fieldPt_ok $$ Hp
  obtain ⟨fl, hfl, hpos⟩ := hf
  obtain ⟨hlay, hbit, rfl, hoff, hlo, hhi⟩ := id hfl
  iapply wpA_load hc (b := b) (off := ((off.toNat + fl.offset : Nat) : Int)) (v := v)
  isplit
  · isplit
    · icases H with ⟨⟨Hl, -⟩, -⟩
      iapply addrA_field hbase hlay hbit hpos hoff hlo hhi
        (by rw [hty, sizeofTy_unqual])
      iapply reads_live $$ Hl
    · icases H with ⟨⟨-, Hp⟩, -⟩
      iapply reads_mono (fun σ => readsTyped_unqual hty)
      iapply reads_pointsTo
      iapply fieldPt_elim hfl $$ Hp
  · icases H with ⟨-, H⟩
    iexact H

/-- `base->fld = val`, for a base pointer and a value that do not read memory. -/
theorem wpA_store_field {base val : Expr} {tag fld : String} {fty : CTy} {b : Nat} {off : Int}
    {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast fty v = some v') (hnf : ∀ bits, v' ≠ .flt .f32 bits)
    (hnc : !fty.isConst = true) :
    iprop(lift (c99LivePtr (.ptr b off lo hi)) ∧
      (fieldPt prog.tags b off lo hi tag fld fty old? ∗
        ▷ (fieldPt prog.tags b off lo hi tag fld fty (some v') -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store (.fieldAddr base tag fld) fty val) k tysL env blks Q := by
  iintro H
  ihave %hf : ⌜∃ fl, FieldOk prog.tags off lo hi tag fld fty fl ∧ 0 < sizeofTy prog.tags fty⌝
    $$ [H]
  · icases H with ⟨-, ⟨Hp, -⟩⟩
    iapply fieldPt_ok $$ Hp
  obtain ⟨fl, hfl, hpos⟩ := hf
  obtain ⟨hlay, hbit, rfl, hoff, hlo, hhi⟩ := id hfl
  iapply wpA_store hcast hnf hnc (b := b) (off := ((off.toNat + fl.offset : Nat) : Int))
    (old? := old?) (v := v)
  isplit
  · isplit
    · icases H with ⟨Hl, -⟩
      iapply addrA_field hbase hlay hbit hpos hoff hlo hhi
        (by rw [sizeofTy_unqual])
      iapply reads_live $$ Hl
    · iapply evalA_pure hval
  · icases H with ⟨-, ⟨Hp, Hk⟩⟩
    isplitl [Hp]
    · iapply fieldPt_elim hfl $$ Hp
    · iintro !> Hp'
      iapply Hk
      unfold fieldPt
      iexists fl
      isplitr
      · ipureintro; exact hfl
      · iexact Hp'

/-- Two separated `fieldPt`s for the same struct field cannot live at the same `(block, offset)`. -/
theorem fieldPt_ne_addr {tags : TypeEnv} {b1 b2 : Nat} {off1 off2 : Int} {lo1 hi1 lo2 hi2 : Nat}
    {tag fld : String} {fty : CTy} {v1? v2? : Option AbsVal} :
    iprop(fieldPt (GF := GF) tags b1 off1 lo1 hi1 tag fld fty v1? ∗
        fieldPt tags b2 off2 lo2 hi2 tag fld fty v2?)
    ⊢ iprop(⌜b1 ≠ b2 ∨ off1 ≠ off2⌝ ∗
        fieldPt tags b1 off1 lo1 hi1 tag fld fty v1? ∗
        fieldPt tags b2 off2 lo2 hi2 tag fld fty v2?) := by
  unfold fieldPt
  iintro ⟨⟨%fl1, %hf1, Hp1⟩, ⟨%fl2, %hf2, Hp2⟩⟩
  have hflEq : fl1 = fl2 := by
    have h1 := hf1.1; have h2 := hf2.1
    rw [h1] at h2; cases h2; rfl
  subst hflEq
  ihave %hne : ⌜b1 ≠ b2 ∨ off1 ≠ off2⌝ $$ [Hp1 Hp2]
  · ihave Hsep : lift (@Logic.Interface.IProp.sep Heaplet _
        (c99PointsTo tags b1 ((off1.toNat + fl1.offset : Nat) : Int) fty v1?)
        (c99PointsTo tags b2 ((off2.toNat + fl1.offset : Nat) : Int) fty v2?)) $$ [Hp1 Hp2]
    · iapply (lift_sep _ _).mpr; iframe
    unfold lift
    icases Hsep with ⟨%_, %hsep, -⟩
    ipureintro
    rcases hsep with ⟨h1, h2, hc, rfl, ⟨_, hsz1, bm1, bs1, hlen1, _, _, _, _, rfl⟩,
      ⟨_, _, bm2, bs2, hlen2, _, _, _, _, rfl⟩⟩
    by_cases h : b1 = b2 ∧ off1 = off2
    · obtain ⟨rfl, rfl⟩ := h
      have hpos : 0 < bs1.length := by omega
      have hpos2 : 0 < bs2.length := by omega
      have hc0 := hc.1 (b1, off1.toNat + fl1.offset)
      simp only [Heaplet.ofBytes, Int.toNat_natCast, beq_self_eq_true, _root_.true_and] at hc0
      simp only [show off1.toNat + fl1.offset < off1.toNat + fl1.offset + bs1.length by omega,
        show off1.toNat + fl1.offset < off1.toNat + fl1.offset + bs2.length by omega,
        Nat.le_refl, Nat.sub_self, List.getElem?_eq_getElem hpos, List.getElem?_eq_getElem hpos2,
        and_self, ↓reduceIte, reduceCtorEq, or_self] at hc0
    · exact Classical.not_and_iff_not_or_not.mp h
  isplitr; · (ipureintro; exact hne)
  isplitl [Hp1]
  · iexists fl1; isplitr; · (ipureintro; exact hf1)
    iexact Hp1
  · iexists fl1; isplitr; · (ipureintro; exact hf2)
    iexact Hp2

end

end Logic
