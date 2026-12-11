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

/-- Open `fieldPt` of a non-bitfield field into a raw `c99PointsTo` at `off.toNat + fl.offset`
plus a restore wand for any updated value `w?`. -/
theorem fieldPt_open_ptr {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat} {tag fld : String}
    {fty : CTy} {v? : Option AbsVal} {fl : FieldLayout}
    (hlay : fieldLayout? tags tag fld = some fl) :
    fieldPt (GF := GF) tags b off lo hi tag fld fty v?
    ⊢ iprop(⌜0 ≤ off ∧ lo ≤ off.toNat + fl.offset ∧
          off.toNat + fl.offset + sizeofTy tags fty ≤ hi⌝ ∗
        lift (c99PointsTo tags b ((off.toNat + fl.offset : Nat) : Int) fty v?) ∗
        (∀ w?, lift (c99PointsTo tags b ((off.toNat + fl.offset : Nat) : Int) fty w?) -∗
          fieldPt tags b off lo hi tag fld fty w?)) := by
  unfold fieldPt
  iintro ⟨%fl', %hfl, Hpt⟩
  obtain rfl : fl' = fl := Option.some.inj (hfl.1.symm.trans hlay)
  isplitr; · (ipureintro; exact ⟨hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2⟩)
  isplitl [Hpt]; · iexact Hpt
  iintro %w? Hpt; iexists fl'; isplitr
  · ipureintro; exact hfl
  · iexact Hpt

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {env : AbsEnv}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-- `dst = base->fld`, for a pure base pointer and any `Reads (LiveAt b hi)` justification. -/
theorem wpA_load_field_live {dst : String} {base : Expr} {tag fld : String} {ty fty : CTy} {b : Nat}
    {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hty : ty.unqual = fty.unqual) (hc : castLocal tysL dst v = some v') :
    iprop((Reads (LiveAt (prog := prog) b hi) ∧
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
        (by rw [hty, sizeofTy_unqual]) $$ Hl
    · icases H with ⟨⟨-, Hp⟩, -⟩
      iapply reads_mono (fun σ => readsTyped_unqual hty)
      iapply reads_pointsTo
      iapply fieldPt_elim hfl $$ Hp
  · icases H with ⟨-, H⟩
    iexact H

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
  iapply wpA_load_field_live hbase hty hc
  isplit
  · isplit
    · icases H with ⟨⟨Hl, -⟩, -⟩; iapply reads_live $$ Hl
    · icases H with ⟨⟨-, Hp⟩, -⟩; iexact Hp
  · icases H with ⟨-, H⟩; iexact H

/-- `dst = base->fld` backed by `c99BlkSizeGe b hi` (compatible with `c99BlockOwned`). -/
theorem wpA_load_field_blkSize {dst : String} {base : Expr} {tag fld : String} {ty fty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hty : ty.unqual = fty.unqual) (hc : castLocal tysL dst v = some v') :
    iprop(((lift (c99BlkSizeGe b hi) ∗
        fieldPt prog.tags b off lo hi tag fld fty (some v)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q))
    ⊢ wpA prog ext K c (.load dst (.fieldAddr base tag fld) ty) k tysL env blks Q := by
  iintro H
  ihave %hf : ⌜∃ fl, FieldOk prog.tags off lo hi tag fld fty fl ∧ 0 < sizeofTy prog.tags fty⌝
    $$ [H]
  · icases H with ⟨⟨-, Hp⟩, -⟩
    iapply fieldPt_ok $$ Hp
  obtain ⟨fl, hfl, _⟩ := hf
  iapply wpA_load_field_live hbase hty hc
  isplit
  · isplit
    · icases H with ⟨⟨Hge, Hp⟩, -⟩
      iapply reads_live_of_pointsTo_blkSizeGe
      isplitr [Hge]
      · iapply fieldPt_elim hfl $$ Hp
      · iexact Hge
    · icases H with ⟨⟨-, Hp⟩, -⟩; iexact Hp
  · icases H with ⟨-, H⟩; iexact H

/-- `base->fld = val`, for a pure base pointer and value and any `Reads (LiveAt b hi)`. -/
theorem wpA_store_field_live {base val : Expr} {tag fld : String} {fty : CTy} {b : Nat} {off : Int}
    {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast fty v = some v') (hnf : ∀ bits, v' ≠ .flt .f32 bits)
    (hna : ∀ bs, v' ≠ .agg bs) (hnc : !fty.isConst = true) :
    iprop(Reads (LiveAt (prog := prog) b hi) ∧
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
  iapply wpA_store hcast hnf hna hnc (b := b) (off := ((off.toNat + fl.offset : Nat) : Int))
    (old? := old?) (v := v)
  isplit
  · isplit
    · icases H with ⟨Hl, -⟩
      iapply addrA_field hbase hlay hbit hpos hoff hlo hhi
        (by rw [sizeofTy_unqual]) $$ Hl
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

/-- `base->fld = val`, for a base pointer and a value that do not read memory. -/
theorem wpA_store_field {base val : Expr} {tag fld : String} {fty : CTy} {b : Nat} {off : Int}
    {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast fty v = some v') (hnf : ∀ bits, v' ≠ .flt .f32 bits)
    (hna : ∀ bs, v' ≠ .agg bs) (hnc : !fty.isConst = true) :
    iprop(lift (c99LivePtr (.ptr b off lo hi)) ∧
      (fieldPt prog.tags b off lo hi tag fld fty old? ∗
        ▷ (fieldPt prog.tags b off lo hi tag fld fty (some v') -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store (.fieldAddr base tag fld) fty val) k tysL env blks Q := by
  iintro H
  iapply wpA_store_field_live hbase hval hcast hnf hna hnc
  isplit
  · icases H with ⟨Hl, -⟩; iapply reads_live $$ Hl
  · icases H with ⟨-, H⟩; iexact H

/-- `base->fld = val` backed by `c99BlkSizeGe b hi` (compatible with `c99BlockOwned`). -/
theorem wpA_store_field_blkSize {base val : Expr} {tag fld : String} {fty : CTy} {b : Nat}
    {off : Int} {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast fty v = some v') (hnf : ∀ bits, v' ≠ .flt .f32 bits)
    (hna : ∀ bs, v' ≠ .agg bs) (hnc : !fty.isConst = true) :
    iprop(lift (c99BlkSizeGe b hi) ∗
      fieldPt prog.tags b off lo hi tag fld fty old? ∗
      ▷ (lift (c99BlkSizeGe b hi) -∗ fieldPt prog.tags b off lo hi tag fld fty (some v') -∗
        wpA prog ext K c .skip k tysL env blks Q))
    ⊢ wpA prog ext K c (.store (.fieldAddr base tag fld) fty val) k tysL env blks Q := by
  iintro ⟨Hge, Hp, Hk⟩
  ihave %hf : ⌜∃ fl, FieldOk prog.tags off lo hi tag fld fty fl ∧ 0 < sizeofTy prog.tags fty⌝
    $$ [Hp]
  · iapply fieldPt_ok $$ Hp
  obtain ⟨fl, hfl, _⟩ := hf
  iapply wpA_store_field_live hbase hval hcast hnf hna hnc
  isplit
  · iapply reads_live_of_pointsTo_blkSizeGe
    isplitr [Hge]
    · iapply fieldPt_elim hfl $$ Hp
    · iexact Hge
  · isplitl [Hp]
    · iexact Hp
    · iintro !> Hp'
      iapply Hk $$ Hge Hp'

/-- Evaluating `&base->fld` for a non-union, non-flexible struct field. -/
theorem evalA_fieldAddr {base : Expr} {tag fld : String} {b : Nat} {off : Int} {lo hi : Nat}
    {fl : FieldLayout}
    (hfl : fieldLayout? prog.tags tag fld = some fl) (hbit : fl.bitOffset? = none)
    (hpos : 0 < sizeofTy prog.tags fl.ty)
    (hflex : Eval.isFlexField prog.tags tag fld fl off.toNat hi = false)
    (hnu : (lookupRecord? prog.tags tag).map (·.isUnion) ≠ some true)
    (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat + fl.offset)
    (hhi : off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi) :
    iprop(evalA (GF := GF) prog env base (.ptr b off lo hi) ∧ Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.fieldAddr base tag fld)
        (.ptr b ((off.toNat + fl.offset : Nat) : Int) (off.toNat + fl.offset)
          (off.toNat + fl.offset + sizeofTy prog.tags fl.ty)) := by
  refine reads_and.trans (reads_mono fun σ ⟨hbase, ⟨blk, hblk, hbsz⟩⟩ loc addr' hag haddr => ?_)
  obtain ⟨svBase, hevBase, htoBase⟩ := hbase loc addr' hag haddr
  obtain ⟨so, ssub, rfl, rfl, rfl, rfl⟩ := toAbsVal_ptr htoBase
  have hltSub : so.toInt.toNat < ssub.hi := by omega
  have hlt63 : so.toInt.toNat + fl.offset < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hg2 : (decide (ssub.lo ≤ so.toInt.toNat + fl.offset) &&
      decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ ssub.hi) &&
      decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤
        so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty) &&
      decide (ssub.hi ≤ blk.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlo, hhi⟩, Nat.le_refl _⟩, hbsz⟩
  refine ⟨.ptr b (Int64.ofInt (so.toInt.toNat + fl.offset))
      ⟨so.toInt.toNat + fl.offset, so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty,
        Nat.le_add_right _ _⟩, ?_, ?_⟩
  · unfold Eval.evalExpr
    simp only [hevBase, hblk, hfl, hbit, Option.isNone_none, bind, Option.bind, guard, Pure.pure,
      hoff, hltSub, _root_.decide_true, Bool.and_self, ↓reduceIte, Int.natCast_add, hflex,
      Bool.false_eq_true]
    cases hrec : lookupRecord? prog.tags tag with
    | none => simp only [hg2, ↓reduceIte]
    | some r =>
      have hru : r.isUnion = false := by
        cases h : r.isUnion with
        | false => rfl
        | true => exact absurd (by simp [hrec, h]) hnu
      simp only [hru, Bool.false_eq_true, ↓reduceIte, hg2]
  · simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq, true_and, and_true]
    exact Heaplet.int64_ofInt_nat hlt63

/-- Field address evaluation from an arbitrary `evalA` base pointer (supporting `addrOfLocal`,
nested `fieldAddr`, `ptrAdd`, etc.). -/
theorem addrA_field_evalA {base : Expr} {tag fld : String} {b : Nat} {off : Int} {lo hi sz : Nat}
    {fl : FieldLayout}
    (hfl : fieldLayout? prog.tags tag fld = some fl) (hbit : fl.bitOffset? = none)
    (hpos : 0 < sizeofTy prog.tags fl.ty) (hoff : 0 ≤ off)
    (hlo : lo ≤ off.toNat + fl.offset)
    (hhi : off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi)
    (hsz : sz ≤ sizeofTy prog.tags fl.ty) :
    iprop(evalA (GF := GF) prog env base (.ptr b off lo hi) ∧ Reads (LiveAt (prog := prog) b hi)) ⊢
      Reads (AddrA prog env (.fieldAddr base tag fld) b ((off.toNat + fl.offset : Nat) : Int) sz) := by
  refine reads_and.trans (reads_mono fun σ ⟨hbase, ⟨blk, hblk, hbsz⟩⟩ loc addr' hag haddr => ?_)
  obtain ⟨svBase, hevBase, htoBase⟩ := hbase loc addr' hag haddr
  obtain ⟨so, ssub, rfl, rfl, rfl, rfl⟩ := toAbsVal_ptr htoBase
  have hle : so.toInt.toNat + fl.offset ≤ ssub.hi := by omega
  have hltSub : so.toInt.toNat < ssub.hi := by omega
  have hlt63 : so.toInt.toNat + fl.offset < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hg1 : (decide (ssub.lo ≤ so.toInt.toNat + fl.offset) &&
      decide (ssub.hi ≤ blk.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hbsz⟩
  have hRes : ∃ fSub : SubObj,
      Eval.evalExpr prog loc addr' σ.g σ.m (.fieldAddr base tag fld) =
        some (.ptr b (Int64.ofInt (so.toInt.toNat + fl.offset)) fSub) ∧
      fSub.lo = so.toInt.toNat + fl.offset ∧
      so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ fSub.hi ∧ fSub.hi ≤ ssub.hi := by
    unfold Eval.evalExpr
    simp only [hevBase, hblk, hfl, hbit, Option.isNone_none, bind, Option.bind, guard,
      Pure.pure, hoff, hltSub, _root_.decide_true, Bool.and_self, ↓reduceIte, Int.natCast_add]
    cases Eval.isFlexField prog.tags tag fld fl so.toInt.toNat ssub.hi with
    | true =>
      refine ⟨⟨so.toInt.toNat + fl.offset, ssub.hi, hle⟩, ?_, rfl, hhi, Nat.le_refl _⟩
      simp only [↓reduceIte, hle, ↓reduceDIte, hg1]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (lookupRecord? prog.tags tag) with hrec | ⟨r, hrec⟩
      · simp only [hrec]
        have hg2 : (decide (ssub.lo ≤ so.toInt.toNat + fl.offset) &&
            decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ ssub.hi) &&
            decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤
              so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty) &&
            decide (ssub.hi ≤ blk.size)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hlo, hhi⟩, Nat.le_refl _⟩, hbsz⟩
        refine ⟨⟨so.toInt.toNat + fl.offset, so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty,
          Nat.le_add_right _ _⟩, ?_, rfl, Nat.le_refl _, hhi⟩
        simp only [hg2, ↓reduceIte]
      · simp only [hrec]
        by_cases hu : r.isUnion = true
        · simp only [hu, ↓reduceIte]
          let span := min (ssub.hi - (so.toInt.toNat + fl.offset))
            (max r.size (sizeofTy prog.tags fl.ty))
          have hspanLo : sizeofTy prog.tags fl.ty ≤ span :=
            Nat.le_min.mpr ⟨by omega, Nat.le_max_right _ _⟩
          have hspanHi : so.toInt.toNat + fl.offset + span ≤ ssub.hi := by
            have := Nat.min_le_left (ssub.hi - (so.toInt.toNat + fl.offset))
              (max r.size (sizeofTy prog.tags fl.ty))
            omega
          have hg2 : (decide (ssub.lo ≤ so.toInt.toNat + fl.offset) &&
              decide (so.toInt.toNat + fl.offset + span ≤ ssub.hi) &&
              decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤
                so.toInt.toNat + fl.offset + span) &&
              decide (ssub.hi ≤ blk.size)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hlo, hspanHi⟩, Nat.add_le_add_left hspanLo _⟩, hbsz⟩
          refine ⟨⟨so.toInt.toNat + fl.offset, so.toInt.toNat + fl.offset + span,
            Nat.le_add_right _ _⟩, ?_, rfl, Nat.add_le_add_left hspanLo _, hspanHi⟩
          dsimp only [span] at hg2 ⊢; simp only [hg2, ↓reduceIte]
        · have huF : r.isUnion = false := Bool.eq_false_iff.mpr hu
          simp only [huF, Bool.false_eq_true, ↓reduceIte]
          have hg2 : (decide (ssub.lo ≤ so.toInt.toNat + fl.offset) &&
              decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ ssub.hi) &&
              decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤
                so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty) &&
              decide (ssub.hi ≤ blk.size)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hlo, hhi⟩, Nat.le_refl _⟩, hbsz⟩
          refine ⟨⟨so.toInt.toNat + fl.offset, so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty,
            Nat.le_add_right _ _⟩, ?_, rfl, Nat.le_refl _, hhi⟩
          simp only [hg2, ↓reduceIte]
  obtain ⟨fSub, hev, hfl1, hfl2, hfl3⟩ := hRes
  refine ⟨_, fSub, hev, Heaplet.int64_ofInt_nat hlt63, ?_, ?_, blk, hblk, by omega⟩
  · simp only [Int.toNat_natCast]; omega
  · simp only [Int.toNat_natCast]; omega

/-- `dst = base->fld`, for an arbitrary `evalA` base pointer (such as `&local_struct` or a nested
`fieldAddr`). -/
theorem wpA_load_field_evalA {dst : String} {base : Expr} {tag fld : String} {ty fty : CTy}
    {b : Nat} {off : Int} {lo hi : Nat} {v v' : AbsVal}
    (hty : ty.unqual = fty.unqual) (hc : castLocal tysL dst v = some v') :
    iprop(((evalA prog env base (.ptr b off lo hi) ∧ Reads (LiveAt (prog := prog) b hi)) ∧
        fieldPt prog.tags b off lo hi tag fld fty (some v)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst (.fieldAddr base tag fld) ty) k tysL env blks Q := by
  iintro H
  ihave %hf : ⌜∃ fl, FieldOk prog.tags off lo hi tag fld fty fl ∧ 0 < sizeofTy prog.tags fty⌝
    $$ [H]
  · icases H with ⟨⟨-, Hp⟩, -⟩; iapply fieldPt_ok $$ Hp
  obtain ⟨fl, hfl, hpos⟩ := hf
  obtain ⟨hlay, hbit, rfl, hoff, hlo, hhi⟩ := id hfl
  iapply wpA_load hc (b := b) (off := ((off.toNat + fl.offset : Nat) : Int)) (v := v)
  isplit
  · isplit
    · icases H with ⟨⟨Hbase, -⟩, -⟩
      iapply addrA_field_evalA hlay hbit hpos hoff hlo hhi (by rw [hty, sizeofTy_unqual]) $$ Hbase
    · icases H with ⟨⟨-, Hp⟩, -⟩
      iapply reads_mono (fun σ => readsTyped_unqual hty)
      iapply reads_pointsTo
      iapply fieldPt_elim hfl $$ Hp
  · icases H with ⟨-, H⟩; iexact H

/-- `base->fld = val`, for an arbitrary `evalA` base pointer (such as `&local_struct` or a nested
`fieldAddr`) and pure value. -/
theorem wpA_store_field_evalA {base val : Expr} {tag fld : String} {fty : CTy} {b : Nat}
    {off : Int} {lo hi : Nat} {old? : Option AbsVal} {v v' : AbsVal}
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast fty v = some v') (hnf : ∀ bits, v' ≠ .flt .f32 bits)
    (hna : ∀ bs, v' ≠ .agg bs) (hnc : !fty.isConst = true) :
    iprop((evalA prog env base (.ptr b off lo hi) ∧ Reads (LiveAt (prog := prog) b hi)) ∧
      (fieldPt prog.tags b off lo hi tag fld fty old? ∗
        ▷ (fieldPt prog.tags b off lo hi tag fld fty (some v') -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store (.fieldAddr base tag fld) fty val) k tysL env blks Q := by
  iintro H
  ihave %hf : ⌜∃ fl, FieldOk prog.tags off lo hi tag fld fty fl ∧ 0 < sizeofTy prog.tags fty⌝
    $$ [H]
  · icases H with ⟨-, ⟨Hp, -⟩⟩; iapply fieldPt_ok $$ Hp
  obtain ⟨fl, hfl, hpos⟩ := hf
  obtain ⟨hlay, hbit, rfl, hoff, hlo, hhi⟩ := id hfl
  iapply wpA_store hcast hnf hna hnc (b := b) (off := ((off.toNat + fl.offset : Nat) : Int))
    (old? := old?) (v := v)
  isplit
  · isplit
    · icases H with ⟨Hbase, -⟩
      iapply addrA_field_evalA hlay hbit hpos hoff hlo hhi (by rw [sizeofTy_unqual]) $$ Hbase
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

/-- Construct a `fieldPt` from an uninitialized byte slice of an owned aligned block. -/
theorem fieldPt_of_byteSlice_owned_aligned {tags : TypeEnv} {b : Nat} {dom : AllocDomain}
    {sz al : Nat} {off : Int} {lo hi : Nat} {tag fld : String} {fty : CTy} {fl : FieldLayout}
    (hfl : FieldOk tags off lo hi tag fld fty fl)
    (hszPos : 0 < sizeofTy tags fty.unqual)
    (hhiSz : hi ≤ sz)
    (halDiv : alignofTy tags fty.unqual ∣ al)
    (hoffAl : (off.toNat + fl.offset) % alignofTy tags fty.unqual = 0) :
    iprop(lift (GF := GF) (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int)
          (List.replicate (sizeofTy tags fty.unqual) none)))
    ⊢ iprop(lift (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        fieldPt tags b off lo hi tag fld fty none) := by
  have h1 : iprop(lift (GF := GF) (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int)
          (List.replicate (sizeofTy tags fty.unqual) none)))
      ⊢ iprop(lift (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99PointsTo tags b ((off.toNat + fl.offset : Nat) : Int) fty none)) := by
    iintro ⟨Ho, Ha, Hbs⟩
    ihave Hcomb : lift (@Logic.Interface.IProp.sep Heaplet _
        (@Logic.Interface.IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlockAligned b al))
        (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int)
          (List.replicate (sizeofTy tags fty.unqual) none))) $$ [Ho Ha Hbs]
    · iapply (lift_sep _ _).mpr
      isplitr [Hbs]
      · iapply (lift_sep _ _).mpr; iframe
      · iexact Hbs
    have hhiPt : ((off.toNat + fl.offset : Nat) : Int).toNat + sizeofTy tags fty.unqual ≤ sz := by
      have := hfl.2.2.2.2.2
      rw [Int.toNat_natCast, sizeofTy_unqual]; omega
    ihave Hout := lift_mono (c99ByteSlice_to_pointsTo_of_owned_aligned (tags := tags)
      (by omega) hszPos hhiPt halDiv (by rw [Int.toNat_natCast]; exact hoffAl)) $$ Hcomb
    icases (lift_sep _ _).mp $$ Hout with ⟨Hoa, Hpt⟩
    icases (lift_sep _ _).mp $$ Hoa with ⟨Ho, Ha⟩
    iframe
  refine h1.trans ?_
  iintro ⟨Ho, Ha, Hpt⟩
  iframe
  unfold fieldPt
  iexists fl
  isplitr
  · ipureintro; exact hfl
  · iexact Hpt

/-- Convert a `fieldPt` back to its uninitialized byte slice (for `free` / `freeStack`). -/
theorem fieldPt_to_byteSlice {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat}
    {tag fld : String} {fty : CTy} {v? : Option AbsVal} {fl : FieldLayout}
    (hfl : FieldOk tags off lo hi tag fld fty fl) :
    fieldPt (GF := GF) tags b off lo hi tag fld fty v?
    ⊢ lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int)
        (List.replicate (sizeofTy tags fty.unqual) none)) := by
  iintro Hp
  ihave Hpt := fieldPt_elim hfl $$ Hp
  ihave Hsep := lift_mono (c99PointsTo_to_byteSlice_sep tags b _ fty v?) $$ Hpt
  icases (lift_sep _ _).mp $$ Hsep with ⟨Hbs, -⟩
  iexact Hbs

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

/-- Convert an initialized concrete byte slice of an owned aligned block into an initialized
`fieldPt`, given a value decoded from `us.map MemByte.byte`. -/
theorem fieldPt_of_byteSlice_concrete_owned_aligned {tags : TypeEnv} {b : Nat} {dom : AllocDomain}
    {sz al : Nat} {off : Int} {lo hi : Nat} {tag fld : String} {fty : CTy} {fl : FieldLayout}
    {us : List UInt8} {sv : Val} {av : AbsVal}
    (hfl : FieldOk tags off lo hi tag fld fty fl)
    (hszPos : 0 < sizeofTy tags fty.unqual)
    (hlen : us.length = sizeofTy tags fty.unqual)
    (hhiSz : hi ≤ sz)
    (halDiv : alignofTy tags fty.unqual ∣ al)
    (hoffAl : (off.toNat + fl.offset) % alignofTy tags fty.unqual = 0)
    (hdec : decodeVal fty (us.map MemByte.byte) = some sv)
    (hto : toAbsVal sv = some av) :
    iprop(lift (GF := GF) (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us.map some)))
    ⊢ iprop(lift (c99BlockOwned b dom sz) ∗ lift (c99BlockAligned b al) ∗
        fieldPt tags b off lo hi tag fld fty (some av)) := by
  iintro ⟨Ho, Ha, Hbs⟩
  ihave Hcomb : lift (@Logic.Interface.IProp.sep Heaplet _
      (@Logic.Interface.IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlockAligned b al))
      (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us.map some))) $$ [Ho Ha Hbs]
  · iapply (lift_sep _ _).mpr
    isplitr [Hbs]
    · iapply (lift_sep _ _).mpr; iframe
    · iexact Hbs
  have hhiPt : ((off.toNat + fl.offset : Nat) : Int).toNat + sizeofTy tags fty.unqual ≤ sz := by
    have := hfl.2.2.2.2.2
    rw [Int.toNat_natCast, sizeofTy_unqual]; omega
  ihave Hout := lift_mono (c99ByteSlice_concrete_to_pointsTo_of_owned_aligned (tags := tags)
    (by omega) hszPos hlen hhiPt halDiv (by rw [Int.toNat_natCast]; exact hoffAl) hdec hto) $$ Hcomb
  icases (lift_sep _ _).mp $$ Hout with ⟨Hoa, Hpt⟩
  icases (lift_sep _ _).mp $$ Hoa with ⟨Ho, Ha⟩
  iframe
  unfold fieldPt
  iexists fl
  isplitr
  · ipureintro; exact hfl
  · iexact Hpt

/-- Convert an initialized integer `fieldPt` into its concrete `c99ByteSlice` (plus value decode
witness), enabling struct-by-value reassembly. -/
theorem fieldPt_int_to_byteSlice_concrete {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat}
    {tag fld : String} {fty : CTy} {k : IntKind} {v : Int} {fl : FieldLayout}
    (hfl : FieldOk tags off lo hi tag fld fty fl) (hty : fty.unqual = .int k) :
    fieldPt (GF := GF) tags b off lo hi tag fld fty (some (.int k v))
    ⊢ iprop(∃ (us : List UInt8) (sv : Val),
        ⌜us.length = k.bytes ∧ decodeVal fty (us.map MemByte.byte) = some sv ∧
          toAbsVal sv = some (.int k v)⌝ ∗
        lift (c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us.map some))) := by
  iintro Hp
  ihave Hpt := fieldPt_elim hfl $$ Hp
  ihave Hsep := lift_mono (Q := @Logic.Interface.IProp.sep Heaplet _
      (fun h => ∃ (us : List UInt8) (sv : Val),
        us.length = k.bytes ∧ decodeVal fty (us.map MemByte.byte) = some sv ∧
        toAbsVal sv = some (.int k v) ∧
        c99ByteSlice b ((off.toNat + fl.offset : Nat) : Int) (us.map some) h)
      (fun _ => True)) (fun h hpt => by
    obtain ⟨us, sv, hlen, hdec, hto, h1, h2, hc, rfl, hbs, _⟩ := c99PointsTo_int_concrete hty hpt
    exact ⟨h1, h2, hc, rfl, ⟨us, sv, hlen, hdec, hto, hbs⟩, trivial⟩) $$ Hpt
  icases (lift_sep _ _).mp $$ Hsep with ⟨H1, -⟩
  unfold lift
  icases H1 with ⟨%h1, ⟨%us, %sv, %hlen, %hdec, %hto, %hbs⟩, Hown⟩
  iexists us, sv
  isplitr
  · ipureintro; exact ⟨hlen, hdec, hto⟩
  · iexists h1; isplitr; · (ipureintro; exact hbs)
    iexact Hown

end

end Logic
