import Logic.Soundness.HeapPCM
import Logic.Soundness.ExprSound

/-!
# Soundness of Byte-Backed `PointsTo`, `ValidPtr`, `GlobalPointsTo` & Field/Global Access (`Logic.Soundness.MemSound`)

Part of `Logic/Soundness/` (the ONLY layer allowed to import `Semantics/`).
Provides the concrete interpretations of `PointsTo`, `ValidPtr`, and `GlobalPointsTo`
plus modular soundness lemmas for `evalFieldAddr`, `readTyped`, `writeTyped`, and
call-return heaplet repacking.
-/

namespace Logic.Soundness

open Core Semantics Logic.Interface

/-! ## 1. Concrete Resource Interpretations -/

/-- Byte-backed typed points-to assertion (`none` = uninitialized writable slot,
`some v` = initialized value `v` decoding to `av`). -/
def c99PointsTo (tags : TypeEnv) (b : Nat) (off : Int) (ty : CTy) (v? : Option AbsVal) : IProp Heaplet :=
  fun h =>
    0 ≤ off ∧ sizeofTy tags ty.unqual > 0 ∧
    ∃ (bm : BlockMeta) (bs : List MemByte),
      bs.length = sizeofTy tags ty.unqual ∧
      off.toNat + sizeofTy tags ty.unqual ≤ bm.size ∧
      (bm.baseAddr + off.toNat) % alignofTy tags ty.unqual = 0 ∧
      (!ty.isConst = true → bm.perm = .rw ∧ bm.roRanges = []) ∧
      (match v? with
       | none => True
       | some av => ∃ sv, decodeVal ty bs = some sv ∧ toAbsVal sv = some av) ∧
      h = Heaplet.ofBytes b off.toNat bs bm

/-- Persistent/duplicable block-bound certificate (`hi ≤ blk.size`). -/
def c99ValidPtr (p : AbsVal) : IProp Heaplet :=
  fun h =>
    ∃ b off lo hi bm,
      p = .ptr b off lo hi ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat ≤ hi ∧ hi ≤ bm.size ∧
      h = Heaplet.ofBlkMeta b bm

/-- Byte-backed typed global variable points-to assertion. -/
def c99GlobalPointsTo (tags : TypeEnv) (sym : SymRef) (ty : CTy) (v? : Option AbsVal) : IProp Heaplet :=
  fun h =>
    sizeofTy tags ty.unqual > 0 ∧
    ∃ (b : BlockId) (bm : BlockMeta) (bs : List MemByte),
      bs.length = sizeofTy tags ty.unqual ∧
      sizeofTy tags ty.unqual ≤ bm.size ∧
      bm.baseAddr % alignofTy tags ty.unqual = 0 ∧
      (!ty.isConst = true → bm.perm = .rw ∧ bm.roRanges = Mem.constFieldRanges tags 0 ty) ∧
      (match v? with
       | none => True
       | some av => ∃ sv, decodeVal ty bs = some sv ∧ toAbsVal sv = some av) ∧
      h = Heaplet.ofGlobalBytes sym b bs bm

theorem c99ValidPtr_dup (p : AbsVal) :
    IProp.entails (c99ValidPtr p) (@IProp.sep Heaplet _ (c99ValidPtr p) (c99ValidPtr p)) := by
  intro h hvp
  rcases hvp with ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, rfl⟩
  have hc : Heaplet.compat (Heaplet.ofBlkMeta b bm) (Heaplet.ofBlkMeta b bm) :=
    ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
     fun _ => .inr (.inr rfl), fun _ => .inl rfl, fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
     ⟨fun _ => ⟨.inl rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl⟩,
      fun _ => ⟨.inl rfl, .inr rfl⟩,
      fun _ => .inl rfl⟩⟩
  exact ⟨Heaplet.ofBlkMeta b bm, Heaplet.ofBlkMeta b bm, hc, (Heaplet.op_ofBlkMeta_self b bm).symm,
    ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, rfl⟩,
    ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, rfl⟩⟩

theorem c99GlobalPointsTo_ptr_cast (tags : TypeEnv) (sym : SymRef) (pt : CTy) (v : AbsVal) (h : Heaplet)
    (hg : c99GlobalPointsTo tags sym (.ptr pt) (some v) h) :
    PureEval.evalCast (.ptr pt) v = some v := by
  rcases hg with ⟨_, _, _, bs, _, _, _, _, ⟨sv, hdec, hto⟩, _⟩
  unfold decodeVal at hdec
  simp only [CTy.unqual] at hdec
  cases hd : Mem.decodePtr bs with
  | none => simp [hd] at hdec
  | some dv =>
    simp only [hd] at hdec
    cases dv with
    | null => cases hdec; cases hto; rfl
    | ptr pb po ps => cases hdec; cases hto; rfl
    | fnPtr sym sig =>
      by_cases hv : pt.unqual.isVoid = true
      · simp [hv] at hdec; cases hdec; cases hto
        have hv' := hv; simp only [CTy.isVoid] at hv'
        simp [PureEval.evalCast, CTy.isVoid, CTy.intKind?, CTy.unqual, hv']
      · simp [hv] at hdec
    | void | bool _ | int _ _ | flt _ | undef | agg _ => simp at hdec

/-! ## 2. Pure Separation-Algebra Repacking Helpers -/

theorem compat_ofStackFuel_left (k : Nat) (h : Heaplet) :
    Heaplet.compat (Heaplet.ofStackFuel k) h :=
  ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
   fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
   ⟨fun _ => ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩,
    fun _ => ⟨.inl rfl, .inl rfl⟩,
    fun _ => .inl rfl⟩⟩

/-- Repack `(StackFuel 1 ∗ (hpost ∗ (hcont ∗ F)))` into `((hcont ∗ (StackFuel 1 ∗ hpost)) ∗ F)`
purely using `SepAlg` laws (independent of `Heaplet`'s fields). -/
theorem repack_call_return {globals : GlobalAddrEnv} {mOut : Mem}
    {hcont hpost F : Heaplet}
    (hc_contF : Heaplet.compat hcont F)
    (hc_post_contF : Heaplet.compat hpost (Heaplet.op hcont F))
    (hholdsPop : Heaplet.Holds globals mOut
      (Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hpost (Heaplet.op hcont F)))) :
    Heaplet.compat (Heaplet.ofStackFuel 1) hpost ∧
    Heaplet.compat hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost) ∧
    Heaplet.compat (Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost)) F ∧
    Heaplet.Holds globals mOut
      (Heaplet.op (Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost)) F) := by
  have hc_f1_post : Heaplet.compat (Heaplet.ofStackFuel 1) hpost := compat_ofStackFuel_left 1 hpost
  have hcFcont := Heaplet.compat_symm _ _ hc_contF
  have hFcont_post : Heaplet.compat (Heaplet.op F hcont) hpost := by
    have := Heaplet.compat_symm _ _ hc_post_contF
    rwa [Heaplet.op_comm F hcont hcFcont]
  have ⟨hc_cont_post, hc_F_contpost⟩ := Heaplet.compat_assoc F hcont hpost hcFcont hFcont_post
  have hc_f1_contpost : Heaplet.compat (Heaplet.ofStackFuel 1) (Heaplet.op hcont hpost) :=
    compat_ofStackFuel_left 1 _
  have hcomb1 : Heaplet.compat hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost) := by
    have h1 := Heaplet.compat_symm _ _ hc_f1_contpost
    have ⟨hpost_f1, hc_cont_postf1⟩ := Heaplet.compat_assoc hcont hpost (Heaplet.ofStackFuel 1) hc_cont_post h1
    rwa [Heaplet.op_comm hpost (Heaplet.ofStackFuel 1) hpost_f1] at hc_cont_postf1
  have heq_inner : Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost) =
      Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hcont hpost) := by
    have h1 := Heaplet.compat_symm _ _ hc_f1_contpost
    rw [Heaplet.op_comm (Heaplet.ofStackFuel 1) hpost hc_f1_post,
        ← Heaplet.op_assoc hcont hpost (Heaplet.ofStackFuel 1) hc_cont_post h1,
        Heaplet.op_comm (Heaplet.op hcont hpost) (Heaplet.ofStackFuel 1) h1]
  have hc_new_F : Heaplet.compat (Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost)) F := by
    rw [heq_inner]
    have h3 : Heaplet.compat (Heaplet.op F (Heaplet.op hcont hpost)) (Heaplet.ofStackFuel 1) :=
      Heaplet.compat_symm _ _ (compat_ofStackFuel_left 1 _)
    have ⟨hcp_f1, hF_cpf1⟩ := Heaplet.compat_assoc F (Heaplet.op hcont hpost) (Heaplet.ofStackFuel 1) hc_F_contpost h3
    have h4 := Heaplet.compat_symm _ _ hF_cpf1
    rwa [Heaplet.op_comm (Heaplet.op hcont hpost) (Heaplet.ofStackFuel 1) hcp_f1] at h4
  have hholdsRet : Heaplet.Holds globals mOut
      (Heaplet.op (Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost)) F) := by
    have heq : Heaplet.op (Heaplet.op hcont (Heaplet.op (Heaplet.ofStackFuel 1) hpost)) F =
        Heaplet.op (Heaplet.ofStackFuel 1) (Heaplet.op hpost (Heaplet.op hcont F)) := by
      rw [heq_inner]
      have hcontpost_F := Heaplet.compat_symm _ _ hc_F_contpost
      rw [Heaplet.op_assoc (Heaplet.ofStackFuel 1) (Heaplet.op hcont hpost) F hc_f1_contpost (by rwa [← heq_inner])]
      congr 1
      have ⟨hc_postF, hc_cont_postF⟩ := Heaplet.compat_assoc hcont hpost F hc_cont_post hcontpost_F
      rw [Heaplet.op_assoc hcont hpost F hc_cont_post hcontpost_F,
          Heaplet.op_comm hcont (Heaplet.op hpost F) hc_cont_postF,
          Heaplet.op_assoc hpost F hcont hc_postF (Heaplet.compat_symm _ _ hc_cont_postF),
          Heaplet.op_comm F hcont hcFcont]
    rwa [heq]
  exact ⟨hc_f1_post, hcomb1, hc_new_F, hholdsRet⟩

/-! ## 3. Alignment, Codec, `readTyped`, `writeTyped`, and `fieldAddr` Soundness -/

theorem alignofTy_pos (tags : TypeEnv) : ∀ t : CTy, 0 < alignofTy tags t
  | .void => by simp [alignofTy]
  | .bool => by simp [alignofTy]
  | .int k => by cases k <;> simp [alignofTy, IntKind.bytes, IntKind.bits]
  | .flt k => by cases k <;> simp [alignofTy, FloatKind.bytes]
  | .ptr _ => by simp [alignofTy]
  | .fnPtr _ _ _ => by simp [alignofTy]
  | .array elem _ => alignofTy_pos tags elem
  | .structTy tag => by
    simp only [alignofTy]
    cases lookupRecord? tags tag
    · simp
    · exact Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _)
  | .unionTy tag => by
    simp only [alignofTy]
    cases lookupRecord? tags tag
    · simp
    · exact Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _)
  | .const_ t => alignofTy_pos tags t

private theorem unqual_ne_const : ∀ (t : CTy) (inner : CTy), t.unqual ≠ .const_ inner
  | .const_ t, inner => unqual_ne_const t inner
  | .void, _ => fun h => by cases h
  | .bool, _ => fun h => by cases h
  | .int _, _ => fun h => by cases h
  | .flt _, _ => fun h => by cases h
  | .ptr _, _ => fun h => by cases h
  | .fnPtr _ _ _, _ => fun h => by cases h
  | .array _ _, _ => fun h => by cases h
  | .structTy _, _ => fun h => by cases h
  | .unionTy _, _ => fun h => by cases h

/-- A non-aggregate value that has an abstract value, cast to a sized type, has a scalar encoding. -/
theorem evalCast_encodeVal (tags : TypeEnv) {ty : CTy} {sv sv' : Val} {av' : AbsVal}
    (hsz : sizeofTy tags ty.unqual > 0)
    (hto' : toAbsVal sv' = some av')
    (hnotAgg : ∀ bs, av' ≠ .agg bs)
    (hc : Eval.evalCast ty sv = some sv') :
    ∃ bs, encodeVal ty sv' = some bs := by
  unfold Eval.evalCast at hc
  cases hu : ty.unqual with
  | void =>
    rw [hu] at hsz; simp [sizeofTy] at hsz
  | int k =>
    simp only [hu, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hc
    cases sv with
    | int k' bv =>
      simp only [Option.some.injEq] at hc; subst hc
      exact ⟨_, by simp [encodeVal, hu, Eval.ofIntCast]; rfl⟩
    | bool b =>
      simp only [Option.some.injEq] at hc; subst hc
      exact ⟨_, by simp [encodeVal, hu, Eval.ofIntCast]; rfl⟩
    | flt f =>
      simp only [bind, Option.bind, guard, pure, Pure.pure] at hc
      cases ht : f.truncToInt? with
      | none => simp [ht] at hc
      | some iv =>
        simp only [ht] at hc
        by_cases hr : k.inRange iv = true
        · simp only [hr, ↓reduceIte, Option.some.injEq] at hc; subst hc
          exact ⟨_, by simp [encodeVal, hu, Eval.ofIntCast]; rfl⟩
        · simp [hr] at hc
    | null =>
      simp only [Option.some.injEq] at hc; subst hc
      exact ⟨_, by simp [encodeVal, hu]; rfl⟩
    | void | ptr _ _ _ | fnPtr _ _ | undef | agg _ => simp at hc
  | bool =>
    simp only [hu, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hc
    cases ht : Eval.isTruthy sv with
    | none => simp [ht] at hc
    | some b =>
      simp only [ht, Option.map_some, Option.some.injEq] at hc
      subst hc
      exact ⟨[.byte (if b then 1 else 0)], by simp [encodeVal, hu]⟩
  | flt fk =>
    simp only [hu, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hc
    cases sv with
    | flt f =>
      simp only [Option.some.injEq] at hc; subst hc
      by_cases hfk : f.kind = fk
      · simp only [hfk, beq_self_eq_true, ↓reduceIte]
        cases f with | mk fk' bits =>
          simp only at hfk; subst hfk
          cases fk'
          · exact ⟨Mem.encodeInt .u32 (BitVec.ofNat 32 bits.toNat), by simp [encodeVal, hu]⟩
          · exact ⟨Mem.encodeInt .u64 (BitVec.ofNat 64 bits.toNat), by simp [encodeVal, hu]⟩
      · have hbf : (f.kind == fk) = false := beq_false_of_ne hfk
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        cases fk
        · exact ⟨_, by simp [encodeVal, hu, FloatVal.ofFloat]; rfl⟩
        · exact ⟨_, by simp [encodeVal, hu, FloatVal.ofFloat]; rfl⟩
    | int k1 bv =>
      simp only [Option.some.injEq] at hc; subst hc
      cases fk
      · exact ⟨_, by simp [encodeVal, hu, FloatVal.ofInt]; rfl⟩
      · exact ⟨_, by simp [encodeVal, hu, FloatVal.ofInt]; rfl⟩
    | bool b =>
      simp only [Option.some.injEq] at hc; subst hc
      cases fk
      · exact ⟨_, by simp [encodeVal, hu, FloatVal.ofInt]; rfl⟩
      · exact ⟨_, by simp [encodeVal, hu, FloatVal.ofInt]; rfl⟩
    | void | ptr _ _ _ | fnPtr _ _ | null | undef | agg _ =>
      simp at hc
  | ptr elem =>
    simp only [hu, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hc
    cases sv with
    | null => cases hc; exact ⟨Mem.encodeNull, by simp [encodeVal, hu]⟩
    | ptr pb po ps => cases hc; exact ⟨Mem.encodePtr pb po ps, by simp [encodeVal, hu]⟩
    | int _ bv =>
      dsimp only at hc
      split at hc
      · cases hc; exact ⟨Mem.encodeNull, by simp [encodeVal, hu]⟩
      · cases hc
    | fnPtr sym sig =>
      by_cases hv : elem.unqual.isVoid = true
      · have hv' := hv; simp only [CTy.isVoid] at hv'
        simp only [hv', ↓reduceIte] at hc; cases hc
        exact ⟨Mem.encodeFnPtr sym sig, by simp [encodeVal, hu, hv]⟩
      · have hv' := hv; simp only [CTy.isVoid] at hv'
        simp only [hv'] at hc; cases hc
    | void | bool _ | flt _ | undef | agg _ => simp at hc
  | fnPtr r ps va =>
    have hnv : (CTy.fnPtr r ps va).isVoid = false := rfl
    simp only [hu, hnv, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hc
    cases sv with
    | null => cases hc; exact ⟨Mem.encodeNull, by simp [encodeVal, hu]⟩
    | int _ bv =>
      dsimp only at hc
      by_cases h0 : (bv.toNat == 0) = true
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hc
        cases hc; exact ⟨Mem.encodeNull, by simp [encodeVal, hu]⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases hsig : (r.isVoid && ps == [.int .i32] && !va) = true
        · simp only [hsig, ↓reduceIte] at hc
          by_cases h1 : (bv.toNat == 1) = true
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hc
            cases hc
            exact ⟨Mem.encodeFnPtr ⟨some "__posix__", "SIG_IGN"⟩ (.fnPtr r ps va),
              by simp [encodeVal, hu, CTy.unqual]⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
            by_cases hm1 : (bv.toInt == -1) = true
            · simp only [hm1, ↓reduceIte, Option.some.injEq] at hc
              cases hc
              exact ⟨Mem.encodeFnPtr ⟨some "__posix__", "SIG_ERR"⟩ (.fnPtr r ps va),
                by simp [encodeVal, hu, CTy.unqual]⟩
            · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
        · simp only [hsig, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
    | fnPtr sym sig =>
      dsimp only at hc
      split at hc
      · rename_i hsig; cases hc
        exact ⟨Mem.encodeFnPtr sym sig, by simp [encodeVal, hu, hsig]⟩
      · cases hc
        exact ⟨Mem.encodeFnPtr sym (.fnPtr r ps va), by simp [encodeVal, hu, CTy.unqual]⟩
    | void | bool _ | flt _ | ptr _ _ _ | undef | agg _ => simp at hc
  | array _ _ =>
    simp [hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc
  | structTy _ | unionTy _ =>
    cases sv with
    | agg raw =>
      simp only [hu, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hc
      subst hc
      simp only [toAbsVal, Option.some.injEq] at hto'
      exact absurd hto'.symm (hnotAgg _)
    | _ => simp [hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc
  | const_ inner =>
    exact False.elim (unqual_ne_const ty inner hu)

theorem readTyped_of_decode {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {sub : SubObj}
    {ty : CTy} {blk : Block} {bs : List MemByte} {sv : Val}
    (hblk : m.blocks b = some blk)
    (hsz : sizeofTy tags ty.unqual > 0)
    (hal : Mem.isAligned blk off (alignofTy tags ty.unqual) = true)
    (hrd : m.readBytes b off sub (sizeofTy tags ty.unqual) = some bs)
    (hdec : decodeVal ty bs = some sv) :
    m.readTyped tags b off sub ty = some sv := by
  unfold Mem.readTyped
  have hg : (decide (sizeofTy tags ty.unqual > 0) && Mem.isAligned blk off (alignofTy tags ty.unqual)) = true := by
    simp [hsz, hal]
  simp only [hblk, bind, Option.bind, guard, pure, Pure.pure, hg, ↓reduceIte, hrd]
  unfold decodeVal at hdec
  cases hu : ty.unqual <;> simp only [hu] at hdec ⊢
  · exact hdec
  · exact hdec
  · exact hdec
  · cases ‹FloatKind› <;> exact hdec
  · cases hd : Mem.decodePtr bs with
    | none => simp [hd] at hdec ⊢
    | some dv =>
      simp only [hd] at hdec ⊢
      cases dv <;> exact hdec
  · cases hd : Mem.decodePtr bs with
    | none => simp [hd] at hdec ⊢
    | some dv =>
      simp only [hd] at hdec ⊢
      cases dv <;> exact hdec
  · exact hdec
  · cases hdec
  · cases hdec
  · exact hdec

theorem writeTyped_of_encode {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {sub : SubObj}
    {ty : CTy} {blk : Block} {sv : Val} {bs : List MemByte}
    (hnc : !ty.isConst = true)
    (hblk : m.blocks b = some blk)
    (hal : Mem.isAligned blk off (alignofTy tags ty.unqual) = true)
    (henc : encodeVal ty sv = some bs)
    (hwr : m.writeBytes b off sub bs = some m') :
    m.writeTyped tags b off sub ty sv = some m' := by
  have hlen : (bs.length == sizeofTy tags ty.unqual) = true := by
    rw [encodeVal_length tags henc]; exact beq_self_eq_true _
  have hmem : Mem.encodeVal ty sv = some bs := by
    unfold Mem.encodeVal
    unfold encodeVal at henc
    cases hu : ty.unqual <;> cases sv <;> simp only [hu] at henc ⊢
    all_goals try cases henc
    case bool.bool => rfl
    case ptr.fnPtr => rw [henc]
    case int.int k k' bv => exact henc
    case flt.flt fk f =>
      cases f with
      | mk fk' bits => cases fk <;> cases fk' <;> first | exact henc | cases henc
    case ptr.ptr => rfl
    case ptr.null => rfl
    case fnPtr.null => rfl
    case fnPtr.fnPtr r ps va sym sig => exact henc
  unfold Mem.writeTyped
  have hnc' : ty.isConst = false := by cases hc : ty.isConst <;> simp [hc] at hnc ⊢
  simp only [bind, Option.bind, guard, pure, Pure.pure, hnc', Bool.not_false, hblk, hal, ↓reduceIte, hmem, hlen]
  exact hwr

private theorem sizeofTy_unqual_eq (tags : TypeEnv) : ∀ ty : CTy, sizeofTy tags ty.unqual = sizeofTy tags ty
  | .const_ t => sizeofTy_unqual_eq tags t
  | .void | .bool | .int _ | .flt _ | .ptr _ | .fnPtr _ _ _ | .array _ _ | .structTy _ | .unionTy _ => rfl

theorem evalFieldAddr_sound {prog : Program} {locals : LocalEnv}
    {addrLocals : LocalAddrEnv} {globals : GlobalAddrEnv} {m : Mem}
    {env : AbsEnv} {base : Expr} {tag fld : String} {b : BlockId} {off : Int} {lo hi : Nat}
    {fl : FieldLayout} {blk : Block}
    (hag : EnvAgree env locals)
    (hbase : PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hfl : fieldLayout? prog.tags tag fld = some fl)
    (hbit : fl.bitOffset? = none)
    (hflPos : 0 < sizeofTy prog.tags fl.ty)
    (hblk : m.blocks b = some blk)
    (hoff : 0 ≤ off)
    (hlo : lo ≤ off.toNat + fl.offset)
    (hhi : off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi)
    (hhiSz : hi ≤ blk.size) :
    ∃ fSub : SubObj,
      Eval.evalExpr prog locals addrLocals globals m (.fieldAddr base tag fld) =
        some (.ptr b (Int64.ofInt (off.toNat + fl.offset)) fSub) ∧
      fSub.lo = off.toNat + fl.offset ∧
      off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ fSub.hi ∧
      fSub.hi ≤ hi := by
  obtain ⟨svBase, hseBase, htoBase⟩ := pureEval_sound (prog := prog)
    (addrLocals := addrLocals) (globals := globals) (m := m) hag hbase
  cases svBase with
  | ptr b' so ssub =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at htoBase
    rcases htoBase with ⟨rfl, rfl, rfl, rfl⟩
    have hle : so.toInt.toNat + fl.offset ≤ ssub.hi := by omega
    have hltSub : so.toInt.toNat < ssub.hi := by omega
    have hg1 : (decide (ssub.lo ≤ so.toInt.toNat + fl.offset) &&
        decide (ssub.hi ≤ blk.size)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlo, hhiSz⟩
    unfold Eval.evalExpr
    simp only [hseBase, hblk, hfl, hbit, Option.isNone_none, bind, Option.bind, guard, pure, Pure.pure,
      hoff, hltSub, decide_true, Bool.and_self, ↓reduceIte, Int.natCast_add]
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
          exact ⟨⟨⟨hlo, hhi⟩, Nat.le_refl _⟩, hhiSz⟩
        refine ⟨⟨so.toInt.toNat + fl.offset, so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty,
          Nat.le_add_right _ _⟩, ?_, rfl, Nat.le_refl _, hhi⟩
        simp only [hg2, ↓reduceIte]
      · simp only [hrec]
        by_cases hu : r.isUnion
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
            exact ⟨⟨⟨hlo, hspanHi⟩, Nat.add_le_add_left hspanLo _⟩, hhiSz⟩
          refine ⟨⟨so.toInt.toNat + fl.offset, so.toInt.toNat + fl.offset + span,
            Nat.le_add_right _ _⟩, ?_, rfl, Nat.add_le_add_left hspanLo _, hspanHi⟩
          dsimp only [span] at hg2 ⊢
          simp only [hg2, ↓reduceIte]
        · simp only [ite_eq_right hu]
          have hg2 : (decide (ssub.lo ≤ so.toInt.toNat + fl.offset) &&
              decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ ssub.hi) &&
              decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤
                so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty) &&
              decide (ssub.hi ≤ blk.size)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hlo, hhi⟩, Nat.le_refl _⟩, hhiSz⟩
          refine ⟨⟨so.toInt.toNat + fl.offset, so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty,
            Nat.le_add_right _ _⟩, ?_, rfl, Nat.le_refl _, hhi⟩
          simp only [hg2, ↓reduceIte]
  | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ =>
    simp [toAbsVal] at htoBase

theorem constFieldRanges_of_encodeVal (tags : TypeEnv) {ty : CTy} {v : Val} {bs : List MemByte}
    (hnc : !ty.isConst = true) (henc : encodeVal ty v = some bs) :
    Mem.constFieldRanges tags 0 ty = [] := by
  cases ty with
  | const_ _ => simp [CTy.isConst] at hnc
  | void | bool | int _ | flt _ | ptr _ | fnPtr _ _ _ => rfl
  | array _ _ | structTy _ | unionTy _ => simp [encodeVal, CTy.unqual] at henc

theorem isAligned_of_nat {blk : Block} {off al : Nat}
    (hoffLt : off < 2 ^ 63) (halPos : 0 < al)
    (hmod : (blk.baseAddr + off) % al = 0) :
    Mem.isAligned blk (Int64.ofInt off) al = true := by
  have hoffToInt : (Int64.ofInt (off : Int)).toInt = (off : Int) := by
    have h1 : (Int64.ofInt (off : Int)).toInt = (BitVec.ofInt 64 (off : Int)).toInt := rfl
    rw [h1, BitVec.toInt_ofInt]
    change Int.bmod (off : Int) (2 ^ 64 : Nat) = (off : Int)
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  simp only [Mem.isAligned, hoffToInt, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  exact ⟨⟨by omega, halPos⟩, hmod⟩

theorem isAligned_zero {blk : Block} {al : Nat}
    (halPos : 0 < al) (hmod : blk.baseAddr % al = 0) :
    Mem.isAligned blk 0 al = true := by
  have hz : (0 : Int64).toInt = 0 := rfl
  simp only [Mem.isAligned, hz, Int.toNat_zero, Nat.add_zero, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨by omega, halPos⟩, hmod⟩

theorem val_not_f32_of_abs {sv : Val} {av : AbsVal}
    (hto : toAbsVal sv = some av)
    (habs : ∀ bits, av ≠ .flt .f32 bits) :
    ∀ bits, sv ≠ .flt ⟨.f32, bits⟩ := by
  intro bits heq
  subst heq
  simp only [toAbsVal, Option.some.injEq] at hto
  exact habs bits hto.symm

/-! ## 6. Initial Program + C99 `<stdio.h>` Globals Resource (`c99InitialGlobals`) -/

private theorem sizeofTy_unqual (tags : TypeEnv) : ∀ ty : CTy, sizeofTy tags ty.unqual = sizeofTy tags ty
  | .const_ t => sizeofTy_unqual tags t
  | .void | .bool | .int _ | .flt _ | .ptr _ | .fnPtr _ _ _ | .array _ _ | .structTy _ | .unionTy _ => rfl

private theorem alignofTy_unqual (tags : TypeEnv) : ∀ ty : CTy, alignofTy tags ty.unqual = alignofTy tags ty
  | .const_ t => alignofTy_unqual tags t
  | .void | .bool | .int _ | .flt _ | .ptr _ | .fnPtr _ _ _ | .array _ _ | .structTy _ | .unionTy _ => rfl

private def isPtrUnqual : CTy → Bool
  | .ptr _ => true
  | _ => false

private theorem isPtrUnqual_iff {ty : CTy} : isPtrUnqual ty = true ↔ ∃ pt, ty = .ptr pt := by
  cases ty <;> simp [isPtrUnqual]

/-- Resource for a single initialized global `g` in `Core.allInitGlobals prog`. -/
def c99InitGlobalEntry (tags : TypeEnv) (g : GlobalDef) : IProp Heaplet :=
  if sizeofTy tags g.ty.unqual > 0 ∧ (!g.ty.isConst = true → g.isConst = false) then
    if g.initBytes?.isNone && g.init?.isNone && isPtrUnqual g.ty.unqual then
      fun h => ∃ v, c99GlobalPointsTo tags g.sym g.ty (some v) h
    else
      c99GlobalPointsTo tags g.sym g.ty none
  else fun h => h = Heaplet.empty

def c99InitGlobalsList (tags : TypeEnv) : List GlobalDef → IProp Heaplet
  | [] => fun h => h = Heaplet.empty
  | g :: gs =>
    @IProp.sep Heaplet _ (c99InitGlobalEntry tags g) (c99InitGlobalsList tags gs)

def c99InitialGlobals (prog : Program) : IProp Heaplet :=
  c99InitGlobalsList prog.tags (Core.allInitGlobals prog)

private theorem c99InitGlobalsList_extract (tags : TypeEnv) :
    ∀ (all : List GlobalDef) (g : GlobalDef), g ∈ all →
      IProp.entails (c99InitGlobalsList tags all)
        (@IProp.sep Heaplet _ (c99InitGlobalEntry tags g) (c99InitGlobalsList tags (all.erase g)))
  | [], _, hmem => by cases hmem
  | x :: xs, g, hmem => by
    intro h ⟨h1, h2, hc, heq, hx, hxs⟩
    by_cases hxg : (x == g) = true
    · have heqXg : x = g := eq_of_beq hxg
      subst heqXg
      simp only [List.erase_cons_head]
      exact ⟨h1, h2, hc, heq, hx, hxs⟩
    · have hne : x ≠ g := fun h' => hxg (by simp [h'])
      have hmem' : g ∈ xs := by
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left (Ne.symm hne)
      rw [List.erase_cons_tail (by simpa using hxg)]
      obtain ⟨hg, hrest, hcgr, heq2, hge, hre⟩ := c99InitGlobalsList_extract tags xs g hmem' h2 hxs
      change Heaplet.compat h1 h2 at hc
      change Heaplet.compat hg hrest at hcgr
      change h2 = Heaplet.op hg hrest at heq2
      have hcomm1 : Heaplet.compat (Heaplet.op hg hrest) h1 := by
        rw [← heq2]; exact Heaplet.compat_symm _ _ hc
      have ⟨hc_r1, hc_g_r1⟩ := Heaplet.compat_assoc hg hrest h1 hcgr hcomm1
      have hc_1r := Heaplet.compat_symm _ _ hc_r1
      have hc_g_1r : Heaplet.compat hg (Heaplet.op h1 hrest) := by
        rwa [Heaplet.op_comm hrest h1 hc_r1] at hc_g_r1
      refine ⟨hg, Heaplet.op h1 hrest, hc_g_1r, ?_, hge, ⟨h1, hrest, hc_1r, rfl, hx, hre⟩⟩
      change h = Heaplet.op hg (Heaplet.op h1 hrest)
      rw [heq, heq2]
      change Heaplet.op h1 (Heaplet.op hg hrest) = Heaplet.op hg (Heaplet.op h1 hrest)
      rw [Heaplet.op_comm h1 (Heaplet.op hg hrest) (by rwa [← heq2]),
          Heaplet.op_assoc hg hrest h1 hcgr hcomm1,
          Heaplet.op_comm hrest h1 hc_r1]

private theorem mem_erase_of_ne_sym {all : List GlobalDef} {g g' : GlobalDef}
    (hmem : g' ∈ all) (hne : g'.sym ≠ g.sym) : g' ∈ all.erase g := by
  induction all with
  | nil => cases hmem
  | cons x xs ih =>
    by_cases hxg : (x == g) = true
    · have hxEq : x = g := eq_of_beq hxg
      subst hxEq
      simp only [List.erase_cons_head]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact False.elim (hne rfl)
      · exact hmem'
    · rw [List.erase_cons_tail (by simpa using hxg)]
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with rfl | hmem'
      · exact .inl rfl
      · exact .inr (ih hmem')

private theorem ite_of_pos {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_of_neg {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem c99InitGlobalEntry_to_slot (tags : TypeEnv) {g : GlobalDef} {sym : SymRef}
    {ty : CTy} {needVal : Bool}
    (hsz : sizeofTy tags ty.unqual > 0) (hsym : g.sym = sym) (hty : g.ty = ty)
    (hnc : !ty.isConst = true → g.isConst = false)
    (hneed : needVal = true → g.initBytes? = none ∧ g.init? = none ∧ (∃ pt, ty.unqual = .ptr pt)) :
    IProp.entails (c99InitGlobalEntry tags g)
      (if needVal then (fun h => ∃ v, c99GlobalPointsTo tags sym ty (some v) h)
       else c99GlobalPointsTo tags sym ty none) := by
  intro h hg
  subst hsym hty
  have hcond : sizeofTy tags g.ty.unqual > 0 ∧ (!g.ty.isConst = true → g.isConst = false) := ⟨hsz, hnc⟩
  rw [c99InitGlobalEntry, ite_of_pos hcond] at hg
  cases needVal with
  | true =>
    rcases hneed rfl with ⟨hinit, hinitE, pt, hpt⟩
    have hptrB : (g.initBytes?.isNone && g.init?.isNone && isPtrUnqual g.ty.unqual) = true := by
      simp [hinit, hinitE, isPtrUnqual_iff, hpt]
    rw [ite_of_pos hptrB] at hg
    simpa using hg
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hptrB : (g.initBytes?.isNone && g.init?.isNone && isPtrUnqual g.ty.unqual) = true
    · rw [ite_of_pos hptrB] at hg
      rcases hg with ⟨v, hv⟩
      rcases hv with ⟨h1, b, bm, bs, h2, h3, h4, h5, _, h7⟩
      exact ⟨h1, b, bm, bs, h2, h3, h4, h5, trivial, h7⟩
    · rw [ite_of_neg hptrB] at hg
      exact hg

private theorem c99InitGlobalsList_split_go (tags : TypeEnv) :
    ∀ (gs : List (SymRef × CTy × Bool)) (all : List GlobalDef),
      (gs.map (·.1)).Nodup →
      (∀ sym ty needVal, (sym, ty, needVal) ∈ gs →
        sizeofTy tags ty.unqual > 0 ∧
        ∃ g ∈ all, g.sym = sym ∧ g.ty = ty ∧ (!ty.isConst = true → g.isConst = false) ∧
          (needVal = true → g.initBytes? = none ∧ g.init? = none ∧ (∃ pt, ty.unqual = .ptr pt))) →
      IProp.entails (c99InitGlobalsList tags all)
        (@IProp.sep Heaplet _
          (gs.foldr (fun (sym, ty, needVal) acc =>
            @IProp.sep Heaplet _
              (if needVal then (fun h => ∃ v, c99GlobalPointsTo tags sym ty (some v) h)
               else c99GlobalPointsTo tags sym ty none)
              acc) (@IProp.emp Heaplet _))
          (fun _ => True))
  | [], _, _, _ => fun h _ =>
    ⟨Heaplet.empty, h, Heaplet.compat_emp_left h, (Heaplet.op_emp_left h).symm, rfl, trivial⟩
  | (sym, ty, needVal) :: rest, all, hnodup, hall => by
    intro h hlist
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodupRest⟩
    obtain ⟨hsz, g, hgMem, hgSym, hgTy, hgNc, hgNeed⟩ := hall sym ty needVal (List.mem_cons_self ..)
    obtain ⟨hgH, hremH, hc1, heq1, hgEnt, hremEnt⟩ := c99InitGlobalsList_extract tags all g hgMem h hlist
    have hslot := c99InitGlobalEntry_to_slot tags hsz hgSym hgTy hgNc hgNeed hgH hgEnt
    have hallRest : ∀ sym' ty' nv', (sym', ty', nv') ∈ rest →
        sizeofTy tags ty'.unqual > 0 ∧
        ∃ g' ∈ all.erase g, g'.sym = sym' ∧ g'.ty = ty' ∧ (!ty'.isConst = true → g'.isConst = false) ∧
          (nv' = true → g'.initBytes? = none ∧ g'.init? = none ∧ (∃ pt, ty'.unqual = .ptr pt)) := by
      intro sym' ty' nv' hm'
      obtain ⟨hsz', g', hg'Mem, hg'Sym, hg'Ty, hg'Nc, hg'Need⟩ := hall sym' ty' nv' (List.mem_cons_of_mem _ hm')
      have hneSym : g'.sym ≠ g.sym := by
        intro heq
        apply hnotmem
        rw [← hgSym, ← heq, hg'Sym]
        exact List.mem_map.mpr ⟨(sym', ty', nv'), hm', rfl⟩
      exact ⟨hsz', g', mem_erase_of_ne_sym hg'Mem hneSym, hg'Sym, hg'Ty, hg'Nc, hg'Need⟩
    obtain ⟨hfold, htr, hc2, heq2, hfoldP, _⟩ :=
      c99InitGlobalsList_split_go tags rest (all.erase g) hnodupRest hallRest hremH hremEnt
    change Heaplet.compat hgH hremH at hc1
    change Heaplet.compat hfold htr at hc2
    change hremH = Heaplet.op hfold htr at heq2
    have hc_g_ft : Heaplet.compat hgH (Heaplet.op hfold htr) := by rwa [← heq2]
    have hc_ft_g : Heaplet.compat (Heaplet.op hfold htr) hgH := Heaplet.compat_symm _ _ hc_g_ft
    have hcomm : Heaplet.compat (Heaplet.op htr hfold) hgH := by
      rwa [Heaplet.op_comm hfold htr hc2] at hc_ft_g
    have ⟨hc_f_g, hc_tr_fg⟩ := Heaplet.compat_assoc htr hfold hgH (Heaplet.compat_symm _ _ hc2) hcomm
    have hc_g_f : Heaplet.compat hgH hfold := Heaplet.compat_symm _ _ hc_f_g
    have hc_gf_tr : Heaplet.compat (Heaplet.op hgH hfold) htr := by
      rw [Heaplet.op_comm hgH hfold hc_g_f]
      exact Heaplet.compat_symm _ _ hc_tr_fg
    refine ⟨Heaplet.op hgH hfold, htr, hc_gf_tr, ?_, ⟨hgH, hfold, hc_g_f, rfl, hslot, hfoldP⟩, trivial⟩
    change h = Heaplet.op (Heaplet.op hgH hfold) htr
    rw [heq1, heq2]
    change Heaplet.op hgH (Heaplet.op hfold htr) = Heaplet.op (Heaplet.op hgH hfold) htr
    exact (Heaplet.op_assoc hgH hfold htr hc_g_f hc_gf_tr).symm

theorem c99InitialGlobals_split (prog : Program) (gs : List (SymRef × CTy × Bool))
    (hnodup : (gs.map (·.1)).Nodup)
    (hall : ∀ sym ty needVal, (sym, ty, needVal) ∈ gs →
      sizeofTy prog.tags ty.unqual > 0 ∧
      ∃ g ∈ Core.allInitGlobals prog,
        g.sym = sym ∧ g.ty = ty ∧ (!ty.isConst = true → g.isConst = false) ∧
        (needVal = true → g.initBytes? = none ∧ g.init? = none ∧ (∃ pt, ty.unqual = .ptr pt))) :
    IProp.entails (c99InitialGlobals prog)
      (@IProp.sep Heaplet _
        (gs.foldr (fun (sym, ty, needVal) acc =>
          @IProp.sep Heaplet _
            (if needVal then (fun h => ∃ v, c99GlobalPointsTo prog.tags sym ty (some v) h)
             else c99GlobalPointsTo prog.tags sym ty none)
            acc) (@IProp.emp Heaplet _))
        (fun _ => True)) :=
  c99InitGlobalsList_split_go prog.tags gs (Core.allInitGlobals prog) hnodup hall

private theorem readTyped_ptr_inv {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {ty pt : CTy} {v : Val}
    (hblk : m.blocks b = some blk) (hu : ty.unqual = .ptr pt)
    (hread : m.readTyped tags b 0 (Mem.fullSubObj blk) ty = some v)
    (hv : v = .null ∨ ∃ pb po ps, v = .ptr pb po ps) :
    ∃ rawBs av,
      rawBs.length = sizeofTy tags ty.unqual ∧
      (∀ i (hi : i < rawBs.length), rawBs[i]'hi = blk.bytes i) ∧
      decodeVal ty rawBs = some v ∧
      toAbsVal v = some av := by
  have hread' := hread
  unfold Mem.readTyped at hread'
  simp only [hblk, hu, bind, Option.bind, guard, pure, Pure.pure] at hread'
  by_cases hg : (decide (sizeofTy tags (.ptr pt) > 0) && Mem.isAligned blk 0 (alignofTy tags (.ptr pt))) = true
  · simp only [hg, ↓reduceIte] at hread'
    cases hrb : m.readBytes b 0 (Mem.fullSubObj blk) (sizeofTy tags (.ptr pt)) with
    | none => simp [hrb] at hread'
    | some rawBs =>
      simp only [hrb] at hread'
      cases hdec : Mem.decodePtr rawBs with
      | none => simp [hdec] at hread'
      | some dv =>
        simp only [hdec] at hread'
        have hdvEq : dv = v := by
          cases dv <;> simp at hread'
          · exact hread'
          · exact hread'
          · exact hread'.2
        subst hdvEq
        have hsz : sizeofTy tags (.ptr pt) = 8 := rfl
        have hrb' := hrb
        unfold Mem.readBytes at hrb'
        simp only [hblk, bind, Option.bind, guard, pure, Pure.pure] at hrb'
        by_cases hsub : Mem.inSubBounds blk (Mem.fullSubObj blk) 0 (sizeofTy tags (.ptr pt)) = true
        · simp only [hsub, ↓reduceIte, Option.some.injEq] at hrb'
          have hrawEq : rawBs = (List.range 8).map fun i => blk.bytes i := by
            have hz : (0 : Int64).toInt = 0 := rfl
            simpa [hsz, hz] using hrb'.symm
          have hlen : rawBs.length = sizeofTy tags ty.unqual := by
            rw [hrawEq, hu, hsz]; simp
          have hget : ∀ i (hi : i < rawBs.length), rawBs[i]'hi = blk.bytes i := by
            intro i hi
            simp [hrawEq]
          have hdecVal : decodeVal ty rawBs = some dv := by
            unfold decodeVal
            rw [hu, hdec]
            rcases hv with rfl | ⟨pb, po, ps, rfl⟩ <;> rfl
          obtain ⟨av, hav⟩ : ∃ av, toAbsVal dv = some av := by
            rcases hv with rfl | ⟨pb, po, ps, rfl⟩
            · exact ⟨.null, rfl⟩
            · exact ⟨.ptr pb po.toInt ps.lo ps.hi, rfl⟩
          exact ⟨rawBs, av, hlen, hget, hdecVal, hav⟩
        · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hrb'; cases hrb'
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hread'; cases hread'

private theorem build_one_global {prog : Program} {globals : GlobalAddrEnv} {m : Mem}
    {g : GlobalDef} {b : BlockId} {isStdio : Bool}
    (hobj : Eval.GlobalObjOk prog globals m g b isStdio) :
    ∃ h, c99InitGlobalEntry prog.tags g h ∧
      h.stackFuel = 0 ∧
      (∀ bid i byte, h.bytes (bid, i) = some byte →
        bid = b ∧ ∃ blk, m.blocks b = some blk ∧ blk.domain = .global ∧ i < blk.size ∧ blk.bytes i = byte) ∧
      (∀ bid, h.tokens bid = none) ∧
      (∀ bid, h.roStrs bid = none) ∧
      (∀ bid bm, h.blkMeta bid = some bm →
        bid = b ∧ ∃ blk, m.blocks b = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
          blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges) ∧
      (∀ sym bid, h.globAddrs sym = some bid → sym = g.sym ∧ bid = b ∧ ∃ gty, globals[sym]? = some (b, gty)) ∧
      (∀ k, h.roBytes k = none) ∧
      (∀ bid, h.allocBlk bid = none) ∧
      (∀ bid, h.blkInfo bid = none) := by
  let tags := prog.tags
  rcases hobj with ⟨hgl, blk, hblk, hdom, hperm, hroRanges, hszEq, halEq, hbaseMod, hvalOk⟩
  by_cases hcond : sizeofTy tags g.ty.unqual > 0 ∧ (!g.ty.isConst = true → g.isConst = false)
  · rcases hcond with ⟨hszPos, hnc⟩
    let sz := sizeofTy tags g.ty.unqual
    let bm : BlockMeta := ⟨blk.size, blk.align, blk.perm, blk.baseAddr, blk.roRanges⟩
    have hszBlk : sz ≤ blk.size := by
      have h1 := sizeofTy_unqual prog.tags g.ty
      dsimp only [sz, tags] at *; omega
    have hszLe : sz ≤ bm.size := hszBlk
    have halMod : bm.baseAddr % alignofTy tags g.ty.unqual = 0 := by
      have h1 := alignofTy_unqual prog.tags g.ty
      have hpos := alignofTy_pos prog.tags g.ty.unqual
      have heq : blk.align = alignofTy prog.tags g.ty.unqual := by omega
      dsimp only [bm, tags]; rwa [← heq]
    have hpermRw : (!g.ty.isConst = true → bm.perm = .rw ∧ bm.roRanges = Mem.constFieldRanges tags 0 g.ty) := by
      intro hnotc
      have hgc : g.isConst = false := hnc hnotc
      dsimp only [bm, tags]; simp [hperm, hroRanges, hgc]
    have hmk : ∀ rawBs : List MemByte,
        rawBs.length = sz →
        (∀ i (hi : i < rawBs.length), rawBs[i]'hi = blk.bytes i) →
        let h := Heaplet.ofGlobalBytes g.sym b rawBs bm
        h.stackFuel = 0 ∧
        (∀ bid i byte, h.bytes (bid, i) = some byte →
          bid = b ∧ ∃ blk', m.blocks b = some blk' ∧ blk'.domain = .global ∧ i < blk'.size ∧ blk'.bytes i = byte) ∧
        (∀ bid, h.tokens bid = none) ∧
        (∀ bid, h.roStrs bid = none) ∧
        (∀ bid bm', h.blkMeta bid = some bm' →
          bid = b ∧ ∃ blk', m.blocks b = some blk' ∧ blk'.size = bm'.size ∧ blk'.align = bm'.align ∧
            blk'.perm = bm'.perm ∧ blk'.baseAddr = bm'.baseAddr ∧ blk'.roRanges = bm'.roRanges) ∧
        (∀ sym bid, h.globAddrs sym = some bid → sym = g.sym ∧ bid = b ∧ ∃ gty, globals[sym]? = some (b, gty)) ∧
        (∀ k, h.roBytes k = none) ∧
        (∀ bid, h.allocBlk bid = none) ∧
        (∀ bid, h.blkInfo bid = none) := by
      intro rawBs hlen hget
      refine ⟨rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      · intro bid i byte hbget
        simp only [Heaplet.ofGlobalBytes, Heaplet.empty] at hbget
        split at hbget
        · rename_i hc
          rcases hc with ⟨hbeq, hiLt⟩
          have hbid : bid = b := eq_of_beq hbeq
          subst hbid
          rw [List.getElem?_eq_getElem hiLt, Option.some.injEq] at hbget
          subst hbget
          exact ⟨rfl, blk, hblk, hdom, by omega, (hget i hiLt).symm⟩
        · cases hbget
      · intro bid bm' hmget
        simp only [Heaplet.ofGlobalBytes, Heaplet.empty] at hmget
        split at hmget
        · rename_i hbeq
          cases hmget
          exact ⟨eq_of_beq hbeq, blk, hblk, rfl, rfl, rfl, rfl, rfl⟩
        · cases hmget
      · intro sym bid hgget
        simp only [Heaplet.ofGlobalBytes, Heaplet.empty] at hgget
        split at hgget
        · rename_i hseq; subst hseq; cases hgget
          exact ⟨rfl, rfl, g.ty, hgl⟩
        · cases hgget
    by_cases hptrB : (g.initBytes?.isNone && g.init?.isNone && isPtrUnqual g.ty.unqual) = true
    · have hptrAnd1 := Bool.and_eq_true _ _ |>.mp hptrB
      have hptrAnd0 := Bool.and_eq_true _ _ |>.mp hptrAnd1.1
      have hinitNone : g.initBytes? = none := Option.isNone_iff_eq_none.mp hptrAnd0.1
      have hinitENone : g.init? = none := Option.isNone_iff_eq_none.mp hptrAnd0.2
      obtain ⟨pt, hu⟩ := isPtrUnqual_iff.mp hptrAnd1.2
      cases isStdio with
      | true =>
        simp only [↓reduceIte] at hvalOk
        rcases hvalOk with ⟨v, hv, hread⟩
        obtain ⟨rawBs, av, hlen, hget, hdec, hav⟩ := readTyped_ptr_inv hblk hu hread hv
        refine ⟨Heaplet.ofGlobalBytes g.sym b rawBs bm, ?_, hmk rawBs hlen hget⟩
        rw [c99InitGlobalEntry, ite_of_pos ⟨hszPos, hnc⟩, ite_of_pos hptrB]
        exact ⟨av, hszPos, b, bm, rawBs, hlen, hszLe, halMod, hpermRw, ⟨v, hdec, hav⟩, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hinitNone, hinitENone] at hvalOk
        let rawBs := Mem.encodeNull
        have hlen : rawBs.length = sz := by simp [rawBs, Mem.encodeNull, sz, hu, sizeofTy]
        have hget : ∀ i (hi : i < rawBs.length), rawBs[i]'hi = blk.bytes i := by
          intro i hi
          have hzero : blk.bytes i = .byte 0 := hvalOk i (by omega)
          rw [hzero]
          exact List.getElem_replicate hi
        have hdec : decodeVal g.ty rawBs = some .null := by
          unfold decodeVal; rw [hu]; rfl
        refine ⟨Heaplet.ofGlobalBytes g.sym b rawBs bm, ?_, hmk rawBs hlen hget⟩
        rw [c99InitGlobalEntry, ite_of_pos ⟨hszPos, hnc⟩, ite_of_pos hptrB]
        exact ⟨.null, hszPos, b, bm, rawBs, hlen, hszLe, halMod, hpermRw, ⟨.null, hdec, rfl⟩, rfl⟩
    · let rawBs := (List.range sz).map blk.bytes
      have hlen : rawBs.length = sz := by simp [rawBs]
      have hget : ∀ i (hi : i < rawBs.length), rawBs[i]'hi = blk.bytes i := by
        intro i hi; simp [rawBs]
      refine ⟨Heaplet.ofGlobalBytes g.sym b rawBs bm, ?_, hmk rawBs hlen hget⟩
      rw [c99InitGlobalEntry, ite_of_pos ⟨hszPos, hnc⟩, ite_of_neg hptrB]
      exact ⟨hszPos, b, bm, rawBs, hlen, hszLe, halMod, hpermRw, trivial, rfl⟩
  · refine ⟨Heaplet.empty, ?_, rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · rw [c99InitGlobalEntry, ite_of_neg hcond]
    · intro _ _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h

private theorem build_globals_list {prog : Program} {globals : GlobalAddrEnv} {m : Mem} :
    ∀ (gs : List GlobalDef) (bs : List BlockId) (isStdioFn : Nat → Bool)
      (hlen : bs.length = gs.length),
      bs.Nodup →
      (∀ i (hi : i < bs.length), Eval.GlobalObjOk prog globals m (gs[i]'(hlen ▸ hi)) (bs[i]'hi) (isStdioFn i)) →
      ∃ h, c99InitGlobalsList prog.tags gs h ∧
        h.stackFuel = 0 ∧
        (∀ bid i byte, h.bytes (bid, i) = some byte →
          bid ∈ bs ∧ ∃ blk, m.blocks bid = some blk ∧ blk.domain = .global ∧ i < blk.size ∧ blk.bytes i = byte) ∧
        (∀ bid, h.tokens bid = none) ∧
        (∀ bid, h.roStrs bid = none) ∧
        (∀ bid bm, h.blkMeta bid = some bm →
          bid ∈ bs ∧ ∃ blk, m.blocks bid = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
            blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges) ∧
        (∀ sym bid, h.globAddrs sym = some bid → bid ∈ bs ∧ ∃ gty, globals[sym]? = some (bid, gty)) ∧
        (∀ k, h.roBytes k = none) ∧
        (∀ bid, h.allocBlk bid = none) ∧
        (∀ bid, h.blkInfo bid = none)
  | [], [], _, _, _, _ =>
    ⟨Heaplet.empty, rfl, rfl, (fun _ _ _ h => by cases h), (fun _ => rfl), (fun _ => rfl),
     (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl)⟩
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | g :: gs', b :: bs', isStdioFn, hlen, hnodup, hobj => by
    have hlen' : bs'.length = gs'.length := by simp at hlen; exact hlen
    simp only [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hbNotMem, hnodup'⟩
    have h0 : Eval.GlobalObjOk prog globals m g b (isStdioFn 0) :=
      hobj 0 (Nat.zero_lt_succ _)
    have hrestObj : ∀ i (hi : i < bs'.length),
        Eval.GlobalObjOk prog globals m (gs'[i]'(hlen' ▸ hi)) (bs'[i]'hi) (isStdioFn (i + 1)) :=
      fun i hi => hobj (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨h1, h1Ent, h1sf, h1bytes, h1tok, h1ro, h1meta, h1ga, h1rob, h1ab, h1inf⟩ := build_one_global h0
    obtain ⟨h2, h2List, h2sf, h2bytes, h2tok, h2ro, h2meta, h2ga, h2rob, h2ab, h2inf⟩ :=
      build_globals_list gs' bs' (fun i => isStdioFn (i + 1)) hlen' hnodup' hrestObj
    have hcompat : Heaplet.compat h1 h2 := by
      refine ⟨fun ⟨bid, i⟩ => ?_, fun bid => .inl (h1tok bid), fun bid => .inl (h1ro bid),
        fun bid => ?_, fun sym => ?_, fun k => ⟨.inl (h1rob k), .inr (h2rob k), .inl (h1rob k)⟩,
        ⟨fun bid => ⟨.inl (h1ab bid), .inl (h1ab bid), .inr (h2ab bid), .inl (h1ab bid), .inr (h2ab bid),
                     .inl (h1ab bid), .inr (h2ab bid)⟩,
         fun k => ⟨.inl (h1ab k.1), .inr (h2ab k.1)⟩,
         fun bid => .inl (h1inf bid)⟩⟩
      · cases hb1 : h1.bytes (bid, i) with
        | none => exact .inl rfl
        | some byte1 =>
          right
          cases hb2 : h2.bytes (bid, i) with
          | none => rfl
          | some byte2 =>
            have hbid1 := (h1bytes bid i byte1 hb1).1
            have hbid2 := (h2bytes bid i byte2 hb2).1
            exact False.elim (hbNotMem (hbid1 ▸ hbid2))
      · cases hm1 : h1.blkMeta bid with
        | none => exact .inl rfl
        | some bm1 =>
          right; left
          cases hm2 : h2.blkMeta bid with
          | none => rfl
          | some bm2 =>
            have hbid1 := (h1meta bid bm1 hm1).1
            have hbid2 := (h2meta bid bm2 hm2).1
            exact False.elim (hbNotMem (hbid1 ▸ hbid2))
      · cases hg1 : h1.globAddrs sym with
        | none => exact .inl rfl
        | some bid1 =>
          right; left
          cases hg2 : h2.globAddrs sym with
          | none => rfl
          | some bid2 =>
            obtain ⟨_, rfl, gty1, hgl1⟩ := h1ga sym bid1 hg1
            obtain ⟨hbid2Mem, gty2, hgl2⟩ := h2ga sym bid2 hg2
            rw [hgl1] at hgl2; cases hgl2
            exact False.elim (hbNotMem hbid2Mem)
    refine ⟨Heaplet.op h1 h2, ⟨h1, h2, hcompat, rfl, h1Ent, h2List⟩,
      by simp [Heaplet.op, h1sf, h2sf], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro bid i byte hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases hb1 : h1.bytes (bid, i) with
      | some byte1 =>
        simp only [hb1, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rest⟩ := h1bytes bid i byte1 hb1
        exact ⟨List.mem_cons_self .., rest⟩
      | none =>
        simp only [hb1] at hget
        obtain ⟨hmem, rest⟩ := h2bytes bid i byte hget
        exact ⟨List.mem_cons_of_mem _ hmem, rest⟩
    · intro bid; simp [Heaplet.op, Heaplet.optOp, h1tok, h2tok]
    · intro bid; simp [Heaplet.op, Heaplet.optOp, h1ro, h2ro]
    · intro bid bm hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases hm1 : h1.blkMeta bid with
      | some bm1 =>
        simp only [hm1, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rest⟩ := h1meta bid bm1 hm1
        exact ⟨List.mem_cons_self .., rest⟩
      | none =>
        simp only [hm1] at hget
        obtain ⟨hmem, rest⟩ := h2meta bid bm hget
        exact ⟨List.mem_cons_of_mem _ hmem, rest⟩
    · intro sym bid hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases hg1 : h1.globAddrs sym with
      | some bid1 =>
        simp only [hg1, Option.some.injEq] at hget; subst hget
        obtain ⟨_, rfl, rest⟩ := h1ga sym bid1 hg1
        exact ⟨List.mem_cons_self .., rest⟩
      | none =>
        simp only [hg1] at hget
        obtain ⟨hmem, rest⟩ := h2ga sym bid hget
        exact ⟨List.mem_cons_of_mem _ hmem, rest⟩
    · intro k; simp [Heaplet.op, Heaplet.optOp, h1rob, h2rob]
    · intro bid; simp [Heaplet.op, Heaplet.optOp, h1ab, h2ab]
    · intro bid; simp [Heaplet.op, Heaplet.optOp, h1inf, h2inf]

/-- Mint `StackFuel fuel ∗ (c99InitialGlobals prog ∗ ofStackSnapshot m)` from `GlobalInitOk`. -/
theorem c99InitialGlobals_of_globalInitOk {prog : Program} {globals : GlobalAddrEnv} {m : Mem}
    {fuel : Nat}
    (hstack : m.stackDepth + fuel ≤ m.maxStackDepth)
    (hglob : Eval.GlobalInitOk prog globals m) :
    ∃ hGlobs,
      c99InitialGlobals prog hGlobs ∧
      Heaplet.compat hGlobs (Heaplet.ofStackSnapshot m) ∧
      Heaplet.compat (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m)) ∧
      Heaplet.Holds globals m
        (Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m))) := by
  rcases hglob with ⟨bs, hlen, hnodup, hobj⟩
  obtain ⟨hGlobs, hGProp, hsf, hbytes, htok, hro, hmeta, hga, hrob, hab, hinf⟩ :=
    build_globals_list (Core.allInitGlobals prog) bs (fun i => decide (prog.globals.length ≤ i)) hlen hnodup hobj
  have hcGS : Heaplet.compat hGlobs (Heaplet.ofStackSnapshot m) := by
    refine ⟨fun _ => .inr rfl, fun _ => .inr rfl, fun _ => .inr (.inl rfl),
      fun _ => .inr (.inl rfl), fun _ => .inr (.inl rfl), fun ⟨bid, i⟩ => ⟨.inl (hrob _), ?_, .inl (hrob _)⟩,
      ⟨fun bid => ⟨.inl (hab bid), .inl (hab bid), .inr rfl, .inl (hab bid), .inr rfl,
                   .inl (hab bid), .inr rfl⟩,
       fun k => ⟨.inl (hab k.1), .inr rfl⟩,
       fun bid => .inl (hinf bid)⟩⟩
    cases hb : hGlobs.bytes (bid, i) with
    | none => exact .inl rfl
    | some byte =>
      right
      obtain ⟨_, blk, hblk, hdom, _, _⟩ := hbytes bid i byte hb
      have hne : (AllocDomain.global == AllocDomain.stack) = false := rfl
      simp [Heaplet.ofStackSnapshot, Heaplet.empty, hblk, hdom, hne]
  have hcF : Heaplet.compat (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m)) :=
    compat_ofStackFuel_left fuel _
  refine ⟨hGlobs, hGProp, hcGS, hcF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Heaplet.op, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hsf]; omega
  · intro bid i byte hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] at hget
    cases hb : hGlobs.bytes (bid, i) with
    | none => simp [hb] at hget
    | some b1 =>
      simp only [hb, Option.some.injEq] at hget; subst hget
      obtain ⟨_, blk, hblk, _, hiLt, hbeq⟩ := hbytes bid i b1 hb
      exact ⟨blk, hblk, hiLt, hbeq⟩
  · intro bid dom hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, htok] at hget
  · intro bid rbs hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hro] at hget
  · intro bid bm hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] at hget
    cases hm : hGlobs.blkMeta bid with
    | none => simp [hm] at hget
    | some bm1 =>
      simp only [hm, Option.some.injEq] at hget; subst hget
      exact (hmeta bid bm1 hm).2
  · intro sym bid hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] at hget
    cases hg : hGlobs.globAddrs sym with
    | none => simp [hg] at hget
    | some bid1 =>
      simp only [hg, Option.some.injEq] at hget; subst hget
      exact (hga sym bid1 hg).2
  · intro bid i byte hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hrob] at hget
    cases hblk : m.blocks bid with
    | none => simp [hblk] at hget
    | some blk =>
      simp only [hblk] at hget
      split at hget
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        cases hget
        exact ⟨blk, rfl, hc.2, rfl⟩
      · cases hget
  · intro bid dom bm hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hab] at hget
  · intro bid bm hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hinf] at hget

/-! ## 6b. Permanent Read-Only `const` Global Arrays (`evalPureConstBytes`, `RoGlobalsHeld`) -/

/-- Pure byte-literal evaluator matching `Eval.ofIntExact` + `Eval.evalCast` + `Mem.encodeVal`
for 1-byte integer elements (`i8` / `u8`). -/
def evalPureByteLit (k : IntKind) (v : Int) (k' : IntKind) : Option UInt8 :=
  if k' == .i8 || k' == .u8 then
    if !k.signed || k.inRange v then
      let bv := BitVec.ofInt k.bits v
      let iv : Int := if k.signed then bv.toInt else (bv.toNat : Int)
      some (UInt8.ofNat ((BitVec.ofInt 8 iv).toNat % 256))
    else none
  else none

private def pureBracedStrLit? : GlobalInit → GlobalInit → Option (List UInt8)
  | .expr (.strLit bs), .nil => some bs
  | _, _ => none

mutual
/-- Pure evaluator for `const` global byte-array / nested-byte-array initializers (`GlobalInit`).
Structurally recursive on `GlobalInit` so concrete tables reduce directly by `decide` / `rfl`. -/
def evalPureConstInit (tags : TypeEnv) (ty : CTy) : GlobalInit → Option (List UInt8)
  | .zero | .nil => some (List.replicate (sizeofTy tags ty.unqual) 0)
  | .expr (.strLit bs) =>
    match ty.unqual with
    | .array e n =>
      if e.unqual == .int .i8 || e.unqual == .int .u8 then
        some ((List.range n).map fun i => bs.getD i 0)
      else none
    | _ => none
  | .expr (.intLit k v) =>
    match ty.unqual with
    | .int k' => (evalPureByteLit k v k').map fun b => [b]
    | _ => none
  | .cons h t =>
    match ty.unqual with
    | .array elemTy n =>
      match pureBracedStrLit? h t with
      | some bs =>
        if elemTy.unqual == .int .i8 || elemTy.unqual == .int .u8 then
          some ((List.range n).map fun i => bs.getD i 0)
        else match n with
          | 0 => some []
          | n' + 1 => do
            let a ← evalPureConstInit tags elemTy h
            let b ← evalPureArrayInit tags elemTy n' t
            return a ++ b
      | none =>
        match n with
        | 0 => some []
        | n' + 1 => do
          let a ← evalPureConstInit tags elemTy h
          let b ← evalPureArrayInit tags elemTy n' t
          return a ++ b
    | _ => none
  | _ => none

def evalPureArrayInit (tags : TypeEnv) (elemTy : CTy) : Nat → GlobalInit → Option (List UInt8)
  | 0, _ => some []
  | n + 1, .nil | n + 1, .zero => some (List.replicate ((n + 1) * sizeofTy tags elemTy.unqual) 0)
  | n + 1, .cons g gs => do
    let a ← evalPureConstInit tags elemTy g
    let b ← evalPureArrayInit tags elemTy n gs
    return a ++ b
  | _, _ => none
end

private theorem evalPureCons_eq_array (tags : TypeEnv) (elemTy : CTy) (n : Nat) (h t : GlobalInit) :
    (match n with
      | 0 => some []
      | n' + 1 => do
        let a ← evalPureConstInit tags elemTy h
        let b ← evalPureArrayInit tags elemTy n' t
        return a ++ b) = evalPureArrayInit tags elemTy n (.cons h t) := by
  cases n <;> rfl

/-- Pure byte contents of a `const` global definition (`init?` or `initBytes?` or zero-init). -/
def evalPureConstBytes (tags : TypeEnv) (g : GlobalDef) : Option (List UInt8) :=
  match g.init?, g.initBytes? with
  | some gi, _ => evalPureConstInit tags g.ty gi
  | none, none => some (List.replicate (max 1 (sizeofTy tags g.ty)) 0)
  | none, some bs => some ((List.range (max 1 (sizeofTy tags g.ty))).map fun i => bs.getD i 0)

mutual
/-- Pure `MemByte` evaluator for `const` global tables (byte arrays, structs, `NULL`, integers,
and function pointers such as `const struct hash_functions hash_functions[2]` or vtables). -/
def evalPureConstMemInit (tags : TypeEnv) (ty : CTy) : GlobalInit → Option (List MemByte)
  | .zero | .nil => some (List.replicate (sizeofTy tags ty.unqual) (.byte 0))
  | .expr (.strLit bs) =>
    match ty.unqual with
    | .array e n =>
      if e.unqual == .int .i8 || e.unqual == .int .u8 then
        some ((List.range n).map fun i => .byte (bs.getD i 0))
      else none
    | _ => none
  | .expr (.intLit k v) => do
    let v' ← Eval.ofIntExact k v
    Mem.encodeVal ty (← Eval.evalCast ty v')
  | .expr (.nullPtr _) => do
    Mem.encodeVal ty (← Eval.evalCast ty .null)
  | .expr (.addrOfFn sym r ps va) => do
    Mem.encodeVal ty (← Eval.evalCast ty (.fnPtr sym (.fnPtr r ps va)))
  | .cons h t =>
    match ty.unqual with
    | .array elemTy n =>
      match pureBracedStrLit? h t with
      | some bs =>
        if elemTy.unqual == .int .i8 || elemTy.unqual == .int .u8 then
          some ((List.range n).map fun i => .byte (bs.getD i 0))
        else match n with
          | 0 => some []
          | n' + 1 => do
            let a ← evalPureConstMemInit tags elemTy h
            let b ← evalPureArrayMemInit tags elemTy n' t
            return a ++ b
      | none =>
        match n with
        | 0 => some []
        | n' + 1 => do
          let a ← evalPureConstMemInit tags elemTy h
          let b ← evalPureArrayMemInit tags elemTy n' t
          return a ++ b
    | .structTy tag => do
      let rec_ ← lookupRecord? tags tag
      evalPureStructMemInit tags rec_.fields (.cons h t) (List.replicate rec_.size (.byte 0))
    | _ => none
  | _ => none

def evalPureArrayMemInit (tags : TypeEnv) (elemTy : CTy) : Nat → GlobalInit → Option (List MemByte)
  | 0, _ => some []
  | n + 1, .nil | n + 1, .zero => some (List.replicate ((n + 1) * sizeofTy tags elemTy.unqual) (.byte 0))
  | n + 1, .cons g gs => do
    let a ← evalPureConstMemInit tags elemTy g
    let b ← evalPureArrayMemInit tags elemTy n gs
    return a ++ b
  | _, _ => none

def evalPureStructMemInit (tags : TypeEnv) : List FieldLayout → GlobalInit → List MemByte → Option (List MemByte)
  | [], _, acc | _, .nil, acc | _, .zero, acc => some acc
  | _ :: fs, .cons .zero gs, acc => evalPureStructMemInit tags fs gs acc
  | fl :: fs, .cons g gs, acc =>
    match fl.bitOffset? with
    | some _ => none
    | none => do
      let fbs ← evalPureConstMemInit tags fl.ty g
      evalPureStructMemInit tags fs gs (Eval.spliceBytes acc fl.offset fbs)
  | _, _, _ => none
end

private theorem evalPureMemCons_eq_array (tags : TypeEnv) (elemTy : CTy) (n : Nat) (h t : GlobalInit) :
    (match n with
      | 0 => some []
      | n' + 1 => do
        let a ← evalPureConstMemInit tags elemTy h
        let b ← evalPureArrayMemInit tags elemTy n' t
        return a ++ b) = evalPureArrayMemInit tags elemTy n (.cons h t) := by
  cases n <;> simp [evalPureArrayMemInit]

/-- Pure `MemByte` contents of a `const` global definition (`init?`, `initBytes?`, or zero-init). -/
def evalPureConstMemBytes (tags : TypeEnv) (g : GlobalDef) : Option (List MemByte) :=
  match g.init?, g.initBytes? with
  | some gi, _ => evalPureConstMemInit tags g.ty gi
  | none, none => some (List.replicate (max 1 (sizeofTy tags g.ty)) (.byte 0))
  | none, some bs => some ((List.range (max 1 (sizeofTy tags g.ty))).map fun i => .byte (bs.getD i 0))

private theorem evalPureByteLit_sound {prog : Program} {globals : GlobalAddrEnv} {m : Mem}
    {ty : CTy} {k k' : IntKind} {v : Int} {b : UInt8}
    (hu : ty.unqual = .int k') (h : evalPureByteLit k v k' = some b) :
    Eval.evalGlobalInit prog globals m ty (.expr (.intLit k v)) = some [.byte b] := by
  unfold evalPureByteLit at h
  by_cases hk' : (k' == .i8 || k' == .u8) = true
  · simp only [hk', ↓reduceIte] at h
    have hk'Cases : k' = .i8 ∨ k' = .u8 := by
      cases k' <;> simp at hk' ⊢
    by_cases hok : (!k.signed || k.inRange v) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hof : Eval.ofIntExact k v = some (.int k (BitVec.ofInt k.bits v)) := by
        unfold Eval.ofIntExact
        cases hs : k.signed with
        | false => simp
        | true =>
          simp only [hs, Bool.not_true, Bool.false_or] at hok
          simp [hok]
      let iv : Int := if k.signed then (BitVec.ofInt k.bits v).toInt else ((BitVec.ofInt k.bits v).toNat : Int)
      have hcast : Eval.evalCast ty (.int k (BitVec.ofInt k.bits v)) =
          some (.int k' (BitVec.ofInt k'.bits iv)) := by
        simp only [Eval.evalCast, hu, CTy.unqual, CTy.isVoid, CTy.intKind?, Eval.ofIntCast, iv]
        rfl
      have henc : Mem.encodeVal ty (.int k' (BitVec.ofInt k'.bits iv)) =
          some [.byte (UInt8.ofNat ((BitVec.ofInt 8 iv).toNat % 256))] := by
        have hr : List.range 1 = [0] := rfl
        rcases hk'Cases with rfl | rfl <;>
          (simp only [Mem.encodeVal, hu, Mem.encodeInt, IntKind.bytes, IntKind.bits, ↓reduceDIte]; rw [hr]; simp)
      simp only [Eval.evalGlobalInit, Eval.evalExpr, bind, Option.bind, hof, hcast, henc]
      rfl
    · simp [hok] at h
  · simp [hk'] at h

mutual
theorem evalPureConstInit_sound (prog : Program) (globals : GlobalAddrEnv) (m : Mem) :
    ∀ (ty : CTy) (gi : GlobalInit) (bs : List UInt8),
      evalPureConstInit prog.tags ty gi = some bs →
      Eval.evalGlobalInit prog globals m ty gi = some (bs.map .byte)
  | ty, .zero, bs, h => by
    simp only [evalPureConstInit, Option.some.injEq] at h; subst h
    simp [Eval.evalGlobalInit]
  | ty, .nil, bs, h => by
    simp only [evalPureConstInit, Option.some.injEq] at h; subst h
    simp [Eval.evalGlobalInit]
  | ty, .expr (.strLit sbs), bs, h => by
    simp only [evalPureConstInit] at h
    simp only [Eval.evalGlobalInit]
    cases hu : ty.unqual with
    | array e n =>
      simp only [hu] at h ⊢
      by_cases he : (e.unqual == .int .i8 || e.unqual == .int .u8) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h; simp [List.map_map]
      · simp [he] at h
    | _ => simp [hu] at h
  | ty, .expr (.intLit k v), bs, h => by
    simp only [evalPureConstInit] at h
    cases hu : ty.unqual with
    | int k' =>
      simp only [hu, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact evalPureByteLit_sound hu hb
    | _ => simp [hu] at h
  | ty, .cons hd tl, bs, h => by
    simp only [evalPureConstInit] at h
    cases hu : ty.unqual with
    | array elemTy n =>
      simp only [hu] at h
      unfold Eval.evalGlobalInit
      simp only [hu]
      cases hd with
      | expr e =>
        cases e with
        | strLit sbs =>
          cases tl with
          | nil =>
            dsimp only [pureBracedStrLit?] at h
            by_cases he : (elemTy.unqual == .int .i8 || elemTy.unqual == .int .u8) = true
            · simp only [he, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [he, ↓reduceIte, List.map_map]
              rfl
            · simp only [he, Bool.false_eq_true, ↓reduceIte, evalPureCons_eq_array] at h ⊢
              exact evalPureArrayInit_sound prog globals m elemTy n (.cons (.expr (.strLit sbs)) .nil) bs h
          | zero | expr _ | cons _ _ | unionField _ _ =>
            dsimp only [pureBracedStrLit?] at h
            rw [evalPureCons_eq_array] at h
            exact evalPureArrayInit_sound prog globals m elemTy n (.cons (.expr (.strLit sbs)) _) bs h
        | intLit _ _ | fltLit _ _ | nullPtr _ | var _ _ | addrOfLocal _ _ | addrOfGlobal _ _
        | addrOfFn _ _ _ _ | unary _ _ _ | binary _ _ _ _ | cast _ _ | ptrAdd _ _ _ | ptrDiff _ _ _
        | fieldAddr _ _ _ | vaArg _ _ =>
          dsimp only [pureBracedStrLit?] at h
          rw [evalPureCons_eq_array] at h
          exact evalPureArrayInit_sound prog globals m elemTy n (.cons (.expr _) tl) bs h
      | zero | nil | cons _ _ | unionField _ _ =>
        dsimp only [pureBracedStrLit?] at h
        rw [evalPureCons_eq_array] at h
        exact evalPureArrayInit_sound prog globals m elemTy n (.cons _ tl) bs h
    | _ => simp [hu] at h
  | _, .expr (.fltLit _ _), _, h | _, .expr (.nullPtr _), _, h | _, .expr (.var _ _), _, h
  | _, .expr (.addrOfLocal _ _), _, h | _, .expr (.addrOfGlobal _ _), _, h
  | _, .expr (.addrOfFn _ _ _ _), _, h | _, .expr (.unary _ _ _), _, h
  | _, .expr (.binary _ _ _ _), _, h | _, .expr (.cast _ _), _, h | _, .expr (.ptrAdd _ _ _), _, h
  | _, .expr (.ptrDiff _ _ _), _, h | _, .expr (.fieldAddr _ _ _), _, h
  | _, .expr (.vaArg _ _), _, h | _, .unionField _ _, _, h => by
    simp [evalPureConstInit] at h
termination_by _ gi _ _ => 2 * sizeOf gi + 1

theorem evalPureArrayInit_sound (prog : Program) (globals : GlobalAddrEnv) (m : Mem) :
    ∀ (elemTy : CTy) (n : Nat) (gi : GlobalInit) (bs : List UInt8),
      evalPureArrayInit prog.tags elemTy n gi = some bs →
      Eval.evalArrayInit prog globals m elemTy n gi = some (bs.map .byte)
  | _, 0, _, bs, h => by
    simp only [evalPureArrayInit, Option.some.injEq] at h; subst h
    simp [Eval.evalArrayInit]
  | elemTy, n + 1, .nil, bs, h => by
    simp only [evalPureArrayInit, Option.some.injEq] at h; subst h
    simp [Eval.evalArrayInit]
  | elemTy, n + 1, .zero, bs, h => by
    simp only [evalPureArrayInit, Option.some.injEq] at h; subst h
    simp [Eval.evalArrayInit]
  | elemTy, n + 1, .cons g gs, bs, h => by
    simp only [evalPureArrayInit, bind, Option.bind, pure, Pure.pure] at h
    cases hg : evalPureConstInit prog.tags elemTy g with
    | none => simp [hg] at h
    | some a =>
      simp only [hg] at h
      cases hgs : evalPureArrayInit prog.tags elemTy n gs with
      | none => simp [hgs] at h
      | some b =>
        simp only [hgs, Option.some.injEq] at h; subst h
        have ha := evalPureConstInit_sound prog globals m elemTy g a hg
        have hb := evalPureArrayInit_sound prog globals m elemTy n gs b hgs
        simp [Eval.evalArrayInit, ha, hb, List.map_append]
  | _, _ + 1, .expr _, _, h | _, _ + 1, .unionField _ _, _, h => by
    simp [evalPureArrayInit] at h
termination_by _ _ gi _ _ => 2 * sizeOf gi
end

mutual
theorem evalPureConstMemInit_sound (prog : Program) (globals : GlobalAddrEnv) (m : Mem) :
    ∀ (ty : CTy) (gi : GlobalInit) (bs : List MemByte),
      evalPureConstMemInit prog.tags ty gi = some bs →
      Eval.evalGlobalInit prog globals m ty gi = some bs
  | ty, .zero, bs, h => by simp only [evalPureConstMemInit, Option.some.injEq] at h; subst h; simp [Eval.evalGlobalInit]
  | ty, .nil, bs, h => by simp only [evalPureConstMemInit, Option.some.injEq] at h; subst h; simp [Eval.evalGlobalInit]
  | ty, .expr (.strLit sbs), bs, h => by
    simp only [evalPureConstMemInit] at h; simp only [Eval.evalGlobalInit]
    cases hu : ty.unqual with
    | array e n =>
      simp only [hu] at h ⊢
      by_cases he : (e.unqual == .int .i8 || e.unqual == .int .u8) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; rfl
      · simp [he] at h
    | _ => simp [hu] at h
  | ty, .expr (.intLit k v), bs, h => by
    simpa [evalPureConstMemInit, Eval.evalGlobalInit, Eval.evalExpr] using h
  | ty, .expr (.nullPtr _), bs, h => by
    simpa [evalPureConstMemInit, Eval.evalGlobalInit, Eval.evalExpr] using h
  | ty, .expr (.addrOfFn sym r ps va), bs, h => by
    simpa [evalPureConstMemInit, Eval.evalGlobalInit, Eval.evalExpr] using h
  | ty, .cons hd tl, bs, h => by
    simp only [evalPureConstMemInit] at h
    cases hu : ty.unqual with
    | array elemTy n =>
      simp only [hu] at h; unfold Eval.evalGlobalInit; simp only [hu]
      cases hd with
      | expr e =>
        cases e with
        | strLit sbs =>
          cases tl with
          | nil =>
            dsimp only [pureBracedStrLit?] at h
            by_cases he : (elemTy.unqual == .int .i8 || elemTy.unqual == .int .u8) = true
            · simp only [he, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [he, ↓reduceIte]; rfl
            · simp only [he, Bool.false_eq_true, ↓reduceIte, evalPureMemCons_eq_array] at h ⊢
              exact evalPureArrayMemInit_sound prog globals m elemTy n (.cons (.expr (.strLit sbs)) .nil) bs h
          | zero | expr _ | cons _ _ | unionField _ _ =>
            dsimp only [pureBracedStrLit?] at h; rw [evalPureMemCons_eq_array] at h
            exact evalPureArrayMemInit_sound prog globals m elemTy n (.cons (.expr (.strLit sbs)) _) bs h
        | intLit _ _ | fltLit _ _ | nullPtr _ | var _ _ | addrOfLocal _ _ | addrOfGlobal _ _
        | addrOfFn _ _ _ _ | unary _ _ _ | binary _ _ _ _ | cast _ _ | ptrAdd _ _ _ | ptrDiff _ _ _
        | fieldAddr _ _ _ | vaArg _ _ =>
          dsimp only [pureBracedStrLit?] at h; rw [evalPureMemCons_eq_array] at h
          exact evalPureArrayMemInit_sound prog globals m elemTy n (.cons (.expr _) tl) bs h
      | zero | nil | cons _ _ | unionField _ _ =>
        dsimp only [pureBracedStrLit?] at h; rw [evalPureMemCons_eq_array] at h
        exact evalPureArrayMemInit_sound prog globals m elemTy n (.cons _ tl) bs h
    | structTy tag =>
      simp only [hu, bind, Option.bind] at h; unfold Eval.evalGlobalInit; simp only [hu, bind, Option.bind]
      cases hrec : lookupRecord? prog.tags tag with
      | none => simp [hrec] at h
      | some rec_ =>
        simp only [hrec] at h ⊢
        exact evalPureStructMemInit_sound prog globals m rec_.fields (.cons hd tl) (List.replicate rec_.size (.byte 0)) bs h
    | _ => simp [hu] at h
  | _, .expr (.fltLit _ _), _, h | _, .expr (.var _ _), _, h | _, .expr (.addrOfLocal _ _), _, h
  | _, .expr (.addrOfGlobal _ _), _, h | _, .expr (.unary _ _ _), _, h | _, .expr (.binary _ _ _ _), _, h
  | _, .expr (.cast _ _), _, h | _, .expr (.ptrAdd _ _ _), _, h | _, .expr (.ptrDiff _ _ _), _, h
  | _, .expr (.fieldAddr _ _ _), _, h | _, .expr (.vaArg _ _), _, h | _, .unionField _ _, _, h => by
    simp [evalPureConstMemInit] at h
termination_by _ gi _ _ => 2 * sizeOf gi + 1

theorem evalPureArrayMemInit_sound (prog : Program) (globals : GlobalAddrEnv) (m : Mem) :
    ∀ (elemTy : CTy) (n : Nat) (gi : GlobalInit) (bs : List MemByte),
      evalPureArrayMemInit prog.tags elemTy n gi = some bs →
      Eval.evalArrayInit prog globals m elemTy n gi = some bs
  | _, 0, _, bs, h => by simp only [evalPureArrayMemInit, Option.some.injEq] at h; subst h; simp [Eval.evalArrayInit]
  | _, _ + 1, .nil, bs, h => by simp only [evalPureArrayMemInit, Option.some.injEq] at h; subst h; simp [Eval.evalArrayInit]
  | _, _ + 1, .zero, bs, h => by simp only [evalPureArrayMemInit, Option.some.injEq] at h; subst h; simp [Eval.evalArrayInit]
  | elemTy, n + 1, .cons g gs, bs, h => by
    simp only [evalPureArrayMemInit, bind, Option.bind, pure, Pure.pure] at h
    cases hg : evalPureConstMemInit prog.tags elemTy g with
    | none => simp [hg] at h
    | some a =>
      simp only [hg] at h
      cases hgs : evalPureArrayMemInit prog.tags elemTy n gs with
      | none => simp [hgs] at h
      | some b =>
        simp only [hgs, Option.some.injEq] at h; subst h
        simp [Eval.evalArrayInit, evalPureConstMemInit_sound prog globals m elemTy g a hg,
          evalPureArrayMemInit_sound prog globals m elemTy n gs b hgs]
  | _, _ + 1, .expr _, _, h | _, _ + 1, .unionField _ _, _, h => by simp [evalPureArrayMemInit] at h
termination_by _ _ gi _ _ => 2 * sizeOf gi

theorem evalPureStructMemInit_sound (prog : Program) (globals : GlobalAddrEnv) (m : Mem) :
    ∀ (fs : List FieldLayout) (gi : GlobalInit) (acc bs : List MemByte),
      evalPureStructMemInit prog.tags fs gi acc = some bs →
      Eval.evalStructInit prog globals m fs gi acc = some bs
  | [], _, acc, bs, h => by simp only [evalPureStructMemInit, Option.some.injEq] at h; subst h; simp [Eval.evalStructInit]
  | _ :: _, .nil, acc, bs, h => by simp only [evalPureStructMemInit, Option.some.injEq] at h; subst h; simp [Eval.evalStructInit]
  | _ :: _, .zero, acc, bs, h => by simp only [evalPureStructMemInit, Option.some.injEq] at h; subst h; simp [Eval.evalStructInit]
  | _ :: fs, .cons .zero gs, acc, bs, h => by
    simp only [evalPureStructMemInit] at h; simp only [Eval.evalStructInit]
    exact evalPureStructMemInit_sound prog globals m fs gs acc bs h
  | fl :: fs, .cons (.expr e) gs, acc, bs, h => by
    simp only [evalPureStructMemInit] at h; simp only [Eval.evalStructInit]
    cases hbf : fl.bitOffset? with
    | some _ => simp [hbf] at h
    | none =>
      simp only [hbf, bind, Option.bind] at h ⊢
      cases hf : evalPureConstMemInit prog.tags fl.ty (.expr e) with
      | none => simp [hf] at h
      | some fbs =>
        simp only [hf] at h
        rw [evalPureConstMemInit_sound prog globals m fl.ty (.expr e) fbs hf]
        exact evalPureStructMemInit_sound prog globals m fs gs (Eval.spliceBytes acc fl.offset fbs) bs h
  | fl :: fs, .cons .nil gs, acc, bs, h => by
    simp only [evalPureStructMemInit] at h; simp only [Eval.evalStructInit]
    cases hbf : fl.bitOffset? with
    | some _ => simp [hbf] at h
    | none =>
      simp only [hbf, bind, Option.bind] at h ⊢
      cases hf : evalPureConstMemInit prog.tags fl.ty .nil with
      | none => simp [hf] at h
      | some fbs =>
        simp only [hf] at h
        rw [evalPureConstMemInit_sound prog globals m fl.ty .nil fbs hf]
        exact evalPureStructMemInit_sound prog globals m fs gs (Eval.spliceBytes acc fl.offset fbs) bs h
  | fl :: fs, .cons (.cons a b) gs, acc, bs, h => by
    simp only [evalPureStructMemInit] at h; simp only [Eval.evalStructInit]
    cases hbf : fl.bitOffset? with
    | some _ => simp [hbf] at h
    | none =>
      simp only [hbf, bind, Option.bind] at h ⊢
      cases hf : evalPureConstMemInit prog.tags fl.ty (.cons a b) with
      | none => simp [hf] at h
      | some fbs =>
        simp only [hf] at h
        rw [evalPureConstMemInit_sound prog globals m fl.ty (.cons a b) fbs hf]
        exact evalPureStructMemInit_sound prog globals m fs gs (Eval.spliceBytes acc fl.offset fbs) bs h
  | fl :: fs, .cons (.unionField fn gi') gs, acc, bs, h => by
    simp only [evalPureStructMemInit] at h
    cases hbf : fl.bitOffset? <;> simp [hbf, evalPureConstMemInit] at h
  | _ :: _, .expr _, _, _, h | _ :: _, .unionField _ _, _, _, h => by simp [evalPureStructMemInit] at h
termination_by _ gi _ _ _ => 2 * sizeOf gi
end

mutual
private theorem evalPureConstInit_to_mem (tags : TypeEnv) :
    ∀ (ty : CTy) (gi : GlobalInit) (bs : List UInt8),
      evalPureConstInit tags ty gi = some bs →
      evalPureConstMemInit tags ty gi = some (bs.map .byte)
  | ty, .zero, bs, h => by simp only [evalPureConstInit, Option.some.injEq] at h; subst h; simp [evalPureConstMemInit]
  | ty, .nil, bs, h => by simp only [evalPureConstInit, Option.some.injEq] at h; subst h; simp [evalPureConstMemInit]
  | ty, .expr (.strLit sbs), bs, h => by
    simp only [evalPureConstInit] at h; simp only [evalPureConstMemInit]
    cases hu : ty.unqual with
    | array e n =>
      simp only [hu] at h ⊢
      by_cases he : (e.unqual == .int .i8 || e.unqual == .int .u8) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; simp [List.map_map]
      · simp [he] at h
    | _ => simp [hu] at h
  | ty, .expr (.intLit k v), bs, h => by
    simp only [evalPureConstInit] at h
    cases hu : ty.unqual with
    | int k' =>
      simp only [hu, Option.map_eq_some_iff] at h; obtain ⟨b, hb, rfl⟩ := h
      have hs := evalPureByteLit_sound (prog := { tags := tags })
        (globals := {}) (m := Mem.empty) hu hb
      simpa [evalPureConstMemInit, Eval.evalGlobalInit, Eval.evalExpr] using hs
    | _ => simp [hu] at h
  | ty, .cons hd tl, bs, h => by
    simp only [evalPureConstInit] at h
    cases hu : ty.unqual with
    | array elemTy n =>
      simp only [hu] at h; unfold evalPureConstMemInit; simp only [hu]
      cases hbr : pureBracedStrLit? hd tl with
      | some sbs =>
        simp only [hbr] at h ⊢
        by_cases he : (elemTy.unqual == .int .i8 || elemTy.unqual == .int .u8) = true
        · simp only [he, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; simp [List.map_map]
        · simp only [he, Bool.false_eq_true, ↓reduceIte, evalPureCons_eq_array, evalPureMemCons_eq_array] at h ⊢
          exact evalPureArrayInit_to_mem tags elemTy n (.cons hd tl) bs h
      | none =>
        simp only [hbr, evalPureCons_eq_array, evalPureMemCons_eq_array] at h ⊢
        exact evalPureArrayInit_to_mem tags elemTy n (.cons hd tl) bs h
    | _ => simp [hu] at h
  | _, .expr (.fltLit _ _), _, h | _, .expr (.nullPtr _), _, h | _, .expr (.var _ _), _, h
  | _, .expr (.addrOfLocal _ _), _, h | _, .expr (.addrOfGlobal _ _), _, h | _, .expr (.addrOfFn _ _ _ _), _, h
  | _, .expr (.unary _ _ _), _, h | _, .expr (.binary _ _ _ _), _, h | _, .expr (.cast _ _), _, h
  | _, .expr (.ptrAdd _ _ _), _, h | _, .expr (.ptrDiff _ _ _), _, h | _, .expr (.fieldAddr _ _ _), _, h
  | _, .expr (.vaArg _ _), _, h | _, .unionField _ _, _, h => by simp [evalPureConstInit] at h
termination_by _ gi _ _ => 2 * sizeOf gi + 1

private theorem evalPureArrayInit_to_mem (tags : TypeEnv) :
    ∀ (elemTy : CTy) (n : Nat) (gi : GlobalInit) (bs : List UInt8),
      evalPureArrayInit tags elemTy n gi = some bs →
      evalPureArrayMemInit tags elemTy n gi = some (bs.map .byte)
  | _, 0, _, bs, h => by simp only [evalPureArrayInit, Option.some.injEq] at h; subst h; simp [evalPureArrayMemInit]
  | _, _ + 1, .nil, bs, h => by simp only [evalPureArrayInit, Option.some.injEq] at h; subst h; simp [evalPureArrayMemInit]
  | _, _ + 1, .zero, bs, h => by simp only [evalPureArrayInit, Option.some.injEq] at h; subst h; simp [evalPureArrayMemInit]
  | elemTy, n + 1, .cons g gs, bs, h => by
    simp only [evalPureArrayInit, bind, Option.bind, pure, Pure.pure] at h
    cases hg : evalPureConstInit tags elemTy g with
    | none => simp [hg] at h
    | some a =>
      simp only [hg] at h
      cases hgs : evalPureArrayInit tags elemTy n gs with
      | none => simp [hgs] at h
      | some b =>
        simp only [hgs, Option.some.injEq] at h; subst h
        simp [evalPureArrayMemInit, evalPureConstInit_to_mem tags elemTy g a hg,
          evalPureArrayInit_to_mem tags elemTy n gs b hgs, List.map_append]
  | _, _ + 1, .expr _, _, h | _, _ + 1, .unionField _ _, _, h => by simp [evalPureArrayInit] at h
termination_by _ _ gi _ _ => 2 * sizeOf gi
end

theorem evalPureConstBytes_to_memBytes {tags : TypeEnv} {g : GlobalDef} {ubs : List UInt8}
    (h : evalPureConstBytes tags g = some ubs) :
    evalPureConstMemBytes tags g = some (ubs.map .byte) := by
  unfold evalPureConstBytes at h; unfold evalPureConstMemBytes
  cases hgi : g.init? with
  | some gi => simp only [hgi] at h ⊢; exact evalPureConstInit_to_mem tags g.ty gi ubs h
  | none =>
    simp only [hgi] at h ⊢
    cases hib : g.initBytes? with
    | none => simp only [hib, Option.some.injEq] at h ⊢; subst h; simp
    | some ibs => simp only [hib, Option.some.injEq] at h ⊢; subst h; simp [List.map_map]

/-- Agreement-only read-only global heaplet (`roBytes` + `blkMeta` + `globAddrs`). -/
def Heaplet.ofRoGlobal (sym : SymRef) (b : BlockId) (bs : List MemByte) (bm : BlockMeta) : Heaplet :=
  { Heaplet.empty with
    roBytes := fun (bid, i) => if bid == b ∧ i < bs.length then bs[i]? else none
    blkMeta := fun x => if x == b then some bm else none
    globAddrs := fun s => if s = sym then some b else none }

/-- Permanent read-only `const` global tables carried by the Iris state interpretation. -/
def RoGlobalsHeld (prog : Program) (hRo : Heaplet) : Prop :=
  ∀ g ∈ prog.globals, g.isConst = true → g.ty.isConst = false →
    ∀ mbs, evalPureConstMemBytes prog.tags g = some mbs →
      ∃ b bm,
        hRo.globAddrs g.sym = some b ∧
        hRo.blkMeta b = some bm ∧
        bm.size = max 1 (sizeofTy prog.tags g.ty) ∧
        bm.perm = .ro ∧
        bm.baseAddr % max 1 (alignofTy prog.tags g.ty) = 0 ∧
        mbs.length ≤ bm.size ∧
        ∀ i (hi : i < mbs.length), hRo.roBytes (b, i) = some (mbs[i]'hi)

private theorem roGlobal_entry_ok {prog : Program} {globals : GlobalAddrEnv} {m : Mem}
    {g : GlobalDef} {b : BlockId}
    (hc : g.isConst = true) (hobj : Eval.GlobalObjOk prog globals m g b false) :
    ∃ (bm : BlockMeta) (rawBs : List MemByte),
      let hRo := Heaplet.ofRoGlobal g.sym b rawBs bm
      hRo.stackFuel = 0 ∧
      (∀ k, hRo.bytes k = none) ∧
      (∀ bid, hRo.tokens bid = none) ∧
      (∀ bid, hRo.roStrs bid = none) ∧
      (∀ bid, hRo.allocBlk bid = none) ∧
      (∀ bid, hRo.blkInfo bid = none) ∧
      (∀ bid bm', hRo.blkMeta bid = some bm' →
        bid = b ∧ ∃ blk, m.blocks b = some blk ∧ blk.domain = .global ∧
          blk.size = bm'.size ∧ blk.align = bm'.align ∧
          blk.perm = bm'.perm ∧ blk.baseAddr = bm'.baseAddr ∧ blk.roRanges = bm'.roRanges) ∧
      (∀ sym bid, hRo.globAddrs sym = some bid → sym = g.sym ∧ bid = b ∧ ∃ gty, globals[sym]? = some (b, gty)) ∧
      (∀ bid i byte, hRo.roBytes (bid, i) = some byte →
        bid = b ∧ ∃ blk, m.blocks b = some blk ∧ blk.domain = .global ∧ i < blk.size ∧ blk.bytes i = byte) ∧
      (∀ mbs, evalPureConstMemBytes prog.tags g = some mbs →
        hRo.globAddrs g.sym = some b ∧ hRo.blkMeta b = some bm ∧
        bm.size = max 1 (sizeofTy prog.tags g.ty) ∧ bm.perm = .ro ∧
        bm.baseAddr % max 1 (alignofTy prog.tags g.ty) = 0 ∧ mbs.length ≤ bm.size ∧
        ∀ i (hi : i < mbs.length), hRo.roBytes (b, i) = some (mbs[i]'hi)) := by
  rcases hobj with ⟨hgl, blk, hblk, hdom, hperm, hroRanges, hszEq, halEq, hbaseMod, hvalOk⟩
  let bm : BlockMeta := ⟨blk.size, blk.align, blk.perm, blk.baseAddr, blk.roRanges⟩
  let rawBs : List MemByte := (List.range blk.size).map blk.bytes
  refine ⟨bm, rawBs, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro bid bm' hmget
    simp only [Heaplet.ofRoGlobal, Heaplet.empty] at hmget
    split at hmget
    · rename_i hbeq; cases hmget
      exact ⟨eq_of_beq hbeq, blk, hblk, hdom, rfl, rfl, rfl, rfl, rfl⟩
    · cases hmget
  · intro sym bid hgget
    simp only [Heaplet.ofRoGlobal, Heaplet.empty] at hgget
    split at hgget
    · rename_i hseq; subst hseq; cases hgget
      exact ⟨rfl, rfl, g.ty, hgl⟩
    · cases hgget
  · intro bid i byte hrget
    simp only [Heaplet.ofRoGlobal, Heaplet.empty] at hrget
    split at hrget
    · rename_i hcond
      rcases hcond with ⟨hbeq, hiLt⟩
      have hbid : bid = b := eq_of_beq hbeq; subst hbid
      have hiSz : i < blk.size := by simpa [rawBs] using hiLt
      rw [List.getElem?_eq_getElem hiLt, Option.some.injEq] at hrget
      have hrawI : rawBs[i]'hiLt = blk.bytes i := by simp [rawBs]
      rw [hrawI] at hrget; subst hrget
      exact ⟨rfl, blk, hblk, hdom, hiSz, rfl⟩
    · cases hrget
  · intro mbs hmbs
    have hpermRo : bm.perm = .ro := by dsimp [bm]; simp [hperm, hc]
    have hbase : bm.baseAddr % max 1 (alignofTy prog.tags g.ty) = 0 := by
      dsimp [bm]; rw [← halEq]; exact hbaseMod
    have hlenLe : mbs.length ≤ blk.size ∧ ∀ i (hi : i < mbs.length), blk.bytes i = mbs[i]'hi := by
      unfold evalPureConstMemBytes at hmbs
      simp only [Bool.false_eq_true, ↓reduceIte] at hvalOk
      cases hgi : g.init? with
      | some gi =>
        simp only [hgi] at hmbs hvalOk
        rcases hvalOk with ⟨bs, heval, hlenBs, hbytes⟩
        have hsound := evalPureConstMemInit_sound prog globals m g.ty gi mbs hmbs
        rw [hsound, Option.some.injEq] at heval; subst heval
        refine ⟨hlenBs, fun i hi => ?_⟩
        have hb := hbytes i (by omega)
        simpa [List.getD, List.getElem?_eq_getElem, hi] using hb
      | none =>
        simp only [hgi] at hmbs hvalOk
        cases hib : g.initBytes? with
        | none =>
          simp only [hib, Option.some.injEq] at hmbs hvalOk
          subst hmbs
          refine ⟨by simp [hszEq], fun i hi => ?_⟩
          have hiSz : i < blk.size := by simp [hszEq] at hi ⊢; omega
          have hb := hvalOk i hiSz
          simpa [List.getElem_replicate] using hb
        | some ibs =>
          simp only [hib, Option.some.injEq] at hmbs hvalOk
          subst hmbs
          refine ⟨by simp [hszEq], fun i hi => ?_⟩
          have hiSz : i < blk.size := by simp [hszEq] at hi ⊢; omega
          have hb := hvalOk i hiSz
          simpa [List.getElem_map, List.getElem_range] using hb
    refine ⟨by simp [Heaplet.ofRoGlobal], by simp [Heaplet.ofRoGlobal], hszEq, hpermRo, hbase,
      hlenLe.1, fun i hi => ?_⟩
    have hiRaw : i < rawBs.length := by simp [rawBs]; omega
    simp only [Heaplet.ofRoGlobal, beq_self_eq_true, hiRaw, and_self, ↓reduceIte,
      List.getElem?_eq_getElem hiRaw]
    have hrawI : rawBs[i]'hiRaw = blk.bytes i := by simp [rawBs]
    rw [hrawI, hlenLe.2 i hi]

private theorem optOp_none_left {α : Type} (x : Option α) : Heaplet.optOp none x = x := rfl
private theorem optOp_none_right {α : Type} (x : Option α) : Heaplet.optOp x none = x := by
  cases x <;> rfl

private theorem optOp_agree_right {α : Type} {a b c : Option α}
    (h1 : a = none ∨ b = none ∨ a = b) (h2 : a = none ∨ c = none ∨ a = c) :
    a = none ∨ Heaplet.optOp b c = none ∨ a = Heaplet.optOp b c := by
  cases a with
  | none => exact .inl rfl
  | some v =>
    rcases h1 with h1 | h1 | h1
    · cases h1
    · rcases h2 with h2 | h2 | h2
      · cases h2
      · exact .inr (.inl (by simp [Heaplet.optOp, h1, h2]))
      · exact .inr (.inr (by simp [Heaplet.optOp, h1, ← h2]))
    · exact .inr (.inr (by simp [Heaplet.optOp, ← h1]))

private theorem build_ro_globals_list {prog : Program} {globals : GlobalAddrEnv} {m : Mem} :
    ∀ (gs : List GlobalDef) (bs : List BlockId) (isStdioFn : Nat → Bool)
      (hlen : bs.length = gs.length),
      bs.Nodup →
      (∀ i (hi : i < bs.length), Eval.GlobalObjOk prog globals m (gs[i]'(hlen ▸ hi)) (bs[i]'hi) (isStdioFn i)) →
      ∃ hMut hRo,
        c99InitGlobalsList prog.tags gs hMut ∧
        Heaplet.compat hMut hRo ∧
        hMut.stackFuel = 0 ∧ hRo.stackFuel = 0 ∧
        (∀ bid i byte, hMut.bytes (bid, i) = some byte →
          bid ∈ bs ∧ ∃ blk, m.blocks bid = some blk ∧ blk.domain = .global ∧ i < blk.size ∧ blk.bytes i = byte) ∧
        (∀ bid, hMut.tokens bid = none) ∧ (∀ bid, hMut.roStrs bid = none) ∧
        (∀ bid bm, hMut.blkMeta bid = some bm →
          bid ∈ bs ∧ ∃ blk, m.blocks bid = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
            blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges) ∧
        (∀ sym bid, hMut.globAddrs sym = some bid → bid ∈ bs ∧ ∃ gty, globals[sym]? = some (bid, gty)) ∧
        (∀ k, hMut.roBytes k = none) ∧ (∀ bid, hMut.allocBlk bid = none) ∧ (∀ bid, hMut.blkInfo bid = none) ∧
        (∀ k, hRo.bytes k = none) ∧ (∀ bid, hRo.tokens bid = none) ∧
        (∀ bid, hRo.roStrs bid = none) ∧ (∀ bid, hRo.allocBlk bid = none) ∧ (∀ bid, hRo.blkInfo bid = none) ∧
        (∀ bid bm, hRo.blkMeta bid = some bm →
          bid ∈ bs ∧ ∃ blk, m.blocks bid = some blk ∧ blk.domain = .global ∧
            blk.size = bm.size ∧ blk.align = bm.align ∧
            blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges) ∧
        (∀ sym bid, hRo.globAddrs sym = some bid → bid ∈ bs ∧ ∃ gty, globals[sym]? = some (bid, gty)) ∧
        (∀ bid i byte, hRo.roBytes (bid, i) = some byte →
          bid ∈ bs ∧ ∃ blk, m.blocks bid = some blk ∧ blk.domain = .global ∧ i < blk.size ∧ blk.bytes i = byte) ∧
        (∀ i (hi : i < gs.length), isStdioFn i = false →
          (gs[i]'hi).isConst = true → (gs[i]'hi).ty.isConst = false →
          ∀ mbs, evalPureConstMemBytes prog.tags (gs[i]'hi) = some mbs →
            ∃ b bm, hRo.globAddrs (gs[i]'hi).sym = some b ∧ hRo.blkMeta b = some bm ∧
              bm.size = max 1 (sizeofTy prog.tags (gs[i]'hi).ty) ∧ bm.perm = .ro ∧
              bm.baseAddr % max 1 (alignofTy prog.tags (gs[i]'hi).ty) = 0 ∧ mbs.length ≤ bm.size ∧
              ∀ j (hj : j < mbs.length), hRo.roBytes (b, j) = some (mbs[j]'hj))
  | [], [], _, _, _, _ =>
    ⟨Heaplet.empty, Heaplet.empty, rfl, Heaplet.compat_emp_left _, rfl, rfl,
     (fun _ _ _ h => by cases h), (fun _ => rfl), (fun _ => rfl), (fun _ _ h => by cases h),
     (fun _ _ h => by cases h), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
     (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
     (fun _ _ _ h => by cases h), (fun _ hi => by cases hi)⟩
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | g :: gs', b :: bs', isStdioFn, hlen, hnodup, hobj => by
    have hlen' : bs'.length = gs'.length := by simp at hlen; exact hlen
    simp only [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hbNotMem, hnodup'⟩
    have h0 : Eval.GlobalObjOk prog globals m g b (isStdioFn 0) := hobj 0 (Nat.zero_lt_succ _)
    have hrestObj : ∀ i (hi : i < bs'.length),
        Eval.GlobalObjOk prog globals m (gs'[i]'(hlen' ▸ hi)) (bs'[i]'hi) (isStdioFn (i + 1)) :=
      fun i hi => hobj (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨hMut2, hRo2, hList2, hcmr2, hmsf2, hrsf2, hmb2, hmt2, hmr2, hmm2, hmg2, hmrob2, hma2, hmi2,
      hrb2, hrt2, hrr2, hra2, hri2, hrm2, hrg2, hrrob2, hroHeld2⟩ :=
      build_ro_globals_list gs' bs' (fun i => isStdioFn (i + 1)) hlen' hnodup' hrestObj
    -- Build single-entry (hMut1, hRo1) where at least one is Heaplet.empty
    have hOne : ∃ hMut1 hRo1,
        c99InitGlobalEntry prog.tags g hMut1 ∧
        Heaplet.compat hMut1 hRo1 ∧
        hMut1.stackFuel = 0 ∧ hRo1.stackFuel = 0 ∧
        (∀ bid i byte, hMut1.bytes (bid, i) = some byte →
          bid = b ∧ ∃ blk, m.blocks b = some blk ∧ blk.domain = .global ∧ i < blk.size ∧ blk.bytes i = byte) ∧
        (∀ bid, hMut1.tokens bid = none) ∧ (∀ bid, hMut1.roStrs bid = none) ∧
        (∀ bid bm, hMut1.blkMeta bid = some bm →
          bid = b ∧ ∃ blk, m.blocks b = some blk ∧ blk.size = bm.size ∧ blk.align = bm.align ∧
            blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges) ∧
        (∀ sym bid, hMut1.globAddrs sym = some bid → sym = g.sym ∧ bid = b ∧ ∃ gty, globals[sym]? = some (b, gty)) ∧
        (∀ k, hMut1.roBytes k = none) ∧ (∀ bid, hMut1.allocBlk bid = none) ∧ (∀ bid, hMut1.blkInfo bid = none) ∧
        (∀ k, hRo1.bytes k = none) ∧ (∀ bid, hRo1.tokens bid = none) ∧
        (∀ bid, hRo1.roStrs bid = none) ∧ (∀ bid, hRo1.allocBlk bid = none) ∧ (∀ bid, hRo1.blkInfo bid = none) ∧
        (∀ bid bm, hRo1.blkMeta bid = some bm →
          bid = b ∧ ∃ blk, m.blocks b = some blk ∧ blk.domain = .global ∧
            blk.size = bm.size ∧ blk.align = bm.align ∧
            blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr ∧ blk.roRanges = bm.roRanges) ∧
        (∀ sym bid, hRo1.globAddrs sym = some bid → sym = g.sym ∧ bid = b ∧ ∃ gty, globals[sym]? = some (b, gty)) ∧
        (∀ bid i byte, hRo1.roBytes (bid, i) = some byte →
          bid = b ∧ ∃ blk, m.blocks b = some blk ∧ blk.domain = .global ∧ i < blk.size ∧ blk.bytes i = byte) ∧
        (isStdioFn 0 = false → g.isConst = true → g.ty.isConst = false →
          ∀ mbs, evalPureConstMemBytes prog.tags g = some mbs →
            ∃ bm, hRo1.globAddrs g.sym = some b ∧ hRo1.blkMeta b = some bm ∧
              bm.size = max 1 (sizeofTy prog.tags g.ty) ∧ bm.perm = .ro ∧
              bm.baseAddr % max 1 (alignofTy prog.tags g.ty) = 0 ∧ mbs.length ≤ bm.size ∧
              ∀ j (hj : j < mbs.length), hRo1.roBytes (b, j) = some (mbs[j]'hj)) := by
      by_cases hroCase : isStdioFn 0 = false ∧ g.isConst = true ∧ g.ty.isConst = false
      · rcases hroCase with ⟨hns0, hc0, htc0⟩
        rw [hns0] at h0
        obtain ⟨bm, rawBs, hrsf, hrb, hrt, hrr, hra, hri, hrm, hrg, hrrob, hheld⟩ := roGlobal_entry_ok hc0 h0
        have hent : c99InitGlobalEntry prog.tags g Heaplet.empty := by
          have hnc : ¬ (sizeofTy prog.tags g.ty.unqual > 0 ∧ (!g.ty.isConst = true → g.isConst = false)) := by
            intro h; have := h.2 (by simp [htc0]); simp [hc0] at this
          rw [c99InitGlobalEntry, ite_of_neg hnc]
        exact ⟨Heaplet.empty, Heaplet.ofRoGlobal g.sym b rawBs bm, hent, Heaplet.compat_emp_left _,
          rfl, hrsf, (fun _ _ _ h => by cases h), (fun _ => rfl), (fun _ => rfl),
          (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
          hrb, hrt, hrr, hra, hri, hrm, hrg, hrrob, fun _ _ _ ubs hubs => ⟨bm, hheld ubs hubs⟩⟩
      · obtain ⟨hMut1, hEnt1, hmsf1, hmb1, hmt1, hmr1, hmm1, hmg1, hmrob1, hma1, hmi1⟩ := build_one_global h0
        exact ⟨hMut1, Heaplet.empty, hEnt1, Heaplet.compat_symm _ _ (Heaplet.compat_emp_left _),
          hmsf1, rfl, hmb1, hmt1, hmr1, hmm1, hmg1, hmrob1, hma1, hmi1,
          (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
          (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h),
          fun hns0 hc0 htc0 => False.elim (hroCase ⟨hns0, hc0, htc0⟩)⟩
    obtain ⟨hMut1, hRo1, hEnt1, hcmr1, hmsf1, hrsf1, hmb1, hmt1, hmr1, hmm1, hmg1, hmrob1, hma1, hmi1,
      hrb1, hrt1, hrr1, hra1, hri1, hrm1, hrg1, hrrob1, hroHeld1⟩ := hOne
    -- Helper: any pair of heaplets where one lives on `b` and the other on `bs'` (with `b ∉ bs'`)
    -- with no tokens/roStrs/allocBlk/blkInfo is compatible.
    have mkCompat : ∀ (x y : Heaplet),
        (∀ bid i byte, x.bytes (bid, i) = some byte → bid = b) →
        (∀ bid i byte, y.bytes (bid, i) = some byte → bid ∈ bs') →
        (∀ bid, x.tokens bid = none) → (∀ bid, x.roStrs bid = none) → (∀ bid, x.allocBlk bid = none) → (∀ bid, x.blkInfo bid = none) →
        (∀ bid, y.tokens bid = none) → (∀ bid, y.roStrs bid = none) → (∀ bid, y.allocBlk bid = none) →
        (∀ bid bm, x.blkMeta bid = some bm → bid = b) →
        (∀ bid bm, y.blkMeta bid = some bm → bid ∈ bs') →
        (∀ sym bid, x.globAddrs sym = some bid → bid = b ∧ ∃ gty, globals[sym]? = some (b, gty)) →
        (∀ sym bid, y.globAddrs sym = some bid → bid ∈ bs' ∧ ∃ gty, globals[sym]? = some (bid, gty)) →
        (∀ bid i byte, x.roBytes (bid, i) = some byte → bid = b) →
        (∀ bid i byte, y.roBytes (bid, i) = some byte → bid ∈ bs') →
        Heaplet.compat x y := by
      intro x y hxb hyb hxt hxr hxa hxi hyt hyr hya hxm hym hxg hyg hxro hyro
      refine ⟨fun ⟨bid, i⟩ => ?_, fun bid => .inl (hxt bid), fun bid => .inl (hxr bid),
        fun bid => ?_, fun sym => ?_, fun ⟨bid, i⟩ => ⟨?_, ?_, ?_⟩,
        ⟨fun bid => ⟨.inl (hxa bid), .inl (hxa bid), .inr (hya bid), .inl (hxa bid), .inr (hya bid),
                     .inl (hxa bid), .inr (hya bid)⟩,
         fun k => ⟨.inl (hxa k.1), .inr (hya k.1)⟩,
         fun bid => .inl (hxi bid)⟩⟩
      · cases hx : x.bytes (bid, i) with
        | none => exact .inl rfl
        | some v1 =>
          right; cases hy : y.bytes (bid, i) with
          | none => rfl
          | some v2 => exact False.elim (hbNotMem (hxb bid i v1 hx ▸ hyb bid i v2 hy))
      · cases hx : x.blkMeta bid with
        | none => exact .inl rfl
        | some m1 =>
          right; left; cases hy : y.blkMeta bid with
          | none => rfl
          | some m2 => exact False.elim (hbNotMem (hxm bid m1 hx ▸ hym bid m2 hy))
      · cases hx : x.globAddrs sym with
        | none => exact .inl rfl
        | some b1 =>
          right; left; cases hy : y.globAddrs sym with
          | none => rfl
          | some b2 =>
            obtain ⟨rfl, _, hgl1⟩ := hxg sym b1 hx
            obtain ⟨hb2Mem, _, hgl2⟩ := hyg sym b2 hy
            rw [hgl1] at hgl2; cases hgl2; exact False.elim (hbNotMem hb2Mem)
      · cases hx : x.roBytes (bid, i) with
        | none => exact .inl rfl
        | some v1 =>
          right; left; cases hy : y.roBytes (bid, i) with
          | none => rfl
          | some v2 => exact False.elim (hbNotMem (hxro bid i v1 hx ▸ hyro bid i v2 hy))
      · cases hx : x.bytes (bid, i) with
        | none => exact .inl rfl
        | some v1 =>
          right; cases hy : y.roBytes (bid, i) with
          | none => rfl
          | some v2 => exact False.elim (hbNotMem (hxb bid i v1 hx ▸ hyro bid i v2 hy))
      · cases hx : x.roBytes (bid, i) with
        | none => exact .inl rfl
        | some v1 =>
          right; cases hy : y.bytes (bid, i) with
          | none => rfl
          | some v2 => exact False.elim (hbNotMem (hxro bid i v1 hx ▸ hyb bid i v2 hy))
    have hcMut : Heaplet.compat hMut1 hMut2 :=
      mkCompat hMut1 hMut2 (fun _ _ _ h => (hmb1 _ _ _ h).1) (fun _ _ _ h => (hmb2 _ _ _ h).1)
        hmt1 hmr1 hma1 hmi1 hmt2 hmr2 hma2 (fun _ _ h => (hmm1 _ _ h).1) (fun _ _ h => (hmm2 _ _ h).1)
        (fun s bid h => let r := hmg1 s bid h; ⟨r.2.1, r.2.2⟩) hmg2
        (fun _ _ _ h => by simp [hmrob1] at h) (fun _ _ _ h => by simp [hmrob2] at h)
    have hcRo : Heaplet.compat hRo1 hRo2 :=
      mkCompat hRo1 hRo2 (fun _ _ _ h => by simp [hrb1] at h) (fun _ _ _ h => by simp [hrb2] at h)
        hrt1 hrr1 hra1 hri1 hrt2 hrr2 hra2 (fun _ _ h => (hrm1 _ _ h).1) (fun _ _ h => (hrm2 _ _ h).1)
        (fun s bid h => let r := hrg1 s bid h; ⟨r.2.1, r.2.2⟩) hrg2
        (fun _ _ _ h => (hrrob1 _ _ _ h).1) (fun _ _ _ h => (hrrob2 _ _ _ h).1)
    have hcM1R2 : Heaplet.compat hMut1 hRo2 :=
      mkCompat hMut1 hRo2 (fun _ _ _ h => (hmb1 _ _ _ h).1) (fun _ _ _ h => by simp [hrb2] at h)
        hmt1 hmr1 hma1 hmi1 hrt2 hrr2 hra2 (fun _ _ h => (hmm1 _ _ h).1) (fun _ _ h => (hrm2 _ _ h).1)
        (fun s bid h => let r := hmg1 s bid h; ⟨r.2.1, r.2.2⟩) hrg2
        (fun _ _ _ h => by simp [hmrob1] at h) (fun _ _ _ h => (hrrob2 _ _ _ h).1)
    have hcR1M2 : Heaplet.compat hRo1 hMut2 :=
      mkCompat hRo1 hMut2 (fun _ _ _ h => by simp [hrb1] at h) (fun _ _ _ h => (hmb2 _ _ _ h).1)
        hrt1 hrr1 hra1 hri1 hmt2 hmr2 hma2 (fun _ _ h => (hrm1 _ _ h).1) (fun _ _ h => (hmm2 _ _ h).1)
        (fun s bid h => let r := hrg1 s bid h; ⟨r.2.1, r.2.2⟩) hmg2
        (fun _ _ _ h => (hrrob1 _ _ _ h).1) (fun _ _ _ h => by simp [hmrob2] at h)
    have hcAll : Heaplet.compat (Heaplet.op hMut1 hMut2) (Heaplet.op hRo1 hRo2) := by
      -- Combine four pairwise-compatible fragments via `compat` fieldwise (disjoint `b` vs `bs'`)
      have hc1 : Heaplet.compat hMut1 (Heaplet.op hRo1 hRo2) := by
        refine ⟨fun k => .inr (by simp [Heaplet.op, Heaplet.optOp, hrb1, hrb2]),
          fun bid => .inl (hmt1 bid), fun bid => .inl (hmr1 bid),
          fun bid => ?_, fun sym => ?_, fun k => ⟨.inl (hmrob1 k), ?_, .inl (hmrob1 k)⟩,
          ⟨fun bid => ⟨.inl (hma1 bid), .inl (hma1 bid), .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2]),
                       .inl (hma1 bid), .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2]),
                       .inl (hma1 bid), .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2])⟩,
           fun k => ⟨.inl (hma1 k.1), .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2])⟩,
           fun bid => .inl (hmi1 bid)⟩⟩
        · exact optOp_agree_right (hcmr1.2.2.2.1 bid) (hcM1R2.2.2.2.1 bid)
        · exact optOp_agree_right (hcmr1.2.2.2.2.1 sym) (hcM1R2.2.2.2.2.1 sym)
        · cases hb : hMut1.bytes k with
          | none => exact .inl rfl
          | some v =>
            have h1 := (hcmr1.2.2.2.2.2.1 k).2.1; rw [hb] at h1
            have h2 := (hcM1R2.2.2.2.2.2.1 k).2.1; rw [hb] at h2
            rcases h1 with h1 | h1; · cases h1
            rcases h2 with h2 | h2; · cases h2
            exact .inr (by simp [Heaplet.op, Heaplet.optOp, h1, h2])
      have hc2 : Heaplet.compat hMut2 (Heaplet.op hRo1 hRo2) := by
        have hcM2R1 := Heaplet.compat_symm _ _ hcR1M2
        refine ⟨fun k => .inr (by simp [Heaplet.op, Heaplet.optOp, hrb1, hrb2]),
          fun bid => .inl (hmt2 bid), fun bid => .inl (hmr2 bid),
          fun bid => ?_, fun sym => ?_, fun k => ⟨.inl (hmrob2 k), ?_, .inl (hmrob2 k)⟩,
          ⟨fun bid => ⟨.inl (hma2 bid), .inl (hma2 bid), .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2]),
                       .inl (hma2 bid), .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2]),
                       .inl (hma2 bid), .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2])⟩,
           fun k => ⟨.inl (hma2 k.1), .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2])⟩,
           fun bid => .inl (hmi2 bid)⟩⟩
        · exact optOp_agree_right (hcM2R1.2.2.2.1 bid) (hcmr2.2.2.2.1 bid)
        · exact optOp_agree_right (hcM2R1.2.2.2.2.1 sym) (hcmr2.2.2.2.2.1 sym)
        · cases hb : hMut2.bytes k with
          | none => exact .inl rfl
          | some v =>
            have h1 := (hcM2R1.2.2.2.2.2.1 k).2.1; rw [hb] at h1
            have h2 := (hcmr2.2.2.2.2.2.1 k).2.1; rw [hb] at h2
            rcases h1 with h1 | h1; · cases h1
            rcases h2 with h2 | h2; · cases h2
            exact .inr (by simp [Heaplet.op, Heaplet.optOp, h1, h2])
      refine ⟨fun k => .inr (by simp [Heaplet.op, Heaplet.optOp, hrb1, hrb2]),
        fun bid => .inl (by simp [Heaplet.op, Heaplet.optOp, hmt1, hmt2]),
        fun bid => .inl (by simp [Heaplet.op, Heaplet.optOp, hmr1, hmr2]),
        fun bid => ?_, fun sym => ?_,
        fun k => ⟨.inl (by simp [Heaplet.op, Heaplet.optOp, hmrob1, hmrob2]), ?_,
                  .inl (by simp [Heaplet.op, Heaplet.optOp, hmrob1, hmrob2])⟩,
        ⟨fun bid => ⟨.inl (by simp [Heaplet.op, Heaplet.optOp, hma1, hma2]),
                     .inl (by simp [Heaplet.op, Heaplet.optOp, hma1, hma2]),
                     .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2]),
                     .inl (by simp [Heaplet.op, Heaplet.optOp, hma1, hma2]),
                     .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2]),
                     .inl (by simp [Heaplet.op, Heaplet.optOp, hma1, hma2]),
                     .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2])⟩,
         fun k => ⟨.inl (by simp [Heaplet.op, Heaplet.optOp, hma1, hma2]),
                   .inr (by simp [Heaplet.op, Heaplet.optOp, hra1, hra2])⟩,
         fun bid => .inl (by simp [Heaplet.op, Heaplet.optOp, hmi1, hmi2])⟩⟩
      · simp only [Heaplet.op, Heaplet.optOp]
        cases h1 : hMut1.blkMeta bid with
        | some v => have := hc1.2.2.2.1 bid; simpa [h1, Heaplet.op, Heaplet.optOp] using this
        | none => have := hc2.2.2.2.1 bid; simpa [Heaplet.op, Heaplet.optOp] using this
      · simp only [Heaplet.op, Heaplet.optOp]
        cases h1 : hMut1.globAddrs sym with
        | some v => have := hc1.2.2.2.2.1 sym; simpa [h1, Heaplet.op, Heaplet.optOp] using this
        | none => have := hc2.2.2.2.2.1 sym; simpa [Heaplet.op, Heaplet.optOp] using this
      · simp only [Heaplet.op, Heaplet.optOp]
        cases h1 : hMut1.bytes k with
        | some v => have := (hc1.2.2.2.2.2.1 k).2.1; simpa [h1, Heaplet.op, Heaplet.optOp] using this
        | none => have := (hc2.2.2.2.2.2.1 k).2.1; simpa [Heaplet.op, Heaplet.optOp] using this
    refine ⟨Heaplet.op hMut1 hMut2, Heaplet.op hRo1 hRo2,
      ⟨hMut1, hMut2, hcMut, rfl, hEnt1, hList2⟩, hcAll,
      by simp [Heaplet.op, hmsf1, hmsf2], by simp [Heaplet.op, hrsf1, hrsf2],
      ?_, fun bid => by simp [Heaplet.op, Heaplet.optOp, hmt1, hmt2],
      fun bid => by simp [Heaplet.op, Heaplet.optOp, hmr1, hmr2],
      ?_, ?_, fun k => by simp [Heaplet.op, Heaplet.optOp, hmrob1, hmrob2],
      fun bid => by simp [Heaplet.op, Heaplet.optOp, hma1, hma2],
      fun bid => by simp [Heaplet.op, Heaplet.optOp, hmi1, hmi2],
      fun k => by simp [Heaplet.op, Heaplet.optOp, hrb1, hrb2],
      fun bid => by simp [Heaplet.op, Heaplet.optOp, hrt1, hrt2],
      fun bid => by simp [Heaplet.op, Heaplet.optOp, hrr1, hrr2],
      fun bid => by simp [Heaplet.op, Heaplet.optOp, hra1, hra2],
      fun bid => by simp [Heaplet.op, Heaplet.optOp, hri1, hri2],
      ?_, ?_, ?_, ?_⟩
    · intro bid i byte hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases h1 : hMut1.bytes (bid, i) with
      | some v =>
        simp only [h1, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, r⟩ := hmb1 bid i v h1; exact ⟨List.mem_cons_self .., r⟩
      | none =>
        simp only [h1] at hget
        obtain ⟨hm, r⟩ := hmb2 bid i byte hget; exact ⟨List.mem_cons_of_mem _ hm, r⟩
    · intro bid bm hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases h1 : hMut1.blkMeta bid with
      | some v =>
        simp only [h1, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, r⟩ := hmm1 bid v h1; exact ⟨List.mem_cons_self .., r⟩
      | none =>
        simp only [h1] at hget
        obtain ⟨hm, r⟩ := hmm2 bid bm hget; exact ⟨List.mem_cons_of_mem _ hm, r⟩
    · intro sym bid hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases h1 : hMut1.globAddrs sym with
      | some v =>
        simp only [h1, Option.some.injEq] at hget; subst hget
        obtain ⟨_, rfl, r⟩ := hmg1 sym v h1; exact ⟨List.mem_cons_self .., r⟩
      | none =>
        simp only [h1] at hget
        obtain ⟨hm, r⟩ := hmg2 sym bid hget; exact ⟨List.mem_cons_of_mem _ hm, r⟩
    · intro bid bm hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases h1 : hRo1.blkMeta bid with
      | some v =>
        simp only [h1, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, r⟩ := hrm1 bid v h1; exact ⟨List.mem_cons_self .., r⟩
      | none =>
        simp only [h1] at hget
        obtain ⟨hm, r⟩ := hrm2 bid bm hget; exact ⟨List.mem_cons_of_mem _ hm, r⟩
    · intro sym bid hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases h1 : hRo1.globAddrs sym with
      | some v =>
        simp only [h1, Option.some.injEq] at hget; subst hget
        obtain ⟨_, rfl, r⟩ := hrg1 sym v h1; exact ⟨List.mem_cons_self .., r⟩
      | none =>
        simp only [h1] at hget
        obtain ⟨hm, r⟩ := hrg2 sym bid hget; exact ⟨List.mem_cons_of_mem _ hm, r⟩
    · intro bid i byte hget
      simp only [Heaplet.op, Heaplet.optOp] at hget
      cases h1 : hRo1.roBytes (bid, i) with
      | some v =>
        simp only [h1, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, r⟩ := hrrob1 bid i v h1; exact ⟨List.mem_cons_self .., r⟩
      | none =>
        simp only [h1] at hget
        obtain ⟨hm, r⟩ := hrrob2 bid i byte hget; exact ⟨List.mem_cons_of_mem _ hm, r⟩
    · intro i hi hns hgc hgtc ubs hubs
      cases i with
      | zero =>
        obtain ⟨bm, hg1, hm1, hsz1, hp1, hba1, hlen1, hbytes1⟩ := hroHeld1 hns hgc hgtc ubs hubs
        refine ⟨b, bm, by simp [Heaplet.op, Heaplet.optOp, hg1],
          by simp [Heaplet.op, Heaplet.optOp, hm1], hsz1, hp1, hba1, hlen1, fun j hj => ?_⟩
        simp [Heaplet.op, Heaplet.optOp, hbytes1 j hj]
      | succ i' =>
        have hi' : i' < gs'.length := Nat.lt_of_succ_lt_succ hi
        obtain ⟨b', bm', hg2, hm2, hsz2, hp2, hba2, hlen2, hbytes2⟩ :=
          hroHeld2 i' hi' hns hgc hgtc ubs hubs
        have hb'Mem : b' ∈ bs' := (hrg2 _ _ hg2).1
        have hneB : b' ≠ b := fun heq => hbNotMem (heq ▸ hb'Mem)
        have hga1None : hRo1.globAddrs (gs'[i']'hi').sym = none := by
          cases h1 : hRo1.globAddrs (gs'[i']'hi').sym with
          | none => rfl
          | some b1 =>
            obtain ⟨_, rfl, _, hgl1⟩ := hrg1 _ b1 h1
            obtain ⟨_, _, hgl2⟩ := hrg2 _ b' hg2
            rw [hgl1] at hgl2; cases hgl2; exact False.elim (hneB rfl)
        have hbm1None : hRo1.blkMeta b' = none := by
          cases h1 : hRo1.blkMeta b' with
          | none => rfl
          | some bm1 => exact False.elim (hneB (hrm1 b' bm1 h1).1)
        refine ⟨b', bm', by simp [Heaplet.op, Heaplet.optOp, hga1None, hg2],
          by simp [Heaplet.op, Heaplet.optOp, hbm1None, hm2], hsz2, hp2, hba2, hlen2, fun j hj => ?_⟩
        have hrob1None : hRo1.roBytes (b', j) = none := by
          cases h1 : hRo1.roBytes (b', j) with
          | none => rfl
          | some v1 => exact False.elim (hneB (hrrob1 b' j v1 h1).1)
        simp [Heaplet.op, Heaplet.optOp, hrob1None, hbytes2 j hj]

/-- Mint `(hGlobs, hRo)` from `GlobalInitOk`: `hGlobs` backs `c99InitialGlobals prog` (mutable
globals) and `hRo` backs `RoGlobalsHeld prog hRo` (permanent read-only `const` global tables). -/
theorem c99InitialGlobals_withRo_of_globalInitOk {prog : Program} {globals : GlobalAddrEnv} {m : Mem}
    {fuel : Nat}
    (hstack : m.stackDepth + fuel ≤ m.maxStackDepth)
    (hglob : Eval.GlobalInitOk prog globals m) :
    ∃ hGlobs hRo,
      c99InitialGlobals prog hGlobs ∧
      RoGlobalsHeld prog hRo ∧
      Heaplet.compat hGlobs (Heaplet.ofStackSnapshot m) ∧
      Heaplet.compat (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m)) ∧
      Heaplet.compat (Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m))) hRo ∧
      Heaplet.Holds globals m
        (Heaplet.op (Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m))) hRo) := by
  rcases hglob with ⟨bs, hlen, hnodup, hobj⟩
  obtain ⟨hGlobs, hRo, hGProp, hcMR, hmsf, hrsf, hmb, hmt, hmr, hmm, hmg, hmrob, hma, hmi,
    hrb, hrt, hrr, hra, hri, hrm, hrg, hrrob, hroHeld⟩ :=
    build_ro_globals_list (Core.allInitGlobals prog) bs (fun i => decide (prog.globals.length ≤ i)) hlen hnodup hobj
  have hRoProp : RoGlobalsHeld prog hRo := by
    intro g hgMem hgc hgtc ubs hubs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgMem
    have hiAll : i < (Core.allInitGlobals prog).length := by
      simp [Core.allInitGlobals]; omega
    have hget : (Core.allInitGlobals prog)[i]'hiAll = prog.globals[i]'hi := by
      simp [Core.allInitGlobals, List.getElem_append_left hi]
    have hns : decide (prog.globals.length ≤ i) = false := by simp; omega
    have hres := hroHeld i hiAll hns (by rwa [hget]) (by rwa [hget]) ubs (by rwa [hget])
    simpa [hget] using hres
  have hcGS : Heaplet.compat hGlobs (Heaplet.ofStackSnapshot m) := by
    refine ⟨fun _ => .inr rfl, fun _ => .inr rfl, fun _ => .inr (.inl rfl),
      fun _ => .inr (.inl rfl), fun _ => .inr (.inl rfl), fun ⟨bid, i⟩ => ⟨.inl (hmrob _), ?_, .inl (hmrob _)⟩,
      ⟨fun bid => ⟨.inl (hma bid), .inl (hma bid), .inr rfl, .inl (hma bid), .inr rfl,
                   .inl (hma bid), .inr rfl⟩,
       fun k => ⟨.inl (hma k.1), .inr rfl⟩,
       fun bid => .inl (hmi bid)⟩⟩
    cases hb : hGlobs.bytes (bid, i) with
    | none => exact .inl rfl
    | some byte =>
      right
      obtain ⟨_, blk, hblk, hdom, _, _⟩ := hmb bid i byte hb
      have hne : (AllocDomain.global == AllocDomain.stack) = false := rfl
      simp [Heaplet.ofStackSnapshot, Heaplet.empty, hblk, hdom, hne]
  have hcF : Heaplet.compat (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m)) :=
    compat_ofStackFuel_left fuel _
  have hcH0Ro : Heaplet.compat
      (Heaplet.op (Heaplet.ofStackFuel fuel) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m))) hRo := by
    refine ⟨fun k => .inr (hrb k), fun bid => .inr (hrt bid), fun bid => .inr (.inl (hrr bid)),
      fun bid => ?_, fun sym => ?_, fun ⟨bid, i⟩ => ⟨?_, ?_, ?_⟩,
      ⟨fun bid => ⟨.inr (hra bid), .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hma]),
                   .inr (hra bid), .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hma]),
                   .inr (hra bid), .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hma]),
                   .inr (hra bid)⟩,
       fun k => ⟨.inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hma]),
                 .inr (hra k.1)⟩,
       fun bid => .inr (.inl (hri bid))⟩⟩
    · have := hcMR.2.2.2.1 bid
      simpa [Heaplet.op, optOp_none_left, optOp_none_right, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] using this
    · have := hcMR.2.2.2.2.1 sym
      simpa [Heaplet.op, optOp_none_left, optOp_none_right, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] using this
    · cases h1 : hRo.roBytes (bid, i) with
      | none => exact .inr (.inl rfl)
      | some byte =>
        left
        obtain ⟨_, blk, hblk, hdom, _, _⟩ := hrrob bid i byte h1
        have hne : (AllocDomain.global == AllocDomain.stack) = false := rfl
        simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hmrob, hblk, hdom, hne]
    · have := (hcMR.2.2.2.2.2.1 (bid, i)).2.1
      simpa [Heaplet.op, optOp_none_left, optOp_none_right, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] using this
    · exact .inr (hrb (bid, i))
  refine ⟨hGlobs, hRo, hGProp, hRoProp, hcGS, hcF, hcH0Ro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Heaplet.op, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hmsf, hrsf]; omega
  · intro bid i byte hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] at hget
    cases hb : hGlobs.bytes (bid, i) with
    | none => simp [hb, hrb] at hget
    | some b1 =>
      simp only [hb, Option.some.injEq] at hget; subst hget
      obtain ⟨_, blk, hblk, _, hiLt, hbeq⟩ := hmb bid i b1 hb
      exact ⟨blk, hblk, hiLt, hbeq⟩
  · intro bid dom hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hmt, hrt] at hget
  · intro bid rbs hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hmr, hrr] at hget
  · intro bid bm hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] at hget
    cases hm : hGlobs.blkMeta bid with
    | some bm1 =>
      simp only [hm, Option.some.injEq] at hget; subst hget
      exact (hmm bid bm1 hm).2
    | none =>
      simp only [hm] at hget
      obtain ⟨_, blk, hblk, _, hrest⟩ := hrm bid bm hget
      exact ⟨blk, hblk, hrest⟩
  · intro sym bid hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty] at hget
    cases hg : hGlobs.globAddrs sym with
    | some bid1 =>
      simp only [hg, Option.some.injEq] at hget; subst hget
      exact (hmg sym bid1 hg).2
    | none =>
      simp only [hg] at hget
      exact (hrg sym bid hget).2
  · intro bid i byte hget
    cases hst : (Heaplet.ofStackSnapshot m).roBytes (bid, i) with
    | some b1 =>
      simp only [Heaplet.op, Heaplet.ofStackFuel, Heaplet.empty, hmrob, hst,
        Heaplet.optOp, Option.some.injEq] at hget
      subst hget
      simp only [Heaplet.ofStackSnapshot] at hst
      cases hblk : m.blocks bid with
      | none => simp [hblk] at hst
      | some blk =>
        simp only [hblk] at hst
        split at hst
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; cases hst
          exact ⟨blk, rfl, hc.2, rfl⟩
        · cases hst
    | none =>
      simp only [Heaplet.op, optOp_none_left, Heaplet.ofStackFuel, Heaplet.empty, hmrob, hst] at hget
      obtain ⟨_, blk, hblk, _, hiLt, hbeq⟩ := hrrob bid i byte hget
      exact ⟨blk, hblk, hiLt, hbeq⟩
  · intro bid dom bm hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hma, hra] at hget
  · intro bid bm hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, Heaplet.empty, hmi, hri] at hget

/-! ## 7. General Byte-Slice, Exclusive Block, Shared Block & Rich Expression Soundness -/

/-- Exclusive full-block ownership (allocator domain + size + RW metadata; owns no bytes). -/
def c99BlockOwned (b : Nat) (dom : AllocDomain) (sz : Nat) : IProp Heaplet :=
  fun h =>
    ∃ bm : BlockMeta,
      bm.size = sz ∧ bm.perm = .rw ∧ bm.roRanges = [] ∧ 0 < bm.align ∧
      (dom = .libcHeap → bm.align = 16 ∧ bm.baseAddr % 16 = 0) ∧
      h = Heaplet.ofAllocBlk b dom bm

/-- Persistent/duplicable shared block metadata for non-deallocatable caller buffers. -/
def c99SharedBlock (b : Nat) (sz : Nat) (writable : Bool) : IProp Heaplet :=
  fun h =>
    ∃ bm : BlockMeta, bm.size = sz ∧ (writable = true → bm.perm = .rw ∧ bm.roRanges = []) ∧
      h = Heaplet.ofBlkMeta b bm

/-- Concrete matching between a logical byte list `List (Option UInt8)` and machine `List MemByte`. -/
def bytesMatch (bs : List (Option UInt8)) (raw : List MemByte) : Prop :=
  raw.length = bs.length ∧
  ∀ i (hi : i < bs.length),
    match bs[i]'hi with
    | none => True
    | some byte => raw[i]? = some (.byte byte)

/-- Exclusive byte-granular memory slice (no block metadata — composes freely with both
`c99BlockOwned` and `c99SharedBlock`). -/
def c99ByteSlice (b : Nat) (off : Int) (bs : List (Option UInt8)) : IProp Heaplet :=
  fun h =>
    0 ≤ off ∧ ∃ raw : List MemByte, bytesMatch bs raw ∧ h = Heaplet.ofBytesOnly b off.toNat raw

/-- Upward-closed block-liveness witness in a `Heaplet`. -/
def c99LivePtr (p : AbsVal) : IProp Heaplet :=
  fun h =>
    ∃ b off lo hi bm,
      p = .ptr b off lo hi ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat ≤ hi ∧ hi ≤ bm.size ∧
      (h.blkMeta b = some bm ∨ ∃ dom, h.allocBlk b = some (dom, bm))

/-- Upward-closed writable-block certificate (`bm.size = sz ∧ bm.perm = .rw ∧ bm.roRanges = []`). -/
def c99WritableBlock (b : Nat) (sz : Nat) : IProp Heaplet :=
  fun h =>
    ∃ bm, bm.size = sz ∧ bm.perm = .rw ∧ bm.roRanges = [] ∧
      (h.blkMeta b = some bm ∨ ∃ dom, h.allocBlk b = some (dom, bm))

/-- Upward-closed readable-block certificate (`bm.size = sz`). -/
def c99ReadableBlock (b : Nat) (sz : Nat) : IProp Heaplet :=
  fun h =>
    ∃ bm, bm.size = sz ∧
      (h.blkMeta b = some bm ∨ ∃ dom, h.allocBlk b = some (dom, bm))

theorem c99ByteSlice_nil_intro (b : Nat) (off : Int) (hoff : 0 ≤ off) :
    IProp.entails (@IProp.emp Heaplet _) (c99ByteSlice b off []) := by
  intro h heq
  change h = Heaplet.empty at heq
  subst heq
  exact ⟨hoff, [], ⟨rfl, fun i hi => by cases hi⟩, (Heaplet.ofBytesOnly_nil b off.toNat).symm⟩

theorem c99ByteSlice_nil_elim (b : Nat) (off : Int) :
    IProp.entails (c99ByteSlice b off []) (@IProp.emp Heaplet _) := by
  intro h h0
  rcases h0 with ⟨_, raw, ⟨hlen, _⟩, rfl⟩
  cases raw with
  | nil => exact Heaplet.ofBytesOnly_nil b off.toNat
  | cons _ _ => simp at hlen

theorem c99ByteSlice_split (b : Nat) (off : Int) (xs ys : List (Option UInt8)) :
    IProp.entails (c99ByteSlice b off (xs ++ ys))
      (@IProp.sep Heaplet _ (c99ByteSlice b off xs) (c99ByteSlice b (off + xs.length) ys)) := by
  intro h h0
  rcases h0 with ⟨hoff, raw, ⟨hlen, hmatch⟩, rfl⟩
  have hlenApp : raw.length = xs.length + ys.length := by simpa [List.length_append] using hlen
  let r1 := raw.take xs.length
  let r2 := raw.drop xs.length
  have hr1Len : r1.length = xs.length := by simp [r1]; omega
  have hr2Len : r2.length = ys.length := by simp [r2]; omega
  have hrawEq : raw = r1 ++ r2 := (List.take_append_drop xs.length raw).symm
  have hoff2 : (off + xs.length).toNat = off.toNat + r1.length := by omega
  refine ⟨Heaplet.ofBytesOnly b off.toNat r1, Heaplet.ofBytesOnly b (off + xs.length).toNat r2,
    ?_, ?_, ?_, ?_⟩
  · rw [hoff2]; exact Heaplet.compat_ofBytesOnly_append b off.toNat r1 r2
  · change Heaplet.ofBytesOnly b off.toNat raw =
      Heaplet.op (Heaplet.ofBytesOnly b off.toNat r1) (Heaplet.ofBytesOnly b (off + xs.length).toNat r2)
    rw [hoff2, ← Heaplet.ofBytesOnly_append, ← hrawEq]
  · refine ⟨hoff, r1, ⟨hr1Len, fun i hi => ?_⟩, rfl⟩
    have hiAll : i < (xs ++ ys).length := by simp; omega
    have hm := hmatch i hiAll
    rw [List.getElem_append_left hi] at hm
    cases hxs : xs[i]'hi with
    | none => trivial
    | some byte =>
      rw [hxs] at hm
      simp only [r1, List.getElem?_take, hi, ↓reduceIte, hm]
  · refine ⟨by omega, r2, ⟨hr2Len, fun i hi => ?_⟩, rfl⟩
    have hiAll : xs.length + i < (xs ++ ys).length := by simp; omega
    have hm := hmatch (xs.length + i) hiAll
    have hge : xs.length ≤ xs.length + i := Nat.le_add_right _ _
    rw [List.getElem_append_right hge] at hm
    have hsub : xs.length + i - xs.length = i := Nat.add_sub_cancel_left _ _
    simp only [hsub] at hm
    cases hys : ys[i]'hi with
    | none => trivial
    | some byte =>
      rw [hys] at hm
      simp only [r2, List.getElem?_drop, hm]

theorem c99ByteSlice_merge (b : Nat) (off : Int) (xs ys : List (Option UInt8)) :
    IProp.entails
      (@IProp.sep Heaplet _ (c99ByteSlice b off xs) (c99ByteSlice b (off + xs.length) ys))
      (c99ByteSlice b off (xs ++ ys)) := by
  intro h h0
  rcases h0 with ⟨h1, h2, _, heq, ⟨hoff, r1, ⟨hr1Len, hm1⟩, rfl⟩, ⟨_, r2, ⟨hr2Len, hm2⟩, rfl⟩⟩
  have hoff2 : (off + xs.length).toNat = off.toNat + r1.length := by omega
  refine ⟨hoff, r1 ++ r2, ⟨by simp [hr1Len, hr2Len], fun i hi => ?_⟩, ?_⟩
  · by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt]
      have h1' := hm1 i hlt
      cases hxs : xs[i]'hlt with
      | none => trivial
      | some byte =>
        rw [hxs] at h1'
        rw [List.getElem?_append_left (by omega)]
        exact h1'
    · have hge : xs.length ≤ i := by omega
      have hj : i - xs.length < ys.length := by simp at hi; omega
      rw [List.getElem_append_right hge]
      have h2' := hm2 (i - xs.length) hj
      cases hys : ys[i - xs.length]'hj with
      | none => trivial
      | some byte =>
        rw [hys] at h2'
        rw [List.getElem?_append_right (by omega), hr1Len]
        exact h2'
  · rw [heq, hoff2]
    exact (Heaplet.ofBytesOnly_append b off.toNat r1 r2).symm

theorem c99ByteSlice_weaken (b : Nat) (off : Int) (bs : List (Option UInt8)) :
    IProp.entails (c99ByteSlice b off bs) (c99ByteSlice b off (bs.map fun _ => none)) := by
  intro h h0
  rcases h0 with ⟨hoff, raw, ⟨hlen, _⟩, rfl⟩
  exact ⟨hoff, raw, ⟨by simpa using hlen, fun i hi => by simp⟩, rfl⟩

theorem c99SharedBlock_dup (b : Nat) (sz : Nat) (w : Bool) :
    IProp.entails (c99SharedBlock b sz w) (@IProp.sep Heaplet _ (c99SharedBlock b sz w) (c99SharedBlock b sz w)) := by
  intro h h0
  rcases h0 with ⟨bm, hsz, hw, rfl⟩
  have hc : Heaplet.compat (Heaplet.ofBlkMeta b bm) (Heaplet.ofBlkMeta b bm) :=
    ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
     fun _ => .inr (.inr rfl), fun _ => .inl rfl, fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
     ⟨fun _ => ⟨.inl rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl⟩,
      fun _ => ⟨.inl rfl, .inr rfl⟩,
      fun _ => .inl rfl⟩⟩
  exact ⟨Heaplet.ofBlkMeta b bm, Heaplet.ofBlkMeta b bm, hc, (Heaplet.op_ofBlkMeta_self b bm).symm,
    ⟨bm, hsz, hw, rfl⟩, ⟨bm, hsz, hw, rfl⟩⟩

theorem c99SharedBlock_weaken_ro (b : Nat) (sz : Nat) :
    IProp.entails (c99SharedBlock b sz true) (c99SharedBlock b sz false) :=
  fun _ ⟨bm, hsz, _, heq⟩ => ⟨bm, hsz, (fun h => by cases h), heq⟩

theorem c99ValidPtr_livePtr (p : AbsVal) :
    IProp.entails (c99ValidPtr p) (c99LivePtr p) := by
  intro h h0
  rcases h0 with ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, rfl⟩
  exact ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, .inl (by simp [Heaplet.ofBlkMeta])⟩

theorem c99BlockOwned_writable (b : Nat) (dom : AllocDomain) (sz : Nat) :
    IProp.entails (c99BlockOwned b dom sz) (c99WritableBlock b sz) := by
  intro h h0
  rcases h0 with ⟨bm, hsz, hrw, hro, _, _, rfl⟩
  exact ⟨bm, hsz, hrw, hro, .inr ⟨dom, by simp [Heaplet.ofAllocBlk]⟩⟩

theorem c99SharedBlock_writable (b : Nat) (sz : Nat) :
    IProp.entails (c99SharedBlock b sz true) (c99WritableBlock b sz) := by
  intro h h0
  rcases h0 with ⟨bm, hsz, hrw, rfl⟩
  exact ⟨bm, hsz, (hrw rfl).1, (hrw rfl).2, .inl (by simp [Heaplet.ofBlkMeta])⟩

theorem c99SharedBlock_readable (b : Nat) (sz : Nat) (w : Bool) :
    IProp.entails (c99SharedBlock b sz w) (c99ReadableBlock b sz) := by
  intro h h0
  rcases h0 with ⟨bm, hsz, _, rfl⟩
  exact ⟨bm, hsz, .inl (by simp [Heaplet.ofBlkMeta])⟩

theorem c99Writable_readable (b : Nat) (sz : Nat) :
    IProp.entails (c99WritableBlock b sz) (c99ReadableBlock b sz) :=
  fun _ ⟨bm, hsz, _, _, hbm⟩ => ⟨bm, hsz, hbm⟩

theorem c99Readable_livePtr (b : Nat) (sz : Nat) (off : Int) (lo hi : Nat)
    (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat ≤ hi) (hsz : hi ≤ sz) :
    IProp.entails (c99ReadableBlock b sz) (c99LivePtr (.ptr b off lo hi)) := by
  intro h ⟨bm, hbmSz, hbm⟩
  exact ⟨b, off, lo, hi, bm, rfl, hoff, hlo, hhi, by omega, hbm⟩

private theorem blkMeta_or_allocBlk_op_left {h1 h2 : Heaplet} {b : BlockId} {bm : BlockMeta}
    (h : h1.blkMeta b = some bm ∨ ∃ dom, h1.allocBlk b = some (dom, bm)) :
    (Heaplet.op h1 h2).blkMeta b = some bm ∨ ∃ dom, (Heaplet.op h1 h2).allocBlk b = some (dom, bm) := by
  rcases h with hm | ⟨dom, ha⟩
  · exact .inl (by simp [Heaplet.op, Heaplet.optOp, hm])
  · exact .inr ⟨dom, by simp [Heaplet.op, Heaplet.optOp, ha]⟩

private theorem blkMeta_or_allocBlk_op_right {h1 h2 : Heaplet} {b : BlockId} {bm : BlockMeta}
    (hc : Heaplet.compat h1 h2)
    (h : h2.blkMeta b = some bm ∨ ∃ dom, h2.allocBlk b = some (dom, bm)) :
    (Heaplet.op h1 h2).blkMeta b = some bm ∨ ∃ dom, (Heaplet.op h1 h2).allocBlk b = some (dom, bm) := by
  rw [Heaplet.op_comm h1 h2 hc]
  exact blkMeta_or_allocBlk_op_left h

theorem c99LivePtr_mono_left (p : AbsVal) (h1 h2 : Heaplet) (_hc : Heaplet.compat h1 h2)
    (hl : c99LivePtr p h1) : c99LivePtr p (Heaplet.op h1 h2) := by
  rcases hl with ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, hbm⟩
  exact ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, blkMeta_or_allocBlk_op_left hbm⟩

theorem c99LivePtr_mono_right (p : AbsVal) (h1 h2 : Heaplet) (hc : Heaplet.compat h1 h2)
    (hl : c99LivePtr p h2) : c99LivePtr p (Heaplet.op h1 h2) := by
  rcases hl with ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, hbm⟩
  exact ⟨b, off, lo, hi, bm, hp, hoff, hlo, hhi, hsz, blkMeta_or_allocBlk_op_right hc hbm⟩

theorem c99Writable_mono_left (b sz : Nat) (h1 h2 : Heaplet) (_hc : Heaplet.compat h1 h2)
    (hw : c99WritableBlock b sz h1) : c99WritableBlock b sz (Heaplet.op h1 h2) := by
  rcases hw with ⟨bm, hsz, hrw, hro, hbm⟩
  exact ⟨bm, hsz, hrw, hro, blkMeta_or_allocBlk_op_left hbm⟩

theorem c99Writable_mono_right (b sz : Nat) (h1 h2 : Heaplet) (hc : Heaplet.compat h1 h2)
    (hw : c99WritableBlock b sz h2) : c99WritableBlock b sz (Heaplet.op h1 h2) := by
  rcases hw with ⟨bm, hsz, hrw, hro, hbm⟩
  exact ⟨bm, hsz, hrw, hro, blkMeta_or_allocBlk_op_right hc hbm⟩

theorem c99Readable_mono_left (b sz : Nat) (h1 h2 : Heaplet) (_hc : Heaplet.compat h1 h2)
    (hr : c99ReadableBlock b sz h1) : c99ReadableBlock b sz (Heaplet.op h1 h2) := by
  rcases hr with ⟨bm, hsz, hbm⟩
  exact ⟨bm, hsz, blkMeta_or_allocBlk_op_left hbm⟩

theorem c99Readable_mono_right (b sz : Nat) (h1 h2 : Heaplet) (hc : Heaplet.compat h1 h2)
    (hr : c99ReadableBlock b sz h2) : c99ReadableBlock b sz (Heaplet.op h1 h2) := by
  rcases hr with ⟨bm, hsz, hbm⟩
  exact ⟨bm, hsz, blkMeta_or_allocBlk_op_right hc hbm⟩

/-- Extract concrete `m.blocks b = some blk` from `c99ReadableBlock` under `Heaplet.Holds`. -/
theorem holds_of_c99ReadableBlock {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet} {b sz : Nat}
    (hholds : Heaplet.Holds globals m (Heaplet.op h F))
    (hr : c99ReadableBlock b sz h) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = sz := by
  rcases hr with ⟨bm, rfl, hbm⟩
  rcases blkMeta_or_allocBlk_op_left (h2 := F) hbm with hm | ⟨dom, ha⟩
  · obtain ⟨blk, hblk, hsz, _⟩ := hholds.2.2.2.2.1 b bm hm
    exact ⟨blk, hblk, hsz⟩
  · obtain ⟨_, blk, hblk, _, hsz, _⟩ := hholds.2.2.2.2.2.2.2.1 b dom bm ha
    exact ⟨blk, hblk, hsz⟩

/-- Extract concrete `m.blocks b = some blk ∧ blk.perm = .rw ∧ blk.roRanges = []` from `c99WritableBlock`. -/
theorem holds_of_c99WritableBlock {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet} {b sz : Nat}
    (hholds : Heaplet.Holds globals m (Heaplet.op h F))
    (hw : c99WritableBlock b sz h) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = sz ∧ blk.perm = .rw ∧ blk.roRanges = [] := by
  rcases hw with ⟨bm, rfl, hrw, hro, hbm⟩
  rcases blkMeta_or_allocBlk_op_left (h2 := F) hbm with hm | ⟨dom, ha⟩
  · obtain ⟨blk, hblk, hsz, _, hperm, _, hblkRo⟩ := hholds.2.2.2.2.1 b bm hm
    exact ⟨blk, hblk, hsz, hperm.trans hrw, hblkRo.trans hro⟩
  · obtain ⟨_, blk, hblk, _, hsz, _, hperm, _, hblkRo⟩ := hholds.2.2.2.2.2.2.2.1 b dom bm ha
    exact ⟨blk, hblk, hsz, hperm.trans hrw, hblkRo⟩

/-- Extract concrete `m.blocks b = some blk ∧ hi ≤ blk.size` from `c99LivePtr` under `Heaplet.Holds`. -/
theorem holds_of_c99LivePtr {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet} {b : Nat} {off : Int} {lo hi : Nat}
    (hholds : Heaplet.Holds globals m (Heaplet.op h F))
    (hl : c99LivePtr (.ptr b off lo hi) h) :
    ∃ blk, m.blocks b = some blk ∧ hi ≤ blk.size := by
  rcases hl with ⟨b', off', lo', hi', bm, heq, _, _, _, hsz, hbm⟩
  cases heq
  rcases blkMeta_or_allocBlk_op_left (h2 := F) hbm with hm | ⟨dom, ha⟩
  · obtain ⟨blk, hblk, hbSz, _⟩ := hholds.2.2.2.2.1 b bm hm
    exact ⟨blk, hblk, by omega⟩
  · obtain ⟨_, blk, hblk, _, hbSz, _⟩ := hholds.2.2.2.2.2.2.2.1 b dom bm ha
    exact ⟨blk, hblk, by omega⟩

theorem evalPtrAdd_sound {tags : TypeEnv} {m : Mem}
    {sp : Val} {ap ap' : AbsVal} {elemTy : CTy} {idx : Int} {blk : Block}
    {b : Nat} {off : Int} {lo hi : Nat}
    (hto : toAbsVal sp = some ap)
    (hap : ap = .ptr b off lo hi)
    (hblk : m.blocks b = some blk)
    (hhiSz : hi ≤ blk.size)
    (hadd : PureEval.evalPtrAdd tags ap elemTy idx = some ap') :
    ∃ sp', Eval.evalPtrAdd tags m sp elemTy idx = some sp' ∧ toAbsVal sp' = some ap' := by
  subst hap
  cases sp with
  | ptr b' so ssub =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at hto
    rcases hto with ⟨rfl, rfl, rfl, rfl⟩
    simp only [PureEval.evalPtrAdd] at hadd
    split at hadd
    · rename_i hcond
      cases hadd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hge0, hlt63⟩, hlo, hhi⟩
      have hnewToInt : (Int64.ofInt (so.toInt + idx * (max 1 (sizeofTy tags elemTy) : Int))).toInt =
          so.toInt + idx * (max 1 (sizeofTy tags elemTy) : Int) := by
        have h1 : (Int64.ofInt (so.toInt + idx * (max 1 (sizeofTy tags elemTy) : Int))).toInt =
            (BitVec.ofInt 64 (so.toInt + idx * (max 1 (sizeofTy tags elemTy) : Int))).toInt := rfl
        rw [h1, BitVec.toInt_ofInt]
        change Int.bmod _ (2 ^ 64 : Nat) = _
        exact Int.bmod_eq_of_le (by omega) (by omega)
      unfold Eval.evalPtrAdd Eval.evalPtrAddWith
      by_cases hcz : (idx == 0) = true
      · simp only [hcz, ↓reduceIte, hblk, Option.map_some]
        have hidx0 : idx = 0 := eq_of_beq hcz
        subst hidx0
        simp only [Int.zero_mul, Int.add_zero] at hge0 hlo hhi ⊢
        have hguard : (decide (0 ≤ so.toInt) && decide (ssub.lo ≤ so.toInt.toNat ∧ so.toInt.toNat ≤ ssub.hi ∧ ssub.hi ≤ blk.size)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hge0, hlo, hhi, hhiSz⟩
        simp only [hguard, ↓reduceIte]
        exact ⟨.ptr b' so ssub, rfl, rfl⟩
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte, hblk, Option.map_some, bind, Option.bind, guard, pure, Pure.pure]
        have hguard : (decide (0 ≤ so.toInt + idx * (max 1 (sizeofTy tags elemTy) : Int)) &&
            decide (ssub.lo ≤ (so.toInt + idx * (max 1 (sizeofTy tags elemTy) : Int)).toNat ∧
              (so.toInt + idx * (max 1 (sizeofTy tags elemTy) : Int)).toNat ≤ ssub.hi ∧ ssub.hi ≤ blk.size)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hge0, hlo, hhi, hhiSz⟩
        simp only [hguard, ↓reduceIte]
        refine ⟨.ptr b' (Int64.ofInt (so.toInt + idx * (max 1 (sizeofTy tags elemTy) : Int))) ssub, rfl, ?_⟩
        simp only [toAbsVal, hnewToInt]
    · cases hadd
  | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ =>
    simp [toAbsVal] at hto

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup_cons] at h
    cases hka : (k == a) with
    | true =>
      have hkEq : k = a := eq_of_beq hka
      subst hkEq
      simp only [hka, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    | false =>
      simp only [hka] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_some h)

theorem evalRichExpr_sound {prog : Program} {locals : LocalEnv}
    {addrLocals : LocalAddrEnv} {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {env : AbsEnv} {strs : List (List UInt8 × AbsVal)}
    (hag : EnvAgree env locals)
    (haddr : AddrEnvAgree env addrLocals)
    (hholds : Heaplet.Holds globals m (Heaplet.op h F))
    (hstrs : ∀ bs v, (bs, v) ∈ strs →
      ∃ b, v = .ptr b 0 0 (bs.length + 1) ∧ m.hasRoCStr b bs) :
    ∀ {e : Expr} {av : AbsVal} {livePtrs : List AbsVal} {exactBlks : List (Nat × Nat)},
      PureEval.evalRichExpr prog.tags env strs e = some (av, livePtrs, exactBlks) →
      (∀ p ∈ livePtrs, c99LivePtr p h) →
      (∀ b sz, (b, sz) ∈ exactBlks → c99ReadableBlock b sz h) →
      ∃ sv, Eval.evalExpr prog locals addrLocals globals m e = some sv ∧ toAbsVal sv = some av
  | .strLit bs, av, livePtrs, exactBlks, hev, _, _ => by
    simp only [PureEval.evalRichExpr, Option.map_eq_some_iff, Prod.mk.injEq] at hev
    obtain ⟨v, hlk, rfl, rfl, rfl⟩ := hev
    have hmem : (bs, v) ∈ strs := mem_of_lookup_some hlk
    obtain ⟨b, rfl, hpool, blk, hblk, _, _, hsz, _, _⟩ := hstrs bs v hmem
    refine ⟨.ptr b 0 (Mem.fullSubObj blk), by simp [Eval.evalExpr, hpool, hblk], ?_⟩
    simp [toAbsVal, Mem.fullSubObj, hsz]
  | .addrOfLocal name _, av, livePtrs, exactBlks, hev, _, hblks => by
    simp only [PureEval.evalRichExpr, Option.map_eq_some_iff, Prod.mk.injEq] at hev
    obtain ⟨⟨b, sz⟩, hlk, rfl, rfl, rfl⟩ := hev
    obtain ⟨ty, haddrLk⟩ := haddr name b sz hlk
    obtain ⟨blk, hblk, hsz⟩ := holds_of_c99ReadableBlock hholds (hblks b sz (List.mem_singleton.mpr rfl))
    refine ⟨.ptr b 0 (Mem.fullSubObj blk), by simp [Eval.evalExpr, haddrLk, hblk], ?_⟩
    simp [toAbsVal, Mem.fullSubObj, hsz]
  | .ptrAdd base elemTy idx, av, livePtrs, exactBlks, hev, hlive, hblks => by
    simp only [PureEval.evalRichExpr, bind, Option.bind, pure, Pure.pure] at hev
    cases hb : PureEval.evalRichExpr prog.tags env strs base with
    | none => simp [hb] at hev
    | some p1 =>
      rcases p1 with ⟨vp, req1, blks1⟩
      simp only [hb] at hev
      cases hi : PureEval.evalRichExpr prog.tags env strs idx with
      | none => simp [hi] at hev
      | some p2 =>
        rcases p2 with ⟨vi, req2, blks2⟩
        simp only [hi] at hev
        cases hai : PureEval.asInt? vi with
        | none => simp [hai] at hev
        | some pi =>
          rcases pi with ⟨ki, ni⟩
          simp only [hai] at hev
          cases hpa : PureEval.evalPtrAdd prog.tags vp elemTy ni with
          | none => simp [hpa] at hev
          | some vp' =>
            simp only [hpa, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hliveBase : c99LivePtr vp h := hlive vp (List.mem_cons_self ..)
            have hlive1 : ∀ p ∈ req1, c99LivePtr p h := fun p hp =>
              hlive p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
            have hlive2 : ∀ p ∈ req2, c99LivePtr p h := fun p hp =>
              hlive p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
            have hblks1 : ∀ b sz, (b, sz) ∈ blks1 → c99ReadableBlock b sz h := fun b sz hp =>
              hblks b sz (List.mem_append_left _ hp)
            have hblks2 : ∀ b sz, (b, sz) ∈ blks2 → c99ReadableBlock b sz h := fun b sz hp =>
              hblks b sz (List.mem_append_right _ hp)
            obtain ⟨svp, hsep, htop⟩ := evalRichExpr_sound (addrLocals := addrLocals) hag haddr hholds hstrs hb hlive1 hblks1
            obtain ⟨svi, hsei, htoi⟩ := evalRichExpr_sound (addrLocals := addrLocals) hag haddr hholds hstrs hi hlive2 hblks2
            have hsai := asInt_sound htoi hai
            rcases hliveBase with ⟨b, off, lo, hi_, bm, rfl, _, _, _, _, _⟩
            obtain ⟨blk, hblk, hhiSz⟩ := holds_of_c99LivePtr hholds (hlive _ (List.mem_cons_self ..))
            obtain ⟨svp', hspa, htop'⟩ := evalPtrAdd_sound htop rfl hblk hhiSz hpa
            refine ⟨svp', ?_, htop'⟩
            simp [Eval.evalExpr, hsep, hsei, hsai, hspa]
  | .cast target arg, av, livePtrs, exactBlks, hev, hlive, hblks => by
    simp only [PureEval.evalRichExpr, bind, Option.bind, pure, Pure.pure] at hev
    cases ha : PureEval.evalRichExpr prog.tags env strs arg with
    | none => simp [ha] at hev
    | some pa =>
      rcases pa with ⟨va, req, blks⟩
      simp only [ha] at hev
      cases hc : PureEval.evalCast target va with
      | none => simp [hc] at hev
      | some va' =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        have hcmOf : ∀ {t : CTy} {sv : Val} {a a' : AbsVal},
            toAbsVal sv = some a → PureEval.evalCast t a = some a' →
            ∃ sv', Eval.evalCastMem m t sv = some sv' ∧ toAbsVal sv' = some a' := by
          intro t sv a a' hto hpc
          obtain ⟨sv', hsc, hto'⟩ := pureCast_sound hto hpc
          refine ⟨sv', ?_, hto'⟩
          unfold Eval.evalCastMem
          cases hu : t.unqual with
          | int k =>
            cases sv with
            | ptr _ _ _ =>
              simp only [toAbsVal, Option.some.injEq] at hto; subst hto
              exfalso; simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hpc
            | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ => simpa [hu] using hsc
          | void | bool | flt _ | ptr _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _ | const_ _ =>
            simpa [hu] using hsc
        cases arg with
        | cast tc inner =>
          cases tc with
          | int k =>
            simp only [PureEval.evalRichExpr, bind, Option.bind, pure, Pure.pure] at ha
            cases hin : PureEval.evalRichExpr prog.tags env strs inner with
            | none => simp [hin] at ha
            | some pin =>
              rcases pin with ⟨vin, reqIn, blksIn⟩
              simp only [hin] at ha
              cases hcin : PureEval.evalCast (.int k) vin with
              | none => simp [hcin] at ha
              | some vmid =>
                simp only [hcin, Option.some.injEq, Prod.mk.injEq] at ha
                rcases ha with ⟨rfl, rfl, rfl⟩
                obtain ⟨svin, hsein, htoin⟩ := evalRichExpr_sound (addrLocals := addrLocals) hag haddr hholds hstrs hin hlive hblks
                obtain ⟨svmid, hcmIn, htomid⟩ := hcmOf htoin hcin
                obtain ⟨sva', hcmOut, htoa'⟩ := hcmOf htomid hc
                refine ⟨sva', ?_, htoa'⟩
                unfold Eval.evalExpr
                simp only [hsein, bind, Option.bind]
                cases hu : target.unqual with
                | ptr pt =>
                  cases h64 : (k.bits == 64) with
                  | false => simpa [hu, h64, hcmIn] using hcmOut
                  | true =>
                    cases svin with
                    | null =>
                      simp only [toAbsVal, Option.some.injEq] at htoin; subst htoin
                      have hvm : vmid = .int k 0 := by
                        simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?] at hcin
                        exact hcin.symm
                      subst hvm
                      have hsm : svmid = .int k 0 := by
                        simp [Eval.evalCastMem, Eval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?] at hcmIn
                        exact hcmIn.symm
                      subst hsm
                      have hso : sva' = .null := by
                        simp [Eval.evalCastMem, Eval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hcmOut
                        exact hcmOut.symm
                      subst hso; rfl
                    | ptr _ _ _ =>
                      simp only [toAbsVal, Option.some.injEq] at htoin; subst htoin
                      exfalso; simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?] at hcin
                    | void | bool _ | int _ _ | flt _ | fnPtr _ _ | undef | agg _ =>
                      simpa [hu, h64, hcmIn] using hcmOut
                | void | bool | int _ | flt _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _ | const_ _ =>
                  simpa [hu, hcmIn] using hcmOut
          | void | bool | flt _ | ptr _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _ | const_ _ =>
            obtain ⟨sva, hsea, htoa⟩ := evalRichExpr_sound (addrLocals := addrLocals) hag haddr hholds hstrs ha hlive hblks
            obtain ⟨sva', hcm, htoa'⟩ := hcmOf htoa hc
            refine ⟨sva', ?_, htoa'⟩
            change (Eval.evalExpr prog locals addrLocals globals m _).bind (Eval.evalCastMem m target) = some sva'
            rw [hsea]; exact hcm
        | fltLit _ _ | nullPtr _ | addrOfFn _ _ _ _ | vaArg _ _ =>
          obtain ⟨sva, hsea, htoa⟩ := evalRichExpr_sound (addrLocals := addrLocals) hag haddr hholds hstrs ha hlive hblks
          obtain ⟨sva', hcm, htoa'⟩ := hcmOf htoa hc
          exact ⟨sva', by simp [Eval.evalExpr] at hsea ⊢; try (cases hsea; exact hcm), htoa'⟩
        | intLit _ _ | var _ _ | addrOfLocal _ _ | addrOfGlobal _ _
        | strLit _ | unary _ _ _ | binary _ _ _ _ | ptrAdd _ _ _ | ptrDiff _ _ _ | fieldAddr _ _ _ =>
          obtain ⟨sva, hsea, htoa⟩ := evalRichExpr_sound (addrLocals := addrLocals) hag haddr hholds hstrs ha hlive hblks
          obtain ⟨sva', hcm, htoa'⟩ := hcmOf htoa hc
          refine ⟨sva', ?_, htoa'⟩
          change (Eval.evalExpr prog locals addrLocals globals m _).bind (Eval.evalCastMem m target) = some sva'
          rw [hsea]; exact hcm
  | .intLit _ _, av, _, _, hev, _, _ | .fltLit _ _, av, _, _, hev, _, _ | .nullPtr _, av, _, _, hev, _, _
  | .var _ _, av, _, _, hev, _, _ | .addrOfGlobal _ _, av, _, _, hev, _, _
  | .addrOfFn _ _ _ _, av, _, _, hev, _, _ | .unary _ _ _, av, _, _, hev, _, _ | .binary _ _ _ _, av, _, _, hev, _, _
  | .ptrDiff _ _ _, av, _, _, hev, _, _ | .fieldAddr _ _ _, av, _, _, hev, _, _ | .vaArg _ _, av, _, _, hev, _, _ => by
    simp only [PureEval.evalRichExpr, Option.map_eq_some_iff, Prod.mk.injEq] at hev
    obtain ⟨v, he, rfl, _, _⟩ := hev
    exact pureEval_sound hag he

theorem evalRichExprList_sound {prog : Program} {locals : LocalEnv}
    {addrLocals : LocalAddrEnv} {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {env : AbsEnv} {strs : List (List UInt8 × AbsVal)}
    (hag : EnvAgree env locals)
    (haddr : AddrEnvAgree env addrLocals)
    (hholds : Heaplet.Holds globals m (Heaplet.op h F))
    (hstrs : ∀ bs v, (bs, v) ∈ strs →
      ∃ b, v = .ptr b 0 0 (bs.length + 1) ∧ m.hasRoCStr b bs) :
    ∀ {es : List Expr} {avs : List AbsVal} {livePtrs : List AbsVal} {exactBlks : List (Nat × Nat)},
      PureEval.evalRichExprList prog.tags env strs es = some (avs, livePtrs, exactBlks) →
      (∀ p ∈ livePtrs, c99LivePtr p h) →
      (∀ b sz, (b, sz) ∈ exactBlks → c99ReadableBlock b sz h) →
      ∃ svs, Eval.evalExprList prog locals addrLocals globals m es = some svs ∧
        svs.mapM toAbsVal = some avs
  | [], _, _, _, hev, _, _ => by
    simp only [PureEval.evalRichExprList, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, rfl⟩
  | e :: es, avs, livePtrs, exactBlks, hev, hlive, hblks => by
    simp only [PureEval.evalRichExprList, bind, Option.bind, pure, Pure.pure] at hev
    cases he : PureEval.evalRichExpr prog.tags env strs e with
    | none => simp [he] at hev
    | some p1 =>
      rcases p1 with ⟨v, req1, blks1⟩
      simp only [he] at hev
      cases hes : PureEval.evalRichExprList prog.tags env strs es with
      | none => simp [hes] at hev
      | some p2 =>
        rcases p2 with ⟨vs, req2, blks2⟩
        simp only [hes, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        obtain ⟨sv, hse, hto⟩ := evalRichExpr_sound (addrLocals := addrLocals) hag haddr hholds hstrs he
          (fun p hp => hlive p (List.mem_append_left _ hp))
          (fun b sz hp => hblks b sz (List.mem_append_left _ hp))
        obtain ⟨svs, hses, htos⟩ := evalRichExprList_sound (addrLocals := addrLocals) hag haddr hholds hstrs hes
          (fun p hp => hlive p (List.mem_append_right _ hp))
          (fun b sz hp => hblks b sz (List.mem_append_right _ hp))
        exact ⟨sv :: svs, by simp [Eval.evalExprList, hse, hses], by simp [List.mapM_cons, hto, htos]⟩

theorem flattenSwitch_eq : ∀ s : Stmt, PureEval.flattenSwitch s = Eval.flattenSwitch s
  | .switchCase _ b next => by simp [PureEval.flattenSwitch, Eval.flattenSwitch, flattenSwitch_eq next]
  | .skip | .seq _ _ | .scope _ _ | .setLocal _ _ | .load _ _ _ | .store _ _ _
  | .loadBitfield _ _ _ _ | .storeBitfield _ _ _ _ | .sealLocal _ | .ifElse _ _ _ | .whileLoop _ _
  | .switchStmt _ _ | .breakStmt | .continueStmt | .labelStmt _ _ | .gotoStmt _
  | .call _ _ _ | .returnStmt _ => rfl

private theorem selectSwitchCase_go_eq (iv : Int) :
    ∀ (defS? : Option Stmt) (s : Stmt),
      PureEval.selectSwitchCase.go iv defS? s = Eval.selectSwitchCase.go iv defS? s
  | defS?, .switchCase (some k) b next => by
    simp only [PureEval.selectSwitchCase.go, Eval.selectSwitchCase.go]
    split
    · rw [flattenSwitch_eq]
    · exact selectSwitchCase_go_eq iv defS? next
  | defS?, .switchCase none b next => by
    simp only [PureEval.selectSwitchCase.go, Eval.selectSwitchCase.go, flattenSwitch_eq]
    exact selectSwitchCase_go_eq iv _ next
  | _, .skip | _, .seq _ _ | _, .scope _ _ | _, .setLocal _ _ | _, .load _ _ _ | _, .store _ _ _
  | _, .loadBitfield _ _ _ _ | _, .storeBitfield _ _ _ _ | _, .sealLocal _ | _, .ifElse _ _ _ | _, .whileLoop _ _
  | _, .switchStmt _ _ | _, .breakStmt | _, .continueStmt | _, .labelStmt _ _ | _, .gotoStmt _
  | _, .call _ _ _ | _, .returnStmt _ => rfl

theorem selectSwitchCase_eq (iv : Int) (cases : Stmt) :
    PureEval.selectSwitchCase iv cases = Eval.selectSwitchCase iv cases :=
  selectSwitchCase_go_eq iv none cases

/-! ## 8. Wave 2 Soundness Bridges: `errno`, Unified `PointsTo`↔`ByteSlice`, and Stack Allocation -/

/-- Mint `(hGlobs, hErrno, hRo)` from `GlobalInitOk` + `ErrnoInitOk`:
`hErrno` backs `c99PointsTo prog.tags os.errnoBlk 0 (.int .i32) (some (.int .i32 0))` and is
disjoint from `hGlobs`, `ofStackSnapshot m`, `ofStackFuel fuel`, and `hRo`. -/
theorem c99InitialGlobals_withRo_errno_of_initOk {prog : Program} {globals : GlobalAddrEnv}
    {m : Mem} {os : OSState} {fuel : Nat}
    (hstack : m.stackDepth + fuel ≤ m.maxStackDepth)
    (hglob : Eval.GlobalInitOk prog globals m)
    (herrno : Eval.ErrnoInitOk globals m os) :
    ∃ hGlobs hErrno hRo,
      c99InitialGlobals prog hGlobs ∧
      c99PointsTo prog.tags os.errnoBlk 0 (.int .i32) (some (.int .i32 0)) hErrno ∧
      RoGlobalsHeld prog hRo ∧
      Heaplet.compat hGlobs hErrno ∧
      Heaplet.compat (Heaplet.op hGlobs hErrno) (Heaplet.ofStackSnapshot m) ∧
      Heaplet.compat (Heaplet.ofStackFuel fuel)
        (Heaplet.op (Heaplet.op hGlobs hErrno) (Heaplet.ofStackSnapshot m)) ∧
      Heaplet.compat
        (Heaplet.op (Heaplet.ofStackFuel fuel)
          (Heaplet.op (Heaplet.op hGlobs hErrno) (Heaplet.ofStackSnapshot m))) hRo ∧
      Heaplet.Holds globals m
        (Heaplet.op
          (Heaplet.op (Heaplet.ofStackFuel fuel)
            (Heaplet.op (Heaplet.op hGlobs hErrno) (Heaplet.ofStackSnapshot m))) hRo) := by
  rcases hglob with ⟨bs, hlen, hnodup, hobj⟩
  rcases herrno with ⟨hdisj, eblk, heblk, hedom, heperm, hero, hesz, heal, hebase, hebytes⟩
  have hErrnoNotInBs : os.errnoBlk ∉ bs := by
    intro hmem
    obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hmem
    exact hdisj _ _ _ (hobj i hi).1 hiEq
  have hebLt : os.errnoBlk < m.blockArr.size := Nat.lt_of_not_ge fun hge => by
    have hnone := m.fresh os.errnoBlk hge
    rw [heblk] at hnone; cases hnone
  obtain ⟨hGlobs, hRo, hGProp, hcMR, hmsf, hrsf, hmb, hmt, hmr, hmm, hmg, hmrob, hma, hmi,
    hrb, hrt, hrr, hra, hri, hrm, hrg, hrrob, hroHeld⟩ :=
    build_ro_globals_list (Core.allInitGlobals prog) bs
      (fun i => decide (prog.globals.length ≤ i)) hlen hnodup hobj
  have hRoProp : RoGlobalsHeld prog hRo := by
    intro g hgMem hgc hgtc ubs hubs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgMem
    have hiAll : i < (Core.allInitGlobals prog).length := by simp [Core.allInitGlobals]; omega
    have hget : (Core.allInitGlobals prog)[i]'hiAll = prog.globals[i]'hi := by
      simp [Core.allInitGlobals, List.getElem_append_left hi]
    have hns : decide (prog.globals.length ≤ i) = false := by simp; omega
    simpa [hget] using hroHeld i hiAll hns (by rwa [hget]) (by rwa [hget]) ubs (by rwa [hget])
  let ebm : BlockMeta := ⟨4, 4, .rw, eblk.baseAddr, []⟩
  let ebs : List MemByte := [.byte 0, .byte 0, .byte 0, .byte 0]
  let hErrno : Heaplet := Heaplet.ofBytes os.errnoBlk 0 ebs ebm
  have hEProp : c99PointsTo prog.tags os.errnoBlk 0 (.int .i32) (some (.int .i32 0)) hErrno := by
    refine ⟨by omega, by simp [CTy.unqual, sizeofTy, IntKind.bytes, IntKind.bits], ebm, ebs, rfl,
      by simp [ebm, CTy.unqual, sizeofTy, IntKind.bytes, IntKind.bits], ?_, fun _ => ⟨rfl, rfl⟩,
      ⟨.int .i32 0, by decide, rfl⟩, rfl⟩
    simpa [ebm, CTy.unqual, alignofTy, IntKind.bytes, IntKind.bits] using hebase
  have hcGE : Heaplet.compat hGlobs hErrno := by
    refine ⟨fun ⟨bid, i⟩ => ?_, fun bid => .inl (hmt bid), fun bid => .inl (hmr bid),
      fun _ => .inr (.inl rfl), fun _ => .inr (.inl rfl),
      fun _ => ⟨.inl (hmrob _), .inr rfl, .inl (hmrob _)⟩,
      ⟨fun bid => ⟨.inl (hma bid), .inl (hma bid), .inr rfl, .inl (hma bid), .inr rfl,
                   .inl (hma bid), .inr rfl⟩,
       fun k => ⟨.inl (hma k.1), .inr rfl⟩,
       fun bid => .inl (hmi bid)⟩⟩
    cases hb : hGlobs.bytes (bid, i) with
    | none => exact .inl rfl
    | some v =>
      right
      have hne : bid ≠ os.errnoBlk := fun heq => hErrnoNotInBs (heq ▸ (hmb bid i v hb).1)
      simp [hErrno, Heaplet.ofBytes, Heaplet.empty, hne]
  have hcGES : Heaplet.compat (Heaplet.op hGlobs hErrno) (Heaplet.ofStackSnapshot m) := by
    refine ⟨fun _ => .inr rfl, fun _ => .inr rfl, fun _ => .inr (.inl rfl),
      fun _ => .inr (.inl rfl), fun _ => .inr (.inl rfl),
      fun ⟨bid, i⟩ => ⟨.inl (by simp [Heaplet.op, Heaplet.optOp, hErrno, Heaplet.ofBytes, Heaplet.empty, hmrob]),
        ?_, .inl (by simp [Heaplet.op, Heaplet.optOp, hErrno, Heaplet.ofBytes, Heaplet.empty, hmrob])⟩,
      ⟨fun bid => ⟨.inl (by simp [Heaplet.op, Heaplet.optOp, hErrno, Heaplet.ofBytes, Heaplet.empty, hma]),
                   .inl (by simp [Heaplet.op, Heaplet.optOp, hErrno, Heaplet.ofBytes, Heaplet.empty, hma]),
                   .inr rfl,
                   .inl (by simp [Heaplet.op, Heaplet.optOp, hErrno, Heaplet.ofBytes, Heaplet.empty, hma]),
                   .inr rfl,
                   .inl (by simp [Heaplet.op, Heaplet.optOp, hErrno, Heaplet.ofBytes, Heaplet.empty, hma]),
                   .inr rfl⟩,
       fun k => ⟨.inl (by simp [Heaplet.op, Heaplet.optOp, hErrno, Heaplet.ofBytes, Heaplet.empty, hma]), .inr rfl⟩,
       fun _ => .inr (.inl rfl)⟩⟩
    cases hb1 : hGlobs.bytes (bid, i) with
    | some v =>
      right
      obtain ⟨_, blk, hblk, hdom, _, _⟩ := hmb bid i v hb1
      have hne : (AllocDomain.global == AllocDomain.stack) = false := rfl
      simp [Heaplet.ofStackSnapshot, Heaplet.empty, hblk, hdom, hne]
    | none =>
      by_cases hbe : bid = os.errnoBlk
      · subst hbe; right
        have hne : (AllocDomain.global == AllocDomain.stack) = false := rfl
        simp [Heaplet.ofStackSnapshot, Heaplet.empty, heblk, hedom, hne]
      · left; simp [Heaplet.op, Heaplet.optOp, hb1, hErrno, Heaplet.ofBytes, Heaplet.empty, hbe]
  have hcF : Heaplet.compat (Heaplet.ofStackFuel fuel)
      (Heaplet.op (Heaplet.op hGlobs hErrno) (Heaplet.ofStackSnapshot m)) :=
    compat_ofStackFuel_left fuel _
  have hcH0Ro : Heaplet.compat
      (Heaplet.op (Heaplet.ofStackFuel fuel)
        (Heaplet.op (Heaplet.op hGlobs hErrno) (Heaplet.ofStackSnapshot m))) hRo := by
    refine ⟨fun k => .inr (hrb k), fun bid => .inr (hrt bid), fun bid => .inr (.inl (hrr bid)),
      fun bid => ?_, fun sym => ?_, fun ⟨bid, i⟩ => ⟨?_, ?_, ?_⟩,
      ⟨fun bid => ⟨.inr (hra bid),
                   .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
                     hErrno, Heaplet.ofBytes, Heaplet.empty, hma]),
                   .inr (hra bid),
                   .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
                     hErrno, Heaplet.ofBytes, Heaplet.empty, hma]),
                   .inr (hra bid),
                   .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
                     hErrno, Heaplet.ofBytes, Heaplet.empty, hma]),
                   .inr (hra bid)⟩,
       fun k => ⟨.inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
                   hErrno, Heaplet.ofBytes, Heaplet.empty, hma]), .inr (hra k.1)⟩,
       fun bid => .inr (.inl (hri bid))⟩⟩
    · have := hcMR.2.2.2.1 bid
      simpa [Heaplet.op, optOp_none_left, optOp_none_right, Heaplet.ofStackFuel,
        Heaplet.ofStackSnapshot, hErrno, Heaplet.ofBytes, Heaplet.empty] using this
    · have := hcMR.2.2.2.2.1 sym
      simpa [Heaplet.op, optOp_none_left, optOp_none_right, Heaplet.ofStackFuel,
        Heaplet.ofStackSnapshot, hErrno, Heaplet.ofBytes, Heaplet.empty] using this
    · cases h1 : hRo.roBytes (bid, i) with
      | none => exact .inr (.inl rfl)
      | some byte =>
        left
        obtain ⟨_, blk, hblk, hdom, _, _⟩ := hrrob bid i byte h1
        have hne : (AllocDomain.global == AllocDomain.stack) = false := rfl
        simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
          hErrno, Heaplet.ofBytes, Heaplet.empty, hmrob, hblk, hdom, hne]
    · cases h1 : hRo.roBytes (bid, i) with
      | none => exact .inr rfl
      | some byte =>
        left
        have hmem := (hrrob bid i byte h1).1
        have hneE : bid ≠ os.errnoBlk := fun heq => hErrnoNotInBs (heq ▸ hmem)
        have h1m := (hcMR.2.2.2.2.2.1 (bid, i)).2.1
        rw [h1] at h1m
        rcases h1m with hgm | hbot
        · simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
            hErrno, Heaplet.ofBytes, Heaplet.empty, hgm, hneE]
        · cases hbot
    · exact .inr (hrb (bid, i))
  refine ⟨hGlobs, hErrno, hRo, hGProp, hEProp, hRoProp, hcGE, hcGES, hcF, hcH0Ro,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Heaplet.op, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, hErrno, Heaplet.ofBytes,
      Heaplet.empty, hmsf, hrsf]; omega
  · intro bid i byte hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
      Heaplet.empty] at hget
    cases hb : hGlobs.bytes (bid, i) with
    | some b1 =>
      simp only [hb, Option.some.injEq] at hget; subst hget
      obtain ⟨_, blk, hblk, _, hiLt, hbeq⟩ := hmb bid i b1 hb
      exact ⟨blk, hblk, hiLt, hbeq⟩
    | none =>
      simp only [hb] at hget
      cases hbe : hErrno.bytes (bid, i) with
      | some b2 =>
        simp only [hbe, Option.some.injEq] at hget; subst hget
        simp only [hErrno, Heaplet.ofBytes, Heaplet.empty] at hbe
        split at hbe
        · rename_i hc
          rcases hc with ⟨hbeq, _, hilt⟩
          have hbid : bid = os.errnoBlk := eq_of_beq hbeq
          subst hbid
          have hilt4 : i < 4 := by simpa [ebs] using hilt
          have hbyte0 : b2 = .byte 0 := by
            have : ebs[i]? = some (.byte 0) := by
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
            simpa [this] using hbe.symm
          subst hbyte0
          exact ⟨eblk, heblk, by omega, hebytes i hilt4⟩
        · cases hbe
      | none => simp [hbe, hrb] at hget
  · intro bid dom hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
      hErrno, Heaplet.ofBytes, Heaplet.empty, hmt, hrt] at hget
  · intro bid rbs hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
      hErrno, Heaplet.ofBytes, Heaplet.empty, hmr, hrr] at hget
  · intro bid bm hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
      hErrno, Heaplet.ofBytes, Heaplet.empty] at hget
    cases hm : hGlobs.blkMeta bid with
    | some bm1 =>
      simp only [hm, Option.some.injEq] at hget; subst hget
      exact (hmm bid bm1 hm).2
    | none =>
      simp only [hm] at hget
      obtain ⟨_, blk, hblk, _, hrest⟩ := hrm bid bm hget
      exact ⟨blk, hblk, hrest⟩
  · intro sym bid hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
      hErrno, Heaplet.ofBytes, Heaplet.empty] at hget
    cases hg : hGlobs.globAddrs sym with
    | some bid1 =>
      simp only [hg, Option.some.injEq] at hget; subst hget
      exact (hmg sym bid1 hg).2
    | none =>
      simp only [hg] at hget
      exact (hrg sym bid hget).2
  · intro bid i byte hget
    cases hst : (Heaplet.ofStackSnapshot m).roBytes (bid, i) with
    | some b1 =>
      simp only [Heaplet.op, Heaplet.ofStackFuel, hErrno, Heaplet.ofBytes, Heaplet.empty, hmrob, hst,
        Heaplet.optOp, Option.some.injEq] at hget
      subst hget
      simp only [Heaplet.ofStackSnapshot] at hst
      cases hblk : m.blocks bid with
      | none => simp [hblk] at hst
      | some blk =>
        simp only [hblk] at hst
        split at hst
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; cases hst
          exact ⟨blk, rfl, hc.2, rfl⟩
        · cases hst
    | none =>
      simp only [Heaplet.op, optOp_none_left, Heaplet.ofStackFuel, hErrno, Heaplet.ofBytes,
        Heaplet.empty, hmrob, hst] at hget
      obtain ⟨_, blk, hblk, _, hiLt, hbeq⟩ := hrrob bid i byte hget
      exact ⟨blk, hblk, hiLt, hbeq⟩
  · intro bid dom bm hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
      hErrno, Heaplet.ofBytes, Heaplet.empty, hma, hra] at hget
  · intro bid bm hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot,
      hErrno, Heaplet.ofBytes, Heaplet.empty, hmi, hri] at hget
    by_cases hbe : bid = os.errnoBlk
    · subst hbe
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      refine ⟨hebLt, fun blk hblk => ?_⟩
      rw [heblk] at hblk; cases hblk
      exact ⟨hesz, heal, heperm, rfl, hero⟩
    · simp [hbe] at hget

/-- Duplicable alignment/permission certificate from `blkInfo` (`bm.baseAddr % al = 0`). -/
def c99BlockAligned (b : Nat) (al : Nat) : IProp Heaplet :=
  fun h => ∃ bm : BlockMeta, bm.baseAddr % al = 0 ∧ bm.perm = .rw ∧ bm.roRanges = [] ∧
    h = Heaplet.ofBlkInfo b bm

/-- Convert an uninitialized byte slice of an exclusively-owned block (heap or aligned stack)
into a typed `c99PointsTo`, keeping `c99BlockOwned` untouched. -/
theorem c99ByteSlice_to_pointsTo_of_owned_aligned {tags : TypeEnv} {b : Nat} {dom : AllocDomain}
    {sz al : Nat} {off : Int} {ty : CTy}
    (hoff : 0 ≤ off) (hszPos : 0 < sizeofTy tags ty.unqual)
    (hhi : off.toNat + sizeofTy tags ty.unqual ≤ sz)
    (halDiv : alignofTy tags ty.unqual ∣ al)
    (hoffAl : off.toNat % alignofTy tags ty.unqual = 0) :
    IProp.entails
      (@IProp.sep Heaplet _
        (@IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlockAligned b al))
        (c99ByteSlice b off (List.replicate (sizeofTy tags ty.unqual) none)))
      (@IProp.sep Heaplet _
        (@IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlockAligned b al))
        (c99PointsTo tags b off ty none)) := by
  intro h hIn
  rcases hIn with ⟨hOA, hBS, hc1, rfl, ⟨hO, hA, hcOA, rfl, ⟨bm, hbmSz, hbmRw, hbmRo, halP, hheap, rfl⟩,
    ⟨bmA, hbaseAl, _, _, rfl⟩⟩, ⟨_, raw, ⟨hrawLen, _⟩, rfl⟩⟩
  have hbmEq : bm = bmA := by
    have hbi := hcOA.2.2.2.2.2.2.2.2 b
    simp [Heaplet.ofAllocBlk, Heaplet.ofBlkInfo] at hbi
    exact hbi
  subst hbmEq
  have hbaseMod : (bm.baseAddr + off.toNat) % alignofTy tags ty.unqual = 0 := by
    obtain ⟨k, hk⟩ := halDiv
    have h1 : bm.baseAddr % alignofTy tags ty.unqual = 0 := by
      have : bm.baseAddr % (alignofTy tags ty.unqual * k) = 0 := by rwa [← hk]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ k) (Nat.dvd_of_mod_eq_zero this))
    rw [Nat.add_mod, h1, hoffAl, Nat.zero_add, Nat.zero_mod]
  have hc2 : Heaplet.compat (Heaplet.op (Heaplet.ofAllocBlk b dom bm) (Heaplet.ofBlkInfo b bm))
      (Heaplet.ofBytes b off.toNat raw bm) := by
    rw [Heaplet.ofBytes_eq_op]
    refine ⟨fun _ => .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.empty]),
      fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
      fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
      ⟨fun bid => ⟨.inr rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl⟩,
       fun k => ⟨.inr rfl, .inl rfl⟩,
       fun bid => ?_⟩⟩
    by_cases hbe : bid = b
    · subst hbe; exact .inr (.inr (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytesOnly, Heaplet.empty]))
    · exact .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.empty, hbe])
  refine ⟨Heaplet.op (Heaplet.ofAllocBlk b dom bm) (Heaplet.ofBlkInfo b bm),
    Heaplet.ofBytes b off.toNat raw bm, hc2, ?_,
    ⟨Heaplet.ofAllocBlk b dom bm, Heaplet.ofBlkInfo b bm, hcOA, rfl,
      ⟨bm, hbmSz, hbmRw, hbmRo, halP, hheap, rfl⟩, ⟨bm, hbaseAl, hbmRw, hbmRo, rfl⟩⟩,
    ⟨hoff, hszPos, bm, raw, by simpa using hrawLen, by omega, hbaseMod, fun _ => ⟨hbmRw, hbmRo⟩, trivial, rfl⟩⟩
  change Heaplet.op (Heaplet.op (Heaplet.ofAllocBlk b dom bm) (Heaplet.ofBlkInfo b bm))
      (Heaplet.ofBytesOnly b off.toNat raw) =
    Heaplet.op (Heaplet.op (Heaplet.ofAllocBlk b dom bm) (Heaplet.ofBlkInfo b bm))
      (Heaplet.ofBytes b off.toNat raw bm)
  apply Heaplet.ext
  · simp [Heaplet.op, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytes, Heaplet.ofBytesOnly, Heaplet.empty]
  · intro _; simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytes, Heaplet.ofBytesOnly, Heaplet.empty]
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro bid
    by_cases hbe : bid = b <;> simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytes, Heaplet.ofBytesOnly, Heaplet.empty, hbe]
  · intro bid
    by_cases hbe : bid = b <;> simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytes, Heaplet.ofBytesOnly, Heaplet.empty, hbe]

/-- For `.libcHeap` blocks, `c99BlockOwned b .libcHeap sz` already yields `c99BlockAligned b 16`. -/
theorem c99BlockOwned_heap_dup_aligned (b sz : Nat) :
    IProp.entails (c99BlockOwned b .libcHeap sz)
      (@IProp.sep Heaplet _ (c99BlockOwned b .libcHeap sz) (c99BlockAligned b 16)) := by
  intro h hh
  rcases hh with ⟨bm, hsz, hrw, hro, hal, hheap, rfl⟩
  exact ⟨Heaplet.ofAllocBlk b .libcHeap bm, Heaplet.ofBlkInfo b bm,
    Heaplet.compat_ofBlkInfo_ofAllocBlk b .libcHeap bm,
    (Heaplet.op_ofAllocBlk_ofBlkInfo b .libcHeap bm).symm,
    ⟨bm, hsz, hrw, hro, hal, hheap, rfl⟩,
    ⟨bm, (hheap rfl).2, hrw, hro, rfl⟩⟩

/-- Convert any `c99PointsTo` back into an uninitialized `c99ByteSlice` plus `blkInfo` (which
Iris drops affinely), enabling deallocation (`free` / `freeStack`). -/
theorem c99PointsTo_to_byteSlice_sep (tags : TypeEnv) (b : Nat) (off : Int) (ty : CTy) (v? : Option AbsVal) :
    IProp.entails (c99PointsTo tags b off ty v?)
      (@IProp.sep Heaplet _ (c99ByteSlice b off (List.replicate (sizeofTy tags ty.unqual) none)) (fun _ => True)) := by
  intro h hh
  rcases hh with ⟨hoff, _, bm, bs, hlen, _, _, _, _, rfl⟩
  refine ⟨Heaplet.ofBytesOnly b off.toNat bs, Heaplet.ofBlkInfo b bm,
    Heaplet.compat_ofBytesOnly_ofBlkInfo b off.toNat bs bm,
    Heaplet.ofBytes_eq_op b off.toNat bs bm,
    ⟨hoff, bs, ⟨by simp [hlen], fun i hi => by simp⟩, rfl⟩, trivial⟩

/-- Concrete 8-byte extraction from an initialized `i64` `c99PointsTo` (e.g. `struct timeval` fields
for `select`/`nanosleep`). -/
theorem c99PointsTo_i64_concrete {tags : TypeEnv} {b : Nat} {off : Int} {v : Int} {h : Heaplet}
    (hp : c99PointsTo tags b off (.int .i64) (some (.int .i64 v)) h) :
    ∃ bs : List UInt8, bs.length = 8 ∧
      (@IProp.sep Heaplet _ (c99ByteSlice b off (bs.map some)) (fun _ => True)) h := by
  rcases hp with ⟨hoff, _, bm, raw, hlen, _, _, _, ⟨sv, hdec, hto⟩, rfl⟩
  have hlen8 : raw.length = 8 := by simpa [CTy.unqual, sizeofTy, IntKind.bytes, IntKind.bits] using hlen
  unfold decodeVal at hdec
  simp only [CTy.unqual, Option.map_eq_some_iff] at hdec
  obtain ⟨bv, hdi, _⟩ := hdec
  -- `Mem.decodeInt .i64 raw = some bv` guarantees every byte in `raw` is `.byte u`
  have hconcr : ∀ (acc shift : Nat) (l : List MemByte) (res : Nat),
      Mem.decodeInt.go acc shift l = some res → ∃ us : List UInt8, l = us.map MemByte.byte := by
    intro acc shift l
    induction l generalizing acc shift with
    | nil => intro _ _; exact ⟨[], rfl⟩
    | cons mb rest ih =>
      intro res hgo
      cases mb with
      | byte u =>
        obtain ⟨us, rfl⟩ := ih (acc ||| (u.toNat <<< shift)) (shift + 8) res hgo
        exact ⟨u :: us, rfl⟩
      | undef | ptrFrag _ _ _ _ | fnFrag _ _ _ | bits _ => simp [Mem.decodeInt.go] at hgo
  unfold Mem.decodeInt at hdi
  simp only [IntKind.bytes, IntKind.bits, hlen8, beq_self_eq_true, guard, pure, Pure.pure,
    ↓reduceIte, bind, Option.bind] at hdi
  cases hgo : Mem.decodeInt.go 0 0 raw with
  | none => simp [hgo] at hdi
  | some res =>
    obtain ⟨us, rfl⟩ := hconcr 0 0 raw res hgo
    have husLen : us.length = 8 := by simpa using hlen8
    refine ⟨us, husLen, Heaplet.ofBytesOnly b off.toNat (us.map MemByte.byte), Heaplet.ofBlkInfo b bm,
      Heaplet.compat_ofBytesOnly_ofBlkInfo b off.toNat _ bm, Heaplet.ofBytes_eq_op b off.toNat _ bm,
      ⟨hoff, us.map MemByte.byte, ⟨by simp, fun i hi => by
        have hi' : i < us.length := by simpa using hi
        simp [hi']⟩, rfl⟩, trivial⟩

/-- Extract `c99LivePtr` directly from `c99PointsTo` when `hi ≤ off.toNat + sizeofTy`. -/
theorem holds_liveAt_of_c99PointsTo {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {tags : TypeEnv} {b : Nat} {off : Int} {hi : Nat} {ty : CTy} {v? : Option AbsVal}
    (hholds : Heaplet.Holds globals m (Heaplet.op h F))
    (hp : c99PointsTo tags b off ty v? h)
    (hhi : hi ≤ off.toNat + sizeofTy tags ty.unqual) :
    ∃ blk, m.blocks b = some blk ∧ hi ≤ blk.size := by
  rcases hp with ⟨_, hszPos, bm, bs, hlen, hhiBm, _, _, _, rfl⟩
  obtain ⟨blk, hblk, hbSz, _⟩ := Heaplet.ofBytes_blk hholds (by omega)
  exact ⟨blk, hblk, by omega⟩

/-- Extract `c99LivePtr` from `c99PointsTo` + `c99BlkBound` (or directly `bm.size`). -/
def c99BlkSizeGe (b hi : Nat) : IProp Heaplet :=
  fun h => ∃ bm : BlockMeta, hi ≤ bm.size ∧ h = Heaplet.ofBlkInfo b bm

theorem c99BlockOwned_dup_blkSizeGe (b : Nat) (dom : AllocDomain) (sz hi : Nat) (hle : hi ≤ sz) :
    IProp.entails (c99BlockOwned b dom sz)
      (@IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlkSizeGe b hi)) := by
  intro h hh
  rcases hh with ⟨bm, hsz, hrw, hro, hal, hheap, rfl⟩
  exact ⟨Heaplet.ofAllocBlk b dom bm, Heaplet.ofBlkInfo b bm,
    Heaplet.compat_ofBlkInfo_ofAllocBlk b dom bm,
    (Heaplet.op_ofAllocBlk_ofBlkInfo b dom bm).symm,
    ⟨bm, hsz, hrw, hro, hal, hheap, rfl⟩,
    ⟨bm, by omega, rfl⟩⟩

theorem holds_liveAt_of_c99PointsTo_blkSizeGe {globals : GlobalAddrEnv} {m : Mem}
    {h1 h2 F : Heaplet} {tags : TypeEnv} {b : Nat} {off : Int} {hi : Nat} {ty : CTy} {v? : Option AbsVal}
    (hholds : Heaplet.Holds globals m (Heaplet.op (Heaplet.op h1 h2) F))
    (hc : Heaplet.compat h1 h2) (hcf : Heaplet.compat (Heaplet.op h1 h2) F)
    (hp : c99PointsTo tags b off ty v? h1)
    (hge : c99BlkSizeGe b hi h2) :
    ∃ blk, m.blocks b = some blk ∧ hi ≤ blk.size := by
  rcases hp with ⟨_, hszPos, bm, bs, hlen, _, _, _, _, rfl⟩
  rcases hge with ⟨bm2, hhiBm2, rfl⟩
  have hbmEq : bm = bm2 := by
    have := hc.2.2.2.2.2.2.2.2 b
    simp [Heaplet.ofBytes, Heaplet.ofBlkInfo] at this
    exact this
  subst hbmEq
  have ⟨hc2F, hc1_2F⟩ := Heaplet.compat_assoc _ _ _ hc hcf
  rw [Heaplet.op_assoc _ _ _ hc hcf] at hholds
  obtain ⟨blk, hblk, hbSz, _⟩ := Heaplet.ofBytes_blk hholds (by omega)
  exact ⟨blk, hblk, by omega⟩

/-- Resources minted for a list of address-taken stack local declarations and their allocated blocks
(in reverse order of `decls`, matching `allocStackLocals` prepending each `bid`). -/
def stackLocalsHeap (tags : TypeEnv) : List LocalDecl → List BlockId → IProp Heaplet
  | [], [] => fun h => h = Heaplet.empty
  | d :: rest, blks =>
    if !d.isAddressTaken then stackLocalsHeap tags rest blks
    else match blks with
      | [] => fun _ => False
      | bid :: restBlks =>
        let sz := max 1 (sizeofTy tags d.ty)
        let al := max 1 (alignofTy tags d.ty)
        @IProp.sep Heaplet _
          (@IProp.sep Heaplet _
            (@IProp.sep Heaplet _ (c99BlockOwned bid .stack sz) (c99BlockAligned bid al))
            (c99ByteSlice bid 0 (List.replicate sz none)))
          (stackLocalsHeap tags rest restBlks)
  | [], _ :: _ => fun _ => False

/-- Update `AbsEnv.addrs` for a list of declarations and their allocated block IDs (in the same
declaration order as `stackLocalsHeap`, i.e., `blks` aligned with taken decls head-to-head). -/
def updateAddrs (tags : TypeEnv) : List LocalDecl → List BlockId → AbsEnv → AbsEnv
  | [], _, env => env
  | d :: rest, blks, env =>
    if !d.isAddressTaken then updateAddrs tags rest blks env
    else match blks with
      | [] => env
      | bid :: restBlks =>
        updateAddrs tags rest restBlks (env.updateAddr d.name bid (max 1 (sizeofTy tags d.ty)))

/-- Soundness of `allocStackLocals` for any declaration list whose taken locals fit in `ptrDiffLimit`. -/
theorem holds_allocStackLocals {globals : GlobalAddrEnv} {tags : TypeEnv} {base : Nat → UInt64}
    {decls : List LocalDecl}
    (hszOk : decls.all (fun d => !d.isAddressTaken || decide (max 1 (sizeofTy tags d.ty) < ptrDiffLimit)) = true) :
    ∀ {idx : Nat} {m : Mem} {addr : LocalAddrEnv} {blks : List BlockId} {env : AbsEnv} {H : Heaplet},
      AddrEnvAgree env addr →
      Heaplet.Holds globals m H →
      ∃ (addr' : LocalAddrEnv) (newBlks : List BlockId) (m' : Mem) (hNew : Heaplet),
        allocStackLocals tags m base idx decls addr blks = some (addr', newBlks.reverse ++ blks, m') ∧
        newBlks.length = (decls.filter (·.isAddressTaken)).length ∧
        AddrEnvAgree (updateAddrs tags decls newBlks env) addr' ∧
        stackLocalsHeap tags decls newBlks hNew ∧
        Heaplet.compat hNew H ∧
        Heaplet.Holds globals m' (Heaplet.op hNew H) ∧
        m'.stackDepth = m.stackDepth ∧
        (∀ b rbs, m.hasRoCStr b rbs → m'.hasRoCStr b rbs) := by
  induction decls with
  | nil =>
    intro idx m addr blks env H haddr hholds
    exact ⟨addr, [], m, Heaplet.empty, rfl, rfl, haddr, rfl,
      Heaplet.compat_emp_left H, by rwa [Heaplet.op_emp_left], rfl, fun _ _ h => h⟩
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hszOk
    rcases hszOk with ⟨hdOk, hrestOk⟩
    intro idx m addr blks env H haddr hholds
    cases htk : d.isAddressTaken with
    | false =>
      obtain ⟨addr', newBlks, m', hNew, hal, hlen, haddr', hsh, hc, hh, hsd, hro⟩ :=
        ih hrestOk (idx := idx) (m := m) (addr := addr) (blks := blks) (env := env) (H := H) haddr hholds
      refine ⟨addr', newBlks, m', hNew, ?_, ?_, ?_, ?_, hc, hh, hsd, hro⟩
      · simpa [allocStackLocals, htk] using hal
      · simpa [List.filter_cons, htk] using hlen
      · simpa [updateAddrs, htk] using haddr'
      · simpa [stackLocalsHeap, htk] using hsh
    | true =>
      have hszLt : max 1 (sizeofTy tags d.ty) < ptrDiffLimit := by
        simpa [htk] using hdOk
      have halPos : 0 < max 1 (alignofTy tags d.ty) := by omega
      let sz := max 1 (sizeofTy tags d.ty)
      let al := max 1 (alignofTy tags d.ty)
      let pb := m.pickBase (base idx) sz al halPos
      let bid := m.nextBlock
      let m1 := (m.alloc sz al .rw .stack pb.1 (fun _ => .undef) hszLt halPos pb.2.1 pb.2.2.1 pb.2.2.2).2
      let bm : BlockMeta := ⟨sz, al, .rw, pb.1, []⟩
      let initBs : List MemByte := (List.range sz).map (fun _ => .undef)
      let hOne := Heaplet.op (Heaplet.ofAllocBlk bid .stack bm) (Heaplet.ofBytesOnly bid 0 initBs)
      have hallocEq : m.alloc sz al .rw .stack pb.1 (fun _ => .undef) hszLt halPos pb.2.1 pb.2.2.1 pb.2.2.2 = (bid, m1) := rfl
      obtain ⟨hcAB, hcOneH, hh1, hsd1, hro1⟩ := Heaplet.holds_alloc_block hholds hallocEq
      have haddr1 : AddrEnvAgree (env.updateAddr d.name bid sz) (addr.insert d.name (bid, d.ty)) :=
        addrEnvAgree_updateAddr haddr
      obtain ⟨addr', restBlks, m', hRest, halRest, hlenRest, haddr', hshRest, hcRest, hh', hsd', hro'⟩ :=
        ih hrestOk (idx := idx + 1) (m := m1) (addr := addr.insert d.name (bid, d.ty))
          (blks := bid :: blks) (env := env.updateAddr d.name bid sz) (H := Heaplet.op hOne H) haddr1 hh1
      have h1 := Heaplet.compat_assoc hOne H hRest hcOneH (Heaplet.compat_symm _ _ hcRest)
      have h2 := Heaplet.compat_assoc H hRest hOne h1.1 (Heaplet.compat_symm _ _ h1.2)
      have hcRestOne : Heaplet.compat hRest hOne := h2.1
      have hcOneRest : Heaplet.compat hOne hRest := Heaplet.compat_symm _ _ hcRestOne
      have hcNewH : Heaplet.compat (Heaplet.op hOne hRest) H := by
        rw [Heaplet.op_comm hOne hRest hcOneRest]
        exact Heaplet.compat_symm _ _ h2.2
      have hholdsComb : Heaplet.Holds globals m' (Heaplet.op (Heaplet.op hOne hRest) H) := by
        have hEq : Heaplet.op hRest (Heaplet.op hOne H) = Heaplet.op (Heaplet.op hOne hRest) H := by
          rw [← Heaplet.op_assoc hRest hOne H hcRestOne (Heaplet.compat_symm _ _ h2.2),
              Heaplet.op_comm hRest hOne hcRestOne]
        rwa [← hEq]
      have hOnePred : (@IProp.sep Heaplet _
          (@IProp.sep Heaplet _ (c99BlockOwned bid .stack sz) (c99BlockAligned bid al))
          (c99ByteSlice bid 0 (List.replicate sz none))) hOne := by
        refine ⟨Heaplet.ofAllocBlk bid .stack bm, Heaplet.ofBytesOnly bid 0 initBs, hcAB, rfl,
          ⟨Heaplet.ofAllocBlk bid .stack bm, Heaplet.ofBlkInfo bid bm,
            Heaplet.compat_ofBlkInfo_ofAllocBlk bid .stack bm,
            (Heaplet.op_ofAllocBlk_ofBlkInfo bid .stack bm).symm,
            ⟨bm, rfl, rfl, rfl, halPos, (fun h => by cases h), rfl⟩,
            ⟨bm, pb.2.2.1, rfl, rfl, rfl⟩⟩,
          ⟨by omega, initBs, ⟨by simp [initBs], fun i hi => by simp⟩, rfl⟩⟩
      have harr : Array.replicate sz MemByte.undef = Array.ofFn (n := sz) (fun _ => MemByte.undef) := by
        apply Array.ext <;> simp
      refine ⟨addr', bid :: restBlks, m', Heaplet.op hOne hRest, ?_, ?_, ?_, ?_, hcNewH, hholdsComb,
        hsd'.trans hsd1, fun b rbs hr => hro' b rbs (hro1 b rbs hr)⟩
      · simp only [allocStackLocals, htk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hallocArrEq : ∀ (h1 : max 1 (sizeofTy tags d.ty) < ptrDiffLimit)
            (h2 : 0 < max 1 (alignofTy tags d.ty)),
            m.allocArr (max 1 (sizeofTy tags d.ty)) (max 1 (alignofTy tags d.ty)) .rw .stack
              (m.pickBase (base idx) (max 1 (sizeofTy tags d.ty)) (max 1 (alignofTy tags d.ty)) h2).val
              (Array.replicate (max 1 (sizeofTy tags d.ty)) .undef) Array.size_replicate h1 h2
              (m.pickBase (base idx) (max 1 (sizeofTy tags d.ty)) (max 1 (alignofTy tags d.ty)) h2).2.1
              (m.pickBase (base idx) (max 1 (sizeofTy tags d.ty)) (max 1 (alignofTy tags d.ty)) h2).2.2.1
              (m.pickBase (base idx) (max 1 (sizeofTy tags d.ty)) (max 1 (alignofTy tags d.ty)) h2).2.2.2 =
              (bid, m1) := by
          intro h1 h2
          simp only [m1, Mem.alloc, Mem.allocArr, bid, Mem.nextBlock, pb, sz, al, harr]
        split
        · rw [hallocArrEq]
          simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using halRest
        · contradiction
      · simpa [List.filter_cons, htk] using hlenRest
      · simpa [updateAddrs, htk, sz] using haddr'
      · simp only [stackLocalsHeap, htk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hOne, hRest, hcOneRest, rfl, hOnePred, hshRest⟩

theorem filter_taken_of_none {decls : List LocalDecl}
    (hna : decls.all (fun d => !d.isAddressTaken) = true) :
    decls.filter (·.isAddressTaken) = [] := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hna
    simp [hna.1, ih hna.2]

theorem updateAddrs_none_taken {tags : TypeEnv} {decls : List LocalDecl} {env : AbsEnv}
    (hna : decls.all (fun d => !d.isAddressTaken) = true) :
    updateAddrs tags decls [] env = env := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hna
    simp [updateAddrs, hna.1, ih hna.2]

theorem stackLocalsHeap_none_taken {tags : TypeEnv} {decls : List LocalDecl}
    (hna : decls.all (fun d => !d.isAddressTaken) = true) :
    stackLocalsHeap tags decls [] = (fun h => h = Heaplet.empty) := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hna
    funext h
    simp [stackLocalsHeap, hna.1, ih hna.2]

/-- Every address-taken local in `decls` has `max 1 (sizeofTy tags d.ty) < ptrDiffLimit`. -/
def localsFit (tags : TypeEnv) (decls : List LocalDecl) : Prop :=
  decls.all (fun d => !d.isAddressTaken || decide (max 1 (sizeofTy tags d.ty) < ptrDiffLimit)) = true

theorem localsFit_of_none_taken {tags : TypeEnv} {decls : List LocalDecl}
    (hna : decls.all (fun d => !d.isAddressTaken) = true) :
    localsFit tags decls := by
  unfold localsFit
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hna ⊢
    exact ⟨by simp [hna.1], ih hna.2⟩

/-! ## Raw Byte Slices, Bit-field Operations & Struct-by-Value (`Val.agg`) Soundness -/

/-- Exclusive raw `MemByte` slice (tracks `.undef`, `.bits`, `.byte` directly; composes freely with
`c99BlockOwned`, `c99SharedBlock`, `c99BlkSizeGe`, `fieldPt`). -/
def c99RawBytes (b : Nat) (off : Int) (raw : List MemByte) : IProp Heaplet :=
  fun h => 0 ≤ off ∧ h = Heaplet.ofBytesOnly b off.toNat raw

theorem c99RawBytes_of_byteSlice (b : Nat) (off : Int) (bs : List (Option UInt8)) :
    IProp.entails (c99ByteSlice b off bs)
      (fun h => ∃ raw : List MemByte, bytesMatch bs raw ∧ c99RawBytes b off raw h) := by
  intro h hIn
  rcases hIn with ⟨hoff, raw, hm, rfl⟩
  exact ⟨raw, hm, hoff, rfl⟩

theorem c99ByteSlice_of_rawBytes (b : Nat) (off : Int) (bs : List (Option UInt8)) (raw : List MemByte)
    (hm : bytesMatch bs raw) :
    IProp.entails (c99RawBytes b off raw) (c99ByteSlice b off bs) := by
  intro h hIn
  rcases hIn with ⟨hoff, rfl⟩
  exact ⟨hoff, raw, hm, rfl⟩

theorem c99RawBytes_to_byteSlice_none (b : Nat) (off : Int) (raw : List MemByte) :
    IProp.entails (c99RawBytes b off raw)
      (c99ByteSlice b off (List.replicate raw.length none)) :=
  c99ByteSlice_of_rawBytes b off _ raw ⟨by simp, fun i hi => by simp⟩

/-- Pure byte-level mirror of `Mem.readBitfield` on a raw byte slice `raw`. -/
def decodeBitfieldRaw (fl : FieldLayout) (raw : List MemByte) : Option Val := do
  let (bs, bw) ← fl.bitOffset?
  guard (bw > 0 && bw ≤ 64)
  let fullMask := ((1 <<< bw) - 1) <<< bs
  let u := ((← Mem.readBitfield.acc fullMask 0 0 raw) >>> bs) &&& ((1 <<< bw) - 1)
  match fl.ty.unqual with
  | .bool => some (.bool (u != 0))
  | .int k => some (.int k (BitVec.ofInt k.bits (if k.signed && ((u >>> (bw - 1)) &&& 1 == 1)
      then (u : Int) - (1 <<< bw : Int) else (u : Int))))
  | _ => none

/-- Pure byte-level mirror of `Mem.writeBitfield` on a raw byte slice `raw`. -/
def updateBitfieldRaw (fl : FieldLayout) (raw : List MemByte) (v : Val) : Option (List MemByte) := do
  guard (!fl.ty.isConst)
  let (bs, bw) ← fl.bitOffset?
  guard (bw > 0 && bw ≤ 64)
  let nBytes := (bs + bw + 7) / 8
  let rawVal : Nat ← match v with
    | .bool x => some (if x then 1 else 0)
    | .int _ bv => some bv.toNat
    | _ => none
  let (mask, shifted) := (((1 <<< bw) - 1) <<< bs, (rawVal &&& ((1 <<< bw) - 1)) <<< bs)
  some ((List.range nBytes).map fun i =>
    let wMask := (mask >>> (8 * i)) &&& 0xFF
    let (oldK, oldV) : Nat × Nat := match raw[i]? with
      | some (MemByte.byte x) => (0xFF, x.toNat)
      | some (MemByte.bits km xv) => (km.toNat, xv.toNat)
      | _ => (0, 0)
    let newK := oldK ||| wMask
    let newV := (oldV &&& (0xFF - wMask)) ||| ((shifted >>> (8 * i)) &&& wMask)
    if newK == 0xFF then MemByte.byte (UInt8.ofNat newV)
    else MemByte.bits (UInt8.ofNat newK) (UInt8.ofNat newV))

theorem updateBitfieldRaw_length {fl : FieldLayout} {bs bw : Nat} {raw raw' : List MemByte} {v : Val}
    (hbo : fl.bitOffset? = some (bs, bw)) (hu : updateBitfieldRaw fl raw v = some raw') :
    raw'.length = (bs + bw + 7) / 8 := by
  unfold updateBitfieldRaw at hu
  simp only [hbo, bind, Option.bind, guard, pure, Pure.pure] at hu
  split at hu <;> try cases hu
  split at hu <;> try cases hu
  cases v <;> simp at hu <;> (subst hu; simp)

theorem readBitfield_of_rawBytes {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {b : BlockId} {so : Int64} {sub : SubObj} {blk : Block} {fl : FieldLayout}
    {bs bw : Nat} {raw : List MemByte} {sv : Val}
    (hblk : m.blocks b = some blk)
    (hh : Heaplet.Holds globals m (Heaplet.op h F))
    (hraw : c99RawBytes b ((so.toInt.toNat + fl.offset : Nat) : Int) raw h)
    (hbo : fl.bitOffset? = some (bs, bw))
    (hbw0 : 0 < bw) (hbw64 : bw ≤ 64) (hso : 0 ≤ so.toInt)
    (hlo : sub.lo ≤ so.toInt.toNat + fl.offset)
    (hhi : so.toInt.toNat + fl.offset + (bs + bw + 7) / 8 ≤ sub.hi)
    (hsz : sub.hi ≤ blk.size)
    (hlen : raw.length = (bs + bw + 7) / 8)
    (hdec : decodeBitfieldRaw fl raw = some sv) :
    m.readBitfield b so sub fl = some sv := by
  rcases hraw with ⟨_, rfl⟩
  rw [Int.toNat_natCast] at hh
  have hbyteOff : Int64.ofInt (so.toInt + ↑fl.offset) = Int64.ofInt ↑(so.toInt.toNat + fl.offset) := by
    congr 1; omega
  have hrd : m.readBytes b (Int64.ofInt (so.toInt + ↑fl.offset)) sub ((bs + bw + 7) / 8) = some raw := by
    rw [hbyteOff, ← hlen]
    exact Heaplet.readBytes_ofBytesOnly hblk hh hlo (by omega) hsz
  unfold Mem.readBitfield
  have hg1 : (decide (bw > 0) && decide (bw ≤ 64) && decide (0 ≤ so.toInt)) = true := by
    simp [hbw0, hbw64, hso]
  simp only [hbo, bind, Option.bind, guard, pure, Pure.pure, hg1, hhi, ↓reduceIte, hrd]
  unfold decodeBitfieldRaw at hdec
  have hg0 : (decide (bw > 0) && decide (bw ≤ 64)) = true := by simp [hbw0, hbw64]
  simp only [hbo, bind, Option.bind, guard, pure, Pure.pure, hg0, ↓reduceIte] at hdec
  exact hdec

theorem writeBitfield_of_rawBytes {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {b : BlockId} {so : Int64} {sub : SubObj} {blk : Block} {fl : FieldLayout}
    {bs bw : Nat} {raw raw' : List MemByte} {sv : Val}
    (hblk : m.blocks b = some blk) (hrw : blk.perm = .rw) (hro : blk.roRanges = [])
    (hcf : Heaplet.compat h F)
    (hh : Heaplet.Holds globals m (Heaplet.op h F))
    (hraw : c99RawBytes b ((so.toInt.toNat + fl.offset : Nat) : Int) raw h)
    (hbo : fl.bitOffset? = some (bs, bw))
    (hbw0 : 0 < bw) (hbw64 : bw ≤ 64) (hso : 0 ≤ so.toInt)
    (hlo : sub.lo ≤ so.toInt.toNat + fl.offset)
    (hhi : so.toInt.toNat + fl.offset + (bs + bw + 7) / 8 ≤ sub.hi)
    (hsz : sub.hi ≤ blk.size)
    (hlen : raw.length = (bs + bw + 7) / 8)
    (hupd : updateBitfieldRaw fl raw sv = some raw') :
    ∃ m' h',
      m.writeBitfield b so sub fl sv = some m' ∧
      c99RawBytes b ((so.toInt.toNat + fl.offset : Nat) : Int) raw' h' ∧
      Heaplet.compat h' F ∧
      Heaplet.Holds globals m' (Heaplet.op h' F) ∧
      m'.stackDepth = m.stackDepth ∧
      (∀ b' rbs, m.hasRoCStr b' rbs → m'.hasRoCStr b' rbs) := by
  rcases hraw with ⟨_, rfl⟩
  rw [Int.toNat_natCast] at hcf hh
  have hlen' : raw'.length = raw.length := (updateBitfieldRaw_length hbo hupd).trans hlen.symm
  have hbyteOff : Int64.ofInt (so.toInt + ↑fl.offset) = Int64.ofInt ↑(so.toInt.toNat + fl.offset) := by
    congr 1; omega
  have hrd : m.readBytes b (Int64.ofInt (so.toInt + ↑fl.offset)) sub ((bs + bw + 7) / 8) = some raw := by
    rw [hbyteOff, ← hlen]
    exact Heaplet.readBytes_ofBytesOnly hblk hh hlo (by omega) hsz
  obtain ⟨m', hwr, hc', hh', hsd', hro'⟩ :=
    Heaplet.writeBytes_ofBytesOnly hblk hrw hro hcf hh hlen' hlo (by omega) hsz
  have hwr' : m.writeBitfield b so sub fl sv = some m' := by
    unfold Mem.writeBitfield
    unfold updateBitfieldRaw at hupd
    have hg0 : (decide (bw > 0) && decide (bw ≤ 64)) = true := by simp [hbw0, hbw64]
    have hg1 : (decide (bw > 0) && decide (bw ≤ 64) && decide (0 ≤ so.toInt)) = true := by
      simp [hbw0, hbw64, hso]
    have hnc : fl.ty.isConst = false := by
      cases hc : fl.ty.isConst with
      | false => rfl
      | true => simp [hc, guard, bind, Option.bind, failure, Alternative.failure] at hupd
    cases sv with
    | bool x =>
      simp only [hnc, Bool.not_false, hbo, bind, Option.bind, guard, pure, Pure.pure, hg0, ↓reduceIte,
        Option.some.injEq] at hupd
      simp only [hnc, Bool.not_false, hbo, bind, Option.bind, guard, pure, Pure.pure, hg1, hhi, ↓reduceIte, hrd]
      rw [hbyteOff, ← hwr]; congr 1
    | int k bv =>
      simp only [hnc, Bool.not_false, hbo, bind, Option.bind, guard, pure, Pure.pure, hg0, ↓reduceIte,
        Option.some.injEq] at hupd
      simp only [hnc, Bool.not_false, hbo, bind, Option.bind, guard, pure, Pure.pure, hg1, hhi, ↓reduceIte, hrd]
      rw [hbyteOff, ← hwr]; congr 1
    | void | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef | agg _ =>
      simp [hnc, hbo, bind, Option.bind, guard, pure, Pure.pure, hbw0, hbw64] at hupd
  exact ⟨m', Heaplet.ofBytesOnly b (so.toInt.toNat + fl.offset) raw', hwr',
    ⟨Int.natCast_nonneg _, by rw [Int.toNat_natCast]⟩, hc', hh', hsd', hro'⟩

private theorem mask_sub_and_zero : ∀ bs < 8, (0xFF - 2 ^ bs) &&& 2 ^ bs = 0 := by decide

private theorem bitfield_u1_extract (bs bit ov : Nat) (hbs : bs < 8) (hbit : bit < 2) (hov : ov < 256) :
    let newV := (ov &&& (0xFF - 2 ^ bs)) ||| (bit * 2 ^ bs)
    newV < 256 ∧
    (newV &&& 2 ^ bs) = bit * 2 ^ bs ∧
    ((newV >>> bs) &&& 1) = bit := by
  have hmaskLt : 2 ^ bs < 256 := by
    have : 2 ^ bs ≤ 2 ^ 7 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    omega
  have hbitShLt : bit * 2 ^ bs < 256 := by
    rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl <;> omega
  have hlt : ((ov &&& (0xFF - 2 ^ bs)) ||| (bit * 2 ^ bs)) < 256 :=
    Nat.lt_of_lt_of_le (Nat.or_lt_two_pow (n := 8)
      (Nat.lt_of_le_of_lt Nat.and_le_left hov) hbitShLt) (by decide)
  have hand : ((ov &&& (0xFF - 2 ^ bs)) ||| (bit * 2 ^ bs)) &&& 2 ^ bs = bit * 2 ^ bs := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : bs = i
    · subst hi
      have hz : (0xFF - 2 ^ bs).testBit bs = false := by
        have h0 := congrArg (fun n => n.testBit bs) (mask_sub_and_zero bs hbs)
        rw [Nat.testBit_and, Nat.testBit_two_pow] at h0
        simpa using h0
      rw [hz]; rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl <;> simp
    · rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl <;> simp [hi]
  have hsh : (((ov &&& (0xFF - 2 ^ bs)) ||| (bit * 2 ^ bs)) >>> bs) &&& 1 = bit := by
    have htest : ∀ a : Nat, ((a >>> bs) &&& 1) = (a &&& 2 ^ bs) / 2 ^ bs := by
      intro a
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
        rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
          Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_two_pow]
        simp
      | succ i' =>
        have hlt1 : a / 2 ^ bs % 2 < 2 := Nat.mod_lt _ (by decide)
        have hlt2 : (a &&& 2 ^ bs) / 2 ^ bs < 2 := by
          have hle := Nat.and_le_right (n := a) (m := 2 ^ bs)
          have hpos : 0 < 2 ^ bs := Nat.two_pow_pos bs
          have hdiv := Nat.div_le_div_right (c := 2 ^ bs) hle
          rw [Nat.div_self hpos] at hdiv; omega
        have h2pow : 2 ≤ 2 ^ (i' + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (i' + 1) := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
          simpa using this
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    rw [htest, hand, Nat.mul_div_cancel _ (Nat.two_pow_pos bs)]
  exact ⟨hlt, hand, hsh⟩

/-- Writing a 1-bit unsigned bitfield `(bs, 1)` (`bs < 8`) to any 1-byte `raw = [mb]` produces
`raw' = [mb']` that immediately decodes back to `(bv.toNat % 2)`. -/
theorem decodeBitfieldRaw_updateBitfieldRaw_u1 {fl : FieldLayout} {bs : Nat} {k : IntKind}
    {mb : MemByte} {bv : BitVec k.bits}
    (hbo : fl.bitOffset? = some (bs, 1)) (hbs : bs < 8)
    (hty : fl.ty.unqual = .int k) (hu : k.signed = false) (hnc : !fl.ty.isConst = true) :
    ∃ mb' : MemByte,
      updateBitfieldRaw fl [mb] (.int k bv) = some [mb'] ∧
      decodeBitfieldRaw fl [mb'] = some (.int k (BitVec.ofInt k.bits ((bv.toNat % 2 : Nat) : Int))) := by
  have hncF : fl.ty.isConst = false := by cases hc : fl.ty.isConst <;> simp [hc] at hnc ⊢
  have hnb : (bs + 1 + 7) / 8 = 1 := by omega
  have hbit : bv.toNat &&& 1 = bv.toNat % 2 := Nat.and_one_is_mod bv.toNat
  have hbitLt : bv.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  have hshMask : (((1 <<< 1) - 1) <<< bs) = 2 ^ bs := by rw [Nat.shiftLeft_eq]; simp
  have hmaskLt : 2 ^ bs < 256 := by
    have : 2 ^ bs ≤ 2 ^ 7 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    omega
  have hwMask : (((1 <<< 1) - 1) <<< bs) &&& 0xFF = 2 ^ bs := by
    rw [hshMask, show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hmaskLt]
  have hbitSh : ((bv.toNat &&& ((1 <<< 1) - 1)) <<< bs) = (bv.toNat % 2) * 2 ^ bs := by
    rw [show (1 <<< 1) - 1 = 1 by decide, hbit, Nat.shiftLeft_eq]
  have hbitShMod : ((bv.toNat % 2) * 2 ^ bs) &&& (2 ^ bs) = (bv.toNat % 2) * 2 ^ bs := by
    rcases Nat.mod_two_eq_zero_or_one bv.toNat with h0 | h1
    · simp [h0]
    · simp [h1]
  let oldKV : Nat × Nat := match mb with
    | .byte x => (0xFF, x.toNat)
    | .bits km xv => (km.toNat, xv.toNat)
    | _ => (0, 0)
  let newK : Nat := oldKV.1 ||| 2 ^ bs
  let newV : Nat := (oldKV.2 &&& (0xFF - 2 ^ bs)) ||| ((bv.toNat % 2) * 2 ^ bs)
  let mb' : MemByte := if newK == 0xFF then .byte (UInt8.ofNat newV) else .bits (UInt8.ofNat newK) (UInt8.ofNat newV)
  have hmb' : updateBitfieldRaw fl [mb] (.int k bv) = some [mb'] := by
    unfold updateBitfieldRaw
    simp only [hncF, Bool.not_false, hbo, hnb, bind, Option.bind, guard, pure, Pure.pure,
      ↓reduceIte, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.shiftRight_zero,
      List.getElem?_cons_zero, hwMask, hbitSh, hbitShMod]
    cases mb <;> rfl
  refine ⟨mb', hmb', ?_⟩
  have holdK : oldKV.1 < 256 := by
    cases mb with
    | byte _ => simp [oldKV]
    | bits km _ => exact km.toBitVec.isLt
    | _ => simp [oldKV]
  have holdV : oldKV.2 < 256 := by
    cases mb with
    | byte x => exact x.toBitVec.isLt
    | bits _ xv => exact xv.toBitVec.isLt
    | _ => simp [oldKV]
  have hnewKLt : newK < 256 :=
    Nat.lt_of_lt_of_le (Nat.or_lt_two_pow (n := 8) (by omega) (by omega)) (by decide)
  obtain ⟨hnewVLt, hvVal, hvBit⟩ := bitfield_u1_extract bs (bv.toNat % 2) oldKV.2 hbs hbitLt holdV
  have hmaskOk : (newK &&& 2 ^ bs) = 2 ^ bs := by
    apply Nat.eq_of_testBit_eq; intro i
    change ((oldKV.1 ||| 2 ^ bs) &&& 2 ^ bs).testBit i = (2 ^ bs).testBit i
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
    cases decide (bs = i) <;> simp
  have hreqNz : (2 ^ bs == 0) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.two_pow_pos bs))
  have hdiv : (((bv.toNat % 2) * 2 ^ bs) >>> bs) &&& 1 = bv.toNat % 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos bs), Nat.and_one_is_mod,
      Nat.mod_eq_of_lt hbitLt]
  have hwMask1 : (1 <<< bs) &&& 0xFF = 2 ^ bs := by
    simpa [show (1 <<< 1) - 1 = 1 by decide] using hwMask
  have haccByte : ∀ x : UInt8,
      Mem.readBitfield.acc (1 <<< bs) 0 0 [.byte x] = some x.toNat := by
    intro x
    unfold Mem.readBitfield.acc; dsimp only
    simp only [Nat.shiftRight_zero, hwMask1, hreqNz, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_or, Nat.shiftLeft_zero]
    rfl
  have haccBits : ∀ km xv : UInt8, (km.toNat &&& 2 ^ bs) = 2 ^ bs →
      Mem.readBitfield.acc (1 <<< bs) 0 0 [.bits km xv] = some (xv.toNat &&& 2 ^ bs) := by
    intro km xv hkm
    unfold Mem.readBitfield.acc; dsimp only
    simp only [Nat.shiftRight_zero, hwMask1, hreqNz, Bool.false_eq_true, ↓reduceIte,
      hkm, beq_self_eq_true, Nat.zero_or, Nat.shiftLeft_zero]
    rfl
  have hg1 : (decide (1 > 0) && decide (1 ≤ 64)) = true := by decide
  unfold decodeBitfieldRaw
  simp only [hbo, bind, Option.bind, guard, pure, Pure.pure, hg1, ↓reduceIte, hty, hu,
    Bool.false_and, Bool.false_eq_true, show (1 <<< 1) - 1 = 1 by decide]
  have hnewVMod : (UInt8.ofNat newV).toNat = newV := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt hnewVLt
  have hnewKMod : (UInt8.ofNat newK).toNat = newK := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt hnewKLt
  dsimp only [mb']
  by_cases hk255 : (newK == 255) = true
  · simp only [hk255, ↓reduceIte]
    rw [haccByte]; simp only [hnewVMod]; dsimp only [newV]; rw [hvBit]
  · have hkF : (newK == 255) = false := Bool.eq_false_iff.mpr hk255
    simp only [hkF, Bool.false_eq_true, ↓reduceIte]
    rw [haccBits _ _ (by rw [hnewKMod]; exact hmaskOk)]
    simp only [hnewVMod]; dsimp only [newV]; rw [hvVal, hdiv]

/-- Decoding any bitfield from concrete bytes `us.map MemByte.byte` always succeeds. -/
theorem decodeBitfieldRaw_concrete {fl : FieldLayout} {bs bw : Nat} {us : List UInt8}
    (hbo : fl.bitOffset? = some (bs, bw)) (hbw0 : 0 < bw) (hbw64 : bw ≤ 64)
    (hty : fl.ty.unqual = .bool ∨ ∃ k, fl.ty.unqual = .int k) :
    ∃ sv av, decodeBitfieldRaw fl (us.map MemByte.byte) = some sv ∧ toAbsVal sv = some av := by
  have hacc : ∀ (fullMask v sh : Nat) (l : List UInt8),
      ∃ res, Mem.readBitfield.acc fullMask v sh (l.map MemByte.byte) = some res := by
    intro fullMask v sh l
    induction l generalizing v sh with
    | nil => exact ⟨v, rfl⟩
    | cons x r ih =>
      simp only [List.map_cons]
      unfold Mem.readBitfield.acc; dsimp only
      split
      · exact ih v (sh + 8)
      · exact ih (v ||| (x.toNat <<< sh)) (sh + 8)
  obtain ⟨res, hres⟩ := hacc (((1 <<< bw) - 1) <<< bs) 0 0 us
  unfold decodeBitfieldRaw
  have hg : (decide (bw > 0) && decide (bw ≤ 64)) = true := by simp [hbw0, hbw64]
  simp only [hbo, bind, Option.bind, guard, pure, Pure.pure, hg, ↓reduceIte, hres]
  rcases hty with hb | ⟨k, hk⟩
  · simp only [hb]; exact ⟨_, _, rfl, rfl⟩
  · simp only [hk]; exact ⟨_, _, rfl, rfl⟩

/-- Updating any bitfield in concrete bytes `us.map MemByte.byte` preserves concreteness. -/
theorem updateBitfieldRaw_concrete {fl : FieldLayout} {bs bw : Nat} {us : List UInt8} {sv : Val}
    (hnc : !fl.ty.isConst = true) (hbo : fl.bitOffset? = some (bs, bw))
    (hbw0 : 0 < bw) (hbw64 : bw ≤ 64) (hlen : us.length = (bs + bw + 7) / 8)
    (hsv : (∃ x, sv = .bool x) ∨ (∃ k bv, sv = .int k bv)) :
    ∃ us' : List UInt8, us'.length = us.length ∧
      updateBitfieldRaw fl (us.map MemByte.byte) sv = some (us'.map MemByte.byte) := by
  have hncF : fl.ty.isConst = false := by cases hc : fl.ty.isConst <;> simp [hc] at hnc ⊢
  unfold updateBitfieldRaw
  have hg : (decide (bw > 0) && decide (bw ≤ 64)) = true := by simp [hbw0, hbw64]
  simp only [hncF, Bool.not_false, hbo, bind, Option.bind, guard, pure, Pure.pure, hg, ↓reduceIte]
  let rawVal : Nat := match sv with | .bool x => if x then 1 else 0 | .int _ bv => bv.toNat | _ => 0
  have hrv : (match sv with | .bool x => some (if x then 1 else 0) | .int _ bv => some bv.toNat | _ => none) =
      some rawVal := by
    rcases hsv with ⟨x, rfl⟩ | ⟨k, bv, rfl⟩ <;> rfl
  let mask := ((1 <<< bw) - 1) <<< bs
  let shifted := (rawVal &&& ((1 <<< bw) - 1)) <<< bs
  let us' : List UInt8 := (List.range ((bs + bw + 7) / 8)).map fun i =>
    let wMask := (mask >>> (8 * i)) &&& 0xFF
    let oldV := (us.getD i 0).toNat
    UInt8.ofNat ((oldV &&& (0xFF - wMask)) ||| ((shifted >>> (8 * i)) &&& wMask))
  refine ⟨us', by simp [us', hlen], ?_⟩
  have h255 : ∀ wMask : Nat, wMask < 256 → (0xFF ||| wMask) = 0xFF := by
    intro wMask hw
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or]
    by_cases hj : j < 8
    · have : (0xFF : Nat).testBit j = true := by
        have hlt : ∀ k < 8, (0xFF : Nat).testBit k = true := by decide
        exact hlt j hj
      simp [this]
    · have h2p : 256 ≤ 2 ^ j := by
        have : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
        simpa using this
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]; rfl
  rcases hsv with ⟨x, rfl⟩ | ⟨k, bv, rfl⟩ <;>
    (simp only [Option.some.injEq]; apply List.ext_getElem (by simp [us']);
     intro i hi1 hi2; have hiLt : i < us.length := by simp at hi1; omega
     simp only [us', mask, shifted, rawVal, List.getElem_map, List.getElem_range]
     rw [List.getElem?_map, List.getElem?_eq_getElem hiLt]
     have hwLt : ((((1 <<< bw) - 1) <<< bs) >>> (8 * i)) &&& 0xFF < 256 :=
       Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
     simp [h255 _ hwLt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt])

/-- Refinement relation between abstract byte lists: `bs'` preserves every `some u` entry of `bs`. -/
def bytesRefine (bs bs' : List (Option UInt8)) : Prop :=
  bs'.length = bs.length ∧ ∀ (i : Nat) (u : UInt8), bs[i]? = some (some u) → bs'[i]? = some (some u)

theorem bytesRefine_refl (bs : List (Option UInt8)) : bytesRefine bs bs :=
  ⟨rfl, fun _ _ h => h⟩

theorem bytesMatch_of_refine {bs bs' : List (Option UInt8)} {raw : List MemByte}
    (href : bytesRefine bs bs') (hm : bytesMatch bs' raw) : bytesMatch bs raw := by
  refine ⟨hm.1.trans href.1, fun i hi => ?_⟩
  cases hbi : bs[i]'hi with
  | none => trivial
  | some u =>
    have hbi' : bs'[i]? = some (some u) := href.2 i u (by rw [List.getElem?_eq_getElem hi, hbi])
    have hi' : i < bs'.length := by rw [href.1]; exact hi
    have hm' := hm.2 i hi'
    rw [List.getElem?_eq_getElem hi'] at hbi'
    have hget : bs'[i]'hi' = some u := Option.some.inj hbi'
    rw [hget] at hm'
    exact hm'

theorem c99ByteSlice_of_refine (b : Nat) (off : Int) {bs bs' : List (Option UInt8)}
    (href : bytesRefine bs bs') :
    IProp.entails (c99ByteSlice b off bs') (c99ByteSlice b off bs) := by
  intro h hIn
  rcases hIn with ⟨hoff, raw, hm, rfl⟩
  exact ⟨hoff, raw, bytesMatch_of_refine href hm, rfl⟩

theorem toAbsVal_agg_bytesMatch {sv : Val} {bs : List (Option UInt8)}
    (h : toAbsVal sv = some (.agg bs)) :
    ∃ raw : List MemByte, sv = .agg raw ∧ bytesMatch bs raw := by
  cases sv with
  | agg raw =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.agg.injEq] at h
    subst h
    refine ⟨raw, rfl, by simp, fun i hi => ?_⟩
    have hi' : i < raw.length := by simpa using hi
    simp only [List.getElem_map]
    cases hr : raw[i]'hi' with
    | byte u => simp [List.getElem?_eq_getElem hi', hr]
    | undef | ptrFrag _ _ _ _ | fnFrag _ _ _ | bits _ _ => simp
  | void | bool _ | int _ _ | flt _ | ptr _ _ _ | fnPtr _ _ | null | undef =>
    simp [toAbsVal] at h

theorem bytesRefine_of_bytesMatch {bs : List (Option UInt8)} {raw : List MemByte}
    (hm : bytesMatch bs raw) :
    bytesRefine bs (raw.map fun | .byte u => some u | _ => none) := by
  refine ⟨by simp [hm.1], fun i u h => ?_⟩
  have hi : i < bs.length := Nat.lt_of_not_ge fun hge => by
    rw [List.getElem?_eq_none hge] at h; cases h
  have hbi : bs[i]'hi = some u := by
    rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h
  have hm' := hm.2 i hi
  rw [hbi] at hm'
  rw [List.getElem?_map, hm']
  rfl

private theorem int64_eq_ofInt_toNat_local {so : Int64} (h : 0 ≤ so.toInt) :
    so = Int64.ofInt so.toInt.toNat := by
  apply Int64.toInt_inj.mp
  have hlt : so.toInt.toNat < 2 ^ 63 := by
    have := so.toInt_lt; omega
  rw [Heaplet.int64_ofInt_nat hlt, Int.toNat_of_nonneg h]

theorem readTyped_agg_of_byteSlice {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {tags : TypeEnv} {b : BlockId} {so : Int64} {sub : SubObj} {blk : Block}
    {ty : CTy} {bs : List (Option UInt8)}
    (hagg : (∃ tag, ty.unqual = .structTy tag) ∨ (∃ tag, ty.unqual = .unionTy tag))
    (hblk : m.blocks b = some blk)
    (hh : Heaplet.Holds globals m (Heaplet.op h F))
    (hsl : c99ByteSlice b so.toInt bs h)
    (hlen : bs.length = sizeofTy tags ty.unqual)
    (hpos : 0 < bs.length)
    (hal : Mem.isAligned blk so (alignofTy tags ty.unqual) = true)
    (hlo : sub.lo ≤ so.toInt.toNat) (hhi : so.toInt.toNat + bs.length ≤ sub.hi)
    (hsz : sub.hi ≤ blk.size) :
    ∃ (raw : List MemByte) (bs' : List (Option UInt8)),
      m.readTyped tags b so sub ty = some (.agg raw) ∧
      toAbsVal (.agg raw) = some (.agg bs') ∧
      bytesRefine bs bs' := by
  rcases hsl with ⟨hoff, raw, hm, rfl⟩
  have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat_local hoff
  have hrd : m.readBytes b so sub (sizeofTy tags ty.unqual) = some raw := by
    rw [← hlen, ← hm.1, hsoEq]
    exact Heaplet.readBytes_ofBytesOnly hblk hh hlo (by rw [hm.1]; exact hhi) hsz
  have hg : (decide (sizeofTy tags ty.unqual > 0) && Mem.isAligned blk so (alignofTy tags ty.unqual)) = true := by
    simp [hal]; omega
  refine ⟨raw, raw.map (fun | .byte u => some u | _ => none), ?_, rfl, bytesRefine_of_bytesMatch hm⟩
  unfold Mem.readTyped
  simp only [hblk, bind, Option.bind, guard, pure, Pure.pure, hg, ↓reduceIte, hrd]
  rcases hagg with ⟨tag, ht⟩ | ⟨tag, ht⟩ <;> simp [ht]

theorem writeTyped_agg_of_byteSlice {globals : GlobalAddrEnv} {m : Mem} {h F : Heaplet}
    {tags : TypeEnv} {b : BlockId} {so : Int64} {sub : SubObj} {blk : Block}
    {ty : CTy} {oldBs newBs : List (Option UInt8)} {sv : Val}
    (hagg : (∃ tag, ty.unqual = .structTy tag) ∨ (∃ tag, ty.unqual = .unionTy tag))
    (hnc : !ty.isConst = true)
    (hblk : m.blocks b = some blk) (hrw : blk.perm = .rw) (hro : blk.roRanges = [])
    (hcf : Heaplet.compat h F)
    (hh : Heaplet.Holds globals m (Heaplet.op h F))
    (hsl : c99ByteSlice b so.toInt oldBs h)
    (hto : toAbsVal sv = some (.agg newBs))
    (hlenOld : oldBs.length = sizeofTy tags ty.unqual)
    (hlenNew : newBs.length = sizeofTy tags ty.unqual)
    (hal : Mem.isAligned blk so (alignofTy tags ty.unqual) = true)
    (hlo : sub.lo ≤ so.toInt.toNat) (hhi : so.toInt.toNat + newBs.length ≤ sub.hi)
    (hsz : sub.hi ≤ blk.size) :
    ∃ m' h',
      m.writeTyped tags b so sub ty sv = some m' ∧
      c99ByteSlice b so.toInt newBs h' ∧
      Heaplet.compat h' F ∧
      Heaplet.Holds globals m' (Heaplet.op h' F) ∧
      m'.stackDepth = m.stackDepth ∧
      (∀ b' rbs, m.hasRoCStr b' rbs → m'.hasRoCStr b' rbs) := by
  have hncF : ty.isConst = false := by cases hc : ty.isConst <;> simp [hc] at hnc ⊢
  rcases hsl with ⟨hoff, oldRaw, hmOld, rfl⟩
  obtain ⟨newRaw, rfl, hmNew⟩ := toAbsVal_agg_bytesMatch hto
  have hlenEq : newRaw.length = oldRaw.length := by
    rw [hmNew.1, hmOld.1, hlenNew, hlenOld]
  have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat_local hoff
  obtain ⟨m', hwr, hc', hh', hsd', hro'⟩ :=
    Heaplet.writeBytes_ofBytesOnly hblk hrw hro hcf hh hlenEq hlo (by rw [hmNew.1]; exact hhi) hsz
  have hwrT : m.writeTyped tags b so sub ty (.agg newRaw) = some m' := by
    unfold Mem.writeTyped
    have henc : Mem.encodeVal ty (.agg newRaw) = some newRaw := by
      unfold Mem.encodeVal
      rcases hagg with ⟨tag, ht⟩ | ⟨tag, ht⟩ <;> simp [ht]
    have hbl : (newRaw.length == sizeofTy tags ty.unqual) = true := by
      rw [hmNew.1, hlenNew]; exact beq_self_eq_true _
    simp only [bind, Option.bind, guard, pure, Pure.pure, hncF, Bool.not_false, hblk, hal, ↓reduceIte, henc, hbl]
    rw [hsoEq]; exact hwr
  exact ⟨m', Heaplet.ofBytesOnly b so.toInt.toNat newRaw, hwrT,
    ⟨hoff, newRaw, hmNew, rfl⟩, hc', hh', hsd', hro'⟩

/-- `bytesMatch (us.map some) raw` forces `raw = us.map MemByte.byte`. -/
theorem bytesMatch_map_some_eq {us : List UInt8} {raw : List MemByte}
    (hm : bytesMatch (us.map some) raw) : raw = us.map MemByte.byte := by
  apply List.ext_getElem (by simpa using hm.1)
  intro i hi1 hi2
  have hi' : i < (us.map some).length := by simpa using hi2
  have hmi := hm.2 i hi'
  simp only [List.getElem_map] at hmi ⊢
  rw [List.getElem?_eq_getElem hi1] at hmi
  exact Option.some.inj hmi

/-- Convert an initialized concrete byte slice of an owned aligned block into an initialized
`c99PointsTo` for any value `av` decoded from `us.map MemByte.byte`. -/
theorem c99ByteSlice_concrete_to_pointsTo_of_owned_aligned {tags : TypeEnv} {b : Nat}
    {dom : AllocDomain} {sz al : Nat} {off : Int} {ty : CTy} {us : List UInt8}
    {sv : Val} {av : AbsVal}
    (hoff : 0 ≤ off) (hszPos : 0 < sizeofTy tags ty.unqual)
    (hlen : us.length = sizeofTy tags ty.unqual)
    (hhi : off.toNat + sizeofTy tags ty.unqual ≤ sz)
    (halDiv : alignofTy tags ty.unqual ∣ al)
    (hoffAl : off.toNat % alignofTy tags ty.unqual = 0)
    (hdec : decodeVal ty (us.map MemByte.byte) = some sv)
    (hto : toAbsVal sv = some av) :
    IProp.entails
      (@IProp.sep Heaplet _
        (@IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlockAligned b al))
        (c99ByteSlice b off (us.map some)))
      (@IProp.sep Heaplet _
        (@IProp.sep Heaplet _ (c99BlockOwned b dom sz) (c99BlockAligned b al))
        (c99PointsTo tags b off ty (some av))) := by
  intro h hIn
  rcases hIn with ⟨hOA, hBS, hc1, rfl, ⟨hO, hA, hcOA, rfl, ⟨bm, hbmSz, hbmRw, hbmRo, halP, hheap, rfl⟩,
    ⟨bmA, hbaseAl, _, _, rfl⟩⟩, ⟨_, raw, hm, rfl⟩⟩
  have hrawEq : raw = us.map MemByte.byte := bytesMatch_map_some_eq hm
  subst hrawEq
  have hbmEq : bm = bmA := by
    have hbi := hcOA.2.2.2.2.2.2.2.2 b
    simp [Heaplet.ofAllocBlk, Heaplet.ofBlkInfo] at hbi
    exact hbi
  subst hbmEq
  have hbaseMod : (bm.baseAddr + off.toNat) % alignofTy tags ty.unqual = 0 := by
    obtain ⟨k, hk⟩ := halDiv
    have h1 : bm.baseAddr % alignofTy tags ty.unqual = 0 := by
      have : bm.baseAddr % (alignofTy tags ty.unqual * k) = 0 := by rwa [← hk]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ k) (Nat.dvd_of_mod_eq_zero this))
    rw [Nat.add_mod, h1, hoffAl, Nat.zero_add, Nat.zero_mod]
  have hc2 : Heaplet.compat (Heaplet.op (Heaplet.ofAllocBlk b dom bm) (Heaplet.ofBlkInfo b bm))
      (Heaplet.ofBytes b off.toNat (us.map MemByte.byte) bm) := by
    rw [Heaplet.ofBytes_eq_op]
    refine ⟨fun _ => .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.empty]),
      fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
      fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩,
      ⟨fun bid => ⟨.inr rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl⟩,
       fun k => ⟨.inr rfl, .inl rfl⟩,
       fun bid => ?_⟩⟩
    by_cases hbe : bid = b
    · subst hbe; exact .inr (.inr (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytesOnly, Heaplet.empty]))
    · exact .inl (by simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.empty, hbe])
  refine ⟨Heaplet.op (Heaplet.ofAllocBlk b dom bm) (Heaplet.ofBlkInfo b bm),
    Heaplet.ofBytes b off.toNat (us.map MemByte.byte) bm, hc2, ?_,
    ⟨Heaplet.ofAllocBlk b dom bm, Heaplet.ofBlkInfo b bm, hcOA, rfl,
      ⟨bm, hbmSz, hbmRw, hbmRo, halP, hheap, rfl⟩, ⟨bm, hbaseAl, hbmRw, hbmRo, rfl⟩⟩,
    ⟨hoff, hszPos, bm, us.map MemByte.byte, by simpa using hlen, by omega, hbaseMod,
      fun _ => ⟨hbmRw, hbmRo⟩, ⟨sv, hdec, hto⟩, rfl⟩⟩
  change Heaplet.op (Heaplet.op (Heaplet.ofAllocBlk b dom bm) (Heaplet.ofBlkInfo b bm))
      (Heaplet.ofBytesOnly b off.toNat (us.map MemByte.byte)) =
    Heaplet.op (Heaplet.op (Heaplet.ofAllocBlk b dom bm) (Heaplet.ofBlkInfo b bm))
      (Heaplet.ofBytes b off.toNat (us.map MemByte.byte) bm)
  apply Heaplet.ext
  · simp [Heaplet.op, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytes, Heaplet.ofBytesOnly, Heaplet.empty]
  · intro _; simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytes, Heaplet.ofBytesOnly, Heaplet.empty]
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro bid
    by_cases hbe : bid = b <;> simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytes, Heaplet.ofBytesOnly, Heaplet.empty, hbe]
  · intro bid
    by_cases hbe : bid = b <;> simp [Heaplet.op, Heaplet.optOp, Heaplet.ofAllocBlk, Heaplet.ofBlkInfo, Heaplet.ofBytes, Heaplet.ofBytesOnly, Heaplet.empty, hbe]

/-- Decoding an integer type from any `k.bytes` concrete bytes always succeeds. -/
theorem decodeVal_int_concrete {ty : CTy} {k : IntKind} {us : List UInt8}
    (hty : ty.unqual = .int k) (hlen : us.length = k.bytes) :
    ∃ sv v, decodeVal ty (us.map MemByte.byte) = some sv ∧ toAbsVal sv = some (.int k v) := by
  have hgo : ∀ (acc sh : Nat) (l : List UInt8),
      ∃ res, Mem.decodeInt.go acc sh (l.map MemByte.byte) = some res := by
    intro acc sh l
    induction l generalizing acc sh with
    | nil => exact ⟨acc, rfl⟩
    | cons u r ih => exact ih (acc ||| (u.toNat <<< sh)) (sh + 8)
  obtain ⟨res, hres⟩ := hgo 0 0 us
  unfold decodeVal
  simp only [hty, Mem.decodeInt, List.length_map, hlen, beq_self_eq_true, guard, pure, Pure.pure,
    ↓reduceIte, bind, Option.bind, hres, Option.map_some]
  exact ⟨.int k (BitVec.ofNat k.bits res), _, rfl, rfl⟩

/-- Decoding zero bytes produces `0` for any integer type, `false` for `bool`, and `null` for any
pointer or function pointer type. -/
theorem decodeVal_zero_int {ty : CTy} {k : IntKind} (hty : ty.unqual = .int k) :
    ∃ sv, decodeVal ty ((List.replicate k.bytes (0 : UInt8)).map MemByte.byte) = some sv ∧
      toAbsVal sv = some (.int k 0) := by
  have hgo : ∀ (sh n : Nat),
      Mem.decodeInt.go 0 sh ((List.replicate n (0 : UInt8)).map MemByte.byte) = some 0 := by
    intro sh n
    induction n generalizing sh with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, List.map_cons, Mem.decodeInt.go, UInt8.toNat_zero,
        Nat.zero_shiftLeft, Nat.zero_or]
      exact ih (sh + 8)
  unfold decodeVal
  simp only [hty, Mem.decodeInt, List.length_map, List.length_replicate, beq_self_eq_true,
    guard, pure, Pure.pure, ↓reduceIte, bind, Option.bind, hgo, Option.map_some]
  refine ⟨.int k (BitVec.ofNat k.bits 0), rfl, ?_⟩
  simp only [toAbsVal, Option.some.injEq, AbsVal.int.injEq, true_and]
  cases hk : k.signed <;> simp

theorem decodeVal_zero_ptr {ty pty : CTy} (hty : ty.unqual = .ptr pty) :
    decodeVal ty ((List.replicate 8 (0 : UInt8)).map MemByte.byte) = some .null := by
  unfold decodeVal; simp [hty]; rfl

theorem decodeVal_zero_fnPtr {ty rty : CTy} {ptys : List CTy} {va : Bool}
    (hty : ty.unqual = .fnPtr rty ptys va) :
    decodeVal ty ((List.replicate 8 (0 : UInt8)).map MemByte.byte) = some .null := by
  unfold decodeVal; simp [hty]; rfl

theorem decodeVal_zero_bool {ty : CTy} (hty : ty.unqual = .bool) :
    decodeVal ty ((List.replicate 1 (0 : UInt8)).map MemByte.byte) = some (.bool false) := by
  unfold decodeVal; simp [hty]

/-- Concrete byte extraction from an initialized integer `c99PointsTo` of any `IntKind`. -/
theorem c99PointsTo_int_concrete {tags : TypeEnv} {b : Nat} {off : Int} {ty : CTy} {k : IntKind}
    {v : Int} {h : Heaplet} (hty : ty.unqual = .int k)
    (hp : c99PointsTo tags b off ty (some (.int k v)) h) :
    ∃ (us : List UInt8) (sv : Val), us.length = k.bytes ∧
      decodeVal ty (us.map MemByte.byte) = some sv ∧ toAbsVal sv = some (.int k v) ∧
      (@IProp.sep Heaplet _ (c99ByteSlice b off (us.map some)) (fun _ => True)) h := by
  rcases hp with ⟨hoff, _, bm, raw, hlen, _, _, _, ⟨sv, hdec, hto⟩, rfl⟩
  have hlenK : raw.length = k.bytes := by simpa [hty, sizeofTy] using hlen
  have hdec' := hdec
  unfold decodeVal at hdec'
  simp only [hty, Option.map_eq_some_iff] at hdec'
  obtain ⟨bv, hdi, _⟩ := hdec'
  have hconcr : ∀ (acc shift : Nat) (l : List MemByte) (res : Nat),
      Mem.decodeInt.go acc shift l = some res → ∃ us : List UInt8, l = us.map MemByte.byte := by
    intro acc shift l
    induction l generalizing acc shift with
    | nil => intro _ _; exact ⟨[], rfl⟩
    | cons mb rest ih =>
      intro res hgo
      cases mb with
      | byte u =>
        obtain ⟨us, rfl⟩ := ih (acc ||| (u.toNat <<< shift)) (shift + 8) res hgo
        exact ⟨u :: us, rfl⟩
      | undef | ptrFrag _ _ _ _ | fnFrag _ _ _ | bits _ => simp [Mem.decodeInt.go] at hgo
  unfold Mem.decodeInt at hdi
  simp only [hlenK, beq_self_eq_true, guard, pure, Pure.pure, ↓reduceIte, bind, Option.bind] at hdi
  cases hgo : Mem.decodeInt.go 0 0 raw with
  | none => simp [hgo] at hdi
  | some res =>
    obtain ⟨us, rfl⟩ := hconcr 0 0 raw res hgo
    have husLen : us.length = k.bytes := by simpa using hlenK
    refine ⟨us, sv, husLen, hdec, hto, Heaplet.ofBytesOnly b off.toNat (us.map MemByte.byte),
      Heaplet.ofBlkInfo b bm, Heaplet.compat_ofBytesOnly_ofBlkInfo b off.toNat _ bm,
      Heaplet.ofBytes_eq_op b off.toNat _ bm,
      ⟨hoff, us.map MemByte.byte, ⟨by simp, fun i hi => by
        have hi' : i < us.length := by simpa using hi
        simp [hi']⟩, rfl⟩, trivial⟩

/-- Any concrete segment `us.map some` inside a byte list is preserved verbatim by `bytesRefine`. -/
theorem bytesRefine_drop_take {pre suf bs' : List (Option UInt8)} {us : List UInt8}
    (href : bytesRefine (pre ++ us.map some ++ suf) bs') :
    (bs'.drop pre.length).take us.length = us.map some := by
  have hlen : bs'.length = pre.length + us.length + suf.length := by
    have := href.1; simp [List.length_append, List.length_map] at this; omega
  apply List.ext_getElem (by simp [List.length_take, List.length_drop, hlen]; omega)
  intro i hi1 hi2
  have hiU : i < us.length := by simpa using hi2
  have hpi : pre.length + i < (pre ++ us.map some ++ suf).length := by
    simp [List.length_append]; omega
  have hsrc : (pre ++ us.map some ++ suf)[pre.length + i]? = some (some (us[i]'hiU)) := by
    rw [List.getElem?_eq_getElem hpi]
    simp [hiU]
  have hdst := href.2 (pre.length + i) (us[i]'hiU) hsrc
  have hpi' : pre.length + i < bs'.length := by omega
  rw [List.getElem?_eq_getElem hpi'] at hdst
  have hval := Option.some.inj hdst
  simp [List.getElem_take, List.getElem_drop, hval]

end Logic.Soundness
