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
      (bm.baseAddr.toNat + off.toNat) % alignofTy tags ty.unqual = 0 ∧
      (!ty.isConst = true → bm.perm = .rw) ∧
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
      bm.baseAddr.toNat % alignofTy tags ty.unqual = 0 ∧
      (!ty.isConst = true → bm.perm = .rw) ∧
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
     fun _ => .inr (.inr rfl), fun _ => .inl rfl, fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩⟩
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
    | void | bool _ | int _ _ | flt _ | undef => simp at hdec

/-! ## 2. Pure Separation-Algebra Repacking Helpers -/

theorem compat_ofStackFuel_left (k : Nat) (h : Heaplet) :
    Heaplet.compat (Heaplet.ofStackFuel k) h :=
  ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl,
   fun _ => ⟨.inl rfl, .inl rfl, .inl rfl⟩⟩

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

theorem evalCast_encodeVal (tags : TypeEnv) {ty : CTy} {sv sv' : Val}
    (hsz : sizeofTy tags ty.unqual > 0)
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
    | void | ptr _ _ _ | fnPtr _ _ | undef => simp at hc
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
    | void | ptr _ _ _ | fnPtr _ _ | null | undef =>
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
    | void | bool _ | flt _ | undef => simp at hc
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
    | void | bool _ | flt _ | ptr _ _ _ | undef => simp at hc
  | array _ _ =>
    simp [hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc
  | structTy _ =>
    simp [hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc
  | unionTy _ =>
    simp [hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc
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
  · exact hdec
  · exact hdec
  · exact hdec

theorem writeTyped_of_encode {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {sub : SubObj}
    {ty : CTy} {blk : Block} {sv : Val} {bs : List MemByte}
    (hnc : !ty.isConst = true)
    (hblk : m.blocks b = some blk)
    (hal : Mem.isAligned blk off (alignofTy tags ty.unqual) = true)
    (henc : encodeVal ty sv = some bs)
    (hwr : m.writeBytes b off sub bs = some m') :
    m.writeTyped tags b off sub ty sv = some m' := by
  unfold Mem.writeTyped Mem.encodeVal
  have hnc' : ty.isConst = false := by cases hc : ty.isConst <;> simp [hc] at hnc ⊢
  simp only [bind, Option.bind, guard, pure, Pure.pure, hnc', Bool.not_false, hblk, hal, ↓reduceIte]
  unfold encodeVal at henc
  cases hu : ty.unqual <;> cases sv <;> simp only [hu] at henc ⊢
  all_goals try cases henc
  case bool.bool => exact hwr
  case ptr.fnPtr => rw [henc]; exact hwr
  case int.int k k' bv =>
    by_cases heq : k = k'
    · subst heq; simp only [↓reduceDIte, Option.some.injEq] at henc ⊢; subst henc; exact hwr
    · simp [heq] at henc
  case flt.flt fk f =>
    cases f with
    | mk fk' bits =>
      cases fk <;> cases fk' <;> simp at henc
      · subst henc; exact hwr
      · subst henc
        dsimp only
        have hb : BitVec.ofNat 64 bits.toNat = bits.toBitVec := by
          apply BitVec.eq_of_toNat_eq
          simp
        simpa [hb] using hwr
  case ptr.ptr => exact hwr
  case ptr.null => exact hwr
  case fnPtr.null => exact hwr
  case fnPtr.fnPtr r ps va sym sig =>
    by_cases hsig : (sig.unqual == .fnPtr r ps va) = true
    · simp only [hsig, ↓reduceIte, Option.some.injEq] at henc ⊢; subst henc; exact hwr
    · simp [hsig] at henc

theorem evalFieldAddr_sound {pol : SemPolicy} {prog : Program} {locals : LocalEnv}
    {addrLocals : LocalAddrEnv} {globals : GlobalAddrEnv} {m : Mem}
    {env : AbsEnv} {base : Expr} {tag fld : String} {b : BlockId} {off : Int} {lo hi : Nat}
    {fl : FieldLayout} {blk : Block}
    (hag : EnvAgree env locals)
    (hbase : PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hfl : fieldLayout? prog.tags tag fld = some fl)
    (hbit : fl.bitOffset? = none)
    (hblk : m.blocks b = some blk)
    (hoff : 0 ≤ off)
    (hlo : lo ≤ off.toNat + fl.offset)
    (hhi : off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi)
    (hhiSz : hi ≤ blk.size) :
    Eval.evalExpr pol prog locals addrLocals globals m (.fieldAddr base tag fld) =
      some (.ptr b (Int64.ofInt (off.toNat + fl.offset))
        ⟨off.toNat + fl.offset, off.toNat + fl.offset + sizeofTy prog.tags fl.ty, Nat.le_add_right _ _⟩) := by
  obtain ⟨svBase, hseBase, htoBase⟩ := pureEval_sound (pol := pol) (prog := prog)
    (addrLocals := addrLocals) (globals := globals) (m := m) hag hbase
  cases svBase with
  | ptr b' so ssub =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at htoBase
    rcases htoBase with ⟨rfl, rfl, rfl, rfl⟩
    have hg1 : decide (0 ≤ so.toInt) = true := decide_eq_true hoff
    have hg2 : (decide (ssub.lo ≤ so.toInt.toNat + fl.offset) &&
        decide (so.toInt.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ ssub.hi) &&
        decide (ssub.hi ≤ blk.size)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hlo, hhi⟩, hhiSz⟩
    unfold Eval.evalExpr
    simp only [hseBase, hblk, hfl, hbit, Option.isNone_none, bind, Option.bind, guard, pure, Pure.pure,
      hoff, ↓reduceIte, hg2, Int.natCast_add]
  | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef =>
    simp [toAbsVal] at htoBase

theorem isAligned_of_nat {blk : Block} {off al : Nat}
    (hoffLt : off < 2 ^ 63) (halPos : 0 < al)
    (hmod : (blk.baseAddr.toNat + off) % al = 0) :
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
    (halPos : 0 < al) (hmod : blk.baseAddr.toNat % al = 0) :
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
          blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr) ∧
      (∀ sym bid, h.globAddrs sym = some bid → sym = g.sym ∧ bid = b ∧ ∃ gty, globals.lookup sym = some (b, gty)) ∧
      (∀ k, h.roBytes k = none) := by
  let tags := prog.tags
  rcases hobj with ⟨hgl, blk, hblk, hdom, hperm, hszEq, halEq, hbaseMod, hvalOk⟩
  by_cases hcond : sizeofTy tags g.ty.unqual > 0 ∧ (!g.ty.isConst = true → g.isConst = false)
  · rcases hcond with ⟨hszPos, hnc⟩
    let sz := sizeofTy tags g.ty.unqual
    let bm : BlockMeta := ⟨blk.size, blk.align, blk.perm, blk.baseAddr⟩
    have hszBlk : sz ≤ blk.size := by
      have h1 := sizeofTy_unqual prog.tags g.ty
      dsimp only [sz, tags] at *; omega
    have hszLe : sz ≤ bm.size := hszBlk
    have halMod : bm.baseAddr.toNat % alignofTy tags g.ty.unqual = 0 := by
      have h1 := alignofTy_unqual prog.tags g.ty
      have hpos := alignofTy_pos prog.tags g.ty.unqual
      have heq : blk.align = alignofTy prog.tags g.ty.unqual := by omega
      dsimp only [bm, tags]; rwa [← heq]
    have hpermRw : (!g.ty.isConst = true → bm.perm = .rw) := by
      intro hnotc
      have hgc : g.isConst = false := hnc hnotc
      dsimp only [bm]; simp [hperm, hgc]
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
            blk'.perm = bm'.perm ∧ blk'.baseAddr = bm'.baseAddr) ∧
        (∀ sym bid, h.globAddrs sym = some bid → sym = g.sym ∧ bid = b ∧ ∃ gty, globals.lookup sym = some (b, gty)) ∧
        (∀ k, h.roBytes k = none) := by
      intro rawBs hlen hget
      refine ⟨rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, fun _ => rfl⟩
      · intro bid i byte hbget
        simp only [Heaplet.ofGlobalBytes] at hbget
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
        simp only [Heaplet.ofGlobalBytes] at hmget
        split at hmget
        · rename_i hbeq
          cases hmget
          exact ⟨eq_of_beq hbeq, blk, hblk, rfl, rfl, rfl, rfl⟩
        · cases hmget
      · intro sym bid hgget
        simp only [Heaplet.ofGlobalBytes] at hgget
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
  · refine ⟨Heaplet.empty, ?_, rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, fun _ => rfl⟩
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
            blk.perm = bm.perm ∧ blk.baseAddr = bm.baseAddr) ∧
        (∀ sym bid, h.globAddrs sym = some bid → bid ∈ bs ∧ ∃ gty, globals.lookup sym = some (bid, gty)) ∧
        (∀ k, h.roBytes k = none)
  | [], [], _, _, _, _ =>
    ⟨Heaplet.empty, rfl, rfl, (fun _ _ _ h => by cases h), (fun _ => rfl), (fun _ => rfl),
     (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ => rfl)⟩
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
    obtain ⟨h1, h1Ent, h1sf, h1bytes, h1tok, h1ro, h1meta, h1ga, h1rob⟩ := build_one_global h0
    obtain ⟨h2, h2List, h2sf, h2bytes, h2tok, h2ro, h2meta, h2ga, h2rob⟩ :=
      build_globals_list gs' bs' (fun i => isStdioFn (i + 1)) hlen' hnodup' hrestObj
    have hcompat : Heaplet.compat h1 h2 := by
      refine ⟨fun ⟨bid, i⟩ => ?_, fun bid => .inl (h1tok bid), fun bid => .inl (h1ro bid),
        fun bid => ?_, fun sym => ?_, fun k => ⟨.inl (h1rob k), .inr (h2rob k), .inl (h1rob k)⟩⟩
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
      by simp [Heaplet.op, h1sf, h2sf], ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- Mint `StackFuel 63 ∗ (c99InitialGlobals prog ∗ ofStackSnapshot m)` from `GlobalInitOk`. -/
theorem c99InitialGlobals_of_globalInitOk {prog : Program} {globals : GlobalAddrEnv} {m : Mem}
    (hstack : m.stackDepth + 63 ≤ m.maxStackDepth)
    (hglob : Eval.GlobalInitOk prog globals m) :
    ∃ hGlobs,
      c99InitialGlobals prog hGlobs ∧
      Heaplet.compat hGlobs (Heaplet.ofStackSnapshot m) ∧
      Heaplet.compat (Heaplet.ofStackFuel 63) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m)) ∧
      Heaplet.Holds globals m
        (Heaplet.op (Heaplet.ofStackFuel 63) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m))) := by
  rcases hglob with ⟨bs, hlen, hnodup, hobj⟩
  obtain ⟨hGlobs, hGProp, hsf, hbytes, htok, hro, hmeta, hga, hrob⟩ :=
    build_globals_list (Core.allInitGlobals prog) bs (fun i => decide (prog.globals.length ≤ i)) hlen hnodup hobj
  have hcGS : Heaplet.compat hGlobs (Heaplet.ofStackSnapshot m) := by
    refine ⟨fun _ => .inr rfl, fun _ => .inr rfl, fun _ => .inr (.inl rfl),
      fun _ => .inr (.inl rfl), fun _ => .inr (.inl rfl), fun ⟨bid, i⟩ => ⟨.inl (hrob _), ?_, .inl (hrob _)⟩⟩
    cases hb : hGlobs.bytes (bid, i) with
    | none => exact .inl rfl
    | some byte =>
      right
      obtain ⟨_, blk, hblk, hdom, _, _⟩ := hbytes bid i byte hb
      have hne : (AllocDomain.global == AllocDomain.stack) = false := rfl
      simp [Heaplet.ofStackSnapshot, hblk, hdom, hne]
  have hcF : Heaplet.compat (Heaplet.ofStackFuel 63) (Heaplet.op hGlobs (Heaplet.ofStackSnapshot m)) :=
    compat_ofStackFuel_left 63 _
  refine ⟨hGlobs, hGProp, hcGS, hcF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Heaplet.op, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, hsf]; omega
  · intro bid i byte hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot] at hget
    cases hb : hGlobs.bytes (bid, i) with
    | none => simp [hb] at hget
    | some b1 =>
      simp only [hb, Option.some.injEq] at hget; subst hget
      obtain ⟨_, blk, hblk, _, hiLt, hbeq⟩ := hbytes bid i b1 hb
      exact ⟨blk, hblk, hiLt, hbeq⟩
  · intro bid dom hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, htok] at hget
  · intro bid rbs hget
    simp [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, hro] at hget
  · intro bid bm hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot] at hget
    cases hm : hGlobs.blkMeta bid with
    | none => simp [hm] at hget
    | some bm1 =>
      simp only [hm, Option.some.injEq] at hget; subst hget
      exact (hmeta bid bm1 hm).2
  · intro sym bid hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot] at hget
    cases hg : hGlobs.globAddrs sym with
    | none => simp [hg] at hget
    | some bid1 =>
      simp only [hg, Option.some.injEq] at hget; subst hget
      exact (hga sym bid1 hg).2
  · intro bid i byte hget
    simp only [Heaplet.op, Heaplet.optOp, Heaplet.ofStackFuel, Heaplet.ofStackSnapshot, hrob] at hget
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

end Logic.Soundness
