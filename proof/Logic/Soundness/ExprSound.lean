import Semantics.Step
import Logic.Interface.WPRules
import Logic.Interface.CoreLemmas

/-!
# Soundness of Pure Expression Evaluation (`Logic.Soundness.ExprSound`)

Part of `Logic/Soundness/` (the ONLY layer importing both `Semantics/` and `Logic/Interface/`).
Proves that `Logic.Interface.PureEval` faithfully simulates `Semantics.Eval`
across integer arithmetic, signed overflow/shift/modulo checks (M4), narrow-type
truncation (M5), casts, and boolean truthiness.
-/

namespace Logic.Soundness

open Core Semantics Logic.Interface

/-- Project a concrete `Semantics.Val` to its abstract mathematical `AbsVal`. -/
def toAbsVal : Semantics.Val → Option AbsVal
  | .void => some .void
  | .bool b => some (.bool b)
  | .int k bv => some (.int k (if k.signed then bv.toInt else (bv.toNat : Int)))
  | .flt f => some (.flt f.kind f.bits)
  | .ptr b off sub => some (.ptr b off.toInt sub.lo sub.hi)
  | .fnPtr sym sig => some (.fnPtr sym sig)
  | .null => some .null
  | .agg raw => some (.agg (raw.map fun | .byte u => some u | _ => none))
  | .undef => none

/-- Abstract local environment agrees with concrete `Semantics.LocalEnv` (and `LocalAddrEnv`). -/
def EnvAgree (absEnv : AbsEnv) (locals : LocalEnv) : Prop :=
  ∀ x av, absEnv.vals x = some av → ∃ sv, locals[x]? = some sv ∧ toAbsVal sv = some av

/-- Address-taken local environment agreement (`absEnv.addrs` agrees with `fr.addrLocals`). -/
def AddrEnvAgree (absEnv : AbsEnv) (addrLocals : LocalAddrEnv) : Prop :=
  ∀ x b sz, absEnv.addrs x = some (b, sz) → ∃ ty, addrLocals[x]? = some (b, ty)

theorem addrEnvAgree_ofFn (f : String → Option AbsVal) (addrLocals : LocalAddrEnv) :
    AddrEnvAgree (AbsEnv.ofFn f) addrLocals :=
  fun _ _ _ h => by cases h

theorem addrEnvAgree_update {absEnv : AbsEnv} {addrLocals : LocalAddrEnv} {x : String} {v : AbsVal}
    (hag : AddrEnvAgree absEnv addrLocals) :
    AddrEnvAgree (absEnv.update x v) addrLocals := hag

theorem addrEnvAgree_clearVals {absEnv : AbsEnv} {addrLocals : LocalAddrEnv} (names : List String)
    (hag : AddrEnvAgree absEnv addrLocals) :
    AddrEnvAgree (absEnv.clearVals names) addrLocals := hag

theorem addrEnvAgree_updateAddr {absEnv : AbsEnv} {addrLocals : LocalAddrEnv}
    {x : String} {b sz : Nat} {ty : CTy}
    (hag : AddrEnvAgree absEnv addrLocals) :
    AddrEnvAgree (absEnv.updateAddr x b sz) (addrLocals.insert x (b, ty)) := by
  intro y by_ sz_ hy
  simp only [AbsEnv.updateAddr] at hy
  by_cases hyx : y = x
  · subst hyx
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl, rfl⟩
    exact ⟨ty, by simp⟩
  · have hbf : (y == x) = false := beq_false_of_ne hyx
    have hnc : compare x y ≠ .eq := fun h => hyx (Std.LawfulEqCmp.eq_of_compare h).symm
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy
    obtain ⟨ty', hlk⟩ := hag y by_ sz_ hy
    exact ⟨ty', by rw [Std.TreeMap.getElem?_insert]; simp [hnc, hlk]⟩

theorem envAgree_update {absEnv : AbsEnv} {locals : LocalEnv} {x : String} {av : AbsVal} {sv : Val}
    (hag : EnvAgree absEnv locals) (hval : toAbsVal sv = some av) :
    EnvAgree (absEnv.update x av) (locals.insert x sv) := by
  intro y ay hy
  simp only [AbsEnv.update] at hy
  by_cases hxy : y = x
  · subst hxy
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
    subst hy
    exact ⟨sv, by simp, hval⟩
  · have hbf : (y == x) = false := beq_false_of_ne hxy
    have hnc : compare x y ≠ .eq := fun h => hxy (Std.LawfulEqCmp.eq_of_compare h).symm
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hy
    obtain ⟨sv', hlk, hv'⟩ := hag y ay hy
    exact ⟨sv', by rw [Std.TreeMap.getElem?_insert]; simp [hnc, hlk], hv'⟩

theorem envAgree_zip {names : List String} {sargs : List Val} {aargs : List AbsVal}
    (hlen : names.length = sargs.length)
    (hmap : sargs.mapM toAbsVal = some aargs) :
    EnvAgree (AbsEnv.ofFn (fun name => (names.zip aargs).lookup name))
      (Eval.localEnvOfList (names.zip sargs)) := by
  intro x av hx
  unfold Eval.localEnvOfList
  rw [foldl_insertIfNew_getElem?]; simp only [Option.or]; change ∃ sv, (names.zip sargs).lookup x = some sv ∧ toAbsVal sv = some av
  induction names generalizing sargs aargs with
  | nil => simp [AbsEnv.ofFn] at hx
  | cons n ns ih =>
    cases sargs with
    | nil => cases hlen
    | cons s ss =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hmap
      cases hs : toAbsVal s with
      | none => simp [hs] at hmap
      | some a =>
        simp only [hs] at hmap
        cases hss : ss.mapM toAbsVal with
        | none => simp [hss] at hmap
        | some as =>
          simp only [hss, Option.some.injEq] at hmap
          subst hmap
          simp only [AbsEnv.ofFn, List.zip_cons_cons, List.lookup_cons] at hx ⊢
          cases hxn : (x == n) with
          | true =>
            simp only [hxn, Option.some.injEq] at hx
            subst hx
            exact ⟨s, rfl, hs⟩
          | false =>
            simp only [hxn] at hx
            exact ih (Nat.succ.inj hlen) hss hx

private theorem toAbsVal_int_norm {k : IntKind} {v : Int} :
    toAbsVal (.int k (BitVec.ofInt k.bits v)) = some (.int k (PureEval.normInt k v)) := by
  simp [toAbsVal, PureEval.normInt]

private theorem normInt_of_inRange {k : IntKind} {v : Int} (hs : k.signed = true)
    (hr : k.inRange v = true) : PureEval.normInt k v = v := by
  simp only [PureEval.normInt, hs, ↓reduceIte, BitVec.toInt_ofInt]
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, hs, ↓reduceIte, decide_eq_true_eq] at hr
  cases k <;> simp_all [IntKind.bits]
  all_goals exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem ofIntExact_sound {k : IntKind} {v : Int} {av : AbsVal}
    (h : PureEval.ofIntExact k v = some av) :
    ∃ sv, Eval.ofIntExact k v = some sv ∧ toAbsVal sv = some av := by
  simp only [PureEval.ofIntExact, Eval.ofIntExact] at h ⊢
  cases hs : k.signed with
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
    subst h
    exact ⟨_, rfl, toAbsVal_int_norm⟩
  | true =>
    simp only [hs, ↓reduceIte] at h ⊢
    split at h
    · rename_i hr
      simp only [hr, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      refine ⟨_, rfl, ?_⟩
      rw [toAbsVal_int_norm, normInt_of_inRange hs hr]
    · cases h

theorem asInt_sound {sv : Val} {av : AbsVal} {k : IntKind} {iv : Int}
    (hval : toAbsVal sv = some av) (ha : PureEval.asInt? av = some (k, iv)) :
    Eval.valAsInt? sv = some (k, iv) := by
  cases sv with
  | bool b =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval
    simpa [PureEval.asInt?, Eval.valAsInt?] using ha
  | int k' bv =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval
    simpa [PureEval.asInt?, Eval.valAsInt?] using ha
  | undef => cases hval
  | void | flt _ | ptr _ _ _ | null | fnPtr _ _ | agg _ =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases ha

private theorem bv_toInt_eq_zero_iff {w : Nat} (bv : BitVec w) :
    bv.toInt = 0 ↔ bv.toNat = 0 := by
  constructor
  · intro h
    have := congrArg (BitVec.ofInt w) h
    rw [BitVec.ofInt_toInt] at this
    have := congrArg BitVec.toNat this
    simpa using this
  · intro h
    have : bv = 0#w := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this; simp

theorem isTruthy_sound {sv : Val} {av : AbsVal} {b : Bool}
    (hval : toAbsVal sv = some av) (ht : PureEval.isTruthy av = some b) :
    Eval.isTruthy sv = some b := by
  cases sv with
  | bool x =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval
    simpa [PureEval.isTruthy, Eval.isTruthy] using ht
  | int k bv =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval
    simp only [PureEval.isTruthy, Eval.isTruthy, Option.some.injEq] at ht ⊢
    subst ht
    cases hs : k.signed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : bv.toNat = 0
      · simp [h0]
      · have h1 : (bv.toNat != 0) = true := bne_iff_ne.mpr h0
        have h2 : ((bv.toNat : Int) != 0) = true := bne_iff_ne.mpr (by omega)
        rw [h1, h2]
    | true =>
      simp only [↓reduceIte]
      by_cases h0 : bv.toNat = 0
      · have hi0 : bv.toInt = 0 := (bv_toInt_eq_zero_iff bv).mpr h0
        simp [h0, hi0]
      · have hi0 : bv.toInt ≠ 0 := fun hi => h0 ((bv_toInt_eq_zero_iff bv).mp hi)
        have h1 : (bv.toNat != 0) = true := bne_iff_ne.mpr h0
        have h2 : (bv.toInt != 0) = true := bne_iff_ne.mpr hi0
        rw [h1, h2]
  | ptr _ _ _ =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval; exact ht
  | fnPtr _ _ =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval; exact ht
  | null =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval; exact ht
  | undef => cases hval
  | void | flt _ | agg _ =>
    simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases ht

private theorem bv_toInt_eq_one {k : IntKind} (bv : BitVec k.bits) (h : bv.toInt = 1) : bv.toNat = 1 := by
  have hlt : bv.toNat < 2 ^ k.bits := bv.isLt
  have hbits : 8 ≤ k.bits := by cases k <;> decide
  have hpow : 2 ^ 8 ≤ 2 ^ k.bits := Nat.pow_le_pow_right (by omega) hbits
  rw [BitVec.toInt] at h
  split at h <;> omega

theorem pureCast_sound {target : CTy} {sv : Val} {av av' : AbsVal}
    (hval : toAbsVal sv = some av) (hc : PureEval.evalCast target av = some av') :
    ∃ sv', Eval.evalCast target sv = some sv' ∧ toAbsVal sv' = some av' := by
  simp only [PureEval.evalCast, Eval.evalCast] at hc ⊢
  by_cases hvoid : target.unqual.isVoid = true
  · simp only [hvoid, ↓reduceIte, Option.some.injEq] at hc ⊢
    subst hc
    exact ⟨.void, rfl, rfl⟩
  · simp only [hvoid, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    cases hik : target.unqual.intKind? with
    | some k =>
      simp only [hik] at hc ⊢
      cases sv with
      | int k1 bv =>
        simp only [toAbsVal, Option.some.injEq] at hval; subst hval
        simp only [Option.some.injEq] at hc; subst hc
        exact ⟨_, rfl, toAbsVal_int_norm⟩
      | bool b =>
        simp only [toAbsVal, Option.some.injEq] at hval; subst hval
        simp only [Option.some.injEq] at hc; subst hc
        exact ⟨_, rfl, toAbsVal_int_norm⟩
      | null =>
        simp only [toAbsVal, Option.some.injEq] at hval; subst hval
        simp only [Option.some.injEq] at hc; subst hc
        exact ⟨_, rfl, by simp [toAbsVal]⟩
      | undef => cases hval
      | void | flt _ | ptr _ _ _ | fnPtr _ _ | agg _ =>
        simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
    | none =>
      simp only [hik] at hc ⊢
      cases hu : target.unqual <;> simp only [hu] at hc ⊢
      · cases sv <;> simp only [toAbsVal] at hval <;> try cases hval <;> cases hc
      · simp only [Option.map_eq_some_iff] at hc
        obtain ⟨b, hb, rfl⟩ := hc
        exact ⟨.bool b, by rw [isTruthy_sound hval hb]; rfl, rfl⟩
      · cases sv <;> simp only [toAbsVal] at hval <;> try cases hval <;> cases hc
      · rename_i fk
        cases sv with
        | flt f =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval
          dsimp only at hc ⊢
          split at hc
          · rename_i hfk; cases hc
            have heq : f.kind = fk := (eq_of_beq hfk).symm
            exact ⟨.flt f, by simp [heq], rfl⟩
          · cases hc
        | undef => cases hval
        | void | bool _ | int _ _ | ptr _ _ _ | null | fnPtr _ _ | agg _ =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
      · cases sv with
        | null =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
          exact ⟨.null, rfl, rfl⟩
        | ptr b o s =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
          exact ⟨.ptr b o s, rfl, rfl⟩
        | int k bv =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval
          dsimp only at hc ⊢
          by_cases h0 : ((if k.signed = true then bv.toInt else (bv.toNat : Int)) == 0) = true
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hc; subst hc
            have hz : bv.toNat = 0 := by
              have h0' : (if k.signed = true then bv.toInt else (bv.toNat : Int)) = 0 := eq_of_beq h0
              cases hs : k.signed with
              | false => simp [hs] at h0'; exact h0'
              | true => simp [hs] at h0'; exact (bv_toInt_eq_zero_iff bv).mp h0'
            exact ⟨.null, by simp [hz], rfl⟩
          · simp only [h0] at hc; cases hc
        | undef => cases hval
        | fnPtr sym sig =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval
          dsimp only at hc ⊢
          split at hc
          · rename_i hv; cases hc; exact ⟨.fnPtr sym sig, by simp [hv], rfl⟩
          · cases hc
        | void | bool _ | flt _ | agg _ =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
      · rename_i r ps va
        cases sv with
        | null =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
          exact ⟨.null, rfl, rfl⟩
        | fnPtr sym sig =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval
          cases hc
          exact ⟨.fnPtr sym (if sig.unqual == .fnPtr r ps va then sig else .fnPtr r ps va), rfl, rfl⟩
        | int k bv =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval
          dsimp only at hc ⊢
          by_cases h0 : ((if k.signed = true then bv.toInt else (bv.toNat : Int)) == 0) = true
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hc; subst hc
            have hz : bv.toNat = 0 := by
              have h0' : (if k.signed = true then bv.toInt else (bv.toNat : Int)) = 0 := eq_of_beq h0
              cases hs : k.signed with
              | false => simp [hs] at h0'; exact h0'
              | true => simp [hs] at h0'; exact (bv_toInt_eq_zero_iff bv).mp h0'
            exact ⟨.null, by simp [hz], rfl⟩
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
            by_cases hsig : (r.isVoid && ps == [.int .i32] && !va) = true
            · simp only [hsig, ↓reduceIte] at hc ⊢
              by_cases h1 : ((if k.signed = true then bv.toInt else (bv.toNat : Int)) == 1) = true
              · simp only [h1, ↓reduceIte, Option.some.injEq] at hc; subst hc
                have ho : bv.toNat = 1 := by
                  have h1' : (if k.signed = true then bv.toInt else (bv.toNat : Int)) = 1 := eq_of_beq h1
                  cases hs : k.signed with
                  | false => simp [hs] at h1'; omega
                  | true => simp [hs] at h1'; exact bv_toInt_eq_one bv h1'
                exact ⟨.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ (.fnPtr r ps va), by simp [ho], rfl⟩
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
                by_cases hm1 : ((if k.signed = true then bv.toInt else (bv.toNat : Int)) == -1) = true
                · simp only [hm1, ↓reduceIte, Option.some.injEq] at hc; subst hc
                  have hneg : bv.toInt = -1 := by
                    have hm1' : (if k.signed = true then bv.toInt else (bv.toNat : Int)) = -1 := eq_of_beq hm1
                    cases hs : k.signed with
                    | false => simp [hs] at hm1'
                    | true => simp [hs] at hm1'; exact hm1'
                  have hne0 : bv.toNat ≠ 0 := fun hz => by
                    have := (bv_toInt_eq_zero_iff bv).mpr hz; omega
                  have hne1 : bv.toNat ≠ 1 := by
                    intro ho1
                    have hbits : 8 ≤ k.bits := by cases k <;> decide
                    have hpow : 2 ^ 8 ≤ 2 ^ k.bits := Nat.pow_le_pow_right (by omega) hbits
                    rw [BitVec.toInt, ho1] at hneg
                    split at hneg <;> omega
                  exact ⟨.fnPtr ⟨some "__posix__", "SIG_ERR"⟩ (.fnPtr r ps va),
                    by simp [hne0, hne1, hneg], rfl⟩
                · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
            · simp only [hsig, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
        | undef => cases hval
        | void | bool _ | flt _ | ptr _ _ _ | agg _ =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
      · cases sv <;> simp only [toAbsVal] at hval <;> try cases hval <;> cases hc
      · cases sv with
        | agg raw =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
          exact ⟨.agg raw, rfl, rfl⟩
        | undef => cases hval
        | void | bool _ | int _ _ | flt _ | ptr _ _ _ | null | fnPtr _ _ =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
      · cases sv with
        | agg raw =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
          exact ⟨.agg raw, rfl, rfl⟩
        | undef => cases hval
        | void | bool _ | int _ _ | flt _ | ptr _ _ _ | null | fnPtr _ _ =>
          simp only [toAbsVal, Option.some.injEq] at hval; subst hval; cases hc
      · cases sv <;> simp only [toAbsVal] at hval <;> try cases hval <;> cases hc

theorem castLocal_sound {localTys : LocalTyEnv} {localTysL : List (String × CTy)} {locals : LocalEnv} {name : String}
    {sv : Val} {av av' : AbsVal}
    (htys : ∀ x, localTys[x]? = localTysL.lookup x)
    (hval : toAbsVal sv = some av)
    (hc : castLocal localTysL name av = some av') :
    ∃ sv', Eval.setLocalTyped localTys locals name sv = some (locals.insert name sv') ∧
      toAbsVal sv' = some av' := by
  simp only [castLocal, Eval.setLocalTyped, htys] at hc ⊢
  cases hlk : localTysL.lookup name with
  | none =>
    simp only [hlk] at hc; cases hc
  | some ty =>
    simp only [hlk] at hc
    obtain ⟨sv', hsc, hsv⟩ := pureCast_sound hval hc
    exact ⟨sv', by simp [hsc], hsv⟩

private theorem toAbsVal_i32_ite (P : Prop) [Decidable P] :
    toAbsVal (.int .i32 (if P then (1 : BitVec 32) else 0)) =
      some (.int .i32 (if P then 1 else 0)) := by
  by_cases h : P <;> simp [h] <;> decide

private theorem intBin_sound {op : BinOp} {sv1 sv2 : Val} {av1 av2 av : AbsVal}
    (hv1 : toAbsVal sv1 = some av1) (hv2 : toAbsVal sv2 = some av2)
    (hb : PureEval.evalIntBin op av1 av2 = some av) :
    ∃ sv, Eval.evalIntBinary op sv1 sv2 = some sv ∧ toAbsVal sv = some av := by
  simp only [PureEval.evalIntBin, Eval.evalIntBinary, bind, Option.bind] at hb ⊢
  cases ha1 : PureEval.asInt? av1 with
  | none => simp [ha1] at hb
  | some p1 =>
    obtain ⟨k1, i1⟩ := p1
    have hs1 := asInt_sound hv1 ha1
    rw [ha1] at hb; rw [hs1]
    cases ha2 : PureEval.asInt? av2 with
    | none => simp [ha2] at hb
    | some p2 =>
      obtain ⟨k2, i2⟩ := p2
      have hs2 := asInt_sound hv2 ha2
      rw [ha2] at hb; rw [hs2]
      dsimp only at hb ⊢
      cases op with
      | shl =>
        simp only [guard, pure, Pure.pure, failure, Alternative.failure] at hb ⊢
        by_cases hg : (decide (0 ≤ i2) && decide (i2 < (k1.promote.bits : Int))) = true
        · simp only [hg, ↓reduceIte] at hb ⊢
          cases hs : k1.promote.signed with
          | true =>
            simp only [hs, ↓reduceIte] at hb ⊢
            by_cases hg2 : 0 ≤ i1
            · simp only [hg2, ↓reduceIte] at hb ⊢
              exact ofIntExact_sound hb
            · simp only [hg2] at hb; cases hb
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb ⊢
            subst hb
            exact ⟨_, rfl, by simp [toAbsVal, hs]⟩
        · simp only [hg] at hb; cases hb
      | shr =>
        simp only [guard, pure, Pure.pure, failure, Alternative.failure] at hb ⊢
        by_cases hg : (decide (0 ≤ i2) && decide (i2 < (k1.promote.bits : Int))) = true
        · simp only [hg, ↓reduceIte] at hb ⊢
          cases hs : k1.promote.signed with
          | true =>
            have hne : (BinOp.shr == BinOp.shl) = false := rfl
            simp only [hs, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb ⊢
            subst hb
            exact ⟨_, rfl, by simp [toAbsVal, hs]⟩
          | false =>
            have hne : (BinOp.shr == BinOp.shl) = false := rfl
            simp only [hs, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb ⊢
            subst hb
            exact ⟨_, rfl, by simp [toAbsVal, hs]⟩
        · simp only [hg] at hb; cases hb
      | add => exact ofIntExact_sound hb
      | sub => exact ofIntExact_sound hb
      | mul => exact ofIntExact_sound hb
      | div =>
        simp only [guard, pure, Pure.pure, failure, Alternative.failure] at hb ⊢
        by_cases hnz : (PureEval.normInt (IntKind.usualArith k1 k2) i2 != 0) = true
        · have hnz' : ((if (IntKind.usualArith k1 k2).signed = true then (BitVec.ofInt (IntKind.usualArith k1 k2).bits i2).toInt else ↑(BitVec.ofInt (IntKind.usualArith k1 k2).bits i2).toNat) != 0) = true := hnz
          simp only [hnz, hnz', ↓reduceIte] at hb ⊢
          exact ofIntExact_sound hb
        · simp only [hnz] at hb; cases hb
      | mod =>
        simp only [guard, pure, Pure.pure, failure, Alternative.failure] at hb ⊢
        by_cases hnz : (PureEval.normInt (IntKind.usualArith k1 k2) i2 != 0) = true
        · have hnz' : ((if (IntKind.usualArith k1 k2).signed = true then (BitVec.ofInt (IntKind.usualArith k1 k2).bits i2).toInt else ↑(BitVec.ofInt (IntKind.usualArith k1 k2).bits i2).toNat) != 0) = true := hnz
          simp only [hnz, hnz', ↓reduceIte] at hb ⊢
          cases hdiv : PureEval.ofIntExact (IntKind.usualArith k1 k2)
              (Int.tdiv (PureEval.normInt (IntKind.usualArith k1 k2) i1)
                        (PureEval.normInt (IntKind.usualArith k1 k2) i2)) with
          | none => simp [hdiv] at hb
          | some dv =>
            obtain ⟨sdv, hsd, _⟩ := ofIntExact_sound hdiv
            rw [hdiv] at hb
            have hsd' : Eval.ofIntExact (IntKind.usualArith k1 k2)
              (Int.tdiv (if (IntKind.usualArith k1 k2).signed = true then (BitVec.ofInt (IntKind.usualArith k1 k2).bits i1).toInt else ↑(BitVec.ofInt (IntKind.usualArith k1 k2).bits i1).toNat)
                        (if (IntKind.usualArith k1 k2).signed = true then (BitVec.ofInt (IntKind.usualArith k1 k2).bits i2).toInt else ↑(BitVec.ofInt (IntKind.usualArith k1 k2).bits i2).toNat)) = some sdv := hsd
            rw [hsd']
            exact ofIntExact_sound hb
        · simp only [hnz] at hb; cases hb
      | bitAnd | bitOr | bitXor =>
        simp only [Option.some.injEq] at hb; subst hb
        exact ⟨_, rfl, by simp [toAbsVal]⟩
      | eq | ne | lt | le | gt | ge =>
        simp only [Option.some.injEq] at hb; subst hb
        exact ⟨_, rfl, toAbsVal_i32_ite _⟩

/-- Main expression simulation theorem: pure mathematical `PureEval.evalExpr`
implies concrete `Semantics.Eval.evalExpr` with matching projected value. -/
theorem pureEval_sound {prog : Program} {absEnv : AbsEnv}
    {locals : LocalEnv} {addrLocals : LocalAddrEnv} {globals : GlobalAddrEnv} {m : Mem}
    (hag : EnvAgree absEnv locals) :
    ∀ {e : Expr} {av : AbsVal},
      PureEval.evalExpr absEnv e = some av →
      ∃ sv, Eval.evalExpr prog locals addrLocals globals m e = some sv ∧ toAbsVal sv = some av
  | .intLit k v, av, h => ofIntExact_sound h
  | .nullPtr _, av, h => by cases h; exact ⟨.null, rfl, rfl⟩
  | .var name _, av, h => hag name av h
  | .addrOfFn sym r ps va, av, h => by cases h; exact ⟨.fnPtr sym (.fnPtr r ps va), rfl, rfl⟩
  | .unary op a ty, av, h => by
    simp only [PureEval.evalExpr, Eval.evalExpr, bind, Option.bind] at h ⊢
    cases ha : PureEval.evalExpr absEnv a with
    | none => simp [ha] at h
    | some ava =>
      obtain ⟨sva, hsa, htoa⟩ := pureEval_sound hag ha
      rw [ha] at h; rw [hsa]
      dsimp only at h ⊢
      cases op with
      | neg =>
        cases hi : PureEval.asInt? ava with
        | none => simp [hi] at h
        | some p =>
          obtain ⟨k, iv⟩ := p
          have hsi := asInt_sound htoa hi
          rw [hi] at h
          cases sva with
          | flt _ => simp [Eval.valAsInt?] at hsi
          | void | bool _ | int _ _ | ptr _ _ _ | null | fnPtr _ _ | undef | agg _ =>
            rw [hsi]; exact ofIntExact_sound h
      | bitNot =>
        cases hi : PureEval.asInt? ava with
        | none => simp [hi] at h
        | some p =>
          obtain ⟨k, iv⟩ := p
          have hsi := asInt_sound htoa hi
          rw [hi] at h; rw [hsi]
          simp only [pure, Pure.pure, Option.some.injEq] at h ⊢
          subst h
          exact ⟨_, rfl, by simp [toAbsVal]⟩
      | logNot =>
        cases ht : PureEval.isTruthy ava with
        | none => simp [ht] at h
        | some b =>
          have hst := isTruthy_sound htoa ht
          rw [ht] at h; rw [hst]
          simp only [pure, Pure.pure, Option.some.injEq] at h ⊢
          subst h
          exact ⟨_, rfl, by cases b <;> decide⟩
  | .binary op l r ty, av, h => by
    simp only [PureEval.evalExpr, Eval.evalExpr, bind, Option.bind] at h ⊢
    cases hl : PureEval.evalExpr absEnv l with
    | none => simp [hl] at h
    | some avl =>
      obtain ⟨svl, hsl, htol⟩ := pureEval_sound hag hl
      rw [hl] at h; rw [hsl]
      dsimp only at h ⊢
      cases hr : PureEval.evalExpr absEnv r with
      | none => simp [hr] at h
      | some avr =>
        obtain ⟨svr, hsr, htor⟩ := pureEval_sound hag hr
        rw [hr] at h; rw [hsr]
        dsimp only at h ⊢
        have ⟨_, _, ha1⟩ : ∃ k1 i1, PureEval.asInt? avl = some (k1, i1) := by
          simp only [PureEval.evalIntBin, bind, Option.bind] at h
          cases hx : PureEval.asInt? avl with
          | none => simp [hx] at h
          | some p => exact ⟨p.1, p.2, rfl⟩
        have ⟨_, _, ha2⟩ : ∃ k2 i2, PureEval.asInt? avr = some (k2, i2) := by
          simp only [PureEval.evalIntBin, bind, Option.bind, ha1] at h
          cases hx : PureEval.asInt? avr with
          | none => simp [hx] at h
          | some p => exact ⟨p.1, p.2, rfl⟩
        cases svl with
        | bool _ | int _ _ =>
          cases svr with
          | bool _ | int _ _ => exact intBin_sound htol htor h
          | undef => cases htor
          | void | flt _ | ptr _ _ _ | null | fnPtr _ _ | agg _ =>
            simp only [toAbsVal, Option.some.injEq] at htor; subst htor; cases ha2
        | undef => cases htol
        | void | flt _ | ptr _ _ _ | null | fnPtr _ _ | agg _ =>
          simp only [toAbsVal, Option.some.injEq] at htol; subst htol; cases ha1
  | .cast target arg, av, h => by
    have hcm : ∀ {t : CTy} {s s' : Val} {a a' : AbsVal},
        toAbsVal s = some a → PureEval.evalCast t a = some a' → Eval.evalCast t s = some s' →
        Eval.evalCastMem m t s = some s' := by
      intro t s s' a a' ht hp he
      unfold Eval.evalCastMem
      cases hu : t.unqual with
      | int _ =>
        cases s with
        | ptr _ _ _ =>
          simp only [toAbsVal, Option.some.injEq] at ht; subst ht
          simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hp
        | void | bool _ | int _ _ | flt _ | null | fnPtr _ _ | undef | agg _ => exact he
      | void | bool | flt _ | ptr _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _ | const_ _ => exact he
    simp only [PureEval.evalExpr, bind, Option.bind] at h
    cases ha : PureEval.evalExpr absEnv arg with
    | none => simp [ha] at h
    | some ava =>
      rw [ha] at h; dsimp only at h
      obtain ⟨sva, hsa, htoa⟩ := pureEval_sound (prog := prog) (addrLocals := addrLocals)
        (globals := globals) (m := m) hag ha
      obtain ⟨sv', hsc', hto'⟩ := pureCast_sound htoa h
      have hm := hcm htoa h hsc'
      cases arg with
      | cast tc inner =>
        cases tc with
        | int k =>
          simp only [PureEval.evalExpr, bind, Option.bind] at ha
          cases hi : PureEval.evalExpr absEnv inner with
          | none => simp [hi] at ha
          | some avi =>
            rw [hi] at ha; dsimp only at ha
            obtain ⟨svi, hsi, htoi⟩ := pureEval_sound (prog := prog) (addrLocals := addrLocals)
              (globals := globals) (m := m) hag hi
            obtain ⟨sva2, hsa2, htoa2⟩ := pureCast_sound htoi ha
            obtain ⟨sv2, hsc2, hto2⟩ := pureCast_sound htoa2 h
            have hm1 := hcm htoi ha hsa2
            have hm2 := hcm htoa2 h hsc2
            refine ⟨sv2, ?_, hto2⟩
            simp only [Eval.evalExpr, bind, Option.bind, hsi]
            cases hu : target.unqual with
            | ptr _ =>
              cases hb : (k.bits == 64) with
              | false => simp [hm1, hm2]
              | true =>
                cases svi with
                | null =>
                  simp only [toAbsVal, Option.some.injEq] at htoi; subst htoi
                  simp only [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ha; subst ha
                  simp only [Eval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsa2; subst hsa2
                  simp only [Eval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hsc2
                  have hz : ((0 : BitVec k.bits).toNat == 0) = true := by simp
                  rw [hz] at hsc2; cases hsc2; rfl
                | ptr _ _ _ =>
                  simp only [toAbsVal, Option.some.injEq] at htoi; subst htoi
                  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?] at ha
                | void | bool _ | int _ _ | flt _ | fnPtr _ _ | undef | agg _ => simp [hm1, hm2]
            | void | bool | int _ | flt _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _ | const_ _ =>
              simp [hm1, hm2]
        | void | bool | flt _ | ptr _ | fnPtr _ _ _ | array _ _ | structTy _ | unionTy _ | const_ _ =>
          exact ⟨sv', by
            change (Eval.evalExpr prog locals addrLocals globals m _).bind (Eval.evalCastMem m target) = some sv'
            rw [hsa]; exact hm, hto'⟩
      | nullPtr _ | addrOfFn _ _ _ _ =>
        exact ⟨sv', by
          simp only [Eval.evalExpr, bind, Option.bind] at hsa ⊢
          cases hsa; exact hm, hto'⟩
      | fltLit _ _ | vaArg _ _ =>
        simp [PureEval.evalExpr] at ha
      | intLit _ _ | var _ _ | addrOfLocal _ _ | addrOfGlobal _ _
      | strLit _ | unary _ _ _ | binary _ _ _ _ | ptrAdd _ _ _ | ptrDiff _ _ _
      | fieldAddr _ _ _ =>
        exact ⟨sv', by
          change (Eval.evalExpr prog locals addrLocals globals m _).bind (Eval.evalCastMem m target) = some sv'
          rw [hsa]; exact hm, hto'⟩
  | .fltLit _ _, _, h | .addrOfLocal _ _, _, h | .addrOfGlobal _ _, _, h
  | .strLit _, _, h | .ptrAdd _ _ _, _, h | .ptrDiff _ _ _, _, h | .fieldAddr _ _ _, _, h
  | .vaArg _ _, _, h =>
    by cases h

theorem pureEvalList_sound {prog : Program} {absEnv : AbsEnv}
    {locals : LocalEnv} {addrLocals : LocalAddrEnv} {globals : GlobalAddrEnv} {m : Mem}
    (hag : EnvAgree absEnv locals) :
    ∀ {es : List Expr} {avs : List AbsVal},
      PureEval.evalExprList absEnv es = some avs →
      ∃ svs, Eval.evalExprList prog locals addrLocals globals m es = some svs ∧
        svs.mapM toAbsVal = some avs
  | [], avs, h => by cases h; exact ⟨[], rfl, rfl⟩
  | e :: es, avs, h => by
    simp only [PureEval.evalExprList, Eval.evalExprList, bind, Option.bind, pure, Pure.pure] at h ⊢
    cases he : PureEval.evalExpr absEnv e with
    | none => simp [he] at h
    | some av =>
      obtain ⟨sv, hsv, hto⟩ := pureEval_sound hag he
      rw [he] at h; rw [hsv]
      dsimp only at h ⊢
      cases hes : PureEval.evalExprList absEnv es with
      | none => simp [hes] at h
      | some avs' =>
        obtain ⟨svs, hsvs, htos⟩ := pureEvalList_sound hag hes
        rw [hes] at h; rw [hsvs]
        cases h
        exact ⟨sv :: svs, rfl, by simp [hto, htos]⟩

theorem coerceArgs_id_sound {ptys : List CTy} {sargs : List Val} {aargs : List AbsVal}
    (hlen : sargs.length = ptys.length)
    (hmap : sargs.mapM toAbsVal = some aargs)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip aargs → PureEval.evalCast t v = some v) :
    ∃ coerced, Eval.coerceArgs ptys false sargs = some coerced ∧ coerced.mapM toAbsVal = some aargs := by
  simp only [Eval.coerceArgs, Bool.false_eq_true, ↓reduceIte, hlen, beq_self_eq_true]
  induction ptys generalizing sargs aargs with
  | nil =>
    cases sargs with
    | nil => cases hmap; exact ⟨[], rfl, rfl⟩
    | cons _ _ => cases hlen
  | cons t ts ih =>
    cases sargs with
    | nil => cases hlen
    | cons s ss =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hmap
      cases hs : toAbsVal s with
      | none => simp [hs] at hmap
      | some a =>
        simp only [hs] at hmap
        cases hss : ss.mapM toAbsVal with
        | none => simp [hss] at hmap
        | some as =>
          simp only [hss, Option.some.injEq] at hmap
          subst hmap
          have hc0 := hcast t a (by simp)
          obtain ⟨s', hsc', htos'⟩ := pureCast_sound hs hc0
          have hco : Eval.coerceArg t s = some s' := by
            unfold Eval.coerceArg
            split
            · rename_i _ _ hu; simp [toAbsVal] at hs; subst hs
              simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc0
            · rename_i _ hu; simp [toAbsVal] at hs; subst hs
              simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual, PureEval.isTruthy] at hc0
            · rename_i _ _ _ hu; simp [toAbsVal] at hs; subst hs
              simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc0
            · rename_i _ _ hu; simp [toAbsVal] at hs; subst hs
              simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual] at hc0
            · exact hsc'
          obtain ⟨cs, hcs, htos⟩ := ih (Nat.succ.inj hlen) hss (fun t' v' hv' => hcast t' v' (by simp [hv']))
          exact ⟨s' :: cs, by simp [hco, hcs], by simp [htos', htos]⟩

/-- Generalized argument coercion soundness covering both non-variadic and variadic calls. -/
theorem coerceArgs_gen_sound {ptys : List CTy} {va : Bool} {sargs : List Val} {aargs : List AbsVal}
    (hlen : if va then ptys.length ≤ sargs.length else sargs.length = ptys.length)
    (hmap : sargs.mapM toAbsVal = some aargs)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (aargs.take ptys.length) → PureEval.evalCast t v = some v) :
    ∃ coerced, Eval.coerceArgs ptys va sargs = some coerced ∧ coerced.mapM toAbsVal = some aargs := by
  have hmap_append : ∀ (l1 l2 : List Val) (a1 a2 : List AbsVal),
      l1.mapM toAbsVal = some a1 → l2.mapM toAbsVal = some a2 →
      (l1 ++ l2).mapM toAbsVal = some (a1 ++ a2) := by
    intro l1 l2 a1 a2 h1 h2
    induction l1 generalizing a1 with
    | nil => cases h1; simpa using h2
    | cons x xs ih =>
      simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at h1
      cases hx : toAbsVal x with
      | none => simp [hx] at h1
      | some a =>
        simp only [hx] at h1
        cases hxs : xs.mapM toAbsVal with
        | none => simp [hxs] at h1
        | some as =>
          simp only [hxs, Option.some.injEq] at h1; subst h1
          simp only [List.cons_append, List.mapM_cons, hx, bind, Option.bind, pure, Pure.pure]
          rw [ih as hxs]
  have hmap_split : ∀ (n : Nat) (xs : List Val) (ys : List AbsVal),
      xs.mapM toAbsVal = some ys →
      (xs.take n).mapM toAbsVal = some (ys.take n) ∧ (xs.drop n).mapM toAbsVal = some (ys.drop n) := by
    intro n
    induction n with
    | zero => intro xs ys h; exact ⟨rfl, h⟩
    | succ n ih =>
      intro xs ys h
      cases xs with
      | nil => cases h; exact ⟨rfl, rfl⟩
      | cons x xs =>
        simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at h
        cases hx : toAbsVal x with
        | none => simp [hx] at h
        | some a =>
          simp only [hx] at h
          cases hxs : xs.mapM toAbsVal with
          | none => simp [hxs] at h
          | some as =>
            simp only [hxs, Option.some.injEq] at h; subst h
            obtain ⟨ht, hd⟩ := ih xs as hxs
            exact ⟨by simp [List.mapM_cons, hx, ht], hd⟩
  cases va with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlen
    have htake : aargs.take ptys.length = aargs := by
      have hl : sargs.length = aargs.length := by
        clear hlen hcast
        induction sargs generalizing aargs with
        | nil => cases hmap; rfl
        | cons x xs ih =>
          simp only [List.mapM_cons, bind, Option.bind, pure, Pure.pure] at hmap
          cases hx : toAbsVal x with
          | none => simp [hx] at hmap
          | some a =>
            simp only [hx] at hmap
            cases hxs : xs.mapM toAbsVal with
            | none => simp [hxs] at hmap
            | some as => simp only [hxs, Option.some.injEq] at hmap; subst hmap; simp [ih hxs]
      exact List.take_of_length_le (by omega)
    rw [htake] at hcast
    exact coerceArgs_id_sound hlen hmap hcast
  | true =>
    simp only [↓reduceIte] at hlen
    obtain ⟨hmt, hmd⟩ := hmap_split ptys.length sargs aargs hmap
    have hltake : (sargs.take ptys.length).length = ptys.length := by simp [hlen]
    obtain ⟨fixed, hfix, hmfix⟩ := coerceArgs_id_sound hltake hmt hcast
    simp only [Eval.coerceArgs, ↓reduceIte, hlen, bind, Option.bind, pure, Pure.pure]
    have hfix' : (ptys.zip (sargs.take ptys.length)).mapM (fun x => Eval.coerceArg x.1 x.2) = some fixed := by
      simpa [Eval.coerceArgs, hltake] using hfix
    rw [hfix']
    refine ⟨fixed ++ sargs.drop ptys.length, rfl, ?_⟩
    have hcomb := hmap_append fixed (sargs.drop ptys.length) (aargs.take ptys.length) (aargs.drop ptys.length) hmfix hmd
    simpa [List.take_append_drop] using hcomb

/-- Any C ABI well-typed value of a type other than a struct or union projects cleanly to an
`AbsVal` that is fixed by `PureEval.evalCast`. -/
theorem valHasCTy_toAbsVal {tags : TypeEnv} {ty : CTy} {v : Val} (ht : ValHasCTy tags ty v)
    (hs : PureEval.hasAbsVal ty = true) :
    ∃ av, toAbsVal v = some av ∧ PureEval.evalCast ty av = some av := by
  unfold ValHasCTy at ht
  cases hu : ty.unqual with
  | void =>
    rw [hu] at ht; cases v <;> try cases ht
    exact ⟨.void, rfl, by simp [PureEval.evalCast, hu, CTy.isVoid, CTy.unqual]⟩
  | bool =>
    rw [hu] at ht; cases v <;> try cases ht
    exact ⟨.bool _, rfl, by simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual, PureEval.isTruthy]⟩
  | int k =>
    rw [hu] at ht
    cases v with
    | int k' bv =>
      have hkk : k = k' := ht
      subst hkk
      refine ⟨.int k (if k.signed then bv.toInt else (bv.toNat : Int)), rfl, ?_⟩
      simp only [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual, PureEval.ofIntCast, PureEval.normInt]
      cases hs : k.signed
      · simp [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
      · simp [BitVec.ofInt_toInt]
    | _ => cases ht
  | flt k =>
    rw [hu] at ht
    cases v with
    | flt f =>
      have hfk : f.kind = k := ht
      subst hfk
      exact ⟨.flt f.kind f.bits, rfl, by simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual]⟩
    | _ => cases ht
  | ptr _ =>
    rw [hu] at ht
    cases v with
    | ptr _ _ _ => exact ⟨.ptr _ _ _ _, rfl, by simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual]⟩
    | null => exact ⟨.null, rfl, by simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual]⟩
    | _ => cases ht
  | fnPtr r ps va =>
    rw [hu] at ht
    cases v with
    | null => exact ⟨.null, rfl, by simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual]⟩
    | fnPtr sym sig =>
      have hsig : sig.unqual = .fnPtr r ps va := ht
      exact ⟨.fnPtr sym sig, rfl, by simp [PureEval.evalCast, hu, CTy.isVoid, CTy.intKind?, CTy.unqual, hsig]⟩
    | _ => cases ht
  | array _ _ | const_ _ =>
    rw [hu] at ht; cases v <;> cases ht
  | structTy _ | unionTy _ => simp [PureEval.hasAbsVal, hu] at hs

theorem valHasCTy_list_toAbsVal {tags : TypeEnv} {tys : List CTy} {vs : List Val}
    (hlen : vs.length = tys.length)
    (hs : tys.all PureEval.hasAbsVal = true)
    (ht : ∀ t v, (t, v) ∈ tys.zip vs → ValHasCTy tags t v) :
    ∃ avs, vs.mapM toAbsVal = some avs ∧
      avs.length = tys.length ∧
      ∀ t av, (t, av) ∈ tys.zip avs → PureEval.evalCast t av = some av := by
  induction tys generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons _ _ => cases hlen
  | cons t ts ih =>
    cases vs with
    | nil => cases hlen
    | cons v vs' =>
      simp only [List.all_cons, Bool.and_eq_true] at hs
      obtain ⟨av, hto, hcast⟩ := valHasCTy_toAbsVal (ht t v (by simp)) hs.1
      obtain ⟨avs, hmap, hlen', hcasts⟩ := ih (Nat.succ.inj hlen) hs.2 (fun t' v' hv' => ht t' v' (by simp [hv']))
      refine ⟨av :: avs, by simp [hto, hmap], by simp [hlen'], ?_⟩
      intro t' av' hm
      simp only [List.zip_cons_cons, List.mem_cons] at hm
      rcases hm with heq | hmem
      · cases heq; exact hcast
      · exact hcasts t' av' hmem

end Logic.Soundness
