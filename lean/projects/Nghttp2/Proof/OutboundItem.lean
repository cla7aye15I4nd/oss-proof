import Nghttp2.Proof.DataStructs

/-!
# Verified Safety & Termination Proofs for `lib/nghttp2_outbound_item.c` (`Nghttp2.Proof.OutboundItem`)

Proves all 5 contracted exported APIs in `lib/nghttp2_outbound_item.c` on the real linked program
(`Nghttp2.Proof.linked`) using `SepLogic.PCM` + `LoopFreeTerm`:
1. `nghttp2_data_provider_wrap_contains_read_callback`
2. `nghttp2_outbound_item_init`
3. `nghttp2_outbound_queue_push`
4. `nghttp2_outbound_queue_pop`
5. `nghttp2_outbound_queue_remove`
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.OutboundItem

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Nghttp2.Spec Nghttp2.Proof Nghttp2.Proof.PCM Nghttp2.Proof.Callbacks
open Nghttp2.Proof.Simple Nghttp2.Proof.LoopFreeTerm Nghttp2.Proof.DataStructs
open Nghttp2.Lib.OutboundItem

/-! ## 0. Reusable Small-Environment Layout Evaluator & Pure Lemmas -/

private def stepFastSize (recTag : CTy → Nat × Nat) : CTy → Nat × Nat
  | .void => (0, 1)
  | .int k => (k.bytes, k.align)
  | .const_ t | .typedef _ t | .atomic t => stepFastSize recTag t
  | .ptr _ | .fnPtr _ _ _ => (8, 8)
  | .array t (some n) => let p := stepFastSize recTag t; (n * p.1, p.2)
  | .array t none => (0, (stepFastSize recTag t).2)
  | .anonStruct flds => (stepFastStructSize recTag 0 1 flds, stepFastAlignFields recTag flds 1)
  | .anonUnion flds => (stepFastUnionSize recTag 0 1 flds, stepFastAlignFields recTag flds 1)
  | .structTy tag => recTag (.structTy tag)
  | .unionTy tag => recTag (.unionTy tag)
  | .enumTy _ _ => (4, 4)
  | .vaList => (24, 8)
  | .bitField t w sh => ((sh + w + 7) / 8, (stepFastSize recTag t).2)
  | .bool => (1, 1)
  | .flt k => (k.bytes, k.bytes)
  | .aligned n t => ((stepFastSize recTag t).1, n)
  | .int128 _ => (16, 16)
  | .vector _ n => (n, n)
where
  stepFastStructSize (recTag : CTy → Nat × Nat) (bo align : Nat) : List (String × CTy) → Nat
    | [] => alignUp ((bo + 7) / 8) align
    | (fname, fty) :: rest =>
      let p := stepFastSize recTag fty
      let fa := max 1 p.2
      let fsz := p.1
      let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
      stepFastStructSize recTag (start + fty.bitWidth?.getD (8 * fsz))
        (if fname == "" && fty.bitWidth?.isSome then align else max align fa) rest
  stepFastUnionSize (recTag : CTy → Nat × Nat) (sz align : Nat) : List (String × CTy) → Nat
    | [] => alignUp sz align
    | (fname, fty) :: rest =>
      let p := stepFastSize recTag fty
      let fsz := match fty.bitWidth? with | some w => (w + 7) / 8 | none => p.1
      stepFastUnionSize recTag (max sz fsz)
        (if fname == "" && fty.bitWidth?.isSome then align else max align p.2) rest
  stepFastAlignFields (recTag : CTy → Nat × Nat) : List (String × CTy) → Nat → Nat
    | [], acc => acc
    | (fname, fty) :: rest, acc =>
      stepFastAlignFields recTag rest
        (if fname == "" && fty.bitWidth?.isSome then acc else max acc (stepFastSize recTag fty).2)

def fastLayout (small : TypeEnv) : Nat → CTy → Nat × Nat
  | 0, ty => stepFastSize (fun | .structTy _ => (0, 1) | .unionTy _ => (0, 1) | _ => (0, 1)) ty
  | d + 1, ty =>
    let recPrev : CTy → Nat × Nat := fun
      | .structTy t => fastLayout small d (.structTy t)
      | .unionTy t => fastLayout small d (.unionTy t)
      | _ => (0, 1)
    stepFastSize (fun
      | .structTy tag =>
        match small.lookup tag with
        | some (.structDef flds a) =>
          (stepFastSize.stepFastStructSize recPrev 0 a flds,
           stepFastSize.stepFastAlignFields recPrev flds a)
        | _ => (0, 1)
      | .unionTy tag =>
        match small.lookup tag with
        | some (.unionDef flds a) =>
          (stepFastSize.stepFastUnionSize recPrev 0 a flds,
           stepFastSize.stepFastAlignFields recPrev flds a)
        | _ => (0, 1)
      | _ => (0, 1)) ty

private def stepClosedIn (recTag : CTy → Bool) : CTy → Bool
  | .void | .int _ | .ptr _ | .enumTy _ _ | .fnPtr _ _ _
  | .vaList | .bool | .flt _ | .int128 _ | .vector _ _ => true
  | .const_ t | .array t _ | .bitField t _ _ | .typedef _ t
  | .aligned _ t | .atomic t => stepClosedIn recTag t
  | .anonStruct flds | .anonUnion flds => stepClosedInFields recTag flds
  | .structTy tag => recTag (.structTy tag)
  | .unionTy tag => recTag (.unionTy tag)
where
  stepClosedInFields (recTag : CTy → Bool) : List (String × CTy) → Bool
    | [] => true
    | (_, t) :: rest => stepClosedIn recTag t && stepClosedInFields recTag rest

def tyClosedIn (small : TypeEnv) : Nat → CTy → Bool
  | 0, ty => stepClosedIn (fun _ => false) ty
  | d + 1, ty => stepClosedIn (fun
      | .structTy tag =>
        match small.lookup tag with
        | some (.structDef flds _) => stepClosedIn.stepClosedInFields (fun
            | .structTy t => tyClosedIn small d (.structTy t)
            | .unionTy t => tyClosedIn small d (.unionTy t)
            | _ => true) flds
        | _ => false
      | .unionTy tag =>
        match small.lookup tag with
        | some (.unionDef flds _) => stepClosedIn.stepClosedInFields (fun
            | .structTy t => tyClosedIn small d (.structTy t)
            | .unionTy t => tyClosedIn small d (.unionTy t)
            | _ => true) flds
        | _ => false
      | _ => true) ty

def fieldsClosedIn (small : TypeEnv) (d : Nat) : List (String × CTy) → Bool
  | [] => true
  | (_, t) :: rest => tyClosedIn small d t && fieldsClosedIn small d rest

def fastFindStructField (small : TypeEnv) (d bo : Nat) (target : String) :
    List (String × CTy) → Option (Nat × CTy)
  | [] => none
  | (fname, fty) :: rest =>
    let p := fastLayout small d fty
    let fsz := p.1
    let fa := max 1 p.2
    let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
    if fname == target then
      some (start / 8, match fty with | .bitField t w _ => .bitField t w (start % 8) | t => t)
    else fastFindStructField small d (start + fty.bitWidth?.getD (8 * fsz)) target rest

private theorem stepFast_eq {env : TypeEnv} {fl : Nat}
    {recTag : CTy → Bool} {recLay : CTy → Nat × Nat}
    (hTag : ∀ tag,
      (recTag (.structTy tag) = true →
        sizeofAux env fl (.structTy tag) = (recLay (.structTy tag)).1 ∧
        alignofAux env fl (.structTy tag) = (recLay (.structTy tag)).2) ∧
      (recTag (.unionTy tag) = true →
        sizeofAux env fl (.unionTy tag) = (recLay (.unionTy tag)).1 ∧
        alignofAux env fl (.unionTy tag) = (recLay (.unionTy tag)).2)) :
    (∀ ty, stepClosedIn recTag ty = true →
      sizeofAux env fl ty = (stepFastSize recLay ty).1 ∧
      alignofAux env fl ty = (stepFastSize recLay ty).2) ∧
    (∀ flds, stepClosedIn.stepClosedInFields recTag flds = true →
      (∀ bo al, sizeofStructFields env fl bo al flds = stepFastSize.stepFastStructSize recLay bo al flds) ∧
      (∀ sz al, sizeofUnionFields env fl sz al flds = stepFastSize.stepFastUnionSize recLay sz al flds) ∧
      (∀ al, alignofFields env fl flds al = stepFastSize.stepFastAlignFields recLay flds al)) := by
  suffices h : ∀ (n : Nat),
      (∀ ty, sizeOf ty ≤ n → stepClosedIn recTag ty = true →
        sizeofAux env fl ty = (stepFastSize recLay ty).1 ∧
        alignofAux env fl ty = (stepFastSize recLay ty).2) ∧
      (∀ flds, sizeOf flds ≤ n → stepClosedIn.stepClosedInFields recTag flds = true →
        (∀ bo al, sizeofStructFields env fl bo al flds = stepFastSize.stepFastStructSize recLay bo al flds) ∧
        (∀ sz al, sizeofUnionFields env fl sz al flds = stepFastSize.stepFastUnionSize recLay sz al flds) ∧
        (∀ al, alignofFields env fl flds al = stepFastSize.stepFastAlignFields recLay flds al)) by
    exact ⟨fun ty ht => (h (sizeOf ty)).1 ty (Nat.le_refl _) ht,
           fun fs hf => (h (sizeOf fs)).2 fs (Nat.le_refl _) hf⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun ty hle => ?_, fun fs hle => ?_⟩
    · cases ty <;> simp_all
    · cases fs <;> simp_all
  | succ n ih =>
    refine ⟨fun ty hle hcl => ?_, fun fs hle hcl => ?_⟩
    · cases ty with
      | «void» => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | «int» _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | ptr _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | enumTy _ _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | fnPtr _ _ _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | vaList => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | bool => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | flt _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | int128 _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | vector _ _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | structTy tag => exact (hTag tag).1 hcl
      | unionTy tag => exact (hTag tag).2 hcl
      | const_ t =>
        simp only [sizeofAux, alignofAux, stepFastSize]
        exact ih.1 t (by simp at hle; omega) hcl
      | typedef _ t =>
        simp only [sizeofAux, alignofAux, stepFastSize]
        exact ih.1 t (by simp at hle; omega) hcl
      | atomic t =>
        simp only [sizeofAux, alignofAux, stepFastSize]
        exact ih.1 t (by simp at hle; omega) hcl
      | aligned _ t =>
        have h1 := ih.1 t (by simp at hle; omega) hcl
        exact ⟨by simp [sizeofAux, stepFastSize, h1.1], by simp [alignofAux, stepFastSize]⟩
      | bitField t _ _ =>
        have h1 := ih.1 t (by simp at hle; omega) hcl
        exact ⟨by simp [sizeofAux, stepFastSize], by simp [alignofAux, stepFastSize, h1.2]⟩
      | array t sz =>
        have h1 := ih.1 t (by simp at hle; omega) hcl
        cases sz <;> simp [stepFastSize, h1.1, h1.2]
      | anonStruct flds =>
        have h1 := ih.2 flds (by simp at hle; omega) hcl
        exact ⟨by simp [stepFastSize, h1.1 0 1], by simp [stepFastSize, h1.2.2 1]⟩
      | anonUnion flds =>
        have h1 := ih.2 flds (by simp at hle; omega) hcl
        exact ⟨by simp [sizeofAux, stepFastSize, h1.2.1 0 1], by simp [alignofAux, stepFastSize, h1.2.2 1]⟩
    · cases fs with
      | nil => exact ⟨fun _ _ => by simp [sizeofStructFields, stepFastSize.stepFastStructSize],
                      fun _ _ => by simp [sizeofUnionFields, stepFastSize.stepFastUnionSize],
                      fun _ => by simp [alignofFields, stepFastSize.stepFastAlignFields]⟩
      | cons hd tl =>
        rcases hd with ⟨fname, fty⟩
        simp only [stepClosedIn.stepClosedInFields, Bool.and_eq_true] at hcl
        have h1 := ih.1 fty (by simp at hle; omega) hcl.1
        have h2 := ih.2 tl (by simp at hle; omega) hcl.2
        refine ⟨fun bo al => ?_, fun sz al => ?_, fun al => ?_⟩
        · unfold sizeofStructFields stepFastSize.stepFastStructSize
          rw [h1.1, h1.2]; exact h2.1 _ _
        · unfold sizeofUnionFields stepFastSize.stepFastUnionSize
          rw [h1.1, h1.2]; exact h2.2.1 _ _
        · unfold alignofFields stepFastSize.stepFastAlignFields
          rw [h1.2]; exact h2.2.2 _

private theorem tyClosedIn_fast_eq {env small : TypeEnv}
    (hsub : ∀ tag defn, small.lookup tag = some defn → env.lookup tag = some defn) :
    ∀ d fl, d ≤ fl →
      ∀ ty, tyClosedIn small d ty = true →
        sizeofAux env fl ty = (fastLayout small d ty).1 ∧
        alignofAux env fl ty = (fastLayout small d ty).2 := by
  intro d
  induction d with
  | zero =>
    intro fl _ ty hcl
    exact (stepFast_eq (env := env) (fl := fl) (recTag := fun _ => false)
      (recLay := fun | .structTy _ => (0, 1) | .unionTy _ => (0, 1) | _ => (0, 1))
      (fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩)).1 ty hcl
  | succ d ihD =>
    intro fl hle ty hcl
    cases fl with
    | zero => omega
    | succ fl' =>
      have ihPrev := ihD fl' (by omega)
      have hSubStep := stepFast_eq (env := env) (fl := fl')
        (recTag := fun
          | .structTy t => tyClosedIn small d (.structTy t)
          | .unionTy t => tyClosedIn small d (.unionTy t)
          | _ => true)
        (recLay := fun
          | .structTy t => fastLayout small d (.structTy t)
          | .unionTy t => fastLayout small d (.unionTy t)
          | _ => (0, 1))
        (fun tag => ⟨fun h => ihPrev (.structTy tag) h, fun h => ihPrev (.unionTy tag) h⟩)
      refine (stepFast_eq (env := env) (fl := fl' + 1) ?_).1 ty hcl
      intro tag
      refine ⟨?_, ?_⟩
      · intro h
        cases hl : small.lookup tag with
        | none => simp only [hl] at h; cases h
        | some defn =>
          simp only [hl] at h
          cases defn with
          | unionDef _ _ => cases h
          | enumDef _ => cases h
          | structDef flds a =>
            unfold sizeofAux alignofAux
            rw [hsub tag _ hl]; simp only [hl]
            exact ⟨(hSubStep.2 flds h).1 0 a, (hSubStep.2 flds h).2.2 a⟩
      · intro h
        cases hl : small.lookup tag with
        | none => simp only [hl] at h; cases h
        | some defn =>
          simp only [hl] at h
          cases defn with
          | structDef _ _ => cases h
          | enumDef _ => cases h
          | unionDef flds a =>
            unfold sizeofAux alignofAux
            rw [hsub tag _ hl]; simp only [hl]
            exact ⟨(hSubStep.2 flds h).2.1 0 a, (hSubStep.2 flds h).2.2 a⟩

theorem sizeofTy_eq_fast {env small : TypeEnv} {d : Nat} {ty : CTy}
    (hsub : ∀ tag defn, small.lookup tag = some defn → env.lookup tag = some defn)
    (hd : d ≤ env.length + 1) (hcl : tyClosedIn small d ty = true) :
    sizeofTy env ty = (fastLayout small d ty).1 :=
  (tyClosedIn_fast_eq hsub d (env.length + 1) hd ty hcl).1

theorem alignofTy_eq_fast {env small : TypeEnv} {d : Nat} {ty : CTy}
    (hsub : ∀ tag defn, small.lookup tag = some defn → env.lookup tag = some defn)
    (hd : d ≤ env.length + 1) (hcl : tyClosedIn small d ty = true) :
    alignofTy env ty = (fastLayout small d ty).2 :=
  (tyClosedIn_fast_eq hsub d (env.length + 1) hd ty hcl).2

theorem findStructField_eq_fast_small {env small : TypeEnv} {d : Nat} {bo : Nat} {fld : String}
    {flds : List (String × CTy)}
    (hsub : ∀ tag defn, small.lookup tag = some defn → env.lookup tag = some defn)
    (hd1 : d ≤ env.length + 1)
    (hcl : fieldsClosedIn small d flds = true) :
    findStructField env bo fld flds = fastFindStructField small d bo fld flds := by
  induction flds generalizing bo with
  | nil => rfl
  | cons hd tl ih =>
    simp only [fieldsClosedIn, Bool.and_eq_true] at hcl
    have h1 := tyClosedIn_fast_eq hsub d (env.length + 1) hd1 hd.2 hcl.1
    have hsz : sizeofTy env hd.2 = (fastLayout small d hd.2).1 := h1.1
    have hal : alignofTy env hd.2 = (fastLayout small d hd.2).2 := h1.2
    unfold findStructField fastFindStructField
    rw [hsz, hal]
    by_cases heq : (hd.1 == fld) = true
    · simp only [heq, ↓reduceIte]; rfl
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact ih hcl.2

theorem fieldLayout_struct_eq_fast_small {env small : TypeEnv} {d : Nat} {tag fld : String}
    {flds : List (String × CTy)} {a : Nat}
    (hsub : ∀ t defn, small.lookup t = some defn → env.lookup t = some defn)
    (hl : small.lookup tag = some (.structDef flds a))
    (hd1 : d ≤ env.length + 1)
    (hcl : fieldsClosedIn small d flds = true) :
    fieldLayout? env (.structTy tag) fld = fastFindStructField small d 0 fld flds := by
  unfold fieldLayout?; simp only [CTy.unqual, hsub tag _ hl]
  exact findStructField_eq_fast_small hsub hd1 hcl

theorem int64_toInt_ofInt {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]; exact Int.bmod_eq_of_le hlo hhi

theorem castVal_ptr_of_valHasCTy (m : Mem) {el : CTy} {v : Val} (hv : ValHasCTy (.ptr el) v) :
    castVal m (.ptr el) v = some v := by
  rcases hv with rfl | ⟨b, o, rfl⟩ <;> rfl

theorem encodeTyped?_ptr_exists {el : CTy} {v : Val} (hv : ValHasCTy (.ptr el) v) :
    ∃ bs, encodeTyped? (.ptr el) v = some bs := by
  rcases hv with rfl | ⟨b, o, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem readVal_ptr_valHasCTy {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {el : CTy} {v : Val} (hr : readVal tags m b off (.ptr el) = some v) :
    ValHasCTy (.ptr el) v := by
  unfold readVal at hr; simp only [CTy.unqual, bind] at hr
  cases hb : m.blocks b with
  | none => rw [hb] at hr; cases hr
  | some blk =>
    rw [hb, Option.bind_some] at hr
    cases ha : Mem.isAligned blk off 8 with
    | false => rw [ha] at hr; simp [guard, failure] at hr
    | true =>
      rw [ha] at hr; simp only [guard_true, Option.bind_some] at hr
      cases hrbs : m.readBytes b off 8 with
      | none => rw [hrbs] at hr; cases hr
      | some bs =>
        rw [hrbs, Option.bind_some] at hr
        cases hd : Mem.decodePtr bs with
        | none => rw [hd] at hr; cases hr
        | some pv =>
          rw [hd, Option.bind_some] at hr
          cases pv <;> simp at hr
          · exact Or.inl hr.symm
          · exact Or.inr ⟨_, _, hr.symm⟩

theorem readVal_fnPtr_cases {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {rt : CTy} {ps : List CTy} {va : Bool} {v : Val}
    (hu : ty.unqual = .fnPtr rt ps va)
    (hr : readVal tags m b off ty = some v) :
    v = .null ∨ ∃ sym, v = .fnPtr sym := by
  unfold readVal at hr; rw [hu] at hr; simp only [bind] at hr
  cases hb : m.blocks b with
  | none => rw [hb] at hr; cases hr
  | some blk =>
    rw [hb, Option.bind_some] at hr
    cases ha : Mem.isAligned blk off 8 with
    | false => rw [ha] at hr; simp [guard, failure] at hr
    | true =>
      rw [ha] at hr; simp only [guard_true, Option.bind_some] at hr
      cases hrbs : m.readBytes b off 8 with
      | none => rw [hrbs] at hr; cases hr
      | some bs =>
        rw [hrbs, Option.bind_some] at hr
        cases hd : Mem.decodePtr bs with
        | none => rw [hd] at hr; cases hr
        | some pv =>
          rw [hd, Option.bind_some] at hr
          cases pv <;> simp at hr
          · exact Or.inl hr.symm
          · exact Or.inr ⟨_, hr.symm⟩

theorem evalIntBinary_add_u64_i32 (v : BitVec 64) (d : BitVec 32) :
    evalIntBinary .add (.int .u64 v) (.int .i32 d) =
      some (.int .u64 (BitVec.ofInt 64 ((v.toNat : Int) + ((BitVec.ofInt 64 d.toInt).toNat : Int))), .int .u64) := by
  change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (v.toNat : Int)).toNat : Int) +
    ((BitVec.ofInt 64 d.toInt).toNat : Int))), CTy.int .u64) = _
  rw [bv64_ofInt_toNat]

theorem raw_pointsTo_len {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {o len : Nat}
    {q : Frac} {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk) (hlen : sizeofTy tags ty = len)
    (hb : m.blocks b = some blk) (hlim : o + len < ptrDiffLimit)
    (hrd : readVal tags m b (Int64.ofInt (o : Int)) ty = some v) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o q (blkSlice blk o len) ⊢
      PointsTo tags b o q ty v := by
  subst hlen; exact raw_pointsTo_of_readVal_gen hsk hb hlim hrd

theorem raw_pointsToRW_len {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {o len : Nat}
    {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk) (hlen : sizeofTy tags ty = len)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hlim : o + len < ptrDiffLimit)
    (hrd : readVal tags m b (Int64.ofInt (o : Int)) ty = some v) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o len) ⊢
      PointsToRW tags b o ty v := by
  have h1 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o len) ⊢
      BlockInfo b (BlockMeta.ofBlock blk) ∗ (BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b o Frac.full (blkSlice blk o len)) :=
    (psep_mono_left (BlockInfo_dup_equiv b (BlockMeta.ofBlock blk)).mpr).trans (psep_assoc _ _ _).mp
  have h2 := h1.trans (psep_mono_right (raw_pointsTo_len hsk hlen hb hlim hrd))
  exact (psep_pure_intro_left hrw h2).trans (pexists_intro (BlockMeta.ofBlock blk) (Entails.refl _))

theorem raw_pointsToAny_len {tags : TypeEnv} {b : BlockId} {blk : Block} {o len : Nat}
    {ty : CTy} (hlen : sizeofTy tags ty = len)
    (hrw : blk.perm = .rw)
    (hal : (blk.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hhi : o + len ≤ blk.size) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o len) ⊢
      PointsToAny tags b o ty := by
  subst hlen; exact pointsToAny_of_raw_slice hrw hal hhi

theorem stepDet_discard_rval {prog : Prog} {cfg : PointerConfig} {v : Val} {ty : CTy}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} :
    stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) .discard mods) env blks m os k) =
      some (.next (.running (.stmt .nop) env blks m os k)) := by
  cases v <;> rfl

theorem stepDet_callArg_done {prog : Prog} {cfg : PointerConfig} {sym : String} {fnTy ty : CTy}
    {v : Val} {done : List (Val × CTy)} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont} :
    stepDet prog cfg (.running (.expr (.ret (.rval v ty) (.callArgF sym fnTy done [] :: fs)) ctx mods)
        env blks m os k) =
      some (.callFn sym fnTy (done ++ [(v, ty)]) fs ctx env blks m os k) := by
  cases v <;> rfl

theorem findSwitchStmt_block (scrut : Int) (wantDef : Bool) (ss : List CStmt) :
    findSwitchStmt scrut wantDef (.block ss) = (findSwitchList scrut wantDef ss).map .block := rfl

theorem findSwitchList_cons (scrut : Int) (wantDef : Bool) (hd : CStmt) (tl : List CStmt) :
    findSwitchList scrut wantDef (hd :: tl) =
      match findSwitchStmt scrut wantDef hd with
      | some found => some (found :: tl)
      | none => findSwitchList scrut wantDef tl := rfl

theorem findSwitchList_nil (scrut : Int) (wantDef : Bool) :
    findSwitchList scrut wantDef [] = none := rfl

theorem findSwitchStmt_case (scrut : Int) (wantDef : Bool) (v : Int) (body : CStmt) :
    findSwitchStmt scrut wantDef (.caseStmt v body) =
      if !wantDef && v == scrut then some body else findSwitchStmt scrut wantDef body := rfl

theorem findSwitchStmt_default (scrut : Int) (wantDef : Bool) (body : CStmt) :
    findSwitchStmt scrut wantDef (.defaultStmt body) =
      if wantDef then some body else findSwitchStmt scrut wantDef body := rfl

theorem findSwitchStmt_nop (scrut : Int) (wantDef : Bool) :
    findSwitchStmt scrut wantDef .nop = none := rfl

theorem findSwitchStmt_return (scrut : Int) (wantDef : Bool) (e : Option CExpr) :
    findSwitchStmt scrut wantDef (.returnStmt e) = none := rfl

theorem findSwitchStmt_break (scrut : Int) (wantDef : Bool) :
    findSwitchStmt scrut wantDef .breakStmt = none := rfl

theorem readVal_u64_exists {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (hr : readVal tags m b off (.typedef "size_t" (.int .u64)) = some v) : ∃ bv : BitVec 64, v = .int .u64 bv := by
  obtain ⟨_, _, _, _, _, _, _, henc⟩ :=
    readVal_to_raw (rfl : scalarKind? (.typedef "size_t" (.int .u64)) = some (.int .u64)) hr
  unfold encodeTyped? at henc
  rw [show scalarKind? (.typedef "size_t" (.int .u64)) = some (.int .u64) from rfl] at henc
  rcases v with _ | _ | ⟨ik, bv⟩ | _ | _ | _ | _
  · cases henc
  · cases henc
  · cases ik <;> try cases henc
    exact ⟨bv, rfl⟩
  · cases henc
  · cases henc
  · cases henc
  · cases henc

/-! ## 1. Typedefs & Struct/Union Layout Lemmas -/

private abbrev u8Td : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev i32Td : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev u32Td : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev u64Td : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))
private abbrev sizeTd : CTy := .typedef "size_t" (.int .u64)

private abbrev dpwTy : CTy := .typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")
private abbrev itemTy : CTy := .typedef "nghttp2_outbound_item" (.structTy "nghttp2_outbound_item")
private abbrev queueTy : CTy := match outboundItemTU_fn_nghttp2_outbound_queue_pop.params with
  | [⟨_, .ptr t⟩] => t | _ => .void

private abbrev dpwFields : List (String × CTy) :=
  match outboundItemTU.items.find? (fun | .tagDecl false (some "nghttp2_data_provider_wrap") _ _ _ => true | _ => false) with
  | some (.tagDecl false (some "nghttp2_data_provider_wrap") _ fs _) => fs
  | _ => []

private abbrev dataPrdUnionTy : CTy :=
  match dpwFields with | [_, (_, u)] => u | _ => .void

private abbrev dp1Ty : CTy :=
  match dataPrdUnionTy with | .anonUnion [(_, t1), _] => t1 | _ => .void

private abbrev dp2Ty : CTy :=
  match dataPrdUnionTy with | .anonUnion [_, (_, t2)] => t2 | _ => .void

private abbrev dp1Fields : List (String × CTy) :=
  match dp1Ty with | .typedef _ (.anonStruct fs) => fs | _ => []

private abbrev dp2Fields : List (String × CTy) :=
  match dp2Ty with | .typedef _ (.anonStruct fs) => fs | _ => []

private abbrev cb1Ty : CTy :=
  match dp1Fields with | [_, (_, t)] => t | _ => .void

private abbrev cb2Ty : CTy :=
  match dp2Fields with | [_, (_, t)] => t | _ => .void

private abbrev itemFields : List (String × CTy) :=
  match outboundItemTU.items.find? (fun | .tagDecl false (some "nghttp2_outbound_item") _ _ _ => true | _ => false) with
  | some (.tagDecl false (some "nghttp2_outbound_item") _ fs _) => fs
  | _ => []

private abbrev auxDataTd : CTy := match itemFields with | _ :: _ :: (_, t) :: _ => t | _ => .void

private abbrev queueFields : List (String × CTy) :=
  match queueTy with | .typedef _ (.anonStruct fs) => fs | _ => []

private abbrev outSmallEnv : TypeEnv :=
  [("nghttp2_data_provider", .structDef dp1Fields 1),
   ("nghttp2_data_provider2", .structDef dp2Fields 1),
   ("nghttp2_data_provider_wrap", .structDef dpwFields 1),
   ("nghttp2_outbound_item", .structDef itemFields 1),
   ("nghttp2_outbound_queue", .structDef queueFields 1)]

private theorem outSmallEnv_sub :
    ∀ tag defn, outSmallEnv.lookup tag = some defn → linked.tags.lookup tag = some defn := by
  intro tag defn h
  unfold outSmallEnv at h
  simp only [List.lookup] at h
  split at h
  · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
  · split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
    · split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
      · split at h
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
        · split at h
          · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
          · cases h

private theorem linked_enum_memset : enumConst? linked.tags "memset" = none := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem dpw_field_version :
    fieldLayout? linked.tags (.structTy "nghttp2_data_provider_wrap") "version" = some (0, .int .i32) :=
  (fieldLayout_struct_eq_fast_small outSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem dpw_field_data_prd :
    fieldLayout? linked.tags (.structTy "nghttp2_data_provider_wrap") "data_prd" = some (8, dataPrdUnionTy) :=
  (fieldLayout_struct_eq_fast_small outSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem dp1_field_read_callback :
    fieldLayout? linked.tags (.structTy "nghttp2_data_provider") "read_callback" = some (8, cb1Ty) :=
  (fieldLayout_struct_eq_fast_small outSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem dp1_ty_field_read_callback :
    fieldLayout? linked.tags dp1Ty "read_callback" = some (8, cb1Ty) := by
  have h := dp1_field_read_callback
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_data_provider" = some (.structDef dp1Fields 1) from rfl] at h
  exact h

private theorem dp2_field_read_callback :
    fieldLayout? linked.tags (.structTy "nghttp2_data_provider2") "read_callback" = some (8, cb2Ty) :=
  (fieldLayout_struct_eq_fast_small outSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem dp2_ty_field_read_callback :
    fieldLayout? linked.tags dp2Ty "read_callback" = some (8, cb2Ty) := by
  have h := dp2_field_read_callback
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_data_provider2" = some (.structDef dp2Fields 1) from rfl] at h
  exact h

private theorem dataPrdUnion_field_v1 :
    fieldLayout? linked.tags dataPrdUnionTy "v1" = some (0, dp1Ty) := rfl

private theorem dataPrdUnion_field_v2 :
    fieldLayout? linked.tags dataPrdUnionTy "v2" = some (0, dp2Ty) := rfl

private theorem auxDataTd_size : sizeofTy linked.tags auxDataTd = 40 :=
  (sizeofTy_eq_fast outSmallEnv_sub (d := 1) (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans (by decide +kernel)

private theorem item_size : sizeofTy linked.tags (.structTy "nghttp2_outbound_item") = 160 :=
  (sizeofTy_eq_fast outSmallEnv_sub (d := 2) (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans (by decide +kernel)

private theorem item_align : alignofTy linked.tags (.structTy "nghttp2_outbound_item") = 8 :=
  (alignofTy_eq_fast outSmallEnv_sub (d := 2) (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans (by decide +kernel)

private theorem item_field_aux_data :
    fieldLayout? linked.tags (.structTy "nghttp2_outbound_item") "aux_data" = some (96, auxDataTd) :=
  (fieldLayout_struct_eq_fast_small outSmallEnv_sub (d := 1) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem item_field_cycle :
    fieldLayout? linked.tags (.structTy "nghttp2_outbound_item") "cycle" = some (136, u64Td) :=
  (fieldLayout_struct_eq_fast_small outSmallEnv_sub (d := 1) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem item_field_qnext :
    fieldLayout? linked.tags (.structTy "nghttp2_outbound_item") "qnext" = some (144, .ptr itemTy) :=
  (fieldLayout_struct_eq_fast_small outSmallEnv_sub (d := 1) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem item_field_queued :
    fieldLayout? linked.tags (.structTy "nghttp2_outbound_item") "queued" = some (152, u8Td) :=
  (fieldLayout_struct_eq_fast_small outSmallEnv_sub (d := 1) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem queue_fields_lookup :
    linked.tags.lookup "nghttp2_outbound_queue" = some (.structDef queueFields 1) := rfl

private theorem queue_size : sizeofTy linked.tags (.structTy "nghttp2_outbound_queue") = 24 :=
  (sizeofTy_struct_eq_fast queue_fields_lookup (by decide +kernel)).trans (by decide +kernel)

private theorem queue_align : alignofTy linked.tags (.structTy "nghttp2_outbound_queue") = 8 :=
  (alignofTy_struct_eq_fast queue_fields_lookup (by decide +kernel)).trans (by decide +kernel)

private theorem queue_field_head :
    fieldLayout? linked.tags (.structTy "nghttp2_outbound_queue") "head" = some (0, .ptr itemTy) :=
  (fieldLayout_struct_eq_fast queue_fields_lookup (by decide +kernel) "head").trans rfl

private theorem queue_field_tail :
    fieldLayout? linked.tags (.structTy "nghttp2_outbound_queue") "tail" = some (8, .ptr itemTy) :=
  (fieldLayout_struct_eq_fast queue_fields_lookup (by decide +kernel) "tail").trans rfl

private theorem queue_field_n :
    fieldLayout? linked.tags (.structTy "nghttp2_outbound_queue") "n" = some (16, sizeTd) :=
  (fieldLayout_struct_eq_fast queue_fields_lookup (by decide +kernel) "n").trans rfl

private theorem queue_ty_field_head :
    fieldLayout? linked.tags queueTy "head" = some (0, .ptr itemTy) := by
  have h := queue_field_head; unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [queue_fields_lookup] at h; exact h

private theorem queue_ty_field_tail :
    fieldLayout? linked.tags queueTy "tail" = some (8, .ptr itemTy) := by
  have h := queue_field_tail; unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [queue_fields_lookup] at h; exact h

private theorem queue_ty_field_n :
    fieldLayout? linked.tags queueTy "n" = some (16, sizeTd) := by
  have h := queue_field_n; unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [queue_fields_lookup] at h; exact h

/-! ## 2. `nghttp2_data_provider_wrap_contains_read_callback` -/

private def dpwCbSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.const_ dpwTy)]
  retTy := .int .i32
  ghost := BlockId × Int64 × Nat × Nat × BitVec 32 × Val
  pre g args :=
    let (b, off, oVer, oCb, ver, cb) := g
    ⌜args = [.ptr b off] ∧
     Int64.ofInt (off.toInt + (0 : Nat)) = Int64.ofInt (oVer : Int) ∧
     (ver.toInt = 1 ∨ ver.toInt = 2 →
       Int64.ofInt (off.toInt + (8 : Nat)) = Int64.ofInt ((oVer + 8 : Nat) : Int) ∧
       Int64.ofInt ((Int64.ofInt ((oVer + 8 : Nat) : Int)).toInt + (8 : Nat)) = Int64.ofInt (oCb : Int) ∧
       (cb = .null ∨ ∃ sym, cb = .fnPtr sym))⌝ ∗
    PointsTo tags b oVer frac8 (.int .i32) (.int .i32 ver) ∗
    (if ver.toInt = 1 then PointsTo tags b oCb frac8 cb1Ty cb
     else if ver.toInt = 2 then PointsTo tags b oCb frac8 cb2Ty cb
     else pemp)
  post g _ rv :=
    let (b, _, oVer, oCb, ver, cb) := g
    ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 1#32⌝ ∗
    PointsTo tags b oVer frac8 (.int .i32) (.int .i32 ver) ∗
    (if ver.toInt = 1 then PointsTo tags b oCb frac8 cb1Ty cb
     else if ver.toInt = 2 then PointsTo tags b oCb frac8 cb2Ty cb
     else pemp)

private theorem dpw_contains_cb_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflVer : fieldLayout? prog.tags (.structTy "nghttp2_data_provider_wrap") "version" = some (0, .int .i32))
    (hflPrd : fieldLayout? prog.tags (.structTy "nghttp2_data_provider_wrap") "data_prd" = some (8, dataPrdUnionTy))
    (hflV1 : fieldLayout? prog.tags dataPrdUnionTy "v1" = some (0, dp1Ty))
    (hflV2 : fieldLayout? prog.tags dataPrdUnionTy "v2" = some (0, dp2Ty))
    (hflCb1 : fieldLayout? prog.tags dp1Ty "read_callback" = some (8, cb1Ty))
    (hflCb2 : fieldLayout? prog.tags dp2Ty "read_callback" = some (8, cb2Ty)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_data_provider_wrap_contains_read_callback"
      outboundItemTU_fn_nghttp2_data_provider_wrap_contains_read_callback (dpwCbSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "dpw", ty := .ptr (.const_ dpwTy) }] (.int .i32)
    outboundItemTU_fn_nghttp2_data_provider_wrap_contains_read_callback.body
    (dpwCbSpec prog.tags).pre (dpwCbSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oVer, oCb, ver, cb⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, dpwCbSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddVer, hcbInfo⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hSt0 : PCMSt m1 (StackSlot prog.tags b1 (.ptr (.const_ dpwTy)) (.ptr b off) ∗
      (PointsTo prog.tags b oVer frac8 (.int .i32) (.int .i32 ver) ∗
       (if ver.toInt = 1 then PointsTo prog.tags b oCb frac8 cb1Ty cb
        else if ver.toInt = 2 then PointsTo prog.tags b oCb frac8 cb2Ty cb
        else pemp))) F :=
    hSt.conseq (psep_mono_left (psep_emp_right _).mp)
  have hParam : (("dpw", b1, .ptr (.const_ dpwTy)) ::
      (prog.fnStatics "nghttp2_data_provider_wrap_contains_read_callback" ++ prog.globalEnv)).lookup "dpw" =
      some (b1, .ptr (.const_ dpwTy)) := rfl
  have hRdParam : readVal prog.tags m1 b1 0 (.ptr (.const_ dpwTy)) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ dpwTy)) (lty := .ptr (.const_ dpwTy)) rfl hSt0
  have hRdVer : readVal prog.tags m1 b (Int64.ofInt (oVer : Int)) (.int .i32) = some (.int .i32 ver) :=
    PCMSt.readVal hSt0.drop_left
  have hflVer' : fieldLayout? prog.tags (.const_ dpwTy) "version" = some (0, .int .i32) := by
    unfold fieldLayout? at hflVer ⊢; exact hflVer
  have hflPrd' : fieldLayout? prog.tags (.const_ dpwTy) "data_prd" = some (8, dataPrdUnionTy) := by
    unfold fieldLayout? at hflPrd ⊢; exact hflPrd
  dsimp only [outboundItemTU_fn_nghttp2_data_provider_wrap_contains_read_callback]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdParam, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflVer', ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddVer, hRdVer, bind, Option.bind_some]; rfl) ?_
  by_cases hv1 : ver.toInt = 1
  · obtain ⟨hadd8, haddCb, hcbCases⟩ := hcbInfo (Or.inl hv1)
    have hRdCb : readVal prog.tags m1 b (Int64.ofInt (oCb : Int)) cb1Ty = some cb := by
      have hStCb : PCMSt m1 (PointsTo prog.tags b oCb frac8 cb1Ty cb ∗
          (StackSlot prog.tags b1 (.ptr (.const_ dpwTy)) (.ptr b off) ∗
           PointsTo prog.tags b oVer frac8 (.int .i32) (.int .i32 ver))) F := by
        have h := hSt0; simp only [hv1, ↓reduceIte] at h; exact h.conseq (by pcm_cancel)
      exact PCMSt.readVal hStCb
    refine WP.of_det (by
      unfold stepDet; simp only [Option.bind_some]
      rw [show valAsInt? (.int .i32 ver) = some (.i32, 1) from by change some (IntKind.i32, ver.toInt) = _; rw [hv1]]
      rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hParam, hRdParam, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [CTy.unqual, hflPrd', hadd8, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      have h0 : Int64.ofInt ((Int64.ofInt ((oVer + 8 : Nat) : Int)).toInt + (0 : Nat)) =
          Int64.ofInt ((oVer + 8 : Nat) : Int) := by
        simp only [Int.ofNat_zero, Int.add_zero]
        cases Int64.ofInt ((oVer + 8 : Nat) : Int) with | ofUInt64 u =>
          cases u with | ofBitVec bv =>
            change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
            congr 2; exact BitVec.ofInt_toInt
      simp only [hflV1, h0, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hflCb1, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
        haddCb, hRdCb, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    have hCmp : applyBinary cfg prog.tags m1 .ne cb cb1Ty.decay .null (.ptr .void) =
        some (.int .i32 (if cb == .null then 0#32 else 1#32), .int .i32) := by
      rcases hcbCases with rfl | ⟨sym, rfl⟩ <;> rfl
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hCmp]; rfl) ?_
    by_cases hcb : (cb == .null) = true
    · simp only [hcb, ↓reduceIte]
      refine WP.of_det rfl ?_
      rw [freeStack_nil]
      exact hk (.int .i32 0#32) (m1.freeStack [b1]) os
        (PCMSt.freeStack_step_slot (hSt0.conseq (psep_mono_right (psep_pure_intro_left (Or.inl rfl) (Entails.refl _))))
          PCMSt.freeStack_empty) trivial
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      refine WP.of_det rfl ?_
      rw [freeStack_nil]
      exact hk (.int .i32 1#32) (m1.freeStack [b1]) os
        (PCMSt.freeStack_step_slot (hSt0.conseq (psep_mono_right (psep_pure_intro_left (Or.inr rfl) (Entails.refl _))))
          PCMSt.freeStack_empty) trivial
  · by_cases hv2 : ver.toInt = 2
    · obtain ⟨hadd8, haddCb, hcbCases⟩ := hcbInfo (Or.inr hv2)
      have hRdCb : readVal prog.tags m1 b (Int64.ofInt (oCb : Int)) cb2Ty = some cb := by
        have hStCb : PCMSt m1 (PointsTo prog.tags b oCb frac8 cb2Ty cb ∗
            (StackSlot prog.tags b1 (.ptr (.const_ dpwTy)) (.ptr b off) ∗
             PointsTo prog.tags b oVer frac8 (.int .i32) (.int .i32 ver))) F := by
          have h := hSt0; simp only [hv2, ↓reduceIte] at h; exact h.conseq (by pcm_cancel)
        exact PCMSt.readVal hStCb
      refine WP.of_det (by
        unfold stepDet; simp only [Option.bind_some]
        rw [show valAsInt? (.int .i32 ver) = some (.i32, 2) from by change some (IntKind.i32, ver.toInt) = _; rw [hv2]]
        rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hParam, hRdParam, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [CTy.unqual, hflPrd', hadd8, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        have h0 : Int64.ofInt ((Int64.ofInt ((oVer + 8 : Nat) : Int)).toInt + (0 : Nat)) =
            Int64.ofInt ((oVer + 8 : Nat) : Int) := by
          simp only [Int.ofNat_zero, Int.add_zero]
          cases Int64.ofInt ((oVer + 8 : Nat) : Int) with | ofUInt64 u =>
            cases u with | ofBitVec bv =>
              change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
              congr 2; exact BitVec.ofInt_toInt
        simp only [hflV2, h0, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hflCb2, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
          haddCb, hRdCb, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      have hCmp : applyBinary cfg prog.tags m1 .ne cb cb2Ty.decay .null (.ptr .void) =
          some (.int .i32 (if cb == .null then 0#32 else 1#32), .int .i32) := by
        rcases hcbCases with rfl | ⟨sym, rfl⟩ <;> rfl
      refine WP.of_exprPure (by unfold stepExprPure; simp only [hCmp]; rfl) ?_
      by_cases hcb : (cb == .null) = true
      · simp only [hcb, ↓reduceIte]
        refine WP.of_det rfl ?_
        rw [freeStack_nil]
        exact hk (.int .i32 0#32) (m1.freeStack [b1]) os
          (PCMSt.freeStack_step_slot (hSt0.conseq (psep_mono_right (psep_pure_intro_left (Or.inl rfl) (Entails.refl _))))
            PCMSt.freeStack_empty) trivial
      · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        refine WP.of_det rfl ?_
        rw [freeStack_nil]
        exact hk (.int .i32 1#32) (m1.freeStack [b1]) os
          (PCMSt.freeStack_step_slot (hSt0.conseq (psep_mono_right (psep_pure_intro_left (Or.inr rfl) (Entails.refl _))))
            PCMSt.freeStack_empty) trivial
    · have hne1 : ((1 : Int) == ver.toInt) = false := beq_false_of_ne (fun h => hv1 h.symm)
      have hne2 : ((2 : Int) == ver.toInt) = false := beq_false_of_ne (fun h => hv2 h.symm)
      have hsw : findSwitchTarget ver.toInt
          (.block [.caseStmt 1 .nop,
            .returnStmt (some (.binary .ne (.member (.member (.arrow (.var "dpw") "data_prd") "v1") "read_callback")
              (.paren (.cast (.ptr .void) (.lit 0))))),
            .caseStmt 2 .nop,
            .returnStmt (some (.binary .ne (.member (.member (.arrow (.var "dpw") "data_prd") "v2") "read_callback")
              (.paren (.cast (.ptr .void) (.lit 0))))),
            .defaultStmt .nop,
            .returnStmt (some (.lit 0))]) =
          some (.block [.nop, .returnStmt (some (.lit 0))]) := by
        unfold findSwitchTarget
        have hfalse : findSwitchStmt ver.toInt false
            (.block [.caseStmt 1 .nop,
              .returnStmt (some (.binary .ne (.member (.member (.arrow (.var "dpw") "data_prd") "v1") "read_callback")
                (.paren (.cast (.ptr .void) (.lit 0))))),
              .caseStmt 2 .nop,
              .returnStmt (some (.binary .ne (.member (.member (.arrow (.var "dpw") "data_prd") "v2") "read_callback")
                (.paren (.cast (.ptr .void) (.lit 0))))),
              .defaultStmt .nop,
              .returnStmt (some (.lit 0))]) = none := by
          simp only [findSwitchStmt_block, findSwitchList_cons, findSwitchList_nil,
            findSwitchStmt_case, findSwitchStmt_default, findSwitchStmt_nop, findSwitchStmt_return,
            Bool.not_false, Bool.true_and, hne1, hne2, Bool.false_eq_true, ↓reduceIte, Option.map]
        rw [hfalse]; rfl
      refine WP.of_det (by
        unfold stepDet
        simp only [Option.bind_some, show valAsInt? (.int .i32 ver) = some (.i32, ver.toInt) from rfl,
          Option.map_some, hsw]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      rw [freeStack_nil]
      exact hk (.int .i32 0#32) (m1.freeStack [b1]) os
        (PCMSt.freeStack_step_slot (hSt0.conseq (psep_mono_right (psep_pure_intro_left (Or.inl rfl) (Entails.refl _))))
          PCMSt.freeStack_empty) trivial

/-! ## 3. `nghttp2_outbound_item_init` -/

private def itemInitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr itemTy]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × List MemByte
  pre g args :=
    let (b, o, bm, auxBs) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧
     bm.perm = .rw ∧ auxBs.length = 40 ∧
     o + 160 < ptrDiffLimit⌝ ∗
    BlockInfo b bm ∗
    PointsToRaw b (o + 96) Frac.full auxBs ∗
    PointsToAny tags b (o + 136) u64Td ∗
    PointsToAny tags b (o + 144) (.ptr itemTy) ∗
    PointsToAny tags b (o + 152) u8Td
  post g _ rv :=
    let (b, o, bm, _) := g
    ⌜rv = .void⌝ ∗
    BlockInfo b bm ∗
    PointsToRaw b (o + 96) Frac.full (List.replicate 40 (.byte 0)) ∗
    PointsToRW tags b (o + 136) u64Td (.int .u64 0#64) ∗
    PointsToRW tags b (o + 144) (.ptr itemTy) .null ∗
    PointsToRW tags b (o + 152) u8Td (.int .u8 0#8)

private theorem item_init_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflAux : fieldLayout? prog.tags (.structTy "nghttp2_outbound_item") "aux_data" = some (96, auxDataTd))
    (hflCyc : fieldLayout? prog.tags (.structTy "nghttp2_outbound_item") "cycle" = some (136, u64Td))
    (hflQn : fieldLayout? prog.tags (.structTy "nghttp2_outbound_item") "qnext" = some (144, .ptr itemTy))
    (hflQd : fieldLayout? prog.tags (.structTy "nghttp2_outbound_item") "queued" = some (152, u8Td))
    (hszAux : sizeofTy prog.tags auxDataTd = 40)
    (hMs : prog.fns "memset" = none)
    (hMsEnum : enumConst? prog.tags "memset" = none)
    (hMsEnv : (prog.fnStatics "nghttp2_outbound_item_init" ++ prog.globalEnv).lookup "memset" = none)
    (hMsProto : prog.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, sizeTd], false)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_outbound_item_init"
      outboundItemTU_fn_nghttp2_outbound_item_init (itemInitSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "item", ty := .ptr itemTy }] .void
    outboundItemTU_fn_nghttp2_outbound_item_init.body
    (itemInitSpec prog.tags).pre (itemInitSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o, bm, auxBs⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, itemInitSpec] at hSt ⊢
  obtain ⟨⟨hargs, hrw, hauxLen, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 (.ptr itemTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      BlockInfo b bm ∗ PointsToRaw b (o + 96) Frac.full auxBs ∗
      PointsToAny prog.tags b (o + 136) u64Td ∗
      PointsToAny prog.tags b (o + 144) (.ptr itemTy) ∗
      PointsToAny prog.tags b (o + 152) u8Td) F :=
    hSt.conseq (psep_mono_left (psep_emp_right _).mp)
  have hParam : (("item", b1, .ptr itemTy) ::
      (prog.fnStatics "nghttp2_outbound_item_init" ++ prog.globalEnv)).lookup "item" =
      some (b1, .ptr itemTy) := rfl
  have hMsLookup : (("item", b1, .ptr itemTy) ::
      (prog.fnStatics "nghttp2_outbound_item_init" ++ prog.globalEnv)).lookup "memset" = none := by
    simp [List.lookup, hMsEnv]
  have hRdParam0 : readVal prog.tags m0 b1 0 (.ptr itemTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt0
  have hoToInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
    have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
  have hadd96 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (96 : Nat)) = Int64.ofInt ((o + 96 : Nat) : Int) := by
    rw [hoToInt]; push_cast; rfl
  have hadd136 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (136 : Nat)) = Int64.ofInt ((o + 136 : Nat) : Int) := by
    rw [hoToInt]; push_cast; rfl
  have hadd144 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (144 : Nat)) = Int64.ofInt ((o + 144 : Nat) : Int) := by
    rw [hoToInt]; push_cast; rfl
  have hadd152 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (152 : Nat)) = Int64.ofInt ((o + 152 : Nat) : Int) := by
    rw [hoToInt]; push_cast; rfl
  have hflAux' : fieldLayout? prog.tags itemTy "aux_data" = some (96, auxDataTd) := by
    unfold fieldLayout? at hflAux ⊢; exact hflAux
  have hflCyc' : fieldLayout? prog.tags itemTy "cycle" = some (136, u64Td) := by
    unfold fieldLayout? at hflCyc ⊢; exact hflCyc
  have hflQn' : fieldLayout? prog.tags itemTy "qnext" = some (144, .ptr itemTy) := by
    unfold fieldLayout? at hflQn ⊢; exact hflQn
  have hflQd' : fieldLayout? prog.tags itemTy "queued" = some (152, u8Td) := by
    unfold fieldLayout? at hflQd ⊢; exact hflQd
  dsimp only [outboundItemTU_fn_nghttp2_outbound_item_init]
  -- Stmt 1: item->cycle = 0;
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdParam0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflCyc', hadd136, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hSt0Cyc : PCMSt m0 (PointsToAny prog.tags b (o + 136) u64Td ∗
      (StackSlot prog.tags b1 (.ptr itemTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       BlockInfo b bm ∗ PointsToRaw b (o + 96) Frac.full auxBs ∗
       PointsToAny prog.tags b (o + 144) (.ptr itemTy) ∗
       PointsToAny prog.tags b (o + 152) u8Td)) F := hSt0.conseq (by pcm_cancel)
  obtain ⟨m1, hwr1, hSt1'⟩ := PCMSt.writePointsToAny hSt0Cyc
    (lty := u64Td) (v' := .int .u64 0#64) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? u64Td = some (.int .u64))
        (show castVal m0 u64Td (ofIntCast .i32 0) = some (.int .u64 0#64) from rfl) hwr1]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- Stmt 2: item->qnext = ((void *)0);
  have hRdParam1 : readVal prog.tags m1 b1 0 (.ptr itemTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt1'.drop_left
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdParam1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflQn', hadd144, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hSt1Qn : PCMSt m1 (PointsToAny prog.tags b (o + 144) (.ptr itemTy) ∗
      (StackSlot prog.tags b1 (.ptr itemTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       BlockInfo b bm ∗ PointsToRaw b (o + 96) Frac.full auxBs ∗
       PointsToRW prog.tags b (o + 136) u64Td (.int .u64 0#64) ∗
       PointsToAny prog.tags b (o + 152) u8Td)) F := hSt1'.conseq (by pcm_cancel)
  obtain ⟨m2, hwr2, hSt2'⟩ := PCMSt.writePointsToAny hSt1Qn
    (lty := .ptr itemTy) (v' := .null) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr)
        (show castVal m1 (.ptr itemTy) .null = some .null from rfl) hwr2]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- Stmt 3: item->queued = 0;
  have hRdParam2 : readVal prog.tags m2 b1 0 (.ptr itemTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt2'.drop_left
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdParam2, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflQd', hadd152, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hSt2Qd : PCMSt m2 (PointsToAny prog.tags b (o + 152) u8Td ∗
      (StackSlot prog.tags b1 (.ptr itemTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       BlockInfo b bm ∗ PointsToRaw b (o + 96) Frac.full auxBs ∗
       PointsToRW prog.tags b (o + 136) u64Td (.int .u64 0#64) ∗
       PointsToRW prog.tags b (o + 144) (.ptr itemTy) .null)) F := hSt2'.conseq (by pcm_cancel)
  obtain ⟨m3, hwr3, hSt3'⟩ := PCMSt.writePointsToAny hSt2Qd
    (lty := u8Td) (v' := .int .u8 0#8) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? u8Td = some (.int .u8))
        (show castVal m2 u8Td (ofIntCast .i32 0) = some (.int .u8 0#8) from rfl) hwr3]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- Stmt 4: memset(&item->aux_data, 0, (sizeof(nghttp2_aux_data)));
  have hRdParam3 : readVal prog.tags m3 b1 0 (.ptr itemTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt3'.drop_left
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hMsLookup, hMsEnum, hMsProto]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdParam3, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflAux', hadd96, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hStepSz : ∀ {env' : Env} {fs' : List ExprFrame},
      stepExprPure prog cfg env' m3 [] (.eval .rval (.sizeOfTy auxDataTd) fs') =
        some (.ret (.rval (.int .u64 (BitVec.ofNat 64 40)) (.int .u64)) fs', m3, []) := by
    intro env' fs'; unfold stepExprPure; dsimp only; rw [hszAux]
  refine WP.of_exprPure hStepSz ?_
  have hSt3Ms : PCMSt m3 (BlockInfo b bm ∗ PointsToRaw b (o + 96) Frac.full auxBs ∗
      (StackSlot prog.tags b1 (.ptr itemTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToRW prog.tags b (o + 136) u64Td (.int .u64 0#64) ∗
       PointsToRW prog.tags b (o + 144) (.ptr itemTy) .null ∗
       PointsToRW prog.tags b (o + 152) u8Td (.int .u8 0#8))) F :=
    hSt3'.conseq (by pcm_cancel)
  refine wp_ext_memset_raw hSt3Ms hrw hauxLen (by decide) hMs rfl ?_
  intro m4 hSt4 _
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m4]
  have hStEnd0 : PCMSt m4 (StackSlot prog.tags b1 (.ptr itemTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (BlockInfo b bm ∗
       PointsToRaw b (o + 96) Frac.full (List.replicate 40 (.byte 0)) ∗
       PointsToRW prog.tags b (o + 136) u64Td (.int .u64 0#64) ∗
       PointsToRW prog.tags b (o + 144) (.ptr itemTy) .null ∗
       PointsToRW prog.tags b (o + 152) u8Td (.int .u8 0#8))) F :=
    hSt4.conseq (by pcm_cancel)
  exact hk .void (m4.freeStack [b1]) os
    (PCMSt.freeStack_step_slot
      (hStEnd0.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
      PCMSt.freeStack_empty) trivial

/-! ## 4. `nghttp2_outbound_queue_push` -/

private def pushNonNullSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr queueTy, .ptr itemTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × Val × BitVec 64
  pre g args :=
    let (bq, oq, bt, ot, item, nVal) := g
    ⌜args = [.ptr bq (Int64.ofInt (oq : Int)), item] ∧
     ValHasCTy (.ptr itemTy) item ∧
     oq + 24 < ptrDiffLimit ∧ ot + 160 < ptrDiffLimit ∧
     (bq = bt → ot + 160 ≤ oq ∨ oq + 24 ≤ ot)⌝ ∗
    PointsToRW tags bq (oq + 8) (.ptr itemTy) (.ptr bt (Int64.ofInt (ot : Int))) ∗
    PointsToRW tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
    PointsToAny tags bt (ot + 144) (.ptr itemTy)
  post g _ rv :=
    let (bq, oq, bt, ot, item, nVal) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags bq (oq + 8) (.ptr itemTy) item ∗
    PointsToRW tags bq (oq + 16) sizeTd (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1))) ∗
    PointsToRW tags bt (ot + 144) (.ptr itemTy) item

private theorem push_nonnull_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflTail : fieldLayout? prog.tags queueTy "tail" = some (8, .ptr itemTy))
    (hflN : fieldLayout? prog.tags queueTy "n" = some (16, sizeTd))
    (hflQn : fieldLayout? prog.tags (.structTy "nghttp2_outbound_item") "qnext" = some (144, .ptr itemTy)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_outbound_queue_push"
      outboundItemTU_fn_nghttp2_outbound_queue_push (pushNonNullSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "q", ty := .ptr queueTy }, { name := "item", ty := .ptr itemTy }] .void
    outboundItemTU_fn_nghttp2_outbound_queue_push.body
    (pushNonNullSpec prog.tags).pre (pushNonNullSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨bq, oq, bt, ot, item, nVal⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, pushNonNullSpec] at hSt ⊢
  obtain ⟨⟨hargs, hItemTy, hlimQ, hlimT, hdisj⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 hrest; injection hrest with ha2 _; subst a1 a2
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
      StackSlot prog.tags b2 (.ptr itemTy) item ∗
      PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) (.ptr bt (Int64.ofInt (ot : Int))) ∗
      PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
      PointsToAny prog.tags bt (ot + 144) (.ptr itemTy)) F :=
    hSt.conseq (by pcm_cancel)
  have hPQ : (("item", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_push" ++ prog.globalEnv)).lookup "q" =
      some (b1, .ptr queueTy) := rfl
  have hPI : (("item", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_push" ++ prog.globalEnv)).lookup "item" =
      some (b2, .ptr itemTy) := rfl
  have hflQn' : fieldLayout? prog.tags itemTy "qnext" = some (144, .ptr itemTy) := by
    unfold fieldLayout? at hflQn ⊢; exact hflQn
  have hp := ptrDiffLimit_val
  have hoqInt : (Int64.ofInt (oq : Int)).toInt = (oq : Int) := int64_toInt_ofInt (by omega) (by omega)
  have hotInt : (Int64.ofInt (ot : Int)).toInt = (ot : Int) := int64_toInt_ofInt (by omega) (by omega)
  have haddQ8 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (8 : Nat)) = Int64.ofInt ((oq + 8 : Nat) : Int) := by
    rw [hoqInt]; push_cast; rfl
  have haddQ16 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by
    rw [hoqInt]; push_cast; rfl
  have haddT144 : Int64.ofInt ((Int64.ofInt (ot : Int)).toInt + (144 : Nat)) = Int64.ofInt ((ot + 144 : Nat) : Int) := by
    rw [hotInt]; push_cast; rfl
  have hRdQ0 : readVal prog.tags m0 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt0
  have hRdI0 : readVal prog.tags m0 b2 0 (.ptr itemTy) = some item :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt0.drop_left
  have hRdTail0 : readVal prog.tags m0 bq (Int64.ofInt ((oq + 8 : Nat) : Int)) (.ptr itemTy) =
      some (.ptr bt (Int64.ofInt (ot : Int))) :=
    PCMSt.readVal_rw hSt0.drop_left.drop_left
  have hItemCast : ∀ mm, castVal mm (.ptr itemTy) item = some item :=
    fun mm => castVal_ptr_of_valHasCTy mm hItemTy
  obtain ⟨itemBs, hItemEnc⟩ := encodeTyped?_ptr_exists hItemTy
  dsimp only [outboundItemTU_fn_nghttp2_outbound_queue_push]
  -- if (q->tail)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflTail, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddQ8, hRdTail0, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  -- then block: q->tail = q->tail->qnext = item;
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflTail, haddQ8, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflTail, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddQ8, hRdTail0, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.decay, CTy.unqual, hflQn', haddT144, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPI, hRdI0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have hSt0Qn : PCMSt m0 (PointsToAny prog.tags bt (ot + 144) (.ptr itemTy) ∗
      (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
       StackSlot prog.tags b2 (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) (.ptr bt (Int64.ofInt (ot : Int))) ∗
       PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal))) F := hSt0.conseq (by pcm_cancel)
  obtain ⟨m1, hwr1, hSt1'⟩ := PCMSt.writePointsToAny hSt0Qn
    (lty := .ptr itemTy) (v' := item) rfl rfl hItemEnc
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr) (hItemCast m0) hwr1]; rfl) ?_
  have hNoConf : ModSet.conflicts [⟨bt, Int64.ofInt ((ot + 144 : Nat) : Int), 8⟩]
      bq (Int64.ofInt ((oq + 8 : Nat) : Int)) 8 = false := by
    unfold ModSet.conflicts
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff,
      Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq, beq_eq_false_iff_ne]
    by_cases hbtq : bt = bq
    · right
      have hqt := hdisj hbtq.symm
      have ho1 : (Int64.ofInt ((ot + 144 : Nat) : Int)).toInt = (ot + 144 : Nat) :=
        int64_toInt_ofInt (by omega) (by omega)
      have ho2 : (Int64.ofInt ((oq + 8 : Nat) : Int)).toInt = (oq + 8 : Nat) :=
        int64_toInt_ofInt (by omega) (by omega)
      rw [ho1, ho2]; omega
    · exact Or.inl hbtq
  have hSt1Tail : PCMSt m1 (PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) (.ptr bt (Int64.ofInt (ot : Int))) ∗
      (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
       StackSlot prog.tags b2 (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
       PointsToRW prog.tags bt (ot + 144) (.ptr itemTy) item)) F := hSt1'.conseq (by pcm_cancel)
  obtain ⟨m2, hwr2, hSt2'⟩ := PCMSt.writePointsToRW hSt1Tail
    (lty := .ptr itemTy) (v' := item) rfl rfl hItemEnc
  refine WP.of_exprPure (by
    unfold stepExprPure
    have hsz8 : sizeofTy prog.tags (.ptr itemTy) = 8 :=
      sizeofTy_scalar prog.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)
    simp only [hsz8, hNoConf, Bool.not_false, guard_true, bind, Option.bind_some, assignOpToBin?,
      writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr) (hItemCast m1) hwr2]; rfl) ?_
  refine WP.of_det stepDet_discard_rval ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  rw [freeStack_nil m2]
  refine WP.of_det rfl ?_
  -- ++q->n;
  have hRdQ2 : readVal prog.tags m2 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt2'.drop_left
  have hSt2N : PCMSt m2 (PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
      (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
       StackSlot prog.tags b2 (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) item ∗
       PointsToRW prog.tags bt (ot + 144) (.ptr itemTy) item)) F := hSt2'.conseq (by pcm_cancel)
  have hRdN2 : readVal prog.tags m2 bq (Int64.ofInt ((oq + 16 : Nat) : Int)) sizeTd =
      some (.int .u64 nVal) := PCMSt.readVal_rw hSt2N
  have hAddN : evalIntBinary .add (.int .u64 nVal) (.int .i32 (BitVec.ofInt 32 1)) =
      some (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1)), .int .u64) := by
    have h := evalIntBinary_add_u64_i32 nVal (BitVec.ofInt 32 1)
    rw [show ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int) = 1 from rfl] at h
    exact h
  obtain ⟨m3, hwr3, hSt3'⟩ := PCMSt.writePointsToRW hSt2N
    (lty := sizeTd) (v' := .int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1))) rfl rfl (by rfl)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ2, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflN, haddQ16, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, hRdN2, applyBinary,
      CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hAddN, hwr3,
      bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m3]
  have hStEnd0 : PCMSt m3 (StackSlot prog.tags b2 (.ptr itemTy) item ∗
      StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
      (PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1))) ∗
       PointsToRW prog.tags bt (ot + 144) (.ptr itemTy) item)) F :=
    hSt3'.conseq (by pcm_cancel)
  exact hk .void (m3.freeStack [b2, b1]) os
    (PCMSt.freeStack_step_slot hStEnd0 fun hs1 =>
      PCMSt.freeStack_step_slot (hs1.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial

private def pushNullSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr queueTy, .ptr itemTy]
  retTy := .void
  ghost := BlockId × Nat × Val × BitVec 64
  pre g args :=
    let (bq, oq, item, nVal) := g
    ⌜args = [.ptr bq (Int64.ofInt (oq : Int)), item] ∧
     ValHasCTy (.ptr itemTy) item ∧
     oq + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags bq oq (.ptr itemTy) ∗
    PointsToRW tags bq (oq + 8) (.ptr itemTy) .null ∗
    PointsToRW tags bq (oq + 16) sizeTd (.int .u64 nVal)
  post g _ rv :=
    let (bq, oq, item, nVal) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags bq oq (.ptr itemTy) item ∗
    PointsToRW tags bq (oq + 8) (.ptr itemTy) item ∗
    PointsToRW tags bq (oq + 16) sizeTd (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1)))

private theorem push_null_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflHead : fieldLayout? prog.tags queueTy "head" = some (0, .ptr itemTy))
    (hflTail : fieldLayout? prog.tags queueTy "tail" = some (8, .ptr itemTy))
    (hflN : fieldLayout? prog.tags queueTy "n" = some (16, sizeTd)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_outbound_queue_push"
      outboundItemTU_fn_nghttp2_outbound_queue_push (pushNullSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "q", ty := .ptr queueTy }, { name := "item", ty := .ptr itemTy }] .void
    outboundItemTU_fn_nghttp2_outbound_queue_push.body
    (pushNullSpec prog.tags).pre (pushNullSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨bq, oq, item, nVal⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, pushNullSpec] at hSt ⊢
  obtain ⟨⟨hargs, hItemTy, hlimQ⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 hrest; injection hrest with ha2 _; subst a1 a2
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
      StackSlot prog.tags b2 (.ptr itemTy) item ∗
      PointsToAny prog.tags bq oq (.ptr itemTy) ∗
      PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) .null ∗
      PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal)) F :=
    hSt.conseq (by pcm_cancel)
  have hPQ : (("item", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_push" ++ prog.globalEnv)).lookup "q" =
      some (b1, .ptr queueTy) := rfl
  have hPI : (("item", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_push" ++ prog.globalEnv)).lookup "item" =
      some (b2, .ptr itemTy) := rfl
  have hp := ptrDiffLimit_val
  have hoqInt : (Int64.ofInt (oq : Int)).toInt = (oq : Int) := int64_toInt_ofInt (by omega) (by omega)
  have haddQ0 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (0 : Nat)) = Int64.ofInt (oq : Int) := by
    rw [hoqInt]; simp
  have haddQ8 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (8 : Nat)) = Int64.ofInt ((oq + 8 : Nat) : Int) := by
    rw [hoqInt]; push_cast; rfl
  have haddQ16 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by
    rw [hoqInt]; push_cast; rfl
  have hRdQ0 : readVal prog.tags m0 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt0
  have hRdI0 : readVal prog.tags m0 b2 0 (.ptr itemTy) = some item :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt0.drop_left
  have hRdTail0 : readVal prog.tags m0 bq (Int64.ofInt ((oq + 8 : Nat) : Int)) (.ptr itemTy) = some .null :=
    PCMSt.readVal_rw hSt0.drop_left.drop_left.drop_left
  have hItemCast : ∀ mm, castVal mm (.ptr itemTy) item = some item :=
    fun mm => castVal_ptr_of_valHasCTy mm hItemTy
  obtain ⟨itemBs, hItemEnc⟩ := encodeTyped?_ptr_exists hItemTy
  dsimp only [outboundItemTU_fn_nghttp2_outbound_queue_push]
  -- if (q->tail) -> false
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflTail, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddQ8, hRdTail0, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  -- else block: q->head = q->tail = item;
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflHead, haddQ0, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflTail, haddQ8, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPI, hRdI0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have hSt0Tail : PCMSt m0 (PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) .null ∗
      (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
       StackSlot prog.tags b2 (.ptr itemTy) item ∗
       PointsToAny prog.tags bq oq (.ptr itemTy) ∗
       PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal))) F := hSt0.conseq (by pcm_cancel)
  obtain ⟨m1, hwr1, hSt1'⟩ := PCMSt.writePointsToRW hSt0Tail
    (lty := .ptr itemTy) (v' := item) rfl rfl hItemEnc
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr) (hItemCast m0) hwr1]; rfl) ?_
  have hNoConf : ModSet.conflicts [⟨bq, Int64.ofInt ((oq + 8 : Nat) : Int), 8⟩]
      bq (Int64.ofInt (oq : Int)) 8 = false := by
    unfold ModSet.conflicts
    simp only [List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and,
      Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq]
    right
    have ho1 : (Int64.ofInt ((oq + 8 : Nat) : Int)).toInt = (oq + 8 : Nat) :=
      int64_toInt_ofInt (by omega) (by omega)
    rw [ho1, hoqInt]; omega
  have hSt1Head : PCMSt m1 (PointsToAny prog.tags bq oq (.ptr itemTy) ∗
      (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
       StackSlot prog.tags b2 (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal))) F := hSt1'.conseq (by pcm_cancel)
  obtain ⟨m2, hwr2, hSt2'⟩ := PCMSt.writePointsToAny hSt1Head
    (lty := .ptr itemTy) (v' := item) rfl rfl hItemEnc
  refine WP.of_exprPure (by
    unfold stepExprPure
    have hsz8 : sizeofTy prog.tags (.ptr itemTy) = 8 :=
      sizeofTy_scalar prog.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)
    simp only [hsz8, hNoConf, Bool.not_false, guard_true, bind, Option.bind_some, assignOpToBin?,
      writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr) (hItemCast m1) hwr2]; rfl) ?_
  refine WP.of_det stepDet_discard_rval ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_
  rw [freeStack_nil m2]
  refine WP.of_det rfl ?_
  -- ++q->n;
  have hRdQ2 : readVal prog.tags m2 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt2'.drop_left
  have hSt2N : PCMSt m2 (PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
      (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
       StackSlot prog.tags b2 (.ptr itemTy) item ∗
       PointsToRW prog.tags bq oq (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) item)) F := hSt2'.conseq (by pcm_cancel)
  have hRdN2 : readVal prog.tags m2 bq (Int64.ofInt ((oq + 16 : Nat) : Int)) sizeTd =
      some (.int .u64 nVal) := PCMSt.readVal_rw hSt2N
  have hAddN : evalIntBinary .add (.int .u64 nVal) (.int .i32 (BitVec.ofInt 32 1)) =
      some (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1)), .int .u64) := by
    have h := evalIntBinary_add_u64_i32 nVal (BitVec.ofInt 32 1)
    rw [show ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int) = 1 from rfl] at h
    exact h
  obtain ⟨m3, hwr3, hSt3'⟩ := PCMSt.writePointsToRW hSt2N
    (lty := sizeTd) (v' := .int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1))) rfl rfl (by rfl)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ2, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflN, haddQ16, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, hRdN2, applyBinary,
      CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hAddN, hwr3,
      bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m3]
  have hStEnd0 : PCMSt m3 (StackSlot prog.tags b2 (.ptr itemTy) item ∗
      StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
      (PointsToRW prog.tags bq oq (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) item ∗
       PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1))))) F :=
    hSt3'.conseq (by pcm_cancel)
  exact hk .void (m3.freeStack [b2, b1]) os
    (PCMSt.freeStack_step_slot hStEnd0 fun hs1 =>
      PCMSt.freeStack_step_slot (hs1.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial

/-! ## 5. `nghttp2_outbound_queue_pop` -/

private def popNullSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr queueTy]
  retTy := .void
  ghost := BlockId × Int64 × Nat
  pre g args :=
    let (bq, off, oHd) := g
    ⌜args = [.ptr bq off] ∧ Int64.ofInt (off.toInt + (0 : Nat)) = Int64.ofInt (oHd : Int)⌝ ∗
    PointsTo tags bq oHd Frac.half (.ptr itemTy) .null
  post g _ rv :=
    let (bq, _, oHd) := g
    ⌜rv = .void⌝ ∗
    PointsTo tags bq oHd Frac.half (.ptr itemTy) .null

private theorem pop_null_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflHead : fieldLayout? prog.tags queueTy "head" = some (0, .ptr itemTy)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_outbound_queue_pop"
      outboundItemTU_fn_nghttp2_outbound_queue_pop (popNullSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "q", ty := .ptr queueTy }] .void
    outboundItemTU_fn_nghttp2_outbound_queue_pop.body
    (popNullSpec prog.tags).pre (popNullSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨bq, off, oHd⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, popNullSpec] at hSt ⊢
  obtain ⟨⟨hargs, hadd0⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq off) ∗
      PointsTo prog.tags bq oHd Frac.half (.ptr itemTy) .null) F :=
    hSt.conseq (psep_mono_left (psep_emp_right _).mp)
  dsimp only [outboundItemTU_fn_nghttp2_outbound_queue_pop]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.localDecl_none_pcm rfl (rfl : scalarKind? (.ptr itemTy) = some .ptr) rfl hSt0 ?_
  intro bLoc m1 hSt1
  have hPQ : (("item", bLoc, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_pop" ++ prog.globalEnv)).lookup "q" =
      some (b1, .ptr queueTy) := rfl
  have hRdQ : readVal prog.tags m1 b1 0 (.ptr queueTy) = some (.ptr bq off) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt1.drop_left
  have hRdHd : readVal prog.tags m1 bq (Int64.ofInt (oHd : Int)) (.ptr itemTy) = some .null :=
    PCMSt.readVal (hSt1.drop_left.drop_left.conseq (psep_emp_right _).mpr)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflHead, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, hadd0, hRdHd, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det (by
    unfold stepDet; simp only [CTy.isVoid, freeStack_nil]; rfl) ?_
  have hStEnd : PCMSt m1 (StackSlotUninit prog.tags bLoc (.ptr itemTy) ∗
      StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq off) ∗
      (⌜Val.void = .void⌝ ∗ PointsTo prog.tags bq oHd Frac.half (.ptr itemTy) .null)) F := by
    have h1 : PCMSt m1 (StackSlotUninit prog.tags bLoc (.ptr itemTy) ∗
        StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq off) ∗
        PointsTo prog.tags bq oHd Frac.half (.ptr itemTy) .null) F :=
      hSt1.conseq (by pcm_cancel)
    exact h1.conseq (psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
  have hsPost := PCMSt.freeStack_step_slot (PCMSt.freeStack_step_uninit hStEnd PCMSt.freeStack_empty)
    PCMSt.freeStack_empty
  exact hk .void ((m1.freeStack [bLoc]).freeStack [b1]) os hsPost trivial

private def popNonNullSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr queueTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × Val × BitVec 64
  pre g args :=
    let (bq, oq, bh, oh, qn, nVal) := g
    ⌜args = [.ptr bq (Int64.ofInt (oq : Int))] ∧
     ValHasCTy (.ptr itemTy) qn ∧
     oq + 24 < ptrDiffLimit ∧ oh + 160 < ptrDiffLimit⌝ ∗
    PointsToRW tags bq oq (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
    PointsToAny tags bq (oq + 8) (.ptr itemTy) ∗
    PointsToRW tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
    PointsToRW tags bh (oh + 144) (.ptr itemTy) qn
  post g _ rv :=
    let (bq, oq, bh, oh, qn, nVal) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags bq oq (.ptr itemTy) qn ∗
    (if qn == .null then PointsToRW tags bq (oq + 8) (.ptr itemTy) .null
     else PointsToAny tags bq (oq + 8) (.ptr itemTy)) ∗
    PointsToRW tags bq (oq + 16) sizeTd
      (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int)))) ∗
    PointsToRW tags bh (oh + 144) (.ptr itemTy) .null

private theorem pop_nonnull_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflHead : fieldLayout? prog.tags queueTy "head" = some (0, .ptr itemTy))
    (hflTail : fieldLayout? prog.tags queueTy "tail" = some (8, .ptr itemTy))
    (hflN : fieldLayout? prog.tags queueTy "n" = some (16, sizeTd))
    (hflQn : fieldLayout? prog.tags (.structTy "nghttp2_outbound_item") "qnext" = some (144, .ptr itemTy)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_outbound_queue_pop"
      outboundItemTU_fn_nghttp2_outbound_queue_pop (popNonNullSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "q", ty := .ptr queueTy }] .void
    outboundItemTU_fn_nghttp2_outbound_queue_pop.body
    (popNonNullSpec prog.tags).pre (popNonNullSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨bq, oq, bh, oh, qn, nVal⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, popNonNullSpec] at hSt ⊢
  obtain ⟨⟨hargs, hQnTy, hlimQ, hlimH⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
      PointsToRW prog.tags bq oq (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
      PointsToAny prog.tags bq (oq + 8) (.ptr itemTy) ∗
      PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
      PointsToRW prog.tags bh (oh + 144) (.ptr itemTy) qn) F :=
    hSt.conseq (psep_mono_left (psep_emp_right _).mp)
  have hflQn' : fieldLayout? prog.tags itemTy "qnext" = some (144, .ptr itemTy) := by
    unfold fieldLayout? at hflQn ⊢; exact hflQn
  have hp := ptrDiffLimit_val
  have hoqInt : (Int64.ofInt (oq : Int)).toInt = (oq : Int) := int64_toInt_ofInt (by omega) (by omega)
  have hohInt : (Int64.ofInt (oh : Int)).toInt = (oh : Int) := int64_toInt_ofInt (by omega) (by omega)
  have haddQ0 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (0 : Nat)) = Int64.ofInt (oq : Int) := by
    rw [hoqInt]; simp
  have haddQ8 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (8 : Nat)) = Int64.ofInt ((oq + 8 : Nat) : Int) := by
    rw [hoqInt]; push_cast; rfl
  have haddQ16 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by
    rw [hoqInt]; push_cast; rfl
  have haddH144 : Int64.ofInt ((Int64.ofInt (oh : Int)).toInt + (144 : Nat)) = Int64.ofInt ((oh + 144 : Nat) : Int) := by
    rw [hohInt]; push_cast; rfl
  have hQnCast : ∀ mm, castVal mm (.ptr itemTy) qn = some qn :=
    fun mm => castVal_ptr_of_valHasCTy mm hQnTy
  obtain ⟨qnBs, hQnEnc⟩ := encodeTyped?_ptr_exists hQnTy
  dsimp only [outboundItemTU_fn_nghttp2_outbound_queue_pop]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.localDecl_none_pcm rfl (rfl : scalarKind? (.ptr itemTy) = some .ptr) rfl hSt0 ?_
  intro bLoc m1 hSt1
  have hPQ : (("item", bLoc, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_pop" ++ prog.globalEnv)).lookup "q" =
      some (b1, .ptr queueTy) := rfl
  have hPI : (("item", bLoc, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_pop" ++ prog.globalEnv)).lookup "item" =
      some (bLoc, .ptr itemTy) := rfl
  have hRdQ1 : readVal prog.tags m1 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt1.drop_left
  have hRdHd1 : readVal prog.tags m1 bq (Int64.ofInt (oq : Int)) (.ptr itemTy) =
      some (.ptr bh (Int64.ofInt (oh : Int))) :=
    PCMSt.readVal_rw hSt1.drop_left.drop_left
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- Stmt 2: if (!q->head) -> false
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflHead, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddQ0, hRdHd1, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- Stmt 3: item = q->head;
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [hPI]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflHead, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddQ0, hRdHd1, bind, Option.bind_some]; rfl) ?_
  obtain ⟨m2, hwr2, hSt2'⟩ := PCMSt.write_stackSlotUninit hSt1
    (lty := .ptr itemTy) (v' := .ptr bh (Int64.ofInt (oh : Int))) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr)
        (show castVal m1 (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) = some (.ptr bh (Int64.ofInt (oh : Int))) from rfl)
        hwr2]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- Stmt 4: q->head = q->head->qnext;
  have hRdQ2 : readVal prog.tags m2 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt2'.drop_left
  have hRdHd2 : readVal prog.tags m2 bq (Int64.ofInt (oq : Int)) (.ptr itemTy) =
      some (.ptr bh (Int64.ofInt (oh : Int))) :=
    PCMSt.readVal_rw hSt2'.drop_left.drop_left
  have hRdQn2 : readVal prog.tags m2 bh (Int64.ofInt ((oh + 144 : Nat) : Int)) (.ptr itemTy) = some qn :=
    PCMSt.readVal_rw (hSt2'.drop_left.drop_left.drop_left.drop_left.drop_left.conseq (psep_emp_right _).mpr)
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ2, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflHead, haddQ0, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ2, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflHead, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddQ0, hRdHd2, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.decay, CTy.unqual, hflQn', ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddH144, hRdQn2, bind, Option.bind_some]; rfl) ?_
  have hSt2Hd : PCMSt m2 (PointsToRW prog.tags bq oq (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
      (StackSlot prog.tags bLoc (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
       StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
       PointsToAny prog.tags bq (oq + 8) (.ptr itemTy) ∗
       PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
       PointsToRW prog.tags bh (oh + 144) (.ptr itemTy) qn)) F := hSt2'.conseq (by pcm_cancel)
  obtain ⟨m3, hwr3, hSt3'⟩ := PCMSt.writePointsToRW hSt2Hd
    (lty := .ptr itemTy) (v' := qn) rfl rfl hQnEnc
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr) (hQnCast m2) hwr3]; rfl) ?_
  refine WP.of_det stepDet_discard_rval ?_
  refine WP.of_det rfl ?_
  -- Stmt 5: item->qnext = ((void *)0);
  have hRdI3 : readVal prog.tags m3 bLoc 0 (.ptr itemTy) = some (.ptr bh (Int64.ofInt (oh : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt3'.drop_left
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPI, hRdI3, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflQn', haddH144, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hSt3Qn : PCMSt m3 (PointsToRW prog.tags bh (oh + 144) (.ptr itemTy) qn ∗
      (StackSlot prog.tags bLoc (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
       StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
       PointsToRW prog.tags bq oq (.ptr itemTy) qn ∗
       PointsToAny prog.tags bq (oq + 8) (.ptr itemTy) ∗
       PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal))) F := hSt3'.conseq (by pcm_cancel)
  obtain ⟨m4, hwr4, hSt4'⟩ := PCMSt.writePointsToRW hSt3Qn
    (lty := .ptr itemTy) (v' := .null) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr)
        (show castVal m3 (.ptr itemTy) .null = some .null from rfl) hwr4]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- Stmt 6: if (!q->head) { q->tail = ((void *)0); }
  have hRdQ4 : readVal prog.tags m4 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt4'.drop_left.drop_left
  have hRdHd4 : readVal prog.tags m4 bq (Int64.ofInt (oq : Int)) (.ptr itemTy) = some qn :=
    PCMSt.readVal_rw hSt4'.drop_left.drop_left.drop_left
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPQ, hRdQ4, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflHead, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddQ0, hRdHd4, bind, Option.bind_some]; rfl) ?_
  have hTail : ∀ (m5 : Mem)
      (hSt5 : PCMSt m5 (StackSlot prog.tags bLoc (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
        StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
        PointsToRW prog.tags bq oq (.ptr itemTy) qn ∗
        (if qn == .null then PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) .null
         else PointsToAny prog.tags bq (oq + 8) (.ptr itemTy)) ∗
        PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
        PointsToRW prog.tags bh (oh + 144) (.ptr itemTy) .null) F),
      WP prog cfg ng2ExtNoAlloc n
        (.running (.stmt (.expr (.incDec .preDec (.arrow (.var "q") "n"))))
          (("item", bLoc, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
            (prog.fnStatics "nghttp2_outbound_queue_pop" ++ prog.globalEnv)) [bLoc] m5 os
          (.stmts [] (.blockEnd (("q", b1, .ptr queueTy) ::
            (prog.fnStatics "nghttp2_outbound_queue_pop" ++ prog.globalEnv)) [b1]
            (.callFrame env blks .void outboundItemTU_fn_nghttp2_outbound_queue_pop.body fs ctx k)))) Φ := by
    intro m5 hSt5
    have hRdQ5 : readVal prog.tags m5 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
      PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt5.drop_left
    have hSt5N : PCMSt m5 (PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
        (StackSlot prog.tags bLoc (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
         StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
         PointsToRW prog.tags bq oq (.ptr itemTy) qn ∗
         (if qn == .null then PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) .null
          else PointsToAny prog.tags bq (oq + 8) (.ptr itemTy)) ∗
         PointsToRW prog.tags bh (oh + 144) (.ptr itemTy) .null)) F := hSt5.conseq (by pcm_cancel)
    have hRdN5 : readVal prog.tags m5 bq (Int64.ofInt ((oq + 16 : Nat) : Int)) sizeTd =
        some (.int .u64 nVal) := PCMSt.readVal_rw hSt5N
    have hDecN : evalIntBinary .add (.int .u64 nVal) (.int .i32 (BitVec.ofInt 32 (-1))) =
        some (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int))), .int .u64) :=
      evalIntBinary_add_u64_i32 nVal (-1#32 : BitVec 32)
    obtain ⟨m6, hwr6, hSt6'⟩ := PCMSt.writePointsToRW hSt5N
      (lty := sizeTd)
      (v' := .int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int))))
      rfl rfl (by rfl)
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPQ, hRdQ5, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace; simp only [CTy.unqual, hflN, haddQ16, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure
      simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, hRdN5, applyBinary,
        CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hDecN, hwr6,
        bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    have hStEnd0 : PCMSt m6 (StackSlot prog.tags bLoc (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
        StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
        (PointsToRW prog.tags bq oq (.ptr itemTy) qn ∗
         (if qn == .null then PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) .null
          else PointsToAny prog.tags bq (oq + 8) (.ptr itemTy)) ∗
         PointsToRW prog.tags bq (oq + 16) sizeTd
           (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int)))) ∗
         PointsToRW prog.tags bh (oh + 144) (.ptr itemTy) .null)) F :=
      hSt6'.conseq (by pcm_cancel)
    have hs1 := PCMSt.freeStack_step_slot hStEnd0 PCMSt.freeStack_empty
    exact hk .void ((m6.freeStack [bLoc]).freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (hs1.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial
  rcases hQnTy with rfl | ⟨bq', oq', rfl⟩
  · refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPQ, hRdQ4, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace; simp only [CTy.unqual, hflTail, haddQ8, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    have hSt4Tail : PCMSt m4 (PointsToAny prog.tags bq (oq + 8) (.ptr itemTy) ∗
        (StackSlot prog.tags bLoc (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
         StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
         PointsToRW prog.tags bq oq (.ptr itemTy) .null ∗
         PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
         PointsToRW prog.tags bh (oh + 144) (.ptr itemTy) .null)) F := hSt4'.conseq (by pcm_cancel)
    obtain ⟨m5, hwr5, hSt5'⟩ := PCMSt.writePointsToAny hSt4Tail
      (lty := .ptr itemTy) (v' := .null) rfl rfl (by rfl)
    refine WP.of_exprPure (by
      unfold stepExprPure
      simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
        assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr)
          (show castVal m4 (.ptr itemTy) .null = some .null from rfl) hwr5]; rfl) ?_
    refine WP.of_det rfl ?_
    simp only [List.isEmpty, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m5]
    refine WP.of_det rfl ?_
    exact hTail m5 (by simp only [beq_self_eq_true, ↓reduceIte]; exact hSt5'.conseq (by pcm_cancel))
  · refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    exact hTail m4 (by rw [show ((Val.ptr bq' oq' == .null) = false) from rfl]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hSt4'.conseq (by pcm_cancel))

/-! ## 6. `nghttp2_outbound_queue_remove` -/

private def removeSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr queueTy, .ptr itemTy, .ptr itemTy]
  retTy := .void
  ghost := BlockId × Nat × Val × BlockId × Nat × Val × Val × BitVec 64 × BlockId × Nat
  pre g args :=
    let (bq, oq, prev, bi, oi, tailV, qn, nVal, bDst, oDst) := g
    ⌜args = [.ptr bq (Int64.ofInt (oq : Int)), prev, .ptr bi (Int64.ofInt (oi : Int))] ∧
     ValHasCTy (.ptr itemTy) prev ∧
     ValHasCTy (.ptr itemTy) tailV ∧
     ValHasCTy (.ptr itemTy) qn ∧
     oq + 24 < ptrDiffLimit ∧ oi + 160 < ptrDiffLimit ∧
     (match prev with
      | .null => bDst = bq ∧ oDst = oq
      | .ptr bp op => bDst = bp ∧ op = Int64.ofInt ((oDst - 144 : Nat) : Int) ∧ 144 ≤ oDst ∧ oDst + 16 < ptrDiffLimit
      | _ => False)⌝ ∗
    PointsToAny tags bDst oDst (.ptr itemTy) ∗
    PointsToRW tags bq (oq + 8) (.ptr itemTy) tailV ∗
    PointsToRW tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
    PointsToRW tags bi (oi + 144) (.ptr itemTy) qn
  post g _ rv :=
    let (bq, oq, prev, bi, oi, tailV, qn, nVal, bDst, oDst) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags bDst oDst (.ptr itemTy) qn ∗
    PointsToRW tags bq (oq + 8) (.ptr itemTy)
      (if tailV == .ptr bi (Int64.ofInt (oi : Int)) then prev else tailV) ∗
    PointsToRW tags bq (oq + 16) sizeTd
      (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int)))) ∗
    PointsToRW tags bi (oi + 144) (.ptr itemTy) .null

private theorem remove_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflHead : fieldLayout? prog.tags queueTy "head" = some (0, .ptr itemTy))
    (hflTail : fieldLayout? prog.tags queueTy "tail" = some (8, .ptr itemTy))
    (hflN : fieldLayout? prog.tags queueTy "n" = some (16, sizeTd))
    (hflQn : fieldLayout? prog.tags (.structTy "nghttp2_outbound_item") "qnext" = some (144, .ptr itemTy)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_outbound_queue_remove"
      outboundItemTU_fn_nghttp2_outbound_queue_remove (removeSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "q", ty := .ptr queueTy },
     { name := "prev", ty := .ptr itemTy },
     { name := "item", ty := .ptr itemTy }] .void
    outboundItemTU_fn_nghttp2_outbound_queue_remove.body
    (removeSpec prog.tags).pre (removeSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try cases hblen
  rcases g with ⟨bq, oq, prev, bi, oi, tailV, qn, nVal, bDst, oDst⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, removeSpec] at hSt ⊢
  obtain ⟨⟨hargs, hPrevTy, hTailTy, hQnTy, hlimQ, hlimI, hDstInfo⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 hr1; injection hr1 with ha2 hr2; injection hr2 with ha3 _; subst a1 a2 a3
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
      StackSlot prog.tags b2 (.ptr itemTy) prev ∗
      StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
      PointsToAny prog.tags bDst oDst (.ptr itemTy) ∗
      PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) tailV ∗
      PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
      PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) qn) F :=
    hSt.conseq (by pcm_cancel)
  have hPQ : (("item", b3, .ptr itemTy) :: ("prev", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_remove" ++ prog.globalEnv)).lookup "q" =
      some (b1, .ptr queueTy) := rfl
  have hPP : (("item", b3, .ptr itemTy) :: ("prev", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_remove" ++ prog.globalEnv)).lookup "prev" =
      some (b2, .ptr itemTy) := rfl
  have hPI : (("item", b3, .ptr itemTy) :: ("prev", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
      (prog.fnStatics "nghttp2_outbound_queue_remove" ++ prog.globalEnv)).lookup "item" =
      some (b3, .ptr itemTy) := rfl
  have hflQn' : fieldLayout? prog.tags itemTy "qnext" = some (144, .ptr itemTy) := by
    unfold fieldLayout? at hflQn ⊢; exact hflQn
  have hp := ptrDiffLimit_val
  have hoqInt : (Int64.ofInt (oq : Int)).toInt = (oq : Int) := int64_toInt_ofInt (by omega) (by omega)
  have hoiInt : (Int64.ofInt (oi : Int)).toInt = (oi : Int) := int64_toInt_ofInt (by omega) (by omega)
  have haddQ0 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (0 : Nat)) = Int64.ofInt (oq : Int) := by
    rw [hoqInt]; simp
  have haddQ8 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (8 : Nat)) = Int64.ofInt ((oq + 8 : Nat) : Int) := by
    rw [hoqInt]; push_cast; rfl
  have haddQ16 : Int64.ofInt ((Int64.ofInt (oq : Int)).toInt + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by
    rw [hoqInt]; push_cast; rfl
  have haddI144 : Int64.ofInt ((Int64.ofInt (oi : Int)).toInt + (144 : Nat)) = Int64.ofInt ((oi + 144 : Nat) : Int) := by
    rw [hoiInt]; push_cast; rfl
  have hPrevCast : ∀ mm, castVal mm (.ptr itemTy) prev = some prev :=
    fun mm => castVal_ptr_of_valHasCTy mm hPrevTy
  obtain ⟨prevBs, hPrevEnc⟩ := encodeTyped?_ptr_exists hPrevTy
  have hQnCast : ∀ mm, castVal mm (.ptr itemTy) qn = some qn :=
    fun mm => castVal_ptr_of_valHasCTy mm hQnTy
  obtain ⟨qnBs, hQnEnc⟩ := encodeTyped?_ptr_exists hQnTy
  have hAfterFirst : ∀ (m1 : Mem)
      (hSt1 : PCMSt m1 (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
        StackSlot prog.tags b2 (.ptr itemTy) prev ∗
        StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
        PointsToRW prog.tags bDst oDst (.ptr itemTy) qn ∗
        PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) tailV ∗
        PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
        PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) qn) F),
      WP prog cfg ng2ExtNoAlloc n
        (.running (.stmt (.ifStmt (.binary .eq (.arrow (.var "q") "tail") (.var "item"))
          (.block [.expr (.assign .eq (.arrow (.var "q") "tail") (.var "prev"))]) none))
          (("item", b3, .ptr itemTy) :: ("prev", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
            (prog.fnStatics "nghttp2_outbound_queue_remove" ++ prog.globalEnv)) [] m1 os (.stmts
            [.expr (.assign .eq (.arrow (.var "item") "qnext") (.paren (.cast (.ptr .void) (.lit 0 .i32)))),
             .expr (.incDec .preDec (.arrow (.var "q") "n"))]
            (.blockEnd (("item", b3, .ptr itemTy) :: ("prev", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
              (prog.fnStatics "nghttp2_outbound_queue_remove" ++ prog.globalEnv)) [b3, b2, b1]
              (.callFrame env blks .void outboundItemTU_fn_nghttp2_outbound_queue_remove.body fs ctx k)))) Φ := by
    intro m1 hSt1
    have hRdQ1 : readVal prog.tags m1 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
      PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt1
    have hRdP1 : readVal prog.tags m1 b2 0 (.ptr itemTy) = some prev :=
      PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt1.drop_left
    have hRdI1 : readVal prog.tags m1 b3 0 (.ptr itemTy) = some (.ptr bi (Int64.ofInt (oi : Int))) :=
      PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt1.drop_left.drop_left
    have hRdT1 : readVal prog.tags m1 bq (Int64.ofInt ((oq + 8 : Nat) : Int)) (.ptr itemTy) = some tailV :=
      PCMSt.readVal_rw hSt1.drop_left.drop_left.drop_left.drop_left
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPQ, hRdQ1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [CTy.unqual, hflTail, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, haddQ8, hRdT1, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPI, hRdI1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    have hEqCmp : applyBinary cfg prog.tags m1 .eq tailV (.ptr itemTy)
        (.ptr bi (Int64.ofInt (oi : Int))) (.ptr itemTy) =
        some (.int .i32 (if tailV == .ptr bi (Int64.ofInt (oi : Int)) then 1#32 else 0#32), .int .i32) := by
      rcases hTailTy with rfl | ⟨bt, ot, rfl⟩
      · rfl
      · change some (Val.int .i32 (if (bt == bi && ot == Int64.ofInt (oi : Int)) then 1#32 else 0#32), CTy.int .i32) = _
        by_cases h1 : bt = bi
        · subst h1; by_cases h2 : ot = Int64.ofInt (oi : Int)
          · subst h2; simp
          · simp [h2]
        · simp [h1]
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hEqCmp]; rfl) ?_
    have hAfterSecond : ∀ (m2 : Mem)
        (hSt2 : PCMSt m2 (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
          StackSlot prog.tags b2 (.ptr itemTy) prev ∗
          StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
          PointsToRW prog.tags bDst oDst (.ptr itemTy) qn ∗
          PointsToRW prog.tags bq (oq + 8) (.ptr itemTy)
            (if tailV == .ptr bi (Int64.ofInt (oi : Int)) then prev else tailV) ∗
          PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
          PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) qn) F),
        WP prog cfg ng2ExtNoAlloc n
          (.running (.stmt (.expr (.assign .eq (.arrow (.var "item") "qnext") (.paren (.cast (.ptr .void) (.lit 0 .i32))))))
            (("item", b3, .ptr itemTy) :: ("prev", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
              (prog.fnStatics "nghttp2_outbound_queue_remove" ++ prog.globalEnv)) [] m2 os
            (.stmts [.expr (.incDec .preDec (.arrow (.var "q") "n"))]
              (.blockEnd (("item", b3, .ptr itemTy) :: ("prev", b2, .ptr itemTy) :: ("q", b1, .ptr queueTy) ::
                (prog.fnStatics "nghttp2_outbound_queue_remove" ++ prog.globalEnv)) [b3, b2, b1]
                (.callFrame env blks .void outboundItemTU_fn_nghttp2_outbound_queue_remove.body fs ctx k)))) Φ := by
      intro m2 hSt2
      have hRdI2 : readVal prog.tags m2 b3 0 (.ptr itemTy) = some (.ptr bi (Int64.ofInt (oi : Int))) :=
        PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt2.drop_left.drop_left
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPI, hRdI2, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace; simp only [CTy.unqual, hflQn', haddI144, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      have hSt2Qn : PCMSt m2 (PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) qn ∗
          (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
           StackSlot prog.tags b2 (.ptr itemTy) prev ∗
           StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
           PointsToRW prog.tags bDst oDst (.ptr itemTy) qn ∗
           PointsToRW prog.tags bq (oq + 8) (.ptr itemTy)
             (if tailV == .ptr bi (Int64.ofInt (oi : Int)) then prev else tailV) ∗
           PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal))) F := hSt2.conseq (by pcm_cancel)
      obtain ⟨m3, hwr3, hSt3'⟩ := PCMSt.writePointsToRW hSt2Qn
        (lty := .ptr itemTy) (v' := .null) rfl rfl (by rfl)
      refine WP.of_exprPure (by
        unfold stepExprPure
        simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
          assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr)
            (show castVal m2 (.ptr itemTy) .null = some .null from rfl) hwr3]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      have hRdQ3 : readVal prog.tags m3 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
        PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt3'.drop_left
      have hSt3N : PCMSt m3 (PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
          (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
           StackSlot prog.tags b2 (.ptr itemTy) prev ∗
           StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
           PointsToRW prog.tags bDst oDst (.ptr itemTy) qn ∗
           PointsToRW prog.tags bq (oq + 8) (.ptr itemTy)
             (if tailV == .ptr bi (Int64.ofInt (oi : Int)) then prev else tailV) ∗
           PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) .null)) F := hSt3'.conseq (by pcm_cancel)
      have hRdN3 : readVal prog.tags m3 bq (Int64.ofInt ((oq + 16 : Nat) : Int)) sizeTd =
          some (.int .u64 nVal) := PCMSt.readVal_rw hSt3N
      have hDecN : evalIntBinary .add (.int .u64 nVal) (.int .i32 (BitVec.ofInt 32 (-1))) =
          some (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int))), .int .u64) :=
        evalIntBinary_add_u64_i32 nVal (-1#32 : BitVec 32)
      obtain ⟨m4, hwr4, hSt4'⟩ := PCMSt.writePointsToRW hSt3N
        (lty := sizeTd)
        (v' := .int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int))))
        rfl rfl (by rfl)
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPQ, hRdQ3, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace; simp only [CTy.unqual, hflN, haddQ16, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        unfold stepExprPure
        simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, hRdN3, applyBinary,
          CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hDecN, hwr4,
          bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      rw [freeStack_nil m4]
      have hStEnd0 : PCMSt m4 (StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
          StackSlot prog.tags b2 (.ptr itemTy) prev ∗
          StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
          (PointsToRW prog.tags bDst oDst (.ptr itemTy) qn ∗
           PointsToRW prog.tags bq (oq + 8) (.ptr itemTy)
             (if tailV == .ptr bi (Int64.ofInt (oi : Int)) then prev else tailV) ∗
           PointsToRW prog.tags bq (oq + 16) sizeTd
             (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int)))) ∗
           PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) .null)) F :=
        hSt4'.conseq (by pcm_cancel)
      exact hk .void (m4.freeStack [b3, b2, b1]) os
        (PCMSt.freeStack_step_slot hStEnd0 fun hs1 =>
          PCMSt.freeStack_step_slot hs1 fun hs2 =>
            PCMSt.freeStack_step_slot (hs2.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
              PCMSt.freeStack_empty) trivial
    by_cases hEq : (tailV == .ptr bi (Int64.ofInt (oi : Int))) = true
    · simp only [hEq, ↓reduceIte]
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPQ, hRdQ1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace; simp only [CTy.unqual, hflTail, haddQ8, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPP, hRdP1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      have hSt1Tail : PCMSt m1 (PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) tailV ∗
          (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
           StackSlot prog.tags b2 (.ptr itemTy) prev ∗
           StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
           PointsToRW prog.tags bDst oDst (.ptr itemTy) qn ∗
           PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
           PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) qn)) F := hSt1.conseq (by pcm_cancel)
      obtain ⟨m2, hwr2, hSt2'⟩ := PCMSt.writePointsToRW hSt1Tail
        (lty := .ptr itemTy) (v' := prev) rfl rfl hPrevEnc
      refine WP.of_exprPure (by
        unfold stepExprPure
        simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
          assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr) (hPrevCast m1) hwr2]; rfl) ?_
      refine WP.of_det stepDet_discard_rval ?_
      simp only [List.isEmpty, ↓reduceIte]
      refine WP.of_det rfl ?_
      rw [freeStack_nil m2]
      refine WP.of_det rfl ?_
      exact hAfterSecond m2 (by simp only [hEq, ↓reduceIte]; exact hSt2'.conseq (by pcm_cancel))
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      exact hAfterSecond m1 (by simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact hSt1)
  have hRdQ0 : readVal prog.tags m0 b1 0 (.ptr queueTy) = some (.ptr bq (Int64.ofInt (oq : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr queueTy) (lty := .ptr queueTy) rfl hSt0
  have hRdP0 : readVal prog.tags m0 b2 0 (.ptr itemTy) = some prev :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt0.drop_left
  have hRdI0 : readVal prog.tags m0 b3 0 (.ptr itemTy) = some (.ptr bi (Int64.ofInt (oi : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr itemTy) (lty := .ptr itemTy) rfl hSt0.drop_left.drop_left
  have hRdQn0 : readVal prog.tags m0 bi (Int64.ofInt ((oi + 144 : Nat) : Int)) (.ptr itemTy) = some qn :=
    PCMSt.readVal_rw (hSt0.drop_left.drop_left.drop_left.drop_left.drop_left.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [outboundItemTU_fn_nghttp2_outbound_queue_remove]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPP, hRdP0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  rcases hPrevTy with rfl | ⟨bp, op, rfl⟩
  · obtain ⟨hbDst, hoDst⟩ := hDstInfo; subst bDst; subst oDst
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPQ, hRdQ0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace; simp only [CTy.unqual, hflHead, haddQ0, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPI, hRdI0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [CTy.unqual, hflQn', ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, haddI144, hRdQn0, bind, Option.bind_some]; rfl) ?_
    have hSt0Dst : PCMSt m0 (PointsToAny prog.tags bq oq (.ptr itemTy) ∗
        (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
         StackSlot prog.tags b2 (.ptr itemTy) .null ∗
         StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
         PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) tailV ∗
         PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
         PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) qn)) F := hSt0.conseq (by pcm_cancel)
    obtain ⟨m1, hwr1, hSt1'⟩ := PCMSt.writePointsToAny hSt0Dst
      (lty := .ptr itemTy) (v' := qn) rfl rfl hQnEnc
    refine WP.of_exprPure (by
      unfold stepExprPure
      simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
        assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr) (hQnCast m0) hwr1]; rfl) ?_
    refine WP.of_det stepDet_discard_rval ?_
    simp only [List.isEmpty, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    refine WP.of_det rfl ?_
    exact hAfterFirst m1 (hSt1'.conseq (by pcm_cancel))
  · obtain ⟨hbDst, hopEq, hge144, hlimDst⟩ := hDstInfo; subst bDst; subst op
    have haddP144 : Int64.ofInt ((Int64.ofInt ((oDst - 144 : Nat) : Int)).toInt + (144 : Nat)) =
        Int64.ofInt (oDst : Int) := by
      rw [int64_toInt_ofInt (by omega) (by omega)]
      congr 1; omega
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPP, hRdP0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace; simp only [CTy.unqual, hflQn', haddP144, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPI, hRdI0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [CTy.unqual, hflQn', ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, haddI144, hRdQn0, bind, Option.bind_some]; rfl) ?_
    have hSt0Dst : PCMSt m0 (PointsToAny prog.tags bp oDst (.ptr itemTy) ∗
        (StackSlot prog.tags b1 (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) ∗
         StackSlot prog.tags b2 (.ptr itemTy) (.ptr bp (Int64.ofInt ((oDst - 144 : Nat) : Int))) ∗
         StackSlot prog.tags b3 (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) ∗
         PointsToRW prog.tags bq (oq + 8) (.ptr itemTy) tailV ∗
         PointsToRW prog.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
         PointsToRW prog.tags bi (oi + 144) (.ptr itemTy) qn)) F := hSt0.conseq (by pcm_cancel)
    obtain ⟨m1, hwr1, hSt1'⟩ := PCMSt.writePointsToAny hSt0Dst
      (lty := .ptr itemTy) (v' := qn) rfl rfl hQnEnc
    refine WP.of_exprPure (by
      unfold stepExprPure
      simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
        assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr itemTy) = some .ptr) (hQnCast m0) hwr1]; rfl) ?_
    refine WP.of_det stepDet_discard_rval ?_
    simp only [List.isEmpty, ↓reduceIte]
    refine WP.of_det rfl ?_
    rw [freeStack_nil m1]
    refine WP.of_det rfl ?_
    exact hAfterFirst m1 (hSt1'.conseq (by pcm_cancel))

/-! ## 7. Top-Level TU Dispatch (`outboundItem_calls`) -/

theorem outboundItem_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ outboundItemTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [outboundItemTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- 1. nghttp2_data_provider_wrap_contains_read_callback
    dsimp only [nghttp2_data_provider_wrap_contains_read_callback_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨dpw, _ | _⟩ <;> try cases hlen
    obtain ⟨ver, hrfVer, hcb1, hcb2⟩ := hpre
    obtain ⟨b, off, rfl⟩ := ptr_of_readField_eq_some hrfVer
    have hrfVer' : readVal linked.tags m b (Int64.ofInt (off.toInt + (0 : Nat))) (.int .i32) =
        some (.int .i32 ver) := by
      unfold readField? at hrfVer; rw [dpw_field_version] at hrfVer
      simpa [bind, Option.bind] using hrfVer
    obtain ⟨blkV, bsV, hbV, hloV, hhiV, halV, _, hencV⟩ :=
      readVal_to_raw (rfl : scalarKind? (.int .i32) = some (.int .i32)) hrfVer'
    have hszV : bsV.length = 4 :=
      (encodeTyped?_length linked.tags hencV).1.trans
        (sizeofTy_scalar linked.tags (rfl : scalarKind? (.int .i32) = some (.int .i32)))
    let oVer := (Int64.ofInt (off.toInt + (0 : Nat))).toInt.toNat
    have haddVer : Int64.ofInt (off.toInt + (0 : Nat)) = Int64.ofInt (oVer : Int) := int64_eq_ofNat hloV
    have hlimV : oVer + 4 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkV.sizeLt
    have hhrdV : readVal linked.tags m b (Int64.ofInt (oVer : Int)) (.int .i32) = some (.int .i32 ver) :=
      haddVer ▸ hrfVer'
    have hfn : linked.fns "nghttp2_data_provider_wrap_contains_read_callback" =
        some outboundItemTU_fn_nghttp2_data_provider_wrap_contains_read_callback := rfl
    have hproto : linked.fnProtos "nghttp2_data_provider_wrap_contains_read_callback" =
        some (.int .i32, [.ptr (.const_ dpwTy)], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_data_provider_wrap_contains_read_callback"
        [.ptr b off] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_data_provider_wrap_contains_read_callback"
        (.fnPtr (.int .i32) [.ptr (.const_ dpwTy)] false) [(.ptr b off, .void)] []
        .returnVal versionEnv [] m os (.stop (.int .i32))) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr (.const_ dpwTy)] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n
        "nghttp2_data_provider_wrap_contains_read_callback" (dpwCbSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => dpw_contains_cb_body dpw_field_version dpw_field_data_prd
          dataPrdUnion_field_v1 dataPrdUnion_field_v2 dp1_ty_field_read_callback
          dp2_ty_field_read_callback (n := i)) n
    have hPreEx : ∃ oCb cb,
        PCMSt m ((dpwCbSpec linked.tags).pre (b, off, oVer, oCb, ver, cb) [.ptr b off])
          (frameHalfPCM m (writes [])) := by
      have hszI32 : sizeofTy linked.tags (.int .i32) = 4 :=
        sizeofTy_scalar linked.tags (rfl : scalarKind? (.int .i32) = some (.int .i32))
      have hro1 : PCMSt m (PointsTo linked.tags b oVer frac8 (.int .i32) (.int .i32 ver))
          (frameHalfPCM m (writes [])) := by
        have h3 := of_frameHalf_ro3 (allowed := writes []) hbV (by omega : oVer + 4 ≤ blkV.size)
          hbV (by omega : oVer + 4 ≤ blkV.size) hbV (by omega : oVer + 4 ≤ blkV.size)
        exact (h3.drop_left.drop_left).conseq
          (raw_pointsTo_len (rfl : scalarKind? (.int .i32) = some (.int .i32)) hszI32 hbV hlimV hhrdV)
      have hOffEq : off.toInt = (oVer : Int) := by
        have h := congrArg Int64.toInt haddVer
        have hp := ptrDiffLimit_val
        have hlim0 : (oVer : Int) < 2 ^ 63 := by omega
        rw [int64_toInt_ofInt (by omega) hlim0] at h
        have h0 : Int64.ofInt (off.toInt + (0 : Nat)) = off := by
          simp only [Int.ofNat_zero, Int.add_zero]
          cases off with | ofUInt64 u =>
            cases u with | ofBitVec bv =>
              change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
              congr 2; exact BitVec.ofInt_toInt
        rw [h0] at h; exact h
      have hadd8 : Int64.ofInt (off.toInt + (8 : Nat)) = Int64.ofInt ((oVer + 8 : Nat) : Int) := by
        rw [hOffEq]; push_cast; rfl
      by_cases hv1 : ver.toInt = 1
      · obtain ⟨b', off', foff, fty, heqP, hflP, hrfCbSome⟩ := hcb1 hv1
        injection heqP with hbEq hoffEq; subst hbEq hoffEq
        rw [dpw_field_data_prd, Option.some.injEq, Prod.mk.injEq] at hflP
        obtain ⟨rfl, rfl⟩ := hflP
        obtain ⟨cb, hrfCb⟩ := Option.isSome_iff_exists.mp hrfCbSome
        have hrfCb' : readVal linked.tags m b
            (Int64.ofInt ((Int64.ofInt (off.toInt + (8 : Nat))).toInt + (8 : Nat))) cb1Ty = some cb := by
          unfold readField? at hrfCb; rw [dp1_field_read_callback] at hrfCb
          simpa [bind, Option.bind] using hrfCb
        obtain ⟨blkC, bsC, hbC, hloC, hhiC, halC, _, hencC⟩ :=
          readVal_to_raw (rfl : scalarKind? cb1Ty = some .fn) hrfCb'
        have hszCb1 : sizeofTy linked.tags cb1Ty = 8 :=
          sizeofTy_scalar linked.tags (rfl : scalarKind? cb1Ty = some .fn)
        have hszC : bsC.length = 8 := (encodeTyped?_length linked.tags hencC).1.trans hszCb1
        let oCb := (Int64.ofInt ((Int64.ofInt (off.toInt + (8 : Nat))).toInt + (8 : Nat))).toInt.toNat
        have haddCb : Int64.ofInt ((Int64.ofInt (off.toInt + (8 : Nat))).toInt + (8 : Nat)) =
            Int64.ofInt (oCb : Int) := int64_eq_ofNat hloC
        have hlimC : oCb + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkC.sizeLt
        have hhrdC : readVal linked.tags m b (Int64.ofInt (oCb : Int)) cb1Ty = some cb := haddCb ▸ hrfCb'
        have hcbCases := readVal_fnPtr_cases (by rfl) hhrdC
        have h3 := of_frameHalf_ro3 (allowed := writes [])
          hbV (by omega : oVer + 4 ≤ blkV.size)
          hbC (by omega : oCb + 8 ≤ blkC.size)
          hbV (by omega : oVer + 4 ≤ blkV.size)
        have h2 : PCMSt m (PointsTo linked.tags b oVer frac8 (.int .i32) (.int .i32 ver) ∗
            PointsTo linked.tags b oCb frac8 cb1Ty cb) (frameHalfPCM m (writes [])) := by
          have h3' := h3.conseq (psep_mono_left
            (raw_pointsTo_len (rfl : scalarKind? (.int .i32) = some (.int .i32)) hszI32 hbV hlimV hhrdV))
          have h3'' := h3'.conseq (psep_mono_right (psep_mono_left
            (raw_pointsTo_len (rfl : scalarKind? cb1Ty = some .fn) hszCb1 hbC hlimC hhrdC)))
          have h3''' : PCMSt m ((BlockInfo b (BlockMeta.ofBlock blkV) ∗ PointsToRaw b oVer frac8 (blkSlice blkV oVer 4)) ∗
              (PointsTo linked.tags b oVer frac8 (.int .i32) (.int .i32 ver) ∗
               PointsTo linked.tags b oCb frac8 cb1Ty cb)) (frameHalfPCM m (writes [])) :=
            h3''.conseq (by pcm_cancel)
          exact h3'''.drop_left
        refine ⟨oCb, cb, ?_⟩
        dsimp only [dpwCbSpec]; simp only [hv1, ↓reduceIte]
        exact h2.intro_pure_left ⟨trivial, haddVer, fun _ => ⟨hadd8, hadd8 ▸ haddCb, hcbCases⟩⟩
      · by_cases hv2 : ver.toInt = 2
        · obtain ⟨b', off', foff, fty, heqP, hflP, hrfCbSome⟩ := hcb2 hv2
          injection heqP with hbEq hoffEq; subst hbEq hoffEq
          rw [dpw_field_data_prd, Option.some.injEq, Prod.mk.injEq] at hflP
          obtain ⟨rfl, rfl⟩ := hflP
          obtain ⟨cb, hrfCb⟩ := Option.isSome_iff_exists.mp hrfCbSome
          have hrfCb' : readVal linked.tags m b
              (Int64.ofInt ((Int64.ofInt (off.toInt + (8 : Nat))).toInt + (8 : Nat))) cb2Ty = some cb := by
            unfold readField? at hrfCb; rw [dp2_field_read_callback] at hrfCb
            simpa [bind, Option.bind] using hrfCb
          obtain ⟨blkC, bsC, hbC, hloC, hhiC, halC, _, hencC⟩ :=
            readVal_to_raw (rfl : scalarKind? cb2Ty = some .fn) hrfCb'
          have hszCb2 : sizeofTy linked.tags cb2Ty = 8 :=
            sizeofTy_scalar linked.tags (rfl : scalarKind? cb2Ty = some .fn)
          have hszC : bsC.length = 8 := (encodeTyped?_length linked.tags hencC).1.trans hszCb2
          let oCb := (Int64.ofInt ((Int64.ofInt (off.toInt + (8 : Nat))).toInt + (8 : Nat))).toInt.toNat
          have haddCb : Int64.ofInt ((Int64.ofInt (off.toInt + (8 : Nat))).toInt + (8 : Nat)) =
              Int64.ofInt (oCb : Int) := int64_eq_ofNat hloC
          have hlimC : oCb + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkC.sizeLt
          have hhrdC : readVal linked.tags m b (Int64.ofInt (oCb : Int)) cb2Ty = some cb := haddCb ▸ hrfCb'
          have hcbCases := readVal_fnPtr_cases (by rfl) hhrdC
          have h3 := of_frameHalf_ro3 (allowed := writes [])
            hbV (by omega : oVer + 4 ≤ blkV.size)
            hbC (by omega : oCb + 8 ≤ blkC.size)
            hbV (by omega : oVer + 4 ≤ blkV.size)
          have h2 : PCMSt m (PointsTo linked.tags b oVer frac8 (.int .i32) (.int .i32 ver) ∗
              PointsTo linked.tags b oCb frac8 cb2Ty cb) (frameHalfPCM m (writes [])) := by
            have h3' := h3.conseq (psep_mono_left
              (raw_pointsTo_len (rfl : scalarKind? (.int .i32) = some (.int .i32)) hszI32 hbV hlimV hhrdV))
            have h3'' := h3'.conseq (psep_mono_right (psep_mono_left
              (raw_pointsTo_len (rfl : scalarKind? cb2Ty = some .fn) hszCb2 hbC hlimC hhrdC)))
            have h3''' : PCMSt m ((BlockInfo b (BlockMeta.ofBlock blkV) ∗ PointsToRaw b oVer frac8 (blkSlice blkV oVer 4)) ∗
                (PointsTo linked.tags b oVer frac8 (.int .i32) (.int .i32 ver) ∗
                 PointsTo linked.tags b oCb frac8 cb2Ty cb)) (frameHalfPCM m (writes [])) :=
              h3''.conseq (by pcm_cancel)
            exact h3'''.drop_left
          refine ⟨oCb, cb, ?_⟩
          dsimp only [dpwCbSpec]; simp only [hv2, ↓reduceIte]
          exact h2.intro_pure_left ⟨trivial, haddVer, fun _ => ⟨hadd8, hadd8 ▸ haddCb, hcbCases⟩⟩
        · refine ⟨0, .null, ?_⟩
          dsimp only [dpwCbSpec]; simp only [hv1, hv2, ↓reduceIte]
          exact (hro1.conseq (psep_emp_right _).mpr).intro_pure_left
            ⟨trivial, haddVer, fun h => by rcases h with h | h <;> cases h⟩
    obtain ⟨oCb, cb, hpreSt⟩ := hPreEx
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsTo linked.tags b oVer frac8 (.int .i32) (.int .i32 ver) ∗
          (if ver.toInt = 1 then PointsTo linked.tags b oCb frac8 cb1Ty cb
           else if ver.toInt = 2 then PointsTo linked.tags b oCb frac8 cb2Ty cb
           else pemp)) (frameHalfPCM m (writes [])) ∧
        (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
      intro n
      refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsQ⟩ := hsPost.elim_pure_left
      rcases hrv with rfl | rfl
      · exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ, Or.inl rfl⟩
      · exact ⟨.int .i32 1#32, castVal_int_self m' (.int .i32) .i32 rfl 1#32, hsQ, Or.inr rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun p hp => by simp [outboundItemTU_fn_nghttp2_data_provider_wrap_contains_read_callback] at hp; subst hp; rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have htyRet : ValHasCTy (.int .i32) rv := by rcases hrv with rfl | rfl <;> exact ⟨_, rfl⟩
    have hfrN : FramePreserved m m' (fun _ => False) :=
      ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
       fun k blk' hnone hsome _ => hfr.2 k blk' hnone hsome (by simp [writes])⟩
    exact ⟨fun h => absurd h (by decide), htyRet,
      by dsimp only; rcases hrv with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl, hfrN,
      globalsKept_of_framePreserved_empty kept hfr⟩
  · -- 2. nghttp2_outbound_item_init
    dsimp only [nghttp2_outbound_item_init_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨item, _ | _⟩ <;> try cases hlen
    obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩ := hpre
    rw [item_size] at hin; rw [item_align] at hal
    unfold Mem.inBounds at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨hlo, hhi⟩ := hin
    have hhiNat : off.toInt.toNat + 160 ≤ blk.size := by omega
    have hoff0 : off = Int64.ofInt (off.toInt.toNat : Int) := int64_eq_ofNat hlo
    generalize ho : off.toInt.toNat = o at hhiNat hoff0 ⊢
    have hlim : o + 160 < ptrDiffLimit := by have := blk.sizeLt; omega
    subst hoff0
    have hbaNat : (blk.baseAddr.toNat + o) % 8 = 0 := by
      unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
      have hto : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
        have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
      rw [hto] at hal; omega
    let entries : List MultiSliceEntry :=
      [(b, blk, o + 96, Frac.full, 40), (b, blk, o + 136, Frac.full, 8),
       (b, blk, o + 144, Frac.full, 8), (b, blk, o + 152, Frac.full, 1)]
    have hmulti : PCMSt m (multiSliceProp entries) (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      apply of_frameHalf_multi_raw
      · intro e he
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          refine ⟨hb, by dsimp only; omega, Or.inr ⟨_, List.Mem.head _, rfl⟩⟩
      · simp only [entries, multiSliceDisjoint, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨?_, ?_, ?_, fun _ h => False.elim h, trivial⟩
        · intro e he _; rcases he with rfl | rfl | rfl <;> (left; dsimp only; omega)
        · intro e he _; rcases he with rfl | rfl <;> (left; dsimp only; omega)
        · intro e he _; rcases he with rfl; left; dsimp only; omega
    have hbmEq : (BlockMeta.ofBlock blk).perm = .rw := hrw
    have hpreSt : PCMSt m ((itemInitSpec linked.tags).pre (b, o, BlockMeta.ofBlock blk, blkSlice blk (o + 96) 40)
        [.ptr b (Int64.ofInt (o : Int))]) (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      have h136 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 136) Frac.full (blkSlice blk (o + 136) 8) ⊢
          PointsToAny linked.tags b (o + 136) u64Td :=
        raw_pointsToAny_len (sizeofTy_scalar linked.tags (rfl : scalarKind? u64Td = some (.int .u64))) hrw
          (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? u64Td = some (.int .u64))]; change (blk.baseAddr.toNat + (o + 136)) % 8 = 0; omega)
          (by omega)
      have h144 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 144) Frac.full (blkSlice blk (o + 144) 8) ⊢
          PointsToAny linked.tags b (o + 144) (.ptr itemTy) :=
        raw_pointsToAny_len (sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)) hrw
          (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)]; change (blk.baseAddr.toNat + (o + 144)) % 8 = 0; omega)
          (by omega)
      have h152 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 152) Frac.full (blkSlice blk (o + 152) 1) ⊢
          PointsToAny linked.tags b (o + 152) u8Td :=
        raw_pointsToAny_len (sizeofTy_scalar linked.tags (rfl : scalarKind? u8Td = some (.int .u8))) hrw
          (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? u8Td = some (.int .u8))]; change (blk.baseAddr.toNat + (o + 152)) % 1 = 0; omega)
          (by omega)
      have hbody : PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗
          PointsToRaw b (o + 96) Frac.full (blkSlice blk (o + 96) 40) ∗
          PointsToAny linked.tags b (o + 136) u64Td ∗
          PointsToAny linked.tags b (o + 144) (.ptr itemTy) ∗
          PointsToAny linked.tags b (o + 152) u8Td)
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
        hmulti.conseq (by
          dsimp only [entries, multiSliceProp]
          calc ((BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 96) Frac.full (blkSlice blk (o + 96) 40)) ∗
                (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 136) Frac.full (blkSlice blk (o + 136) 8)) ∗
                (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 144) Frac.full (blkSlice blk (o + 144) 8)) ∗
                (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 152) Frac.full (blkSlice blk (o + 152) 1)) ∗ pemp)
              ⊢ ((BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 96) Frac.full (blkSlice blk (o + 96) 40)) ∗
                 PointsToAny linked.tags b (o + 136) u64Td ∗
                 PointsToAny linked.tags b (o + 144) (.ptr itemTy) ∗
                 PointsToAny linked.tags b (o + 152) u8Td ∗ pemp) :=
                  psep_mono_right (psep_mono h136 (psep_mono h144 (psep_mono_left h152)))
            _ ⊢ _ := by pcm_cancel)
      exact hbody.intro_pure_left ⟨rfl, hbmEq, blkSlice_length .., hlim⟩
    have hfn : linked.fns "nghttp2_outbound_item_init" = some outboundItemTU_fn_nghttp2_outbound_item_init := rfl
    have hproto : linked.fnProtos "nghttp2_outbound_item_init" = some (.void, [.ptr itemTy], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_outbound_item_init"
        [.ptr b (Int64.ofInt (o : Int))] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_outbound_item_init"
        (.fnPtr .void [.ptr itemTy] false) [(.ptr b (Int64.ofInt (o : Int)), .void)] []
        .returnVal versionEnv [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr itemTy] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
        some [.ptr b (Int64.ofInt (o : Int))] := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_outbound_item_init"
        (itemInitSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => item_init_body item_field_aux_data item_field_cycle item_field_qnext
          item_field_queued auxDataTd_size linked_fns_memset linked_enum_memset rfl
          (by rfl : linked.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, sizeTd], false))
          (n := i)) n
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (BlockInfo b (BlockMeta.ofBlock blk) ∗
          PointsToRaw b (o + 96) Frac.full (List.replicate 40 (.byte 0)) ∗
          PointsToRW linked.tags b (o + 136) u64Td (.int .u64 0#64) ∗
          PointsToRW linked.tags b (o + 144) (.ptr itemTy) .null ∗
          PointsToRW linked.tags b (o + 152) u8Td (.int .u8 0#8))
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧
        rv = .void) := by
      intro n
      refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      exact ⟨hsQ, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hctMs : CalleeTerminates linked strict Libc.ExtStep "memset" :=
      calleeTerminates_ext linked_fns_memset (libcExtStep_total "memset")
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun g => g == "memset") hd hfn rfl
        (fun p hp => by simp [outboundItemTU_fn_nghttp2_outbound_item_init] at hp; subst hp; rfl)
        (fun sym hsym => by simp at hsym; subst hsym; rfl)
        (fun g hg => by simp at hg; subst hg; exact linked_enum_memset)
        (fun g hg => by simp at hg; subst hg; exact hctMs) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hoInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hfe1 : FieldEq linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_outbound_item" "cycle" (.int .u64 0#64) := by
      unfold FieldEq readField?; rw [item_field_cycle]; simp only [bind, Option.bind, hoInt]
      have h : Int64.ofInt ((o : Int) + (136 : Nat)) = Int64.ofInt ((o + 136 : Nat) : Int) := by push_cast; rfl
      rw [h]; exact PCMSt.readVal_rw hsQ.drop_left.drop_left
    have hfe2 : FieldEq linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_outbound_item" "qnext" .null := by
      unfold FieldEq readField?; rw [item_field_qnext]; simp only [bind, Option.bind, hoInt]
      have h : Int64.ofInt ((o : Int) + (144 : Nat)) = Int64.ofInt ((o + 144 : Nat) : Int) := by push_cast; rfl
      rw [h]; exact PCMSt.readVal_rw hsQ.drop_left.drop_left.drop_left
    have hfe3 : FieldEq linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_outbound_item" "queued" (.int .u8 0#8) := by
      unfold FieldEq readField?; rw [item_field_queued]; simp only [bind, Option.bind, hoInt]
      have h : Int64.ofInt ((o : Int) + (152 : Nat)) = Int64.ofInt ((o + 152 : Nat) : Int) := by push_cast; rfl
      rw [h]; exact PCMSt.readVal_rw (hsQ.drop_left.drop_left.drop_left.drop_left.conseq (psep_emp_right _).mpr)
    refine ⟨fun h => absurd h (by decide), rfl, ⟨hfe1, hfe2, hfe3⟩, hfr, ?_⟩
    exact globalsKept_of_framePreserved_allowed kept (fun x hx => by
      simp only [writes, PtrBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨p, rfl, hEq⟩ := hx; injection hEq with hEq; subst hEq; exact hdisj b rfl) hfr
  · -- 3. nghttp2_outbound_queue_push
    dsimp only [nghttp2_outbound_queue_push_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨q, _ | ⟨item, _ | _⟩⟩ <;> try cases hlen
    have hItemTy : ValHasCTy (.ptr itemTy) item := hty (.ptr itemTy) item (by
      change (CTy.ptr itemTy, item) ∈ [(CTy.ptr queueTy, q), (CTy.ptr itemTy, item)]; simp)
    obtain ⟨⟨⟨bq, oq0, blkq, rfl, hbq, hrwq, hinq, halq⟩, hdisjQ⟩, hfiN, ⟨tail, hrfTail, hTailCases⟩⟩ := hpre
    rw [queue_size] at hinq; rw [queue_align] at halq
    unfold Mem.inBounds at hinq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinq
    obtain ⟨hloq, hhiq⟩ := hinq
    have hhiqNat : oq0.toInt.toNat + 24 ≤ blkq.size := by omega
    have hoqEq : oq0 = Int64.ofInt (oq0.toInt.toNat : Int) := int64_eq_ofNat hloq
    generalize hoq : oq0.toInt.toNat = oq at hhiqNat hoqEq ⊢
    have hlimQ : oq + 24 < ptrDiffLimit := by have := blkq.sizeLt; omega
    subst hoqEq
    have hoqInt : (Int64.ofInt (oq : Int)).toInt = (oq : Int) := by
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hbaqNat : (blkq.baseAddr.toNat + oq) % 8 = 0 := by
      unfold Mem.isAligned at halq; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halq; rw [hoqInt] at halq; omega
    have hrfN : (readVal linked.tags m bq (Int64.ofInt ((oq + 16 : Nat) : Int)) sizeTd).isSome := by
      unfold FieldInit readField? at hfiN; rw [queue_field_n] at hfiN
      simp only [bind, Option.bind, hoqInt] at hfiN
      have h : Int64.ofInt ((oq : Int) + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by push_cast; rfl
      rw [← h]; exact hfiN
    obtain ⟨nV, hrfNVal⟩ := Option.isSome_iff_exists.mp hrfN
    obtain ⟨nVal, rfl⟩ := readVal_u64_exists hrfNVal
    have hrfTail' : readVal linked.tags m bq (Int64.ofInt ((oq + 8 : Nat) : Int)) (.ptr itemTy) = some tail := by
      unfold readField? at hrfTail; rw [queue_field_tail] at hrfTail
      simp only [bind, Option.bind, hoqInt] at hrfTail
      have h : Int64.ofInt ((oq : Int) + (8 : Nat)) = Int64.ofInt ((oq + 8 : Nat) : Int) := by push_cast; rfl
      rw [← h]; exact hrfTail
    have hfn : linked.fns "nghttp2_outbound_queue_push" = some outboundItemTU_fn_nghttp2_outbound_queue_push := rfl
    have hproto : linked.fnProtos "nghttp2_outbound_queue_push" = some (.void, [.ptr queueTy, .ptr itemTy], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_outbound_queue_push"
        [.ptr bq (Int64.ofInt (oq : Int)), item] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_outbound_queue_push"
        (.fnPtr .void [.ptr queueTy, .ptr itemTy] false)
        [(.ptr bq (Int64.ofInt (oq : Int)), .void), (item, .void)] []
        .returnVal versionEnv [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs
      exact stepDet_callArg_done
    have hco : coerceCallArgs m [.ptr queueTy, .ptr itemTy] false
        [(.ptr bq (Int64.ofInt (oq : Int)), .void), (item, .void)] =
        some [.ptr bq (Int64.ofInt (oq : Int)), item] := by
      have hc1 : castVal m (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) = some (.ptr bq (Int64.ofInt (oq : Int))) := rfl
      have hc2 := castVal_ptr_of_valHasCTy m hItemTy
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, hc1, hc2]
    let modS : BlockSet := fun b => writes [.ptr bq (Int64.ofInt (oq : Int))] b ∨
      ∃ off, readField? linked.tags m (.ptr bq (Int64.ofInt (oq : Int))) "nghttp2_outbound_queue" "tail" = some (.ptr b off)
    have hszPtr : sizeofTy linked.tags (.ptr itemTy) = 8 :=
      sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)
    have hszSz : sizeofTy linked.tags sizeTd = 8 :=
      sizeofTy_scalar linked.tags (rfl : scalarKind? sizeTd = some (.int .u64))
    rcases hTailCases with rfl | ⟨⟨⟨bt, ot0, blkt, rfl, hbt, hrwt, hint, halt⟩, hdisjT⟩, hsepQT⟩
    · let entries : List MultiSliceEntry :=
        [(bq, blkq, oq, Frac.full, 8), (bq, blkq, oq + 8, Frac.full, 8), (bq, blkq, oq + 16, Frac.full, 8)]
      have hmulti : PCMSt m (multiSliceProp entries) (frameHalfPCM m modS) := by
        apply of_frameHalf_multi_raw
        · intro e he
          simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;>
            exact ⟨hbq, by dsimp only; omega, Or.inr (Or.inl ⟨_, List.Mem.head _, rfl⟩)⟩
        · simp only [entries, multiSliceDisjoint, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨?_, ?_, fun _ h => False.elim h, trivial⟩
          · intro e he _; rcases he with rfl | rfl <;> (left; dsimp only; omega)
          · intro e he _; rcases he with rfl; left; dsimp only; omega
      have h0 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq oq Frac.full (blkSlice blkq oq 8) ⊢
          PointsToAny linked.tags bq oq (.ptr itemTy) :=
        raw_pointsToAny_len hszPtr hrwq
          (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)]; change (blkq.baseAddr.toNat + oq) % 8 = 0; omega)
          (by omega)
      have h8 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq (oq + 8) Frac.full (blkSlice blkq (oq + 8) 8) ⊢
          PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) .null :=
        raw_pointsToRW_len (rfl : scalarKind? (.ptr itemTy) = some .ptr) hszPtr hbq hrwq (by omega) hrfTail'
      have h16 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq (oq + 16) Frac.full (blkSlice blkq (oq + 16) 8) ⊢
          PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) :=
        raw_pointsToRW_len (rfl : scalarKind? sizeTd = some (.int .u64)) hszSz hbq hrwq (by omega) hrfNVal
      have hpreSt : PCMSt m ((pushNullSpec linked.tags).pre (bq, oq, item, nVal)
          [.ptr bq (Int64.ofInt (oq : Int)), item]) (frameHalfPCM m modS) :=
        (hmulti.conseq (by
          dsimp only [entries, multiSliceProp]
          calc _ ⊢ PointsToAny linked.tags bq oq (.ptr itemTy) ∗
                    PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) .null ∗
                    PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗ pemp :=
                psep_mono h0 (psep_mono h8 (psep_mono_left h16))
            _ ⊢ _ := by pcm_cancel)).intro_pure_left ⟨rfl, hItemTy, hlimQ⟩
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_outbound_queue_push"
          (pushNullSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => push_null_body queue_ty_field_head queue_ty_field_tail queue_ty_field_n (n := i)) n
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsToRW linked.tags bq oq (.ptr itemTy) item ∗
            PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) item ∗
            PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1))))
            (frameHalfPCM m modS) ∧ rv = .void) := by
        intro n
        refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun p hp => by simp [outboundItemTU_fn_nghttp2_outbound_queue_push] at hp; rcases hp with rfl | rfl <;> rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hfeTail : FieldEq linked.tags m' (.ptr bq (Int64.ofInt (oq : Int))) "nghttp2_outbound_queue" "tail" item := by
        unfold FieldEq readField?; rw [queue_field_tail]; simp only [bind, Option.bind, hoqInt]
        have h : Int64.ofInt ((oq : Int) + (8 : Nat)) = Int64.ofInt ((oq + 8 : Nat) : Int) := by push_cast; rfl
        rw [h]; exact PCMSt.readVal_rw hsQ.drop_left
      have hfiN' : FieldInit linked.tags m' (.ptr bq (Int64.ofInt (oq : Int))) "nghttp2_outbound_queue" "n" := by
        unfold FieldInit readField?; rw [queue_field_n]; simp only [bind, Option.bind, hoqInt]
        have h : Int64.ofInt ((oq : Int) + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by push_cast; rfl
        rw [h, PCMSt.readVal_rw (hsQ.drop_left.drop_left.conseq (psep_emp_right _).mpr)]; rfl
      refine ⟨fun h => absurd h (by decide), rfl, ⟨hfeTail, hfiN'⟩, hfr, ?_⟩
      exact globalsKept_of_framePreserved_allowed kept (fun x hx => by
        rcases hx with hw | ⟨_, hrf⟩
        · simp only [writes, PtrBlock, List.mem_cons, List.not_mem_nil, or_false] at hw
          obtain ⟨_, rfl, hEq⟩ := hw; injection hEq with hEq; subst hEq; exact hdisjQ bq rfl
        · rw [hrfTail] at hrf; cases hrf) hfr
    · rw [item_size] at hint; rw [item_align] at halt
      unfold Mem.inBounds at hint; simp only [Bool.and_eq_true, decide_eq_true_eq] at hint
      obtain ⟨hlot, hhit⟩ := hint
      have hhitNat : ot0.toInt.toNat + 160 ≤ blkt.size := by omega
      have hotEq : ot0 = Int64.ofInt (ot0.toInt.toNat : Int) := int64_eq_ofNat hlot
      generalize hot : ot0.toInt.toNat = ot at hhitNat hotEq ⊢
      have hlimT : ot + 160 < ptrDiffLimit := by have := blkt.sizeLt; omega
      subst hotEq
      have hotInt : (Int64.ofInt (ot : Int)).toInt = (ot : Int) := by
        have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
      have hbatNat : (blkt.baseAddr.toNat + ot) % 8 = 0 := by
        unfold Mem.isAligned at halt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halt; rw [hotInt] at halt; omega
      have hdisjNat : bq = bt → ot + 160 ≤ oq ∨ oq + 24 ≤ ot := by
        intro hEq; subst hEq
        have h := hsepQT bq (Int64.ofInt (oq : Int)) (Int64.ofInt (ot : Int)) rfl rfl
        rw [item_size, queue_size, hoqInt, hotInt] at h; omega
      let entries : List MultiSliceEntry :=
        [(bq, blkq, oq + 8, Frac.full, 8), (bq, blkq, oq + 16, Frac.full, 8), (bt, blkt, ot + 144, Frac.full, 8)]
      have hmulti : PCMSt m (multiSliceProp entries) (frameHalfPCM m modS) := by
        apply of_frameHalf_multi_raw
        · intro e he
          simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨hbq, by dsimp only; omega, Or.inr (Or.inl ⟨_, List.Mem.head _, rfl⟩)⟩
          · exact ⟨hbq, by dsimp only; omega, Or.inr (Or.inl ⟨_, List.Mem.head _, rfl⟩)⟩
          · exact ⟨hbt, by dsimp only; omega, Or.inr (Or.inr ⟨Int64.ofInt (ot : Int), hrfTail⟩)⟩
        · simp only [entries, multiSliceDisjoint, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨?_, ?_, fun _ h => False.elim h, trivial⟩
          · intro e he hbe; rcases he with rfl | rfl
            · left; dsimp only; omega
            · have := hdisjNat hbe; dsimp only; omega
          · intro e he hbe; rcases he with rfl
            have := hdisjNat hbe; dsimp only; omega
      have h8 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq (oq + 8) Frac.full (blkSlice blkq (oq + 8) 8) ⊢
          PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) (.ptr bt (Int64.ofInt (ot : Int))) :=
        raw_pointsToRW_len (rfl : scalarKind? (.ptr itemTy) = some .ptr) hszPtr hbq hrwq (by omega) hrfTail'
      have h16 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq (oq + 16) Frac.full (blkSlice blkq (oq + 16) 8) ⊢
          PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) :=
        raw_pointsToRW_len (rfl : scalarKind? sizeTd = some (.int .u64)) hszSz hbq hrwq (by omega) hrfNVal
      have h144 : BlockInfo bt (BlockMeta.ofBlock blkt) ∗ PointsToRaw bt (ot + 144) Frac.full (blkSlice blkt (ot + 144) 8) ⊢
          PointsToAny linked.tags bt (ot + 144) (.ptr itemTy) :=
        raw_pointsToAny_len hszPtr hrwt
          (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)]; change (blkt.baseAddr.toNat + (ot + 144)) % 8 = 0; omega)
          (by omega)
      have hpreSt : PCMSt m ((pushNonNullSpec linked.tags).pre (bq, oq, bt, ot, item, nVal)
          [.ptr bq (Int64.ofInt (oq : Int)), item]) (frameHalfPCM m modS) :=
        (hmulti.conseq (by
          dsimp only [entries, multiSliceProp]
          calc _ ⊢ PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) (.ptr bt (Int64.ofInt (ot : Int))) ∗
                    PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
                    PointsToAny linked.tags bt (ot + 144) (.ptr itemTy) ∗ pemp :=
                psep_mono h8 (psep_mono h16 (psep_mono_left h144))
            _ ⊢ _ := by pcm_cancel)).intro_pure_left ⟨rfl, hItemTy, hlimQ, hlimT, hdisjNat⟩
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_outbound_queue_push"
          (pushNonNullSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => push_nonnull_body queue_ty_field_tail queue_ty_field_n item_field_qnext (n := i)) n
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) item ∗
            PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + 1))) ∗
            PointsToRW linked.tags bt (ot + 144) (.ptr itemTy) item)
            (frameHalfPCM m modS) ∧ rv = .void) := by
        intro n
        refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun p hp => by simp [outboundItemTU_fn_nghttp2_outbound_queue_push] at hp; rcases hp with rfl | rfl <;> rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hfeTail : FieldEq linked.tags m' (.ptr bq (Int64.ofInt (oq : Int))) "nghttp2_outbound_queue" "tail" item := by
        unfold FieldEq readField?; rw [queue_field_tail]; simp only [bind, Option.bind, hoqInt]
        have h : Int64.ofInt ((oq : Int) + (8 : Nat)) = Int64.ofInt ((oq + 8 : Nat) : Int) := by push_cast; rfl
        rw [h]; exact PCMSt.readVal_rw hsQ
      have hfiN' : FieldInit linked.tags m' (.ptr bq (Int64.ofInt (oq : Int))) "nghttp2_outbound_queue" "n" := by
        unfold FieldInit readField?; rw [queue_field_n]; simp only [bind, Option.bind, hoqInt]
        have h : Int64.ofInt ((oq : Int) + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by push_cast; rfl
        rw [h, PCMSt.readVal_rw hsQ.drop_left]; rfl
      refine ⟨fun h => absurd h (by decide), rfl, ⟨hfeTail, hfiN'⟩, hfr, ?_⟩
      exact globalsKept_of_framePreserved_allowed kept (fun x hx => by
        rcases hx with hw | ⟨_, hrf⟩
        · simp only [writes, PtrBlock, List.mem_cons, List.not_mem_nil, or_false] at hw
          obtain ⟨_, rfl, hEq⟩ := hw; injection hEq with hEq; subst hEq; exact hdisjQ bq rfl
        · rw [hrfTail] at hrf; injection hrf with hp; injection hp with hEq _; subst hEq; exact hdisjT bt rfl) hfr
  · -- 4. nghttp2_outbound_queue_pop
    dsimp only [nghttp2_outbound_queue_pop_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨q, _ | _⟩ <;> try cases hlen
    have hfn : linked.fns "nghttp2_outbound_queue_pop" = some outboundItemTU_fn_nghttp2_outbound_queue_pop := rfl
    have hproto : linked.fnProtos "nghttp2_outbound_queue_pop" = some (.void, [.ptr queueTy], false) := rfl
    let modS : BlockSet := fun b => writes [q] b ∨
      ∃ off, readField? linked.tags m q "nghttp2_outbound_queue" "head" = some (.ptr b off)
    rcases hpre with hNull | ⟨⟨⟨bq, oq0, blkq, rfl, hbq, hrwq, hinq, halq⟩, hdisjQ⟩, hfiN,
        ⟨hdV, hrfHd, _, ⟨⟨bh, oh0, blkh, rfl, hbh, hrwh, hinh, halh⟩, hdisjH⟩, hfiQn, hsepQH⟩⟩
    · obtain ⟨bq, off, rfl⟩ := ptr_of_readField_eq_some hNull
      have hrfHd' : readVal linked.tags m bq (Int64.ofInt (off.toInt + (0 : Nat))) (.ptr itemTy) = some .null := by
        unfold FieldEq readField? at hNull; rw [queue_field_head] at hNull
        simpa [bind, Option.bind] using hNull
      obtain ⟨oHd, hadd0, _, hSt0⟩ :=
        of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? (.ptr itemTy) = some .ptr) hrfHd'
      have hcall : ∃ s, callState linked versionEnv m os "nghttp2_outbound_queue_pop" [.ptr bq off] = some s := by
        unfold callState; rw [hproto]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have hd : stepDet linked strict s = some (.callFn "nghttp2_outbound_queue_pop"
          (.fnPtr .void [.ptr queueTy] false) [(.ptr bq off, .void)] []
          .returnVal versionEnv [] m os (.stop .void)) := by
        unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
      have hco : coerceCallArgs m [.ptr queueTy] false [(.ptr bq off, .void)] = some [.ptr bq off] := rfl
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_outbound_queue_pop"
          (popNullSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => pop_null_body queue_ty_field_head (n := i)) n
      have hpreSt : PCMSt m ((popNullSpec linked.tags).pre (bq, off, oHd) [.ptr bq off])
          (frameHalfPCM m (writes [])) := hSt0.intro_pure_left ⟨rfl, hadd0⟩
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsTo linked.tags bq oHd Frac.half (.ptr itemTy) .null) (frameHalfPCM m (writes [])) ∧
          rv = .void) := by
        intro n
        refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun p hp => by simp [outboundItemTU_fn_nghttp2_outbound_queue_pop] at hp; subst hp; rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hfiHd : FieldInit linked.tags m' (.ptr bq off) "nghttp2_outbound_queue" "head" := by
        unfold FieldInit readField?; rw [queue_field_head]; simp only [bind, Option.bind, hadd0]
        rw [PCMSt.readVal (hsQ.conseq (psep_emp_right _).mpr)]; rfl
      have hfrM : FramePreserved m m' modS :=
        ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
         fun k blk' hnone hsome _ => hfr.2 k blk' hnone hsome (by simp [writes])⟩
      exact ⟨fun h => absurd h (by decide), rfl, hfiHd, hfrM,
        globalsKept_of_framePreserved_empty kept hfr⟩
    · rw [queue_size] at hinq; rw [queue_align] at halq
      unfold Mem.inBounds at hinq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinq
      obtain ⟨hloq, hhiq⟩ := hinq
      have hhiqNat : oq0.toInt.toNat + 24 ≤ blkq.size := by omega
      have hoqEq : oq0 = Int64.ofInt (oq0.toInt.toNat : Int) := int64_eq_ofNat hloq
      generalize hoq : oq0.toInt.toNat = oq at hhiqNat hoqEq ⊢
      have hlimQ : oq + 24 < ptrDiffLimit := by have := blkq.sizeLt; omega
      subst hoqEq
      have hoqInt : (Int64.ofInt (oq : Int)).toInt = (oq : Int) := by
        have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
      have hbaqNat : (blkq.baseAddr.toNat + oq) % 8 = 0 := by
        unfold Mem.isAligned at halq; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halq; rw [hoqInt] at halq; omega
      rw [item_size] at hinh; rw [item_align] at halh
      unfold Mem.inBounds at hinh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinh
      obtain ⟨hloh, hhih⟩ := hinh
      have hhihNat : oh0.toInt.toNat + 160 ≤ blkh.size := by omega
      have hohEq : oh0 = Int64.ofInt (oh0.toInt.toNat : Int) := int64_eq_ofNat hloh
      generalize hoh : oh0.toInt.toNat = oh at hhihNat hohEq ⊢
      have hlimH : oh + 160 < ptrDiffLimit := by have := blkh.sizeLt; omega
      subst hohEq
      have hohInt : (Int64.ofInt (oh : Int)).toInt = (oh : Int) := by
        have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
      have hdisjNat : bq = bh → oh + 160 ≤ oq ∨ oq + 24 ≤ oh := by
        intro hEq; subst hEq
        have h := hsepQH bq (Int64.ofInt (oq : Int)) (Int64.ofInt (oh : Int)) rfl rfl
        rw [item_size, queue_size, hoqInt, hohInt] at h; omega
      have hrfHd' : readVal linked.tags m bq (Int64.ofInt (oq : Int)) (.ptr itemTy) =
          some (.ptr bh (Int64.ofInt (oh : Int))) := by
        unfold readField? at hrfHd; rw [queue_field_head] at hrfHd
        simp only [bind, Option.bind, hoqInt, Int.ofNat_zero, Int.add_zero] at hrfHd; exact hrfHd
      have hrfN : (readVal linked.tags m bq (Int64.ofInt ((oq + 16 : Nat) : Int)) sizeTd).isSome := by
        unfold FieldInit readField? at hfiN; rw [queue_field_n] at hfiN
        simp only [bind, Option.bind, hoqInt] at hfiN
        have h : Int64.ofInt ((oq : Int) + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by push_cast; rfl
        rw [← h]; exact hfiN
      obtain ⟨nV, hrfNVal⟩ := Option.isSome_iff_exists.mp hrfN
      obtain ⟨nVal, rfl⟩ := readVal_u64_exists hrfNVal
      have hrfQn : (readVal linked.tags m bh (Int64.ofInt ((oh + 144 : Nat) : Int)) (.ptr itemTy)).isSome := by
        unfold FieldInit readField? at hfiQn; rw [item_field_qnext] at hfiQn
        simp only [bind, Option.bind, hohInt] at hfiQn
        have h : Int64.ofInt ((oh : Int) + (144 : Nat)) = Int64.ofInt ((oh + 144 : Nat) : Int) := by push_cast; rfl
        rw [← h]; exact hfiQn
      obtain ⟨qn, hrfQnVal⟩ := Option.isSome_iff_exists.mp hrfQn
      have hQnTy : ValHasCTy (.ptr itemTy) qn := readVal_ptr_valHasCTy hrfQnVal
      have hszPtr : sizeofTy linked.tags (.ptr itemTy) = 8 :=
        sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)
      have hszSz : sizeofTy linked.tags sizeTd = 8 :=
        sizeofTy_scalar linked.tags (rfl : scalarKind? sizeTd = some (.int .u64))
      let entries : List MultiSliceEntry :=
        [(bq, blkq, oq, Frac.full, 8), (bq, blkq, oq + 8, Frac.full, 8),
         (bq, blkq, oq + 16, Frac.full, 8), (bh, blkh, oh + 144, Frac.full, 8)]
      have hmulti : PCMSt m (multiSliceProp entries) (frameHalfPCM m modS) := by
        apply of_frameHalf_multi_raw
        · intro e he
          simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨hbq, by dsimp only; omega, Or.inr (Or.inl ⟨_, List.Mem.head _, rfl⟩)⟩
          · exact ⟨hbq, by dsimp only; omega, Or.inr (Or.inl ⟨_, List.Mem.head _, rfl⟩)⟩
          · exact ⟨hbq, by dsimp only; omega, Or.inr (Or.inl ⟨_, List.Mem.head _, rfl⟩)⟩
          · exact ⟨hbh, by dsimp only; omega, Or.inr (Or.inr ⟨Int64.ofInt (oh : Int), hrfHd⟩)⟩
        · simp only [entries, multiSliceDisjoint, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨?_, ?_, ?_, fun _ h => False.elim h, trivial⟩
          · intro e he hbe; rcases he with rfl | rfl | rfl
            · left; dsimp only; omega
            · left; dsimp only; omega
            · have := hdisjNat hbe; dsimp only; omega
          · intro e he hbe; rcases he with rfl | rfl
            · left; dsimp only; omega
            · have := hdisjNat hbe; dsimp only; omega
          · intro e he hbe; rcases he with rfl
            have := hdisjNat hbe; dsimp only; omega
      have h0 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq oq Frac.full (blkSlice blkq oq 8) ⊢
          PointsToRW linked.tags bq oq (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) :=
        raw_pointsToRW_len (rfl : scalarKind? (.ptr itemTy) = some .ptr) hszPtr hbq hrwq (by omega) hrfHd'
      have h8 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq (oq + 8) Frac.full (blkSlice blkq (oq + 8) 8) ⊢
          PointsToAny linked.tags bq (oq + 8) (.ptr itemTy) :=
        raw_pointsToAny_len hszPtr hrwq
          (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)]; change (blkq.baseAddr.toNat + (oq + 8)) % 8 = 0; omega)
          (by omega)
      have h16 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq (oq + 16) Frac.full (blkSlice blkq (oq + 16) 8) ⊢
          PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) :=
        raw_pointsToRW_len (rfl : scalarKind? sizeTd = some (.int .u64)) hszSz hbq hrwq (by omega) hrfNVal
      have h144 : BlockInfo bh (BlockMeta.ofBlock blkh) ∗ PointsToRaw bh (oh + 144) Frac.full (blkSlice blkh (oh + 144) 8) ⊢
          PointsToRW linked.tags bh (oh + 144) (.ptr itemTy) qn :=
        raw_pointsToRW_len (rfl : scalarKind? (.ptr itemTy) = some .ptr) hszPtr hbh hrwh (by omega) hrfQnVal
      have hpreSt : PCMSt m ((popNonNullSpec linked.tags).pre (bq, oq, bh, oh, qn, nVal)
          [.ptr bq (Int64.ofInt (oq : Int))]) (frameHalfPCM m modS) :=
        (hmulti.conseq (by
          dsimp only [entries, multiSliceProp]
          calc _ ⊢ PointsToRW linked.tags bq oq (.ptr itemTy) (.ptr bh (Int64.ofInt (oh : Int))) ∗
                    PointsToAny linked.tags bq (oq + 8) (.ptr itemTy) ∗
                    PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
                    PointsToRW linked.tags bh (oh + 144) (.ptr itemTy) qn ∗ pemp :=
                psep_mono h0 (psep_mono h8 (psep_mono h16 (psep_mono_left h144)))
            _ ⊢ _ := by pcm_cancel)).intro_pure_left ⟨rfl, hQnTy, hlimQ, hlimH⟩
      have hcall : ∃ s, callState linked versionEnv m os "nghttp2_outbound_queue_pop"
          [.ptr bq (Int64.ofInt (oq : Int))] = some s := by
        unfold callState; rw [hproto]; exact ⟨_, rfl⟩
      obtain ⟨s, hcall⟩ := hcall
      refine ⟨s, hcall, ?_⟩
      have hd : stepDet linked strict s = some (.callFn "nghttp2_outbound_queue_pop"
          (.fnPtr .void [.ptr queueTy] false) [(.ptr bq (Int64.ofInt (oq : Int)), .void)] []
          .returnVal versionEnv [] m os (.stop .void)) := by
        unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
      have hco : coerceCallArgs m [.ptr queueTy] false [(.ptr bq (Int64.ofInt (oq : Int)), .void)] =
          some [.ptr bq (Int64.ofInt (oq : Int))] := rfl
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_outbound_queue_pop"
          (popNonNullSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => pop_nonnull_body queue_ty_field_head queue_ty_field_tail queue_ty_field_n
            item_field_qnext (n := i)) n
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsToRW linked.tags bq oq (.ptr itemTy) qn ∗
            (if qn == .null then PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) .null
             else PointsToAny linked.tags bq (oq + 8) (.ptr itemTy)) ∗
            PointsToRW linked.tags bq (oq + 16) sizeTd
              (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int)))) ∗
            PointsToRW linked.tags bh (oh + 144) (.ptr itemTy) .null)
            (frameHalfPCM m modS) ∧ rv = .void) := by
        intro n
        refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun p hp => by simp [outboundItemTU_fn_nghttp2_outbound_queue_pop] at hp; subst hp; rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hfiHd : FieldInit linked.tags m' (.ptr bq (Int64.ofInt (oq : Int))) "nghttp2_outbound_queue" "head" := by
        unfold FieldInit readField?; rw [queue_field_head]
        simp only [bind, Option.bind, hoqInt, Int.ofNat_zero, Int.add_zero]
        rw [PCMSt.readVal_rw hsQ]; rfl
      refine ⟨fun h => absurd h (by decide), rfl, hfiHd, hfr, ?_⟩
      exact globalsKept_of_framePreserved_allowed kept (fun x hx => by
        rcases hx with hw | ⟨_, hrf⟩
        · simp only [writes, PtrBlock, List.mem_cons, List.not_mem_nil, or_false] at hw
          obtain ⟨_, rfl, hEq⟩ := hw; injection hEq with hEq; subst hEq; exact hdisjQ bq rfl
        · rw [hrfHd] at hrf; injection hrf with hp; injection hp with hEq _; subst hEq; exact hdisjH bh rfl) hfr
  · -- 5. nghttp2_outbound_queue_remove
    dsimp only [nghttp2_outbound_queue_remove_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨q, _ | ⟨prev, _ | ⟨item, _ | _⟩⟩⟩ <;> try cases hlen
    have hPrevTy : ValHasCTy (.ptr itemTy) prev := hty (.ptr itemTy) prev (by
      change (CTy.ptr itemTy, prev) ∈ [(CTy.ptr queueTy, q), (CTy.ptr itemTy, prev), (CTy.ptr itemTy, item)]; simp)
    obtain ⟨⟨⟨bq, oq0, blkq, rfl, hbq, hrwq, hinq, halq⟩, hdisjQ⟩, hfiTail, hfiN,
      ⟨⟨bi, oi0, blki, rfl, hbi, hrwi, hini, hali⟩, hdisjI⟩, hfiQn, ⟨hPrevCases, hsepQI⟩⟩ := hpre
    rw [queue_size] at hinq; rw [queue_align] at halq
    unfold Mem.inBounds at hinq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinq
    obtain ⟨hloq, hhiq⟩ := hinq
    have hhiqNat : oq0.toInt.toNat + 24 ≤ blkq.size := by omega
    have hoqEq : oq0 = Int64.ofInt (oq0.toInt.toNat : Int) := int64_eq_ofNat hloq
    generalize hoq : oq0.toInt.toNat = oq at hhiqNat hoqEq ⊢
    have hlimQ : oq + 24 < ptrDiffLimit := by have := blkq.sizeLt; omega
    subst hoqEq
    have hoqInt : (Int64.ofInt (oq : Int)).toInt = (oq : Int) := by
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hbaqNat : (blkq.baseAddr.toNat + oq) % 8 = 0 := by
      unfold Mem.isAligned at halq; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halq; rw [hoqInt] at halq; omega
    rw [item_size] at hini; rw [item_align] at hali
    unfold Mem.inBounds at hini; simp only [Bool.and_eq_true, decide_eq_true_eq] at hini
    obtain ⟨hloi, hhii⟩ := hini
    have hhiiNat : oi0.toInt.toNat + 160 ≤ blki.size := by omega
    have hoiEq : oi0 = Int64.ofInt (oi0.toInt.toNat : Int) := int64_eq_ofNat hloi
    generalize hoi : oi0.toInt.toNat = oi at hhiiNat hoiEq ⊢
    have hlimI : oi + 160 < ptrDiffLimit := by have := blki.sizeLt; omega
    subst hoiEq
    have hoiInt : (Int64.ofInt (oi : Int)).toInt = (oi : Int) := by
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hdisjQI : bq = bi → oi + 160 ≤ oq ∨ oq + 24 ≤ oi := by
      intro hEq; subst hEq
      have h := hsepQI bq (Int64.ofInt (oq : Int)) (Int64.ofInt (oi : Int)) rfl rfl
      rw [item_size, queue_size, hoqInt, hoiInt] at h; omega
    have hrfTail : (readVal linked.tags m bq (Int64.ofInt ((oq + 8 : Nat) : Int)) (.ptr itemTy)).isSome := by
      unfold FieldInit readField? at hfiTail; rw [queue_field_tail] at hfiTail
      simp only [bind, Option.bind, hoqInt] at hfiTail
      have h : Int64.ofInt ((oq : Int) + (8 : Nat)) = Int64.ofInt ((oq + 8 : Nat) : Int) := by push_cast; rfl
      rw [← h]; exact hfiTail
    obtain ⟨tailV, hrfTailVal⟩ := Option.isSome_iff_exists.mp hrfTail
    have hTailTy : ValHasCTy (.ptr itemTy) tailV := readVal_ptr_valHasCTy hrfTailVal
    have hrfN : (readVal linked.tags m bq (Int64.ofInt ((oq + 16 : Nat) : Int)) sizeTd).isSome := by
      unfold FieldInit readField? at hfiN; rw [queue_field_n] at hfiN
      simp only [bind, Option.bind, hoqInt] at hfiN
      have h : Int64.ofInt ((oq : Int) + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by push_cast; rfl
      rw [← h]; exact hfiN
    obtain ⟨nV, hrfNVal⟩ := Option.isSome_iff_exists.mp hrfN
    obtain ⟨nVal, rfl⟩ := readVal_u64_exists hrfNVal
    have hrfQn : (readVal linked.tags m bi (Int64.ofInt ((oi + 144 : Nat) : Int)) (.ptr itemTy)).isSome := by
      unfold FieldInit readField? at hfiQn; rw [item_field_qnext] at hfiQn
      simp only [bind, Option.bind, hoiInt] at hfiQn
      have h : Int64.ofInt ((oi : Int) + (144 : Nat)) = Int64.ofInt ((oi + 144 : Nat) : Int) := by push_cast; rfl
      rw [← h]; exact hfiQn
    obtain ⟨qn, hrfQnVal⟩ := Option.isSome_iff_exists.mp hrfQn
    have hQnTy : ValHasCTy (.ptr itemTy) qn := readVal_ptr_valHasCTy hrfQnVal
    have hfn : linked.fns "nghttp2_outbound_queue_remove" = some outboundItemTU_fn_nghttp2_outbound_queue_remove := rfl
    have hproto : linked.fnProtos "nghttp2_outbound_queue_remove" =
        some (.void, [.ptr queueTy, .ptr itemTy, .ptr itemTy], false) := rfl
    let modS : BlockSet := writes [.ptr bq (Int64.ofInt (oq : Int)), prev, .ptr bi (Int64.ofInt (oi : Int))]
    have hszPtr : sizeofTy linked.tags (.ptr itemTy) = 8 :=
      sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)
    have hszSz : sizeofTy linked.tags sizeTd = 8 :=
      sizeofTy_scalar linked.tags (rfl : scalarKind? sizeTd = some (.int .u64))
    have hPreAndDisj : ∃ bDst oDst,
        PCMSt m ((removeSpec linked.tags).pre (bq, oq, prev, bi, oi, tailV, qn, nVal, bDst, oDst)
          [.ptr bq (Int64.ofInt (oq : Int)), prev, .ptr bi (Int64.ofInt (oi : Int))])
          (frameHalfPCM m modS) ∧
        (∀ x, modS x → ¬ LibGlobals 0 m0 x) := by
      have h8 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq (oq + 8) Frac.full (blkSlice blkq (oq + 8) 8) ⊢
          PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) tailV :=
        raw_pointsToRW_len (rfl : scalarKind? (.ptr itemTy) = some .ptr) hszPtr hbq hrwq (by omega) hrfTailVal
      have h16 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq (oq + 16) Frac.full (blkSlice blkq (oq + 16) 8) ⊢
          PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) :=
        raw_pointsToRW_len (rfl : scalarKind? sizeTd = some (.int .u64)) hszSz hbq hrwq (by omega) hrfNVal
      have h144 : BlockInfo bi (BlockMeta.ofBlock blki) ∗ PointsToRaw bi (oi + 144) Frac.full (blkSlice blki (oi + 144) 8) ⊢
          PointsToRW linked.tags bi (oi + 144) (.ptr itemTy) qn :=
        raw_pointsToRW_len (rfl : scalarKind? (.ptr itemTy) = some .ptr) hszPtr hbi hrwi (by omega) hrfQnVal
      rcases hPrevCases with rfl | ⟨⟨⟨bp, op0, blkp, rfl, hbp, hrwp, hinp, halp⟩, hdisjP⟩, hsepQP, hsepIP⟩
      · let entries : List MultiSliceEntry :=
          [(bq, blkq, oq, Frac.full, 8), (bq, blkq, oq + 8, Frac.full, 8),
           (bq, blkq, oq + 16, Frac.full, 8), (bi, blki, oi + 144, Frac.full, 8)]
        have hmulti : PCMSt m (multiSliceProp entries) (frameHalfPCM m modS) := by
          apply of_frameHalf_multi_raw
          · intro e he
            simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact ⟨hbq, by dsimp only; omega, Or.inr ⟨_, List.Mem.head _, rfl⟩⟩
            · exact ⟨hbq, by dsimp only; omega, Or.inr ⟨_, List.Mem.head _, rfl⟩⟩
            · exact ⟨hbq, by dsimp only; omega, Or.inr ⟨_, List.Mem.head _, rfl⟩⟩
            · exact ⟨hbi, by dsimp only; omega, Or.inr ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩⟩
          · simp only [entries, multiSliceDisjoint, List.mem_cons, List.not_mem_nil, or_false]
            refine ⟨?_, ?_, ?_, fun _ h => False.elim h, trivial⟩
            · intro e he hbe; rcases he with rfl | rfl | rfl
              · left; dsimp only; omega
              · left; dsimp only; omega
              · have := hdisjQI hbe; dsimp only; omega
            · intro e he hbe; rcases he with rfl | rfl
              · left; dsimp only; omega
              · have := hdisjQI hbe; dsimp only; omega
            · intro e he hbe; rcases he with rfl
              have := hdisjQI hbe; dsimp only; omega
        have h0 : BlockInfo bq (BlockMeta.ofBlock blkq) ∗ PointsToRaw bq oq Frac.full (blkSlice blkq oq 8) ⊢
            PointsToAny linked.tags bq oq (.ptr itemTy) :=
          raw_pointsToAny_len hszPtr hrwq
            (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)]; change (blkq.baseAddr.toNat + oq) % 8 = 0; omega)
            (by omega)
        refine ⟨bq, oq, ?_, ?_⟩
        · exact (hmulti.conseq (by
            dsimp only [entries, multiSliceProp]
            calc _ ⊢ PointsToAny linked.tags bq oq (.ptr itemTy) ∗
                      PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) tailV ∗
                      PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
                      PointsToRW linked.tags bi (oi + 144) (.ptr itemTy) qn ∗ pemp :=
                  psep_mono h0 (psep_mono h8 (psep_mono h16 (psep_mono_left h144)))
              _ ⊢ _ := by pcm_cancel)).intro_pure_left ⟨rfl, hPrevTy, hTailTy, hQnTy, hlimQ, hlimI, rfl, rfl⟩
        · intro x hx
          simp only [modS, writes, PtrBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with ⟨_, rfl | rfl | rfl, hEq⟩
          · injection hEq with hEq; subst hEq; exact hdisjQ bq rfl
          · cases hEq
          · injection hEq with hEq; subst hEq; exact hdisjI bi rfl
      · rw [item_size] at hinp; rw [item_align] at halp
        unfold Mem.inBounds at hinp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinp
        obtain ⟨hlop, hhip⟩ := hinp
        have hhipNat : op0.toInt.toNat + 160 ≤ blkp.size := by omega
        have hopEq : op0 = Int64.ofInt (op0.toInt.toNat : Int) := int64_eq_ofNat hlop
        generalize hop : op0.toInt.toNat = op at hhipNat hopEq ⊢
        have hlimP : op + 160 < ptrDiffLimit := by have := blkp.sizeLt; omega
        subst hopEq
        have hopInt : (Int64.ofInt (op : Int)).toInt = (op : Int) := by
          have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
        have hbapNat : (blkp.baseAddr.toNat + op) % 8 = 0 := by
          unfold Mem.isAligned at halp; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halp; rw [hopInt] at halp; omega
        have hdisjQP : bq = bp → op + 160 ≤ oq ∨ oq + 24 ≤ op := by
          intro hEq; subst hEq
          have h := hsepQP bq (Int64.ofInt (oq : Int)) (Int64.ofInt (op : Int)) rfl rfl
          rw [item_size, queue_size, hoqInt, hopInt] at h; omega
        have hdisjIP : bi = bp → op + 160 ≤ oi ∨ oi + 160 ≤ op := by
          intro hEq; subst hEq
          have h := hsepIP bi (Int64.ofInt (oi : Int)) (Int64.ofInt (op : Int)) rfl rfl
          rw [item_size, hoiInt, hopInt] at h; omega
        let entries : List MultiSliceEntry :=
          [(bp, blkp, op + 144, Frac.full, 8), (bq, blkq, oq + 8, Frac.full, 8),
           (bq, blkq, oq + 16, Frac.full, 8), (bi, blki, oi + 144, Frac.full, 8)]
        have hmulti : PCMSt m (multiSliceProp entries) (frameHalfPCM m modS) := by
          apply of_frameHalf_multi_raw
          · intro e he
            simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact ⟨hbp, by dsimp only; omega, Or.inr ⟨_, List.Mem.tail _ (List.Mem.head _), rfl⟩⟩
            · exact ⟨hbq, by dsimp only; omega, Or.inr ⟨_, List.Mem.head _, rfl⟩⟩
            · exact ⟨hbq, by dsimp only; omega, Or.inr ⟨_, List.Mem.head _, rfl⟩⟩
            · exact ⟨hbi, by dsimp only; omega, Or.inr ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩⟩
          · simp only [entries, multiSliceDisjoint, List.mem_cons, List.not_mem_nil, or_false]
            refine ⟨?_, ?_, ?_, fun _ h => False.elim h, trivial⟩
            · intro e he hbe; rcases he with rfl | rfl | rfl
              · have := hdisjQP hbe.symm; dsimp only; omega
              · have := hdisjQP hbe.symm; dsimp only; omega
              · have := hdisjIP hbe.symm; dsimp only; omega
            · intro e he hbe; rcases he with rfl | rfl
              · left; dsimp only; omega
              · have := hdisjQI hbe; dsimp only; omega
            · intro e he hbe; rcases he with rfl
              have := hdisjQI hbe; dsimp only; omega
        have hp144 : BlockInfo bp (BlockMeta.ofBlock blkp) ∗ PointsToRaw bp (op + 144) Frac.full (blkSlice blkp (op + 144) 8) ⊢
            PointsToAny linked.tags bp (op + 144) (.ptr itemTy) :=
          raw_pointsToAny_len hszPtr hrwp
            (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? (.ptr itemTy) = some .ptr)]; change (blkp.baseAddr.toNat + (op + 144)) % 8 = 0; omega)
            (by omega)
        refine ⟨bp, op + 144, ?_, ?_⟩
        · exact (hmulti.conseq (by
            dsimp only [entries, multiSliceProp]
            calc _ ⊢ PointsToAny linked.tags bp (op + 144) (.ptr itemTy) ∗
                      PointsToRW linked.tags bq (oq + 8) (.ptr itemTy) tailV ∗
                      PointsToRW linked.tags bq (oq + 16) sizeTd (.int .u64 nVal) ∗
                      PointsToRW linked.tags bi (oi + 144) (.ptr itemTy) qn ∗ pemp :=
                  psep_mono hp144 (psep_mono h8 (psep_mono h16 (psep_mono_left h144)))
              _ ⊢ _ := by pcm_cancel)).intro_pure_left
                ⟨rfl, hPrevTy, hTailTy, hQnTy, hlimQ, hlimI, rfl, by simp, by omega, by omega⟩
        · intro x hx
          simp only [modS, writes, PtrBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with ⟨_, rfl | rfl | rfl, hEq⟩
          · injection hEq with hEq; subst hEq; exact hdisjQ bq rfl
          · injection hEq with hEq; subst hEq; exact hdisjP bp rfl
          · injection hEq with hEq; subst hEq; exact hdisjI bi rfl
    obtain ⟨bDst, oDst, hpreSt, hdisjMod⟩ := hPreAndDisj
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_outbound_queue_remove"
        [.ptr bq (Int64.ofInt (oq : Int)), prev, .ptr bi (Int64.ofInt (oi : Int))] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_outbound_queue_remove"
        (.fnPtr .void [.ptr queueTy, .ptr itemTy, .ptr itemTy] false)
        [(.ptr bq (Int64.ofInt (oq : Int)), .void), (prev, .void), (.ptr bi (Int64.ofInt (oi : Int)), .void)] []
        .returnVal versionEnv [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr queueTy, .ptr itemTy, .ptr itemTy] false
        [(.ptr bq (Int64.ofInt (oq : Int)), .void), (prev, .void), (.ptr bi (Int64.ofInt (oi : Int)), .void)] =
        some [.ptr bq (Int64.ofInt (oq : Int)), prev, .ptr bi (Int64.ofInt (oi : Int))] := by
      have hc1 : castVal m (.ptr queueTy) (.ptr bq (Int64.ofInt (oq : Int))) = some (.ptr bq (Int64.ofInt (oq : Int))) := rfl
      have hc2 := castVal_ptr_of_valHasCTy m hPrevTy
      have hc3 : castVal m (.ptr itemTy) (.ptr bi (Int64.ofInt (oi : Int))) = some (.ptr bi (Int64.ofInt (oi : Int))) := rfl
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, hc1, hc2, hc3]
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_outbound_queue_remove"
        (removeSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => remove_body queue_ty_field_head queue_ty_field_tail queue_ty_field_n
          item_field_qnext (n := i)) n
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsToRW linked.tags bDst oDst (.ptr itemTy) qn ∗
          PointsToRW linked.tags bq (oq + 8) (.ptr itemTy)
            (if tailV == .ptr bi (Int64.ofInt (oi : Int)) then prev else tailV) ∗
          PointsToRW linked.tags bq (oq + 16) sizeTd
            (.int .u64 (BitVec.ofInt 64 ((nVal.toNat : Int) + ((BitVec.ofInt 64 (-1#32 : BitVec 32).toInt).toNat : Int)))) ∗
          PointsToRW linked.tags bi (oi + 144) (.ptr itemTy) .null)
          (frameHalfPCM m modS) ∧ rv = .void) := by
      intro n
      refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      exact ⟨hsQ, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun p hp => by simp [outboundItemTU_fn_nghttp2_outbound_queue_remove] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hfeQn : FieldEq linked.tags m' (.ptr bi (Int64.ofInt (oi : Int))) "nghttp2_outbound_item" "qnext" .null := by
      unfold FieldEq readField?; rw [item_field_qnext]; simp only [bind, Option.bind, hoiInt]
      have h : Int64.ofInt ((oi : Int) + (144 : Nat)) = Int64.ofInt ((oi + 144 : Nat) : Int) := by push_cast; rfl
      rw [h]; exact PCMSt.readVal_rw (hsQ.drop_left.drop_left.drop_left.conseq (psep_emp_right _).mpr)
    have hfiN' : FieldInit linked.tags m' (.ptr bq (Int64.ofInt (oq : Int))) "nghttp2_outbound_queue" "n" := by
      unfold FieldInit readField?; rw [queue_field_n]; simp only [bind, Option.bind, hoqInt]
      have h : Int64.ofInt ((oq : Int) + (16 : Nat)) = Int64.ofInt ((oq + 16 : Nat) : Int) := by push_cast; rfl
      rw [h, PCMSt.readVal_rw hsQ.drop_left.drop_left]; rfl
    exact ⟨fun h => absurd h (by decide), rfl, ⟨hfeQn, hfiN'⟩, hfr,
      globalsKept_of_framePreserved_allowed kept hdisjMod hfr⟩

end Nghttp2.Proof.OutboundItem
