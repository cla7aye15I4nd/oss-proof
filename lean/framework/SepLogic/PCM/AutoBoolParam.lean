import SepLogic.PCM.AutoStepExt

/-!
# Entering Functions with `_Bool` Parameters (`SepLogic.PCM.AutoBoolParam`)

`PCMBodyValid.enter` needs every parameter to have a scalar kind; `_Bool` has none
(`scalarKind? .bool = none`). At a call the semantics converts each argument to its parameter
type (`coerceCallArgs`, `castVal`): the conversion to `_Bool` yields the byte `.int .u8 c` with
`c` equal to 0 or 1 (`castVal_bool`). `pushCallParams` then allocates a one-byte stack block
for the parameter and stores that byte (`writeVal` at `_Bool` writes the same byte as at `u8`,
`writeVal_bool_eq`). `PCMBodyValid` states such a function as it is: nothing in it is
restricted to scalar parameters.

`PCMBodyValid.enterB` enters a body whose parameters are scalars or `_Bool`s. A scalar parameter
is owned as `pcm_enter` owns it (`StackSlot tags b p.ty v`); a `_Bool` parameter is owned as
its byte, in the form the `_Bool` rules of `AutoStepExt.lean` read and write:
`StackSlot tags b (.int .u8) (.int .u8 c)` with `c.toNat ≤ 1` (`ParamSlotsB`, `ParamsCanonB`).
The environment keeps the declared type of the parameter.

`pcm_enter_ext` is `pcm_enter` for such functions: it calls `pcm_enter` when no parameter is a
`_Bool`, and otherwise applies `PCMBodyValid.enter_explicitB` and introduces the same names
(`_g`, `_F`, `_hpreOS`, `_hSt`, `hk`, the arguments `_a`, the blocks `_b`). A `_Bool` argument
becomes `.int .u8 _bv` with the hypothesis `_hbool : _bv.toNat ≤ 1`.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

section BoolParam
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-- Is `ty` (up to qualifiers and typedefs) `_Bool`? -/
def isBoolTy (ty : CTy) : Bool :=
  match ty.unqual with
  | .bool => true
  | _ => false

theorem isBoolTy_iff {ty : CTy} : isBoolTy ty = true ↔ ty.unqual = .bool := by
  unfold isBoolTy
  split <;> simp_all

/-- The type a parameter's slot is owned at: its byte for a `_Bool`, its own type otherwise. -/
def paramSlotTy (ty : CTy) : CTy := if isBoolTy ty then .int .u8 else ty

/-- The argument of a parameter of type `ty` after conversion: a byte 0 or 1 for a `_Bool`,
a canonical value of the scalar kind otherwise. -/
def ParamCanonB (ty : CTy) (v : Val) : Prop :=
  if isBoolTy ty then ∃ c : BitVec 8, v = .int .u8 c ∧ c.toNat ≤ 1
  else ∃ sk, scalarKind? ty = some sk ∧ Canon sk v

/-- `ParamCanonB` for every parameter. -/
def ParamsCanonB : List (Param × Val) → Prop
  | [] => True
  | (p, v) :: rest => ParamCanonB p.ty v ∧ ParamsCanonB rest

/-- The stack slots of the parameters, a `_Bool` owned as its byte. -/
def ParamSlotsB (tags : TypeEnv) : List (Param × Val) → List BlockId → PProp
  | [], [] => pemp
  | (p, v) :: rest, b :: bs => StackSlot tags b (paramSlotTy p.ty) v ∗ ParamSlotsB tags rest bs
  | _, _ => ⌜False⌝

/-- A parameter type `enterB` accepts: a scalar or a `_Bool`. -/
def paramOKB (ty : CTy) : Bool := isBoolTy ty || (scalarKind? ty).isSome

/-- Decidable check that every parameter in `ps` is a scalar or a `_Bool`. -/
def paramsAllOKB (ps : List Param) : Bool := ps.all fun p => paramOKB p.ty

/-- Does some parameter have type `_Bool`? -/
def paramsAnyBool (ps : List Param) : Bool := ps.any fun p => isBoolTy p.ty

theorem paramsAllOKB_spec {ps : List Param} (h : paramsAllOKB ps = true) :
    ∀ p ∈ ps, paramOKB p.ty = true := by
  intro p hp
  unfold paramsAllOKB at h
  rw [List.all_eq_true] at h
  exact h p hp

theorem sizeofTy_bool_one {tags : TypeEnv} {ty : CTy} (hu : ty.unqual = .bool) :
    sizeofTy tags ty = 1 := by
  rw [sizeofTy_bool_eq hu]; unfold sizeofTy sizeofAux; rfl

theorem alignofTy_bool_one {tags : TypeEnv} {ty : CTy} (hu : ty.unqual = .bool) :
    alignofTy tags ty = 1 := by
  rw [alignofTy_bool_eq hu]; unfold alignofTy alignofAux; rfl

theorem paramCanonB_size {tags : TypeEnv} {ty : CTy} {v : Val} (h : ParamCanonB ty v) :
    max 1 (sizeofTy tags ty) < ptrDiffLimit := by
  unfold ParamCanonB at h
  split at h
  · rename_i hb
    rw [sizeofTy_bool_one (isBoolTy_iff.mp hb), ptrDiffLimit_val]; decide
  · obtain ⟨sk, hsk, _⟩ := h
    have hs1 := sizeofTy_scalar tags hsk
    have hle : sk.bytes ≤ 8 := by
      cases sk with
      | int k => cases k <;> decide
      | ptr => decide
      | fn => decide
    have hp : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
    omega

/-- Push one scalar or `_Bool` parameter `(p, v)`: its slot is owned at `paramSlotTy p.ty`. -/
theorem pushCallParams_step_B {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {p : Param} {v : Val} {P : PProp} {F : Heaplet}
    (hs : PCMSt m P F)
    (hok : ParamCanonB p.ty v) :
    let sz := max 1 (sizeofTy tags p.ty)
    let al := max 1 (alignofTy tags p.ty)
    have hsz : sz < ptrDiffLimit := paramCanonB_size hok
    have hal : 0 < al := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
    (∀ hba : (base idx).toNat % al = 0,
      let res := m.alloc sz al .rw .stack (base idx) (fun _ => .undef) hsz hal hba
      ∃ m2, Sem.writeVal res.2 res.1 0 p.ty.stripConst v = some m2 ∧
        PCMSt m2 (StackSlot tags res.1 (paramSlotTy p.ty) v ∗ P) F) := by
  intro sz al hsz hal hba res
  by_cases hb : isBoolTy p.ty = true
  · have hok' := hok
    unfold ParamCanonB at hok'
    simp only [hb, ↓reduceIte] at hok'
    obtain ⟨c, rfl, hc⟩ := hok'
    have hu := isBoolTy_iff.mp hb
    have hslot : paramSlotTy p.ty = .int .u8 := by simp [paramSlotTy, hb]
    rw [hslot]
    have halPos : 0 < alignofTy tags p.ty := by rw [alignofTy_bool_one hu]; decide
    have hsU : PCMSt res.2 (StackSlotUninit tags res.1 p.ty ∗ P) F :=
      PCMSt.alloc_stackSlotUninit hs hsz hal hba halPos
    have hU : StackSlotUninit tags res.1 p.ty = StackSlotUninit tags res.1 (.int .u8) := by
      unfold StackSlotUninit; rw [sizeofTy_bool_eq hu, alignofTy_bool_eq hu]
    rw [hU] at hsU
    obtain ⟨m2, hwr, hs2⟩ :=
      PCMSt.write_stackSlotUninit (lty := .int .u8) hsU rfl rfl (encodeTyped?_int .u8 c)
    have huS : p.ty.stripConst.unqual = .bool := by rw [stripConst_unqual]; exact hu
    refine ⟨m2, ?_, hs2⟩
    rw [writeVal_bool_eq huS (isConst_stripConst p.ty) hc (by decide)]; exact hwr
  · have hok' := hok
    unfold ParamCanonB at hok'
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok'
    obtain ⟨sk, hsk, hcan⟩ := hok'
    have hslot : paramSlotTy p.ty = p.ty := by simp [paramSlotTy, hb]
    rw [hslot]
    exact pushCallParams_step_scalar (tags := tags) (base := base) (idx := idx) hs hsk hcan hba

/-- `pushCallParams` succeeds on scalar and `_Bool` parameters and yields `ParamSlotsB`. -/
theorem pushCallParams_pcmB {tags : TypeEnv} :
    ∀ {pvs : List (Param × Val)} {idx : Nat} {env0 : Env} {blks0 : List BlockId}
      {m : Mem} {P : PProp} {F : Heaplet},
      ParamsCanonB pvs →
      PCMSt m P F →
      (∃ callEnv callBlks m1,
        pushCallParams tags m (fun _ => 0) idx pvs env0 blks0 = some (callEnv, callBlks, m1)) ∧
      ∀ base callEnv callBlks m1,
        pushCallParams tags m base idx pvs env0 blks0 = some (callEnv, callBlks, m1) →
        ∃ newBlks,
          callEnv = (pvs.zip newBlks).reverse.map (fun ((p, _), b) => (p.name, b, p.ty)) ++ env0 ∧
          callBlks = newBlks.reverse ++ blks0 ∧
          PCMSt m1 (ParamSlotsB tags pvs newBlks ∗ P) F
  | [], idx, env0, blks0, m, P, F, _, hs => by
    refine ⟨⟨env0, blks0, m, rfl⟩, fun base callEnv callBlks m1 hpush => ?_⟩
    simp only [pushCallParams, Option.some.injEq, Prod.mk.injEq] at hpush
    obtain ⟨rfl, rfl, rfl⟩ := hpush
    exact ⟨[], rfl, rfl, hs.conseq (psep_emp_left P).mpr⟩
  | (p, v) :: rest, idx, env0, blks0, m, P, F, ⟨hok, hrest⟩, hs => by
    have hsz : max 1 (sizeofTy tags p.ty) < ptrDiffLimit := paramCanonB_size hok
    have hal : 0 < max 1 (alignofTy tags p.ty) :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
    have hba0 : (0 : UInt64).toNat % max 1 (alignofTy tags p.ty) = 0 := Nat.zero_mod _
    constructor
    · obtain ⟨m2, hwr, hs2⟩ := pushCallParams_step_B (tags := tags) (base := fun _ => 0)
        (idx := idx) hs hok hba0
      obtain ⟨⟨cEnv, cBlks, mEnd, hTail⟩, _⟩ :=
        pushCallParams_pcmB (tags := tags) (idx := idx + 1)
          (env0 := (p.name, (m.alloc _ _ .rw .stack 0 (fun _ => .undef) hsz hal hba0).1, p.ty) :: env0)
          (blks0 := (m.alloc _ _ .rw .stack 0 (fun _ => .undef) hsz hal hba0).1 :: blks0) hrest hs2
      refine ⟨cEnv, cBlks, mEnd, ?_⟩
      simp only [pushCallParams, hsz, ↓reduceDIte, hal, hba0]
      rw [hwr]; exact hTail
    · intro base callEnv callBlks m1 hpush
      simp only [pushCallParams, hsz, ↓reduceDIte, hal] at hpush
      split at hpush
      · next hba =>
        obtain ⟨m2, hwr, hs2⟩ := pushCallParams_step_B (tags := tags) (base := base)
          (idx := idx) hs hok hba
        rw [hwr] at hpush
        simp only [Option.bind_some] at hpush
        obtain ⟨_, hRec⟩ := pushCallParams_pcmB (tags := tags) (idx := idx + 1)
          (env0 := (p.name, (m.alloc _ _ .rw .stack (base idx) (fun _ => .undef) hsz hal hba).1, p.ty) :: env0)
          (blks0 := (m.alloc _ _ .rw .stack (base idx) (fun _ => .undef) hsz hal hba).1 :: blks0)
          hrest hs2
        obtain ⟨restBlks, hEnvEq, hBlksEq, hsEnd⟩ := hRec base callEnv callBlks m1 hpush
        let b0 := (m.alloc _ _ .rw .stack (base idx) (fun _ => .undef) hsz hal hba).1
        refine ⟨b0 :: restBlks, ?_, ?_, ?_⟩
        · rw [hEnvEq]
          dsimp only [b0]
          simp [List.zip_cons_cons, List.reverse_cons, List.map_append, List.append_assoc]
        · rw [hBlksEq]
          dsimp only [b0]
          simp [List.reverse_cons, List.append_assoc]
        · exact hsEnd.conseq (by
            calc ParamSlotsB tags rest restBlks ∗ (StackSlot tags b0 (paramSlotTy p.ty) v ∗ P)
                ⊢ StackSlot tags b0 (paramSlotTy p.ty) v ∗ (ParamSlotsB tags rest restBlks ∗ P) :=
                    (psep_left_comm _ _ _).mp
              _ ⊢ (StackSlot tags b0 (paramSlotTy p.ty) v ∗ ParamSlotsB tags rest restBlks) ∗ P :=
                    (psep_assoc _ _ _).mpr)
      · cases hpush

/-- `ParamSlotsB` has one block per parameter. -/
theorem PCMSt.paramSlotsB_length {m : Mem} {tags : TypeEnv} {pvs : List (Param × Val)}
    {bs : List BlockId} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (ParamSlotsB tags pvs bs ∗ R) F) :
    bs.length = pvs.length := by
  induction bs generalizing pvs R with
  | nil =>
    cases pvs with
    | nil => rfl
    | cons _ _ => exact False.elim (hs.elim_pure_left).1
  | cons b rest ih =>
    cases pvs with
    | nil => exact False.elim (hs.elim_pure_left).1
    | cons pv pvs' =>
      have hs1 : PCMSt m (ParamSlotsB tags pvs' rest ∗
          (StackSlot tags b (paramSlotTy pv.1.ty) pv.2 ∗ R)) F :=
        hs.conseq (by
          calc (StackSlot tags b (paramSlotTy pv.1.ty) pv.2 ∗ ParamSlotsB tags pvs' rest) ∗ R
              ⊢ StackSlot tags b (paramSlotTy pv.1.ty) pv.2 ∗ (ParamSlotsB tags pvs' rest ∗ R) :=
                  (psep_assoc _ _ _).mp
            _ ⊢ ParamSlotsB tags pvs' rest ∗ (StackSlot tags b (paramSlotTy pv.1.ty) pv.2 ∗ R) :=
                  (psep_left_comm _ _ _).mp)
      simp [ih hs1]

/-- The converted argument of a parameter of a scalar or `_Bool` type satisfies `ParamCanonB`. -/
theorem castVal_paramCanonB {m : Mem} {ty : CTy} {v cv : Val} (hok : paramOKB ty = true)
    (hc : castVal m ty v = some cv) : ParamCanonB ty cv := by
  unfold ParamCanonB
  by_cases hb : isBoolTy ty = true
  · simp only [hb, ↓reduceIte]; exact castVal_bool (isBoolTy_iff.mp hb) hc
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    unfold paramOKB at hok
    rw [Bool.eq_false_iff.mpr hb, Bool.false_or] at hok
    cases hsk : scalarKind? ty with
    | none => rw [hsk] at hok; cases hok
    | some sk => exact ⟨sk, rfl, castVal_canon hsk hc⟩

/-- `coerceCallArgs` for fixed-arity scalar or `_Bool` parameters yields `ParamsCanonB`. -/
theorem coerceCallArgs_paramsCanonB {m : Mem} :
    ∀ {ps : List Param} {argVals : List (Val × CTy)} {args : List Val},
      (∀ p ∈ ps, paramOKB p.ty = true) →
      coerceCallArgs m (ps.map (·.ty)) false argVals = some args →
      args.length = ps.length ∧ ParamsCanonB (ps.zip args)
  | [], [], [], _, _ => ⟨rfl, trivial⟩
  | [], [], _ :: _, _, h => by simp [coerceCallArgs] at h
  | [], _ :: _, _, _, h => by unfold coerceCallArgs at h; simp [guard, failure] at h
  | _ :: _, [], _, _, h => by unfold coerceCallArgs at h; simp [guard, failure] at h
  | p :: ps, (v, _) :: avs, args, hall, h => by
    unfold coerceCallArgs at h
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.length_cons,
      List.length_map, BEq.beq, decide_eq_true_eq, Nat.succ.injEq] at h
    by_cases hlen : avs.length = ps.length
    · simp only [hlen, guard_true, List.zip_cons_cons,
        List.mapM_cons, bind, Option.bind] at h
      cases hc : castVal m p.ty v with
      | none => rw [hc] at h; cases h
      | some cv =>
        rw [hc] at h
        cases hm : List.mapM (fun x => castVal m x.1 x.2.1) ((ps.map (·.ty)).zip avs) with
        | none => rw [hm] at h; cases h
        | some restArgs =>
          rw [hm] at h
          injection h with hEq
          subst hEq
          have hcan : ParamCanonB p.ty cv :=
            castVal_paramCanonB (hall p (List.mem_cons_self ..)) hc
          have hrest : coerceCallArgs m (ps.map (·.ty)) false avs = some restArgs := by
            unfold coerceCallArgs
            simp [hlen, hm]
          obtain ⟨hlenR, hpc⟩ := coerceCallArgs_paramsCanonB
            (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hrest
          exact ⟨by simp [hlenR], ⟨hcan, hpc⟩⟩
    · simp [guard, failure, hlen] at h

/-- Enter `PCMBodyValid` for a non-variadic function whose parameters are scalars or `_Bool`s:
`pushCallParams` succeeds, and the body runs with the parameters owned as `ParamSlotsB`. -/
theorem PCMBodyValid.enterB {n : Nat} {f : String} {fn : FnDef} {S : PCMFnSpec}
    (hpt : S.paramTys = fn.params.map (·.ty))
    (hva : S.variadic = false)
    (hret : S.retTy = fn.retTy)
    (hok : ∀ p ∈ fn.params, paramOKB p.ty = true)
    (hbody : ∀ (args : List Val) (g : S.ghost) (F : Heaplet) (m1 : Mem) (os : OSState)
      (env : Env) (blks newBlks : List BlockId) (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont)
      (Φ : Val → Mem → OSState → Prop),
      args.length = fn.params.length →
      ParamsCanonB (fn.params.zip args) →
      S.preOS g args os →
      PCMSt m1 (ParamSlotsB prog.tags (fn.params.zip args) newBlks ∗ S.pre g args) F →
      (∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' →
        WP prog cfg ext n
          (.running (.expr (.ret (.rval rv fn.retTy) fs) ctx []) env blks m' os' k) Φ) →
      WP prog cfg ext n
        (.running (.stmt fn.body)
          ((fn.params.zip args |>.zip newBlks).reverse.map (fun ((p, _), b) => (p.name, b, p.ty)) ++
            (prog.fnStatics f ++ prog.globalEnv))
          newBlks.reverse m1 os
          (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ) :
    PCMBodyValid prog cfg ext n f fn S := by
  intro args argVals g F m os env blks fs ctx k Φ hco hpre hpreOS hk
  rw [hpt, hva] at hco
  obtain ⟨hlen, hpc⟩ := coerceCallArgs_paramsCanonB hok hco
  have htake : args.take fn.params.length = args := List.take_of_length_le (Nat.le_of_eq hlen)
  rw [htake]
  obtain ⟨hwit, hpush⟩ := pushCallParams_pcmB (tags := prog.tags) (idx := 0)
    (env0 := prog.fnStatics f ++ prog.globalEnv) (blks0 := []) hpc hpre
  refine ⟨hwit, fun base callEnv callBlks m1 hp => ?_⟩
  obtain ⟨newBlks, rfl, rfl, hs1⟩ := hpush base callEnv callBlks m1 hp
  rw [List.append_nil]
  rw [hret] at hk
  exact hbody args g F m1 os env blks newBlks fs ctx k Φ hlen hpc hpreOS hs1 hk

/-- `PCMBodyValid.enterB` on explicit `ps`, `retTy`, `body` and unfolded `pre`/`post`/`preOS`/
`postOS` (all checked by `rfl`), as `PCMBodyValid.enter_explicit` is to `PCMBodyValid.enter`. -/
theorem PCMBodyValid.enter_explicitB {n : Nat} {f : String} {fn : FnDef} {S : PCMFnSpec}
    (ps : List Param) (retTy : CTy) (body : CStmt)
    (preE : S.ghost → List Val → PProp)
    (postE : S.ghost → List Val → Val → PProp)
    (preOSE : S.ghost → List Val → OSState → Prop)
    (postOSE : S.ghost → List Val → OSState → Val → OSState → Prop)
    (hps : fn.params = ps)
    (hretFn : fn.retTy = retTy)
    (hbd : fn.body = body)
    (hpt : S.paramTys = ps.map (·.ty))
    (hva : S.variadic = false)
    (hret : S.retTy = retTy)
    (hpreEq : S.pre = preE)
    (hpostEq : S.post = postE)
    (hpreOSEq : S.preOS = preOSE)
    (hpostOSEq : S.postOS = postOSE)
    (hok : paramsAllOKB ps = true)
    (hbody : ∀ (args : List Val) (g : S.ghost) (F : Heaplet) (m1 : Mem) (os : OSState)
      (env : Env) (blks newBlks : List BlockId) (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont)
      (Φ : Val → Mem → OSState → Prop),
      args.length = ps.length →
      ParamsCanonB (ps.zip args) →
      preOSE g args os →
      PCMSt m1 (ParamSlotsB prog.tags (ps.zip args) newBlks ∗ preE g args) F →
      (∀ rv m' os', PCMSt m' (postE g args rv) F → postOSE g args os rv os' →
        WP prog cfg ext n
          (.running (.expr (.ret (.rval rv retTy) fs) ctx []) env blks m' os' k) Φ) →
      WP prog cfg ext n
        (.running (.stmt body)
          ((ps.zip args |>.zip newBlks).reverse.map (fun ((p, _), b) => (p.name, b, p.ty)) ++
            (prog.fnStatics f ++ prog.globalEnv))
          newBlks.reverse m1 os
          (.callFrame env blks retTy body fs ctx k)) Φ) :
    PCMBodyValid prog cfg ext n f fn S := by
  refine PCMBodyValid.enterB (hps ▸ hpt) hva (hretFn ▸ hret)
    (hps ▸ paramsAllOKB_spec hok) ?_
  rw [hps, hretFn, hbd, hpreEq, hpostEq, hpreOSEq, hpostOSEq]
  exact hbody

end BoolParam

/-! ## Tactic -/

private partial def whnfParamListB (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  match e with
  | .app (.app (.app (.const ``List.cons lvls) ty) hd) tl =>
    let hd' ← Lean.Meta.whnf hd
    let tl' ← whnfParamListB tl
    return .app (.app (.app (.const ``List.cons lvls) ty) hd') tl'
  | _ => return e

/-- Apply `PCMBodyValid.enter_explicitB` with `fn.params`, `fn.retTy`, `fn.body` and
`S.pre`/`S.post`/`S.preOS`/`S.postOS` reduced to constructor/lambda head form: printed and read
back, or as they are where the printed form does not read back (as
`pcm_apply_enter_explicit`). -/
elab "pcm_apply_enter_explicitB" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
  let args := target.getAppArgs
  if !target.isAppOf ``PCMBodyValid || args.size < 7 then
    throwError "pcm_apply_enter_explicitB: expected `PCMBodyValid prog cfg ext n f fn S`, got {target}"
  let fn := args[5]!
  let spec := args[6]!
  let ps ← whnfParamListB (Lean.mkApp (Lean.mkConst ``C99.FnDef.params) fn)
  let rt ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``C99.FnDef.retTy) fn)
  let bd ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``C99.FnDef.body) fn)
  let preE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``PCMFnSpec.pre) spec)
  let postE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``PCMFnSpec.post) spec)
  let preOSE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``PCMFnSpec.preOS) spec)
  let postOSE ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``PCMFnSpec.postOS) spec)
  let psStx ← Lean.PrettyPrinter.delab ps
  let rtStx ← Lean.PrettyPrinter.delab rt
  let bdStx ← Lean.PrettyPrinter.delab bd
  let preStx ← Lean.PrettyPrinter.delab preE
  let postStx ← Lean.PrettyPrinter.delab postE
  let preOSStx ← Lean.PrettyPrinter.delab preOSE
  let postOSStx ← Lean.PrettyPrinter.delab postOSE
  if (← printedReadsBack preStx preE) && (← printedReadsBack postStx postE) then
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      refine SepLogic.PCM.PCMBodyValid.enter_explicitB ($psStx) ($rtStx) ($bdStx)
        ($preStx) ($postStx) ($preOSStx) ($postOSStx)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_))
  else
    let psStx ← Lean.Elab.Term.exprToSyntax ps
    let rtStx ← Lean.Elab.Term.exprToSyntax rt
    let bdStx ← Lean.Elab.Term.exprToSyntax bd
    let preStx ← Lean.Elab.Term.exprToSyntax preE
    let postStx ← Lean.Elab.Term.exprToSyntax postE
    let preOSStx ← Lean.Elab.Term.exprToSyntax preOSE
    let postOSStx ← Lean.Elab.Term.exprToSyntax postOSE
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      refine SepLogic.PCM.PCMBodyValid.enter_explicitB ($psStx) ($rtStx) ($bdStx)
        ($preStx) ($postStx) ($preOSStx) ($postOSStx)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_))

set_option hygiene false in
/-- `pcm_enter` for a function with at least one `_Bool` parameter: the arguments and blocks
become concrete lists, `ParamSlotsB` becomes one `StackSlot` per parameter (a `_Bool` at
`.int .u8`), and `ParamsCanonB` gives `.int k _bv` / `Canon .ptr _a` for a scalar and
`.int .u8 _bv` with `_hbool : _bv.toNat ≤ 1` for a `_Bool`. -/
macro "pcm_enter_bool" : tactic => `(tactic| (
  pcm_apply_enter_explicitB
  intro _args _g _F _m _os _env _blks _newBlks _fs _ctx _k _Φ _hlen _hpc _hpreOS _hSt hk
  try dsimp only [List.length_cons, List.length_nil] at _hlen
  repeat (have _h := list_eq_cons_of_len_succ _hlen; clear _hlen; rcases _h with ⟨_a, _args, rfl, _hlen⟩)
  have _h0 := list_eq_nil_of_len_zero _hlen; clear _hlen; subst _h0
  have _hblen := PCMSt.paramSlotsB_length _hSt
  try simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at _hblen
  repeat (have _h := list_eq_cons_of_len_succ _hblen; clear _hblen; rcases _h with ⟨_b, _newBlks, rfl, _hblen⟩)
  have _h0 := list_eq_nil_of_len_zero _hblen; clear _hblen; subst _h0
  try simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc, List.cons_append, List.map_cons, List.map_nil,
    ParamSlotsB, ParamsCanonB] at _hpc _hSt ⊢
  try simp (config := { decide := true }) only [ParamCanonB, paramSlotTy, ↓reduceIte] at _hpc _hSt
  repeat (first
    | (rcases _hpc with ⟨⟨_bv, rfl, _hbool⟩, _hpc⟩)
    | (rcases _hpc with ⟨⟨_sk, _hsk, _hcan⟩, _hpc⟩
       try simp only [scalarKind?, CTy.unqual] at _hsk
       injection _hsk with _hskEq; subst _hskEq
       first | (obtain ⟨_bv, rfl⟩ := canon_int_eq _hcan) | skip)
    | clear _hpc)
  try dsimp only at _hSt hk _hpreOS
))

/-- Enter `PCMBodyValid` for a non-variadic function whose parameters are scalars or `_Bool`s:
`pcm_enter` when no parameter is a `_Bool`, `pcm_enter_bool` otherwise. -/
elab "pcm_enter_ext" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let target := (← Lean.instantiateMVars (← goal.getType)).consumeMData
  let args := target.getAppArgs
  if !target.isAppOf ``PCMBodyValid || args.size < 7 then
    throwError "pcm_enter_ext: expected `PCMBodyValid prog cfg ext n f fn S`, got {target}"
  let anyB ← Lean.Meta.whnfD (Lean.mkApp (Lean.mkConst ``paramsAnyBool)
    (Lean.mkApp (Lean.mkConst ``C99.FnDef.params) args[5]!))
  if anyB.isConstOf ``Bool.true then
    Lean.Elab.Tactic.evalTactic (← `(tactic| pcm_enter_bool))
  else
    Lean.Elab.Tactic.evalTactic (← `(tactic| pcm_enter))

end SepLogic.PCM
