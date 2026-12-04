import C99.Spec
import SepLogic.Spec

/-!
# Adequacy of Separation Logic (`SepLogic.Adequacy`)

Bridges step-indexed separation-logic function and table validity (`C99.Logic.FnValid`,
`C99.Logic.TableValid`) to the trusted operational specification vocabulary of `C99.Sem` and
`C99.Spec`:

- `C99.Sem.Safe`: no execution from the public call state reaches `.ub`.
- Postcondition & heaplet frame preservation: every terminating trace
  `Star (Step prog cfg ext) s0 (.returned ret m' os')` returns a value and memory satisfying
  `S.post` together with `Holds m' h' F` (leaving every block in `F` untouched).
- `C99.Spec.FramePreserved`: choosing `F := frameOutside m allowed` preserves all pre-existing
  blocks outside `allowed`; combined with the operational stack/allocation invariant, every
  newly created block outside `allowed` is a read-only global (e.g. a string literal).
- `OSState` preservation: any reflexive-transitive relation preserved by external calls holds
  between initial and final OS states (e.g. `os'.errnoBlk = os.errnoBlk` or `os' = os`).

The postcondition and frame extraction attaches a fresh observer continuation frame and uses
`withObserver`; no axioms beyond standard Lean (`propext`, `Classical.choice`, `Quot.sound`)
are used, and `SafeN` / `FnValid` are unchanged.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Spec C99.Proof

/-! ## 1. Caller Frame Heaplet (`frameOutside`) and `FramePreserved` -/

/-- Partial memory holding every pre-existing block of `m` outside `allowed`. -/
noncomputable def frameOutside (m : Mem) (allowed : BlockSet) : PMem :=
  fun b => by classical exact if allowed b then none else m.blocks b

theorem frameOutside_of_allowed {m : Mem} {allowed : BlockSet} {b : BlockId}
    (ha : allowed b) : frameOutside m allowed b = none := by
  classical simp [frameOutside, ha]

theorem frameOutside_of_not_allowed {m : Mem} {allowed : BlockSet} {b : BlockId}
    (hna : ¬ allowed b) : frameOutside m allowed b = m.blocks b := by
  classical simp [frameOutside, hna]

/-- Any owned sub-heaplet `h` whose blocks are live in `m` and lie inside `allowed`
combines with `frameOutside m allowed` to satisfy `Holds`. -/
theorem holds_frameOutside {m : Mem} {h : PMem} {allowed : BlockSet}
    (hdom : ∀ b blk, h b = some blk → m.blocks b = some blk ∧ allowed b) :
    Holds m h (frameOutside m allowed) := by
  refine ⟨?_, ?_⟩
  · intro b
    cases hb : h b with
    | none => exact .inl rfl
    | some blk => exact .inr (frameOutside_of_allowed (hdom b blk hb).2)
  · intro b blk hmem
    rcases hmem with hh | hF
    · exact (hdom b blk hh).1
    · by_cases ha : allowed b
      · rw [frameOutside_of_allowed ha] at hF; cases hF
      · rw [frameOutside_of_not_allowed ha] at hF; exact hF

/-- A persistent global heaplet `G` whose blocks are live in `m` and outside `allowed`
is contained in `frameOutside m allowed`. -/
theorem sub_frameOutside {m : Mem} {G : PMem} {allowed : BlockSet}
    (hG : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ ¬ allowed b) :
    PMem.Sub G (frameOutside m allowed) := by
  intro b blk hb
  obtain ⟨hm, hna⟩ := hG b blk hb
  rw [frameOutside_of_not_allowed hna, hm]

/-- `Holds m' h' (frameOutside m allowed)` yields the first half of `C99.Spec.FramePreserved`:
every pre-existing block of `m` outside `allowed` is identical in `m'`. -/
theorem holds_frameOutside_preexisting {m m' : Mem} {h' : PMem} {allowed : BlockSet}
    (hH : Holds m' h' (frameOutside m allowed)) :
    ∀ b, (m.blocks b).isSome → ¬ allowed b → m'.blocks b = m.blocks b := by
  intro b hsome hna
  cases hb : m.blocks b with
  | none => simp [hb] at hsome
  | some blk =>
    have hF : frameOutside m allowed b = some blk := by
      rw [frameOutside_of_not_allowed hna, hb]
    exact hH.2 b blk (.inr hF)

/-- Combine `Holds m' h' (frameOutside m allowed)` with the new-block invariant to obtain
the full `C99.Spec.FramePreserved m m' allowed`. -/
theorem framePreserved_of_holds {m m' : Mem} {h' : PMem} {allowed : BlockSet}
    (hH : Holds m' h' (frameOutside m allowed))
    (hnew : ∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
      blk.kind = .global ∧ blk.perm = .ro) :
    FramePreserved m m' allowed :=
  ⟨holds_frameOutside_preexisting hH, hnew⟩

/-! ## 2. External Handler Combinators & Finite-Trace Support -/

/-- Restrict `ext` so only calls to symbols in `extSyms` follow `ext`; calls to any other
external symbol step to `.ub`. -/
def restrictExt (ext : ExtHandler) (extSyms : List String) : ExtHandler :=
  fun f args m os out => if f ∈ extSyms then ext f args m os out else out = .ub

/-- Override external symbol `obs` with an observer that succeeds (returning `.void` without
modifying memory or OS state) iff `Q rv m os` holds on the single argument `[rv]`, and steps
to `.ub` otherwise. -/
def withObserver (ext : ExtHandler) (obs : String)
    (Q : Val → Mem → OSState → Prop) : ExtHandler :=
  fun f args m os out =>
    if f = obs then
      match args with
      | [rv] => (Q rv m os ∧ out = .ok .void m os) ∨ (¬ Q rv m os ∧ out = .ub)
      | _ => out = .ub
    else ext f args m os out

theorem withObserver_ne (ext : ExtHandler) (obs : String)
    (Q : Val → Mem → OSState → Prop) {f : String} (hne : f ≠ obs) :
    withObserver ext obs Q f = ext f := by
  funext args m os out
  simp [withObserver, hne]

theorem restrictExt_mem (ext : ExtHandler) (extSyms : List String)
    {f : String} (hmem : f ∈ extSyms) :
    restrictExt ext extSyms f = ext f := by
  funext args m os out
  simp [restrictExt, hmem]

private def maxStrLen : List String → Nat
  | [] => 0
  | s :: rest => max s.length (maxStrLen rest)

private theorem le_maxStrLen {s : String} {xs : List String} (h : s ∈ xs) :
    s.length ≤ maxStrLen xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

/-- Every finite list of symbol names omits some fresh symbol name. -/
theorem exists_fresh_sym (avoid : List String) : ∃ s : String, s ∉ avoid := by
  let s := String.ofList (List.replicate (maxStrLen avoid + 1) 'a')
  refine ⟨s, fun hmem => ?_⟩
  have hle := le_maxStrLen hmem
  have hlen : s.length = maxStrLen avoid + 1 := by simp [s]
  omega

/-- Every single `Step` queries `ext` at most at one external symbol. -/
theorem step_fin_ext_support {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s1 s2 : RunState} (hstep : Step prog cfg ext s1 s2) :
    ∃ syms : List String,
      ∀ ext' : ExtHandler, (∀ f, f ∈ syms → ext' f = ext f) → Step prog cfg ext' s1 s2 := by
  cases hstep with
  | call_ext hd hnfn hsig hco hext =>
    rename_i sym _ _ _ _ _ coerced _ _ _ _ m os out _
    cases out with
    | ub =>
      exact ⟨[sym], fun ext' h =>
        Step.call_ext (out := .ub) hd hnfn hsig hco (by rw [h sym (by simp)]; exact hext)⟩
    | ok rv m' os' =>
      exact ⟨[sym], fun ext' h =>
        Step.call_ext (out := .ok rv m' os') hd hnfn hsig hco (by rw [h sym (by simp)]; exact hext)⟩
  | det h => exact ⟨[], fun _ _ => .det h⟩
  | det_ub h => exact ⟨[], fun _ _ => .det_ub h⟩
  | readUndefInt hd v => exact ⟨[], fun _ _ => .readUndefInt hd v⟩
  | strLit hd hsz ha => exact ⟨[], fun _ _ => .strLit hd hsz ha⟩
  | localDecl hd hsz hal hba ha hwr => exact ⟨[], fun _ _ => .localDecl hd hsz hal hba ha hwr⟩
  | localDecl_ub hd hbad => exact ⟨[], fun _ _ => .localDecl_ub hd hbad⟩
  | call_internal hd hfn hco hp => exact ⟨[], fun _ _ => .call_internal hd hfn hco hp⟩
  | call_internal_ub hd hfn hbad => exact ⟨[], fun _ _ => .call_internal_ub hd hfn hbad⟩
  | call_ext_ub hd hnfn hbad => exact ⟨[], fun _ _ => .call_ext_ub hd hnfn hbad⟩

/-- Every finite execution trace queries `ext` at only finitely many external symbols. -/
theorem star_fin_ext_support {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 s1 : RunState} (hstar : Star (Step prog cfg ext) s0 s1) :
    ∃ syms : List String,
      ∀ ext' : ExtHandler, (∀ f, f ∈ syms → ext' f = ext f) → Star (Step prog cfg ext') s0 s1 := by
  induction hstar with
  | refl => exact ⟨[], fun _ _ => .refl _⟩
  | tail _ hstep ih =>
    obtain ⟨s1, h1⟩ := ih
    obtain ⟨s2, h2⟩ := step_fin_ext_support hstep
    exact ⟨s1 ++ s2, fun ext' h =>
      .tail (h1 ext' fun f hf => h f (List.mem_append_left _ hf))
            (h2 ext' fun f hf => h f (List.mem_append_right _ hf))⟩

/-- If `s0` is safe under `restrictExt ext extSyms`, then every execution from `s0` under `ext`
only invokes external symbols in `extSyms` and is also a valid trace under
`restrictExt ext extSyms`. -/
theorem star_restrict_of_safe {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {extSyms : List String} {s0 s' : RunState}
    (hsafe : Safe prog cfg (restrictExt ext extSyms) s0)
    (hstar : Star (Step prog cfg ext) s0 s') :
    Star (Step prog cfg (restrictExt ext extSyms)) s0 s' := by
  induction hstar with
  | refl => exact .refl _
  | tail _ hstep ih =>
    cases hstep with
    | det h => exact .tail ih (.det h)
    | det_ub h => exact .tail ih (.det_ub h)
    | readUndefInt hd v => exact .tail ih (.readUndefInt hd v)
    | strLit hd hsz ha => exact .tail ih (.strLit hd hsz ha)
    | localDecl hd hsz hal hba ha hwr => exact .tail ih (.localDecl hd hsz hal hba ha hwr)
    | localDecl_ub hd hbad => exact .tail ih (.localDecl_ub hd hbad)
    | call_internal hd hfn hco hp => exact .tail ih (.call_internal hd hfn hco hp)
    | call_internal_ub hd hfn hbad => exact .tail ih (.call_internal_ub hd hfn hbad)
    | call_ext_ub hd hnfn hbad => exact .tail ih (.call_ext_ub hd hnfn hbad)
    | call_ext hd hnfn hsig hco hext =>
      rename_i sym _ _ _ _ _ coerced _ _ _ _ m os out _
      by_cases hmem : sym ∈ extSyms
      · cases out with
        | ub =>
          exact .tail ih (Step.call_ext (out := .ub) hd hnfn hsig hco
            (by rw [restrictExt_mem ext extSyms hmem]; exact hext))
        | ok rv m' os' =>
          exact .tail ih (Step.call_ext (out := .ok rv m' os') hd hnfn hsig hco
            (by rw [restrictExt_mem ext extSyms hmem]; exact hext))
      · have hub : Step prog cfg (restrictExt ext extSyms) _ .ub :=
          Step.call_ext (out := .ub) hd hnfn hsig hco (by simp [restrictExt, hmem])
        exact False.elim (hsafe .ub (.tail ih hub) rfl)

theorem safe_of_safe_restrict {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {extSyms : List String} {s0 : RunState}
    (hsafe : Safe prog cfg (restrictExt ext extSyms) s0) :
    Safe prog cfg ext s0 :=
  fun s' hstar => hsafe s' (star_restrict_of_safe hsafe hstar)

private theorem list_lookup_none_of_not_mem_map_fst {α : Type} {l : List (String × α)} {s : String}
    (h : s ∉ l.map Prod.fst) : l.lookup s = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup]
    have hne : (s == hd.1) = false := beq_false_of_ne h.1
    simp [hne, ih h.2]

/-- Every program constructed by `progOfTUs` defines only finitely many functions. -/
theorem progOfTUs_fin_fns (tus : List TU) :
    ∃ defs : List String, ∀ s, s ∉ defs → (progOfTUs tus).fns s = none := by
  let items := (linkTUs tus).flatMap (·.items)
  let fnDefs := items.filterMap fun | .fnDef f => some (f.name, f) | _ => none
  exact ⟨fnDefs.map Prod.fst, fun s hs => list_lookup_none_of_not_mem_map_fst hs⟩

/-- Every program initialized by `initProg` defines only finitely many functions. -/
theorem initProg_fin_fns {tus : List TU} {gb sb strb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg tus gb sb strb eb = some (prog, gEnv, m0, os0)) :
    ∃ defs : List String, ∀ s, s ∉ defs → prog.fns s = none := by
  unfold initProg at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit <;> try contradiction
  simp only at hinit
  split at hinit <;> try contradiction
  simp only at hinit
  split at hinit <;> try contradiction
  simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
  rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
  exact progOfTUs_fin_fns tus

/-! ## 3. `callState`, Argument Coercion, and `stepDet` Classification -/

private theorem args_map_void_reverse (args : List Val) :
    match args.reverse with
    | [] => args = []
    | last :: revInit =>
        revInit.reverse.map (fun v => (v, CTy.void)) ++ [(last, CTy.void)] =
          args.map (fun v => (v, CTy.void)) := by
  split
  · rename_i hr; simpa using congrArg List.reverse hr
  · rename_i last revInit hr
    have hrev : args = revInit.reverse ++ [last] := by simpa using congrArg List.reverse hr
    rw [hrev, List.map_append, List.map_singleton]

/-- The first step of `C99.Spec.callState` is `.callFn` with `args.map (·, .void)`. -/
theorem stepDet_of_callState {prog : Prog} {cfg : PointerConfig} {gEnv : Env} {m : Mem}
    {os : OSState} {sym : String} {args : List Val} {s0 : RunState}
    {retTy : CTy} {paramTys : List CTy} {variadic : Bool}
    (hproto : prog.fnProtos sym = some (retTy, paramTys, variadic))
    (hcs : callState prog gEnv m os sym args = some s0) :
    stepDet prog cfg s0 = some (.callFn sym (.fnPtr retTy paramTys variadic)
      (args.map (·, .void)) [] .returnVal gEnv [] m os (.stop retTy)) := by
  unfold callState at hcs
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
  have hm := args_map_void_reverse args
  revert hcs hm
  cases args.reverse with
  | nil => intro hcs heq; cases hcs; subst heq; rfl
  | cons last revInit => intro hcs heq; cases hcs; rw [← heq]; cases last <;> rfl

/-- Construct a synthetic call state whose `stepDet` yields the requested `.callFn`. -/
def mkCallRunState (f : String) (fnTy : CTy) (argVals : List (Val × CTy))
    (fs : List ExprFrame) (ctx : ExprCtx) (env : Env) (blks : List BlockId)
    (m : Mem) (os : OSState) (k : Cont) : RunState :=
  match argVals.reverse with
  | [] =>
    .running (.expr (.ret (.rval (.fnPtr f) fnTy) (.callFnF [] :: fs)) ctx []) env blks m os k
  | (v, ty) :: revInit =>
    .running (.expr (.ret (.rval v ty) (.callArgF f fnTy revInit.reverse [] :: fs)) ctx []) env blks m os k

theorem stepDet_mkCallRunState (prog : Prog) (cfg : PointerConfig)
    (f : String) (fnTy : CTy) (argVals : List (Val × CTy))
    (fs : List ExprFrame) (ctx : ExprCtx) (env : Env) (blks : List BlockId)
    (m : Mem) (os : OSState) (k : Cont) :
    stepDet prog cfg (mkCallRunState f fnTy argVals fs ctx env blks m os k) =
      some (.callFn f fnTy argVals fs ctx env blks m os k) := by
  unfold mkCallRunState
  cases hr : argVals.reverse with
  | nil =>
    have hnil : argVals = [] := by simpa using congrArg List.reverse hr
    subst hnil; rfl
  | cons hd revInit =>
    rcases hd with ⟨v, ty⟩
    have hrev : revInit.reverse ++ [(v, ty)] = argVals := by
      have := congrArg List.reverse hr
      simpa using this.symm
    rw [← hrev]
    cases v <;> rfl

/-- `ValHasCTy` implies `castVal m ty v = some v` for scalar, pointer, enum, fnPtr, vaList,
and void parameter types. -/
theorem castVal_self_of_valHasCTy (m : Mem) {ty : CTy} {v : Val}
    (ht : match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (hv : ValHasCTy ty v) : castVal m ty v = some v := by
  unfold ValHasCTy at hv
  unfold castVal
  cases hu : ty.unqual <;> simp only [hu] at ht hv
  · subst hv; simp [CTy.isVoid, CTy.unqual]
  · rename_i k
    rcases hv with ⟨bv, rfl⟩
    simp only [CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte, CTy.intKind?, ofIntCast]
    cases hs : k.signed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbv : BitVec.ofInt k.bits (bv.toNat : Int) = bv := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt]
        have hmod : (bv.toNat : Int) % ((2 ^ k.bits : Nat) : Int) = (bv.toNat : Int) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr bv.isLt)
        rw [hmod]; rfl
      rw [hbv]
    · simp only [↓reduceIte, BitVec.ofInt_toInt]
  · rcases hv with rfl | ⟨b, off, rfl⟩ <;> simp [CTy.isVoid, CTy.unqual, CTy.intKind?]
  · rename_i tag isU
    cases isU with
    | false =>
      rcases hv with ⟨bv, rfl⟩
      simp only [CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte, CTy.intKind?, ofIntCast,
        IntKind.signed, BitVec.ofInt_toInt]
      rfl
    | true =>
      rcases hv with ⟨bv, rfl⟩
      simp only [CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte, CTy.intKind?, ofIntCast,
        IntKind.signed]
      have hbv : BitVec.ofInt IntKind.u32.bits (bv.toNat : Int) = bv := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt]
        have hmod : (bv.toNat : Int) % ((2 ^ IntKind.u32.bits : Nat) : Int) = (bv.toNat : Int) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr bv.isLt)
        rw [hmod]; rfl
      rw [hbv]; rfl
  · rcases hv with rfl | ⟨sym, rfl⟩ <;> simp [CTy.isVoid, CTy.unqual, CTy.intKind?]
  · subst hv; simp [CTy.isVoid, CTy.unqual, CTy.intKind?]

/-- Non-variadic `coerceCallArgs` is the identity on ABI well-typed arguments. -/
theorem coerceCallArgs_of_valHasCTy (m : Mem) {paramTys : List CTy} {args : List Val}
    (hlen : args.length = paramTys.length)
    (htys : ∀ ty ∈ paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (hvals : ∀ ty v, (ty, v) ∈ paramTys.zip args → ValHasCTy ty v) :
    coerceCallArgs m paramTys false (args.map (·, .void)) = some args := by
  unfold coerceCallArgs
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, hlen, beq_self_eq_true, guard_true,
    bind, Option.bind]
  induction paramTys generalizing args with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons pty rest ih =>
    cases args with
    | nil => simp at hlen
    | cons a arest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, bind, Option.bind, pure,
        Pure.pure]
      have h1 : castVal m pty a = some a :=
        castVal_self_of_valHasCTy m (htys pty (by simp)) (hvals pty a (by simp))
      rw [h1]
      have h2 := ih hlen (fun ty hty => htys ty (by simp [hty]))
        (fun ty v hv => hvals ty v (by simp [hv]))
      rw [h2]

theorem castVal_of_isVoid (m : Mem) {ty : CTy} (hv : ty.isVoid = true) (v : Val) :
    castVal m ty v = some .void := by
  unfold CTy.isVoid at hv
  unfold castVal
  cases hu : ty.unqual <;> simp [hu] at hv
  simp [CTy.isVoid, CTy.unqual]

/-! ### Single Inductive Classification of `stepDet prog cfg s = some d` -/

private inductive StepDetCase (prog : Prog) (cfg : PointerConfig) : RunState → DetStep → Prop where
  | allocStr {str fs ctx mods env blks m os k} :
      StepDetCase prog cfg
        (.running (.expr (.eval .rval (.strLit str) fs) ctx mods) env blks m os k)
        (.allocStr str fs ctx mods env blks m os k)
  | callFnF {sym fnTy fs ctx mods env blks m os k} :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval (.fnPtr sym) fnTy) (.callFnF [] :: fs)) ctx mods) env blks m os k)
        (.callFn sym fnTy [] fs ctx env blks m os k)
  | callArgF {sym fnTy done v ty fs ctx mods env blks m os k} :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval v ty) (.callArgF sym fnTy done [] :: fs)) ctx mods) env blks m os k)
        (.callFn sym fnTy (done ++ [(v, ty)]) fs ctx env blks m os k)
  | retDiscard {rv mods env blks m os k} :
      StepDetCase prog cfg
        (.running (.expr (.ret rv []) .discard mods) env blks m os k)
        (.next (.running (.stmt .nop) env blks m os k))
  | retReturnVoid {v ty mods env blks m os k}
      (hv : k.topRetTy.isVoid = true) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval v ty) []) .returnVal mods) env blks m os k)
        (.next (match unwindReturn m blks k with
          | some (re, rb, _, m', fs, rctx, rk) =>
              .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' os rk
          | none => .returned .void (m.freeStack blks) os))
  | retReturnVal {v ty mods env blks m os k cv}
      (hnv : k.topRetTy.isVoid = false) (hcv : castVal m k.topRetTy v = some cv) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval v ty) []) .returnVal mods) env blks m os k)
        (.next (match unwindReturn m blks k with
          | some (re, rb, _, m', fs, rctx, rk) =>
              .running (.expr (.ret (.rval cv k.topRetTy) fs) rctx []) re rb m' os rk
          | none => .returned cv (m.freeStack blks) os))
  | retReturnStruct {bs ty mods env blks m os k}
      (hag : match k.topRetTy.unqual with
        | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => true | _ => false)
      (hlen : (bs.length == sizeofTy prog.tags k.topRetTy) = true) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.structVal bs ty) []) .returnVal mods) env blks m os k)
        (.next (match unwindReturn m blks k with
          | some (re, rb, _, m', fs, rctx, rk) =>
              .running (.expr (.ret (.structVal bs k.topRetTy) fs) rctx []) re rb m' os rk
          | none => .returned .undef (m.freeStack blks) os))
  | retVarInit {rv d rest mods env blks m os k} :
      StepDetCase prog cfg
        (.running (.expr (.ret rv []) (.varInit d rest) mods) env blks m os k)
        (.allocLocal d (some rv) rest env blks m os k)
  | retBranch {v ty t f mods env blks m os k b} (hb : isTruthy v = some b) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval v ty) []) (.branch t f) mods) env blks m os k)
        (.next (.running (.stmt (if b then t else f)) env blks m os k))
  | retWhileCond {v ty c body mods env blks m os k b} (hb : isTruthy v = some b) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval v ty) []) (.whileCond c body) mods) env blks m os k)
        (.next (if b then .running (.stmt body) env blks m os (.loop (some c) none body false k)
                else .running (.stmt .nop) env blks m os k))
  | retDoWhileCond {v ty body c mods env blks m os k b} (hb : isTruthy v = some b) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval v ty) []) (.doWhileCond body c) mods) env blks m os k)
        (.next (if b then .running (.stmt body) env blks m os (.loop (some c) none body true k)
                else .running (.stmt .nop) env blks m os k))
  | retForCond {v ty c stp? body mods env blks m os k b} (hb : isTruthy v = some b) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval v ty) []) (.forCond c stp? body) mods) env blks m os k)
        (.next (if b then .running (.stmt body) env blks m os (.loop (some c) stp? body false k)
                else .running (.stmt .nop) env blks m os k))
  | retForStep {rv c? stp? body mods env blks m os k} :
      StepDetCase prog cfg
        (.running (.expr (.ret rv []) (.forStep c? stp? body) mods) env blks m os k)
        (.next (match c? with
          | some c => .running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k
          | none => .running (.stmt body) env blks m os (.loop none stp? body false k)))
  | retSwitchScrut {v ty body mods env blks m os k ik iv} (hv : valAsInt? v = some (ik, iv)) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval v ty) []) (.switchScrut body) mods) env blks m os k)
        (.next (match findSwitchTarget iv body with
          | some tgt => .running (.stmt tgt) env blks m os (.switchCont k)
          | none => .running (.stmt .nop) env blks m os k))
  | readUndefInt {b off pty fs ctx mods env blks m os k ik rty}
      (hnone : stepExprPure prog cfg env m mods (.ret (.rval (.ptr b off) pty) (.derefF .rval :: fs)) = none)
      (hu : undefUIntDeref? cfg prog.tags m mods b off pty = some (ik, rty)) :
      StepDetCase prog cfg
        (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .rval :: fs)) ctx mods) env blks m os k)
        (.readUndefInt ik rty fs ctx mods env blks m os k)
  | exprPure {es es' ctx mods mods' env blks m m' os k}
      (hp : stepExprPure prog cfg env m mods es = some (es', m', mods')) :
      StepDetCase prog cfg
        (.running (.expr es ctx mods) env blks m os k)
        (.next (.running (.expr es' ctx mods') env blks m' os k))
  | nopStmtsCons {s ss rest env blks m os} :
      StepDetCase prog cfg (.running (.stmt .nop) env blks m os (.stmts (s :: ss) rest))
        (.next (.running (.stmt s) env blks m os (.stmts ss rest)))
  | nopStmtsNil {rest env blks m os} :
      StepDetCase prog cfg (.running (.stmt .nop) env blks m os (.stmts [] rest))
        (.next (.running (.stmt .nop) env blks m os rest))
  | nopSwitch {rest env blks m os} :
      StepDetCase prog cfg (.running (.stmt .nop) env blks m os (.switchCont rest))
        (.next (.running (.stmt .nop) env blks m os rest))
  | nopBlockEnd {se sb rest env blks m os} :
      StepDetCase prog cfg (.running (.stmt .nop) env blks m os (.blockEnd se sb rest))
        (.next (.running (.stmt .nop) se sb (m.freeStack blks) os rest))
  | nopLoop {c? stp? body isDo rest env blks m os} :
      StepDetCase prog cfg (.running (.stmt .nop) env blks m os (.loop c? stp? body isDo rest))
        (.next (loopNext c? stp? body isDo env blks m os rest))
  | nopStop {rt env blks m os} :
      StepDetCase prog cfg (.running (.stmt .nop) env blks m os (.stop rt))
        (.next (.returned (if rt.isVoid then .void else .undef) (m.freeStack blks) os))
  | nopCallFrame {re rb rt fnBody fs ctx rest env blks m os} :
      StepDetCase prog cfg (.running (.stmt .nop) env blks m os (.callFrame re rb rt fnBody fs ctx rest))
        (.next (.running (.expr (.ret (.rval (if rt.isVoid then .void else .undef) rt) fs) ctx [])
          re rb (m.freeStack blks) os rest))
  | stmtExpr {e env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.expr e)) env blks m os k)
        (.next (.running (.expr (.eval .rval e []) .discard []) env blks m os k))
  | stmtDecl {d env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.decl d)) env blks m os k)
        (.next (.running (.stmt (.decls [d])) env blks m os k))
  | stmtDeclsNil {env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.decls [])) env blks m os k)
        (.next (.running (.stmt .nop) env blks m os k))
  | stmtDeclsStatic {d rest env blks m os k} (hs : d.isStatic = true) :
      StepDetCase prog cfg (.running (.stmt (.decls (d :: rest))) env blks m os k)
        (.next (.running (.stmt (.decls rest)) env blks m os k))
  | stmtDeclsNone {d rest env blks m os k} (hs : d.isStatic = false) (hi : d.init? = none) :
      StepDetCase prog cfg (.running (.stmt (.decls (d :: rest))) env blks m os k)
        (.allocLocal d none rest env blks m os k)
  | stmtDeclsExpr {d rest e env blks m os k} (hs : d.isStatic = false) (hi : d.init? = some (.expr e)) :
      StepDetCase prog cfg (.running (.stmt (.decls (d :: rest))) env blks m os k)
        (.next (.running (.expr (.eval .rval e []) (.varInit d rest) []) env blks m os k))
  | stmtDeclsInit {d rest iv env blks m os k} (hs : d.isStatic = false) (hi : d.init? = some iv)
      (hne : ∀ e, iv ≠ .expr e) :
      StepDetCase prog cfg (.running (.stmt (.decls (d :: rest))) env blks m os k)
        (.next (.running (.expr (.eval .rval (.compoundLit (resolveDeclTy d.ty (some iv)) iv) [])
          (.varInit { d with ty := resolveDeclTy d.ty (some iv) } rest) []) env blks m os k))
  | stmtFallthrough {env blks m os k} :
      StepDetCase prog cfg (.running (.stmt .fallthrough) env blks m os k)
        (.next (.running (.stmt .nop) env blks m os k))
  | stmtBlockNil {env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.block [])) env blks m os k)
        (.next (.running (.stmt .nop) env blks m os k))
  | stmtBlockCons {hd tl env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.block (hd :: tl))) env blks m os k)
        (.next (.running (.stmt hd) env [] m os
          (if tl.isEmpty then .blockEnd env blks k else .stmts tl (.blockEnd env blks k))))
  | stmtIf {c t f? env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.ifStmt c t f?)) env blks m os k)
        (.next (.running (.expr (.eval .rval c []) (.branch t (f?.getD .nop)) []) env blks m os k))
  | stmtWhile {c body env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.whileStmt c body)) env blks m os k)
        (.next (.running (.expr (.eval .rval c []) (.whileCond c body) []) env blks m os k))
  | stmtDoWhile {body c env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.doWhileStmt body c)) env blks m os k)
        (.next (.running (.stmt body) env blks m os (.loop (some c) none body true k)))
  | stmtForInit {init c? stp? body env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.forStmt (some init) c? stp? body)) env blks m os k)
        (.next (.running (.expr (.eval .rval init []) (.forStep c? stp? body) []) env blks m os k))
  | stmtForCond {c stp? body env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.forStmt none (some c) stp? body)) env blks m os k)
        (.next (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k))
  | stmtForNone {stp? body env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.forStmt none none stp? body)) env blks m os k)
        (.next (.running (.stmt body) env blks m os (.loop none stp? body false k)))
  | stmtSwitch {scrut body env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.switchStmt scrut body)) env blks m os k)
        (.next (.running (.expr (.eval .rval scrut []) (.switchScrut body) []) env blks m os k))
  | stmtCase {v body env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.caseStmt v body)) env blks m os k)
        (.next (.running (.stmt body) env blks m os k))
  | stmtDefault {body env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.defaultStmt body)) env blks m os k)
        (.next (.running (.stmt body) env blks m os k))
  | stmtLabel {lbl body env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.labelStmt lbl body)) env blks m os k)
        (.next (.running (.stmt body) env blks m os k))
  | stmtBreak {env blks m os k e' b' m' k'}
      (hu : unwindBreak m env blks k = some (e', b', m', k')) :
      StepDetCase prog cfg (.running (.stmt .breakStmt) env blks m os k)
        (.next (.running (.stmt .nop) e' b' m' os k'))
  | stmtContinue {env blks m os k c? stp? body isDo e' b' m' k'}
      (hu : unwindContinue m env blks k = some (c?, stp?, body, isDo, e', b', m', k')) :
      StepDetCase prog cfg (.running (.stmt .continueStmt) env blks m os k)
        (.next (loopNext c? stp? body isDo e' b' m' os k'))
  | stmtGoto {lbl env blks m os k s' e' b' m' k'}
      (hg : gotoInCont lbl m env blks k = some (s', e', b', m', k')) :
      StepDetCase prog cfg (.running (.stmt (.gotoStmt lbl)) env blks m os k)
        (.next (.running (.stmt s') e' b' m' os k'))
  | stmtReturnNone {env blks m os k} (hv : k.topRetTy.isVoid = true) :
      StepDetCase prog cfg (.running (.stmt (.returnStmt none)) env blks m os k)
        (.next (match unwindReturn m blks k with
          | some (re, rb, _, m', fs, rctx, rk) =>
              .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' os rk
          | none => .returned .void (m.freeStack blks) os))
  | stmtReturnSome {e env blks m os k} :
      StepDetCase prog cfg (.running (.stmt (.returnStmt (some e))) env blks m os k)
        (.next (.running (.expr (.eval .rval e []) .returnVal []) env blks m os k))

private theorem stepDet_classify {prog : Prog} {cfg : PointerConfig}
    {s : RunState} {d : DetStep} (hd : stepDet prog cfg s = some d) :
    StepDetCase prog cfg s d := by
  cases s with
  | ub | returned _ _ _ => cases hd
  | running ctrl env blks m os k =>
    cases ctrl with
    | expr es ctx mods =>
      cases es with
      | eval w e fs =>
        cases w <;> cases e <;> unfold stepDet at hd <;> dsimp only at hd
        all_goals try (cases hd; exact .allocStr)
        all_goals (
          simp only [Option.map_eq_some_iff] at hd
          rcases hd with ⟨⟨es', m', mods'⟩, hp, rfl⟩
          exact .exprPure hp)
      | ret rv fs =>
        cases fs with
        | nil =>
          cases rv with
          | lval _ _ _ =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try cases hd
            · exact .retDiscard
            · exact .retVarInit
            · exact .retForStep
          | structVal bs ty =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try cases hd
            · exact .retDiscard
            · cases hq : k.topRetTy.unqual <;> simp only [hq] at hd <;> try cases hd
              all_goals (
                by_cases hlen : (bs.length == sizeofTy prog.tags k.topRetTy) = true
                · simp only [hlen, ↓reduceIte, Option.some.injEq] at hd; subst hd
                  exact .retReturnStruct (by simp [hq]) hlen
                · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hd; cases hd)
            · exact .retVarInit
            · exact .retForStep
          | rval v ty =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd
            · cases v <;> (cases hd; exact .retDiscard)
            · cases hv : k.topRetTy.isVoid with
              | true => simp only [hv, ↓reduceIte, Option.some.injEq] at hd; subst hd; exact .retReturnVoid hv
              | false =>
                simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd
                rcases hd with ⟨cv, hcv, rfl⟩
                exact .retReturnVal hv hcv
            · cases v <;> (cases hd; exact .retVarInit)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, hb, rfl⟩; exact .retBranch hb
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, hb, rfl⟩; exact .retWhileCond hb
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, hb, rfl⟩; exact .retDoWhileCond hb
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, hb, rfl⟩; exact .retForCond hb
            · cases v <;> (cases hd; exact .retForStep)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨ik, iv⟩, hv, rfl⟩; exact .retSwitchScrut hv
        | cons f rest =>
          cases f with
          | derefF w =>
            cases w <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨es', m', mods'⟩, hp, rfl⟩
              exact .exprPure hp)
            rename_i v ty
            cases v <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨es', m', mods'⟩, hp, rfl⟩
              exact .exprPure hp)
            cases hp : stepExprPure prog cfg env m mods (.ret (.rval (.ptr _ _) ty) (.derefF .rval :: rest)) with
            | some res =>
              rcases res with ⟨es', m', mods'⟩
              rw [hp, Option.some.injEq] at hd; subst hd
              exact .exprPure hp
            | none =>
              rw [hp] at hd
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨ik, rty⟩, hu, rfl⟩
              exact .readUndefInt hp hu
          | callFnF args =>
            cases args <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨es', m', mods'⟩, hp, rfl⟩
              exact .exprPure hp)
            rename_i v ty
            cases v <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨es', m', mods'⟩, hp, rfl⟩
              exact .exprPure hp)
            cases hd; exact .callFnF
          | callArgF sym fnTy done todo =>
            cases todo <;> cases rv <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try (
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨es', m', mods'⟩, hp, rfl⟩
              exact .exprPure hp)
            rename_i v ty
            cases v <;> (dsimp only at hd; cases hd; exact .callArgF)
          | unaryF _ | binLhsF _ _ | binRhsF _ _ _ | logAndF _ | logAndEndF | logOrF _ | logOrEndF
          | condF _ _ | commaF _ | castF _ | addrOfF | indexBaseF _ _ | indexIdxF _ _ _
          | memberF _ _ | arrowF _ _ | assignLhsF _ _ | assignRhsF _ _ _ _ | incDecF _
          | compInitF _ _ _ _ _ =>
            unfold stepDet at hd; dsimp only at hd
            simp only [Option.map_eq_some_iff] at hd
            rcases hd with ⟨⟨es', m', mods'⟩, hp, rfl⟩
            exact .exprPure hp
    | stmt st =>
      cases st with
      | nop =>
        cases k with
        | stmts ss rest =>
          cases ss <;> (cases hd; first | exact .nopStmtsNil | exact .nopStmtsCons)
        | switchCont _ => cases hd; exact .nopSwitch
        | blockEnd _ _ _ => cases hd; exact .nopBlockEnd
        | loop _ _ _ _ _ => cases hd; exact .nopLoop
        | stop _ => cases hd; exact .nopStop
        | callFrame _ _ _ _ _ _ _ => cases hd; exact .nopCallFrame
      | fallthrough => cases hd; exact .stmtFallthrough
      | asmStmt _ _ _ _ => cases hd
      | expr _ => cases hd; exact .stmtExpr
      | decl _ => cases hd; exact .stmtDecl
      | decls ds =>
        cases ds with
        | nil => cases hd; exact .stmtDeclsNil
        | cons d rest =>
          unfold stepDet at hd; dsimp only at hd
          cases hs : d.isStatic with
          | true => simp only [hs, ↓reduceIte, Option.some.injEq] at hd; subst hd; exact .stmtDeclsStatic hs
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hd
            cases hi : d.init? with
            | none => simp only [hi, Option.some.injEq] at hd; subst hd; exact .stmtDeclsNone hs hi
            | some iv =>
              cases d with | mk dn dt ds di =>
              dsimp only at hs hi; subst hs hi
              cases iv with
              | expr e => cases hd; exact .stmtDeclsExpr rfl rfl
              | list xs => cases hd; exact .stmtDeclsInit rfl rfl (fun _ h => by cases h)
              | intSeq r vs => cases hd; exact .stmtDeclsInit rfl rfl (fun _ h => by cases h)
              | field nm fv => cases hd; exact .stmtDeclsInit rfl rfl (fun _ h => by cases h)
      | block ss =>
        cases ss <;> (cases hd; first | exact .stmtBlockNil | exact .stmtBlockCons)
      | ifStmt _ _ _ => cases hd; exact .stmtIf
      | whileStmt _ _ => cases hd; exact .stmtWhile
      | doWhileStmt _ _ => cases hd; exact .stmtDoWhile
      | forStmt init? c? _ _ =>
        cases init? <;> cases c? <;> (cases hd; first | exact .stmtForInit | exact .stmtForCond | exact .stmtForNone)
      | switchStmt _ _ => cases hd; exact .stmtSwitch
      | caseStmt _ _ => cases hd; exact .stmtCase
      | defaultStmt _ => cases hd; exact .stmtDefault
      | labelStmt _ _ => cases hd; exact .stmtLabel
      | breakStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨e', b', m', k'⟩, hu, rfl⟩; exact .stmtBreak hu
      | continueStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨c?, stp?, b, isDo, e', b', m', k'⟩, hu, rfl⟩; exact .stmtContinue hu
      | gotoStmt _ =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨s', e', b', m', k'⟩, hg, rfl⟩; exact .stmtGoto hg
      | returnStmt e? =>
        cases e? with
        | none =>
          unfold stepDet at hd; dsimp only at hd
          cases hv : k.topRetTy.isVoid with
          | true => simp only [hv, ↓reduceIte, Option.some.injEq] at hd; subst hd; exact .stmtReturnNone hv
          | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at hd; cases hd
        | some _ => cases hd; exact .stmtReturnSome

/-- Extracting the components of a state whose `stepDet` is `.callFn`. -/
theorem stepDet_callFn_inv {prog : Prog} {cfg : PointerConfig}
    {s : RunState} {sym : String} {fnTy : CTy} {argVals : List (Val × CTy)}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k)) :
    ∃ ctrl, s = .running ctrl env blks m os k ∧
      ((∃ mods, ctrl = .expr (.ret (.rval (.fnPtr sym) fnTy) (.callFnF [] :: fs)) ctx mods) ∨
       (∃ v ty done mods, ctrl = .expr (.ret (.rval v ty) (.callArgF sym fnTy done [] :: fs)) ctx mods)) := by
  cases stepDet_classify hd with
  | callFnF => exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩
  | callArgF => exact ⟨_, rfl, .inr ⟨_, _, _, _, rfl⟩⟩

/-! ## 4. Operational Invariants: `OSState` and Newly Allocated Blocks -/

private def stateOS? : RunState → Option OSState
  | .running _ _ _ _ os _ => some os
  | .returned _ _ os => some os
  | .ub => none

private theorem stepDet_preserves_os {prog : Prog} {cfg : PointerConfig}
    {s s' : RunState} {os : OSState} (hos : stateOS? s = some os)
    (hd : stepDet prog cfg s = some (.next s')) :
    stateOS? s' = some os := by
  cases stepDet_classify hd with
  | retReturnVoid _ | retReturnVal _ _ | retReturnStruct _ _ | stmtReturnNone _ =>
    cases hos; split <;> rfl
  | retWhileCond _ | retDoWhileCond _ | retForCond _ =>
    cases hos; split <;> rfl
  | retForStep | retSwitchScrut _ =>
    cases hos; split <;> rfl
  | nopLoop | stmtContinue _ =>
    cases hos; unfold loopNext; split <;> rfl
  | _ => cases hos; rfl

/-- Any reflexive, transitive OS-state relation preserved by every external `.ok` outcome
holds between the starting and returning OS states of any execution. -/
theorem star_os_inv {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {R : OSState → OSState → Prop}
    (hrefl : ∀ os, R os os)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hext : ∀ f args m os rv m' os', ext f args m os (.ok rv m' os') → R os os')
    {s0 : RunState} {os0 : OSState} (hos0 : stateOS? s0 = some os0)
    {ret : Val} {m' : Mem} {os' : OSState}
    (hstar : Star (Step prog cfg ext) s0 (.returned ret m' os')) :
    R os0 os' := by
  have hstep : ∀ s1 s2, Step prog cfg ext s1 s2 →
      ∀ o1 o2, stateOS? s1 = some o1 → stateOS? s2 = some o2 → R o1 o2 := by
    intro s1 s2 hs o1 o2 h1 h2
    revert h1 h2
    match s1, s2, hs with
    | _, _, .det hd =>
      intro h1 h2
      have := stepDet_preserves_os h1 hd
      rw [this, Option.some.injEq] at h2; subst h2; exact hrefl _
    | _, _, .det_ub _ | _, _, .localDecl_ub .. | _, _, .call_internal_ub .. | _, _, .call_ext_ub .. =>
      intro _ h2; cases h2
    | _, _, .readUndefInt hd _ =>
      intro h1 h2
      cases stepDet_classify hd
      cases h1; cases h2; exact hrefl _
    | _, _, .strLit hd _ _ =>
      intro h1 h2
      cases stepDet_classify hd
      cases h1; cases h2; exact hrefl _
    | _, _, .localDecl hd _ _ _ _ _ =>
      intro h1 h2
      cases stepDet_classify hd <;> (cases h1; cases h2; exact hrefl _)
    | _, _, .call_internal hd _ _ _ =>
      intro h1 h2
      obtain ⟨_, rfl, _⟩ := stepDet_callFn_inv hd
      cases h1; cases h2; exact hrefl _
    | _, _, .call_ext (out := out) hd _ _ _ hok =>
      intro h1 h2
      obtain ⟨_, rfl, _⟩ := stepDet_callFn_inv hd
      cases h1
      cases out with
      | ub => cases h2
      | ok rv m2 os2 => cases h2; exact hext _ _ _ _ _ _ _ hok
  have hgen : ∀ s, Star (Step prog cfg ext) s0 s → ∀ o, stateOS? s = some o → R os0 o := by
    intro s hst
    induction hst with
    | refl => intro o ho; rw [hos0, Option.some.injEq] at ho; subst ho; exact hrefl _
    | @tail s1 s2 _ hs ih =>
      intro o2 ho2
      cases hmid : stateOS? s1 with
      | none =>
        cases s1 with
        | ub => exact False.elim (step_not_ub hs)
        | running _ _ _ _ _ _ | returned _ _ _ => simp [stateOS?] at hmid
      | some o1 =>
        exact htrans _ _ _ (ih o1 hmid) (hstep _ _ hs o1 o2 hmid ho2)
  exact hgen (.returned ret m' os') hstar os' rfl

/-- Under `restrictExt ext []`, no external call can succeed, so `OSState` is completely unchanged. -/
theorem star_os_eq_of_restrict_nil {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 : RunState} {os0 : OSState} (hos0 : stateOS? s0 = some os0)
    {ret : Val} {m' : Mem} {os' : OSState}
    (hstar : Star (Step prog cfg (restrictExt ext [])) s0 (.returned ret m' os')) :
    os' = os0 :=
  star_os_inv (R := fun a b => b = a) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    (fun _ _ _ _ _ _ _ h => by simp [restrictExt] at h) hos0 hstar

/-! ### Operational Invariant for Newly Allocated Blocks -/

/-- External calls only create blocks in `allowed` or read-only globals, and preserve the
`(kind, perm)` metadata of pre-existing blocks. -/
def ExtNewBlocksOk (ext : ExtHandler) (allowed : BlockSet) : Prop :=
  ∀ f args m os rv m' os', ext f args m os (.ok rv m' os') →
    ∀ b blk', m'.blocks b = some blk' →
      (∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm) ∨
      allowed b ∨ (blk'.kind = .global ∧ blk'.perm = .ro)

/-- `ExtNewBlocksOk` restricted to the listed external symbols `extSyms`. -/
def ExtNewBlocksOkOn (ext : ExtHandler) (extSyms : List String) (allowed : BlockSet) : Prop :=
  ∀ f ∈ extSyms, ∀ args m os rv m' os', ext f args m os (.ok rv m' os') →
    ∀ b blk', m'.blocks b = some blk' →
      (∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm) ∨
      allowed b ∨ (blk'.kind = .global ∧ blk'.perm = .ro)

theorem extNewBlocksOk_restrict {ext : ExtHandler} {extSyms : List String} {allowed : BlockSet}
    (h : ExtNewBlocksOkOn ext extSyms allowed) :
    ExtNewBlocksOk (restrictExt ext extSyms) allowed := by
  intro f args m os rv m' os' hext
  by_cases hmem : f ∈ extSyms
  · rw [restrictExt_mem ext extSyms hmem] at hext
    exact h f hmem args m os rv m' os' hext
  · simp [restrictExt, hmem] at hext

theorem extNewBlocksOkOn_nil (ext : ExtHandler) (allowed : BlockSet) :
    ExtNewBlocksOkOn ext [] allowed :=
  fun _ h => by cases h

private def contStackBlks : Cont → List BlockId
  | .stop _ => []
  | .stmts _ k => contStackBlks k
  | .blockEnd _ savedBlks k => savedBlks ++ contStackBlks k
  | .loop _ _ _ _ k => contStackBlks k
  | .switchCont k => contStackBlks k
  | .callFrame _ retBlks _ _ _ _ k => retBlks ++ contStackBlks k

private def contHasCallFrame : Cont → Bool
  | .stop _ => false
  | .callFrame _ _ _ _ _ _ _ => true
  | .stmts _ k | .blockEnd _ _ k | .loop _ _ _ _ k | .switchCont k => contHasCallFrame k

private def contFramedTop : Cont → Prop
  | .stop _ => True
  | .callFrame _ _ _ _ fs ctx r =>
      contFramedTop r ∧ (contHasCallFrame r = false → fs = [] ∧ ctx = .returnVal)
  | .stmts _ r | .blockEnd _ _ r | .loop _ _ _ _ r | .switchCont r =>
      contHasCallFrame r = true ∧ contFramedTop r

private theorem framedTop_stackBlks_of_no_cf {k : Cont}
    (hf : contFramedTop k) (hno : contHasCallFrame k = false) : contStackBlks k = [] := by
  cases k with
  | stop _ => rfl
  | callFrame _ _ _ _ _ _ _ => simp [contHasCallFrame] at hno
  | stmts _ r | blockEnd _ _ r | loop _ _ _ _ r | switchCont r =>
    simp [contHasCallFrame] at hno
    rw [hf.1] at hno; cases hno

private theorem unwindReturn_none_no_cf {m : Mem} {blks : List BlockId} {k : Cont}
    (hu : unwindReturn m blks k = none) : contHasCallFrame k = false := by
  induction k generalizing m blks with
  | stop _ => rfl
  | callFrame _ _ _ _ _ _ _ => cases hu
  | stmts _ r ih | loop _ _ _ _ r ih | switchCont r ih | blockEnd _ _ r ih =>
    exact ih hu

private def NewBlocksInv (m0 : Mem) (allowed : BlockSet) : RunState → Prop
  | .running ctrl _ blks m _ k =>
      contFramedTop k ∧
      (contHasCallFrame k = false →
        match ctrl with
        | .expr (.ret (.rval _ _) []) .returnVal _ => True
        | .expr (.ret (.structVal _ _) []) .returnVal _ => True
        | .expr (.ret (.rval (.fnPtr _) _) [.callFnF []]) .returnVal _ => True
        | .expr (.ret (.rval _ _) [.callArgF _ _ _ []]) .returnVal _ => True
        | _ => False) ∧
      (∀ b blk, m0.blocks b = none → m.blocks b = some blk →
        (b ∈ blks ++ contStackBlks k ∧ blk.kind = .stack) ∨
        allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro))
  | .returned _ m _ =>
      ∀ b blk, m0.blocks b = none → m.blocks b = some blk →
        allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro)
  | .ub => True

private theorem writeBytes_blocks_meta {m m' : Mem} {dst : BlockId} {off : Int64}
    {bs : List MemByte} (hw : m.writeBytes dst off bs = some m') :
    ∀ b blk', m'.blocks b = some blk' →
      ∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm := by
  intro b blk' hb'
  by_cases hEq : b = dst
  · subst hEq
    cases hold : m.blocks b with
    | none =>
      unfold Mem.writeBytes at hw
      split at hw
      · cases hw
      · rename_i blk1 h1; rw [hold] at h1; cases h1
    | some blk =>
      have hwb := writeBytes_blocks_eq hold hw
      rw [hwb, Option.some.injEq] at hb'
      subst hb'
      exact ⟨blk, rfl, rfl, rfl⟩
  · rw [writeBytes_blocks_ne hw hEq] at hb'
    exact ⟨blk', hb', rfl, rfl⟩

private theorem writePlace_blocks_meta {tags : TypeEnv} {m m' : Mem} {dst : BlockId}
    {off : Int64} {ty : CTy} {rv r : ExprRes}
    (hw : writePlace tags m dst off ty rv = some (r, m')) :
    ∀ b blk', m'.blocks b = some blk' →
      ∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm := by
  obtain ⟨bs, hwb⟩ := writePlace_writeBytes hw
  exact writeBytes_blocks_meta hwb

private theorem writeVal_blocks_meta {m m' : Mem} {dst : BlockId} {off : Int64}
    {ty : CTy} {v : Val} (hw : writeVal m dst off ty v = some m') :
    ∀ b blk', m'.blocks b = some blk' →
      ∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm := by
  obtain ⟨bs, hwb⟩ := writeVal_writeBytes hw
  exact writeBytes_blocks_meta hwb

private theorem stepCompInit_mem_eq {ty : CTy} {buf : List MemByte} {fs : List ExprFrame}
    {m m' : Mem} {mods mods' : ModSet} {es' : ExprState}
    {todo : List (Nat × CTy × Sum CExpr (List UInt8))}
    (h : stepCompInit ty buf fs m mods todo = some (es', m', mods')) : m' = m := by
  induction todo generalizing buf with
  | nil => cases h; rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, fty, e | bs⟩
    · cases h; rfl
    · simp only [stepCompInit, bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨buf1, _, hrest⟩
      exact ih hrest

private theorem stepExprPure_blocks_meta {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m m' : Mem} {mods mods' : ModSet} {es es' : ExprState}
    (h : stepExprPure prog cfg env m mods es = some (es', m', mods')) :
    ∀ b blk', m'.blocks b = some blk' →
      ∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm := by
  unfold stepExprPure at h
  split at h
  all_goals try cases h
  all_goals try (intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩)
  all_goals try (
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, h1⟩; cases h1
    intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩)
  all_goals try (
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, rfl, rfl⟩
    intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩)
  · -- lvalue identifier, including a function designator under address-of
    split at h <;> first
      | (cases h; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩)
      | (simp only [Option.map_eq_some_iff] at h
         obtain ⟨⟨_, _, _⟩, _, heq⟩ := h; cases heq
         intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩)
      | cases h
  · -- var rval
    split at h
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h1⟩; cases h1
      intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
    · split at h
      · cases h; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h1⟩; cases h1
        intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
  · -- vaStart
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, m1, hwb, _, rfl, _⟩
    exact writeBytes_blocks_meta hwb
  · -- vaEnd
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, m1, hwb, _, rfl, _⟩
    exact writeBytes_blocks_meta hwb
  · -- compoundLit
    split at h <;> first
      | (simp only [bind, Option.bind_eq_some_iff] at h
         rcases h with ⟨_, _, hsc⟩
         rw [stepCompInit_mem_eq hsc]; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩)
      | (split at h <;> first | (cases h; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩) | cases h)
  · -- logAndF
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨b, _, h1⟩
    cases b <;> (cases h1; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩)
  · -- logOrF
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨b, _, h1⟩
    cases b <;> (cases h1; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩)
  · -- derefF
    split at h
    · split at h
      · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, rfl, _⟩; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
      · cases h
    · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
      rcases h with ⟨_, _, h1⟩
      split at h1
      · cases h1; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
      · cases h1
    · cases h
  · -- indexIdxF
    split at h
    · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
      rcases h with ⟨_, _, _, _, h1⟩
      split at h1
      · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, _, _, rfl, _⟩; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
      · cases h1
    · cases h
  · -- memberF
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, _, rfl, _⟩; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
  · -- arrowF
    split at h
    · split at h
      · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, _, _, rfl, _⟩; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
      · cases h
    · cases h
  · -- assignRhsF
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨_, _, h1⟩
    split at h1
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨_, m1⟩, hwp, _, rfl, _⟩
      exact writePlace_blocks_meta hwp
    · split at h1
      · split at h1
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨_, _, ⟨_, m1⟩, hwp, _, rfl, _⟩
          exact writePlace_blocks_meta hwp
        · cases h1
      · simp only [Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨_, _, h2⟩
        split at h2
        · simp only [Option.bind_eq_some_iff] at h2
          rcases h2 with ⟨⟨_, iv⟩, _, h3⟩
          split at h3
          · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h3
            rcases h3 with ⟨_, _, _, _, _, rfl, _⟩
            intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩
          · cases h3
        · cases h2
  · -- incDecF
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, _, _, m1, hwv, _, rfl, _⟩
    exact writeVal_blocks_meta hwv
  · -- compInitF
    simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, hsc⟩
    rw [stepCompInit_mem_eq hsc]; intro b blk' hb; exact ⟨blk', hb, rfl, rfl⟩

private theorem newBlocks_of_meta {m0 m m' : Mem} {allowed : BlockSet} {blks : List BlockId}
    (hinv : ∀ b blk, m0.blocks b = none → m.blocks b = some blk →
      (b ∈ blks ∧ blk.kind = .stack) ∨ allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro))
    (hmeta : ∀ b blk', m'.blocks b = some blk' →
      ∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm) :
    ∀ b blk', m0.blocks b = none → m'.blocks b = some blk' →
      (b ∈ blks ∧ blk'.kind = .stack) ∨ allowed b ∨ (blk'.kind = .global ∧ blk'.perm = .ro) := by
  intro b blk' h0 hb'
  obtain ⟨blk, hb, hk, hp⟩ := hmeta b blk' hb'
  rcases hinv b blk h0 hb with ⟨hmem, hst⟩ | hall | ⟨hg, hr⟩
  · exact .inl ⟨hmem, hk.trans hst⟩
  · exact .inr (.inl hall)
  · exact .inr (.inr ⟨hk.trans hg, hp.trans hr⟩)

private theorem freeStack_blocks_inv {m : Mem} {bids : List BlockId} {b : BlockId} {blk : Block}
    (hb : (m.freeStack bids).blocks b = some blk) :
    m.blocks b = some blk ∧ ¬ (b ∈ bids ∧ blk.kind = .stack) := by
  by_cases hmem : b ∈ bids
  · cases hold : m.blocks b with
    | none => simp [Mem.freeStack, hmem, hold] at hb
    | some blk0 =>
      cases hk : blk0.kind with
      | stack =>
        rw [freeStack_blocks_mem_stack m bids hmem hold hk] at hb; cases hb
      | heap | global =>
        have hne : blk0.kind ≠ .stack := by simp [hk]
        rw [freeStack_blocks_mem_nonstack m bids hold hne, Option.some.injEq] at hb
        subst hb
        exact ⟨rfl, fun ⟨_, hs⟩ => hne hs⟩
  · rw [freeStack_blocks_not_mem m bids hmem] at hb
    exact ⟨hb, fun ⟨hm, _⟩ => hmem hm⟩

private theorem newBlocks_freeStack {m0 m : Mem} {allowed : BlockSet}
    {blks rest : List BlockId}
    (hinv : ∀ b blk, m0.blocks b = none → m.blocks b = some blk →
      (b ∈ blks ++ rest ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro)) :
    ∀ b blk, m0.blocks b = none → (m.freeStack blks).blocks b = some blk →
      (b ∈ rest ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro) := by
  intro b blk h0 hb
  obtain ⟨hm, hnot⟩ := freeStack_blocks_inv hb
  rcases hinv b blk h0 hm with ⟨hmem, hk⟩ | hall | hro
  · simp only [List.mem_append] at hmem
    rcases hmem with hin | hrest
    · exact False.elim (hnot ⟨hin, hk⟩)
    · exact .inl ⟨hrest, hk⟩
  · exact .inr (.inl hall)
  · exact .inr (.inr hro)

private theorem unwindBreak_inv {m0 m m' : Mem} {allowed : BlockSet}
    {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    (hf : contFramedTop k)
    (hinv : ∀ b blk, m0.blocks b = none → m.blocks b = some blk →
      (b ∈ blks ++ contStackBlks k ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro))
    (hu : unwindBreak m env blks k = some (env', blks', m', k')) :
    contHasCallFrame k' = true ∧ contFramedTop k' ∧
    ∀ b blk, m0.blocks b = none → m'.blocks b = some blk →
      (b ∈ blks' ++ contStackBlks k' ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro) := by
  induction k generalizing m env blks with
  | stop _ | callFrame _ _ _ _ _ _ _ => cases hu
  | stmts _ rest ih => exact ih hf.2 hinv hu
  | blockEnd se sb rest ih =>
    exact ih hf.2 (newBlocks_freeStack (by simpa [contStackBlks] using hinv)) hu
  | loop _ _ _ _ rest _ | switchCont rest _ =>
    cases hu; exact ⟨hf.1, hf.2, hinv⟩

private theorem unwindContinue_inv {m0 m m' : Mem} {allowed : BlockSet}
    {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    (hf : contFramedTop k)
    (hinv : ∀ b blk, m0.blocks b = none → m.blocks b = some blk →
      (b ∈ blks ++ contStackBlks k ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro))
    (hu : unwindContinue m env blks k = some (c?, stp?, body, isDo, env', blks', m', k')) :
    contHasCallFrame k' = true ∧ contFramedTop k' ∧
    ∀ b blk, m0.blocks b = none → m'.blocks b = some blk →
      (b ∈ blks' ++ contStackBlks k' ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro) := by
  induction k generalizing m env blks with
  | stop _ | callFrame _ _ _ _ _ _ _ => cases hu
  | stmts _ rest ih | switchCont rest ih => exact ih hf.2 hinv hu
  | blockEnd se sb rest ih =>
    exact ih hf.2 (newBlocks_freeStack (by simpa [contStackBlks] using hinv)) hu
  | loop _ _ _ _ rest _ =>
    cases hu; exact ⟨hf.1, hf.2, hinv⟩

private theorem unwindReturn_inv {m0 m m' : Mem} {allowed : BlockSet}
    {blks rb : List BlockId} {k rk : Cont} {re : Env} {rt : CTy}
    {fs : List ExprFrame} {rctx : ExprCtx}
    (hf : contFramedTop k)
    (hinv : ∀ b blk, m0.blocks b = none → m.blocks b = some blk →
      (b ∈ blks ++ contStackBlks k ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro))
    (hu : unwindReturn m blks k = some (re, rb, rt, m', fs, rctx, rk)) :
    contFramedTop rk ∧ (contHasCallFrame rk = false → fs = [] ∧ rctx = .returnVal) ∧
    ∀ b blk, m0.blocks b = none → m'.blocks b = some blk →
      (b ∈ rb ++ contStackBlks rk ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro) := by
  induction k generalizing m blks with
  | stop _ => cases hu
  | stmts _ rest ih | loop _ _ _ _ rest ih | switchCont rest ih => exact ih hf.2 hinv hu
  | blockEnd _ sb rest ih =>
    exact ih hf.2 (newBlocks_freeStack (by simpa [contStackBlks] using hinv)) hu
  | callFrame _ _ _ _ _ _ rest _ =>
    cases hu
    exact ⟨hf.1, hf.2, newBlocks_freeStack (by simpa [contStackBlks] using hinv)⟩

private theorem findInStmt_if (lbl : String) (env : Env) (blks : List BlockId)
    (c : CExpr) (t : CStmt) (f? : Option CStmt) (k : Cont) :
    findInStmt lbl env blks (.ifStmt c t f?) k =
      match findInStmt lbl env blks t k with
      | some res => some res
      | none => match f? with | some f => findInStmt lbl env blks f k | none => none := by
  cases f? <;> cases h : findInStmt lbl env blks t k with
  | none =>
    delta findInStmt at h ⊢
    dsimp only [CStmt.brecOn, CStmt.brecOn.go, findInStmt._f] at h ⊢
    rw [h]
  | some res =>
    delta findInStmt at h ⊢
    dsimp only [CStmt.brecOn, CStmt.brecOn.go, findInStmt._f] at h ⊢
    rw [h]

mutual
private theorem findInStmts_inv {lbl : String} {env env' : Env} {blks blks' : List BlockId}
    {kBlk k' : Cont} {ss : List CStmt} {s' : CStmt}
    (hcf : contHasCallFrame kBlk = true) (hf : contFramedTop kBlk)
    (h : findInStmts lbl env blks kBlk ss = some (s', env', blks', k')) :
    contHasCallFrame k' = true ∧ contFramedTop k' ∧ blks' ++ contStackBlks k' = blks ++ contStackBlks kBlk := by
  cases ss with
  | nil => cases h
  | cons hd tl =>
    simp only [findInStmts] at h
    have hcf' : contHasCallFrame (if tl.isEmpty then kBlk else .stmts tl kBlk) = true := by
      split <;> simp [contHasCallFrame, hcf]
    have hf' : contFramedTop (if tl.isEmpty then kBlk else .stmts tl kBlk) := by
      split <;> simp [contFramedTop, hcf, hf]
    have hsb' : contStackBlks (if tl.isEmpty then kBlk else .stmts tl kBlk) = contStackBlks kBlk := by
      split <;> rfl
    cases hm : findInStmt lbl env blks hd (if tl.isEmpty then kBlk else .stmts tl kBlk) with
    | some res =>
      rw [hm, Option.some.injEq] at h; subst h
      obtain ⟨h1, h2, h3⟩ := findInStmt_inv hcf' hf' hm
      exact ⟨h1, h2, h3.trans (by rw [hsb'])⟩
    | none =>
      rw [hm] at h
      exact findInStmts_inv hcf hf h

private theorem findInStmt_inv {lbl : String} {env env' : Env} {blks blks' : List BlockId}
    {k k' : Cont} {s s' : CStmt}
    (hcf : contHasCallFrame k = true) (hf : contFramedTop k)
    (h : findInStmt lbl env blks s k = some (s', env', blks', k')) :
    contHasCallFrame k' = true ∧ contFramedTop k' ∧ blks' ++ contStackBlks k' = blks ++ contStackBlks k := by
  cases s with
  | labelStmt l body =>
    change (if l == lbl then some (body, env, blks, k) else findInStmt lbl env blks body k) = some _ at h
    split at h
    · cases h; exact ⟨hcf, hf, rfl⟩
    · exact findInStmt_inv hcf hf h
  | block ss =>
    change findInStmts lbl env [] (.blockEnd env blks k) ss = some _ at h
    have h1 := findInStmts_inv (kBlk := .blockEnd env blks k) (by simp [contHasCallFrame, hcf])
      (by simp [contFramedTop, hcf, hf]) h
    simpa [contStackBlks] using h1
  | ifStmt _ t f? =>
    rw [findInStmt_if] at h
    cases ht : findInStmt lbl env blks t k with
    | some res => rw [ht, Option.some.injEq] at h; subst h; exact findInStmt_inv hcf hf ht
    | none =>
      rw [ht] at h
      cases f? with
      | none => cases h
      | some f => exact findInStmt_inv hcf hf h
  | whileStmt c body =>
    change findInStmt lbl env blks body (.loop (some c) none body false k) = some _ at h
    exact findInStmt_inv (k := .loop (some c) none body false k)
      (by simp [contHasCallFrame, hcf]) (by simp [contFramedTop, hcf, hf]) h
  | doWhileStmt body c =>
    change findInStmt lbl env blks body (.loop (some c) none body true k) = some _ at h
    exact findInStmt_inv (k := .loop (some c) none body true k)
      (by simp [contHasCallFrame, hcf]) (by simp [contFramedTop, hcf, hf]) h
  | forStmt _ c? stp? body =>
    change findInStmt lbl env blks body (.loop c? stp? body false k) = some _ at h
    exact findInStmt_inv (k := .loop c? stp? body false k)
      (by simp [contHasCallFrame, hcf]) (by simp [contFramedTop, hcf, hf]) h
  | switchStmt _ body =>
    change findInStmt lbl env blks body (.switchCont k) = some _ at h
    exact findInStmt_inv (k := .switchCont k)
      (by simp [contHasCallFrame, hcf]) (by simp [contFramedTop, hcf, hf]) h
  | caseStmt _ body =>
    change findInStmt lbl env blks body k = some _ at h
    exact findInStmt_inv hcf hf h
  | defaultStmt body =>
    change findInStmt lbl env blks body k = some _ at h
    exact findInStmt_inv hcf hf h
  | nop | fallthrough | asmStmt _ _ _ _ | expr _ | decl _ | decls _ | breakStmt | continueStmt | gotoStmt _ | returnStmt _ =>
    cases h
end

private theorem gotoInCont_inv {m0 m m' : Mem} {allowed : BlockSet}
    {lbl : String} {env env' : Env} {blks blks' : List BlockId} {k k' : Cont} {s' : CStmt}
    (hf : contFramedTop k)
    (hinv : ∀ b blk, m0.blocks b = none → m.blocks b = some blk →
      (b ∈ blks ++ contStackBlks k ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro))
    (hg : gotoInCont lbl m env blks k = some (s', env', blks', m', k')) :
    contHasCallFrame k' = true ∧ contFramedTop k' ∧
    ∀ b blk, m0.blocks b = none → m'.blocks b = some blk →
      (b ∈ blks' ++ contStackBlks k' ∧ blk.kind = .stack) ∨
      allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro) := by
  induction k generalizing m env blks with
  | stop _ => cases hg
  | stmts ss rest ih =>
    simp only [gotoInCont] at hg
    cases hm : findInStmts lbl env blks rest ss with
    | some res =>
      rcases res with ⟨s1, e1, b1, k1⟩
      rw [hm, Option.some.injEq] at hg; cases hg
      obtain ⟨hcf1, hf1, hsb1⟩ := findInStmts_inv hf.1 hf.2 hm
      refine ⟨hcf1, hf1, ?_⟩
      simpa [hsb1, contStackBlks] using hinv
    | none => rw [hm] at hg; exact ih hf.2 hinv hg
  | blockEnd se sb rest ih =>
    exact ih hf.2 (newBlocks_freeStack (by simpa [contStackBlks] using hinv)) hg
  | loop c? stp? body isDo rest ih =>
    simp only [gotoInCont] at hg
    cases hm : findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some res =>
      rcases res with ⟨s1, e1, b1, k1⟩
      rw [hm, Option.some.injEq] at hg; cases hg
      obtain ⟨hcf1, hf1, hsb1⟩ := findInStmt_inv (by simp [contHasCallFrame, hf.1]) hf hm
      refine ⟨hcf1, hf1, ?_⟩
      simpa [hsb1] using hinv
    | none => rw [hm] at hg; exact ih hf.2 hinv hg
  | switchCont rest ih => exact ih hf.2 hinv hg
  | callFrame re rb rt fnBody fs ctx rest _ =>
    simp only [gotoInCont] at hg
    cases hm : findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | some res =>
      rcases res with ⟨s1, e1, b1, k1⟩
      rw [hm, Option.some.injEq] at hg; cases hg
      obtain ⟨hcf1, hf1, hsb1⟩ := findInStmt_inv (by rfl) hf hm
      refine ⟨hcf1, hf1, ?_⟩
      simpa [hsb1] using hinv
    | none => rw [hm] at hg; cases hg

private theorem pushCallParams_inv {tags : TypeEnv} {m m' : Mem} {base : Nat → UInt64}
    {idx : Nat} {pvs : List (Param × Val)} {env env' : Env} {blks blks' : List BlockId}
    (hp : pushCallParams tags m base idx pvs env blks = some (env', blks', m')) :
    (∀ b, b ∈ blks → b ∈ blks') ∧
    (∀ b blk', m'.blocks b = some blk' →
      (∃ blk, m.blocks b = some blk ∧ blk'.kind = blk.kind ∧ blk'.perm = blk.perm) ∨
      (b ∈ blks' ∧ blk'.kind = .stack)) := by
  induction pvs generalizing m idx env blks with
  | nil =>
    cases hp
    exact ⟨fun _ h => h, fun b blk' hb => .inl ⟨blk', hb, rfl, rfl⟩⟩
  | cons pv rest ih =>
    rcases pv with ⟨p, v⟩
    simp only [pushCallParams] at hp
    split at hp
    · split at hp
      · split at hp
        · simp only [Option.bind] at hp
          cases hw : writeVal (m.alloc (max 1 (sizeofTy tags p.ty))
              (max 1 (alignofTy tags p.ty)) .rw .stack (base idx) (fun _ => .undef)
              (by assumption) (by assumption) (by assumption)).2
              (m.alloc (max 1 (sizeofTy tags p.ty))
              (max 1 (alignofTy tags p.ty)) .rw .stack (base idx) (fun _ => .undef)
              (by assumption) (by assumption) (by assumption)).1 0 p.ty.stripConst v with
          | none => rw [hw] at hp; cases hp
          | some m2 =>
            rw [hw] at hp
            obtain ⟨hsub, hrec⟩ := ih hp
            refine ⟨fun b hb => hsub b (List.mem_cons_of_mem _ hb), fun b blk' hb' => ?_⟩
            rcases hrec b blk' hb' with ⟨blk2, hb2, hk2, hp2⟩ | hnew
            · obtain ⟨blk1, hb1, hk1, hp1⟩ := writeVal_blocks_meta hw b blk2 hb2
              by_cases hbid : b = m.nextBlock
              · subst hbid
                have ha := alloc_blocks_eq m (max 1 (sizeofTy tags p.ty))
                  (max 1 (alignofTy tags p.ty)) .rw .stack (base idx) (fun _ => .undef)
                  (by assumption) (by assumption) (by assumption)
                rw [ha, Option.some.injEq] at hb1; subst hb1
                exact .inr ⟨hsub _ (List.mem_cons_self ..), hk2.trans hk1⟩
              · have ha := alloc_blocks_ne m (max 1 (sizeofTy tags p.ty))
                  (max 1 (alignofTy tags p.ty)) .rw .stack (base idx) (fun _ => .undef)
                  (by assumption) (by assumption) (by assumption) hbid
                rw [ha] at hb1
                exact .inl ⟨blk1, hb1, hk2.trans hk1, hp2.trans hp1⟩
            · exact .inr hnew
        · cases hp
      · cases hp
    · cases hp

private theorem newBlocksInv_step {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {m0 : Mem} {allowed : BlockSet} (hext : ExtNewBlocksOk ext allowed)
    {s1 s2 : RunState} (hinv : NewBlocksInv m0 allowed s1) (hstep : Step prog cfg ext s1 s2) :
    NewBlocksInv m0 allowed s2 := by
  revert hinv
  match s1, s2, hstep with
  | _, _, .det_ub _ | _, _, .localDecl_ub .. | _, _, .call_internal_ub .. | _, _, .call_ext_ub .. =>
    intro _; trivial
  | _, _, .readUndefInt (k := k) hd _ =>
    intro hinv
    cases stepDet_classify hd
    obtain ⟨hf, htop, hnb⟩ := hinv
    have hcf : contHasCallFrame k = true := by
      cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
    exact ⟨hf, (fun h => by rw [hcf] at h; cases h), hnb⟩
  | _, _, .strLit (m := m) (m' := m') (k := k) hd hsz halloc =>
    intro hinv
    cases stepDet_classify hd
    obtain ⟨hf, htop, hnb⟩ := hinv
    have hcf : contHasCallFrame k = true := by
      cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
    refine ⟨hf, (fun h => by rw [hcf] at h; cases h), ?_⟩
    intro b blk h0 hb
    have hm' : m' = (m.alloc _ 1 .ro .global _ _ hsz (by decide) (Nat.mod_one _)).2 :=
      (congrArg Prod.snd halloc).symm
    subst hm'
    by_cases hEq : b = m.nextBlock
    · subst hEq
      rw [alloc_blocks_eq, Option.some.injEq] at hb; subst hb
      exact .inr (.inr ⟨rfl, rfl⟩)
    · rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hEq] at hb
      exact hnb b blk h0 hb
  | _, _, .localDecl (init? := init?) (blks := blks) (m := m) (m1 := m1) (bid := bid) (k := k) hd hsz hal hba halloc hwr =>
    intro hinv
    have hcf_and : contFramedTop k ∧ contHasCallFrame k = true ∧
        ∀ b blk, m0.blocks b = none → m.blocks b = some blk →
          (b ∈ blks ++ contStackBlks k ∧ blk.kind = .stack) ∨
          allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro) := by
      cases stepDet_classify hd with
      | retVarInit =>
        obtain ⟨hf, htop, hnb⟩ := hinv
        have hcf : contHasCallFrame k = true := by
          cases hc : contHasCallFrame k with
          | true => rfl
          | false =>
            have ht := htop hc
            cases ‹ExprRes› <;> cases ht
        exact ⟨hf, hcf, hnb⟩
      | stmtDeclsNone _ _ =>
        obtain ⟨hf, htop, hnb⟩ := hinv
        have hcf : contHasCallFrame k = true := by
          cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
        exact ⟨hf, hcf, hnb⟩
    obtain ⟨hf, hcf, hnb⟩ := hcf_and
    refine ⟨hf, (fun h => by rw [hcf] at h; cases h), ?_⟩
    have hbid : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
    have hm1 : m1 = (m.alloc _ _ .rw .stack _ _ hsz hal hba).2 := (congrArg Prod.snd halloc).symm
    subst hbid
    have hnb1 : ∀ b blk, m0.blocks b = none → m1.blocks b = some blk →
        (b ∈ (m.nextBlock :: blks) ++ contStackBlks k ∧ blk.kind = .stack) ∨
        allowed b ∨ (blk.kind = .global ∧ blk.perm = .ro) := by
      intro b blk h0 hb
      rw [hm1] at hb
      by_cases hEq : b = m.nextBlock
      · subst hEq
        rw [alloc_blocks_eq, Option.some.injEq] at hb; subst hb
        exact .inl ⟨by simp, rfl⟩
      · rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hEq] at hb
        rcases hnb b blk h0 hb with ⟨hmem, hk⟩ | hall | hro
        · exact .inl ⟨by simp [List.mem_append] at hmem ⊢; exact .inr hmem, hk⟩
        · exact .inr (.inl hall)
        · exact .inr (.inr hro)
    cases init? with
    | none => subst hwr; exact hnb1
    | some rv =>
      obtain ⟨r, hwp⟩ := hwr
      exact newBlocks_of_meta hnb1 (writePlace_blocks_meta hwp)
  | _, _, .call_internal (fs := fs) (ctx := ctx) (k := k) hd hfn hco hpush =>
    intro hinv
    obtain ⟨ctrl, rfl, hctrl⟩ := stepDet_callFn_inv hd
    obtain ⟨hf, htop, hnb⟩ := hinv
    have hcf_top : contHasCallFrame k = false → fs = [] ∧ ctx = .returnVal := by
      intro hno
      have ht := htop hno
      rcases hctrl with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        (cases fs <;> cases ctx <;> first | exact ⟨rfl, rfl⟩ | cases ht)
    refine ⟨⟨hf, hcf_top⟩, fun h => by simp [contHasCallFrame] at h, ?_⟩
    obtain ⟨_, hmeta⟩ := pushCallParams_inv hpush
    intro b blk' h0 hb'
    rcases hmeta b blk' hb' with ⟨blk, hb, hk, hp⟩ | ⟨hmem, hst⟩
    · rcases hnb b blk h0 hb with ⟨hmem, hst⟩ | hall | ⟨hg, hr⟩
      · exact .inl ⟨by simp [contStackBlks, List.mem_append] at hmem ⊢; exact .inr hmem, hk.trans hst⟩
      · exact .inr (.inl hall)
      · exact .inr (.inr ⟨hk.trans hg, hp.trans hr⟩)
    · exact .inl ⟨by simp [contStackBlks, List.mem_append]; exact .inl hmem, hst⟩
  | _, _, .call_ext (sym := sym) (coerced := coerced) (fs := fs) (ctx := ctx) (m := m) (os := os) (out := out) hd hnfn hsig hco hok =>
    intro hinv
    obtain ⟨ctrl, rfl, hctrl⟩ := stepDet_callFn_inv hd
    obtain ⟨hf, htop, hnb⟩ := hinv
    cases out with
    | ub => trivial
    | ok rv m' os' =>
      refine ⟨hf, ?_, ?_⟩
      · intro hno
        have ht := htop hno
        rcases hctrl with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
          (cases fs <;> cases ctx <;> first | trivial | cases ht)
      · intro b blk' h0 hb'
        rcases hext sym coerced m os rv m' os' hok b blk' hb' with ⟨blk, hb, hk, hp⟩ | hall | hro
        · rcases hnb b blk h0 hb with ⟨hmem, hst⟩ | hall | ⟨hg, hr⟩
          · exact .inl ⟨hmem, hk.trans hst⟩
          · exact .inr (.inl hall)
          · exact .inr (.inr ⟨hk.trans hg, hp.trans hr⟩)
        · exact .inr (.inl hall)
        · exact .inr (.inr hro)
  | s1, s2, .det hd =>
    intro hinv
    have hcls := stepDet_classify hd
    revert hinv
    generalize hd_eq : DetStep.next s2 = d at hcls
    revert hd_eq
    match s1, d, hcls with
    | _, _, .readUndefInt .. | _, _, .allocStr | _, _, .callFnF | _, _, .callArgF
    | _, _, .retVarInit | _, _, .stmtDeclsNone .. =>
      intro hd_eq _; cases hd_eq
    | _, _, .retReturnVoid (m := m) (blks := blks) (k := k) _
    | _, _, .retReturnVal (m := m) (blks := blks) (k := k) _ _
    | _, _, .retReturnStruct (m := m) (blks := blks) (k := k) _ _ =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      cases hu : unwindReturn m blks k with
      | some res =>
        rcases res with ⟨re, rb, rt, m', fs', rctx', rk⟩
        obtain ⟨hfrk, htoprk, hnbrk⟩ := unwindReturn_inv hf hnb hu
        refine ⟨hfrk, fun hno => ?_, hnbrk⟩
        obtain ⟨rfl, rfl⟩ := htoprk hno; trivial
      | none =>
        have hno := unwindReturn_none_no_cf hu
        have hsb := framedTop_stackBlks_of_no_cf hf hno
        have hnb' := newBlocks_freeStack (rest := []) (by simpa [hsb] using hnb)
        intro b blk h0 hb
        rcases hnb' b blk h0 hb with ⟨hm, _⟩ | hall | hro
        · cases hm
        · exact .inl hall
        · exact .inr hro
    | _, _, .retWhileCond (k := k) (b := b) _
    | _, _, .retDoWhileCond (k := k) (b := b) _
    | _, _, .retForCond (k := k) (b := b) _ =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
      cases b
      · exact ⟨hf, (fun h => by rw [hcf] at h; cases h), hnb⟩
      · exact ⟨⟨hcf, hf⟩, (fun h => by simp [contHasCallFrame, hcf] at h), hnb⟩
    | _, _, .retForStep (rv := rv) (c? := c?) (k := k) =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with
        | true => rfl
        | false => have ht := htop hc; cases rv <;> cases ht
      cases c?
      · exact ⟨⟨hcf, hf⟩, (fun h => by simp [contHasCallFrame, hcf] at h), hnb⟩
      · exact ⟨hf, (fun h => by rw [hcf] at h; cases h), hnb⟩
    | _, _, .retSwitchScrut (k := k) _ =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
      split
      · exact ⟨⟨hcf, hf⟩, (fun h => by simp [contHasCallFrame, hcf] at h), hnb⟩
      · exact ⟨hf, (fun h => by rw [hcf] at h; cases h), hnb⟩
    | _, _, .exprPure (es := es) (k := k) hp =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with
        | true => rfl
        | false =>
          exfalso
          have ht := htop hc
          cases es with
          | eval _ _ _ => exact ht
          | ret rv fs =>
            cases fs with
            | nil =>
              cases rv with
              | rval v _ => cases v <;> cases hp
              | lval _ _ _ | structVal _ _ => cases hp
            | cons f rest =>
              cases f <;> cases rv <;> unfold stepExprPure at hp <;> dsimp only at hp
              all_goals try exact ht
              · rename_i args v _; cases v <;> cases args <;> (try cases hp) <;> exact ht
              · rename_i _ _ _ todo _ _; cases todo <;> (try cases hp) <;> exact ht
      exact ⟨hf, (fun h => by rw [hcf] at h; cases h),
        newBlocks_of_meta hnb (stepExprPure_blocks_meta hp)⟩
    | _, _, .nopStmtsCons =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      exact ⟨hf, (fun h => by simp [contHasCallFrame, hf.1] at h), hnb⟩
    | _, _, .nopStmtsNil | _, _, .nopSwitch =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      exact ⟨hf.2, (fun h => by rw [hf.1] at h; cases h), hnb⟩
    | _, _, .nopBlockEnd =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      exact ⟨hf.2, (fun h => by rw [hf.1] at h; cases h),
        newBlocks_freeStack (by simpa [contStackBlks] using hnb)⟩
    | _, _, .nopLoop (c? := c?) (stp? := stp?) (isDo := isDo) =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      unfold loopNext
      cases isDo <;> cases stp? <;> cases c? <;>
        first
        | exact ⟨hf.2, (fun h => by rw [hf.1] at h; cases h), hnb⟩
        | exact ⟨hf, (fun h => by simp [contHasCallFrame, hf.1] at h), hnb⟩
    | _, _, .nopStop =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨_, htop, _⟩ := hinv
      exact False.elim (htop rfl)
    | _, _, .nopCallFrame =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      refine ⟨hf.1, fun hno => ?_, newBlocks_freeStack (by simpa [contStackBlks] using hnb)⟩
      obtain ⟨rfl, rfl⟩ := hf.2 hno; trivial
    | _, _, .stmtBlockCons (tl := tl) (env := env) (blks := blks) (k := k) =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
      have hf' : contFramedTop (if tl.isEmpty then .blockEnd env blks k else .stmts tl (.blockEnd env blks k)) := by
        split <;> simp [contFramedTop, contHasCallFrame, hcf, hf]
      have hcf' : contHasCallFrame (if tl.isEmpty then .blockEnd env blks k else .stmts tl (.blockEnd env blks k)) = true := by
        split <;> simp [contHasCallFrame, hcf]
      have hsb' : ([] : List BlockId) ++ contStackBlks (if tl.isEmpty then .blockEnd env blks k else .stmts tl (.blockEnd env blks k)) = blks ++ contStackBlks k := by
        split <;> simp [contStackBlks]
      exact ⟨hf', (fun h => by rw [hcf'] at h; cases h), by rw [hsb']; exact hnb⟩
    | _, _, .stmtDoWhile (k := k) | _, _, .stmtForNone (k := k) =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
      exact ⟨⟨hcf, hf⟩, (fun h => by simp [contHasCallFrame, hcf] at h), hnb⟩
    | _, _, .stmtBreak hu =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      obtain ⟨hcf', hf', hnb'⟩ := unwindBreak_inv hf hnb hu
      exact ⟨hf', (fun h => by rw [hcf'] at h; cases h), hnb'⟩
    | _, _, .stmtContinue (c? := c?) (stp? := stp?) (isDo := isDo) hu =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      obtain ⟨hcf', hf', hnb'⟩ := unwindContinue_inv hf hnb hu
      unfold loopNext
      cases isDo <;> cases stp? <;> cases c? <;>
        first
        | exact ⟨hf', (fun h => by rw [hcf'] at h; cases h), hnb'⟩
        | exact ⟨⟨hcf', hf'⟩, (fun h => by simp [contHasCallFrame, hcf'] at h), hnb'⟩
    | _, _, .stmtGoto hg =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, _, hnb⟩ := hinv
      obtain ⟨hcf', hf', hnb'⟩ := gotoInCont_inv hf hnb hg
      exact ⟨hf', (fun h => by rw [hcf'] at h; cases h), hnb'⟩
    | _, _, .stmtReturnNone (blks := blks) (m := m) (k := k) _ =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
      cases hu : unwindReturn m blks k with
      | some res =>
        rcases res with ⟨re, rb, rt, m', fs', rctx', rk⟩
        obtain ⟨hfrk, htoprk, hnbrk⟩ := unwindReturn_inv hf hnb hu
        refine ⟨hfrk, fun hno => ?_, hnbrk⟩
        obtain ⟨rfl, rfl⟩ := htoprk hno; trivial
      | none =>
        have hno := unwindReturn_none_no_cf hu
        rw [hcf] at hno; cases hno
    | _, _, .retDiscard (rv := rv) (k := k) =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with
        | true => rfl
        | false => have ht := htop hc; cases rv <;> cases ht
      exact ⟨hf, (fun h => by rw [hcf] at h; cases h), hnb⟩
    | _, _, .retBranch (k := k) _ | _, _, .stmtExpr (k := k)
    | _, _, .stmtDecl (k := k) | _, _, .stmtDeclsNil (k := k) | _, _, .stmtDeclsStatic (k := k) _
    | _, _, .stmtDeclsExpr (k := k) _ _ | _, _, .stmtDeclsInit (k := k) _ _ _ | _, _, .stmtFallthrough (k := k) | _, _, .stmtBlockNil (k := k) | _, _, .stmtIf (k := k)
    | _, _, .stmtWhile (k := k) | _, _, .stmtForInit (k := k) | _, _, .stmtForCond (k := k)
    | _, _, .stmtSwitch (k := k) | _, _, .stmtCase (k := k) | _, _, .stmtDefault (k := k)
    | _, _, .stmtLabel (k := k) | _, _, .stmtReturnSome (k := k) =>
      intro hd_eq hinv; cases hd_eq
      obtain ⟨hf, htop, hnb⟩ := hinv
      have hcf : contHasCallFrame k = true := by
        cases hc : contHasCallFrame k with | true => rfl | false => exact False.elim (htop hc)
      exact ⟨hf, (fun h => by rw [hcf] at h; cases h), hnb⟩

/-- Starting from a top-level call state with empty stack (`blks = []`) and `k = .stop rt`,
if external calls satisfy `ExtNewBlocksOk ext allowed`, then every block newly allocated in
the returned state `m'` outside `allowed` is a read-only global (e.g. a string literal). -/
theorem star_new_blocks_ok {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {allowed : BlockSet} (hext : ExtNewBlocksOk ext allowed)
    {s0 : RunState} {f : String} {fnTy : CTy} {argVals : List (Val × CTy)}
    {env : Env} {m : Mem} {os : OSState} {rt : CTy}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop rt)))
    {ret : Val} {m' : Mem} {os' : OSState}
    (hstar : Star (Step prog cfg ext) s0 (.returned ret m' os')) :
    ∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
      blk.kind = .global ∧ blk.perm = .ro := by
  obtain ⟨ctrl, rfl, hctrl⟩ := stepDet_callFn_inv hd
  have hinit : NewBlocksInv m allowed (.running ctrl env [] m os (.stop rt)) := by
    refine ⟨trivial, fun _ => ?_, fun b blk h0 hb => by rw [h0] at hb; cases hb⟩
    rcases hctrl with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> trivial
  have hgen : ∀ sf, Star (Step prog cfg ext) (.running ctrl env [] m os (.stop rt)) sf →
      NewBlocksInv m allowed sf := by
    intro sf hst
    induction hst with
    | refl => exact hinit
    | tail _ hs ih => exact newBlocksInv_step hext ih hs
  have hfin : NewBlocksInv m allowed (.returned ret m' os') := hgen _ hstar
  intro b blk h0 hb hna
  rcases hfin b blk h0 hb with hall | hro
  · exact False.elim (hna hall)
  · exact hro

/-! ## 5. Observer Continuation Simulation -/

/-- Replace the bottom-most `.stop _` continuation with `rep`. -/
private def contReplaceStop (rep : Cont) : Cont → Cont
  | .stop _ => rep
  | .stmts ss k => .stmts ss (contReplaceStop rep k)
  | .blockEnd e b k => .blockEnd e b (contReplaceStop rep k)
  | .loop c s body d k => .loop c s body d (contReplaceStop rep k)
  | .switchCont k => .switchCont (contReplaceStop rep k)
  | .callFrame re rb rt body fs ctx k => .callFrame re rb rt body fs ctx (contReplaceStop rep k)

private theorem topRetTy_replaceStop (k : Cont) {rep1 rep2 : Cont}
    (heq : rep1.topRetTy = rep2.topRetTy) :
    (contReplaceStop rep1 k).topRetTy = (contReplaceStop rep2 k).topRetTy := by
  induction k with
  | stop _ => exact heq
  | callFrame _ _ _ _ _ _ _ => rfl
  | stmts _ _ ih | blockEnd _ _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih

private theorem unwindBreak_replaceStop (m : Mem) (env : Env) (blks : List BlockId) (k : Cont)
    {rep : Cont} (hrep : ∀ m' e' b', unwindBreak m' e' b' rep = none) :
    unwindBreak m env blks (contReplaceStop rep k) =
      (unwindBreak m env blks k).map (fun (e', b', m', k') => (e', b', m', contReplaceStop rep k')) := by
  induction k generalizing m env blks with
  | stop _ => simp [contReplaceStop, unwindBreak, hrep]
  | callFrame _ _ _ _ _ _ _ => simp [contReplaceStop, unwindBreak]
  | stmts _ rest ih => exact ih m env blks
  | blockEnd se sb rest ih => exact ih (m.freeStack blks) se sb
  | loop _ _ _ _ rest _ | switchCont rest _ => simp [contReplaceStop, unwindBreak]

private theorem unwindContinue_replaceStop (m : Mem) (env : Env) (blks : List BlockId) (k : Cont)
    {rep : Cont} (hrep : ∀ m' e' b', unwindContinue m' e' b' rep = none) :
    unwindContinue m env blks (contReplaceStop rep k) =
      (unwindContinue m env blks k).map
        (fun (c?, stp?, b, d, e', b', m', k') => (c?, stp?, b, d, e', b', m', contReplaceStop rep k')) := by
  induction k generalizing m env blks with
  | stop _ => simp [contReplaceStop, unwindContinue, hrep]
  | callFrame _ _ _ _ _ _ _ => simp [contReplaceStop, unwindContinue]
  | stmts _ rest ih | switchCont rest ih => exact ih m env blks
  | blockEnd se sb rest ih => exact ih (m.freeStack blks) se sb
  | loop _ _ _ _ rest _ => simp [contReplaceStop, unwindContinue]

mutual
private theorem findInStmts_replaceStop (lbl : String) (env : Env) (blks : List BlockId)
    (kBlk : Cont) (ss : List CStmt) (rep : Cont) :
    findInStmts lbl env blks (contReplaceStop rep kBlk) ss =
      (findInStmts lbl env blks kBlk ss).map (fun (s', e', b', k') => (s', e', b', contReplaceStop rep k')) := by
  cases ss with
  | nil => rfl
  | cons hd tl =>
    simp only [findInStmts]
    have hif : (if tl.isEmpty then contReplaceStop rep kBlk else .stmts tl (contReplaceStop rep kBlk)) =
        contReplaceStop rep (if tl.isEmpty then kBlk else .stmts tl kBlk) := by
      split <;> rfl
    rw [hif, findInStmt_replaceStop]
    cases findInStmt lbl env blks hd (if tl.isEmpty then kBlk else .stmts tl kBlk) with
    | some _ => rfl
    | none => exact findInStmts_replaceStop lbl env blks kBlk tl rep

private theorem findInStmt_replaceStop (lbl : String) (env : Env) (blks : List BlockId)
    (s : CStmt) (k : Cont) (rep : Cont) :
    findInStmt lbl env blks s (contReplaceStop rep k) =
      (findInStmt lbl env blks s k).map (fun (s', e', b', k') => (s', e', b', contReplaceStop rep k')) := by
  cases s with
  | labelStmt l body =>
    change (if l == lbl then some (body, env, blks, contReplaceStop rep k)
            else findInStmt lbl env blks body (contReplaceStop rep k)) =
      (if l == lbl then some (body, env, blks, k) else findInStmt lbl env blks body k).map
        (fun (s', e', b', k') => (s', e', b', contReplaceStop rep k'))
    split
    · rfl
    · exact findInStmt_replaceStop lbl env blks body k rep
  | block ss =>
    exact findInStmts_replaceStop lbl env [] (.blockEnd env blks k) ss rep
  | ifStmt _ t f? =>
    rw [findInStmt_if, findInStmt_if, findInStmt_replaceStop lbl env blks t k rep]
    cases findInStmt lbl env blks t k with
    | some _ => rfl
    | none =>
      cases f? with
      | none => rfl
      | some f => exact findInStmt_replaceStop lbl env blks f k rep
  | whileStmt c body =>
    exact findInStmt_replaceStop lbl env blks body (.loop (some c) none body false k) rep
  | doWhileStmt body c =>
    exact findInStmt_replaceStop lbl env blks body (.loop (some c) none body true k) rep
  | forStmt _ c? stp? body =>
    exact findInStmt_replaceStop lbl env blks body (.loop c? stp? body false k) rep
  | switchStmt _ body =>
    exact findInStmt_replaceStop lbl env blks body (.switchCont k) rep
  | caseStmt _ body | defaultStmt body =>
    exact findInStmt_replaceStop lbl env blks body k rep
  | nop | fallthrough | asmStmt _ _ _ _ | expr _ | decl _ | decls _ | breakStmt | continueStmt | gotoStmt _ | returnStmt _ =>
    rfl
end

private theorem gotoInCont_replaceStop (lbl : String) (m : Mem) (env : Env)
    (blks : List BlockId) (k : Cont)
    {re : Env} {rb : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs1 fs2 : List ExprFrame} {ctx1 ctx2 : ExprCtx} {r1 r2 : Cont} :
    let k0 := Cont.callFrame re rb rt fnBody fs1 ctx1 r1
    let k0' := Cont.callFrame re rb rt fnBody fs2 ctx2 r2
    ∀ s' e' b' m' k',
      gotoInCont lbl m env blks (contReplaceStop k0 k) = some (s', e', b', m', k') →
      ∃ ku, k' = contReplaceStop k0 ku ∧
        gotoInCont lbl m env blks (contReplaceStop k0' k) = some (s', e', b', m', contReplaceStop k0' ku) := by
  intro k0 k0'
  induction k generalizing m env blks with
  | stop _ =>
    intro s' e' b' m' k' hg
    simp only [contReplaceStop] at hg ⊢
    dsimp only [k0, k0'] at hg ⊢
    simp only [gotoInCont] at hg ⊢
    have h1 := findInStmt_replaceStop lbl env blks fnBody (.stop rt) k0
    have h2 := findInStmt_replaceStop lbl env blks fnBody (.stop rt) k0'
    simp only [contReplaceStop] at h1 h2
    dsimp only [k0, k0'] at h1 h2
    rw [h1] at hg; rw [h2]
    cases hm : findInStmt lbl env blks fnBody (.stop rt) with
    | none => rw [hm] at hg; cases hg
    | some res =>
      rcases res with ⟨s1, e1, b1, ku⟩
      rw [hm] at hg; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨ku, rfl, rfl⟩
  | stmts ss rest ih =>
    intro s' e' b' m' k' hg
    simp only [contReplaceStop, gotoInCont] at hg ⊢
    rw [findInStmts_replaceStop] at hg; rw [findInStmts_replaceStop]
    cases hm : findInStmts lbl env blks rest ss with
    | some res =>
      rcases res with ⟨s1, e1, b1, ku⟩
      rw [hm] at hg; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨ku, rfl, rfl⟩
    | none =>
      rw [hm] at hg; simp only [Option.map_none] at hg ⊢
      exact ih (m := m) (env := env) (blks := blks) s' e' b' m' k' hg
  | blockEnd se sb rest ih =>
    intro s' e' b' m' k' hg
    simp only [contReplaceStop, gotoInCont] at hg ⊢
    exact ih (m := m.freeStack blks) (env := se) (blks := sb) s' e' b' m' k' hg
  | loop c? stp? body isDo rest ih =>
    intro s' e' b' m' k' hg
    simp only [contReplaceStop, gotoInCont] at hg ⊢
    have h1 := findInStmt_replaceStop lbl env blks body (.loop c? stp? body isDo rest) k0
    have h2 := findInStmt_replaceStop lbl env blks body (.loop c? stp? body isDo rest) k0'
    simp only [contReplaceStop] at h1 h2
    rw [h1] at hg; rw [h2]
    cases hm : findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some res =>
      rcases res with ⟨s1, e1, b1, ku⟩
      rw [hm] at hg; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨ku, rfl, rfl⟩
    | none =>
      rw [hm] at hg; simp only [Option.map_none] at hg ⊢
      exact ih (m := m) (env := env) (blks := blks) s' e' b' m' k' hg
  | switchCont rest ih =>
    intro s' e' b' m' k' hg
    simp only [contReplaceStop, gotoInCont] at hg ⊢
    exact ih (m := m) (env := env) (blks := blks) s' e' b' m' k' hg
  | callFrame re' rb' rt' fnBody' fs' ctx' rest _ =>
    intro s' e' b' m' k' hg
    simp only [contReplaceStop, gotoInCont] at hg ⊢
    have h1 := findInStmt_replaceStop lbl env blks fnBody' (.callFrame re' rb' rt' fnBody' fs' ctx' rest) k0
    have h2 := findInStmt_replaceStop lbl env blks fnBody' (.callFrame re' rb' rt' fnBody' fs' ctx' rest) k0'
    simp only [contReplaceStop] at h1 h2
    rw [h1] at hg; rw [h2]
    cases hm : findInStmt lbl env blks fnBody' (.callFrame re' rb' rt' fnBody' fs' ctx' rest) with
    | none => rw [hm] at hg; cases hg
    | some res =>
      rcases res with ⟨s1, e1, b1, ku⟩
      rw [hm] at hg; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨ku, rfl, rfl⟩

private theorem unwindReturn_replaceStop (m : Mem) (blks : List BlockId) (k : Cont)
    {re : Env} {rb : List BlockId} {rt : CTy} {fnBody : CStmt}
    {fs1 fs2 : List ExprFrame} {ctx1 ctx2 : ExprCtx} {r1 r2 : Cont} :
    let k0 := Cont.callFrame re rb rt fnBody fs1 ctx1 r1
    let k0' := Cont.callFrame re rb rt fnBody fs2 ctx2 r2
    (∃ re' rb' rt' m' fs' ctx' rk',
      unwindReturn m blks (contReplaceStop k0 k) = some (re', rb', rt', m', fs', ctx', contReplaceStop k0 rk') ∧
      unwindReturn m blks (contReplaceStop k0' k) = some (re', rb', rt', m', fs', ctx', contReplaceStop k0' rk')) ∨
    (∃ m',
      unwindReturn m blks (contReplaceStop k0 k) = some (re, rb, rt, m', fs1, ctx1, r1) ∧
      unwindReturn m blks (contReplaceStop k0' k) = some (re, rb, rt, m', fs2, ctx2, r2)) := by
  intro k0 k0'
  induction k generalizing m blks with
  | stop _ =>
    exact .inr ⟨m.freeStack blks, rfl, rfl⟩
  | stmts _ rest ih | loop _ _ _ _ rest ih | switchCont rest ih =>
    exact ih m blks
  | blockEnd _ sb rest ih =>
    exact ih (m.freeStack blks) sb
  | callFrame re' rb' rt' fnBody' fs' ctx' rest _ =>
    exact .inl ⟨re', rb', rt', m.freeStack blks, fs', ctx', rest, rfl, rfl⟩

/-- Simulation relation pairing an execution of a call returning to `.stop rt` with the
same execution returning to the observer frame `fs_obs` and `.stop .void`. -/
private inductive ObsRel (rt : CTy) (env : Env) (fs_obs : List ExprFrame) (k0 k0_obs : Cont) :
    RunState → RunState → Prop where
  | inside (ctrl : Control) (e : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont) :
      ObsRel rt env fs_obs k0 k0_obs
        (.running ctrl e blks m os (contReplaceStop k0 k))
        (.running ctrl e blks m os (contReplaceStop k0_obs k))
  | afterRet (rv : Val) (ty : CTy) (m : Mem) (os : OSState) :
      ObsRel rt env fs_obs k0 k0_obs
        (.running (.expr (.ret (.rval rv ty) []) .returnVal []) env [] m os (.stop rt))
        (.running (.expr (.ret (.rval rv ty) fs_obs) .returnVal []) env [] m os (.stop .void))
  | afterRetStruct (bs : List MemByte) (ty : CTy) (m : Mem) (os : OSState) :
      ObsRel rt env fs_obs k0 k0_obs
        (.running (.expr (.ret (.structVal bs ty) []) .returnVal []) env [] m os (.stop rt))
        (.running (.expr (.ret (.structVal bs ty) fs_obs) .returnVal []) env [] m os (.stop .void))

private theorem obsRel_step {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {rt fnRetTy : CTy} {env : Env} {fnBody : CStmt} {fs_obs : List ExprFrame}
    {s1 s2 t1 : RunState}
    (hrel : ObsRel rt env fs_obs
      (.callFrame env [] fnRetTy fnBody [] .returnVal (.stop rt))
      (.callFrame env [] fnRetTy fnBody fs_obs .returnVal (.stop .void)) s1 t1)
    (hstep : Step prog cfg ext s1 s2) :
    s2 = .ub ∨
    (∃ t2, Step prog cfg ext t1 t2 ∧
      ObsRel rt env fs_obs
        (.callFrame env [] fnRetTy fnBody [] .returnVal (.stop rt))
        (.callFrame env [] fnRetTy fnBody fs_obs .returnVal (.stop .void)) s2 t2) ∨
    (∃ ret m' os' rv ty, s2 = .returned ret m' os' ∧ castVal m' rt rv = some ret ∧
      t1 = .running (.expr (.ret (.rval rv ty) fs_obs) .returnVal []) env [] m' os' (.stop .void)) ∨
    (∃ bs ty m' os', s2 = .returned .undef m' os' ∧
      t1 = .running (.expr (.ret (.structVal bs ty) fs_obs) .returnVal []) env [] m' os' (.stop .void)) := by
  let k0 := Cont.callFrame env [] fnRetTy fnBody [] .returnVal (.stop rt)
  let k0_obs := Cont.callFrame env [] fnRetTy fnBody fs_obs .returnVal (.stop .void)
  cases hrel with
  | afterRetStruct bs ty m os =>
    have hfs : m.freeStack [] = m := by cases m; rfl
    cases hstep with
    | det_ub _ | localDecl_ub _ | call_internal_ub _ | call_ext_ub _ => exact .inl rfl
    | det hd' =>
      unfold stepDet at hd'; dsimp only [Cont.topRetTy, unwindReturn] at hd'
      cases hq : rt.unqual <;> simp only [hq] at hd' <;> try cases hd'
      all_goals (
        by_cases hlen : (bs.length == sizeofTy prog.tags rt) = true
        · simp only [hlen, ↓reduceIte, Option.some.injEq, DetStep.next.injEq] at hd'
          subst hd'; rw [hfs]
          exact .inr (.inr (.inr ⟨bs, ty, m, os, rfl, rfl⟩))
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hd'; cases hd')
    | readUndefInt hd' _ | strLit hd' _ _ | localDecl hd' _ _ _ _ _
    | call_internal hd' _ _ _ | call_ext hd' _ _ _ _ =>
      unfold stepDet at hd'; dsimp only [Cont.topRetTy, unwindReturn] at hd'
      cases hq : rt.unqual <;> simp only [hq] at hd' <;>
        first | cases hd' | (by_cases hlen : (bs.length == sizeofTy prog.tags rt) = true <;> simp [hlen] at hd')
  | afterRet rv ty m os =>
    have hd : stepDet prog cfg (.running (.expr (.ret (.rval rv ty) []) .returnVal []) env [] m os (.stop rt)) =
        if rt.isVoid then some (.next (.returned .void (m.freeStack []) os))
        else (castVal m rt rv).map fun cv => .next (.returned cv (m.freeStack []) os) :=
      stepDet_returnVal_stop rv ty rt [] env [] m os
    have hfs : m.freeStack [] = m := by cases m; rfl
    rw [hfs] at hd
    cases hstep with
    | det_ub _ | localDecl_ub _ | call_internal_ub _ | call_ext_ub _ => exact .inl rfl
    | det hd' =>
      rw [hd] at hd'
      by_cases hv : rt.isVoid = true
      · simp only [hv, ↓reduceIte, Option.some.injEq, DetStep.next.injEq] at hd'
        subst hd'
        exact .inr (.inr (.inl ⟨.void, m, os, rv, ty, rfl, castVal_of_isVoid m hv rv, rfl⟩))
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd'
        rcases hd' with ⟨cv, hcv, hnext⟩; cases hnext
        exact .inr (.inr (.inl ⟨cv, m, os, rv, ty, rfl, hcv, rfl⟩))
    | readUndefInt hd' _ | strLit hd' _ _ | localDecl hd' _ _ _ _ _
    | call_internal hd' _ _ _ | call_ext hd' _ _ _ _ =>
      rw [hd] at hd'
      split at hd'
      · cases hd'
      · simp only [Option.map_eq_some_iff] at hd'
        rcases hd' with ⟨_, _, h1⟩; cases h1
  | inside ctrl e blks m os k =>
    generalize hs1_eq : RunState.running ctrl e blks m os (contReplaceStop k0 k) = s1 at hstep
    revert hs1_eq
    match s1, s2, hstep with
    | _, _, .det_ub _ | _, _, .localDecl_ub .. | _, _, .call_internal_ub .. | _, _, .call_ext_ub .. =>
      intro _; exact .inl rfl
    | s1, _, .readUndefInt (ik := ik) (rty := rty) (fs := fs) (ctx := ctx) (mods := mods) hd v =>
      intro hs1_eq
      have hcls := stepDet_classify hd
      revert hs1_eq
      generalize hd_eq : DetStep.readUndefInt ik rty fs ctx mods _ _ _ _ _ = d at hcls
      revert hd_eq
      match s1, d, hcls with
      | _, _, .readUndefInt (b := b) (off := off) (pty := pty) hnone hu =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .rval :: fs)) ctx mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.readUndefInt ik rty fs ctx mods e blks m os (contReplaceStop k0_obs k)) := by
          unfold stepDet; dsimp only; rw [hnone, hu]; rfl
        rw [← hkfull]
        exact .inr (.inl ⟨_, .readUndefInt hd_obs v, .inside _ _ _ _ _ k⟩)
      | _, _, .allocStr | _, _, .callFnF | _, _, .callArgF | _, _, .retDiscard
      | _, _, .retReturnVoid .. | _, _, .retReturnVal .. | _, _, .retReturnStruct .. | _, _, .retBranch ..
      | _, _, .retWhileCond .. | _, _, .retDoWhileCond .. | _, _, .retForCond ..
      | _, _, .retForStep | _, _, .retVarInit | _, _, .retSwitchScrut ..
      | _, _, .exprPure .. | _, _, .nopStmtsCons | _, _, .nopStmtsNil | _, _, .nopSwitch
      | _, _, .nopBlockEnd | _, _, .nopLoop | _, _, .nopStop | _, _, .nopCallFrame
      | _, _, .stmtExpr | _, _, .stmtDecl | _, _, .stmtDeclsNil | _, _, .stmtDeclsStatic ..
      | _, _, .stmtDeclsNone .. | _, _, .stmtDeclsExpr .. | _, _, .stmtDeclsInit .. | _, _, .stmtFallthrough | _, _, .stmtBlockNil
      | _, _, .stmtBlockCons | _, _, .stmtIf | _, _, .stmtWhile | _, _, .stmtDoWhile
      | _, _, .stmtForInit | _, _, .stmtForCond | _, _, .stmtForNone | _, _, .stmtSwitch
      | _, _, .stmtCase | _, _, .stmtDefault | _, _, .stmtLabel | _, _, .stmtBreak ..
      | _, _, .stmtContinue .. | _, _, .stmtGoto .. | _, _, .stmtReturnNone ..
      | _, _, .stmtReturnSome =>
        intro hd_eq _; cases hd_eq
    | s1, _, .strLit hd hsz halloc =>
      intro hs1_eq
      have hcls := stepDet_classify hd
      revert hs1_eq
      generalize hd_eq : DetStep.allocStr _ _ _ _ _ _ _ _ _ = d at hcls
      revert hd_eq
      match s1, d, hcls with
      | _, _, .allocStr =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        exact .inr (.inl ⟨_, .strLit rfl hsz halloc, .inside _ _ _ _ _ k⟩)
      | _, _, .readUndefInt .. | _, _, .callFnF | _, _, .callArgF | _, _, .retDiscard
      | _, _, .retReturnVoid .. | _, _, .retReturnVal .. | _, _, .retReturnStruct .. | _, _, .retBranch ..
      | _, _, .retWhileCond .. | _, _, .retDoWhileCond .. | _, _, .retForCond ..
      | _, _, .retForStep | _, _, .retVarInit | _, _, .retSwitchScrut ..
      | _, _, .exprPure .. | _, _, .nopStmtsCons | _, _, .nopStmtsNil | _, _, .nopSwitch
      | _, _, .nopBlockEnd | _, _, .nopLoop | _, _, .nopStop | _, _, .nopCallFrame
      | _, _, .stmtExpr | _, _, .stmtDecl | _, _, .stmtDeclsNil | _, _, .stmtDeclsStatic ..
      | _, _, .stmtDeclsNone .. | _, _, .stmtDeclsExpr .. | _, _, .stmtDeclsInit .. | _, _, .stmtFallthrough | _, _, .stmtBlockNil
      | _, _, .stmtBlockCons | _, _, .stmtIf | _, _, .stmtWhile | _, _, .stmtDoWhile
      | _, _, .stmtForInit | _, _, .stmtForCond | _, _, .stmtForNone | _, _, .stmtSwitch
      | _, _, .stmtCase | _, _, .stmtDefault | _, _, .stmtLabel | _, _, .stmtBreak ..
      | _, _, .stmtContinue .. | _, _, .stmtGoto .. | _, _, .stmtReturnNone ..
      | _, _, .stmtReturnSome =>
        intro hd_eq _; cases hd_eq
    | s1, _, .localDecl (d := decl) (rest := rest) hd hsz hal hba halloc hwr =>
      intro hs1_eq
      have hcls := stepDet_classify hd
      revert hs1_eq
      generalize hd_eq : DetStep.allocLocal decl _ rest _ _ _ _ _ = d at hcls
      revert hd_eq
      match s1, d, hcls with
      | _, _, .retVarInit (rv := rv) (mods := mods) =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        have hd_obs : stepDet prog cfg (.running (.expr (.ret rv []) (.varInit decl rest) mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.allocLocal decl (some rv) rest e blks m os (contReplaceStop k0_obs k)) := by
          cases rv with | rval v _ => cases v <;> rfl | _ => rfl
        rw [← hkfull]
        exact .inr (.inl ⟨_, .localDecl hd_obs hsz hal hba halloc hwr, .inside _ _ _ _ _ k⟩)
      | _, _, .stmtDeclsNone hs hi =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        have hd_obs : stepDet prog cfg (.running (.stmt (.decls (decl :: rest))) e blks m os (contReplaceStop k0_obs k)) =
            some (.allocLocal decl none rest e blks m os (contReplaceStop k0_obs k)) := by
          unfold stepDet; dsimp only; simp [hs, hi]
        rw [← hkfull]
        exact .inr (.inl ⟨_, .localDecl hd_obs hsz hal hba halloc hwr, .inside _ _ _ _ _ k⟩)
      | _, _, .readUndefInt .. | _, _, .allocStr | _, _, .callFnF | _, _, .callArgF
      | _, _, .retDiscard | _, _, .retReturnVoid .. | _, _, .retReturnVal .. | _, _, .retReturnStruct ..
      | _, _, .retBranch .. | _, _, .retWhileCond .. | _, _, .retDoWhileCond ..
      | _, _, .retForCond .. | _, _, .retForStep | _, _, .retSwitchScrut ..
      | _, _, .exprPure .. | _, _, .nopStmtsCons | _, _, .nopStmtsNil | _, _, .nopSwitch
      | _, _, .nopBlockEnd | _, _, .nopLoop | _, _, .nopStop | _, _, .nopCallFrame
      | _, _, .stmtExpr | _, _, .stmtDecl | _, _, .stmtDeclsNil | _, _, .stmtDeclsStatic ..
      | _, _, .stmtDeclsExpr .. | _, _, .stmtDeclsInit .. | _, _, .stmtFallthrough | _, _, .stmtBlockNil | _, _, .stmtBlockCons
      | _, _, .stmtIf | _, _, .stmtWhile | _, _, .stmtDoWhile | _, _, .stmtForInit
      | _, _, .stmtForCond | _, _, .stmtForNone | _, _, .stmtSwitch | _, _, .stmtCase
      | _, _, .stmtDefault | _, _, .stmtLabel | _, _, .stmtBreak .. | _, _, .stmtContinue ..
      | _, _, .stmtGoto .. | _, _, .stmtReturnNone .. | _, _, .stmtReturnSome =>
        intro hd_eq _; cases hd_eq
    | s1, _, .call_internal (sym := sym) (fnTy := fnTy) (argVals := argVals) (fs := fs) (ctx := ctx) hd hfn hco hpush =>
      intro hs1_eq
      subst hs1_eq
      obtain ⟨ctrl', heq_s, hctrl⟩ := stepDet_callFn_inv hd
      simp only [RunState.running.injEq] at heq_s
      rcases heq_s with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hd_obs : stepDet prog cfg (.running ctrl e blks m os (contReplaceStop k0_obs k)) =
          some (.callFn sym fnTy argVals fs ctx e blks m os (contReplaceStop k0_obs k)) := by
        rcases hctrl with ⟨_, rfl⟩ | ⟨v, _, _, _, rfl⟩
        · cases hd; rfl
        · cases v <;> (cases hd; rfl)
      exact .inr (.inl ⟨_, .call_internal hd_obs hfn hco hpush, .inside _ _ _ _ _ (.callFrame e blks _ _ _ _ k)⟩)
    | s1, _, .call_ext (sym := sym) (fnTy := fnTy) (argVals := argVals) (fs := fs) (ctx := ctx) (out := out) hd hnfn hsig hco hok =>
      intro hs1_eq
      subst hs1_eq
      obtain ⟨ctrl', heq_s, hctrl⟩ := stepDet_callFn_inv hd
      simp only [RunState.running.injEq] at heq_s
      rcases heq_s with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hd_obs : stepDet prog cfg (.running ctrl e blks m os (contReplaceStop k0_obs k)) =
          some (.callFn sym fnTy argVals fs ctx e blks m os (contReplaceStop k0_obs k)) := by
        rcases hctrl with ⟨_, rfl⟩ | ⟨v, _, _, _, rfl⟩
        · cases hd; rfl
        · cases v <;> (cases hd; rfl)
      cases out with
      | ub => exact .inl rfl
      | ok rv m' os' =>
        exact .inr (.inl ⟨_, .call_ext hd_obs hnfn hsig hco hok, .inside _ _ _ _ _ k⟩)
    | s1, s2, .det hd =>
      intro hs1_eq
      have hcls := stepDet_classify hd
      revert hs1_eq
      generalize hd_eq : DetStep.next s2 = d at hcls
      revert hd_eq
      match s1, d, hcls with
      | _, _, .readUndefInt .. | _, _, .allocStr | _, _, .callFnF | _, _, .callArgF
      | _, _, .retVarInit | _, _, .stmtDeclsNone .. =>
        intro hd_eq _; cases hd_eq
      | _, _, .retDiscard (rv := rv) (mods := mods) =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hd_obs : stepDet prog cfg (.running (.expr (.ret rv []) .discard mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.next (.running (.stmt .nop) e blks m os (contReplaceStop k0_obs k))) := by
          cases rv with | rval v _ => cases v <;> rfl | _ => rfl
        exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ k⟩)
      | _, _, .retReturnVoid (v := v) (ty := ty) (mods := mods) hv =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull] at hv ⊢
        have hrt : (contReplaceStop k0 k).topRetTy = (contReplaceStop k0_obs k).topRetTy :=
          topRetTy_replaceStop k rfl
        rcases unwindReturn_replaceStop m blks k
            (re := env) (rb := []) (rt := fnRetTy) (fnBody := fnBody)
            (fs1 := []) (fs2 := fs_obs) (ctx1 := .returnVal) (ctx2 := .returnVal)
            (r1 := .stop rt) (r2 := .stop .void) with
          ⟨re', rb', rt', m', fs', ctx', rk', hu1, hu2⟩ | ⟨m', hu1, hu2⟩
        · change unwindReturn m blks (contReplaceStop k0 k) = _ at hu1
          change unwindReturn m blks (contReplaceStop k0_obs k) = _ at hu2
          simp only [hu1]
          have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) .returnVal mods) e blks m os (contReplaceStop k0_obs k)) =
              some (.next (.running (.expr (.ret (.rval .void .void) fs') ctx' []) re' rb' m' os (contReplaceStop k0_obs rk'))) := by
            cases v <;> (unfold stepDet; dsimp only; simp [← hrt, hv, hu2]; rfl)
          exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ rk'⟩)
        · change unwindReturn m blks (contReplaceStop k0 k) = _ at hu1
          change unwindReturn m blks (contReplaceStop k0_obs k) = _ at hu2
          simp only [hu1]
          have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) .returnVal mods) e blks m os (contReplaceStop k0_obs k)) =
              some (.next (.running (.expr (.ret (.rval .void .void) fs_obs) .returnVal []) env [] m' os (.stop .void))) := by
            cases v <;> (unfold stepDet; dsimp only; simp [← hrt, hv, hu2])
          exact .inr (.inl ⟨_, .det hd_obs, .afterRet .void .void m' os⟩)
      | _, _, .retReturnVal (v := v) (ty := ty) (mods := mods) (cv := cv) hnv hcv =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull] at hnv hcv ⊢
        have hrt : (contReplaceStop k0 k).topRetTy = (contReplaceStop k0_obs k).topRetTy :=
          topRetTy_replaceStop k rfl
        rcases unwindReturn_replaceStop m blks k
            (re := env) (rb := []) (rt := fnRetTy) (fnBody := fnBody)
            (fs1 := []) (fs2 := fs_obs) (ctx1 := .returnVal) (ctx2 := .returnVal)
            (r1 := .stop rt) (r2 := .stop .void) with
          ⟨re', rb', rt', m', fs', ctx', rk', hu1, hu2⟩ | ⟨m', hu1, hu2⟩
        · change unwindReturn m blks (contReplaceStop k0 k) = _ at hu1
          change unwindReturn m blks (contReplaceStop k0_obs k) = _ at hu2
          simp only [hu1]
          have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) .returnVal mods) e blks m os (contReplaceStop k0_obs k)) =
              some (.next (.running (.expr (.ret (.rval cv (contReplaceStop k0 k).topRetTy) fs') ctx' []) re' rb' m' os (contReplaceStop k0_obs rk'))) := by
            cases v <;> (unfold stepDet; dsimp only; simp [← hrt, hnv, hcv, hu2]; rfl)
          exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ rk'⟩)
        · change unwindReturn m blks (contReplaceStop k0 k) = _ at hu1
          change unwindReturn m blks (contReplaceStop k0_obs k) = _ at hu2
          simp only [hu1]
          have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) .returnVal mods) e blks m os (contReplaceStop k0_obs k)) =
              some (.next (.running (.expr (.ret (.rval cv (contReplaceStop k0 k).topRetTy) fs_obs) .returnVal []) env [] m' os (.stop .void))) := by
            cases v <;> (unfold stepDet; dsimp only; simp [← hrt, hnv, hcv, hu2])
          exact .inr (.inl ⟨_, .det hd_obs, .afterRet cv (contReplaceStop k0 k).topRetTy m' os⟩)
      | _, _, .retReturnStruct (bs := bs) (ty := ty) (mods := mods) hag hlen =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull] at hag hlen ⊢
        have hrt : (contReplaceStop k0 k).topRetTy = (contReplaceStop k0_obs k).topRetTy :=
          topRetTy_replaceStop k rfl
        rcases unwindReturn_replaceStop m blks k
            (re := env) (rb := []) (rt := fnRetTy) (fnBody := fnBody)
            (fs1 := []) (fs2 := fs_obs) (ctx1 := .returnVal) (ctx2 := .returnVal)
            (r1 := .stop rt) (r2 := .stop .void) with
          ⟨re', rb', rt', m', fs', ctx', rk', hu1, hu2⟩ | ⟨m', hu1, hu2⟩
        · change unwindReturn m blks (contReplaceStop k0 k) = _ at hu1
          change unwindReturn m blks (contReplaceStop k0_obs k) = _ at hu2
          simp only [hu1]
          have hd_obs : stepDet prog cfg (.running (.expr (.ret (.structVal bs ty) []) .returnVal mods) e blks m os (contReplaceStop k0_obs k)) =
              some (.next (.running (.expr (.ret (.structVal bs (contReplaceStop k0 k).topRetTy) fs') ctx' []) re' rb' m' os (contReplaceStop k0_obs rk'))) := by
            unfold stepDet; dsimp only; rw [← hrt]
            cases hq : (contReplaceStop k0 k).topRetTy.unqual <;> simp [hq] at hag
            all_goals (simp [hlen, hu2]; rfl)
          exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ rk'⟩)
        · change unwindReturn m blks (contReplaceStop k0 k) = _ at hu1
          change unwindReturn m blks (contReplaceStop k0_obs k) = _ at hu2
          simp only [hu1]
          have hd_obs : stepDet prog cfg (.running (.expr (.ret (.structVal bs ty) []) .returnVal mods) e blks m os (contReplaceStop k0_obs k)) =
              some (.next (.running (.expr (.ret (.structVal bs (contReplaceStop k0 k).topRetTy) fs_obs) .returnVal []) env [] m' os (.stop .void))) := by
            unfold stepDet; dsimp only; rw [← hrt]
            cases hq : (contReplaceStop k0 k).topRetTy.unqual <;> simp [hq] at hag
            all_goals simp [hlen, hu2]
          exact .inr (.inl ⟨_, .det hd_obs, .afterRetStruct bs (contReplaceStop k0 k).topRetTy m' os⟩)
      | _, _, .retBranch (v := v) (ty := ty) (t := t) (f := f) (mods := mods) (b := b) hb =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) (.branch t f) mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.next (.running (.stmt (if b then t else f)) e blks m os (contReplaceStop k0_obs k))) := by
          cases v <;> (unfold stepDet; dsimp only; simp [hb])
        exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ k⟩)
      | _, _, .retWhileCond (v := v) (ty := ty) (c := c) (body := body) (mods := mods) (b := b) hb =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) (.whileCond c body) mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.next (if b then .running (.stmt body) e blks m os (.loop (some c) none body false (contReplaceStop k0_obs k))
                         else .running (.stmt .nop) e blks m os (contReplaceStop k0_obs k))) := by
          cases v <;> (unfold stepDet; dsimp only; simp [hb])
        cases b
        · exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ k⟩)
        · exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ (.loop (some c) none body false k)⟩)
      | _, _, .retDoWhileCond (v := v) (ty := ty) (body := body) (c := c) (mods := mods) (b := b) hb =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) (.doWhileCond body c) mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.next (if b then .running (.stmt body) e blks m os (.loop (some c) none body true (contReplaceStop k0_obs k))
                         else .running (.stmt .nop) e blks m os (contReplaceStop k0_obs k))) := by
          cases v <;> (unfold stepDet; dsimp only; simp [hb])
        cases b
        · exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ k⟩)
        · exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ (.loop (some c) none body true k)⟩)
      | _, _, .retForCond (v := v) (ty := ty) (c := c) (stp? := stp?) (body := body) (mods := mods) (b := b) hb =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) (.forCond c stp? body) mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.next (if b then .running (.stmt body) e blks m os (.loop (some c) stp? body false (contReplaceStop k0_obs k))
                         else .running (.stmt .nop) e blks m os (contReplaceStop k0_obs k))) := by
          cases v <;> (unfold stepDet; dsimp only; simp [hb])
        cases b
        · exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ k⟩)
        · exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ (.loop (some c) stp? body false k)⟩)
      | _, _, .retForStep (rv := rv) (c? := c?) (stp? := stp?) (body := body) (mods := mods) =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hd_obs : stepDet prog cfg (.running (.expr (.ret rv []) (.forStep c? stp? body) mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.next (match c? with
              | some c => .running (.expr (.eval .rval c []) (.forCond c stp? body) []) e blks m os (contReplaceStop k0_obs k)
              | none => .running (.stmt body) e blks m os (.loop none stp? body false (contReplaceStop k0_obs k)))) := by
          cases c? <;> cases rv with | rval v _ => cases v <;> rfl | _ => rfl
        cases c?
        · exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ (.loop none stp? body false k)⟩)
        · exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ k⟩)
      | _, _, .retSwitchScrut (v := v) (ty := ty) (body := body) (mods := mods) (iv := iv) hv =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hd_obs : stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) (.switchScrut body) mods) e blks m os (contReplaceStop k0_obs k)) =
            some (.next (match findSwitchTarget iv body with
              | some tgt => .running (.stmt tgt) e blks m os (.switchCont (contReplaceStop k0_obs k))
              | none => .running (.stmt .nop) e blks m os (contReplaceStop k0_obs k))) := by
          cases v with
          | int _ _ =>
            simp only [valAsInt?, Option.some.injEq, Prod.mk.injEq] at hv
            rcases hv with ⟨rfl, rfl⟩
            unfold stepDet; dsimp only
            simp only [Option.bind_some, valAsInt?, Option.map_some]
            cases findSwitchTarget _ body <;> rfl
          | undef | null | ptr _ _ | fnPtr _ | vaList _ | void => cases hv
        cases hsw : findSwitchTarget iv body with
        | none => rw [hsw] at hd_obs; exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ k⟩)
        | some tgt => rw [hsw] at hd_obs; exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ (.switchCont k)⟩)
      | _, _, .exprPure hp =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        exact .inr (.inl ⟨_, .det (stepDet_exprPure hp), .inside _ _ _ _ _ k⟩)
      | _, _, .nopStmtsCons =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        cases k with
        | stop _ => simp [contReplaceStop, k0] at hkfull
        | stmts ss rest =>
          cases ss with
          | nil => simp [contReplaceStop] at hkfull
          | cons s0 ss0 =>
            simp only [contReplaceStop, Cont.stmts.injEq, List.cons.injEq] at hkfull
            rcases hkfull with ⟨⟨rfl, rfl⟩, rfl⟩
            exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ (.stmts ss0 rest)⟩)
        | blockEnd _ _ _ | loop _ _ _ _ _ | switchCont _ | callFrame _ _ _ _ _ _ _ =>
          simp [contReplaceStop] at hkfull
      | _, _, .nopStmtsNil =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        cases k with
        | stop _ => simp [contReplaceStop, k0] at hkfull
        | stmts ss rest =>
          cases ss with
          | nil =>
            simp only [contReplaceStop, Cont.stmts.injEq] at hkfull
            rcases hkfull with ⟨_, rfl⟩
            exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ rest⟩)
          | cons _ _ => simp [contReplaceStop] at hkfull
        | blockEnd _ _ _ | loop _ _ _ _ _ | switchCont _ | callFrame _ _ _ _ _ _ _ =>
          simp [contReplaceStop] at hkfull
      | _, _, .nopSwitch =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        cases k with
        | stop _ => simp [contReplaceStop, k0] at hkfull
        | switchCont rest =>
          simp only [contReplaceStop, Cont.switchCont.injEq] at hkfull; subst hkfull
          exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ rest⟩)
        | stmts _ _ | blockEnd _ _ _ | loop _ _ _ _ _ | callFrame _ _ _ _ _ _ _ =>
          simp [contReplaceStop] at hkfull
      | _, _, .nopBlockEnd =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        cases k with
        | stop _ => simp [contReplaceStop, k0] at hkfull
        | blockEnd _ _ rest =>
          simp only [contReplaceStop, Cont.blockEnd.injEq] at hkfull
          rcases hkfull with ⟨rfl, rfl, rfl⟩
          exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ rest⟩)
        | stmts _ _ | loop _ _ _ _ _ | switchCont _ | callFrame _ _ _ _ _ _ _ =>
          simp [contReplaceStop] at hkfull
      | _, _, .nopLoop =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        cases k with
        | stop _ => simp [contReplaceStop, k0] at hkfull
        | loop c? stp? body isDo rest =>
          simp only [contReplaceStop, Cont.loop.injEq] at hkfull
          rcases hkfull with ⟨rfl, rfl, rfl, rfl, rfl⟩
          unfold loopNext
          cases isDo <;> cases stp? <;> cases c? <;>
            first
            | exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ rest⟩)
            | exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ (.loop none none body true rest)⟩)
            | exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ (.loop none none body false rest)⟩)
        | stmts _ _ | blockEnd _ _ _ | switchCont _ | callFrame _ _ _ _ _ _ _ =>
          simp [contReplaceStop] at hkfull
      | _, _, .nopStop =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        cases k <;> simp [contReplaceStop, k0] at hkfull
      | _, _, .nopCallFrame =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        cases k with
        | stop _ =>
          simp only [contReplaceStop, k0, Cont.callFrame.injEq] at hkfull
          rcases hkfull with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact .inr (.inl ⟨_, .det rfl,
            .afterRet (if fnRetTy.isVoid then .void else .undef) fnRetTy (m.freeStack blks) os⟩)
        | callFrame _ _ _ _ _ _ rest =>
          simp only [contReplaceStop, Cont.callFrame.injEq] at hkfull
          rcases hkfull with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ rest⟩)
        | stmts _ _ | blockEnd _ _ _ | loop _ _ _ _ _ | switchCont _ =>
          simp [contReplaceStop] at hkfull
      | _, _, .stmtExpr | _, _, .stmtDecl | _, _, .stmtDeclsNil | _, _, .stmtFallthrough | _, _, .stmtBlockNil
      | _, _, .stmtIf | _, _, .stmtWhile | _, _, .stmtForInit | _, _, .stmtForCond
      | _, _, .stmtSwitch | _, _, .stmtCase | _, _, .stmtDefault | _, _, .stmtLabel
      | _, _, .stmtReturnSome =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ k⟩)
      | _, _, .stmtDeclsStatic hs =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        exact .inr (.inl ⟨_, .det (by unfold stepDet; dsimp only; simp [hs]), .inside _ _ _ _ _ k⟩)
      | _, _, .stmtDeclsExpr hs hi =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        exact .inr (.inl ⟨_, .det (by unfold stepDet; dsimp only; simp [hs, hi]), .inside _ _ _ _ _ k⟩)
      | _, _, .stmtDeclsInit (d := decl) (rest := rest) (iv := iv) hs hi hne =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hd_obs : stepDet prog cfg (.running (.stmt (.decls (decl :: rest))) e blks m os (contReplaceStop k0_obs k)) =
            some (.next (.running (.expr (.eval .rval (.compoundLit (resolveDeclTy decl.ty (some iv)) iv) [])
              (.varInit { decl with ty := resolveDeclTy decl.ty (some iv) } rest) []) e blks m os (contReplaceStop k0_obs k))) := by
          cases iv with
          | expr e0 => exact False.elim (hne e0 rfl)
          | list _ | intSeq _ _ | field _ _ => unfold stepDet; dsimp only; simp [hs, hi]
        exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ k⟩)
      | _, _, .stmtBlockCons (tl := tl) =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        have hif : (if tl.isEmpty then Cont.blockEnd e blks (contReplaceStop k0_obs k)
            else .stmts tl (.blockEnd e blks (contReplaceStop k0_obs k))) =
            contReplaceStop k0_obs (if tl.isEmpty then .blockEnd e blks k else .stmts tl (.blockEnd e blks k)) := by
          split <;> rfl
        have hif1 : (if tl.isEmpty then Cont.blockEnd e blks (contReplaceStop k0 k)
            else .stmts tl (.blockEnd e blks (contReplaceStop k0 k))) =
            contReplaceStop k0 (if tl.isEmpty then .blockEnd e blks k else .stmts tl (.blockEnd e blks k)) := by
          split <;> rfl
        rw [hif1]
        refine .inr (.inl ⟨_, .det rfl, ?_⟩)
        rw [hif]
        exact .inside _ _ _ _ _ _
      | _, _, .stmtDoWhile =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ (.loop (some _) none _ true k)⟩)
      | _, _, .stmtForNone =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull]
        exact .inr (.inl ⟨_, .det rfl, .inside _ _ _ _ _ (.loop none _ _ false k)⟩)
      | _, _, .stmtBreak hu =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull] at hu
        have hu1 := unwindBreak_replaceStop m e blks k (rep := k0) (fun _ _ _ => rfl)
        have hu2 := unwindBreak_replaceStop m e blks k (rep := k0_obs) (fun _ _ _ => rfl)
        rw [hu] at hu1
        cases hbk : unwindBreak m e blks k with
        | none => rw [hbk] at hu1; cases hu1
        | some res =>
          rcases res with ⟨e1, b1, m1, k1⟩
          rw [hbk] at hu1 hu2
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu1
          rcases hu1 with ⟨rfl, rfl, rfl, rfl⟩
          simp only [Option.map_some] at hu2
          dsimp only [k0_obs] at hu2
          exact .inr (.inl ⟨_, .det (by unfold stepDet; dsimp only; simp [hu2]), .inside _ _ _ _ _ k1⟩)
      | _, _, .stmtContinue (c? := c?) (stp? := stp?) (body := body) (isDo := isDo) hu =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull] at hu
        have hu1 := unwindContinue_replaceStop m e blks k (rep := k0) (fun _ _ _ => rfl)
        have hu2 := unwindContinue_replaceStop m e blks k (rep := k0_obs) (fun _ _ _ => rfl)
        rw [hu] at hu1
        cases hck : unwindContinue m e blks k with
        | none => rw [hck] at hu1; cases hu1
        | some res =>
          rcases res with ⟨c1, s1, b1, d1, e1, bl1, m1, k1⟩
          rw [hck] at hu1 hu2
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu1
          rcases hu1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [Option.map_some] at hu2
          dsimp only [k0_obs] at hu2
          refine .inr (.inl ⟨_, .det (by unfold stepDet; dsimp only; simp [hu2]; rfl), ?_⟩)
          unfold loopNext
          cases isDo <;> cases stp? <;> cases c? <;>
            first
            | exact .inside _ _ _ _ _ k1
            | exact .inside _ _ _ _ _ (.loop none none body true k1)
            | exact .inside _ _ _ _ _ (.loop none none body false k1)
      | _, _, .stmtGoto (lbl := lbl) hg =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull] at hg
        obtain ⟨ku, rfl, hg2⟩ := gotoInCont_replaceStop lbl m e blks k
          (re := env) (rb := []) (rt := fnRetTy) (fnBody := fnBody)
          (fs1 := []) (fs2 := fs_obs) (ctx1 := .returnVal) (ctx2 := .returnVal)
          (r1 := .stop rt) (r2 := .stop .void) _ _ _ _ _ hg
        exact .inr (.inl ⟨_, .det (by unfold stepDet; dsimp only; simp [hg2]), .inside _ _ _ _ _ ku⟩)
      | _, _, .stmtReturnNone hv =>
        intro hd_eq hs1_eq; cases hd_eq
        simp only [RunState.running.injEq] at hs1_eq
        rcases hs1_eq with ⟨rfl, rfl, rfl, rfl, rfl, hkfull⟩
        rw [← hkfull] at hv ⊢
        have hrt : (contReplaceStop k0 k).topRetTy = (contReplaceStop k0_obs k).topRetTy :=
          topRetTy_replaceStop k rfl
        rcases unwindReturn_replaceStop m blks k
            (re := env) (rb := []) (rt := fnRetTy) (fnBody := fnBody)
            (fs1 := []) (fs2 := fs_obs) (ctx1 := .returnVal) (ctx2 := .returnVal)
            (r1 := .stop rt) (r2 := .stop .void) with
          ⟨re', rb', rt', m', fs', ctx', rk', hu1, hu2⟩ | ⟨m', hu1, hu2⟩
        · change unwindReturn m blks (contReplaceStop k0 k) = _ at hu1
          change unwindReturn m blks (contReplaceStop k0_obs k) = _ at hu2
          simp only [hu1]
          have hd_obs : stepDet prog cfg (.running (.stmt (.returnStmt none)) e blks m os (contReplaceStop k0_obs k)) =
              some (.next (.running (.expr (.ret (.rval .void .void) fs') ctx' []) re' rb' m' os (contReplaceStop k0_obs rk'))) := by
            unfold stepDet; dsimp only; simp [← hrt, hv, hu2]; rfl
          exact .inr (.inl ⟨_, .det hd_obs, .inside _ _ _ _ _ rk'⟩)
        · change unwindReturn m blks (contReplaceStop k0 k) = _ at hu1
          change unwindReturn m blks (contReplaceStop k0_obs k) = _ at hu2
          simp only [hu1]
          have hd_obs : stepDet prog cfg (.running (.stmt (.returnStmt none)) e blks m os (contReplaceStop k0_obs k)) =
              some (.next (.running (.expr (.ret (.rval .void .void) fs_obs) .returnVal []) env [] m' os (.stop .void))) := by
            unfold stepDet; dsimp only; simp [← hrt, hv, hu2]
          exact .inr (.inl ⟨_, .det hd_obs, .afterRet .void .void m' os⟩)

private theorem obsRel_star {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {rt fnRetTy : CTy} {env : Env} {fnBody : CStmt} {fs_obs : List ExprFrame}
    {s1 u t1 : RunState}
    (hrel : ObsRel rt env fs_obs
      (.callFrame env [] fnRetTy fnBody [] .returnVal (.stop rt))
      (.callFrame env [] fnRetTy fnBody fs_obs .returnVal (.stop .void)) s1 t1)
    (hstar : Star (Step prog cfg ext) s1 u) :
    u = .ub ∨
    (∃ t2, Star (Step prog cfg ext) t1 t2 ∧
      ObsRel rt env fs_obs
        (.callFrame env [] fnRetTy fnBody [] .returnVal (.stop rt))
        (.callFrame env [] fnRetTy fnBody fs_obs .returnVal (.stop .void)) u t2) ∨
    (∃ ret m' os' rv ty, u = .returned ret m' os' ∧ castVal m' rt rv = some ret ∧
      Star (Step prog cfg ext) t1
        (.running (.expr (.ret (.rval rv ty) fs_obs) .returnVal []) env [] m' os' (.stop .void))) ∨
    (∃ bs ty m' os', u = .returned .undef m' os' ∧
      Star (Step prog cfg ext) t1
        (.running (.expr (.ret (.structVal bs ty) fs_obs) .returnVal []) env [] m' os' (.stop .void))) := by
  induction hstar with
  | refl => exact .inr (.inl ⟨t1, .refl _, hrel⟩)
  | tail _ hstep ih =>
    rcases ih with rfl | ⟨t2, hst, hrel2⟩ | ⟨ret, m', os', rv, ty, rfl, _, _⟩ | ⟨bs, ty, m', os', rfl, _⟩
    · exact False.elim (step_not_ub hstep)
    · rcases obsRel_step hrel2 hstep with rfl | ⟨t3, htstep, hrel3⟩ | ⟨ret, m', os', rv, ty, rfl, hcast, rfl⟩ | ⟨bs, ty, m', os', rfl, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨t3, .tail hst htstep, hrel3⟩)
      · exact .inr (.inr (.inl ⟨ret, m', os', rv, ty, rfl, hcast, hst⟩))
      · exact .inr (.inr (.inr ⟨bs, ty, m', os', rfl, hst⟩))
    · exact False.elim (step_not_returned hstep)
    · exact False.elim (step_not_returned hstep)

/-! ## 6. Observer Adequacy Core -/

private theorem observer_safe {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {f obs : String} {S : FnSpec} {Q : Val → Mem → OSState → Prop}
    (hnfn : prog.fns obs = none)
    (hFn : ∀ n, FnValid prog cfg (withObserver ext obs Q) G n f S)
    {fnTy : CTy} {argVals : List (Val × CTy)} {env : Env} {m : Mem} {os : OSState}
    {args : List Val} {g : S.ghost} {h F : PMem}
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hpre : S.pre g args h) (hro : S.ro g args F) (hH : Holds m h F) (hG : PMem.Sub G F)
    (hret : ∀ rv h' m' os', S.post g args rv h' → Holds m' h' F →
      (S.retTy.isVoid = true ∧ Q .void m' os') ∨
      (S.retTy.isVoid = false ∧ ∃ cv, castVal m' S.retTy rv = some cv ∧ Q cv m' os')) :
    Safe prog cfg (withObserver ext obs Q)
      (mkCallRunState f fnTy argVals
        [.callArgF obs (.fnPtr .void [S.retTy] false) [] []] .returnVal env [] m os (.stop .void)) := by
  let obsFnTy : CTy := .fnPtr .void [S.retTy] false
  let fs_obs : List ExprFrame := [.callArgF obs obsFnTy [] []]
  rw [safe_iff_forall_safeN]
  intro n
  refine hFn n n (Nat.le_refl n) _ fnTy argVals fs_obs .returnVal env [] m os (.stop .void)
    args g h F (stepDet_mkCallRunState prog cfg f fnTy argVals fs_obs .returnVal env [] m os (.stop .void))
    hsig hco hpre hro hH hG ?_
  intro rv m' os' h' hq hH'
  have hd_obs : stepDet prog cfg
      (.running (.expr (.ret (.rval rv S.retTy) fs_obs) .returnVal []) env [] m' os' (.stop .void)) =
      some (.callFn obs obsFnTy [(rv, S.retTy)] [] .returnVal env [] m' os' (.stop .void)) := by
    cases rv <;> rfl
  rcases hret rv h' m' os' hq hH' with ⟨hv, hQ⟩ | ⟨_, cv, hcv, hQ⟩
  · have hco_obs : coerceCallArgs m' [S.retTy] false [(rv, S.retTy)] = some [.void] := by
      simp [coerceCallArgs, castVal_of_isVoid m' hv rv]
    refine SafeN.of_call_ext hd_obs hnfn rfl hco_obs ?_ ?_
    · simp [withObserver, hQ]
    · intro ret m'' os'' hok
      simp only [withObserver, ↓reduceIte] at hok
      rcases hok with ⟨_, hok⟩ | ⟨hnQ, _⟩
      · cases hok
        refine SafeN.of_det (s' := .returned .void (m'.freeStack []) os') ?_ SafeN.returned
        rw [stepDet_returnVal_stop]; rfl
      · exact False.elim (hnQ hQ)
  · have hco_obs : coerceCallArgs m' [S.retTy] false [(rv, S.retTy)] = some [cv] := by
      simp [coerceCallArgs, hcv]
    refine SafeN.of_call_ext hd_obs hnfn rfl hco_obs ?_ ?_
    · simp [withObserver, hQ]
    · intro ret m'' os'' hok
      simp only [withObserver, ↓reduceIte] at hok
      rcases hok with ⟨_, hok⟩ | ⟨hnQ, _⟩
      · cases hok
        refine SafeN.of_det (s' := .returned .void (m'.freeStack []) os') ?_ SafeN.returned
        rw [stepDet_returnVal_stop]; rfl
      · exact False.elim (hnQ hQ)

private theorem observer_extract {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {f obs : String} {Q : Val → Mem → OSState → Prop}
    (hnfn : prog.fns obs = none)
    {s0 : RunState} {fnTy : CTy} {argVals : List (Val × CTy)}
    {env : Env} {m : Mem} {os : OSState} {rt : CTy}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop rt)))
    (hsafe_obs : Safe prog cfg (withObserver ext obs Q)
      (mkCallRunState f fnTy argVals
        [.callArgF obs (.fnPtr .void [rt] false) [] []] .returnVal env [] m os (.stop .void)))
    {ret : Val} {m' : Mem} {os' : OSState}
    (hstar : Star (Step prog cfg (withObserver ext obs Q)) s0 (.returned ret m' os')) :
    Q ret m' os' := by
  let extObs := withObserver ext obs Q
  let obsFnTy : CTy := .fnPtr .void [rt] false
  let fs_obs : List ExprFrame := [.callArgF obs obsFnTy [] []]
  let s0_obs := mkCallRunState f fnTy argVals fs_obs .returnVal env [] m os (.stop .void)
  have hd_obs : stepDet prog cfg s0_obs =
      some (.callFn f fnTy argVals fs_obs .returnVal env [] m os (.stop .void)) :=
    stepDet_mkCallRunState prog cfg f fnTy argVals fs_obs .returnVal env [] m os (.stop .void)
  have hcheck : ∀ rv ty, castVal m' rt rv = some ret →
      Star (Step prog cfg extObs) s0_obs
        (.running (.expr (.ret (.rval rv ty) fs_obs) .returnVal []) env [] m' os' (.stop .void)) →
      Q ret m' os' := by
    intro rv ty hcast hreach
    refine Classical.byContradiction fun hnQ => ?_
    have hd_call : stepDet prog cfg
        (.running (.expr (.ret (.rval rv ty) fs_obs) .returnVal []) env [] m' os' (.stop .void)) =
        some (.callFn obs obsFnTy [(rv, ty)] [] .returnVal env [] m' os' (.stop .void)) := by
      cases rv <;> rfl
    have hco : coerceCallArgs m' [rt] false [(rv, ty)] = some [ret] := by
      simp [coerceCallArgs, hcast]
    have hub : Step prog cfg extObs
        (.running (.expr (.ret (.rval rv ty) fs_obs) .returnVal []) env [] m' os' (.stop .void)) .ub :=
      Step.call_ext (out := .ub) hd_call hnfn rfl hco (by simp [extObs, withObserver, hnQ])
    exact hsafe_obs .ub (.tail hreach hub) rfl
  have hfirst_gen : ∀ u, Star (Step prog cfg extObs) s0 u → s0 ≠ u →
      ∃ s1, Step prog cfg extObs s0 s1 ∧ Star (Step prog cfg extObs) s1 u := by
    intro u hu
    induction hu with
    | refl => intro hne; exact False.elim (hne rfl)
    | tail hprev hlast ih =>
      rename_i mid dst
      intro _
      by_cases hm : s0 = mid
      · subst hm; exact ⟨dst, hlast, .refl _⟩
      · obtain ⟨s1, hs1, hrest⟩ := ih hm
        exact ⟨s1, hs1, .tail hrest hlast⟩
  have hfirst : ∃ s1, Step prog cfg extObs s0 s1 ∧ Star (Step prog cfg extObs) s1 (.returned ret m' os') :=
    hfirst_gen (.returned ret m' os') hstar (by intro heq; subst heq; cases hd)
  have hnot_from_ub : ∀ x, Star (Step prog cfg extObs) .ub x → x = .ub := by
    intro x hx; induction hx with
    | refl => rfl
    | tail _ hs ih => subst ih; exact False.elim (step_not_ub hs)
  obtain ⟨s1, hstep1, hrest⟩ := hfirst
  cases hstep1 with
  | det hd' | readUndefInt hd' _ | strLit hd' _ _ | localDecl hd' _ _ _ _ _
  | localDecl_ub hd' _ | det_ub hd' => rw [hd] at hd'; cases hd'
  | call_internal_ub _ _ _ | call_ext_ub _ _ _ =>
    have := hnot_from_ub _ hrest; cases this
  | call_ext hd' hnfn' hsig' hco' hok =>
    rw [hd] at hd'; cases hd'
    rename_i retTy' paramTys' variadic' coerced' out
    cases out with
    | ub => have := hnot_from_ub _ hrest; cases this
    | ok rv m1 os1 =>
      have hstep1_obs : Step prog cfg extObs s0_obs
          (.running (.expr (.ret (.rval rv retTy') fs_obs) .returnVal []) env [] m1 os1 (.stop .void)) :=
        .call_ext hd_obs hnfn' hsig' hco' hok
      have hrel : ObsRel rt env fs_obs
          (.callFrame env [] rt .nop [] .returnVal (.stop rt))
          (.callFrame env [] rt .nop fs_obs .returnVal (.stop .void))
          (.running (.expr (.ret (.rval rv retTy') []) .returnVal []) env [] m1 os1 (.stop rt))
          (.running (.expr (.ret (.rval rv retTy') fs_obs) .returnVal []) env [] m1 os1 (.stop .void)) :=
        .afterRet rv retTy' m1 os1
      rcases obsRel_star hrel hrest with hbad | ⟨_, _, hrel_end⟩ | ⟨ret2, m2, os2, rv2, ty2, heq, hcast, hst⟩ | ⟨bs, ty2, m2, os2, _, hst⟩
      · cases hbad
      · cases hrel_end
      · cases heq
        exact hcheck rv2 ty2 hcast (star_head hstep1_obs hst)
      · exact False.elim (hsafe_obs .ub (.tail (star_head hstep1_obs hst) (.det_ub rfl)) rfl)
  | call_internal hd' hfn' hco' hpush' =>
    rw [hd] at hd'; cases hd'
    rename_i fn coerced callEnv callBlks base m1
    have hstep1_obs : Step prog cfg extObs s0_obs
        (.running (.stmt fn.body) callEnv callBlks m1 os
          (.callFrame env [] fn.retTy fn.body fs_obs .returnVal (.stop .void))) :=
      .call_internal hd_obs hfn' hco' hpush'
    have hrel : ObsRel rt env fs_obs
        (.callFrame env [] fn.retTy fn.body [] .returnVal (.stop rt))
        (.callFrame env [] fn.retTy fn.body fs_obs .returnVal (.stop .void))
        (.running (.stmt fn.body) callEnv callBlks m1 os
          (contReplaceStop (.callFrame env [] fn.retTy fn.body [] .returnVal (.stop rt)) (.stop rt)))
        (.running (.stmt fn.body) callEnv callBlks m1 os
          (contReplaceStop (.callFrame env [] fn.retTy fn.body fs_obs .returnVal (.stop .void)) (.stop rt))) :=
      .inside (.stmt fn.body) callEnv callBlks m1 os (.stop rt)
    rcases obsRel_star hrel hrest with hbad | ⟨_, _, hrel_end⟩ | ⟨ret2, m2, os2, rv2, ty2, heq, hcast, hst⟩ | ⟨bs, ty2, m2, os2, _, hst⟩
    · cases hbad
    · cases hrel_end
    · cases heq
      exact hcheck rv2 ty2 hcast (star_head hstep1_obs hst)
    · exact False.elim (hsafe_obs .ub (.tail (star_head hstep1_obs hst) (.det_ub rfl)) rfl)

/-! ## 7. Main Adequacy Theorems -/

/-- Exact postcondition + frame witness extracted on return from `FnValid` / `TableValid`. -/
def RetPost (S : FnSpec) (g : S.ghost) (args : List Val) (F : PMem)
    (ret : Val) (m' : Mem) : Prop :=
  ∃ rv h', S.post g args rv h' ∧ Holds m' h' F ∧
    (if S.retTy.isVoid then ret = .void else castVal m' S.retTy rv = some ret)

/-- Single-function `Safe` from `FnValid`. -/
theorem fnValid_safe {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {f : String} {S : FnSpec} (hFn : ∀ n, FnValid prog cfg ext G n f S)
    {s0 : RunState} {fnTy : CTy} {argVals : List (Val × CTy)} {env : Env} {m : Mem} {os : OSState}
    {args : List Val} {g : S.ghost} {h F : PMem}
    (hd : stepDet prog cfg s0 =
      some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop S.retTy)))
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hpre : S.pre g args h) (hro : S.ro g args F) (hH : Holds m h F) (hG : PMem.Sub G F)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog cfg ext s0 := by
  let Γ : SpecTable := SpecTable.ofList [(f, S)]
  have hΓ : ∀ n, TableValid prog cfg ext G Γ n := fun n f' S' hf' => by
    simp only [Γ, SpecTable.ofList, List.lookup] at hf'
    split at hf'
    · rename_i heq
      have hf : f' = f := by simpa using heq
      subst hf; cases hf'; exact hFn n
    · cases hf'
  exact entry_safe hΓ (by simp [Γ, SpecTable.ofList]) hd hsig hco hpre hro hH hG hret

/-- **Main Adequacy Theorem (`FnValid` form).**
From `FnValid` valid under any fresh observer outside `reserved`, a public call state `s0`
is `C99.Sem.Safe`, and every returning execution satisfies `S.post` together with caller frame
preservation `Holds m' h' F`. -/
theorem fnValid_adequacy {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {f : String} {S : FnSpec} (reserved : List String)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hFn : ∀ obs Q, obs ∉ reserved → ∀ n, FnValid prog cfg (withObserver ext obs Q) G n f S)
    {s0 : RunState} {fnTy : CTy} {argVals : List (Val × CTy)} {env : Env} {m : Mem} {os : OSState}
    {args : List Val} {g : S.ghost} {h F : PMem}
    (hd : stepDet prog cfg s0 =
      some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop S.retTy)))
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hpre : S.pre g args h) (hro : S.ro g args F) (hH : Holds m h F) (hG : PMem.Sub G F)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog cfg ext s0 ∧
    ∀ ret m' os', Star (Step prog cfg ext) s0 (.returned ret m' os') →
      RetPost S g args F ret m' := by
  refine ⟨?_, ?_⟩
  · intro s' hstar
    obtain ⟨called, htrans⟩ := star_fin_ext_support hstar
    obtain ⟨obs, hfresh⟩ := exists_fresh_sym (reserved ++ called)
    have hnr : obs ∉ reserved := fun h => hfresh (List.mem_append_left _ h)
    have hnc : obs ∉ called := fun h => hfresh (List.mem_append_right _ h)
    let ext' := withObserver ext obs (fun _ _ _ => True)
    have hstar' : Star (Step prog cfg ext') s0 s' :=
      htrans ext' fun sym hsym => withObserver_ne ext obs _ (fun heq => hnc (heq ▸ hsym))
    have hsafe' : Safe prog cfg ext' s0 :=
      fnValid_safe (hFn obs (fun _ _ _ => True) hnr) hd hsig hco hpre hro hH hG hret
    exact hsafe' s' hstar'
  · intro ret m' os' hstar
    obtain ⟨called, htrans⟩ := star_fin_ext_support hstar
    obtain ⟨obs, hfresh⟩ := exists_fresh_sym (reserved ++ called)
    have hnr : obs ∉ reserved := fun h => hfresh (List.mem_append_left _ h)
    have hnc : obs ∉ called := fun h => hfresh (List.mem_append_right _ h)
    let Q : Val → Mem → OSState → Prop := fun cv m1 _ => RetPost S g args F cv m1
    let ext' := withObserver ext obs Q
    have hstar' : Star (Step prog cfg ext') s0 (.returned ret m' os') :=
      htrans ext' fun sym hsym => withObserver_ne ext obs Q (fun heq => hnc (heq ▸ hsym))
    have hretQ : ∀ rv h' m1 os1, S.post g args rv h' → Holds m1 h' F →
        (S.retTy.isVoid = true ∧ Q .void m1 os1) ∨
        (S.retTy.isVoid = false ∧ ∃ cv, castVal m1 S.retTy rv = some cv ∧ Q cv m1 os1) := by
      intro rv h' m1 _ hq hH1
      by_cases hv : S.retTy.isVoid = true
      · exact .inl ⟨hv, rv, h', hq, hH1, by simp [hv]⟩
      · rcases hret rv h' m1 hq with hv' | ⟨cv, hcv⟩
        · exact False.elim (hv hv')
        · exact .inr ⟨Bool.eq_false_iff.mpr hv, cv, hcv, rv, h', hq, hH1, by simp [hv, hcv]⟩
    have hsafe_obs := observer_safe (env := env) (os := os) (hundef obs hnr) (hFn obs Q hnr) hsig hco hpre hro hH hG hretQ
    exact observer_extract (hundef obs hnr) hd hsafe_obs hstar'

/-- **Main Adequacy Theorem (`TableValid` form).** -/
theorem tableValid_adequacy {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {Γ : SpecTable} {f : String} {S : FnSpec} (reserved : List String)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hΓ : ∀ obs Q, obs ∉ reserved → ∀ n, TableValid prog cfg (withObserver ext obs Q) G Γ n)
    (hf : Γ f = some S)
    {s0 : RunState} {fnTy : CTy} {argVals : List (Val × CTy)} {env : Env} {m : Mem} {os : OSState}
    {args : List Val} {g : S.ghost} {h F : PMem}
    (hd : stepDet prog cfg s0 =
      some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop S.retTy)))
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hpre : S.pre g args h) (hro : S.ro g args F) (hH : Holds m h F) (hG : PMem.Sub G F)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog cfg ext s0 ∧
    ∀ ret m' os', Star (Step prog cfg ext) s0 (.returned ret m' os') →
      RetPost S g args F ret m' :=
  fnValid_adequacy reserved hundef (fun obs Q hnr n => hΓ obs Q hnr n f S hf)
    hd hsig hco hpre hro hH hG hret

/-- **Public Call-Site Adequacy (`C99.Spec.callState` + `C99.Spec.FramePreserved` + `OSState`).**
Matches the exact shape of `Libpsl.Spec.ApiCallSafeAt` / `CallSafeAt`: from a verified
`TableValid` table, any public call `callState prog gEnv m os f args = some s0` is `Safe`,
and every returning execution preserves the OS relation `R_os`, establishes `S.post` with
`Holds m' h' (frameOutside m allowed)`, and preserves `C99.Spec.FramePreserved m m' allowed`. -/
theorem tableValid_callState_adequacy {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {Γ : SpecTable} {f : String} {S : FnSpec}
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val} {s0 : RunState}
    {g : S.ghost} {h : PMem} {allowed : BlockSet}
    {R_os : OSState → OSState → Prop}
    (reserved : List String)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hΓ : ∀ obs Q, obs ∉ reserved → ∀ n, TableValid prog cfg (withObserver ext obs Q) G Γ n)
    (hf : Γ f = some S)
    (hproto : prog.fnProtos f = some (S.retTy, S.paramTys, S.variadic))
    (hcs : callState prog gEnv m os f args = some s0)
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hpre : S.pre g args h)
    (hdom : ∀ b blk, h b = some blk → m.blocks b = some blk ∧ allowed b)
    (hro : S.ro g args (frameOutside m allowed))
    (hG : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ ¬ allowed b)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv)
    (hOS_refl : ∀ o, R_os o o)
    (hOS_trans : ∀ a b c, R_os a b → R_os b c → R_os a c)
    (hOS_ext : ∀ sym args' m1 o1 rv m2 o2, ext sym args' m1 o1 (.ok rv m2 o2) → R_os o1 o2)
    (hNew_ext : ExtNewBlocksOk ext allowed) :
    Safe prog cfg ext s0 ∧
    ∀ ret m' os', Star (Step prog cfg ext) s0 (.returned ret m' os') →
      R_os os os' ∧
      RetPost S g args (frameOutside m allowed) ret m' ∧
      FramePreserved m m' allowed := by
  have hd := stepDet_of_callState (cfg := cfg) hproto hcs
  have hH := holds_frameOutside hdom
  have hGsub := sub_frameOutside hG
  obtain ⟨hsafe, hpost⟩ := tableValid_adequacy reserved hundef hΓ hf hd rfl hco hpre hro hH hGsub hret
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨ctrl, hs0_eq, _⟩ := stepDet_callFn_inv hd
  have hos0 : stateOS? s0 = some os := by rw [hs0_eq]; rfl
  have hOS := star_os_inv hOS_refl hOS_trans hOS_ext hos0 hstar
  have hretPost := hpost ret m' os' hstar
  have ⟨rv, h', _, hH', _⟩ := hretPost
  have hnew := star_new_blocks_ok hNew_ext hd hstar
  exact ⟨hOS, hretPost, framePreserved_of_holds hH' hnew⟩

/-- **Restricted-External Call-Site Adequacy.**
When `TableValid` only depends on the external symbols in `extSyms` (so it holds under
`withObserver (restrictExt ext extSyms) obs Q`), the OS-state and new-block invariants only
need to hold for symbols in `extSyms` — even when `ext` itself contains other allocating
functions such as `malloc` in `Libc.ExtStep`. -/
theorem tableValid_callState_adequacy_restrict {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {G : PMem} {Γ : SpecTable} {f : String} {S : FnSpec}
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val} {s0 : RunState}
    {g : S.ghost} {h : PMem} {allowed : BlockSet}
    {R_os : OSState → OSState → Prop}
    (extSyms reserved : List String)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hΓ : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog cfg (withObserver (restrictExt ext extSyms) obs Q) G Γ n)
    (hf : Γ f = some S)
    (hproto : prog.fnProtos f = some (S.retTy, S.paramTys, S.variadic))
    (hcs : callState prog gEnv m os f args = some s0)
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hpre : S.pre g args h)
    (hdom : ∀ b blk, h b = some blk → m.blocks b = some blk ∧ allowed b)
    (hro : S.ro g args (frameOutside m allowed))
    (hG : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ ¬ allowed b)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv)
    (hOS_refl : ∀ o, R_os o o)
    (hOS_trans : ∀ a b c, R_os a b → R_os b c → R_os a c)
    (hOS_ext : ∀ sym ∈ extSyms, ∀ args' m1 o1 rv m2 o2,
      ext sym args' m1 o1 (.ok rv m2 o2) → R_os o1 o2)
    (hNew_ext : ExtNewBlocksOkOn ext extSyms allowed) :
    Safe prog cfg ext s0 ∧
    ∀ ret m' os', Star (Step prog cfg ext) s0 (.returned ret m' os') →
      R_os os os' ∧
      RetPost S g args (frameOutside m allowed) ret m' ∧
      FramePreserved m m' allowed := by
  have hOS_r : ∀ sym args' m1 o1 rv m2 o2,
      restrictExt ext extSyms sym args' m1 o1 (.ok rv m2 o2) → R_os o1 o2 := by
    intro sym args' m1 o1 rv m2 o2 hok
    by_cases hmem : sym ∈ extSyms
    · rw [restrictExt_mem ext extSyms hmem] at hok
      exact hOS_ext sym hmem args' m1 o1 rv m2 o2 hok
    · simp [restrictExt, hmem] at hok
  obtain ⟨hsafe_r, hpost_r⟩ := tableValid_callState_adequacy (ext := restrictExt ext extSyms)
    reserved hundef hΓ hf hproto hcs hco hpre hdom hro hG hret
    hOS_refl hOS_trans hOS_r (extNewBlocksOk_restrict hNew_ext)
  exact ⟨safe_of_safe_restrict hsafe_r, fun ret m' os' hstar =>
    hpost_r ret m' os' (star_restrict_of_safe hsafe_r hstar)⟩

/-- **Pure (No-External-Call) Call-Site Adequacy.**
For any function table verified polymorphically over all `ext : ExtHandler` (no external
calls), a public call under *any* `ext` (including `Libc.ExtStep`) is `Safe`, preserves
`os' = os`, establishes `S.post`, and satisfies full `C99.Spec.FramePreserved m m' allowed`
with zero hypotheses on `ext`. -/
theorem tableValid_callState_pure_adequacy {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {G : PMem} {Γ : SpecTable} {f : String} {S : FnSpec}
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val} {s0 : RunState}
    {g : S.ghost} {h : PMem} {allowed : BlockSet}
    (reserved : List String)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hΓ : ∀ (ext' : ExtHandler) (n : Nat), TableValid prog cfg ext' G Γ n)
    (hf : Γ f = some S)
    (hproto : prog.fnProtos f = some (S.retTy, S.paramTys, S.variadic))
    (hcs : callState prog gEnv m os f args = some s0)
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hpre : S.pre g args h)
    (hdom : ∀ b blk, h b = some blk → m.blocks b = some blk ∧ allowed b)
    (hro : S.ro g args (frameOutside m allowed))
    (hG : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ ¬ allowed b)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog cfg ext s0 ∧
    ∀ ret m' os', Star (Step prog cfg ext) s0 (.returned ret m' os') →
      os' = os ∧
      RetPost S g args (frameOutside m allowed) ret m' ∧
      FramePreserved m m' allowed :=
  tableValid_callState_adequacy_restrict (R_os := fun a b => b = a) [] reserved hundef
    (fun obs Q _ n => hΓ (withObserver (restrictExt ext []) obs Q) n)
    hf hproto hcs hco hpre hdom hro hG hret
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    (fun _ h => by cases h) (extNewBlocksOkOn_nil ext allowed)

end C99.Logic
