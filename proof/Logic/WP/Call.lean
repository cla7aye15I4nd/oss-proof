import Logic.WP.Abs

/-!
# Function specifications, calls and returns (`Logic.WP.Call`)

* `FnSpec` — a pre- and a postcondition over abstract argument and result values, as Iris
  propositions.
* `fnHolds prog ext fn S` — the persistent proposition "the body of `fn` satisfies `S`": for all
  arguments, from `S.pre` the body runs safely and can only leave by returning a value with
  `S.post` (`fnPost`), having given back its stack blocks.
* `wpA_call` — the one call rule, for a callee expression that evaluates to a function pointer
  (`&f` or a pointer held in a local). It takes `▷ fnHolds`: the specification is needed only
  after the step into the callee, so a recursive function is proved by Löb induction
  (`fnHolds_rec`) with no further device.
* `wpA_ret`, `wpA_ret_void`, `wpA_ret_end` — the ways a body establishes `fnPost`.

Two resources follow the frame discipline of `Semantics.stepStmt`: `stackFuel 1` (the right to
push one frame, bounded by `Mem.maxStackDepth`) is consumed by the call and returned with the
result; `frameTok` (the pushed frame is still on the stack, so `popFrame` is well defined) is
created by the call step and consumed by the return step inside `wpA_call`, and is never seen by
a proof.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv castLocal)

local stepindex Nat

/-! ## The call and return steps -/

section steps

variable {prog : Program} {ext : ExtFn}

/-- The declared types of the parameters and locals of `fn`. -/
def fnTys (fn : FnDef) : List (String × CTy) :=
  fn.params ++ fn.locals.map (fun d => (d.name, d.ty))

/-- The register locals a call of `fn` with coerced arguments `coerced` starts with. -/
def entryLocals (fn : FnDef) (coerced : List Val) : LocalEnv :=
  Eval.localEnvOfList ((fn.params.map (·.1)).zip (coerced.take fn.params.length))

/-- The frame in which a call of `fn` with coerced arguments `coerced` and allocated stack locals
`(addrLocs, sBlks)` starts. -/
def entryFrameTaken (fn : FnDef) (dst? : Option String) (coerced : List Val)
    (addrLocs : LocalAddrEnv) (sBlks : List BlockId) : Frame :=
  Frame.mk fn.sym fn.retTy (Eval.localTyEnvOfList (fnTys fn))
    (entryLocals fn coerced) addrLocs sBlks dst? []
    (if fn.variadic then some (coerced.drop fn.params.length) else none) none

/-- The frame in which a call of `fn` with coerced arguments `coerced` starts (no taken locals). -/
def entryFrame (fn : FnDef) (dst? : Option String) (coerced : List Val) : Frame :=
  entryFrameTaken fn dst? coerced {} []

theorem stepStmt_call_taken_ok {o : Oracle} {fr : Frame} {rest : List Frame} {g : GlobalAddrEnv}
    {m m2 : Mem} {os : OSState} {dst? : Option String} {callee : Expr} {args : List Expr}
    {sym : SymRef} {sig : CTy} {fn : FnDef} {argVals coerced : List Val}
    {addrLocs : LocalAddrEnv} {sBlks : List BlockId}
    (hcal : Eval.evalExpr prog fr.locals fr.addrLocals g m callee = some (.fnPtr sym sig))
    (hargs : Eval.evalExprList prog fr.locals fr.addrLocals g m args = some argVals)
    (hfind : prog.findFn? sym = some fn)
    (hsig : sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hco : Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals = some coerced)
    (hpush : m.stackDepth < m.maxStackDepth)
    (halloc : allocStack prog.tags { m with stackDepth := m.stackDepth + 1 } o fn.locals {} =
      some (addrLocs, sBlks, m2)) :
    stepStmt prog ext o (.call dst? callee args) fr rest g m os =
      .running fn.body (entryFrameTaken fn dst? coerced addrLocs sBlks :: fr :: rest) g m2 os := by
  simp [stepStmt, hcal, hargs, hfind, hsig, hco, Mem.pushFrame, hpush, halloc,
    entryFrameTaken, entryLocals, fnTys]

theorem stepStmt_call_ok {o : Oracle} {fr : Frame} {rest : List Frame} {g : GlobalAddrEnv}
    {m : Mem} {os : OSState} {dst? : Option String} {callee : Expr} {args : List Expr}
    {sym : SymRef} {sig : CTy} {fn : FnDef} {argVals coerced : List Val}
    (hcal : Eval.evalExpr prog fr.locals fr.addrLocals g m callee = some (.fnPtr sym sig))
    (hargs : Eval.evalExprList prog fr.locals fr.addrLocals g m args = some argVals)
    (hfind : prog.findFn? sym = some fn)
    (hsig : sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hco : Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals = some coerced)
    (hpush : m.stackDepth < m.maxStackDepth)
    (hna : fn.locals.all (fun d => !d.isAddressTaken) = true) :
    stepStmt prog ext o (.call dst? callee args) fr rest g m os =
      .running fn.body (entryFrame fn dst? coerced :: fr :: rest) g
        { m with stackDepth := m.stackDepth + 1 } os :=
  stepStmt_call_taken_ok hcal hargs hfind hsig hco hpush
    (by simp [allocStack, allocStackLocals_none_taken hna])

/-- A value that abstracts to a function pointer is that function pointer. -/
theorem toAbsVal_fnPtr {sv : Val} {sym : SymRef} {sig : CTy}
    (h : toAbsVal sv = some (.fnPtr sym sig)) : sv = .fnPtr sym sig := by
  cases sv with
  | fnPtr sym' sig' =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.fnPtr.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | void | bool _ | int _ _ | flt _ | ptr _ _ _ | null | undef | agg _ => simp [toAbsVal] at h

theorem mapM_toAbsVal_take :
    ∀ (n : Nat) {xs : List Val} {ys : List AbsVal}, xs.mapM toAbsVal = some ys →
      (xs.take n).mapM toAbsVal = some (ys.take n)
  | 0, _, _, _ => rfl
  | n + 1, [], ys, h => by cases h; rfl
  | n + 1, x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : toAbsVal x with
    | none => simp [hx] at h
    | some a =>
      cases hxs : xs.mapM toAbsVal with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        simp [List.mapM_cons, hx, mapM_toAbsVal_take n hxs]

/-- The value with which control leaves a function body as statement `t` in frame `fr`: `t` is
`return e`, or the end of a `void` body. The frame still has the return context of `c`. -/
def RetVal (prog : Program) (c : Frame) (t : Stmt) (fr : Frame) (av : AbsVal)
    (σ : CState prog) : Prop :=
  fr.retTy = c.retTy ∧ fr.retDst? = c.retDst? ∧ fr.retCb? = c.retCb? ∧
  ((∃ e rv, t = .returnStmt e ∧
      returnVal? (Eval.evalExpr prog fr.locals fr.addrLocals σ.g σ.m) fr.retTy e = some rv ∧
      toAbsVal rv = some av) ∨
    (t = .skip ∧ fr.retTy.isVoid = true ∧ av = .void))

/-- The return step into a caller frame. -/
theorem stepStmt_ret_ok {c : Frame} {t : Stmt} {fr caller : Frame} {rs : List Frame}
    {av : AbsVal} {σ : CState prog}
    (hrv : RetVal prog c t fr av σ) (hcb : c.retCb? = none)
    (hvoid : c.retTy.isVoid = true → c.retDst? = none) :
    ∃ rv, toAbsVal rv = some av ∧ ∀ o : Oracle,
      stepStmt prog ext o t { fr with rest := [] } (caller :: rs) σ.g σ.m σ.os =
        match c.retDst? with
        | none => .running .skip (caller :: rs) σ.g (σ.m.freeStack fr.stackBlks).popFrame σ.os
        | some d =>
          match Eval.setLocalTyped caller.localTys caller.locals d rv with
          | some loc' =>
            .running .skip ({ caller with locals := loc' } :: rs) σ.g
              (σ.m.freeStack fr.stackBlks).popFrame σ.os
          | none => .ub := by
  obtain ⟨hrt, hdst, hcb', hcase⟩ := hrv
  rcases hcase with ⟨e, rv, rfl, hret, hto⟩ | ⟨rfl, hv, rfl⟩
  · refine ⟨rv, hto, fun o => ?_⟩
    simp only [stepStmt, hret, hcb'.trans hcb, hdst]
    cases c.retDst? <;> rfl
  · refine ⟨.void, rfl, fun o => ?_⟩
    have hd : c.retDst? = none := hvoid (hrt ▸ hv)
    simp only [stepStmt, hcb'.trans hcb, hv, hdst, hd, _root_.and_self, ↓reduceIte]

/-- The return step out of the bottom frame. -/
theorem stepStmt_ret_top {c : Frame} {t : Stmt} {fr : Frame} {av : AbsVal} {σ : CState prog}
    (hrv : RetVal prog c t fr av σ) :
    ∃ rv, toAbsVal rv = some av ∧ ∀ o : Oracle,
      stepStmt prog ext o t { fr with rest := [] } [] σ.g σ.m σ.os =
        .returned rv (σ.m.freeStack fr.stackBlks).popFrame σ.os := by
  obtain ⟨_, _, _, hcase⟩ := hrv
  rcases hcase with ⟨e, rv, rfl, hret, hto⟩ | ⟨rfl, hv, rfl⟩
  · exact ⟨rv, hto, fun o => by simp only [stepStmt, hret]⟩
  · exact ⟨.void, rfl, fun o => by simp only [stepStmt, hv, ↓reduceIte]⟩

/-- The caller's environment after a call returned `rv` into `dst?`. -/
def bindRet (tysL : List (String × CTy)) (env : AbsEnv) : Option String → AbsVal → Option AbsEnv
  | none, _ => some env
  | some d, rv => (castLocal tysL d rv).map (env.update d)

theorem bindRet_sound {tysL : List (String × CTy)} {env env' : AbsEnv} {blks : List BlockId}
    {loc : LocalEnv} {addr : LocalAddrEnv} {tys : LocalTyEnv} {sblks : List BlockId}
    {dst? : Option String} {rv : Val} {av : AbsVal}
    (hl : LocalsAre tysL env blks loc addr tys sblks) (hto : toAbsVal rv = some av)
    (hb : bindRet tysL env dst? av = some env') :
    ∃ loc', LocalsAre tysL env' blks loc' addr tys sblks ∧
      ∀ (c : Frame) (k : List ContItem) (rs : List Frame) (g : GlobalAddrEnv) (m : Mem)
        (os : OSState),
        (match dst? with
          | none => RunState.running .skip ({ mkFrame c loc addr tys sblks with rest := k } :: rs) g m os
          | some d =>
            match Eval.setLocalTyped tys loc d rv with
            | some l' =>
              .running .skip
                ({ ({ mkFrame c loc addr tys sblks with rest := k } : Frame) with locals := l' } :: rs)
                g m os
            | none => .ub) =
          .running .skip ({ mkFrame c loc' addr tys sblks with rest := k } :: rs) g m os := by
  cases dst? with
  | none =>
    simp only [bindRet, Option.some.injEq] at hb
    subst hb
    exact ⟨loc, hl, fun _ _ _ _ _ _ => rfl⟩
  | some d =>
    simp only [bindRet, Option.map_eq_some_iff] at hb
    obtain ⟨av', hc, rfl⟩ := hb
    obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys hto hc
    exact ⟨loc.insert d sv',
      ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩,
      fun _ _ _ _ _ _ => by simp only [hset]; rfl⟩

end steps

/-- `compat` reassociated to the left. -/
theorem compat_assoc_rev {a b c : Heaplet} (hbc : Heaplet.compat b c)
    (h : Heaplet.compat a (Heaplet.op b c)) :
    Heaplet.compat a b ∧ Heaplet.compat (Heaplet.op a b) c := by
  have h1 := Heaplet.compat_assoc b c a hbc (Heaplet.compat_symm _ _ h)
  have h2 := Heaplet.compat_assoc c a b h1.1 (Heaplet.compat_symm _ _ h1.2)
  exact ⟨h2.1, Heaplet.compat_symm _ _ h2.2⟩

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

/-! ## Resources -/

/-- The right to push `n` more frames. -/
def stackFuel (n : Nat) : IProp GF := lift (fun h => h = Heaplet.ofStackFuel n)

/-- Stack budget splits and merges. -/
theorem stackFuel_split (a b : Nat) :
    stackFuel (GF := GF) (a + b) ⊣⊢ iprop(stackFuel a ∗ stackFuel b) := by
  unfold stackFuel
  have h := lift_sep (GF := GF) (fun h => h = Heaplet.ofStackFuel a)
    (fun h => h = Heaplet.ofStackFuel b)
  refine ⟨.trans (lift_mono ?_) h.mp, h.mpr.trans (lift_mono ?_)⟩
  · rintro x rfl
    exact ⟨_, _, Heaplet.compat_ofStackFuel a b, Heaplet.stackFuel_split_eq a b, rfl, rfl⟩
  · rintro x ⟨h1, h2, _, rfl, rfl, rfl⟩
    exact (Heaplet.stackFuel_split_eq a b).symm

/-- Split off one unit of stack fuel from `stackFuel m` when `n + 1 = m`. -/
theorem stackFuel_split_one {n m : Nat} (h : n + 1 = m) :
    stackFuel (GF := GF) m ⊣⊢ iprop(stackFuel 1 ∗ stackFuel n) := by
  rw [← h, Nat.add_comm]; exact stackFuel_split 1 n

/-- Split off `n ≤ m` frames of stack fuel. -/
theorem stackFuel_le_split {m n : Nat} (h : n ≤ m) :
    stackFuel (GF := GF) m ⊣⊢ iprop(stackFuel n ∗ stackFuel (m - n)) := by
  have hm : m = n + (m - n) := by omega
  conv => lhs; rw [hm]
  exact stackFuel_split n (m - n)

/-- The stack blocks `S` are owned in full, so that they may be freed. Nothing is asked for an
empty list. -/
def stackRes (S : List Nat) : IProp GF := iprop(⌜S = []⌝ ∨ lift (stackOwned S))

theorem stackRes_nil : ⊢ stackRes (GF := GF) [] := by
  unfold stackRes
  ileft; ipureintro; rfl

theorem stackRes_of {S : List Nat} : lift (GF := GF) (stackOwned S) ⊢ stackRes S := by
  unfold stackRes
  iintro H; iright; iexact H

/-- Package an exclusively owned `.stack` block and its full byte slice into `stackSlot b`. -/
theorem lift_stackSlot_of_owned_bytes {b sz : Nat} {bs : List (Option UInt8)}
    (hbs : bs.length = sz) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack sz) ∗ lift (c99ByteSlice b 0 bs))
    ⊢ lift (stackSlot b) := by
  refine (lift_sep _ _).mpr.trans (lift_mono fun h hh => ?_)
  rcases hh with ⟨h1, h2, hc, rfl, ho, hb⟩
  exact ⟨sz, h1, h2, hc, rfl, ho, bs, hbs, hb⟩

/-- Combine a single `stackSlot b` with `stackOwned rest` into `stackOwned (b :: rest)`. -/
theorem lift_stackOwned_cons {b : Nat} {rest : List Nat} :
    iprop(lift (GF := GF) (stackSlot b) ∗ lift (stackOwned rest))
    ⊢ lift (stackOwned (b :: rest)) :=
  (lift_sep _ _).mpr

/-- Singleton `stackOwned [b]` from `c99BlockOwned b .stack sz` and its full byte slice. -/
theorem lift_stackOwned_singleton {b sz : Nat} {bs : List (Option UInt8)}
    (hbs : bs.length = sz) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack sz) ∗ lift (c99ByteSlice b 0 bs))
    ⊢ lift (stackOwned [b]) := by
  refine (lift_stackSlot_of_owned_bytes hbs).trans (lift_mono fun h hs => ?_)
  have hc : Heaplet.compat h Heaplet.empty := Heaplet.compat_symm _ _ (Heaplet.compat_emp_left h)
  have hop : Heaplet.op h Heaplet.empty = h :=
    (Heaplet.op_comm h Heaplet.empty hc).trans (Heaplet.op_emp_left h)
  exact ⟨h, Heaplet.empty, hc, hop.symm, hs, rfl⟩

/-- Singleton `stackRes [b]` from `c99BlockOwned b .stack sz` and its full byte slice. -/
theorem stackRes_singleton {b sz : Nat} {bs : List (Option UInt8)} (hbs : bs.length = sz) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack sz) ∗ lift (c99ByteSlice b 0 bs))
    ⊢ stackRes [b] :=
  (lift_stackOwned_singleton hbs).trans stackRes_of

/-- `ownFrag` of the empty heaplet may be split off any fragment. -/
theorem ownFrag_empty (h : Heaplet) :
    ownFrag (GF := GF) h ⊢ iprop(ownFrag Heaplet.empty ∗ ownFrag h) := by
  have h1 := (ownFrag_op (GF := GF) (Heaplet.compat_emp_left h)).mp
  rw [Heaplet.op_emp_left] at h1
  exact h1

/-! ## Argument lists -/

/-- The expressions `es` evaluate, in every frame described by `env`, to values that abstract to
`avs`. -/
def evalListA (prog : Program) (env : AbsEnv) (es : List Expr) (avs : List AbsVal) : IProp GF :=
  Reads (prog := prog) (fun σ => ∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
    ∃ svs, Eval.evalExprList prog loc addr σ.g σ.m es = some svs ∧ svs.mapM toAbsVal = some avs)

variable {env : AbsEnv}

theorem evalListA_nil : ⊢ evalListA (GF := GF) prog env [] [] :=
  reads_pure fun _ _ _ _ _ => ⟨[], rfl, rfl⟩

theorem evalListA_cons {e : Expr} {es : List Expr} {v : AbsVal} {vs : List AbsVal} :
    iprop(evalA (GF := GF) prog env e v ∧ evalListA prog env es vs)
    ⊢ evalListA prog env (e :: es) (v :: vs) := by
  refine reads_and.trans (reads_mono fun σ ⟨h1, h2⟩ loc addr hag haddr => ?_)
  obtain ⟨sv, hev, hto⟩ := h1 loc addr hag haddr
  obtain ⟨svs, hevs, htos⟩ := h2 loc addr hag haddr
  exact ⟨sv :: svs, by simp [Eval.evalExprList, hev, hevs], by simp [List.mapM_cons, hto, htos]⟩

/-- Arguments that do not depend on memory. -/
theorem evalListA_pure {es : List Expr} {avs : List AbsVal}
    (h : Interface.PureEval.evalExprList env es = some avs) :
    ⊢ evalListA (GF := GF) prog env es avs :=
  reads_pure fun _ _ _ hag _ => pureEvalList_sound hag h

/-! ## Specifications -/

/-- A function specification over abstract argument values and the abstract result. -/
structure FnSpec (GF : BundledGFunctors) where
  /-- What a caller gives up. -/
  pre : List AbsVal → IProp GF
  /-- What a caller receives with the result. -/
  post : List AbsVal → AbsVal → IProp GF

/-- The postcondition of a function body with return context `c`: control leaves as a return
of a value `av` with `R av`, and every stack block of the frame is owned. -/
def fnPost (prog : Program) (c : Frame) (R : AbsVal → IProp GF) (t : Stmt) (fr : Frame) :
    IProp GF :=
  iprop(∃ (av : AbsVal) (S : List Nat), ⌜∀ b ∈ fr.stackBlks, b ∈ S⌝ ∗
    (Reads (RetVal prog c t fr av) ∧ (stackRes S ∗ R av)))

/-- The arguments `args` fit the parameters of `fn`. -/
def ArgsOk (fn : FnDef) (args : List AbsVal) : Prop :=
  (if fn.variadic then fn.params.length ≤ args.length else args.length = fn.params.length) ∧
  ∀ t v, (t, v) ∈ (fn.params.map (·.2)).zip (args.take fn.params.length) →
    Interface.PureEval.evalCast t v = some v

/-- The environment that binds exactly the names of `l`, none of them address-taken. -/
def envOfList (l : List (String × AbsVal)) : AbsEnv :=
  AbsEnv.ofFn (fun name => l.lookup name)

/-- The abstract environment a call of `fn` with arguments `args` starts in. -/
def entryEnv (fn : FnDef) (args : List AbsVal) : AbsEnv :=
  envOfList ((fn.params.map (·.1)).zip (args.take fn.params.length))

/-- **The body of `fn` satisfies `S`**, in every return context, for any allocated address-taken
local stack blocks `newBlks`. Persistent. -/
def fnHolds (prog : Program) (ext : ExtFn) (fn : FnDef) (S : FnSpec GF) : IProp GF :=
  iprop(□ ∀ (args : List AbsVal) (c : Frame) (newBlks : List BlockId),
    ⌜c.fnSym = fn.sym ∧ c.retTy = fn.retTy ∧ ArgsOk fn args ∧
      newBlks.length = (fn.locals.filter (·.isAddressTaken)).length⌝ -∗
    S.pre args -∗ lift (stackLocalsHeap prog.tags fn.locals newBlks) -∗
    wpA prog ext [] c fn.body [] (fnTys fn)
      (updateAddrs prog.tags fn.locals newBlks (entryEnv fn args)) newBlks
      (fnPost prog c (S.post args)))

instance fnHolds_persistent {fn : FnDef} {S : FnSpec GF} :
    Persistent (fnHolds (GF := GF) prog ext fn S) := by
  unfold fnHolds; infer_instance

/-- General `fnHolds` introduction (supports address-taken `fn.locals`). -/
theorem fnHolds_intro_taken {fn : FnDef} {S : FnSpec GF}
    (h : ∀ (args : List AbsVal) (c : Frame) (newBlks : List BlockId),
      c.fnSym = fn.sym → c.retTy = fn.retTy → ArgsOk fn args →
      newBlks.length = (fn.locals.filter (·.isAddressTaken)).length →
      iprop(S.pre args ∗ lift (stackLocalsHeap prog.tags fn.locals newBlks))
      ⊢ wpA prog ext [] c fn.body [] (fnTys fn)
          (updateAddrs prog.tags fn.locals newBlks (entryEnv fn args)) newBlks
          (fnPost prog c (S.post args))) :
    ⊢ fnHolds prog ext fn S := by
  unfold fnHolds
  iintro !> %args %c %newBlks %hc Hpre Hstk
  iapply h args c newBlks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  iframe

/-- `fnHolds` from a proof of the body in every return context when `fn` has no address-taken
locals (`fn.locals.all (fun d => !d.isAddressTaken) = true`). -/
theorem fnHolds_intro {fn : FnDef} {S : FnSpec GF}
    (hna : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (h : ∀ (args : List AbsVal) (c : Frame), c.fnSym = fn.sym → c.retTy = fn.retTy →
      ArgsOk fn args → S.pre args ⊢ wpA prog ext [] c fn.body [] (fnTys fn) (entryEnv fn args) []
        (fnPost prog c (S.post args))) :
    ⊢ fnHolds prog ext fn S := by
  refine fnHolds_intro_taken fun args c newBlks hsym hrty hargs hlen => ?_
  have hnil : newBlks = [] := by
    rw [filter_taken_of_none hna] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  subst hnil
  rw [updateAddrs_none_taken hna]
  iintro ⟨Hpre, -⟩
  iapply h args c hsym hrty hargs $$ Hpre

/-- **Recursion.** A function body may use its own specification at every call: the call rule
asks for it only later. -/
theorem fnHolds_rec {fn : FnDef} {S : FnSpec GF} :
    iprop(□ ((▷ fnHolds prog ext fn S) -∗ fnHolds prog ext fn S)) ⊢ fnHolds prog ext fn S := by
  iintro #H
  iloeb as IH
  iapply H $$ IH

/-- Frame and consequence rule for `fnHolds`: adapts a verified function spec to a stronger
precondition / weaker postcondition while framing `F` across the call. -/
theorem fnHolds_frame_conseq {fn : FnDef} {S1 S2 : FnSpec GF} {F : IProp GF}
    (h1 : ⊢ fnHolds (GF := GF) prog ext fn S1)
    (hpre : ∀ args, S2.pre args ⊢ iprop(S1.pre args ∗ F))
    (hpost : ∀ args rv, iprop(S1.post args rv ∗ F) ⊢ S2.post args rv) :
    ⊢ fnHolds (GF := GF) prog ext fn S2 := by
  unfold fnHolds at h1 ⊢
  iintro !> %args %c %newBlks %hc Hpre Hstk
  icases hpre args $$ Hpre with ⟨Hp1, HF⟩
  ihave Hwp := h1 $$ %args %c %newBlks %hc Hp1 Hstk
  unfold wpA; iintro %loc %addr %tys %sblks %hl
  iapply wpC_wand; isplitr [HF]
  · iapply Hwp $$ %loc %addr %tys %sblks %hl
  · iintro %t %fr Hfn; unfold fnPost
    icases Hfn with ⟨%av, %S, %hS, Hrd⟩
    iexists av, S; isplitr; · (ipureintro; exact hS)
    isplit
    · icases Hrd with ⟨Hr, -⟩; iexact Hr
    · icases Hrd with ⟨-, Hsr, Hr1⟩; isplitl [Hsr]; · iexact Hsr
      iapply hpost args av; iframe

/-! ## Returning -/

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {blks : List BlockId}

/-- `return e`. -/
theorem wpA_ret {e : Expr} {av av' : AbsVal} {R : AbsVal → IProp GF}
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(evalA prog env e av ∧ (stackRes blks ∗ R av'))
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env blks (fnPost prog c R) := by
  refine .trans ?_ wpA_return
  unfold fnPost evalA
  iintro H %loc %addr %tys %sblks %hl
  iexists av', blks
  isplitr
  · ipureintro; exact hl.stk
  · iapply and_mono_left (reads_mono (GF := GF) fun σ hφ => ?_) $$ H
    obtain ⟨sv, hev, hto⟩ := hφ loc addr hl.vals hl.addrs
    obtain ⟨sv', hcs, hto'⟩ := pureCast_sound hto hcast
    exact ⟨rfl, rfl, rfl, .inl ⟨some e, sv', rfl, by simp [returnVal?, mkFrame, hev, hcs], hto'⟩⟩

/-- `return;` in a `void` function. -/
theorem wpA_ret_void {R : AbsVal → IProp GF} (hv : c.retTy.isVoid = true) :
    iprop(stackRes blks ∗ R .void)
    ⊢ wpA prog ext K c (.returnStmt none) k tysL env blks (fnPost prog c R) := by
  refine .trans ?_ wpA_return
  unfold fnPost
  iintro H %loc %addr %tys %sblks %hl
  iexists .void, blks
  isplitr
  · ipureintro; exact hl.stk
  · isplit
    · iapply reads_pure fun σ => ?_
      exact ⟨rfl, rfl, rfl, .inl ⟨none, .void, rfl, by simp [returnVal?, mkFrame, hv], rfl⟩⟩
    · iexact H

/-- The end of the body of a `void` function. -/
theorem wpA_ret_end {R : AbsVal → IProp GF} (hv : c.retTy.isVoid = true) :
    iprop(stackRes blks ∗ R .void)
    ⊢ wpA prog ext K c .skip [] tysL env blks (fnPost prog c R) := by
  refine .trans ?_ (wpA_exit _)
  unfold fnPost
  iintro H %loc %addr %tys %sblks %hl
  iexists .void, blks
  isplitr
  · ipureintro; exact hl.stk
  · isplit
    · iapply reads_pure fun σ => ?_
      exact ⟨rfl, rfl, rfl, .inr ⟨rfl, hv, rfl⟩⟩
    · iexact H

/-! ## Calling -/

private theorem and_sep_frame {A B C : IProp GF} : iprop((A ∧ B) ∗ C) ⊢ iprop(A ∧ (B ∗ C)) :=
  and_intro ((sep_mono_left and_elim_l).trans sep_elim_left) (sep_mono_left and_elim_r)

/-- Use the resource `R` under a `Reads` conjunct to obtain a pure fact and a new resource. -/
theorem and_wand_exists {α : Type} {A X R : IProp GF} {p : α → Prop} {W : α → IProp GF} :
    iprop((A ∧ (X ∗ R)) ∗ (R -∗ ∃ x, ⌜p x⌝ ∗ W x)) ⊢ iprop(∃ x, ⌜p x⌝ ∗ (A ∧ (X ∗ W x))) := by
  have h2 : iprop((X ∗ R) ∗ (R -∗ ∃ x, ⌜p x⌝ ∗ W x)) ⊢ iprop(∃ x, ⌜p x⌝ ∗ (X ∗ W x)) := by
    iintro ⟨⟨HX, HR⟩, HC⟩
    icases HC $$ HR with ⟨%x, %hp, HW⟩
    iexists x
    iframe
    ipureintro; exact hp
  refine and_sep_frame.trans ((and_mono_right h2).trans (and_exists_left.mp.trans ?_))
  refine exists_elim fun x => .trans ?_ (exists_intro x)
  refine pure_elim (p x) (and_elim_r.trans sep_elim_left) fun hp => ?_
  refine (and_mono_right sep_elim_right).trans ?_
  iintro H
  isplitr
  · ipureintro; exact hp
  · iexact H

variable {Q : Stmt → Frame → IProp GF}

/-- **Call of a program function**, through any callee expression that evaluates to a pointer
to it. One frame of stack is spent for the duration of the call, and any address-taken locals of
`fn` are allocated into the callee frame and handed to its proof. The specification of the callee
is needed only after the step into it (`▷`). -/
theorem wpA_call {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fn : FnDef} {argVals : List AbsVal}
    (S : FnSpec GF)
    (hfind : prog.findFn? sym = some fn)
    (hfit : localsFit prog.tags fn.locals)
    (hsig : (CTy.fnPtr rty ptys va).unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hargs : ArgsOk fn argVals)
    (hvoid : fn.retTy.isVoid = true → dst? = none) :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args argVals) ∧
      (stackFuel 1 ∗ ▷ (fnHolds prog ext fn S ∗ S.pre argVals ∗
        ∀ rv, S.post argVals rv -∗ ∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗
          (stackFuel 1 -∗ wpA prog ext K c .skip k tysL env' blks Q))))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  unfold fnHolds wpA wpC evalA evalListA stackFuel
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_step_push
    (fun σ =>
      (∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
        ∃ sv, Eval.evalExpr prog loc addr σ.g σ.m callee = some sv ∧
          toAbsVal sv = some (.fnPtr sym (.fnPtr rty ptys va))) ∧
      (∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
        ∃ svs, Eval.evalExprList prog loc addr σ.g σ.m args = some svs ∧
          svs.mapM toAbsVal = some argVals))
    (fun h => h = Heaplet.ofStackFuel 1)
    (fun e' h' => ∃ (coerced : List Val) (addrLocs : LocalAddrEnv) (newBlks : List BlockId),
      e' = .run fn.body
        ({ mkFrame (entryFrameTaken fn dst? coerced addrLocs newBlks.reverse)
              (entryLocals fn coerced)
              addrLocs (Eval.localTyEnvOfList (fnTys fn)) newBlks.reverse with rest := [] ++ [] } ::
          { mkFrame c loc addr tys sblks with rest := k ++ K } :: rest) ∧
      newBlks.length = (fn.locals.filter (·.isAddressTaken)).length ∧
      stackLocalsHeap prog.tags fn.locals newBlks h' ∧
      EnvAgree (updateAddrs prog.tags fn.locals newBlks (entryEnv fn argVals))
        (entryLocals fn coerced) ∧
      AddrEnvAgree (updateAddrs prog.tags fn.locals newBlks (entryEnv fn argVals)) addrLocs)
    (by
      intro o σ h F ⟨hcal, hargsE⟩ hP hop
      subst hP
      obtain ⟨svC, hevC, htoC⟩ := hcal loc addr hl.vals hl.addrs
      obtain ⟨sargs, hevA, hmapA⟩ := hargsE loc addr hl.vals hl.addrs
      cases toAbsVal_fnPtr htoC
      have hlenSA : sargs.length = argVals.length := mapM_length hmapA
      obtain ⟨coerced, hco, hmapC⟩ := coerceArgs_gen_sound (ptys := fn.params.map (·.2))
        (va := fn.variadic) (by simpa [hlenSA] using hargs.1) hmapA (by simpa using hargs.2)
      have hlenC : coerced.length = argVals.length := mapM_length hmapC
      have hn : fn.params.length ≤ coerced.length := by
        have h1 := hargs.1
        cases hv : fn.variadic <;> simp [hv] at h1 <;> omega
      have hpushLt : σ.m.stackDepth < σ.m.maxStackDepth := by
        have hst := hop.2.1.1
        simp only [Heaplet.op, Heaplet.ofStackFuel] at hst
        omega
      let m1 : Mem := { σ.m with stackDepth := σ.m.stackDepth + 1 }
      have hholds1 : Heaplet.Holds σ.g m1 F :=
        Heaplet.holds_pushFrame hop.2.1 (by simp [Mem.pushFrame, hpushLt, m1])
      obtain ⟨addrLocs, newBlks, m2, hNew, halloc, hlenBlks, haddr', hsh, hcNew, hh2, hsd2, hro2⟩ :=
        holds_allocStackLocals (tags := prog.tags) (base := o.base) hfit (idx := 0) (m := m1)
          (addr := {}) (blks := []) (env := entryEnv fn argVals) (H := F)
          (addrEnvAgree_ofFn _ {}) hholds1
      have halloc' : allocStack prog.tags m1 o fn.locals {} = some (addrLocs, newBlks.reverse, m2) := by
        simpa [allocStack] using halloc
      have hvalsEq : (updateAddrs prog.tags fn.locals newBlks (entryEnv fn argVals)).vals =
          (entryEnv fn argVals).vals := by
        have hgo : ∀ (ds : List LocalDecl) (bs : List BlockId) (e : AbsEnv),
            (updateAddrs prog.tags ds bs e).vals = e.vals := by
          intro ds
          induction ds with
          | nil => intro _ _; rfl
          | cons d rest ih =>
            intro bs e
            simp only [updateAddrs]
            cases htk : d.isAddressTaken with
            | false => exact ih bs e
            | true =>
              cases bs with
              | nil => rfl
              | cons b rb =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact (ih rb (e.updateAddr d.name b _)).trans rfl
        exact hgo fn.locals newBlks (entryEnv fn argVals)
      have hag : EnvAgree (updateAddrs prog.tags fn.locals newBlks (entryEnv fn argVals))
          (entryLocals fn coerced) := by
        intro name v hv
        rw [hvalsEq] at hv
        exact envAgree_zip (by simp; omega) (mapM_toAbsVal_take _ hmapC) name v hv
      refine ⟨_, ⟨σ.g, m2, σ.os⟩, hNew, ?_,
        ⟨hcNew, hh2, hop.2.2.1,
          (fun bs hbs => let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hro2 b' bs hro⟩),
          hop.2.2.2.2⟩,
        Nat.le_of_eq hsd2.symm,
        coerced, addrLocs, newBlks, rfl, hlenBlks, hsh, hag, haddr'⟩
      rw [stepStmt_call_taken_ok hevC hevA hfind hsig hco hpushLt halloc']; rfl)
  isplit
  · icases H with ⟨H, -⟩
    iapply reads_and $$ H
  · icases H with ⟨-, ⟨Hfuel, H⟩⟩
    isplitl [Hfuel]
    · iexact Hfuel
    iintro !> %e' %h' %hp HstkFrag Htok
    obtain ⟨coerced, addrLocs, newBlks, rfl, hlenBlks, hsh, hag, haddr'⟩ := hp
    icases H with ⟨#Hfn, Hpre, Hcont⟩
    iapply Hfn $$ %argVals %(entryFrameTaken fn dst? coerced addrLocs newBlks.reverse) %newBlks
      %(⟨rfl, rfl, hargs, hlenBlks⟩) Hpre [HstkFrag]
      %(entryLocals fn coerced)
      %addrLocs %(Eval.localTyEnvOfList (fnTys fn)) %newBlks.reverse
      %(⟨localTyEnvOfList_getElem? _, hag, haddr', fun _ hb => List.mem_reverse.mp hb⟩)
      %({ mkFrame c loc addr tys sblks with rest := k ++ K } :: rest) %Φ
    · unfold lift
      iexists h'; iframe; ipureintro; exact hsh
    iintro %t %fr' Hpost
    unfold fnPost
    icases Hpost with ⟨%av, %Sb, %hsub, Hpost⟩
    icases and_wand_exists $$ [Hpost Hcont] with ⟨%env', %hbind, H2⟩
    · isplitl [Hpost]
      · iexact Hpost
      · iapply Hcont
    iapply fupd_wp
    imod (show ⊢ iprop(|==> ownFrag (GF := GF) Heaplet.empty) from
      iOwn_unit (F := HeapF) (γ := CGS.γ (GF := GF)) (ε := UORA.unit)) with Hemp
    imodintro
    iapply wp_step_pop (RetVal prog (entryFrameTaken fn dst? coerced addrLocs newBlks.reverse) t fr' av)
      (stackOwned Sb)
      (fun e' h' => ∃ (loc' : LocalEnv) (hrest : Heaplet),
        e' = .run .skip ({ mkFrame c loc' addr tys sblks with rest := k ++ K } :: rest) ∧
        h' = Heaplet.op (Heaplet.ofStackFuel 1) hrest ∧
        LocalsAre tysL env' blks loc' addr tys sblks)
      (by
        intro o σ h F hφ hP hop hpos
        obtain ⟨rv, hto, hstepEq⟩ := stepStmt_ret_ok (ext := ext)
          (caller := { mkFrame c loc addr tys sblks with rest := k ++ K }) (rs := rest) hφ rfl hvoid
        obtain ⟨loc', hl', hbindEq⟩ := bindRet_sound hl hto hbind
        obtain ⟨h1, hc1, hh1, hsd1, hro1⟩ :=
          holds_freeStack fr'.stackBlks Sb σ.m h hP hop.1 hop.2.1 (fun b hb => .inl (hsub b hb))
        have hpop := Heaplet.holds_popFrame hh1 (by rw [hsd1]; exact hpos)
        have hcc := compat_assoc_rev hc1 (compat_ofStackFuel_left 1 _)
        refine ⟨_, ⟨σ.g, (σ.m.freeStack fr'.stackBlks).popFrame, σ.os⟩,
          Heaplet.op (Heaplet.ofStackFuel 1) h1, ?_,
          ⟨hcc.2, ?_, hop.2.2.1,
            (fun bs hbs => let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hro1 b' bs hro⟩),
            hop.2.2.2.2⟩,
          ?_, loc', h1, rfl, rfl, hl'⟩
        · rw [(hstepEq o).trans (hbindEq c (k ++ K) rest σ.g _ σ.os)]; rfl
        · rw [Heaplet.op_assoc _ _ _ hcc.1 hcc.2]; exact hpop
        · show σ.m.stackDepth ≤ (σ.m.freeStack fr'.stackBlks).stackDepth - 1 + 1
          rw [hsd1]; omega)
    isplit
    · icases H2 with ⟨H2, -⟩
      iexact H2
    · icases H2 with ⟨-, ⟨Hstk, Hw⟩⟩
      isplitl [Hstk Htok Hemp]
      · isplitr [Htok]
        · unfold stackRes lift
          icases Hstk with (%hnil | ⟨%hS, %hSo, Hf⟩)
          · iexists Heaplet.empty; iframe; ipureintro; subst hnil; rfl
          · iexists hS; iframe; ipureintro; exact hSo
        · iexact Htok
      iintro !> %e' %h' %hp Hf
      obtain ⟨loc', hrest, rfl, rfl, hl'⟩ := hp
      icases (ownFrag_op (compat_ofStackFuel_left 1 hrest)).mp $$ Hf with ⟨Hfuel, -⟩
      iapply Hw $$ [Hfuel] %loc' %addr %tys %sblks %hl' %rest %Φ Hk
      unfold lift
      iexists _; iframe; ipureintro; rfl

end

end Logic
