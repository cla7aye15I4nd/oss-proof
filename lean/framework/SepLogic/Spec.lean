import SepLogic.SafeN
import SepLogic.Heap

/-!
# Function Specs, the Spec Table, and Whole-Program Validity (`SepLogic.Spec`)

A `FnSpec` is pure data. `FnValid n f S` says that *any* call site of `f` whose owned
heaplet satisfies `S.pre` is safe for `n` steps, provided the caller's continuation is
safe for every outcome satisfying `S.post`; the caller's frame `F` is quantified, so
framing is free. `S.ro` is the read-only part of the contract: a condition on that
frame, which the function can rely on and cannot disturb. `table_valid` closes the recursion: each function body is verified
against the table at the previous index, so direct recursion, mutual recursion and
calls through function pointers need no ordering of the call graph and no measure.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

structure FnSpec where
  paramTys : List CTy
  variadic : Bool := false
  retTy : CTy
  /-- Logical variables shared by the pre- and postcondition (for instance, which
  block a pointer argument refers to and what kind of object it is). -/
  ghost : Type := Unit
  pre : ghost → List Val → HProp
  /-- What the function only reads: a condition on the caller's frame. Whatever is
  named here stays with the caller, cannot be changed by the function, and may be
  shared between arguments. -/
  ro : ghost → List Val → PMem → Prop := fun _ _ _ => True
  post : ghost → List Val → Val → HProp

/-- The spec table `Γ`. -/
abbrev SpecTable := String → Option FnSpec

/-- Validity of `f` against `S` up to index `n`, in continuation-passing form. It is
stated for every `j ≤ n` so that it can be used at the smaller indices that arise
inside loops. -/
def FnValid (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem)
    (n : Nat) (f : String) (S : FnSpec) : Prop :=
  ∀ (j : Nat), j ≤ n → ∀ (s : RunState) (fnTy : CTy) (argVals : List (Val × CTy)) (fs : List ExprFrame) (ctx : ExprCtx)
    (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont)
    (args : List Val) (g : S.ghost) (h F : PMem),
    stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k) →
    fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic →
    coerceCallArgs m S.paramTys S.variadic argVals = some args →
    S.pre g args h → S.ro g args F → Holds m h F → PMem.Sub G F →
    (∀ rv m' os' h', S.post g args rv h' → Holds m' h' F →
      SafeN prog cfg ext j (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) →
    SafeN prog cfg ext j s

/-- Every entry of the table is valid at index `n`. -/
def TableValid (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem)
    (Γ : SpecTable) (n : Nat) : Prop :=
  ∀ f S, Γ f = some S → FnValid prog cfg ext G n f S

/-- Agreement between a contract and an internal definition. The last equality checks both
the return type and the runtime dispatch guard. Closed signatures can discharge it by reduction. -/
structure CheckedFnSignature (fn : FnDef) (ret : CTy) (argTys : List CTy) (varargs : Bool) : Prop where
  params : fn.params.map (·.ty) = argTys
  variadic : fn.variadic = varargs
  checkedReturn : (fn.retTy, internalCallCompatible (.fnPtr ret argTys varargs) fn) = (ret, true)

theorem CheckedFnSignature.retTy {fn ret params variadic}
    (h : CheckedFnSignature fn ret params variadic) : fn.retTy = ret :=
  congrArg Prod.fst h.checkedReturn

theorem CheckedFnSignature.compatible {fn ret params variadic site}
    (h : CheckedFnSignature fn ret params variadic) (hsig : site.unqual = .fnPtr ret params variadic) :
    internalCallCompatible site fn = true := by
  have hc : internalCallCompatible (.fnPtr ret params variadic) fn = true := congrArg Prod.snd h.checkedReturn
  simpa only [internalCallCompatible, hsig, CTy.unqual] using hc

abbrev FnDefOK (fn : FnDef) (S : FnSpec) : Prop :=
  CheckedFnSignature fn S.retTy S.paramTys S.variadic

/-- The proof obligation for the body of an internal function: from any state right
after parameter passing, the body is safe for `n` steps. -/
def BodyValid (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem)
    (n : Nat) (f : String) (fn : FnDef) (S : FnSpec) : Prop :=
  ∀ (args : List Val) (argVals : List (Val × CTy)) (g : S.ghost) (h F : PMem) (m : Mem)
    (os : OSState) (env : Env) (blks : List BlockId) (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont),
    coerceCallArgs m S.paramTys S.variadic argVals = some args →
    S.pre g args h → S.ro g args F → Holds m h F → PMem.Sub G F →
    (∀ rv m' os' h', S.post g args rv h' → Holds m' h' F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) →
    (∃ callEnv callBlks m1,
      pushCallParams prog.tags m (fun _ => 0) 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics f ++ prog.globalEnv) [] = some (callEnv, callBlks, m1)) ∧
    ∀ base callEnv callBlks m1,
      pushCallParams prog.tags m base 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics f ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) →
      SafeN prog cfg ext n
        (.running (.stmt fn.body) callEnv callBlks m1 os
          (.callFrame env blks fn.retTy fn.body fs ctx k))

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

theorem FnValid.le {m n : Nat} {f : String} {S : FnSpec} (hmn : m ≤ n)
    (h : FnValid prog cfg ext G n f S) : FnValid prog cfg ext G m f S :=
  fun j hj => h j (Nat.le_trans hj hmn)

theorem TableValid.le {Γ : SpecTable} {m n : Nat} (hmn : m ≤ n)
    (h : TableValid prog cfg ext G Γ n) : TableValid prog cfg ext G Γ m :=
  fun f S hf => (h f S hf).le hmn

theorem FnValid.zero (f : String) (S : FnSpec) : FnValid prog cfg ext G 0 f S := by
  intro j hj s fnTy argVals fs ctx env blks m os k args g h F hd _ _ _ _ _ _ _
  have : j = 0 := Nat.le_zero.mp hj
  subst this
  exact not_isUB_of_callFn hd

/-- A body verified at index `n` makes the function valid at index `n + 1`:
the call step itself pays for the index. -/
theorem fnValid_succ_of_body {n : Nat} {f : String} {fn : FnDef} {S : FnSpec}
    (hfn : prog.fns f = some fn) (hok : FnDefOK fn S)
    (hb : ∀ i, i ≤ n → BodyValid prog cfg ext G i f fn S) :
    FnValid prog cfg ext G (n + 1) f S := by
  intro j hj s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH hG hk
  cases j with
  | zero => exact not_isUB_of_callFn hd
  | succ i =>
    have hi : i ≤ n := Nat.le_of_succ_le_succ hj
    have hco' : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some args := by
      rw [hok.params, hok.variadic]; exact hco
    obtain ⟨hwit, hbody⟩ := hb i hi args argVals g h F m os env blks fs ctx k hco hpre hro hH hG
      (fun rv m' os' h' hq hH' => (hk rv m' os' h' hq hH').pred)
    refine ⟨not_isUB_of_callFn hd, ?_⟩
    intro s' hstep
    obtain ⟨base, callEnv, callBlks, m', hpush, rfl⟩ :=
      step_call_internal_inv hd hfn (hok.compatible hsig) hco' hwit hstep
    exact hbody base callEnv callBlks m' hpush

/-- **Whole-table validity.** Each entry is either valid outright (an external
function, or a function still on the assumed list) or is an internal function whose
body is valid at index `n` *assuming the whole table at index `n`*. No ordering of
the call graph is required. -/
theorem table_valid {Γ : SpecTable}
    (hentries : ∀ f S, Γ f = some S →
      (∀ n, FnValid prog cfg ext G n f S) ∨
      (∃ fn, prog.fns f = some fn ∧ FnDefOK fn S ∧
        ∀ n, TableValid prog cfg ext G Γ n → BodyValid prog cfg ext G n f fn S)) :
    ∀ n, TableValid prog cfg ext G Γ n := by
  intro n
  induction n with
  | zero => exact fun f S _ => FnValid.zero f S
  | succ n ih =>
    intro f S hΓ
    rcases hentries f S hΓ with hall | ⟨fn, hfn, hok, hbody⟩
    · exact hall (n + 1)
    · exact fnValid_succ_of_body hfn hok (fun i hi => hbody i (ih.le hi))

/-- The ratchet: functions on the list `U` are taken as hypotheses (never axioms);
every other entry must come with a verified body. -/
theorem table_valid_of_assumed {Γ : SpecTable} (U : List String)
    (hU : ∀ f S, Γ f = some S → f ∈ U → ∀ n, FnValid prog cfg ext G n f S)
    (hbody : ∀ f S, Γ f = some S → f ∉ U →
      ∃ fn, prog.fns f = some fn ∧ FnDefOK fn S ∧
        ∀ n, TableValid prog cfg ext G Γ n → BodyValid prog cfg ext G n f fn S) :
    ∀ n, TableValid prog cfg ext G Γ n := by
  refine table_valid (fun f S hΓ => ?_)
  by_cases hmem : f ∈ U
  · exact .inl (hU f S hΓ hmem)
  · exact .inr (hbody f S hΓ hmem)

/-! ## Tables given as lists -/

/-- The table that maps each listed name to its spec. Lookups compute, so a call site
finds its callee's spec by `rfl`. -/
def SpecTable.ofList (l : List (String × FnSpec)) : SpecTable := fun f => l.lookup f

/-- How one entry of a table is justified: it is valid outright (an imported or
external function, or one still assumed), or it is a function of the program whose
body is verified against the whole table. -/
inductive Entry (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem)
    (Γ : SpecTable) (f : String) (S : FnSpec) : Prop where
  | valid (h : ∀ n, FnValid prog cfg ext G n f S)
  | body (fn : FnDef) (hfn : prog.fns f = some fn) (hok : FnDefOK fn S)
      (hb : ∀ n, TableValid prog cfg ext G Γ n → BodyValid prog cfg ext G n f fn S)

/-- One justification per listed entry. -/
def Entries (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem) (Γ : SpecTable) :
    List (String × FnSpec) → Prop
  | [] => True
  | (f, S) :: rest => Entry prog cfg ext G Γ f S ∧ Entries prog cfg ext G Γ rest

private theorem entries_lookup {Γ : SpecTable} :
    ∀ {l : List (String × FnSpec)} {f : String} {S : FnSpec},
      Entries prog cfg ext G Γ l → l.lookup f = some S → Entry prog cfg ext G Γ f S
  | [], _, _, _, h => by cases h
  | (f', S') :: rest, f, S, hE, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      have hf : f = f' := by simpa using heq
      cases h
      subst hf
      exact hE.1
    · exact entries_lookup hE.2 h

/-- **Whole-table validity, list form.** A library states its table as a list and
supplies one `Entry` per line. -/
theorem table_valid_ofList (l : List (String × FnSpec))
    (h : Entries prog cfg ext G (SpecTable.ofList l) l) :
    ∀ n, TableValid prog cfg ext G (SpecTable.ofList l) n := by
  refine table_valid (fun f S hf => ?_)
  cases entries_lookup h hf with
  | valid hv => exact .inl hv
  | body fn hfn hok hb => exact .inr ⟨fn, hfn, hok, hb⟩

theorem stepDet_returnVal_stop (rv : Val) (ty rt : CTy) (mods : ModSet)
    (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) :
    stepDet prog cfg (.running (.expr (.ret (.rval rv ty) []) .returnVal mods) env blks m os (.stop rt)) =
      if rt.isVoid then some (.next (.returned .void (m.freeStack blks) os))
      else (castVal m rt rv).map fun cv => .next (.returned cv (m.freeStack blks) os) := by
  cases rv <;> rfl

/-- **Adequacy.** A valid table makes the program safe (in the sense of the trusted
`C99.Sem.Safe`) from any state that is about to call an entry point whose
precondition holds. -/
theorem entry_safe {Γ : SpecTable} (hΓ : ∀ n, TableValid prog cfg ext G Γ n)
    {f : String} {S : FnSpec} (hf : Γ f = some S)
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
  rw [safe_iff_forall_safeN]
  intro n
  refine hΓ n f S hf n (Nat.le_refl n) s0 fnTy argVals [] .returnVal env [] m os (.stop S.retTy) args g h F
    hd hsig hco hpre hro hH hG ?_
  intro rv m' os' h' hq _
  rcases hret rv h' m' hq with hv | ⟨cv, hcv⟩
  · refine SafeN.of_det (s' := .returned .void (m'.freeStack []) os') ?_ SafeN.returned
    rw [stepDet_returnVal_stop]; simp [hv]
  · by_cases hv : S.retTy.isVoid = true
    · refine SafeN.of_det (s' := .returned .void (m'.freeStack []) os') ?_ SafeN.returned
      rw [stepDet_returnVal_stop]; simp [hv]
    · refine SafeN.of_det (s' := .returned cv (m'.freeStack []) os') ?_ SafeN.returned
      rw [stepDet_returnVal_stop]; simp [hv, hcv]

end

end C99.Logic
