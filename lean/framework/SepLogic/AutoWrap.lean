import Lean
import SepLogic.AutoStruct
import SepLogic.Alloc
import SepLogic.Adequacy

/-!
# Automated Wrapper Composition & Adequacy Tactics (`SepLogic.AutoWrap`)

Class 2 deterministic tactics for step-indexed separation logic (`C99.Logic`) that automate
small-footprint verification of thin forwarding wrappers, allocator (`free` / `malloc`) wrappers,
bottom-up `TableValid` composition across call-graph SCCs, and public-API adequacy lifting to
`C99.Sem.Safe` / `C99.Spec.FramePreserved`:

- `ApiCallSafeAt`: public call-site safety, postcondition extraction (`RetPost`), OS invariant
  preservation, and `C99.Spec.FramePreserved` over `C99.Spec.callState`.
- `TableValid.empty`, `TableValid.cons_valid`, `FnValid.ofBody_using`, `TableValid.cons_body`:
  bottom-up composition combinators for `SpecTable.ofList`.
- `c_call_step` / `c_open_ret`: automatic callee symbol resolution, argument coercion, frame
  monotonicity / spatial entailment at call sites, and postcondition unpacking.
- `c_free_wrap`, `c_call_forward`, `c_wrapper`: one-line compound provers for Class 2 wrappers
  (direct and null-guarded `free`/`malloc` wrappers, null-guarded forwarders, and multi-call
  chains).
- `c_adequacy_api`: one-line bridge from `TableValid` + `FnSpec` to `ApiCallSafeAt` /
  `C99.Sem.Safe` via `SepLogic.Adequacy`.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Spec C99.Proof

/-! ## Call-step and bottom-up `TableValid` composition helpers -/

/-- Deterministic `.callFn` reduction for zero-argument function calls (complementing
`stepDet_callArg_last` for calls with one or more arguments). -/
theorem stepDet_callFn_zero {prog : Prog} {cfg : PointerConfig}
    (sym : String) (fnTy : CTy) (fs : List ExprFrame) (ctx : ExprCtx) (mods : ModSet)
    (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont) :
    stepDet prog cfg
      (.running (.expr (.ret (.rval (.fnPtr sym) fnTy) (.callFnF [] :: fs)) ctx mods)
        env blks m os k) =
      some (.callFn sym fnTy [] fs ctx env blks m os k) := rfl

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- The empty specification table is valid at every step index. -/
theorem TableValid.empty (n : Nat) :
    TableValid prog cfg ext G (SpecTable.ofList []) n := by
  intro f S hf
  cases hf

/-- Extend a verified specification table with an already-verified `FnValid` entry. -/
theorem TableValid.cons_valid {f : String} {S : FnSpec} {rest : List (String × FnSpec)} {n : Nat}
    (hf : FnValid prog cfg ext G n f S)
    (hrest : TableValid prog cfg ext G (SpecTable.ofList rest) n) :
    TableValid prog cfg ext G (SpecTable.ofList ((f, S) :: rest)) n := by
  intro g T hg
  change ((f, S) :: rest).lookup g = some T at hg
  simp only [List.lookup] at hg
  split at hg
  · rename_i heq
    have hgf : g = f := by simpa using heq
    subst hgf; cases hg; exact hf
  · exact hrest g T hg

/-- Bottom-up export: verify a function body against an already-verified callee table `Γ`
to obtain `FnValid` at every step index. -/
theorem FnValid.ofBody_using {Γ : SpecTable} {f : String} {fn : FnDef} {S : FnSpec}
    (hfn : prog.fns f = some fn) (hok : FnDefOK fn S)
    (hΓ : ∀ n, TableValid prog cfg ext G Γ n)
    (hb : ∀ n, TableValid prog cfg ext G Γ n → BodyValid prog cfg ext G n f fn S) :
    ∀ n, FnValid prog cfg ext G n f S :=
  FnValid.ofBody hfn hok (fun i => hb i (hΓ i))

/-- Bottom-up table extension: add an internal function `(f, S)` whose body is verified
against the already-verified table `rest`. -/
theorem TableValid.cons_body {f : String} {fn : FnDef} {S : FnSpec}
    {rest : List (String × FnSpec)}
    (hfn : prog.fns f = some fn) (hok : FnDefOK fn S)
    (hrest : ∀ n, TableValid prog cfg ext G (SpecTable.ofList rest) n)
    (hb : ∀ n, TableValid prog cfg ext G (SpecTable.ofList rest) n →
      BodyValid prog cfg ext G n f fn S) :
    ∀ n, TableValid prog cfg ext G (SpecTable.ofList ((f, S) :: rest)) n :=
  fun n => TableValid.cons_valid (FnValid.ofBody_using hfn hok hrest hb n) (hrest n)

end

/-! ## `free` and `malloc` adapter lemmas -/

private theorem extOk_free_inv_wrap {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "free") :
    retA = .void ∧ osB = osA ∧
      ((args = [.null] ∧ mB = mA) ∨ ∃ b, args = [.ptr b 0] ∧ mA.free b = some mB) := by
  cases hext
  case free_null => exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  case free_ok b hfree => exact ⟨rfl, rfl, .inr ⟨b, rfl, hfree⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "free" = "lseek" ∨ "free" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn; exact absurd (by assumption : "free" = "snprintf" ∨ "free" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn; exact absurd (by assumption : "free" = "snprintf" ∨ "free" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

/-- `free` under the trusted libc model preserves the OS state unchanged. -/
theorem libc_free_os_eq {args : List Val} {m1 m2 : Mem} {o1 o2 : OSState} {rv : Val}
    (h : Libc.ExtStep "free" args m1 o1 (.ok rv m2 o2)) : o2 = o1 :=
  (extOk_free_inv_wrap h rfl).2.1

/-- `free` under the trusted libc model allocates no new blocks, so `ExtNewBlocksOkOn` holds
for every `allowed` block set. -/
theorem extNewBlocksOkOn_free (allowed : BlockSet) :
    ExtNewBlocksOkOn Libc.ExtStep ["free"] allowed := by
  intro sym hsym args m1 o1 rv m2 o2 hok b blk hsome
  simp only [List.mem_singleton] at hsym
  subst hsym
  obtain ⟨_, _, hcase⟩ := extOk_free_inv_wrap hok rfl
  rcases hcase with ⟨_, rfl⟩ | ⟨b', _, hfree⟩
  · exact .inl ⟨blk, hsome, rfl, rfl⟩
  · refine .inl ⟨blk, ?_, rfl, rfl⟩
    unfold Mem.free at hfree
    cases hb' : m1.blocks b' with
    | none => simp [hb'] at hfree
    | some blk' =>
      simp only [hb'] at hfree
      cases hk' : blk'.kind with
      | heap =>
        simp only [hk', beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfree
        subst hfree
        by_cases hbb : b = b'
        · subst hbb; simp at hsome
        · simpa [beq_false_of_ne hbb] using hsome
      | stack | global => simp [hk'] at hfree

/-- `free` validity is invariant under `withObserver (restrictExt Libc.ExtStep extSyms) obs Q`
whenever `"free" ∈ extSyms` and `obs ≠ "free"`. -/
theorem free_valid_observer {prog : Prog} {cfg : PointerConfig} {G : PMem}
    {extSyms : List String} {obs : String} {Q : Val → Mem → OSState → Prop}
    (hnfn : prog.fns "free" = none)
    (hmem : "free" ∈ extSyms) (hne : "free" ≠ obs) (n : Nat) :
    FnValid prog cfg (withObserver (restrictExt Libc.ExtStep extSyms) obs Q) G n "free" freeSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  rcases hpre with ⟨rfl, rfl⟩ | ⟨b, sz, rfl, blk, rfl, hkind, _, _⟩
  · refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
    · intro hub
      rw [withObserver_ne _ _ _ hne, restrictExt_mem _ _ hmem] at hub
      exact hub ⟨.void, m, os, Libc.ExtOk.free_null m os⟩
    · intro ret m' os' hext
      rw [withObserver_ne _ _ _ hne, restrictExt_mem _ _ hmem] at hext
      obtain ⟨rfl, rfl, hcase⟩ := extOk_free_inv_wrap hext rfl
      rcases hcase with ⟨_, rfl⟩ | ⟨b, hb, _⟩
      · exact hk _ _ _ PMem.empty rfl hH
      · cases hb
  · have hb : m.blocks b = some blk := hH.block (PMem.single_self b blk)
    have hfree_ex : ∃ m', m.free b = some m' := by simp [Mem.free, hb, hkind]
    refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
    · obtain ⟨m', hfree⟩ := hfree_ex
      intro hub
      rw [withObserver_ne _ _ _ hne, restrictExt_mem _ _ hmem] at hub
      exact hub ⟨.void, m', os, Libc.ExtOk.free_ok b m m' os hfree⟩
    · intro ret m' os' hext
      rw [withObserver_ne _ _ _ hne, restrictExt_mem _ _ hmem] at hext
      obtain ⟨rfl, rfl, hcase⟩ := extOk_free_inv_wrap hext rfl
      rcases hcase with ⟨hnull, _⟩ | ⟨b', hb', hfree⟩
      · cases hnull
      · cases hb'
        have hH0 : Holds m (PMem.union (PMem.single b blk) PMem.empty) F := by
          rw [PMem.union_empty_right]; exact hH
        refine hk _ _ _ PMem.empty rfl (hH0.drop_single (PMem.disj_empty_right _) ?_)
        intro b'' hne'
        unfold Mem.free at hfree
        simp only [hb, hkind, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfree
        subst hfree
        simp [beq_false_of_ne hne']

/-! ## Public API adequacy vocabulary (`ApiCallSafeAt`) & 1-line bridges -/

/-- Public API call-site safety and adequacy at `C99.Spec.callState`:
no execution reaches undefined behaviour (`C99.Sem.Safe`), and every returning trace satisfies
the OS relation `R_os`, the separation-logic postcondition + frame witness `RetPost`, and
`C99.Spec.FramePreserved m m' allowed`. -/
def ApiCallSafeAt (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (gEnv : Env) (m : Mem) (os : OSState) (f : String) (S : FnSpec)
    (g : S.ghost) (args : List Val) (allowed : BlockSet)
    (R_os : OSState → OSState → Prop) : Prop :=
  ∀ s0, callState prog gEnv m os f args = some s0 →
    Safe prog cfg ext s0 ∧
    ∀ ret m' os', Star (Step prog cfg ext) s0 (.returned ret m' os') →
      R_os os os' ∧
      RetPost S g args (frameOutside m allowed) ret m' ∧
      FramePreserved m m' allowed

/-- Direct `C99.Sem.Safe` bridge from `TableValid` at a `C99.Spec.callState` entry point
(no observer construction required when only safety is requested). -/
theorem safe_callState_of_tableValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {Γ : SpecTable} {f : String} {S : FnSpec}
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val} {s0 : RunState}
    {g : S.ghost} {h : PMem} {allowed : BlockSet}
    (hΓ : ∀ n, TableValid prog cfg ext G Γ n)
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
    Safe prog cfg ext s0 :=
  entry_safe hΓ hf (stepDet_of_callState (cfg := cfg) hproto hcs) rfl hco hpre hro
    (holds_frameOutside hdom) (sub_frameOutside hG) hret

/-- 1-line bridge from a polymorphic pure `TableValid` (no external calls) to `ApiCallSafeAt`
with `os' = os` and full `C99.Spec.FramePreserved`, under any `ext : ExtHandler`. -/
theorem apiCallSafeAt_pure_of_tableValid {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {G : PMem} {Γ : SpecTable} {f : String} {S : FnSpec}
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val}
    {g : S.ghost} {h : PMem} {allowed : BlockSet}
    (reserved : List String)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hΓ : ∀ (ext' : ExtHandler) (n : Nat), TableValid prog cfg ext' G Γ n)
    (hf : Γ f = some S)
    (hproto : prog.fnProtos f = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hpre : S.pre g args h)
    (hdom : ∀ b blk, h b = some blk → m.blocks b = some blk ∧ allowed b)
    (hro : S.ro g args (frameOutside m allowed))
    (hG : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ ¬ allowed b)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    ApiCallSafeAt prog cfg ext gEnv m os f S g args allowed (fun o o' => o' = o) :=
  fun _ hcs =>
    tableValid_callState_pure_adequacy reserved hundef hΓ hf hproto hcs hco hpre hdom hro hG hret

/-- 1-line bridge from a `["free"]`-restricted `TableValid` under `Libc.ExtStep` to `ApiCallSafeAt`
with `os' = os` and full `C99.Spec.FramePreserved`. -/
theorem apiCallSafeAt_free_of_tableValid {prog : Prog} {cfg : PointerConfig}
    {G : PMem} {Γ : SpecTable} {f : String} {S : FnSpec}
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val}
    {g : S.ghost} {h : PMem} {allowed : BlockSet}
    (reserved : List String)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hΓ : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog cfg (withObserver (restrictExt Libc.ExtStep ["free"]) obs Q) G Γ n)
    (hf : Γ f = some S)
    (hproto : prog.fnProtos f = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hpre : S.pre g args h)
    (hdom : ∀ b blk, h b = some blk → m.blocks b = some blk ∧ allowed b)
    (hro : S.ro g args (frameOutside m allowed))
    (hG : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ ¬ allowed b)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    ApiCallSafeAt prog cfg Libc.ExtStep gEnv m os f S g args allowed (fun o o' => o' = o) :=
  fun _ hcs =>
    tableValid_callState_adequacy_restrict (R_os := fun o o' => o' = o) ["free"] reserved hundef
      hΓ hf hproto hcs hco hpre hdom hro hG hret
      (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
      (fun sym hmem _ _ _ _ _ _ hok => by
        simp only [List.mem_singleton] at hmem; subst hmem; exact libc_free_os_eq hok)
      (extNewBlocksOkOn_free allowed)

/-- General 1-line bridge from `TableValid` to `ApiCallSafeAt`. -/
theorem apiCallSafeAt_of_tableValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {Γ : SpecTable} {f : String} {S : FnSpec}
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val}
    {g : S.ghost} {h : PMem} {allowed : BlockSet}
    {R_os : OSState → OSState → Prop}
    (reserved : List String)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hΓ : ∀ obs Q, obs ∉ reserved → ∀ n, TableValid prog cfg (withObserver ext obs Q) G Γ n)
    (hf : Γ f = some S)
    (hproto : prog.fnProtos f = some (S.retTy, S.paramTys, S.variadic))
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
    ApiCallSafeAt prog cfg ext gEnv m os f S g args allowed R_os :=
  fun _ hcs =>
    tableValid_callState_adequacy reserved hundef hΓ hf hproto hcs hco hpre hdom hro hG hret
      hOS_refl hOS_trans hOS_ext hNew_ext

/-! ## Call-site symbolic execution rules & tactics -/

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- Empty-heap call rule ordered so `hΓ` resolves the callee's `FnSpec` before the logical
ghost witness `g` is inferred from `hpre` and `hro`. -/
theorem SafeN.call_emp_of {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    {g : S.ghost}
    (hpre : S.pre g args PMem.empty)
    (hro : ∀ F', PMem.Sub F F' → S.ro g args F')
    (hk : ∀ rv m' os', St m' (S.post g args rv :: atoms) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call_emp g hd hΓ hsig hco hS hG hpre hro hk

/-- Empty-heap call rule for specs with `S.ghost = Unit`. -/
theorem SafeN.call_emp_unit {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hunit : S.ghost = Unit)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hpre : S.pre (hunit ▸ ()) args PMem.empty)
    (hro : ∀ F', PMem.Sub F F' → S.ro (hunit ▸ ()) args F')
    (hk : ∀ rv m' os', St m' (S.post (hunit ▸ ()) args rv :: atoms) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call_emp (hunit ▸ ()) hd hΓ hsig hco hS hG hpre hro hk

/-- Empty-heap call rule for specs with a pair ghost `S.ghost = α × β`. -/
theorem SafeN.call_emp_pair {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {α β : Type} {a : α} {b : β}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hpair : S.ghost = (α × β))
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hpre : S.pre (hpair ▸ (a, b)) args PMem.empty)
    (hro : ∀ F', PMem.Sub F F' → S.ro (hpair ▸ (a, b)) args F')
    (hk : ∀ rv m' os', St m' (S.post (hpair ▸ (a, b)) args rv :: atoms) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call_emp (hpair ▸ (a, b)) hd hΓ hsig hco hS hG hpre hro hk

/-- Single-atom call rule for specs with `S.ghost = Unit`. -/
theorem SafeN.call_atom_unit {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hunit : S.ghost = Unit)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hi : nth? atoms i = some A)
    (hpre : ∀ h, A h → S.pre (hunit ▸ ()) args h)
    (hro : ∀ F', PMem.Sub F F' → S.ro (hunit ▸ ()) args F')
    (hk : ∀ rv m' os', St m' (S.post (hunit ▸ ()) args rv :: removeAt atoms i) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call_atom (hunit ▸ ()) hd hΓ hsig hco hS hG hi hpre hro hk

/-- Single-atom call rule ordered so `hΓ` resolves the callee's `FnSpec` before the logical
ghost witness `g` is inferred. -/
theorem SafeN.call_atom_of {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hi : nth? atoms i = some A)
    {g : S.ghost}
    (hpre : ∀ h, A h → S.pre g args h)
    (hro : ∀ F', PMem.Sub F F' → S.ro g args F')
    (hk : ∀ rv m' os', St m' (S.post g args rv :: removeAt atoms i) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call_atom g hd hΓ hsig hco hS hG hi hpre hro hk

end

set_option hygiene false in
/-- Coerce call arguments cleanly into a literal argument list (avoiding `List.reverse` artifacts
from `List.mapM`), falling back to `rfl`. -/
macro "c_coerce_auto" : tactic => `(tactic| first
  | (apply coerce_of
     repeat (first
       | exact CoerceArgs.nil
       | (apply CoerceArgs.cons; c_cast_auto)))
  | rfl)

set_option hygiene false in
/-- Resolve a function designator `.var f` using `SafeN.fn_name` from hypotheses in context. -/
macro "c_fn_name_auto" : tactic => `(tactic| (
  apply SafeN.fn_name
  · c_lookup
  · first | rfl | assumption | (rw [enumConst?_eq_C]; decide)
  · first | rfl | assumption))

set_option hygiene false in
/-- Discharge a callee's `FnValid` obligation from either a `TableValid` hypothesis `hΓ`
or a direct `FnValid` hypothesis in context. -/
macro "c_supply_fnvalid" : tactic => `(tactic| first
  | assumption
  | exact hΓ _ _ rfl
  | (apply FnValid.le (by omega); assumption)
  | (apply FnValid.le (by omega); exact hΓ _ _ rfl))

set_option hygiene false in
/-- Discharge a callee's read-only frame condition `∀ F', PMem.Sub F F' → S.ro g args F'`. -/
macro "c_call_ro_auto" : tactic => `(tactic| (
  intro _F' _hsub
  c_whnf_goal
  first
    | exact True.intro
    | exact FObj.mono (by assumption) _hsub
    | exact OptFObj.mono (by assumption) _hsub
    | exact FVal.mono (by assumption) _hsub
    | exact OptFVal.mono (by assumption) _hsub
    | exact FArr.mono (by assumption) _hsub
    | exact CStr.mono (by assumption) _hsub
    | exact FStr.mono (by assumption) _hsub
    | exact FObj.mono (FObj.mono (by assumption) hG) _hsub
    | exact FVal.mono (FVal.mono (by assumption) hG) _hsub
    | assumption))

set_option hygiene false in
/-- Discharge an empty-heap callee precondition `S.pre g args PMem.empty`. -/
macro "c_call_pre_emp" : tactic => `(tactic| (
  c_whnf_goal
  first
    | rfl
    | exact True.intro
    | exact ⟨rfl, rfl⟩
    | exact ⟨⟨_, rfl⟩, rfl⟩
    | exact ⟨⟨_, _, rfl⟩, rfl⟩
    | exact Or.inl ⟨rfl, rfl⟩
    | (refine ⟨?_, rfl⟩; first | rfl | exact ⟨_, rfl⟩ | exact ⟨rfl, by assumption⟩ | assumption)))

set_option hygiene false in
/-- Discharge a single-atom callee precondition `∀ h, A h → S.pre g args h`. -/
macro "c_call_pre_atom" : tactic => `(tactic| (
  intro _h_call _hA_call
  c_whnf_goal
  first
    | exact _hA_call
    | exact ⟨rfl, _hA_call⟩
    | exact ⟨rfl, sepList_singleton_intro _hA_call⟩
    | exact Or.inr ⟨_, _, rfl, _hA_call⟩
    | exact Or.inr ⟨_, _, rfl, buf_heap_iff.mp _hA_call⟩
    | exact Or.inr ⟨_, _, rfl, mblock.heapBlock _hA_call⟩
    | (obtain ⟨_sz, _hblk⟩ := sobj_heapBlock _hA_call; exact Or.inr ⟨_, _sz, rfl, _hblk⟩)
    | exact ⟨rfl, Or.inr ⟨rfl, _hA_call⟩⟩))

set_option hygiene false in
/-- Unpack a `RetCanon` hypothesis `hrc` into concrete integer/pointer/void value structure
so subsequent branches, casts, and chained calls step automatically. -/
macro "c_elim_ret_canon " hrc:ident : tactic => `(tactic| (
  first
    | (have _hvoid := RetCanon.void_elim rfl $hrc; subst _hvoid; clear $hrc)
    | (obtain ⟨_bv_ret, _hrv_eq⟩ := RetCanon.int_elim rfl rfl $hrc; subst _hrv_eq; clear $hrc)
    | (have _hptr_can := RetCanon.ptr_elim rfl rfl $hrc; clear $hrc)
    | skip))

/-- Extract bitvector equality from a singleton integer-argument list equality (avoiding
heterogeneous `HEq` artifacts on dependent `Val.int k`). -/
theorem val_int_singleton_inj {k : IntKind} {a b : BitVec k.bits}
    (h : [Val.int k a] = [Val.int k b]) : a = b := by
  cases h; rfl

set_option hygiene false in
/-- Unpack the front postcondition atom after a call (`hS : St m (S.post g args rv :: rest) F`)
and normalize the symbolic heap:
- drops empty heaplets (`emp`, `hpure`, `freeSpec`),
- splits `mallocSpec` / `callocSpec` / `mallocASpec` null-vs-fresh-block outcomes,
- unpacks `RetCanon` into concrete `Val.int` / `Canon .ptr` / `Val.void`,
- splices returned `sepList` or single spatial atoms back into `hS`. -/
macro "c_open_ret" : tactic => `(tactic| (
  first
    | (replace hS := hS.drop_emp (fun _ hq => hq); c_norm_atoms)
    | (obtain ⟨_h1, _hpost, _hre⟩ := hS.head_elim
       c_whnf_hyp _hpost
       first
         | (rcases _hpost with ⟨_hnull, _hemp⟩ | ⟨_b_m, _n_m, _hargs_m, _hrv_m, _hblk_m⟩
            case' inl =>
              have _hS0 : St _ (emp :: _) _ := _hre emp _hemp
              replace hS := _hS0.drop_emp (fun _ hq => hq)
              clear _h1 _hre _hemp _hS0
              try (subst _hnull)
              c_norm_atoms
            case' inr =>
              replace hS := _hre _ _hblk_m
              clear _h1 _hre _hblk_m
              try (subst _hrv_m)
              try (have _hm_eq := val_int_singleton_inj _hargs_m; subst _hm_eq)
              c_norm_atoms)
         | (rcases _hpost with ⟨_hnull, _hemp⟩ | ⟨_b_m, _sz_m, _hrv_m, _hblk_m⟩
            case' inl =>
              have _hS0 : St _ (emp :: _) _ := _hre emp _hemp
              replace hS := _hS0.drop_emp (fun _ hq => hq)
              clear _h1 _hre _hemp _hS0
              try (subst _hnull)
              c_norm_atoms
            case' inr =>
              replace hS := _hre _ _hblk_m
              clear _h1 _hre _hblk_m
              try (subst _hrv_m)
              c_norm_atoms)
         | (have ⟨_hpure, _hemp⟩ := _hpost
            have _hS0 : St _ (emp :: _) _ := _hre emp _hemp
            replace hS := _hS0.drop_emp (fun _ hq => hq)
            clear _h1 _hre _hemp _hS0 _hpost
            try c_elim_ret_canon _hpure
            c_norm_atoms)
         | (have ⟨_hpure, _hlist⟩ := _hpost
            replace hS := St.flat_head (_hre _ _hlist)
            clear _h1 _hre _hlist _hpost
            simp only [List.cons_append, List.nil_append] at hS
            try c_elim_ret_canon _hpure
            c_norm_atoms)
         | (have ⟨_hpure, _hatom⟩ := _hpost
            replace hS := _hre _ _hatom
            clear _h1 _hre _hatom _hpost
            try c_elim_ret_canon _hpure
            c_norm_atoms)
         | (replace hS := _hre _ _hpost
            clear _h1 _hre _hpost
            c_norm_atoms))))

set_option hygiene false in
open Lean Elab Tactic in
/-- Search the symbolic heap `atoms` (indices `0..15`) for an owned spatial atom satisfying
the callee's precondition, applying `SafeN.call_atom_unit` or `SafeN.call_atom_of` so stack
parameter `slot` atoms never shadow the callee's owned resource (e.g. `heapBlock`, `sobj`, `buf`). -/
elab "c_call_atom_step" : tactic => do
  let runStrict (t : TSyntax `tactic) : TacticM Unit :=
    Term.withoutErrToSorry (withoutRecover (evalTactic t))
  let tryWith (rule : TSyntax `tactic) : TacticM Bool := do
    let s0 ← saveState
    try
      runStrict rule
      for idx in [:16] do
        let nLit := Syntax.mkNumLit (toString idx)
        let sIdx ← saveState
        let hiOk ← try
          runStrict (← `(tactic| case hi => (show nth? _ $nLit = some _; rfl)))
          pure true
        catch _ =>
          restoreState sIdx
          pure false
        if !hiOk then
          break
        try
          runStrict (← `(tactic| (
            case hpre => c_call_pre_atom
            case hro => c_call_ro_auto
            case' hk =>
              clear hS; intro rv _ _ hS
              c_open_ret)))
          return true
        catch _ =>
          restoreState sIdx
      restoreState s0
      return false
    catch _ =>
      restoreState s0
      return false
  let ok1 ← tryWith (← `(tactic| (
    apply SafeN.call_atom_unit (hd := stepDet_callArg_last ..) (hS := hS) (hG := hG)
    case hΓ => c_supply_fnvalid
    case hunit => rfl
    case hsig => rfl
    case hco => c_coerce_auto)))
  if ok1 then return
  let ok2 ← tryWith (← `(tactic| (
    apply SafeN.call_atom_of (hd := stepDet_callArg_last ..) (hS := hS) (hG := hG)
    case hΓ => c_supply_fnvalid
    case hsig => rfl
    case hco => c_coerce_auto)))
  if ok2 then return
  throwError "c_call_atom_step: no matching spatial atom in heap"

set_option hygiene false in
/-- Perform one function-call step through `TableValid` or a direct `FnValid` hypothesis,
handling both 0-arg and ≥1-arg calls, empty-heap calls (`Unit`, pair, and general ghost),
and single-atom calls, then unpacking the callee's postcondition with `c_open_ret`. -/
macro "c_call_step" : tactic => `(tactic| first
  | c_fn_name_auto
  | (apply SafeN.call_emp_unit (hd := stepDet_callArg_last ..) (hS := hS) (hG := hG)
     case hΓ => c_supply_fnvalid
     case hunit => rfl
     case hsig => rfl
     case hco => c_coerce_auto
     case hpre => c_call_pre_emp
     case hro => c_call_ro_auto
     case' hk =>
       clear hS; intro rv _ _ hS
       c_open_ret)
  | (apply SafeN.call_emp_unit (hd := stepDet_callFn_zero ..) (hS := hS) (hG := hG)
     case hΓ => c_supply_fnvalid
     case hunit => rfl
     case hsig => rfl
     case hco => c_coerce_auto
     case hpre => c_call_pre_emp
     case hro => c_call_ro_auto
     case' hk =>
       clear hS; intro rv _ _ hS
       c_open_ret)
  | (apply SafeN.call_emp_pair (hd := stepDet_callArg_last ..) (hS := hS) (hG := hG)
     case hΓ => c_supply_fnvalid
     case hpair => rfl
     case hsig => rfl
     case hco => c_coerce_auto
     case hpre => c_call_pre_emp
     case hro => c_call_ro_auto
     case' hk =>
       clear hS; intro rv _ _ hS
       c_open_ret)
  | (apply SafeN.call_emp_of (hd := stepDet_callArg_last ..) (hS := hS) (hG := hG)
     case hΓ => c_supply_fnvalid
     case hsig => rfl
     case hco => c_coerce_auto
     case hpre => c_call_pre_emp
     case hro => c_call_ro_auto
     case' hk =>
       clear hS; intro rv _ _ hS
       c_open_ret)
  | (apply SafeN.call_emp_of (hd := stepDet_callFn_zero ..) (hS := hS) (hG := hG)
     case hΓ => c_supply_fnvalid
     case hsig => rfl
     case hco => c_coerce_auto
     case hpre => c_call_pre_emp
     case hro => c_call_ro_auto
     case' hk =>
       clear hS; intro rv _ _ hS
       c_open_ret)
  | c_call_atom_step)

set_option hygiene false in
/-- Step straight-line, branch, struct/global, null-guard, and function-call states across all
open subgoals. -/
macro "c_wrap_steps" : tactic =>
  `(tactic| repeat (any_goals (first | c_struct_step | c_call_step)))

/-! ## Top-level Class 2 compound tactics -/

set_option hygiene false in
/-- Discharge a `free` wrapper (`void my_free(void *p) { free(p); }`,
`void my_free(void *opaque, void *p) { (void)opaque; free(p); }`,
`void my_free(char *p) { if (p) free(p); }`) whose precondition is a null-or-heap-block
disjunction (`freeSpec`-style or `orNull`-style). -/
syntax "c_free_wrap" (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_free_wrap) => `(tactic| (
      c_intro
      c_whnf_hyp hpre
      first
        | (rcases hpre with ⟨hargs_null, hnull_h⟩ | ⟨_b_f, _sz_f, hargs_ptr, hblk_f⟩
           · try (subst hargs_null); try (subst hnull_h)
             try c_unpack_coerced
             have hl : sepList [] PMem.empty := rfl
             c_body_enter_hl
             c_wrap_steps
             all_goals c_struct_exit
           · try (subst hargs_ptr)
             try c_unpack_coerced
             have hl := sepList_singleton_intro hblk_f
             c_body_enter_hl
             c_wrap_steps
             all_goals c_struct_exit)
        | (have ⟨hargs_eq, hl⟩ := hpre
           try (subst hargs_eq)
           try c_unpack_coerced
           c_whnf_hyp hl
           rcases hl with ⟨hnull_eq, hnull_h⟩ | ⟨hptr_eq, hblk_f⟩
           · try (subst hnull_h)
             c_subst_or_simp hnull_eq
             have hl : sepList [] PMem.empty := rfl
             c_body_enter_hl
             c_wrap_steps
             all_goals c_struct_exit
           · c_subst_or_simp hptr_eq
             have hl := sepList_singleton_intro hblk_f
             c_body_enter_hl
             c_wrap_steps
             all_goals c_struct_exit)))
  | `(tactic| c_free_wrap returning $post:term) => `(tactic| (
      c_intro
      c_whnf_hyp hpre
      first
        | (rcases hpre with ⟨hargs_null, hnull_h⟩ | ⟨_b_f, _sz_f, hargs_ptr, hblk_f⟩
           · try (subst hargs_null); try (subst hnull_h)
             try c_unpack_coerced
             have hl : sepList [] PMem.empty := rfl
             c_body_enter_hl
             c_wrap_steps
             all_goals c_exit $post
           · try (subst hargs_ptr)
             try c_unpack_coerced
             have hl := sepList_singleton_intro hblk_f
             c_body_enter_hl
             c_wrap_steps
             all_goals c_exit $post)
        | (have ⟨hargs_eq, hl⟩ := hpre
           try (subst hargs_eq)
           try c_unpack_coerced
           c_whnf_hyp hl
           rcases hl with ⟨hnull_eq, hnull_h⟩ | ⟨hptr_eq, hblk_f⟩
           · try (subst hnull_h)
             c_subst_or_simp hnull_eq
             have hl : sepList [] PMem.empty := rfl
             c_body_enter_hl
             c_wrap_steps
             all_goals c_exit $post
           · c_subst_or_simp hptr_eq
             have hl := sepList_singleton_intro hblk_f
             c_body_enter_hl
             c_wrap_steps
             all_goals c_exit $post)))

set_option hygiene false in
/-- Exit closer tailored to `malloc` / forwarding wrappers (handles `mallocSpec` disjunctions
in addition to `c_struct_exit`). -/
macro "c_wrap_exit" : tactic => `(tactic| (
  first
    | c_struct_exit
    | (try dsimp only [paramSlotsC, removeAt, replaceAt] at *
       try simp only [CTy.isVoid, CTy.unqual, ↓reduceIte]
       refine body_exit hk hS (fun h' howned => ?_)
       c_whnf_goal
       first
         | exact Or.inl ⟨rfl, howned⟩
         | exact Or.inr ⟨_, rfl, sepList_singleton_elim howned⟩
         | exact Or.inr ⟨_, rfl, mblock.heapBlock (sepList_singleton_elim howned)⟩
         | exact Or.inr ⟨_, _, rfl, rfl, sepList_singleton_elim howned⟩
         | exact Or.inr ⟨_, _, rfl, rfl, mblock.heapBlock (sepList_singleton_elim howned)⟩
         | exact Or.inr ⟨_, _, rfl, sepList_singleton_elim howned⟩)))

set_option hygiene false in
/-- Discharge a direct, null-guarded, or chained forwarding wrapper (including `malloc` thin
wrappers and multi-call wrappers over `TableValid`). -/
syntax "c_call_forward" (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_call_forward) => `(tactic| (
      c_intro
      c_whnf_hyp hpre
      c_whnf_hyp hro
      first
        | (have ⟨hargs_eq, hl⟩ := hpre
           try (subst hargs_eq)
           try c_unpack_coerced
           c_whnf_hyp hl
           first
             | (rcases hl with ⟨hnull_eq, hnull_h⟩ | ⟨hptr_eq, hptr_atom⟩
                · try (subst hnull_h)
                  c_subst_or_simp hnull_eq
                  have hl : sepList [] PMem.empty := rfl
                  c_body_enter_hl
                  c_wrap_steps
                  all_goals c_wrap_exit
                · c_subst_or_simp hptr_eq
                  have hl := sepList_singleton_intro hptr_atom
                  c_body_enter_hl
                  c_wrap_steps
                  all_goals c_wrap_exit)
             | (rcases hro with hnull_eq | ⟨_b_opt, hptr_eq, hobj_opt⟩
                · c_subst_or_simp hnull_eq
                  c_body_enter_hl
                  c_wrap_steps
                  all_goals c_wrap_exit
                · c_subst_or_simp hptr_eq
                  c_body_enter_hl
                  c_wrap_steps
                  all_goals c_wrap_exit)
             | (c_body_enter_hl
                c_wrap_steps
                all_goals c_wrap_exit))
        | (have hl : sepList [] h := hpre
           try c_unpack_coerced
           first
             | (rcases hro with hnull_eq | ⟨_b_opt, hptr_eq, hobj_opt⟩
                · c_subst_or_simp hnull_eq
                  c_body_enter_hl
                  c_wrap_steps
                  all_goals c_wrap_exit
                · c_subst_or_simp hptr_eq
                  c_body_enter_hl
                  c_wrap_steps
                  all_goals c_wrap_exit)
             | (c_body_enter_hl
                c_wrap_steps
                all_goals c_wrap_exit))))
  | `(tactic| c_call_forward returning $post:term) => `(tactic| (
      c_enter_atoms
      c_whnf_hyp hro
      try (rcases hro with hnull_eq | ⟨_b_opt, hptr_eq, hobj_opt⟩
           · c_subst_or_simp hnull_eq
           · c_subst_or_simp hptr_eq)
      all_goals (c_wrap_steps; all_goals c_exit $post)))

set_option hygiene false in
/-- Unified Class 2 compound prover: discharges `free`/`malloc` thin wrappers, null-guarded
forwarding wrappers, and multi-call bottom-up wrappers over `TableValid`. -/
syntax "c_wrapper" (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_wrapper) => `(tactic| first | c_free_wrap | c_call_forward)
  | `(tactic| c_wrapper returning $post:term) =>
      `(tactic| first | c_free_wrap returning $post | c_call_forward returning $post)

set_option hygiene false in
/-- One-line bridge from a verified `TableValid` + `FnSpec` to `ApiCallSafeAt` or `C99.Sem.Safe`
via `SepLogic.Adequacy`. Discharges lookup, `RetCanon` return-cast (`hret`), empty-heap ownership
domain, and pure/`free`-restricted frame obligations automatically. -/
macro "c_adequacy_api" : tactic => `(tactic| first
  | (refine safe_callState_of_tableValid (by assumption) rfl (by assumption) (by assumption)
       (by first | assumption | rfl | exact coerceCallArgs_of_valHasCTy _ rfl (by decide) (by assumption))
       (by first | assumption | rfl | exact ⟨rfl, rfl⟩)
       (by first | assumption | intro _ _ h; cases h)
       (by first | assumption | exact True.intro)
       (by first | assumption | intro _ _ h; cases h)
       (by intro rv h' m' hp;
           first
             | exact Or.inl rfl
             | exact RetCanon.hret (by first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩) hp.1
             | exact RetCanon.hret (by first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩) hp))
  | (refine apiCallSafeAt_pure_of_tableValid _ (by assumption) (by assumption) rfl
       (by assumption)
       (by first | assumption | rfl | exact coerceCallArgs_of_valHasCTy _ rfl (by decide) (by assumption))
       (by first | assumption | rfl | exact ⟨rfl, rfl⟩)
       (by first | assumption | intro _ _ h; cases h)
       (by first | assumption | exact True.intro)
       (by first | assumption | intro _ _ h; cases h)
       (by intro rv h' m' hp;
           first
             | exact Or.inl rfl
             | exact RetCanon.hret (by first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩) hp.1
             | exact RetCanon.hret (by first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩) hp))
  | (refine apiCallSafeAt_free_of_tableValid _ (by assumption) (by assumption) rfl
       (by assumption)
       (by first | assumption | rfl | exact coerceCallArgs_of_valHasCTy _ rfl (by decide) (by assumption))
       (by first | assumption | rfl | exact ⟨rfl, rfl⟩)
       (by first | assumption | intro _ _ h; cases h)
       (by first | assumption | exact True.intro)
       (by first | assumption | intro _ _ h; cases h)
       (by intro rv h' m' hp;
           first
             | exact Or.inl rfl
             | exact RetCanon.hret (by first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩) hp.1
             | exact RetCanon.hret (by first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩) hp)))

/-! ## Self-Contained Verification Tests (Class 2 Patterns) -/

section SelfTests

/-- 1. Direct `free` wrapper (modeled after GNU libidn2 `idn2_free`):
`void idn2_free(void *ptr) { free(ptr); }` -/
private def testIdn2FreeFn : FnDef where
  name := "idn2_free"
  retTy := .void
  params := [{ name := "ptr", ty := .ptr .void }]
  body := .block [.expr (.call (.var "free") [.var "ptr"])]

private theorem test_idn2_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hfree : FnValid prog cfg ext G n "free" freeSpec)
    (_hlook : (prog.fnStatics "idn2_free" ++ prog.globalEnv).lookup "free" = none)
    (_henum : enumConst? prog.tags "free" = none)
    (_hproto : prog.fnProtos "free" = some (.void, [.ptr .void], false)) :
    BodyValid prog cfg ext G n "idn2_free" testIdn2FreeFn freeSpec := by
  c_free_wrap

/-- 2. Unused-opaque `free` wrapper (modeled after Brotli `BrotliDefaultFreeFunc`):
`void default_free(void *opaque, void *address) { (void)opaque; free(address); }` -/
private def testDefaultFreeFn : FnDef where
  name := "default_free"
  retTy := .void
  params := [{ name := "opaque", ty := .ptr .void }, { name := "address", ty := .ptr .void }]
  body := .block [
    .expr (.cast .void (.var "opaque")),
    .expr (.call (.var "free") [.var "address"])
  ]

private def testDefaultFreeSpec : FnSpec where
  paramTys := [.ptr .void, .ptr .void]
  retTy := .void
  ghost := Val × Val × BlockId × Nat
  pre := fun g args h =>
    args = [g.1, g.2.1] ∧ orNull g.2.1 (.ptr g.2.2.1 0) (heapBlock g.2.2.1 g.2.2.2) h
  post := fun _ _ rv h => rv = .void ∧ h = PMem.empty

private theorem test_default_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hfree : FnValid prog cfg ext G n "free" freeSpec)
    (_hlook : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (_henum : enumConst? prog.tags "free" = none)
    (_hproto : prog.fnProtos "free" = some (.void, [.ptr .void], false)) :
    BodyValid prog cfg ext G n "default_free" testDefaultFreeFn testDefaultFreeSpec := by
  c_free_wrap

/-- 3. Null-guarded `free` wrapper (modeled after libpsl `psl_free_string`):
`void free_str(char *str) { if (str) free(str); }` -/
private def testFreeStrFn : FnDef where
  name := "free_str"
  retTy := .void
  params := [{ name := "str", ty := .ptr (.int .i8) }]
  body := .block [
    .ifStmt (.var "str") (.expr (.call (.var "free") [.var "str"])) none
  ]

private def testFreeStrSpec : FnSpec where
  paramTys := [.ptr (.int .i8)]
  retTy := .void
  pre := freeSpec.pre
  post := freeSpec.post

private theorem test_free_str_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hfree : FnValid prog cfg ext G n "free" freeSpec)
    (_hlook : (prog.fnStatics "free_str" ++ prog.globalEnv).lookup "free" = none)
    (_henum : enumConst? prog.tags "free" = none)
    (_hproto : prog.fnProtos "free" = some (.void, [.ptr .void], false)) :
    BodyValid prog cfg ext G n "free_str" testFreeStrFn testFreeStrSpec := by
  c_wrapper

/-- 4. Thin `malloc` wrapper (modeled after Brotli `BrotliDefaultAllocFunc`):
`void *default_alloc(void *opaque, unsigned long size) { (void)opaque; return malloc(size); }` -/
private def testDefaultAllocFn : FnDef where
  name := "default_alloc"
  retTy := .ptr .void
  params := [{ name := "opaque", ty := .ptr .void }, { name := "size", ty := .int .u64 }]
  body := .block [
    .expr (.cast .void (.var "opaque")),
    .returnStmt (some (.call (.var "malloc") [.var "size"]))
  ]

private def testDefaultAllocSpec : FnSpec where
  paramTys := [.ptr .void, .int .u64]
  retTy := .ptr .void
  ghost := Val × BitVec 64
  pre := fun g args => hpure (args = [g.1, .int .u64 g.2])
  post := fun g _ rv h =>
    (rv = .null ∧ h = PMem.empty) ∨ ∃ b, rv = .ptr b 0 ∧ heapBlock b g.2.toNat h

private theorem test_default_alloc_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hmalloc : FnValid prog cfg ext G n "malloc" mallocSpec)
    (_hlook : (prog.fnStatics "default_alloc" ++ prog.globalEnv).lookup "malloc" = none)
    (_henum : enumConst? prog.tags "malloc" = none)
    (_hproto : prog.fnProtos "malloc" = some (.ptr .void, [.int .u64], false)) :
    BodyValid prog cfg ext G n "default_alloc" testDefaultAllocFn testDefaultAllocSpec := by
  c_call_forward

/-- 5. Null-guarded forwarding wrapper calling a read-only struct callee:
`int guarded_fwd(const struct S *p) { if (!p) return -1; return raw_get(p); }` -/
private def testSTy : CTy := .structTy "S"
private def testSLayout : SLayout := ⟨8, 4, [("v", 0, .int .i32)]⟩

private def testRawGetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ testSTy)]
  retTy := .int .i32
  ghost := BlockId × BitVec 32
  pre := fun g args => hpure (args = [.ptr g.1 0])
  ro := fun g _ F => FObj tags F g.1 testSLayout (recOf [("v", .int .i32 g.2)])
  post := fun _ _ rv => hpure (RetCanon (.int .i32) rv)

private def testGuardedFwdFn : FnDef where
  name := "guarded_fwd"
  retTy := .int .i32
  params := [{ name := "p", ty := .ptr (.const_ testSTy) }]
  body := .block [
    .ifStmt (.unary .logNot (.var "p")) (.returnStmt (some (.unary .neg (.lit 1)))) none,
    .returnStmt (some (.call (.var "raw_get") [.var "p"]))
  ]

private def testGuardedFwdSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ testSTy)]
  retTy := .int .i32
  ghost := Val × BitVec 32
  pre := fun g args => hpure (args = [g.1])
  ro := fun g _ F => OptFObj tags F g.1 testSLayout (recOf [("v", .int .i32 g.2)])
  post := fun _ _ rv => hpure (RetCanon (.int .i32) rv)

private theorem test_guarded_fwd_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat}
    (_hraw : FnValid prog cfg ext G n "raw_get" (testRawGetSpec prog.tags))
    (_hlook : (prog.fnStatics "guarded_fwd" ++ prog.globalEnv).lookup "raw_get" = none)
    (_henum : enumConst? prog.tags "raw_get" = none)
    (_hproto : prog.fnProtos "raw_get" = some (.int .i32, [.ptr (.const_ testSTy)], false)) :
    BodyValid prog cfg ext G n "guarded_fwd" testGuardedFwdFn (testGuardedFwdSpec prog.tags) := by
  c_wrapper

/-- 6. Multi-step bottom-up wrapper chain in `TableValid` (modeled after Zstd `zstd_common.c`):
- `is_err(size_t code)` (Class 0)
- `get_code(size_t code)` calls `is_err(code)` (Class 2)
- `get_str(unsigned code)` switch returning string literals (Class 0)
- `get_name(size_t code)` calls `get_str(get_code(code))` (Class 2 nested chain) -/
private def testIsErrFn : FnDef where
  name := "is_err"
  retTy := .int .u32
  params := [{ name := "code", ty := .int .u64 }]
  body := .block [.returnStmt (some (.binary .gt (.var "code") (.lit 1000 .u64)))]

private def testIsErrSpec : FnSpec where
  paramTys := [.int .u64]
  retTy := .int .u32
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (RetCanon (.int .u32) rv)

private def testGetCodeFn : FnDef where
  name := "get_code"
  retTy := .int .u32
  params := [{ name := "code", ty := .int .u64 }]
  body := .block [
    .ifStmt (.unary .logNot (.call (.var "is_err") [.var "code"]))
      (.returnStmt (some (.lit 0 .u32))) none,
    .returnStmt (some (.cast (.int .u32) (.binary .sub (.lit 0 .u64) (.var "code"))))
  ]

private def testGetCodeSpec : FnSpec where
  paramTys := [.int .u64]
  retTy := .int .u32
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (RetCanon (.int .u32) rv)

private def testGetStrFn : FnDef where
  name := "get_str"
  retTy := .ptr (.const_ (.int .i8))
  params := [{ name := "c", ty := .int .u32 }]
  body := .block [
    .switchStmt (.var "c") (.block [
      .caseStmt 0 (.returnStmt (some (.strLit "No error"))),
      .caseStmt 1 (.returnStmt (some (.strLit "Generic error"))),
      .defaultStmt (.returnStmt (some (.strLit "Unknown")))
    ])
  ]

private def testGetStrSpec : FnSpec where
  paramTys := [.int .u32]
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (RetCanon (.ptr (.const_ (.int .i8))) rv)

private def testGetNameFn : FnDef where
  name := "get_name"
  retTy := .ptr (.const_ (.int .i8))
  params := [{ name := "code", ty := .int .u64 }]
  body := .block [
    .returnStmt (some (.call (.var "get_str") [.call (.var "get_code") [.var "code"]]))
  ]

private def testGetNameSpec : FnSpec where
  paramTys := [.int .u64]
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (RetCanon (.ptr (.const_ (.int .i8))) rv)

private def testChainEntries : List (String × FnSpec) := [
  ("get_name", testGetNameSpec),
  ("get_code", testGetCodeSpec),
  ("get_str",  testGetStrSpec),
  ("is_err",   testIsErrSpec)
]

private theorem test_chain_tableValid {prog : Prog} {cfg : PointerConfig} {G : PMem}
    (hf1 : prog.fns "is_err" = some testIsErrFn)
    (hf2 : prog.fns "get_str" = some testGetStrFn)
    (hf3 : prog.fns "get_code" = some testGetCodeFn)
    (hf4 : prog.fns "get_name" = some testGetNameFn)
    (_hl1 : (prog.fnStatics "get_code" ++ prog.globalEnv).lookup "is_err" = none)
    (_he1 : enumConst? prog.tags "is_err" = none)
    (_hp1 : prog.fnProtos "is_err" = some (.int .u32, [.int .u64], false))
    (_hl2 : (prog.fnStatics "get_name" ++ prog.globalEnv).lookup "get_code" = none)
    (_he2 : enumConst? prog.tags "get_code" = none)
    (_hp2 : prog.fnProtos "get_code" = some (.int .u32, [.int .u64], false))
    (_hl3 : (prog.fnStatics "get_name" ++ prog.globalEnv).lookup "get_str" = none)
    (_he3 : enumConst? prog.tags "get_str" = none)
    (_hp3 : prog.fnProtos "get_str" = some (.ptr (.const_ (.int .i8)), [.int .u32], false)) :
    ∀ (ext : ExtHandler) (n : Nat),
      TableValid prog cfg ext G (SpecTable.ofList testChainEntries) n := by
  intro ext
  have t0 : ∀ n, TableValid prog cfg ext G (SpecTable.ofList []) n := TableValid.empty
  have t1 := TableValid.cons_body (S := testIsErrSpec) hf1 ⟨rfl, rfl, rfl⟩ t0 (fun _ _ => by c_accessor)
  have t2 := TableValid.cons_body (S := testGetStrSpec) hf2 ⟨rfl, rfl, rfl⟩ t1 (fun _ _ => by c_accessor)
  have t3 := TableValid.cons_body (S := testGetCodeSpec) hf3 ⟨rfl, rfl, rfl⟩ t2 (fun _ hΓ => by c_wrapper)
  exact TableValid.cons_body (S := testGetNameSpec) hf4 ⟨rfl, rfl, rfl⟩ t3 (fun _ hΓ => by c_wrapper)

/-- 7. One-line `ApiCallSafeAt` adequacy lift from the bottom-up `TableValid` chain via `c_adequacy_api`. -/
private theorem test_chain_apiCallSafeAt {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {gEnv : Env} {m : Mem} {os : OSState} {code : BitVec 64} {allowed : BlockSet}
    (reserved : List String)
    (_hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (_hTable : ∀ (ext' : ExtHandler) (n : Nat),
      TableValid prog cfg ext' PMem.empty (SpecTable.ofList testChainEntries) n)
    (_hproto : prog.fnProtos "get_name" = some (.ptr (.const_ (.int .i8)), [.int .u64], false)) :
    ApiCallSafeAt prog cfg ext gEnv m os "get_name" testGetNameSpec () [.int .u64 code]
      allowed (fun o o' => o' = o) := by
  have _hco : coerceCallArgs m testGetNameSpec.paramTys false [(.int .u64 code, .void)] =
      some [.int .u64 code] :=
    coerce_of (CoerceArgs.cons (castVal_int_self (k := .u64) code rfl) CoerceArgs.nil)
  c_adequacy_api

/-- 8. One-line `ApiCallSafeAt` lift for a `free` wrapper under `Libc.ExtStep`. -/
private theorem test_free_apiCallSafeAt {prog : Prog} {cfg : PointerConfig}
    {gEnv : Env} {m : Mem} {os : OSState} {allowed : BlockSet}
    (reserved : List String)
    (hresFree : "free" ∈ reserved)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hfn : prog.fns "idn2_free" = some testIdn2FreeFn)
    (hnfree : prog.fns "free" = none)
    (_hlook : (prog.fnStatics "idn2_free" ++ prog.globalEnv).lookup "free" = none)
    (_henum : enumConst? prog.tags "free" = none)
    (_hprotoFree : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (_hprotoApi : prog.fnProtos "idn2_free" = some (.void, [.ptr .void], false)) :
    ApiCallSafeAt prog cfg Libc.ExtStep gEnv m os "idn2_free" freeSpec () [.null]
      allowed (fun o o' => o' = o) := by
  have _hTable : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog cfg (withObserver (restrictExt Libc.ExtStep ["free"]) obs Q) PMem.empty
        (SpecTable.ofList [("idn2_free", freeSpec), ("free", freeSpec)]) n := by
    intro obs Q hnr
    have hne : "free" ≠ obs := fun h => hnr (h ▸ hresFree)
    have t1 : ∀ n, TableValid prog cfg (withObserver (restrictExt Libc.ExtStep ["free"]) obs Q)
        PMem.empty (SpecTable.ofList [("free", freeSpec)]) n :=
      fun n => TableValid.cons_valid
        (free_valid_observer hnfree (by simp) hne n) (TableValid.empty n)
    exact TableValid.cons_body hfn ⟨rfl, rfl, rfl⟩ t1 (fun _ hΓ => by c_free_wrap)
  have _hpre : freeSpec.pre () [.null] PMem.empty := Or.inl ⟨rfl, rfl⟩
  c_adequacy_api

end SelfTests

end C99.Logic
