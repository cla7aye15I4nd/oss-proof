import C99.Semantics

namespace C99.Proof
open Machine C99.Sem

private theorem initGlobs_lookup {base str prog name} :
    ∀ (ds : List (Linkage × VarDecl)) {idx ns e m e' m' ns'},
      e.lookup name = none → (∀ p ∈ ds, p.2.name ≠ name) →
      initProg.initGlobs base str prog idx ns e m ds = some (e',m',ns') → e'.lookup name = none := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ _ _ _ he _ hi; cases hi; exact he
  | cons d ds ih =>
    intro idx ns env m env' m' ns' he names hi
    obtain ⟨l,d⟩ := d
    have tail := fun p hp => names p (List.Mem.tail _ hp)
    have ne : name ≠ d.name := Ne.symm (names (_, d) (.head _))
    rw [initProg.initGlobs] at hi
    split at hi
    · exact ih he tail hi
    · simp only [bind, Option.bind] at hi
      split at hi <;> try contradiction
      rename_i result alloc
      obtain ⟨b, ty, mem, nsB⟩ := result
      exact ih (by simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr ne] using he) tail hi

private theorem initStatics_lookup {base str prog ge fn} :
    ∀ (fs : List FnDef) {idx ns m m' acc acc'}, (acc.lookup fn).getD [] = [] →
      (∀ f ∈ fs, f.name = fn → collectFnStatics f.body = []) →
      initProg.initStatics base str prog ge idx ns m acc fs = some (acc',m') →
      (acc'.lookup fn).getD [] = [] := by
  intro fs
  induction fs with
  | nil => intro _ _ _ _ _ _ he _ hi; cases hi; exact he
  | cons f fs ih =>
    intro idx ns m m' acc acc' he empty hi
    have tail := fun g hg => empty g (.tail _ hg)
    rw [initProg.initStatics] at hi
    by_cases same : f.name = fn
    · rw [empty f (.head _) same] at hi
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hi
      apply ih _ tail hi
      simp [List.lookup, same]
    · simp only [bind, Option.bind] at hi
      split at hi <;> try contradiction
      rename_i result allocated
      obtain ⟨se, mem, idx', ns'⟩ := result
      apply ih _ tail hi
      simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm same)] using he

/-- In a function with no static locals, an identifier absent from the global declarations
and distinct from errno is available for function or enum lookup. -/
theorem initProg_lookup_none {files gb sb str eb prog env m os} (fn name : String)
    (hi : initProg files gb sb str eb = some (prog, env, m, os))
    (errno : name ≠ "errno")
    (globals : (progOfTUs files).globals.all (fun p => p.2.name != name) = true)
    (statics : ((linkTUs files).flatMap (·.items)).all (fun
      | .fnDef f => f.name != fn || (collectFnStatics f.body).isEmpty
      | _ => true) = true)
    (scope : ((progOfTUs files).fnStatics fn).lookup name = none := by rfl) :
    (prog.fnStatics fn ++ prog.globalEnv).lookup name = none := by
  unfold initProg at hi
  simp only [bind, Option.bind] at hi
  split at hi <;> try contradiction
  rename_i pair he
  obtain ⟨ebid, m₁⟩ := pair
  dsimp only at hi
  split at hi <;> try contradiction
  rename_i gp hg
  obtain ⟨gEnv, m₂, ns₁⟩ := gp
  dsimp only at hi
  split at hi <;> try contradiction
  rename_i sp hs
  obtain ⟨fnEnv, m₃⟩ := sp
  simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
  have noGlobs := initGlobs_lookup _ (name := name) (by simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr errno, List.lookup_nil])
    (fun d hd => by simpa using List.all_eq_true.mp globals d hd) hg
  have noStatics := initStatics_lookup _ (fn := fn) (by rfl)
    (fun f hf same => by
      obtain ⟨item, member, eq⟩ := List.mem_filterMap.mp hf
      cases item <;> try contradiction
      case fnDef g =>
        cases eq
        have h := List.all_eq_true.mp statics (.fnDef f) member
        simpa [same] using h) hs
  change (((fnEnv.lookup fn).getD [] ++ (progOfTUs files).fnStatics fn) ++ gEnv).lookup name = none
  simp [noStatics, List.lookup_append, scope, noGlobs]

end C99.Proof
