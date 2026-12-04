import C99.Semantics

namespace C99.Proof
open Machine C99.Sem


theorem linkTUs_of_noFunctionAliases {tus : List TU} (h : fnScopes tus = none) :
    linkTUs tus = tus := by simp [linkTUs, h]

theorem initialFnStatics_of_noFunctionAliases {tus : List TU} (h : fnScopes tus = none) (name : String) :
    (progOfTUs tus).fnStatics name = [] := by rw [progOfTUs, h]; rfl

private theorem linkedUnit_origin {tus : List TU} {unit : TU} (h : unit ∈ linkTUs tus) :
    ∃ src ∈ tus, ∃ scope, unit = scopeTU src scope := by
  unfold linkTUs fnScopes at h
  dsimp only at h
  split at h
  · exact ⟨unit, h, [], rfl⟩
  · simp only [Option.map_some, Option.getD_some, List.mem_map] at h
    obtain ⟨_, ⟨⟨tu, scope⟩, hzip, rfl⟩, rfl⟩ := h
    exact ⟨tu, (List.of_mem_zip hzip).1, scope, rfl⟩

private theorem scopeTU_fn_origin {tu : TU} {scope : Env} {f : FnDef}
    (h : .fnDef f ∈ (scopeTU tu scope).items) :
    ∃ src, .fnDef src ∈ tu.items ∧ f.body = src.body := by
  unfold scopeTU at h
  split at h
  · exact ⟨f, h, rfl⟩
  · obtain ⟨item, hi, he⟩ := List.mem_map.mp h
    cases item <;> simp only [TopItem.fnDef.injEq, reduceCtorEq] at he
    cases he
    exact ⟨_, hi, rfl⟩

/-- Qualifying a translation unit's internal names preserves each defined function's body. -/
theorem linkTUs_fn_body {tus : List TU} {f : FnDef}
    (hf : f ∈ ((linkTUs tus).flatMap (·.items)).filterMap (fun | .fnDef g => some g | _ => none)) :
    ∃ src ∈ (tus.flatMap (·.items)).filterMap (fun | .fnDef g => some g | _ => none), f.body = src.body := by
  obtain ⟨item, hitem, he⟩ := List.mem_filterMap.mp hf
  obtain ⟨unit, hu, hi⟩ := List.mem_flatMap.mp hitem
  cases item <;> try contradiction
  cases he
  obtain ⟨raw, hraw, scope, rfl⟩ := linkedUnit_origin hu
  obtain ⟨src, hs, hbody⟩ := scopeTU_fn_origin hi
  exact ⟨src, List.mem_filterMap.mpr ⟨.fnDef src, List.mem_flatMap.mpr ⟨raw, hraw, hs⟩, rfl⟩, hbody⟩

theorem collectFnStatics_linkTUs_of_all {tus : List TU}
    (h : ∀ f ∈ (tus.flatMap (·.items)).filterMap (fun | .fnDef g => some g | _ => none), collectFnStatics f.body = []) :
    ∀ f ∈ ((linkTUs tus).flatMap (·.items)).filterMap (fun | .fnDef g => some g | _ => none), collectFnStatics f.body = [] := by
  intro f hf
  obtain ⟨src, hs, he⟩ := linkTUs_fn_body hf
  rw [he]
  exact h src hs


theorem bindingFn_symbol {protos : String → Option FnSig} {ty ft : CTy} {v : Val}
    (hf : bindingFn? protos ty = some (v, ft)) : ∃ sym, v = .fnPtr sym := by
  unfold bindingFn? at hf
  split at hf <;> try contradiction
  split at hf <;> try contradiction
  obtain ⟨⟨_, _, _⟩, _, heq⟩ := Option.map_eq_some_iff.mp hf
  cases heq
  exact ⟨_, rfl⟩

/-- A program without qualified prototype names has no file-local designators in its object bindings. -/
theorem bindingFn_none_of_prototypes {entries : List (String × FnSig)}
    (names : entries.all (fun p => !p.1.startsWith "#") = true) (ty : CTy) :
    bindingFn? (fun sym => entries.lookup sym) ty = none := by
  unfold bindingFn?
  split <;> try rfl
  rename_i sym
  split <;> try rfl
  rename_i marked
  dsimp only
  cases found : entries.lookup sym with
  | none => rfl
  | some sig =>
    obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp found
    have mem : (sym, sig) ∈ entries := by simp [split]
    have ordinary := List.all_eq_true.mp names _ mem
    simp [marked] at ordinary

theorem readPlace_bindingFn {protos : String → Option FnSig} {ty ft : CTy} {v : Val}
    (hf : bindingFn? protos ty = some (v, ft)) (tags : TypeEnv) (m : Mem) (mods : ModSet) (b : BlockId) :
    readPlace tags m mods .rval b 0 ty = none := by
  unfold bindingFn? at hf
  split at hf <;> try contradiction
  dsimp [readPlace, readVal, CTy.unqual]
  cases mods.conflicts b 0 (sizeofTy tags _) <;> rfl

theorem stepExpr_var_bindingFn {p : Prog} {cfg : PointerConfig} {env : Env} {m : Mem}
    {mods : ModSet} {x : String} {b : BlockId} {ty ft : CTy} {v : Val} {fs : List ExprFrame}
    (hx : env.lookup x = some (b, ty)) (hf : bindingFn? p.fnProtos ty = some (v, ft)) :
    stepExprPure p cfg env m mods (.eval .rval (.var x) fs) = some (.ret (.rval v ft) fs, m, mods) := by
  simp [stepExprPure, hx, readPlace_bindingFn hf, hf, Option.orElse]

/-- Every function receives either an empty scope or the scope of its own translation unit. -/
theorem fnStatics_of_scopes {files : List TU} {scopes : Option (List (TU × Env))} {P : Env → Prop}
    (empty : P []) (allScopes : ∀ p ∈ scopes.getD [], P p.2) (fn : String) :
    P ((progOfScopedTUs files scopes).fnStatics fn) := by
  unfold progOfScopedTUs
  dsimp only
  generalize hlook : List.lookup (true, fn) _ = result
  cases result with
  | none => exact empty
  | some sc =>
    obtain ⟨pre, post, he, _⟩ := List.lookup_eq_some_iff.mp hlook
    have hmem : ((true, fn), sc) ∈ pre ++ ((true, fn), sc) :: post := by simp
    rw [← he] at hmem
    obtain ⟨⟨tu, env⟩, htu, hi⟩ := List.mem_flatMap.mp hmem
    obtain ⟨item, _, e⟩ := List.mem_filterMap.mp hi
    cases item <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at e
    all_goals repeat' split at e
    all_goals simp_all
    exact allScopes tu sc htu

theorem fnStatics_lookup_none_of_scopes {files : List TU} {name : String}
    (hn : ((fnScopes files).getD []).all (fun p => (p.2.lookup name).isNone) = true) (fn : String) :
    ((progOfTUs files).fnStatics fn).lookup name = none :=
  fnStatics_of_scopes (P := fun s => s.lookup name = none) rfl
    (fun p hp => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hn p hp)) fn

/-- A translation-unit scope containing only function designators carries no object to resolve. -/
def functionAliasesOnly (scope : Env) : Bool := scope.all fun (_, _, ty) =>
  match ty with | .typedef _ .void => true | _ => false

theorem bindTUScope_functions {scope : Env} (functions : functionAliasesOnly scope = true)
    (globals outer : Env) : bindTUScope globals outer scope = scope ++ outer := by
  induction scope with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨name, bid, ty⟩
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp functions
    dsimp only at head
    split at head <;> try contradiction
    next q he =>
      cases he
      simp only [bindTUScope, ih tail, List.cons_append]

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

/-- Initializing a program does not introduce an object binding for an undeclared name. -/
theorem initProg_globalEnv_lookup_none {files gb sb str eb prog env m os} {name : String}
    (hi : initProg files gb sb str eb = some (prog, env, m, os)) (errno : name ≠ "errno")
    (globals : (progOfTUs files).globals.all (fun p => p.2.name != name) = true) :
    prog.globalEnv.lookup name = none := by
  unfold initProg at hi
  simp only [bind, Option.bind] at hi
  split at hi <;> try contradiction
  rename_i pair _
  obtain ⟨ebid, m₁⟩ := pair
  dsimp only at hi
  split at hi <;> try contradiction
  rename_i gp hg
  obtain ⟨gEnv, m₂, ns₁⟩ := gp
  dsimp only at hi
  split at hi <;> try contradiction
  rename_i sp _
  obtain ⟨fnEnv, m₃⟩ := sp
  cases hi
  exact initGlobs_lookup _ (name := name) (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr errno])
    (fun d hd => by simpa using List.all_eq_true.mp globals d hd) hg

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

/-- Linking object aliases preserves the absence of a name from both input scopes. -/
theorem bindTUScope_lookup_none {globals outer scope : Env} {name : String}
    (empty : outer.lookup name = none) (absent : scope.lookup name = none) :
    (bindTUScope globals outer scope).lookup name = none := by
  induction scope using bindTUScope.induct globals outer with
  | case1 => exact empty
  | case2 s b q rest entry h ih =>
    simp only [List.lookup_cons] at absent
    cases he : name == s <;> simp only [he, reduceCtorEq] at absent
    simp only [bindTUScope, h, List.lookup_cons, he, ih absent]
  | case3 s b q rest h ih =>
    simp only [List.lookup_cons] at absent
    cases he : name == s <;> simp only [he, reduceCtorEq] at absent
    simp only [bindTUScope, h]
    exact List.filter_sublist.lookup_eq_none (ih absent)
  | case4 alias rest h ih =>
    rcases alias with ⟨s, b, ty⟩
    simp only [List.lookup_cons] at absent
    cases he : name == s <;> simp only [he, reduceCtorEq] at absent
    rw [bindTUScope.eq_3]
    · simp only [List.lookup_cons, he, ih absent]
    · exact h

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
  change (((fnEnv.lookup fn).getD [] ++ bindTUScope gEnv [] ((progOfTUs files).fnStatics fn)) ++ gEnv).lookup name = none
  have scopeAbsent := bindTUScope_lookup_none (globals := gEnv) (outer := []) (by rfl) scope
  simp [noStatics, List.lookup_append, scopeAbsent, noGlobs]

end C99.Proof
