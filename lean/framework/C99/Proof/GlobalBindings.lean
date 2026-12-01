import C99.Proof.Mem

/-!
# Global Environment Bindings

Facts about the global environment assembled by `Sem.initProg`. These lemmas let
proofs project bindings from an initialized program without unfolding variable
initializers or inspecting their payloads.
-/

namespace C99.Proof

open C99 Machine C99.Sem

/-- A successful checked allocation leaves every previously allocated block intact. -/
theorem allocChecked_preserves_block {m m' : Mem} {sz al : Nat} {perm : Perm}
    {kind : AllocKind} {ba : UInt64} {init : Nat → MemByte} {bid b : BlockId}
    {blk : Block} (hblk : m.blocks b = some blk)
    (halloc : allocChecked m sz al perm kind ba init = some (bid, m')) :
    m'.blocks b = some blk := by
  have hlt : b < m.nextBlock := by
    cases Nat.lt_or_ge b m.nextBlock with
    | inl h => exact h
    | inr hge =>
        have hnone := m.fresh b hge
        rw [hblk] at hnone
        cases hnone
  unfold allocChecked at halloc
  split at halloc
  · next hsz =>
      split at halloc
      · next hal =>
          split at halloc
          · next hba =>
              simp only [Option.some.injEq] at halloc
              rcases halloc with ⟨rfl, rfl⟩
              change (m.alloc sz al perm kind ba init hsz hal hba).2.blocks b = some blk
              simp [Mem.alloc, Nat.ne_of_lt hlt, hblk]
          · cases halloc
      · cases halloc
  · cases halloc

/-- `initGlobs` keeps an environment binding that was present before processing its
remaining declarations. A declaration with the same name is skipped. -/
theorem initGlobs_preserves_lookup {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String} {entry : BlockId × CTy}
    (hlookup : env.lookup name = some entry)
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    env'.lookup name = some entry := by
  induction items generalizing idx ns env m env' m' ns' with
  | nil =>
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl, rfl⟩ := hinit
      exact hlookup
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      unfold initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · exact ih hlookup hinit
      · next hnot =>
          split at hinit
          · cases hinit
          · next a ha =>
              rcases a with ⟨bid, ty, m1, ns1⟩
              change initProg.initGlobs base strBase prog (idx + 1) ns1
                ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
              have hne : d.name ≠ name := by
                intro heq
                rw [heq, hlookup] at hnot
                simp at hnot
              have hlookup' : ((d.name, bid, ty) :: env).lookup name = some entry := by
                simp only [List.lookup, beq_false_of_ne hne.symm, hlookup]
              exact ih hlookup' hinit

/-- A name declared somewhere in the input globals is bound after successful
`initGlobs`. Existing bindings are retained, and a newly allocated declaration is
prepended before the remaining declarations are processed. -/
theorem initGlobs_lookup_isSome_of_mem {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String}
    (hmem : name ∈ items.map (fun item => item.2.name))
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    (env'.lookup name).isSome = true := by
  induction items generalizing idx ns env env' m m' ns' with
  | nil => simp at hmem
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      simp only [List.map_cons, List.mem_cons] at hmem
      unfold initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · next hbound =>
          rcases hmem with hhead | htail
          · have hname : name = d.name := hhead
            cases hlook : env.lookup d.name with
            | none => simp [hlook] at hbound
            | some entry =>
                have hkept := initGlobs_preserves_lookup hlook hinit
                simpa [hname] using congrArg Option.isSome hkept
          · exact ih htail hinit
      · next hnot =>
          split at hinit
          · cases hinit
          · next a ha =>
              rcases a with ⟨bid, ty, m1, ns1⟩
              change initProg.initGlobs base strBase prog (idx + 1) ns1
                ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
              rcases hmem with hhead | htail
              · have hname : name = d.name := hhead
                have hnew : ((d.name, bid, ty) :: env).lookup name = some (bid, ty) := by
                  simp [List.lookup, hname]
                have hkept := initGlobs_preserves_lookup hnew hinit
                rw [hkept]
                rfl
              · exact ih htail hinit

/-- If all definitions named `name` have no static locals, `initStatics` records an
empty static environment for that name (assuming the existing accumulator does too). -/
theorem initStatics_lookup_getD_nil {prog : Prog} {base strBase : Nat → UInt64}
    {gEnv : Env} {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)}
    {fns : List FnDef} {name : String}
    (hstat : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hacc : ∀ entry ∈ acc, entry.1 = name → entry.2 = [])
    (hinit : initProg.initStatics base strBase prog gEnv idx ns m acc fns = some (acc', m')) :
    (acc'.lookup name).getD [] = [] := by
  induction fns generalizing idx ns m acc acc' m' with
  | nil =>
      simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl⟩ := hinit
      exact lookup_getD_nil hacc
  | cons f rest ih =>
      unfold initProg.initStatics at hinit
      rw [hstat f (.head _)] at hinit
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
      exact ih (fun g hg => hstat g (.tail _ hg)) (by
        intro entry heq hname
        rcases List.mem_cons.mp heq with hhead | htail
        · cases hhead
          rfl
        · exact hacc entry htail hname) hinit
where
  lookup_getD_nil {acc : List (String × Env)} {name : String}
      (hacc : ∀ entry ∈ acc, entry.1 = name → entry.2 = []) :
      (acc.lookup name).getD [] = [] := by
    induction acc with
    | nil => rfl
    | cons entry rest ih =>
        rcases entry with ⟨key, value⟩
        by_cases hkey : key = name
        · have hv := hacc (key, value) (.head _) hkey
          change value = [] at hv
          simp [List.lookup, hkey, hv]
        · have hrest : ∀ entry ∈ rest, entry.1 = name → entry.2 = [] :=
            fun e he hn => hacc e (.tail _ he) hn
          have hne : name ≠ key := fun heq => hkey heq.symm
          simp [List.lookup, beq_false_of_ne hne, ih hrest]

/-- A successful `initProg` binds every name declared among the program globals in
its returned global environment. -/
theorem initProg_global_lookup_isSome_of_mem {tus : List TU}
    {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {name : String}
    (hmem : name ∈ (progOfTUs tus).globals.map (fun item => item.2.name))
    (hinit : initProg tus globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    (gEnv.lookup name).isSome = true := by
  unfold initProg at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit
  · cases hinit
  · next e herrno =>
      rcases e with ⟨eBid, mE⟩
      dsimp only at hinit
      split at hinit
      · cases hinit
      · next g hglobs =>
          rcases g with ⟨env1, m1, ns1⟩
          dsimp only at hinit
          split at hinit
          · cases hinit
          · next st hstatics =>
              simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hinit
              exact initGlobs_lookup_isSome_of_mem hmem hglobs

end C99.Proof
