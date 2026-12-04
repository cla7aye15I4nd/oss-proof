import C99.Proof.InitNames
import Libpsl.Proof.Spec

/-!
# The Initialised Program (`Libpsl.Proof.Init`)

What the proofs of the functions assume about the program built by `Sem.initProg Libpsl.lookupFiles`:

- `libpsl_init`: the program has the functions, prototypes and tags of `Libpsl.lookupFiles`, every
  function sees exactly the globals `multibyte_length_table` (block `bt`) and `errno` and no static
  local (`ProgFacts`), and `bt` is a read-only global block holding 16 initialised bytes
  (`TableReady`).
- `tableReady_of_kept`: `TableReady` holds in every memory that keeps the read-only global blocks
  of the initial memory (`RoGlobalsKept`).
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

/-- The table stays ready in every memory that keeps the read-only globals of `m0`. -/
theorem tableReady_of_kept {m0 m : Mem} {bt : BlockId} {blk : Block} (hb : m0.blocks bt = some blk)
    (hk : blk.kind = .global) (hp : blk.perm = .ro) (ht : TableReady m0 bt)
    (hkept : RoGlobalsKept m0 m) : TableReady m bt :=
  Region.of_blocks_eq ((hkept bt blk hb hk hp).trans hb.symm) ht

section Init

open Lean Meta Elab Tactic in
/-- Replaces the hypothesis `h : f a = b` by `f` unfolded once (`allocChecked` is private to the
semantics and cannot be named in `unfold`). -/
local elab "unfold_lhs" h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := decl.type.eq? | throwError "expected equality at {h}"
  let some lhs' ← unfoldDefinition? lhs | throwError "cannot unfold head of {lhs}"
  let newType ← mkEq lhs' rhs
  let goal ← getMainGoal
  let newGoal ← goal.assert decl.userName newType (mkFVar decl.fvarId)
  let (_, newGoal) ← newGoal.intro1P
  let newGoal ← newGoal.tryClear decl.fvarId
  replaceMainGoal [newGoal]

private theorem lookup_noFunctionAliases : fnScopes Libpsl.lookupFiles = none := rfl

/-- The one global of the translation unit. -/
private theorem libpsl_globals :
    (progOfTUs Libpsl.lookupFiles).globals = [(.static_, lookupTU_global_multibyte_length_table)] :=
  rfl

/-- No function of the translation unit declares a static local. -/
private theorem libpsl_noStatics :
    ∀ f ∈ (Libpsl.lookupFiles.flatMap (·.items)).filterMap (fun | .fnDef f => some f | _ => none),
      collectFnStatics f.body = [] := by
  have h : ((Libpsl.lookupFiles.flatMap (·.items)).filterMap
      (fun | .fnDef f => some f | _ => none)).all (fun f => (collectFnStatics f.body).isEmpty) =
      true := by
    simp [Libpsl.lookupFiles, lookupTU, collectFnStatics, lookupTU_fn_GetMultibyteLength,
      lookupTU_fn_NextPos, lookupTU_fn_GetNextOffset, lookupTU_fn_IsEOL,
      lookupTU_fn_IsMatchUnchecked, lookupTU_fn_IsMatch, lookupTU_fn_IsEndCharMatch,
      lookupTU_fn_GetReturnValue, lookupTU_fn_LookupStringInFixedSet, lookupTU_fn_GetUtfMode]
  intro f hf
  exact List.isEmpty_iff.mp (List.all_eq_true.mp h f hf)

/-- Without static locals, `initStatics` keeps the memory and gives every function no static. -/
theorem initStatics_noStatics {staticBase strBase : Nat → UInt64} {prog0 : Prog}
    {gEnv : Env} :
    ∀ (fns : List FnDef) (idx ns : Nat) (m m' : Mem) (acc acc' : List (String × Env)),
      (∀ f ∈ fns, collectFnStatics f.body = []) → (∀ p ∈ acc, p.2 = []) →
      initProg.initStatics staticBase strBase prog0 gEnv idx ns m acc fns = some (acc', m') →
      m' = m ∧ ∀ p ∈ acc', p.2 = []
  | [], _, _, _, _, _, _, _, hacc, h => by
    simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hacc⟩
  | f :: fs, idx, ns, m, m', acc, acc', hfs, hacc, h => by
    unfold initProg.initStatics at h
    rw [hfs f (.head _)] at h
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at h
    refine initStatics_noStatics fs idx ns m m' _ acc' (fun g hg => hfs g (.tail _ hg)) ?_ h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact hacc p hp

/-- A function absent from, or mapped to `[]` by, the list of statics has no static. -/
private theorem lookup_getD_nil {s : String} :
    ∀ {l : List (String × Env)}, (∀ p ∈ l, p.2 = []) → (l.lookup s).getD [] = []
  | [], _ => rfl
  | (a, e) :: l, h => by
    unfold List.lookup
    split
    · exact h (a, e) (.head _)
    · exact lookup_getD_nil (fun p hp => h p (.tail _ hp))

/-- Allocating `multibyte_length_table`: a read-only global block of 16 initialised bytes. -/
theorem allocVarInit_table {prog0 : Prog} {env : Env} {m m' : Mem}
    {base strBase : Nat → UInt64} {idx ns ns' : Nat} {bt : BlockId} {ty : CTy}
    (h : allocVarInit prog0 env m base strBase idx ns lookupTU_global_multibyte_length_table =
      some (bt, ty, m', ns')) :
    ty = tblTy ∧ ∃ blk, m'.blocks bt = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      TableReady m' bt := by
  unfold allocVarInit at h
  simp only [bind, Option.bind, pure, Pure.pure] at h
  split at h
  · cases h
  · next a halloc =>
    rcases a with ⟨bid, m1⟩
    unfold_lhs halloc
    have hty : resolveDeclTy lookupTU_global_multibyte_length_table.ty
        lookupTU_global_multibyte_length_table.init? = tblTy := rfl
    have hinit : lookupTU_global_multibyte_length_table.init? =
        some (.intSeq .dec lookupTU_vals_multibyte_length_table) := rfl
    have hro : tblTy.isReadOnly = true := rfl
    dsimp only at h
    simp only [hty] at h halloc
    simp only [hinit, hro, ↓reduceIte] at h
    split at h
    · cases h
    · next a hwr =>
      rcases a with ⟨m2, ns2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hsz : max 1 (sizeofTy prog0.tags tblTy) = 16 := by
        simp only [tblTy, sizeofTy, sizeofAux]; rfl
      have hun : tblTy.unqual = .array (.const_ (.int .i8)) (some 16) := rfl
      have hleaf : tblTy.arrayLeafIntKind? = some .i8 := rfl
      unfold writeInitVal at hwr
      simp only [hun, hleaf, Option.map_eq_some_iff, Prod.mk.injEq] at hwr
      obtain ⟨m2', hw, rfl, -⟩ := hwr
      split at halloc
      · split at halloc
        · split at halloc
          · cases halloc
            have hb2 := writeBytes_blocks_eq (alloc_blocks_eq _ _ _ _ _ _ _ _ _ _) hw
            have hbs : ∀ x ∈ (lookupTU_vals_multibyte_length_table.toList.flatMap fun v =>
                Mem.encodeInt IntKind.i8 (BitVec.ofInt IntKind.i8.bits v)), ∃ u, x = .byte u := by
              intro x hx
              simp only [List.mem_flatMap, Mem.encodeInt, List.mem_map] at hx
              obtain ⟨_, _, _, _, rfl⟩ := hx
              exact ⟨_, rfl⟩
            have h0 : (0 : Int64).toInt = 0 := rfl
            simp only [TableReady, Region, beq_self_eq_true, ↓reduceIte, hb2, Option.map_some,
              Option.some.injEq, exists_eq_left', hsz, h0, Int.toNat_zero, Nat.zero_add,
              Nat.sub_zero]
            refine ⟨trivial, trivial, trivial, Int.le_refl _, Int.le_refl _, fun i _ => ?_⟩
            split
            · next hlt =>
              rw [List.getElem?_eq_getElem hlt.2, Option.getD_some]
              exact hbs _ (List.getElem_mem _)
            · exact ⟨0, rfl⟩
          · cases halloc
        · cases halloc
      · cases halloc

/-- The initialised program: its functions, prototypes, tags and globals (`ProgFacts`), and the
read-only global block `bt` of `multibyte_length_table` with its 16 initialised bytes. -/
theorem libpsl_init {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    ∃ bt blk, ProgFacts prog bt ∧ m0.blocks bt = some blk ∧ blk.kind = .global ∧
      blk.perm = .ro ∧ TableReady m0 bt := by
  unfold initProg at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · next pe _ =>
    rcases pe with ⟨eBid, me⟩
    dsimp only at h
    split at h
    · cases h
    · next pg hgl =>
      rcases pg with ⟨gEnv1, m1, ns1⟩
      dsimp only at h
      split at h
      · cases h
      · next ps hst =>
        rcases ps with ⟨fnStat, m2⟩
        simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [linkTUs_of_noFunctionAliases lookup_noFunctionAliases] at hst
        obtain ⟨rfl, hnil⟩ := initStatics_noStatics _ _ _ _ _ _ _ libpsl_noStatics
          (fun _ hp => by cases hp) hst
        rw [libpsl_globals] at hgl
        unfold initProg.initGlobs at hgl
        have hname : lookupTU_global_multibyte_length_table.name = "multibyte_length_table" := rfl
        have hlk : List.lookup "multibyte_length_table" [("errno", eBid, CTy.int .i32)] = none := by
          simp [List.lookup]
        simp only [hname, hlk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind,
          Option.bind] at hgl
        split at hgl
        · cases hgl
        · next pa hal =>
          rcases pa with ⟨bt, ty, m', ns'⟩
          simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hgl
          obtain ⟨rfl, rfl, rfl⟩ := hgl
          obtain ⟨rfl, blk, hb, hk, hp, hr⟩ := allocVarInit_table hal
          refine ⟨bt, blk, ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩,
            hb, hk, hp, hr⟩
          · intro name hname
            rw [enumConst?_eq_eval]
            rfl
          · intro name
            change (List.lookup name fnStat).getD [] ++ bindTUScope _ [] ((progOfTUs Libpsl.lookupFiles).fnStatics name) = []
            rw [initialFnStatics_of_noFunctionAliases lookup_noFunctionAliases, bindTUScope, List.append_nil]
            exact lookup_getD_nil hnil
          · simp [List.lookup]
          · exact ⟨eBid, by simp [List.lookup]⟩
          · intro name hname
            simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hname
            rcases hname with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
            all_goals subst name <;> simp [List.lookup]

end Init

end Libpsl.Proof
