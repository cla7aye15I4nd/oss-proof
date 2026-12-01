import Libpsl.Proof.InitBuiltin
import Libpsl.Proof.LinkedLookup
import Libpsl.Safety
import C99.Proof.InitAlloc
import C99.Proof.InitContents

/-! Build the API view from the concrete initialized linked globals. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Proof Libpsl.Spec Libpsl.Psl

/-- The linked global list contains no second `builtin_psl` declaration. -/
private theorem builtin_decl_of_linked_mem {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "builtin_psl") : d = pslTU_global_builtin_psl := by
  rw [linked_globalEntries] at hmem
  rcases List.mem_append.mp hmem with htable | hpsl
  · simp only [List.mem_singleton] at htable
    rcases htable with htable
    cases htable
    simp [Lookup.lookupTU_global_multibyte_length_table] at hname
  · rw [psl_globalEntries] at hpsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpsl
    rcases hpsl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · cases h0; simp [pslTU_global_kDafsa] at hname
    · cases h1; simp [pslTU_global__psl_file_time] at hname
    · cases h2; simp [pslTU_global__psl_nsuffixes] at hname
    · cases h3; simp [pslTU_global__psl_nexceptions] at hname
    · cases h4; simp [pslTU_global__psl_nwildcards] at hname
    · cases h5; simp [pslTU_global__psl_sha1_checksum] at hname
    · cases h6; simp [pslTU_global__psl_filename] at hname
    · cases h7; rfl
    · cases h8; simp [pslTU_global__psl_dist_filename] at hname
    · cases h9; simp [pslTU_global_maxint] at hname

private theorem builtin_decl_init_facts {link : Linkage} {d : VarDecl}
    (hmem : (link, d) ∈ (progOfTUs Libpsl.allFiles).globals)
    (hname : d.name = "builtin_psl") :
    d.init? = none ∧ (resolveDeclTy d.ty none).isReadOnly = true := by
  rw [builtin_decl_of_linked_mem hmem hname]
  constructor <;> rfl

theorem initProg_stages {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0)) :
    ∃ eBid mE env1 m1 ns1 fnStat m2,
      allocChecked Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) = some (eBid, mE) ∧
      initProg.initGlobs gb lb (progOfTUs Libpsl.allFiles) 0 0
        [("errno", eBid, .int .i32)] mE (progOfTUs Libpsl.allFiles).globals =
        some (env1, m1, ns1) ∧
      initProg.initStatics sb lb (progOfTUs Libpsl.allFiles) env1 0 ns1 m1 []
        ((Libpsl.allFiles.flatMap (·.items)).filterMap fun
          | .fnDef f => some f
          | _ => none) = some (fnStat, m2) ∧
      gEnv = env1 ∧ m0 = m2 ∧ os0.errnoBlk = eBid ∧ p.globalEnv = env1 ∧
        p.globals = (progOfTUs Libpsl.allFiles).globals := by
  unfold initProg at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit
  · cases hinit
  · next pe halloc =>
      rcases pe with ⟨eBid, mE⟩
      dsimp only at hinit
      split at hinit
      · cases hinit
      · next pg hg =>
          rcases pg with ⟨env1, m1, ns1⟩
          dsimp only at hinit
          split at hinit
          · cases hinit
          · next ps hs =>
              rcases ps with ⟨fnStat, m2⟩
              dsimp only at hinit
              simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
              rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨eBid, mE, env1, m1, ns1, fnStat, m2,
                halloc, hg, hs, rfl, rfl, rfl, rfl, rfl⟩

private theorem initStatics_memory_unchanged {staticBase strBase : Nat → UInt64}
    {prog0 : Prog} {gEnv : Env} {idx ns : Nat} {m m' : Mem}
    {acc acc' : List (String × Env)} {fns : List FnDef}
    (hno : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hinit : initProg.initStatics staticBase strBase prog0 gEnv idx ns m acc fns =
      some (acc', m')) : m' = m := by
  induction fns generalizing idx ns m m' acc acc' with
  | nil =>
      simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
      exact hinit.2.symm
  | cons f rest ih =>
      unfold initProg.initStatics at hinit
      rw [hno f (.head _)] at hinit
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
      exact ih (fun g hg => hno g (.tail _ hg)) hinit

private def allFnDefs : List FnDef :=
  (Libpsl.allFiles.flatMap (·.items)).filterMap fun
    | .fnDef f => some f
    | _ => none

private theorem allFiles_noStatics_for_api :
    ∀ f ∈ allFnDefs, collectFnStatics f.body = [] := by
  exact Libpsl.Proof.allFiles_noStatics

private theorem errno_allocation_block {b : BlockId} {m : Mem} {base : UInt64}
    (h : allocChecked Mem.empty 4 4 .rw .global base (fun _ => .byte 0) = some (b, m)) :
    ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw := by
  unfold allocChecked at h
  split at h
  · next hsz =>
    split at h
    · next hal =>
      split at h
      · next hba =>
        simp only [Option.some.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hblk := alloc_blocks_eq Mem.empty 4 4 .rw .global base
          (fun _ => .byte 0) hsz hal hba
        let blk : Block := ⟨4, 4, .rw, .global, base, (fun _ => .byte 0), hsz, hal, hba⟩
        refine ⟨blk, ?_, rfl, rfl⟩
        simp [Mem.empty, Mem.alloc, blk] at hblk ⊢
      · simp at h
    · simp at h
  · simp at h

/-- The API view names the builtin handle and errno block allocated by the linked initializer. -/
theorem apiViewBound_of_initProg {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m0, os0))
    (isOpen : Libpsl.External.Stdio.OpenStream) :
    ∃ view, ApiViewBound p m0 os0 isOpen view := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, he, hg, hs,
      rfl, rfl, her, rfl, _⟩ := initProg_stages hinit
  have hstatics : m0 = m1 := by
    exact initStatics_memory_unchanged allFiles_noStatics_for_api hs
  have herrno0 := errno_allocation_block he
  obtain ⟨eblk, heblk, hekind, heperm⟩ := herrno0
  have heblk1 : m1.blocks eBid = some eblk := C99.Proof.initGlobs_preserves_block heblk hg
  have heblk2 : m0.blocks eBid = some eblk := by simpa [hstatics] using heblk1
  have hdecl : ∀ {link : Linkage} {d : VarDecl},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = "builtin_psl" →
        d = pslTU_global_builtin_psl := builtin_decl_of_linked_mem
  let P : BlockId → CTy → Mem → Prop := fun b ty mem =>
    ∃ blk, mem.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      ty.isReadOnly = true
  have hnew : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → d.name = "builtin_psl" →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d = some (bid, ty, mm, nn) → P bid ty mm := by
    intro e mem i n link d bid ty mm nn hmem hname halloc
    have ⟨hno, hro⟩ := builtin_decl_init_facts hmem hname
    have hty : ty = resolveDeclTy d.ty none := by
      unfold allocVarInit at halloc
      simp only [hno, bind, Option.bind] at halloc
      split at halloc
      · cases halloc
      · next pair hallocA =>
          have hty' : resolveDeclTy d.ty none = ty :=
            congrArg (fun out : BlockId × CTy × Mem × Nat => out.2.1)
              (Option.some.inj halloc)
          exact hty'.symm
    obtain ⟨blk, hblk, hkind, hperm⟩ :=
      C99.Proof.allocVarInit_noInit_block hno halloc
    exact ⟨blk, hblk, hkind, (hperm.mpr hro), by rw [hty]; exact hro⟩
  have hkeep : ∀ {e : Env} {mem : Mem} {i n : Nat} {link : Linkage} {d : VarDecl}
      {bid : BlockId} {ty : CTy} {newBid : BlockId} {newTy : CTy} {mm : Mem} {nn : Nat},
      (link, d) ∈ (progOfTUs Libpsl.allFiles).globals → P bid ty mem →
      allocVarInit (progOfTUs Libpsl.allFiles) e mem gb lb i n d =
        some (newBid, newTy, mm, nn) → P bid ty mm := by
    intro e mem i n link d bid ty newBid newTy mm nn hmem hP halloc
    obtain ⟨blk, hblk, hkind, hperm, hro⟩ := hP
    have hblk' := C99.Proof.allocVarInit_preserves_block hblk halloc
    exact ⟨blk, hblk', hkind, hperm, hro⟩
  have hin : ∀ {bid : BlockId} {ty : CTy},
      [ ("errno", eBid, CTy.int IntKind.i32) ].lookup "builtin_psl" = some (bid, ty) → P bid ty mE := by
    intro bid ty hlookup
    simp [List.lookup] at hlookup
  have hPfinal : ∀ {bid : BlockId} {ty : CTy},
      p.globalEnv.lookup "builtin_psl" = some (bid, ty) → P bid ty m1 :=
    @C99.Proof.initGlobs_binding_property (progOfTUs Libpsl.allFiles) gb lb 0 0
      [("errno", eBid, .int .i32)] p.globalEnv mE m1 ns1
      (progOfTUs Libpsl.allFiles).globals "builtin_psl" P hnew hkeep hin hg
  obtain ⟨b, ty, hbinding⟩ := Libpsl.Proof.initBuiltin_global_binding hinit
  have hstatic := Libpsl.Proof.initialized_static_env_empty (name := "psl_builtin") hinit
  have hlookup : p.globalEnv.lookup "builtin_psl" = some (b, ty) := by
    simpa [hstatic, List.nil_append] using hbinding
  obtain ⟨bblk, hbmem, hbkind, hbperm, _⟩ := hPfinal hlookup
  have hbmem0 : m0.blocks b = some bblk := by simpa [hstatics] using hbmem
  let view : Libpsl.Contract.ApiView :=
    ⟨fun x => x = b, isOpen, eBid⟩
  refine ⟨view, ?_⟩
  refine ⟨b, ty, bblk, hbinding, hbmem0, hbkind, hbperm, ?_, ?_, ?_⟩
  · exact ⟨eblk, heblk2, hekind, heperm⟩
  · intro x
    rfl
  · exact ⟨rfl, her.symm⟩

end Libpsl.Proof
