import C99.Proof.GlobalBindings
import Libpsl.Proof.Init
import Libpsl.Proof.InitBuiltin
import VCGen.Solve

/-! Projections of the lookup translation unit into the linked library program. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem VCGen.Call Libpsl.Lookup

private def fnEntries (tu : TU) : List (String × FnDef) :=
  tu.items.filterMap fun | .fnDef f => some (f.name, f) | _ => none

private def protoEntries (tu : TU) :=
  tu.items.filterMap fun
    | .fnDef f => some (f.name, (f.retTy, f.params.map (·.ty), f.variadic))
    | .fnProto _ r n ps v => some (n, (r, ps.map (·.ty), v))
    | _ => none

def globalEntries (tu : TU) :=
  tuOwnGlobals tu.items

private theorem initGlobs_lookup_none_of_not_mem {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String}
    (hlookup : env.lookup name = none)
    (hmem : name ∉ items.map (fun item => item.2.name))
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    env'.lookup name = none := by
  induction items generalizing idx ns env m env' m' ns' with
  | nil =>
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl, rfl⟩ := hinit
      exact hlookup
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hmem
      unfold initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · exact ih hlookup hmem.2 hinit
      · split at hinit
        · cases hinit
        · next result halloc =>
            rcases result with ⟨bid, ty, m1, ns1⟩
            change initProg.initGlobs base strBase prog (idx + 1) ns1
              ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
            have hne : d.name ≠ name := fun heq => hmem.1 heq.symm
            have hlookup' : ((d.name, bid, ty) :: env).lookup name = none := by
              simp [List.lookup, hne.symm, hlookup]
            exact ih hlookup' hmem.2 hinit

private theorem libcABI_globalEntries : globalEntries Libpsl.Psl.libcABI = [] := by
  simp [globalEntries, tuOwnGlobals, Libpsl.Psl.libcABI]

private theorem lookupTU_globalEntries : globalEntries Libpsl.Lookup.lookupTU =
    [(.static_, lookupTU_global_multibyte_length_table)] := rfl

/-- The non-extern globals in `pslTU`, in source order. Initializer payloads stay opaque. -/
theorem psl_globalEntries : globalEntries Libpsl.Psl.pslTU =
    [(.static_, Libpsl.Psl.pslTU_global_kDafsa),
     (.static_, Libpsl.Psl.pslTU_global__psl_file_time),
     (.static_, Libpsl.Psl.pslTU_global__psl_nsuffixes),
     (.static_, Libpsl.Psl.pslTU_global__psl_nexceptions),
     (.static_, Libpsl.Psl.pslTU_global__psl_nwildcards),
     (.static_, Libpsl.Psl.pslTU_global__psl_sha1_checksum),
     (.static_, Libpsl.Psl.pslTU_global__psl_filename),
     (.static_, Libpsl.Psl.pslTU_global_builtin_psl),
     (.static_, Libpsl.Psl.pslTU_global__psl_dist_filename),
     (.static_, Libpsl.Psl.pslTU_global_maxint)] := by
  rfl

/-- The source names of the non-extern Psl globals, without unfolding initializer values. -/
theorem psl_globalNames : (globalEntries Libpsl.Psl.pslTU).map (fun item => item.2.name) =
    ["kDafsa", "_psl_file_time", "_psl_nsuffixes", "_psl_nexceptions", "_psl_nwildcards",
      "_psl_sha1_checksum", "_psl_filename", "builtin_psl", "_psl_dist_filename", "maxint"] := by
  rw [psl_globalEntries]
  rfl

private theorem lookupFunctionName_not_pslGlobal {name : String}
    (hname : name ∈ lookupFunctionNames) :
    name ∉ (globalEntries Libpsl.Psl.pslTU).map (fun item => item.2.name) := by
  rw [psl_globalNames]
  simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hname
  rcases hname with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  all_goals subst name
  all_goals simp

/-- In the linked translation-unit order, the table declaration precedes `pslTU` globals. -/
theorem linked_globalEntries :
    (progOfTUs Libpsl.allFiles).globals =
      [(.static_, lookupTU_global_multibyte_length_table)] ++ globalEntries Libpsl.Psl.pslTU := by
  change globalEntries Libpsl.Psl.libcABI ++ (globalEntries Libpsl.Lookup.lookupTU ++
    (globalEntries Libpsl.Psl.pslTU ++ [])) = _
  rw [libcABI_globalEntries, List.nil_append, lookupTU_globalEntries, List.append_nil]

theorem linked_globalNames :
    (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) =
      ["multibyte_length_table", "kDafsa", "_psl_file_time", "_psl_nsuffixes",
       "_psl_nexceptions", "_psl_nwildcards", "_psl_sha1_checksum", "_psl_filename",
       "builtin_psl", "_psl_dist_filename", "maxint"] := by
  rw [Libpsl.Proof.linked_globalEntries, List.map_append, Libpsl.Proof.psl_globalNames]
  rfl

theorem initialized_lookup_absent {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    {name : String}
    (hne : name ≠ "errno")
    (hnot : name ∉ ["multibyte_length_table", "kDafsa", "_psl_file_time", "_psl_nsuffixes",
       "_psl_nexceptions", "_psl_nwildcards", "_psl_sha1_checksum", "_psl_filename",
       "builtin_psl", "_psl_dist_filename", "maxint"]) :
    gEnv.lookup name = none := by
  rw [← (initialized_program_tables init).2.2.2]
  apply C99.Proof.initProg_globalEnv_lookup_none init hne
  apply List.all_eq_true.mpr
  intro item hi
  apply bne_iff_ne.mpr
  intro heq
  apply hnot
  rw [← linked_globalNames]
  exact List.mem_map.mpr ⟨item, hi, heq⟩

theorem linked_init_table_env {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    ∃ bt eb blk,
      prog.globalEnv.lookup "multibyte_length_table" = some (bt, tblTy) ∧
      prog.globalEnv.lookup "errno" = some (eb, .int .i32) ∧
      (∀ name, name ∈ lookupFunctionNames → prog.globalEnv.lookup name = none) ∧
      m0.blocks bt = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ TableReady m0 bt := by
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
              rw [C99.Proof.linkTUs_of_noFunctionAliases allFiles_noFunctionAliases] at hst
              rw [linked_globalEntries] at hgl
              unfold initProg.initGlobs at hgl
              simp only [List.cons_append, List.nil_append] at hgl
              have hTableName : lookupTU_global_multibyte_length_table.name = "multibyte_length_table" := rfl
              simp only [bind, Option.bind] at hgl
              have hnot : ([("errno", eBid, CTy.int .i32)].lookup
                  lookupTU_global_multibyte_length_table.name).isSome ≠ true := by
                simp [List.lookup, hTableName]
              rw [ite_eq_right hnot] at hgl
              cases halloc : allocVarInit (progOfTUs Libpsl.allFiles)
                  ((progOfTUs Libpsl.allFiles).globalFnScope lookupTU_global_multibyte_length_table.name ++
                    [("errno", eBid, CTy.int .i32)]) me globBase strBase 0 0
                  lookupTU_global_multibyte_length_table with
              | none => simp [halloc] at hgl
              | some a =>
                  rcases a with ⟨bt, ty, mTable, nsTable⟩
                  simp only [halloc] at hgl
                  obtain ⟨rfl, blk, hblk, hkind, hperm, hready⟩ := allocVarInit_table halloc
                  have hfirst : ((lookupTU_global_multibyte_length_table.name, bt, tblTy) ::
                      [("errno", eBid, CTy.int .i32)]).lookup "multibyte_length_table" =
                      some (bt, tblTy) := by simp [List.lookup, hTableName]
                  have hfinal := C99.Proof.initGlobs_preserves_lookup hfirst hgl
                  have herrno : ((lookupTU_global_multibyte_length_table.name, bt, tblTy) ::
                      [("errno", eBid, CTy.int .i32)]).lookup "errno" =
                      some (eBid, CTy.int .i32) := by simp [List.lookup, hTableName]
                  have hfinalErrno := C99.Proof.initGlobs_preserves_lookup herrno hgl
                  have hblkGlobal := C99.Proof.initGlobs_preserves_block hblk hgl
                  have hnoFunctionShadow : ∀ name, name ∈ lookupFunctionNames →
                      gEnv1.lookup name = none := by
                    intro name hname
                    have hstart : ((lookupTU_global_multibyte_length_table.name, bt, tblTy) ::
                        [("errno", eBid, CTy.int .i32)]).lookup name = none := by
                      have hmem := hname
                      simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
                      rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
                      all_goals subst name <;> simp [List.lookup, hTableName]
                    have hnotin : name ∉ (globalEntries Libpsl.Psl.pslTU).map
                        (fun item => item.2.name) := lookupFunctionName_not_pslGlobal hname
                    exact initGlobs_lookup_none_of_not_mem hstart hnotin hgl
                  have hnostat : ∀ f ∈ ((Libpsl.allFiles.flatMap (·.items)).filterMap fun
                      | .fnDef f => some f
                      | _ => none), collectFnStatics f.body = [] := by
                    intro f hf
                    exact allFiles_noStatics f hf
                  have hstatics := initStatics_noStatics
                    ((Libpsl.allFiles.flatMap (·.items)).filterMap fun
                      | .fnDef f => some f
                      | _ => none)
                    0 ns1 m1 m2 [] fnStat hnostat (by intro p hp; cases hp) hst
                  have hblkFinal : m2.blocks bt = some blk := by
                    rw [hstatics.1]
                    exact hblkGlobal
                  have hblockEq : m2.blocks bt = mTable.blocks bt := hblkFinal.trans hblk.symm
                  have hreadyFinal : TableReady m2 bt := Region.of_blocks_eq hblockEq hready
                  exact ⟨bt, eBid, blk, by simpa using hfinal, by simpa using hfinalErrno,
                    fun name hname => by simpa using hnoFunctionShadow name hname,
                    hblkFinal, hkind, hperm, hreadyFinal⟩

/-- `initProg allFiles` establishes the linked lookup facts and the read-only table block. The
proof inspects the table declaration and frames its block through the remaining globals; the
initializer payloads in the suffix stay opaque. -/
private theorem libcABI_fnEntries : fnEntries Libpsl.Psl.libcABI = [] := by
  simp [fnEntries, Libpsl.Psl.libcABI]

private theorem lookupTU_lookup_entry :
    (fnEntries Libpsl.Lookup.lookupTU).lookup "LookupStringInFixedSet" =
      some lookupTU_fn_LookupStringInFixedSet := by
  simp [fnEntries, List.lookup, Libpsl.Lookup.lookupTU, lookupTU_fn_LookupStringInFixedSet,
    lookupTU_fn_GetMultibyteLength, lookupTU_fn_NextPos, lookupTU_fn_GetNextOffset,
    lookupTU_fn_IsEOL, lookupTU_fn_IsMatchUnchecked, lookupTU_fn_IsMatch,
    lookupTU_fn_IsEndCharMatch, lookupTU_fn_GetReturnValue, lookupTU_fn_GetUtfMode]

private theorem lookupTU_fn_lookup_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    (fnEntries Libpsl.Lookup.lookupTU).lookup name =
      (progOfTUs Libpsl.lookupFiles).fns name := by
  simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hname
  rcases hname with hname | hname | hname | hname | hname | hname | hname | hname | hname | hname
  all_goals subst name
  all_goals rw [progOfTUs, lookup_noFunctionAliases]
  all_goals simp [fnEntries, List.lookup, Libpsl.Lookup.lookupTU, Libpsl.lookupFiles, progOfScopedTUs,
    lookupTU_fn_GetMultibyteLength, lookupTU_fn_NextPos, lookupTU_fn_GetNextOffset,
    lookupTU_fn_IsEOL, lookupTU_fn_IsMatchUnchecked, lookupTU_fn_IsMatch,
    lookupTU_fn_IsEndCharMatch, lookupTU_fn_GetReturnValue,
    lookupTU_fn_LookupStringInFixedSet, lookupTU_fn_GetUtfMode]

private theorem lookupTU_fn_some_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    ∃ f, (fnEntries Libpsl.Lookup.lookupTU).lookup name = some f := by
  simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hname
  rcases hname with hname | hname | hname | hname | hname | hname | hname | hname | hname | hname
  all_goals subst name
  all_goals
    simp [fnEntries, List.lookup, Libpsl.Lookup.lookupTU, lookupTU_fn_GetMultibyteLength,
      lookupTU_fn_NextPos, lookupTU_fn_GetNextOffset, lookupTU_fn_IsEOL,
      lookupTU_fn_IsMatchUnchecked, lookupTU_fn_IsMatch, lookupTU_fn_IsEndCharMatch,
      lookupTU_fn_GetReturnValue, lookupTU_fn_LookupStringInFixedSet, lookupTU_fn_GetUtfMode]

private theorem libcABI_proto_none :
    (protoEntries Libpsl.Psl.libcABI).lookup "LookupStringInFixedSet" = none := by
  simp [protoEntries, List.lookup, Libpsl.Psl.libcABI]

private theorem lookupTU_proto_entry :
    (protoEntries Libpsl.Lookup.lookupTU).lookup "LookupStringInFixedSet" =
      some (lookupTU_fn_LookupStringInFixedSet.retTy,
        lookupTU_fn_LookupStringInFixedSet.params.map (·.ty),
        lookupTU_fn_LookupStringInFixedSet.variadic) := by
  simp [protoEntries, List.lookup, Libpsl.Lookup.lookupTU,
    lookupTU_fn_LookupStringInFixedSet, lookupTU_fn_GetMultibyteLength,
    lookupTU_fn_NextPos, lookupTU_fn_GetNextOffset, lookupTU_fn_IsEOL,
    lookupTU_fn_IsMatchUnchecked, lookupTU_fn_IsMatch, lookupTU_fn_IsEndCharMatch,
    lookupTU_fn_GetReturnValue, lookupTU_fn_GetUtfMode]

private theorem libcABI_proto_none_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    (protoEntries Libpsl.Psl.libcABI).lookup name = none := by
  simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hname
  rcases hname with hname | hname | hname | hname | hname | hname | hname | hname | hname | hname
  all_goals subst name
  all_goals simp [protoEntries, List.lookup, Libpsl.Psl.libcABI]

private theorem lookupTU_proto_entry_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    (protoEntries Libpsl.Lookup.lookupTU).lookup name =
      (progOfTUs Libpsl.lookupFiles).fnProtos name := by
  simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hname
  rcases hname with hname | hname | hname | hname | hname | hname | hname | hname | hname | hname
  all_goals subst name
  all_goals rw [progOfTUs, lookup_noFunctionAliases]
  all_goals simp [protoEntries, List.lookup, Libpsl.Lookup.lookupTU, Libpsl.lookupFiles, progOfScopedTUs,
    lookupTU_fn_GetMultibyteLength, lookupTU_fn_NextPos, lookupTU_fn_GetNextOffset,
    lookupTU_fn_IsEOL, lookupTU_fn_IsMatchUnchecked, lookupTU_fn_IsMatch,
    lookupTU_fn_IsEndCharMatch, lookupTU_fn_GetReturnValue,
    lookupTU_fn_LookupStringInFixedSet, lookupTU_fn_GetUtfMode]

private theorem lookupTU_proto_some_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    ∃ sig, (protoEntries Libpsl.Lookup.lookupTU).lookup name = some sig := by
  simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hname
  rcases hname with hname | hname | hname | hname | hname | hname | hname | hname | hname | hname
  all_goals subst name
  all_goals
    simp [protoEntries, List.lookup, Libpsl.Lookup.lookupTU, lookupTU_fn_GetMultibyteLength,
      lookupTU_fn_NextPos, lookupTU_fn_GetNextOffset, lookupTU_fn_IsEOL,
      lookupTU_fn_IsMatchUnchecked, lookupTU_fn_IsMatch, lookupTU_fn_IsEndCharMatch,
      lookupTU_fn_GetReturnValue, lookupTU_fn_LookupStringInFixedSet, lookupTU_fn_GetUtfMode]

theorem linkedLookupFn_lookup (name : String) (hname : name = "LookupStringInFixedSet") :
    (progOfTUs Libpsl.allFiles).fns name = (progOfTUs Libpsl.lookupFiles).fns name := by
  subst name
  simp only [progOfTUs, allFiles_noFunctionAliases, lookup_noFunctionAliases]
  change ((fnEntries Libpsl.Psl.libcABI ++ fnEntries Libpsl.Lookup.lookupTU ++
    fnEntries Libpsl.Psl.pslTU).lookup "LookupStringInFixedSet") =
      (fnEntries Libpsl.Lookup.lookupTU).lookup "LookupStringInFixedSet"
  rw [libcABI_fnEntries, List.nil_append, VCGen.list_lookup_append,
    lookupTU_lookup_entry]
  rfl

theorem linkedLookupProto_lookup (name : String) (hname : name = "LookupStringInFixedSet") :
    (progOfTUs Libpsl.allFiles).fnProtos name = (progOfTUs Libpsl.lookupFiles).fnProtos name := by
  subst name
  simp only [progOfTUs, allFiles_noFunctionAliases, lookup_noFunctionAliases]
  change ((protoEntries Libpsl.Psl.libcABI ++ protoEntries Libpsl.Lookup.lookupTU ++
    protoEntries Libpsl.Psl.pslTU ++ C99.Sem.stdLibcProtos).lookup "LookupStringInFixedSet") =
      (protoEntries Libpsl.Lookup.lookupTU ++ C99.Sem.stdLibcProtos).lookup "LookupStringInFixedSet"
  simp only [List.append_assoc, VCGen.list_lookup_append, libcABI_proto_none, lookupTU_proto_entry,
    Option.none_or, Option.some_or]

theorem linkedLookupFn_lookup_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    (progOfTUs Libpsl.allFiles).fns name = (progOfTUs Libpsl.lookupFiles).fns name := by
  simp only [progOfTUs, allFiles_noFunctionAliases, lookup_noFunctionAliases]
  change ((fnEntries Libpsl.Psl.libcABI ++ fnEntries Libpsl.Lookup.lookupTU ++
    fnEntries Libpsl.Psl.pslTU).lookup name) = (fnEntries Libpsl.Lookup.lookupTU).lookup name
  obtain ⟨f, hf⟩ := lookupTU_fn_some_of_mem hname
  rw [libcABI_fnEntries, List.nil_append, VCGen.list_lookup_append, hf]
  simp

theorem linkedLookupProto_lookup_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    (progOfTUs Libpsl.allFiles).fnProtos name = (progOfTUs Libpsl.lookupFiles).fnProtos name := by
  simp only [progOfTUs, allFiles_noFunctionAliases, lookup_noFunctionAliases]
  change ((protoEntries Libpsl.Psl.libcABI ++ protoEntries Libpsl.Lookup.lookupTU ++
    protoEntries Libpsl.Psl.pslTU ++ C99.Sem.stdLibcProtos).lookup name) =
      (protoEntries Libpsl.Lookup.lookupTU ++ C99.Sem.stdLibcProtos).lookup name
  obtain ⟨sig, hs⟩ := lookupTU_proto_some_of_mem hname
  simp only [List.append_assoc, VCGen.list_lookup_append, libcABI_proto_none_of_mem hname,
    hs, Option.none_or, Option.some_or]

/-- The initialized full program keeps the allFiles tag environment. -/
theorem linkedTags_of_init {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    prog.tags = (progOfTUs Libpsl.allFiles).tags := (initProg_progOfTUs h).1

private theorem allFiles_enum_none_of_lookup_name {name : String}
    (hname : name ∈ lookupFunctionNames) :
    Sem.enumConst? (progOfTUs Libpsl.allFiles).tags name = none := by
  simp only [lookupFunctionNames, List.mem_cons, List.not_mem_nil, or_false] at hname
  rcases hname with hname | hname | hname | hname | hname | hname | hname | hname | hname | hname
  all_goals subst name
  all_goals
    rw [VCGen.enumConst?_eq_eval]
    simp [VCGen.enumConstEval, VCGen.enumScanEval, C99.collectTagEnv,
      Libpsl.allFiles, Libpsl.lookupFiles,
      progOfTUs, progOfScopedTUs, Libpsl.Psl.pslTU,
      Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU]

/-- `initProg allFiles` establishes the generalized lookup facts and the read-only table block.
The proof inspects the table declaration, frames its block through the remaining globals, and
leaves global initializer payloads in the suffix opaque. -/
theorem linkedProgFacts_of_init {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    ∃ bt, ProgFacts prog bt ∧ TableReady m0 bt := by
  obtain ⟨bt, eb, _blk, htable, herrno, hnoFunctionShadow, _hblock, _hkind, _hperm, hready⟩ :=
    linked_init_table_env h
  have hp := initProg_progOfTUs h
  refine ⟨bt, ⟨?_, ?_, ?_, ?_, htable, ⟨eb, herrno⟩, hnoFunctionShadow⟩, hready⟩
  · intro name hname
    rw [hp.2.1]
    exact linkedLookupFn_lookup_of_mem hname
  · intro name hname
    rw [hp.2.2.1]
    exact linkedLookupProto_lookup_of_mem hname
  · intro name hname
    rw [hp.1]
    exact allFiles_enum_none_of_lookup_name hname
  · intro name
    exact initialized_static_env_empty (name := name) h

end Libpsl.Proof
