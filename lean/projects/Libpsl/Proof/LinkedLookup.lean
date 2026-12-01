import C99.Proof.GlobalBindings
import Libpsl.Proof.Init
import Libpsl.Proof.InitBuiltin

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
  tu.items.filterMap fun
    | .globalDecl l d => if l == .extern_ then none else some (l, d)
    | _ => none

def lookupFunctionNames : List String :=
  ["GetMultibyteLength", "NextPos", "GetNextOffset", "IsEOL", "IsMatchUnchecked",
    "IsMatch", "IsEndCharMatch", "GetReturnValue", "LookupStringInFixedSet", "GetUtfMode"]

private theorem libcABI_globalEntries : globalEntries Libpsl.Psl.libcABI = [] := by
  simp [globalEntries, Libpsl.Psl.libcABI]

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

/-- In the linked translation-unit order, the table declaration precedes `pslTU` globals. -/
theorem linked_globalEntries :
    (progOfTUs Libpsl.allFiles).globals =
      [(.static_, lookupTU_global_multibyte_length_table)] ++ globalEntries Libpsl.Psl.pslTU := by
  change globalEntries Libpsl.Psl.libcABI ++ globalEntries Libpsl.Lookup.lookupTU ++
    globalEntries Libpsl.Psl.pslTU = _
  rw [libcABI_globalEntries, List.nil_append, lookupTU_globalEntries]

theorem linked_init_table_env {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    ∃ bt eb blk,
      prog.globalEnv.lookup "multibyte_length_table" = some (bt, tblTy) ∧
      prog.globalEnv.lookup "errno" = some (eb, .int .i32) ∧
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
              rw [linked_globalEntries] at hgl
              unfold initProg.initGlobs at hgl
              simp only [List.cons_append, List.nil_append] at hgl
              have hname : lookupTU_global_multibyte_length_table.name = "multibyte_length_table" := rfl
              simp only [bind, Option.bind] at hgl
              have hnot : ([("errno", eBid, CTy.int .i32)].lookup
                  lookupTU_global_multibyte_length_table.name).isSome ≠ true := by
                simp [List.lookup, hname]
              rw [ite_eq_right hnot] at hgl
              cases halloc : allocVarInit (progOfTUs Libpsl.allFiles)
                  [("errno", eBid, CTy.int .i32)] me globBase strBase 0 0
                  lookupTU_global_multibyte_length_table with
              | none => simp [halloc] at hgl
              | some a =>
                  rcases a with ⟨bt, ty, mTable, nsTable⟩
                  simp only [halloc] at hgl
                  obtain ⟨rfl, blk, hblk, hkind, hperm, hready⟩ := allocVarInit_table halloc
                  have hfirst : ((lookupTU_global_multibyte_length_table.name, bt, tblTy) ::
                      [("errno", eBid, CTy.int .i32)]).lookup "multibyte_length_table" =
                      some (bt, tblTy) := by simp [List.lookup, hname]
                  have hfinal := C99.Proof.initGlobs_preserves_lookup hfirst hgl
                  have herrno : ((lookupTU_global_multibyte_length_table.name, bt, tblTy) ::
                      [("errno", eBid, CTy.int .i32)]).lookup "errno" =
                      some (eBid, CTy.int .i32) := by simp [List.lookup, hname]
                  have hfinalErrno := C99.Proof.initGlobs_preserves_lookup herrno hgl
                  have hblkGlobal := C99.Proof.initGlobs_preserves_block hblk hgl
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
  all_goals simp [fnEntries, List.lookup, Libpsl.Lookup.lookupTU, Libpsl.lookupFiles, progOfTUs,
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
  all_goals simp [protoEntries, List.lookup, Libpsl.Lookup.lookupTU, Libpsl.lookupFiles, progOfTUs,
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
  change ((fnEntries Libpsl.Psl.libcABI ++ fnEntries Libpsl.Lookup.lookupTU ++
    fnEntries Libpsl.Psl.pslTU).lookup "LookupStringInFixedSet") =
      (fnEntries Libpsl.Lookup.lookupTU).lookup "LookupStringInFixedSet"
  rw [libcABI_fnEntries, List.nil_append, VCGen.list_lookup_append,
    lookupTU_lookup_entry]
  rfl

theorem linkedLookupProto_lookup (name : String) (hname : name = "LookupStringInFixedSet") :
    (progOfTUs Libpsl.allFiles).fnProtos name = (progOfTUs Libpsl.lookupFiles).fnProtos name := by
  subst name
  change ((protoEntries Libpsl.Psl.libcABI ++ protoEntries Libpsl.Lookup.lookupTU ++
    protoEntries Libpsl.Psl.pslTU ++ C99.Sem.stdLibcProtos).lookup "LookupStringInFixedSet") =
      (protoEntries Libpsl.Lookup.lookupTU ++ C99.Sem.stdLibcProtos).lookup "LookupStringInFixedSet"
  simp only [List.append_assoc, VCGen.list_lookup_append, libcABI_proto_none, lookupTU_proto_entry,
    Option.none_or, Option.some_or]

theorem linkedLookupFn_lookup_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    (progOfTUs Libpsl.allFiles).fns name = (progOfTUs Libpsl.lookupFiles).fns name := by
  change ((fnEntries Libpsl.Psl.libcABI ++ fnEntries Libpsl.Lookup.lookupTU ++
    fnEntries Libpsl.Psl.pslTU).lookup name) = (fnEntries Libpsl.Lookup.lookupTU).lookup name
  obtain ⟨f, hf⟩ := lookupTU_fn_some_of_mem hname
  rw [libcABI_fnEntries, List.nil_append, VCGen.list_lookup_append, hf]
  simp

theorem linkedLookupProto_lookup_of_mem {name : String} (hname : name ∈ lookupFunctionNames) :
    (progOfTUs Libpsl.allFiles).fnProtos name = (progOfTUs Libpsl.lookupFiles).fnProtos name := by
  change ((protoEntries Libpsl.Psl.libcABI ++ protoEntries Libpsl.Lookup.lookupTU ++
    protoEntries Libpsl.Psl.pslTU ++ C99.Sem.stdLibcProtos).lookup name) =
      (protoEntries Libpsl.Lookup.lookupTU ++ C99.Sem.stdLibcProtos).lookup name
  obtain ⟨sig, hs⟩ := lookupTU_proto_some_of_mem hname
  simp only [List.append_assoc, VCGen.list_lookup_append, libcABI_proto_none_of_mem hname,
    hs, Option.none_or, Option.some_or]

/-- Lookup-specific facts projected from the full linked program. -/
structure LinkedProgFacts (prog : Prog) (bt : BlockId) : Prop where
  tags : prog.tags = (progOfTUs Libpsl.allFiles).tags
  fns : ∀ name, name ∈ lookupFunctionNames →
    prog.fns name = (progOfTUs Libpsl.lookupFiles).fns name
  protos : ∀ name, name ∈ lookupFunctionNames →
    prog.fnProtos name = (progOfTUs Libpsl.lookupFiles).fnProtos name
  table : prog.globalEnv.lookup "multibyte_length_table" = some (bt, tblTy)
  errno : ∃ eb, prog.globalEnv.lookup "errno" = some (eb, .int .i32)

/-- Except for the function-local-static fact, `initProg allFiles` establishes the generalized
lookup facts directly. The proof only inspects the table declaration and leaves the DAFSA globals
as an opaque suffix. -/
theorem linkedProgFacts_of_init {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    ∃ bt, LinkedProgFacts prog bt ∧ TableReady m0 bt := by
  obtain ⟨bt, eb, _blk, htable, herrno, _hblock, _hkind, _hperm, hready⟩ :=
    linked_init_table_env h
  have hp := initProg_progOfTUs h
  refine ⟨bt, ⟨hp.1, ?_, ?_, htable, ⟨eb, herrno⟩⟩, hready⟩
  · intro name hname
    rw [hp.2.1]
    exact linkedLookupFn_lookup_of_mem hname
  · intro name hname
    rw [hp.2.2.1]
    exact linkedLookupProto_lookup_of_mem hname

end Libpsl.Proof
