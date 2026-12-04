import Libpsl
import C99.Proof.GlobalBindings
import C99.Proof.InitNames
import C99.Proof.ReflectLinkage
import VCGen.Call

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Proof

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem allFiles_noFunctionAliases : fnScopes Libpsl.allFiles = none := rfl

private theorem psl_builtin_global_name :
    "builtin_psl" ∈ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
  simp only [progOfTUs, allFiles_noFunctionAliases]
  decide

/-- Function and prototype lookups use the verified empty scope table of the libpsl archive. -/
theorem initialized_program_tables {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {env : Env} {m : Mem} {os : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, env, m, os)) :
    p.tags = (progOfTUs Libpsl.allFiles).tags ∧
    p.fns = (progOfScopedTUs Libpsl.allFiles none).fns ∧
    p.fnProtos = (progOfScopedTUs Libpsl.allFiles none).fnProtos ∧ p.globalEnv = env := by
  obtain ⟨htags, hfns, hprotos, henv⟩ := VCGen.Call.initProg_progOfTUs init
  rw [progOfTUs, allFiles_noFunctionAliases] at hfns hprotos
  exact ⟨htags, hfns, hprotos, henv⟩

/-- The linked archive has no synthetic function-pointer bindings, for any global type. -/
theorem initialized_bindingFn_none {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {env : Env} {m : Mem} {os : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, env, m, os)) (ty : CTy) :
    bindingFn? p.fnProtos ty = none := by
  rw [(VCGen.Call.initProg_progOfTUs init).2.2.1]
  apply bindingFn_none_of_prototypes
  simp only [allFiles_noFunctionAliases, startsWith_linkageMarker]
  rfl

private def allFnDefs : List FnDef :=
  (Libpsl.allFiles.flatMap (·.items)).filterMap fun
    | .fnDef f => some f
    | _ => none

theorem allFiles_noStatics :
    ∀ f ∈ allFnDefs, collectFnStatics f.body = [] := by
  have hall : allFnDefs.all (fun f => (collectFnStatics f.body).isEmpty) = true := by
    simp [allFnDefs, Libpsl.allFiles, Libpsl.lookupFiles, collectFnStatics,
      Libpsl.Psl.pslTU, Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU,
      Libpsl.Psl.pslTU_global_builtin_psl, Libpsl.Psl.pslTU_fn_psl_builtin,
      Libpsl.Psl.pslTU_fn_vector_alloc,
      Libpsl.Psl.pslTU_fn_vector_free,
      Libpsl.Psl.pslTU_fn_vector_get,
      Libpsl.Psl.pslTU_fn_vector_find,
      Libpsl.Psl.pslTU_fn_vector_add,
      Libpsl.Psl.pslTU_fn_vector_sort,
      Libpsl.Psl.pslTU_fn_suffix_compare,
      Libpsl.Psl.pslTU_fn_suffix_compare_array,
      Libpsl.Psl.pslTU_fn_suffix_merge_duplicates,
      Libpsl.Psl.pslTU_fn_suffix_init,
      Libpsl.Psl.pslTU_fn_psl_strdup,
      Libpsl.Psl.pslTU_fn_encode_digit,
      Libpsl.Psl.pslTU_fn_adapt,
      Libpsl.Psl.pslTU_fn_punycode_encode,
      Libpsl.Psl.pslTU_fn_utf8_to_utf32,
      Libpsl.Psl.pslTU_fn_mem_is_ascii,
      Libpsl.Psl.pslTU_fn_domain_to_punycode,
      Libpsl.Psl.pslTU_fn_isspace_ascii,
      Libpsl.Psl.pslTU_fn_str_is_ascii,
      Libpsl.Psl.pslTU_fn_psl_idna_open,
      Libpsl.Psl.pslTU_fn_psl_idna_close,
      Libpsl.Psl.pslTU_fn_psl_idna_toASCII,
      Libpsl.Psl.pslTU_fn_add_punycode_if_needed,
      Libpsl.Psl.pslTU_fn_lookup_suffix,
      Libpsl.Psl.pslTU_fn_is_public_suffix,
      Libpsl.Psl.pslTU_fn_psl_is_public_suffix,
      Libpsl.Psl.pslTU_fn_psl_is_public_suffix2,
      Libpsl.Psl.pslTU_fn_psl_unregistrable_domain,
      Libpsl.Psl.pslTU_fn_psl_registrable_domain,
      Libpsl.Psl.pslTU_fn_psl_load_file,
      Libpsl.Psl.pslTU_fn_psl_load_fp,
      Libpsl.Psl.pslTU_fn_psl_suffix_count,
      Libpsl.Psl.pslTU_fn_psl_suffix_exception_count,
      Libpsl.Psl.pslTU_fn_psl_suffix_wildcard_count,
      Libpsl.Psl.pslTU_fn_psl_builtin_file_time,
      Libpsl.Psl.pslTU_fn_psl_builtin_sha1sum,
      Libpsl.Psl.pslTU_fn_psl_builtin_filename,
      Libpsl.Psl.pslTU_fn_psl_builtin_outdated,
      Libpsl.Psl.pslTU_fn_psl_dist_filename,
      Libpsl.Psl.pslTU_fn_psl_get_version,
      Libpsl.Psl.pslTU_fn_psl_check_version_number,
      Libpsl.Psl.pslTU_fn_is_ip4,
      Libpsl.Psl.pslTU_fn_hexval,
      Libpsl.Psl.pslTU_fn_is_ip6,
      Libpsl.Psl.pslTU_fn_isip,
      Libpsl.Psl.pslTU_fn_psl_is_cookie_domain_acceptable,
      Libpsl.Psl.pslTU_fn_psl_free_string,
      Libpsl.Psl.pslTU_fn_psl_str_to_utf8lower,
      Libpsl.Psl.pslTU_fn_insert_file,
      Libpsl.Psl.pslTU_fn_psl_latest,
      Libpsl.Psl.pslTU_fn_psl_free,
      Libpsl.Lookup.lookupTU_fn_LookupStringInFixedSet,
      Libpsl.Lookup.lookupTU_fn_GetMultibyteLength, Libpsl.Lookup.lookupTU_fn_NextPos,
      Libpsl.Lookup.lookupTU_fn_GetNextOffset, Libpsl.Lookup.lookupTU_fn_IsEOL,
      Libpsl.Lookup.lookupTU_fn_IsMatchUnchecked, Libpsl.Lookup.lookupTU_fn_IsMatch,
      Libpsl.Lookup.lookupTU_fn_IsEndCharMatch, Libpsl.Lookup.lookupTU_fn_GetReturnValue,
      Libpsl.Lookup.lookupTU_fn_GetUtfMode]
  intro f hf
  exact List.isEmpty_iff.mp (List.all_eq_true.mp hall f hf)

theorem initialized_static_env_empty {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {name : String}
    (hinit : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (p, gEnv, m0, os0)) : p.fnStatics name = [] := by
  unfold initProg at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit
  · cases hinit
  · next pe _ =>
      rcases pe with ⟨eBid, me⟩
      dsimp only at hinit
      split at hinit
      · cases hinit
      · next pg _ =>
          rcases pg with ⟨gEnv1, m1, ns1⟩
          dsimp only at hinit
          split at hinit
          · cases hinit
          · next ps hstatics =>
              rcases ps with ⟨fnStat, m2⟩
              simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hinit
              change (fnStat.lookup name).getD [] ++ bindTUScope _ [] ((progOfTUs Libpsl.allFiles).fnStatics name) = []
              rw [initialFnStatics_of_noFunctionAliases allFiles_noFunctionAliases, bindTUScope, List.append_nil]
              exact initStatics_lookup_getD_nil (collectFnStatics_linkTUs_of_all allFiles_noStatics) (by
                intro entry hmem hname
                cases hmem) hstatics

/-- The real linked program binds the source global used by `psl_builtin`. -/
theorem initBuiltin_global_binding {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (p, gEnv, m0, os0)) :
    ∃ b ty, (p.fnStatics "psl_builtin" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty) := by
  have hsome := initProg_global_lookup_isSome_of_mem psl_builtin_global_name hinit
  obtain ⟨entry, hlookup⟩ := Option.isSome_iff_exists.mp hsome
  rcases entry with ⟨b, ty⟩
  have hstatic := initialized_static_env_empty (name := "psl_builtin") hinit
  have hglobal := (VCGen.Call.initProg_progOfTUs hinit).2.2.2
  refine ⟨b, ty, ?_⟩
  rw [hstatic, List.nil_append, hglobal]
  exact hlookup

/-- `psl_free` sees the same initialized `builtin_psl` binding. -/
theorem initFree_global_binding {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (p, gEnv, m0, os0)) :
    ∃ b ty, (p.fnStatics "psl_free" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty) := by
  have hsome := initProg_global_lookup_isSome_of_mem psl_builtin_global_name hinit
  obtain ⟨entry, hlookup⟩ := Option.isSome_iff_exists.mp hsome
  rcases entry with ⟨b, ty⟩
  have hstatic := initialized_static_env_empty (name := "psl_free") hinit
  have hglobal := (VCGen.Call.initProg_progOfTUs hinit).2.2.2
  refine ⟨b, ty, ?_⟩
  rw [hstatic, List.nil_append, hglobal]
  exact hlookup

/-- Both built-in lifecycle functions resolve to the same linked global block/type. -/
theorem initBuiltin_free_same_binding {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (p, gEnv, m0, os0)) :
    ∃ b ty,
      (p.fnStatics "psl_builtin" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty) ∧
      (p.fnStatics "psl_free" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty) := by
  have hsome := initProg_global_lookup_isSome_of_mem psl_builtin_global_name hinit
  obtain ⟨entry, hlookup⟩ := Option.isSome_iff_exists.mp hsome
  rcases entry with ⟨b, ty⟩
  have hstaticBuiltin := initialized_static_env_empty (name := "psl_builtin") hinit
  have hstaticFree := initialized_static_env_empty (name := "psl_free") hinit
  have hglobal := (VCGen.Call.initProg_progOfTUs hinit).2.2.2
  have hb : (p.fnStatics "psl_builtin" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty) := by
    rw [hstaticBuiltin, List.nil_append, hglobal]
    exact hlookup
  have hf : (p.fnStatics "psl_free" ++ p.globalEnv).lookup "builtin_psl" = some (b, ty) := by
    rw [hstaticFree, List.nil_append, hglobal]
    exact hlookup
  exact ⟨b, ty, hb, hf⟩

/-- The linked translation unit retains the actual definition and prototype. -/
theorem initBuiltin_definition_and_prototype {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {p : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (p, gEnv, m0, os0)) :
    p.fns "psl_builtin" = some Libpsl.Psl.pslTU_fn_psl_builtin ∧
    p.fnProtos "psl_builtin" = some (Libpsl.Psl.pslTU_fn_psl_builtin.retTy,
      Libpsl.Psl.pslTU_fn_psl_builtin.params.map (·.ty), false) := by
  have h := VCGen.Call.initProg_progOfTUs hinit
  constructor
  · rw [h.2.1]
    rfl
  · rw [h.2.2.1]
    rfl

end Libpsl.Proof
