import Libpsl.Code.src.«psl.c»
import Libpsl.Proof.External.Contracts
import Libpsl.Proof.InitBuiltin
import Libpsl.External.Runtime
import Libpsl.Safety
import VCGen.AutoCore
import VCGen.Call
import VCGen.LibcSpecs
import SepLogic

/-! The actual public string destructor is verified against the modeled external `free`. -/

namespace Libpsl.Proof.Handles

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Proof.ExtLibc C99.Logic VCGen VCGen.Call Libpsl.Psl

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def freeStringSpecs {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hfree : prog.fns "free" = none) (hc : Libpsl.External.CoreLibcContracts ext) :
    SpecEnv prog cfg ext :=
  SpecEnv.insert (VCGen.freeSpec hfree hc.free) (SpecEnv.empty prog cfg ext)

def apiContractPre (tags : TypeEnv) (view : Libpsl.Contract.ApiView)
    (c : FnContract Libpsl.Contract.ApiView) : Mem → OSState → List Val → Prop :=
  fun m _ args => c.pre tags (fun _ => False) view m args

def apiContractPost (tags : TypeEnv) (view : Libpsl.Contract.ApiView)
    (c : FnContract Libpsl.Contract.ApiView) :
    Mem → OSState → List Val → Val → Mem → OSState → Prop :=
  fun m os args rv m' os' =>
    os' = os ∧ rv = .void ∧
    c.post tags (fun _ => False) view m args rv m' view ∧
    FramePreserved m m' (c.modSet tags (fun _ => False) view m args)

private theorem freePost_to_psl_free_string_post {tags : TypeEnv}
    {view : Libpsl.Contract.ApiView} {m m' : Mem} {os os' : OSState}
    {b : BlockId} {blk : Block}
    (hblk : m.blocks b = some blk) (hheap : blk.kind = .heap)
    (hpost : VCGen.FreePost m os [.ptr b 0] .void m' os') :
    apiContractPost tags view psl_free_string_contract m os [.ptr b 0] .void m' os' := by
  rcases hpost with ⟨_, hos, _, _, hfreed⟩
  have hfreed := hfreed b rfl
  have howned : Libpsl.Contract.ownedStringFreed m m' (.ptr b 0) :=
    Or.inr ⟨b, blk, rfl, hblk, hheap, hfreed.1⟩
  have hpres : FramePreserved m m' (fun x => x = b) :=
    FramePreserved.of_unchanged (fun x hnot => by
      by_cases hxb : x = b
      · subst x
        exact False.elim (hnot rfl)
      · exact hfreed.2 x hxb)
  dsimp [apiContractPost, psl_free_string_contract]
  refine ⟨hos, rfl, ⟨⟨howned, rfl⟩, ?_⟩⟩
  exact FramePreserved.mono
    (a1 := fun x => x = b)
    (a2 := fun x => C99.Spec.writes [.ptr b 0] x)
    (by intro x hx; subst x; simp [C99.Spec.writes, C99.Spec.PtrBlock]) hpres

theorem psl_free_string_body_vcFn {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {view : Libpsl.Contract.ApiView}
    (hfree : prog.fns "free" = none)
    (hlookup : List.lookup "free" (prog.fnStatics "psl_free_string" ++ prog.globalEnv) = none)
    (hproto : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (henum : Sem.enumConst? prog.tags "free" = none)
    (hc : Libpsl.External.CoreLibcContracts ext) :
    vcFn prog cfg (freeStringSpecs hfree hc) pslTU_fn_psl_free_string
      (annotateCStmt {} pslTU_fn_psl_free_string.body)
      (apiContractPre prog.tags view psl_free_string_contract)
      (apiContractPost prog.tags view psl_free_string_contract) := by
  intro m os args htyped hlen hpre
  simp only [pslTU_fn_psl_free_string] at hlen htyped
  cases args with
  | nil => simp at hlen
  | cons str rest =>
    cases rest with
    | cons other rest => simp at hlen
    | nil =>
      dsimp only [apiContractPre, psl_free_string_contract] at hpre
      -- The body VC is discharged below by the explicit `free` call specification.
      dsimp only [pslTU_fn_psl_free_string, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryPost, fnEntryState, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      rcases hpre with hnull | ⟨b, off, blk, hptr, hoff, hblk, hheap⟩
      · subst str
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        simp [apiContractPost, psl_free_string_contract, Libpsl.Contract.ownedStringFreed,
          C99.Spec.FramePreserved.refl]
      · subst off
        subst str
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        vc_unfold
        simp only [hlookup, henum, hproto]
        simp [freeStringSpecs, SpecEnv.insert, VCGen.freeSpec,
          CallSpec.of_ext]
        have hcast : Sem.castVal m (.ptr .void) (.ptr b 0) = some (.ptr b 0) :=
          castVal_ptr_eq rfl b 0
        rw [coerceCallArgs_1 hcast]
        constructor
        · change VCGen.FreePre m os [.ptr b 0]
          unfold VCGen.FreePre
          exact Or.inr ⟨b, rfl, blk, hblk, hheap⟩
        · intro rv m' os' hpost
          have hrv : rv = .void := hpost.1
          subst rv
          exact freePost_to_psl_free_string_post hblk hheap hpost

private theorem initGlobs_lookup_none {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {name : String}
    (hnot : name ∉ items.map (fun item => item.2.name))
    (hbase : env.lookup name = none)
    (hinit : Sem.initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    env'.lookup name = none := by
  induction items generalizing idx ns env env' m m' ns' with
  | nil =>
      simp only [Sem.initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
      obtain ⟨rfl, rfl, rfl⟩ := hinit
      exact hbase
  | cons item rest ih =>
      rcases item with ⟨link, d⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      unfold Sem.initProg.initGlobs at hinit
      simp only [bind, Option.bind] at hinit
      split at hinit
      · exact ih hnot.2 hbase hinit
      · next _ =>
          have hne : d.name ≠ name := fun heq => by
            apply hnot.1
            exact heq.symm
          split at hinit
          · cases hinit
          · next a halloc =>
              rcases a with ⟨bid, ty, m1, ns1⟩
              change Sem.initProg.initGlobs base strBase prog (idx + 1) ns1
                ((d.name, bid, ty) :: env) m1 rest = some (env', m', ns') at hinit
              have hbase' : ((d.name, bid, ty) :: env).lookup name = none := by
                simp [List.lookup_cons, hnot.1, hbase]
              exact ih hnot.2 hbase' hinit

private theorem allFiles_no_free_global :
    "free" ∉ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
  simp [Sem.progOfTUs, Libpsl.allFiles, Libpsl.lookupFiles,
    Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, Libpsl.Psl.pslTU,
    Libpsl.Psl.pslTU_global_kDafsa, Libpsl.Psl.pslTU_global__psl_file_time,
    Libpsl.Psl.pslTU_global__psl_nsuffixes, Libpsl.Psl.pslTU_global__psl_nexceptions,
    Libpsl.Psl.pslTU_global__psl_nwildcards, Libpsl.Psl.pslTU_global__psl_sha1_checksum,
    Libpsl.Psl.pslTU_global__psl_filename, Libpsl.Psl.pslTU_global_builtin_psl,
    Libpsl.Psl.pslTU_global__psl_dist_filename, Libpsl.Psl.pslTU_global_maxint,
    Libpsl.Lookup.lookupTU_global_multibyte_length_table]

private theorem initProg_globalEnv_no_free {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) : prog.globalEnv.lookup "free" = none := by
  unfold Sem.initProg at hinit
  simp only [bind, Option.bind] at hinit
  split at hinit
  · cases hinit
  · next pe _ =>
      rcases pe with ⟨eBid, me⟩
      dsimp only at hinit
      split at hinit
      · cases hinit
      · next pg hglobs =>
          rcases pg with ⟨gEnv1, m1, ns1⟩
          dsimp only at hinit
          split at hinit
          · cases hinit
          · next ps hstatics =>
              rcases ps with ⟨fnStat, m2⟩
              simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hinit
              change gEnv1.lookup "free" = none
              exact initGlobs_lookup_none allFiles_no_free_global (by simp [List.lookup]) hglobs

private theorem psl_free_string_linkage {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hinit : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    prog.fns "free" = none ∧
    List.lookup "free" (prog.fnStatics "psl_free_string" ++ prog.globalEnv) = none ∧
    prog.fnProtos "free" = some (.void, [.ptr .void], false) ∧
    Sem.enumConst? prog.tags "free" = none ∧
    prog.fns "psl_free_string" = some pslTU_fn_psl_free_string ∧
    prog.fnProtos "psl_free_string" = some (pslTU_fn_psl_free_string.retTy,
      pslTU_fn_psl_free_string.params.map (·.ty), false) := by
  have hp := VCGen.Call.initProg_progOfTUs hinit
  have hstat : prog.fnStatics "psl_free_string" = [] :=
    Libpsl.Proof.initialized_static_env_empty hinit
  have hglobal := initProg_globalEnv_no_free hinit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp.2.1]
    simp [Sem.progOfTUs, Libpsl.allFiles, Libpsl.lookupFiles,
      Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, Libpsl.Psl.pslTU,
      Libpsl.Psl.pslTU_fn_vector_alloc, Libpsl.Psl.pslTU_fn_vector_free,
      Libpsl.Psl.pslTU_fn_vector_get, Libpsl.Psl.pslTU_fn_vector_find,
      Libpsl.Psl.pslTU_fn_vector_add, Libpsl.Psl.pslTU_fn_vector_sort,
      Libpsl.Psl.pslTU_fn_suffix_compare, Libpsl.Psl.pslTU_fn_suffix_compare_array,
      Libpsl.Psl.pslTU_fn_suffix_merge_duplicates, Libpsl.Psl.pslTU_fn_suffix_init,
      Libpsl.Psl.pslTU_fn_psl_strdup, Libpsl.Psl.pslTU_fn_encode_digit,
      Libpsl.Psl.pslTU_fn_adapt, Libpsl.Psl.pslTU_fn_punycode_encode,
      Libpsl.Psl.pslTU_fn_utf8_to_utf32, Libpsl.Psl.pslTU_fn_mem_is_ascii,
      Libpsl.Psl.pslTU_fn_domain_to_punycode, Libpsl.Psl.pslTU_fn_isspace_ascii,
      Libpsl.Psl.pslTU_fn_str_is_ascii, Libpsl.Psl.pslTU_fn_psl_idna_open,
      Libpsl.Psl.pslTU_fn_psl_idna_close, Libpsl.Psl.pslTU_fn_psl_idna_toASCII,
      Libpsl.Psl.pslTU_fn_add_punycode_if_needed, Libpsl.Psl.pslTU_fn_lookup_suffix,
      Libpsl.Psl.pslTU_fn_is_public_suffix, Libpsl.Psl.pslTU_fn_psl_is_public_suffix,
      Libpsl.Psl.pslTU_fn_psl_is_public_suffix2, Libpsl.Psl.pslTU_fn_psl_unregistrable_domain,
      Libpsl.Psl.pslTU_fn_psl_registrable_domain, Libpsl.Psl.pslTU_fn_psl_load_file,
      Libpsl.Psl.pslTU_fn_psl_load_fp, Libpsl.Psl.pslTU_fn_psl_free,
      Libpsl.Psl.pslTU_fn_psl_builtin, Libpsl.Psl.pslTU_fn_psl_suffix_count,
      Libpsl.Psl.pslTU_fn_psl_suffix_exception_count, Libpsl.Psl.pslTU_fn_psl_suffix_wildcard_count,
      Libpsl.Psl.pslTU_fn_psl_builtin_file_time, Libpsl.Psl.pslTU_fn_psl_builtin_sha1sum,
      Libpsl.Psl.pslTU_fn_psl_builtin_filename, Libpsl.Psl.pslTU_fn_psl_builtin_outdated,
      Libpsl.Psl.pslTU_fn_psl_dist_filename, Libpsl.Lookup.lookupTU_fn_GetMultibyteLength,
      Libpsl.Psl.pslTU_fn_psl_get_version, Libpsl.Psl.pslTU_fn_psl_check_version_number,
      Libpsl.Psl.pslTU_fn_is_ip4, Libpsl.Psl.pslTU_fn_hexval, Libpsl.Psl.pslTU_fn_is_ip6,
      Libpsl.Psl.pslTU_fn_isip, Libpsl.Psl.pslTU_fn_psl_is_cookie_domain_acceptable,
      Libpsl.Psl.pslTU_fn_psl_free_string, Libpsl.Psl.pslTU_fn_psl_str_to_utf8lower,
      Libpsl.Psl.pslTU_fn_insert_file, Libpsl.Psl.pslTU_fn_psl_latest,
      Libpsl.Psl.pslTU_fn_psl_get_version, Libpsl.Psl.pslTU_fn_psl_check_version_number,
      Libpsl.Psl.pslTU_fn_is_ip4, Libpsl.Psl.pslTU_fn_hexval, Libpsl.Psl.pslTU_fn_is_ip6,
      Libpsl.Psl.pslTU_fn_isip, Libpsl.Psl.pslTU_fn_psl_is_cookie_domain_acceptable,
      Libpsl.Psl.pslTU_fn_psl_free_string, Libpsl.Psl.pslTU_fn_psl_str_to_utf8lower,
      Libpsl.Psl.pslTU_fn_insert_file, Libpsl.Psl.pslTU_fn_psl_latest,
      Libpsl.Lookup.lookupTU_fn_NextPos, Libpsl.Lookup.lookupTU_fn_GetNextOffset,
      Libpsl.Lookup.lookupTU_fn_IsEOL, Libpsl.Lookup.lookupTU_fn_IsMatchUnchecked,
      Libpsl.Lookup.lookupTU_fn_IsMatch, Libpsl.Lookup.lookupTU_fn_IsEndCharMatch,
      Libpsl.Lookup.lookupTU_fn_GetReturnValue, Libpsl.Lookup.lookupTU_fn_LookupStringInFixedSet,
      Libpsl.Lookup.lookupTU_fn_GetUtfMode]
  · rw [hstat]
    simpa using hglobal
  · rw [hp.2.2.1]
    rfl
  · rw [hp.1]
    simp [Sem.progOfTUs, Libpsl.allFiles, Libpsl.lookupFiles,
      Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, Libpsl.Psl.pslTU,
      Sem.enumConst?, Sem.enumConst?.scan, collectTagEnv]
  · rw [hp.2.1]
    rfl
  · rw [hp.2.2.1]
    rfl

/-- The initialized linked source proves the public destructor contract at every
call site meeting its ownership precondition. Its only external assumption is the
`free` field of the explicit runtime contract. -/
theorem free_string_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m₀ : Mem} {os₀ : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m₀, os₀))
    (runtime : Libpsl.External.RuntimeContracts prog Libpsl.Spec.strictPointerConfig ext isOpen)
    (m : Mem) :
    Libpsl.Spec.ApiCallSafeAt prog gEnv ext view m psl_free_string_contract := by
  have hlink := psl_free_string_linkage init
  obtain ⟨hfree, hfreeLookup, hfreeProto, hfreeEnum, hfn, hfnProto⟩ := hlink
  intro os args s0 herr hpre htyped henter
  have hbody := psl_free_string_body_vcFn (cfg := Libpsl.Spec.strictPointerConfig)
    (view := view) hfree hfreeLookup hfreeProto hfreeEnum runtime.coreLibc
  have hptys : psl_free_string_contract.paramTys = pslTU_fn_psl_free_string.params.map (·.ty) := rfl
  have hsc : ∀ p ∈ pslTU_fn_psl_free_string.params, isScalarPlaceTy p.ty = true := by
    simp [pslTU_fn_psl_free_string, isScalarPlaceTy, CTy.unqual]
  have hlen : args.length = pslTU_fn_psl_free_string.params.length := by
    calc
      args.length = psl_free_string_contract.paramTys.length := htyped.1
      _ = pslTU_fn_psl_free_string.params.length := by rw [hptys, List.length_map]
  have hvt : ∀ pv ∈ pslTU_fn_psl_free_string.params.zip args,
      ValScalarTyped pv.1.ty pv.2 :=
    paramsScalarTyped_of_valHasCTy hsc (by rw [← hptys]; exact htyped.2)
  have hcall : WPTerm prog Libpsl.Spec.strictPointerConfig ext
      (apiContractPost prog.tags view psl_free_string_contract m os args) s0 := by
    apply WPTerm.callState_of_vcFn (fn := pslTU_fn_psl_free_string) hfn hfnProto rfl
      (erase_annotateCStmt {} _) hsc _ _ hbody hlen hvt _ henter
    · exact Or.inl ⟨rfl, fun _ _ _ _ _ _ hp => hp.2.1⟩
    · intro mA osA argsA rv m1 m2 osB hnext hblocks hp
      rcases hp with ⟨hos, hrv, hcontract, hframe⟩
      have hcontract' : psl_free_string_contract.post prog.tags (fun _ => False)
          view mA argsA rv m2 view := by
        cases argsA with
        | nil => simp [psl_free_string_contract] at hcontract
        | cons str rest =>
          cases rest with
          | cons _ _ => simp [psl_free_string_contract] at hcontract
          | nil =>
            by_cases hrv' : rv = .void
            · subst rv
              change Libpsl.Contract.ownedStringFreed mA m1 str ∧ view = view at hcontract
              change Libpsl.Contract.ownedStringFreed mA m2 str ∧ view = view
              rcases hcontract with ⟨howned, hview⟩
              rcases howned with hnull | ⟨b, blk, hp, hb, hk, hfreed⟩
              · exact ⟨Or.inl hnull, hview⟩
              · exact ⟨Or.inr ⟨b, blk, hp, hb, hk, by rw [hblocks b]; exact hfreed⟩, hview⟩
            · exact False.elim (hrv' hrv)
      change osB = osA ∧ rv = .void ∧
        psl_free_string_contract.post prog.tags (fun _ => False) view mA argsA rv m2 view ∧
        FramePreserved mA m2
          (psl_free_string_contract.modSet prog.tags (fun _ => False) view mA argsA)
      exact ⟨hos, hrv, hcontract', FramePreserved.of_blocks_eq hblocks hframe⟩
    · change apiContractPre prog.tags view psl_free_string_contract m os args
      simpa [apiContractPre] using hpre
  refine ⟨hcall.safe, ?_⟩
  intro rv m' os' hrun
  have hpost := hcall.post hrun
  rcases hpost with ⟨hos, hrv, hcontract, hframe⟩
  refine ⟨?_, hcontract, hframe⟩
  exact (congrArg OSState.errnoBlk hos).trans herr

end Libpsl.Proof.Handles
