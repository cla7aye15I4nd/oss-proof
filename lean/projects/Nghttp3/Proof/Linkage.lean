import Nghttp3
import C99.Proof.InitNames
import C99.Proof.ReflectLinkage

namespace Nghttp3.Proof.Linkage

open C99 C99.Sem C99.Proof Nghttp3.Lib.Ratelim

set_option maxRecDepth 24000

/-- The inline family emitted by the min/max header in the two translation units. -/
private def minMaxNames : List String :=
  ["max", "min"].flatMap fun op =>
    ["long_long_int", "long_int", "int", "short_int", "signed_char", "char",
     "unsigned_long_long_int", "unsigned_long_int", "unsigned_int", "unsigned_short_int",
     "unsigned_char"].map fun ty => s!"nghttp3_{op}_{ty}"

private def scopedNames (i : Nat) (ns : List String) : Env :=
  ns.map fun name => (name, i, .typedef s!"#{i}#{name}" .void)

abbrev httpScope :=
  scopedNames 20 ("nghttp3_ringbuf_len" :: minMaxNames ++ ["nghttp3_downcase_byte"])

private def aliases : List Env :=
  List.replicate 19 [] ++ [scopedNames 19 minMaxNames, httpScope]

private def scopes := (Nghttp3.contractedFiles.zip aliases).map fun (tu, scope) =>
  (scopeTU tu scope, scope)

private def decls : List (List (String × Linkage × Bool)) :=
  reflect_linkage_decls Nghttp3.contractedFiles

private theorem decls_eq : Nghttp3.contractedFiles.map tuLinkageDecls = decls := rfl

set_option maxHeartbeats 15000000 in
private theorem aliases_eq : fnAliasesFromDecls decls = aliases := by
  rw [fnAliasesFromDecls_scan]
  rfl

private theorem scopes_eq : fnScopes Nghttp3.contractedFiles = some scopes := by
  unfold fnScopes
  rw [tuFnAliases, decls_eq, aliases_eq]
  rfl

abbrev linkedFiles := scopes.map Prod.fst

theorem linkedFiles_eq : linkTUs Nghttp3.contractedFiles = linkedFiles := by
  simp [linkTUs, scopes_eq, linkedFiles]

abbrev baseProg := progOfScopedTUs Nghttp3.contractedFiles (some scopes)

/-- The initialized function retains the aliases of its containing translation unit. -/
abbrev contractFnScope (f : String) := baseProg.fnStatics f

/-- All nghttp3 linkage aliases designate functions, so object binding preserves its scopes. -/
theorem bind_contractFnScope (fn : String) (globals outer : Env) :
    bindTUScope globals outer (contractFnScope fn) = contractFnScope fn ++ outer := by
  apply bindTUScope_functions
  apply fnStatics_of_scopes (P := fun env => functionAliasesOnly env = true) (empty := rfl)
  exact List.all_eq_true.mp (show scopes.all (fun p => functionAliasesOnly p.2) = true from rfl)

theorem baseProg_eq : progOfTUs Nghttp3.contractedFiles = baseProg := by
  unfold progOfTUs
  rw [scopes_eq]

/-- The local inline definition selected in the ratelim translation unit. -/
abbrev ratelimMinName := "#19#nghttp3_min_unsigned_long_int"

abbrev ratelimMinFn := { ratelimTU_fn_nghttp3_min_unsigned_long_int with name := ratelimMinName }

set_option maxHeartbeats 2000000 in
/-- The ordinary function designator in the ratelim translation unit resolves to
its own definition. The ringbuf helper retains a distinct symbol. -/
theorem ratelim_min_linkage :
    let p := progOfTUs Nghttp3.contractedFiles
    (p.fnStatics "nghttp3_ratelim_init").lookup "nghttp3_min_unsigned_long_int" =
        some (19, .typedef ratelimMinName .void) ∧
      p.fns ratelimMinName = some ratelimMinFn ∧
      p.fns "nghttp3_min_unsigned_long_int" = some Lib.Ringbuf.ringbufTU_fn_nghttp3_min_unsigned_long_int := by
  rw [baseProg_eq]
  exact ⟨rfl, rfl, rfl⟩

end Nghttp3.Proof.Linkage
