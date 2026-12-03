import C99.Proof.CallSignature

namespace C99.Sem

/-- For these parameter heads the call signature comparison ignores outer typedefs and
qualifiers. Array qualifiers apply to elements and anonymous aggregates retain their typedef. -/
def qualifierErasureOK : CTy → Bool
  | .array .. | .anonStruct .. | .anonUnion .. | .aligned .. | .atomic .. => false
  | _ => true

private theorem dispatchParameters_eq_unqual {ps : List CTy}
    (ok : (ps.map CTy.unqual).all qualifierErasureOK = true) :
    ps.map dispatchParameter = ps.map CTy.unqual := by
  apply List.map_congr_left
  intro p hp
  have erasable := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  cases h : p.unqual <;> simp_all [dispatchParameter, qualifierErasureOK]

/-- A VC call uses the contract return type and variadic flag verbatim and compares each
fixed parameter after stripping top-level qualifiers. Transfer the contract's signature
check to the operand of that call for parameter types admitting qualifier erasure. -/
theorem internalCallCompatible_of_callTypes {site : CTy} {fn : FnDef} {r : CTy}
    {ps qs : List CTy} {v : Bool}
    (siteTy : site.unqual = .fnPtr r ps v)
    (params : ps.map CTy.unqual = qs.map CTy.unqual)
    (erasable : (qs.map CTy.unqual).all qualifierErasureOK = true)
    (compatible : internalCallCompatible (.fnPtr r qs v) fn = true) :
    internalCallCompatible site fn = true := by
  have siteParams := dispatchParameters_eq_unqual (params ▸ erasable)
  have contractParams := dispatchParameters_eq_unqual erasable
  simpa only [internalCallCompatible, siteTy, CTy.unqual, siteParams, contractParams, params]
    using compatible

/-- The resolved body and its parameter types are the ones exported by VCGen's internal
function contract. Its self-check is independent of the caller, argument values, and memory. -/
def internalContractOK (fn : FnDef) : Bool :=
  let qs := fn.params.map (·.ty)
  (qs.map CTy.unqual).all qualifierErasureOK &&
    internalCallCompatible (.fnPtr fn.retTy qs fn.variadic) fn

/-- Test the definitions in the same order and with the same lookup as the linker. -/
def internalContractsOK (tus : List TU) : Bool :=
  (tus.flatMap TU.items).all (fun
    | .fnDef fn => internalContractOK fn
    | _ => true)

theorem internalContractOK_of_lookup {tus sym fn}
    (checked : internalContractsOK tus = true)
    (found : (progOfTUs tus).fns sym = some fn) : internalContractOK fn = true := by
  let entries := (tus.flatMap TU.items).filterMap (fun
    | .fnDef f => some (f.name, f)
    | _ => none)
  change entries.lookup sym = some fn at found
  obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp found
  have hm : (sym, fn) ∈ entries := by simp [split]
  obtain ⟨item, mem, hit⟩ := List.mem_filterMap.mp hm
  cases item <;> cases hit
  exact List.all_eq_true.mp checked _ mem

end C99.Sem
