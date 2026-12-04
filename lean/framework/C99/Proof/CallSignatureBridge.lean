import C99.Proof.CallSignature

namespace C99.Sem

private theorem unqual_idem : ∀ t : CTy, t.unqual.unqual = t.unqual
  | .const_ t | .typedef _ t => unqual_idem t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .enumTy _ _ | .anonStruct _ | .anonUnion _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

/-- Argument coercions operate on storage types. Matching dispatch parameter types
also match these storage types, including the integer types with distinct C spellings. -/
theorem unqual_of_dispatchParameters {ps qs : List CTy}
    (h : ps.map dispatchParameter = qs.map dispatchParameter) :
    ps.map CTy.unqual = qs.map CTy.unqual := by
  have norm (p : CTy) : (dispatchParameter p).unqual = p.unqual := by
    cases hp : p.unqual <;> simp only [dispatchParameter, hp]
    all_goals first | rfl | exact hp | simpa only [hp] using unqual_idem p | (split <;> rfl)
  simpa only [List.map_map, Function.comp_def, norm] using congrArg (List.map CTy.unqual) h

/-- Transfer a contract's certificate to a callee operand with the same dispatch
parameter types, return type and variadic flag. -/
theorem internalCallCompatible_of_callTypes {site : CTy} {fn : FnDef} {r : CTy}
    {ps qs : List CTy} {v : Bool}
    (siteTy : site.unqual = .fnPtr r ps v)
    (params : ps.map dispatchParameter = qs.map dispatchParameter)
    (compatible : internalCallCompatible (.fnPtr r qs v) fn = true) :
    internalCallCompatible site fn = true := by
  simpa only [internalCallCompatible, siteTy, CTy.unqual, params] using compatible

def internalContractOK (fn : FnDef) : Bool :=
  internalCallCompatible (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic) fn

theorem internalContractOK.compatible {fn : FnDef} {site : CTy} {ps : List CTy}
    (cert : internalContractOK fn = true)
    (shape : site.unqual = .fnPtr fn.retTy ps fn.variadic)
    (params : ps.map dispatchParameter = (fn.params.map (·.ty)).map dispatchParameter) :
    internalCallCompatible site fn = true :=
  internalCallCompatible_of_callTypes shape params cert

theorem internalContractOK.self {fn : FnDef} (cert : internalContractOK fn = true) :
    internalCallCompatible (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic) fn = true := cert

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
