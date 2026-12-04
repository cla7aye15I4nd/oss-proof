import VCGen.CallSignature
import Zlib.Proof.Core.ProgLookup

/-! Internal dispatch signatures for the linked archive and its public ABI entry states. -/

namespace Zlib.Proof

open C99 C99.Sem

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- All internal definitions in the translated archive agree with their resolved prototypes. -/
theorem internalPrototypes :
    (Zlib.allFiles.flatMap TU.items).all (fun item => match item with
      | .fnDef fn => internalPrototypeOK Zlib.prog fn.name | _ => true) = true := by decide +kernel

/-- The prototype selected by the initialized archive agrees with its definition. -/
theorem InitLibzProps.compatiblePrototype {prog gEnv m0 os0 sym ret params variadic fn}
    (hlib : InitLibzProps prog gEnv m0 os0)
    (proto : prog.fnProtos sym = some (ret, params, variadic)) (found : prog.fns sym = some fn) :
    Sem.internalCallCompatible (.fnPtr ret params variadic) fn = true := by
  rw [hlib.prog_fns_eq] at found
  obtain ⟨member, name⟩ := Sem.resolvedFunction_mem found
  have linked := List.all_eq_true.mp internalPrototypes _ member
  change Sem.internalPrototypeOK Zlib.prog fn.name = true at linked
  rw [name] at linked
  rw [hlib.prog_fnProtos_eq] at proto
  simpa only [Sem.internalPrototypeOK, Zlib.prog, proto, found, Option.all] using linked

/-- At any dispatch whose expression carries the resolved prototype, an initialized archive
passes the signature check. This covers direct function designators throughout the library. -/
theorem directCall_signatureOK {gb sb strs errno prog env m0 os0 cfg s name ret params variadic
    vals frames ctx caller blocks m os k}
    (init : Zlib.Spec.initLibz gb sb strs errno = some (prog, env, m0, os0))
    (proto : prog.fnProtos name = some (ret, params, variadic))
    (dispatch : stepDet prog cfg s = some (.callFn name (.fnPtr ret params variadic)
      vals frames ctx caller blocks m os k)) : internalCallSignatureOK prog cfg s = true := by
  simp only [internalCallSignatureOK, dispatch]
  cases found : prog.fns name with
  | none => rfl
  | some fn =>
    exact (initLibz_props init).compatiblePrototype proto found

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
private theorem apiPrototypes :
    Zlib.allContracts.all (fun c => internalPrototypeOK Zlib.prog c.fnName) = true := by decide +kernel

/-- The first dispatch of every public contract, after any successful initialization, passes the
runtime signature check for every list of incoming values. -/
theorem apiEntry_signatureOK {gb sb strs errno prog env m0 os0 cfg c m os args s}
    (init : Zlib.Spec.initLibz gb sb strs errno = some (prog, env, m0, os0))
    (member : c ∈ Zlib.allContracts) (entry : C99.Spec.callState prog env m os c.fnName args = some s) :
    internalCallSignatureOK prog cfg s = true := by
  apply signatureOK_callState _ entry
  have links := initLibz_props init
  have linked := List.all_eq_true.mp apiPrototypes c member
  change internalPrototypeOK Zlib.prog c.fnName = true at linked
  simpa only [internalPrototypeOK, links.prog_fns_eq, links.prog_fnProtos_eq, Zlib.prog] using linked

/-- A resolved function matches the declared type of a callback field in the linked archive. -/
def fieldCallOK (tag field sym : String) : Bool :=
  match fieldLayout? Zlib.prog.tags (.structTy tag) field, Zlib.prog.fns sym with
  | some (_, ty), some fn => internalCallCompatible ty fn
  | _, _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
/-- The default allocator pair and every target of the deflate configuration table are compatible
with the declared field through which the library invokes them. -/
theorem callbackFieldSignatures :
    fieldCallOK "z_stream_s" "zalloc" "zcalloc" = true ∧
    fieldCallOK "z_stream_s" "zfree" "zcfree" = true ∧
    (match Zlib.Deflate.deflateTU_global_configuration_table.init? with
     | some (.list rows) => !rows.isEmpty && rows.all (fun row => match row with
       | .list [_, _, _, _, .expr (.var sym)] => fieldCallOK "config_s" "func" sym
       | _ => false)
     | _ => false) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem linkedContractSignatures : internalContractsOK Zlib.allFiles = true := by decide +kernel

/-- A function resolved in an initialized archive has a checked VCGen dispatch signature. -/
theorem InitLibzProps.internalContractOK_of_fns {prog gEnv m0 os0 sym fn}
    (hlib : InitLibzProps prog gEnv m0 os0) (found : prog.fns sym = some fn) :
    Sem.internalContractOK fn = true := by
  rw [hlib.prog_fns_eq] at found
  exact internalContractOK_of_lookup linkedContractSignatures found

/-- Every VCGen contract pinned to its zlib definition satisfies the signature
certificate used by `VCGen.CallContract.signatureOK_of_dispatch`. -/
theorem contractSignatureOK {gb sb strs errno prog gEnv m0 os0 fn}
    (init : Zlib.Spec.initLibz gb sb strs errno = some (prog, gEnv, m0, os0))
    (c : VCGen.CallContract) (found : prog.fns c.sym = some fn)
    (ret : c.retTy = fn.retTy) (params : c.paramTys = fn.params.map (·.ty))
    (variadic : c.variadic = fn.variadic) : c.signatureOK prog = true := by
  simp only [VCGen.CallContract.signatureOK, found, Option.all, ret, params, variadic]
  rw [(initLibz_props init).prog_fns_eq] at found
  exact internalContractOK_of_lookup linkedContractSignatures found

end Zlib.Proof
