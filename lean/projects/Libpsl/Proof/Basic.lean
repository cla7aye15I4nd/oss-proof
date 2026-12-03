import VCGen.Call
import VCGen.AutoCore
import Libpsl.Safety

/-!
# Contract-Level Glue for the libpsl Proof (`Libpsl.Proof.Basic`)

- `vcPre` / `vcPost`: the VC pre/postcondition of a contract (postcondition plus frame).
- `contractSafe_of_vcFn`: a discharged `vcFn` VC for the function body proves `ContractSafe`.
- `libpsl_fns` / `libpsl_fnProtos`: function and prototype lookups in the initialised program.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec

/-- VC precondition: the contract's `requires` (no owned blocks, view `()`). -/
def vcPre (tags : TypeEnv) (c : FnContract Unit) : Mem → OSState → List Val → Prop :=
  fun m _ args => c.pre tags (fun _ => False) () m args

/-- VC postcondition: the contract's `ensures` and the frame of its `modifies` set. -/
def vcPost (tags : TypeEnv) (c : FnContract Unit) :
    Mem → OSState → List Val → Val → Mem → OSState → Prop :=
  fun m _ args rv m' _ =>
    c.post tags (fun _ => False) () m args rv m' () ∧
    FramePreserved m m' (c.modSet tags (fun _ => False) () m args)

/-- The VC environment: a function that calls no other function. -/
abbrev noSpecs (prog : Prog) (ext : ExtHandler := libcExt) : SpecEnv prog strictPointerConfig ext :=
  SpecEnv.empty prog strictPointerConfig ext

theorem contractSafe_of_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {c : FnContract Unit} {fn : FnDef}
    {annBody : AnnStmt}
    (hname : fn.name = c.fnName)
    (hfn : prog.fns fn.name = some fn)
    (hproto : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : c.paramTys = fn.params.map (·.ty))
    (hnonva : fn.variadic = false)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ok : (fn.retTy = .void ∧ ∀ m args rv m',
        c.post prog.tags (fun _ => False) () m args rv m' () → rv = .void) ∨
      (fn.retTy.isVoid = false ∧ ∀ m args rv m',
        c.post prog.tags (fun _ => False) () m args rv m' () → ValScalarTyped fn.retTy rv))
    (hpost_blocks : ∀ m args rv m1 m2, (∀ b, m2.blocks b = m1.blocks b) →
      c.post prog.tags (fun _ => False) () m args rv m1 () →
      c.post prog.tags (fun _ => False) () m args rv m2 ())
    (hvc : vcFn prog strictPointerConfig (noSpecs (ext := libcExt) prog) fn annBody
      (vcPre prog.tags c) (vcPost prog.tags c))
    (signature : internalContractOK fn = true := by rfl) :
    ContractSafe prog gEnv m0 c := by
  intro m _ os args s0 hpre hawt hcs
  have hlen : args.length = fn.params.length := by rw [hawt.1, hptys, List.length_map]
  have hvt := paramsScalarTyped_of_valHasCTy hsc (by rw [← hptys]; exact hawt.2)
  rw [← hname] at hcs
  have hret' : (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1',
        vcPost prog.tags c m0' os0' args' rv m1' os1' → rv = .void) ∨
      (fn.retTy.isVoid = false ∧ ∀ m0' os0' args' rv m1' os1',
        vcPost prog.tags c m0' os0' args' rv m1' os1' → ValScalarTyped fn.retTy rv) := by
    rcases hret_ok with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, fun _ _ _ _ _ _ hp => h2 _ _ _ _ hp.1⟩
    · exact Or.inr ⟨h1, fun _ _ _ _ _ _ hp => h2 _ _ _ _ hp.1⟩
  have hw := WPTerm.callState_of_vcFn hfn hproto hnonva herase hsc hret'
    (fun _ _ _ _ _ _ _ _ hblks hp => ⟨hpost_blocks _ _ _ _ _ hblks hp.1, hp.2.of_blocks_eq hblks⟩)
    hvc hlen hvt hpre hcs signature
  exact ⟨hw.safe, hw.terminatesSafely, fun _ _ _ hstar => hw.post hstar⟩

/-! ## The Initialised Program -/

section Init

variable {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
  {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}

theorem libpsl_fns
    (h : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    (sym : String) : prog.fns sym = (progOfTUs Libpsl.lookupFiles).fns sym := by
  rw [(initProg_progOfTUs h).2.1]

theorem libpsl_fnProtos
    (h : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    (sym : String) : prog.fnProtos sym = (progOfTUs Libpsl.lookupFiles).fnProtos sym := by
  rw [(initProg_progOfTUs h).2.2.1]

end Init

end Libpsl.Proof
