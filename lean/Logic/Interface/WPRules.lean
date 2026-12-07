import Core.IR
import Core.Contract
import Core.DSL
import Logic.Interface.SepAlg

/-!
# Opaque Program-Logic Interface (`Logic.Interface.WPRules`)

Pillar 1: The hard abstraction barrier between `Semantics/` and `Projects/*/Proof/`.
- This module NEVER imports `Semantics/` or `Spec/`.
- Upper proofs are parameterized over an abstract `L : CProgramLogic`.
- Because `L` is an abstract structure parameter, Lean's type checker physically
  forbids upper proofs from unfolding operational `Step` or `Mem.blocks`.
- Modifying `Semantics/` requires ZERO edits and ZERO recompilation of `Projects/*/Proof/`.
-/

namespace Logic.Interface

open Core

/-- Abstract pure-value projection seen by upper proofs (decoupled from `Semantics.Val`). -/
inductive AbsVal where
  | void
  | bool (b : Bool)
  | int (k : IntKind) (v : Int)
  | ptr (id : Nat) (off : Int)
  | null
  deriving DecidableEq, Repr, Inhabited

/-- Abstract logical state assertion over a separation algebra `H` and local environment. -/
abbrev Assert (H : Type) := (String → Option AbsVal) → IProp H

/-- Opaque Program Logic Interface exported to all upper proofs and VCGen.
Concrete operational semantics satisfies this interface inside `Logic.Soundness`. -/
structure CProgramLogic where
  /-- Opaque heaplet resource type. -/
  Heap : Type
  /-- Separation algebra instance on `Heap`. -/
  sepAlg : SepAlg Heap
  /-- Opaque predicate transformer `wp prog fn retTy s Q R`. -/
  wp : Program → SymRef → CTy → Stmt → Assert Heap → (AbsVal → IProp Heap) → Assert Heap
  /-- Abstract meaning of a DSL `FnContract` holding in `prog`. -/
  ContractHolds : Program → FnContract → Prop
  /-- Structural rule: `skip`. -/
  wp_skip : ∀ prog fn retTy Q R env,
    IProp.entails (Q env) (wp prog fn retTy .skip Q R env)
  /-- Structural rule: sequential composition `s1 ;; s2`. -/
  wp_seq : ∀ prog fn retTy s1 s2 Q R env,
    IProp.entails
      (wp prog fn retTy s1 (wp prog fn retTy s2 Q R) R env)
      (wp prog fn retTy (.seq s1 s2) Q R env)
  /-- Structural rule: consequence (monotonicity of `wp`). -/
  wp_conseq : ∀ prog fn retTy s Q1 Q2 R1 R2 env,
    (∀ e, IProp.entails (Q1 e) (Q2 e)) →
    (∀ v, IProp.entails (R1 v) (R2 v)) →
    IProp.entails
      (wp prog fn retTy s Q1 R1 env)
      (wp prog fn retTy s Q2 R2 env)
  /-- Structural rule: return integer literal (pure, zero UB when in range). -/
  wp_return_int : ∀ prog fn (k : IntKind) (v : Int) Q R env,
    k.inRange v = true →
    IProp.entails
      (R (.int k v))
      (wp prog fn (.int k) (.returnStmt (some (.intLit k v))) Q R env)
  /-- Structural rule: contract satisfaction from body WP when `c.post = .tt`. -/
  contract_of_wp_trivial_post : ∀ prog fn c,
    prog.findFn? c.fnSym = some fn →
    fn.retTy = c.retTy →
    fn.params.length = c.paramTys.length →
    c.post = .tt →
    (∀ env, IProp.entails
      (@IProp.emp Heap sepAlg)
      (wp prog fn.sym fn.retTy fn.body (fun _ => @IProp.emp Heap sepAlg)
        (fun _ => @IProp.emp Heap sepAlg) env)) →
    ContractHolds prog c

/-- All DSL contracts in `tus` hold under the abstract program logic `L`. -/
def AllContractsHold (L : CProgramLogic) (tus : List TranslationUnit) : Prop :=
  let (prog, contracts) := linkTUs tus
  ∀ c ∈ contracts, L.ContractHolds prog c

end Logic.Interface
