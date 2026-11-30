import Zlib.Proof.Gzread.Load.VC3

/-! # `gz_load` loop annotation (`Zlib.Proof.GzreadLoadVC4`)

Loop measure `gzLoadMeas` (`len - *have`) and invariant `gzLoadInv` (parametric in a memory
relation `I` from the loop-entry state to the current state), with evaluation / injectivity
helpers. The loop VC itself (`doWhileLoop` rule composing `gzLoad_body_read`, `gzLoad_body_tail`
and `gzLoad_cond`) is not done yet. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Loop measure `len - *have`. -/
def gzLoadMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "len", s.regs.lookup "have" with
  | some (.int .u32 l, _), some (.ptr hb hoff, _) =>
    match Sem.readVal tags s.mem hb hoff (.int .u32) with
    | some (.int .u32 hv) => l.toNat - hv.toNat
    | _ => 0
  | _, _ => 0

/-- Loop invariant from a relation `I m3 os3 mc osc hv`. -/
def gzLoadInv (tags : TypeEnv) (strict : Bool) (I : Mem → OSState → Mem → OSState → BitVec 32 → Prop) :
    SymState → Nat → SymState → Prop := fun s0 n s1 =>
  ∃ (gz bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) (gv rv : Val) (hv : BitVec 32),
    s0.regs = gzLoadRegs1 gz (.ptr bb (Int64.ofNat bo)) len hb hoff ∧
    s1 = SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff gv rv) [] s1.mem s1.os ∧
    Sem.readVal tags s1.mem hb hoff (.int .u32) = some (.int .u32 hv) ∧ hv.toNat ≤ len.toNat ∧
    I s0.mem s0.os s1.mem s1.os hv ∧ (strict = true → len.toNat - hv.toNat ≤ n)

theorem gzLoadMeas_eq {tags : TypeEnv} {gz bb : BlockId} {bo : Nat} {len hv : BitVec 32} {hb : BlockId}
    {hoff : Int64} {gv rv : Val} {mc : Mem} {osc : OSState}
    (hrd : Sem.readVal tags mc hb hoff (.int .u32) = some (.int .u32 hv)) :
    gzLoadMeas tags (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff gv rv) [] mc osc) =
      len.toNat - hv.toNat := by
  unfold gzLoadMeas
  simp only [RegEnv.lookup, String.reduceBEq, ite_bool_false, ↓reduceIte]
  rw [hrd]
  first | rfl | (dsimp only) | simp

theorem gzLoadMeas_eq1 {tags : TypeEnv} {gz bb : BlockId} {bo : Nat} {len hv : BitVec 32} {hb : BlockId}
    {hoff : Int64} {mc : Mem} {osc : OSState}
    (hrd : Sem.readVal tags mc hb hoff (.int .u32) = some (.int .u32 hv)) :
    gzLoadMeas tags (SymState.mk (gzLoadRegs1 gz (.ptr bb (Int64.ofNat bo)) len hb hoff) [] mc osc) =
      len.toNat - hv.toNat := by
  unfold gzLoadMeas
  simp only [RegEnv.lookup, String.reduceBEq, ite_bool_false, ↓reduceIte]
  rw [hrd]
  first | rfl | (dsimp only) | simp

theorem gzLoadRegs1_inj {gz bb gz' bb' : BlockId} {bo bo' : Nat} {len len' : BitVec 32} {hb hb' : BlockId}
    {hoff hoff' : Int64}
    (h : gzLoadRegs1 gz (.ptr bb (Int64.ofNat bo)) len hb hoff = gzLoadRegs1 gz' (.ptr bb' (Int64.ofNat bo')) len' hb' hoff') :
    gz = gz' ∧ bb = bb' ∧ Int64.ofNat bo = Int64.ofNat bo' ∧ len = len' ∧ hb = hb' ∧ hoff = hoff' := by
  simp only [gzLoadRegs1, gzLoadRegs0, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq,
    true_and, and_true] at h
  obtain ⟨⟨rfl, rfl⟩, hl, ⟨rfl, hbo⟩, rfl⟩ := h
  exact ⟨rfl, rfl, hbo, by cases hl; rfl, rfl, rfl⟩

end Zlib.Proof
