import SepLogic.PCM.WP

/-!
# Code Segments of a Function Body (`SepLogic.PCM.Segment`)

A function body too large to verify in one symbolic execution is verified in pieces. This
module is the logic of a piece:

- `SegValid`: a *segment* is a statement `s` followed by the statements `ss`, somewhere inside
  a block. Its triple says: from `P`, running the segment with any later statements `rest`,
  any outer continuation `k`, any frame `F` and any outer postcondition `Φ`, execution is safe
  and leaves the segment either at its end with `Q b`, or at one of the abnormal exits listed
  by `X` (a `break`, `continue` or `return` that leaves the segment).
- `SegValid.cut`: the framed use of a segment inside a larger proof. What the segment does not
  own is kept in `R` and handed back at every exit.
- `SegValid.frame`, `SegValid.conseq`, `SegValid.append`: a segment keeps what it is not
  given, its triple can be weakened, and two adjacent segments are one segment.
- `WP.of_stepDet_eq` and the `WP.*_stmts` / `WP.*_blockEnd` lemmas: a `break`, `continue` or
  `return` reached under pending statements or inside nested blocks is moved to the
  continuation the segment was entered with, where the abnormal-exit hypothesis applies.

A segment whose proof is missing is an ordinary hypothesis `SegValid …` of the function's
theorem: the function is then proved *relative to* that segment, with no `sorry` and no axiom.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic

section Segment
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-! ## 1. States with the same deterministic step -/

/-- The small-step relation only looks at `stepDet`: a running state steps wherever another
running state with the same `stepDet` result steps. -/
theorem Step.of_stepDet_eq {c1 c2 : Control} {e1 e2 : Env} {b1 b2 : List BlockId}
    {m1 m2 : Mem} {o1 o2 : OSState} {k1 k2 : Cont} {s' : RunState}
    (heq : stepDet prog cfg (.running c1 e1 b1 m1 o1 k1) =
      stepDet prog cfg (.running c2 e2 b2 m2 o2 k2))
    (hs : Step prog cfg ext (.running c1 e1 b1 m1 o1 k1) s') :
    Step prog cfg ext (.running c2 e2 b2 m2 o2 k2) s' := by
  cases hs with
  | det h => exact .det (heq ▸ h)
  | det_ub h => exact .det_ub (heq ▸ h)
  | readUndefInt hd v => exact .readUndefInt (heq ▸ hd) v
  | strLit hd hsz halloc => exact .strLit (heq ▸ hd) hsz halloc
  | localDecl hd hsz hal hba halloc hwr => exact .localDecl (heq ▸ hd) hsz hal hba halloc hwr
  | localDecl_ub hd hbad => exact .localDecl_ub (heq ▸ hd) hbad
  | call_internal hd hfn hcoerce hpush => exact .call_internal (heq ▸ hd) hfn hcoerce hpush
  | call_internal_ub hd hfn hbad => exact .call_internal_ub (heq ▸ hd) hfn hbad
  | call_ext hd hnfn hsig hcoerce hext => exact .call_ext (heq ▸ hd) hnfn hsig hcoerce hext
  | call_ext_ub hd hnfn hbad => exact .call_ext_ub (heq ▸ hd) hnfn hbad

/-- **Re-anchoring.** Two running states with the same `stepDet` result satisfy the same `WP`
at the same index. This is what lets a `break`, `continue` or `return` be reasoned about at a
different, equivalent continuation. -/
theorem WP.of_stepDet_eq {n : Nat} {c1 c2 : Control} {e1 e2 : Env} {b1 b2 : List BlockId}
    {m1 m2 : Mem} {o1 o2 : OSState} {k1 k2 : Cont} {Φ : Val → Mem → OSState → Prop}
    (heq : stepDet prog cfg (.running c1 e1 b1 m1 o1 k1) =
      stepDet prog cfg (.running c2 e2 b2 m2 o2 k2))
    (hw : WP prog cfg ext n (.running c2 e2 b2 m2 o2 k2) Φ) :
    WP prog cfg ext n (.running c1 e1 b1 m1 o1 k1) Φ := by
  cases n with
  | zero => exact ⟨Bool.false_ne_true, fun _ _ _ h => nomatch h⟩
  | succ n =>
    exact ⟨Bool.false_ne_true, (fun _ _ _ h => nomatch h),
      fun s' hs => hw.2.2 s' (Step.of_stepDet_eq heq hs)⟩

/-! ## 2. Abnormal exits under pending statements and nested blocks -/

/-- Two `return` states that differ only in pending statements take the same step. -/
local macro "seg_step_eq" : tactic => `(tactic| first
  | rfl
  | (unfold stepDet; simp only [unwindReturn, Cont.topRetTy]; done)
  | (unfold stepDet; simp only [unwindReturn, Cont.topRetTy]; rfl))

/-- `break` ignores the statements still pending in the current list. -/
theorem WP.break_stmts {n : Nat} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {ss : List CStmt} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hw : WP prog cfg ext n (.running (.stmt .breakStmt) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt .breakStmt) env blks m os (.stmts ss k)) Φ :=
  WP.of_stepDet_eq (by rfl) hw

/-- `break` out of a nested block frees the block's locals and restores its environment. -/
theorem WP.break_blockEnd {n : Nat} {env env' : Env} {blks blks' : List BlockId} {m : Mem}
    {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hw : WP prog cfg ext n (.running (.stmt .breakStmt) env blks (m.freeStack blks') os k) Φ) :
    WP prog cfg ext n (.running (.stmt .breakStmt) env' blks' m os (.blockEnd env blks k)) Φ :=
  WP.of_stepDet_eq (by rfl) hw

/-- `continue` ignores the statements still pending in the current list. -/
theorem WP.continue_stmts {n : Nat} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {ss : List CStmt} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hw : WP prog cfg ext n (.running (.stmt .continueStmt) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt .continueStmt) env blks m os (.stmts ss k)) Φ :=
  WP.of_stepDet_eq (by rfl) hw

/-- `continue` out of a nested block frees the block's locals and restores its environment. -/
theorem WP.continue_blockEnd {n : Nat} {env env' : Env} {blks blks' : List BlockId} {m : Mem}
    {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hw : WP prog cfg ext n (.running (.stmt .continueStmt) env blks (m.freeStack blks') os k) Φ) :
    WP prog cfg ext n (.running (.stmt .continueStmt) env' blks' m os (.blockEnd env blks k)) Φ :=
  WP.of_stepDet_eq (by rfl) hw

/-- `return;` ignores the statements still pending in the current list. -/
theorem WP.returnVoid_stmts {n : Nat} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {ss : List CStmt} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hw : WP prog cfg ext n (.running (.stmt (.returnStmt none)) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.returnStmt none)) env blks m os (.stmts ss k)) Φ :=
  WP.of_stepDet_eq (by rfl) hw

/-- A value already computed for `return e;` ignores the statements still pending in the
current list. (Across a nested block the value is cast in the memory before the block's locals
are freed, so that case is not an equality of steps and has no such lemma.) -/
theorem WP.returnVal_stmts {n : Nat} {rv : ExprRes} {mods : ModSet} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {ss : List CStmt} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hw : WP prog cfg ext n (.running (.expr (.ret rv []) .returnVal mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret rv []) .returnVal mods) env blks m os (.stmts ss k)) Φ := by
  cases rv <;> exact WP.of_stepDet_eq (by seg_step_eq) hw

/-- The end of a statement list is the end of the enclosing statement. -/
theorem WP.nop_stmts_nil {n : Nat} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hw : WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt .nop) env blks m os (.stmts [] k)) Φ :=
  WP.of_det rfl hw

/-- Finishing one statement of a list starts the next one. -/
theorem WP.nop_stmts_cons {n : Nat} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {s : CStmt} {ss : List CStmt} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hw : WP prog cfg ext n (.running (.stmt s) env blks m os (.stmts ss k)) Φ) :
    WP prog cfg ext n (.running (.stmt .nop) env blks m os (.stmts (s :: ss) k)) Φ :=
  WP.of_det rfl hw

/-- The controls a segment may be left through other than by reaching its end: `break;`,
`continue;`, `return;`, and `return e;` once `e` has been evaluated. None of them looks at the
statements still pending in the current list. -/
inductive SegExitCtl : Control → Prop where
  | brk : SegExitCtl (.stmt .breakStmt)
  | cont : SegExitCtl (.stmt .continueStmt)
  | retVoid : SegExitCtl (.stmt (.returnStmt none))
  | retVal (rv : ExprRes) (mods : ModSet) : SegExitCtl (.expr (.ret rv []) .returnVal mods)

/-- An abnormal exit does not depend on which statements are still pending. -/
theorem WP.exit_stmts_swap {n : Nat} {c : Control} {env : Env} {blks : List BlockId} {m : Mem}
    {os : OSState} {ss ss' : List CStmt} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hc : SegExitCtl c)
    (hw : WP prog cfg ext n (.running c env blks m os (.stmts ss k)) Φ) :
    WP prog cfg ext n (.running c env blks m os (.stmts ss' k)) Φ := by
  cases hc with
  | brk | cont | retVoid => exact WP.of_stepDet_eq (by rfl) hw
  | retVal rv mods => cases rv <;> exact WP.of_stepDet_eq (by seg_step_eq) hw

/-! ## 3. Segment triples -/

/-- **Segment triple.** The statements `s :: ss` of some block, run in environment `env`.

For every index, stack-block list, later statements `rest`, outer continuation `k`, frame `F`
and outer postcondition `Φ`: if the memory satisfies `P`, the code after the segment is safe
from every `Q b`, and every abnormal exit `X c Qx` (control `c`, reached with the segment's own
continuation `.stmts rest k` still in place) is safe from `Qx`, then running the segment is
safe.

Nothing here mentions the function the segment came from: the triple can be proved on its own
file, reused wherever the same statements occur, or assumed. -/
def SegValid (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (env : Env)
    (s : CStmt) (ss : List CStmt) {β : Type} (P : PProp) (Q : β → PProp)
    (X : Control → PProp → Prop) : Prop :=
  ∀ (n : Nat) (blks : List BlockId) (m : Mem) (os : OSState) (rest : List CStmt) (k : Cont)
    (F : Heaplet) (Φ : Val → Mem → OSState → Prop),
    PCMSt m P F →
    (∀ b m' os', PCMSt m' (Q b) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os' (.stmts rest k)) Φ) →
    (∀ c Qx, X c Qx → ∀ m' os', PCMSt m' Qx F →
      WP prog cfg ext n (.running c env blks m' os' (.stmts rest k)) Φ) →
    WP prog cfg ext n (.running (.stmt s) env blks m os (.stmts (ss ++ rest) k)) Φ

/-- A segment with no abnormal exit. -/
def SegExit.never : Control → PProp → Prop := fun _ _ => False

/-- The abnormal exit `break;`, reached with `Qb`. -/
def SegExit.brk (Qb : PProp) : Control → PProp → Prop :=
  fun c Qx => c = .stmt .breakStmt ∧ Qx = Qb

/-- The abnormal exit `continue;`, reached with `Qc`. -/
def SegExit.cont (Qc : PProp) : Control → PProp → Prop :=
  fun c Qx => c = .stmt .continueStmt ∧ Qx = Qc

/-- The abnormal exit `return;`, reached with `Qr`. -/
def SegExit.retVoid (Qr : PProp) : Control → PProp → Prop :=
  fun c Qx => c = .stmt (.returnStmt Option.none) ∧ Qx = Qr

/-- The abnormal exit `return e;` after `e` has been evaluated to `v : ty`, reached with
`Qr v`. -/
def SegExit.retVal (ty : CTy) (Qr : Val → PProp) : Control → PProp → Prop :=
  fun c Qx => ∃ v, c = .expr (.ret (.rval v ty) []) .returnVal [] ∧ Qx = Qr v

/-- The abnormal exit `return e;` with `e` evaluated to the known value `v : ty`, reached with
`Qr`. -/
def SegExit.ret (v : Val) (ty : CTy) (Qr : PProp) : Control → PProp → Prop :=
  fun c Qx => c = .expr (.ret (.rval v ty) []) .returnVal [] ∧ Qx = Qr

/-- The abnormal exits `X`, each reached with `R` kept aside. -/
def SegExit.frame (X : Control → PProp → Prop) (R : PProp) : Control → PProp → Prop :=
  fun c Qx => ∃ Q0, X c Q0 ∧ Qx = (Q0 ∗ R)

/-- Either of two kinds of abnormal exit. -/
def SegExit.or (X Y : Control → PProp → Prop) : Control → PProp → Prop :=
  fun c Qx => X c Qx ∨ Y c Qx

theorem SegExit.brk_intro {Qb : PProp} : SegExit.brk Qb (.stmt .breakStmt) Qb := ⟨rfl, rfl⟩

theorem SegExit.cont_intro {Qc : PProp} : SegExit.cont Qc (.stmt .continueStmt) Qc := ⟨rfl, rfl⟩

theorem SegExit.retVoid_intro {Qr : PProp} :
    SegExit.retVoid Qr (.stmt (.returnStmt Option.none)) Qr := ⟨rfl, rfl⟩

theorem SegExit.retVal_intro {ty : CTy} {Qr : Val → PProp} (v : Val) :
    SegExit.retVal ty Qr (.expr (.ret (.rval v ty) []) .returnVal []) (Qr v) := ⟨v, rfl, rfl⟩

theorem SegExit.ret_intro {v : Val} {ty : CTy} {Qr : PProp} :
    SegExit.ret v ty Qr (.expr (.ret (.rval v ty) []) .returnVal []) Qr := ⟨rfl, rfl⟩

theorem SegExit.or_inl {X Y : Control → PProp → Prop} {c : Control} {Qx : PProp}
    (h : X c Qx) : SegExit.or X Y c Qx := Or.inl h

theorem SegExit.or_inr {X Y : Control → PProp → Prop} {c : Control} {Qx : PProp}
    (h : Y c Qx) : SegExit.or X Y c Qx := Or.inr h

/-- **Framed cut.** Use a segment inside a larger proof: split the current assertion into the
segment's `P` and an untouched `R`; every exit returns its own assertion together with `R`. -/
theorem SegValid.cut {env : Env} {s : CStmt} {ss : List CStmt} {β : Type} {P : PProp}
    {Q : β → PProp} {X : Control → PProp → Prop}
    (h : SegValid prog cfg ext env s ss P Q X)
    {n : Nat} {blks : List BlockId} {m : Mem} {os : OSState} {rest : List CStmt} {k : Cont}
    {F : Heaplet} {Φ : Val → Mem → OSState → Prop} {R : PProp}
    (hs : PCMSt m (P ∗ R) F)
    (hnormal : ∀ b m' os', PCMSt m' (Q b ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os' (.stmts rest k)) Φ)
    (habnormal : ∀ c Qx, X c Qx → ∀ m' os', PCMSt m' (Qx ∗ R) F →
      WP prog cfg ext n (.running c env blks m' os' (.stmts rest k)) Φ) :
    WP prog cfg ext n (.running (.stmt s) env blks m os (.stmts (ss ++ rest) k)) Φ := by
  obtain ⟨hR, hr, hcRF, hsP⟩ := hs.frame_in
  exact h n blks m os rest k (Heaplet.op hR F) Φ hsP
    (fun b m' os' hQ => hnormal b m' os' (PCMSt.frame_out hr hcRF hQ))
    (fun c Qx hx m' os' hQ => habnormal c Qx hx m' os' (PCMSt.frame_out hr hcRF hQ))

/-- **Frame.** A segment leaves untouched whatever it is not given. -/
theorem SegValid.frame {env : Env} {s : CStmt} {ss : List CStmt} {β : Type} {P : PProp}
    {Q : β → PProp} {X : Control → PProp → Prop}
    (h : SegValid prog cfg ext env s ss P Q X) (R : PProp) :
    SegValid prog cfg ext env s ss (P ∗ R) (fun b => Q b ∗ R) (SegExit.frame X R) := by
  intro n blks m os rest k F Φ hs hnormal habnormal
  exact h.cut hs hnormal
    (fun c Qx hx m' os' hQ => habnormal c (Qx ∗ R) ⟨Qx, hx, rfl⟩ m' os' hQ)

/-- A segment without abnormal exits needs no abnormal-exit obligation. -/
theorem SegValid.cut_normal {env : Env} {s : CStmt} {ss : List CStmt} {β : Type} {P : PProp}
    {Q : β → PProp}
    (h : SegValid prog cfg ext env s ss P Q SegExit.never)
    {n : Nat} {blks : List BlockId} {m : Mem} {os : OSState} {rest : List CStmt} {k : Cont}
    {F : Heaplet} {Φ : Val → Mem → OSState → Prop} {R : PProp}
    (hs : PCMSt m (P ∗ R) F)
    (hnormal : ∀ b m' os', PCMSt m' (Q b ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os' (.stmts rest k)) Φ) :
    WP prog cfg ext n (.running (.stmt s) env blks m os (.stmts (ss ++ rest) k)) Φ :=
  h.cut hs hnormal (fun _ _ hx => hx.elim)

/-- **Consequence.** Strengthen the precondition, weaken the normal postcondition, and allow
more abnormal exits. -/
theorem SegValid.conseq {env : Env} {s : CStmt} {ss : List CStmt} {β β' : Type}
    {P P' : PProp} {Q : β → PProp} {Q' : β' → PProp} {X X' : Control → PProp → Prop}
    (h : SegValid prog cfg ext env s ss P Q X)
    (hP : P' ⊢ P) (hQ : ∀ b, ∃ b', Q b ⊢ Q' b') (hX : ∀ c Qx, X c Qx → X' c Qx) :
    SegValid prog cfg ext env s ss P' Q' X' := by
  intro n blks m os rest k F Φ hs hnormal habnormal
  refine h n blks m os rest k F Φ (hs.conseq hP) (fun b m' os' hQb => ?_)
    (fun c Qx hx => habnormal c Qx (hX c Qx hx))
  obtain ⟨b', hb'⟩ := hQ b
  exact hnormal b' m' os' (hQb.conseq hb')

/-- **Sequencing.** Two adjacent segments are one segment: the second starts from what the
first ends with, and the abnormal exits of both are abnormal exits of the whole. -/
theorem SegValid.append {env : Env} {s1 s2 : CStmt} {ss1 ss2 : List CStmt} {β γ : Type}
    {P : PProp} {Q : β → PProp} {Q' : β → γ → PProp} {X : Control → PProp → Prop}
    (hX : ∀ c Qx, X c Qx → SegExitCtl c)
    (h1 : SegValid prog cfg ext env s1 ss1 P Q X)
    (h2 : ∀ b, SegValid prog cfg ext env s2 ss2 (Q b) (Q' b) X) :
    SegValid prog cfg ext env s1 (ss1 ++ s2 :: ss2) P (fun bc : β × γ => Q' bc.1 bc.2) X := by
  intro n blks m os rest k F Φ hs hnormal habnormal
  have h := h1 n blks m os (s2 :: (ss2 ++ rest)) k F Φ hs
    (fun b m' os' hQb => WP.nop_stmts_cons
      (h2 b n blks m' os' rest k F Φ hQb (fun c m'' os'' hQ => hnormal (b, c) m'' os'' hQ)
        habnormal))
    (fun c Qx hx m' os' hQx => WP.exit_stmts_swap (hX c Qx hx) (habnormal c Qx hx m' os' hQx))
  simpa [List.append_assoc] using h

end Segment

end SepLogic.PCM
