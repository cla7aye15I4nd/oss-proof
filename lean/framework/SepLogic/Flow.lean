import SepLogic.Bytes

/-!
# More Control Flow and Calls (`SepLogic.Flow`)

`continue`, `switch`, `++` / `--`, compound assignment on pointers into a byte buffer,
and the call rule that hands several atoms of the symbolic heap to the callee.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## Heap algebra used by the call rule -/

theorem sep_assoc {P Q R : HProp} {h : PMem} : sep (sep P Q) R h ↔ sep P (sep Q R) h := by
  constructor
  · rintro ⟨h12, h3, hd, rfl, ⟨h1, h2, hd12, rfl, hp, hq⟩, hr⟩
    have hd' := PMem.disj_union_left.mp hd
    exact ⟨h1, PMem.union h2 h3, PMem.disj_union_right.mpr ⟨hd12, hd'.1⟩,
      PMem.union_assoc _ _ _, hp, h2, h3, hd'.2, rfl, hq, hr⟩
  · rintro ⟨h1, h23, hd, rfl, hp, h2, h3, hd23, rfl, hq, hr⟩
    have hd' := PMem.disj_union_right.mp hd
    exact ⟨PMem.union h1 h2, h3, PMem.disj_union_left.mpr ⟨hd'.2, hd23⟩,
      (PMem.union_assoc _ _ _).symm, ⟨h1, h2, hd'.1, rfl, hp, hq⟩, hr⟩

theorem sep_emp_left {P : HProp} {h : PMem} : sep emp P h ↔ P h := by
  constructor
  · rintro ⟨h1, h2, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨PMem.empty, h, PMem.disj_empty_left h, by simp, rfl, hp⟩

/-- `picked` are atoms of `atoms`, taken one after the other (each position refers to
what is left after the earlier ones were taken), and `rest` is what remains. -/
def Pick : List HProp → List HProp → List HProp → Prop
  | atoms, [], rest => rest = atoms
  | atoms, A :: ps, rest => ∃ i, nth? atoms i = some A ∧ Pick (removeAt atoms i) ps rest

theorem Pick.nil {atoms : List HProp} : Pick atoms [] atoms := rfl

theorem Pick.cons {atoms ps rest : List HProp} {A : HProp} {i : Nat}
    (hi : nth? atoms i = some A) (h : Pick (removeAt atoms i) ps rest) :
    Pick atoms (A :: ps) rest := ⟨i, hi, h⟩

theorem Pick.split {picked : List HProp} :
    ∀ {atoms rest : List HProp} {h : PMem}, Pick atoms picked rest → sepList atoms h →
      sep (sepList picked) (sepList rest) h := by
  induction picked with
  | nil =>
    intro atoms rest h hp hl
    have : rest = atoms := hp
    subst this
    exact sep_emp_left.mpr hl
  | cons A ps ih =>
    intro atoms rest h hp hl
    obtain ⟨i, hi, hp'⟩ := hp
    obtain ⟨h1, h2, hd, rfl, hA, hrest⟩ := (sepList_nth hi).mp hl
    exact sep_assoc.mpr ⟨h1, h2, hd, rfl, hA, ih hp' hrest⟩

/-- The symbolic heap may be listed in any order. -/
theorem St.pick_all {m : Mem} {atoms picked : List HProp} {F : PMem}
    (hS : St m atoms F) (hp : Pick atoms picked []) : St m picked F := by
  obtain ⟨h, hl, hH⟩ := hS
  exact ⟨h, sep_emp_right.mp (hp.split hl), hH⟩

/-- The front atom is itself a list of atoms: splice it in. -/
theorem St.flat_head {m : Mem} {as rest : List HProp} {F : PMem}
    (hS : St m (sepList as :: rest) F) : St m (as ++ rest) F := by
  obtain ⟨h, hl, hH⟩ := hS
  exact ⟨h, sepList_append.mpr hl, hH⟩

theorem castVal_ptr_ptr {m : Mem} {ty el : CTy} {b : BlockId} {o : Int64} {origin : Option PtrOrigin}
    (hty : ty.unqual = .ptr el) : castVal m ty (.ptr b o origin) = some (.ptr b o origin) := by
  unfold castVal
  simp [hty, CTy.isVoid, CTy.intKind?, CTy.unqual]

theorem castVal_ptr_null {m : Mem} {ty el : CTy}
    (hty : ty.unqual = .ptr el) : castVal m ty .null = some .null := by
  unfold castVal
  simp [hty, CTy.isVoid, CTy.intKind?, CTy.unqual]

/-- A canonical pointer value passes through a cast to a pointer type unchanged. -/
theorem castVal_ptr_canon {m : Mem} {ty el : CTy} {v : Val}
    (hty : ty.unqual = .ptr el) (hc : Canon .ptr v) : castVal m ty v = some v := by
  rcases hc.ptr_cases with rfl | ⟨b, o, origin, rfl⟩
  · exact castVal_ptr_null hty
  · exact castVal_ptr_ptr hty

/-- Argument passing, one argument at a time: `args` are the values the parameters
receive. Used when an argument is a symbolic value, for which the conversion cannot
simply be computed. -/
inductive CoerceArgs (m : Mem) : List CTy → List (Val × CTy) → List Val → Prop where
  | nil : CoerceArgs m [] [] []
  | cons {t : CTy} {ts : List CTy} {v a : Val} {vt : CTy} {avs : List (Val × CTy)} {as : List Val}
      (h : castVal m t v = some a) (hrest : CoerceArgs m ts avs as) :
      CoerceArgs m (t :: ts) ((v, vt) :: avs) (a :: as)

theorem CoerceArgs.length {m : Mem} {ptys : List CTy} {avs : List (Val × CTy)} {as : List Val}
    (h : CoerceArgs m ptys avs as) : avs.length = ptys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem CoerceArgs.mapM {m : Mem} {ptys : List CTy} {avs : List (Val × CTy)} {as : List Val}
    (h : CoerceArgs m ptys avs as) :
    (ptys.zip avs).mapM (fun (x : CTy × Val × CTy) => castVal m x.1 x.2.1) = some as := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp [List.mapM_cons, hc, ih, bind, Option.bind]

theorem coerce_of {m : Mem} {ptys : List CTy} {avs : List (Val × CTy)} {as : List Val}
    (h : CoerceArgs m ptys avs as) : coerceCallArgs m ptys false avs = some as := by
  have hlen : (avs.length == ptys.length) = true := by simp [h.length]
  simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, hlen, guard_true, bind, Option.bind]
  exact h.mapM

/-- What `continue` unwinds to, independently of the memory. -/
def contInfo : Env → List BlockId → Cont →
    Option (Option CExpr × Option CExpr × CStmt × Bool × Env × List BlockId × List BlockId × Cont)
  | env, blks, .stmts _ rest => contInfo env blks rest
  | env, blks, .switchCont rest => contInfo env blks rest
  | _, blks, .blockEnd savedEnv savedBlks rest =>
    (contInfo savedEnv savedBlks rest).map fun (c, s, bd, d, e, b, acc, k) =>
      (c, s, bd, d, e, b, blks ++ acc, k)
  | env, blks, .loop c? stp? body isDo rest => some (c?, stp?, body, isDo, env, blks, [], rest)
  | _, _, .stop _ => none
  | _, _, .callFrame _ _ _ _ _ _ _ => none

theorem unwindContinue_eq (m : Mem) (env : Env) (blks : List BlockId) (k : Cont) :
    unwindContinue m env blks k =
      (contInfo env blks k).map fun (c, s, bd, d, e, b, acc, k') =>
        (c, s, bd, d, e, b, m.freeStack acc, k') := by
  induction k generalizing m env blks with
  | stop _ => rfl
  | stmts _ rest ih => simpa [unwindContinue, contInfo] using ih m env blks
  | switchCont rest ih => simpa [unwindContinue, contInfo] using ih m env blks
  | loop _ _ _ _ rest ih => simp [unwindContinue, contInfo, freeStack_nil]
  | blockEnd savedEnv savedBlks rest ih =>
    simp only [unwindContinue, contInfo, ih]
    cases contInfo savedEnv savedBlks rest with
    | none => rfl
    | some r =>
      obtain ⟨c, s, bd, d, e, b, acc, k'⟩ := r
      simp [freeStack_append]
  | callFrame _ _ _ _ _ _ _ _ => rfl

/-- The `case` labels of a `switch` body. -/
def caseLabels : CStmt → List Int
  | .caseStmt v body => v :: caseLabels body
  | .defaultStmt body => caseLabels body
  | .labelStmt _ body => caseLabels body
  | .block ss => caseLabelsList ss
  | .ifStmt _ t f? => caseLabels t ++ (match f? with | some f => caseLabels f | none => [])
  | _ => []
where
  caseLabelsList : List CStmt → List Int
    | [] => []
    | hd :: tl => caseLabels hd ++ caseLabelsList tl

/-! `findSwitchStmt` is structurally recursive, but its equation lemmas cannot be
generated automatically; they hold by computation. -/

private theorem fsl_nil (scrut : Int) (w : Bool) : findSwitchList scrut w [] = none := rfl

private theorem fsl_cons (scrut : Int) (w : Bool) (hd : CStmt) (tl : List CStmt) :
    findSwitchList scrut w (hd :: tl) = (match findSwitchStmt scrut w hd with
      | some found => some (found :: tl) | none => findSwitchList scrut w tl) := rfl

private theorem fss_case (scrut : Int) (w : Bool) (v : Int) (body : CStmt) :
    findSwitchStmt scrut w (.caseStmt v body) =
      if !w && v == scrut then some body else findSwitchStmt scrut w body := rfl

private theorem fss_default (scrut : Int) (w : Bool) (body : CStmt) :
    findSwitchStmt scrut w (.defaultStmt body) =
      if w then some body else findSwitchStmt scrut w body := rfl

private theorem fss_label (scrut : Int) (w : Bool) (l : String) (body : CStmt) :
    findSwitchStmt scrut w (.labelStmt l body) = findSwitchStmt scrut w body := rfl

private theorem fss_block (scrut : Int) (w : Bool) (ss : List CStmt) :
    findSwitchStmt scrut w (.block ss) = (findSwitchList scrut w ss).map .block := rfl

set_option smartUnfolding false in
private theorem fss_if_none (scrut : Int) (w : Bool) (c : CExpr) (t : CStmt) :
    findSwitchStmt scrut w (.ifStmt c t none) = (match findSwitchStmt scrut w t with
      | some s => some s | none => none) := rfl

set_option smartUnfolding false in
private theorem fss_if_some (scrut : Int) (w : Bool) (c : CExpr) (t f : CStmt) :
    findSwitchStmt scrut w (.ifStmt c t (some f)) = (match findSwitchStmt scrut w t with
      | some s => some s | none => findSwitchStmt scrut w f) := rfl

mutual
theorem findSwitchList_none (scrut : Int) : ∀ (ss : List CStmt),
    (∀ c, c ∈ caseLabels.caseLabelsList ss → c ≠ scrut) → findSwitchList scrut false ss = none
  | [], _ => rfl
  | hd :: tl, h => by
    have h1 := findSwitchStmt_none scrut hd (fun c hc => h c (by
      simp only [caseLabels.caseLabelsList, List.mem_append]; exact .inl hc))
    have h2 := findSwitchList_none scrut tl (fun c hc => h c (by
      simp only [caseLabels.caseLabelsList, List.mem_append]; exact .inr hc))
    rw [fsl_cons, h1]; exact h2

theorem findSwitchStmt_none (scrut : Int) : ∀ (s : CStmt),
    (∀ c, c ∈ caseLabels s → c ≠ scrut) → findSwitchStmt scrut false s = none
  | .caseStmt v body, h => by
    have hv : v ≠ scrut := h v (by simp [caseLabels])
    have hb := findSwitchStmt_none scrut body (fun c hc => h c (by simp [caseLabels, hc]))
    rw [fss_case, hb]; simp [hv]
  | .defaultStmt body, h => by
    have hb := findSwitchStmt_none scrut body (fun c hc => h c (by simpa [caseLabels] using hc))
    rw [fss_default, hb]; rfl
  | .labelStmt _ body, h => by
    have hb := findSwitchStmt_none scrut body (fun c hc => h c (by simpa [caseLabels] using hc))
    rw [fss_label, hb]
  | .block ss, h => by
    have hb := findSwitchList_none scrut ss (fun c hc => h c (by simpa [caseLabels] using hc))
    rw [fss_block, hb]; rfl
  | .ifStmt _ t none, h => by
    have ht := findSwitchStmt_none scrut t (fun c hc => h c (by simp [caseLabels, hc]))
    rw [fss_if_none, ht]
  | .ifStmt _ t (some f), h => by
    have ht := findSwitchStmt_none scrut t (fun c hc => h c (by simp [caseLabels, hc]))
    have hf := findSwitchStmt_none scrut f (fun c hc => h c (by simp [caseLabels, hc]))
    rw [fss_if_some, ht]; exact hf
  | .nop, _ | .fallthrough, _ | .asmStmt _ _ _ _, _ | .expr _, _ | .decl _, _ | .decls _, _ | .whileStmt _ _, _ | .doWhileStmt _ _, _
  | .forStmt _ _ _ _, _ | .switchStmt _ _, _ | .breakStmt, _ | .continueStmt, _
  | .gotoStmt _, _ | .returnStmt _, _ => rfl
end

/-- `++` and `--` in both positions. -/
def incDecDelta : IncDecOp → Int
  | .preInc | .postInc => 1
  | .preDec | .postDec => -1

def incDecIsPre : IncDecOp → Bool
  | .preInc | .preDec => true
  | _ => false

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-! ## `continue` and `switch` -/

/-- `continue;`: the scopes inside the loop body are popped and the loop goes on. -/
theorem SafeN.continue_stmt {n : Nat} {atoms atoms' : List HProp} {F : PMem} {acc : List BlockId}
    {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    {env e' : Env} {blks b' : List BlockId} {m : Mem} {os : OSState} {k k' : Cont}
    (hinfo : contInfo env blks k = some (c?, stp?, body, isDo, e', b', acc, k'))
    (hS : St m atoms F) (hp : PopSlots prog.tags acc atoms atoms')
    (hk : ∀ m', St m' atoms' F → SafeN prog cfg ext n (loopNext c? stp? body isDo e' b' m' os k')) :
    SafeN prog cfg ext n (.running (.stmt .continueStmt) env blks m os k) := by
  refine SafeN.of_det (s' := loopNext c? stp? body isDo e' b' (m.freeStack acc) os k') ?_
    (hk _ (hS.pops hp))
  have hd : stepDet prog cfg (.running (.stmt .continueStmt) env blks m os k) =
      (unwindContinue m env blks k).map fun (c?, stp?, b, d, e', b', m', k') =>
        .next (loopNext c? stp? b d e' b' m' os k') := rfl
  rw [hd, unwindContinue_eq, hinfo]
  rfl

/-- `switch` on an integer: the scrutinee is named, and the target is chosen by
`SafeN.switch_case` / `SafeN.switch_default` / `SafeN.switch_skip` once the proof has
decided which label it equals. -/
theorem SafeN.switch_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {body : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {k : Cont}
    (hk : ∀ iv : Int, iv = (if kk.signed then bv.toInt else (bv.toNat : Int)) →
      SafeN prog cfg ext n (match findSwitchTarget iv body with
        | some tgt => .running (.stmt tgt) env blks m os (.switchCont k)
        | none => .running (.stmt .nop) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.switchScrut body) mods) env blks m os k) :=
  SafeN.of_det rfl (hk _ rfl)

/-- `switch` on a value known at proof time: the target is computed. -/
theorem SafeN.switch_conc {n : Nat} {v : Val} {vty : CTy} {body : CStmt} {mods : ModSet}
    {env e' : Env} {blks b' : List BlockId} {m m' : Mem} {os os' : OSState} {k k' : Cont}
    {c' : Control}
    (hd : stepDet prog cfg
      (.running (.expr (.ret (.rval v vty) []) (.switchScrut body) mods) env blks m os k) =
        some (.next (.running c' e' b' m' os' k')))
    (hk : SafeN prog cfg ext n (.running c' e' b' m' os' k')) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) (.switchScrut body) mods) env blks m os k) :=
  SafeN.of_det hd hk

theorem SafeN.switch_case {n : Nat} {iv c : Int} {body t : CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hc : iv = c) (htgt : findSwitchStmt c false body = some t)
    (hk : SafeN prog cfg ext n (.running (.stmt t) env blks m os (.switchCont k))) :
    SafeN prog cfg ext n (match findSwitchTarget iv body with
      | some tgt => .running (.stmt tgt) env blks m os (.switchCont k)
      | none => .running (.stmt .nop) env blks m os k) := by
  subst hc
  simp only [findSwitchTarget, htgt, Option.orElse]
  exact hk

theorem SafeN.switch_default {n : Nat} {iv : Int} {body t : CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hnc : ∀ c, c ∈ caseLabels body → c ≠ iv) (htgt : findSwitchStmt iv true body = some t)
    (hk : SafeN prog cfg ext n (.running (.stmt t) env blks m os (.switchCont k))) :
    SafeN prog cfg ext n (match findSwitchTarget iv body with
      | some tgt => .running (.stmt tgt) env blks m os (.switchCont k)
      | none => .running (.stmt .nop) env blks m os k) := by
  simp only [findSwitchTarget, findSwitchStmt_none iv body hnc, htgt, Option.orElse]
  exact hk

theorem SafeN.switch_skip {n : Nat} {iv : Int} {body : CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hnc : ∀ c, c ∈ caseLabels body → c ≠ iv) (htgt : findSwitchStmt iv true body = none)
    (hk : SafeN prog cfg ext n (.running (.stmt .nop) env blks m os k)) :
    SafeN prog cfg ext n (match findSwitchTarget iv body with
      | some tgt => .running (.stmt tgt) env blks m os (.switchCont k)
      | none => .running (.stmt .nop) env blks m os k) := by
  simp only [findSwitchTarget, findSwitchStmt_none iv body hnc, htgt, Option.orElse]
  exact hk

/-- The condition of a `do`-`while` loop on an integer: run the body again, or leave. -/
theorem SafeN.do_cond_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {c : CExpr} {body : CStmt} {mods : ModSet} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (ht : bv.toNat ≠ 0 → SafeN prog cfg ext n
      (.running (.stmt body) env blks m os (.loop (some c) none body true k)))
    (hf : bv.toNat = 0 → SafeN prog cfg ext n (.running (.stmt .nop) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.doWhileCond body c) mods) env blks m os k) := by
  have hd : stepDet prog cfg
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.doWhileCond body c) mods) env blks m os k) =
      some (.next (if (bv.toNat != 0) then
        .running (.stmt body) env blks m os (.loop (some c) none body true k)
        else .running (.stmt .nop) env blks m os k)) := rfl
  by_cases h : bv.toNat = 0
  · have hc : (bv.toNat != 0) = false := by simp [h]
    rw [hc] at hd
    exact SafeN.of_det hd (hf h)
  · have hc : (bv.toNat != 0) = true := by simp [h]
    rw [hc] at hd
    exact SafeN.of_det hd (ht h)

/-! ## Invariants at any program point -/

/-- The loop rule at an arbitrary state that is reached again and takes one
deterministic step: the body of a `do`-`while`, a label that is jumped back to. `I a`
is the symbolic heap there. (`SafeN.loop_head_inv` is the instance for the condition
of a `while` / `for` loop.) -/
theorem SafeN.point_inv {α : Type} (I : α → List HProp) {F : PMem}
    {head next : Mem → OSState → RunState} {N : Nat}
    (hdet : ∀ m os, stepDet prog cfg (head m os) = some (.next (next m os)))
    (hbody : ∀ n, n ≤ N →
      (∀ a m os, St m (I a) F → SafeN prog cfg ext n (head m os)) →
      ∀ a m os, St m (I a) F → SafeN prog cfg ext n (next m os)) :
    ∀ a m os, St m (I a) F → SafeN prog cfg ext N (head m os) := by
  intro a m os hS
  exact SafeN.loop_inv_le (α := α × Mem × OSState) (Inv := fun p => St p.2.1 (I p.1) F)
    (head := fun p => head p.2.1 p.2.2) (next := fun p => next p.2.1 p.2.2) N
    (fun p => hdet p.2.1 p.2.2)
    (fun n hn ih p hp => hbody n hn (fun a m os h => ih (a, m, os) h) p.1 p.2.1 p.2.2 hp)
    N (Nat.le_refl N) (a, m, os) hS

/-- `SafeN.point_inv` at a statement that is about to run and is reached again: the body
of a `do`-`while` loop, or of a `for` loop without a condition. -/
theorem SafeN.stmt_inv {α : Type} (I : α → List HProp) {st : CStmt} {env : Env}
    {blks : List BlockId} {k : Cont} {F : PMem} {next : Mem → OSState → RunState} {N : Nat}
    (hdet : ∀ m os, stepDet prog cfg (.running (.stmt st) env blks m os k) =
      some (.next (next m os)))
    (hbody : ∀ n, n ≤ N →
      (∀ a m os, St m (I a) F → SafeN prog cfg ext n (.running (.stmt st) env blks m os k)) →
      ∀ a m os, St m (I a) F → SafeN prog cfg ext n (next m os)) :
    ∀ a m os, St m (I a) F → SafeN prog cfg ext N (.running (.stmt st) env blks m os k) :=
  SafeN.point_inv I hdet hbody

/-- `SafeN.loop_inv_le` when the first step of the head is only known under the invariant
(it reads memory). -/
theorem SafeN.loop_inv_le_of_inv {α : Type} {Inv : α → Prop} {head next : α → RunState} (N : Nat)
    (hdet : ∀ a, Inv a → stepDet prog cfg (head a) = some (.next (next a)))
    (hbody : ∀ n, n ≤ N → (∀ a, Inv a → SafeN prog cfg ext n (head a)) →
      ∀ a, Inv a → SafeN prog cfg ext n (next a)) :
    ∀ n, n ≤ N → ∀ a, Inv a → SafeN prog cfg ext n (head a) := by
  intro n
  induction n with
  | zero => exact fun _ a ha => not_isUB_of_callFn (hdet a ha)
  | succ n ih =>
    intro hle a ha
    have hn : n ≤ N := Nat.le_of_succ_le hle
    refine ⟨not_isUB_of_callFn (hdet a ha), ?_⟩
    intro s' hstep
    have hs' : s' = next a := step_det_unique (hdet a ha) hstep
    subst hs'
    exact hbody n hn (ih hn) a ha

/-- **Loops whose condition is a variable** (`for (; n; n--)`, `while (p)`): the first
step at the head reads the variable, so what it produces depends on the invariant. The
atom at position `i` of the invariant is the variable's slot and `val a` its content; the
body obligation starts with that value as the result of the condition. -/
theorem SafeN.loop_head_var_inv {α : Type} (I : α → List HProp) {val : α → Val} {x : String}
    {stp? : Option CExpr} {body : CStmt} {env : Env} {blks : List BlockId} {k : Cont} {F : PMem}
    {b : BlockId} {ty : CTy} {kd : AllocKind} {sk : ScalarKind} {i : Nat} {N : Nat}
    (hlook : env.lookup x = some (b, ty))
    (hi : ∀ a, nth? (I a) i = some (slot prog.tags kd b ty (some (val a))))
    (hsk : scalarKind? ty = some sk)
    (hbody : ∀ n, n ≤ N →
      (∀ a m os, St m (I a) F → SafeN prog cfg ext n
        (.running (.expr (.eval .rval (.var x) []) (.forCond (.var x) stp? body) []) env blks m os k)) →
      ∀ a m os, St m (I a) F → SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (val a) ty.decay) []) (.forCond (.var x) stp? body) [])
          env blks m os k)) :
    ∀ a m os, St m (I a) F → SafeN prog cfg ext N
      (.running (.expr (.eval .rval (.var x) []) (.forCond (.var x) stp? body) []) env blks m os k) := by
  intro a m os hS
  refine SafeN.loop_inv_le_of_inv (α := α × Mem × OSState) (Inv := fun p => St p.2.1 (I p.1) F)
    (head := fun p =>
      .running (.expr (.eval .rval (.var x) []) (.forCond (.var x) stp? body) []) env blks p.2.1 p.2.2 k)
    (next := fun p =>
      .running (.expr (.ret (.rval (val p.1) ty.decay) []) (.forCond (.var x) stp? body) [])
        env blks p.2.1 p.2.2 k) N ?_
    (fun n hn ih p hp => hbody n hn (fun a m os h => ih (a, m, os) h) p.1 p.2.1 p.2.2 hp)
    N (Nat.le_refl N) (a, m, os) hS
  intro p hp
  apply stepDet_exprPure
  unfold stepExprPure
  have hrp := readPlace_scalar (mods := []) hsk rfl (hp.slot_read (hi p.1))
  simp [hlook, hrp]

/-! ## Joining paths -/

/-- **Join.** Several paths through a statement end at the same program point (after
an `if`, a `switch`, an inner loop). `Q a` describes the symbolic heap there. The rest
of the function is verified once, from `Q` (`hafter`); the statement is then verified
with that fact available at each of its normal exits (`hstmt`). -/
theorem SafeN.join {n : Nat} {α : Type} (Q : α → List HProp) {st : CStmt} {F : PMem}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hafter : ∀ a m' os', St m' (Q a) F →
      SafeN prog cfg ext n (.running (.stmt .nop) env blks m' os' k))
    (hstmt : (∀ a m' os', St m' (Q a) F →
        SafeN prog cfg ext n (.running (.stmt .nop) env blks m' os' k)) →
      SafeN prog cfg ext n (.running (.stmt st) env blks m os k)) :
    SafeN prog cfg ext n (.running (.stmt st) env blks m os k) :=
  hstmt hafter

/-- `SafeN.join`, with the current symbolic heap given as an instance `Q a0` of the
meeting-point heap; this only serves to fix what `Q` leaves implicit (the atoms that do
not change). -/
theorem SafeN.join_from {n : Nat} {α : Type} (Q : α → List HProp) (a0 : α) {st : CStmt} {F : PMem}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (_h0 : St m (Q a0) F)
    (hafter : ∀ a m' os', St m' (Q a) F →
      SafeN prog cfg ext n (.running (.stmt .nop) env blks m' os' k))
    (hstmt : (∀ a m' os', St m' (Q a) F →
        SafeN prog cfg ext n (.running (.stmt .nop) env blks m' os' k)) →
      SafeN prog cfg ext n (.running (.stmt st) env blks m os k)) :
    SafeN prog cfg ext n (.running (.stmt st) env blks m os k) :=
  hstmt hafter

/-- **Join, when the heap at the meeting point has a different shape from the current
one** (a `for` loop that initialises a variable which is read after the loop). `R` is a
family of symbolic heaps that contains both: the current heap is `R c0`, the heap at the
meeting point is `R (f a)`. -/
theorem SafeN.join_from_via {n : Nat} {α γ : Type} (R : γ → List HProp) (c0 : γ) (f : α → γ)
    {st : CStmt} {F : PMem} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (_hS : St m (R c0) F)
    (hafter : ∀ a m' os', St m' (R (f a)) F →
      SafeN prog cfg ext n (.running (.stmt .nop) env blks m' os' k))
    (hstmt : (∀ a m' os', St m' (R (f a)) F →
        SafeN prog cfg ext n (.running (.stmt .nop) env blks m' os' k)) →
      SafeN prog cfg ext n (.running (.stmt st) env blks m os k)) :
    SafeN prog cfg ext n (.running (.stmt st) env blks m os k) :=
  SafeN.join (fun a => R (f a)) hafter hstmt

/-! ## `++` and `--` -/

/-- `++x`, `x++`, `--x`, `x--` on a scalar object. `res` is the value of the expression:
the new value for the prefix forms, the old one for the postfix forms. -/
theorem SafeN.inc_dec {n : Nat} {b : BlockId} {ty lty nty : CTy} {kd : AllocKind}
    {op : IncDecOp} {old nv res : Val} {sk : ScalarKind} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some old)))
    (hlty : lty.unqual = ty.unqual) (hsk : scalarKind? ty = some sk) (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hop : applyBinary cfg prog.tags m .add old lty (.int .i32 (BitVec.ofInt 32 (incDecDelta op)))
      (.int .i32) = some (nv, nty))
    (hcan : Canon sk nv)
    (hres : (incDecIsPre op = true ∧ res = nv) ∨ (incDecIsPre op = false ∧ res = old))
    (hk : ∀ m', St m' (replaceAt atoms i (slot prog.tags kd b ty (some nv))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os k) := by
  obtain ⟨m', hwr, hS', _⟩ := hS.slot_write (wty := lty) hi hsk hlty hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  have hrd : readVal prog.tags m b 0 lty = some old := by
    rw [← readVal_unqual, hlty, readVal_unqual]; exact hS.slot_read hi
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  cases op <;> simp [incDecIsPre] at hres <;> subst hres <;>
    simp [hmods, hrd, incDecDelta] at hop ⊢ <;> simp [hop, hwr, Option.bind]

/-- `++p` / `p++` / `--p` / `p--` where `p` points into a byte buffer of the frame. -/
theorem SafeN.bptr_inc_dec {n : Nat} {b bb : BlockId} {ty lty el ael : CTy} {kd : AllocKind}
    {op : IncDecOp} {res : Val} {o d : Int} {len : Nat} {k ke : IntKind}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt o)))))
    (harr : FArr prog.tags F bb ael len) (hby : ByteTy ael k)
    (hlty : lty.unqual = ty.unqual) (hpty : lty.unqual = .ptr el) (hel : ByteTy el ke)
    (hnc : lty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hd : d = incDecDelta op)
    (hres : (incDecIsPre op = true ∧ res = .ptr bb (Int64.ofInt (o + d))) ∨
      (incDecIsPre op = false ∧ res = .ptr bb (Int64.ofInt o)))
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + d) (h3 : o + d ≤ len)
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt (o + d)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval res lty) fs) ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods))
          env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os kc) := by
  obtain ⟨blk, hb, hab⟩ := harr.block hS
  have hlen : len ≤ blk.size := by have := hab.1; rw [hby.sizeof] at this; omega
  have hsk : scalarKind? ty = some .ptr := by
    unfold scalarKind?; rw [← hlty, hpty]
  have hidx : valAsInt? (.int .i32 (BitVec.ofInt 32 (incDecDelta op))) = some (.i32, d) := by
    subst hd; cases op <;> rfl
  have hop := applyBinary_bptr_add (cfg := cfg) (tags := prog.tags) (ity := .int .i32) hb hpty
    (hel.sizeof _) hidx hlen h0 h1 h2 h3
  exact SafeN.inc_dec hS hi hlty hsk hnc hmods hop trivial hres hk

/-- `p += i` where `p` points into a byte buffer of the frame. -/
theorem SafeN.bptr_add_assign {n : Nat} {b bb : BlockId} {ty vty el ael : CTy} {kd : AllocKind}
    {kk k ke : IntKind} {bv : BitVec kk.bits} {o idx : Int} {len : Nat}
    {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt o)))))
    (harr : FArr prog.tags F bb ael len) (hby : ByteTy ael k)
    (hpty : ty.unqual = .ptr el) (hel : ByteTy el ke) (hnc : ty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hidx : IntOf kk bv idx)
    (h0 : 0 ≤ o) (h1 : o ≤ len) (h2 : 0 ≤ o + idx) (h3 : o + idx ≤ len)
    (hk : ∀ m', St m'
        (replaceAt atoms i (slot prog.tags kd b ty (some (.ptr bb (Int64.ofInt (o + idx)))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bb (Int64.ofInt (o + idx))) ty) fs) ctx
          (⟨b, 0, sizeofTy prog.tags ty⟩ :: mods)) env blks m' os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.assignRhsF .addEq b 0 ty :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨blk, hb, hab⟩ := harr.block hS
  have hlen : len ≤ blk.size := by have := hab.1; rw [hby.sizeof] at this; omega
  have hsk : scalarKind? ty = some .ptr := by unfold scalarKind?; rw [hpty]
  have hop := applyBinary_bptr_add (cfg := cfg) (tags := prog.tags) (ity := vty) hb hpty
    (hel.sizeof _) hidx.valAsInt hlen h0 h1 h2 h3
  exact SafeN.assign_op rfl hS hi hsk hnc hmods hop (castVal_ptr_ptr hpty) hk

/-! ## Calls that take several atoms -/

/-- Call through the spec table, handing over the atoms `picked` and keeping `rest`.
The read-only part of the callee's contract is established from the caller's own frame. -/
theorem SafeN.call_pick {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms picked rest : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hpick : Pick atoms picked rest)
    (hpre : ∀ h, sepList picked h → S.pre g args h)
    (hro : ∀ F', PMem.Sub F F' → S.ro g args F')
    (hk : ∀ rv m' os', St m' (S.post g args rv :: rest) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call g hd hΓ hsig hco hS hG
    (fun _ hl => sep_mono_left hpre (hpick.split hl))
    (fun _ _ hd => hro _ ((PMem.Sub.refl F).union_right hd)) hk

/-- Call that lends: like `SafeN.call_pick`, but the read-only part of the callee's
contract may be established from the atoms the caller keeps (`rest`) as well as from the
caller's frame. The callee sees both as its frame, so it can read what it is lent and
cannot change it; the caller has every atom back unchanged afterwards. -/
theorem SafeN.call_lend {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms picked rest : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hpick : Pick atoms picked rest)
    (hpre : ∀ h, sepList picked h → S.pre g args h)
    (hro : ∀ h2, sepList rest h2 → PMem.Sub F (PMem.union h2 F) → S.ro g args (PMem.union h2 F))
    (hk : ∀ rv m' os', St m' (S.post g args rv :: rest) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call g hd hΓ hsig hco hS hG
    (fun _ hl => sep_mono_left hpre (hpick.split hl))
    (fun h2 hl hd => hro h2 hl ((PMem.Sub.refl F).union_right hd)) hk

end

end C99.Logic
