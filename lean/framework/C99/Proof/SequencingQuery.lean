import C99.Proof.SequencingWrite

/-! Compositional operand certificates for field queries and standalone assignments.

The checker proves `NoConflict` for each translated function body it accepts.
An ordinary failed load, cast or store may still step to core UB. The public
contract combines this certificate with ordinary safety using `safe_of_noConflict`. -/

namespace C99.Sem.BinarySequencing

open Machine

/-- An expression may add reads to each active group. It preserves the outer
group count when it returns, so the next full expression starts empty. -/
private abbrev Scoped (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (n : Nat)
    (es : ExprState) (ctx : ExprCtx) (mods : ModSet) (env : Env) (bs : List BlockId)
    (m : Mem) (os : OSState) (k : Cont) :=
  ∀ gs, ReadGroups gs → gs.length = n →
    CheckedTree p cfg ext (.running (.expr es ctx mods) env bs m os k) (atDepth (callDepth k) gs)

private theorem map_length {gs gs' : List Operand} {a}
    (h : gs.mapM (Operand.record a) = some gs') : gs'.length = gs.length := by
  induction gs generalizing gs' with
  | nil => simp at h; simp [← h]
  | cons x xs ih =>
    cases hx : Operand.record a x <;> cases ht : xs.mapM (Operand.record a) <;>
      simp [List.mapM_cons, hx, ht] at h
    subst gs'
    simp [ih ht]

private def depthAfter (es : ExprState) (n : Nat) : Nat :=
  match es with
  | .eval .rval (.binary ..) _ | .eval .rval (.assign ..) _ | .eval _ (.index ..) _ | .eval .rval (.call ..) _ => n + 1
  | .ret _ (.binRhsF .. :: _) | .ret _ (.assignRhsF .. :: _) | .ret _ (.indexIdxF .. :: _)
  | .ret _ (.callFnF [] :: _) | .ret _ (.callArgF _ _ _ [] :: _) => n - 1
  | _ => n

private theorem depth_regroup {tags es gs} : (regroup tags es gs).length = depthAfter es gs.length := by
  cases es with
  | eval w e fs => cases e <;> cases w <;> rfl
  | ret r fs =>
    cases fs with
    | nil => cases r <;> rfl
    | cons f fs =>
      cases r <;> cases f <;> try rfl
      all_goals first
        | (solve | simp [regroup, depthAfter])
        | (rename_i args; cases args <;> simp [regroup, depthAfter])

private theorem scoped_history {p cfg es ctx mods env bs m os k gs n'}
    (read : redexReadOnly p cfg (.running (.expr es ctx mods) env bs m os k) ∨ n' = 0)
    (depth : depthAfter es gs.length = n') (hgs : ReadGroups gs) :
    ∃ gs', nextHistory p cfg env m es gs = some gs' ∧ ReadGroups gs' ∧ gs'.length = n' := by
  have len := depth_regroup (tags := p.tags) (es := es) (gs := gs)
  rw [depth] at len
  have ready := regroup_read p.tags es hgs
  unfold nextHistory
  cases he : foldExprAccess none (Access.ofPlace false) (Access.ofPlace true) (Access.ofPlace true) p cfg env m es with
  | none => exact ⟨_, rfl, ready, len⟩
  | some a =>
    rcases read with hr | rfl
    · have ha : a.writes = false := by simpa only [redexReadOnly, he, Option.any_some, Bool.not_eq_true'] using hr
      obtain ⟨gs', done, ok⟩ := record_read ready ha
      exact ⟨_, done, ok, (map_length done).trans len⟩
    · have empty := List.eq_nil_of_length_eq_zero len
      rw [empty]
      exact ⟨[], rfl, (by simp [ReadGroups]), rfl⟩

private theorem Scoped.choose {p cfg ext es ctx mods env bs m os k n} {α : Type}
    (x : Option α) (target : α → ExprState)
    (hd : stepDet p cfg (.running (.expr es ctx mods) env bs m os k) =
      x.map (fun a => .next (.running (.expr (target a) ctx mods) env bs m os k)))
    (hr : redexReadOnly p cfg (.running (.expr es ctx mods) env bs m os k))
    (next : ∀ a, Scoped p cfg ext (depthAfter es n) (target a) ctx mods env bs m os k) :
    Scoped p cfg ext n es ctx mods env bs m os k := by
  intro gs hg hn
  obtain ⟨gs', advance, safe, len⟩ := scoped_history (.inl hr) (by rw [hn]) hg
  cases x with
  | some a => exact .det hd (advanceAt advance) (next a _ safe len)
  | none =>
    refine .step (advanceAt advance) fun _ tick => ?_
    cases tick <;> rename_i hd' <;> rw [hd] at hd' <;> simp only [Option.map_none] at hd' <;> cases hd'
    exact .step rfl fun _ tick => (C99.Proof.step_not_ub tick).elim

private theorem Scoped.det {p cfg ext es es' ctx mods env bs m os k n}
    (hd : stepDet p cfg (.running (.expr es ctx mods) env bs m os k) =
      some (.next (.running (.expr es' ctx mods) env bs m os k)))
    (hr : redexReadOnly p cfg (.running (.expr es ctx mods) env bs m os k))
    (next : Scoped p cfg ext (depthAfter es n) es' ctx mods env bs m os k) :
    Scoped p cfg ext n es ctx mods env bs m os k :=
  .choose (some ()) (fun _ => es') hd hr (fun _ => next)

private theorem Scoped.stuck {p cfg ext es ctx mods env bs m os k n}
    (hd : stepDet p cfg (.running (.expr es ctx mods) env bs m os k) = none)
    (hr : redexReadOnly p cfg (.running (.expr es ctx mods) env bs m os k)) :
    Scoped p cfg ext n es ctx mods env bs m os k := by
  let ex : Empty → ExprState := fun a => nomatch a
  exact .choose (none : Option Empty) ex hd hr fun a => nomatch a


/-- Side-effect-free syntax whose evaluated places may be at arbitrary offsets
in caller-supplied memory. The mode records whether evaluation loads the place. -/
private inductive Query : Want → CExpr → Prop where
  | lit {v k s radix tag} : Query .rval (.lit v k s radix tag)
  | varR {name} : Query .rval (.var name)
  | varL {name} : Query .lval (.var name)
  | paren {e w} : Query w e → Query w (.paren e)
  | unary {e op} : Query .rval e → Query .rval (.unary op e)
  | cast {e ty} : Query .rval e → Query .rval (.cast ty e)
  | binary {l r op} : Query .rval l → Query .rval r → Query .rval (.binary op l r)
  | cond {c t f} : Query .rval c → Query .rval t → Query .rval f → Query .rval (.cond c t f)
  | logAnd {l r} : Query .rval l → Query .rval r → Query .rval (.logAnd l r)
  | arrow {w b f} : Query .rval b → Query w (.arrow b f)
  | member {w b f} : Query .lval b → Query w (.member b f)
  | derefL {e} : Query .rval e → Query .lval (.deref e)

/-- Check a translated expression in its value or place context. -/
def queryExpr : Want → CExpr → Bool
  | .rval, .lit .. | .rval, .var _ | .lval, .var _ => true
  | w, .paren e => queryExpr w e
  | .rval, .unary _ e | .rval, .cast _ e => queryExpr .rval e
  | .rval, .binary _ l r | .rval, .logAnd l r => queryExpr .rval l && queryExpr .rval r
  | .rval, .cond c t f => queryExpr .rval c && queryExpr .rval t && queryExpr .rval f
  | _, .arrow b _ => queryExpr .rval b
  | _, .member b _ => queryExpr .lval b
  | .lval, .deref b => queryExpr .rval b
  | _, _ => false

private theorem Query.of_test {w e} (h : queryExpr w e) : Query w e := by
  fun_induction queryExpr <;> simp_all [Bool.and_eq_true] <;> constructor <;> assumption

private theorem placeRead {tags b off ty} :
    ((Access.ofPlace false tags b off ty).any Access.writes) = false := by
  cases h : Access.ofPlace false tags b off ty with
  | none => rfl
  | some a => exact ofPlace_read (by simpa [h])

private theorem Query.eval {p cfg ext e w} (he : Query w e) {env m bs os k ctx fs n}
    (next : ∀ v, Scoped p cfg ext n (.ret v fs) ctx [] env bs m os k) :
    Scoped p cfg ext n (.eval w e fs) ctx [] env bs m os k := by
  induction he generalizing fs n with
  | lit => exact .det rfl rfl (next _)
  | varR =>
    rename_i name
    let lookup : Option ExprRes :=
      match env.lookup name with
      | some (b, ty) => readPlace p.tags m [] .rval b 0 ty
      | none => match enumConst? p.tags name with
        | some ev => some (.rval (ofIntCast .i32 ev) (.int .i32))
        | none => (p.fnProtos name).map fun (r, ps, va) => .rval (.fnPtr name) (.fnPtr r ps va)
    apply Scoped.choose lookup (fun r => .ret r fs) _ variableRead next
    change ((stepExprPure p cfg env m [] (.eval .rval (.var name) fs)).map _) = _
    dsimp only [stepExprPure, lookup]
    cases h : env.lookup name with
    | some v => rcases v with ⟨b, ty⟩; simp only [Option.map_map, Function.comp_def]
    | none => cases enumConst? p.tags name <;> first | rfl | simp only [Option.map_map, Function.comp_def]
  | @paren e w _ ih => cases w <;> exact .det rfl rfl (ih next)
  | @unary e op _ ih =>
    apply Scoped.det (hd := rfl) rfl
    apply ih
    intro res
    cases res with
    | rval v ty =>
      exact .choose (evalUnary op v) (fun (rv, rt) => .ret (.rval rv rt) fs)
        (by cases v <;> dsimp only [stepDet, stepExprPure] <;> simp only [Option.map_map, Function.comp_def])
        (by cases v <;> rfl) (fun _ => next _)
    | lval | structVal => exact .stuck rfl rfl
  | @cast e ty _ ih =>
    apply Scoped.det (hd := rfl) rfl
    apply ih
    intro res
    cases res with
    | rval v _ =>
      exact .choose (castVal m ty v) (fun rv => (.ret (.rval rv ty) fs))
        (by cases v <;> dsimp only [stepDet, stepExprPure] <;> simp only [Option.map_map, Function.comp_def])
        (by cases v <;> rfl) (fun _ => next _)
    | lval | structVal => exact .stuck rfl rfl
  | @binary l r op _ _ ihl ihr =>
    cases h : readsThenModifies l r with
    | true =>
      exact .stuck (by unfold stepDet stepExprPure; simp [h]) rfl
    | false =>
      apply Scoped.det (es' := .eval .rval l (.binLhsF op r :: fs))
        (hd := by unfold stepDet stepExprPure; simp [h]) rfl
      apply ihl
      intro lv
      cases lv with
      | rval v1 t1 =>
        apply Scoped.det (es' := .eval .rval r (.binRhsF op v1 t1 :: fs))
          (hd := by cases v1 <;> rfl) (by cases v1 <;> rfl)
        apply ihr
        intro rv
        cases rv with
        | rval v2 t2 =>
          exact .choose (applyBinary cfg p.tags m op v1 t1 v2 t2)
            (fun (v, ty) => .ret (.rval v ty) fs)
            (by cases v2 <;> dsimp only [stepDet, stepExprPure] <;> simp only [Option.map_map, Function.comp_def])
            (by cases v2 <;> rfl) (fun _ => next _)
        | lval | structVal => exact .stuck rfl rfl
      | lval | structVal => exact .stuck rfl rfl
  | @cond c t f _ _ _ ihc iht ihf =>
    apply Scoped.det (hd := rfl) rfl
    apply ihc
    intro rv
    cases rv with
    | rval v ty =>
      apply Scoped.choose (isTruthy v) (fun b => .eval .rval (if b then t else f) fs)
        (hr := by cases v <;> rfl)
      · cases v <;> rfl
      · intro b
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ihf next
        · exact iht next
    | lval | structVal => exact .stuck rfl rfl
  | @varL name =>
    apply Scoped.choose (env.lookup name) (fun (b, ty) => .ret (.lval b 0 ty) fs) _ rfl (fun _ => next _)
    change (stepExprPure p cfg env m [] _).map _ = _
    simp only [stepExprPure, Option.map_map, Function.comp_def]
  | @logAnd l r _ _ ihl ihr =>
    apply Scoped.det (hd := rfl) rfl
    apply ihl
    intro result
    cases result with
    | rval v ty =>
      apply Scoped.choose (isTruthy v) (fun b => if b then .eval .rval r (.logAndEndF :: fs)
          else .ret (.rval (.int .i32 0) (.int .i32)) fs) (hr := by cases v <;> rfl)
      · rw [C99.Proof.stepDet_ret_cons_other _ _ _ _ _ (by simp) (by simp) (by simp)]
        dsimp only [stepExprPure]
        cases isTruthy v with
        | none => rfl
        | some b => cases b <;> rfl
      · intro b
        cases b with
        | false => exact next _
        | true =>
          apply ihr
          intro result
          cases result with
          | rval v ty =>
            apply Scoped.choose (isTruthy v) (fun b => .ret (.rval (.int .i32 (if b then 1 else 0)) (.int .i32)) fs)
              (hr := by cases v <;> rfl) (next := fun b => next _)
            cases v <;> rfl
          | lval | structVal => exact .stuck rfl rfl
    | lval | structVal => exact .stuck rfl rfl
  | @member w b fld _ ih =>
    apply Scoped.det (es' := .eval .lval b (.memberF w fld :: fs)) (hd := by cases w <;> rfl) (by cases w <;> rfl)
    rw [show depthAfter (.eval w (b.member fld) fs) n = n by cases w <;> rfl]
    apply ih
    intro res
    cases res with
    | lval b off ty =>
      let load := do
        let (foff, fty) ← fieldLayout? p.tags ty fld
        readPlace p.tags m [] w b (Int64.ofInt (off.toInt + foff)) fty
      apply Scoped.choose load (fun r => .ret r fs) (next := fun r => next r)
      · change (stepExprPure p cfg env m [] _).map _ = _
        dsimp only [stepExprPure, load]
        cases h : fieldLayout? p.tags ty fld with
        | none => rfl
        | some pair =>
          rcases pair with ⟨foff, fty⟩
          dsimp only [Option.bind_some, bind, Option.bind]
          cases readPlace p.tags m [] w b (Int64.ofInt (off.toInt + foff)) fty <;> rfl
      · cases w <;> simp only [redexReadOnly, foldExprAccess]
        all_goals first | rfl | (split <;> simp [placeRead])
    | rval v ty => exact .stuck (by cases v <;> rfl) (by cases v <;> rfl)
    | structVal => exact .stuck rfl rfl
  | @arrow w base fld _ ih =>
    apply Scoped.det (es' := .eval .rval base (.arrowF w fld :: fs)) (hd := by cases w <;> rfl) (by cases w <;> rfl)
    rw [show depthAfter (.eval w (base.arrow fld) fs) n = n by cases w <;> rfl]
    apply ih
    intro res
    cases res with
    | rval v ty =>
      let load : Option ExprRes := do
        let .ptr sty := ty.unqual | none
        let .ptr b off := v | none
        let (foff, fty) ← fieldLayout? p.tags sty fld
        readPlace p.tags m [] w b (Int64.ofInt (off.toInt + foff)) fty
      apply Scoped.choose load (fun r => .ret r fs) (next := fun r => next r)
      · rw [C99.Proof.stepDet_ret_cons_other _ _ _ _ _ (by simp) (by simp) (by simp)]
        dsimp only [stepExprPure, load]
        cases ty.unqual <;> try rfl
        rename_i sty
        cases v <;> try rfl
        rename_i b off
        dsimp only
        cases fieldLayout? p.tags sty fld with
        | none => rfl
        | some pair =>
          rcases pair with ⟨foff, fty⟩
          dsimp only [bind, Option.bind]
          cases readPlace p.tags m [] w b (Int64.ofInt (off.toInt + foff)) fty <;> rfl
      · cases w <;> cases v <;> try rfl
        simp only [redexReadOnly, foldExprAccess]
        split <;> first | rfl | (split <;> simp [placeRead])
    | lval | structVal => exact .stuck rfl rfl
  | @derefL e _ ih =>
    apply Scoped.det (hd := rfl) rfl
    apply ih
    intro res
    cases res with
    | rval v ty =>
      let place : Option ExprRes := do
        let .ptr elem := ty.unqual | none
        let .ptr b off := v | none
        return .lval b off elem
      apply Scoped.choose place (fun r => .ret r fs) (hr := by cases v <;> rfl) (next := fun r => next r)
      rw [C99.Proof.stepDet_ret_cons_other _ _ _ _ _ (by simp) (by simp) (by simp)]
      dsimp only [stepExprPure, place]
      cases ty.unqual <;> cases v <;> rfl
    | lval | structVal => exact .stuck rfl rfl

private theorem Scoped.zero {p cfg ext es ctx env bs m os k}
    (h : Scoped p cfg ext 0 es ctx [] env bs m os k) :
    CheckedTree.Empty p cfg ext (.running (.expr es ctx []) env bs m os k) := by
  simpa only [atDepth_nil] using h [] (by simp [ReadGroups]) rfl

private theorem emptyScoped {p cfg ext es ctx env bs m os k}
    (h : CheckedTree.Empty p cfg ext (.running (.expr es ctx []) env bs m os k)) :
    Scoped p cfg ext 0 es ctx [] env bs m os k := by
  intro gs _ len
  rw [List.eq_nil_of_length_eq_zero len, atDepth_nil]
  exact h

private theorem CheckedTree.chooseEmpty {p cfg ext s} {α : Type}
    (x : Option α) (target : α → RunState)
    (hd : stepDet p cfg s = x.map (fun a => .next (target a))) (hf : preservesEmptyGroups p.tags s)
    (next : ∀ a, CheckedTree.Empty p cfg ext (target a)) : CheckedTree.Empty p cfg ext s := by
  cases x with
  | some a => exact .detEmpty hd hf (next a)
  | none =>
    refine .step (advance_flat hf) fun _ tick => ?_
    cases tick <;> rename_i hs <;> rw [hd] at hs <;> cases hs
    exact .step rfl fun _ tick => (C99.Proof.step_not_ub tick).elim

/-- A string literal at a return leaf may allocate a fresh global block. It
runs after the condition that selects this branch has finished. -/
private inductive QueryReturn : CExpr → Prop where
  | query {e} : Query .rval e → QueryReturn e
  | literal {s} : QueryReturn (.strLit s)
  | paren {e} : QueryReturn e → QueryReturn (.paren e)
  | cond {c t f} : Query .rval c → QueryReturn t → QueryReturn f → QueryReturn (.cond c t f)

def queryReturn : CExpr → Bool
  | .strLit _ => true
  | .paren e => queryReturn e
  | .cond c t f => queryExpr .rval c && queryReturn t && queryReturn f
  | e => queryExpr .rval e

private theorem QueryReturn.of_test {e} (h : queryReturn e) : QueryReturn e := by
  fun_induction queryReturn <;> (try simp_all [Bool.and_eq_true])
  all_goals first
    | exact .literal
    | exact .paren (by assumption)
    | exact .cond (Query.of_test h.1.1) (by assumption) (by assumption)
    | exact .query (Query.of_test h)

/-- Instructions supported in finite, single-block queries. Each store evaluates
its two read-only operands in the real memory before modifying its destination. -/
private inductive QueryStmt : CStmt → Prop where
  | nop : QueryStmt .nop
  | decl {d : VarDecl} : d.isStatic = false → d.init? = none → QueryStmt (.decl d)
  | decls {d : VarDecl} : d.isStatic = false → d.init? = none → QueryStmt (.decls [d])
  | ret {e} : QueryReturn e → QueryStmt (.returnStmt (some e))
  | assign {l r} : Query .lval l → Query .rval r → QueryStmt (.expr (.assign .eq l r))
  | guard {c t} : Query .rval c → QueryStmt t → QueryStmt (.ifStmt c t none)

/-- Check the whole sequence of reachable expression shapes, including both
possible outcomes of every condition and every store's address and value. -/
def queryStmt : CStmt → Bool
  | .nop => true
  | .decl d | .decls [d] => !d.isStatic && d.init?.isNone
  | .returnStmt (some e) => queryReturn e
  | .expr (.assign .eq l r) => queryExpr .lval l && queryExpr .rval r
  | .ifStmt c t none => queryExpr .rval c && queryStmt t
  | _ => false

private theorem QueryStmt.of_test {s} (h : queryStmt s) : QueryStmt s := by
  fun_induction queryStmt <;> (try simp_all [Bool.and_eq_true]) <;> constructor <;>
    solve_by_elim [Query.of_test, QueryReturn.of_test, And.left, And.right]

private def PublicReturn (k : Cont) (rt : CTy) : Prop :=
  k.topRetTy = rt ∧ ∀ m bs, ∃ re rb m',
    unwindReturn m bs k = some (re, rb, rt, m', [], .returnVal, .stop rt)

private theorem PublicReturn.stmts {k rt} (h : PublicReturn k rt) (ss) : PublicReturn (.stmts ss k) rt := h

private theorem PublicReturn.blockEnd {k rt} (h : PublicReturn k rt) (e bs) : PublicReturn (.blockEnd e bs k) rt :=
  ⟨h.1, fun m bs' => h.2 (m.freeStack bs') bs⟩

/-- Return types handled by the field-query certificate. -/
def queryResult (rt : CTy) : Bool := match rt.unqual with | .int _ | .ptr _ => true | _ => false

private theorem result_nonvoid {rt} (h : queryResult rt) : rt.isVoid = false := by
  cases ht : rt.unqual <;> simp_all [CTy.isVoid, queryResult]

private theorem retStop {p cfg ext rt v env bs m os}
    (hrt : queryResult rt) : CheckedTree.Empty p cfg ext
      (.running (.expr (.ret (.rval v rt) []) .returnVal []) env bs m os (.stop rt)) := by
  have hv := result_nonvoid hrt
  apply CheckedTree.chooseEmpty (castVal m rt v) (fun cv => .returned cv (m.freeStack bs) os)
    (hf := by cases v <;> rfl) (next := fun _ => .returned)
  cases v <;> unfold stepDet <;> simp [Cont.topRetTy, unwindReturn, hv]

private theorem PublicReturn.result {p cfg ext rt k} (h : PublicReturn k rt) (hrt : queryResult rt)
    (rv env bs m os) : CheckedTree.Empty p cfg ext (.running (.expr (.ret rv []) .returnVal []) env bs m os k) := by
  have hv := result_nonvoid hrt
  obtain ⟨re, rb, mf, unwind⟩ := h.2 m bs
  cases rv with
  | rval v ty =>
    apply CheckedTree.chooseEmpty (castVal m rt v)
      (fun cv => .running (.expr (.ret (.rval cv rt) []) .returnVal []) re rb mf os (.stop rt))
      (hf := by cases v <;> rfl) (next := fun _ => retStop hrt)
    cases v <;> unfold stepDet <;> simp [h.1, hv, unwind]
  | lval | structVal =>
    apply CheckedTree.chooseEmpty (none : Option Empty) (fun a => nomatch a)
      (hf := by rfl) (next := fun a => nomatch a)
    unfold stepDet
    simp only [h.1, Option.map_none] <;> cases ht : rt.unqual <;> simp_all [queryResult]

private theorem QueryReturn.run {p cfg ext rt k e} (cert : QueryReturn e) (ret : PublicReturn k rt)
    (hrt : queryResult rt) {env bs m os} :
    CheckedTree.Empty p cfg ext (.running (.expr (.eval .rval e []) .returnVal []) env bs m os k) := by
  induction cert with
  | query he => exact Scoped.zero (he.eval (fun r => emptyScoped (ret.result hrt r _ _ _ _)))
  | paren _ ih => exact .detEmpty rfl rfl ih
  | @literal str =>
    refine .step (advance_flat (by rfl)) fun _ tick => ?_
    have hd : stepDet p cfg (.running (.expr (.eval .rval (.strLit str) []) .returnVal []) env bs m os k) =
        some (.allocStr str [] .returnVal [] env bs m os k) := rfl
    cases tick <;> rename_i hstep <;> first
      | (rw [hd] at hstep; cases hstep)
      | skip
    exact ret.result hrt _ _ _ _ _
  | @cond c t f hc _ _ iht ihf =>
    apply Scoped.zero
    apply Scoped.det (hd := rfl) rfl
    apply hc.eval
    intro rv
    cases rv with
    | rval v ty =>
      apply Scoped.choose (isTruthy v) (fun b => .eval .rval (if b then t else f) [])
        (hr := by cases v <;> rfl)
      · cases v <;> rfl
      · intro b
        cases b with
        | false => exact emptyScoped ihf
        | true => exact emptyScoped iht
    | lval | structVal => exact .stuck rfl rfl

private theorem Query.assign {p cfg ext l r env bs m os k} (lhs : Query .lval l) (rhs : Query .rval r)
    (next : ∀ mf, CheckedTree.Empty p cfg ext (.running (.stmt .nop) env bs mf os k)) :
    CheckedTree.Empty p cfg ext (.running (.expr (.eval .rval (.assign .eq l r) []) .discard []) env bs m os k) := by
  apply Scoped.zero
  apply Scoped.det (hd := rfl) rfl
  apply lhs.eval
  intro lr
  cases lr with
  | rval v ty => exact .stuck (by cases v <;> rfl) (by cases v <;> rfl)
  | structVal => exact .stuck rfl rfl
  | lval b off ty =>
    apply Scoped.det (hd := rfl) rfl
    apply rhs.eval
    intro rv gs reads len
    obtain ⟨gs', advance, _, hx⟩ := scoped_history (p := p) (cfg := cfg) (ctx := .discard)
      (env := env) (bs := bs) (m := m) (os := os) (k := k) (mods := [])
      (es := .ret rv [.assignRhsF .eq b off ty]) (Or.inr rfl)
      (show depthAfter _ gs.length = 0 by cases rv <;> simpa [depthAfter] using congrArg (· - 1) len) reads
    rw [List.eq_nil_of_length_eq_zero hx] at advance
    have ok := advanceAt (ctx := ExprCtx.discard) (mods := []) (bs := bs) (os := os) (k := k) advance
    rw [atDepth_nil] at ok
    refine .step ok fun t tick => ?_
    have hd : stepDet p cfg (.running (.expr (.ret rv [.assignRhsF .eq b off ty]) .discard []) env bs m os k) =
      (writePlace p.tags m b off ty rv).map (fun (result, m') => .next (.running
        (.expr (.ret result []) .discard [⟨b, off, sizeofTy p.tags ty⟩]) env bs m' os k)) := by
      rw [C99.Proof.stepDet_ret_cons_other _ _ _ _ _ (by simp) (by simp) (by simp)]
      generalize hw : writePlace p.tags m b off ty rv = result
      cases rv <;> first
        | (change ((writePlace p.tags m b off ty _).bind _).map _ = result.map _; rw [hw]; cases result <;> rfl)
        | (rw [← hw]; rfl)
    cases hw : writePlace p.tags m b off ty rv with
    | none =>
      rw [hw] at hd
      cases tick <;> rename_i hstep <;> rw [hd] at hstep <;> cases hstep
      exact .step rfl fun _ tick => (C99.Proof.step_not_ub tick).elim
    | some pair =>
      rcases pair with ⟨res, mf⟩
      rw [hw] at hd
      cases tick <;> rename_i hstep <;> rw [hd] at hstep <;> cases hstep
      apply CheckedTree.detEmpty (out := .running (.stmt .nop) env bs mf os k)
        (flatStep := by cases res <;> rfl) (next := next mf)
      cases res with
      | rval v _ => cases v <;> rfl
      | lval | structVal => rfl

private theorem QueryStmt.run {p cfg ext rt s} (cert : QueryStmt s) (hrt : queryResult rt)
    {env bs m os k} (ret : PublicReturn k rt)
    (next : ∀ e bs' mf, CheckedTree.Empty p cfg ext (.running (.stmt .nop) e bs' mf os k)) :
    CheckedTree.Empty p cfg ext (.running (.stmt s) env bs m os k) := by
  induction cert generalizing env bs m k with
  | nop => exact next _ _ _
  | @decl d hd hi | @decls d hd hi =>
    first | apply CheckedTree.detEmpty (hd := by rfl) (flatStep := by trivial) | skip
    apply CheckedTree.localNone (d := d) (rest := []) (env := env) (blks := bs) (m := m) (os := os) (k := k)
      (hd := by unfold stepDet; simp [hd, hi]) (hf := by trivial)
    intro _ _ _ _ _ _ _
    exact .detEmpty rfl trivial (next _ _ _)
  | ret he =>
    apply CheckedTree.detEmpty (hd := by rfl) (flatStep := by trivial)
    exact he.run ret hrt
  | assign hl hr =>
    apply CheckedTree.detEmpty (hd := by rfl) (flatStep := by trivial)
    exact hl.assign hr (fun mf => next _ _ mf)
  | @guard c t hc _ ih =>
    apply CheckedTree.detEmpty (hd := by rfl) (flatStep := by trivial)
    apply Scoped.zero
    apply hc.eval
    intro rv
    apply emptyScoped
    cases rv with
    | rval v ty =>
      apply CheckedTree.chooseEmpty (isTruthy v) (fun b => .running (.stmt (if b then t else .nop)) env bs m os k)
        (hf := by cases v <;> rfl)
      · cases v <;> rfl
      · intro b; cases b with
        | false => exact next _ _ _
        | true => exact ih ret next
    | lval | structVal => exact .chooseEmpty (none : Option Empty) (fun a => nomatch a) rfl rfl (fun a => nomatch a)

private theorem runList {p cfg ext rt} (hrt : queryResult rt) (ss : List CStmt)
    (cert : ∀ s ∈ ss, QueryStmt s) {env bs m os k} (ret : PublicReturn k rt)
    (next : ∀ e bs' mf, CheckedTree.Empty p cfg ext (.running (.stmt .nop) e bs' mf os k)) :
    CheckedTree.Empty p cfg ext (.running (.stmt .nop) env bs m os (.stmts ss k)) := by
  induction ss generalizing env bs m with
  | nil => exact .detEmpty rfl trivial (next _ _ _)
  | cons s ss ih =>
    apply CheckedTree.detEmpty (hd := by rfl) (flatStep := by trivial)
    apply (cert s (by simp)).run hrt (ret.stmts ss)
    intro e b m'
    exact ih (fun s mem => cert s (List.mem_cons_of_mem _ mem))

/-- Check every executed branch of a finite query with independent source
certificates. Inputs, reachable field addresses and stored values are unrestricted. -/
theorem noConflict_queryBlock {p cfg ext fn sym gEnv args m os s} {ss : List CStmt}
    (hfn : p.fns sym = some fn) (hproto : p.fnProtos sym = some (fn.retTy, fn.params.map (·.ty), fn.variadic))
    (hbody : fn.body = .block ss) (hrt : queryResult fn.retTy)
    (checked : ss.all queryStmt) (hcall : C99.Spec.callState p gEnv m os sym args = some s) :
    NoConflict p cfg ext s := by
  have cert (stmt) (mem : stmt ∈ ss) := QueryStmt.of_test (List.all_eq_true.mp checked stmt mem)
  apply CheckedTree.publicCall hfn hproto hcall
  intro e bs m'
  rw [hbody]
  let k := Cont.callFrame gEnv [] fn.retTy (.block ss) [] .returnVal (.stop fn.retTy)
  have ret : PublicReturn k fn.retTy := ⟨rfl, fun m blks => ⟨_, _, _, rfl⟩⟩
  have done (env : Env) (b : List BlockId) (mf : Mem) : CheckedTree.Empty p cfg ext (.running (.stmt .nop) env b mf os k) :=
    .detEmpty rfl trivial (retStop hrt)
  cases ss with
  | nil => exact .detEmpty rfl trivial (done _ _ _)
  | cons hd tl =>
    have done' (env : Env) (b : List BlockId) (mf : Mem) :
        CheckedTree.Empty p cfg ext (.running (.stmt .nop) env b mf os (.blockEnd e bs k)) :=
      .detEmpty rfl trivial (done _ _ _)
    cases tl with
    | nil => exact .detEmpty rfl trivial ((cert hd (by simp)).run hrt (ret.blockEnd e bs) done')
    | cons h t =>
      apply CheckedTree.detEmpty (hd := by rfl) (flatStep := by trivial)
      apply (cert hd (by simp)).run hrt ((ret.blockEnd e bs).stmts (h :: t))
      intro _ _ _
      exact runList hrt _ (fun s mem => cert s (List.mem_cons_of_mem _ mem)) (ret.blockEnd e bs) done'

end C99.Sem.BinarySequencing
