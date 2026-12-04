import C99.Proof.Sequencing

/-! Computable certificates for arithmetic leaf functions under operand-history checking. -/

namespace C99.Sem.BinarySequencing

open Machine

/-- All redexes in this finite execution tree are read-only. A malformed input
may reach ordinary UB. Absence of sequencing conflicts is independent of that. -/
inductive ReadTree (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) : RunState → Prop where
  | step {s} (read : redexReadOnly p cfg s) (next : ∀ t, Sem.Step p cfg ext s t → ReadTree p cfg ext t) :
      ReadTree p cfg ext s

theorem ReadTree.noConflict {p cfg ext s} (h : ReadTree p cfg ext s) : NoConflict p cfg ext s := by
  apply noConflict_of_readOnly
  intro t tr
  have ht : ReadTree p cfg ext t := by
    induction tr with
    | refl => exact h
    | tail _ tick ih => obtain ⟨_, next⟩ := ih; exact next _ tick
  obtain ⟨read, _⟩ := ht
  exact read

private theorem ReadTree.ub {p cfg ext} : ReadTree p cfg ext .ub :=
  .step rfl fun _ h => (C99.Proof.step_not_ub h).elim

private theorem ReadTree.returned {p cfg ext v m os} : ReadTree p cfg ext (.returned v m os) :=
  .step rfl fun _ h => (C99.Proof.step_not_returned h).elim

private theorem ReadTree.det {p cfg ext s t} (hd : stepDet p cfg s = some (.next t))
    (hr : redexReadOnly p cfg s) (next : ReadTree p cfg ext t) : ReadTree p cfg ext s := by
  refine .step hr fun _ h => ?_
  cases h <;> rename_i hd' <;> rw [hd] at hd' <;> cases hd'
  exact next

private theorem ReadTree.stuck {p cfg ext s} (hd : stepDet p cfg s = none) (hr : redexReadOnly p cfg s) :
    ReadTree p cfg ext s := by
  refine .step hr fun _ h => ?_
  cases h <;> rename_i hd' <;> rw [hd] at hd' <;> cases hd'
  exact .ub

private theorem ReadTree.choose {p cfg ext s} {α : Type} (v : Option α) (target : α → RunState)
    (hd : stepDet p cfg s = v.map (fun a => .next (target a)))
    (hr : redexReadOnly p cfg s) (next : ∀ a, ReadTree p cfg ext (target a)) : ReadTree p cfg ext s := by
  cases v with
  | some a => exact .det hd hr (next a)
  | none => exact .stuck hd hr

/-- A syntax certificate for value expressions built from arithmetic and local
reads. All permitted branches and every possible value are covered. -/
inductive ScalarRead : CExpr → Prop where
  | lit {v k s radix tag} : ScalarRead (.lit v k s radix tag)
  | var {name} : ScalarRead (.var name)
  | paren {e} : ScalarRead e → ScalarRead (.paren e)
  | unary {e op} : ScalarRead e → ScalarRead (.unary op e)
  | cast {e ty} : ScalarRead e → ScalarRead (.cast ty e)
  | binary {l r op} : ScalarRead l → ScalarRead r → ScalarRead (.binary op l r)
  | cond {c t f} : ScalarRead c → ScalarRead t → ScalarRead f → ScalarRead (.cond c t f)

/-- Decide the supported expression fragment directly on the translated AST. -/
def scalarRead : CExpr → Bool
  | .var _ | .lit .. => true
  | .paren e | .unary _ e | .cast _ e => scalarRead e
  | .binary _ l r => scalarRead l && scalarRead r
  | .cond c t f => scalarRead c && scalarRead t && scalarRead f
  | _ => false

theorem ScalarRead.of_test {e} (h : scalarRead e) : ScalarRead e := by
  fun_induction scalarRead <;> simp_all [Bool.and_eq_true] <;> constructor <;> assumption

private theorem variableRead {p cfg env m name fs ctx mods bs os k} :
    redexReadOnly p cfg (.running (.expr (.eval .rval (.var name) fs) ctx mods) env bs m os k) := by
  simp only [redexReadOnly, foldExprAccess]
  cases h : env.lookup name with
  | none => rfl
  | some v =>
    rcases v with ⟨b, ty⟩
    simp only [Access.ofPlace]
    split <;> try rfl
    split <;> split <;> rfl

/-- Evaluate the certified expression to its surrounding continuation. The
certificate holds for arbitrary memory, values, run-time types and environments. -/
theorem ScalarRead.eval {p cfg ext e} (he : ScalarRead e) {env m bs os k ctx fs}
    (next : ∀ v, ReadTree p cfg ext (.running (.expr (.ret v fs) ctx []) env bs m os k)) :
    ReadTree p cfg ext (.running (.expr (.eval .rval e fs) ctx []) env bs m os k) := by
  induction he generalizing fs with
  | lit => exact .det rfl rfl (next _)
  | var =>
    rename_i name
    let lookup : Option ExprRes :=
      match env.lookup name with
      | some (b, ty) => readPlace p.tags m [] .rval b 0 ty
      | none => match enumConst? p.tags name with
        | some ev => some (.rval (ofIntCast .i32 ev) (.int .i32))
        | none => (p.fnProtos name).map fun (r, ps, va) => .rval (.fnPtr name) (.fnPtr r ps va)
    apply ReadTree.choose lookup (fun r => .running (.expr (.ret r fs) ctx []) env bs m os k) _ variableRead next
    change ((stepExprPure p cfg env m [] (.eval .rval (.var name) fs)).map _) = _
    dsimp only [stepExprPure, lookup]
    cases h : env.lookup name with
    | some v => rcases v with ⟨b, ty⟩; simp only [Option.map_map, Function.comp_def]
    | none => cases enumConst? p.tags name <;> first | rfl | simp only [Option.map_map, Function.comp_def]
  | paren _ ih => exact .det rfl rfl (ih next)
  | @unary e op _ ih =>
    apply ReadTree.det (hd := rfl) rfl
    apply ih
    intro res
    cases res with
    | rval v ty =>
      exact .choose (evalUnary op v) (fun (rv, rt) => .running (.expr (.ret (.rval rv rt) fs) ctx []) env bs m os k)
        (by cases v <;> dsimp only [stepDet, stepExprPure] <;> simp only [Option.map_map, Function.comp_def])
        (by cases v <;> rfl) (fun _ => next _)
    | lval | structVal => exact .stuck rfl rfl
  | @cast e ty _ ih =>
    apply ReadTree.det (hd := rfl) rfl
    apply ih
    intro res
    cases res with
    | rval v _ =>
      exact .choose (castVal m ty v) (fun rv => .running (.expr (.ret (.rval rv ty) fs) ctx []) env bs m os k)
        (by cases v <;> dsimp only [stepDet, stepExprPure] <;> simp only [Option.map_map, Function.comp_def])
        (by cases v <;> rfl) (fun _ => next _)
    | lval | structVal => exact .stuck rfl rfl
  | @binary l r op _ _ ihl ihr =>
    cases h : readsThenModifies l r with
    | true =>
      exact .stuck (by unfold stepDet stepExprPure; simp [h]) rfl
    | false =>
      apply ReadTree.det (t := .running (.expr (.eval .rval l (.binLhsF op r :: fs)) ctx []) env bs m os k)
        (hd := by unfold stepDet stepExprPure; simp [h]) rfl
      apply ihl
      intro lv
      cases lv with
      | rval v1 t1 =>
        apply ReadTree.det (t := .running (.expr (.eval .rval r (.binRhsF op v1 t1 :: fs)) ctx []) env bs m os k)
          (hd := by cases v1 <;> rfl) (by cases v1 <;> rfl)
        apply ihr
        intro rv
        cases rv with
        | rval v2 t2 =>
          exact .choose (applyBinary cfg p.tags m op v1 t1 v2 t2)
            (fun (v, ty) => .running (.expr (.ret (.rval v ty) fs) ctx []) env bs m os k)
            (by cases v2 <;> dsimp only [stepDet, stepExprPure] <;> simp only [Option.map_map, Function.comp_def])
            (by cases v2 <;> rfl) (fun _ => next _)
        | lval | structVal => exact .stuck rfl rfl
      | lval | structVal => exact .stuck rfl rfl
  | @cond c t f _ _ _ ihc iht ihf =>
    apply ReadTree.det (hd := rfl) rfl
    apply ihc
    intro rv
    cases rv with
    | rval v ty =>
      apply ReadTree.choose (isTruthy v) (fun b => .running (.expr (.eval .rval (if b then t else f) fs) ctx []) env bs m os k)
        (hr := by cases v <;> rfl)
      · cases v <;> rfl
      · intro b
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ihf next
        · exact iht next
    | lval | structVal => exact .stuck rfl rfl

private theorem ReadTree.call {p cfg ext s sym fnTy args fs ctx env blks m os k fn}
    (hd : stepDet p cfg s = some (.callFn sym fnTy args fs ctx env blks m os k))
    (hfn : p.fns sym = some fn) (read : redexReadOnly p cfg s)
    (next : ∀ e bs m', ReadTree p cfg ext
      (.running (.stmt fn.body) e bs m' os (.callFrame env blks fn.retTy fn.body fs ctx k))) :
    ReadTree p cfg ext s := by
  refine .step read fun _ tick => ?_
  cases tick with
  | call_internal hd' hf _ _ => rw [hd] at hd'; cases hd'; rw [hfn] at hf; cases hf; exact next _ _ _
  | call_internal_ub => exact .ub
  | call_ext hd' hf | call_ext_ub hd' hf => rw [hd] at hd'; cases hd'; rw [hfn] at hf; cases hf
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

private theorem ReadTree.local {p cfg ext s d init rest env blks m os k}
    (hd : stepDet p cfg s = some (.allocLocal d init rest env blks m os k)) (hr : redexReadOnly p cfg s)
    (next : ∀ b m', ReadTree p cfg ext (.running (.stmt (.decls rest)) ((d.name, b, d.ty) :: env) (b :: blks) m' os k)) :
    ReadTree p cfg ext s := by
  refine .step hr fun _ tick => ?_
  cases tick with
  | localDecl hd' _ _ _ _ _ => rw [hd] at hd'; cases hd'; exact next _ _
  | localDecl_ub => exact .ub
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | call_internal hd' | call_internal_ub hd'
  | call_ext hd' | call_ext_ub hd' => rw [hd] at hd'; cases hd'

private theorem readPublicCall {p cfg ext fn sym gEnv args m os s}
    (hfn : p.fns sym = some fn) (hproto : p.fnProtos sym = some (fn.retTy, fn.params.map (·.ty), fn.variadic))
    (hcall : C99.Spec.callState p gEnv m os sym args = some s)
    (body : ∀ e bs m', ReadTree p cfg ext
      (.running (.stmt fn.body) e bs m' os (.callFrame gEnv [] fn.retTy fn.body [] .returnVal (.stop fn.retTy)))) :
    NoConflict p cfg ext s := by
  apply ReadTree.noConflict
  simp only [C99.Spec.callState, hproto, bind, Option.bind] at hcall
  cases hr : args.reverse with
  | nil => rw [hr] at hcall; cases hcall; exact .call rfl hfn rfl body
  | cons v rest => rw [hr] at hcall; cases hcall; cases v <;> exact .call rfl hfn rfl body

/-- A straight-line integer query may initialize a fresh local and return the
result of another read-only expression. Stack allocation and arbitrary input
values are covered by the certificate. -/
theorem noConflict_scalarLocalReturn {p cfg ext fn sym gEnv args m os s} {d : VarDecl} {init ret ik}
    (hfn : p.fns sym = some fn) (hproto : p.fnProtos sym = some (fn.retTy, fn.params.map (·.ty), fn.variadic))
    (hbody : fn.body = .block [.decl d, .returnStmt (some ret)])
    (hlocal : d.isStatic = false) (hi : d.init? = some (.expr init)) (hrt : fn.retTy.unqual = .int ik)
    (initRead : ScalarRead init) (retRead : ScalarRead ret)
    (hcall : C99.Spec.callState p gEnv m os sym args = some s) : NoConflict p cfg ext s := by
  apply readPublicCall hfn hproto hcall
  intro e bs m'
  rw [hbody]
  apply ReadTree.det (hd := rfl) rfl
  apply ReadTree.det (hd := rfl) rfl
  let k := Cont.stmts [.returnStmt (some ret)]
    (.blockEnd e bs (.callFrame gEnv [] fn.retTy (.block [.decl d, .returnStmt (some ret)]) [] .returnVal (.stop fn.retTy)))
  apply ReadTree.det (t := .running (.expr (.eval .rval init []) (.varInit d []) []) e [] m' os k)
    (hd := by unfold stepDet; simp [hlocal, hi, k]) rfl
  apply initRead.eval
  intro rv
  apply ReadTree.local (d := d) (init := some rv) (rest := []) (env := e) (blks := []) (m := m') (k := k)
    (hd := by cases rv with
    | rval v ty => cases v <;> rfl
    | lval | structVal => rfl) (by cases rv with
    | rval v ty => cases v <;> rfl
    | lval | structVal => rfl)
  intro b m''
  apply ReadTree.det (hd := rfl) rfl
  apply ReadTree.det (hd := rfl) rfl
  apply ReadTree.det (hd := rfl) rfl
  apply retRead.eval
  intro res
  let cleaned := (m''.freeStack [b]).freeStack bs
  have hv : fn.retTy.isVoid = false := by simp [CTy.isVoid, hrt]
  cases res with
  | rval v ty =>
    apply ReadTree.choose (castVal m'' fn.retTy v) (fun cv => .running (.expr (.ret (.rval cv fn.retTy) []) .returnVal [])
      gEnv [] cleaned os (.stop fn.retTy))
    · cases v <;> unfold stepDet <;> simp [Cont.topRetTy, unwindReturn, hv, cleaned]
    · cases v <;> rfl
    · intro cv
      apply ReadTree.choose (castVal cleaned fn.retTy cv) (fun rv => .returned rv (cleaned.freeStack []) os)
      · cases cv <;> unfold stepDet <;> simp [Cont.topRetTy, unwindReturn, hv]
      · cases cv <;> rfl
      · exact fun _ => .returned
  | structVal =>
    exact .stuck (by unfold stepDet; simp [Cont.topRetTy, hrt]) rfl
  | lval => exact .stuck rfl rfl

end C99.Sem.BinarySequencing
