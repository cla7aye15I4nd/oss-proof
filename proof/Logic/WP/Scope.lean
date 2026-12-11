import Logic.WP.Call

/-!
# Lexical scopes (`Logic.WP.Scope`)

`Stmt.scope decls body` opens a lexical block whose locals shadow any outer locals of the same
names and are restored when control leaves the block (normally, by `break`, or by `continue`;
`return` leaves the function directly).

This file proves the rule for scopes whose locals are not address-taken (`wpA_scope`):
* entering the scope clears the declared names from the abstract environment and pushes their
  declared types;
* leaving the scope normally (`wpA_scope_skip`), by `break` (`wpA_scope_break`), or by `continue`
  (`wpA_scope_continue`) restores the shadowed names from the outer environment while keeping
  updates to outer locals;
* `return` inside the scope (`wpA_scope_ret`) passes straight through to the outer postcondition.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)

local stepindex Nat

private theorem unwindBreak_exitScope_nil (names : List String) (prevLoc curLoc : LocalEnv)
    (prevAddr curAddr : LocalAddrEnv) (prevTys curTys : LocalTyEnv) (body : Stmt)
    (rest : List ContItem) :
    Eval.unwindBreak (.exitScope [] names prevLoc prevAddr prevTys body :: rest)
      curLoc curAddr curTys =
    Eval.unwindBreak rest (Eval.restoreScopeLocals names prevLoc curLoc) prevAddr prevTys := by
  simp only [Eval.unwindBreak]
  cases Eval.unwindBreak rest (Eval.restoreScopeLocals names prevLoc curLoc) prevAddr prevTys <;> rfl

private theorem unwindContinue_exitScope_nil (names : List String) (prevLoc curLoc : LocalEnv)
    (prevAddr curAddr : LocalAddrEnv) (prevTys curTys : LocalTyEnv) (body : Stmt)
    (rest : List ContItem) :
    Eval.unwindContinue (.exitScope [] names prevLoc prevAddr prevTys body :: rest)
      curLoc curAddr curTys =
    Eval.unwindContinue rest (Eval.restoreScopeLocals names prevLoc curLoc) prevAddr prevTys := by
  simp only [Eval.unwindContinue]
  cases Eval.unwindContinue rest (Eval.restoreScopeLocals names prevLoc curLoc) prevAddr prevTys <;> rfl

private theorem tys_pushLocalTys {decls : List LocalDecl} {tysL : List (String × CTy)}
    {tys : LocalTyEnv} (htys : ∀ x, tys[x]? = tysL.lookup x) (x : String) :
    (Eval.pushLocalTys decls tys)[x]? = (decls.map (fun d => (d.name, d.ty)) ++ tysL).lookup x := by
  rw [pushLocalTys_getElem?, htys, lookup_append_eq]
  cases List.lookup x (decls.map fun d => (d.name, d.ty)) <;> rfl

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

/-- Exit postcondition of a non-address-taken lexical scope whose declared names are `names` and
body is `body`:
* `return` goes directly to the outer postcondition `Q`;
* normal exit (`skip`), `break`, `continue`, and `goto` (to a label outside `body`) restore the
  outer shadowed bindings and continue with the outer continuation `k`. -/
def scopePost (prog : Program) (ext : ExtFn) (K : List ContItem) (c : Frame)
    (k : List ContItem) (tysL : List (String × CTy)) (env : AbsEnv) (blks : List BlockId)
    (names : List String) (body : Stmt) (Q : Stmt → Frame → IProp GF) : Stmt → Frame → IProp GF
  | .returnStmt e, fr' => Q (.returnStmt e) fr'
  | .skip, fr' =>
    iprop(∃ (env' : AbsEnv) (loc' : LocalEnv) (addr' : LocalAddrEnv) (tys' : LocalTyEnv)
      (sblks' : List BlockId),
      ⌜fr' = mkFrame c loc' addr' tys' sblks' ∧
        EnvAgree env' loc' ∧ ∀ b ∈ sblks', b ∈ blks⌝ ∗
      ▷ wpA prog ext K c .skip k tysL (env.restoreScope env' names) blks Q)
  | .breakStmt, fr' =>
    iprop(∃ (env' : AbsEnv) (loc' : LocalEnv) (addr' : LocalAddrEnv) (tys' : LocalTyEnv)
      (sblks' : List BlockId),
      ⌜fr' = mkFrame c loc' addr' tys' sblks' ∧
        EnvAgree env' loc' ∧ ∀ b ∈ sblks', b ∈ blks⌝ ∗
      wpA prog ext K c .breakStmt k tysL (env.restoreScope env' names) blks Q)
  | .continueStmt, fr' =>
    iprop(∃ (env' : AbsEnv) (loc' : LocalEnv) (addr' : LocalAddrEnv) (tys' : LocalTyEnv)
      (sblks' : List BlockId),
      ⌜fr' = mkFrame c loc' addr' tys' sblks' ∧
        EnvAgree env' loc' ∧ ∀ b ∈ sblks', b ∈ blks⌝ ∗
      wpA prog ext K c .continueStmt k tysL (env.restoreScope env' names) blks Q)
  | .gotoStmt lbl, fr' =>
    iprop(⌜stmtHasLabel lbl body = false⌝ ∗
      ∃ (env' : AbsEnv) (loc' : LocalEnv) (addr' : LocalAddrEnv) (tys' : LocalTyEnv)
        (sblks' : List BlockId),
        ⌜fr' = mkFrame c loc' addr' tys' sblks' ∧
          EnvAgree env' loc' ∧ ∀ b ∈ sblks', b ∈ blks⌝ ∗
        wpA prog ext K c (.gotoStmt lbl) k tysL (env.restoreScope env' names) blks Q)
  | _, _ => iprop(False)

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {env : AbsEnv}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-- **Lexical scope** whose locals are not address-taken. -/
theorem wpA_scope {decls : List LocalDecl} {body : Stmt}
    (hna : decls.all (fun d => !d.isAddressTaken) = true) :
    iprop(▷ ∀ K',
      wpA prog ext K' c body [] (decls.map (fun d => (d.name, d.ty)) ++ tysL)
        (env.clearVals (decls.map (·.name))) blks
        (scopePost prog ext K c k tysL env blks (decls.map (·.name)) body Q))
    ⊢ wpA prog ext K c (.scope decls body) k tysL env blks Q := by
  unfold wpA wpC
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  let names := decls.map (·.name)
  let K' := ContItem.exitScope [] names loc addr tys body :: (k ++ K)
  iapply wp_pure_step (s' := body)
    (fs' := { mkFrame c (Eval.clearScopeLocals names loc) addr (Eval.pushLocalTys decls tys) sblks
      with rest := [] ++ K' } :: rest)
    (fun o g m os => by
      simp only [stepStmt, allocStack, allocStackLocals_none_taken hna, List.nil_append]
      rfl)
  iintro !>
  iapply H $$ %K' %(Eval.clearScopeLocals names loc) %addr %(Eval.pushLocalTys decls tys) %sblks
    %(⟨tys_pushLocalTys hl.tys, envAgree_clearNames names hl.vals,
        addrEnvAgree_clearVals names hl.addrs, hl.stk⟩)
    %rest %Φ
  iintro %t %fr' Hq
  cases t with
  | returnStmt e =>
    unfold scopePost
    iapply wp_step_congr (s1 := .returnStmt e) (s2 := .returnStmt e)
      (fr1 := { fr' with rest := K' }) (fr2 := { fr' with rest := K })
      (rest1 := rest) (rest2 := rest) (Φ := Φ) (fun _ _ _ _ => rfl)
    iapply Hk $$ Hq
  | skip =>
    unfold scopePost wpA wpC
    icases Hq with ⟨%env', %loc', %addr', %tys', %sblks', %hf, Hw⟩
    obtain ⟨rfl, hag', hstk'⟩ := hf
    iapply wp_pure_step (s' := .skip)
      (fs' := { mkFrame c (Eval.restoreScopeLocals names loc loc') addr tys sblks'
        with rest := k ++ K } :: rest)
      (fun o g m os => by
        simp [stepStmt, K', mkFrame, freeStack_nil])
    iintro !>
    iapply Hw $$ %(Eval.restoreScopeLocals names loc loc') %addr %tys %sblks'
      %(⟨hl.tys, envAgree_restoreScope names hl.vals hag', hl.addrs, hstk'⟩)
      %rest %Φ Hk
  | breakStmt =>
    unfold scopePost wpA wpC
    icases Hq with ⟨%env', %loc', %addr', %tys', %sblks', %hf, Hw⟩
    obtain ⟨rfl, hag', hstk'⟩ := hf
    iapply wp_step_congr (s2 := .breakStmt)
      (fr2 := { mkFrame c (Eval.restoreScopeLocals names loc loc') addr tys sblks'
        with rest := k ++ K }) (rest2 := rest) (Φ := Φ)
      (fun o g m os => by
        simp only [stepStmt, K', mkFrame, unwindBreak_exitScope_nil])
    iapply Hw $$ %(Eval.restoreScopeLocals names loc loc') %addr %tys %sblks'
      %(⟨hl.tys, envAgree_restoreScope names hl.vals hag', hl.addrs, hstk'⟩)
      %rest %Φ Hk
  | continueStmt =>
    unfold scopePost wpA wpC
    icases Hq with ⟨%env', %loc', %addr', %tys', %sblks', %hf, Hw⟩
    obtain ⟨rfl, hag', hstk'⟩ := hf
    iapply wp_step_congr (s2 := .continueStmt)
      (fr2 := { mkFrame c (Eval.restoreScopeLocals names loc loc') addr tys sblks'
        with rest := k ++ K }) (rest2 := rest) (Φ := Φ)
      (fun o g m os => by
        simp only [stepStmt, K', mkFrame, unwindContinue_exitScope_nil])
    iapply Hw $$ %(Eval.restoreScopeLocals names loc loc') %addr %tys %sblks'
      %(⟨hl.tys, envAgree_restoreScope names hl.vals hag', hl.addrs, hstk'⟩)
      %rest %Φ Hk
  | gotoStmt lbl =>
    unfold scopePost wpA wpC
    icases Hq with ⟨%hnl, %env', %loc', %addr', %tys', %sblks', %hf, Hw⟩
    obtain ⟨rfl, hag', hstk'⟩ := hf
    iapply wp_step_congr (s1 := .gotoStmt lbl) (s2 := .gotoStmt lbl)
      (fr1 := { mkFrame c loc' addr' tys' sblks' with rest := K' })
      (fr2 := { mkFrame c (Eval.restoreScopeLocals names loc loc') addr tys sblks'
        with rest := k ++ K }) (rest1 := rest) (rest2 := rest) (Φ := Φ)
      (fun _ _ _ _ =>
        stepStmt_goto_congr rfl rfl rfl rfl rfl
          (resolveGoto_exitScope_nil_none (fr := mkFrame c loc' addr' tys' sblks') hnl))
    iapply Hw $$ %(Eval.restoreScopeLocals names loc loc') %addr %tys %sblks'
      %(⟨hl.tys, envAgree_restoreScope names hl.vals hag', hl.addrs, hstk'⟩)
      %rest %Φ Hk
  | seq _ _ | scope _ _ | setLocal _ _ | load _ _ _ | store _ _ _ | loadBitfield _ _ _ _
  | storeBitfield _ _ _ _ | sealLocal _ | call _ _ _ | ifElse _ _ _ | switchStmt _ _
  | switchCase _ _ _ | whileLoop _ _ | labelStmt _ _ =>
    unfold scopePost
    iexfalso; iexact Hq

variable {K' k' : List ContItem} {tysL' : List (String × CTy)} {env' : AbsEnv}
  {names : List String} {scopeBody : Stmt}

/-- Normal exit from a lexical scope: restore the shadowed outer names and continue. -/
theorem wpA_scope_skip :
    iprop(▷ wpA prog ext K c .skip k tysL (env.restoreScope env' names) blks Q)
    ⊢ wpA prog ext K' c .skip [] tysL' env' blks
        (scopePost prog ext K c k tysL env blks names scopeBody Q) := by
  refine .trans ?_ (wpA_exit .skip)
  unfold scopePost
  iintro H %loc' %addr' %tys' %sblks' %hl'
  iexists env', loc', addr', tys', sblks'
  isplitr
  · ipureintro; exact ⟨rfl, hl'.vals, hl'.stk⟩
  · iexact H

/-- `break` out of a lexical scope. -/
theorem wpA_scope_break :
    wpA prog ext K c .breakStmt k tysL (env.restoreScope env' names) blks Q
    ⊢ wpA prog ext K' c .breakStmt [] tysL' env' blks
        (scopePost prog ext K c k tysL env blks names scopeBody Q) := by
  refine .trans ?_ (wpA_exit .breakStmt)
  unfold scopePost
  iintro H %loc' %addr' %tys' %sblks' %hl'
  iexists env', loc', addr', tys', sblks'
  isplitr
  · ipureintro; exact ⟨rfl, hl'.vals, hl'.stk⟩
  · iexact H

/-- `continue` out of a lexical scope. -/
theorem wpA_scope_continue :
    wpA prog ext K c .continueStmt k tysL (env.restoreScope env' names) blks Q
    ⊢ wpA prog ext K' c .continueStmt [] tysL' env' blks
        (scopePost prog ext K c k tysL env blks names scopeBody Q) := by
  refine .trans ?_ (wpA_exit .continueStmt)
  unfold scopePost
  iintro H %loc' %addr' %tys' %sblks' %hl'
  iexists env', loc', addr', tys', sblks'
  isplitr
  · ipureintro; exact ⟨rfl, hl'.vals, hl'.stk⟩
  · iexact H

/-- `goto lbl` out of a lexical scope that does not contain `lbl`. -/
theorem wpA_scope_goto {lbl : String} (hnl : stmtHasLabel lbl scopeBody = false) :
    wpA prog ext K c (.gotoStmt lbl) k tysL (env.restoreScope env' names) blks Q
    ⊢ wpA prog ext K' c (.gotoStmt lbl) [] tysL' env' blks
        (scopePost prog ext K c k tysL env blks names scopeBody Q) := by
  refine .trans ?_ (wpA_exit (.gotoStmt lbl))
  unfold scopePost
  iintro H %loc' %addr' %tys' %sblks' %hl'
  isplitr
  · ipureintro; exact hnl
  · iexists env', loc', addr', tys', sblks'
    isplitr
    · ipureintro; exact ⟨rfl, hl'.vals, hl'.stk⟩
    · iexact H

/-- Exit postcondition of a lexical scope with address-taken stack blocks `newBlks` and declared
names `names`:
* `return` goes directly to the outer postcondition `Q` (returning `newBlks ++ blks` in `fnPost`);
* normal exit (`skip`) returns ownership of `stackOwned newBlks` so `.exitScope` frees them,
  restores outer shadowed bindings, and continues with the outer continuation `k`. -/
def scopeTakenPost (prog : Program) (ext : ExtFn) (K : List ContItem) (c : Frame)
    (k : List ContItem) (tysL : List (String × CTy)) (env : AbsEnv) (blks newBlks : List BlockId)
    (names : List String) (Q : Stmt → Frame → IProp GF) : Stmt → Frame → IProp GF
  | .returnStmt e, fr' => Q (.returnStmt e) fr'
  | .skip, fr' =>
    iprop(∃ (env' : AbsEnv) (loc' : LocalEnv) (addr' : LocalAddrEnv) (tys' : LocalTyEnv)
      (sblks' : List BlockId),
      ⌜fr' = mkFrame c loc' addr' tys' sblks' ∧
        EnvAgree env' loc' ∧ ∀ b ∈ sblks', b ∈ newBlks ++ blks⌝ ∗
      lift (stackOwned newBlks) ∗
      ▷ wpA prog ext K c .skip k tysL (env.restoreScope env' names) blks Q)
  | _, _ => iprop(False)

private theorem updateAddrs_vals_eq (tags : TypeEnv) :
    ∀ (ds : List LocalDecl) (bs : List BlockId) (e : AbsEnv),
      (updateAddrs tags ds bs e).vals = e.vals
  | [], _, _ => rfl
  | d :: rest, bs, e => by
    simp only [updateAddrs]
    cases htk : d.isAddressTaken with
    | false => exact updateAddrs_vals_eq tags rest bs e
    | true =>
      cases bs with
      | nil => rfl
      | cons b rb =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact (updateAddrs_vals_eq tags rest rb (e.updateAddr d.name b _)).trans rfl

/-- **Lexical scope with address-taken locals.** Allocates stack blocks `newBlks` for all
address-taken declarations in `decls`, hands `stackLocalsHeap` to the body, and frees `newBlks`
on normal exit. -/
theorem wpA_scope_taken {decls : List LocalDecl} {body : Stmt}
    (hfit : localsFit prog.tags decls) :
    iprop(▷ ∀ (newBlks : List BlockId) (K' : List ContItem),
      ⌜newBlks.length = (decls.filter (·.isAddressTaken)).length⌝ -∗
      lift (stackLocalsHeap prog.tags decls newBlks) -∗
      wpA prog ext K' c body [] (decls.map (fun d => (d.name, d.ty)) ++ tysL)
        (updateAddrs prog.tags decls newBlks (env.clearVals (decls.map (·.name))))
        (newBlks ++ blks)
        (scopeTakenPost prog ext K c k tysL env blks newBlks (decls.map (·.name)) Q))
    ⊢ wpA prog ext K c (.scope decls body) k tysL env blks Q := by
  unfold wpA wpC
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  let names := decls.map (·.name)
  iapply fupd_wp
  imod (show ⊢ iprop(|==> ownFrag (GF := GF) Heaplet.empty) from
    iOwn_unit (F := HeapF) (γ := CGS.γ (GF := GF)) (ε := UORA.unit)) with Hemp
  imodintro
  iapply wp_step_frag (fun _ => True) (fun h => h = Heaplet.empty)
    (fun e' h' => ∃ (addr' : LocalAddrEnv) (newBlks : List BlockId),
      e' = .run body
        ({ mkFrame c (Eval.clearScopeLocals names loc) addr' (Eval.pushLocalTys decls tys)
            (newBlks.reverse ++ sblks)
           with rest := [] ++ (ContItem.exitScope newBlks.reverse names loc addr tys body :: (k ++ K)) } :: rest) ∧
      newBlks.length = (decls.filter (·.isAddressTaken)).length ∧
      stackLocalsHeap prog.tags decls newBlks h' ∧
      AddrEnvAgree (updateAddrs prog.tags decls newBlks (env.clearVals names)) addr')
    (by
      intro o σ h F _ hP hop
      subst hP
      have hhF : Heaplet.Holds σ.g σ.m F := by
        have hh := hop.2.1
        rwa [Heaplet.op_emp_left] at hh
      obtain ⟨addr', newBlks, m', hNew, halloc, hlen, haddr', hsh, hcNew, hh', hsd', hro'⟩ :=
        holds_allocStackLocals (tags := prog.tags) (base := o.base) hfit (idx := 0) (m := σ.m)
          (addr := addr) (blks := []) (env := env.clearVals names) (H := F)
          (addrEnvAgree_clearVals names hl.addrs) hhF
      have halloc' : allocStack prog.tags σ.m o decls addr = some (addr', newBlks.reverse, m') := by
        simpa [allocStack] using halloc
      refine ⟨_, ⟨σ.g, m', σ.os⟩, hNew, ?_,
        ⟨hcNew, hh', hop.2.2.1,
          (fun bs hbs => let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hro' b' bs hro⟩),
          hop.2.2.2.2⟩,
        Nat.le_of_eq hsd'.symm, addr', newBlks, rfl, hlen, hsh, haddr'⟩
      simp only [stepStmt, mkFrame, halloc', names]
      rfl)
  isplit
  · iapply reads_pure (fun _ => trivial)
  · isplitl [Hemp]
    · unfold lift; iexists Heaplet.empty; iframe; ipureintro; rfl
    iintro !> %e' %h' %hp Hfrag
    obtain ⟨addr', newBlks, rfl, hlen, hsh, haddr'⟩ := hp
    have hag' : EnvAgree (updateAddrs prog.tags decls newBlks (env.clearVals names))
        (Eval.clearScopeLocals names loc) := by
      intro name v hv
      rw [updateAddrs_vals_eq] at hv
      exact envAgree_clearNames names hl.vals name v hv
    have hstk' : ∀ b ∈ newBlks.reverse ++ sblks, b ∈ newBlks ++ blks := by
      intro b hb
      rcases List.mem_append.mp hb with h1 | h2
      · exact List.mem_append.mpr (.inl (List.mem_reverse.mp h1))
      · exact List.mem_append.mpr (.inr (hl.stk b h2))
    let K' := ContItem.exitScope newBlks.reverse names loc addr tys body :: (k ++ K)
    iapply H $$ %newBlks %K' %hlen [Hfrag]
      %(Eval.clearScopeLocals names loc) %addr' %(Eval.pushLocalTys decls tys)
      %(newBlks.reverse ++ sblks)
      %(⟨tys_pushLocalTys hl.tys, hag', haddr', hstk'⟩) %rest %Φ
    · unfold lift; iexists h'; iframe; ipureintro; exact hsh
    iintro %t %fr' Hq
    cases t with
    | returnStmt e =>
      unfold scopeTakenPost
      iapply wp_step_congr (s1 := .returnStmt e) (s2 := .returnStmt e)
        (fr1 := { fr' with rest := K' }) (fr2 := { fr' with rest := K })
        (rest1 := rest) (rest2 := rest) (Φ := Φ) (fun _ _ _ _ => rfl)
      iapply Hk $$ Hq
    | skip =>
      unfold scopeTakenPost wpA wpC
      icases Hq with ⟨%env', %loc', %addr'', %tys'', %sblks', %hf, Hown, Hw⟩
      obtain ⟨rfl, hag'', hstk''⟩ := hf
      let filtBlks := sblks'.filter (fun b => !(newBlks.reverse.contains b))
      have hfilt : ∀ b ∈ filtBlks, b ∈ blks := by
        intro b hb
        simp only [filtBlks, List.mem_filter, Bool.not_eq_true'] at hb
        rcases List.mem_append.mp (hstk'' b hb.1) with hIn | hOut
        · have hmem : b ∈ newBlks.reverse := List.mem_reverse.mpr hIn
          have hc : newBlks.reverse.contains b = true := List.contains_iff_mem.mpr hmem
          rw [hc] at hb; cases hb.2
        · exact hOut
      iapply wp_step_frag (fun _ => True) (stackOwned newBlks)
        (fun e' _ => e' = .run .skip
          ({ mkFrame c (Eval.restoreScopeLocals names loc loc') addr tys filtBlks
             with rest := k ++ K } :: rest))
        (by
          intro o σ h F _ hP hop
          obtain ⟨h1, hc1, hh1, hsd1, hro1⟩ :=
            holds_freeStack newBlks.reverse newBlks σ.m h hP hop.1 hop.2.1
              (fun b hb => .inl (List.mem_reverse.mp hb))
          refine ⟨_, ⟨σ.g, σ.m.freeStack newBlks.reverse, σ.os⟩, h1, ?_,
            ⟨hc1, hh1, hop.2.2.1,
              (fun bs hbs => let ⟨b', hro⟩ := hop.2.2.2.1 bs hbs; ⟨b', hro1 b' bs hro⟩),
              hop.2.2.2.2⟩,
            Nat.le_of_eq hsd1.symm, rfl⟩
          simp only [stepStmt, K', mkFrame, filtBlks]
          rfl)
      isplit
      · iapply reads_pure (fun _ => trivial)
      · isplitl [Hown]
        · iexact Hown
        iintro !> %e' %h' %heq -
        subst heq
        iapply Hw $$ %(Eval.restoreScopeLocals names loc loc') %addr %tys %filtBlks
          %(⟨hl.tys, envAgree_restoreScope names hl.vals hag'', hl.addrs, hfilt⟩)
          %rest %Φ Hk
    | breakStmt | continueStmt | seq _ _ | scope _ _ | setLocal _ _ | load _ _ _ | store _ _ _
    | loadBitfield _ _ _ _ | storeBitfield _ _ _ _ | sealLocal _ | call _ _ _ | ifElse _ _ _
    | switchStmt _ _ | switchCase _ _ _ | whileLoop _ _ | gotoStmt _ | labelStmt _ _ =>
      unfold scopeTakenPost
      iexfalso; iexact Hq

/-- Normal exit from an address-taken lexical scope: hands back `stackOwned newBlks` to be freed
and continues with the outer environment. -/
theorem wpA_scope_taken_skip {newBlks : List BlockId} :
    iprop(lift (stackOwned newBlks) ∗
      ▷ wpA prog ext K c .skip k tysL (env.restoreScope env' names) blks Q)
    ⊢ wpA prog ext K' c .skip [] tysL' env' (newBlks ++ blks)
        (scopeTakenPost prog ext K c k tysL env blks newBlks names Q) := by
  refine .trans ?_ (wpA_exit .skip)
  unfold scopeTakenPost
  iintro ⟨Hown, H⟩ %loc' %addr' %tys' %sblks' %hl'
  iexists env', loc', addr', tys', sblks'
  isplitr
  · ipureintro; exact ⟨rfl, hl'.vals, hl'.stk⟩
  · iframe

/-- `return e` under any postcondition `Q'` that accepts `F -∗ fnPost prog c R` on `return`
(such as `fnPost`, `scopePost`, or framed `seqPost`). -/
theorem wpA_ret_at_frame {e : Expr} {av av' : AbsVal} {F : IProp GF} {R : AbsVal → IProp GF}
    {Q' : Stmt → Frame → IProp GF}
    (hQ : ∀ fr, iprop(F -∗ fnPost prog c R (.returnStmt (some e)) fr) ⊢ Q' (.returnStmt (some e)) fr)
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(evalA prog env e av ∧ (F -∗ stackRes blks ∗ R av'))
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env blks Q' := by
  refine .trans ?_ wpA_return
  iintro H %loc %addr %tys %sblks %hl
  iapply hQ
  iintro Hf
  unfold fnPost evalA
  iexists av', blks
  isplitr
  · ipureintro; exact hl.stk
  · isplit
    · icases H with ⟨He, -⟩
      iapply reads_mono (GF := GF) (fun σ hφ => ?_) $$ He
      obtain ⟨sv, hev, hto⟩ := hφ loc addr hl.vals hl.addrs
      obtain ⟨sv', hcs, hto'⟩ := pureCast_sound hto hcast
      exact ⟨rfl, rfl, rfl, .inl ⟨some e, sv', rfl, by simp [returnVal?, mkFrame, hev, hcs], hto'⟩⟩
    · icases H with ⟨-, Hr⟩
      iapply Hr $$ Hf

/-- `return e` under any postcondition `Q'` that accepts `fnPost` on `return`. -/
theorem wpA_ret_at {e : Expr} {av av' : AbsVal} {R : AbsVal → IProp GF}
    {Q' : Stmt → Frame → IProp GF}
    (hQ : ∀ fr, fnPost prog c R (.returnStmt (some e)) fr ⊢ Q' (.returnStmt (some e)) fr)
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(evalA prog env e av ∧ (stackRes blks ∗ R av'))
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env blks Q' := by
  have hQ' : ∀ fr, iprop(emp -∗ fnPost prog c R (.returnStmt (some e)) fr) ⊢
      Q' (.returnStmt (some e)) fr :=
    fun fr => (sep_emp.mpr.trans (wand_elim .rfl)).trans (hQ fr)
  refine .trans ?_ (wpA_ret_at_frame hQ' hcast)
  iintro H
  isplit
  · icases H with ⟨He, -⟩; iexact He
  · icases H with ⟨-, Hr⟩; iintro _; iexact Hr

/-- `return;` under any postcondition `Q'` that accepts `F -∗ fnPost prog c R` on `return`. -/
theorem wpA_ret_void_at_frame {F : IProp GF} {R : AbsVal → IProp GF}
    {Q' : Stmt → Frame → IProp GF}
    (hQ : ∀ fr, iprop(F -∗ fnPost prog c R (.returnStmt none) fr) ⊢ Q' (.returnStmt none) fr)
    (hv : c.retTy.isVoid = true) :
    iprop(F -∗ stackRes blks ∗ R .void)
    ⊢ wpA prog ext K c (.returnStmt none) k tysL env blks Q' := by
  refine .trans ?_ wpA_return
  iintro H %loc %addr %tys %sblks %hl
  iapply hQ
  iintro Hf
  unfold fnPost
  iexists .void, blks
  isplitr
  · ipureintro; exact hl.stk
  · isplit
    · iapply reads_pure fun σ => ?_
      exact ⟨rfl, rfl, rfl, .inl ⟨none, .void, rfl, by simp [returnVal?, mkFrame, hv], rfl⟩⟩
    · iapply H $$ Hf

/-- `return;` under any postcondition `Q'` that accepts `fnPost` on `return`. -/
theorem wpA_ret_void_at {R : AbsVal → IProp GF} {Q' : Stmt → Frame → IProp GF}
    (hQ : ∀ fr, fnPost prog c R (.returnStmt none) fr ⊢ Q' (.returnStmt none) fr)
    (hv : c.retTy.isVoid = true) :
    iprop(stackRes blks ∗ R .void)
    ⊢ wpA prog ext K c (.returnStmt none) k tysL env blks Q' := by
  have hQ' : ∀ fr, iprop(emp -∗ fnPost prog c R (.returnStmt none) fr) ⊢
      Q' (.returnStmt none) fr :=
    fun fr => (sep_emp.mpr.trans (wand_elim .rfl)).trans (hQ fr)
  refine .trans ?_ (wpA_ret_void_at_frame hQ' hv)
  iintro H _; iexact H

/-! ## Control-flow segmentation (`wpA_cut`), local-variable framing, and framed loops -/

/-- `env'` agrees with `env` on every local variable outside `mods` and on all address-taken locals. -/
def envFrameExcept (mods : List String) (env env' : AbsEnv) : Prop :=
  (∀ x, x ∉ mods → env'.vals x = env.vals x) ∧ env'.addrs = env.addrs

theorem envFrameExcept_refl {mods : List String} {env : AbsEnv} :
    envFrameExcept mods env env := ⟨fun _ _ => rfl, rfl⟩

theorem envFrameExcept_vals {mods : List String} {env env' : AbsEnv}
    (h : envFrameExcept mods env env') {x : String} (hx : mods.contains x = false) :
    env'.vals x = env.vals x :=
  h.1 x (fun hm => by simp at hx; exact hx hm)

theorem envFrameExcept_addrs {mods : List String} {env env' : AbsEnv}
    (h : envFrameExcept mods env env') :
    env'.addrs = env.addrs := h.2

theorem envFrameExcept_update {mods : List String} {env env' : AbsEnv} {k : String} {v : AbsVal}
    (h : envFrameExcept mods env env') (hk : mods.contains k = true) :
    envFrameExcept mods env (env'.update k v) :=
  ⟨fun x hx => by
    have hne : x ≠ k := fun heq => hx (heq ▸ List.contains_iff_mem.mp hk)
    simp [AbsEnv.update, hne, h.1 x hx], h.2⟩

theorem envFrameExcept_clearVals {mods names : List String} {env env' : AbsEnv}
    (h : envFrameExcept mods env env') (hsub : names.all (mods.contains ·) = true) :
    envFrameExcept mods env (env'.clearVals names) :=
  ⟨fun x hx => by
    have hxn : x ∉ names := fun hm =>
      hx (List.contains_iff_mem.mp (List.all_eq_true.mp hsub x hm))
    simp [AbsEnv.clearVals, hxn, h.1 x hx], h.2⟩

theorem envFrameExcept_restoreScope {mods names : List String} {env outer inner : AbsEnv}
    (hOut : envFrameExcept mods env outer)
    (hIn : envFrameExcept (names ++ mods) outer inner) :
    envFrameExcept mods env (outer.restoreScope inner names) :=
  ⟨fun x hx => by
    simp only [AbsEnv.restoreScope]
    cases hc : names.contains x with
    | true => exact hOut.1 x hx
    | false =>
      have hxn : x ∉ names := by simp at hc; exact hc
      have hxm : x ∉ names ++ mods := by simp [hxn, hx]
      exact (hIn.1 x hxm).trans (hOut.1 x hx), hOut.2⟩

theorem envFrameExcept_mono {mods1 mods2 : List String} {env env' : AbsEnv}
    (h : envFrameExcept mods1 env env') (hsub : mods1.all (mods2.contains ·) = true) :
    envFrameExcept mods2 env env' :=
  ⟨fun x hx => h.1 x fun hm => hx (List.contains_iff_mem.mp (List.all_eq_true.mp hsub x hm)), h.2⟩

theorem envFrameExcept_trans {mods : List String} {e1 e2 e3 : AbsEnv}
    (h1 : envFrameExcept mods e1 e2) (h2 : envFrameExcept mods e2 e3) :
    envFrameExcept mods e1 e3 :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), h2.2.trans h1.2⟩

/-- Postcondition of a statement `s` cut from its continuation `k` with framed early-return
resource `F` and normal-exit join assertion `P`:
* normal exit (`skip`) establishes `P env'` while preserving `LocalsAre`;
* `return` receives `F` back (`F -∗ Q (.returnStmt e) fr'`);
* `goto lbl` (when `allowGoto`, i.e., `noExitScope k = true`) receives `F` back and continues with
  `wpA prog ext K c (.gotoStmt lbl) [] tysL env' blks Q`. -/
def seqPost (prog : Program) (ext : ExtFn) (K : List ContItem) (c : Frame)
    (tysL : List (String × CTy)) (blks : List BlockId) (allowGoto : Prop)
    (F : IProp GF) (P : AbsEnv → IProp GF) (Q : Stmt → Frame → IProp GF) :
    Stmt → Frame → IProp GF
  | .returnStmt e, fr' => iprop(F -∗ Q (.returnStmt e) fr')
  | .gotoStmt lbl, fr' =>
    iprop(⌜allowGoto⌝ ∗
      ∃ (env' : AbsEnv) (loc' : LocalEnv) (addr' : LocalAddrEnv) (tys' : LocalTyEnv)
        (sblks' : List BlockId),
        ⌜fr' = mkFrame c loc' addr' tys' sblks' ∧
          LocalsAre tysL env' blks loc' addr' tys' sblks'⌝ ∗
        (F -∗ wpA prog ext K c (.gotoStmt lbl) [] tysL env' blks Q))
  | .skip, fr' =>
    iprop(∃ (env' : AbsEnv) (loc' : LocalEnv) (addr' : LocalAddrEnv) (tys' : LocalTyEnv)
      (sblks' : List BlockId),
      ⌜fr' = mkFrame c loc' addr' tys' sblks' ∧
        LocalsAre tysL env' blks loc' addr' tys' sblks'⌝ ∗ P env')
  | _, _ => iprop(False)

/-- Normal exit of a cut statement establishes `seqPost` via `P env`. -/
theorem wpA_seq_cut_skip {Kout : List ContItem} {allowGoto : Prop} {F : IProp GF}
    {P : AbsEnv → IProp GF} :
    P env ⊢ wpA prog ext K c .skip [] tysL env blks (seqPost prog ext Kout c tysL blks allowGoto F P Q) := by
  refine .trans ?_ (wpA_exit .skip)
  unfold seqPost
  iintro Hp %loc %addr %tys %sblks %hl
  iexists env, loc, addr, tys, sblks
  isplitr
  · ipureintro; exact ⟨rfl, hl⟩
  · iexact Hp

/-- `goto lbl` out of a cut statement (whose outer continuation `k` satisfies `allowGoto`):
receives frame `F` back and continues with `wpA prog ext Kout c (.gotoStmt lbl) [] … Q`. -/
theorem wpA_seq_cut_goto {Kout : List ContItem} {lbl : String} {allowGoto : Prop}
    {F : IProp GF} {P : AbsEnv → IProp GF} (hallow : allowGoto) :
    iprop(F -∗ wpA prog ext Kout c (.gotoStmt lbl) [] tysL env blks Q)
    ⊢ wpA prog ext K c (.gotoStmt lbl) [] tysL env blks
        (seqPost prog ext Kout c tysL blks allowGoto F P Q) := by
  refine .trans ?_ (wpA_exit (.gotoStmt lbl))
  unfold seqPost
  iintro Hgoto %loc %addr %tys %sblks %hl
  isplitr
  · ipureintro; exact hallow
  · iexists env, loc, addr, tys, sblks
    isplitr
    · ipureintro; exact ⟨rfl, hl⟩
    · iexact Hgoto

/-- **Zero-step framed control-flow cut**: segment any statement `s` from its continuation `k` with
untouched frame `F` and join assertion `P : AbsEnv → IProp GF`. `F` stays out of `P`, is returned
to `k` on normal exit, and is returned to any early `return` or `goto` inside `s` through `seqPost`. -/
theorem wpA_cut {s : Stmt} (F : IProp GF) (P : AbsEnv → IProp GF) :
    iprop(F ∗
      (∀ K', wpA prog ext K' c s [] tysL env blks (seqPost prog ext K c tysL blks (noExitScope k = true) F P Q)) ∗
      (∀ env', F -∗ P env' -∗ wpA prog ext K c .skip k tysL env' blks Q))
    ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA wpC
  iintro ⟨Hf, H1, H2⟩ %loc %addr %tys %sblks %hl %rest %Φ Hk
  have heq : { mkFrame c loc addr tys sblks with rest := k ++ K } =
      { mkFrame c loc addr tys sblks with rest := [] ++ (k ++ K) } := rfl
  rw [heq]
  iapply H1 $$ %(k ++ K) %loc %addr %tys %sblks %hl %rest %Φ
  iintro %t %fr' Hq
  cases t with
  | returnStmt e =>
    unfold seqPost
    iapply wp_step_congr (s1 := .returnStmt e) (s2 := .returnStmt e)
      (fr1 := { fr' with rest := k ++ K }) (fr2 := { fr' with rest := K })
      (rest1 := rest) (rest2 := rest) (Φ := Φ) (fun _ _ _ _ => rfl)
    iapply Hk
    iapply Hq $$ Hf
  | gotoStmt lbl =>
    unfold seqPost wpA wpC
    icases Hq with ⟨%hno, %env', %loc', %addr', %tys', %sblks', %hfr, Hgoto⟩
    obtain ⟨rfl, hl'⟩ := hfr
    iapply wp_step_congr (s1 := .gotoStmt lbl) (s2 := .gotoStmt lbl)
      (fr1 := { mkFrame c loc' addr' tys' sblks' with rest := k ++ K })
      (fr2 := { mkFrame c loc' addr' tys' sblks' with rest := [] ++ K })
      (rest1 := rest) (rest2 := rest) (Φ := Φ)
      (fun _ _ _ _ =>
        stepStmt_goto_congr rfl rfl rfl rfl rfl
          (resolveGoto_append_noExitScope (fr := mkFrame c loc' addr' tys' sblks') hno))
    iapply Hgoto $$ Hf %loc' %addr' %tys' %sblks' %hl' %rest %Φ Hk
  | skip =>
    unfold seqPost
    icases Hq with ⟨%env', %loc', %addr', %tys', %sblks', %hfr, Hp⟩
    obtain ⟨rfl, hl'⟩ := hfr
    iapply H2 $$ %env' Hf Hp %loc' %addr' %tys' %sblks' %hl' %rest %Φ Hk
  | _ =>
    unfold seqPost
    iexfalso; iexact Hq

/-- Typeclass witnessing that postcondition `Q'` accepts `F -∗ fnPost prog c R` on any `return`
statement, inferring both the accumulated early-return frame `F` and the return postcondition `R`
through arbitrary nestings of `scopePost` and `seqPost`. -/
class RetAccepts (prog : Program) (c : Frame)
    (F : outParam (IProp GF)) (R : outParam (AbsVal → IProp GF))
    (Q' : Stmt → Frame → IProp GF) : Prop where
  ret_accepts : ∀ e? fr, iprop(F -∗ fnPost prog c R (.returnStmt e?) fr) ⊢ Q' (.returnStmt e?) fr

instance {R : AbsVal → IProp GF} :
    RetAccepts prog c iprop(emp) R (fnPost prog c R) where
  ret_accepts _ _ := sep_emp.mpr.trans (wand_elim .rfl)

instance {F : IProp GF} {R : AbsVal → IProp GF} {names : List String} {scopeBody : Stmt}
    [h : RetAccepts prog c F R Q] :
    RetAccepts prog c F R (scopePost prog ext K c k tysL env blks names scopeBody Q) where
  ret_accepts e? fr := h.ret_accepts e? fr

instance {F : IProp GF} {R : AbsVal → IProp GF} {newBlks : List BlockId} {names : List String}
    [h : RetAccepts prog c F R Q] :
    RetAccepts prog c F R (scopeTakenPost prog ext K c k tysL env blks newBlks names Q) where
  ret_accepts e? fr := h.ret_accepts e? fr

instance {Kout : List ContItem} {allowGoto : Prop} {F1 F2 : IProp GF}
    {R : AbsVal → IProp GF} {P : AbsEnv → IProp GF}
    [h : RetAccepts prog c F2 R Q] :
    RetAccepts prog c iprop(F1 ∗ F2) R (seqPost prog ext Kout c tysL blks allowGoto F1 P Q) where
  ret_accepts e? fr := by
    unfold seqPost
    iintro H Hf1
    iapply (h.ret_accepts e? fr)
    iintro Hf2
    iapply H
    isplitl [Hf1]
    · iexact Hf1
    · iexact Hf2

/-- **Framed `while` loop rule** (`wpA_cut` + `wpA_loeb`): prove a loop with untouched frame `F`,
invariant `I`, and exit assertion `E`. `F` stays outside `□` for the continuation `k` and is also
returned on any early `return` or `goto` inside the loop body. -/
theorem wpA_while_inv {cond : Expr} {body : Stmt} (F : IProp GF) (I E : AbsEnv → IProp GF) :
    iprop(F ∗ I env ∗
      (□ ∀ env', ∀ K', I env' -∗
          (▷ ∀ env'', I env'' -∗ wpA prog ext K' c (.whileLoop cond body) [] tysL env'' blks
            (seqPost prog ext K c tysL blks (noExitScope k = true) F E Q)) -∗
          wpA prog ext K' c (.whileLoop cond body) [] tysL env' blks
            (seqPost prog ext K c tysL blks (noExitScope k = true) F E Q)) ∗
      (∀ env', F -∗ E env' -∗ wpA prog ext K c .skip k tysL env' blks Q))
    ⊢ wpA prog ext K c (.whileLoop cond body) k tysL env blks Q := by
  iintro ⟨Hf, HI, #Hstep, Hexit⟩
  iapply wpA_cut F E
  isplitl [Hf]; · iexact Hf
  isplitr [Hexit]
  · iintro %K'
    iapply (wpA_loeb (K := K') I) $$ [] [HI]
    · iintro !> %env' HI IH
      iapply Hstep $$ HI IH
    · iexact HI
  · iexact Hexit

end

end Logic
