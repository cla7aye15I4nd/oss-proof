import Zlib.Proof.Deflate.Main.Spec

/-!
# `deflate()` — the semantic glue for erase-compatible segment annotations (`Zlib.Proof.DeflateMainSem`)

Finding Z10: a single fixed annotation of `deflate()` cannot carry per-state loop invariants. Segments are
therefore composed at the operational level: `DMSemL kp s cs` says that running the raw statement list `cs`
from (a refinement of) the symbolic state `s`, under any continuation that realises `kp`, satisfies both
`WPTerm` and `SafeUntil` (`DMW`). It follows from the VC of ANY annotated list that erases to `cs`
(`dmSemL_of_vc`), and composes with the VC of a leading statement (`dmSemL_cons`) or annotated list
(`dmSemL_append`). `dmFrozenSpecOfBody` turns the body obligation into the `FrozenCallSpec`
(`vcFn_call_sound` route with the body proved operationally, as `InflateMain.ifSafeSpecOfBody`).
-/

namespace Zlib.Proof.DeflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof

/-- The two modes of a `CallSpec`. -/
inductive DMW (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) :
    ((Val → Mem → OSState → Prop) → RunState → Prop) → Prop where
  | term : DMW prog cfg ext (WPTerm prog cfg ext)
  | safe (R : RunState → Prop) : DMW prog cfg ext (fun Q u => SafeUntil prog cfg ext Q R u)

theorem DMW.rules {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop} (hm : DMW prog cfg ext W) : WPRules prog cfg ext W := by
  cases hm with
  | term => exact WPRules.wpTerm prog cfg ext
  | safe R => exact WPRules.safeUntil prog cfg ext R

theorem dmw_sound {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop} (hm : DMW prog cfg ext W) (_specs : SpecEnv prog cfg ext)
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop} {retTy : CTy} {outer : List FrameScope} {kp : ContPost}
    {k : Cont} {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {stmt : AnnStmt}
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k) (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hvc : vcStmtGen true prog cfg _specs.toContracts baseEnv retTy kp s stmt) :
    W Q (.running (.stmt stmt.erase) env blks m s.os k) := by
  cases hm with
  | term => exact vcStmt_sound hk hr hvc
  | safe R => exact vcStmt_safeUntil_sound hk hr hvc

/-- Operational meaning of a raw statement list from a symbolic state, in both modes. -/
def DMSemL {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} (_specs : SpecEnv prog cfg ext)
    (baseEnv : Env) (retTy : CTy) (kp : ContPost) (s : SymState) (cs : List CStmt) : Prop :=
  ∀ (W : (Val → Mem → OSState → Prop) → RunState → Prop), DMW prog cfg ext W →
    ∀ (Q : Val → Mem → OSState → Prop) (outer : List FrameScope) (k : Cont) (cur : FrameScope) (env : Env)
      (blks : List BlockId) (m : Mem),
    ContOKGen prog cfg W baseEnv Q retTy outer kp k → Refines prog.tags baseEnv cur outer s env blks m →
    W Q (.running (.stmt .nop) env blks m s.os (.stmts cs k))

/-- No label anywhere in a raw list. -/
def DMNoLbl (cs : List CStmt) : Prop := ∀ lbl env blks rk, Sem.findInStmts lbl env blks rk cs = none

theorem dmNoLbl_of_ann {ss : List AnnStmt} (h : ∀ lbl, AnnStmt.annHasLabelList lbl ss = false) :
    DMNoLbl (AnnStmt.eraseList ss) :=
  fun lbl env blks rk => AnnStmt.annHasLabelList_erase_none (h lbl) env blks rk

/-- Continuation for a raw tail, from its operational meaning. -/
theorem dm_cont_tail {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop} (hm : DMW prog cfg ext W)
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop} {retTy : CTy} {outer : List FrameScope} {kp : ContPost}
    {k : Cont} (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (cs : List CStmt) (P : SymState → Prop) (hnl : DMNoLbl cs)
    (hrest : ∀ s', P s' → DMSemL specs baseEnv retTy kp s' cs) :
    ContOKGen prog cfg W baseEnv Q retTy outer { kp with normal := P } (.stmts cs k) :=
  hk.stmts_prepend cs P kp.onGoto
    (fun cur1 s' env1 blks1 m1 hr1 hp => hrest s' hp W hm Q outer k cur1 env1 blks1 m1 hk hr1)
    (fun lbl cur1 s' env1 blks1 m1 hr1 hg => by
      unfold Sem.gotoInCont
      rw [hnl lbl env1 blks1 k]
      exact hk.onGoto lbl cur1 s' env1 blks1 m1 hr1 hg)

/-- Head form: one annotated statement in front of a raw tail. -/
theorem dmSem_head {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop} (hm : DMW prog cfg ext W)
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop} {retTy : CTy} {outer : List FrameScope} {kp : ContPost}
    {k : Cont} {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k) (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (s1 : AnnStmt) (cs : List CStmt) (P : SymState → Prop) (hnl : DMNoLbl cs)
    (hvc : vcStmtGen true prog cfg specs.toContracts baseEnv retTy { kp with normal := P } s s1)
    (hrest : ∀ s', P s' → DMSemL specs baseEnv retTy kp s' cs) :
    W Q (.running (.stmt s1.erase) env blks m s.os (.stmts cs k)) :=
  dmw_sound hm specs (dm_cont_tail hm hk cs P hnl hrest) hr hvc

theorem dmSemL_cons {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {baseEnv : Env} {retTy : CTy} {kp : ContPost} {s : SymState}
    (s1 : AnnStmt) (cs : List CStmt) (P : SymState → Prop) (hnl : DMNoLbl cs)
    (hvc : vcStmtGen true prog cfg specs.toContracts baseEnv retTy { kp with normal := P } s s1)
    (hrest : ∀ s', P s' → DMSemL specs baseEnv retTy kp s' cs) :
    DMSemL specs baseEnv retTy kp s (s1.erase :: cs) := by
  intro W hm Q outer k cur env blks m hk hr
  refine hm.rules.of_det_state rfl ?_
  exact dmSem_head hm hk hr s1 cs P hnl hvc hrest

theorem dmSemL_nil {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {baseEnv : Env} {retTy : CTy} {kp : ContPost} {s : SymState} (h : kp.normal s) :
    DMSemL specs baseEnv retTy kp s [] := by
  intro W hm Q outer k cur env blks m hk hr
  refine hm.rules.of_det_state rfl ?_
  exact hk.normal cur s env blks m hr h

theorem ContOKGen.dm_mono {prog : Prog} {cfg : PointerConfig}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop} {retTy : CTy} {outer : List FrameScope} {k1 k2 : ContPost}
    {k : Cont} (hk : ContOKGen prog cfg W baseEnv Q retTy outer k2 k) (hle : k1.Le k2) :
    ContOKGen prog cfg W baseEnv Q retTy outer k1 k where
  retTy_eq := hk.retTy_eq
  normal := fun cur s env blks m hr h => hk.normal cur s env blks m hr (hle.1 s h)
  onBreak := fun cur s env blks m hr h => hk.onBreak cur s env blks m hr (hle.2.1 s h)
  onContinue := fun cur s env blks m hr h => hk.onContinue cur s env blks m hr (hle.2.2.1 s h)
  onReturn := fun cur s env blks m rv hr h => hk.onReturn cur s env blks m rv hr (hle.2.2.2.1 _ _ _ h)
  onGoto := fun lbl cur s env blks m hr h => hk.onGoto lbl cur s env blks m hr (hle.2.2.2.2 lbl s h)

theorem dmSemL_mono {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {baseEnv : Env} {retTy : CTy} {k1 k2 : ContPost} {s : SymState} {cs : List CStmt}
    (hle : k1.Le k2) (h : DMSemL specs baseEnv retTy k1 s cs) : DMSemL specs baseEnv retTy k2 s cs :=
  fun W hm Q outer k cur env blks m hk hr => h W hm Q outer k cur env blks m (ContOKGen.dm_mono hk hle) hr

theorem dmNoLbl_cons {x : AnnStmt} {cs : List CStmt} (hx : ∀ lbl, AnnStmt.annHasLabel lbl x = false)
    (hcs : DMNoLbl cs) : DMNoLbl (x.erase :: cs) := by
  intro lbl env blks rk
  simp only [Sem.findInStmts]
  rw [AnnStmt.annHasLabel_erase_none (hx lbl)]
  exact hcs lbl env blks rk

theorem dmNoLbl_append {ss : List AnnStmt} {cs : List CStmt} (hss : ∀ lbl, AnnStmt.annHasLabelList lbl ss = false)
    (hcs : DMNoLbl cs) : DMNoLbl (AnnStmt.eraseList ss ++ cs) := by
  induction ss with
  | nil => simpa using hcs
  | cons hd tl ih =>
    have h1 : ∀ lbl, AnnStmt.annHasLabel lbl hd = false := fun lbl => by
      have := hss lbl; simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at this; exact this.1
    have h2 : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false := fun lbl => by
      have := hss lbl; simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at this; exact this.2
    rw [AnnStmt.eraseList_cons, List.cons_append]
    exact dmNoLbl_cons h1 (ih h2)

theorem dm_findGotoAnnList_none {lbl : String} {ss : List AnnStmt}
    (h : AnnStmt.annHasLabelList lbl ss = false) : AnnStmt.findGotoAnnList lbl ss = none := by
  cases hg : AnnStmt.findGotoAnnList lbl ss with
  | none => rfl
  | some p =>
    obtain ⟨tgt, fs⟩ := p
    have e1 := AnnStmt.findGotoAnnList_erase hg [] [] (.stop .void)
    rw [AnnStmt.annHasLabelList_erase_none h] at e1
    cases e1

/-- An annotated list in front of a raw tail. -/
theorem dmSemL_append {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {baseEnv : Env} {retTy : CTy} {kp : ContPost} (J : SymState → Prop) (R : List CStmt) (hnlR : DMNoLbl R)
    (hR : ∀ s', J s' → DMSemL specs baseEnv retTy kp s' R) :
    ∀ (A : List AnnStmt) (s : SymState), (∀ lbl, AnnStmt.annHasLabelList lbl A = false) →
      vcStmtListGen true prog cfg specs.toContracts baseEnv retTy { kp with normal := J } s A →
      DMSemL specs baseEnv retTy kp s (AnnStmt.eraseList A ++ R)
  | [], s, _, h1 => by
    cases s
    rw [vcStmtListGen_nil_mk] at h1
    exact hR _ h1
  | [a], s, hno, h1 => by
    cases s
    rw [vcStmtListGen_singleton_mk] at h1
    exact dmSemL_cons a R J hnlR h1 hR
  | a :: b :: bs, s, hno, h1 => by
    cases s
    rw [vcStmtListGen_cons_mk] at h1
    have h2 : ∀ lbl, AnnStmt.annHasLabelList lbl (b :: bs) = false := fun lbl =>
      (Bool.or_eq_false_iff.mp (hno lbl)).2
    refine dmSemL_cons a _ (fun s1 => vcStmtListGen true prog cfg specs.toContracts baseEnv retTy
      { kp with normal := J } s1 (b :: bs)) (dmNoLbl_append h2 hnlR) ?_
      (fun s' h => dmSemL_append J R hnlR hR (b :: bs) s' h2 h)
    refine vcStmtGen_mono ?_ h1
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun lbl s1 hg => ?_⟩
    dsimp only at hg
    split at hg
    · next tgt fs hbad => rw [dm_findGotoAnnList_none (h2 lbl)] at hbad; cases hbad
    · exact hg.2

mutual
/-- Label occurrence in a raw statement list. -/
def dmCHasL (lbl : String) : List CStmt → Bool
  | [] => false
  | hd :: tl => dmCHas lbl hd || dmCHasL lbl tl

/-- Label occurrence in a raw statement. -/
def dmCHas (lbl : String) : CStmt → Bool
  | .labelStmt l body => l == lbl || dmCHas lbl body
  | .block ss => dmCHasL lbl ss
  | .ifStmt _ t f? => dmCHas lbl t || match f? with | none => false | some f => dmCHas lbl f
  | .whileStmt _ body | .doWhileStmt body _ | .forStmt _ _ _ body | .switchStmt _ body | .caseStmt _ body
  | .defaultStmt body => dmCHas lbl body
  | _ => false
end

theorem dm_hasLabel_erase_aux (lbl : String) :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl s => AnnStmt.annHasLabel lbl s = dmCHas lbl s.erase
      | .inr ss => AnnStmt.annHasLabelList lbl ss = dmCHasL lbl (AnnStmt.eraseList ss)
  | .inl s => by
    cases s with
    | labelStmt l body =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]
      rw [dm_hasLabel_erase_aux lbl (.inl body)]
    | block ss =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]
      exact dm_hasLabel_erase_aux lbl (.inr ss)
    | ifStmt c t f? =>
      cases f? with
      | none =>
        show (AnnStmt.annHasLabel lbl t || false) = (dmCHas lbl t.erase || false)
        rw [dm_hasLabel_erase_aux lbl (.inl t)]
      | some f =>
        show (AnnStmt.annHasLabel lbl t || AnnStmt.annHasLabel lbl f) = (dmCHas lbl t.erase || dmCHas lbl f.erase)
        rw [dm_hasLabel_erase_aux lbl (.inl t), dm_hasLabel_erase_aux lbl (.inl f)]
    | ifJoin c t f? J =>
      cases f? with
      | none =>
        show (AnnStmt.annHasLabel lbl t || false) = (dmCHas lbl t.erase || false)
        rw [dm_hasLabel_erase_aux lbl (.inl t)]
      | some f =>
        show (AnnStmt.annHasLabel lbl t || AnnStmt.annHasLabel lbl f) = (dmCHas lbl t.erase || dmCHas lbl f.erase)
        rw [dm_hasLabel_erase_aux lbl (.inl t), dm_hasLabel_erase_aux lbl (.inl f)]
    | whileLoop c body _ _ =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]; exact dm_hasLabel_erase_aux lbl (.inl body)
    | doWhileLoop body c _ _ =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]; exact dm_hasLabel_erase_aux lbl (.inl body)
    | doWhileGotos body c _ _ _ =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]; exact dm_hasLabel_erase_aux lbl (.inl body)
    | forLoop i c st body _ _ =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]; exact dm_hasLabel_erase_aux lbl (.inl body)
    | switchStmt sc body =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]; exact dm_hasLabel_erase_aux lbl (.inl body)
    | caseStmt v body =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]; exact dm_hasLabel_erase_aux lbl (.inl body)
    | defaultStmt body =>
      simp only [AnnStmt.annHasLabel, AnnStmt.erase, dmCHas]; exact dm_hasLabel_erase_aux lbl (.inl body)
    | nop | fallthrough | asmStmt _ _ _ _ | expr _ | decl _ | decls _ | stackDecl _ | stackDecls _ | mixedDecls _
    | gotoStmt _ | breakStmt | continueStmt | returnStmt _ => rfl
  | .inr ss => by
    cases ss with
    | nil => rfl
    | cons hd tl =>
      simp only [AnnStmt.annHasLabelList, AnnStmt.eraseList, dmCHasL]
      rw [dm_hasLabel_erase_aux lbl (.inl hd), dm_hasLabel_erase_aux lbl (.inr tl)]
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss

theorem dm_hasLabelList_erase (lbl : String) (ss : List AnnStmt) :
    AnnStmt.annHasLabelList lbl ss = dmCHasL lbl (AnnStmt.eraseList ss) :=
  dm_hasLabel_erase_aux lbl (.inr ss)

/-- Any erase-compatible annotation of a label-free segment gives its operational meaning. -/
theorem dmSemL_of_vc {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {baseEnv : Env} {retTy : CTy} {kp : ContPost} {s : SymState} {cs : List CStmt}
    (hcs : ∀ lbl, dmCHasL lbl cs = false)
    (h : ∃ ann : List AnnStmt, AnnStmt.eraseList ann = cs ∧
      vcStmtListGen true prog cfg specs.toContracts baseEnv retTy kp s ann) :
    DMSemL specs baseEnv retTy kp s cs := by
  obtain ⟨ann, he, hv⟩ := h
  have hno : ∀ lbl, AnnStmt.annHasLabelList lbl ann = false := fun lbl => by
    rw [dm_hasLabelList_erase, he]; exact hcs lbl
  have := dmSemL_append (specs := specs) (kp := kp) kp.normal [] (fun _ _ _ _ => rfl)
    (fun s' h => dmSemL_nil h) ann s hno hv
  rwa [List.append_nil, he] at this

/-- The `if`-join step at the operational level. -/
theorem dmSemL_ifjoin {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState} {c : CExpr} {t : AnnStmt} {f? : Option AnnStmt}
    (rest : List CStmt) (hnl : DMNoLbl rest) (J : SymState → Prop)
    (hbranch : vcExprR prog cfg specs.toContracts baseEnv s [] [] c fun vc _ s1 _ _ =>
      vcBranch vc
        (vcStmtGen true prog cfg specs.toContracts baseEnv retTy (kJoinOf k J) s1 t)
        (match f? with
         | some f => vcStmtGen true prog cfg specs.toContracts baseEnv retTy (kJoinOf k J) s1 f
         | none => J s1))
    (hcont : ∀ s', J s' → DMSemL specs baseEnv retTy k s' rest) :
    DMSemL specs baseEnv retTy k s ((AnnStmt.ifStmt c t f?).erase :: rest) := by
  refine dmSemL_cons _ rest J hnl ?_ hcont
  refine vcStmtGen_mono (k1 := kJoinOf k J) ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h,
    fun _ _ h => False.elim h⟩ ?_
  cases s
  cases f? with
  | none => rw [vcStmtGen_ifStmt_none_mk]; exact hbranch
  | some f => rw [vcStmtGen_ifStmt_some_mk]; exact hbranch

/-- Copy of `InflateMain.ifs_call_aux` (call soundness from an operational body). -/
theorem dm_call_aux {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hrules : WPRules prog cfg ext W)
    (hof_call : ∀ {s sym fnTy fn argVals coerced fs ctx env blks m os k Q},
      Sem.stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
      prog.fns sym = some fn →
      Sem.internalCallCompatible fnTy fn = true →
      Sem.coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced →
      (∃ callEnv0 callBlks0 m0',
        Sem.pushCallParams prog.tags m (fun _ => 0) 0
          (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
            some (callEnv0, callBlks0, m0')) →
      (∀ base callEnv callBlks m',
        Sem.pushCallParams prog.tags m base 0
          (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
            some (callEnv, callBlks, m') →
        W Q (.running (.stmt fn.body) callEnv callBlks m' os (.callFrame env blks fn.retTy fn.body fs ctx k))) →
      W Q s)
    {fn : FnDef} {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hd : Sem.stepDet prog cfg s = some (.callFn fn.name fnTy argVals fs ctx env blks m os k))
    (hsig : Sem.internalCallCompatible fnTy fn = true)
    (hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced)
    (hcont : ∀ rv m' os', post m os coerced rv m' os' →
      W Q (.running (.expr (.ret (.rval rv fn.retTy) fs) ctx []) env blks m' os' k))
    (hbody : ∀ {cur' : FrameScope} {callEnv : Env} {callBlks : List BlockId} {m' : Mem},
      Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur' []
        (fnEntryState fn m os coerced) callEnv callBlks m' →
      ContOKGen prog cfg W ((prog.fnStatics fn.name) ++ prog.globalEnv) Q fn.retTy []
        (fnEntryPost fn post m os coerced) (.callFrame env blks fn.retTy fn.body fs ctx k) →
      W Q (.running (.stmt fn.body) callEnv callBlks m' os
        (.callFrame env blks fn.retTy fn.body fs ctx k))) :
    W Q s := by
  obtain ⟨_, hvt⟩ := coerceCallArgs_scalar hsc hco
  have hr_init := Refines.init prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) m os
  obtain ⟨cEnv0, cBlks0, cm0', hpush0⟩ := pushCallParams_exists_of_scalar prog.tags
    ((prog.fnStatics fn.name) ++ prog.globalEnv) []
    { regs := [], stack := [], mem := m, os := os }
    ((prog.fnStatics fn.name) ++ prog.globalEnv) [] m 0 hr_init rfl
    (fn.params.zip (coerced.take fn.params.length)) hvt
  refine hof_call hd hfn hsig hco ⟨cEnv0, cBlks0, cm0', hpush0⟩ fun _ callEnv callBlks m' hpush => ?_
  obtain ⟨cur', hr'⟩ := hr_init.of_pushCallParams rfl hvt hpush
  have hr'' : Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur' []
      (fnEntryState fn m os coerced) callEnv callBlks m' := by
    simpa only [fnEntryState, List.append_nil] using hr'
  exact hbody hr'' (ContOKGen.callFrame (hrules := hrules) (hpost_ext m os coerced) hret_ty env blks fs ctx k hcont)

/-- The body obligation: from every call state the body runs correctly in both modes. -/
def DMBodyObl (prog : Prog) (ext : ExtHandler) (fn : FnDef)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop) : Prop :=
  ∀ m os coerced, pre m os coerced →
    ∀ {W : (Val → Mem → OSState → Prop) → RunState → Prop}, DMW prog zlibPointerConfig ext W →
    ∀ (Q : Val → Mem → OSState → Prop) (cur' : FrameScope) (callEnv : Env) (callBlks : List BlockId)
      (m' : Mem) (k : Cont),
    Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur' []
      (fnEntryState fn m os coerced) callEnv callBlks m' →
    ContOKGen prog zlibPointerConfig W ((prog.fnStatics fn.name) ++ prog.globalEnv) Q fn.retTy []
      (fnEntryPost fn post m os coerced) k →
    W Q (.running (.stmt fn.body) callEnv callBlks m' os k)

/-- `FrozenCallSpec` from the body obligation (framing as `FrozenCallSpec.of_vcFn_localEffect`). -/
noncomputable def dmFrozenSpecOfBody {prog : Prog} {ext : ExtHandler} (fn : FnDef)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false)
    (heff_of_post : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧
        (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x))
    (hpost_ext : ∀ {m0 m1 m2 : Mem} {os0 os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
      pre m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hbody : DMBodyObl prog ext fn pre post)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    FrozenCallSpec prog zlibPointerConfig ext fn pre post :=
  have hstk_lem : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
    intro m_clean m m' os os' args rv bs hslot hp hpo
    obtain ⟨mr, mb, a, f, heff, hdisj⟩ := heff_of_post hslot hp hpo
    refine heff.post_stack (fun x hx => ?_)
    obtain ⟨h1, h2⟩ := hdisj x hx
    refine ⟨h1, h2, fun hf => ?_⟩
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack x hx
    obtain ⟨fblk, hfblk, hfk, _⟩ := heff.2.2.2.2.1 x hf
    rw [hsblk] at hfblk; cases hfblk; rw [hsk] at hfk; cases hfk
  { spec :=
    { sym := fn.name
      paramTys := fn.params.map (·.ty)
      retTy := fn.retTy
      variadic := fn.variadic
      pre := pre
      post := post
      pre_mono := fun _ h1 h2 h3 h4 h5 => hpre_mono ⟨h1, h2, h3, h4, h5⟩
      post_stack := fun _ h1 h2 h3 h4 h5 => hstk_lem ⟨h1, h2, h3, h4, h5⟩
      post_drop := fun _ h1 h2 h3 h4 h5 hp hpo =>
        hpost_drop ⟨h1, h2, h3, h4, h5⟩ (hstk_lem ⟨h1, h2, h3, h4, h5⟩ hp hpo).2.1 hp hpo
      sound := by
        intro s fnTy ptys argVals args fs ctx env blks m os k Q hd shape params hco hpre hcont
        exact dm_call_aux (post := post) (WPRules.wpTerm prog zlibPointerConfig ext)
          WPTerm.of_call_internal
          hfn hsc (Or.inl hret_ty) (fun _ _ _ _ _ _ _ h1 h2 h3 => hpost_ext (m0 := _) h1 h2 h3)
          hd (Sem.internalContractOK.compatible cert shape params) hco hcont
          (fun hr hk => hbody m os args hpre DMW.term Q _ _ _ _ _ hr hk)
      sound_safe := by
        intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd shape params hco hpre hcont
        exact dm_call_aux (post := post) (WPRules.safeUntil prog zlibPointerConfig ext R)
          SafeUntil.of_call_internal
          hfn hsc (Or.inl hret_ty) (fun _ _ _ _ _ _ _ h1 h2 h3 => hpost_ext (m0 := _) h1 h2 h3)
          hd (Sem.internalContractOK.compatible cert shape params) hco hcont
          (fun hr hk => hbody m os args hpre (DMW.safe R) Q _ _ _ _ _ hr hk) }
    sym_eq := rfl
    paramTys_eq := rfl
    retTy_eq := rfl
    variadic_eq := rfl
    pre_eq := rfl
    post_eq := rfl }

theorem dm_eraseList_append (A B : List AnnStmt) :
    AnnStmt.eraseList (A ++ B) = AnnStmt.eraseList A ++ AnnStmt.eraseList B := by
  induction A with
  | nil => rfl
  | cons a t ih => rw [List.cons_append, AnnStmt.eraseList_cons, AnnStmt.eraseList_cons, ih, List.cons_append]

/-- A label-free annotated segment `∃ ann` in front of a raw tail. -/
theorem dmSemL_append_ex {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {baseEnv : Env} {retTy : CTy} {kp : ContPost} {s : SymState} (J : SymState → Prop) (L R : List CStmt)
    (hcs : ∀ lbl, dmCHasL lbl L = false) (hnlR : DMNoLbl R)
    (hR : ∀ s', J s' → DMSemL specs baseEnv retTy kp s' R)
    (h : ∃ ann : List AnnStmt, AnnStmt.eraseList ann = L ∧
      vcStmtListGen true prog cfg specs.toContracts baseEnv retTy { kp with normal := J } s ann) :
    DMSemL specs baseEnv retTy kp s (L ++ R) := by
  obtain ⟨ann, he, hv⟩ := h
  have hno : ∀ lbl, AnnStmt.annHasLabelList lbl ann = false := fun lbl => by
    rw [dm_hasLabelList_erase, he]; exact hcs lbl
  have := dmSemL_append J R hnlR hR ann s hno hv
  rwa [he] at this

theorem dmCHasL_of_ann {ss : List AnnStmt} (h : ∀ lbl, AnnStmt.annHasLabelList lbl ss = false) :
    ∀ lbl, dmCHasL lbl (AnnStmt.eraseList ss) = false := fun lbl => by
  rw [← dm_hasLabelList_erase]; exact h lbl

/-- Block statement with an annotated head list (at least two statements) and a raw tail. -/
theorem dmSem_block {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {specs : SpecEnv prog cfg ext}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop} (hm : DMW prog cfg ext W)
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop} {retTy : CTy} {outer : List FrameScope} {kp : ContPost}
    {k : Cont} {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k) (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (a b : AnnStmt) (bs : List AnnStmt) (R : List CStmt) (J : SymState → Prop)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl (a :: b :: bs) = false) (hnlR : DMNoLbl R)
    (hvc : vcStmtListGen true prog cfg specs.toContracts baseEnv retTy
      { normal := fun s' => J s'
        onBreak := fun s' => kp.onBreak (s'.exitBlock s.regs.length s.stack.length)
        onContinue := fun s' => kp.onContinue (s'.exitBlock s.regs.length s.stack.length)
        onReturn := kp.onReturn
        onGoto := fun lbl s' => kp.onGoto lbl (s'.exitBlock s.regs.length s.stack.length) } s (a :: b :: bs))
    (hR : ∀ s', J s' → DMSemL specs baseEnv retTy
      { normal := fun s' => kp.normal (s'.exitBlock s.regs.length s.stack.length)
        onBreak := fun s' => kp.onBreak (s'.exitBlock s.regs.length s.stack.length)
        onContinue := fun s' => kp.onContinue (s'.exitBlock s.regs.length s.stack.length)
        onReturn := kp.onReturn
        onGoto := fun lbl s' => kp.onGoto lbl (s'.exitBlock s.regs.length s.stack.length) } s' R) :
    W Q (.running (.stmt (.block (AnnStmt.eraseList (a :: b :: bs) ++ R))) env blks m s.os k) := by
  rw [AnnStmt.eraseList_cons, List.cons_append]
  have hb := hno
  cases s with
  | mk r stk mm os =>
  have hdec : AnnStmt.eraseList (b :: bs) ++ R = b.erase :: (AnnStmt.eraseList bs ++ R) := rfl
  rw [hdec]
  refine hm.rules.of_det_state
    (by unfold Sem.stepDet; simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
  have hk' := ContOKGen.blockEnd (hrules := hm.rules) hr hk
  have hr' := hr.enter_block
  rw [vcStmtListGen_cons_mk] at hvc
  have h2 : ∀ lbl, AnnStmt.annHasLabelList lbl (b :: bs) = false := fun lbl =>
    (Bool.or_eq_false_iff.mp (hb lbl)).2
  have hdec2 : b.erase :: (AnnStmt.eraseList bs ++ R) = AnnStmt.eraseList (b :: bs) ++ R := rfl
  rw [hdec2]
  refine dmSem_head hm hk' hr' a _ (fun s1 => vcStmtListGen true prog cfg specs.toContracts baseEnv retTy
      { normal := fun s' => J s'
        onBreak := fun s' => kp.onBreak (s'.exitBlock r.length stk.length)
        onContinue := fun s' => kp.onContinue (s'.exitBlock r.length stk.length)
        onReturn := kp.onReturn
        onGoto := fun lbl s' => kp.onGoto lbl (s'.exitBlock r.length stk.length) } s1 (b :: bs))
    (dmNoLbl_append h2 hnlR) ?_ (fun s' h => dmSemL_append J R hnlR hR (b :: bs) s' h2 h)
  refine vcStmtGen_mono ?_ hvc
  refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun lbl s1 hg => ?_⟩
  dsimp only at hg
  split at hg
  · next tgt fs hbad => rw [dm_findGotoAnnList_none (h2 lbl)] at hbad; cases hbad
  · exact hg.2

end Zlib.Proof.DeflateMain
