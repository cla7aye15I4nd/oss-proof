import VCGen.LocalEffect

/-!
# Generic VCGen Automation, Programmatic AST Annotation, and Switch/Split Combinators (`VCGen.Auto`)

100% domain-agnostic automation layer over `VCGen`:
1. Programmatic `AnnStmt` annotation (`AnnConfig`, `annotateCStmt`) with universal erasure
   theorem `erase_annotateCStmt` (eliminating manual `CStmt` slicing and `rfl` erasure proofs).
2. Monotonicity (`vcStmtGen_mono`), statement-list splitting (`vcStmtListGen_append`), loop intro
   lemmas (`vcStmtGen_whileLoop_intro`, `vcStmtGen_forLoop_intro`, `vcStmtGen_ifJoin_intro`),
   and per-arm `switch` dispatch (`vcStmtGen_switch_some`, `vcStmtGen_switch_none`).
3. Clean `vcBranch`, `vcBindVal`, and integer/pointer arithmetic simplification lemmas +
   `vc_branch`, `vc_bind`, `vc_switch_find`, and `vc_step` tactics.
4. Generic `LocalEffect` / `OSLocalEffect` step-extension helpers (`step_memMutRange`, `step_roExt`).
-/

namespace VCGen

open C99 Machine C99.Sem C99.Proof

/-! ## 1. Programmatic `AnnStmt` Annotation with Universal Erasure -/

/-- Loop invariant and termination measure for `while`/`do-while`/`for` annotation. -/
structure LoopAnn where
  inv : SymState → Nat → SymState → Prop
  meas : SymState → Nat

/-- Loop invariant, internal goto target invariants, and termination measure for `doWhileGotos`. -/
structure GotoLoopAnn where
  inv : SymState → Nat → SymState → Prop
  gotos : List (String × (SymState → Nat → SymState → Prop))
  meas : SymState → Nat

/-- Configuration for programmatic `CStmt -> AnnStmt` annotation by preorder loop/if indices. -/
structure AnnConfig where
  stkVars : List String := []
  loops : Nat → Option LoopAnn := fun _ => none
  gotoLoops : Nat → Option GotoLoopAnn := fun _ => none
  joins : Nat → Option (SymState → Prop) := fun _ => none

mutual
/-- Annotate a `CStmt` in preorder, numbering loops (`li`) and `if` statements (`ji`) from 0. -/
def annotateCStmtAux (cfg : AnnConfig) (li ji : Nat) : CStmt → AnnStmt × Nat × Nat
  | .nop => (.nop, li, ji)
  | .expr e => (.expr e, li, ji)
  | .decl d =>
    (if cfg.stkVars.contains d.name then .stackDecl d else .decl d, li, ji)
  | .decls ds =>
    (if ds.any (fun d => cfg.stkVars.contains d.name) then
       .mixedDecls (ds.map fun d => (d, cfg.stkVars.contains d.name))
     else .decls ds, li, ji)
  | .block ss =>
    let (ss', li', ji') := annotateCStmtListAux cfg li ji ss
    (.block ss', li', ji')
  | .ifStmt c t f? =>
    let jSpec? := cfg.joins ji
    let (t', li1, ji1) := annotateCStmtAux cfg li (ji + 1) t
    let (f'?, li2, ji2) := match f? with
      | none => (none, li1, ji1)
      | some f =>
        let (f', li', ji') := annotateCStmtAux cfg li1 ji1 f
        (some f', li', ji')
    let stmt := match jSpec? with
      | some J => .ifJoin c t' f'? J
      | none => .ifStmt c t' f'?
    (stmt, li2, ji2)
  | .whileStmt c body =>
    let lSpec? := cfg.loops li
    let (body', li', ji') := annotateCStmtAux cfg (li + 1) ji body
    let stmt := match lSpec? with
      | some sp => .whileLoop c body' sp.inv sp.meas
      | none => .whileLoop c body' (fun _ _ _ => False) (fun _ => 0)
    (stmt, li', ji')
  | .doWhileStmt body c =>
    let gSpec? := cfg.gotoLoops li
    let lSpec? := cfg.loops li
    let (body', li', ji') := annotateCStmtAux cfg (li + 1) ji body
    let stmt := match gSpec? with
      | some gsp => .doWhileGotos body' c gsp.inv gsp.gotos gsp.meas
      | none => match lSpec? with
        | some sp => .doWhileLoop body' c sp.inv sp.meas
        | none => .doWhileLoop body' c (fun _ _ _ => False) (fun _ => 0)
    (stmt, li', ji')
  | .forStmt init? c? stp? body =>
    let lSpec? := cfg.loops li
    let (body', li', ji') := annotateCStmtAux cfg (li + 1) ji body
    let stmt := match lSpec? with
      | some sp => .forLoop init? c? stp? body' sp.inv sp.meas
      | none => .forLoop init? c? stp? body' (fun _ _ _ => False) (fun _ => 0)
    (stmt, li', ji')
  | .switchStmt scrut body =>
    let (body', li', ji') := annotateCStmtAux cfg li ji body
    (.switchStmt scrut body', li', ji')
  | .caseStmt v body =>
    let (body', li', ji') := annotateCStmtAux cfg li ji body
    (.caseStmt v body', li', ji')
  | .defaultStmt body =>
    let (body', li', ji') := annotateCStmtAux cfg li ji body
    (.defaultStmt body', li', ji')
  | .labelStmt lbl body =>
    let (body', li', ji') := annotateCStmtAux cfg li ji body
    (.labelStmt lbl body', li', ji')
  | .gotoStmt lbl => (.gotoStmt lbl, li, ji)
  | .breakStmt => (.breakStmt, li, ji)
  | .continueStmt => (.continueStmt, li, ji)
  | .returnStmt val? => (.returnStmt val?, li, ji)
  | .fallthrough => (.fallthrough, li, ji)
  | .asmStmt t os is cl => (.asmStmt t os is cl, li, ji)

def annotateCStmtListAux (cfg : AnnConfig) (li ji : Nat) : List CStmt → List AnnStmt × Nat × Nat
  | [] => ([], li, ji)
  | s :: ss =>
    let (s', li1, ji1) := annotateCStmtAux cfg li ji s
    let (ss', li2, ji2) := annotateCStmtListAux cfg li1 ji1 ss
    (s' :: ss', li2, ji2)
end

/-- Programmatically annotate a `CStmt` using `cfg`. -/
def annotateCStmt (cfg : AnnConfig) (s : CStmt) : AnnStmt :=
  (annotateCStmtAux cfg 0 0 s).1

private theorem erase_annotateCStmt_aux (cfg : AnnConfig) :
    (x : CStmt ⊕ List CStmt) →
      match x with
      | .inl s => ∀ li ji, (annotateCStmtAux cfg li ji s).1.erase = s
      | .inr ss => ∀ li ji, AnnStmt.eraseList (annotateCStmtListAux cfg li ji ss).1 = ss
  | .inl s => by
    intro li ji
    cases s with
    | nop | expr _ | gotoStmt _ | breakStmt | continueStmt | returnStmt _ | fallthrough | asmStmt _ _ _ _ => rfl
    | decl d =>
      simp only [annotateCStmtAux]
      split <;> rfl
    | decls ds =>
      simp only [annotateCStmtAux]
      split
      · simp [AnnStmt.erase, List.map_map, Function.comp_def]
      · rfl
    | block ss =>
      simp only [annotateCStmtAux, AnnStmt.erase_block]
      exact congrArg CStmt.block (erase_annotateCStmt_aux cfg (.inr ss) li ji)
    | ifStmt c t f? =>
      have ht := erase_annotateCStmt_aux cfg (.inl t) li (ji + 1)
      cases f? with
      | none =>
        unfold annotateCStmtAux
        dsimp only
        cases cfg.joins ji <;> simp [AnnStmt.erase, ht]
      | some f =>
        have hf := erase_annotateCStmt_aux cfg (.inl f)
          (annotateCStmtAux cfg li (ji + 1) t).2.1
          (annotateCStmtAux cfg li (ji + 1) t).2.2
        unfold annotateCStmtAux
        dsimp only
        cases cfg.joins ji <;> simp [AnnStmt.erase, ht, hf]
    | whileStmt c body =>
      have hb := erase_annotateCStmt_aux cfg (.inl body) (li + 1) ji
      unfold annotateCStmtAux
      dsimp only
      cases cfg.loops li <;> simp [AnnStmt.erase, hb]
    | doWhileStmt body c =>
      have hb := erase_annotateCStmt_aux cfg (.inl body) (li + 1) ji
      unfold annotateCStmtAux
      dsimp only
      cases cfg.gotoLoops li with
      | some _ => simp [AnnStmt.erase, hb]
      | none => cases cfg.loops li <;> simp [AnnStmt.erase, hb]
    | forStmt init? c? stp? body =>
      have hb := erase_annotateCStmt_aux cfg (.inl body) (li + 1) ji
      unfold annotateCStmtAux
      dsimp only
      cases cfg.loops li <;> simp [AnnStmt.erase, hb]
    | switchStmt scrut body =>
      simp only [annotateCStmtAux, AnnStmt.erase_switchStmt]
      exact congrArg (CStmt.switchStmt scrut) (erase_annotateCStmt_aux cfg (.inl body) li ji)
    | caseStmt v body =>
      simp only [annotateCStmtAux, AnnStmt.erase_caseStmt]
      exact congrArg (CStmt.caseStmt v) (erase_annotateCStmt_aux cfg (.inl body) li ji)
    | defaultStmt body =>
      simp only [annotateCStmtAux, AnnStmt.erase_defaultStmt]
      exact congrArg CStmt.defaultStmt (erase_annotateCStmt_aux cfg (.inl body) li ji)
    | labelStmt lbl body =>
      simp only [annotateCStmtAux, AnnStmt.erase_labelStmt]
      exact congrArg (CStmt.labelStmt lbl) (erase_annotateCStmt_aux cfg (.inl body) li ji)
  | .inr ss => by
    intro li ji
    cases ss with
    | nil => rfl
    | cons hd tl =>
      simp only [annotateCStmtListAux, AnnStmt.eraseList_cons]
      have h1 := erase_annotateCStmt_aux cfg (.inl hd) li ji
      have h2 := erase_annotateCStmt_aux cfg (.inr tl)
        (annotateCStmtAux cfg li ji hd).2.1
        (annotateCStmtAux cfg li ji hd).2.2
      rw [h1, h2]
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss

/-- Universal erasure theorem for `annotateCStmt`: any `AnnConfig` erases back to `s`. -/
theorem erase_annotateCStmt (cfg : AnnConfig) (s : CStmt) :
    (annotateCStmt cfg s).erase = s :=
  erase_annotateCStmt_aux cfg (.inl s) 0 0

/-- Replace element `idx` in a list of annotated statements using `f`. -/
def annListModifyAt : Nat → (AnnStmt → AnnStmt) → List AnnStmt → List AnnStmt
  | _, _, [] => []
  | 0, f, s :: ss => f s :: ss
  | n + 1, f, s :: ss => s :: annListModifyAt n f ss

theorem eraseList_annListModifyAt {n : Nat} {f : AnnStmt → AnnStmt} {ss : List AnnStmt}
    (hf : ∀ s, (f s).erase = s.erase) :
    AnnStmt.eraseList (annListModifyAt n f ss) = AnnStmt.eraseList ss := by
  induction ss generalizing n with
  | nil => cases n <;> rfl
  | cons hd tl ih =>
    cases n with
    | zero => simp [annListModifyAt, hf]
    | succ k => simp [annListModifyAt, ih]

/-! ## 2. Monotonicity, Switch Dispatch, Loop Intros, and Statement-List Splitting -/

/-- Pointwise implication between two `ContPost` continuations. -/
def ContPost.Le (k1 k2 : ContPost) : Prop :=
  (∀ s, k1.normal s → k2.normal s) ∧
  (∀ s, k1.onBreak s → k2.onBreak s) ∧
  (∀ s, k1.onContinue s → k2.onContinue s) ∧
  (∀ v m os, k1.onReturn v m os → k2.onReturn v m os) ∧
  (∀ lbl s, k1.onGoto lbl s → k2.onGoto lbl s)

theorem ContPost.Le.refl (k : ContPost) : ContPost.Le k k :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩

theorem ContPost.Le.trans {k1 k2 k3 : ContPost} (h12 : k1.Le k2) (h23 : k2.Le k3) : k1.Le k3 :=
  ⟨fun s h => h23.1 s (h12.1 s h),
   fun s h => h23.2.1 s (h12.2.1 s h),
   fun s h => h23.2.2.1 s (h12.2.2.1 s h),
   fun v m os h => h23.2.2.2.1 v m os (h12.2.2.2.1 v m os h),
   fun lbl s h => h23.2.2.2.2 lbl s (h12.2.2.2.2 lbl s h)⟩

private theorem vcBranch_mono {v : Val} {Kt1 Kf1 Kt2 Kf2 : Prop}
    (ht : Kt1 → Kt2) (hf : Kf1 → Kf2) (h : vcBranch v Kt1 Kf1) : vcBranch v Kt2 Kf2 := by
  unfold vcBranch at h ⊢
  cases hvt : vcTruthy v with
  | none => simp [hvt] at h
  | some P =>
    simp only [hvt] at h ⊢
    exact ⟨fun hp => ht (h.1 hp), fun hnp => hf (h.2 hnp)⟩

private theorem vcUnary_mono {op : UnOp} {v : Val} {K1 K2 : Val → CTy → Prop}
    (hk : ∀ rv rt, K1 rv rt → K2 rv rt) (h : vcUnary op v K1) : vcUnary op v K2 := by
  unfold vcUnary at h ⊢
  cases v with
  | int k bv => exact ⟨h.1, hk _ _ h.2⟩
  | _ =>
    cases he : Sem.evalUnary op _ <;> simp [he] at h ⊢
    exact hk _ _ h

private theorem vcBindVal_mono {v : Val} {K1 K2 : Val → Prop}
    (hk : ∀ x, K1 x → K2 x) (h : vcBindVal v K1) : vcBindVal v K2 := by
  unfold vcBindVal at h ⊢
  cases v with
  | int k bv => exact fun bv' heq => hk _ (h bv' heq)
  | ptr b off => exact fun off' heq => hk _ (h off' heq)
  | _ => exact hk _ h

private theorem vcSelect_mono {tags : TypeEnv} {m : Mem} {w : Want} {address : Bool}
    {b : BlockId} {off : Int64} {ty : CTy} {parent : Option PtrOrigin} {field : Option String}
    {K1 K2 : Option PtrOrigin → Prop} (hk : ∀ origin, K1 origin → K2 origin)
    (h : vcSelect tags m w address b off ty parent field K1) :
    vcSelect tags m w address b off ty parent field K2 := by
  unfold vcSelect at h ⊢
  cases hs : Sem.selectionOrigin tags m w address b off ty parent field <;> simp_all

private theorem vcReadHeapPlace_mono {prog : Prog} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {off : Int64} {ty : CTy}
    {K1 K2 : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh')
    (h : vcReadHeapPlace prog s mv mh b off ty K1) :
    vcReadHeapPlace prog s mv mh b off ty K2 := by
  unfold vcReadHeapPlace at h ⊢
  cases hu : ty.unqual <;> simp only [hu] at h ⊢
  case array => exact hk _ _ _ _ _ h
  all_goals
    rcases h with ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    cases hr : Sem.readVal prog.tags s.mem b off ty with
    | none => simp [hr] at h4
    | some v => simp only [hr] at h4 ⊢; exact hk _ _ _ _ _ h4

private theorem vcReadDerefPlace_mono {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {off : Int64} {ty : CTy}
    {K1 K2 : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh')
    (h : vcReadDerefPlace prog cfg s mv mh b off ty K1) :
    vcReadDerefPlace prog cfg s mv mh b off ty K2 := by
  unfold vcReadDerefPlace at h ⊢
  cases hu : ty.unqual <;> simp only [hu] at h ⊢
  case array => exact hk _ _ _ _ _ h
  all_goals
    rcases h with ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    cases hr : Sem.readVal prog.tags s.mem b off ty with
    | some v => simp only [hr] at h4 ⊢; exact hk _ _ _ _ _ h4
    | none =>
      simp only [hr] at h4 ⊢
      cases ha : cfg.allowUndefUIntRead with
      | false => simp [ha] at h4
      | true =>
        simp only [ha] at h4 ⊢
        rw [← hu] at h4 ⊢
        cases hi : ty.unqual.intKind? with
        | none => simp [hi] at h4
        | some k => simp only [hi] at h4 ⊢; exact ⟨h4.1, h4.2.1, fun v => hk _ _ _ _ _ (h4.2.2 v)⟩

private theorem vcReadAggPlace_mono {prog : Prog} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {off : Int64} {ty : CTy}
    {K1 K2 : List MemByte → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ bs t s' mv' mh', K1 bs t s' mv' mh' → K2 bs t s' mv' mh')
    (h : vcReadAggPlace prog s mv mh b off ty K1) :
    vcReadAggPlace prog s mv mh b off ty K2 := by
  unfold vcReadAggPlace at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  cases hr : s.mem.readBytes b off (sizeofTy prog.tags ty) with
  | none => simp [hr] at h4
  | some bs => simp only [hr] at h4 ⊢; exact hk _ _ _ _ _ h4

private theorem vcReadDiscardPlace_mono {prog : Prog} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {off : Int64} {ty : CTy}
    {K1 K2 : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ s' mv' mh', K1 s' mv' mh' → K2 s' mv' mh')
    (h : vcReadDiscardPlace prog s mv mh b off ty K1) :
    vcReadDiscardPlace prog s mv mh b off ty K2 := by
  unfold vcReadDiscardPlace at h ⊢
  cases hu : ty.unqual <;> simp only [hu] at h ⊢
  case array => exact hk _ _ _ h
  case structTy | unionTy | anonStruct | anonUnion =>
    exact vcReadAggPlace_mono (fun _ _ s' mv' mh' h' => hk s' mv' mh' h') h
  all_goals
    exact vcReadHeapPlace_mono (fun _ _ s' mv' mh' h' => hk s' mv' mh' h') h

private theorem vcAssignPlaceFinish_mono {prog : Prog} {cfg : PointerConfig} {op : AssignOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {off : Int64} {fty : CTy} {rval : Val} {rty : CTy}
    {K1 K2 : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh')
    (h : vcAssignPlaceFinish prog cfg op s mv mh b off fty rval rty K1) :
    vcAssignPlaceFinish prog cfg op s mv mh b off fty rval rty K2 := by
  unfold vcAssignPlaceFinish at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  cases hop : Sem.assignOpToBin? op with
  | none =>
    simp only [hop] at h3 ⊢
    refine vcCast_mono h3 (fun cv _ hc => ⟨hc.1, ?_⟩)
    cases hw : Sem.writeVal s.mem b off fty cv with
    | none => simp [hw] at hc
    | some m' => simp only [hw] at hc ⊢; exact hk _ _ _ _ _ hc.2
  | some bop =>
    simp only [hop] at h3 ⊢
    cases hr : Sem.readVal prog.tags s.mem b off fty with
    | none =>
      simp only [hr] at h3 ⊢
      rcases h3 with ⟨ha, hbop, hptr, hnc, hval, hblk, hk1⟩
      exact ⟨ha, hbop, hptr, hnc, hval, hblk, hk _ _ _ _ _ hk1⟩
    | some oldV =>
      simp only [hr] at h3 ⊢
      refine vcBinary_mono h3 (fun rawV _ hb => vcCast_mono hb (fun cv _ hc => ⟨hc.1, ?_⟩))
      cases hw : Sem.writeVal s.mem b off fty cv with
      | none => simp [hw] at hc
      | some m' => simp only [hw] at hc ⊢; exact hk _ _ _ _ _ hc.2

private theorem vcWriteAggPlace_mono {prog : Prog} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {off : Int64} {fty : CTy} {bs : List MemByte}
    {K1 K2 : List MemByte → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ bs' t s' mv' mh', K1 bs' t s' mv' mh' → K2 bs' t s' mv' mh')
    (h : vcWriteAggPlace prog s mv mh b off fty bs K1) :
    vcWriteAggPlace prog s mv mh b off fty bs K2 := by
  unfold vcWriteAggPlace at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, h3, h4, ?_⟩
  cases hw : s.mem.writeBytes b off bs with
  | none => simp [hw] at h5
  | some m' => simp only [hw] at h5 ⊢; exact hk _ _ _ _ _ h5

private theorem vcIncDecPlaceFinish_mono {prog : Prog} {cfg : PointerConfig} {op : IncDecOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {off : Int64} {lty : CTy}
    {K1 K2 : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh')
    (h : vcIncDecPlaceFinish prog cfg op s mv mh b off lty K1) :
    vcIncDecPlaceFinish prog cfg op s mv mh b off lty K2 := by
  unfold vcIncDecPlaceFinish at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  cases hr : Sem.readVal prog.tags s.mem b off lty with
  | none => simp [hr] at h3
  | some oldV =>
    simp only [hr] at h3 ⊢
    refine vcBinary_mono h3 (fun newV _ hb => ?_)
    cases hw : Sem.writeVal s.mem b off lty newV with
    | none => simp [hw] at hb
    | some m' => simp only [hw] at hb ⊢; exact hk _ _ _ _ _ hb

private theorem vcExpr_mono_rval_case (prog : Prog) (cfg : PointerConfig) (contracts : ContractEnv)
    (baseEnv : Env) (e : CExpr)
    (ihL : ∀ e', sizeOf e' < sizeOf e → ∀ s mv mh address K1 K2,
      (∀ b o t origin s' mv' mh', K1 b o t origin s' mv' mh' → K2 b o t origin s' mv' mh') →
      vcExprLOrigin prog cfg contracts baseEnv s mv mh address e' K1 →
      vcExprLOrigin prog cfg contracts baseEnv s mv mh address e' K2)
    (ihR : ∀ e', sizeOf e' < sizeOf e → ∀ s mv mh K1 K2,
      (∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh') →
      vcExprR prog cfg contracts baseEnv s mv mh e' K1 →
      vcExprR prog cfg contracts baseEnv s mv mh e' K2)
    (ihD : ∀ e', sizeOf e' < sizeOf e → ∀ s mv mh K1 K2,
      (∀ s' mv' mh', K1 s' mv' mh' → K2 s' mv' mh') →
      vcExprDiscard prog cfg contracts baseEnv s mv mh e' K1 →
      vcExprDiscard prog cfg contracts baseEnv s mv mh e' K2)
    (ihA : ∀ es, sizeOf es < sizeOf e → ∀ s mv mh done K1 K2,
      (∀ s' vs, K1 s' vs → K2 s' vs) →
      vcCallArgs prog cfg contracts baseEnv s mv mh es done K1 →
      vcCallArgs prog cfg contracts baseEnv s mv mh es done K2) :
    ∀ s mv mh K1 K2,
      (∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh') →
      vcExprR prog cfg contracts baseEnv s mv mh e K1 →
      vcExprR prog cfg contracts baseEnv s mv mh e K2 := by
  intro s mv mh K1 K2 hk h
  cases e with
  | paren e1 =>
    unfold vcExprR at h ⊢
    exact ihR e1 (by simp; try omega) s mv mh K1 K2 hk h
  | lit _ _ _ _ _ => unfold vcExprR at h ⊢; exact hk _ _ _ _ _ h
  | strLit str =>
    unfold vcExprR vcStrLit at h ⊢
    exact ⟨h.1, fun bid hle base => hk _ _ _ _ _ (h.2 bid hle base)⟩
  | sizeOfTy _ => unfold vcExprR at h ⊢; exact hk _ _ _ _ _ h
  | sizeOfExpr e1 =>
    unfold vcExprR at h ⊢
    cases ht : Sem.exprType? prog.tags (s.typeEnv baseEnv) prog.fnProtos e1 with
    | none => simp [ht] at h
    | some ty => simp only [ht] at h ⊢; exact hk _ _ _ _ _ h
  | var x =>
    unfold vcExprR at h ⊢
    cases hr : s.regs.lookup x with
    | some p => simp only [hr] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, hk _ _ _ _ _ h.2.2.2⟩
    | none =>
      simp only [hr] at h ⊢
      cases hs : s.stack.lookup x with
      | some p => simp only [hs] at h ⊢; exact vcReadHeapPlace_mono hk h
      | none =>
        simp only [hs] at h ⊢
        cases hb : baseEnv.lookup x with
        | some p => simp only [hb] at h ⊢; exact vcReadHeapPlace_mono hk h
        | none =>
          simp only [hb] at h ⊢
          cases he : Sem.enumConst? prog.tags x with
          | some ev => simp only [he] at h ⊢; exact hk _ _ _ _ _ h
          | none =>
            simp only [he] at h ⊢
            cases hp : prog.fnProtos x with
            | none => simp [hp] at h
            | some sig => simp only [hp] at h ⊢; exact hk _ _ _ _ _ h
  | unary op e1 =>
    unfold vcExprR at h ⊢
    exact ihR e1 (by simp; try omega) s mv mh _ _
      (fun v _ s1 mv1 mh1 h1 => vcUnary_mono (fun rv rt => hk rv rt s1 mv1 mh1) h1) h
  | cast target e1 =>
    unfold vcExprR at h ⊢
    exact ihR e1 (by simp; try omega) s mv mh _ _
      (fun v _ s1 mv1 mh1 h1 => vcCast_mono h1 (fun cv _ => hk cv target s1 mv1 mh1)) h
  | binary op l r =>
    unfold vcExprR at h ⊢
    refine ihR l (by simp; try omega) s mv mh _ _ (fun v1 t1 s1 mv1 mh1 h1 => ?_) h
    refine ihR r (by simp; try omega) s1 mv1 mh1 _ _ (fun v2 t2 s2 mv2 mh2 h2 => ?_) h1
    exact vcBinary_mono h2 (fun rv rt => hk rv rt s2 mv2 mh2)
  | logAnd l r =>
    unfold vcExprR at h ⊢
    refine ihR l (by simp; try omega) s mv mh _ _ (fun v1 _ s1 mv1 mh1 h1 => ?_) h
    refine vcBranch_mono (fun ht => ?_) (hk _ _ _ _ _) h1
    refine ihR r (by simp; try omega) s1 [] [] _ _ (fun v2 _ s2 mv2 mh2 h2 => ?_) ht
    exact vcBranch_mono (hk _ _ _ _ _) (hk _ _ _ _ _) h2
  | logOr l r =>
    unfold vcExprR at h ⊢
    refine ihR l (by simp; try omega) s mv mh _ _ (fun v1 _ s1 mv1 mh1 h1 => ?_) h
    refine vcBranch_mono (hk _ _ _ _ _) (fun hf => ?_) h1
    refine ihR r (by simp; try omega) s1 [] [] _ _ (fun v2 _ s2 mv2 mh2 h2 => ?_) hf
    exact vcBranch_mono (hk _ _ _ _ _) (hk _ _ _ _ _) h2
  | cond c t f =>
    unfold vcExprR at h ⊢
    refine ihR c (by simp; try omega) s mv mh _ _ (fun vc _ s1 _ _ h1 => ?_) h
    exact vcBranch_mono
      (ihR t (by simp; try omega) s1 [] [] K1 K2 hk)
      (ihR f (by simp; try omega) s1 [] [] K1 K2 hk) h1
  | comma l r =>
    unfold vcExprR at h ⊢
    exact ihD l (by simp; try omega) s mv mh _ _
      (fun s1 _ _ h1 => ihR r (by simp; try omega) s1 [] [] K1 K2 hk h1) h
  | addrOf l =>
    unfold vcExprR at h ⊢
    exact ihL l (by simp; try omega) s mv mh true _ _
      (fun b off ty origin s1 mv1 mh1 h1 => hk (.ptr b off origin) (.ptr ty) s1 mv1 mh1 h1) h
  | deref e1 =>
    unfold vcExprR at h ⊢
    refine ihR e1 (by simp; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
    cases hu : pty.unqual <;> simp only [hu] at h1 ⊢
    all_goals try exact h1
    · cases p with
      | ptr b off => exact vcSelect_mono (fun _ => vcReadDerefPlace_mono (fun _ _ _ _ _ => hk _ _ _ _ _)) h1
      | _ => exact h1
    · cases p with
      | fnPtr nm => exact hk _ _ _ _ _ h1
      | _ => exact h1
  | index base idx =>
    unfold vcExprR at h ⊢
    refine ihR base (by simp; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
    refine ihR idx (by simp; try omega) s1 mv1 mh1 _ _ (fun iv _ s2 mv2 mh2 h2 => ?_) h1
    cases hu : pty.unqual <;> simp only [hu] at h2 ⊢
    all_goals try exact h2
    cases hvi : Sem.valAsInt? iv with
    | none => simp [hvi] at h2
    | some kv =>
      simp only [hvi] at h2 ⊢
      cases ha : Sem.evalSubscript cfg prog.tags s2.mem p _ kv.2
          (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos base) false with
      | none => simp [ha] at h2
      | some pv =>
        simp only [ha] at h2 ⊢
        cases pv with
        | ptr b off => exact vcSelect_mono (fun _ => vcReadHeapPlace_mono (fun _ _ _ _ _ => hk _ _ _ _ _)) h2
        | _ => exact h2
  | member base fld =>
    unfold vcExprR at h ⊢
    refine ihL base (by simp; try omega) s mv mh false _ _ (fun b off sty _ s1 mv1 mh1 h1 => ?_) h
    cases hfl : fieldLayout? prog.tags sty fld with
    | none => simp [hfl] at h1
    | some fl => simp only [hfl] at h1 ⊢; exact vcSelect_mono (fun _ => vcReadHeapPlace_mono (fun _ _ _ _ _ => hk _ _ _ _ _)) h1
  | arrow base fld =>
    unfold vcExprR at h ⊢
    refine ihR base (by simp; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
    cases hu : pty.unqual with
    | ptr sty =>
      simp only [hu] at h1 ⊢
      cases p with
      | ptr b off parent =>
        dsimp only at h1 ⊢
        obtain ⟨hc, h1⟩ := h1
        refine ⟨hc, ?_⟩
        cases hfl : fieldLayout? prog.tags sty fld with
        | none => simp [hfl] at h1
        | some fl => simp only [hfl] at h1 ⊢; exact vcSelect_mono (fun _ => vcReadHeapPlace_mono (fun _ _ _ _ _ => hk _ _ _ _ _)) h1
      | _ => exact h1
    | _ => simp [hu] at h1
  | incDec op lhs =>
    cases lhs with
    | var x =>
      unfold vcExprR at h ⊢
      cases hr : s.regs.lookup x with
      | some p =>
        simp only [hr] at h ⊢
        refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        exact vcBinary_mono h.2.2.2 (fun newV _ hb => vcCast_mono hb (fun cv _ hc =>
          ⟨hc.1, vcBindVal_mono (fun nv => hk _ _ _ _ _) hc.2⟩))
      | none =>
        simp only [hr] at h ⊢
        exact ihL (.var x) (by simp; try omega) s mv mh false _ _
          (fun b off lty _ s1 mv1 mh1 h1 => vcIncDecPlaceFinish_mono hk h1) h
    | _ =>
      unfold vcExprR at h ⊢
      exact ihL _ (by simp; try omega) s mv mh false _ _
        (fun b off lty _ s1 mv1 mh1 h1 => vcIncDecPlaceFinish_mono hk h1) h
  | assign op lhs rhs =>
    cases lhs with
    | var x =>
      unfold vcExprR at h ⊢
      cases hr : s.regs.lookup x with
      | some p =>
        simp only [hr] at h ⊢
        refine ihR rhs (by simp; try omega) s mv mh _ _ (fun rval rty s1 mv1 mh1 h1 => ?_) h
        refine ⟨h1.1, h1.2.1, ?_⟩
        cases hr1 : s1.regs.lookup x with
        | none => simp [hr1] at h1
        | some p1 =>
          simp only [hr1] at h1 ⊢
          refine ⟨h1.2.2.1, ?_⟩
          cases hop : Sem.assignOpToBin? op with
          | none =>
            simp only [hop] at h1 ⊢
            exact vcCast_mono h1.2.2.2 (fun cv _ hc => ⟨hc.1, vcBindVal_mono (fun nv => hk _ _ _ _ _) hc.2⟩)
          | some bop =>
            simp only [hop] at h1 ⊢
            exact ⟨h1.2.2.2.1, vcBinary_mono h1.2.2.2.2 (fun rawV _ hb => vcCast_mono hb (fun cv _ hc =>
              ⟨hc.1, vcBindVal_mono (fun nv => hk _ _ _ _ _) hc.2⟩))⟩
      | none =>
        simp only [hr] at h ⊢
        refine ihL (.var x) (by simp; try omega) s mv mh false _ _ (fun b off lty _ s1 mv1 mh1 h1 => ?_) h
        exact ihR rhs (by simp; try omega) s1 mv1 mh1 _ _
          (fun rval rty s2 mv2 mh2 h2 => vcAssignPlaceFinish_mono hk h2) h1
    | _ =>
      unfold vcExprR at h ⊢
      refine ihL _ (by simp; try omega) s mv mh false _ _ (fun b off lty _ s1 mv1 mh1 h1 => ?_) h
      exact ihR rhs (by simp; try omega) s1 mv1 mh1 _ _
        (fun rval rty s2 mv2 mh2 h2 => vcAssignPlaceFinish_mono hk h2) h1
  | call fn args =>
    unfold vcExprR at h ⊢
    refine ihR fn (by simp; try omega) s mv mh _ _ (fun fnV fnTy sFn mvFn mhFn h1 => ?_) h
    cases fnV with
    | fnPtr sym =>
      cases hft : fnTy.unqual <;> simp only [hft] at h1 ⊢
      all_goals try exact h1
      cases hc : contracts sym with
      | none => simp [hc] at h1
      | some spec =>
        simp only [hc] at h1 ⊢
        refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, ?_⟩
        refine ihA args (by simp; try omega) sFn mvFn mhFn [] _ _ (fun sArgs argVals h2 => ?_) h1.2.2.2.2
        cases hco : Sem.coerceCallArgs sArgs.mem _ _ argVals with
        | none => simp [hco] at h2
        | some coerced =>
          simp only [hco] at h2 ⊢
          exact ⟨h2.1, fun rv m' os' hpo => hk rv _ _ [] [] (h2.2 rv m' os' hpo)⟩
    | _ => exact h1
  | vaStart ap lp =>
    unfold vcExprR at h ⊢
    refine ⟨h.1, ?_⟩
    cases hs : s.stack.lookup ap with
    | some p =>
      simp only [hs] at h ⊢
      refine ⟨h.2.1, ?_⟩
      cases hw : s.mem.writeBytes p.1 0 (List.replicate (sizeofTy prog.tags .vaList) (.byte 1)) with
      | none => simp [hw] at h
      | some m' => simp only [hw] at h ⊢; exact hk _ _ _ _ _ h.2.2
    | none =>
      simp only [hs] at h ⊢
      cases hb : baseEnv.lookup ap with
      | none => simp [hb] at h
      | some p =>
        simp only [hb] at h ⊢
        refine ⟨h.2.1, ?_⟩
        cases hw : s.mem.writeBytes p.1 0 (List.replicate (sizeofTy prog.tags .vaList) (.byte 1)) with
        | none => simp [hw] at h
        | some m' => simp only [hw] at h ⊢; exact hk _ _ _ _ _ h.2.2
  | vaEnd ap =>
    unfold vcExprR at h ⊢
    refine ⟨h.1, ?_⟩
    cases hs : s.stack.lookup ap with
    | some p =>
      simp only [hs] at h ⊢
      refine ⟨h.2.1, ?_⟩
      cases hw : s.mem.writeBytes p.1 0 (List.replicate (sizeofTy prog.tags .vaList) .undef) with
      | none => simp [hw] at h
      | some m' => simp only [hw] at h ⊢; exact hk _ _ _ _ _ h.2.2
    | none =>
      simp only [hs] at h ⊢
      cases hb : baseEnv.lookup ap with
      | none => simp [hb] at h
      | some p =>
        simp only [hb] at h ⊢
        refine ⟨h.2.1, ?_⟩
        cases hw : s.mem.writeBytes p.1 0 (List.replicate (sizeofTy prog.tags .vaList) .undef) with
        | none => simp [hw] at h
        | some m' => simp only [hw] at h ⊢; exact hk _ _ _ _ _ h.2.2
  | bytesLit _ | fltLit _ | vaArg _ _ | stmtExpr _ | blockE _ _ | ifE _ _ _
  | asmE _ _ _ _ | typesCompat _ _ | compoundLit _ _ | offsetOf _ _ =>
    simp only [vcExprR] at h

private theorem vcExpr_mono_discard_case (prog : Prog) (cfg : PointerConfig) (contracts : ContractEnv)
    (baseEnv : Env) (e : CExpr)
    (ihL : ∀ e', sizeOf e' < sizeOf e → ∀ s mv mh address K1 K2,
      (∀ b o t origin s' mv' mh', K1 b o t origin s' mv' mh' → K2 b o t origin s' mv' mh') →
      vcExprLOrigin prog cfg contracts baseEnv s mv mh address e' K1 →
      vcExprLOrigin prog cfg contracts baseEnv s mv mh address e' K2)
    (ihR : ∀ e', sizeOf e' < sizeOf e → ∀ s mv mh K1 K2,
      (∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh') →
      vcExprR prog cfg contracts baseEnv s mv mh e' K1 →
      vcExprR prog cfg contracts baseEnv s mv mh e' K2)
    (ihRSelf : ∀ s mv mh K1 K2,
      (∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh') →
      vcExprR prog cfg contracts baseEnv s mv mh e K1 →
      vcExprR prog cfg contracts baseEnv s mv mh e K2)
    (ihAgg : ∀ e', sizeOf e' < sizeOf e → ∀ s mv mh K1 K2,
      (∀ bs t s' mv' mh', K1 bs t s' mv' mh' → K2 bs t s' mv' mh') →
      vcExprAgg prog cfg contracts baseEnv s mv mh e' K1 →
      vcExprAgg prog cfg contracts baseEnv s mv mh e' K2)
    (ihD : ∀ e', sizeOf e' < sizeOf e → ∀ s mv mh K1 K2,
      (∀ s' mv' mh', K1 s' mv' mh' → K2 s' mv' mh') →
      vcExprDiscard prog cfg contracts baseEnv s mv mh e' K1 →
      vcExprDiscard prog cfg contracts baseEnv s mv mh e' K2) :
    ∀ s mv mh K1 K2,
      (∀ s' mv' mh', K1 s' mv' mh' → K2 s' mv' mh') →
      vcExprDiscard prog cfg contracts baseEnv s mv mh e K1 →
      vcExprDiscard prog cfg contracts baseEnv s mv mh e K2 := by
  intro s mv mh K1 K2 hk h
  cases e with
  | paren e1 =>
    unfold vcExprDiscard at h ⊢
    exact ihD e1 (by simp; try omega) s mv mh K1 K2 hk h
  | comma l r =>
    unfold vcExprDiscard at h ⊢
    exact ihD l (by simp; try omega) s mv mh _ _
      (fun s1 _ _ h1 => ihD r (by simp; try omega) s1 [] [] K1 K2 hk h1) h
  | cond c t f =>
    unfold vcExprDiscard at h ⊢
    refine ihR c (by simp; try omega) s mv mh _ _ (fun vc _ s1 _ _ h1 => ?_) h
    exact vcBranch_mono
      (ihD t (by simp; try omega) s1 [] [] K1 K2 hk)
      (ihD f (by simp; try omega) s1 [] [] K1 K2 hk) h1
  | var x =>
    unfold vcExprDiscard at h ⊢
    cases hr : s.regs.lookup x with
    | some p => simp only [hr] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, hk _ _ _ h.2.2.2⟩
    | none =>
      simp only [hr] at h ⊢
      cases hs : s.stack.lookup x with
      | some p => simp only [hs] at h ⊢; exact vcReadDiscardPlace_mono hk h
      | none =>
        simp only [hs] at h ⊢
        cases hb : baseEnv.lookup x with
        | some p => simp only [hb] at h ⊢; exact vcReadDiscardPlace_mono hk h
        | none =>
          simp only [hb] at h ⊢
          cases he : Sem.enumConst? prog.tags x with
          | some _ => simp only [he] at h ⊢; exact hk _ _ _ h
          | none =>
            simp only [he] at h ⊢
            cases hp : prog.fnProtos x with
            | none => simp [hp] at h
            | some sig => simp only [hp] at h ⊢; exact hk _ _ _ h
  | deref e1 =>
    unfold vcExprDiscard at h ⊢
    refine ihR e1 (by simp; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
    cases hu : pty.unqual <;> simp only [hu] at h1 ⊢
    all_goals try exact h1
    · cases p with
      | ptr b off => exact vcSelect_mono (fun _ => vcReadDiscardPlace_mono hk) h1
      | _ => exact h1
    · cases p with
      | fnPtr nm => exact hk _ _ _ h1
      | _ => exact h1
  | index base idx =>
    unfold vcExprDiscard at h ⊢
    refine ihR base (by simp; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
    refine ihR idx (by simp; try omega) s1 mv1 mh1 _ _ (fun iv _ s2 mv2 mh2 h2 => ?_) h1
    cases hu : pty.unqual <;> simp only [hu] at h2 ⊢
    all_goals try exact h2
    cases hvi : Sem.valAsInt? iv with
    | none => simp [hvi] at h2
    | some kv =>
      simp only [hvi] at h2 ⊢
      cases ha : Sem.evalSubscript cfg prog.tags s2.mem p _ kv.2
          (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos base) false with
      | none => simp [ha] at h2
      | some pv =>
        simp only [ha] at h2 ⊢
        cases pv with
        | ptr b off => exact vcSelect_mono (fun _ => vcReadDiscardPlace_mono hk) h2
        | _ => exact h2
  | member base fld =>
    unfold vcExprDiscard at h ⊢
    refine ihL base (by simp; try omega) s mv mh false _ _ (fun b off sty _ s1 mv1 mh1 h1 => ?_) h
    cases hfl : fieldLayout? prog.tags sty fld with
    | none => simp [hfl] at h1
    | some fl => simp only [hfl] at h1 ⊢; exact vcSelect_mono (fun _ => vcReadDiscardPlace_mono hk) h1
  | arrow base fld =>
    unfold vcExprDiscard at h ⊢
    refine ihR base (by simp; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
    cases hu : pty.unqual with
    | ptr sty =>
      simp only [hu] at h1 ⊢
      cases p with
      | ptr b off parent =>
        dsimp only at h1 ⊢
        obtain ⟨hc, h1⟩ := h1
        refine ⟨hc, ?_⟩
        cases hfl : fieldLayout? prog.tags sty fld with
        | none => simp [hfl] at h1
        | some fl => simp only [hfl] at h1 ⊢; exact vcSelect_mono (fun _ => vcReadDiscardPlace_mono hk) h1
      | _ => exact h1
    | _ => simp [hu] at h1
  | assign op lhs rhs =>
    cases lhs with
    | var x =>
      unfold vcExprDiscard at h ⊢
      cases hr : s.regs.lookup x with
      | some p =>
        simp only [hr] at h ⊢
        refine ihR rhs (by simp; try omega) s mv mh _ _ (fun rval rty s1 mv1 mh1 h1 => ?_) h
        refine ⟨h1.1, h1.2.1, ?_⟩
        cases hr1 : s1.regs.lookup x with
        | none => simp [hr1] at h1
        | some p1 =>
          simp only [hr1] at h1 ⊢
          refine ⟨h1.2.2.1, ?_⟩
          cases hop : Sem.assignOpToBin? op with
          | none =>
            simp only [hop] at h1 ⊢
            exact vcCast_mono h1.2.2.2 (fun cv _ hc => ⟨hc.1, vcBindVal_mono (fun nv => hk _ _ _) hc.2⟩)
          | some bop =>
            simp only [hop] at h1 ⊢
            exact ⟨h1.2.2.2.1, vcBinary_mono h1.2.2.2.2 (fun rawV _ hb => vcCast_mono hb (fun cv _ hc =>
              ⟨hc.1, vcBindVal_mono (fun nv => hk _ _ _) hc.2⟩))⟩
      | none =>
        simp only [hr] at h ⊢
        refine ihL (.var x) (by simp; try omega) s mv mh false _ _ (fun b off lty _ s1 mv1 mh1 h1 => ?_) h
        cases hagg : isAggTy lty with
        | true =>
          simp only [hagg, ↓reduceIte] at h1 ⊢
          refine ⟨h1.1, ?_⟩
          exact ihAgg rhs (by simp; try omega) s1 mv1 mh1 _ _
            (fun bs _ s2 mv2 mh2 h2 => vcWriteAggPlace_mono (fun _ _ => hk) h2) h1.2
        | false =>
          simp only [hagg, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          exact ihR rhs (by simp; try omega) s1 mv1 mh1 _ _
            (fun rval rty s2 mv2 mh2 h2 => vcAssignPlaceFinish_mono (fun _ _ => hk) h2) h1
    | _ =>
      unfold vcExprDiscard at h ⊢
      refine ihL _ (by simp; try omega) s mv mh false _ _ (fun b off lty _ s1 mv1 mh1 h1 => ?_) h
      cases hagg : isAggTy lty with
      | true =>
        simp only [hagg, ↓reduceIte] at h1 ⊢
        refine ⟨h1.1, ?_⟩
        exact ihAgg rhs (by simp; try omega) s1 mv1 mh1 _ _
          (fun bs _ s2 mv2 mh2 h2 => vcWriteAggPlace_mono (fun _ _ => hk) h2) h1.2
      | false =>
        simp only [hagg, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact ihR rhs (by simp; try omega) s1 mv1 mh1 _ _
          (fun rval rty s2 mv2 mh2 h2 => vcAssignPlaceFinish_mono (fun _ _ => hk) h2) h1
  | _ =>
    unfold vcExprDiscard at h ⊢
    exact ihRSelf s mv mh _ _ (fun _ _ => hk) h

private inductive ExprMonoWork where
  | lval (e : CExpr)
  | rval (e : CExpr)
  | agg (e : CExpr)
  | discard (e : CExpr)
  | callArgs (es : List CExpr)

private noncomputable def ExprMonoWork.measure : ExprMonoWork → Nat
  | .lval e => 2 * sizeOf e
  | .rval e => 2 * sizeOf e
  | .agg e => 2 * sizeOf e
  | .discard e => 2 * sizeOf e + 1
  | .callArgs es => 2 * sizeOf es

private def ExprMonoProp (prog : Prog) (cfg : PointerConfig) (contracts : ContractEnv)
    (baseEnv : Env) : ExprMonoWork → Prop
  | .lval e => ∀ s mv mh address K1 K2,
      (∀ b o t origin s' mv' mh', K1 b o t origin s' mv' mh' → K2 b o t origin s' mv' mh') →
      vcExprLOrigin prog cfg contracts baseEnv s mv mh address e K1 →
      vcExprLOrigin prog cfg contracts baseEnv s mv mh address e K2
  | .rval e => ∀ s mv mh K1 K2,
      (∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh') →
      vcExprR prog cfg contracts baseEnv s mv mh e K1 →
      vcExprR prog cfg contracts baseEnv s mv mh e K2
  | .agg e => ∀ s mv mh K1 K2,
      (∀ bs t s' mv' mh', K1 bs t s' mv' mh' → K2 bs t s' mv' mh') →
      vcExprAgg prog cfg contracts baseEnv s mv mh e K1 →
      vcExprAgg prog cfg contracts baseEnv s mv mh e K2
  | .discard e => ∀ s mv mh K1 K2,
      (∀ s' mv' mh', K1 s' mv' mh' → K2 s' mv' mh') →
      vcExprDiscard prog cfg contracts baseEnv s mv mh e K1 →
      vcExprDiscard prog cfg contracts baseEnv s mv mh e K2
  | .callArgs es => ∀ s mv mh done K1 K2,
      (∀ s' vs, K1 s' vs → K2 s' vs) →
      vcCallArgs prog cfg contracts baseEnv s mv mh es done K1 →
      vcCallArgs prog cfg contracts baseEnv s mv mh es done K2

private theorem vcExpr_mono_aux (prog : Prog) (cfg : PointerConfig) (contracts : ContractEnv)
    (baseEnv : Env) (w : ExprMonoWork) :
    ExprMonoProp prog cfg contracts baseEnv w := by
  have hmain : ∀ n (w : ExprMonoWork), w.measure = n → ExprMonoProp prog cfg contracts baseEnv w := by
    intro n
    refine Nat.strongRecOn n fun n ih w hmeas => ?_
    subst hmeas
    have ih' : ∀ w', w'.measure < w.measure → ExprMonoProp prog cfg contracts baseEnv w' :=
      fun w' hlt => ih w'.measure hlt w' rfl
    cases w with
    | lval e =>
      intro s mv mh address K1 K2 hk h
      cases e with
      | paren e1 =>
        unfold vcExprLOrigin at h ⊢
        exact ih' (.lval e1) (by simp [ExprMonoWork.measure]; try omega) s mv mh address K1 K2 hk h
      | var x =>
        unfold vcExprLOrigin at h ⊢
        refine ⟨h.1, ?_⟩
        cases hs : s.stack.lookup x with
        | some p => simp only [hs] at h ⊢; exact hk _ _ _ _ _ _ _ h.2
        | none =>
          simp only [hs] at h ⊢
          cases hb : baseEnv.lookup x with
          | none => simp [hb] at h
          | some p => simp only [hb] at h ⊢; exact hk _ _ _ _ _ _ _ h.2
      | deref e1 =>
        unfold vcExprLOrigin at h ⊢
        refine ih' (.rval e1) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
        cases hu : pty.unqual <;> simp only [hu] at h1 ⊢
        all_goals try exact h1
        cases p with
        | ptr b off => exact vcSelect_mono (fun _ => hk _ _ _ _ _ _ _) h1
        | _ => exact h1
      | index base idx =>
        unfold vcExprLOrigin at h ⊢
        refine ih' (.rval base) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
        refine ih' (.rval idx) (by simp [ExprMonoWork.measure]; try omega) s1 mv1 mh1 _ _ (fun iv _ s2 mv2 mh2 h2 => ?_) h1
        cases hu : pty.unqual <;> simp only [hu] at h2 ⊢
        all_goals try exact h2
        cases hvi : Sem.valAsInt? iv with
        | none => simp [hvi] at h2
        | some kv =>
          simp only [hvi] at h2 ⊢
          cases ha : Sem.evalSubscript cfg prog.tags s2.mem p _ kv.2
              (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos base) address with
          | none => simp [ha] at h2
          | some pv =>
            simp only [ha] at h2 ⊢
            cases pv with
            | ptr b off => exact vcSelect_mono (fun _ => hk _ _ _ _ _ _ _) h2
            | _ => exact h2
      | member base fld =>
        unfold vcExprLOrigin at h ⊢
        refine ih' (.lval base) (by simp [ExprMonoWork.measure]; try omega) s mv mh false _ _ (fun b off sty _ s1 mv1 mh1 h1 => ?_) h
        cases hfl : fieldLayout? prog.tags sty fld with
        | none => simp [hfl] at h1
        | some fl => simp only [hfl] at h1 ⊢; exact vcSelect_mono (fun _ => hk _ _ _ _ _ _ _) h1
      | arrow base fld =>
        unfold vcExprLOrigin at h ⊢
        refine ih' (.rval base) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
        cases hu : pty.unqual with
        | ptr sty =>
          simp only [hu] at h1 ⊢
          cases p with
          | ptr b off parent =>
            dsimp only at h1 ⊢
            obtain ⟨hc, h1⟩ := h1
            refine ⟨hc, ?_⟩
            cases hfl : fieldLayout? prog.tags sty fld with
            | none => simp [hfl] at h1
            | some fl => simp only [hfl] at h1 ⊢; exact vcSelect_mono (fun _ => hk _ _ _ _ _ _ _) h1
          | _ => exact h1
        | _ => simp [hu] at h1
      | _ => simp only [vcExprLOrigin] at h
    | rval e =>
      exact vcExpr_mono_rval_case prog cfg contracts baseEnv e
        (fun e' hlt => ih' (.lval e') (by simp only [ExprMonoWork.measure]; omega))
        (fun e' hlt => ih' (.rval e') (by simp only [ExprMonoWork.measure]; omega))
        (fun e' hlt => ih' (.discard e') (by simp only [ExprMonoWork.measure]; omega))
        (fun es hlt => ih' (.callArgs es) (by simp only [ExprMonoWork.measure]; omega))
    | agg e =>
      intro s mv mh K1 K2 hk h
      cases e with
      | paren e1 =>
        unfold vcExprAgg at h ⊢
        exact ih' (.agg e1) (by simp [ExprMonoWork.measure]; try omega) s mv mh K1 K2 hk h
      | var x =>
        unfold vcExprAgg at h ⊢
        refine ⟨h.1, ?_⟩
        cases hs : s.stack.lookup x with
        | some p => simp only [hs] at h ⊢; exact vcReadAggPlace_mono hk h.2
        | none =>
          simp only [hs] at h ⊢
          cases hb : baseEnv.lookup x with
          | none => simp [hb] at h
          | some p => simp only [hb] at h ⊢; exact vcReadAggPlace_mono hk h.2
      | deref e1 =>
        unfold vcExprAgg at h ⊢
        refine ih' (.rval e1) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
        cases hu : pty.unqual <;> simp only [hu] at h1 ⊢
        all_goals try exact h1
        cases p with
        | ptr b off => exact vcSelect_mono (fun _ => vcReadAggPlace_mono hk) h1
        | _ => exact h1
      | index base idx =>
        unfold vcExprAgg at h ⊢
        refine ih' (.rval base) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
        refine ih' (.rval idx) (by simp [ExprMonoWork.measure]; try omega) s1 mv1 mh1 _ _ (fun iv _ s2 mv2 mh2 h2 => ?_) h1
        cases hu : pty.unqual <;> simp only [hu] at h2 ⊢
        all_goals try exact h2
        cases hvi : Sem.valAsInt? iv with
        | none => simp [hvi] at h2
        | some kv =>
          simp only [hvi] at h2 ⊢
          cases ha : Sem.evalSubscript cfg prog.tags s2.mem p _ kv.2
              (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos base) false with
          | none => simp [ha] at h2
          | some pv =>
            simp only [ha] at h2 ⊢
            cases pv with
            | ptr b off => exact vcSelect_mono (fun _ => vcReadAggPlace_mono hk) h2
            | _ => exact h2
      | member base fld =>
        unfold vcExprAgg at h ⊢
        refine ih' (.lval base) (by simp [ExprMonoWork.measure]; try omega) s mv mh false _ _ (fun b off sty _ s1 mv1 mh1 h1 => ?_) h
        cases hfl : fieldLayout? prog.tags sty fld with
        | none => simp [hfl] at h1
        | some fl => simp only [hfl] at h1 ⊢; exact vcSelect_mono (fun _ => vcReadAggPlace_mono hk) h1
      | arrow base fld =>
        unfold vcExprAgg at h ⊢
        refine ih' (.rval base) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _ (fun p pty s1 mv1 mh1 h1 => ?_) h
        cases hu : pty.unqual with
        | ptr sty =>
          simp only [hu] at h1 ⊢
          cases p with
          | ptr b off parent =>
            dsimp only at h1 ⊢
            obtain ⟨hc, h1⟩ := h1
            refine ⟨hc, ?_⟩
            cases hfl : fieldLayout? prog.tags sty fld with
            | none => simp [hfl] at h1
            | some fl => simp only [hfl] at h1 ⊢; exact vcSelect_mono (fun _ => vcReadAggPlace_mono hk) h1
          | _ => exact h1
        | _ => simp [hu] at h1
      | cond c t f =>
        unfold vcExprAgg at h ⊢
        refine ih' (.rval c) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _ (fun vc _ s1 _ _ h1 => ?_) h
        exact vcBranch_mono
          (ih' (.agg t) (by simp [ExprMonoWork.measure]; try omega) s1 [] [] K1 K2 hk)
          (ih' (.agg f) (by simp [ExprMonoWork.measure]; try omega) s1 [] [] K1 K2 hk) h1
      | comma l r =>
        unfold vcExprAgg at h ⊢
        exact ih' (.discard l) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _
          (fun s1 _ _ h1 => ih' (.agg r) (by simp [ExprMonoWork.measure]; try omega) s1 [] [] K1 K2 hk h1) h
      | assign op lhs rhs =>
        unfold vcExprAgg at h ⊢
        cases op with
        | eq =>
          simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
          refine ih' (.lval lhs) (by simp [ExprMonoWork.measure]; try omega) s mv mh false _ _ (fun b off lty _ s1 mv1 mh1 h1 => ?_) h
          exact ih' (.agg rhs) (by simp [ExprMonoWork.measure]; try omega) s1 mv1 mh1 _ _
            (fun bs _ s2 mv2 mh2 h2 => vcWriteAggPlace_mono hk h2) h1
        | _ => simp at h
      | _ => simp only [vcExprAgg] at h
    | discard e =>
      exact vcExpr_mono_discard_case prog cfg contracts baseEnv e
        (fun e' hlt => ih' (.lval e') (by simp only [ExprMonoWork.measure]; omega))
        (fun e' hlt => ih' (.rval e') (by simp only [ExprMonoWork.measure]; omega))
        (ih' (.rval e) (by simp only [ExprMonoWork.measure]; omega))
        (fun e' hlt => ih' (.agg e') (by simp only [ExprMonoWork.measure]; omega))
        (fun e' hlt => ih' (.discard e') (by simp only [ExprMonoWork.measure]; omega))
    | callArgs es =>
      intro s mv mh done K1 K2 hk h
      cases es with
      | nil => unfold vcCallArgs at h ⊢; exact hk _ _ h
      | cons a rest =>
        unfold vcCallArgs at h ⊢
        exact ih' (.rval a) (by simp [ExprMonoWork.measure]; try omega) s mv mh _ _
          (fun v ty s1 mv1 mh1 h1 => ih' (.callArgs rest) (by simp [ExprMonoWork.measure]; try omega)
            s1 mv1 mh1 (done ++ [(v, ty)]) K1 K2 hk h1) h
  exact hmain w.measure w rfl

theorem vcExprR_mono {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : CExpr}
    {K1 K2 : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ v t s' mv' mh', K1 v t s' mv' mh' → K2 v t s' mv' mh')
    (h : vcExprR prog cfg contracts baseEnv s mv mh e K1) :
    vcExprR prog cfg contracts baseEnv s mv mh e K2 :=
  vcExpr_mono_aux prog cfg contracts baseEnv (.rval e) s mv mh K1 K2 hk h

theorem vcExprDiscard_mono {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : CExpr}
    {K1 K2 : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ s' mv' mh', K1 s' mv' mh' → K2 s' mv' mh')
    (h : vcExprDiscard prog cfg contracts baseEnv s mv mh e K1) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh e K2 :=
  vcExpr_mono_aux prog cfg contracts baseEnv (.discard e) s mv mh K1 K2 hk h

private theorem vcDeclList_mono {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {k1 k2 : ContPost} (hle : ∀ s, k1.normal s → k2.normal s) :
    ∀ ds s, vcDeclList prog cfg contracts baseEnv k1 ds s →
      vcDeclList prog cfg contracts baseEnv k2 ds s
  | [], s, h => hle s h
  | (d, isStk) :: rest, s, h => by
    unfold vcDeclList at h ⊢
    cases hst : d.isStatic with
    | true =>
      simp only [hst, ↓reduceIte] at h ⊢
      exact vcDeclList_mono hle rest s h
    | false =>
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases isStk with
      | true =>
        simp only [↓reduceIte] at h ⊢
        cases hi : d.init? with
        | none =>
          simp only [hi] at h ⊢
          rcases h with ⟨hsz, hal, hreg, hcont⟩
          exact ⟨hsz, hal, hreg, fun bid hle' base hba => vcDeclList_mono hle rest _ (hcont bid hle' base hba)⟩
        | some iv =>
          cases iv with
          | expr e =>
            simp only [hi] at h ⊢
            cases hagg : isAggTy d.ty with
            | true =>
              simp only [hagg, ↓reduceIte] at h ⊢
              refine vcExpr_mono_aux prog cfg contracts baseEnv (.agg e) s [] [] _ _ (fun bs _ s1 _ _ h1 => ?_) h
              rcases h1 with ⟨hsz, hal, hlen, hreg, hcont⟩
              refine ⟨hsz, hal, hlen, hreg, fun bid hle' base hba => ?_⟩
              have hc := hcont bid hle' base hba
              cases hw : (allocAt s1.mem bid hle' _ _ .rw .stack base (fun _ => .undef) hsz hal hba).writeBytes bid 0 bs with
              | none => simp [hw] at hc
              | some m' => simp only [hw] at hc ⊢; exact vcDeclList_mono hle rest _ hc
            | false =>
              simp only [hagg, Bool.false_eq_true, ↓reduceIte] at h ⊢
              refine vcExprR_mono (fun rv _ s1 _ _ h1 => vcCast_mono h1 (fun cv _ h2 => ?_)) h
              rcases h2 with ⟨hsz, hal, hvt, hreg, hcont⟩
              refine ⟨hsz, hal, hvt, hreg, fun bid hle' base hba => ?_⟩
              have hc := hcont bid hle' base hba
              cases hw : Sem.writeVal (allocAt s1.mem bid hle' _ _ .rw .stack base (fun _ => .undef) hsz hal hba) bid 0 d.ty.stripConst cv with
              | none => simp [hw] at hc
              | some m' => simp only [hw] at hc ⊢; exact vcDeclList_mono hle rest _ hc
          | list _ | intSeq _ _ | field _ _ => simp [hi] at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hi : d.init? with
        | none =>
          simp only [hi] at h ⊢
          exact ⟨h.1, h.2.1, h.2.2.1, vcDeclList_mono hle rest _ h.2.2.2⟩
        | some iv =>
          cases iv with
          | expr e =>
            simp only [hi] at h ⊢
            exact vcExprR_mono (fun rv _ s1 _ _ h1 => vcCast_mono h1 (fun cv _ h2 =>
              ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, vcBindVal_mono (fun v0 => vcDeclList_mono hle rest _) h2.2.2.2.2⟩)) h
          | list _ | intSeq _ _ | field _ _ => simp [hi] at h

private noncomputable def stmtMonoMeasure : AnnStmt ⊕ List AnnStmt ⊕ List AnnStmt.GotoFrame → Nat
  | .inl stmt => sizeOf stmt
  | .inr (.inl ss) => sizeOf ss
  | .inr (.inr fs) => AnnStmt.framesSize fs

private def StmtMonoProp (strict : Bool) (prog : Prog) (cfg : PointerConfig)
    (contracts : ContractEnv) (baseEnv : Env) (retTy : CTy) :
    AnnStmt ⊕ List AnnStmt ⊕ List AnnStmt.GotoFrame → Prop
  | .inl stmt => ∀ k1 k2 s, k1.Le k2 →
      vcStmtGen strict prog cfg contracts baseEnv retTy k1 s stmt →
      vcStmtGen strict prog cfg contracts baseEnv retTy k2 s stmt
  | .inr (.inl ss) => ∀ k1 k2 s, k1.Le k2 →
      vcStmtListGen strict prog cfg contracts baseEnv retTy k1 s ss →
      vcStmtListGen strict prog cfg contracts baseEnv retTy k2 s ss
  | .inr (.inr fs) => ∀ k1 k2 s, k1.Le k2 →
      (vcFramesCont strict prog cfg contracts baseEnv retTy k1 s fs).Le
        (vcFramesCont strict prog cfg contracts baseEnv retTy k2 s fs)

private theorem vcStmt_mono_aux (strict : Bool) (prog : Prog) (cfg : PointerConfig)
    (contracts : ContractEnv) (baseEnv : Env) (retTy : CTy)
    (w : AnnStmt ⊕ List AnnStmt ⊕ List AnnStmt.GotoFrame) :
    StmtMonoProp strict prog cfg contracts baseEnv retTy w := by
  have hmain : ∀ n (w : AnnStmt ⊕ List AnnStmt ⊕ List AnnStmt.GotoFrame),
      stmtMonoMeasure w = n → StmtMonoProp strict prog cfg contracts baseEnv retTy w := by
    intro n
    refine Nat.strongRecOn n fun n ih w hmeas => ?_
    subst hmeas
    have ih' : ∀ w', stmtMonoMeasure w' < stmtMonoMeasure w →
        StmtMonoProp strict prog cfg contracts baseEnv retTy w' :=
      fun w' hlt => ih (stmtMonoMeasure w') hlt w' rfl
    cases w with
    | inl stmt =>
      intro k1 k2 s hle h
      cases stmt with
      | nop => rw [vcStmtGen_nop_mk] at h ⊢; exact hle.1 s h
      | expr e => rw [vcStmtGen_expr_mk] at h ⊢; exact vcExprDiscard_mono (fun s1 _ _ => hle.1 s1) h
      | decl d => rw [vcStmtGen_decl_mk] at h ⊢; exact vcDeclList_mono hle.1 _ s h
      | decls ds => rw [vcStmtGen_decls_mk] at h ⊢; exact vcDeclList_mono hle.1 _ s h
      | stackDecl d => rw [vcStmtGen_stackDecl_mk] at h ⊢; exact vcDeclList_mono hle.1 _ s h
      | stackDecls ds => rw [vcStmtGen_stackDecls_mk] at h ⊢; exact vcDeclList_mono hle.1 _ s h
      | mixedDecls ds => rw [vcStmtGen_mixedDecls_mk] at h ⊢; exact vcDeclList_mono hle.1 _ s h
      | block ss =>
        cases ss with
        | nil => rw [vcStmtGen_block_nil_mk] at h ⊢; exact hle.1 s h
        | cons hd tl =>
          rw [vcStmtGen_block_cons_mk] at h ⊢
          refine ih' (.inr (.inl (hd :: tl))) (by simp [stmtMonoMeasure]; try omega) _ _ s ?_ h
          exact ⟨fun s' => hle.1 _, fun s' => hle.2.1 _, fun s' => hle.2.2.1 _,
            hle.2.2.2.1, fun lbl s' => hle.2.2.2.2 lbl _⟩
      | ifStmt c t f? =>
        cases f? with
        | none =>
          rw [vcStmtGen_ifStmt_none_mk] at h ⊢
          exact vcExprR_mono (fun vc _ s1 _ _ h1 => vcBranch_mono
            (ih' (.inl t) (by simp [stmtMonoMeasure]; try omega) k1 k2 s1 hle)
            (hle.1 s1) h1) h
        | some f =>
          rw [vcStmtGen_ifStmt_some_mk] at h ⊢
          exact vcExprR_mono (fun vc _ s1 _ _ h1 => vcBranch_mono
            (ih' (.inl t) (by simp [stmtMonoMeasure]; try omega) k1 k2 s1 hle)
            (ih' (.inl f) (by simp [stmtMonoMeasure]; try omega) k1 k2 s1 hle) h1) h
      | ifJoin c t f? J =>
        have hleJ : ({ k1 with normal := J } : ContPost).Le { k2 with normal := J } :=
          ⟨fun _ hx => hx, hle.2.1, hle.2.2.1, hle.2.2.2.1, hle.2.2.2.2⟩
        cases f? with
        | none =>
          rw [vcStmtGen_ifJoin_none_mk] at h ⊢
          exact vcExprR_mono (fun vc _ s1 _ _ ⟨hbr, hcont⟩ => ⟨vcBranch_mono
            (ih' (.inl t) (by simp [stmtMonoMeasure]; try omega) _ _ s1 hleJ)
            id hbr, fun s2 hj => hle.1 s2 (hcont s2 hj)⟩) h
        | some f =>
          rw [vcStmtGen_ifJoin_some_mk] at h ⊢
          exact vcExprR_mono (fun vc _ s1 _ _ ⟨hbr, hcont⟩ => ⟨vcBranch_mono
            (ih' (.inl t) (by simp [stmtMonoMeasure]; try omega) _ _ s1 hleJ)
            (ih' (.inl f) (by simp [stmtMonoMeasure]; try omega) _ _ s1 hleJ)
            hbr, fun s2 hj => hle.1 s2 (hcont s2 hj)⟩) h
      | whileLoop c body Inv meas =>
        cases s
        rw [vcStmtGen_whileLoop_mk] at h ⊢
        refine ⟨h.1, fun n s1 hinv => ?_⟩
        refine vcExprR_mono (fun vc _ s2 _ _ hbr => ?_) (h.2 n s1 hinv)
        refine vcBranch_mono (fun htrue => ?_) (hle.1 s2) hbr
        refine ih' (.inl body) (by simp [stmtMonoMeasure]; try omega) _ _ s2 ?_ htrue
        exact ⟨fun _ hx => hx, hle.1, fun _ hx => hx, hle.2.2.2.1,
          fun lbl s3 hx => ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩⟩
      | doWhileLoop body c Inv meas =>
        cases s with
        | mk regs stack mem os =>
          let s0 : SymState := ⟨regs, stack, mem, os⟩
          rw [vcStmtGen_doWhileLoop_mk] at h ⊢
          refine ⟨h.1, fun n s1 hinv => ?_⟩
          have hbody := h.2 n s1 hinv
          refine ih' (.inl body) (by simp [stmtMonoMeasure]; try omega) _ _ s1 ?_ hbody
          have ha : ∀ s2, (vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
              vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k1.normal s3)) →
              (vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
              vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k2.normal s3)) :=
            fun s2 => vcExprR_mono fun vc _ s3 _ _ => vcBranch_mono id (hle.1 s3)
          exact ⟨ha, hle.1, ha, hle.2.2.2.1, fun lbl s3 hx => ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩⟩
      | doWhileGotos body c Inv gotoSpecs meas =>
        cases s with
        | mk regs stack mem os =>
          let s0 : SymState := ⟨regs, stack, mem, os⟩
          rw [vcStmtGen_doWhileGotos_mk] at h ⊢
          have mkKLe : ∀ n,
              ({ normal := fun s2 => vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
                   vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k1.normal s3)
                 onBreak := k1.normal
                 onContinue := fun s2 => vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
                   vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k1.normal s3)
                 onReturn := k1.onReturn
                 onGoto := fun lbl s3 => match gotoSpecs.lookup lbl with
                   | some GSpec => if strict then meas s3 < n ∧ GSpec s0 (meas s3) s3 else GSpec s0 0 s3
                   | none => AnnStmt.annHasLabel lbl body = false ∧ k1.onGoto lbl s3 } : ContPost).Le
              { normal := fun s2 => vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
                  vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k2.normal s3)
                onBreak := k2.normal
                onContinue := fun s2 => vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
                  vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k2.normal s3)
                onReturn := k2.onReturn
                onGoto := fun lbl s3 => match gotoSpecs.lookup lbl with
                  | some GSpec => if strict then meas s3 < n ∧ GSpec s0 (meas s3) s3 else GSpec s0 0 s3
                  | none => AnnStmt.annHasLabel lbl body = false ∧ k2.onGoto lbl s3 } := by
            intro n
            have ha : ∀ s2, (vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
                vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k1.normal s3)) →
                (vcExprR prog cfg contracts baseEnv s2 [] [] c fun vc _ s3 _ _ =>
                vcBranch vc (if strict then meas s3 < n ∧ Inv s0 (meas s3) s3 else Inv s0 0 s3) (k2.normal s3)) :=
              fun s2 => vcExprR_mono fun vc _ s3 _ _ => vcBranch_mono id (hle.1 s3)
            refine ⟨ha, hle.1, ha, hle.2.2.2.1, fun lbl s3 hx => ?_⟩
            dsimp only at hx ⊢
            cases hlu : gotoSpecs.lookup lbl with
            | some GSpec => simp only [hlu] at hx ⊢; exact hx
            | none => simp only [hlu] at hx ⊢; exact ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩
          refine ⟨h.1, fun n s1 hinv => ih' (.inl body) (by simp [stmtMonoMeasure]; try omega)
            _ _ s1 (mkKLe n) (h.2.1 n s1 hinv), fun p hp => ?_⟩
          have hgp := h.2.2 p hp
          split
          · next hgt =>
            split at hgp
            · exact hgp
            · next hgt' => rw [hgt] at hgt'; cases hgt'
          · next tgt fs hgt =>
            split at hgp
            · next hgt' => rw [hgt] at hgt'; cases hgt'
            · next tgt' fs' hgt' =>
              rw [hgt] at hgt'
              injection hgt' with hpair
              injection hpair with ht hfs
              subst ht; subst hfs
              have _hlt : sizeOf tgt + AnnStmt.framesSize fs < sizeOf body :=
                AnnStmt.findGotoAnn_sizeOf_lt hgt
              exact fun n sG hg =>
                let hfLe := ih' (.inr (.inr fs)) (by simp [stmtMonoMeasure]; omega) _ _ sG (mkKLe n)
                ih' (.inl tgt) (by simp [stmtMonoMeasure]; omega) _ _ sG hfLe (hgp n sG hg)
      | forLoop init? c? stp? body Inv meas =>
        cases s
        rw [vcStmtGen_forLoop_mk] at h ⊢
        refine ⟨h.1, fun n s1 hinv => ?_⟩
        have hstep := h.2 n s1 hinv
        cases c? with
        | some c =>
          dsimp only at hstep ⊢
          refine vcExprR_mono (fun vc _ s2 _ _ hbr => ?_) hstep
          refine vcBranch_mono (fun htrue => ?_) (hle.1 s2) hbr
          refine ih' (.inl body) (by simp [stmtMonoMeasure]; try omega) _ _ s2 ?_ htrue
          exact ⟨fun _ hx => hx, hle.1, fun _ hx => hx, hle.2.2.2.1,
            fun lbl s3 hx => ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩⟩
        | none =>
          dsimp only at hstep ⊢
          refine ih' (.inl body) (by simp [stmtMonoMeasure]; try omega) _ _ s1 ?_ hstep
          exact ⟨fun _ hx => hx, hle.1, fun _ hx => hx, hle.2.2.2.1,
            fun lbl s3 hx => ⟨hx.1, hle.2.2.2.2 lbl s3 hx.2⟩⟩
      | switchStmt scrut body =>
        rw [vcStmtGen_switchStmt_mk] at h ⊢
        refine vcExprR_mono (fun v _ s1 _ _ ⟨ki, iv, hvi, hsw⟩ => ⟨ki, iv, hvi, ?_⟩) h
        cases htgt : AnnStmt.findSwitchAnnTarget iv body with
        | none =>
          rw [htgt] at hsw
          dsimp only [vcSwitchCont] at hsw ⊢
          exact ⟨hsw.1, hle.1 s1 hsw.2⟩
        | some tgt =>
          rw [htgt] at hsw
          dsimp only [vcSwitchCont] at hsw ⊢
          have _hlt : sizeOf tgt < sizeOf body := AnnStmt.findSwitchAnnTarget_sizeOf_lt htgt
          refine ⟨hsw.1, ih' (.inl tgt) (by simp [stmtMonoMeasure]; omega) _ _ s1 ?_ hsw.2⟩
          exact ⟨hle.1, hle.1, hle.2.2.1, hle.2.2.2.1, hle.2.2.2.2⟩
      | caseStmt _ body =>
        rw [vcStmtGen_caseStmt_mk] at h ⊢
        exact ih' (.inl body) (by simp [stmtMonoMeasure]; try omega) k1 k2 s hle h
      | defaultStmt body =>
        rw [vcStmtGen_defaultStmt_mk] at h ⊢
        exact ih' (.inl body) (by simp [stmtMonoMeasure]; try omega) k1 k2 s hle h
      | labelStmt _ body =>
        rw [vcStmtGen_labelStmt_mk] at h ⊢
        exact ih' (.inl body) (by simp [stmtMonoMeasure]; try omega) k1 k2 s hle h
      | gotoStmt lbl => rw [vcStmtGen_gotoStmt_mk] at h ⊢; exact hle.2.2.2.2 lbl s h
      | breakStmt => rw [vcStmtGen_breakStmt_mk] at h ⊢; exact hle.2.1 s h
      | continueStmt => rw [vcStmtGen_continueStmt_mk] at h ⊢; exact hle.2.2.1 s h
      | fallthrough => unfold vcStmtGen at h ⊢; exact hle.1 s h
      | asmStmt _ _ _ _ => unfold vcStmtGen at h; cases h
      | returnStmt val? =>
        cases val? with
        | none => rw [vcStmtGen_returnStmt_none_mk] at h ⊢; exact ⟨h.1, hle.2.2.2.1 _ _ _ h.2⟩
        | some e =>
          rw [vcStmtGen_returnStmt_some_mk] at h ⊢
          refine vcExprR_mono (fun rv _ s1 _ _ h1 => ?_) h
          cases hv : retTy.isVoid with
          | true => simp only [hv, ↓reduceIte] at h1 ⊢; exact hle.2.2.2.1 _ _ _ h1
          | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact vcCast_mono h1 (fun cv _ => hle.2.2.2.1 cv _ _)
    | inr x =>
      cases x with
      | inl ss =>
        intro k1 k2 s hle h
        cases ss with
        | nil => rw [vcStmtListGen_nil_mk] at h ⊢; exact hle.1 s h
        | cons hd tl =>
          cases tl with
          | nil =>
            rw [vcStmtListGen_singleton_mk] at h ⊢
            exact ih' (.inl hd) (by simp [stmtMonoMeasure]; try omega) k1 k2 s hle h
          | cons t1 trest =>
            rw [vcStmtListGen_cons_mk] at h ⊢
            refine ih' (.inl hd) (by simp [stmtMonoMeasure]; try omega) _ _ s ?_ h
            refine ⟨fun s1 => ih' (.inr (.inl (t1 :: trest))) (by simp [stmtMonoMeasure]; try omega) k1 k2 s1 hle,
              hle.2.1, hle.2.2.1, hle.2.2.2.1, fun lbl s1 hgt => ?_⟩
            dsimp only at hgt ⊢
            split
            · next tgt fs hfound =>
              split at hgt
              · next tgt' fs' hfound' =>
                rw [hfound] at hfound'
                injection hfound' with hpair
                injection hpair with ht hfs
                subst ht; subst hfs
                have hlt : sizeOf tgt + AnnStmt.framesSize fs < sizeOf (t1 :: trest) :=
                  AnnStmt.findGotoAnnList_sizeOf_lt hfound
                simp only [List.cons.sizeOf_spec] at hlt
                have hfLe := ih' (.inr (.inr fs)) (by simp [stmtMonoMeasure]; omega) k1 k2 s1 hle
                exact ih' (.inl tgt) (by simp [stmtMonoMeasure]; omega) _ _ s1 hfLe hgt
              · next hfound' => rw [hfound] at hfound'; cases hfound'
            · next hfound =>
              split at hgt
              · next tgt' fs' hfound' => rw [hfound] at hfound'; cases hfound'
              · exact ⟨hgt.1, hle.2.2.2.2 lbl s1 hgt.2⟩
      | inr fs =>
        intro k1 k2 s hle
        cases fs with
        | nil => unfold vcFramesCont; exact hle
        | cons f rest =>
          cases f with
          | stmts tl =>
            unfold vcFramesCont
            have hrest := ih' (.inr (.inr rest)) (by simp [stmtMonoMeasure, AnnStmt.framesSize]; try omega) k1 k2 s hle
            cases hemp : tl.isEmpty with
            | true => simp only [↓reduceIte]; exact hrest
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun s1 => ih' (.inr (.inl tl)) (by simp [stmtMonoMeasure, AnnStmt.framesSize]; try omega) _ _ s1 hrest,
                hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, fun lbl s1 hgt => ?_⟩
              dsimp only at hgt ⊢
              split
              · next tgt fs' hfound =>
                split at hgt
                · next tgt2 fs2 hfound' =>
                  rw [hfound] at hfound'
                  injection hfound' with hpair
                  injection hpair with ht hfs
                  subst ht; subst hfs
                  have _hlt : sizeOf tgt + AnnStmt.framesSize fs' < sizeOf tl :=
                    AnnStmt.findGotoAnnList_sizeOf_lt hfound
                  have hfLe := ih' (.inr (.inr fs')) (by simp [stmtMonoMeasure, AnnStmt.framesSize]; omega) _ _ s1 hrest
                  exact ih' (.inl tgt) (by simp [stmtMonoMeasure, AnnStmt.framesSize]; omega) _ _ s1 hfLe hgt
                · next hfound' => rw [hfound] at hfound'; cases hfound'
              · next hfound =>
                split at hgt
                · next tgt2 fs2 hfound' => rw [hfound] at hfound'; cases hfound'
                · exact ⟨hgt.1, hrest.2.2.2.2 lbl s1 hgt.2⟩
          | blockEnd =>
            unfold vcFramesCont
            have hrest := ih' (.inr (.inr rest)) (by simp [stmtMonoMeasure, AnnStmt.framesSize]; try omega) k1 k2 s hle
            exact ⟨fun s' => hrest.1 _, fun s' => hrest.2.1 _, fun s' => hrest.2.2.1 _,
              hrest.2.2.2.1, fun lbl s' => hrest.2.2.2.2 lbl _⟩
          | switchCont =>
            unfold vcFramesCont
            have hrest := ih' (.inr (.inr rest)) (by simp [stmtMonoMeasure, AnnStmt.framesSize]; try omega) k1 k2 s hle
            exact ⟨hrest.1, hrest.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2⟩
  exact hmain (stmtMonoMeasure w) w rfl

theorem vcStmtGen_mono {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k1 k2 : ContPost}
    {s : SymState} {stmt : AnnStmt} (hle : k1.Le k2)
    (h : vcStmtGen strict prog cfg contracts baseEnv retTy k1 s stmt) :
    vcStmtGen strict prog cfg contracts baseEnv retTy k2 s stmt :=
  vcStmt_mono_aux strict prog cfg contracts baseEnv retTy (.inl stmt) k1 k2 s hle h

theorem vcStmtListGen_mono {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k1 k2 : ContPost}
    {s : SymState} {ss : List AnnStmt} (hle : k1.Le k2)
    (h : vcStmtListGen strict prog cfg contracts baseEnv retTy k1 s ss) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k2 s ss :=
  vcStmt_mono_aux strict prog cfg contracts baseEnv retTy (.inr (.inl ss)) k1 k2 s hle h

private theorem findGotoAnn_none_of_hasLabel_false (lbl : String) :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl s => AnnStmt.annHasLabel lbl s = false → AnnStmt.findGotoAnn lbl s = none
      | .inr ss => AnnStmt.annHasLabelList lbl ss = false → AnnStmt.findGotoAnnList lbl ss = none
  | .inl s => by
    intro h
    cases s with
    | labelStmt l body =>
      simp only [AnnStmt.annHasLabel, Bool.or_eq_false_iff] at h
      rw [findGotoAnn_labelStmt_mk, h.1]
      exact findGotoAnn_none_of_hasLabel_false lbl (.inl body) h.2
    | block ss =>
      simp only [AnnStmt.annHasLabel] at h
      rw [findGotoAnn_block_mk, findGotoAnn_none_of_hasLabel_false lbl (.inr ss) h]; rfl
    | ifStmt c t f? =>
      cases f? with
      | none =>
        simp only [AnnStmt.annHasLabel, Bool.or_false] at h
        rw [findGotoAnn_ifStmt_none_mk, findGotoAnn_none_of_hasLabel_false lbl (.inl t) h, h]; rfl
      | some f =>
        simp only [AnnStmt.annHasLabel, Bool.or_eq_false_iff] at h
        rw [findGotoAnn_ifStmt_some_mk, findGotoAnn_none_of_hasLabel_false lbl (.inl t) h.1, h.1]
        exact findGotoAnn_none_of_hasLabel_false lbl (.inl f) h.2
    | ifJoin c t f? J =>
      cases f? with
      | none =>
        simp only [AnnStmt.annHasLabel, Bool.or_false] at h
        rw [findGotoAnn_ifJoin_none_mk, findGotoAnn_none_of_hasLabel_false lbl (.inl t) h, h]; rfl
      | some f =>
        simp only [AnnStmt.annHasLabel, Bool.or_eq_false_iff] at h
        rw [findGotoAnn_ifJoin_some_mk, findGotoAnn_none_of_hasLabel_false lbl (.inl t) h.1, h.1]
        exact findGotoAnn_none_of_hasLabel_false lbl (.inl f) h.2
    | switchStmt scrut body =>
      simp only [AnnStmt.annHasLabel] at h
      rw [findGotoAnn_switchStmt_mk, findGotoAnn_none_of_hasLabel_false lbl (.inl body) h]; rfl
    | caseStmt v body =>
      simp only [AnnStmt.annHasLabel] at h
      exact findGotoAnn_none_of_hasLabel_false lbl (.inl body) h
    | defaultStmt body =>
      simp only [AnnStmt.annHasLabel] at h
      exact findGotoAnn_none_of_hasLabel_false lbl (.inl body) h
    | nop | expr _ | decl _ | decls _ | stackDecl _ | stackDecls _ | mixedDecls _
    | whileLoop _ _ _ _ | doWhileLoop _ _ _ _ | doWhileGotos _ _ _ _ _
    | forLoop _ _ _ _ _ _ | gotoStmt _ | breakStmt | continueStmt | returnStmt _ | fallthrough | asmStmt _ _ _ _ => rfl
  | .inr ss => by
    intro h
    cases ss with
    | nil => rfl
    | cons hd tl =>
      simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h
      rw [findGotoAnnList_cons_mk, findGotoAnn_none_of_hasLabel_false lbl (.inl hd) h.1, h.1]
      exact findGotoAnn_none_of_hasLabel_false lbl (.inr tl) h.2
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss

private theorem annHasLabelList_append (lbl : String) (ss1 ss2 : List AnnStmt) :
    AnnStmt.annHasLabelList lbl (ss1 ++ ss2) =
      (AnnStmt.annHasLabelList lbl ss1 || AnnStmt.annHasLabelList lbl ss2) := by
  induction ss1 with
  | nil => simp [AnnStmt.annHasLabelList]
  | cons hd tl ih => simp [AnnStmt.annHasLabelList, ih, Bool.or_assoc]

/-- Split a label-free statement list `ss1 ++ ss2` at intermediate assertion `J : SymState → Prop`. -/
theorem vcStmtListGen_append {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {ss1 ss2 : List AnnStmt} {J : SymState → Prop}
    (hno1 : ∀ lbl, AnnStmt.annHasLabelList lbl ss1 = false)
    (hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl ss2 = false)
    (h1 : vcStmtListGen strict prog cfg contracts baseEnv retTy { k with normal := J } s ss1)
    (h2 : ∀ s', J s' → vcStmtListGen strict prog cfg contracts baseEnv retTy k s' ss2) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (ss1 ++ ss2) := by
  induction ss1 generalizing s with
  | nil => rw [vcStmtListGen_nil_mk] at h1; exact h2 s h1
  | cons hd tl ih =>
    cases s
    have hno_tl : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false := fun lbl => by
      have := hno1 lbl; simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at this; exact this.2
    cases tl with
    | nil =>
      cases ss2 with
      | nil =>
        simp only [List.append_nil]
        rw [vcStmtListGen_singleton_mk] at h1 ⊢
        refine vcStmtGen_mono ?_ h1
        refine ⟨fun s' hj => ?_, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩
        have := h2 s' hj
        rwa [vcStmtListGen_nil_mk] at this
      | cons s2hd s2tl =>
        rw [vcStmtListGen_singleton_mk] at h1
        rw [List.cons_append, List.nil_append, vcStmtListGen_cons_mk]
        refine vcStmtGen_mono ?_ h1
        refine ⟨h2, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun lbl s1 hgt => ?_⟩
        have hfn := findGotoAnn_none_of_hasLabel_false lbl (.inr (s2hd :: s2tl)) (hno2 lbl)
        dsimp only at hgt ⊢
        split
        · next tgt fs hbad => rw [hfn] at hbad; cases hbad
        · exact ⟨hno2 lbl, hgt⟩
    | cons t0 ttl =>
      rw [List.cons_append, List.cons_append, vcStmtListGen_cons_mk]
      rw [vcStmtListGen_cons_mk] at h1
      refine vcStmtGen_mono ?_ h1
      refine ⟨fun s1 hs1 => ih hno_tl hs1, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun lbl s1 hgt => ?_⟩
      have hno_l := hno_tl lbl
      have hfn_l := findGotoAnn_none_of_hasLabel_false lbl (.inr (t0 :: ttl)) hno_l
      have hno_app : AnnStmt.annHasLabelList lbl (t0 :: (ttl ++ ss2)) = false := by
        have := annHasLabelList_append lbl (t0 :: ttl) ss2
        simp only [List.cons_append] at this
        rw [this, hno_l, hno2 lbl]; rfl
      have hfn_app := findGotoAnn_none_of_hasLabel_false lbl (.inr (t0 :: (ttl ++ ss2))) hno_app
      dsimp only at hgt ⊢
      split at hgt
      · next tgt fs hbad => rw [hfn_l] at hbad; cases hbad
      · split
        · next tgt fs hbad => rw [hfn_app] at hbad; cases hbad
        · exact ⟨hno_app, hgt.2⟩

/-- Per-arm `switch` dispatch when `AnnStmt.findSwitchAnnTarget iv body = some tgt`.
Automatically discharges `Sem.findSwitchTarget iv body.erase = some tgt.erase` via
`AnnStmt.findSwitchAnnTarget_erase`. -/
theorem vcStmtGen_switch_some {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {scrut : CExpr} {body : AnnStmt}
    (hscrut : vcExprR prog cfg contracts baseEnv s [] [] scrut fun v _ s1 _ _ =>
      ∃ k_int iv, Sem.valAsInt? v = some (k_int, iv) ∧
        ∃ tgt, AnnStmt.findSwitchAnnTarget iv body = some tgt ∧
          vcStmtGen strict prog cfg contracts baseEnv retTy { k with onBreak := k.normal } s1 tgt) :
    vcStmtGen strict prog cfg contracts baseEnv retTy k s (.switchStmt scrut body) := by
  rw [vcStmtGen_switchStmt_mk]
  refine vcExprR_mono (fun v _ s1 _ _ ⟨k_int, iv, hvi, tgt, htgt, hbody⟩ => ⟨k_int, iv, hvi, ?_⟩) hscrut
  have herase : Sem.findSwitchTarget iv body.erase = some tgt.erase := by
    rw [AnnStmt.findSwitchAnnTarget_erase, htgt]; rfl
  exact vcSwitch_target_some htgt herase hbody

/-- Per-arm `switch` dispatch supporting both matching (`some tgt`) and default-less fallthrough (`none`). -/
theorem vcStmtGen_switch_dispatch {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {scrut : CExpr} {body : AnnStmt}
    (hscrut : vcExprR prog cfg contracts baseEnv s [] [] scrut fun v _ s1 _ _ =>
      ∃ k_int iv, Sem.valAsInt? v = some (k_int, iv) ∧
        match AnnStmt.findSwitchAnnTarget iv body with
        | none => k.normal s1
        | some tgt => vcStmtGen strict prog cfg contracts baseEnv retTy { k with onBreak := k.normal } s1 tgt) :
    vcStmtGen strict prog cfg contracts baseEnv retTy k s (.switchStmt scrut body) := by
  rw [vcStmtGen_switchStmt_mk]
  refine vcExprR_mono (fun v _ s1 _ _ ⟨k_int, iv, hvi, hcase⟩ => ⟨k_int, iv, hvi, ?_⟩) hscrut
  cases htgt : AnnStmt.findSwitchAnnTarget iv body with
  | none =>
    rw [htgt] at hcase
    have herase : Sem.findSwitchTarget iv body.erase = none := by
      rw [AnnStmt.findSwitchAnnTarget_erase, htgt]; rfl
    simpa [htgt] using vcSwitch_target_none (strict := strict) (prog := prog) (cfg := cfg)
      (contracts := contracts) (baseEnv := baseEnv) (retTy := retTy) htgt herase hcase
  | some tgt =>
    rw [htgt] at hcase
    have herase : Sem.findSwitchTarget iv body.erase = some tgt.erase := by
      rw [AnnStmt.findSwitchAnnTarget_erase, htgt]; rfl
    simpa [htgt] using vcSwitch_target_some htgt herase hcase

theorem vcStmtGen_whileLoop_intro {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s0 : SymState} {c : CExpr} {body : AnnStmt}
    {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hinit : Inv s0 (meas s0) s0)
    (hstep : ∀ n s1, Inv s0 n s1 →
      vcExprR prog cfg contracts baseEnv s1 [] [] c fun vc _ s2 _ _ =>
        vcBranch vc
          (vcStmtGen true prog cfg contracts baseEnv retTy
            { normal := fun s3 => meas s3 < n ∧ Inv s0 (meas s3) s3
              onBreak := k.normal
              onContinue := fun s3 => meas s3 < n ∧ Inv s0 (meas s3) s3
              onReturn := k.onReturn
              onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl body = false ∧ k.onGoto lbl s3 }
            s2 body)
          (k.normal s2)) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s0 (.whileLoop c body Inv meas) := by
  rw [vcStmtGen_whileLoop_mk]; exact ⟨hinit, hstep⟩

theorem vcStmtSafe_whileLoop_intro {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SafeSpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s0 : SymState} {c : CExpr} {body : AnnStmt}
    {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hinit : Inv s0 0 s0)
    (hstep : ∀ s1, Inv s0 0 s1 →
      vcExprR prog cfg specs.toContracts baseEnv s1 [] [] c fun vc _ s2 _ _ =>
        vcBranch vc
          (vcStmtGen false prog cfg specs.toContracts baseEnv retTy
            { normal := fun s3 => Inv s0 0 s3
              onBreak := k.normal
              onContinue := fun s3 => Inv s0 0 s3
              onReturn := k.onReturn
              onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl body = false ∧ k.onGoto lbl s3 }
            s2 body)
          (k.normal s2)) :
    vcStmtSafe prog cfg specs baseEnv retTy k s0 (.whileLoop c body Inv meas) := by
  unfold vcStmtSafe
  rw [vcStmtGen_whileLoop_mk]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hinit, fun _ _ ⟨_, hs1⟩ => hstep _ hs1⟩

theorem vcStmtGen_forLoop_intro {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s0 : SymState} {init? c? stp? : Option CExpr} {body : AnnStmt}
    {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hinit : match init? with
      | none => Inv s0 (meas s0) s0
      | some init => vcExprDiscard prog cfg contracts baseEnv s0 [] [] init fun s1 _ _ =>
          Inv s0 (meas s1) s1)
    (hstep : ∀ n s1, Inv s0 n s1 →
      let afterBody := fun s2 =>
        match stp? with
        | none => meas s2 < n ∧ Inv s0 (meas s2) s2
        | some stp => vcExprDiscard prog cfg contracts baseEnv s2 [] [] stp fun s3 _ _ =>
            meas s3 < n ∧ Inv s0 (meas s3) s3
      let kLoop : ContPost :=
        { normal := afterBody, onBreak := k.normal, onContinue := afterBody,
          onReturn := k.onReturn,
          onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl body = false ∧ k.onGoto lbl s3 }
      match c? with
      | some c =>
        vcExprR prog cfg contracts baseEnv s1 [] [] c fun vc _ s2 _ _ =>
          vcBranch vc (vcStmtGen true prog cfg contracts baseEnv retTy kLoop s2 body) (k.normal s2)
      | none => vcStmtGen true prog cfg contracts baseEnv retTy kLoop s1 body) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s0 (.forLoop init? c? stp? body Inv meas) := by
  rw [vcStmtGen_forLoop_mk]; exact ⟨hinit, hstep⟩

theorem vcStmtSafe_forLoop_intro {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SafeSpecEnv prog cfg ext} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s0 : SymState} {init? c? stp? : Option CExpr} {body : AnnStmt}
    {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hinit : match init? with
      | none => Inv s0 0 s0
      | some init => vcExprDiscard prog cfg specs.toContracts baseEnv s0 [] [] init fun s1 _ _ =>
          Inv s0 0 s1)
    (hstep : ∀ s1, Inv s0 0 s1 →
      let afterBody := fun s2 =>
        match stp? with
        | none => Inv s0 0 s2
        | some stp => vcExprDiscard prog cfg specs.toContracts baseEnv s2 [] [] stp fun s3 _ _ =>
            Inv s0 0 s3
      let kLoop : ContPost :=
        { normal := afterBody, onBreak := k.normal, onContinue := afterBody,
          onReturn := k.onReturn,
          onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl body = false ∧ k.onGoto lbl s3 }
      match c? with
      | some c =>
        vcExprR prog cfg specs.toContracts baseEnv s1 [] [] c fun vc _ s2 _ _ =>
          vcBranch vc (vcStmtGen false prog cfg specs.toContracts baseEnv retTy kLoop s2 body) (k.normal s2)
      | none => vcStmtGen false prog cfg specs.toContracts baseEnv retTy kLoop s1 body) :
    vcStmtSafe prog cfg specs baseEnv retTy k s0 (.forLoop init? c? stp? body Inv meas) := by
  unfold vcStmtSafe
  rw [vcStmtGen_forLoop_mk]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, fun _ _ ⟨_, hs1⟩ => hstep _ hs1⟩
  cases init? <;> exact hinit

theorem vcStmtGen_ifJoin_intro {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {c : CExpr} {t : AnnStmt} {f? : Option AnnStmt} {J : SymState → Prop}
    (hc : vcExprR prog cfg contracts baseEnv s [] [] c fun vc _ s1 _ _ =>
      let kJoin : ContPost := { k with normal := J }
      vcBranch vc
        (vcStmtGen strict prog cfg contracts baseEnv retTy kJoin s1 t)
        (match f? with | some f => vcStmtGen strict prog cfg contracts baseEnv retTy kJoin s1 f | none => J s1))
    (hjoin : ∀ s2, J s2 → k.normal s2) :
    vcStmtGen strict prog cfg contracts baseEnv retTy k s (.ifJoin c t f? J) := by
  cases f? with
  | none =>
    rw [vcStmtGen_ifJoin_none_mk]
    exact vcExprR_mono (fun vc _ s1 _ _ hbr => ⟨hbr, hjoin⟩) hc
  | some f =>
    rw [vcStmtGen_ifJoin_some_mk]
    exact vcExprR_mono (fun vc _ s1 _ _ hbr => ⟨hbr, hjoin⟩) hc

/-! ## 3. Clean `vcBranch`, `vcBindVal`, and Arithmetic Simplifiers -/

theorem vcBranch_ite_bool (b : Bool) (Kt Kf : Prop) :
    vcBranch (.int .i32 (if b then 1 else 0)) Kt Kf ↔ (b = true → Kt) ∧ (b = false → Kf) := by
  cases b <;> rw [vcBranch_int] <;> simp [IntKind.bits]

theorem vcBranch_ite_decide (P : Prop) [Decidable P] (Kt Kf : Prop) :
    vcBranch (.int .i32 (if decide P then 1 else 0)) Kt Kf ↔ (P → Kt) ∧ (¬ P → Kf) := by
  by_cases h : P <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> rw [vcBranch_int] <;> simp [IntKind.bits]

theorem vcBranch_bool_not (b : Bool) (Kt Kf : Prop) :
    vcBranch (.int .i32 (if (!b) then 1 else 0)) Kt Kf ↔ (b = false → Kt) ∧ (b = true → Kf) := by
  cases b <;> rw [vcBranch_int] <;> simp [IntKind.bits]

theorem vcBranch_ite_int (P : Prop) [Decidable P] (Kt Kf : Prop) :
    vcBranch (.int .i32 (if P then 1 else 0)) Kt Kf ↔ (P → Kt) ∧ (¬ P → Kf) := by
  by_cases h : P <;> simp only [h, ↓reduceIte] <;> rw [vcBranch_int] <;> simp [IntKind.bits]

theorem vcBranch_of_true {v : Val} {Kt Kf : Prop} (h : vcTruthy v = some True) (ht : Kt) :
    vcBranch v Kt Kf := by
  unfold vcBranch; rw [h]; exact ⟨fun _ => ht, fun hf => False.elim (hf trivial)⟩

theorem vcBranch_int_ne_zero {k : IntKind} {bv : BitVec k.bits} {Kt Kf : Prop}
    (hne : bv ≠ 0) (ht : Kt) : vcBranch (.int k bv) Kt Kf := by
  rw [vcBranch_int]; exact ⟨fun _ => ht, fun h0 => False.elim (h0 hne)⟩

theorem vcBranch_int_eq_zero {k : IntKind} {bv : BitVec k.bits} {Kt Kf : Prop}
    (h0 : bv = 0) (hf : Kf) : vcBranch (.int k bv) Kt Kf := by
  rw [vcBranch_int]; exact ⟨fun hne => False.elim (hne h0), fun _ => hf⟩

theorem vcBindVal_int_intro {k : IntKind} {bv : BitVec k.bits} {K : Val → Prop}
    (h : K (.int k bv)) : vcBindVal (.int k bv) K :=
  fun _ heq => heq ▸ h

theorem vcBindVal_ptr_intro {b : BlockId} {off : Int64} {K : Val → Prop}
    (h : K (.ptr b off)) : vcBindVal (.ptr b off) K :=
  fun _ heq => heq ▸ h

/-! ## 4. Generic `LocalEffect` / `OSLocalEffect` Step-Extension Helpers -/

theorem LocalEffect.step_memMutRange_gen {mInit m m' : Mem} {osInit os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {b : BlockId} {lo hi : Nat}
    (heff : LocalEffect mInit m osInit os mr mb alloced freed)
    (hmut : MemMutRange m m' b lo hi)
    (hb_some : (m.blocks b).isSome = true)
    (hcov : mb b ∨ (TouchesBlock mr b ∧ ∀ i, lo ≤ i → i < hi → InMutRanges mr b i)) :
    LocalEffect mInit m' osInit os mr mb alloced freed := by
  have hstep := LocalEffect.of_memMutRange (os := os) hmut hb_some
  have hcomp := heff.trans hstep
  rcases hcomp with ⟨h1, h2, h3, h4, h5, h6⟩
  have hfr_iff : ∀ x, (freed x ∨ (False ∧ (mInit.blocks x).isSome = true)) ↔ freed x := by
    intro x; simp
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hnt hnm hnf
    have hnt' : ¬ TouchesBlock (mr ++ [(b, lo, hi)]) x := by
      rw [touchesBlock_append]
      rintro (ht | ⟨r, hr, hrb⟩)
      · exact hnt ht
      · simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb; subst hrb
        rcases hcov with hmb | ⟨ht, _⟩
        · exact hnm hmb
        · exact hnt ht
    refine h3 x hx1 hnt' ?_ (fun hf => hnf ((hfr_iff x).mp hf))
    rintro (h | h | ⟨hnone, _⟩)
    · exact hnm h
    · exact h
    · cases hm : mInit.blocks x <;> simp [hm] at hx1 hnone
  · intro x blk hb htm hnf
    have htm' : TouchesBlock (mr ++ [(b, lo, hi)]) x ∨
        (mb x ∨ False ∨ ((mInit.blocks x).isNone = true ∧ alloced x)) := by
      rcases htm with ht | hm
      · exact Or.inl (touchesBlock_append.mpr (Or.inl ht))
      · exact Or.inr (Or.inl hm)
    obtain ⟨blk', hb', hmeta, hbytes⟩ := h4 x blk hb htm' (fun hf => hnf ((hfr_iff x).mp hf))
    refine ⟨blk', hb', hmeta, fun hnm i hni => ?_⟩
    refine hbytes ?_ i ?_
    · rintro (h | h | ⟨hnone, _⟩)
      · exact hnm h
      · exact h
      · simp [hb] at hnone
    · rw [inMutRanges_append]
      rintro (hin | ⟨r, hr, hrb, hlo, hhi⟩)
      · exact hni hin
      · simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb hlo hhi; subst hrb
        rcases hcov with hmb | ⟨_, hsub⟩
        · exact hnm hmb
        · exact hni (hsub i hlo hhi)
  · intro x hf
    exact h5 x (Or.inl hf)
  · intro x blk hnone hsome
    obtain ⟨hn1, hn2, hkind⟩ := h6 x blk hnone hsome
    refine ⟨hn1, hn2, ?_⟩
    rcases hkind with hro | ⟨ha, hk, hp⟩
    · exact Or.inl hro
    · rcases ha with ⟨ha1, _⟩ | ha2
      · exact Or.inr ⟨ha1, hk, hp⟩
      · exact False.elim ha2

theorem OSLocalEffect.step_memMutRange_gen {mInit m m' : Mem} {osInit os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {b : BlockId} {lo hi : Nat}
    (heff : OSLocalEffect mInit m osInit os mr mb alloced freed)
    (hmut : MemMutRange m m' b lo hi)
    (hb_some : (m.blocks b).isSome = true)
    (hcov : mb b ∨ (b = osInit.errnoBlk ∧ ∀ blk blk', m.blocks b = some blk → m'.blocks b = some blk' →
        BytesConcrete blk 4 → BytesConcrete blk' 4) ∨
      (TouchesBlock mr b ∧ ∀ i, lo ≤ i → i < hi → InMutRanges mr b i)) :
    OSLocalEffect mInit m' osInit os mr mb alloced freed := by
  have hstep := (LocalEffect.of_memMutRange (os := os) hmut hb_some).to_osLocalEffect
  have hcomp := heff.trans hstep
  have hnext : mInit.nextBlock ≤ m'.nextBlock := hcomp.1
  have herr : os.errnoBlk = osInit.errnoBlk := hcomp.2.1
  have hbud : osInit.readBudget.isSome = true → os.readBudget.isSome = true := hcomp.2.2.1
  have hstr := hcomp.2.2.2.1
  have h3 := hcomp.2.2.2.2.1
  have h4 := hcomp.2.2.2.2.2.1
  have h5 := hcomp.2.2.2.2.2.2.1
  have h6 := hcomp.2.2.2.2.2.2.2.1
  have h7 := hcomp.2.2.2.2.2.2.2.2.1
  have h8 := hcomp.2.2.2.2.2.2.2.2.2
  have hfr_iff : ∀ x, (freed x ∨ (False ∧ (mInit.blocks x).isSome = true)) ↔ freed x := by
    intro x; simp
  refine ⟨hnext, herr, hbud, hstr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hnt hnm hnf hne hse
    have hnt' : ¬ TouchesBlock (mr ++ [(b, lo, hi)]) x := by
      rw [touchesBlock_append]
      rintro (ht | ⟨r, hr, hrb⟩)
      · exact hnt ht
      · simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb; subst hrb
        rcases hcov with hmb | herr_b | ⟨ht, _⟩
        · exact hnm hmb
        · exact hne herr_b.1
        · exact hnt ht
    refine h3 x hx1 hnt' ?_ (fun hf => hnf ((hfr_iff x).mp hf)) hne hse
    rintro (h | h | ⟨hnone, _⟩)
    · exact hnm h
    · exact h
    · cases hm : mInit.blocks x <;> simp [hm] at hx1 hnone
  · intro x blk hb hne htm hnf hse
    have htm' : TouchesBlock (mr ++ [(b, lo, hi)]) x ∨
        (mb x ∨ False ∨ ((mInit.blocks x).isNone = true ∧ alloced x)) := by
      rcases htm with ht | hm
      · exact Or.inl (touchesBlock_append.mpr (Or.inl ht))
      · exact Or.inr (Or.inl hm)
    obtain ⟨blk', hb', hmeta, hbytes⟩ := h4 x blk hb hne htm' (fun hf => hnf ((hfr_iff x).mp hf)) hse
    refine ⟨blk', hb', hmeta, fun hnm i hni => ?_⟩
    refine hbytes ?_ i ?_
    · rintro (h | h | ⟨hnone, _⟩)
      · exact hnm h
      · exact h
      · simp [hb] at hnone
    · rw [inMutRanges_append]
      rintro (hin | ⟨r, hr, hrb, hlo, hhi⟩)
      · exact hni hin
      · simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb hlo hhi; subst hrb
        rcases hcov with hmb | herr_b | ⟨_, hsub⟩
        · exact hnm hmb
        · exact hne herr_b.1
        · exact hni (hsub i hlo hhi)
  · intro eblk he hnf hse
    obtain ⟨e', he', hmeta, himp⟩ := h5 eblk he (fun hf => hnf ((hfr_iff _).mp hf)) hse
    refine ⟨e', he', hmeta, fun hc ht hm => ?_⟩
    by_cases hbe : b = osInit.errnoBlk
    · rcases hcov with hmb | ⟨_, hconc⟩ | ⟨htb, _⟩
      · exact absurd (hbe ▸ hmb) hm
      · obtain ⟨e1, he1, _, himp1⟩ := heff.2.2.2.2.2.2.1 eblk he hnf hse
        subst hbe
        exact hconc e1 e' he1 he' (himp1 hc ht hm)
      · exact absurd (hbe ▸ htb) ht
    · refine himp hc ?_ ?_
      · rw [touchesBlock_append]
        rintro (t | ⟨r, hr, hrb⟩)
        · exact ht t
        · simp only [List.mem_singleton] at hr; subst hr; exact hbe hrb
      · rintro (h | h | ⟨hnone, _⟩)
        · exact hm h
        · exact h
        · simp [he] at hnone
  · intro x hf
    exact h6 x (Or.inl hf)
  · intro x blk hb hnone
    rcases h7 x blk hb hnone with hf | hs
    · exact Or.inl ((hfr_iff x).mp hf)
    · exact Or.inr hs
  · intro x blk hnone hsome
    obtain ⟨hn1, hn2, hkind⟩ := h8 x blk hnone hsome
    refine ⟨hn1, hn2, ?_⟩
    rcases hkind with hro | ⟨ha, hk, hp⟩
    · exact Or.inl hro
    · rcases ha with ⟨ha1, _⟩ | ha2
      · exact Or.inr ⟨ha1, hk, hp⟩
      · exact False.elim ha2

theorem LocalEffect.step_roExt_gen {mInit m m' : Mem} {osInit os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (heff : LocalEffect mInit m osInit os mr mb alloced freed)
    (hro : ROExt m m') :
    LocalEffect mInit m' osInit os mr mb alloced freed := by
  have hcomp := heff.trans (LocalEffect.of_roExt hro)
  rcases hcomp with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hnt hnm hnf
    refine h3 x hx1 (by rw [touchesBlock_append]; rintro (h | h); exact hnt h; exact touchesBlock_nil x h) ?_
      (fun hf => hnf (by rcases hf with h | ⟨h, _⟩; exact h; exact False.elim h))
    rintro (h | h | ⟨hnone, _⟩)
    · exact hnm h
    · exact h
    · cases hm : mInit.blocks x <;> simp [hm] at hx1 hnone
  · intro x blk hb htm hnf
    have htm' : TouchesBlock (mr ++ []) x ∨ (mb x ∨ False ∨ ((mInit.blocks x).isNone = true ∧ alloced x)) := by
      rcases htm with ht | hm
      · exact Or.inl (touchesBlock_append.mpr (Or.inl ht))
      · exact Or.inr (Or.inl hm)
    obtain ⟨blk', hb', hmeta, hbytes⟩ := h4 x blk hb htm'
      (fun hf => hnf (by rcases hf with h | ⟨h, _⟩; exact h; exact False.elim h))
    refine ⟨blk', hb', hmeta, fun hnm i hni => hbytes ?_ i ?_⟩
    · rintro (h | h | ⟨hnone, _⟩)
      · exact hnm h
      · exact h
      · simp [hb] at hnone
    · rw [inMutRanges_append]; rintro (h | h); exact hni h; exact inMutRanges_nil x i h
  · intro x hx
    exact h5 x (Or.inl hx)
  · intro x blk hnone hsome
    obtain ⟨hn1, hn2, hkind⟩ := h6 x blk hnone hsome
    refine ⟨hn1, hn2, ?_⟩
    rcases hkind with hro' | ⟨ha, hk, hp⟩
    · exact Or.inl hro'
    · rcases ha with ⟨ha1, _⟩ | ha2
      · exact Or.inr ⟨ha1, hk, hp⟩
      · exact False.elim ha2

theorem OSLocalEffect.step_roExt_gen {mInit m m' : Mem} {osInit os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (heff : OSLocalEffect mInit m osInit os mr mb alloced freed)
    (hro : ROExt m m') :
    OSLocalEffect mInit m' osInit os mr mb alloced freed := by
  have hcomp := heff.trans (OSLocalEffect.of_roExt hro)
  rcases hcomp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hnt hnm hnf hne hse
    refine h5 x hx1 (by rw [touchesBlock_append]; rintro (h | h); exact hnt h; exact touchesBlock_nil x h) ?_
      (fun hf => hnf (by rcases hf with h | ⟨h, _⟩; exact h; exact False.elim h)) hne hse
    rintro (h | h | ⟨hnone, _⟩)
    · exact hnm h
    · exact h
    · cases hm : mInit.blocks x <;> simp [hm] at hx1 hnone
  · intro x blk hb hne htm hnf hse
    have htm' : TouchesBlock (mr ++ []) x ∨ (mb x ∨ False ∨ ((mInit.blocks x).isNone = true ∧ alloced x)) := by
      rcases htm with ht | hm
      · exact Or.inl (touchesBlock_append.mpr (Or.inl ht))
      · exact Or.inr (Or.inl hm)
    obtain ⟨blk', hb', hmeta, hbytes⟩ := h6 x blk hb hne htm'
      (fun hf => hnf (by rcases hf with h | ⟨h, _⟩; exact h; exact False.elim h)) hse
    refine ⟨blk', hb', hmeta, fun hnm i hni => hbytes ?_ i ?_⟩
    · rintro (h | h | ⟨hnone, _⟩)
      · exact hnm h
      · exact h
      · simp [hb] at hnone
    · rw [inMutRanges_append]; rintro (h | h); exact hni h; exact inMutRanges_nil x i h
  · intro eblk he hnf hse
    obtain ⟨e', he', hmeta, himp⟩ := h7 eblk he (fun hf => hnf (by rcases hf with h | ⟨h, _⟩; exact h; exact False.elim h)) hse
    refine ⟨e', he', hmeta, fun hc ht hm => himp hc ?_ ?_⟩
    · rw [touchesBlock_append]; rintro (t | t); exact ht t; exact touchesBlock_nil _ t
    · rintro (h | h | ⟨hnone, _⟩)
      · exact hm h
      · exact h
      · simp [he] at hnone
  · intro x hx
    exact h8 x (Or.inl hx)
  · intro x blk hb hn
    rcases h9 x blk hb hn with hf | hs
    · exact Or.inl (by rcases hf with h | ⟨h, _⟩; exact h; exact False.elim h)
    · exact Or.inr hs
  · intro x blk hnone hsome
    obtain ⟨hn1, hn2, hkind⟩ := h10 x blk hnone hsome
    refine ⟨hn1, hn2, ?_⟩
    rcases hkind with hro' | ⟨ha, hk, hp⟩
    · exact Or.inl hro'
    · rcases ha with ⟨ha1, _⟩ | ha2
      · exact Or.inr ⟨ha1, hk, hp⟩
      · exact False.elim ha2

/-! ## 5. Lightweight Automation Tactics (`vc_branch`, `vc_bind`, `vc_switch_find`, `vc_step`) -/

/-- Normalize `vcBranch` and split into branches, pruning any trivially contradictory branch. -/
macro "vc_branch" : tactic => `(tactic| (
  try simp only [vcBranch_ite_decide, vcBranch_ite_bool, vcBranch_bool_not, vcBranch_ite_int,
    vcBranch_int, vcBranch_ptr, vcBranch_null, vcBranch_fnPtr,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor
  · try (intro _h; exfalso; first | exact _h rfl | decide | omega | bv_omega | grind)
  · try (intro _h; exfalso; first | exact _h rfl | decide | omega | bv_omega | grind)))

/-- Eliminate a leading `vcBindVal` binder by introducing and substituting the bound equality. -/
macro "vc_bind" : tactic => `(tactic| (
  first
  | (apply vcBindVal_int_intro)
  | (apply vcBindVal_ptr_intro)
  | (intro _v _hv; subst _hv)))

/-- Resolve a concrete `AnnStmt.findSwitchAnnTarget c body = some _` / `none` goal. -/
macro "vc_switch_find" : tactic => `(tactic| (
  try simp only [AnnStmt.findSwitchAnnTarget, AnnStmt.findSwitchAnn, AnnStmt.findSwitchAnnList,
    Option.orElse, Int.reduceBEq, Int.reduceNeg, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, Option.map_none]
  try rfl))

end VCGen
