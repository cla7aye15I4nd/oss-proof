import VCGen.ParamSpill

/-! Callable specifications for bodies whose address-taken parameter is spilled. -/

namespace VCGen

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen.Call

private theorem vcFnSpill_call_sound_aux {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hrules : WPRules prog cfg ext W)
    (hof_call : ∀ {s sym fnTy fn argVals coerced fs ctx env blks m os k Q},
      Sem.stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
      prog.fns sym = some fn →
      Sem.coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced →
      (∃ callEnv0 callBlks0 m0',
        Sem.pushCallParams prog.tags m (fun _ => 0) 0
          (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
            some (callEnv0, callBlks0, m0')) →
      (∀ base callEnv callBlks m',
        Sem.pushCallParams prog.tags m base 0
          (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
            some (callEnv, callBlks, m') →
        W Q (.running (.stmt fn.body) callEnv callBlks m' os
          (.callFrame env blks fn.retTy fn.body fs ctx k))) →
      W Q s)
    {fn : FnDef} {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock →
      (∀ b, m2.blocks b = m1.blocks b) → post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hd : Sem.stepDet prog cfg s = some (.callFn fn.name fnTy argVals fs ctx env blks m os k))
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
  refine hof_call hd hfn hco ⟨cEnv0, cBlks0, cm0', hpush0⟩ fun _ callEnv callBlks m' hpush => ?_
  obtain ⟨cur', hr'⟩ := hr_init.of_pushCallParams rfl hvt hpush
  have hr'' : Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur' []
      (fnEntryState fn m os coerced) callEnv callBlks m' := by
    simpa only [fnEntryState, List.append_nil] using hr'
  exact hbody hr'' (ContOKGen.callFrame (hrules := hrules) (hpost_ext m os coerced)
    hret_ty env blks fs ctx k hcont)

private theorem vcFnSpill_stmt_of_refines {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {fn : FnDef} {x : String} {annBody : AnnStmt}
    {pre : Mem → OSState → List Val → Prop}
    {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hnames : (fn.params.map (·.name)).Nodup) (hx : x ∈ fn.params.map (·.name))
    (hvc : vcFnSpill prog cfg specs fn x annBody pre post)
    {m : Mem} {os : OSState} {args : List Val} {hlen : args.length = fn.params.length}
    (hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2) (hpre : pre m os args)
    {cur' : FrameScope} {callEnv : Env} {callBlks : List BlockId} {m' : Mem}
    (hr : Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur' []
      (fnEntryState fn m os args) callEnv callBlks m') :
    ∃ cur'' b blk ty,
      m'.blocks b = some blk ∧
      Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur'' []
        { regs := (fnEntryState fn m os args).regs.filter (fun r => r.1 != x),
          stack := [(x, b, ty)],
          mem := spillMem (fnEntryState fn m os args).mem m' b hr.nextBlock_le, os := os }
        callEnv callBlks m' ∧
      vcStmt prog cfg specs (prog.fnStatics fn.name ++ prog.globalEnv) fn.retTy
        (fnEntryPost fn post m os args)
        { regs := (fnEntryState fn m os args).regs.filter (fun r => r.1 != x),
          stack := [(x, b, ty)],
          mem := spillMem (fnEntryState fn m os args).mem m' b hr.nextBlock_le, os := os } annBody := by
  have hnames_regs : ((fnEntryState fn m os args).regs.map (·.1)).Nodup := by
    rw [fnEntryState_regs_names fn m os args hlen]
    exact List.pairwise_reverse.mpr (hnames.imp fun h => Ne.symm h)
  have hx_regs : x ∈ (fnEntryState fn m os args).regs.map (·.1) := by
    rw [fnEntryState_regs_names fn m os args hlen]
    exact List.mem_reverse.mpr hx
  obtain ⟨⟨y, v, ty⟩, hmem, hy⟩ := List.mem_map.mp hx_regs
  dsimp only at hy
  have hyx : y = x := hy
  subst y
  have hl : (fnEntryState fn m os args).regs.lookup x = some (v, ty) := by
    generalize (fnEntryState fn m os args).regs = R at hmem hnames_regs ⊢
    induction R with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨z, w, t⟩
      rcases List.mem_cons.mp hmem with h | h
      · cases h
        simp
      · have hz : z ≠ x := by
          intro heq
          subst heq
          exact (List.nodup_cons.mp hnames_regs).1 (List.mem_map.mpr ⟨_, h, rfl⟩)
        simp only [RegEnv.lookup_cons, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
        exact ih h (List.nodup_cons.mp hnames_regs).2
  obtain ⟨cur'', b, blk, hmb, hsb, hkind, hperm, hin, hal, hrd, hrs⟩ :=
    Refines.spill hr rfl hl hnames_regs
  have hbody := hvc m os args (by rw [List.take_of_length_le (by omega)]; exact hvt)
    hlen hpre v ty hl b blk (spillMem (fnEntryState fn m os args).mem m' b hr.nextBlock_le) hsb hr.nextBlock_le
    (fun b' hne => by simpa [fnEntryState] using spillMem_blocks_ne (fnEntryState fn m os args).mem m' hr.nextBlock_le hne)
    (by rw [spillMem_blocks_self]; exact hmb) hkind hperm hin hal
    (fun hv => by rw [readVal_of_blocks_eq (spillMem_blocks_self _ _ _ _)]; exact hrd hv)
  exact ⟨cur'', b, blk, ty, hmb, hrs, hbody⟩

/-- A `vcFnSpill` body proof supplies a `CallSpec` for a non-variadic function whose address-taken
parameter `x` is represented by a stack slot in the body VC. -/
def CallSpec.of_vcFnSpill_frame {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    (specs : SpecEnv prog cfg ext) (fn : FnDef) (x : String) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (hnonva : fn.variadic = false)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hnames : (fn.params.map (·.name)).Nodup)
    (hx : x ∈ fn.params.map (·.name))
    (hret_ok : (fn.retTy = .void ∧ ∀ m0 os0 args rv m1 os1, post m0 os0 args rv m1 os1 → rv = .void) ∨
      (fn.retTy.isVoid = false ∧ ∀ m0 os0 args rv m1 os1, post m0 os0 args rv m1 os1 → ValScalarTyped fn.retTy rv))
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock →
      (∀ b, m2.blocks b = m1.blocks b) → post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) → (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) → pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) → (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) → pre m_clean os args →
      post m os args rv m' os' → m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) → (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) → pre m_clean os args →
      post m os args rv m_after os' → post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFnSpill prog cfg specs fn x annBody pre post) : CallSpec prog cfg ext where
  sym := fn.name
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  variadic := fn.variadic
  pre := pre
  post := post
  pre_mono := hpre_mono
  post_stack := hpost_stack
  post_drop := hpost_drop
  sound := by
    intro s fnTy ptys argVals args fs ctx env blks m os k Q hd hsig hparams hco hpre hcont
    have ⟨hlenCond, hvtTake⟩ := coerceCallArgs_scalar hsc hco
    have hlen : args.length = fn.params.length := by simpa [hnonva] using hlenCond
    have hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2 := by
      intro pv hpv
      have ht : args.take fn.params.length = args := List.take_of_length_le (Nat.le_of_eq hlen)
      simpa [ht] using hvtTake pv (by simpa [ht] using hpv)
    have hret_ty : fn.retTy.isVoid = false ∨
        (fn.retTy = .void ∧ ∀ m0 os0 args rv m1 os1, post m0 os0 args rv m1 os1 → rv = .void) := by
      rcases hret_ok with ⟨hvoid, hrv⟩ | ⟨hnv, _⟩
      · exact Or.inr ⟨hvoid, hrv⟩
      · exact Or.inl hnv
    apply vcFnSpill_call_sound_aux (hrules := WPRules.wpTerm prog cfg ext)
      (hof_call := fun hd hfn' hco' hpush hbody => WPTerm.of_call_internal hd hfn' hco' hpush hbody)
      (hfn := hfn) (hsc := hsc) (hret_ty := hret_ty) (hpost_ext := hpost_ext)
      (hd := hd) (hco := hco) (hcont := hcont)
    intro cur' callEnv callBlks m' hr hk
    obtain ⟨cur'', b, blk, ty, hmb, hrs, hbody⟩ :=
      vcFnSpill_stmt_of_refines hnames hx hvc (hlen := hlen) hvt hpre hr
    have hw := vcStmt_sound hk hrs hbody
    simpa only [herase] using hw
  sound_safe := by
    intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hparams hco hpre hcont
    have ⟨hlenCond, hvtTake⟩ := coerceCallArgs_scalar hsc hco
    have hlen : args.length = fn.params.length := by simpa [hnonva] using hlenCond
    have hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2 := by
      intro pv hpv
      have ht : args.take fn.params.length = args := List.take_of_length_le (Nat.le_of_eq hlen)
      simpa [ht] using hvtTake pv (by simpa [ht] using hpv)
    have hret_ty : fn.retTy.isVoid = false ∨
        (fn.retTy = .void ∧ ∀ m0 os0 args rv m1 os1, post m0 os0 args rv m1 os1 → rv = .void) := by
      rcases hret_ok with ⟨hvoid, hrv⟩ | ⟨hnv, _⟩
      · exact Or.inr ⟨hvoid, hrv⟩
      · exact Or.inl hnv
    apply vcFnSpill_call_sound_aux (hrules := WPRules.safeUntil prog cfg ext R)
      (hof_call := fun hd hfn' hco' hpush hbody => SafeUntil.of_call_internal hd hfn' hco' hpush hbody)
      (hfn := hfn) (hsc := hsc) (hret_ty := hret_ty) (hpost_ext := hpost_ext)
      (hd := hd) (hco := hco) (hcont := hcont)
    intro cur' callEnv callBlks m' hr hk
    obtain ⟨cur'', b, blk, ty, hmb, hrs, hbody⟩ :=
      vcFnSpill_stmt_of_refines hnames hx hvc (hlen := hlen) hvt hpre hr
    have hw := vcStmt_safeUntil_sound hk hrs hbody
    simpa only [herase] using hw

end VCGen
