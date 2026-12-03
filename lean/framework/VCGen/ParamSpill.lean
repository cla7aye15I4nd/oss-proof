import VCGen.Call

/-!
# Parameters Whose Address Is Taken (`VCGen.ParamSpill`)

`vcFn` keeps every parameter in a register (`SymState.regs`), so a body that takes the address of
a parameter (`f(&key)`) has no VC: `vcExprL (.var x)` requires `x` to be absent from the registers.
This module moves one parameter `x` to the symbolic stack at function entry ("spilling" it):

- `Refines.spill`: at entry (empty symbolic stack), the slot of a register `x` becomes a stack slot;
  its block, which the caller's memory does not have, joins the symbolic memory.
- `vcFnSpill`: the VC of a body entered with `x` on the stack, for any such block.
- `WPTerm.callState_of_vcFnSpill`: the analogue of `WPTerm.callState_of_vcFn`.
-/

namespace VCGen

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen.Call

/-! ## 1. Lists -/

theorem regEnv_split_of_lookup {R : RegEnv} {x : String} {v : Val} {ty : CTy}
    (hl : R.lookup x = some (v, ty)) :
    ∃ R1 R2, R = R1 ++ (x, v, ty) :: R2 := by
  induction R with
  | nil => cases hl
  | cons hd tl ih =>
    rcases hd with ⟨y, w, t⟩
    by_cases hy : (y == x) = true
    · have hyx : y = x := eq_of_beq hy
      subst hyx
      simp only [RegEnv.lookup_cons, hy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨[], tl, rfl⟩
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp only [RegEnv.lookup_cons, hyf, Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨R1, R2, rfl⟩ := ih hl
      exact ⟨(y, w, t) :: R1, R2, rfl⟩

theorem regEnv_filter_ne_of_not_mem {R : RegEnv} {x : String} (hx : x ∉ R.map (·.1)) :
    R.filter (fun r => r.1 != x) = R := by
  apply List.filter_eq_self.mpr
  intro r hr
  have hne : r.1 ≠ x := fun h => hx (List.mem_map.mpr ⟨r, hr, h⟩)
  simp [hne]

theorem regEnv_lookup_none_of_not_mem {R : RegEnv} {x : String} (hx : x ∉ R.map (·.1)) :
    R.lookup x = none := by
  induction R with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, w, t⟩
    have hyx : y ≠ x := fun h => hx (by simp [h])
    have hyf : (y == x) = false := beq_false_of_ne hyx
    simp only [RegEnv.lookup_cons, hyf, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun h => hx (List.mem_cons_of_mem _ h))

theorem regSlots_eq_self_of_stkSlots_nil {l : List FrameSlot} (h : stkSlots l = []) :
    regSlots l = l := by
  unfold stkSlots at h
  unfold regSlots
  apply List.filter_eq_self.mpr
  intro sl hsl
  have h1 := List.filter_eq_nil_iff.mp h sl hsl
  cases hk : sl.kind
  · rfl
  · simp [hk] at h1

theorem stkSlots_nil_of_stkMatch_nil {m : Mem} {l : List FrameSlot} (h : StkMatch m l []) :
    l = [] := by
  cases h
  rfl

/-- The names of the entry registers are the parameter names, in reverse. -/
theorem fnEntryState_regs_names (fn : FnDef) (m : Mem) (os : OSState) (args : List Val)
    (hlen : args.length = fn.params.length) :
    (fnEntryState fn m os args).regs.map (·.1) = (fn.params.map (·.name)).reverse := by
  simp only [fnEntryState, List.map_map, List.map_reverse]
  have hta : (args.take fn.params.length).length = fn.params.length := by simp [hlen]
  have hz : (fn.params.zip (args.take fn.params.length)).map Prod.fst = fn.params :=
    List.map_fst_zip (by omega)
  have hc : ((fun x : String × Val × CTy => x.1) ∘ fun (x : Param × Val) => (x.1.name, x.2, x.1.ty)) =
      (fun p : Param => p.name) ∘ Prod.fst := rfl
  rw [hc, ← List.map_map, hz]

/-! ## 2. The Spilled Symbolic Memory -/

/-- `ms` with block `b` taken from `m` (the real memory); its `nextBlock` is `m`'s. -/
def spillMem (ms m : Mem) (b : BlockId) (hle : ms.nextBlock ≤ m.nextBlock) : Mem where
  blocks := fun b' => if b' = b then m.blocks b else ms.blocks b'
  nextBlock := m.nextBlock
  fresh := by
    intro b' hb'
    by_cases h : b' = b
    · subst h
      simp only [↓reduceIte]
      exact m.fresh _ hb'
    · simp only [h, ↓reduceIte]
      exact ms.fresh b' (Nat.le_trans hle hb')

theorem spillMem_blocks_self (ms m : Mem) (b : BlockId) (hle : ms.nextBlock ≤ m.nextBlock) :
    (spillMem ms m b hle).blocks b = m.blocks b := by
  simp [spillMem]

theorem spillMem_blocks_ne (ms m : Mem) {b b' : BlockId} (hle : ms.nextBlock ≤ m.nextBlock)
    (hne : b' ≠ b) : (spillMem ms m b hle).blocks b' = ms.blocks b' := by
  simp [spillMem, hne]

/-! ## 3. `Refines.spill` -/

theorem not_mem_of_nodup_middle {α : Type} {l1 l2 : List α} {a : α} (h : (l1 ++ a :: l2).Nodup) :
    a ∉ l1 ∧ a ∉ l2 := by
  obtain ⟨_, h2, h3⟩ := List.nodup_append.mp h
  exact ⟨fun hm => h3 a hm a List.mem_cons_self rfl, (List.nodup_cons.mp h2).1⟩

theorem SlotsMatch.split {tags : TypeEnv} {m : Mem} {x : String} {v : Val} {ty : CTy} :
    ∀ {R1 R2 : RegEnv} {S : List FrameSlot}, SlotsMatch tags m S (R1 ++ (x, v, ty) :: R2) →
    ∃ S1 sl S2, S = S1 ++ sl :: S2 ∧ SlotsMatch tags m S1 R1 ∧ SlotsMatch tags m S2 R2 ∧
      sl.name = x ∧ sl.ty = ty ∧
      (∃ blk, m.blocks sl.blk = some blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧
        Mem.inBounds blk 0 (sizeofTy tags ty) = true ∧
        (0 < alignofTy tags ty → Mem.isAligned blk 0 (alignofTy tags ty) = true)) ∧
      (v ≠ .undef → Sem.readVal tags m sl.blk 0 ty = some v)
  | [], _, _, h => by
    cases h with
    | @cons sl _ _ _ S2 _ hn ht hblk hrd hrest =>
      exact ⟨[], sl, S2, rfl, .nil, hrest, hn, ht, ht ▸ hblk, ht ▸ hrd⟩
  | r :: R1, R2, _, h => by
    rcases r with ⟨y, w, t⟩
    cases h with
    | @cons sl1 _ _ _ S' _ hn ht hblk hrd hrest =>
      obtain ⟨S1, sl, S2, rfl, h1, h2, h3⟩ := SlotsMatch.split (R1 := R1) (R2 := R2) hrest
      exact ⟨sl1 :: S1, sl, S2, rfl, .cons hn ht hblk hrd h1, h2, h3⟩

/-- At function entry (no stack variables yet), register `x` can be moved to the symbolic stack:
its slot becomes a stack slot and its block joins the symbolic memory. -/
theorem Refines.spill {tags : TypeEnv} {baseEnv : Env} {cur : FrameScope} {s : SymState}
    {env : Env} {blks : List BlockId} {m : Mem}
    (hr : Refines tags baseEnv cur [] s env blks m) (hstk : s.stack = [])
    {x : String} {v : Val} {ty : CTy} (hl : s.regs.lookup x = some (v, ty))
    (hnd : (s.regs.map (·.1)).Nodup) :
    ∃ cur' b blk, m.blocks b = some blk ∧ s.mem.blocks b = none ∧ blk.kind = .stack ∧
      blk.perm = .rw ∧ Mem.inBounds blk 0 (sizeofTy tags ty) = true ∧
      (0 < alignofTy tags ty → Mem.isAligned blk 0 (alignofTy tags ty) = true) ∧
      (v ≠ .undef → Sem.readVal tags m b 0 ty = some v) ∧
      Refines tags baseEnv cur' []
        { regs := s.regs.filter (fun r => r.1 != x), stack := [(x, b, ty)],
          mem := spillMem s.mem m b hr.nextBlock_le, os := s.os } env blks m := by
  obtain ⟨R1, R2, hR⟩ := regEnv_split_of_lookup hl
  have hnd' : (R1.map (·.1) ++ x :: R2.map (·.1)).Nodup := by
    have h := hnd
    rw [hR, List.map_append, List.map_cons] at h
    exact h
  obtain ⟨hx1, hx2⟩ := not_mem_of_nodup_middle hnd'
  have hfilt : s.regs.filter (fun r => r.1 != x) = R1 ++ R2 := by
    rw [hR, List.filter_append, List.filter_cons]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [regEnv_filter_ne_of_not_mem hx1, regEnv_filter_ne_of_not_mem hx2]
  -- every slot is a register slot
  have hcur_eq : allSlots cur [] = cur := by simp [allSlots]
  have hstk_cur : stkSlots cur = [] := by
    have h := hr.stk_match
    rw [hstk, allStkSlots, hcur_eq] at h
    exact stkSlots_nil_of_stkMatch_nil h
  have hreg_cur : regSlots cur = cur := regSlots_eq_self_of_stkSlots_nil hstk_cur
  have hregs_match : SlotsMatch tags m cur (R1 ++ (x, v, ty) :: R2) := by
    have h := hr.regs_match
    rw [allRegSlots, hcur_eq, hreg_cur, hR] at h
    exact h
  obtain ⟨S1, sl, S2, hcur, hm1, hm2, hn, hty, ⟨blk, hmb, hk, hp, hin, hal⟩, hrd⟩ :=
    SlotsMatch.split hregs_match
  let sl' : FrameSlot := { sl with kind := .stk }
  have hall : ∀ t ∈ cur, t.kind = .reg := by
    intro t ht
    have h1 := List.filter_eq_nil_iff.mp hstk_cur t ht
    cases hk : t.kind
    · rfl
    · simp [hk] at h1
  have hS1_reg : regSlots S1 = S1 :=
    List.filter_eq_self.mpr fun t ht => by simp [hall t (by rw [hcur]; simp [ht])]
  have hS2_reg : regSlots S2 = S2 :=
    List.filter_eq_self.mpr fun t ht => by simp [hall t (by rw [hcur]; simp [ht])]
  have hS1_stk : stkSlots S1 = [] :=
    List.filter_eq_nil_iff.mpr fun t ht => by simp [hall t (by rw [hcur]; simp [ht])]
  have hS2_stk : stkSlots S2 = [] :=
    List.filter_eq_nil_iff.mpr fun t ht => by simp [hall t (by rw [hcur]; simp [ht])]
  have hregblks : allRegBlks cur [] = (S1 ++ sl :: S2).map (·.blk) := by
    rw [allRegBlks, allRegSlots, hcur_eq, hreg_cur, hcur]
  have hsl_absent : s.mem.blocks sl.blk = none :=
    hr.slots_absent sl.blk (by rw [hregblks]; simp)
  have hnd_blks : ((S1 ++ sl :: S2).map (·.blk)).Nodup := by
    have h := hr.nodup_blks
    rw [allSlotBlks, hcur_eq, hcur] at h
    exact h
  have hsl_notin : sl.blk ∉ S1.map (·.blk) ∧ sl.blk ∉ S2.map (·.blk) := by
    rw [List.map_append, List.map_cons] at hnd_blks
    exact not_mem_of_nodup_middle hnd_blks
  have hreg_sl' : regSlots (sl' :: S2) = regSlots S2 := by simp [regSlots, sl']
  have hstk_sl' : stkSlots (sl' :: S2) = sl' :: stkSlots S2 := by simp [stkSlots, sl']
  have hrs : allRegSlots (S1 ++ sl' :: S2) [] = S1 ++ S2 := by
    rw [allRegSlots, allSlots, List.flatten_nil, List.append_nil, regSlots_append, hreg_sl',
      hS1_reg, hS2_reg]
  have hregblks' : allRegBlks (S1 ++ sl' :: S2) [] = (S1 ++ S2).map (·.blk) := by
    rw [allRegBlks, hrs]
  refine ⟨S1 ++ sl' :: S2, sl.blk, blk, hmb, hsl_absent, hk, hp, hin, hal,
    fun hv => hrd hv, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr.env_eq, hcur]
    simp [allSlots, slotsEnv, sl']
  · rw [hr.blks_eq, hcur]
    simp [FrameScope.blks, sl']
  · have h := hr.nodup_blks
    rw [allSlotBlks, hcur_eq, hcur] at h
    simpa [allSlotBlks, allSlots, sl'] using h
  · intro y
    by_cases hy : y = x
    · subst hy
      left
      rw [hfilt]
      exact regEnv_lookup_none_of_not_mem (by
        rw [List.map_append, List.mem_append]
        exact fun h => h.elim hx1 hx2)
    · right
      simp [List.lookup, hy]
  · exact Nat.le_refl _
  · intro b hb
    rw [hregblks'] at hb
    have hne : b ≠ sl.blk := by
      rintro rfl
      rw [List.map_append, List.mem_append] at hb
      exact hb.elim hsl_notin.1 hsl_notin.2
    rw [spillMem_blocks_ne _ _ _ hne]
    exact hr.slots_absent b (by
      rw [hregblks, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      rw [List.map_append, List.mem_append] at hb
      exact hb.elim Or.inl (fun h => Or.inr (Or.inr h)))
  · intro b hb
    by_cases hbe : b = sl.blk
    · subst hbe
      rw [spillMem_blocks_self]
    · rw [spillMem_blocks_ne _ _ _ hbe]
      apply hr.blocks_agree
      rw [hregblks, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      rw [hregblks', List.map_append, List.mem_append] at hb
      rintro (h | h | h)
      · exact hb (Or.inl h)
      · exact hbe h
      · exact hb (Or.inr h)
  · show SlotsMatch tags m (allRegSlots (S1 ++ sl' :: S2) []) (s.regs.filter (fun r => r.1 != x))
    rw [hrs, hfilt]
    exact SlotsMatch.append_iff.mpr ⟨by rw [List.take_left' hm1.length_eq.symm]; exact hm1,
      by rw [List.drop_left' hm1.length_eq.symm]; exact hm2⟩
  · have hss : allStkSlots (S1 ++ sl' :: S2) [] = [sl'] := by
      rw [allStkSlots, allSlots, List.flatten_nil, List.append_nil, stkSlots_append, hstk_sl',
        hS1_stk, hS2_stk]
      rfl
    show StkMatch (spillMem s.mem m sl.blk hr.nextBlock_le) (allStkSlots (S1 ++ sl' :: S2) [])
      [(x, sl.blk, ty)]
    rw [hss]
    exact .cons hn rfl hty ⟨blk, by rw [spillMem_blocks_self]; exact hmb, hk⟩ .nil

/-! ## 4. The VC of a Body Entered with a Spilled Parameter -/

/-- `vcFn` with parameter `x` on the symbolic stack: for every block `b` the caller's memory lacks,
holding `x`'s value, the body's VC from the entry registers without `x`. -/
def vcFnSpill {ext : ExtHandler} (prog : Prog) (cfg : PointerConfig) (specs : SpecEnv prog cfg ext)
    (fn : FnDef) (x : String) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop) : Prop :=
  ∀ m os args,
    (∀ pv ∈ fn.params.zip (args.take fn.params.length), ValScalarTyped pv.1.ty pv.2) →
    args.length = fn.params.length →
    pre m os args →
    ∀ v ty, (fnEntryState fn m os args).regs.lookup x = some (v, ty) →
    ∀ (b : BlockId) (blk : Block) (mS : Mem),
      m.blocks b = none → m.nextBlock ≤ mS.nextBlock →
      (∀ b', b' ≠ b → mS.blocks b' = m.blocks b') →
      mS.blocks b = some blk → blk.kind = .stack → blk.perm = .rw →
      Mem.inBounds blk 0 (sizeofTy prog.tags ty) = true →
      (0 < alignofTy prog.tags ty → Mem.isAligned blk 0 (alignofTy prog.tags ty) = true) →
      (v ≠ .undef → Sem.readVal prog.tags mS b 0 ty = some v) →
      vcStmt prog cfg specs (prog.fnStatics fn.name ++ prog.globalEnv) fn.retTy
        (fnEntryPost fn post m os args)
        { regs := (fnEntryState fn m os args).regs.filter (fun r => r.1 != x),
          stack := [(x, b, ty)], mem := mS, os := os } annBody

/-- `WPTerm.callState_of_vcFn` for a body whose parameter `x` has its address taken. -/
theorem WPTerm.callState_of_vcFnSpill {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {fn : FnDef} {x : String} {annBody : AnnStmt}
    {pre : Mem → OSState → List Val → Prop}
    {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hproto : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hnonva : fn.variadic = false)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hnames : (fn.params.map (·.name)).Nodup)
    (hx : x ∈ fn.params.map (·.name))
    (hret_ok : (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void) ∨
      (fn.retTy.isVoid = false ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' →
        ValScalarTyped fn.retTy rv))
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hvc : vcFnSpill prog cfg specs fn x annBody pre post)
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val} {s0 : RunState}
    (hlen : args.length = fn.params.length)
    (hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2)
    (hpre : pre m os args)
    (hcs : callState prog gEnv m os fn.name args = some s0)
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    WPTerm prog cfg ext (fun rv m' os' => post m os args rv m' os') s0 := by
  have hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void) := by
    rcases hret_ok with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl h1
  have hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) fn.variadic (args.map (·, .void)) =
      some args := by
    rw [hnonva]
    exact coerceCallArgs_of_valScalarTyped hlen hvt
  have hd := stepDet_callState (cfg := cfg) hproto hcs
  obtain ⟨_, hvt'⟩ := coerceCallArgs_scalar hsc hco
  have hr_init := Refines.init prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) m os
  obtain ⟨cEnv0, cBlks0, cm0', hpush0⟩ := pushCallParams_exists_of_scalar prog.tags
    (prog.fnStatics fn.name ++ prog.globalEnv) []
    { regs := [], stack := [], mem := m, os := os }
    (prog.fnStatics fn.name ++ prog.globalEnv) [] m 0 hr_init rfl
    (fn.params.zip (args.take fn.params.length)) hvt'
  refine WPTerm.of_call_internal hd hfn (by simpa [hnonva] using internalContractOK.self cert) hco ⟨cEnv0, cBlks0, cm0', hpush0⟩
    fun _ callEnv callBlks m' hpush => ?_
  obtain ⟨cur', hr'⟩ := hr_init.of_pushCallParams rfl hvt' hpush
  have hr'' : Refines prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) cur' []
      (fnEntryState fn m os args) callEnv callBlks m' := by
    simpa only [fnEntryState, List.append_nil] using hr'
  have hk := ContOKGen.callFrame (hrules := WPRules.wpTerm prog cfg ext) (hpost_ext m os args)
    (baseEnv := prog.fnStatics fn.name ++ prog.globalEnv)
    hret_ty gEnv [] [] .returnVal (.stop fn.retTy)
    (Q := fun rv m' os' => post m os args rv m' os') fun rv m2 os2 hp => by
      have hret : (fn.retTy = .void ∧ rv = .void) ∨
          (fn.retTy.isVoid = false ∧ ValScalarTyped fn.retTy rv) := by
        rcases hret_ok with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2 _ _ _ _ _ _ hp⟩
        · exact Or.inr ⟨h1, h2 _ _ _ _ _ _ hp⟩
      exact WPTerm.of_det_state (stepDet_ret_stop hret) (WPTerm.returned hp)
  have hnames_regs : ((fnEntryState fn m os args).regs.map (·.1)).Nodup := by
    rw [fnEntryState_regs_names fn m os args hlen]
    exact List.pairwise_reverse.mpr (hnames.imp fun h => Ne.symm h)
  have hx_regs : x ∈ (fnEntryState fn m os args).regs.map (·.1) := by
    rw [fnEntryState_regs_names fn m os args hlen]
    exact List.mem_reverse.mpr hx
  obtain ⟨⟨y, v, ty⟩, hmem, hy⟩ := List.mem_map.mp hx_regs
  dsimp only at hy
  subst hy
  have hl : (fnEntryState fn m os args).regs.lookup y = some (v, ty) := by
    clear hr'' hk hx_regs
    generalize (fnEntryState fn m os args).regs = R at hmem hnames_regs ⊢
    induction R with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨z, w, t⟩
      rcases List.mem_cons.mp hmem with h | h
      · cases h
        simp
      · have hz : z ≠ y := by
          intro hzy
          subst hzy
          exact (List.nodup_cons.mp hnames_regs).1 (List.mem_map.mpr ⟨_, h, rfl⟩)
        simp only [RegEnv.lookup_cons, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
        exact ih h (List.nodup_cons.mp hnames_regs).2
  obtain ⟨cur'', b, blk, hmb, hsb, hk', hp', hin', hal', hrd', hrs⟩ :=
    Refines.spill hr'' rfl hl hnames_regs
  have hw := vcStmt_sound hk hrs
    (hvc m os args (by rw [List.take_of_length_le (by omega)]; exact hvt) hlen hpre v ty hl b blk _ hsb hr''.nextBlock_le
      (fun b' hne => spillMem_blocks_ne _ _ _ hne)
      (by rw [spillMem_blocks_self]; exact hmb) hk' hp' hin' hal'
      (fun hv => by
        rw [readVal_of_blocks_eq (spillMem_blocks_self _ _ _ _)]
        exact hrd' hv))
  rw [herase] at hw
  exact hw

end VCGen
