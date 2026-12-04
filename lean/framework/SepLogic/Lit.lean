import SepLogic.Alloc

/-!
# String Literals, `memset`, `sizeof` of an Aggregate (`SepLogic.Lit`)

* **String literals that are read.** `SafeN.str_lit` drops the block a literal allocates,
  which is right when the pointer is only passed on. `SafeN.str_lit_own` keeps it, as an
  atom `robytes b len` (a block of at least `len` concrete bytes), so that `"…"[i]` can be
  read (`SafeN.robytes_index`). The atom is never needed again and is forgotten with
  `St.forget_at`: giving up an owned block is always sound for safety.
* **`memset`** (`memsetSpec`, proven against the libc model by `memset_valid`): the
  destination is an owned byte buffer, or a block fresh from `malloc` (which keeps its
  alignment, so that it can become an object afterwards). What the bytes are afterwards
  is not tracked.
* **`sizeof(T)`** for a type whose size is a fact in the context (`SafeN.size_of_ty`).
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- Block `b` is owned and starts with `len` concrete bytes (a string literal with its
terminator). -/
def robytes (b : BlockId) (len : Nat) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ len ≤ blk.size ∧ ∀ i, i < len → ∃ u, blk.bytes i = .byte u

/-- **Forget an atom.** What it owned stays in memory and is never mentioned again. -/
theorem St.forget_at {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    (hS : St m atoms F) (hi : nth? atoms i = some A) : St m (removeAt atoms i) F := by
  obtain ⟨h1, h2, _, hrest, hd, hH⟩ := hS.focus hi
  refine ⟨h2, hrest, (PMem.disj_union_left.mp hH.1).2, ?_⟩
  intro b blk hb
  rcases hb with hb | hb
  · refine hH.2 b blk (.inl (PMem.union_some.mpr (.inr ⟨?_, hb⟩)))
    rcases hd b with h | h
    · exact h
    · rw [hb] at h; cases h
  · exact hH.2 b blk (.inr hb)

/-- The three arguments of a call, from the equation between the list the executor built
(in reverse) and the list a postcondition names. -/
theorem args3_inj {a b c a' b' c' : Val} (h : [c, b, a].reverse = [a', b', c']) :
    a = a' ∧ b = b' ∧ c = c' := by
  simpa using h

theorem Val.int_inj' {k : IntKind} {x y : BitVec k.bits} (h : Val.int k x = Val.int k y) : x = y := by
  cases h; rfl

/-- Add an atom that owns nothing (an optional object that is absent). -/
theorem St.cons_emp {m : Mem} {atoms : List HProp} {F : PMem} {A : HProp}
    (hS : St m atoms F) (hA : A PMem.empty) : St m (A :: atoms) F := by
  obtain ⟨h, hl, hH⟩ := hS
  exact ⟨h, ⟨PMem.empty, h, PMem.disj_empty_left h, (PMem.union_empty_left h).symm, hA, hl⟩, hH⟩

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- A string literal allocates a read-only block; it is kept as `robytes`. -/
theorem SafeN.str_lit_own {n : Nat} {str : String} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hS : St m atoms F)
    (hk : ∀ bid m', St m' (robytes bid (str.utf8ByteSize + 1) :: atoms) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          env blks m' os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.strLit str) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_strLit (str := str) rfl hsz ?_
  intro base bid m' halloc
  have h1 : bid = m.nextBlock := (congrArg Prod.fst halloc).symm
  have h2 : m' = (m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).2 :=
    (congrArg Prod.snd halloc).symm
  subst h1 h2
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨hH', hd⟩ := hH.add_fresh (m.fresh _ (Nat.le_refl _))
    (fun x hx => alloc_blocks_ne m _ _ _ _ _ _ hsz (by decide) (Nat.mod_one _) hx)
    (alloc_blocks_eq m _ _ _ _ _ _ hsz (by decide) (Nat.mod_one _))
  exact hk _ _ (St.of_cons ⟨_, rfl, Nat.le_refl _, fun i _ => ⟨_, rfl⟩⟩ hl hd hH')

/-- `p[i]` for `p` the start of a block of concrete bytes (a string literal): some byte;
what it is is not tracked. -/
theorem SafeN.robytes_index {n : Nat} {iv : Val} {ity pty el : CTy} {b : BlockId}
    {len : Nat} {kk k : IntKind} {idx : Int} {i : Nat}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hi : nth? atoms i = some (robytes b len))
    (hpty : pty.unqual = .ptr el) (hel : ByteTy el k)
    (hidx : valAsInt? iv = some (kk, idx))
    (hmods : mods = [])
    (hlo : 0 ≤ idx) (hhi : idx < len)
    (hk : ∀ x : BitVec k.bits,
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int k x) el.decay) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval iv ity) (.indexIdxF .rval (.ptr b 0) pty :: fs)) ctx mods)
        env blks m os kc) := by
  subst hmods
  obtain ⟨h1, h2, ⟨blk, rfl, hlen, hbytes⟩, _, _, hH⟩ := hS.focus hi
  have hb : m.blocks b = some blk :=
    hH.block (PMem.union_some.mpr (.inl (PMem.single_self b blk)))
  have hsz : sizeofTy prog.tags el = 1 := hel.sizeof _
  have hmax : (max 1 (sizeofTy prog.tags el : Int) : Int) = 1 := by rw [hsz]; rfl
  obtain ⟨u, hu⟩ := hbytes idx.toNat (by omega)
  obtain ⟨x, hrd, _⟩ := readVal_byte (tags := prog.tags) hb hel hlo (by omega) hu
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b 0) el idx = some (.ptr b (Int64.ofInt idx)) := by
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := el) (idx := idx) hb
      (by rw [hmax]; omega) (by rw [hmax]; omega)
    rw [hmax, Int.mul_one] at this
    exact this
  refine SafeN.of_exprPure ?_ (hk x)
  unfold stepExprPure
  simp only [hpty, hidx, hadd, readSelection_scalar (mods := []) hel.1 rfl hrd, bind, Option.bind]
  rfl

/-- `sizeof(T)` for a type whose size is known (a struct with a layout fact). -/
theorem SafeN.size_of_ty {n : Nat} {ty : CTy} {s : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hsz : sizeofTy prog.tags ty = s)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 s)) (.int .u64)) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.sizeOfTy ty) fs) ctx mods) env blks m os k) := by
  subst hsz
  exact SafeN.of_det rfl hk

end

/-! ## `memset` -/

/-- The logical variables of `memset`: the block, where in it the bytes go, how many. -/
structure MemsetG where
  kd : AllocKind
  b : BlockId
  sz : Nat
  /-- offset of the destination pointer -/
  o : Int
  n : Nat
  /-- the block is fresh from `malloc` (an `mblock`, which keeps its alignment) rather
  than a plain byte buffer -/
  fresh : Bool

/-- The atom `memset` borrows. -/
def memsetAtom (g : MemsetG) : HProp := if g.fresh then mblock g.b g.sz else buf g.kd g.b g.sz

/-- `memset(dest, c, n)`: `dest` points into an owned block with room for `n` bytes. -/
def memsetSpec (pd pc pn : CTy) : FnSpec where
  paramTys := [pd, pc, pn]
  retTy := .ptr .void
  ghost := MemsetG
  pre := fun g args h =>
    (∃ (c : BitVec 32) (nv : BitVec 64), args = [.ptr g.b (Int64.ofInt g.o), .int .i32 c, .int .u64 nv] ∧
      nv.toNat = g.n) ∧ 0 ≤ g.o ∧ g.o + g.n ≤ g.sz ∧ memsetAtom g h
  post := fun g _ rv h => rv = .ptr g.b (Int64.ofInt g.o) ∧ memsetAtom g h

private theorem extOk_memset_inv {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val} {bd : BlockId} {od : Int64} {c : BitVec 32}
    {nv : BitVec 64}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "memset")
    (hargs : args = [.ptr bd od, .int .i32 c, .int .u64 nv]) :
    retA = .ptr bd od ∧ osB = osA ∧ ∃ bytes : List MemByte, mA.writeBytes bd od bytes = some mB := by
  cases hext
  case memset_ok bd' od' c' n hwr =>
    injection hargs with h1 hargs
    cases h1
    exact ⟨rfl, rfl, _, hwr⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "memset" = "lseek" ∨ "memset" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "memset" = "snprintf" ∨ "memset" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "memset" = "snprintf" ∨ "memset" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

section
variable {prog : Prog} {cfg : PointerConfig} {G : PMem}

/-- **`memset` meets its ownership spec in the trusted libc model.** -/
theorem memset_valid {pd pc pn : CTy} (hnfn : prog.fns "memset" = none) (n : Nat) :
    FnValid prog cfg Libc.ExtStep G n "memset" (memsetSpec pd pc pn) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  obtain ⟨kd, b, sz, o, cnt, fresh⟩ := g
  obtain ⟨⟨c, nv, rfl, hn⟩, ho0, hon, hatom⟩ := hpre
  dsimp only at hn ho0 hon hatom hco hk
  -- the block, whichever atom describes it
  have hblk : ∃ blk, h = PMem.single b blk ∧ blk.perm = .rw ∧ blk.size = sz ∧
      ∀ blk' : Block, blk'.kind = blk.kind → blk'.perm = blk.perm → blk'.size = blk.size →
        blk'.baseAddr = blk.baseAddr →
        memsetAtom ⟨kd, b, sz, o, cnt, fresh⟩ (PMem.single b blk') := by
    cases fresh with
    | true =>
      obtain ⟨blk, rfl, hk1, hp, hs, hba⟩ := (show mblock b sz h from hatom)
      exact ⟨blk, rfl, hp, hs, fun blk' e1 e2 e3 e4 =>
        show mblock b sz _ from ⟨blk', rfl, e1.trans hk1, e2.trans hp, e3.trans hs, by rw [e4]; exact hba⟩⟩
    | false =>
      have hb : buf kd b sz h := hatom
      unfold buf at hb
      obtain ⟨blk, rfl, hk1, hp, hs⟩ := hb
      refine ⟨blk, rfl, hp, hs, fun blk' e1 e2 e3 _ => ?_⟩
      show buf kd b sz _
      unfold buf
      exact ⟨blk', rfl, e1.trans hk1, e2.trans hp, e3.trans hs⟩
  obtain ⟨blk, rfl, hperm, hsize, hback⟩ := hblk
  have hb : m.blocks b = some blk := hH.block (PMem.single_self b blk)
  have hto : (Int64.ofInt o).toInt = o := ofInt_off_toInt (n := blk.size) ho0 (by omega) blk.sizeLt
  have hnv : BitVec.ofNat 64 cnt = nv := by
    subst hn
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt nv.isLt
  have hH0 : Holds m (PMem.union (PMem.single b blk) PMem.empty) F := by
    rw [PMem.union_empty_right]; exact hH
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub
    have hin : Mem.inBounds blk (Int64.ofInt o)
        (List.replicate cnt (MemByte.byte (UInt8.ofNat (c.toNat % 256)))).length = true := by
      rw [inBounds_iff, hto, List.length_replicate]
      exact ⟨ho0, by omega⟩
    obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hperm hin
    have hok := Libc.ExtOk.memset_ok b (Int64.ofInt o) c cnt m m' os hwr
    rw [hnv] at hok
    exact hub ⟨_, m', os, hok⟩
  · intro ret m' os' hext
    obtain ⟨rfl, rfl, bytes, hwr⟩ := extOk_memset_inv hext rfl rfl
    have hb' := writeBytes_blocks_eq hb hwr
    obtain ⟨hH', _⟩ := hH0.update_single (PMem.disj_empty_right _)
      (fun x hx => writeBytes_blocks_ne hwr hx) hb'
    rw [PMem.union_empty_right] at hH'
    refine hk _ m' _ _ ⟨rfl, hback _ ?_ ?_ ?_ ?_⟩ hH' <;> rfl

end

/-- `memset` meets its ownership spec in `prog` under `ext`, at the parameter types `prog`
declares it with. -/
structure LibcMemset (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (G : PMem)
    (pd pc pn : CTy) : Prop where
  memset : ∀ n, FnValid prog cfg ext G n "memset" (memsetSpec pd pc pn)

/-- The trusted libc model provides it, for any program that does not define it. -/
theorem LibcMemset.of_model {prog : Prog} {cfg : PointerConfig} {G : PMem} {pd pc pn : CTy}
    (h1 : prog.fns "memset" = none) : LibcMemset prog cfg Libc.ExtStep G pd pc pn :=
  ⟨memset_valid h1⟩

/-! ## The executor's rules -/

set_option allowUnsafeReducibility true in
attribute [irreducible] robytes mblock

open Lean Elab Tactic Meta in
/-- Fail unless the goal's state is about to evaluate an expression built with one of the
given `CExpr` constructors (a syntactic test, as `c_top_frame`). -/
elab "c_at_expr" ids:(ppSpace colGt ident)+ : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  unless g.isAppOf ``C99.Logic.SafeN && args.size == 5 do return
  let s := args[4]!
  unless s.isAppOf ``C99.Sem.RunState.running do return
  let ctrl := s.getAppArgs[0]!
  if ctrl.isAppOf ``C99.Sem.Control.stmt then throwError "c_at_expr: a statement"
  unless ctrl.isAppOf ``C99.Sem.Control.expr do return
  let es := ctrl.getAppArgs[0]!
  if es.isAppOf ``C99.Sem.ExprState.ret then throwError "c_at_expr: a result"
  unless es.isAppOf ``C99.Sem.ExprState.eval do return
  let some c := es.getAppArgs[1]!.getAppFn.constName? | return
  unless (`C99.CExpr).isPrefixOf c do return
  let short := c.componentsRev.head!
  unless ids.any (fun i => i.getId.eraseMacroScopes == short) do
    throwError "c_at_expr: another expression"

open Lean Elab Tactic Meta in
/-- Fail unless the goal's state is about to evaluate an expression under a frame built
with one of the given `ExprFrame` constructors (`c_top_frame`, for a state that still has
an expression to evaluate). -/
elab "c_eval_frame" ids:(ppSpace colGt ident)+ : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  unless g.isAppOf ``C99.Logic.SafeN && args.size == 5 do return
  let s := args[4]!
  unless s.isAppOf ``C99.Sem.RunState.running do return
  let ctrl := s.getAppArgs[0]!
  unless ctrl.isAppOf ``C99.Sem.Control.expr do throwError "c_eval_frame: not an expression"
  let es := ctrl.getAppArgs[0]!
  unless es.isAppOf ``C99.Sem.ExprState.eval do throwError "c_eval_frame: not an evaluation"
  let fs := es.getAppArgs[2]!
  if fs.isAppOf ``List.nil then throwError "c_eval_frame: no frame"
  unless fs.isAppOfArity ``List.cons 3 do return
  let some c := fs.getAppArgs[1]!.getAppFn.constName? | return
  unless (`C99.Sem.ExprFrame).isPrefixOf c do return
  let short := c.componentsRev.head!
  unless ids.any (fun i => i.getId.eraseMacroScopes == short) do
    throwError "c_eval_frame: another frame"

set_option hygiene false in
macro_rules
  | `(tactic| c_step_ext) => `(tactic| first
    | (c_at_expr sizeOfTy; apply SafeN.size_of_ty; assumption)
    | (c_top_frame indexIdxF; apply SafeN.robytes_index (hS := hS); c_nth; rfl; exact ⟨rfl, rfl⟩;
       rfl; rfl; (first | decide | c_side); (first | decide | c_side); intro (x : BitVec 8))
    | (c_at_expr strLit; c_eval_frame indexBaseF; apply SafeN.str_lit_own (hS := hS); decide;
       clear hS; intro _ _ hS))

set_option hygiene false in
/-- Forget the block of a string literal that has been read (`robytes`), wherever it sits
in the symbolic heap. -/
macro "c_forget_lit" : tactic =>
  `(tactic| (replace hS := St.forget_at hS (A := robytes _ _) (by c_nth)
             c_norm_atoms))

end C99.Logic
