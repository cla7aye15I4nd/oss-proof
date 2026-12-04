import Zlib.Proof.Gzread.Avail.Basic

/-! # Conditional-Termination Infrastructure for `gzread.c` (`Zlib.Proof.GzreadSafe`)

`gz_load` is the first `gzread.c` function that reaches libc `read`, which only has a
`CallSafeSpec` (`readSafeSpec`: `SafeUntil` unconditionally, `WPTerm` only when
`os.readBudget.isSome`).  Everything above it (`gz_avail`, `gz_look`, `gz_decomp`, `gz_fetch`,
`gz_skip`, `gz_read`) is therefore proved through `vcFnSafe` / `vcFnSafeSplit`.

This file provides:

1. `FrozenCallSafeSpec.of_vcFnSafe_osLocalEffect` / `of_vcFnSafeSplit_osLocalEffect`: the safe
   analogues of `FrozenCallSpec.of_vcFn_osLocalEffect` (`Zlib.Proof.GzlibCore`).  Unlike the
   terminating version they do **not** require `os'.strerrorBlk = os.strerrorBlk`: `gz_load`'s
   error path calls `strerror`, which replaces (and frees) the `strerror` block.  Stack framing
   instead uses that the precondition places any current `strerror` block outside the stack
   (`OsStrerrorValid` in `GzReadStepPre` gives `.global`).
2. `errno` VC lemmas: reading (`errno == EAGAIN`) and writing (`errno = 0`) the `errno` global
   through `vcExprR` / `vcExprDiscard` (`.var "errno"` resolves via `baseEnv` to
   `os.errnoBlk`, offset 0, `int`).
3. The `strerror(errno)` call (`zstrerror()`), as used as the message argument of `gz_error`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

/-! ## 1. `OSLocalEffect` smart constructors for `FrozenCallSafeSpec` -/

/-- Stack-framing obligation of `FrozenCallSafeSpec.of_vcFnSafe_local`, discharged from an
`OSLocalEffect` footprint that avoids the fresh stack slots, a valid non-stack `errno` block, and
a non-stack current `strerror` block (the latter replaces the terminating version's
`os'.strerrorBlk = os.strerrorBlk`). -/
theorem osLocalEffect_post_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {bs : List BlockId}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hslot : StackSlotExt bs m_clean m)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hstr : ∀ b, os.strerrorBlk = some b → ∃ blk, m_clean.blocks b = some blk ∧ blk.kind ≠ .stack)
    (heff : OSLocalEffect m m' os os' mr mb a f)
    (hdisj : ∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨hnext, _, _, _, hpres, hmut, _, hfr, _, _⟩ := heff
  obtain ⟨eblk, heblk, _, _, _, hek⟩ := hlib.2.2.errnoValid
  have herr_not : os.errnoBlk ∉ bs := hslot.not_mem_of_some heblk
  have hm_err : m.blocks os.errnoBlk = some eblk := (hslot.agree os.errnoBlk herr_not).trans heblk
  have hnf_stk : ∀ x blk, m.blocks x = some blk → blk.kind = .stack → ¬ f x := fun x blk hbm hstk hf => by
    obtain ⟨fblk, hfblk, hfk, _⟩ := hfr x hf; rw [hbm] at hfblk; cases hfblk; rw [hstk] at hfk; cases hfk
  -- a stack block of `m` is never the current `strerror` block
  have hns_stk : ∀ x blk, m.blocks x = some blk → blk.kind = .stack → os.strerrorBlk ≠ some x := fun x blk hbm hstk hs => by
    obtain ⟨sblk, hsb, hsk⟩ := hstr x hs
    have hxn : x ∉ bs := hslot.not_mem_of_some hsb
    rw [hslot.agree x hxn, hsb] at hbm; cases hbm; exact hsk hstk
  refine ⟨hnext, fun x hx blk hbm hstk => ?_, fun x blk hbm hstk => ?_⟩
  · obtain ⟨hnt, hnm⟩ := hdisj x hx
    exact (hpres x (by simp [hbm]) hnt hnm (hnf_stk x blk hbm hstk) (fun heq => herr_not (heq ▸ hx))
      (fun hs => absurd hs (hns_stk x blk hbm hstk))).trans hbm
  · have hne : x ≠ os.errnoBlk := fun heq => by subst heq; rw [hm_err] at hbm; cases hbm; rw [hek] at hstk; cases hstk
    by_cases htm : TouchesBlock mr x ∨ mb x
    · obtain ⟨blk', hb', hmeta, _⟩ := hmut x blk hbm hne htm (hnf_stk x blk hbm hstk)
        (fun hs => absurd hs (hns_stk x blk hbm hstk))
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hstk⟩
    · have hnot := not_or.mp htm
      exact ⟨blk, (hpres x (by simp [hbm]) hnot.1 hnot.2 (hnf_stk x blk hbm hstk) hne
        (fun hs => absurd hs (hns_stk x blk hbm hstk))).trans hbm, hstk⟩

/-- Safe analogue of `FrozenCallSpec.of_vcFn_osLocalEffect` for a `vcFnSafeSplit` proof. -/
noncomputable def _root_.Zlib.Proof.FrozenCallSafeSpec.of_vcFnSafeSplit_osLocalEffect
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (fn : FnDef) (annSafe annTerm : AnnStmt)
    (pre : Mem → OSState → List Val → Prop) (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn) (heraseSafe : annSafe.erase = fn.body) (heraseTerm : annTerm.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨ (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpre_lib : ∀ {m : Mem} {os : OSState} {args : List Val}, pre m os args → LibGlobalsOk prog gEnv m0 os0 m os)
    (hpre_str : ∀ {m : Mem} {os : OSState} {args : List Val}, pre m os args →
      ∀ b, os.strerrorBlk = some b → ∃ blk, m.blocks b = some blk ∧ blk.kind ≠ .stack)
    (heff_of_post : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x))
    (hpost_ext : ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) → post m0' os0' args rv m1 os' → post m0' os0' args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}, StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
      pre m_clean os args → post m os args rv m_after os' → post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFnSafeSplit prog cfg specs fn annSafe annTerm pre post)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) : FrozenCallSafeSpec prog cfg ext fn pre post :=
  have hstk_lem : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧ (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) :=
    fun hslot hp hpo =>
      let ⟨_, _, _, _, heff, hdisj⟩ := heff_of_post hslot hp hpo
      osLocalEffect_post_stack hslot (hpre_lib hp) (hpre_str hp) heff hdisj
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs fn annSafe annTerm pre post hfn heraseSafe heraseTerm hsc hret_ty
    hpost_ext hpre_mono hstk_lem (fun hslot hp hpo => hpost_drop hslot (hstk_lem hslot hp hpo).2.1 hp hpo) hvc

/-- Safe analogue of `FrozenCallSpec.of_vcFn_osLocalEffect` for a `vcFnSafe` proof (one annotated
body for both the budget-free `SafeUntil` and the budgeted `WPTerm` mode). -/
noncomputable def _root_.Zlib.Proof.FrozenCallSafeSpec.of_vcFnSafe_osLocalEffect
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop) (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn) (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨ (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpre_lib : ∀ {m : Mem} {os : OSState} {args : List Val}, pre m os args → LibGlobalsOk prog gEnv m0 os0 m os)
    (hpre_str : ∀ {m : Mem} {os : OSState} {args : List Val}, pre m os args →
      ∀ b, os.strerrorBlk = some b → ∃ blk, m.blocks b = some blk ∧ blk.kind ≠ .stack)
    (heff_of_post : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x))
    (hpost_ext : ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) → post m0' os0' args rv m1 os' → post m0' os0' args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}, StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
      pre m_clean os args → post m os args rv m_after os' → post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFnSafe prog cfg specs fn annBody pre post)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) : FrozenCallSafeSpec prog cfg ext fn pre post :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_osLocalEffect (gEnv := gEnv) (m0 := m0) (os0 := os0)
    specs fn annBody annBody pre post hfn herase herase hsc hret_ty hpre_lib hpre_str heff_of_post
    hpost_ext hpre_mono hpost_drop hvc

/-- `OsStrerrorValid` (part of every `GzReadStepPre`) discharges `hpre_str`. -/
theorem OsStrerrorValid.nonStack {m0 m : Mem} {os : OSState} {disj : BlockId → Prop}
    (h : OsStrerrorValid m0 m os disj) :
    ∀ b, os.strerrorBlk = some b → ∃ blk, m.blocks b = some blk ∧ blk.kind ≠ .stack := fun b hb =>
  let ⟨_, _, _, blk, hblk, hk, _⟩ := h b hb
  ⟨blk, hblk, by rw [hk]; decide⟩

/-! ## 2. `errno` VC lemmas -/

/-- The `errno` block of every `LibGlobalsOk` state (`os.errnoBlk = os0.errnoBlk`). -/
theorem LibGlobalsOk.errno_block {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) :
    os.errnoBlk = os0.errnoBlk ∧ ∃ eblk, m.blocks os.errnoBlk = some eblk ∧
      eblk.size = 4 ∧ eblk.align = 4 ∧ eblk.perm = .rw ∧ eblk.kind = .global :=
  ⟨hlib.2.2.errnoBlkEq, hlib.2.2.errnoValid⟩

/-- Bytes produced by `Mem.encodeInt` are concrete. -/
theorem encodeInt_i32_getD_concrete (v : BitVec IntKind.i32.bits) {i : Nat} (hi : i < 4) :
    ∃ u : UInt8, (Mem.encodeInt .i32 v)[i]?.getD .undef = .byte u := by
  refine ⟨UInt8.ofNat ((v.toNat >>> (8 * i)) % 256), ?_⟩
  have hlen : i < (Mem.encodeInt .i32 v).length := by rw [encodeInt_length]; exact hi
  rw [List.getElem?_eq_getElem hlen]
  simp [Mem.encodeInt]

/-- A 4-byte, 4-aligned block whose first four bytes are concrete reads as an `int` at offset 0. -/
theorem readVal_i32_off0_of_concrete (tags : TypeEnv) {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hsz : blk.size = 4) (hal : blk.align = 4)
    (hconcr : ∀ i < 4, ∃ u : UInt8, blk.bytes i = .byte u) :
    ∃ e : BitVec 32, Sem.readVal tags m b 0 (.int .i32) = some (.int .i32 e) := by
  have hal' : Mem.isAligned blk 0 IntKind.i32.align = true := by
    have h0 := blk.baseAligned; rw [hal] at h0
    have h4 : IntKind.i32.align = 4 := rfl
    rw [h4]; simp [Mem.isAligned, h0]
  have h4b : IntKind.i32.bytes = 4 := rfl
  have hin : Mem.inBounds blk 0 IntKind.i32.bytes = true := by
    rw [h4b]; simp [Mem.inBounds, hsz]
  exact readVal_int_of_bytes tags hb hal' hin (fun i hi => by
    simpa using hconcr i (h4b ▸ hi))

/-- After any `ErrnoOnlyPost`/`ReadPost`-style update that leaves the `errno` block holding an
`encodeInt .i32` image, `errno` is readable. -/
theorem readVal_errno_of_encoded (tags : TypeEnv) {m : Mem} {b : BlockId} {blk : Block} {v : BitVec IntKind.i32.bits}
    (hb : m.blocks b = some blk) (hsz : blk.size = 4) (hal : blk.align = 4)
    (henc : ∀ i < 4, blk.bytes i = (Mem.encodeInt .i32 v)[i]?.getD .undef) :
    ∃ e : BitVec 32, Sem.readVal tags m b 0 (.int .i32) = some (.int .i32 e) :=
  readVal_i32_off0_of_concrete tags hb hsz hal fun i hi => by
    rw [henc i hi]; exact encodeInt_i32_getD_concrete v hi

/-- `vcExprR` of the `errno` global: a scalar heap read of `os0.errnoBlk` at offset 0. -/
theorem vcExprR_var_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hreg : s.regs.lookup "errno" = none) (hstk : s.stack.lookup "errno" = none)
    (hblk : (s.mem.blocks os0.errnoBlk).isSome = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ os0.errnoBlk)
    (hrd : Sem.readVal prog.tags s.mem os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hk : K (.int .i32 e) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts gEnv s mv mh (.var "errno") K := by
  unfold vcExprR
  rw [hreg, hstk, h.base.errno_env]
  unfold vcReadHeapPlace
  simp only [CTy.unqual]
  refine ⟨rfl, Option.isSome_iff_exists.mp hblk, fun p hp => Or.inl (hmh p hp), ?_⟩
  rw [hrd]; exact hk

/-- `vcExprR` of `(errno)` (the `BLOCKED(errno)` macro parenthesises its argument). -/
theorem vcExprR_paren_var_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hreg : s.regs.lookup "errno" = none) (hstk : s.stack.lookup "errno" = none)
    (hblk : (s.mem.blocks os0.errnoBlk).isSome = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ os0.errnoBlk)
    (hrd : Sem.readVal prog.tags s.mem os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hk : K (.int .i32 e) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts gEnv s mv mh (.paren (.var "errno")) K := by
  unfold vcExprR; exact vcExprR_var_errno h hreg hstk hblk hmh hrd hk

/-- `errno = rhs` as a discarded expression: resolve the `errno` place, then evaluate `rhs`
and finish the scalar store. -/
theorem vcExprDiscard_assign_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {rhs : CExpr}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hreg : s.regs.lookup "errno" = none) (hstk : s.stack.lookup "errno" = none)
    (hk : vcExprR prog cfg contracts gEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg .eq s2 mv2 mh2 os0.errnoBlk 0 (.int .i32) rval rty
        fun _ _ s3 mv3 mh3 => K s3 mv3 mh3) :
    vcExprDiscard prog cfg contracts gEnv s mv mh (.assign .eq (.var "errno") rhs) K := by
  unfold vcExprDiscard
  rw [hreg]; dsimp only
  unfold vcExprL
  rw [hreg, hstk, h.base.errno_env]
  refine ⟨rfl, ?_⟩
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  exact hk

/-- Store of an `int` value into the 4-byte `errno` block (`errno = 0`). -/
theorem vcAssignPlaceFinish_errno_i32 {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {eb : BlockId} {eblk : Block} {v : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hb : s.mem.blocks eb = some eblk) (hsz : eblk.size = 4) (hal : eblk.align = 4) (hrw : eblk.perm = .rw)
    (hmh : ∀ p ∈ mh, p.1 ≠ eb)
    (hk : ∀ m', Sem.writeVal s.mem eb 0 (.int .i32) (.int .i32 v) = some m' →
      K (.int .i32 v) (.int .i32) { s with mem := m' } mv ((eb, 0, sizeofTy prog.tags (.int .i32)) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh eb 0 (.int .i32) (.int .i32 v) (.int .i32) K := by
  have hal' : Mem.isAligned eblk 0 IntKind.i32.align = true := by
    have h0 := eblk.baseAligned; rw [hal] at h0
    have h4 : IntKind.i32.align = 4 := rfl
    rw [h4]; simp [Mem.isAligned, h0]
  have h4b : IntKind.i32.bytes = 4 := rfl
  have hin : Mem.inBounds eblk 0 IntKind.i32.bytes = true := by
    rw [h4b]; simp [Mem.inBounds, hsz]
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := .int .i32) (v := .int .i32 v) rfl rfl hb hrw hal' hin rfl
  unfold vcAssignPlaceFinish
  refine ⟨⟨eblk, hb⟩, fun p hp => Or.inl (hmh p hp), ?_⟩
  simp only [Sem.assignOpToBin?]
  refine vcCast_i32 ⟨⟨v, rfl⟩, ?_⟩
  rw [hm']
  exact hk m' hm'

/-! ## 3. `strerror(errno)` (`zstrerror()`) -/

theorem coerceCallArgs_strerror (m : Mem) (e : BitVec IntKind.i32.bits) :
    Sem.coerceCallArgs m [.int .i32] false [(.int .i32 e, .int .i32)] = some [.int .i32 e] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast,
    IntKind.signed, guard]

/-- `vcExprR` of the call `strerror(errno)` against any contract with the `strerrorSpec`
signature, precondition `StrerrorPre`, and postcondition `StrerrorPost`. -/
theorem vcExprR_call_strerror_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv} {c : CallContract}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {e : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hc : contracts "strerror" = some c) (hsym : c.sym = "strerror") (hret : c.retTy = .ptr (.int .i8))
    (hpt : c.paramTys = [.int .i32]) (hva : c.variadic = false)
    (hpre : c.pre = StrerrorPre) (hpost : c.post = StrerrorPost)
    (hreg : s.regs.lookup "strerror" = none) (hstk : s.stack.lookup "strerror" = none)
    (hreg_e : s.regs.lookup "errno" = none) (hstk_e : s.stack.lookup "errno" = none)
    (hblk : (s.mem.blocks os0.errnoBlk).isSome = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ os0.errnoBlk)
    (hrd : Sem.readVal prog.tags s.mem os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hold : ∀ old, s.os.strerrorBlk = some old → ∃ sblk, s.mem.blocks old = some sblk ∧ sblk.kind ≠ .stack)
    (hk : ∀ rv m' os', StrerrorPost s.mem s.os [.int .i32 e] rv m' os' →
      K rv (.ptr (.int .i8)) { s with mem := m', os := os' } [] []) :
    vcExprR prog cfg contracts gEnv s mv mh (.call (.var "strerror") [.var "errno"]) K := by
  unfold vcExprR
  refine vcExprR_var_fnProto h.base hreg hstk (by decide) (by decide) h.prog_fnProtos_strerror ?_
  simp only [CTy.unqual]
  rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  unfold vcCallArgs
  refine vcExprR_var_errno h hreg_e hstk_e hblk hmh hrd ?_
  unfold vcCallArgs
  simp only [List.nil_append]
  rw [hpt, hva]; erw [coerceCallArgs_strerror]
  dsimp only
  rw [hpre, hpost, hret]
  exact ⟨⟨⟨e, rfl⟩, hold⟩, hk⟩

/-- The memory/OS footprint of a `strerror` call as an `OSLocalEffect` with no mutated ranges:
the new string block is a fresh read-only global and the old `strerror` block (if any) is
dropped through the `strerrorBlk` disjunct. -/
theorem _root_.VCGen.OSLocalEffect.of_strerrorPost {m m' : Mem} {os os' : OSState}
    {args : List Val} {rv : Val} (hp : StrerrorPost m os args rv m' os') :
    OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) := by
  obtain ⟨hle, bid, blk, bs, _, hos, hle2, hlt, hnone, hsome, _, _, hperm, hkind, _, _, _, hold, hother⟩ := hp
  subst hos
  have hne_some : ∀ b, (m.blocks b).isSome = true → b ≠ bid := fun b hb heq => by
    subst heq; rw [hnone] at hb; cases hb
  have hpres : ∀ b, (m.blocks b).isSome = true → (os.strerrorBlk = some b → some bid = os.strerrorBlk) →
      m'.blocks b = m.blocks b := fun b hb hs =>
    hother b (hne_some b hb) fun old hold' heq => by
      subst heq; have := hs hold'; rw [hold'] at this; cases this; exact hne_some _ hb rfl
  refine ⟨hle, rfl, fun h => h, Or.inr ⟨bid, blk, rfl, hnone, hsome, hle2, hlt, hkind, hperm,
    fun old _ hs _ => hold old hs⟩, fun b hb _ _ _ _ hs => hpres b hb hs,
    fun b _ _ _ htm => False.elim (htm.elim (fun ⟨_, hr, _⟩ => by cases hr) id),
    fun eblk he _ hs => ⟨eblk, (hpres _ (by simp [he]) hs).trans he, BlockMetaEq.refl _, fun hc _ _ => hc⟩,
    fun _ hf => absurd hf id, fun b blk0 hb hb' => Or.inr ?_, fun b blk0 hb hb' => ?_⟩
  · by_cases hs : os.strerrorBlk = some b
    · refine ⟨hs, fun heq => ?_⟩
      have : bid = b := by rw [hs] at heq; exact Option.some.inj heq
      subst this; rw [hnone] at hb; cases hb
    · exfalso
      have := hother b (hne_some b (by simp [hb])) (fun old hold' heq => hs (heq ▸ hold'))
      rw [this, hb] at hb'; cases hb'
  · by_cases hbb : b = bid
    · subst hbb; rw [hsome] at hb'; cases hb'; exact ⟨hle2, hlt, Or.inl ⟨hkind, hperm⟩⟩
    · by_cases hs : ∃ old, os.strerrorBlk = some old ∧ b = old
      · obtain ⟨old, hso, rfl⟩ := hs; rw [hold b hso] at hb'; cases hb'
      · have := hother b hbb (fun old hso heq => hs ⟨old, hso, heq⟩)
        rw [this, hb] at hb'; cases hb'

/-- `LibGlobalsOk` survives a `strerror` call when the old `strerror` block is not a protected
initial global (`OsStrerrorValid` gives `m0.blocks b = none`) and is not `errno`. -/
theorem LibGlobalsOk.of_strerrorPost {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {args : List Val} {rv : Val}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hstr : ∀ b, os.strerrorBlk = some b → (m0.blocks b).isNone = true ∧ b ≠ os.errnoBlk)
    (hp : StrerrorPost m os args rv m' os') :
    LibGlobalsOk prog gEnv m0 os0 m' os' := by
  obtain ⟨hinit, hro, ⟨hroG, herrEq, ⟨eblk, he, hes, hea, hep, hek⟩, _, _⟩⟩ := hlib
  have heff := OSLocalEffect.of_strerrorPost hp
  obtain ⟨_, bid, _, _, _, hos, _, _, hnone, _, _, _, _, _, _, _, _, hold, hother⟩ := hp
  subst hos
  have hkeep : ∀ b, (m.blocks b).isSome = true → (∀ old, os.strerrorBlk = some old → b ≠ old) →
      m'.blocks b = m.blocks b := fun b hb hno =>
    hother b (fun heq => by subst heq; rw [hnone] at hb; cases hb) hno
  refine ⟨hinit, hro, ⟨fun b hb0 hbe => ?_, herrEq, ⟨eblk, ?_, hes, hea, hep, hek⟩,
    fun _ hf => absurd hf id, fun _ _ hf => absurd hf id, fun _ _ hf => nomatch hf⟩⟩
  · have hmb := hroG b hb0 hbe
    rw [hkeep b (by rw [hmb]; exact hb0) (fun old hso heq => by
      subst heq; have := Option.isNone_iff_eq_none.mp (hstr _ hso).1; rw [this] at hb0; cases hb0), hmb]
  · rw [hkeep _ (by simp [he]) (fun old hso heq => (hstr old hso).2 heq.symm)]; exact he

/-- Under `StrerrorPost`, heap blocks are untouched (the only dropped block is the old,
global `strerror` block; the only new block is fresh). -/
theorem strerrorPost_heap_keep {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hstr : ∀ b, os.strerrorBlk = some b → ∃ sblk, m.blocks b = some sblk ∧ sblk.kind = .global)
    (hp : StrerrorPost m os args rv m' os') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.kind = .heap) : m'.blocks b = m.blocks b := by
  obtain ⟨_, bid, _, _, _, _, _, _, hnone, _, _, _, _, _, _, _, _, _, hother⟩ := hp
  refine hother b (fun heq => by subst heq; rw [hnone] at hb; cases hb) (fun old hso heq => ?_)
  subst heq; obtain ⟨sblk, hsb, hsk⟩ := hstr b hso; rw [hsb] at hb; cases hb; rw [hsk] at hk; cases hk

/-- `strerror`'s new string is a C string disjoint from every block live before the call. -/
theorem strerrorPost_ret {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hp : StrerrorPost m os args rv m' os') :
    CString m' rv ∧ ∀ b, PtrBlock rv = some b → m.blocks b = none := by
  obtain ⟨_, bid, _, bs, hrv, _, _, _, hnone, _, _, _, _, _, _, _, hsl, _, _⟩ := hp
  subst hrv
  exact ⟨⟨bid, 0, bs.length, rfl, hsl⟩, fun b hb => by cases hb; exact hnone⟩

/-- `GzErrorCorePre` for `gz_error(state, err, strerror(errno))`: established from the same
precondition with a `NULL` message before the `strerror` call. -/
theorem gzErrorCorePre_after_strerror {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {st : Val} {ev : BitVec 32} {sargs : List Val} {rv : Val}
    (hpre : GzErrorCorePre prog gEnv m0 os0 m os [st, .int .i32 ev, .null])
    (hstr : ∀ b, os.strerrorBlk = some b → (m0.blocks b).isNone = true ∧ b ≠ os.errnoBlk ∧
      ∃ sblk, m.blocks b = some sblk ∧ sblk.kind = .global)
    (hp : StrerrorPost m os sargs rv m' os') :
    GzErrorCorePre prog gEnv m0 os0 m' os' [st, .int .i32 ev, rv] := by
  have hkeep := fun {b} {blk} => strerrorPost_heap_keep (b := b) (blk := blk) (fun b hb => (hstr b hb).2.2) hp
  have hlib' := LibGlobalsOk.of_strerrorPost hpre.1 (fun b hb => ⟨(hstr b hb).1, (hstr b hb).2.1⟩) hp
  obtain ⟨hcs, hfresh_rv⟩ := strerrorPost_ret hp
  have hos_e : os'.errnoBlk = os.errnoBlk := by
    obtain ⟨_, _, _, _, _, hos, _⟩ := hp; rw [hos]
  rcases hpre with ⟨hlib, st0, ev0, ma0, gzBid, pathBid, msgBid?, hargs, hst, ⟨gblk, hgb, hgk, hgp, hgs, hga⟩,
    hfr, hpf, ⟨pblk, hpb, hpk, hpp, plen, hpl⟩, ⟨curErr, hce, hmsg⟩, hne1, hne2, _, hdisj0⟩
  cases hargs
  have hg' := hkeep hgb hgk
  have hp' := hkeep hpb hpk
  refine ⟨hlib', st, ev, rv, gzBid, pathBid, msgBid?, rfl, hst, ⟨gblk, hg'.trans hgb, hgk, hgp, hgs, hga⟩, hfr,
    by subst hst; rwa [readField?_congr_block prog.tags hg'], ⟨pblk, hp'.trans hpb, hpk, hpp, plen,
      by rwa [strlenAt_of_blocks_eq hp']⟩, ⟨curErr, by subst hst; rwa [readIntField?_congr_block prog.tags hg'], ?_⟩,
    hne1, hne2, Or.inr hcs, fun b hb hbad => ?_⟩
  · subst hst
    cases msgBid? with
    | none =>
      dsimp only at hmsg ⊢
      rw [readField?_congr_block prog.tags hg']; exact hmsg
    | some mb =>
      dsimp only at hmsg ⊢
      obtain ⟨h1, h2, mblk, hmb, hmk, hmp, ml, hml⟩ := hmsg
      have hm' := hkeep hmb hmk
      exact ⟨h1, by rwa [readField?_congr_block prog.tags hg'], mblk, hm'.trans hmb, hmk, hmp, ml,
        by rwa [strlenAt_of_blocks_eq hm']⟩
  · have hn := hfresh_rv b hb
    rcases hbad with rfl | rfl | hmb | rfl
    · rw [hgb] at hn; cases hn
    · rw [hpb] at hn; cases hn
    · cases msgBid? with
      | none => cases hmb
      | some mb =>
        cases hmb; obtain ⟨_, _, mblk, hmb', _⟩ := hmsg; rw [hmb'] at hn; cases hn
    · obtain ⟨eblk, he, _⟩ := hlib.2.2.errnoValid; rw [hos_e, he] at hn; cases hn

/-- `OsStrerrorValid` after a `strerror` call: the new block is a fresh read-only global, hence
outside any set of blocks that were live before the call. -/
theorem OsStrerrorValid.of_strerrorPost {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {args : List Val} {rv : Val} {disj : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hdisj : ∀ b, disj b → (m.blocks b).isSome = true)
    (hp : StrerrorPost m os args rv m' os') :
    OsStrerrorValid m0 m' os' disj := by
  obtain ⟨_, bid, blk, _, _, hos, _, _, hnone, hsome, _, _, hperm, hkind, _, _, _, _, _⟩ := hp
  subst hos
  intro b hb
  cases hb
  obtain ⟨eblk, he, _⟩ := hlib.2.2.errnoValid
  refine ⟨fun hd => (by have := hdisj _ hd; rw [hnone] at this; cases this), ?_,
    fun heq => (by rw [heq, he] at hnone; cases hnone), blk, hsome, hkind, hperm⟩
  cases h0 : m0.blocks bid with
  | none => rfl
  | some b0 =>
    exfalso
    have hne : bid ≠ os0.errnoBlk := fun heq => by
      rw [heq, ← hlib.2.2.errnoBlkEq, he] at hnone; cases hnone
    have := hlib.2.2.roGlobals bid (by simp [h0]) hne
    rw [this, h0] at hnone; cases hnone

/-! ## 4. `read` footprint and the `gz_load` callee environment -/

/-- The footprint of a libc `read` into `[off, off + cnt)` of a live non-`errno` block `b`, as an
`OSLocalEffect` (the `errno` block only keeps its metadata). -/
theorem _root_.VCGen.OSLocalEffect.of_readPost {m m' : Mem} {os os' : OSState}
    {fd : BitVec 32} {b : BlockId} {off : Int64} {cnt : BitVec 64} {rv : Val}
    (hp : ReadPost m os [.int .i32 fd, .ptr b off, .int .u64 cnt] rv m' os')
    (hbe : b ≠ os.errnoBlk) (hbuf : ∃ blk, m.blocks b = some blk)
    (herr : ∃ eblk, m.blocks os.errnoBlk = some eblk) :
    OSLocalEffect m m' os os' [(b, off.toInt.toNat, off.toInt.toNat + cnt.toNat)]
      (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hbud := hp.readBudget_isSome
  obtain ⟨hle, hose, hoss, fd1, b1, off1, cnt1, hargs, hother, herrw, _, hres⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨_, ⟨rfl, rfl⟩, hcnt1⟩ := hargs
  have hcnt2 : cnt = cnt1 := by cases hcnt1; rfl
  subst hcnt2
  obtain ⟨blk0, hb0⟩ := hbuf
  obtain ⟨eblk0, he0⟩ := herr
  -- the buffer block after the call
  have hbuf2 : ∃ blk2, m'.blocks b = some blk2 ∧ BlockMetaEq blk0 blk2 ∧
      ∀ i, ¬ (off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + cnt.toNat) → blk2.bytes i = blk0.bytes i := by
    rcases hres with ⟨_, _, hkeep⟩ | ⟨k, bs, hk, hlen, _, _, _, hwr⟩
    · exact ⟨blk0, hkeep hbe blk0 hb0, BlockMetaEq.refl _, fun _ _ => rfl⟩
    · obtain ⟨blk2, hb, hmeta, hbytes⟩ := hwr hbe blk0 hb0
      refine ⟨blk2, hb, hmeta, fun i hi => ?_⟩
      rw [hbytes i, ite_eq_right_iff.mpr (fun h => absurd h ?_)]
      intro ⟨h1, h2⟩; apply hi; refine ⟨h1, ?_⟩
      simp only [List.length_map, hlen] at h2; omega
  have herr2 : ∃ eblk2, m'.blocks os.errnoBlk = some eblk2 ∧ BlockMetaEq eblk0 eblk2 ∧
      (BytesConcrete eblk0 4 → ¬ TouchesBlock [(b, off.toInt.toNat, off.toInt.toNat + cnt.toNat)] os.errnoBlk →
        ¬ (fun _ => False) os.errnoBlk → BytesConcrete eblk2 4) := by
    obtain ⟨eblk2, e, he2, hmeta, hby⟩ := herrw eblk0 he0
    exact ⟨eblk2, he2, hmeta, fun _ _ _ i hi => by rw [hby i hi]; exact GzlibCore.encodeInt_i32_getD_byte _ hi⟩
  have hsame : ∀ x, x ≠ b → x ≠ os.errnoBlk → m'.blocks x = m.blocks x := hother
  have htouch : ∀ x, TouchesBlock [(b, off.toInt.toNat, off.toInt.toNat + cnt.toNat)] x ↔ x = b := fun x =>
    ⟨fun ⟨r, hr, hrx⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact hrx.symm,
     fun hx => ⟨_, List.mem_singleton.mpr rfl, hx.symm⟩⟩
  refine ⟨hle, hose, fun h => hbud h, Or.inl hoss, fun x hx hnt _ _ hxe _ => ?_,
    fun x blk hx hxe htm _ _ => ?_, fun eblk he _ _ => ?_, fun _ hf => absurd hf id,
    fun x blk hx hx2 => ?_, fun x blk hx hx2 => ?_⟩
  · exact hsame x (fun heq => hnt ((htouch x).mpr heq)) hxe
  · have hxb : x = b := by
      rcases htm with htm | hf
      · exact (htouch x).mp htm
      · exact absurd hf id
    subst hxb; rw [hb0] at hx; cases hx
    obtain ⟨blk2, hb, hmeta, hbytes⟩ := hbuf2
    exact ⟨blk2, hb, hmeta, fun _ i hi => hbytes i fun ⟨h1, h2⟩ =>
      hi ⟨_, List.mem_singleton.mpr rfl, rfl, h1, h2⟩⟩
  · rw [he0] at he; cases he; exact herr2
  · exfalso
    by_cases hxb : x = b
    · subst hxb; obtain ⟨_, hb, _⟩ := hbuf2; rw [hb] at hx2; cases hx2
    · by_cases hxe : x = os.errnoBlk
      · subst hxe; obtain ⟨_, he2, _⟩ := herr2; rw [he2] at hx2; cases hx2
      · rw [hsame x hxb hxe, hx] at hx2; cases hx2
  · exfalso
    by_cases hxb : x = b
    · subst hxb; rw [hb0] at hx; cases hx
    · by_cases hxe : x = os.errnoBlk
      · subst hxe; rw [he0] at hx; cases hx
      · rw [hsame x hxb hxe, hx] at hx2; cases hx2

/-- Callee environment for `gz_load`: `read` (conditionally terminating), `strerror`, and
`gz_error` (`gz_errorCoreSpec`, promoted to `CallSafeSpec`). -/
noncomputable def gzLoadSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "read" => some (readSafeSpec h.prog_fns_read fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "strerror" => some (strerrorSpec h.prog_fns_strerror
      fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toSafeSpec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec.toSafeSpec
  | _ => none

theorem gzLoadSpecs_read {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ∃ c, (gzLoadSpecs h userExt).toContracts "read" = some c ∧ c.sym = "read" ∧ c.retTy = .int .i64 ∧
      c.paramTys = [.int .i32, .ptr .void, .int .u64] ∧ c.variadic = false ∧ c.pre = ReadPre ∧ c.post = ReadPost :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem gzLoadSpecs_strerror {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ∃ c, (gzLoadSpecs h userExt).toContracts "strerror" = some c ∧ c.sym = "strerror" ∧
      c.retTy = .ptr (.int .i8) ∧ c.paramTys = [.int .i32] ∧ c.variadic = false ∧
      c.pre = StrerrorPre ∧ c.post = StrerrorPost :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem gzLoadSpecs_gz_error {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (gzLoadSpecs h userExt).toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract := rfl

/-- `ErrnoReadable` after a libc `read` (success or failure: a failing `read` stores a concrete
`int` into `errno`). -/
theorem ErrnoReadable.of_readPost {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (h : ErrnoReadable m os) (hp : ReadPost m os args rv m' os') : ErrnoReadable m' os' := by
  obtain ⟨eblk, heb, _⟩ := h
  obtain ⟨_, hose, _, _, _, _, _, _, _, herrw, _⟩ := hp
  obtain ⟨eblk', e, heb', _, hby⟩ := herrw eblk heb
  refine ⟨eblk', by rw [hose]; exact heb', fun i hi => ?_⟩
  rw [hby i hi]; exact GzlibCore.encodeInt_i32_getD_byte _ hi

end Zlib.Proof
