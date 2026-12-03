import Libpsl.Proof.Psl.Sep.LoaderAdequacy
import Libpsl.Proof.Psl.Sep.QueryErrno
import Libpsl.Proof.Psl.Sep.BlockSimStep
import Libpsl.Proof.Psl.Sep.CallFrameLift

/-!
# Unconditional Loader & `psl_latest` Safety with Owned `ErrnoSlot` (`Libpsl.Proof.Psl.Sep.LoaderErrno`)

Eliminates `hfnameNe` and `hgl_e` from `psl_load_fp`, `psl_load_file`, and `psl_latest` under
`RuntimeContracts` + `ErrnoGlobal4 view.errnoBlock m`, proving BOTH unconditional `ApiCallSafeAt`
and `ErrnoGlobal4 view.errnoBlock m'` preservation for all 3 loader APIs:
1. Masks `eBlk` via `maskMem` / `maskExt` and lifts all 19 external `FnValid`s from
   `LoaderAdequacy.loadFp_ext_valids` in one generic lemma (`ext_fnValid_maskExt`).
2. Composes `psl_load_fp` via `LoaderAdequacy.psl_load_fp_fnValid_of_exts` (zero duplication of
   `LoaderFp`/`LoaderSort`/`LoaderVector`/`LoaderEntry`), transports safety and `ErrnoStateBlk`
   back to the real memory via `BlockSimStep.star_sim_id`, and lifts into `FnValid` with owned
   `ErrnoSlot eBlk eblk0` via `CallFrameLift.safeN_callFrame_of_top_safe`.
3. Proves `ErrnoSlot`-carrying specs for `fopen`, `fclose`, `stat`, `psl_load_file`, `insert_file`,
   and `psl_latest`, discharging `hfnameNe` even when `fname` aliases `view.errnoBlock`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.Psl Libpsl.External
open Libpsl.PslSafety
open scoped SepLogic.Stepper

set_option maxHeartbeats 2500000

/-! ## 1. `ErrnoStateInv`, `maskMem`, `maskExt`, and `RuntimeContracts` Invariance -/

/-- Runtime invariant on the real state: `os.errnoBlk = eBlk` and `m.blocks eBlk` holds a block
satisfying `ErrnoStateBlk eblk0`. -/
def ErrnoStateInv (eBlk : BlockId) (eblk0 : Block) (m : Mem) (os : OSState) : Prop :=
  os.errnoBlk = eBlk ∧ ∃ eblk, m.blocks eBlk = some eblk ∧ ErrnoStateBlk eblk0 eblk

theorem ErrnoStateInv.globalAt {eBlk : BlockId} {eblk0 : Block} {m : Mem} {os : OSState}
    (h : ErrnoStateInv eBlk eblk0 m os) : GlobalAt eBlk m := by
  obtain ⟨_, eblk, hmb, hest⟩ := h
  exact ⟨eblk, hmb, hest.1⟩

theorem ErrnoStateInv.errnoGlobal4 {eBlk : BlockId} {eblk0 : Block} {m : Mem} {os : OSState}
    (h : ErrnoStateInv eBlk eblk0 m os) : ErrnoGlobal4 eBlk m := by
  obtain ⟨_, eblk, hmb, hest⟩ := h
  exact ⟨eblk, hmb, hest.1, hest.2.1, hest.2.2.1⟩

theorem errnoStateInv_frame {eBlk : BlockId} {eblk0 : Block} (m m' : Mem) (os : OSState)
    (h : ∀ r, r = eBlk → m'.blocks r = m.blocks r) (hInv : ErrnoStateInv eBlk eblk0 m os) :
    ErrnoStateInv eBlk eblk0 m' os := by
  obtain ⟨hos, eblk, hmb, hest⟩ := hInv
  exact ⟨hos, eblk, (h eBlk rfl).trans hmb, hest⟩

/-- Mask out `eBlk` from `m`, keeping `nextBlock` unchanged. -/
def maskMem (eBlk : BlockId) (m : Mem) : Mem where
  blocks := fun b => if b = eBlk then none else m.blocks b
  nextBlock := m.nextBlock
  fresh := fun b hb => by
    by_cases h : b = eBlk <;> simp [h, m.fresh b hb]

theorem memHide_maskMem {eBlk : BlockId} {m : Mem} (hlt : eBlk < m.nextBlock) :
    MemHide (· = eBlk) (maskMem eBlk m) m :=
  ⟨rfl, fun b hne => by simp [maskMem, hne], fun r hr => by simp [maskMem, hr],
    fun r hr => hr ▸ hlt⟩

/-- Masked external handler for backward simulation with `hidden := (· = eBlk)`. -/
def maskExt (eBlk : BlockId) (eblk0 : Block) (ext_r : ExtHandler) : ExtHandler :=
  fun sym args ms _ out_s =>
    match out_s with
    | .ok rv ms' os_s' =>
      sym ∈ loaderExtSyms ∧
      ∃ mr mr' os_r,
        MemHide (· = eBlk) ms mr ∧ MemHide (· = eBlk) ms' mr' ∧
        ErrnoStateInv eBlk eblk0 mr os_r ∧ ErrnoStateInv eBlk eblk0 mr' os_s' ∧
        ext_r sym args mr os_r (.ok rv mr' os_s')
    | .ub =>
      sym ∉ loaderExtSyms ∨
      (∃ mr os_r, MemHide (· = eBlk) ms mr ∧ ErrnoStateInv eBlk eblk0 mr os_r ∧
        ext_r sym args mr os_r .ub) ∨
      (∃ mr mr' os_r rv os_r',
        MemHide (· = eBlk) ms mr ∧ ErrnoStateInv eBlk eblk0 mr os_r ∧
        ext_r sym args mr os_r (.ok rv mr' os_r') ∧
        ¬ ErrnoStateInv eBlk eblk0 mr' os_r')

/-- Restrict `ext` to `syms` while asserting `os.errnoBlk = eBlk` on calls (and `.ub` outside `syms`). -/
def restrictExtErrnoOnly (ext : ExtHandler) (syms : List String) (eBlk : BlockId) : ExtHandler :=
  fun sym args m os out =>
    if sym ∈ syms then os.errnoBlk = eBlk ∧ ext sym args m os out
    else out = .ub

theorem maskExt_hExt {eBlk : BlockId} {eblk0 : Block} {ext_r : ExtHandler} :
    ∀ ms mr os_s os_r sym coerced out_r,
      MemHide (· = eBlk) ms mr → ErrnoStateInv eBlk eblk0 mr os_r →
      ext_r sym coerced mr os_r out_r →
      match out_r with
      | .ub => maskExt eBlk eblk0 ext_r sym coerced ms os_s .ub
      | .ok ret mr' os_r' =>
        maskExt eBlk eblk0 ext_r sym coerced ms os_s .ub ∨
        ∃ ms' os_s',
          maskExt eBlk eblk0 ext_r sym coerced ms os_s (.ok ret ms' os_s') ∧
          MemHide (· = eBlk) ms' mr' ∧ ErrnoStateInv eBlk eblk0 mr' os_r' := by
  intro ms mr os_s os_r sym coerced out_r hsim hInv hext
  by_cases hmem : sym ∈ loaderExtSyms
  · cases out_r with
    | ub => exact .inr (.inl ⟨mr, os_r, hsim, hInv, hext⟩)
    | ok ret mr' os_r' =>
      by_cases hInv' : ErrnoStateInv eBlk eblk0 mr' os_r'
      · have hlt' : eBlk < mr'.nextBlock :=
          let ⟨_, _, hmb', _⟩ := hInv'; lt_nextBlock_of_some hmb'
        exact .inr ⟨maskMem eBlk mr', os_r',
          ⟨hmem, mr, mr', os_r, hsim, memHide_maskMem hlt', hInv, hInv', hext⟩,
          memHide_maskMem hlt', hInv'⟩
      · exact .inl (.inr (.inr ⟨mr, mr', os_r, ret, os_r', hsim, hInv, hext, hInv'⟩))
  · cases out_r with
    | ub => exact .inl hmem
    | ok _ _ _ => exact .inl (.inl hmem)

/-- Memory-only invariant on the real state: `m.blocks eBlk` holds a block satisfying
`ErrnoStateBlk eblk0` (independent of `os.errnoBlk`, which `restrictExtErrnoOnly` provides on
every external call). -/
def ErrnoMemInv (eBlk : BlockId) (eblk0 : Block) (m : Mem) (_ : OSState) : Prop :=
  ∃ eblk, m.blocks eBlk = some eblk ∧ ErrnoStateBlk eblk0 eblk

theorem errnoMemInv_frame {eBlk : BlockId} {eblk0 : Block} (m m' : Mem) (os : OSState)
    (h : ∀ r, r = eBlk → m'.blocks r = m.blocks r) (hInv : ErrnoMemInv eBlk eblk0 m os) :
    ErrnoMemInv eBlk eblk0 m' os := by
  obtain ⟨eblk, hmb, hest⟩ := hInv
  exact ⟨eblk, (h eBlk rfl).trans hmb, hest⟩

theorem maskExt_hExt_obs {eBlk : BlockId} {eblk0 : Block} {ext_r : ExtHandler}
    {obs : String} {Q : Val → Mem → OSState → Prop} (hobs : obs ∉ loaderExtSyms) :
    ∀ ms mr os_s os_r sym coerced out_r,
      MemHide (· = eBlk) ms mr → ErrnoMemInv eBlk eblk0 mr os_r →
      withObserver (restrictExtErrnoOnly ext_r loaderExtSyms eBlk) obs Q sym coerced mr os_r out_r →
      match out_r with
      | .ub => maskExt eBlk eblk0 ext_r sym coerced ms os_s .ub
      | .ok ret mr' os_r' =>
        maskExt eBlk eblk0 ext_r sym coerced ms os_s .ub ∨
        ∃ ms' os_s',
          maskExt eBlk eblk0 ext_r sym coerced ms os_s (.ok ret ms' os_s') ∧
          MemHide (· = eBlk) ms' mr' ∧ ErrnoMemInv eBlk eblk0 mr' os_r' := by
  intro ms mr os_s os_r sym coerced out_r hsim hMem hext
  by_cases hEq : sym = obs
  · subst hEq
    cases out_r with
    | ub => exact .inl hobs
    | ok _ _ _ => exact .inl (.inl hobs)
  · rw [withObserver_ne _ _ _ hEq] at hext
    by_cases hmem : sym ∈ loaderExtSyms
    · simp only [restrictExtErrnoOnly, hmem, ↓reduceIte] at hext
      obtain ⟨hos, hext'⟩ := hext
      have hInv : ErrnoStateInv eBlk eblk0 mr os_r := ⟨hos, hMem⟩
      cases out_r with
      | ub => exact .inr (.inl ⟨mr, os_r, hsim, hInv, hext'⟩)
      | ok ret mr' os_r' =>
        by_cases hInv' : ErrnoStateInv eBlk eblk0 mr' os_r'
        · have hlt' : eBlk < mr'.nextBlock :=
            let ⟨_, _, hmb', _⟩ := hInv'; lt_nextBlock_of_some hmb'
          exact .inr ⟨maskMem eBlk mr', os_r',
            ⟨hmem, mr, mr', os_r, hsim, memHide_maskMem hlt', hInv, hInv', hext'⟩,
            memHide_maskMem hlt', hInv'.2⟩
        · exact .inl (.inr (.inr ⟨mr, mr', os_r, ret, os_r', hsim, hInv, hext', hInv'⟩))
    · simp only [restrictExtErrnoOnly, hmem, ↓reduceIte] at hext
      subst hext
      exact .inl hmem

private theorem memchrStep_go_promote_eq (b : BlockId) (off : Int64) (c : UInt8)
    (n : Nat) (blk : Block) (start : Nat) :
    ∀ k i ret, n - i ≤ k → Libc.memchrStep.go b off c n blk start i = some ret →
      promoteVariadicArg ret = ret
  | 0, i, ret, hle, h => by
    unfold Libc.memchrStep.go at h
    split at h
    · omega
    · cases h; rfl
  | k + 1, i, ret, hle, h => by
    unfold Libc.memchrStep.go at h
    split at h
    · split at h
      · split at h
        · cases h; rfl
        · exact memchrStep_go_promote_eq b off c n blk start k (i + 1) ret (by omega) h
      · cases h
    · cases h; rfl

private theorem memchrStep_promote_eq {m : Mem} {b : BlockId} {off : Int64} {c : UInt8}
    {n : Nat} {ret : Val} (h : Libc.memchrStep m b off c n = some ret) :
    promoteVariadicArg ret = ret := by
  unfold Libc.memchrStep at h
  cases hb : m.blocks b with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb] at h
    dsimp only [bind, Option.bind] at h
    by_cases hbd : (decide (0 ≤ off.toInt) && decide (off.toInt.toNat + n ≤ blk.size)) = true
    · simp only [hbd, guard, ↓reduceIte, pure, Pure.pure] at h
      exact memchrStep_go_promote_eq b off c n blk off.toInt.toNat n 0 ret (Nat.le_refl _) h
    · simp only [hbd, Bool.false_eq_true, guard, ↓reduceIte, failure] at h
      cases h

private theorem strstrResult_promote_eq (b : BlockId) (off : Int64) (hay needle : List UInt8) :
    promoteVariadicArg (Strings.strstrResult b off hay needle) =
      Strings.strstrResult b off hay needle := by
  unfold Strings.strstrResult
  cases Strings.findSubsequence hay needle <;> rfl

private theorem alloc_preserves_errnoStateInv {eBlk : BlockId} {eblk0 : Block} {m : Mem}
    {os : OSState} {sz al : Nat} {perm : Perm} {kind : AllocKind} {base : UInt64}
    {init : Nat → MemByte} {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0}
    (hInv : ErrnoStateInv eBlk eblk0 m os) :
    ErrnoStateInv eBlk eblk0 (m.alloc sz al perm kind base init hsz hal hba).2 os := by
  obtain ⟨hos, eblk, hmb, hest⟩ := hInv
  have hne : eBlk ≠ m.nextBlock := Nat.ne_of_lt (lt_nextBlock_of_some hmb)
  exact ⟨hos, eblk, (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne).trans hmb, hest⟩

private theorem free_preserves_errnoStateInv {eBlk : BlockId} {eblk0 : Block} {m m' : Mem}
    {os : OSState} {b : BlockId} (hInv : ErrnoStateInv eBlk eblk0 m os) (hf : m.free b = some m') :
    ErrnoStateInv eBlk eblk0 m' os := by
  obtain ⟨hos, eblk, hmb, hest⟩ := hInv
  exact ⟨hos, eblk, free_preserves_global hmb hest.1 hf, hest⟩

private theorem writeBytes_ne_preserves_errnoStateInv {eBlk : BlockId} {eblk0 : Block}
    {m m' : Mem} {os : OSState} {dst : BlockId} {off : Int64} {bs : List MemByte}
    (hInv : ErrnoStateInv eBlk eblk0 m os) (hne : dst ≠ eBlk)
    (hw : m.writeBytes dst off bs = some m') :
    ErrnoStateInv eBlk eblk0 m' os := by
  obtain ⟨hos, eblk, hmb, hest⟩ := hInv
  exact ⟨hos, eblk, (writeBytes_blocks_ne hw hne.symm).trans hmb, hest⟩

private theorem writeErrno_preserves_errnoStateInv {eBlk : BlockId} {eblk0 : Block}
    {m m' : Mem} {os : OSState} {code : Int32}
    (hInv : ErrnoStateInv eBlk eblk0 m os)
    (hpos : 0 < code.toInt) (hlt : code.toInt < 256)
    (hw : Libc.writeErrno m os code = some m') :
    ErrnoStateInv eBlk eblk0 m' os := by
  obtain ⟨hos, eblk, hmb, hest⟩ := hInv
  obtain ⟨eblk', hmb', hest', _⟩ := hest.writeErrno hos hmb hpos hlt hw
  exact ⟨hos, eblk', hmb', hest'⟩

/-- Every external call in `loaderExtSyms` preserves `ErrnoStateInv eBlk eblk0` (assuming any
destination buffer pointer is distinct from `eBlk`) AND returns a value fixed by
`promoteVariadicArg`. -/
theorem runtime_loaderExt_preserves_errnoStateInv {prog : Prog} {ext : ExtHandler}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId} {eblk0 : Block}
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    {sym : String} (hmem : sym ∈ loaderExtSyms)
    {args : List Val} {m1 m2 : Mem} {o1 o2 : OSState} {rv : Val}
    (hdstNe : ∀ b o, args[0]? = some (.ptr b o) →
      sym ∈ ["memcpy", "strcpy", "fgets", "fread", "qsort"] → b ≠ eBlk)
    (hstatNe : ∀ b o, args[1]? = some (.ptr b o) → sym = "stat" → b ≠ eBlk)
    (hInv : ErrnoStateInv eBlk eblk0 m1 o1)
    (hok : ext sym args m1 o1 (.ok rv m2 o2)) :
    ErrnoStateInv eBlk eblk0 m2 o2 ∧ promoteVariadicArg rv = rv := by
  simp only [loaderExtSyms, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- strlen
    have hl := (hRT.coreLibc.strlen args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "strlen" = fn at hl
    cases hl
    case strlen_ok => exact ⟨hInv, rfl⟩
    case lseek_ok => subst hfn; exact absurd (by assumption : "strlen" = "lseek" ∨ "strlen" = "lseek64") (by decide)
    case printf_zero => subst hfn; exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
    case printf_ok => subst hfn; exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
    all_goals exact absurd hfn (by decide)
  · -- strchr
    have hs : Strings.StringStep "strchr" args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.strchr args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "strchr" = fn at hs
    cases hs
    case strchr hr => exact ⟨hInv, memchrStep_promote_eq hr⟩
    all_goals exact absurd hfn (by decide)
  · -- memcpy
    have hl := (hRT.coreLibc.memcpy args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "memcpy" = fn at hl
    cases hl with
    | memcpy_ok bd _ od _ _ _ _ _ _ _ _ hwr =>
      exact ⟨writeBytes_ne_preserves_errnoStateInv hInv (hdstNe bd od rfl (by decide)) hwr, rfl⟩
    | lseek_ok => subst hfn; exact absurd (by assumption : "memcpy" = "lseek" ∨ "memcpy" = "lseek64") (by decide)
    | printf_zero => subst hfn; exact absurd (by assumption : "memcpy" = "snprintf" ∨ "memcpy" = "vsnprintf") (by decide)
    | printf_ok => subst hfn; exact absurd (by assumption : "memcpy" = "snprintf" ∨ "memcpy" = "vsnprintf") (by decide)
    | _ => exact absurd hfn (by decide)
  · -- memchr
    have hl := (hRT.coreLibc.memchr args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "memchr" = fn at hl
    cases hl
    case memchr_ok hr => exact ⟨hInv, memchrStep_promote_eq hr⟩
    case lseek_ok => subst hfn; exact absurd (by assumption : "memchr" = "lseek" ∨ "memchr" = "lseek64") (by decide)
    case printf_zero => subst hfn; exact absurd (by assumption : "memchr" = "snprintf" ∨ "memchr" = "vsnprintf") (by decide)
    case printf_ok => subst hfn; exact absurd (by assumption : "memchr" = "snprintf" ∨ "memchr" = "vsnprintf") (by decide)
    all_goals exact absurd hfn (by decide)
  · -- free
    have hl := (hRT.coreLibc.free args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "free" = fn at hl
    cases hl
    case free_null => exact ⟨hInv, rfl⟩
    case free_ok hfr => exact ⟨free_preserves_errnoStateInv hInv hfr, rfl⟩
    case lseek_ok => subst hfn; exact absurd (by assumption : "free" = "lseek" ∨ "free" = "lseek64") (by decide)
    case printf_zero => subst hfn; exact absurd (by assumption : "free" = "snprintf" ∨ "free" = "vsnprintf") (by decide)
    case printf_ok => subst hfn; exact absurd (by assumption : "free" = "snprintf" ∨ "free" = "vsnprintf") (by decide)
    all_goals exact absurd hfn (by decide)
  · -- malloc
    obtain ⟨hosEq, hc⟩ := (hRT.coreLibc.malloc args m1 o1 (.ok rv m2 o2)).mp hok
    subst o2
    rcases hc with ⟨rfl, rfl | ⟨hwr, _⟩⟩ | ⟨b, off, rfl, hlib⟩
    · exact ⟨hInv, rfl⟩
    · exact ⟨writeErrno_preserves_errnoStateInv hInv (by decide) (by decide) hwr, rfl⟩
    · generalize hfn : "malloc" = fn at hlib
      generalize hrv : Val.ptr b off = rv' at hlib
      have hlib' : ∃ osB, Libc.ExtOk fn args m1 o1 rv' m2 osB := ⟨o1, hlib⟩
      obtain ⟨osB, hlib2⟩ := hlib'
      cases hlib2
      case malloc_null => cases hrv
      case malloc_ok halloc =>
        have hm2 := (congrArg Prod.snd halloc).symm; subst hm2
        exact ⟨alloc_preserves_errnoStateInv hInv, rfl⟩
      case lseek_ok => subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
      case printf_zero => subst hfn; exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
      case printf_ok => subst hfn; exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
      all_goals exact absurd hfn (by decide)
  · -- strcpy
    have hs : Strings.StrcpyStep args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.strcpy args m1 o1 (.ok rv m2 o2)).mp hok
    cases hs with
    | copy bd _ od _ _ _ _ _ _ _ _ hwr _ =>
      exact ⟨writeBytes_ne_preserves_errnoStateInv hInv (hdstNe bd od rfl (by decide)) hwr, rfl⟩
  · -- strcmp
    have hs : Strings.StringStep "strcmp" args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.strcmp args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "strcmp" = fn at hs
    cases hs
    case strcmp => exact ⟨hInv, rfl⟩
    all_goals exact absurd hfn (by decide)
  · -- strncmp
    have hs : Strings.StringStep "strncmp" args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.strncmp args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "strncmp" = fn at hs
    cases hs
    case strncmp => exact ⟨hInv, rfl⟩
    all_goals exact absurd hfn (by decide)
  · -- calloc
    obtain ⟨hosEq, hc⟩ := (hRT.coreLibc.calloc args m1 o1 (.ok rv m2 o2)).mp hok
    subst o2
    rcases hc with ⟨rfl, rfl | ⟨hwr, _⟩⟩ | ⟨b, off, rfl, hlib⟩
    · exact ⟨hInv, rfl⟩
    · exact ⟨writeErrno_preserves_errnoStateInv hInv (by decide) (by decide) hwr, rfl⟩
    · generalize hfn : "calloc" = fn at hlib
      generalize hrv : Val.ptr b off = rv' at hlib
      have hlib' : ∃ osB, Libc.ExtOk fn args m1 o1 rv' m2 osB := ⟨o1, hlib⟩
      obtain ⟨osB, hlib2⟩ := hlib'
      cases hlib2
      case calloc_null => cases hrv
      case calloc_ok halloc =>
        have hm2 := (congrArg Prod.snd halloc).symm; subst hm2
        exact ⟨alloc_preserves_errnoStateInv hInv, rfl⟩
      case lseek_ok => subst hfn; exact absurd (by assumption : "calloc" = "lseek" ∨ "calloc" = "lseek64") (by decide)
      case printf_zero => subst hfn; exact absurd (by assumption : "calloc" = "snprintf" ∨ "calloc" = "vsnprintf") (by decide)
      case printf_ok => subst hfn; exact absurd (by assumption : "calloc" = "snprintf" ∨ "calloc" = "vsnprintf") (by decide)
      all_goals exact absurd hfn (by decide)
  · -- realloc
    obtain ⟨hosEq, hc⟩ := (hRT.realloc.realloc args m1 o1 (.ok rv m2 o2)).mp hok
    subst o2
    have hROk : ∀ {rv0 mA mB}, ReallocOk args mA rv0 mB →
        ErrnoStateInv eBlk eblk0 mA o1 → ErrnoStateInv eBlk eblk0 mB o1 := by
      intro rv0 mA mB hr hI
      cases hr with
      | nullFailure | failure => exact hI
      | nullSuccess _ _ _ _ _ _ _ halloc =>
        have hm := (congrArg Prod.snd halloc).symm; subst hm; exact alloc_preserves_errnoStateInv hI
      | zeroSize _ _ _ _ _ _ hfr => exact free_preserves_errnoStateInv hI hfr
      | resize _ _ _ _ _ _ _ _ _ _ _ _ _ hfr halloc =>
        have hm1 := (congrArg Prod.snd halloc).symm; subst hm1
        exact alloc_preserves_errnoStateInv (free_preserves_errnoStateInv hI hfr)
    rcases hc with ⟨h1 | ⟨_, _, hr, hwr, _⟩, rfl⟩ | ⟨_, _, rfl, hr⟩
    · exact ⟨hROk h1 hInv, rfl⟩
    · exact ⟨writeErrno_preserves_errnoStateInv (hROk hr hInv) (by decide) (by decide) hwr, rfl⟩
    · exact ⟨hROk hr hInv, rfl⟩
  · -- strstr
    have hs : Strings.StringStep "strstr" args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.strstr args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "strstr" = fn at hs
    cases hs
    case strstr bh _ oh _ hay needle _ _ => exact ⟨hInv, strstrResult_promote_eq bh oh hay needle⟩
    all_goals exact absurd hfn (by decide)
  · -- atoi
    have hs : Strings.StringStep "atoi" args m1 o1 rv m2 o2 := by
      simpa [Strings.StringOutcome] using (hRT.strings.atoi args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "atoi" = fn at hs
    cases hs
    case atoi => exact ⟨hInv, rfl⟩
    case atoi_range herr _ =>
      exact ⟨writeErrno_preserves_errnoStateInv hInv (by decide) (by decide) herr, rfl⟩
    all_goals exact absurd hfn (by decide)
  · -- qsort
    obtain ⟨_, ⟨a', _, _, _, hArgs, rfl, rfl, _, _, _, _, _, hFrame⟩, _⟩ :=
      (hRT.sort.qsort args m1 o1 (.ok rv m2 o2)).mp hok
    obtain ⟨hOther, _⟩ := hFrame
    have hne : a'.block ≠ eBlk := hdstNe a'.block (Int64.ofNat a'.offset) (by rw [hArgs]; rfl) (by decide)
    obtain ⟨hos, eblk, hmb, hest⟩ := hInv
    exact ⟨⟨hos, eblk, (hOther eBlk hne.symm).trans hmb, hest⟩, rfl⟩
  · -- fopen
    have hs := (hRT.stdio.fopen args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "fopen" = fn at hs
    cases hs with
    | fopen_fail _ _ _ _ _ _ _ herr =>
      rcases herr with rfl | ⟨e, hpos, hlt, hwr⟩
      · exact ⟨hInv, rfl⟩
      · exact ⟨writeErrno_preserves_errnoStateInv hInv hpos hlt hwr, rfl⟩
    | fopen_ok _ _ _ _ _ _ _ _ halloc _ =>
      have hm := (congrArg Prod.snd halloc).symm; subst hm
      exact ⟨alloc_preserves_errnoStateInv hInv, rfl⟩
    | _ => exact absurd hfn (by decide)
  · -- fclose
    have hs := (hRT.stdio.fclose args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "fclose" = fn at hs
    cases hs with
    | fclose_ok _ _ _ _ _ hfr _ => exact ⟨free_preserves_errnoStateInv hInv hfr, rfl⟩
    | fclose_error _ _ _ _ _ e he _ hfr _ hwr =>
      exact ⟨writeErrno_preserves_errnoStateInv (free_preserves_errnoStateInv hInv hfr) he.1 he.2 hwr, rfl⟩
    | _ => exact absurd hfn (by decide)
  · -- feof
    have hs := (hRT.stdio.feof args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "feof" = fn at hs
    cases hs with
    | feof_ok => exact ⟨hInv, rfl⟩
    | _ => exact absurd hfn (by decide)
  · -- fgets
    have hs := (hRT.stdio.fgets args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "fgets" = fn at hs
    cases hs with
    | fgets_error _ _ _ fb fo _ _ _ _ _ e he _ _ _ _ _ _ _ hwr herr _ hbud =>
      have h1 := writeBytes_ne_preserves_errnoStateInv hInv (hdstNe fb fo rfl (by decide)) hwr
      have h2 := writeErrno_preserves_errnoStateInv h1 he.1 he.2 herr
      exact ⟨⟨hbud.1.trans h2.1, h2.2⟩, rfl⟩
    | fgets_eof => exact ⟨hInv, rfl⟩
    | fgets_ok _ _ fb fo _ _ _ _ _ _ _ _ _ hwr _ hbud =>
      have h1 := writeBytes_ne_preserves_errnoStateInv hInv (hdstNe fb fo rfl (by decide)) hwr
      exact ⟨⟨hbud.1.trans h1.1, h1.2⟩, rfl⟩
    | _ => exact absurd hfn (by decide)
  · -- fread
    have hs := (hRT.stdio.fread args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "fread" = fn at hs
    cases hs with
    | fread _ _ _ _ buf _ _ _ _ _ _ _ _ _ _ _ _ _ hwr _ hbud =>
      rcases hwr with ⟨_, _, rfl⟩ | ⟨b, off, rfl, hwb⟩
      · exact ⟨⟨hbud.1.trans hInv.1, hInv.2⟩, rfl⟩
      · have h1 := writeBytes_ne_preserves_errnoStateInv hInv (hdstNe b off rfl (by decide)) hwb
        exact ⟨⟨hbud.1.trans h1.1, h1.2⟩, rfl⟩
    | fread_eof => exact ⟨hInv, rfl⟩
    | fread_error _ _ _ _ _ _ _ e he _ _ herr _ =>
      exact ⟨writeErrno_preserves_errnoStateInv hInv he.1 he.2 herr, rfl⟩
    | _ => exact absurd hfn (by decide)
  · -- stat
    have hs := (hRT.stdio.stat args m1 o1 (.ok rv m2 o2)).mp hok
    generalize hfn : "stat" = fn at hs
    cases hs with
    | stat_error _ sb so _ _ _ _ e he _ _ _ _ hwr herr =>
      have h1 := writeBytes_ne_preserves_errnoStateInv hInv (hstatNe sb so rfl rfl) hwr
      exact ⟨writeErrno_preserves_errnoStateInv h1 he.1 he.2 herr, rfl⟩
    | stat_error_unchanged _ _ _ _ _ _ _ _ herr =>
      rcases herr with rfl | ⟨e, hpos, hlt, hwr⟩
      · exact ⟨hInv, rfl⟩
      · exact ⟨writeErrno_preserves_errnoStateInv hInv hpos hlt hwr, rfl⟩
    | stat_ok _ sb so _ _ _ _ _ _ _ _ hwr =>
      exact ⟨writeBytes_ne_preserves_errnoStateInv hInv (hstatNe sb so rfl rfl) hwr, rfl⟩
    | _ => exact absurd hfn (by decide)

/-! ## 2. Generic External `FnValid` Lift to `maskExt` & `psl_load_fp` with `ErrnoSlot` -/

private def mkExtCallState (sym : String) (fnTy : CTy) (argVals : List (Val × CTy))
    (fs : List ExprFrame) (m : Mem) (os : OSState) : RunState :=
  match argVals.reverse with
  | [] => .running (.expr (.ret (.rval (.fnPtr sym) fnTy) (.callFnF [] :: fs)) .discard []) [] [] m os (.stop .void)
  | (vLast, tyLast) :: revInit =>
    .running (.expr (.ret (.rval vLast tyLast) (.callArgF sym fnTy revInit.reverse [] :: fs)) .discard []) [] [] m os (.stop .void)

private theorem stepDet_mkExtCallState (prog : Prog) (cfg : PointerConfig)
    (sym : String) (fnTy : CTy) (argVals : List (Val × CTy))
    (fs : List ExprFrame) (m : Mem) (os : OSState) :
    stepDet prog cfg (mkExtCallState sym fnTy argVals fs m os) =
      some (.callFn sym fnTy argVals fs .discard [] [] m os (.stop .void)) := by
  unfold mkExtCallState
  cases hrev : argVals.reverse with
  | nil =>
    have hnil : argVals = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil; rfl
  | cons hd tl =>
    rcases hd with ⟨vLast, tyLast⟩
    have hargs : tl.reverse ++ [(vLast, tyLast)] = argVals := by
      have h1 := congrArg List.reverse hrev
      rw [List.reverse_reverse, List.reverse_cons] at h1
      exact h1.symm
    rw [stepDet_callArg_last, hargs]

private theorem exists_fresh_sym' (xs : List String) : ∃ s, s ∉ xs := by
  let maxLen : Nat := xs.foldl (fun acc s => max acc s.length) 0
  have hle : ∀ s ∈ xs, s.length ≤ maxLen := by
    have go : ∀ (l : List String) (acc : Nat),
        acc ≤ l.foldl (fun a s => max a s.length) acc ∧
        ∀ s ∈ l, s.length ≤ l.foldl (fun a s => max a s.length) acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons hd tl ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc hd.length)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | ht
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 s ht
    exact (go xs 0).2
  refine ⟨String.ofList (List.replicate (maxLen + 1) 'x'), fun hmem => ?_⟩
  have h1 := hle _ hmem
  have h2 : (String.ofList (List.replicate (maxLen + 1) 'x')).length = maxLen + 1 := by simp
  omega

private theorem holds_memHide_fwd {eBlk : BlockId} {ms mr : Mem} {h F : PMem}
    (hsim : MemHide (· = eBlk) ms mr) (hH : Holds ms h F) :
    Holds mr h F ∧ F eBlk = none ∧ h eBlk = none := by
  have hhNone : h eBlk = none := by
    cases hb : h eBlk with
    | none => rfl
    | some blk =>
      have := hH.2 eBlk blk (.inl hb)
      rw [hsim.hidden_none eBlk rfl] at this; cases this
  have hFNone : F eBlk = none := by
    cases hb : F eBlk with
    | none => rfl
    | some blk =>
      have := hH.2 eBlk blk (.inr hb)
      rw [hsim.hidden_none eBlk rfl] at this; cases this
  refine ⟨⟨hH.1, fun x bx hx => ?_⟩, hFNone, hhNone⟩
  have hne : x ≠ eBlk := by
    intro heq; subst x
    rcases hx with h1 | h2
    · rw [hhNone] at h1; cases h1
    · rw [hFNone] at h2; cases h2
  rw [hsim.nonhidden x hne]
  exact hH.2 x bx hx

private theorem holds_memHide_rev {eBlk : BlockId} {ms mr : Mem} {h F : PMem}
    (hsim : MemHide (· = eBlk) ms mr) (hH : Holds mr h F)
    (hhNone : h eBlk = none) (hFNone : F eBlk = none) :
    Holds ms h F := by
  refine ⟨hH.1, fun x bx hx => ?_⟩
  have hne : x ≠ eBlk := by
    intro heq; subst x
    rcases hx with h1 | h2
    · rw [hhNone] at h1; cases h1
    · rw [hFNone] at h2; cases h2
  rw [← hsim.nonhidden x hne]
  exact hH.2 x bx hx

private theorem map_argVals_id' (xs : List (Val × CTy)) :
    xs.map (fun (v, ty) => (mapVal .id v, ty)) = xs := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨v, ty⟩
    change (mapVal .id v, ty) :: tl.map (fun (v, ty) => (mapVal .id v, ty)) = (v, ty) :: tl
    rw [mapVal_id, ih]

private theorem map_val_id' (xs : List Val) : xs.map (mapVal .id) = xs := by
  induction xs with
  | nil => rfl
  | cons v tl ih => simp only [List.map_cons, mapVal_id, ih]

/-- Generic 1-step lifting lemma: lifts any external `FnValid` from
`withObserver (restrictExtErrnoGlobal ext_r loaderExtSyms eBlk) obs Q` to
`withObserver (maskExt eBlk eblk0 ext_r) obsW QW`. -/
theorem ext_fnValid_maskExt {prog : Prog} {ext_r : ExtHandler} {isOpen : Stdio.OpenStream}
    {G : PMem} {eBlk : BlockId} {eblk0 : Block} {sym obsW : String}
    {QW : Val → Mem → OSState → Prop} {S : FnSpec} {reserved : List String}
    (hRT : RuntimeContracts prog strictPointerConfig ext_r isOpen)
    (hmem : sym ∈ loaderExtSyms) (hobsW : obsW ∉ loaderExtSyms)
    (hnfn : prog.fns sym = none)
    (hundef : ∀ obs, obs ∉ reserved → prog.fns obs = none)
    (hresExt : ∀ s ∈ loaderExtSyms, s ∈ reserved)
    (hFv : ∀ obs Q, obs ∉ reserved →
      FnValid prog strictPointerConfig
        (withObserver (restrictExtErrnoGlobal ext_r loaderExtSyms eBlk) obs Q) G 2 sym S)
    (hdstNe : ∀ g args h F ms, S.pre g args h → S.ro g args F → Holds ms h F →
      ms.blocks eBlk = none →
      ∀ b o, args[0]? = some (.ptr b o) →
        sym ∈ ["memcpy", "strcpy", "fgets", "fread", "qsort"] → b ≠ eBlk)
    (hstatNe : ∀ g args h F ms, S.pre g args h → S.ro g args F → Holds ms h F →
      ms.blocks eBlk = none →
      ∀ b o, args[1]? = some (.ptr b o) → sym = "stat" → b ≠ eBlk)
    (hPostProm : ∀ g args rv0 rv h', promoteVariadicArg rv0 = rv → S.post g args rv0 h' → S.post g args rv h')
    (hPostNoEBlk : ∀ g args h F (ms _mr mr' : Mem) rv h',
      Holds ms h F → ms.blocks eBlk = none → S.pre g args h → S.post g args rv h' →
      Holds mr' h' F → GlobalAt eBlk mr' → h' eBlk = none)
    (n : Nat) :
    FnValid prog strictPointerConfig (withObserver (maskExt eBlk eblk0 ext_r) obsW QW) G n sym S := by
  intro j _ s fnTy argVals fs ctx env blks ms os_s k args g h F hd hsig hco hpre hro hH hG hk
  have hneObsW : sym ≠ obsW := fun hEq => hobsW (hEq ▸ hmem)
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · -- No UB under `maskExt`
    intro hubW
    rw [withObserver_ne _ _ _ hneObsW] at hubW
    rcases hubW with hnotmem | ⟨mr, os_r, hsim, hInv, hub_r⟩ | ⟨mr, mr', os_r, rv, os_r', hsim, hInv, hok_r, hnotInv'⟩
    · exact hnotmem hmem
    · obtain ⟨hH_r, _, _⟩ := holds_memHide_fwd hsim hH
      have hco_r : coerceCallArgs mr S.paramTys S.variadic argVals = some args := by
        have := hsim.toMemSim.coerceCallArgs hco
        simpa [map_argVals_id', map_val_id'] using this
      obtain ⟨obs, hobs⟩ := exists_fresh_sym' reserved
      have hneObs : sym ≠ obs := fun hEq => hobs (hEq ▸ hresExt sym hmem)
      let extObs1 := withObserver (restrictExtErrnoGlobal ext_r loaderExtSyms eBlk) obs (fun _ _ _ => True)
      have hsafe1 : SafeN prog strictPointerConfig extObs1 1
          (mkExtCallState sym fnTy argVals [] mr os_r) :=
        hFv obs (fun _ _ _ => True) hobs 1 (by decide)
          (mkExtCallState sym fnTy argVals [] mr os_r) fnTy argVals [] .discard [] [] mr os_r (.stop .void)
          args g h F (stepDet_mkExtCallState prog strictPointerConfig sym fnTy argVals [] mr os_r)
          hsig hco_r hpre hro hH_r hG (fun rv1 m1 os1 _ _ _ =>
            SafeN.of_det (s' := .running (.stmt .nop) [] [] m1 os1 (.stop .void)) (by cases rv1 <;> rfl)
              (SafeN.of_det (s' := .returned .void (m1.freeStack []) os1) rfl SafeN.returned))
      have hExtObsUb : extObs1 sym args mr os_r .ub := by
        dsimp only [extObs1]
        rw [withObserver_ne _ _ _ hneObs]
        simpa [restrictExtErrnoGlobal, hmem] using ⟨hInv.1, hInv.globalAt, hub_r⟩
      have hstepUb : Step prog strictPointerConfig extObs1
          (mkExtCallState sym fnTy argVals [] mr os_r) .ub :=
        Step.call_ext (stepDet_mkExtCallState prog strictPointerConfig sym fnTy argVals [] mr os_r)
          hnfn hsig hco_r hExtObsUb
      exact absurd rfl (hsafe1.2 .ub hstepUb)
    · have hInv' := (runtime_loaderExt_preserves_errnoStateInv hRT hmem
        (hdstNe g args h F ms hpre hro hH (hsim.hidden_none eBlk rfl))
        (hstatNe g args h F ms hpre hro hH (hsim.hidden_none eBlk rfl))
        hInv hok_r).1
      exact hnotInv' hInv'
  · -- `.ok` step under `maskExt`
    intro rv ms' os_s' hokW
    rw [withObserver_ne _ _ _ hneObsW] at hokW
    obtain ⟨_, mr, mr', os_r, hsim, hsim', hInv, hInv', hok_r⟩ := hokW
    obtain ⟨hH_r, hFNone, _⟩ := holds_memHide_fwd hsim hH
    have hco_r : coerceCallArgs mr S.paramTys S.variadic argVals = some args := by
      have := hsim.toMemSim.coerceCallArgs hco
      simpa [map_argVals_id', map_val_id'] using this
    have hrvProm : promoteVariadicArg rv = rv :=
      (runtime_loaderExt_preserves_errnoStateInv hRT hmem
        (hdstNe g args h F ms hpre hro hH (hsim.hidden_none eBlk rfl))
        (hstatNe g args h F ms hpre hro hH (hsim.hidden_none eBlk rfl))
        hInv hok_r).2
    obtain ⟨obs, hobs⟩ := exists_fresh_sym' reserved
    have hneObs : sym ≠ obs := fun hEq => hobs (hEq ▸ hresExt sym hmem)
    have hnfnObs : prog.fns obs = none := hundef obs hobs
    let Q_obs : Val → Mem → OSState → Prop := fun pv m1 _ =>
      ∃ rv0 h', promoteVariadicArg rv0 = pv ∧ S.post g args rv0 h' ∧ Holds m1 h' F
    let extObs2 := withObserver (restrictExtErrnoGlobal ext_r loaderExtSyms eBlk) obs Q_obs
    let obsFnTy : CTy := .fnPtr .void [] true
    let fs_obs : List ExprFrame := [.callArgF obs obsFnTy [] []]
    have hsafe2 : SafeN prog strictPointerConfig extObs2 2
        (mkExtCallState sym fnTy argVals fs_obs mr os_r) :=
      hFv obs Q_obs hobs 2 (Nat.le_refl 2)
        (mkExtCallState sym fnTy argVals fs_obs mr os_r) fnTy argVals fs_obs .discard [] [] mr os_r (.stop .void)
        args g h F (stepDet_mkExtCallState prog strictPointerConfig sym fnTy argVals fs_obs mr os_r)
        hsig hco_r hpre hro hH_r hG (fun rv0 m1 os1 h' hpost0 hH0 => by
          have hd_obs : stepDet prog strictPointerConfig
              (.running (.expr (.ret (.rval rv0 S.retTy) fs_obs) .discard []) [] [] m1 os1 (.stop .void)) =
              some (.callFn obs obsFnTy [(rv0, S.retTy)] [] .discard [] [] m1 os1 (.stop .void)) := by
            cases rv0 <;> rfl
          have hco_obs : coerceCallArgs m1 [] true [(rv0, S.retTy)] = some [promoteVariadicArg rv0] := rfl
          have hQ0 : Q_obs (promoteVariadicArg rv0) m1 os1 := ⟨rv0, h', rfl, hpost0, hH0⟩
          refine SafeN.of_call_ext hd_obs hnfnObs rfl hco_obs ?_ ?_
          · simp [withObserver, hQ0]
          · intro ret1 m2 os2 hobsOk
            simp only [withObserver, ↓reduceIte] at hobsOk
            rcases hobsOk with ⟨_, hEq⟩ | ⟨hnot, _⟩
            · cases hEq
              exact SafeN.of_det (s' := .running (.stmt .nop) [] [] m1 os1 (.stop .void)) rfl
                (SafeN.of_det (s' := .returned .void (m1.freeStack []) os1) rfl SafeN.returned)
            · exact absurd hQ0 hnot)
    have hExtObsOk : extObs2 sym args mr os_r (.ok rv mr' os_s') := by
      dsimp only [extObs2]
      rw [withObserver_ne _ _ _ hneObs]
      simpa [restrictExtErrnoGlobal, hmem] using ⟨hInv.1, hInv.globalAt, hok_r⟩
    have hstep1 : Step prog strictPointerConfig extObs2
        (mkExtCallState sym fnTy argVals fs_obs mr os_r)
        (.running (.expr (.ret (.rval rv S.retTy) fs_obs) .discard []) [] [] mr' os_s' (.stop .void)) :=
      Step.call_ext (stepDet_mkExtCallState prog strictPointerConfig sym fnTy argVals fs_obs mr os_r)
        hnfn hsig hco_r hExtObsOk
    have hsafe1 := hsafe2.2 _ hstep1
    have hQrv : Q_obs (promoteVariadicArg rv) mr' os_s' := by
      refine Classical.byContradiction fun hnotQ => ?_
      have hd_obs : stepDet prog strictPointerConfig
          (.running (.expr (.ret (.rval rv S.retTy) fs_obs) .discard []) [] [] mr' os_s' (.stop .void)) =
          some (.callFn obs obsFnTy [(rv, S.retTy)] [] .discard [] [] mr' os_s' (.stop .void)) := by
        cases rv <;> rfl
      have hco_obs : coerceCallArgs mr' [] true [(rv, S.retTy)] = some [promoteVariadicArg rv] := rfl
      have hExtObsUb2 : extObs2 obs [promoteVariadicArg rv] mr' os_s' .ub := by
        simp [extObs2, withObserver, hnotQ]
      have hstepUb : Step prog strictPointerConfig extObs2
          (.running (.expr (.ret (.rval rv S.retTy) fs_obs) .discard []) [] [] mr' os_s' (.stop .void))
          .ub :=
        Step.call_ext hd_obs hnfnObs rfl hco_obs hExtObsUb2
      exact absurd rfl (hsafe1.2 .ub hstepUb)
    obtain ⟨rv0, h', hpromEq, hpost0, hH'_r⟩ := hQrv
    have hpost1 : S.post g args rv h' := hPostProm g args rv0 rv h' (hpromEq.trans hrvProm) hpost0
    have hh'None : h' eBlk = none :=
      hPostNoEBlk g args h F ms mr mr' rv h' hH (hsim.hidden_none eBlk rfl) hpre hpost1 hH'_r hInv'.globalAt
    have hH'_s : Holds ms' h' F := holds_memHide_rev hsim' hH'_r hh'None hFNone
    exact hk rv ms' os_s' h' hpost1 hH'_s

private theorem ne_eBlk_of_single_holds {eBlk b : BlockId} {blk : Block} {ms : Mem} {F : PMem}
    (hH : Holds ms (PMem.single b blk) F) (hms : ms.blocks eBlk = none) : b ≠ eBlk := by
  intro hEq; subst hEq
  have := hH.2 b blk (.inl (PMem.single_self _ _))
  rw [hms] at this; cases this

private theorem ne_eBlk_of_atom_holds {eBlk b : BlockId} {A : HProp} {h F : PMem} {ms : Mem}
    (his : IsBlock b A) (hl : sepList [A] h) (hH : Holds ms h F) (hms : ms.blocks eBlk = none) :
    b ≠ eBlk := by
  have hA : A h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨blk, rfl⟩ := his h hA
  exact ne_eBlk_of_single_holds hH hms

private theorem single_none_of_ne {b eBlk : BlockId} {blk : Block} (hne : b ≠ eBlk) :
    PMem.single b blk eBlk = none := by
  simp [PMem.single, hne.symm]

private theorem atom_none_of_ne {b eBlk : BlockId} {A : HProp} {h : PMem}
    (his : IsBlock b A) (hl : sepList [A] h) (hne : b ≠ eBlk) : h eBlk = none := by
  have hA : A h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨blk, rfl⟩ := his h hA
  exact single_none_of_ne hne

private theorem atom_none_of_nonGlobal {eBlk : BlockId} {A : HProp} {h F : PMem} {mr' : Mem}
    (hng : NonGlobalAtom A) (hl : sepList [A] h) (hH' : Holds mr' h F) (hgl : GlobalAt eBlk mr') :
    h eBlk = none := by
  have hA : A h := by simpa [sepList, sep_emp_right] using hl
  cases hb : h eBlk with
  | none => rfl
  | some bx =>
    have hmb := hH'.2 eBlk bx (.inl hb)
    obtain ⟨eblk, hme, hke⟩ := hgl
    rw [hmb] at hme; cases hme
    exact absurd hke (hng h hA eBlk bx hb)

private theorem heapBlock_none_of_globalAt {eBlk b : BlockId} {sz : Nat} {h F : PMem} {mr' : Mem}
    (hhb : heapBlock b sz h) (hH' : Holds mr' h F) (hgl : GlobalAt eBlk mr') :
    h eBlk = none := by
  obtain ⟨blk, rfl, hkh, _, _⟩ := hhb
  cases hb : PMem.single b blk eBlk with
  | none => rfl
  | some bx =>
    have hmb := hH'.2 eBlk bx (.inl hb)
    obtain ⟨eblk, hme, hke⟩ := hgl
    rw [hmb] at hme; cases hme
    simp only [PMem.single] at hb
    split at hb
    · cases hb; rw [hkh] at hke; cases hke
    · cases hb

private theorem sepList_nonGlobal_none {eBlk : BlockId} {atoms : List HProp} {h F : PMem} {mr' : Mem}
    (hall : AllNonGlobal atoms) (hl : sepList atoms h) (hH' : Holds mr' h F) (hgl : GlobalAt eBlk mr') :
    h eBlk = none := by
  cases hb : h eBlk with
  | none => rfl
  | some bx =>
    have hmb := hH'.2 eBlk bx (.inl hb)
    obtain ⟨eblk, hme, hke⟩ := hgl
    rw [hmb] at hme; cases hme
    have hng : ∀ as h0, AllNonGlobal as → sepList as h0 → ∀ x bx0, h0 x = some bx0 → bx0.kind ≠ .global := by
      intro as
      induction as with
      | nil => intro h0 _ hl0 x bx0 hx; have : h0 = PMem.empty := hl0; subst this; cases hx
      | cons A rest ih =>
        intro h0 ⟨hA, hR⟩ ⟨h1, h2, _, hEq, a1, a2⟩ x bx0 hx
        subst hEq
        rcases PMem.union_some.mp hx with h1x | ⟨_, h2x⟩
        · exact hA h1 a1 x bx0 h1x
        · exact ih h2 hR a2 x bx0 h2x
    exact absurd hke (hng atoms h hall hl eBlk bx hb)

/-- All 19 external `FnValid`s lifted to `withObserver (maskExt eBlk eblk0 ext_r) obsW QW`. -/
theorem loadFp_ext_valids_maskExt {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext_r : ExtHandler} {isOpen : Stdio.OpenStream}
    {G : PMem} {eBlk : BlockId} {eblk0 : Block} {obsW : String}
    {QW : Val → Mem → OSState → Prop}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext_r isOpen)
    (hobsW : obsW ∉ loaderExtSyms) :
    LoadFpExtValids prog (withObserver (maskExt eBlk eblk0 ext_r) obsW QW) G isOpen eBlk := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ loaderExtSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hresExt : ∀ s ∈ loaderExtSyms, s ∈ reserved := fun s hs => List.mem_append_right _ hs
  have hB : ∀ obs Q, obs ∉ reserved →
      LoadFpExtValids prog (withObserver (restrictExtErrnoGlobal ext_r loaderExtSyms eBlk) obs Q) G isOpen eBlk :=
    fun obs Q hnr => loadFp_ext_valids init hRT (fun hm => hnr (List.mem_append_right _ hm))
  have hPromOf : ∀ {S : FnSpec},
      (∀ g args rv0 h', S.post g args rv0 h' → promoteVariadicArg rv0 = rv0) →
      ∀ g args rv0 rv h', promoteVariadicArg rv0 = rv → S.post g args rv0 h' → S.post g args rv h' := by
    intro S h g args rv0 rv h' hEq hp
    rw [h g args rv0 h' hp] at hEq; subst hEq; exact hp
  refine {
    strlen := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).strlen 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨⟨_, rfl, _⟩, _⟩ := hp; rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ _ _ => by simp [sepList] at hl; subst hl; rfl)
    strchr := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).strchr 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ ⟨hp, _⟩ => by rcases hp with rfl | ⟨_, rfl, _, _⟩ <;> rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ _ _ => by simp [sepList] at hl; subst hl; rfl)
    memcpy := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).memcpy 2)
      (fun g args h _ ms hpre _ hH hms b o harg _ => by
        obtain ⟨⟨rfl, _⟩, hl⟩ := hpre; cases harg
        exact ne_eBlk_of_atom_holds isBlock_arr hl hH hms)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨_, ⟨rfl, _⟩, _⟩ := hp; rfl))
      (fun g _ h _ ms _ _ _ h' hH hms ⟨_, hl0⟩ ⟨_, _, hl1⟩ _ _ =>
        atom_none_of_ne isBlock_arr hl1 (ne_eBlk_of_atom_holds isBlock_arr hl0 hH hms))
    memcpyRaw := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).memcpyRaw 2)
      (fun g args h _ ms hpre _ hH hms b o harg _ => by
        obtain ⟨rfl, _, _, _, _, hl⟩ := hpre; cases harg
        exact ne_eBlk_of_atom_holds (fun _ ⟨h1, _, _⟩ => ⟨g.bdst, h1⟩) hl hH hms)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨rfl, _⟩ := hp; rfl))
      (fun g _ h _ ms _ _ _ h' hH hms ⟨_, _, _, _, _, hl0⟩ ⟨_, bdst', _, _, _, _, _, hl1⟩ _ _ =>
        atom_none_of_ne (fun _ ⟨h1, _, _⟩ => ⟨bdst', h1⟩) hl1
          (ne_eBlk_of_atom_holds (fun _ ⟨h1, _, _⟩ => ⟨g.bdst, h1⟩) hl0 hH hms))
    memchr := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).memchr 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ ⟨hp, _⟩ => by rcases hp with rfl | ⟨_, rfl, _⟩ <;> rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ _ _ => by simp [sepList] at hl; subst hl; rfl)
    free := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).free 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (fun _ _ _ _ _ _ hp => hp)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ => by rw [hp]; rfl)
    malloc := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).malloc 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by rcases hp with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl))
      (fun _ _ _ _ _ _ mr' _ h' _ _ _ hp hH' hgl => by
        rcases hp with ⟨_, hl⟩ | ⟨_, _, _, _, hhb⟩
        · rw [hl]; rfl
        · exact heapBlock_none_of_globalAt hhb hH' hgl)
    mallocA := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).mallocA 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by rcases hp with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl))
      (fun _ _ _ _ _ _ mr' _ h' _ _ _ hp hH' hgl => by
        rcases hp with ⟨_, hl⟩ | ⟨_, _, _, _, hmb0⟩
        · rw [hl]; rfl
        · exact heapBlock_none_of_globalAt hmb0.heapBlock hH' hgl)
    calloc := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).calloc 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by rcases hp with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> rfl))
      (fun _ _ _ _ _ _ mr' _ h' _ _ _ hp hH' hgl => by
        rcases hp with ⟨_, hl⟩ | ⟨_, _, _, _, _, hmbz⟩
        · rw [hl]; rfl
        · exact heapBlock_none_of_globalAt hmbz.heapBlock hH' hgl)
    realloc := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).realloc 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by
        rcases hp with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl))
      (fun _ _ _ _ _ _ mr' _ h' _ _ _ hp hH' hgl => by
        rcases hp with ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, _, _, _, _, _, hl⟩
        · simp [sepList] at hl; subst hl; rfl
        · exact atom_none_of_nonGlobal (rawBlk_nonGlobal (by decide)) hl hH' hgl
        · exact atom_none_of_nonGlobal (rawBlk_nonGlobal (by decide)) hl hH' hgl)
    strcpy := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).strcpy 2)
      (fun g args h _ ms hpre _ hH hms b o harg _ => by
        obtain ⟨⟨rfl, _⟩, hl⟩ := hpre; cases harg
        exact ne_eBlk_of_atom_holds isBlock_arr hl hH hms)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨_, ⟨rfl, _⟩, _⟩ := hp; rfl))
      (fun g _ h _ ms _ _ _ h' hH hms ⟨_, hl0⟩ ⟨_, _, hl1⟩ _ _ =>
        atom_none_of_ne isBlock_arr hl1 (ne_eBlk_of_atom_holds isBlock_arr hl0 hH hms))
    strcmp := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).strcmp 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨⟨_, rfl⟩, _⟩ := hp; rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ _ _ => by simp [sepList] at hl; subst hl; rfl)
    strncmp := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).strncmp 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨⟨_, rfl⟩, _⟩ := hp; rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ _ _ => by simp [sepList] at hl; subst hl; rfl)
    strstr := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).strstr 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ ⟨hp, _⟩ => by rcases hp with rfl | ⟨_, _, rfl⟩ <;> rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ _ _ => by simp [sepList] at hl; subst hl; rfl)
    atoi := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).atoi 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨⟨_, rfl⟩, _⟩ := hp; rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ _ _ => by simp [sepList] at hl; subst hl; rfl)
    qsort := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).qsort 2)
      (fun g args h _ ms hpre _ hH hms b o harg _ => by
        obtain ⟨rfl, _, hl⟩ := hpre; cases harg
        obtain ⟨h1, h2, _, rfl, hArr, _⟩ := hl
        obtain ⟨blk, rfl, _, _, _⟩ := hArr
        intro hEq; subst hEq
        have := hH.2 g.ab blk (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _))))
        rw [hms] at this; cases this)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (fun _ _ _ _ _ _ hp => hp)
      (fun g _ _ _ _ _ mr' _ h' _ _ _ ⟨entries', _, hl1⟩ hH' hgl => by
        have hngArr : NonGlobalAtom (EntryPtrArr g.ab g.cap entries') := by
          intro h0 ha x bx hx
          obtain ⟨blk, rfl, hk, _, _⟩ := ha
          simp only [PMem.single] at hx
          split at hx
          · cases hx; rw [hk]; decide
          · cases hx
        have hngEnts : ∀ es : List BlockId, AllNonGlobal (es.map (OwnedEntry prog.tags)) := by
          intro es
          induction es with
          | nil => exact trivial
          | cons e rest ih =>
            refine ⟨?_, ih⟩
            intro h0 ha x bx hx
            obtain ⟨_, blk, rfl, hk, _, _⟩ := ha
            simp only [PMem.single] at hx
            split at hx
            · cases hx; rw [hk]; decide
            · cases hx
        exact sepList_nonGlobal_none
          (show AllNonGlobal ([EntryPtrArr g.ab g.cap entries'] ++ entries'.map (OwnedEntry prog.tags))
            from ⟨hngArr, hngEnts entries'⟩) hl1 hH' hgl)
    feof := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).feof 2)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by simp at hs)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨⟨_, rfl⟩, _⟩ := hp; rfl))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hl⟩ _ _ => by simp [sepList] at hl; subst hl; rfl)
    fgets := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).fgets 2)
      (fun g args h _ ms hpre _ hH hms b o harg _ => by
        obtain ⟨rfl, _, _, _, hl⟩ := hpre; cases harg
        exact ne_eBlk_of_atom_holds isBlock_arr hl hH hms)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl))
      (fun g _ h _ ms _ _ _ h' hH hms ⟨_, _, _, _, hl0⟩ hp _ _ => by
        have hne := ne_eBlk_of_atom_holds isBlock_arr hl0 hH hms
        rcases hp with ⟨_, _, hl1⟩ | ⟨_, _, _, _, _, hl1⟩
        · exact atom_none_of_ne isBlock_arr hl1 hne
        · exact atom_none_of_ne isBlock_arr hl1 hne)
    fread := ext_fnValid_maskExt hRT (by simp [loaderExtSyms]) hobsW
      (loaderExt_fn_none init (by simp [loaderExtSyms])) hundefR hresExt
      (fun obs Q hnr => (hB obs Q hnr).fread 2)
      (fun g args h _ ms hpre _ hH hms b o harg _ => by
        obtain ⟨rfl, _, _, _, _, hl⟩ := hpre; cases harg
        exact ne_eBlk_of_atom_holds (fun _ ⟨h1, _, _⟩ => ⟨g.blk, h1⟩) hl hH hms)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => absurd hs (by decide))
      (hPromOf (fun _ _ _ _ hp => by obtain ⟨_, _, rfl, _⟩ := hp; rfl))
      (fun g _ h _ ms _ _ _ h' hH hms ⟨_, _, _, _, _, hl0⟩ ⟨_, blk', _, _, _, _, _, _, _, hl1⟩ _ _ =>
        atom_none_of_ne (fun _ ⟨h1, _, _⟩ => ⟨blk', h1⟩) hl1
          (ne_eBlk_of_atom_holds (fun _ ⟨h1, _, _⟩ => ⟨g.blk, h1⟩) hl0 hH hms))
  }

/-- `psl_load_fp` spec owning `ErrnoSlot eBlk eblk0` in `h`, with ZERO `NoGlobalAt` on `F`. -/
def pslLoadFpErrnoSpec (isOpen : Stdio.OpenStream) (eBlk : BlockId) (eblk0 : Block)
    (tags : TypeEnv) : FnSpec where
  paramTys := [fileP]
  retTy := .ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))
  ghost := Option BlockId
  pre := fun g args h =>
    (match g with | none => args = [.null] | some b => args = [.ptr b 0]) ∧
    sepList [ErrnoSlot eBlk eblk0] h
  ro := fun g _ F =>
    match g with | none => True | some b => FStream isOpen F b
  post := fun _ _ rv h =>
    (rv = .null ∧ sepList [ErrnoSlot eBlk eblk0] h) ∨
    (∃ cb, rv = .ptr cb 0 ∧ sepList [ErrnoSlot eBlk eblk0, OwnedLoadedCtx tags cb] h)

private theorem psl_load_fp_errno_top_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext_r extReal : ExtHandler} {isOpen : Stdio.OpenStream}
    {G F : PMem} {bBuiltin eBlk : BlockId} {eblk0 eblk : Block}
    {g : Option BlockId} {args : List Val} {argVals : List (Val × CTy)} {fnTy : CTy}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext_r isOpen)
    (hExtSim : ∀ ms mr os_s os_r sym coerced out_r,
      MemHide (· = eBlk) ms mr → ErrnoMemInv eBlk eblk0 mr os_r →
      extReal sym coerced mr os_r out_r →
      match out_r with
      | .ub => maskExt eBlk eblk0 ext_r sym coerced ms os_s .ub
      | .ok ret mr' os_r' =>
        maskExt eBlk eblk0 ext_r sym coerced ms os_s .ub ∨
        ∃ ms' os_s',
          maskExt eBlk eblk0 ext_r sym coerced ms os_s (.ok ret ms' os_s') ∧
          MemHide (· = eBlk) ms' mr' ∧ ErrnoMemInv eBlk eblk0 mr' os_r')
    (hBuiltG : ∃ blk, G bBuiltin = some blk)
    (hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy))
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hGSub : PMem.Sub G F)
    (hH : Holds m (PMem.single eBlk eblk) F)
    (hest : ErrnoStateBlk eblk0 eblk)
    (hsig : fnTy.unqual = .fnPtr (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags).retTy
      (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags).paramTys false)
    (hco : coerceCallArgs m [fileP] false argVals = some args)
    (hargs : match g with | none => args = [.null] | some b => args = [.ptr b 0])
    (hro : match g with | none => True | some b => FStream isOpen F b) :
    let rt := (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags).retTy
    let sTop := match argVals.reverse with
      | [] => RunState.running (.expr (.ret (.rval (.fnPtr "psl_load_fp") fnTy) [.callFnF []]) .returnVal []) [] [] m os (.stop rt)
      | (vLast, tyLast) :: revInit =>
        RunState.running (.expr (.ret (.rval vLast tyLast) [.callArgF "psl_load_fp" fnTy revInit.reverse []]) .returnVal []) [] [] m os (.stop rt)
    Safe prog strictPointerConfig extReal sTop ∧
    ∀ ret mr' os', Star (Step prog strictPointerConfig extReal) sTop (.returned ret mr' os') →
      ∃ h', (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags).post g args ret h' ∧ Holds mr' h' F := by
  intro rt sTop
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ loaderExtSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hFnMask : ∀ obs Q, obs ∉ reserved → ∀ n,
      FnValid prog strictPointerConfig (withObserver (maskExt eBlk eblk0 ext_r) obs Q) G n
        "psl_load_fp" (pslLoadFpSpec isOpen (some eBlk) prog.tags) :=
    fun obs Q hnr =>
      (psl_load_fp_fnValid_of_exts init hBuiltG hBuiltLk hGlL hGlLS hGlP
        (loadFp_ext_valids_maskExt init hRT (fun hm => hnr (List.mem_append_right _ hm)))).1
  let ms0 := maskMem eBlk m
  have hme0 : m.blocks eBlk = some eblk := hH.2 eBlk eblk (.inl (PMem.single_self _ _))
  have hsim0 : MemHide (· = eBlk) ms0 m := memHide_maskMem (lt_nextBlock_of_some hme0)
  have hFNone : F eBlk = none := by
    rcases hH.1 eBlk with h1 | h2
    · simp [PMem.single] at h1
    · exact h2
  have hH_s0 : Holds ms0 PMem.empty F := by
    refine ⟨fun _ => .inl rfl, fun x bx hx => ?_⟩
    rcases hx with h1 | h2
    · cases h1
    · have hne : x ≠ eBlk := fun hEq => by subst x; rw [hFNone] at h2; cases h2
      rw [← hsim0.nonhidden x hne]
      exact hH.2 x bx (.inr h2)
  have hNoGlobF : NoGlobalAt (some eBlk) F := fun blk hb => by rw [hFNone] at hb; cases hb
  have hco_s0 : coerceCallArgs ms0 [fileP] false argVals = some args := by
    rcases argVals with _ | ⟨⟨v0, t0⟩, _ | _⟩
    · simp [coerceCallArgs, guard, failure] at hco
    · simp only [coerceCallArgs, List.length_cons, List.length_nil, beq_self_eq_true, guard_true,
        List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, bind, Option.bind,
        pure, Pure.pure] at hco ⊢
      cases v0 <;> simp [castVal, fileP, CTy.unqual, CTy.isVoid, CTy.intKind?] at hco ⊢ <;> exact hco
    · simp [coerceCallArgs, guard, failure] at hco
  let ss0 := match argVals.reverse with
    | [] => RunState.running (.expr (.ret (.rval (.fnPtr "psl_load_fp") fnTy) [.callFnF []]) .returnVal []) [] [] ms0 os (.stop rt)
    | (vLast, tyLast) :: revInit =>
      RunState.running (.expr (.ret (.rval vLast tyLast) [.callArgF "psl_load_fp" fnTy revInit.reverse []]) .returnVal []) [] [] ms0 os (.stop rt)
  have hd_s0 : stepDet prog strictPointerConfig ss0 =
      some (.callFn "psl_load_fp" fnTy argVals [] .returnVal [] [] ms0 os (.stop rt)) := by
    dsimp only [ss0]
    cases hrev : argVals.reverse with
    | nil =>
      have hnil : argVals = [] := List.reverse_eq_nil_iff.mp hrev
      subst hnil; rfl
    | cons hd tl =>
      rcases hd with ⟨vLast, tyLast⟩
      have hargEq : tl.reverse ++ [(vLast, tyLast)] = argVals := by
        have h1 := congrArg List.reverse hrev
        rw [List.reverse_reverse, List.reverse_cons] at h1
        exact h1.symm
      rw [stepDet_callArg_last, hargEq]
  have hSro : (pslLoadFpSpec isOpen (some eBlk) prog.tags).ro g args F := by
    cases g with
    | none => trivial
    | some b => exact ⟨hro, hNoGlobF⟩
  have hretCast : ∀ rv h' m', (pslLoadFpSpec isOpen (some eBlk) prog.tags).post g args rv h' →
      rt.isVoid = true ∨ ∃ cv, castVal m' rt rv = some cv := by
    intro rv _ m' hp
    refine .inr ⟨rv, castVal_ctxPtr_self m' rv ?_⟩
    rcases hp with ⟨rfl, _⟩ | ⟨cb, rfl, _⟩
    · exact .inl rfl
    · exact .inr ⟨cb, rfl⟩
  obtain ⟨hsafe_s, hres_s⟩ := fnValid_adequacy reserved hundefR hFnMask hd_s0 hsig hco_s0
    ⟨hargs, rfl⟩ hSro hH_s0 hGSub hretCast
  have hrel0 : RunStateHide (· = eBlk) ss0 sTop := by
    dsimp only [ss0, sTop]
    cases argVals.reverse with
    | nil => exact RunStateHide.running hsim0 (fun _ hm => by cases hm) trivial
    | cons hd tl => exact RunStateHide.running hsim0 (fun _ hm => by cases hm) trivial
  have hInv0 : RunStateInv (ErrnoMemInv eBlk eblk0) sTop := by
    dsimp only [sTop]
    have hI : ErrnoMemInv eBlk eblk0 m os := ⟨eblk, hme0, hest⟩
    cases argVals.reverse <;> exact hI
  refine ⟨?_, ?_⟩
  · intro sr' hstar
    obtain ⟨ss', hstar_s, hrel', _⟩ :=
      star_sim_id (cfg := strictPointerConfig) rfl rfl errnoMemInv_frame hExtSim hsafe_s hrel0 hInv0 hstar
    cases hrel' with
    | running _ _ _ | returned _ => exact Bool.false_ne_true
  · intro ret mr' os' hstar
    obtain ⟨ss', hstar_s, hrel', hInv'⟩ :=
      star_sim_id (cfg := strictPointerConfig) rfl rfl errnoMemInv_frame hExtSim hsafe_s hrel0 hInv0 hstar
    cases hrel' with
    | returned hsim' =>
      obtain ⟨eblk', hm'e, hest'⟩ := hInv'
      obtain ⟨rv, h', hpost', hH'_s, hcast⟩ := hres_s ret _ _ hstar_s
      dsimp only [pslLoadFpSpec, CTy.isVoid, Bool.false_eq_true, ↓reduceIte] at hcast
      have hdisjE : PMem.Disj (PMem.single eBlk eblk') h' := by
        intro x
        by_cases hx : x = eBlk
        · subst x; right
          cases hx' : h' eBlk with
          | none => rfl
          | some bx =>
            have := hH'_s.2 eBlk bx (.inl hx')
            rw [hsim'.hidden_none eBlk rfl] at this; cases this
        · exact .inl (by simp [PMem.single, hx])
      have hH'_r : Holds mr' (PMem.union (PMem.single eBlk eblk') h') F := by
        refine ⟨?_, ?_⟩
        · intro x
          by_cases hx : x = eBlk
          · subst x; exact .inr hFNone
          · rcases hH'_s.1 x with h1 | h2
            · exact .inl (PMem.union_none.mpr ⟨by simp [PMem.single, hx], h1⟩)
            · exact .inr h2
        · intro x bx hmem
          rcases hmem with hU | hFx
          · rcases PMem.union_some.mp hU with hE | ⟨_, h'x⟩
            · by_cases hx : x = eBlk
              · subst x; rw [PMem.single_self] at hE; cases hE; exact hm'e
              · simp [PMem.single, hx] at hE
            · have hne : x ≠ eBlk := by
                intro hEq; subst x
                have := hH'_s.2 eBlk bx (.inl h'x)
                rw [hsim'.hidden_none eBlk rfl] at this; cases this
              rw [hsim'.nonhidden x hne]
              exact hH'_s.2 x bx (.inl h'x)
          · have hne : x ≠ eBlk := fun hEq => by subst x; rw [hFNone] at hFx; cases hFx
            rw [hsim'.nonhidden x hne]
            exact hH'_s.2 x bx (.inr hFx)
      rcases hpost' with ⟨rfl, hlEmp⟩ | ⟨cb, rfl, hlCtx⟩
      · rw [castVal_ctxPtr_self _ .null (.inl rfl)] at hcast; cases hcast
        have hhe : h' = PMem.empty := hlEmp
        subst hhe
        rw [PMem.union_empty_right] at hH'_r
        exact ⟨PMem.single eBlk eblk',
          .inl ⟨rfl, sep_emp_right.mpr ⟨eblk', rfl, hest'⟩⟩, hH'_r⟩
      · rw [castVal_ctxPtr_self _ (.ptr cb 0) (.inr ⟨cb, rfl⟩)] at hcast; cases hcast
        exact ⟨PMem.union (PMem.single eBlk eblk') h',
          .inr ⟨cb, rfl, PMem.single eBlk eblk', h', hdisjE, rfl, ⟨eblk', rfl, hest'⟩, hlCtx⟩, hH'_r⟩

/-- `FnValid` for `psl_load_fp` owning `ErrnoSlot eBlk eblk0` under
`withObserver (restrictExtErrnoOnly ext_r loaderExtSyms eBlk) obs Q`, lifted from top-level safety
via `CallFrameLift.safeN_callFrame_of_top_safe`. -/
theorem psl_load_fp_errno_fnValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext_r : ExtHandler} {isOpen : Stdio.OpenStream}
    {G : PMem} {bBuiltin eBlk : BlockId} {eblk0 : Block} {obs : String}
    {Q : Val → Mem → OSState → Prop}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext_r isOpen)
    (hobs : obs ∉ loaderExtSyms)
    (hBuiltG : ∃ blk, G bBuiltin = some blk)
    (hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy))
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (n : Nat) :
    FnValid prog strictPointerConfig
      (withObserver (restrictExtErrnoOnly ext_r loaderExtSyms eBlk) obs Q) G n
      "psl_load_fp" (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags) := by
  let extW := withObserver (restrictExtErrnoOnly ext_r loaderExtSyms eBlk) obs Q
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hfnFp : prog.fns "psl_load_fp" = some pslTU_fn_psl_load_fp := by rw [hpt.2.1]; rfl
  have hparamsEq : pslTU_fn_psl_load_fp.params.map (·.ty) = [fileP] := rfl
  have hvarEq : pslTU_fn_psl_load_fp.variadic = false := rfl
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH hG hk
  obtain ⟨hargs, hl⟩ := hpre
  have heslot : ErrnoSlot eBlk eblk0 h := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨eblk, rfl, hest⟩ := heslot
  dsimp only [pslLoadFpErrnoSpec] at hco hro
  obtain ⟨hsafeTop, hpostTop⟩ := psl_load_fp_errno_top_safe (os := os) init hRT
    (maskExt_hExt_obs (Q := Q) hobs) hBuiltG hBuiltLk hGlL hGlLS hGlP hG hH hest hsig hco hargs (by cases g <;> exact hro)
  let rt := (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags).retTy
  let sTop := match argVals.reverse with
    | [] => RunState.running (.expr (.ret (.rval (.fnPtr "psl_load_fp") fnTy) [.callFnF []]) .returnVal []) [] [] m os (.stop rt)
    | (vLast, tyLast) :: revInit =>
      RunState.running (.expr (.ret (.rval vLast tyLast) [.callArgF "psl_load_fp" fnTy revInit.reverse []]) .returnVal []) [] [] m os (.stop rt)
  have hdTop : stepDet prog strictPointerConfig sTop =
      some (.callFn "psl_load_fp" fnTy argVals [] .returnVal [] [] m os (.stop rt)) := by
    dsimp only [sTop]
    cases hrev : argVals.reverse with
    | nil =>
      have hnil : argVals = [] := List.reverse_eq_nil_iff.mp hrev
      subst hnil; rfl
    | cons hd1 tl1 =>
      rcases hd1 with ⟨vLast, tyLast⟩
      have hargEq : tl1.reverse ++ [(vLast, tyLast)] = argVals := by
        have h1 := congrArg List.reverse hrev
        rw [List.reverse_reverse, List.reverse_cons] at h1
        exact h1.symm
      rw [stepDet_callArg_last, hargEq]
  refine SafeN.of_step (not_isUB_of_callFn hd) ?_
  intro s' hstep
  cases hstep with
  | det hd' | readUndefInt hd' _ | strLit hd' _ _ | localDecl hd' _ _ _ _ _ | localDecl_ub hd' _ | det_ub hd' =>
    rw [hd] at hd'; cases hd'
  | call_ext hd' hnfn _ _ _ | call_ext_ub hd' hnfn _ =>
    rw [hd] at hd'; cases hd'; rw [hfnFp] at hnfn; cases hnfn
  | call_internal_ub hd' hfn' hbad =>
    rw [hd] at hd'; cases hd'; rw [hfnFp] at hfn'; cases hfn'
    exact absurd rfl (hsafeTop .ub (Star.tail (Star.refl _) (Step.call_internal_ub hdTop hfnFp hbad)))
  | call_internal hd' hfn' hco' hpush =>
    rw [hd] at hd'; cases hd'; rw [hfnFp] at hfn'; cases hfn'
    have argsOk := (Sem.coerceInternalArgs_eq_some.mp hco').2
    rw [hparamsEq, hvarEq, hco] at argsOk; cases argsOk
    have hstepTop : Step prog strictPointerConfig extW sTop
        (.running (.stmt pslTU_fn_psl_load_fp.body) _ _ _ os
          (.callFrame [] [] rt pslTU_fn_psl_load_fp.body [] .returnVal (.stop rt))) :=
      Step.call_internal hdTop hfnFp hco' hpush
    have hsafeBody : Safe prog strictPointerConfig extW
        (.running (.stmt pslTU_fn_psl_load_fp.body) _ _ _ os
          (.callFrame [] [] rt pslTU_fn_psl_load_fp.body [] .returnVal (.stop rt))) :=
      fun s2 hst => hsafeTop s2 (star_head hstepTop hst)
    have hpostBody : ∀ rv m' os',
        Star (Step prog strictPointerConfig extW)
          (.running (.stmt pslTU_fn_psl_load_fp.body) _ _ _ os
            (.callFrame [] [] rt pslTU_fn_psl_load_fp.body [] .returnVal (.stop rt)))
          (.returned rv m' os') →
        ∃ h', (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags).post g args rv h' ∧ Holds m' h' F :=
      fun rv m' os' hst => hpostTop rv m' os' (star_head hstepTop hst)
    exact safeN_callFrame_of_top_safe (rt := rt) (fnBody := pslTU_fn_psl_load_fp.body) (n := j)
      rfl rfl
      (fun m0_ m1_ v rv cv h1 h2 => by
        have hcv : rv = .null ∨ ∃ b off, rv = .ptr b off := by
          match v with
          | .null =>
            simp [Sem.castVal, rt, pslLoadFpErrnoSpec, CTy.unqual, CTy.isVoid, CTy.intKind?] at h1
            exact .inl h1.symm
          | .ptr b off =>
            simp [Sem.castVal, rt, pslLoadFpErrnoSpec, CTy.unqual, CTy.isVoid, CTy.intKind?] at h1
            exact .inr ⟨b, off, h1.symm⟩
          | .int k bval =>
            simp only [Sem.castVal, rt, pslLoadFpErrnoSpec, CTy.unqual, CTy.isVoid, CTy.intKind?,
              Bool.false_eq_true, ↓reduceIte] at h1
            split at h1
            · cases h1; exact .inl rfl
            · cases h1
          | .undef | .void | .fnPtr _ | .vaList _ =>
            simp [Sem.castVal, rt, pslLoadFpErrnoSpec, CTy.unqual, CTy.isVoid, CTy.intKind?] at h1
        rcases hcv with rfl | ⟨b, off, rfl⟩
        · simp [Sem.castVal, rt, pslLoadFpErrnoSpec, CTy.unqual, CTy.isVoid, CTy.intKind?] at h2; exact h2.symm
        · simp [Sem.castVal, rt, pslLoadFpErrnoSpec, CTy.unqual, CTy.isVoid, CTy.intKind?] at h2; exact h2.symm)
      hsafeBody hpostBody
      (fun rv m' os' ⟨h', hp', hH'⟩ => hk rv m' os' h' hp' hH')

/-! ## 3. `ErrnoSlot`-Carrying External Specs (`fopen`, `fclose`, `stat`) -/

private theorem cString_of_queryStr_errnoSlot {eBlk b : BlockId} {eblk0 eblk : Block}
    {m : Mem} {F : PMem} {o : Int} {sn : Nat}
    (hsz0 : eblk0.size = 4) (hest : ErrnoStateBlk eblk0 eblk)
    (hmbE : m.blocks eBlk = some eblk)
    (hFm : ∀ x bx, F x = some bx → m.blocks x = some bx)
    (hqs : QueryStr eBlk eblk0 F b o sn) :
    C99.Spec.CString m (.ptr b (Int64.ofInt o)) := by
  rcases hqs.cases with ⟨_, hfstr⟩ | ⟨hEq, hsb0⟩
  · obtain ⟨h0, blk, hFb, hsb⟩ := hfstr
    exact ⟨b, Int64.ofInt o, sn, rfl, strlenAt_of_block (hFm b blk hFb) h0 hsb⟩
  · subst b
    have hlt4 : o.toNat < 4 := by have := hsb0.1; omega
    obtain ⟨sn', hsb', _⟩ := hest.strBlk_of_lt4 hlt4 ⟨sn, hsb0⟩
    exact ⟨eBlk, Int64.ofInt o, sn', rfl, strlenAt_of_block hmbE hqs.nonneg hsb'⟩

private theorem holds_update_errno_single {eBlk : BlockId} {eblk eblk' : Block} {m m' : Mem}
    {F : PMem} (hH : Holds m (PMem.single eBlk eblk) F)
    (hmb' : m'.blocks eBlk = some eblk') (hother : ∀ x, x ≠ eBlk → m'.blocks x = m.blocks x) :
    Holds m' (PMem.single eBlk eblk') F := by
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hx : x = eBlk
    · subst x
      rcases hH.1 eBlk with h1 | h2
      · simp [PMem.single] at h1
      · exact .inr h2
    · exact .inl (by simp [PMem.single, hx])
  · intro x bx hmem
    rcases hmem with h1 | h2
    · by_cases hx : x = eBlk
      · subst x; rw [PMem.single_self] at h1; cases h1; exact hmb'
      · simp [PMem.single, hx] at h1
    · have hne : x ≠ eBlk := by
        intro hEq; subst x
        rcases hH.1 eBlk with h1 | hF
        · simp [PMem.single] at h1
        · rw [hF] at h2; cases h2
      rw [hother x hne]; exact hH.2 x bx (.inr h2)

private theorem holds_update_errno_pair {eBlk b2 : BlockId} {eblk eblk' blk2 : Block}
    {m m' : Mem} {F : PMem}
    (hdisj : PMem.Disj (PMem.single eBlk eblk) (PMem.single b2 blk2))
    (hH : Holds m (PMem.union (PMem.single eBlk eblk) (PMem.single b2 blk2)) F)
    (hmb' : m'.blocks eBlk = some eblk') (hother : ∀ x, x ≠ eBlk → m'.blocks x = m.blocks x) :
    PMem.Disj (PMem.single eBlk eblk') (PMem.single b2 blk2) ∧
    Holds m' (PMem.union (PMem.single eBlk eblk') (PMem.single b2 blk2)) F := by
  have hne2 : b2 ≠ eBlk := by
    intro hEq; subst hEq
    rcases hdisj b2 with h1 | h2
    · simp [PMem.single] at h1
    · simp [PMem.single] at h2
  have hdisj' : PMem.Disj (PMem.single eBlk eblk') (PMem.single b2 blk2) := by
    intro x
    by_cases hx : x = eBlk
    · subst x; exact .inr (by simp [PMem.single, hne2.symm])
    · exact .inl (by simp [PMem.single, hx])
  refine ⟨hdisj', ?_, ?_⟩
  · intro x
    by_cases hx : x = eBlk
    · subst x
      rcases hH.1 eBlk with h1 | h2
      · rw [PMem.union_none] at h1; simp [PMem.single] at h1
      · exact .inr h2
    · rcases hH.1 x with h1 | h2
      · rw [PMem.union_none] at h1
        exact .inl (PMem.union_none.mpr ⟨by simp [PMem.single, hx], h1.2⟩)
      · exact .inr h2
  · intro x bx hmem
    rcases hmem with hU | h2
    · rcases PMem.union_some.mp hU with hE | ⟨_, hB⟩
      · by_cases hx : x = eBlk
        · subst x; rw [PMem.single_self] at hE; cases hE; exact hmb'
        · simp [PMem.single, hx] at hE
      · by_cases hx : x = b2
        · subst x; rw [PMem.single_self] at hB; cases hB
          rw [hother b2 hne2]
          exact hH.2 b2 blk2 (.inl (PMem.union_some.mpr (.inr ⟨by simp [PMem.single, hne2], PMem.single_self _ _⟩)))
        · simp [PMem.single, hx] at hB
    · have hne : x ≠ eBlk := by
        intro hEq; subst x
        rcases hH.1 eBlk with h1 | hF
        · rw [PMem.union_none] at h1; simp [PMem.single] at h1
        · rw [hF] at h2; cases h2
      rw [hother x hne]; exact hH.2 x bx (.inr h2)

private theorem cString_of_roStrLit' {m : Mem} {b : BlockId} {str : String} {blk : Block}
    (hb : m.blocks b = some blk) (hsz : blk.size = str.utf8ByteSize + 1)
    (hbytes : ∀ i, i < str.utf8ByteSize + 1 → blk.bytes i = .byte ((str.toUTF8[i]?).getD 0))
    (hnoNul : ∀ j, j < str.utf8ByteSize → (str.toUTF8[j]?).getD 0 ≠ 0) :
    C99.Spec.CString m (.ptr b 0) := by
  have hsb : StrBlk blk 0 str.utf8ByteSize := by
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      exact ⟨(str.toUTF8[j]?).getD 0, by simpa [Int.toNat_zero, Nat.zero_add] using hbytes j (by omega),
        hnoNul j hj⟩
    · have hnone : str.toUTF8[str.utf8ByteSize]? = none := by
        change str.toUTF8.data[str.utf8ByteSize]? = none
        exact Array.getElem?_eq_none (Nat.le_refl _)
      have hlast := hbytes str.utf8ByteSize (Nat.lt_succ_self _)
      rw [hnone] at hlast
      simpa only [Int.toNat_zero, Nat.zero_add, Option.getD_none] using hlast
  have h0 : Int64.ofInt 0 = 0 := by decide
  have hlen := strlenAt_of_block hb (Int.le_refl 0) hsb
  rw [h0] at hlen
  exact ⟨b, 0, str.utf8ByteSize, rfl, hlen⟩

/-- `fopen(fname, mode)` owning `ErrnoSlot eBlk eblk0` and `roStrLit`, reading `fname` via
`QueryStr eBlk eblk0 F`. -/
def fopenLitErrnoSpec (isOpen : Stdio.OpenStream) (eBlk : BlockId) (eblk0 : Block) : FnSpec where
  paramTys := [strP, strP]
  retTy := fileP
  ghost := FopenLitG
  pre := fun g args h =>
    args = [.ptr g.b1 (Int64.ofInt g.o1), .ptr g.b2 0] ∧
    (∀ j, j < g.mode.utf8ByteSize → (g.mode.toUTF8[j]?).getD 0 ≠ 0) ∧
    sepList [ErrnoSlot eBlk eblk0, roStrLit g.b2 g.mode] h
  ro := fun g _ F => QueryStr eBlk eblk0 F g.b1 g.o1 g.n1
  post := fun _ _ rv h =>
    (rv = .null ∧ sepList [ErrnoSlot eBlk eblk0] h) ∨
    (∃ b, rv = .ptr b 0 ∧ sepList [ErrnoSlot eBlk eblk0, streamTok isOpen .heap b] h)

theorem fopen_lit_errnoSlot_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId} {eblk0 : Block}
    (hsz0 : eblk0.size = 4)
    (htf : Stdio.TokenFrame isOpen)
    (hnfn : prog.fns "fopen" = none)
    (hok : ∀ args m os ret m' os', ext "fopen" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ Stdio.Step isOpen "fopen" args m os ret m' os')
    (hub : ∀ args m os, ext "fopen" args m os .ub →
      ¬ Stdio.ValidCall isOpen "fopen" args m) (n : Nat) :
    FnValid prog cfg ext G n "fopen" (fopenLitErrnoSpec isOpen eBlk eblk0) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hnoNul, hl⟩ := hpre
  obtain ⟨h1, h2, hd12, rfl, ⟨eblk, rfl, hest⟩, hl2⟩ := hl
  have hlit : roStrLit g.b2 g.mode h2 := by simpa [sepList, sep_emp_right] using hl2
  obtain ⟨blk2, rfl, _, _, hsz2, hbytes2⟩ := hlit
  have hmbE : m.blocks eBlk = some eblk :=
    hH.2 eBlk eblk (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _))))
  have hb2 : m.blocks g.b2 = some blk2 := by
    have hne : g.b2 ≠ eBlk := by
      intro hEq
      rcases hd12 g.b2 with ha | hb
      · simp [PMem.single, hEq] at ha
      · simp [PMem.single] at hb
    exact hH.2 g.b2 blk2 (.inl (PMem.union_some.mpr (.inr ⟨by simp [PMem.single, hne], PMem.single_self _ _⟩)))
  have hH_drop : Holds m (PMem.single eBlk eblk) F := by
    refine ⟨fun x => ?_, fun x bx hx => ?_⟩
    · rcases hH.1 x with ha | hb
      · rw [PMem.union_none] at ha; exact .inl ha.1
      · exact .inr hb
    · rcases hx with ha | hb
      · exact hH.2 x bx (.inl (PMem.union_some.mpr (.inl ha)))
      · exact hH.2 x bx (.inr hb)
  have hcs1 : C99.Spec.CString m (.ptr g.b1 (Int64.ofInt g.o1)) :=
    cString_of_queryStr_errnoSlot hsz0 hest hmbE (fun x bx hx => hH_drop.2 x bx (.inr hx)) hro
  have hcs2 : C99.Spec.CString m (.ptr g.b2 0) := cString_of_roStrLit' hb2 hsz2 hbytes2 hnoNul
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad; exact hub _ m os hbad ⟨hcs1, hcs2⟩
  · intro ret m' os' hext
    obtain ⟨hos, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "fopen" = fn at hstep
    generalize ha : [Val.ptr g.b1 (Int64.ofInt g.o1), Val.ptr g.b2 0] = args' at hstep
    cases hstep with
    | fopen_fail _ _ _ _ _ _ _ herr =>
      rcases herr with rfl | ⟨e, hpos, hlt, hwr⟩
      · exact hk _ _ _ (PMem.single eBlk eblk) (.inl ⟨rfl, sep_emp_right.mpr ⟨eblk, rfl, hest⟩⟩) hH_drop
      · obtain ⟨eblk', hmb', hest', hother⟩ := hest.writeErrno hos hmbE hpos hlt hwr
        exact hk _ _ _ (PMem.single eBlk eblk') (.inl ⟨rfl, sep_emp_right.mpr ⟨eblk', rfl, hest'⟩⟩)
          (holds_update_errno_single hH_drop hmb' hother)
    | fopen_ok _ _ _ _ _ _ _ b halloc hh =>
      have hbid : b = m.nextBlock := (congrArg Prod.fst halloc).symm
      have hm' : m' = (m.alloc 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)).2 :=
        (congrArg Prod.snd halloc).symm
      subst hbid hm'
      let newBlk : Block := ⟨1, 1, .rw, .heap, 0, fun _ => .undef, by decide, by decide, by decide⟩
      have hblk : (m.alloc 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)).2.blocks m.nextBlock = some newBlk :=
        alloc_blocks_eq m 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)
      obtain ⟨hH', hdisj'⟩ := hH_drop.add_fresh (m.fresh _ (Nat.le_refl _))
        (fun x hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne) hblk
      have hH'' : Holds (m.alloc 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)).2
          (PMem.union (PMem.single eBlk eblk) (PMem.single m.nextBlock newBlk)) F := by
        rw [PMem.union_comm hdisj'.symm]; exact hH'
      have hop : isOpen (memOfBlock m.nextBlock newBlk) m.nextBlock :=
        (htf (m := (m.alloc 1 1 .rw .heap 0 (fun _ => .undef) (by decide) (by decide) (by decide)).2)
          (m' := memOfBlock m.nextBlock newBlk) (by rw [hblk, memOfBlock_blocks])).mp hh
      exact hk _ _ _ _ (.inr ⟨m.nextBlock, rfl,
        PMem.single eBlk eblk, PMem.single m.nextBlock newBlk, hdisj'.symm, rfl,
        ⟨eblk, rfl, hest⟩, sep_emp_right.mpr ⟨newBlk, rfl, rfl, hop⟩⟩) hH''
    | _ => exact absurd hfn (by decide)

/-- `fclose(fp)` owning `ErrnoSlot eBlk eblk0` and `streamTok isOpen .heap b`. -/
def fcloseErrnoSpec (isOpen : Stdio.OpenStream) (eBlk : BlockId) (eblk0 : Block) : FnSpec where
  paramTys := [fileP]
  retTy := .int .i32
  ghost := BlockId
  pre := fun b args h => args = [.ptr b 0] ∧ sepList [ErrnoSlot eBlk eblk0, streamTok isOpen .heap b] h
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [ErrnoSlot eBlk eblk0] h

theorem fclose_errnoSlot_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId} {eblk0 : Block}
    (htf : Stdio.TokenFrame isOpen)
    (hnfn : prog.fns "fclose" = none)
    (hok : ∀ args m os ret m' os', ext "fclose" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ Stdio.Step isOpen "fclose" args m os ret m' os')
    (hub : ∀ args m os, ext "fclose" args m os .ub →
      ¬ Stdio.ValidCall isOpen "fclose" args m) (n : Nat) :
    FnValid prog cfg ext G n "fclose" (fcloseErrnoSpec isOpen eBlk eblk0) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args b h F hd hsig hco hpre _ hH _ hk
  change BlockId at b
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨h1, h2, hd12, rfl, ⟨eblk, rfl, hest⟩, hl2⟩ := hl
  have htok : streamTok isOpen .heap b h2 := by simpa [sepList, sep_emp_right] using hl2
  obtain ⟨blk, rfl, hkind, hop⟩ := htok
  have hne : b ≠ eBlk := by
    intro hEq; subst hEq
    rcases hd12 b with ha | hb
    · simp [PMem.single] at ha
    · simp [PMem.single] at hb
  have hmb : m.blocks b = some blk :=
    hH.2 b blk (.inl (PMem.union_some.mpr (.inr ⟨by simp [PMem.single, hne], PMem.single_self _ _⟩)))
  have hmbE : m.blocks eBlk = some eblk :=
    hH.2 eBlk eblk (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _))))
  have hopen : isOpen m b := (htf (by rw [memOfBlock_blocks b blk, hmb])).mp hop
  have hH_after_free : ∀ {m1}, m.free b = some m1 →
      m1.blocks eBlk = some eblk ∧ Holds m1 (PMem.single eBlk eblk) F := by
    intro m1 hfree
    have hme1 : m1.blocks eBlk = some eblk := free_preserves_global hmbE hest.1 hfree
    refine ⟨hme1, fun x => ?_, fun x bx hx => ?_⟩
    · rcases hH.1 x with ha | hb
      · rw [PMem.union_none] at ha; exact .inl ha.1
      · exact .inr hb
    · rcases hx with ha | hb
      · by_cases hxE : x = eBlk
        · subst x; rw [PMem.single_self] at ha; cases ha; exact hme1
        · simp [PMem.single, hxE] at ha
      · have hneB : x ≠ b := by
          intro hEq; subst x
          rcases hH.1 b with ha | hF
          · rw [PMem.union_none] at ha; simp [PMem.single] at ha
          · rw [hF] at hb; cases hb
        have hfree_ne : m1.blocks x = m.blocks x := by
          unfold Mem.free at hfree
          rw [hmb] at hfree
          simp only [hkind, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfree
          rw [← hfree]; simp [hneB]
        rw [hfree_ne]; exact hH.2 x bx (.inr hb)
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad; exact hub _ m os hbad ⟨b, rfl, hopen⟩
  · intro ret m' os' hext
    obtain ⟨hos, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "fclose" = fn at hstep
    generalize ha : [Val.ptr b 0] = args' at hstep
    cases hstep with
    | fclose_ok b0 _ _ _ _ hfree _ =>
      injection ha with h1; injection h1 with hb; subst b0
      obtain ⟨_, hH1⟩ := hH_after_free hfree
      exact hk _ _ _ (PMem.single eBlk eblk) ⟨⟨_, rfl⟩, sep_emp_right.mpr ⟨eblk, rfl, hest⟩⟩ hH1
    | fclose_error b0 _ m1 _ _ e he _ hfree _ herr =>
      injection ha with h1; injection h1 with hb; subst b0
      obtain ⟨hme1, hH1⟩ := hH_after_free hfree
      obtain ⟨eblk', hmb', hest', hother⟩ := hest.writeErrno hos hme1 he.1 he.2 herr
      exact hk _ _ _ (PMem.single eBlk eblk') ⟨⟨_, rfl⟩, sep_emp_right.mpr ⟨eblk', rfl, hest'⟩⟩
        (holds_update_errno_single hH1 hmb' hother)
    | _ => exact absurd hfn (by decide)

private theorem readVal_stat_mtime_errno {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {bytes : List MemByte} {sec : BitVec IntKind.i64.bits} {preBytes postBytes : List MemByte}
    (hb : m.blocks b = some blk)
    (hsize : blk.size = 144) (halign : blk.align = 8)
    (hbytes : bytes = preBytes ++ Mem.encodeInt .i64 sec ++ postBytes)
    (hpre : preBytes.length = 88) (hpost : postBytes.length = 48)
    (hwr : m.writeBytes b 0 bytes = some m')
    (hb' : m'.blocks b = some blk') :
    ∀ m1, m1.blocks b = some blk' →
      readVal tags m1 b (Int64.ofInt 88) tvSecTy = some (.int .i64 sec) := by
  have hencLen : (Mem.encodeInt .i64 sec).length = 8 := by rw [C99.Proof.encodeInt_length]; rfl
  have hlen : bytes.length = 144 := by
    rw [hbytes, List.length_append, List.length_append, hpre, hencLen, hpost]
  have hblkEq := writeBytes_blocks_eq hb hwr
  rw [hb', Option.some.injEq] at hblkEq; subst blk'
  intro m1 hm1
  have h88 : (Int64.ofInt 88).toInt = 88 := by decide
  have h88nat : (Int64.ofInt 88).toInt.toNat = 88 := by decide
  have hal : Mem.isAligned { blk with bytes := (fun i =>
      if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + bytes.length then
        bytes[i - (Int64.toInt 0).toNat]?.getD .undef
      else blk.bytes i) } (Int64.ofInt 88) IntKind.i64.align = true := by
    rw [isAligned_iff]
    refine ⟨by rw [h88]; omega, by decide, ?_⟩
    have hbase : blk.baseAddr.toNat % 8 = 0 := halign ▸ blk.baseAligned
    rw [h88nat]; change (blk.baseAddr.toNat + 88) % 8 = 0; omega
  have hin : Mem.inBounds { blk with bytes := (fun i =>
      if (Int64.toInt 0).toNat ≤ i ∧ i < (Int64.toInt 0).toNat + bytes.length then
        bytes[i - (Int64.toInt 0).toNat]?.getD .undef
      else blk.bytes i) } (Int64.ofInt 88) IntKind.i64.bytes = true := by
    rw [inBounds_iff]; refine ⟨by rw [h88]; omega, ?_⟩; rw [h88nat, hsize]; decide
  have hrb : m1.readBytes b (Int64.ofInt 88) IntKind.i64.bytes = some (Mem.encodeInt .i64 sec) := by
    rw [readBytes_of_bounds hm1 hin]
    congr 1; apply List.ext_getElem
    · simp only [List.length_map, List.length_range, hencLen]; rfl
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Int64.toInt_zero, Int.toNat_zero,
        Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and, h88nat]
      have hi8 : i < 8 := by simpa [hencLen] using hi2
      have hlt144 : 88 + i < bytes.length := by omega
      simp only [hlt144, ↓reduceIte]
      have hget : bytes[88 + i]? = some (Mem.encodeInt .i64 sec)[i] := by
        rw [List.getElem?_eq_getElem hlt144]; congr 1
        have h1 : preBytes.length ≤ 88 + i := by omega
        have h2 : 88 + i - preBytes.length < (Mem.encodeInt .i64 sec).length := by omega
        simp only [hbytes, List.append_assoc]
        rw [List.getElem_append_right h1, List.getElem_append_left h2]
        congr 1; omega
      rw [hget]; rfl
  unfold readVal
  simp only [CTy.unqual, CTy.intKind?, hm1, hal, hrb, guard_true, bind, Option.bind,
    pure, Pure.pure, C99.Proof.decodeInt_encodeInt]

/-- `stat(fname, &st)` owning `ErrnoSlot eBlk eblk0` and `statBufL`, reading `fname` via
`QueryStr eBlk eblk0 F`. -/
def statErrnoSpec (eBlk : BlockId) (eblk0 : Block) : FnSpec where
  paramTys := [strP, statP]
  retTy := .int .i32
  ghost := StatOptG
  pre := fun g args h =>
    args = [.ptr g.fb (Int64.ofInt g.fo), .ptr g.sb 0] ∧
    sepList [ErrnoSlot eBlk eblk0, statBufL g.sb none] h
  ro := fun g _ F => QueryStr eBlk eblk0 F g.fb g.fo g.fn
  post := fun g _ rv h =>
    (rv = .int .i32 0 ∧ ∃ sec, sepList [ErrnoSlot eBlk eblk0, statBufL g.sb (some sec)] h) ∨
    (∃ r : BitVec 32, rv = .int .i32 r ∧ r ≠ 0 ∧ sepList [ErrnoSlot eBlk eblk0, statBufL g.sb none] h)

theorem stat_errnoSlot_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId} {eblk0 : Block}
    (hsz0 : eblk0.size = 4)
    (hnfn : prog.fns "stat" = none)
    (hok : ∀ args m os ret m' os', ext "stat" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ Stdio.Step isOpen "stat" args m os ret m' os')
    (hub : ∀ args m os, ext "stat" args m os .ub →
      ¬ Stdio.ValidCall isOpen "stat" args m) (n : Nat) :
    FnValid prog cfg ext G n "stat" (statErrnoSpec eBlk eblk0) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨h1, h2, hd12, rfl, ⟨eblk, rfl, hest⟩, hl2⟩ := hl
  have hsb : statBufL g.sb none h2 := by simpa [sepList, sep_emp_right] using hl2
  obtain ⟨sblk, rfl, hkind, hperm, hsize, halign, _⟩ := hsb
  have hne : g.sb ≠ eBlk := by
    intro hEq
    rcases hd12 g.sb with ha | hb
    · simp [PMem.single, hEq] at ha
    · simp [PMem.single] at hb
  have hmbE : m.blocks eBlk = some eblk :=
    hH.2 eBlk eblk (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _))))
  have hmb : m.blocks g.sb = some sblk :=
    hH.2 g.sb sblk (.inl (PMem.union_some.mpr (.inr ⟨by simp [PMem.single, hne], PMem.single_self _ _⟩)))
  have hcs : C99.Spec.CString m (.ptr g.fb (Int64.ofInt g.fo)) :=
    cString_of_queryStr_errnoSlot hsz0 hest hmbE (fun x bx hx => hH.2 x bx (.inr hx)) hro
  have hwrable : C99.Spec.Writable m (.ptr g.sb 0) 144 := by
    refine ⟨g.sb, 0, sblk, rfl, hmb, hperm, ?_⟩
    rw [inBounds_iff]; simp only [Int64.toInt_zero, Int.toNat_zero, Nat.zero_add, hsize]
    exact ⟨Int.le_refl 0, Nat.le_refl 144⟩
  have hH_wrStat : ∀ {m1 sblk1 bytes}, m.writeBytes g.sb 0 bytes = some m1 →
      m1.blocks g.sb = some sblk1 →
      m1.blocks eBlk = some eblk ∧
      PMem.Disj (PMem.single eBlk eblk) (PMem.single g.sb sblk1) ∧
      Holds m1 (PMem.union (PMem.single eBlk eblk) (PMem.single g.sb sblk1)) F := by
    intro m1 sblk1 bytes hwr hb1
    have hme1 : m1.blocks eBlk = some eblk := (writeBytes_blocks_ne hwr hne.symm).trans hmbE
    have hd1 : PMem.Disj (PMem.single eBlk eblk) (PMem.single g.sb sblk1) := by
      intro x; by_cases hx : x = eBlk
      · subst x; exact .inr (by simp [PMem.single, hne.symm])
      · exact .inl (by simp [PMem.single, hx])
    refine ⟨hme1, hd1, ?_, ?_⟩
    · intro x
      by_cases hx : x = g.sb
      · subst x
        rcases hH.1 g.sb with ha | hb
        · rw [PMem.union_none] at ha; simp [PMem.single] at ha
        · exact .inr hb
      · rcases hH.1 x with ha | hb
        · rw [PMem.union_none] at ha
          exact .inl (PMem.union_none.mpr ⟨ha.1, by simp [PMem.single, hx]⟩)
        · exact .inr hb
    · intro x bx hmem
      rcases hmem with hU | hF
      · rcases PMem.union_some.mp hU with hE | ⟨_, hS⟩
        · by_cases hx : x = eBlk
          · subst x; rw [PMem.single_self] at hE; cases hE; exact hme1
          · simp [PMem.single, hx] at hE
        · by_cases hx : x = g.sb
          · subst x; rw [PMem.single_self] at hS; cases hS; exact hb1
          · simp [PMem.single, hx] at hS
      · have hneS : x ≠ g.sb := by
          intro hEq; subst x
          rcases hH.1 g.sb with ha | hF0
          · rw [PMem.union_none] at ha; simp [PMem.single] at ha
          · rw [hF0] at hF; cases hF
        rw [writeBytes_blocks_ne hwr hneS]; exact hH.2 x bx (.inr hF)
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad; exact hub _ m os hbad ⟨hcs, ⟨g.sb, 0, rfl, hwrable⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, hstep⟩ := hok _ _ _ _ _ _ hext
    generalize hfn : "stat" = fn at hstep
    generalize ha : [Val.ptr g.fb (Int64.ofInt g.fo), Val.ptr g.sb 0] = args' at hstep
    cases hstep with
    | stat_ok _ sb0 so0 _ _ _ bytes _ _ _ htime hwr =>
      injection ha with _ h2; injection h2 with h3; injection h3 with hsbEq hso
      subst sb0
      have hwr' : m.writeBytes g.sb 0 bytes = some m' := hso ▸ hwr
      obtain ⟨preB, postB, sec, hbytes, hpreB, hpostB⟩ := htime
      have hb' := writeBytes_blocks_eq hmb hwr'
      obtain ⟨_, hd', hH'⟩ := hH_wrStat hwr' hb'
      refine hk _ _ _ _ (.inl ⟨rfl, sec, PMem.single eBlk eblk, _, hd', rfl,
        ⟨eblk, rfl, hest⟩, sep_emp_right.mpr ⟨_, rfl, hkind, hperm, hsize, halign,
          fun sec' hEq tags' m1 hm1 => by
            cases hEq
            exact readVal_stat_mtime_errno hmb hsize halign hbytes hpreB hpostB hwr' hb' m1 hm1⟩⟩) hH'
    | stat_error _ sb0 so0 _ m1 _ _ e he _ _ bytes _ hwr herr =>
      injection ha with _ h2; injection h2 with h3; injection h3 with hsbEq hso
      subst sb0
      have hwr' : m.writeBytes g.sb 0 bytes = some m1 := hso ▸ hwr
      have hb1 := writeBytes_blocks_eq hmb hwr'
      obtain ⟨hme1, hd1, hH1⟩ := hH_wrStat hwr' hb1
      obtain ⟨eblk', hmb', hest', hother⟩ := hest.writeErrno hos hme1 he.1 he.2 herr
      obtain ⟨hd2, hH2⟩ := holds_update_errno_pair hd1 hH1 hmb' hother
      refine hk _ _ _ _ (.inr ⟨BitVec.ofInt 32 (-1), rfl, by decide,
        PMem.single eBlk eblk', _, hd2, rfl, ⟨eblk', rfl, hest'⟩,
        sep_emp_right.mpr ⟨_, rfl, hkind, hperm, hsize, halign, fun _ h => by cases h⟩⟩) hH2
    | stat_error_unchanged _ _ _ _ _ _ _ _ herr =>
      rcases herr with rfl | ⟨e, hpos, hlt, hwr⟩
      · exact hk _ _ _ _ (.inr ⟨BitVec.ofInt 32 (-1), rfl, by decide,
          PMem.single eBlk eblk, PMem.single g.sb sblk, hd12, rfl, ⟨eblk, rfl, hest⟩,
          sep_emp_right.mpr ⟨sblk, rfl, hkind, hperm, hsize, halign, fun _ h => by cases h⟩⟩) hH
      · obtain ⟨eblk', hmb', hest', hother⟩ := hest.writeErrno hos hmbE hpos hlt hwr
        obtain ⟨hd2, hH2⟩ := holds_update_errno_pair hd12 hH hmb' hother
        exact hk _ _ _ _ (.inr ⟨BitVec.ofInt 32 (-1), rfl, by decide,
          PMem.single eBlk eblk', PMem.single g.sb sblk, hd2, rfl, ⟨eblk', rfl, hest'⟩,
          sep_emp_right.mpr ⟨sblk, rfl, hkind, hperm, hsize, halign, fun _ h => by cases h⟩⟩) hH2
    | _ => exact absurd hfn (by decide)

/-! ## 4. `psl_load_file`, `insert_file`, and `psl_latest` with Owned `ErrnoSlot` -/

/-- `psl_load_file` spec owning `ErrnoSlot eBlk eblk0` and taking `fname` via `QueryStr`. -/
def pslLoadFileErrnoSpec (eBlk : BlockId) (eblk0 : Block) (tags : TypeEnv) : FnSpec where
  paramTys := [strP]
  retTy := .ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))
  ghost := Option StrG
  pre := fun g args h =>
    (match g with | none => args = [.null] | some sg => args = [.ptr sg.b (Int64.ofInt sg.o)]) ∧
    sepList [ErrnoSlot eBlk eblk0] h
  ro := fun g _ F =>
    match g with
    | none => True
    | some sg => QueryStr eBlk eblk0 F sg.b sg.o sg.n
  post := fun _ _ rv h =>
    (rv = .null ∧ sepList [ErrnoSlot eBlk eblk0] h) ∨
    (∃ cb, rv = .ptr cb 0 ∧ sepList [ErrnoSlot eBlk eblk0, OwnedLoadedCtx tags cb] h)

def loadFileErrnoSpecs (isOpen : Stdio.OpenStream) (eBlk : BlockId) (eblk0 : Block)
    (tags : TypeEnv) : List (String × FnSpec) :=
  [("fopen", fopenLitErrnoSpec isOpen eBlk eblk0),
   ("psl_load_fp", pslLoadFpErrnoSpec isOpen eBlk eblk0 tags),
   ("fclose", fcloseErrnoSpec isOpen eBlk eblk0)]

def loadFileErrnoΓ (isOpen : Stdio.OpenStream) (eBlk : BlockId) (eblk0 : Block)
    (tags : TypeEnv) : SpecTable :=
  fun f => (loadFileErrnoSpecs isOpen eBlk eblk0 tags).lookup f

set_option maxHeartbeats 1500000 in
theorem psl_load_file_errno_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {isOpen : Stdio.OpenStream} {eBlk : BlockId} {eblk0 : Block}
    (hL : LoadFileLinked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (loadFileErrnoΓ isOpen eBlk eblk0 prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_load_file" pslTU_fn_psl_load_file
      (pslLoadFileErrnoSpec eBlk eblk0 prog.tags) := by
  have hp_fopen := hL.proto_fopen
  have hp_load := hL.proto_psl_load_fp
  have hp_fclose := hL.proto_fclose
  have he_fopen := hL.no_enum "fopen" (by simp [loadFileCallees])
  have he_load := hL.no_enum "psl_load_fp" (by simp [loadFileCallees])
  have he_fclose := hL.no_enum "fclose" (by simp [loadFileCallees])
  have hu_fopen := hL.unbound "fopen" (by simp [loadFileCallees])
  have hu_load := hL.unbound "psl_load_fp" (by simp [loadFileCallees])
  have hu_fclose := hL.unbound "fclose" (by simp [loadFileCallees])
  c_intro
  cases g with
  | none =>
    obtain ⟨rfl, hl⟩ := hpre
    refine body_enter (atoms0 := [ErrnoSlot eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
  | some sg =>
    obtain ⟨fb, fo, fn⟩ := sg
    obtain ⟨rfl, hl⟩ := hpre
    have hQStr : QueryStr eBlk eblk0 F fb fo fn := hro
    refine body_enter (atoms0 := [ErrnoSlot eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    -- Allocate `fp`, `psl = NULL`, pass `if (!fname)`, call `fopen(fname, "rb")`
    c_steps
    c_fn_name []
    iterate 3 c_step_core
    refine SafeN.str_lit_cstr (str := "rb") (by decide) hS ?_
    intro bRb m2 hS
    c_steps
    -- Atoms: 0:roStrLit bRb "rb", 1:bPsl, 2:bFp, 3:bFname, 4:ErrnoSlot
    c_call_lend [4, 0] (⟨fb, fo, fn, bRb, "rb"⟩ : FopenLitG)
      (fun _ hl => ⟨rfl, by dsimp only; intro j hj; match j with | 0 => decide | 1 => decide | j + 2 => exact absurd hj (by change ¬ j + 2 < 2; omega), hl⟩)
      (fun _ _ hsub => hQStr.mono hsub)
    obtain ⟨wFo, hFoPost, hre⟩ := hS.head_elim
    rcases hFoPost with ⟨rfl, hlErr⟩ | ⟨bFp, rfl, hlTok⟩
    · replace hS := St.flat_head (hre _ hlErr)
      clear hre hlErr; simp only [List.cons_append, List.nil_append] at hS
      c_steps
      c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
    · replace hS := St.flat_head (hre _ hlTok)
      clear hre hlTok; simp only [List.cons_append, List.nil_append] at hS
      -- Atoms: 0:ErrnoSlot, 1:streamTok bFp, 2:slot bPsl, 3:slot bFpSlot, 4:slot bFname
      c_steps
      c_fn_name []
      c_steps
      c_call_lend [0] (some bFp) (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hl2 _ => streamTok_fStream hl2 (i := 0) rfl (fun x bx hx => PMem.union_some.mpr (.inl hx)))
      obtain ⟨wLd, hLdPost, hre⟩ := hS.head_elim
      rcases hLdPost with ⟨rfl, hlErr⟩ | ⟨cb, rfl, hlCtx⟩
      · replace hS := St.flat_head (hre _ hlErr)
        clear hre hlErr; simp only [List.cons_append, List.nil_append] at hS
        -- Atoms: 0:ErrnoSlot, 1:streamTok bFp, 2:slot bPsl, 3:slot bFpSlot, 4:slot bFname
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [0, 1] bFp (fun _ hl => ⟨rfl, hl⟩) (fun _ _ _ => trivial)
        obtain ⟨wCl, ⟨_, hlErr2⟩, hre⟩ := hS.head_elim
        replace hS := St.flat_head (hre _ hlErr2)
        clear hre hlErr2; simp only [List.cons_append, List.nil_append] at hS
        c_steps
        c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
      · replace hS := St.flat_head (hre _ hlCtx)
        clear hre hlCtx; simp only [List.cons_append, List.nil_append] at hS
        -- Atoms: 0:ErrnoSlot, 1:OwnedLoadedCtx cb, 2:streamTok bFp, 3:slot bPsl, 4:slot bFpSlot, 5:slot bFname
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [0, 2] bFp (fun _ hl => ⟨rfl, hl⟩) (fun _ _ _ => trivial)
        obtain ⟨wCl, ⟨_, hlErr2⟩, hre⟩ := hS.head_elim
        replace hS := St.flat_head (hre _ hlErr2)
        clear hre hlErr2; simp only [List.cons_append, List.nil_append] at hS
        c_steps
        c_exit (fun _ hl => .inr ⟨cb, rfl, hl⟩)

/-- Valid file slots in `psl_fname[0..cnt]` and `psl_mtime[0..cnt]` with `QueryStr eBlk eblk0 F`. -/
def ValidFileSlotsErrno (eBlk : BlockId) (eblk0 : Block) (F : PMem) (cnt : Nat)
    (fnVals mtVals : Nat → Option Val) : Prop :=
  (∀ i, i < cnt → ∃ fb fo fn, fnVals i = some (.ptr fb (Int64.ofInt fo)) ∧
    QueryStr eBlk eblk0 F fb fo fn) ∧
  (∀ i, i < cnt → ∃ t : BitVec 64, mtVals i = some (.int .i64 t))

/-- `insert_file` spec owning `ErrnoSlot eBlk eblk0` and taking `fname` via `QueryStr`. -/
def insertFileErrnoSpec (eBlk : BlockId) (eblk0 : Block) (tags : TypeEnv) : FnSpec where
  paramTys := [strP, .ptr strP, .ptr timeT, .int .i32]
  retTy := .int .i32
  ghost := InsertFileG
  pre := fun g args h =>
    args = [match g.fname? with | none => .null | some sg => .ptr sg.b (Int64.ofInt sg.o),
            .ptr g.bFn 0, .ptr g.bMt 0, .int .i32 (BitVec.ofInt 32 (g.cnt : Int))] ∧
    g.cnt < 3 ∧
    sepList [ErrnoSlot eBlk eblk0,
             arr tags .stack g.bFn strP 3 g.fnVals,
             arr tags .stack g.bMt timeT 3 g.mtVals] h
  ro := fun g _ F =>
    ValidFileSlotsErrno eBlk eblk0 F g.cnt g.fnVals g.mtVals ∧
    match g.fname? with
    | none => True
    | some sg => QueryStr eBlk eblk0 F sg.b sg.o sg.n
  post := fun g _ rv h =>
    ∃ (cnt' : Nat) (fnVals' mtVals' : Nat → Option Val),
      rv = .int .i32 (BitVec.ofInt 32 (cnt' : Int)) ∧
      g.cnt ≤ cnt' ∧ cnt' ≤ g.cnt + 1 ∧
      (∀ F, ValidFileSlotsErrno eBlk eblk0 F g.cnt g.fnVals g.mtVals →
        (match g.fname? with | none => True | some sg => QueryStr eBlk eblk0 F sg.b sg.o sg.n) →
        ValidFileSlotsErrno eBlk eblk0 F cnt' fnVals' mtVals') ∧
      sepList [ErrnoSlot eBlk eblk0,
               arr tags .stack g.bFn strP 3 fnVals',
               arr tags .stack g.bMt timeT 3 mtVals'] h

private structure InsSortLoopErrno (eBlk : BlockId) (eblk0 : Block) (cnt : Nat)
    (fn0 mt0 : Nat → Option Val) (fb : BlockId) (fo : Int) (fn : Nat) where
  it : Int
  fnVals : Nat → Option Val
  mtVals : Nat → Option Val
  hitLo : -1 ≤ it
  hitHi : it + 1 < cnt + 1
  hvalid : ∀ F', ValidFileSlotsErrno eBlk eblk0 F' cnt fn0 mt0 → QueryStr eBlk eblk0 F' fb fo fn →
    ValidFileSlotsErrno eBlk eblk0 F' (cnt + 1) fnVals mtVals

private theorem insert_file_errno_read_first_byte {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {n i : Nat} {eBlk fb : BlockId} {eblk0 : Block} {fo : Int} {fn : Nat}
    {atoms : List HProp} {F : PMem} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {kc : Cont}
    (hsz0 : eblk0.size = 4)
    (hS : St m atoms F) (hi : nth? atoms i = some (ErrnoSlot eBlk eblk0))
    (hqs : QueryStr eBlk eblk0 F fb fo fn) (hmods : mods = [])
    (hk : ∀ c : BitVec 8,
      SafeN prog cfg ext n (.running (.expr (.ret (.rval (.int .i8 c) (.int .i8)) fs) ctx mods)
        env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr fb (Int64.ofInt fo)) strP) (.derefF .rval :: fs)) ctx mods)
        env blks m os kc) := by
  subst hmods
  have hblk_str : ∃ blk sn', m.blocks fb = some blk ∧ StrBlk blk fo.toNat sn' := by
    rcases hqs.cases with ⟨_, _, blk, hFb, hsb⟩ | ⟨hEq, hsb0⟩
    · obtain ⟨_, _, hH⟩ := hS
      exact ⟨blk, fn, hH.2 fb blk (.inr hFb), hsb⟩
    · subst fb
      obtain ⟨_, _, ⟨eblk, rfl, hest⟩, _, _, hH⟩ := hS.focus hi
      have hmbE : m.blocks eBlk = some eblk :=
        hH.block (PMem.union_some.mpr (.inl (PMem.single_self _ _)))
      have hlt4 : fo.toNat < 4 := by have := hsb0.1; omega
      obtain ⟨sn', hsb', _⟩ := hest.strBlk_of_lt4 hlt4 ⟨fn, hsb0⟩
      exact ⟨eblk, sn', hmbE, hsb'⟩
  obtain ⟨blk, sn', hbm, hsb⟩ := hblk_str
  have hto : (Int64.ofInt fo).toInt = fo :=
    ofInt_off_toInt (n := blk.size) hqs.nonneg (by have := hsb.1; omega) blk.sizeLt
  have hbyte : ∃ u : UInt8, blk.bytes fo.toNat = .byte u := by
    by_cases hfn0 : sn' = 0
    · subst hfn0; exact ⟨0, by simpa using hsb.2.2⟩
    · obtain ⟨u, hu, _⟩ := hsb.2.1 0 (by omega); exact ⟨u, by simpa using hu⟩
  obtain ⟨u, hu⟩ := hbyte
  have hin : Mem.inBounds blk (Int64.ofInt fo) 1 = true := by
    rw [inBounds_iff, hto]; have := hsb.1; have := hqs.nonneg; omega
  have hrb : m.readBytes fb (Int64.ofInt fo) 1 = some [.byte u] := by
    rw [readBytes_of_bounds hbm hin]; simp [hto, hu]
  have hrd : readVal prog.tags m fb (Int64.ofInt fo) (.const_ (.int .i8)) =
      some (.int .i8 (BitVec.ofNat 8 u.toNat)) := by
    have hal : Mem.isAligned blk (Int64.ofInt fo) IntKind.i8.align = true :=
      isAligned_one (by rw [hto]; exact hqs.nonneg)
    have hbytes : IntKind.i8.bytes = 1 := rfl
    have hdec : Mem.decodeInt .i8 [.byte u] = some (BitVec.ofNat IntKind.i8.bits u.toNat) := by
      simp [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits, guard]
    unfold readVal
    simp only [CTy.intKind?, CTy.unqual, hbm, hal, guard_true, hbytes, hrb, hdec,
      bind, Option.bind, pure, Pure.pure]
    rfl
  refine SafeN.of_exprPure ?_ (hk (BitVec.ofNat 8 u.toNat))
  unfold stepExprPure
  simp only [CTy.unqual, readPlace, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
    hrd, CTy.decay, Option.map_some, bind, Option.bind, pure, Pure.pure]

private theorem body_exit_i32_errno {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {S : FnSpec} {g : S.ghost} {args : List Val} {F : PMem} {n : Nat}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx}
    {k : Cont} {m' : Mem} {os' : OSState} {atoms : List HProp}
    {x : BitVec 32}
    (hk : ∀ rv m' os' h', S.post g args rv h' → Holds m' h' F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k))
    (hrt : S.retTy = .int .i32)
    (hS : St m' atoms F)
    (hpost : ∀ h, sepList atoms h → S.post g args (.int .i32 x) h) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (ofIntCast .i32 (if IntKind.i32.signed = true then @BitVec.toInt IntKind.i32.bits x else (@BitVec.toNat IntKind.i32.bits x : Int))) (.int .i32)) fs) ctx []) env blks m' os' k) := by
  have heq : ofIntCast .i32 (if IntKind.i32.signed = true then @BitVec.toInt IntKind.i32.bits x else (@BitVec.toNat IntKind.i32.bits x : Int)) = .int .i32 x := by
    simp only [IntKind.signed, ↓reduceIte, ofIntCast]
    exact congrArg (Val.int .i32) BitVec.ofInt_toInt
  rw [heq, ← hrt]
  exact body_exit hk hS hpost

set_option maxHeartbeats 2500000 in
theorem insert_file_errno_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId} {eblk0 : Block} (hsz0 : eblk0.size = 4)
    (hL : InsertFileLinked prog G) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (fun f => if f = "stat" then some (statErrnoSpec eBlk eblk0) else none) n) :
    BodyValid prog strictC17 ext G n "insert_file" pslTU_fn_insert_file
      (insertFileErrnoSpec eBlk eblk0 prog.tags) := by
  have hp_stat := hL.proto_stat
  have he_stat := hL.no_enum_stat
  have he_ft := hL.no_enum_ft
  have hu_stat := hL.unbound_stat
  obtain ⟨bFt, ftVal, hftLook, hftG⟩ := hL.file_time
  c_intro
  obtain ⟨fname?, bFn, fnVals, bMt, mtVals, cnt⟩ := g
  obtain ⟨rfl, hcntLt, hl⟩ := hpre
  dsimp only at hcntLt
  obtain ⟨hValid0, hFnameRo⟩ := hro
  have hftF : FVal prog.tags F bFt timeT (.int .i64 ftVal) := hftG.mono hG
  have hcntToInt : (BitVec.ofInt 32 (cnt : Int)).toInt = (cnt : Int) :=
    ofInt32_toInt_of_range (by omega)
  refine body_enter (atoms0 := [ErrnoSlot eBlk eblk0,
      arr prog.tags .stack bFn strP 3 fnVals,
      arr prog.tags .stack bMt timeT 3 mtVals]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  refine SafeN.decl_statBufL rfl rfl hL.stat_size hL.stat_align hS ?_
  intro mSt hS
  let bSt : BlockId := m1.nextBlock
  c_steps
  -- Atoms: 0:slot bIt, 1:statBufL bSt none, 2:slot bN, 3:slot bMtP, 4:slot bFnP, 5:slot bFname,
  --        6:ErrnoSlot, 7:arr bFn, 8:arr bMt
  cases fname? with
  | none =>
    c_steps
    dsimp only [unwindReturn, Cont.topRetTy]
    have hS' := (hS.pops (PopSlots.cons (i := 0) rfl (PopSlots.cons_statBufL (i := 0) rfl PopSlots.nil))).pops
      (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
        (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil))))
    exact body_exit_i32_errno hk rfl hS' (fun _ hl => ⟨cnt, fnVals, mtVals, rfl, Nat.le_refl _,
      Nat.le_succ _, fun _ hv _ => hv, hl⟩)
  | some sg =>
    obtain ⟨fb, fo, fn⟩ := sg
    dsimp only at hS hFnameRo
    c_steps
    refine insert_file_errno_read_first_byte hsz0 hS (i := 6) rfl hFnameRo rfl ?_
    intro c0
    c_steps
    · -- `*fname != 0`: call `stat(fname, &st)` consuming `[ErrnoSlot (6), statBufL (1)]`
      c_fn_name []
      c_steps
      c_call_lend [6, 1] (⟨fb, fo, fn, bSt⟩ : StatOptG)
        (fun _ hl => ⟨rfl, hl⟩)
        (fun _ _ hsub => hFnameRo.mono hsub)
      obtain ⟨wSt, hStPost, hre⟩ := hS.head_elim
      rcases hStPost with ⟨rfl, sec, hStOk⟩ | ⟨rSt, rfl, hrStNe, hStFail⟩
      · replace hS := St.flat_head (hre _ hStOk)
        clear hre; simp only [removeAt, List.cons_append, List.nil_append] at hS
        -- Atoms: 0:ErrnoSlot, 1:statBufL bSt (some sec), 2:slot bIt, 3:slot bN, 4:slot bMtP,
        --        5:slot bFnP, 6:slot bFname, 7:arr bFn, 8:arr bMt
        c_steps
        refine SafeN.statBufL_read_tv_sec hS (i := 1) rfl hL.stat_mtim hL.timespec_sec
          (by simp [ModSet.conflicts]) ?_
        c_steps
        c_read_global hftF
        c_steps
        · -- `sec > _psl_file_time`: store and insertion sort
          c_steps
          refine SafeN.statBufL_read_tv_sec hS (i := 1) rfl hL.stat_mtim hL.timespec_sec
            (by
              have hneN : m.nextBlock + 1 + 1 + 1 ≠ m1.nextBlock :=
                st_block_ne hS (i := 3) (j := 1) rfl rfl isBlock_slot isBlock_statBufL (by decide)
              simp only [ModSet.conflicts, List.any_cons, List.any_nil,
                beq_false_of_ne hneN, Bool.false_and, Bool.or_false]) ?_
          have hcnt1ToInt : (BitVec.ofInt 32 ((BitVec.ofInt 32 (cnt : Int)).toInt + 1)).toInt =
              ((cnt + 1 : Nat) : Int) := by
            rw [hcntToInt]; push_cast; exact ofInt32_toInt_of_range (by omega)
          have h2ToInt : (BitVec.ofInt 32 2).toInt = 2 := by decide
          c_steps <;> try (rw [hcnt1ToInt, h2ToInt]; omega)
          have hcnt1Eq : BitVec.ofInt 32 ((BitVec.ofInt 32 (cnt : Int)).toInt + 1) =
              BitVec.ofInt 32 ((cnt + 1 : Nat) : Int) := by
            rw [hcntToInt]; push_cast; rfl
          have hcntIdx : (BitVec.ofInt 32 (cnt : Int)).toInt.toNat = cnt := by
            rw [hcntToInt]; exact Int.toNat_natCast cnt
          simp only [hcnt1Eq, hcntIdx] at hS
          have hValidInit : ∀ F', ValidFileSlotsErrno eBlk eblk0 F' cnt fnVals mtVals →
              QueryStr eBlk eblk0 F' fb fo fn →
              ValidFileSlotsErrno eBlk eblk0 F' (cnt + 1)
                (setAt fnVals cnt (some (.ptr fb (Int64.ofInt fo))))
                (setAt mtVals cnt (some (.int .i64 sec))) := by
            intro F' hv hf
            refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · by_cases hiEq : i = cnt
              · subst hiEq; exact ⟨fb, fo, fn, setAt_same _ _ _, hf⟩
              · rw [setAt_ne _ _ hiEq]; exact hv.1 i (by omega)
            · by_cases hiEq : i = cnt
              · subst hiEq; exact ⟨sec, setAt_same _ _ _⟩
              · rw [setAt_ne _ _ hiEq]; exact hv.2 i (by omega)
          have hcnt1ToInt' : (BitVec.ofInt 32 ((cnt + 1 : Nat) : Int)).toInt = ((cnt + 1 : Nat) : Int) :=
            ofInt32_toInt_of_range (by omega)
          have hitInit1 : BitVec.ofInt 32 ((BitVec.ofInt 32 ((cnt + 1 : Nat) : Int)).toInt - (BitVec.ofInt 32 2).toInt) =
              BitVec.ofInt 32 ((cnt : Int) - 1) := by
            rw [hcnt1ToInt', h2ToInt]; congr 1; omega
          have hitInit2 : BitVec.ofInt 32 ((BitVec.ofInt 32 ((cnt + 1 : Nat) : Int)).toInt - 2) =
              BitVec.ofInt 32 ((cnt : Int) - 1) := by
            rw [hcnt1ToInt']; congr 1; omega
          try rw [hitInit1] at hS
          try rw [hitInit2] at hS
          simp only [BitVec.ofInt_toInt] at hS
          c_loop (fun (a : InsSortLoopErrno eBlk eblk0 cnt fnVals mtVals fb fo fn) =>
            [ErrnoSlot eBlk eblk0,
             statBufL bSt (some sec),
             slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 a.it))),
             slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 ((cnt + 1 : Nat) : Int)))),
             slot prog.tags .stack _ (.ptr timeT) (some (.ptr bMt 0)),
             slot prog.tags .stack _ (.ptr strP) (some (.ptr bFn 0)),
             slot prog.tags .stack _ strP (some (.ptr fb (Int64.ofInt fo))),
             arr prog.tags .stack bFn strP 3 a.fnVals,
             arr prog.tags .stack bMt timeT 3 a.mtVals])
            ⟨(cnt : Int) - 1,
             setAt fnVals cnt (some (.ptr fb (Int64.ofInt fo))),
             setAt mtVals cnt (some (.int .i64 sec)),
             by omega, by omega, hValidInit⟩
          obtain ⟨itV, fnL, mtL, hitLo, hitHi, hvalidL⟩ := a
          dsimp only at hS
          have hitToInt : (BitVec.ofInt 32 itV).toInt = itV := ofInt32_toInt_of_range (by omega)
          c_step_core
          c_steps
          · have hitGe0 : 0 ≤ itV := by
              have hbmod : itV.bmod 4294967296 = itV := by simpa [BitVec.toInt_ofInt] using hitToInt
              omega
            have hitLt : itV.toNat < cnt + 1 := by omega
            have hValidCur := hvalidL F hValid0 hFnameRo
            obtain ⟨tIt, htIt⟩ := hValidCur.2 itV.toNat hitLt
            refine SafeN.statBufL_read_tv_sec hS (i := 1) rfl hL.stat_mtim hL.timespec_sec
              (by simp [ModSet.conflicts]) ?_
            c_steps
            refine SafeN.arr_index_read hS (i := 8) rfl rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
              (by omega) (by omega) rfl htIt ?_
            have h1ToInt : (BitVec.ofInt 32 1).toInt = 1 := by decide
            c_steps <;> try (rw [hitToInt, h1ToInt]; omega)
            · obtain ⟨fbi, foi, fni, hfnIt, _⟩ := hValidCur.1 itV.toNat hitLt
              c_steps <;> try (rw [hitToInt, h1ToInt]; omega)
              refine SafeN.arr_index_read hS (i := 7) rfl rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
                (by omega) (by omega) rfl hfnIt ?_
              c_steps <;> try (rw [hitToInt, h1ToInt]; omega)
              refine SafeN.arr_index_read hS (i := 8) rfl rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
                (by omega) (by omega) rfl htIt ?_
              c_steps <;> try (rw [hitToInt, h1ToInt]; omega)
              refine SafeN.statBufL_read_tv_sec hS (i := 1) rfl hL.stat_mtim hL.timespec_sec
                (by simp [ModSet.conflicts]) ?_
              c_steps
              have hit1Idx : (BitVec.ofInt 32 ((BitVec.ofInt 32 itV).toInt + (BitVec.ofInt 32 1).toInt)).toInt.toNat =
                  itV.toNat + 1 := by
                rw [hitToInt, h1ToInt, ofInt32_toInt_of_range (by omega)]; omega
              have hitIdx : (BitVec.ofInt 32 itV).toInt.toNat = itV.toNat := by rw [hitToInt]
              have hitDec : BitVec.ofInt 32 ((BitVec.ofInt 32 itV).toInt + -1) =
                  BitVec.ofInt 32 (itV - 1) := by rw [hitToInt]; rfl
              simp only [hit1Idx, hitIdx, hitDec, BitVec.ofInt_toInt, ← hfnIt, ← htIt] at hS
              have hValidNext : ∀ F', ValidFileSlotsErrno eBlk eblk0 F' cnt fnVals mtVals →
                  QueryStr eBlk eblk0 F' fb fo fn →
                  ValidFileSlotsErrno eBlk eblk0 F' (cnt + 1)
                    (setAt (setAt fnL (itV.toNat + 1) (fnL itV.toNat)) itV.toNat
                      (some (.ptr fb (Int64.ofInt fo))))
                    (setAt (setAt mtL (itV.toNat + 1) (mtL itV.toNat)) itV.toNat
                      (some (.int .i64 sec))) := by
                intro F' hv hf
                have hvc := hvalidL F' hv hf
                refine ⟨fun i hi => ?_, fun i hi => ?_⟩
                · by_cases h1 : i = itV.toNat
                  · subst h1; exact ⟨fb, fo, fn, setAt_same _ _ _, hf⟩
                  · rw [setAt_ne _ _ h1]
                    by_cases h2 : i = itV.toNat + 1
                    · subst h2; rw [setAt_same]; exact hvc.1 itV.toNat (by omega)
                    · rw [setAt_ne _ _ h2]; exact hvc.1 i hi
                · by_cases h1 : i = itV.toNat
                  · subst h1; exact ⟨sec, setAt_same _ _ _⟩
                  · rw [setAt_ne _ _ h1]
                    by_cases h2 : i = itV.toNat + 1
                    · subst h2; rw [setAt_same]; exact hvc.2 itV.toNat (by omega)
                    · rw [setAt_ne _ _ h2]; exact hvc.2 i hi
              exact ih ⟨itV - 1, _, _, by omega, by omega, hValidNext⟩ _ _ hS
            · c_steps
              dsimp only [unwindReturn, Cont.topRetTy]
              have hS' := (hS.pops (PopSlots.cons (i := 2) rfl (PopSlots.cons_statBufL (i := 1) rfl PopSlots.nil))).pops
                (PopSlots.cons (i := 1) rfl (PopSlots.cons (i := 1) rfl
                  (PopSlots.cons (i := 1) rfl (PopSlots.cons (i := 1) rfl PopSlots.nil))))
              exact body_exit_i32_errno hk rfl hS' (fun _ hl => ⟨cnt + 1, fnL, mtL, rfl, Nat.le_succ _,
                Nat.le_refl _, fun F' hv hf => hvalidL F' hv hf, hl⟩)
          · c_steps
            dsimp only [unwindReturn, Cont.topRetTy]
            have hS' := (hS.pops (PopSlots.cons (i := 2) rfl (PopSlots.cons_statBufL (i := 1) rfl PopSlots.nil))).pops
              (PopSlots.cons (i := 1) rfl (PopSlots.cons (i := 1) rfl
                (PopSlots.cons (i := 1) rfl (PopSlots.cons (i := 1) rfl PopSlots.nil))))
            exact body_exit_i32_errno hk rfl hS' (fun _ hl => ⟨cnt + 1, fnL, mtL, rfl, Nat.le_succ _,
              Nat.le_refl _, fun F' hv hf => hvalidL F' hv hf, hl⟩)
        · c_steps
          dsimp only [unwindReturn, Cont.topRetTy]
          have hS' := (hS.pops (PopSlots.cons (i := 2) rfl (PopSlots.cons_statBufL (i := 1) rfl PopSlots.nil))).pops
            (PopSlots.cons (i := 1) rfl (PopSlots.cons (i := 1) rfl
              (PopSlots.cons (i := 1) rfl (PopSlots.cons (i := 1) rfl PopSlots.nil))))
          exact body_exit_i32_errno hk rfl hS' (fun _ hl => ⟨cnt, fnVals, mtVals, rfl, Nat.le_refl _,
            Nat.le_succ _, fun _ hv _ => hv, hl⟩)
      · replace hS := St.flat_head (hre _ hStFail)
        clear hre; simp only [removeAt, List.cons_append, List.nil_append] at hS
        c_steps
        · exact absurd (BitVec.eq_of_toInt_eq (hc.trans (by decide))) hrStNe
        · c_steps
          dsimp only [unwindReturn, Cont.topRetTy]
          have hS' := (hS.pops (PopSlots.cons (i := 2) rfl (PopSlots.cons_statBufL (i := 1) rfl PopSlots.nil))).pops
            (PopSlots.cons (i := 1) rfl (PopSlots.cons (i := 1) rfl
              (PopSlots.cons (i := 1) rfl (PopSlots.cons (i := 1) rfl PopSlots.nil))))
          exact body_exit_i32_errno hk rfl hS' (fun _ hl => ⟨cnt, fnVals, mtVals, rfl, Nat.le_refl _,
            Nat.le_succ _, fun _ hv _ => hv, hl⟩)
    · c_steps
      dsimp only [unwindReturn, Cont.topRetTy]
      have hS' := (hS.pops (PopSlots.cons (i := 0) rfl (PopSlots.cons_statBufL (i := 0) rfl PopSlots.nil))).pops
        (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
          (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil))))
      exact body_exit_i32_errno hk rfl hS' (fun _ hl => ⟨cnt, fnVals, mtVals, rfl, Nat.le_refl _,
        Nat.le_succ _, fun _ hv _ => hv, hl⟩)

private theorem st_swap01 {m : Mem} {P Q : HProp} {rest : List HProp} {F : PMem}
    (hS : St m (P :: Q :: rest) F) : St m (Q :: P :: rest) F := by
  rcases hS with ⟨hTot, ⟨hA, hBC, hdA, rfl, hpA, hB, hC, hdBC, rfl, hpB, hpC⟩, hH⟩
  have hdAB : PMem.Disj hA hB := fun x =>
    (hdA x).imp id (fun h => (PMem.union_none.mp h).1)
  have hdAC : PMem.Disj hA hC := fun x =>
    (hdA x).imp id (fun h => (PMem.union_none.mp h).2)
  have hdB_AC : PMem.Disj hB (PMem.union hA hC) := fun x => by
    rcases hdBC x with hB' | hC'
    · exact .inl hB'
    · rcases hdAB x with hA' | hB'
      · exact .inr (PMem.union_none.mpr ⟨hA', hC'⟩)
      · exact .inl hB'
  have hEq : PMem.union hA (PMem.union hB hC) = PMem.union hB (PMem.union hA hC) := by
    rw [← PMem.union_assoc, PMem.union_comm hdAB, PMem.union_assoc]
  exact ⟨_, ⟨hB, PMem.union hA hC, hdB_AC, rfl, hpB, hA, hC, hdAC, rfl, hpA, hpC⟩,
    hEq ▸ hH⟩

/-- `psl_latest` spec owning `ErrnoSlot eBlk eblk0` and taking `fname` via `QueryStr`. -/
def pslLatestErrnoSpec (eBlk : BlockId) (eblk0 : Block) (bBuiltin : BlockId)
    (tags : TypeEnv) : FnSpec where
  paramTys := [strP]
  retTy := .ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))
  ghost := Option StrG
  pre := fun g args h =>
    (match g with | none => args = [.null] | some sg => args = [.ptr sg.b (Int64.ofInt sg.o)]) ∧
    sepList [ErrnoSlot eBlk eblk0] h
  ro := fun g _ F =>
    match g with
    | none => True
    | some sg => QueryStr eBlk eblk0 F sg.b sg.o sg.n
  post := fun _ _ rv h =>
    (rv = .ptr bBuiltin 0 ∧ sepList [ErrnoSlot eBlk eblk0] h) ∨
    (∃ cb, rv = .ptr cb 0 ∧ sepList [ErrnoSlot eBlk eblk0, OwnedLoadedCtx tags cb] h)

def latestErrnoSpecs (eBlk : BlockId) (eblk0 : Block) (I : CtxInv) (tags : TypeEnv) :
    List (String × FnSpec) :=
  [("insert_file", insertFileErrnoSpec eBlk eblk0 tags),
   ("psl_load_file", pslLoadFileErrnoSpec eBlk eblk0 tags),
   ("psl_builtin", builtinSpec I)]

def latestErrnoΓ (eBlk : BlockId) (eblk0 : Block) (I : CtxInv) (tags : TypeEnv) : SpecTable :=
  fun f => (latestErrnoSpecs eBlk eblk0 I tags).lookup f

private def optStrVal' : Option StrG → Val
  | none => .null
  | some sg => .ptr sg.b (Int64.ofInt sg.o)

private theorem castVal_strP_optStrVal' (m : Mem) (g : Option StrG) :
    castVal m strP (optStrVal' g) = some (optStrVal' g) := by
  cases g <;> rfl

private theorem castVal_i32_ofInt' (m : Mem) (z : Int) :
    castVal m (.int .i32) (.int .i32 (BitVec.ofInt 32 z)) = some (.int .i32 (BitVec.ofInt 32 z)) := by
  simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, ofIntCast]
  exact congrArg (fun bv => some (Val.int .i32 bv)) BitVec.ofInt_toInt

private theorem castVal_ptr_self' (m : Mem) (t : CTy) (b : BlockId) (o : Int64) :
    castVal m (.ptr t) (.ptr b o) = some (.ptr b o) := rfl

private structure LatestLoopErrno (ntimes : Nat) where
  it : Nat
  hit : it ≤ ntimes

private theorem add_emp' {m : Mem} {atoms : List HProp} {F : PMem}
    (hS : St m atoms F) : St m (emp :: atoms) F := by
  obtain ⟨hAll, hlAll, hHAll⟩ := hS
  exact ⟨hAll, ⟨PMem.empty, hAll, PMem.disj_empty_left _, (PMem.union_empty_left _).symm, rfl, hlAll⟩, hHAll⟩

set_option maxHeartbeats 2500000 in
theorem psl_latest_errno_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId} {eblk0 : Block} {I : CtxInv}
    (hL : LatestLinked prog G I.builtin)
    (hDistNe : ∀ b n, (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_dist_filename" =
      some (b, .array (.const_ (.int .i8)) (some 1)) → FStr G b 0 n → b ≠ eBlk)
    (hFnNe : ∀ b n, (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_filename" =
      some (b, .array (.const_ (.int .i8)) (some 23)) → FStr G b 0 n → b ≠ eBlk)
    (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (latestErrnoΓ eBlk eblk0 I prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_latest" pslTU_fn_psl_latest
      (pslLatestErrnoSpec eBlk eblk0 I.builtin prog.tags) := by
  have hp_ins := hL.proto_insert_file
  have hp_load := hL.proto_psl_load_file
  have hp_bui := hL.proto_psl_builtin
  have he_ins := hL.no_enum "insert_file" (by simp [latestCallees])
  have he_load := hL.no_enum "psl_load_file" (by simp [latestCallees])
  have he_bui := hL.no_enum "psl_builtin" (by simp [latestCallees])
  have he_ft := hL.no_enum_ft
  have he_fn := hL.no_enum_fn
  have he_dist := hL.no_enum_dist
  have hu_ins := hL.unbound "insert_file" (by simp [latestCallees])
  have hu_load := hL.unbound "psl_load_file" (by simp [latestCallees])
  have hu_bui := hL.unbound "psl_builtin" (by simp [latestCallees])
  obtain ⟨bFt, ftVal, hftLook, hftG⟩ := hL.file_time
  obtain ⟨bDist, distLen, hdistLook, hdistG⟩ := hL.dist_filename
  obtain ⟨bFname, fnameLen, hfnameLook, hfnameG⟩ := hL.builtin_filename
  c_intro
  obtain ⟨hargs, hl⟩ := hpre
  let roPred : Option StrG → Prop := fun og =>
    match og with | none => True | some sg => QueryStr eBlk eblk0 F sg.b sg.o sg.n
  have hFnameRo : roPred g := hro
  have hargs' : args = [optStrVal' g] := by cases g <;> exact hargs
  rw [hargs'] at hco hk ⊢
  have hftF : FVal prog.tags F bFt timeT (.int .i64 ftVal) := hftG.mono hG
  have hdistQ : QueryStr eBlk eblk0 F bDist 0 distLen :=
    ⟨Int.le_refl 0, .inl ⟨hDistNe bDist distLen hdistLook hdistG, hdistG.mono hG⟩⟩
  have hfnameQ : QueryStr eBlk eblk0 F bFname 0 fnameLen :=
    ⟨Int.le_refl 0, .inl ⟨hFnNe bFname fnameLen hfnameLook hfnameG, hfnameG.mono hG⟩⟩
  refine body_enter (atoms0 := [ErrnoSlot eBlk eblk0]) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  -- Atoms: 0:bNtimes, 1:bIt, 2:arr bMt, 3:arr bFn, 4:bPsl, 5:bFnameParam, 6:ErrnoSlot
  -- 1. `ntimes = insert_file(fname, psl_fname, psl_mtime, 0);`
  c_fn_name []
  c_steps
  apply SafeN.call_lend (⟨g, _, _, _, _, 0⟩ : InsertFileG)
    (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS) (hG := hG)
  · rfl
  · exact coerce_of (CoerceArgs.cons (castVal_strP_optStrVal' _ g)
      (CoerceArgs.cons (castVal_ptr_self' _ _ _ _)
        (CoerceArgs.cons (castVal_ptr_self' _ _ _ _)
          (CoerceArgs.cons (castVal_i32_ofInt' _ 0) CoerceArgs.nil))))
  · exact Pick.cons (i := 6) rfl (Pick.cons (i := 3) rfl (Pick.cons (i := 2) rfl Pick.nil))
  · exact fun _ hl => ⟨by cases g <;> rfl, by dsimp only; decide, hl⟩
  · exact fun _ _ hsub =>
      ⟨⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩,
       by cases g with | none => trivial | some sg => exact hFnameRo.mono hsub⟩
  clear hS; intro rv _ _ hS
  obtain ⟨w1, ⟨n1, fn1, mt1, rfl, _, hn1Le, hv1, hl1⟩, hre⟩ := hS.head_elim
  dsimp only at hn1Le hv1
  have hValid1 : ValidFileSlotsErrno eBlk eblk0 F n1 fn1 mt1 :=
    hv1 F ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩ hFnameRo
  replace hS := St.flat_head (hre _ hl1)
  clear hre hl1; simp only [List.cons_append, List.nil_append] at hS
  -- Atoms: 0:ErrnoSlot, 1:arr bFn fn1, 2:arr bMt mt1, 3:bNtimes, 4:bIt, 5:bPsl, 6:bFnameParam
  c_steps
  simp only [BitVec.ofInt_toInt] at hS
  -- 2. `ntimes = insert_file(_psl_dist_filename, psl_fname, psl_mtime, ntimes);`
  c_fn_name []
  c_steps
  apply SafeN.call_lend (⟨some ⟨bDist, 0, distLen⟩, _, fn1, _, mt1, n1⟩ : InsertFileG)
    (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS) (hG := hG)
  · rfl
  · exact coerce_of (CoerceArgs.cons (castVal_ptr_self' _ _ _ _)
      (CoerceArgs.cons (castVal_ptr_self' _ _ _ _)
        (CoerceArgs.cons (castVal_ptr_self' _ _ _ _)
          (CoerceArgs.cons (castVal_i32_ofInt' _ (n1 : Int)) CoerceArgs.nil))))
  · exact Pick.cons (i := 0) rfl (Pick.cons (i := 0) rfl (Pick.cons (i := 0) rfl Pick.nil))
  · exact fun _ hl => ⟨rfl, by dsimp only; omega, hl⟩
  · exact fun _ _ hsub =>
      ⟨⟨fun i hi => let ⟨a, b, c, h1, h2⟩ := hValid1.1 i hi; ⟨a, b, c, h1, h2.mono hsub⟩, hValid1.2⟩,
       hdistQ.mono hsub⟩
  clear hS; intro rv _ _ hS
  obtain ⟨w2, ⟨n2, fn2, mt2, rfl, _, hn2Le, hv2, hl2⟩, hre⟩ := hS.head_elim
  dsimp only at hn2Le hv2
  have hValid2 : ValidFileSlotsErrno eBlk eblk0 F n2 fn2 mt2 := hv2 F hValid1 hdistQ
  replace hS := St.flat_head (hre _ hl2)
  clear hre hl2; simp only [List.cons_append, List.nil_append] at hS
  c_steps
  simp only [BitVec.ofInt_toInt] at hS
  -- 3. `ntimes = insert_file(_psl_filename, psl_fname, psl_mtime, ntimes);`
  c_fn_name []
  c_steps
  apply SafeN.call_lend (⟨some ⟨bFname, 0, fnameLen⟩, _, fn2, _, mt2, n2⟩ : InsertFileG)
    (hd := stepDet_callArg_last ..) (hΓ := hΓ _ _ rfl) (hS := hS) (hG := hG)
  · rfl
  · exact coerce_of (CoerceArgs.cons (castVal_ptr_self' _ _ _ _)
      (CoerceArgs.cons (castVal_ptr_self' _ _ _ _)
        (CoerceArgs.cons (castVal_ptr_self' _ _ _ _)
          (CoerceArgs.cons (castVal_i32_ofInt' _ (n2 : Int)) CoerceArgs.nil))))
  · exact Pick.cons (i := 0) rfl (Pick.cons (i := 0) rfl (Pick.cons (i := 0) rfl Pick.nil))
  · exact fun _ hl => ⟨rfl, by dsimp only; omega, hl⟩
  · exact fun _ _ hsub =>
      ⟨⟨fun i hi => let ⟨a, b, c, h1, h2⟩ := hValid2.1 i hi; ⟨a, b, c, h1, h2.mono hsub⟩, hValid2.2⟩,
       hfnameQ.mono hsub⟩
  clear hS; intro rv _ _ hS
  obtain ⟨w3, ⟨n3, fn3, mt3, rfl, _, hn3Le, hv3, hl3⟩, hre⟩ := hS.head_elim
  dsimp only at hn3Le hv3
  have hValid3 : ValidFileSlotsErrno eBlk eblk0 F n3 fn3 mt3 := hv3 F hValid2 hfnameQ
  replace hS := St.flat_head (hre _ hl3)
  clear hre hl3; simp only [List.cons_append, List.nil_append] at hS
  have hn3ToInt : (BitVec.ofInt 32 (n3 : Int)).toInt = (n3 : Int) := ofInt32_toInt_of_range (by omega)
  c_to_loop
  simp only [BitVec.ofInt_toInt] at hS
  replace hS := add_emp' hS
  -- Atoms: 0:emp, 1:ErrnoSlot, 2:arr bFn fn3, 3:arr bMt mt3, 4:bNtimes, 5:bIt, 6:bPsl, 7:bFnameParam
  c_join_via (fun (s : Option BlockId × Option Val × Option Val) =>
    [(match s.1 with | none => emp | some cb => OwnedLoadedCtx prog.tags cb),
     ErrnoSlot eBlk eblk0,
     arr prog.tags .stack _ strP 3 fn3,
     arr prog.tags .stack _ timeT 3 mt3,
     slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (n3 : Int)))),
     slot prog.tags .stack _ (.int .i32) s.2.2,
     slot prog.tags .stack _ (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) s.2.1,
     slot prog.tags .stack _ strP (some (optStrVal' g))])
    ((none, none, none) : Option BlockId × Option Val × Option Val)
    (fun (p : Option BlockId × BitVec 32) =>
      (p.1, some (match p.1 with | none => .null | some cb => .ptr cb 0), some (.int .i32 p.2)))
  · -- After loop: `return psl ? psl : (psl_ctx_t *)psl_builtin();`
    obtain ⟨res?, itEnd⟩ := a
    cases res? with
    | none =>
      dsimp only at hS
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_fn_name []
      c_steps
      c_call0 () (fun _ hl => ⟨rfl, hl⟩)
      c_open ⟨rfl, hl⟩
      c_steps
      c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
    | some cb =>
      dsimp only at hS
      c_steps
      c_exit (fun _ hl => by
        obtain ⟨h1, h2, hd, rfl, hC, hlE⟩ := hl
        have hE : ErrnoSlot eBlk eblk0 h2 := by simpa [sepList, sep_emp_right] using hlE
        refine .inr ⟨cb, rfl, h2, h1, hd.symm, PMem.union_comm hd, hE, sep_emp_right.mpr hC⟩)
  · -- Loop `for (psl = NULL, it = 0; it < ntimes; it++)`
    replace hS := hS.drop_emp (fun _ hh => hh)
    c_steps
    c_loop (fun (a : LatestLoopErrno n3) =>
      [ErrnoSlot eBlk eblk0,
       arr prog.tags .stack _ strP 3 fn3,
       arr prog.tags .stack _ timeT 3 mt3,
       slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (n3 : Int)))),
       slot prog.tags .stack _ (.int .i32) (some (.int .i32 (BitVec.ofInt 32 (a.it : Int)))),
       slot prog.tags .stack _ (.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) (some .null),
       slot prog.tags .stack _ strP (some (optStrVal' g))])
      ⟨0, Nat.zero_le n3⟩
    obtain ⟨itV, hitLe⟩ := a
    dsimp only at hS
    have hitToInt : (BitVec.ofInt 32 (itV : Int)).toInt = (itV : Int) := ofInt32_toInt_of_range (by omega)
    have hitInc : BitVec.ofInt 32 ((BitVec.ofInt 32 (itV : Int)).toInt + 1) =
        BitVec.ofInt 32 ((itV + 1 : Nat) : Int) := by
      rw [hitToInt]; push_cast; rfl
    c_step_core
    c_steps
    · have hitLt : itV < n3 := by
        rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, hitToInt, hn3ToInt] at hc
        omega
      obtain ⟨fbi, foi, fni, hfnIt, hqstrIt⟩ := hValid3.1 itV hitLt
      obtain ⟨tIt, htIt⟩ := hValid3.2 itV hitLt
      c_steps
      refine SafeN.arr_index_read hS (by c_nth) rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
        (by omega) (by omega) rfl htIt ?_
      c_steps
      c_read_global hftF
      c_steps
      · -- `psl_mtime[it] > _psl_file_time`: call `psl_load_file(psl_fname[it])`
        c_fn_name []
        c_steps
        refine SafeN.arr_index_read hS (by c_nth) rfl rfl rfl (.inl ⟨rfl, hitToInt.symm⟩) rfl
          (by omega) (by omega) rfl hfnIt ?_
        c_steps
        c_call_lend [0] (some ⟨fbi, foi, fni⟩) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ _ hsub => hqstrIt.mono hsub)
        obtain ⟨wLd, hLdPost, hre⟩ := hS.head_elim
        rcases hLdPost with ⟨rfl, hlErr⟩ | ⟨cb, rfl, hlCtx⟩
        · replace hS := St.flat_head (hre _ hlErr)
          clear hre hlErr; simp only [List.cons_append, List.nil_append] at hS
          c_steps
          dsimp only [Option.getD]
          c_steps
          simp only [hitInc] at hS
          exact ih ⟨itV + 1, by omega⟩ _ _ hS
        · replace hS := St.flat_head (hre _ hlCtx)
          clear hre hlCtx; simp only [List.cons_append, List.nil_append] at hS
          -- Atoms: 0:ErrnoSlot, 1:OwnedLoadedCtx cb, ... -> swap 0 and 1 to match join!
          replace hS := st_swap01 hS
          c_steps
          c_joined (some cb, BitVec.ofInt 32 (itV : Int))
      · dsimp only [Option.getD]
        c_steps
        simp only [hitInc] at hS
        exact ih ⟨itV + 1, by omega⟩ _ _ hS
    · exact hjoin (none, BitVec.ofInt 32 (itV : Int)) _ _ (add_emp' hS)

/-! ## 5. Composed Adequacy & Unconditional API Safety (`psl_load_fp`, `psl_load_file`, `psl_latest`) -/

private theorem step_restrictExtErrnoGlobal_to_only {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {syms : List String} {eBlk : BlockId} {s1 s2 : RunState}
    (h : Step prog cfg (restrictExtErrnoGlobal ext syms eBlk) s1 s2) :
    Step prog cfg (restrictExtErrnoOnly ext syms eBlk) s1 s2 := by
  cases h with
  | det hd => exact .det hd
  | det_ub hd => exact .det_ub hd
  | readUndefInt hd v => exact .readUndefInt hd v
  | strLit hd hsz ha => exact .strLit hd hsz ha
  | localDecl hd hsz hal hba ha hwr => exact .localDecl hd hsz hal hba ha hwr
  | localDecl_ub hd hbad => exact .localDecl_ub hd hbad
  | call_internal hd hfn hco hpush => exact .call_internal hd hfn hco hpush
  | call_internal_ub hd hfn hbad => exact .call_internal_ub hd hfn hbad
  | @call_ext _ sym _ _ _ _ _ coerced _ _ _ _ m os out _ hd hnfn hsig hco hext =>
    have hext' : restrictExtErrnoOnly ext syms eBlk sym coerced m os out := by
      unfold restrictExtErrnoGlobal at hext
      unfold restrictExtErrnoOnly
      split at hext
      · rename_i hm; simp only [hm, ↓reduceIte]; exact ⟨hext.1, hext.2.2⟩
      · rename_i hm; simp only [hm, ↓reduceIte]; exact hext
    cases out with
    | ok rv m' os' => exact .call_ext (out := .ok rv m' os') hd hnfn hsig hco hext'
    | ub => exact .call_ext (out := .ub) hd hnfn hsig hco hext'
  | call_ext_ub hd hnfn hbad => exact .call_ext_ub hd hnfn hbad

private theorem star_restrictExtErrnoGlobal_to_only {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {syms : List String} {eBlk : BlockId} {s0 s : RunState}
    (h : Star (Step prog cfg (restrictExtErrnoGlobal ext syms eBlk)) s0 s) :
    Star (Step prog cfg (restrictExtErrnoOnly ext syms eBlk)) s0 s := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .tail ih (step_restrictExtErrnoGlobal_to_only hstep)

/-- Composed `ErrnoSlot`-carrying `FnValid` bundle for `psl_load_fp`, `psl_load_file`, and
`psl_latest` under `withObserver (restrictExtErrnoOnly ext loaderExtSyms eBlk) obs Q`. -/
theorem loader_errno_all_fnValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {G : PMem} {bBuiltin eBlk : BlockId} {eblk0 : Block} {obs : String}
    {Q : Val → Mem → OSState → Prop}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hobs : obs ∉ loaderExtSyms)
    (hsz0 : eblk0.size = 4)
    (hGNe : ∀ b blk, G b = some blk → b ≠ eBlk)
    (hBuiltG : ∃ blk, G bBuiltin = some blk)
    (hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy))
    (hGlL : Libpsl.LookupSafety.Globals prog G)
    (hGlLS : Libpsl.PslSafety.LSGlobals prog G bBuiltin)
    (hGlP : Libpsl.PslSafety.Globals prog G (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin))
    (hFt : ∃ bFt ftVal, (prog.fnStatics "insert_file" ++ prog.globalEnv).lookup "_psl_file_time" =
        some (bFt, Libpsl.PslSafety.timeT) ∧
        (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_file_time" =
        some (bFt, Libpsl.PslSafety.timeT) ∧
        FVal prog.tags G bFt Libpsl.PslSafety.timeT (.int .i64 ftVal))
    (hDf : ∃ bDf dfLen, (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_dist_filename" =
        some (bDf, .array (.const_ (.int .i8)) (some 1)) ∧ FStr G bDf 0 dfLen)
    (hFn : ∃ bFn fnLen, (prog.fnStatics "psl_latest" ++ prog.globalEnv).lookup "_psl_filename" =
        some (bFn, .array (.const_ (.int .i8)) (some 23)) ∧ FStr G bFn 0 fnLen) :
    let extW := withObserver (restrictExtErrnoOnly ext loaderExtSyms eBlk) obs Q
    (∀ n, FnValid prog strictPointerConfig extW G n "psl_load_fp"
      (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags)) ∧
    (∀ n, FnValid prog strictPointerConfig extW G n "psl_load_file"
      (pslLoadFileErrnoSpec eBlk eblk0 prog.tags)) ∧
    (∀ n, FnValid prog strictPointerConfig extW G n "psl_latest"
      (pslLatestErrnoSpec eBlk eblk0 bBuiltin prog.tags)) := by
  intro extW
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hst : ∀ f, prog.fnStatics f = [] := fun f => Libpsl.Proof.initialized_static_env_empty init
  have hne : ∀ s, s ∈ loaderExtSyms → s ≠ obs := fun s hs heq => hobs (heq ▸ hs)
  have hunwrap_ok : ∀ s (hs : s ∈ loaderExtSyms) args m os rv m' os',
      extW s args m os (.ok rv m' os') →
      os.errnoBlk = eBlk ∧ ext s args m os (.ok rv m' os') := by
    intro s hs args m os rv m' os' h
    dsimp only [extW] at h
    rw [withObserver_ne _ _ _ (hne s hs)] at h
    simpa [restrictExtErrnoOnly, hs] using h
  have hunwrap_ub : ∀ s (hs : s ∈ loaderExtSyms) args m os,
      extW s args m os .ub → ext s args m os .ub := by
    intro s hs args m os h
    dsimp only [extW] at h
    rw [withObserver_ne _ _ _ (hne s hs)] at h
    exact (by simpa [restrictExtErrnoOnly, hs] using h : os.errnoBlk = eBlk ∧ ext s args m os .ub).2
  -- 1. `psl_load_fp` via `psl_load_fp_errno_fnValid`
  have hLoadFp : ∀ n, FnValid prog strictPointerConfig extW G n "psl_load_fp"
      (pslLoadFpErrnoSpec isOpen eBlk eblk0 prog.tags) :=
    psl_load_fp_errno_fnValid init hRT hobs hBuiltG hBuiltLk hGlL hGlLS hGlP
  -- 2. `fopen`, `fclose`, `stat` with `ErrnoSlot`
  have hfopen : ∀ n, FnValid prog strictPointerConfig extW G n "fopen"
      (fopenLitErrnoSpec isOpen eBlk eblk0) :=
    fopen_lit_errnoSlot_fnValid hsz0 hRT.stdio.tokenFrame (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2⟩ := hunwrap_ok "fopen" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, (hRT.stdio.fopen _ _ _ _).mp h2⟩)
      (fun _ _ _ h => (hRT.stdio.fopen _ _ _ _).mp (hunwrap_ub "fopen" (by simp [loaderExtSyms]) _ _ _ h))
  have hfclose : ∀ n, FnValid prog strictPointerConfig extW G n "fclose"
      (fcloseErrnoSpec isOpen eBlk eblk0) :=
    fclose_errnoSlot_fnValid hRT.stdio.tokenFrame (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2⟩ := hunwrap_ok "fclose" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, (hRT.stdio.fclose _ _ _ _).mp h2⟩)
      (fun _ _ _ h => (hRT.stdio.fclose _ _ _ _).mp (hunwrap_ub "fclose" (by simp [loaderExtSyms]) _ _ _ h))
  have hstat : ∀ n, FnValid prog strictPointerConfig extW G n "stat"
      (statErrnoSpec eBlk eblk0) :=
    stat_errnoSlot_fnValid hsz0 (loaderExt_fn_none init (by simp [loaderExtSyms]))
      (fun _ _ _ _ _ _ h => let ⟨h1, h2⟩ := hunwrap_ok "stat" (by simp [loaderExtSyms]) _ _ _ _ _ _ h;
        ⟨h1, (hRT.stdio.stat _ _ _ _).mp h2⟩)
      (fun _ _ _ h => (hRT.stdio.stat _ _ _ _).mp (hunwrap_ub "stat" (by simp [loaderExtSyms]) _ _ _ h))
  -- 3. `psl_builtin` (pure, needs no externs)
  have hbuiltin : ∀ n, FnValid prog strictPointerConfig extW G n "psl_builtin"
      (Libpsl.PslSafety.builtinSpec (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin)) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩ (fun n =>
      Libpsl.PslSafety.psl_builtin_body hGlP n)
  -- 4. `psl_load_file`
  have hFileL := loadFileLinked_allFiles init
  have hFileTable : ∀ n, TableValid prog strictPointerConfig extW G
      (loadFileErrnoΓ isOpen eBlk eblk0 prog.tags) n :=
    table_valid_ofList (loadFileErrnoSpecs isOpen eBlk eblk0 prog.tags)
      ⟨.valid hfopen, .valid hLoadFp, .valid hfclose, trivial⟩
  have hLoadFile : ∀ n, FnValid prog strictPointerConfig extW G n "psl_load_file"
      (pslLoadFileErrnoSpec eBlk eblk0 prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => psl_load_file_errno_body hFileL n (hFileTable n))
  -- 5. `insert_file` & `psl_latest`
  obtain ⟨bFt, ftVal, hFtIns, hFtLat, hFtG⟩ := hFt
  have hInsL : Libpsl.PslSafety.InsertFileLinked prog G := {
    no_enum_stat := by rw [hpt.1, enumConst?_eq_C]; decide
    no_enum_ft := by rw [hpt.1, enumConst?_eq_C]; decide
    unbound_stat := by rw [hst, List.nil_append, hpt.2.2.2]; exact gEnv_lookup_none' init (by decide) (by decide)
    proto_stat := by rw [hpt.2.2.1]; rfl
    stat_size := by rw [hpt.1]; exact allFiles_stat_hasSize.size
    stat_align := by rw [hpt.1]; exact allFiles_stat_hasSize.align
    stat_mtim := by rw [hpt.1]; exact allFiles_stat_layout.field "st_mtim" 88 (.structTy "timespec") rfl
    timespec_sec := by rw [hpt.1]; exact allFiles_timespec_layout.field "tv_sec" 0 Libpsl.PslSafety.tvSecTy rfl
    file_time := ⟨bFt, ftVal, hFtIns, hFtG⟩
  }
  have hInsTable : ∀ n, TableValid prog strictPointerConfig extW G
      (fun f => if f = "stat" then some (statErrnoSpec eBlk eblk0) else none) n := by
    intro n f S hf
    dsimp only at hf
    split at hf
    · rename_i hEq; subst hEq; cases hf; exact hstat n
    · cases hf
  have hInsertFile : ∀ n, FnValid prog strictPointerConfig extW G n "insert_file"
      (insertFileErrnoSpec eBlk eblk0 prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => insert_file_errno_body hsz0 hInsL n (hInsTable n))
  have hLatL : Libpsl.PslSafety.LatestLinked prog G bBuiltin := {
    no_enum := by
      intro x hx; rw [hpt.1, enumConst?_eq_C]
      simp only [Libpsl.PslSafety.latestCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    no_enum_ft := by rw [hpt.1, enumConst?_eq_C]; decide
    no_enum_fn := by rw [hpt.1, enumConst?_eq_C]; decide
    no_enum_dist := by rw [hpt.1, enumConst?_eq_C]; decide
    unbound := by
      intro x hx; rw [hst, List.nil_append, hpt.2.2.2]
      simp only [Libpsl.PslSafety.latestCallees, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact gEnv_lookup_none' init (by decide) (by decide)
    proto_insert_file := by rw [hpt.2.2.1]; rfl
    proto_psl_load_file := by rw [hpt.2.2.1]; rfl
    proto_psl_builtin := by rw [hpt.2.2.1]; rfl
    file_time := ⟨bFt, ftVal, hFtLat, hFtG⟩
    dist_filename := hDf
    builtin_filename := hFn
  }
  have hLatTable : ∀ n, TableValid prog strictPointerConfig extW G
      (latestErrnoΓ eBlk eblk0 (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) prog.tags) n :=
    table_valid_ofList (latestErrnoSpecs eBlk eblk0 (Libpsl.PslSafety.queryCtxInv prog.tags bBuiltin) prog.tags)
      ⟨.valid hInsertFile, .valid hLoadFile, .valid hbuiltin, trivial⟩
  have hLatest : ∀ n, FnValid prog strictPointerConfig extW G n "psl_latest"
      (pslLatestErrnoSpec eBlk eblk0 bBuiltin prog.tags) :=
    fnValid_of_body (by rw [hpt.2.1]; rfl) ⟨rfl, rfl, rfl⟩
      (fun n => psl_latest_errno_body hLatL
        (fun b _ _ ⟨_, blk, hGb, _⟩ => hGNe b blk hGb)
        (fun b _ _ ⟨_, blk, hGb, _⟩ => hGNe b blk hGb)
        n (hLatTable n))
  exact ⟨hLoadFp, hLoadFile, hLatest⟩

private theorem loader_errno_adequacy {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {eblk0 : Block} {fnName : String} {S : FnSpec}
    {args : List Val} {s0 : RunState} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hG_ok : ∀ b blk, G b = some blk → m.blocks b = some blk ∧ b ≠ view.errnoBlock)
    (he0 : m.blocks view.errnoBlock = some eblk0)
    (hek0 : eblk0.kind = .global)
    (hFnV : ∀ obs Q, obs ∉ loaderExtSyms → ∀ n,
      FnValid prog strictPointerConfig
        (withObserver (restrictExtErrnoOnly ext loaderExtSyms view.errnoBlock) obs Q) G n fnName S)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (herrno : os.errnoBlk = view.errnoBlock)
    (htyped : ArgsWellTyped S.paramTys args)
    (hcs : callState prog gEnv m os fnName args = some s0)
    (g : S.ghost)
    (hSpre : S.pre g args (PMem.single view.errnoBlock eblk0))
    (hSro : S.ro g args (frameOutside m (Contract.freshErrno view m)))
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      RetPost S g args (frameOutside m (Contract.freshErrno view m)) ret m' ∧
      FramePreserved m m' (Contract.freshErrno view m) := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ loaderExtSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  let Γ1 : SpecTable := fun f => if f = fnName then some S else none
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig
        (withObserver (restrictExtErrnoOnly ext loaderExtSyms view.errnoBlock) obs Q) G Γ1 n := by
    intro obs Q hnr n f S' hf
    dsimp only [Γ1] at hf
    split at hf
    · rename_i hEq; subst hEq; cases hf
      exact hFnV obs Q (fun hm => hnr (List.mem_append_right _ hm)) n
    · cases hf
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]; exact coerceCallArgs_of_valHasCTy m htyped.1 hparamKind htyped.2
  let allowed := Contract.freshErrno view m
  let F := frameOutside m allowed
  have hH : Holds m (PMem.single view.errnoBlock eblk0) F :=
    holds_frameOutside (fun b blk hb => by
      by_cases hEq : b = view.errnoBlock
      · subst hEq; rw [PMem.single_self] at hb; cases hb
        exact ⟨he0, .inr rfl⟩
      · simp [PMem.single, hEq] at hb)
  have hGSub : PMem.Sub G F := sub_frameOutside (fun b blk hb => by
    obtain ⟨hmb, hne⟩ := hG_ok b blk hb
    exact ⟨hmb, by simp [allowed, Contract.freshErrno, hmb, hne]⟩)
  have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
  obtain ⟨hsafe_r, hres_r⟩ := tableValid_adequacy
    (cfg := strictPointerConfig)
    (ext := restrictExtErrnoOnly ext loaderExtSyms view.errnoBlock)
    (G := G) (Γ := Γ1) (f := fnName) (S := S)
    reserved hundefR hΓR (by simp [Γ1]) hd rfl hco hSpre hSro hH hGSub hret
  have hExtInv := runtime_loaderExt_inv (eBlk := view.errnoBlock) hRT
  have hsafe_g : Safe prog strictPointerConfig
      (restrictExtErrnoGlobal ext loaderExtSyms view.errnoBlock) s0 :=
    fun s' hstar => hsafe_r s' (star_restrictExtErrnoGlobal_to_only hstar)
  have hgl0 : GlobalAt view.errnoBlock m := ⟨eblk0, he0, hek0⟩
  have hstar_lift : ∀ s, Star (Step prog strictPointerConfig ext) s0 s →
      Star (Step prog strictPointerConfig (restrictExtErrnoOnly ext loaderExtSyms view.errnoBlock)) s0 s ∧
      (∀ ret m' os', s = .returned ret m' os' → os'.errnoBlk = view.errnoBlock) := by
    intro s hstar
    obtain ⟨hr, hos, _⟩ := star_restrictExtErrnoGlobal_of_safe hExtInv hsafe_g
      (by unfold callState at hcs; rw [hproto] at hcs; simp only [bind, Option.bind, pure, Pure.pure] at hcs
          cases hrev : args.reverse <;> rw [hrev] at hcs <;>
          · simp only [Option.some.injEq] at hcs; subst s0; intro _ h; cases h; exact herrno)
      (by unfold callState at hcs; rw [hproto] at hcs; simp only [bind, Option.bind, pure, Pure.pure] at hcs
          cases hrev : args.reverse <;> rw [hrev] at hcs <;>
          · simp only [Option.some.injEq] at hcs; subst s0; intro _ h; cases h; exact hgl0)
      hstar
    exact ⟨star_restrictExtErrnoGlobal_to_only hr, fun _ _ _ heq => by subst heq; exact hos _ rfl⟩
  refine ⟨fun s' hstar => hsafe_r s' (hstar_lift s' hstar).1,
    fun ret m' os' hstar => ?_⟩
  obtain ⟨hstar_r, hret_os⟩ := hstar_lift (.returned ret m' os') hstar
  have hos' := hret_os ret m' os' rfl
  have hretPost := hres_r ret m' os' hstar_r
  have hpreex : ∀ b, (m.blocks b).isSome → b ≠ view.errnoBlock → m'.blocks b = m.blocks b := by
    intro b hsome hne
    obtain ⟨_, h', _, hH', _⟩ := hretPost
    exact holds_frameOutside_preexisting hH' b hsome (by
      obtain ⟨blk, hmb⟩ := Option.isSome_iff_exists.mp hsome
      simp [Contract.freshErrno, hmb, hne])
  refine ⟨hos', hretPost, ?_, ?_⟩
  · intro b hsome hnot
    exact hpreex b hsome (fun heq => hnot (.inr heq))
  · intro b _ hnone _ hnot
    exact absurd (.inl (by simp [hnone])) hnot

private theorem queryStr_of_cString_errno {m : Mem} {view : Contract.ApiView} {eblk0 : Block}
    {fnv : Val}
    (he0 : m.blocks view.errnoBlock = some eblk0)
    (hcs : C99.Spec.CString m fnv) :
    ∃ sg : StrG, fnv = .ptr sg.b (Int64.ofInt sg.o) ∧
      QueryStr view.errnoBlock eblk0 (frameOutside m (Contract.freshErrno view m)) sg.b sg.o sg.n := by
  obtain ⟨fb, fo, fn, rfl, hsl⟩ := hcs
  have hmb : ∃ blk, m.blocks fb = some blk := by
    unfold Mem.strlenAt at hsl
    cases h : m.blocks fb with
    | none => simp [h] at hsl
    | some blk => exact ⟨blk, rfl⟩
  obtain ⟨blk, hmb⟩ := hmb
  let F := frameOutside m (Contract.freshErrno view m)
  by_cases hEq : fb = view.errnoBlock
  · subst hEq
    rw [he0] at hmb; cases hmb
    obtain ⟨h0, hsb⟩ := strBlk_of_strlenAt he0 hsl
    exact ⟨⟨view.errnoBlock, fo.toInt, fn⟩, by dsimp only; rw [int64_ofInt_toInt_self],
      ⟨h0, .inr ⟨rfl, hsb⟩⟩⟩
  · have hFb : F fb = some blk := by
      dsimp only [F]
      rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hEq]), hmb]
    obtain ⟨sn, hfstr, _⟩ := fstr_of_cString hmb hFb ⟨fb, fo, fn, rfl, hsl⟩
    exact ⟨⟨fb, fo.toInt, sn⟩, by dsimp only; rw [int64_ofInt_toInt_self],
      ⟨hfstr.1, .inl ⟨hEq, hfstr⟩⟩⟩

private theorem errnoGlobal4_of_errnoSlot_holds {eBlk : BlockId} {eblk0 : Block}
    {h' F : PMem} {m' : Mem}
    (hH' : Holds m' h' F) (hl : sepList [ErrnoSlot eBlk eblk0] h') :
    ErrnoGlobal4 eBlk m' := by
  have hes : ErrnoSlot eBlk eblk0 h' := by simpa [sepList, sep_emp_right] using hl
  obtain ⟨eblk', rfl, hest'⟩ := hes
  exact ⟨eblk', hH'.2 eBlk eblk' (.inl (PMem.single_self _ _)), hest'.1, hest'.2.1, hest'.2.2.1⟩

private theorem errnoGlobal4_and_loaded_of_post {prog : Prog} {eBlk cb : BlockId} {eblk0 : Block}
    {h' F : PMem} {m' : Mem}
    (hfl : HasLayout prog.tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL)
    (hszC : sizeofTy prog.tags Contract.ctxTy = 40)
    (halC : alignofTy prog.tags Contract.ctxTy = 8)
    (hH' : Holds m' h' F)
    (hl : sepList [ErrnoSlot eBlk eblk0, OwnedLoadedCtx prog.tags cb] h') :
    ErrnoGlobal4 eBlk m' ∧ Contract.loadedContextValid prog.tags m' (.ptr cb 0) := by
  obtain ⟨h1, h2, hd12, rfl, ⟨eblk', rfl, hest'⟩, hlCtx⟩ := hl
  have hctx : OwnedLoadedCtx prog.tags cb h2 := by simpa [sepList, sep_emp_right] using hlCtx
  have hmE : m'.blocks eBlk = some eblk' :=
    hH'.2 eBlk eblk' (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _))))
  have hm2 : ∀ b blk, h2 b = some blk → m'.blocks b = some blk := fun b blk hb => by
    rcases hd12 b with h1n | h2n
    · exact hH'.2 b blk (.inl (PMem.union_some.mpr (.inr ⟨h1n, hb⟩)))
    · rw [hb] at h2n; cases h2n
  exact ⟨⟨eblk', hmE, hest'.1, hest'.2.1, hest'.2.2.1⟩,
    hctx.toContractLoadedContextValid hfl hszC halC hm2⟩

/-- Unconditional operational safety + `ErrnoGlobal4` preservation for `psl_load_fp`. -/
theorem psl_load_fp_runtime_safe_errno {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_load_fp_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_load_fp_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_load_fp" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      ErrnoGlobal4 view.errnoBlock m' ∧
      psl_load_fp_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      FramePreserved m m' (psl_load_fp_contract.modSet prog.tags (fun _ => False) view m args) := by
  obtain ⟨eblk0, he0, hek0, hep0, hesz0⟩ := he4
  obtain ⟨bBuiltin, G, _, hBuiltG, hG_ok, hGlL, hGlLS, hGlP, hFt, hDf, hFn⟩ :=
    init_all_loader_globals init hview hkept
  have hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy) := by
    have hst := Libpsl.Proof.initialized_static_env_empty init (name := "psl_builtin")
    have := hGlP.builtin "psl_builtin" (by simp [Libpsl.PslSafety.builtinUsers])
    rwa [hst, List.nil_append] at this
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨fpv, _ | _⟩ <;>
    try (simp [psl_load_fp_contract, pslTU_fn_psl_load_fp] at hlen)
  have hpre' : fpv = .null ∨ Contract.streamValid view m fpv := by
    simpa [psl_load_fp_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hSlot0 : sepList [ErrnoSlot view.errnoBlock eblk0] (PMem.single view.errnoBlock eblk0) :=
    sep_emp_right.mpr ⟨eblk0, rfl, ErrnoStateBlk.refl hek0 hep0 hesz0⟩
  have hGex : ∃ g : Option BlockId,
      (pslLoadFpErrnoSpec isOpen view.errnoBlock eblk0 prog.tags).pre g [fpv] (PMem.single view.errnoBlock eblk0) ∧
      (pslLoadFpErrnoSpec isOpen view.errnoBlock eblk0 prog.tags).ro g [fpv] F := by
    rcases hpre' with rfl | ⟨bFp, rfl, hopen⟩
    · exact ⟨none, ⟨rfl, hSlot0⟩, trivial⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, hopenEq, _⟩ := hview
      have hopenIs : isOpen m bFp := hopenEq ▸ hopen
      obtain ⟨blk, hmb, hkindFp⟩ := hRT.stdio.tokenLive m bFp hopenIs
      have hne : bFp ≠ view.errnoBlock := by
        intro hEq; subst hEq; rw [he0] at hmb; cases hmb; rw [hkindFp] at hek0; cases hek0
      have hFb : F bFp = some blk := by
        dsimp only [F]
        rw [frameOutside_of_not_allowed (by simp [Contract.freshErrno, hmb, hne]), hmb]
      have hopen' : isOpen (memOfBlock bFp blk) bFp :=
        (hRT.stdio.tokenFrame (by rw [hmb, memOfBlock_blocks])).mp hopenIs
      exact ⟨some bFp, ⟨rfl, hSlot0⟩, ⟨blk, hFb, hopen'⟩⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := loader_errno_adequacy init hRT hG_ok he0 hek0
    (fun obs Q hnr => (loader_errno_all_fnValid init hRT hnr hesz0 (fun b blk hb => (hG_ok b blk hb).2)
      hBuiltG hBuiltLk hGlL hGlLS hGlP hFt hDf hFn).1)
    (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [pslLoadFpErrnoSpec, Libpsl.PslSafety.fileP, CTy.unqual])
    herrno htyped hcs g hSpre hSro
    (fun rv _ m' hpost => .inr ⟨rv, castVal_ctxPtr_self m' rv (by
      rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, _⟩
      · exact .inl rfl
      · exact .inr ⟨cb, rfl⟩)⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', hpost, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  have hframe' : FramePreserved m m' (psl_load_fp_contract.modSet prog.tags (fun _ => False) view m [fpv]) := by
    refine ⟨fun b hs hnot => hframe.1 b hs (fun hfr => hnot (.inl hfr)),
            fun b blk hnone hsome hnot => hframe.2 b blk hnone hsome (fun hfr => hnot (.inl hfr))⟩
  dsimp only [pslLoadFpErrnoSpec, CTy.isVoid, Bool.false_eq_true, ↓reduceIte] at hcast
  rcases hpost with ⟨rfl, hlErr⟩ | ⟨cb, rfl, hlCtx⟩
  · rw [castVal_ctxPtr_self m' .null (.inl rfl)] at hcast; cases hcast
    exact ⟨hos', errnoGlobal4_of_errnoSlot_holds hH' hlErr,
      by simp only [psl_load_fp_contract]; exact ⟨.inl trivial, trivial⟩, hframe'⟩
  · rw [castVal_ctxPtr_self m' (.ptr cb 0) (.inr ⟨cb, rfl⟩)] at hcast; cases hcast
    have hfl : HasLayout prog.tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL := by
      rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    have hszC : sizeofTy prog.tags Contract.ctxTy = 40 := by rw [hpt.1]; exact allFiles_ctxTy_size
    have halC : alignofTy prog.tags Contract.ctxTy = 8 := by rw [hpt.1]; exact allFiles_ctxTy_align
    obtain ⟨he4', hloaded⟩ := errnoGlobal4_and_loaded_of_post hfl hszC halC hH' hlCtx
    exact ⟨hos', he4', by simp only [psl_load_fp_contract]; exact ⟨.inr (.inr hloaded), trivial⟩, hframe'⟩

/-- Unconditional `ApiCallSafeAt` for `psl_load_fp` under `ErrnoGlobal4 view.errnoBlock m`. -/
theorem psl_load_fp_api_safe_errno {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_load_fp_contract := by
  intro os args s0 herrno hpre htyped hcs
  obtain ⟨hsafe, hres⟩ := psl_load_fp_runtime_safe_errno init hRT hview hkept he4 herrno hpre htyped hcs
  exact ⟨hsafe, fun ret m' os' hstar => let ⟨h1, _, h3, h4⟩ := hres ret m' os' hstar; ⟨h1, h3, h4⟩⟩

/-- Unconditional operational safety + `ErrnoGlobal4` preservation for `psl_load_file`
(zero `hfnameNe` hypothesis!). -/
theorem psl_load_file_runtime_safe_errno {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_load_file_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_load_file_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_load_file" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      ErrnoGlobal4 view.errnoBlock m' ∧
      psl_load_file_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      FramePreserved m m' (psl_load_file_contract.modSet prog.tags (fun _ => False) view m args) := by
  obtain ⟨eblk0, he0, hek0, hep0, hesz0⟩ := he4
  obtain ⟨bBuiltin, G, _, hBuiltG, hG_ok, hGlL, hGlLS, hGlP, hFt, hDf, hFn⟩ :=
    init_all_loader_globals init hview hkept
  have hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy) := by
    have hst := Libpsl.Proof.initialized_static_env_empty init (name := "psl_builtin")
    have := hGlP.builtin "psl_builtin" (by simp [Libpsl.PslSafety.builtinUsers])
    rwa [hst, List.nil_append] at this
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨fnv, _ | _⟩ <;>
    try (simp [psl_load_file_contract, pslTU_fn_psl_load_file] at hlen)
  have hpre' : fnv = .null ∨ C99.Spec.CString m fnv := by
    simpa [psl_load_file_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hSlot0 : sepList [ErrnoSlot view.errnoBlock eblk0] (PMem.single view.errnoBlock eblk0) :=
    sep_emp_right.mpr ⟨eblk0, rfl, ErrnoStateBlk.refl hek0 hep0 hesz0⟩
  have hGex : ∃ g : Option StrG,
      (pslLoadFileErrnoSpec view.errnoBlock eblk0 prog.tags).pre g [fnv] (PMem.single view.errnoBlock eblk0) ∧
      (pslLoadFileErrnoSpec view.errnoBlock eblk0 prog.tags).ro g [fnv] F := by
    rcases hpre' with rfl | hcsFn
    · exact ⟨none, ⟨rfl, hSlot0⟩, trivial⟩
    · obtain ⟨sg, rfl, hqs⟩ := queryStr_of_cString_errno he0 hcsFn
      exact ⟨some sg, ⟨rfl, hSlot0⟩, hqs⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := loader_errno_adequacy init hRT hG_ok he0 hek0
    (fun obs Q hnr => (loader_errno_all_fnValid init hRT hnr hesz0 (fun b blk hb => (hG_ok b blk hb).2)
      hBuiltG hBuiltLk hGlL hGlLS hGlP hFt hDf hFn).2.1)
    (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [pslLoadFileErrnoSpec, Libpsl.PslSafety.strP, CTy.unqual])
    herrno htyped hcs g hSpre hSro
    (fun rv _ m' hpost => .inr ⟨rv, castVal_ctxPtr_self m' rv (by
      rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, _⟩
      · exact .inl rfl
      · exact .inr ⟨cb, rfl⟩)⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', hpost, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  dsimp only [pslLoadFileErrnoSpec, CTy.isVoid, Bool.false_eq_true, ↓reduceIte] at hcast
  rcases hpost with ⟨rfl, hlErr⟩ | ⟨cb, rfl, hlCtx⟩
  · rw [castVal_ctxPtr_self m' .null (.inl rfl)] at hcast; cases hcast
    exact ⟨hos', errnoGlobal4_of_errnoSlot_holds hH' hlErr,
      by simp only [psl_load_file_contract]; exact ⟨.inl trivial, trivial⟩,
      by simpa [psl_load_file_contract] using hframe⟩
  · rw [castVal_ctxPtr_self m' (.ptr cb 0) (.inr ⟨cb, rfl⟩)] at hcast; cases hcast
    have hfl : HasLayout prog.tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL := by
      rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    have hszC : sizeofTy prog.tags Contract.ctxTy = 40 := by rw [hpt.1]; exact allFiles_ctxTy_size
    have halC : alignofTy prog.tags Contract.ctxTy = 8 := by rw [hpt.1]; exact allFiles_ctxTy_align
    obtain ⟨he4', hloaded⟩ := errnoGlobal4_and_loaded_of_post hfl hszC halC hH' hlCtx
    exact ⟨hos', he4', by simp only [psl_load_file_contract]; exact ⟨.inr (.inr hloaded), trivial⟩,
      by simpa [psl_load_file_contract] using hframe⟩

/-- Unconditional `ApiCallSafeAt` for `psl_load_file` under `ErrnoGlobal4 view.errnoBlock m`. -/
theorem psl_load_file_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_load_file_contract := by
  intro os args s0 herrno hpre htyped hcs
  obtain ⟨hsafe, hres⟩ := psl_load_file_runtime_safe_errno init hRT hview hkept he4 herrno hpre htyped hcs
  exact ⟨hsafe, fun ret m' os' hstar => let ⟨h1, _, h3, h4⟩ := hres ret m' os' hstar; ⟨h1, h3, h4⟩⟩

/-- Unconditional operational safety + `ErrnoGlobal4` preservation for `psl_latest`
(zero `hfnameNe` hypothesis!). -/
theorem psl_latest_runtime_safe_errno {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {args : List Val} {s0 : RunState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m)
    (herrno : os.errnoBlk = view.errnoBlock)
    (hpre : psl_latest_contract.pre prog.tags (fun _ => False) view m args)
    (htyped : ArgsWellTyped psl_latest_contract.paramTys args)
    (hcs : callState prog gEnv m os "psl_latest" args = some s0) :
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      ErrnoGlobal4 view.errnoBlock m' ∧
      psl_latest_contract.post prog.tags (fun _ => False) view m args ret m' view ∧
      FramePreserved m m' (psl_latest_contract.modSet prog.tags (fun _ => False) view m args) := by
  obtain ⟨eblk0, he0, hek0, hep0, hesz0⟩ := he4
  obtain ⟨bBuiltin, G, hviewBuilt, hBuiltG, hG_ok, hGlL, hGlLS, hGlP, hFt, hDf, hFn⟩ :=
    init_all_loader_globals init hview hkept
  have hBuiltLk : prog.globalEnv.lookup "builtin_psl" = some (bBuiltin, Libpsl.PslSafety.builtinTy) := by
    have hst := Libpsl.Proof.initialized_static_env_empty init (name := "psl_builtin")
    have := hGlP.builtin "psl_builtin" (by simp [Libpsl.PslSafety.builtinUsers])
    rwa [hst, List.nil_append] at this
  have hpt := VCGen.Call.initProg_progOfTUs init
  have hlen := htyped.1
  rcases args with _ | ⟨fnv, _ | _⟩ <;>
    try (simp [psl_latest_contract, pslTU_fn_psl_latest] at hlen)
  have hpre' : fnv = .null ∨ C99.Spec.CString m fnv := by
    simpa [psl_latest_contract] using hpre
  let F := frameOutside m (Contract.freshErrno view m)
  have hSlot0 : sepList [ErrnoSlot view.errnoBlock eblk0] (PMem.single view.errnoBlock eblk0) :=
    sep_emp_right.mpr ⟨eblk0, rfl, ErrnoStateBlk.refl hek0 hep0 hesz0⟩
  have hGex : ∃ g : Option StrG,
      (pslLatestErrnoSpec view.errnoBlock eblk0 bBuiltin prog.tags).pre g [fnv] (PMem.single view.errnoBlock eblk0) ∧
      (pslLatestErrnoSpec view.errnoBlock eblk0 bBuiltin prog.tags).ro g [fnv] F := by
    rcases hpre' with rfl | hcsFn
    · exact ⟨none, ⟨rfl, hSlot0⟩, trivial⟩
    · obtain ⟨sg, rfl, hqs⟩ := queryStr_of_cString_errno he0 hcsFn
      exact ⟨some sg, ⟨rfl, hSlot0⟩, hqs⟩
  obtain ⟨g, hSpre, hSro⟩ := hGex
  obtain ⟨hsafe, hres⟩ := loader_errno_adequacy init hRT hG_ok he0 hek0
    (fun obs Q hnr => (loader_errno_all_fnValid init hRT hnr hesz0 (fun b blk hb => (hG_ok b blk hb).2)
      hBuiltG hBuiltLk hGlL hGlLS hGlP hFt hDf hFn).2.2)
    (by rw [hpt.2.2.1]; rfl) rfl
    (by simp [pslLatestErrnoSpec, Libpsl.PslSafety.strP, CTy.unqual])
    herrno htyped hcs g hSpre hSro
    (fun rv _ m' hpost => .inr ⟨rv, castVal_ctxPtr_self m' rv (by
      rcases hpost with ⟨rfl, _⟩ | ⟨cb, rfl, _⟩
      · exact .inr ⟨bBuiltin, rfl⟩
      · exact .inr ⟨cb, rfl⟩)⟩)
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos', ⟨rv, h', hpost, hH', hcast⟩, hframe⟩ := hres ret m' os' hstar
  dsimp only [pslLatestErrnoSpec, CTy.isVoid, Bool.false_eq_true, ↓reduceIte] at hcast
  rcases hpost with ⟨rfl, hlErr⟩ | ⟨cb, rfl, hlCtx⟩
  · rw [castVal_ctxPtr_self m' (.ptr bBuiltin 0) (.inr ⟨bBuiltin, rfl⟩)] at hcast; cases hcast
    exact ⟨hos', errnoGlobal4_of_errnoSlot_holds hH' hlErr,
      by simp only [psl_latest_contract]; exact ⟨.inr (.inl ⟨bBuiltin, rfl, (hviewBuilt bBuiltin).mpr rfl⟩), trivial⟩,
      by simpa [psl_latest_contract] using hframe⟩
  · rw [castVal_ctxPtr_self m' (.ptr cb 0) (.inr ⟨cb, rfl⟩)] at hcast; cases hcast
    have hfl : HasLayout prog.tags (.structTy "psl_ctx_st") Libpsl.PslSafety.ctxL := by
      rw [hpt.1]; exact hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
    have hszC : sizeofTy prog.tags Contract.ctxTy = 40 := by rw [hpt.1]; exact allFiles_ctxTy_size
    have halC : alignofTy prog.tags Contract.ctxTy = 8 := by rw [hpt.1]; exact allFiles_ctxTy_align
    obtain ⟨he4', hloaded⟩ := errnoGlobal4_and_loaded_of_post hfl hszC halC hH' hlCtx
    exact ⟨hos', he4', by simp only [psl_latest_contract]; exact ⟨.inr (.inr hloaded), trivial⟩,
      by simpa [psl_latest_contract] using hframe⟩

/-- Unconditional `ApiCallSafeAt` for `psl_latest` under `ErrnoGlobal4 view.errnoBlock m`. -/
theorem psl_latest_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hRT : RuntimeContracts prog strictPointerConfig ext isOpen)
    (hview : ApiViewBound prog m0 os0 isOpen view)
    (hkept : ApiGlobalsKept prog m0 m)
    (he4 : ErrnoGlobal4 view.errnoBlock m) :
    ApiCallSafeAt prog gEnv ext view m psl_latest_contract := by
  intro os args s0 herrno hpre htyped hcs
  obtain ⟨hsafe, hres⟩ := psl_latest_runtime_safe_errno init hRT hview hkept he4 herrno hpre htyped hcs
  exact ⟨hsafe, fun ret m' os' hstar => let ⟨h1, _, h3, h4⟩ := hres ret m' os' hstar; ⟨h1, h3, h4⟩⟩

end Libpsl.Proof.Psl
