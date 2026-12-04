import Libpsl.Proof.Psl.LibcFnValid
import Libpsl.Proof.Psl.SepErrno
import Libpsl.Proof.Psl.Ascii
import Libpsl.Proof.Psl.MetadataApi
import Libpsl.Proof.Psl.ApiView
import Libpsl.Proof.Handles.FreeStatic
import SepLogic.Lend
import SepLogic.HeapArr
import SepLogic.Tactic
import SepLogic.Unit

/-!
# Complete Public API Safety for `psl_str_to_utf8lower` (`Libpsl.Proof.Psl.Utf8LowerApi`)

Verifies `psl_strdup` and `psl_str_to_utf8lower` in `SepLogic` against
`Libpsl.External.RuntimeContracts`, handling arbitrary aliasing among `str`, `lower`, and
`view.errnoBlock` (including nonzero `lower` offset), and lifts via
`SepErrno.apiCallSafe_of_restrict_errno_table` to full unconditional
`ApiCallSafeAt` for `psl_str_to_utf8lower_contract`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec Libpsl.Psl

/-! ## 1. Raw-block, Errno-aware Ownership Atoms, and Helpers -/

/-- Exact ownership of a single block with concrete contents `blk`. -/
def rawBlock (b : BlockId) (blk : Block) : HProp :=
  fun h => h = PMem.single b blk

/-- Optional exact block ownership. -/
def optBlock (b : BlockId) : Option Block → HProp
  | none => emp
  | some blk => rawBlock b blk

/-- Ownership of block `b` with arbitrary contents (e.g. after `writeErrno`). -/
def anyBlock (b : BlockId) : HProp :=
  fun h => ∃ blk, h = PMem.single b blk

/-- Optional arbitrary-contents ownership of `b`. -/
def optAnyBlock (b : BlockId) (has : Bool) : HProp :=
  if has then anyBlock b else emp

/-- Optional exact ownership of a `(BlockId, Block)` pair. -/
def optBlockPair : Option (BlockId × Block) → HProp
  | none => emp
  | some (b, blk) => rawBlock b blk

private theorem lt_nextBlock_of_G {m : Mem} {h F G : PMem} {bG eBlk : BlockId} {blkG : Block}
    (hH : Holds m h F) (hG : G.Sub F) (hGb : G bG = some blkG) (hlt : eBlk < bG) :
    eBlk < m.nextBlock := by
  have hmG : m.blocks bG = some blkG := hH.2 bG blkG (.inr (hG bG blkG hGb))
  exact Classical.byContradiction fun hge => by
    have hnone := m.fresh bG (Nat.le_of_not_lt fun hlt' => hge (Nat.lt_trans hlt hlt'))
    rw [hmG] at hnone; cases hnone

private theorem writeBytes_meta {m m' : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {bytes : List MemByte}
    (hb : m.blocks b = some blk) (hwr : m.writeBytes b off bytes = some m') :
    ∃ blk', m'.blocks b = some blk' ∧
      blk'.size = blk.size ∧ blk'.align = blk.align ∧ blk'.perm = blk.perm ∧
      blk'.kind = blk.kind ∧ blk'.baseAddr = blk.baseAddr :=
  ⟨_, writeBytes_blocks_eq hb hwr, rfl, rfl, rfl, rfl, rfl⟩

private theorem holds_after_writeBytes_raw {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {off : Int64} {bytes : List MemByte} {F : PMem}
    (hH : Holds m (PMem.single b blk) F)
    (hwr : m.writeBytes b off bytes = some m')
    (hb' : m'.blocks b = some blk') :
    Holds m' (PMem.single b blk') F := by
  refine ⟨?_, ?_⟩
  · intro x
    rcases hH.1 x with hl | hr
    · by_cases hx : x = b
      · subst hx; simp [PMem.single] at hl
      · exact .inl (by simp [PMem.single, hx])
    · exact .inr hr
  · intro x bx hmem
    rcases hmem with hl | hr
    · simp only [PMem.single] at hl
      split at hl
      · rename_i heq; cases hl; subst x; exact hb'
      · cases hl
    · have hne : x ≠ b := by
        intro heq; subst heq
        rcases hH.1 x with h1 | h2
        · simp [PMem.single] at h1
        · rw [h2] at hr; cases hr
      rw [writeBytes_blocks_ne hwr hne]
      exact hH.2 x bx (.inr hr)

private theorem holds_after_writeBytes_other {m m' : Mem} {b : BlockId}
    {off : Int64} {bytes : List MemByte} {h F : PMem}
    (hH : Holds m h F) (hh : h b = none) (hF : F b = none)
    (hwr : m.writeBytes b off bytes = some m') :
    Holds m' h F := by
  refine ⟨hH.1, ?_⟩
  intro x bx hmem
  have hne : x ≠ b := by
    intro heq; subst heq
    rcases hmem with hl | hr
    · rw [hh] at hl; cases hl
    · rw [hF] at hr; cases hr
  rw [writeBytes_blocks_ne hwr hne]
  exact hH.2 x bx hmem

private theorem arr_isStr_to_ownedCString {tags : TypeEnv} {m : Mem} {hb : BlockId}
    {sn : Nat} {vals : Nat → Option Val} {h : PMem}
    (harr : arr tags .heap hb (.int .i8) (sn + 1) vals h)
    (hstr : IsStr vals sn)
    (hsub : ∀ b blk, h b = some blk → m.blocks b = some blk) :
    Libpsl.Contract.ownedCString m (.ptr hb 0) := by
  unfold arr at harr
  obtain ⟨hblk, hEq, hsz, _, hkind, _, hread⟩ := harr
  subst hEq
  have hmhb : m.blocks hb = some hblk := hsub hb hblk (PMem.single_self hb hblk)
  have hsz1 : sizeofTy tags (.int .i8) = 1 := sizeofTy_int tags .i8
  have hlt : sn < hblk.size := by rw [hsz1] at hsz; omega
  obtain ⟨bv0, hval0, hbv0⟩ := hstr.1
  obtain ⟨u0, hu0, hxu0⟩ := byte_of_elem (tags := tags) (b := hb) (el := .int .i8) (k := .i8)
    ⟨rfl, rfl⟩ hlt (hread sn _ (Nat.lt_succ_self sn) hval0)
  have hu0z : u0 = 0 := hxu0.mp hbv0
  subst hu0z
  have hsb : StrBlk hblk 0 sn := by
    refine ⟨by rw [Nat.zero_add]; exact hlt, ?_, by rw [Nat.zero_add]; exact hu0⟩
    intro i hi
    obtain ⟨bvi, hvali, hbvi⟩ := hstr.2 i hi
    obtain ⟨ui, hui, hxui⟩ := byte_of_elem (tags := tags) (b := hb) (el := .int .i8) (k := .i8)
      ⟨rfl, rfl⟩ (by omega) (hread i _ (by omega) hvali)
    exact ⟨ui, by rw [Nat.zero_add]; exact hui, fun h0 => hbvi (hxui.mpr h0)⟩
  have hlen0 : m.strlenAt hb (Int64.ofInt 0) = some sn :=
    strlenAt_of_block hmhb (Int.le_refl 0) hsb
  have h0eq : Int64.ofInt 0 = (0 : Int64) := by decide
  rw [h0eq] at hlen0
  exact ⟨hb, hblk, rfl, hmhb, hkind, ⟨hb, 0, sn, rfl, hlen0⟩⟩

private theorem slot_ne_eBlk {tags : TypeEnv} {kd : AllocKind} {b eBlk : BlockId} {ty : CTy}
    {v? : Option Val} {h : PMem} (hne : b ≠ eBlk) (hs : slot tags kd b ty v? h) :
    h eBlk = none := by
  unfold slot at hs
  obtain ⟨blk, rfl, _⟩ := hs
  simp [PMem.single, Ne.symm hne]

private theorem sepList_slot_eBlk_none {eBlk : BlockId} {h : PMem}
    {atoms : List HProp} (hall : ∀ P ∈ atoms, ∀ hP, P hP → hP eBlk = none)
    (hl : sepList atoms h) : h eBlk = none := by
  induction atoms generalizing h with
  | nil => exact hl ▸ rfl
  | cons P rest ih =>
      obtain ⟨h1, h2, _, rfl, hP, hR⟩ := hl
      have h1e := hall P (by simp) h1 hP
      have h2e := ih (fun Q hQ => hall Q (by simp [hQ])) hR
      simp [PMem.union, h1e, h2e]

private theorem strBlk_of_strlenAt_go {blk : Block} {start n : Nat} :
    ∀ d i, d = blk.size - i → start ≤ i →
      Mem.strlenAt.go blk start i = some n →
      start + n < blk.size ∧
      (∀ j, i ≤ j → j < start + n → ∃ u : UInt8, blk.bytes j = .byte u ∧ u ≠ 0) ∧
      blk.bytes (start + n) = .byte 0 := by
  intro d
  induction d with
  | zero =>
      intro i hd _ hgo
      rw [Mem.strlenAt.go] at hgo
      have hnot : ¬ i < blk.size := by omega
      simp [hnot] at hgo
  | succ d ih =>
      intro i hd hle hgo
      rw [Mem.strlenAt.go] at hgo
      have hlt : i < blk.size := by omega
      simp only [hlt, ↓reduceDIte] at hgo
      split at hgo
      · rename_i hbyte0
        simp only [Option.some.injEq] at hgo
        have hsn : start + n = i := by omega
        exact ⟨by omega, fun j hj1 hj2 => by omega, hsn ▸ hbyte0⟩
      · rename_i u hne0 hbyte
        obtain ⟨hsz, hnz, hz⟩ := ih (i + 1) (by omega) (by omega) hgo
        refine ⟨hsz, fun j hj1 hj2 => ?_, hz⟩
        by_cases hji : j = i
        · subst hji; exact ⟨u, hbyte, hne0⟩
        · exact hnz j (by omega) hj2
      · cases hgo

private theorem strBlk_of_strlenAt' {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (h : m.strlenAt b off = some n) :
    0 ≤ off.toInt ∧ ∃ blk, m.blocks b = some blk ∧ StrBlk blk off.toInt.toNat n := by
  unfold Mem.strlenAt at h
  cases hb : m.blocks b with
  | none => simp [hb, bind, Option.bind] at h
  | some blk =>
      simp only [hb, bind, Option.bind] at h
      by_cases hbd : 0 ≤ off.toInt ∧ off.toInt.toNat ≤ blk.size
      · have hg : (decide (0 ≤ off.toInt) && decide (off.toInt.toNat ≤ blk.size)) = true := by
          simp only [hbd.1, hbd.2, decide_true, Bool.and_self]
        simp only [hg, guard_true] at h
        obtain ⟨hsz, hnz, hz⟩ := strBlk_of_strlenAt_go (blk.size - off.toInt.toNat) off.toInt.toNat rfl (Nat.le_refl _) h
        refine ⟨hbd.1, blk, rfl, hsz, fun i hi => hnz (off.toInt.toNat + i) (by omega) (by omega), hz⟩
      · have hg : (decide (0 ≤ off.toInt) && decide (off.toInt.toNat ≤ blk.size)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h1 : 0 ≤ off.toInt
          · exact .inr (fun h2 => hbd ⟨h1, h2⟩)
          · exact .inl h1
        simp only [hg, guard, Bool.false_eq_true, ↓reduceIte] at h
        cases h

private theorem isStr_setAt_nonzero {vals : Nat → Option Val} {sn idx : Nat} {bv' : BitVec 8}
    (hstr : IsStr vals sn) (hidx : idx < sn) (hnz : bv'.toNat ≠ 0) :
    IsStr (setAt vals idx (some (.int .i8 bv'))) sn := by
  constructor
  · obtain ⟨bv0, h0, hz⟩ := hstr.1
    refine ⟨bv0, ?_, hz⟩
    rw [setAt_ne _ _ (by omega)]
    exact h0
  · intro i hi
    by_cases heq : i = idx
    · subst heq
      exact ⟨bv', setAt_same _ _ _, hnz⟩
    · rw [setAt_ne _ _ heq]
      exact hstr.2 i hi

private theorem fstr_to_ascii_fstr {F : PMem} {b : BlockId} {o : Int} {n : Nat}
    (h : C99.Logic.FStr F b o n) : Libpsl.Proof.FStr F b o n := by
  obtain ⟨ho, blk, hb, hlt, hnz, hz⟩ := h
  exact ⟨ho, blk, hb, hlt, hz, hnz⟩

/-! ## 2. Errno-Block-Carrying `malloc` and `psl_strdup` Specs & Proofs -/

/-- `malloc` spec that optionally carries `eBlk` as an owned atom in `h`.
On success, `eBlk` is returned completely unchanged alongside the fresh heap block;
on failure (`NULL`), `eBlk` may have been updated by `writeErrno`. -/
def mallocSpecE (eBlk : BlockId) : FnSpec where
  paramTys := [.typedef "size_t" (.int .u64)]
  retTy := .ptr .void
  ghost := BitVec 64 × Option Block
  pre := fun g args h => args = [.int .u64 g.1] ∧ optBlock eBlk g.2 h
  ro := fun _ _ F => F eBlk = none
  post := fun g _ rv h =>
    (rv = .null ∧ optAnyBlock eBlk g.2.isSome h) ∨
    (∃ hb : BlockId, rv = .ptr hb 0 ∧ sep (optBlock eBlk g.2) (heapBlock hb g.1.toNat) h)

private theorem extOk_malloc_inv_E {n : BitVec 64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "malloc")
    (hargs : args = [.int .u64 n]) :
    osB = osA ∧
      ((retA = .null ∧ mB = mA) ∨
       (retA = .ptr mA.nextBlock 0 ∧ mA.blocks mA.nextBlock = none ∧
         ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
           blk.size = n.toNat ∧ ∀ b, b ≠ mA.nextBlock → mB.blocks b = mA.blocks b)) := by
  cases hext
  case malloc_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  case malloc_ok k hsz base hba bid halloc =>
    injection hargs with hhead; injection hhead with _ hbv
    have hkn : k = n.toNat := by
      have hto := congrArg BitVec.toNat hbv
      have hlt64 : k < 2 ^ 64 := Nat.lt_trans hsz (by rw [ptrDiffLimit_val]; decide)
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using hto
    subst hkn
    have hbid : bid = mA.nextBlock := (congrArg Prod.fst halloc).symm
    have hmB : mB = (mA.alloc n.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba).2 :=
      (congrArg Prod.snd halloc).symm
    subst hbid hmB
    exact ⟨rfl, .inr ⟨rfl, mA.fresh _ (Nat.le_refl _), _,
      alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl,
      fun b hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem malloc_fnValid_E {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId}
    (hnfn : prog.fns "malloc" = none)
    (hok : ∀ args m os ret m' os', ext "malloc" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ External.MallocOk args m os ret m' os')
    (hub : ∀ args m os, ext "malloc" args m os .ub →
      ¬ ∃ ret m' os', External.MallocOk args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "malloc" (mallocSpecE eBlk) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hFe hH _ hk
  obtain ⟨rfl, hopt⟩ := hpre
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨Val.null, m, os, rfl, .inl ⟨rfl, .inl rfl⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, rfl, hcase⟩ := hok _ _ _ _ _ _ hext
    rcases hcase with ⟨rfl, hfail⟩ | ⟨hb0, off0, rfl, hextOk⟩
    · rcases hfail with rfl | ⟨herr, _⟩
      · cases g2 : g.2 with
        | none =>
            rw [g2] at hopt
            exact hk _ _ _ h (.inl ⟨rfl, by simpa [optAnyBlock, optBlock, g2] using hopt⟩) hH
        | some eblk =>
            rw [g2] at hopt
            have heq : h = PMem.single eBlk eblk := hopt
            exact hk _ _ _ h (.inl ⟨rfl, by simp [optAnyBlock, anyBlock, g2]; exact ⟨eblk, heq⟩⟩) hH
      · cases g2 : g.2 with
        | none =>
            rw [g2] at hopt
            have hh : h = PMem.empty := hopt
            have hH' : Holds m' h F := by
              unfold Libc.writeErrno at herr
              rw [hos] at herr
              exact holds_after_writeBytes_other hH (by simp [hh, PMem.empty]) hFe herr
            exact hk _ _ _ h (.inl ⟨rfl, by simpa [optAnyBlock, optBlock, g2] using hopt⟩) hH'
        | some eblk =>
            rw [g2] at hopt
            have heq : h = PMem.single eBlk eblk := hopt
            subst heq
            have hmb : m.blocks eBlk = some eblk := hH.2 eBlk eblk (.inl (by simp [PMem.single]))
            unfold Libc.writeErrno at herr
            rw [hos] at herr
            obtain ⟨eblk', hmb', _⟩ := writeBytes_meta hmb herr
            have hH' := holds_after_writeBytes_raw hH herr hmb'
            exact hk _ _ _ (PMem.single eBlk eblk')
              (.inl ⟨rfl, by simp [optAnyBlock, anyBlock, g2]; exact ⟨eblk', rfl⟩⟩) hH'
    · obtain ⟨_, hres⟩ := extOk_malloc_inv_E hextOk rfl rfl
      rcases hres with ⟨hnull, _⟩ | ⟨hptr, hfresh, blk, hmb', hkind, hperm, hsize, hother⟩
      · cases hnull
      · cases hptr
        have hdisjH : PMem.Disj h (PMem.single m.nextBlock blk) := by
          intro x
          by_cases hx : x = m.nextBlock
          · subst hx; left
            cases hx' : h m.nextBlock with
            | none => rfl
            | some bx =>
                have := hH.2 m.nextBlock bx (.inl hx')
                rw [hfresh] at this; cases this
          · right; simp [PMem.single, hx]
        have hdisjF : PMem.Disj (PMem.union h (PMem.single m.nextBlock blk)) F := by
          intro x
          by_cases hx : x = m.nextBlock
          · subst hx; right
            cases hx' : F m.nextBlock with
            | none => rfl
            | some bx =>
                have := hH.2 m.nextBlock bx (.inr hx')
                rw [hfresh] at this; cases this
          · rcases hH.1 x with hl | hr
            · left; simp [PMem.union, hl, PMem.single, hx]
            · right; exact hr
        have hH' : Holds m' (PMem.union h (PMem.single m.nextBlock blk)) F := by
          refine ⟨hdisjF, ?_⟩
          intro x bx hmem
          rcases hmem with hl | hr
          · rcases PMem.union_some.mp hl with hl1 | hl2
            · have hne : x ≠ m.nextBlock := by
                intro heq; subst heq
                have := hH.2 m.nextBlock bx (.inl hl1)
                rw [hfresh] at this; cases this
              rw [hother x hne]
              exact hH.2 x bx (.inl hl1)
            · have ⟨hxeq, hbx⟩ : x = m.nextBlock ∧ bx = blk := by
                simp only [PMem.single] at hl2
                split at hl2 <;> simp_all
              subst hxeq hbx; exact hmb'
          · have hne : x ≠ m.nextBlock := by
              intro heq; subst heq
              have := hH.2 m.nextBlock bx (.inr hr)
              rw [hfresh] at this; cases this
            rw [hother x hne]
            exact hH.2 x bx (.inr hr)
        have hheap : heapBlock m.nextBlock g.1.toNat (PMem.single m.nextBlock blk) :=
          ⟨blk, rfl, hkind, hperm, by omega⟩
        exact hk _ _ _ (PMem.union h (PMem.single m.nextBlock blk))
          (.inr ⟨m.nextBlock, rfl, h, PMem.single m.nextBlock blk, hdisjH, rfl, hopt, hheap⟩) hH'

/-- `psl_strdup` spec carrying optional `eBlk` ownership so callers can alias `s` with `eBlk`. -/
def strdupSpecE (eBlk : BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .ptr (.int .i8)
  ghost := C99.Logic.StrG × Option Block
  pre := fun g args h => args = [.ptr g.1.b (Int64.ofInt g.1.o)] ∧ optBlock eBlk g.2 h
  ro := fun g _ F => F eBlk = none ∧
    match g.2 with
    | none => C99.Logic.FStr F g.1.b g.1.o g.1.n
    | some eblk => C99.Logic.FStr (PMem.union (PMem.single eBlk eblk) F) g.1.b g.1.o g.1.n
  post := fun g _ rv h =>
    (rv = .null ∧ optAnyBlock eBlk g.2.isSome h) ∨
    (∃ hb vals, rv = .ptr hb 0 ∧ IsStr vals g.1.n ∧
      sep (optBlock eBlk g.2) (arr tags .heap hb (.int .i8) (g.1.n + 1) vals) h)

private theorem optBlock_union_fstr {eBlk b : BlockId} {o : Int} {n : Nat}
    {eblk? : Option Block} {h2 F : PMem}
    (hopt : optBlock eBlk eblk? h2)
    (hro : match eblk? with
      | none => C99.Logic.FStr F b o n
      | some eblk => C99.Logic.FStr (PMem.union (PMem.single eBlk eblk) F) b o n)
    (hsub : PMem.Sub F (PMem.union h2 F)) :
    C99.Logic.FStr (PMem.union h2 F) b o n := by
  cases eblk? with
  | none => exact hro.mono hsub
  | some eblk =>
      have heq : h2 = PMem.single eBlk eblk := hopt
      subst heq
      exact hro

/-! ## 3. Custom `SafeN` Rules for `rawBlock` Pointer Cells and Owned `i8` Arrays -/

/-- Writing a pointer value into a writable, aligned, in-bounds `rawBlock` atom. -/
private theorem SafeN.rawBlock_assign_ptr {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n i : Nat} {lb hb : BlockId} {lo : Int64} {lblk : Block} {vty : CTy}
    {atoms : List HProp} {F : PMem} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (rawBlock lb lblk))
    (hperm : lblk.perm = .rw)
    (hin : Mem.inBounds lblk lo (sizeofTy prog.tags (.ptr (.int .i8))) = true)
    (hal : Mem.isAligned lblk lo (alignofTy prog.tags (.ptr (.int .i8))) = true)
    (hmods : mods.conflicts lb lo (sizeofTy prog.tags (.ptr (.int .i8))) = false)
    (hk : ∀ m' lblk',
      (∀ m1, m1.blocks lb = some lblk' → Sem.readVal prog.tags m1 lb lo (.ptr (.int .i8)) = some (.ptr hb 0)) →
      St m' (replaceAt atoms i (rawBlock lb lblk')) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr hb 0) (.ptr (.int .i8))) fs) ctx
          (⟨lb, lo, sizeofTy prog.tags (.ptr (.int .i8))⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr hb 0) vty)
        (.assignRhsF .eq lb lo (.ptr (.int .i8)) :: fs)) ctx mods) env blks m os k) := by
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨h1, h2, hdisj, rfl, hraw, hrest⟩ := (sepList_nth hi).mp hl
  have h1eq : h1 = PMem.single lb lblk := hraw
  subst h1eq
  have hmlb : m.blocks lb = some lblk :=
    hH.2 lb lblk (.inl (PMem.union_some.mpr (.inl (by simp [PMem.single]))))
  have hsz8 : sizeofTy prog.tags (.ptr (.int .i8)) = 8 := by simp [sizeofTy]
  have hal8 : alignofTy prog.tags (.ptr (.int .i8)) = 8 := by simp [alignofTy]
  rw [hsz8] at hin
  rw [hal8] at hal
  have hwrEx : ∃ m', writeVal m lb lo (.ptr (.int .i8)) (.ptr hb 0) = some m' := by
    unfold writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, hmlb, CTy.unqual, hal, bind, Option.bind]
    have hlen8 : (Mem.encodePtr hb 0).length = 8 := by simp [Mem.encodePtr]
    unfold Mem.writeBytes
    split
    · rename_i h; rw [hmlb] at h; cases h
    · rename_i blk0 h; rw [hmlb] at h; cases h
      simp [hperm, hlen8, hin]
  obtain ⟨m', hwr⟩ := hwrEx
  have hwb : m.writeBytes lb lo (Mem.encodePtr hb 0) = some m' := by
    unfold writeVal at hwr
    simp only [CTy.isConst, Bool.not_false, guard_true, hmlb, CTy.unqual, hal,
      bind, Option.bind] at hwr
    exact hwr
  have hblk' := writeBytes_blocks_eq hmlb hwb
  let lblk' : Block := { lblk with bytes := (fun idx =>
    if lo.toInt.toNat ≤ idx ∧ idx < lo.toInt.toNat + (Mem.encodePtr hb 0).length then
      (Mem.encodePtr hb 0)[idx - lo.toInt.toNat]?.getD .undef
    else lblk.bytes idx) }
  have hread' : ∀ m1, m1.blocks lb = some lblk' →
      Sem.readVal prog.tags m1 lb lo (.ptr (.int .i8)) = some (.ptr hb 0) := by
    have h0 := readVal_writeVal_ptr prog.tags hmlb (by simp [Storable]) hwr
    have hcanon : canonVal .ptr (.ptr hb 0) = .ptr hb 0 := rfl
    rw [hcanon] at h0
    intro m1 hm1
    have hEq : m1.blocks lb = m'.blocks lb := hm1.trans hblk'.symm
    have hrv : Sem.readVal prog.tags m1 lb lo (.ptr (.int .i8)) =
        Sem.readVal prog.tags m' lb lo (.ptr (.int .i8)) := by
      unfold Sem.readVal
      simp only [CTy.unqual, hEq, Mem.readBytes]
    exact hrv.trans h0
  have hdisj' : PMem.Disj (PMem.single lb lblk') h2 := by
    intro x
    rcases hdisj x with hL | hR
    · by_cases hx : x = lb
      · subst hx; simp [PMem.single] at hL
      · exact .inl (by simp [PMem.single, hx])
    · exact .inr hR
  have hS' : St m' (replaceAt atoms i (rawBlock lb lblk')) F := by
    refine ⟨PMem.union (PMem.single lb lblk') h2,
      (sepList_replace hi).mpr ⟨PMem.single lb lblk', h2, hdisj', rfl, rfl, hrest⟩, ?_, ?_⟩
    · intro x
      rcases hH.1 x with hL | hR
      · by_cases hx : x = lb
        · subst hx; simp [PMem.union, PMem.single] at hL
        · left; simp only [PMem.union, PMem.single, hx, ↓reduceIte]
          simpa [PMem.union, PMem.single, hx] using hL
      · exact .inr hR
    · intro x bx hmem
      by_cases hx : x = lb
      · subst x
        rcases hmem with hL | hR
        · rcases PMem.union_some.mp hL with h1' | h2'
          · have hbx : bx = lblk' := by
              simp only [PMem.single, ↓reduceIte, Option.some.injEq] at h1'; exact h1'.symm
            subst hbx; exact hblk'
          · rcases hdisj lb with h1' | h2''
            · simp [PMem.single] at h1'
            · rw [h2''] at h2'; cases h2'.2
        · rcases hH.1 lb with h1' | h2'
          · simp [PMem.union, PMem.single] at h1'
          · rw [h2'] at hR; cases hR
      · rw [writeBytes_blocks_ne hwb hx]
        apply hH.2 x bx
        rcases hmem with hL | hR
        · left
          rcases PMem.union_some.mp hL with h1' | h2'
          · simp [PMem.single, hx] at h1'
          · exact PMem.union_some.mpr (.inr ⟨by simp [PMem.single, hx], h2'.2⟩)
        · exact .inr hR
  have hcast : castVal m (.ptr (.int .i8)) (.ptr hb 0) = some (.ptr hb 0) :=
    castVal_ptr_eq rfl hb 0
  refine SafeN.of_exprPure ?_ (hk m' lblk' hread' hS')
  unfold stepExprPure
  rw [hsz8] at hmods
  simp [hmods, assignOpToBin?, writePlace_scalar (sk := .ptr) rfl hcast hwr]

/-- Reading a pointer value from a `rawBlock` atom at arbitrary offset `lo`. -/
private theorem SafeN.rawBlock_deref_read_ptr {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {n i : Nat} {lb : BlockId} {lo : Int64} {lblk : Block} {pty el : CTy}
    {v : Val} {atoms : List HProp} {F : PMem} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (rawBlock lb lblk))
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = .ptr (.int .i8))
    (hmods : mods.conflicts lb lo (sizeofTy prog.tags el) = false)
    (hread : ∀ m1, m1.blocks lb = some lblk →
      Sem.readVal prog.tags m1 lb lo (.ptr (.int .i8)) = some v)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr lb lo) pty) (.derefF .rval :: fs)) ctx mods)
        env blks m os k) := by
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨h1, h2, _, rfl, hraw, _⟩ := (sepList_nth hi).mp hl
  have h1eq : h1 = PMem.single lb lblk := hraw
  subst h1eq
  have hmlb : m.blocks lb = some lblk :=
    hH.2 lb lblk (.inl (PMem.union_some.mpr (.inl (by simp [PMem.single]))))
  have hsk : scalarKind? el = some .ptr := by unfold scalarKind?; rw [hel]
  have hrd : readVal prog.tags m lb lo el = some v := by
    rw [← readVal_unqual, hel]; exact hread m hmlb
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readPlace_scalar hsk hmods hrd]

/-- Dereferencing `*p` from an owned `arr` of `i8` at offset `idx`. -/
private theorem SafeN.arr_deref_read_i8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n i len idx : Nat} {hb : BlockId} {kd : AllocKind} {pty el : CTy}
    {vals : Nat → Option Val} {bv : BitVec 8}
    {atoms : List HProp} {F : PMem} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (arr prog.tags kd hb (.int .i8) len vals))
    (hpty : pty.unqual = .ptr el) (hel : el.unqual = .int .i8)
    (hmods : mods.conflicts hb (Int64.ofInt (idx : Int)) (sizeofTy prog.tags el) = false)
    (hlt : idx < len) (hv : vals idx = some (.int .i8 bv))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i8 bv) el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr hb (Int64.ofInt (idx : Int))) pty)
        (.derefF .rval :: fs)) ctx mods) env blks m os k) := by
  have hsk : scalarKind? el = some (.int .i8) := by unfold scalarKind?; rw [hel]
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_int prog.tags .i8
  have hrd0 := hS.arr_read hi hlt hv
  rw [hsz1] at hrd0
  simp only [Int.ofNat_one, Int.mul_one] at hrd0
  have hrd : readVal prog.tags m hb (Int64.ofInt (idx : Int)) el = some (.int .i8 bv) := by
    rw [← readVal_unqual, hel]; exact hrd0
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hpty, readPlace_scalar hsk hmods hrd]

/-- Compound addition `*p += 'a' - 'A'` (adding 32) on an uppercase ASCII byte in an owned `i8` array. -/
private theorem SafeN.arr_assign_add_upper {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n i len idx : Nat} {hb : BlockId} {kd : AllocKind}
    {vals : Nat → Option Val} {bv : BitVec 8}
    {atoms : List HProp} {F : PMem} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (arr prog.tags kd hb (.int .i8) len vals))
    (hmods : mods.conflicts hb (Int64.ofInt (idx : Int)) (sizeofTy prog.tags (.int .i8)) = false)
    (hlt : idx < len) (hv : vals idx = some (.int .i8 bv))
    (hlo : 65 ≤ bv.toInt) (hhi : bv.toInt ≤ 90)
    (hk : ∀ m' (bv' : BitVec 8), bv'.toNat ≠ 0 →
      St m' (replaceAt atoms i (arr prog.tags kd hb (.int .i8) len (setAt vals idx (some (.int .i8 bv'))))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.int .i8 bv') (.int .i8)) fs) ctx
          (⟨hb, Int64.ofInt (idx : Int), sizeofTy prog.tags (.int .i8)⟩ :: mods)) env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (32#32 : BitVec 32)) (.int .i32))
        (.assignRhsF .addEq hb (Int64.ofInt (idx : Int)) (.int .i8) :: fs)) ctx mods)
        env blks m os k) := by
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_int prog.tags .i8
  have hrd0 := hS.arr_read hi hlt hv
  rw [hsz1] at hrd0
  simp only [Int.ofNat_one, Int.mul_one] at hrd0
  let sum32 : BitVec 32 := BitVec.ofInt 32 (bv.toInt + 32)
  let bv' : BitVec 8 := BitVec.ofInt 8 (bv.toInt + 32)
  have hsum32ToInt : sum32.toInt = bv.toInt + 32 := by
    simp only [sum32, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbv'ToNat : bv'.toNat = (bv.toInt + 32).toNat := by
    simp only [bv', BitVec.toNat_ofInt, Nat.reducePow]
    omega
  have hbv'Nz : bv'.toNat ≠ 0 := by omega
  have hop : applyBinary cfg prog.tags m .add (.int .i8 bv) (.int .i8)
      (.int .i32 (32#32 : BitVec 32)) (.int .i32) = some (.int .i32 sum32, .int .i32) := by
    have h1 : applyBinary cfg prog.tags m .add (.int .i8 bv) (.int .i8)
        (.int .i32 (32#32 : BitVec 32)) (.int .i32) =
        (ofIntExact .i32 ((BitVec.ofInt 32 bv.toInt).toInt + (BitVec.ofInt 32 (32#32 : BitVec 32).toInt).toInt)).bind
          (fun res => some (res, .int .i32)) := rfl
    rw [h1]
    have hbv32 : (BitVec.ofInt 32 bv.toInt).toInt = bv.toInt := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have h32 : (BitVec.ofInt 32 (32#32 : BitVec 32).toInt).toInt = 32 := by decide
    rw [hbv32, h32]
    have hin : IntKind.i32.inRange (bv.toInt + 32) = true := by
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        decide_eq_true_eq, Bool.and_eq_true]
      omega
    simp only [ofIntExact, IntKind.signed, IntKind.bits, hin, ↓reduceIte, Option.bind]
    rfl
  have hcast : castVal m (.int .i8) (.int .i32 sum32) = some (.int .i8 bv') := by
    unfold castVal
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed, IntKind.bits,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rw [hsum32ToInt]
  have hcan := castVal_canon (sk := .int .i8) rfl hcast
  obtain ⟨m', hwr, hS', _⟩ := hS.arr_write hi (sk := .int .i8) rfl rfl rfl hcan.storable (j := idx) hlt
  rw [canonVal_of_canon hcan] at hS'
  rw [hsz1] at hwr hmods
  simp only [Int.ofNat_one, Int.mul_one] at hwr
  refine SafeN.of_exprPure ?_ (hk m' bv' hbv'Nz hS')
  unfold stepExprPure
  simp [show IntKind.i8.bytes = 1 from rfl, hmods, assignOpToBin?, hrd0, hop,
    writePlace_scalar (sk := .int .i8) rfl hcast hwr]

/-! ## 4. `psl_strdup` and `psl_str_to_utf8lower` Body Proofs -/

/-- Spec table for `psl_str_to_utf8lower` and its callees. -/
def utf8LowerTable (eBlk : BlockId) (tags : TypeEnv) (S_top : FnSpec) : SpecTable :=
  fun f =>
    if f == "strlen" then some strlenSpec
    else if f == "malloc" then some (mallocSpecE eBlk)
    else if f == "strcpy" then some (strcpySpec tags)
    else if f == "str_is_ascii" then some Libpsl.Proof.strIsAsciiSpec
    else if f == "psl_strdup" then some (strdupSpecE eBlk tags)
    else if f == "psl_str_to_utf8lower" then some S_top
    else none

set_option maxHeartbeats 1500000 in
theorem psl_strdup_body_E {prog : Prog} {ext : ExtHandler} {G : PMem} {eBlk bG : BlockId}
    {blkG : Block} {S_top : FnSpec}
    (hGb : G bG = some blkG) (hGt : eBlk < bG)
    (hpStrlen : prog.fnProtos "strlen" = some (strlenSpec.retTy, strlenSpec.paramTys, strlenSpec.variadic))
    (hpMalloc : prog.fnProtos "malloc" = some ((mallocSpecE eBlk).retTy, (mallocSpecE eBlk).paramTys, (mallocSpecE eBlk).variadic))
    (hpStrcpy : prog.fnProtos "strcpy" = some ((strcpySpec prog.tags).retTy, (strcpySpec prog.tags).paramTys, (strcpySpec prog.tags).variadic))
    (heStrlen : enumConst? prog.tags "strlen" = none)
    (heMalloc : enumConst? prog.tags "malloc" = none)
    (heStrcpy : enumConst? prog.tags "strcpy" = none)
    (huStrlen : (prog.fnStatics "psl_strdup" ++ prog.globalEnv).lookup "strlen" = none)
    (huMalloc : (prog.fnStatics "psl_strdup" ++ prog.globalEnv).lookup "malloc" = none)
    (huStrcpy : (prog.fnStatics "psl_strdup" ++ prog.globalEnv).lookup "strcpy" = none)
    (n : Nat)
    (hΓ : TableValid prog strictPointerConfig ext G (utf8LowerTable eBlk prog.tags S_top) n) :
    BodyValid prog strictPointerConfig ext G n "psl_strdup" pslTU_fn_psl_strdup
      (strdupSpecE eBlk prog.tags) := by
  have hstrlen : FnValid prog strictPointerConfig ext G n "strlen" strlenSpec :=
    hΓ "strlen" strlenSpec rfl
  have hmalloc : FnValid prog strictPointerConfig ext G n "malloc" (mallocSpecE eBlk) :=
    hΓ "malloc" (mallocSpecE eBlk) rfl
  have hstrcpy : FnValid prog strictPointerConfig ext G n "strcpy" (strcpySpec prog.tags) :=
    hΓ "strcpy" (strcpySpec prog.tags) rfl
  c_intro
  obtain ⟨⟨b, o, sn⟩, eblk?⟩ := g
  obtain ⟨rfl, hopt⟩ := hpre
  obtain ⟨hFe, hfstr⟩ := hro
  have hNextGt : eBlk < m.nextBlock := lt_nextBlock_of_G hH hG hGb hGt
  have hbound : sn < ptrDiffLimit := by
    cases eblk? with
    | none =>
        have h0 := hfstr.nonneg; have hb := hfstr.bound
        dsimp only at h0 hb
        rw [ptrDiffLimit_val]; omega
    | some eblk =>
        have h0 := hfstr.nonneg; have hb := hfstr.bound
        dsimp only at h0 hb
        rw [ptrDiffLimit_val]; omega
  refine body_enter (atoms0 := [optBlock eBlk eblk?]) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH
    (by simpa [sepList, sep_emp_right] using hopt) ?_
  intro m1 hS
  c_steps
  c_fn_name [hpMalloc, heMalloc, huMalloc]
  c_steps
  c_fn_name [hpStrlen, heStrlen, huStrlen]
  c_steps
  -- Call `strlen(s)` lending `optBlock eBlk eblk?` (atom 1) into callee frame
  refine SafeN.call_lend (⟨b, o, sn⟩ : C99.Logic.StrG) (hd := stepDet_callArg_last ..)
    (hΓ := hstrlen) (hsig := rfl) (hco := by c_coerce) (hS := hS) (hG := hG)
    (picked := []) (rest := [slot prog.tags .stack m.nextBlock _ _, optBlock eBlk eblk?])
    Pick.nil
    (fun _ hl => ⟨rfl, hl⟩)
    (fun h2 hl2 hsub => ?_) ?_
  · obtain ⟨hslot, hopt2, hdisj2, rfl, _, hopt2'⟩ := hl2
    have hopt2'' : optBlock eBlk eblk? hopt2 := by simpa [sepList, sep_emp_right] using hopt2'
    cases eblk? with
    | none => exact hfstr.mono hsub
    | some eblk =>
        have heq2 : hopt2 = PMem.single eBlk eblk := hopt2''
        subst heq2
        refine hfstr.mono (fun x bx hx => ?_)
        rcases PMem.union_some.mp hx with hL | hR
        · have hslotNone : hslot x = none := by
            rcases hdisj2 x with hs | ho
            · exact hs
            · rw [ho] at hL; cases hL
          exact PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inr ⟨hslotNone, hL⟩)))
        · exact hsub x bx hR.2
  intro rv1 m2 os2 hS
  c_open ⟨⟨r, rfl, hr⟩, hl⟩
  c_steps
  -- Call `malloc(strlen(s) + 1)` handing over `optBlock eBlk eblk?` (atom 1)
  have hn1 : (BitVec.ofInt 64 ((r.toNat : Int) + 1)).toNat = sn + 1 := by
    rw [BitVec.toNat_ofInt]
    simp only [Nat.reducePow]
    have hlim : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
    omega
  refine SafeN.call_lend (g := (BitVec.ofInt 64 ((r.toNat : Int) + 1), eblk?))
    (hd := stepDet_callArg_last ..) (hΓ := hmalloc) (hsig := rfl)
    (hco := by c_coerce) (hS := hS) (hG := hG)
    (picked := [optBlock eBlk eblk?]) (rest := [slot prog.tags .stack m.nextBlock _ _])
    (Pick.cons (i := 1) rfl Pick.nil)
    (fun _ hl => ⟨by
      simp only [IntKind.signed, IntKind.bits, ofIntCast, Bool.false_eq_true, ↓reduceIte,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, and_true]
      congr 1
      have h1 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
      have hr64 : (BitVec.ofInt 64 (r.toNat : Int)).toNat = r.toNat := by
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      apply BitVec.eq_of_toNat_eq
      rw [hr64, h1, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
      simp only [Nat.reducePow]
      have hlim : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
      omega, by simpa [sepList, sep_emp_right] using hl⟩)
    (fun h2 hl2 _ => by
      have h2e : h2 eBlk = none := sepList_slot_eBlk_none (by
        intro P hP hP0 hPh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        subst hP
        exact slot_ne_eBlk (Nat.ne_of_gt hNextGt) hPh) hl2
      simp [mallocSpecE, PMem.union, h2e, hFe]) ?_
  intro rv2 m3 os3 hS
  obtain ⟨h1, hpost, hre⟩ := hS.head_elim
  rcases hpost with ⟨rfl, hany⟩ | ⟨hb, rfl, hpair⟩
  · replace hS := hre (optAnyBlock eBlk eblk?.isSome) hany
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, by simpa [sepList, sep_emp_right] using hl⟩)
  · obtain ⟨hE, hHblk, hdisjEH, rfl, hoptE, hblkH⟩ := hpair
    have harrH : arr prog.tags .heap hb (.int .i8) (sn + 1) (fun _ => none) hHblk := by
      rw [← hn1]
      exact heapBlock_arr_bytes ⟨rfl, rfl⟩ (Nat.le_refl _) hblkH
    replace hS := hre (sepList [optBlock eBlk eblk?, arr prog.tags .heap hb (.int .i8) (sn + 1) (fun _ => none)])
      ⟨hE, hHblk, hdisjEH, rfl, hoptE, by simpa [sepList, sep_emp_right] using harrH⟩
    replace hS := St.flat_head hS
    simp only [List.cons_append, List.nil_append] at hS
    c_steps
    c_fn_name [hpStrcpy, heStrcpy, huStrcpy]
    c_steps
    -- Call `strcpy(p, s)` handing over `arr` and lending `optBlock eBlk eblk?`
    refine SafeN.call_lend
      (⟨hb, .heap, sn + 1, fun _ => none, b, o, sn⟩ : StrcpyG)
      (hd := stepDet_callArg_last ..) (hΓ := hstrcpy) (hsig := rfl) (hco := by c_coerce)
      (hS := hS) (hG := hG)
      (picked := [arr prog.tags .heap hb (.int .i8) (sn + 1) (fun _ => none)])
      (rest := [slot prog.tags .stack _ _ _, optBlock eBlk eblk?, slot prog.tags .stack _ _ _])
      (Pick.cons (i := 2) rfl Pick.nil)
      (fun _ hl => ⟨⟨rfl, Nat.lt_succ_self sn⟩, hl⟩)
      (fun h2 hl2 hsub => ?_) ?_
    · obtain ⟨hS1, hrest1, hdisjA, rfl, _, ⟨hOpt, hS2, hdisjB, rfl, hopt2, _⟩⟩ := hl2
      cases eblk? with
      | none => exact hfstr.mono hsub
      | some eblk =>
          have heq2 : hOpt = PMem.single eBlk eblk := hopt2
          subst heq2
          refine hfstr.mono (fun x bx hx => ?_)
          rcases PMem.union_some.mp hx with hL | hR
          · have h12 : PMem.union (PMem.single eBlk eblk) hS2 x = some bx :=
              PMem.union_some.mpr (.inl hL)
            have h1none : hS1 x = none := by
              rcases hdisjA x with hs | ho
              · exact hs
              · rw [ho] at h12; cases h12
            exact PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inr ⟨h1none, h12⟩)))
          · exact hsub x bx hR.2
    intro rv3 m4 os4 hS
    c_open ⟨vals', ⟨rfl, hstr', _⟩, hl⟩
    c_steps
    c_exit (fun _ hl => by
      obtain ⟨hA, hE2, hdisj, rfl, hArr, hOpt⟩ := by
        simpa [sepList, sep_emp_right] using hl
      exact .inr ⟨hb, vals', rfl, hstr', hE2, hA, hdisj.symm, PMem.union_comm hdisj,
        sep_emp_right.mp hOpt, hArr⟩)

/-- Ghost parameters for `psl_str_to_utf8lower`. -/
structure Utf8LowerG where
  str : Val
  enc : Val
  loc : Val
  lower : Val
  strInfo : Option (BlockId × Int × Nat)
  eblk? : Option Block
  lblk? : Option (BlockId × Block)

/-- Specification of `psl_str_to_utf8lower`. -/
def utf8LowerSpec (eBlk : BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := pslTU_fn_psl_str_to_utf8lower.params.map (·.ty)
  retTy := pslTU_fn_psl_str_to_utf8lower.retTy
  ghost := Utf8LowerG
  pre := fun g args h =>
    args = [g.str, g.enc, g.loc, g.lower] ∧
    ((g.str = .null ∧ g.strInfo = none) ∨
      ∃ sb so sn, g.str = .ptr sb (Int64.ofInt so) ∧ g.strInfo = some (sb, so, sn)) ∧
    ((g.lower = .null ∧ g.lblk? = none) ∨
      ∃ lb lo lblk, g.lower = .ptr lb lo ∧
        lblk.perm = .rw ∧
        Mem.inBounds lblk lo (sizeofTy tags (.ptr (.int .i8))) = true ∧
        Mem.isAligned lblk lo (alignofTy tags (.ptr (.int .i8))) = true ∧
        (lb = eBlk → g.eblk? = some lblk ∧ g.lblk? = none) ∧
        (lb ≠ eBlk → g.lblk? = some (lb, lblk))) ∧
    sepList [optBlock eBlk g.eblk?, optBlockPair g.lblk?] h
  ro := fun g _ F =>
    F eBlk = none ∧
    (∀ lb lblk, g.lblk? = some (lb, lblk) → lb ≠ eBlk) ∧
    ∀ sb so sn, g.strInfo = some (sb, so, sn) →
      ∀ hOwned, sepList [optBlock eBlk g.eblk?, optBlockPair g.lblk?] hOwned →
        C99.Logic.FStr (PMem.union hOwned F) sb so sn
  post := fun g _ rv h =>
    (∃ r : BitVec 32, rv = .int .i32 r ∧ r ≠ 0) ∨
    (rv = .int .i32 0 ∧
      (g.lower = .null ∨
        ∃ lb lo lblk' hb vals sn,
          g.lower = .ptr lb lo ∧
          (∀ m', m'.blocks lb = some lblk' →
            Sem.readVal tags m' lb lo (.ptr (.int .i8)) = some (.ptr hb 0)) ∧
          IsStr vals sn ∧
          h lb = some lblk' ∧
          ∃ hArr, PMem.Sub hArr h ∧ arr tags .heap hb (.int .i8) (sn + 1) vals hArr))

/-- Loop state for `for (p = *lower; *p; p++)` in `psl_str_to_utf8lower`. -/
private structure LowerLoopV (sn : Nat) where
  idx : Nat
  hidx : idx ≤ sn
  vals : Nat → Option Val
  hstr : IsStr vals sn

private theorem optBlockPair_ne {lblk? : Option (BlockId × Block)} {eBlk : BlockId} {h : PMem}
    (hne : ∀ lb lblk, lblk? = some (lb, lblk) → lb ≠ eBlk)
    (hl : optBlockPair lblk? h) : h eBlk = none := by
  cases lblk? with
  | none => exact hl ▸ rfl
  | some p =>
      rcases p with ⟨lb, lblk⟩
      have hne' := hne lb lblk rfl
      have heq : h = PMem.single lb lblk := hl
      rw [heq]; simp [PMem.single, Ne.symm hne']

private theorem isStr_eval_at {vals : Nat → Option Val} {sn idx : Nat}
    (hstr : IsStr vals sn) (hidx : idx ≤ sn) :
    ∃ bv : BitVec 8, vals idx = some (.int .i8 bv) ∧ (bv = 0 ↔ idx = sn) := by
  by_cases heq : idx = sn
  · subst heq
    obtain ⟨bv0, hv0, hz⟩ := hstr.1
    have hbv0 : bv0 = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
    subst hbv0
    exact ⟨0, hv0, by simp⟩
  · obtain ⟨bvi, hvi, hnz⟩ := hstr.2 idx (by omega)
    exact ⟨bvi, hvi, ⟨fun h0 => by subst h0; exact absurd rfl hnz, fun h => absurd h heq⟩⟩

private theorem St.swap_head_last {m : Mem} {A B : HProp} {mid : List HProp} {F : PMem}
    (hS : St m (A :: (mid ++ [B])) F) : St m (B :: (mid ++ [A])) F := by
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨hA, hMB, hd1, rfl, hPA, hPMB⟩ := hl
  obtain ⟨hM, hB, hd2, rfl, hPM, hPB⟩ := sepList_append.mp hPMB
  have hPB' : B hB := by simpa [sepList, sep_emp_right] using hPB
  have hdisjMA : PMem.Disj hM hA := fun x => by
    rcases hd1 x with ha | hmb
    · exact .inr ha
    · left; cases hm : hM x with
      | none => rfl
      | some v => simp [PMem.union, hm] at hmb
  have hdisjBMA : PMem.Disj hB (PMem.union hM hA) := fun x => by
    rcases hd2 x with hm | hb
    · rcases hd1 x with ha | hmb
      · right; simp [PMem.union, hm, ha]
      · left; cases hbx : hB x with
        | none => rfl
        | some v => simp [PMem.union, hm, hbx] at hmb
    · exact .inl hb
  have hunion : PMem.union hA (PMem.union hM hB) = PMem.union hB (PMem.union hM hA) := by
    funext x
    simp only [PMem.union]
    cases ha : hA x <;> cases hm : hM x <;> cases hb : hB x <;> try rfl
    · exfalso; rcases hd2 x with h | h <;> simp_all
    · exfalso; rcases hd1 x with h | h; simp_all; simp [PMem.union, hm, hb] at h
    · exfalso; rcases hd1 x with h | h; simp_all; simp [PMem.union, hm] at h
    · exfalso; rcases hd1 x with h | h; simp_all; simp [PMem.union, hm] at h
  refine ⟨PMem.union hB (PMem.union hM hA),
    ⟨hB, PMem.union hM hA, hdisjBMA, rfl, hPB',
      sepList_append.mpr ⟨hM, hA, hdisjMA, rfl, hPM, by simpa [sepList, sep_emp_right] using hPA⟩⟩,
    hunion ▸ hH⟩

private theorem St.norm_head_last10 {m : Mem} {eBlk lb : BlockId} {lblk : Block}
    {eblk? : Option Block} {lblk? : Option (BlockId × Block)}
    {a1 a2 a3 a4 a5 a6 a7 a8 : HProp} {F : PMem}
    (hS : St m [optBlock eBlk eblk?, a1, a2, a3, a4, a5, a6, a7, a8, optBlockPair lblk?] F)
    (hEq : lb = eBlk → eblk? = some lblk ∧ lblk? = none)
    (hNe : lb ≠ eBlk → lblk? = some (lb, lblk)) :
    ∃ otherAtom : HProp, St m [rawBlock lb lblk, a1, a2, a3, a4, a5, a6, a7, a8, otherAtom] F := by
  by_cases h : lb = eBlk
  · obtain ⟨hE, hL⟩ := hEq h
    subst h hE hL
    exact ⟨emp, hS⟩
  · have hL := hNe h
    rw [hL] at hS
    exact ⟨optBlock eBlk eblk?, St.swap_head_last (mid := [a1, a2, a3, a4, a5, a6, a7, a8]) hS⟩

private theorem evalPtrAdd_arr_step {prog : Prog} {m : Mem} {hb : BlockId} {hblk : Block}
    {idx sn : Nat}
    (hmb : m.blocks hb = some hblk) (hsz : sn + 1 ≤ hblk.size) (hidx : idx < sn) :
    evalPtrAdd strictPointerConfig prog.tags m (.ptr hb (Int64.ofInt (idx : Int))) (.int .i8) 1 =
      some (.ptr hb (Int64.ofInt ((idx + 1 : Nat) : Int))) := by
  have hlim := hblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff : (Int64.ofInt (idx : Int)).toInt = (idx : Int) :=
    ofInt_off_toInt (n := hblk.size) (by omega) (by omega) hblk.sizeLt
  have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_int prog.tags .i8
  unfold evalPtrAdd
  simp only [hmb, hoff, hsz1, show max (1 : Int) (1 : Nat) = 1 from rfl, Int.one_mul,
    strictPointerConfig, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind, pure, Pure.pure]
  have hbd : (0 ≤ (idx : Int) + 1 ∧ (idx : Int) + 1 ≤ (hblk.size : Int)) := by omega
  simp only [hbd.1, hbd.2, decide_true, Bool.and_self, guard_true, Int.natCast_add, Int.natCast_one]

set_option maxHeartbeats 2500000 in
theorem psl_str_to_utf8lower_body {prog : Prog} {ext : ExtHandler} {G : PMem} {eBlk bG : BlockId}
    {blkG : Block}
    (hGb : G bG = some blkG) (hGt : eBlk < bG)
    (hpAscii : prog.fnProtos "str_is_ascii" =
      some (Libpsl.Proof.strIsAsciiSpec.retTy, Libpsl.Proof.strIsAsciiSpec.paramTys, Libpsl.Proof.strIsAsciiSpec.variadic))
    (hpStrdup : prog.fnProtos "psl_strdup" =
      some ((strdupSpecE eBlk prog.tags).retTy, (strdupSpecE eBlk prog.tags).paramTys, (strdupSpecE eBlk prog.tags).variadic))
    (heAscii : enumConst? prog.tags "str_is_ascii" = none)
    (heStrdup : enumConst? prog.tags "psl_strdup" = none)
    (heSucc : enumConst? prog.tags "PSL_SUCCESS" = some 0)
    (heInv : enumConst? prog.tags "PSL_ERR_INVALID_ARG" = some (-1))
    (heNomem : enumConst? prog.tags "PSL_ERR_NO_MEM" = some (-6))
    (huAscii : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "str_is_ascii" = none)
    (huStrdup : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "psl_strdup" = none)
    (huSucc : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "PSL_SUCCESS" = none)
    (huInv : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "PSL_ERR_INVALID_ARG" = none)
    (huNomem : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "PSL_ERR_NO_MEM" = none)
    (n : Nat)
    (hΓ : TableValid prog strictPointerConfig ext G
      (utf8LowerTable eBlk prog.tags (utf8LowerSpec eBlk prog.tags)) n) :
    BodyValid prog strictPointerConfig ext G n "psl_str_to_utf8lower" pslTU_fn_psl_str_to_utf8lower
      (utf8LowerSpec eBlk prog.tags) := by
  have hascii : FnValid prog strictPointerConfig ext G n "str_is_ascii" Libpsl.Proof.strIsAsciiSpec :=
    hΓ "str_is_ascii" Libpsl.Proof.strIsAsciiSpec rfl
  have hstrdup : FnValid prog strictPointerConfig ext G n "psl_strdup" (strdupSpecE eBlk prog.tags) :=
    hΓ "psl_strdup" (strdupSpecE eBlk prog.tags) rfl
  c_intro
  obtain ⟨strV, encV, locV, lowerV, strInfo, eblk?, lblk?⟩ := g
  obtain ⟨rfl, hstrCase, hlowCase, hl⟩ := hpre
  obtain ⟨hFe, hlblkNe, hfstrRo⟩ := hro
  have hNextGt : eBlk < m.nextBlock := lt_nextBlock_of_G hH hG hGb hGt
  refine body_enter (atoms0 := [optBlock eBlk eblk?, optBlockPair lblk?]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  have hNext1Gt : eBlk < m1.nextBlock := by
    obtain ⟨_, _, hH1⟩ := hS
    exact lt_nextBlock_of_G hH1 hG hGb hGt
  -- `int ret = PSL_ERR_INVALID_ARG; (void)encoding; (void)locale; if (!str)`
  c_steps
  rcases hstrCase with ⟨rfl, rfl⟩ | ⟨sb, so, sn, rfl, rfl⟩
  · -- `str == NULL` → `return PSL_ERR_INVALID_ARG;`
    c_steps
    c_exit (fun _ _ => .inl ⟨BitVec.ofInt 32 (-1), rfl, by decide⟩)
  · -- `str = .ptr sb (Int64.ofInt so)`
    c_steps
    c_fn_name [hpAscii, heAscii, huAscii]
    c_steps
    -- Call `str_is_ascii(str)` lending all owned atoms (including `optBlock` & `optBlockPair`)
    refine SafeN.call_lend_arr (⟨sb, so, sn⟩ : Libpsl.Proof.StrG) (hd := stepDet_callArg_last ..)
      (hΓ := hascii) (hsig := rfl) (hco := by c_coerce) (hS := hS) (hG := hG)
      ⟨rfl, rfl⟩ (fun h2 F' hl2 hsub2 hsubF => ?_) ?_
    · obtain ⟨hs1, h1, hd1, rfl, _, ⟨hs2, h2', hd2, rfl, _, ⟨hs3, h3, hd3, rfl, _, ⟨hs4, h4, hd4, rfl, _,
        ⟨hs5, hOwned, hd5, rfl, _, hOwn⟩⟩⟩⟩⟩ := hl2
      have hsubAll : PMem.Sub (PMem.union hOwned F) F' := by
        intro x bx hx
        rcases PMem.union_some.mp hx with hL | hR
        · have h5n : hs5 x = none := by rcases hd5 x with h | h; exact h; rw [h] at hL; cases hL
          have hx5 : PMem.union hs5 hOwned x = some bx := PMem.union_some.mpr (.inr ⟨h5n, hL⟩)
          have h4n : hs4 x = none := by rcases hd4 x with h | h; exact h; rw [h] at hx5; cases hx5
          have hx4 : PMem.union hs4 (PMem.union hs5 hOwned) x = some bx := PMem.union_some.mpr (.inr ⟨h4n, hx5⟩)
          have h3n : hs3 x = none := by rcases hd3 x with h | h; exact h; rw [h] at hx4; cases hx4
          have hx3 : PMem.union hs3 (PMem.union hs4 (PMem.union hs5 hOwned)) x = some bx := PMem.union_some.mpr (.inr ⟨h3n, hx4⟩)
          have h2n : hs2 x = none := by rcases hd2 x with h | h; exact h; rw [h] at hx3; cases hx3
          have hx2 : PMem.union hs2 (PMem.union hs3 (PMem.union hs4 (PMem.union hs5 hOwned))) x = some bx := PMem.union_some.mpr (.inr ⟨h2n, hx3⟩)
          have h1n : hs1 x = none := by rcases hd1 x with h | h; exact h; rw [h] at hx2; cases hx2
          exact hsub2 x bx (PMem.union_some.mpr (.inr ⟨h1n, hx2⟩))
        · exact hsubF x bx hR.2
      exact fstr_to_ascii_fstr ((hfstrRo sb so sn rfl hOwned hOwn).mono hsubAll)
    intro rvA m2 os2 hS
    obtain ⟨_, ⟨⟨rA, rfl⟩, hlA⟩, hreA⟩ := hS.head_elim
    replace hS := (hreA emp hlA).drop_emp (fun _ hh => hh)
    c_steps
    · -- `str_is_ascii(str) != 0`
      rcases hlowCase with ⟨rfl, rfl⟩ | ⟨lb, lo, lblk, rfl, hperm, hin, hal, hlbEq, hlbNe⟩
      · -- `lower == NULL` → `return PSL_SUCCESS;`
        c_steps
        c_exit (fun _ _ => .inr ⟨rfl, .inl rfl⟩)
      · -- `lower = .ptr lb lo`
        have hNext2Gt : eBlk < m2.nextBlock :=
          Exists.elim hS (fun _ h => lt_nextBlock_of_G h.2 hG hGb hGt)
        repeat (c_exec_step; have := Exists.elim hS (fun _ h => lt_nextBlock_of_G h.2 hG hGb hGt))
        c_fn_name [hpStrdup, heStrdup, huStrdup]
        c_steps
        -- Call `psl_strdup(str)` handing over `optBlock eBlk eblk?` and lending everything else
        refine SafeN.call_lend (g := (⟨sb, so, sn⟩, eblk?)) (hd := stepDet_callArg_last ..)
          (hΓ := hstrdup) (hsig := rfl) (hco := by c_coerce) (hS := hS) (hG := hG)
          (picked := [optBlock eBlk eblk?])
          (rest := [slot prog.tags .stack _ _ _, slot prog.tags .stack _ _ _,
            slot prog.tags .stack _ _ _, slot prog.tags .stack _ _ _,
            slot prog.tags .stack _ _ _, slot prog.tags .stack _ _ _,
            slot prog.tags .stack _ _ _, optBlockPair lblk?])
          (Pick.cons (i := 7) rfl Pick.nil)
          (fun _ hl => ⟨rfl, by simpa [sepList, sep_emp_right] using hl⟩)
          (fun h2 hl2 hsub => ?_) ?_
        · -- `strdupSpecE.ro`: `F_call eBlk = none` and `FStr`
          have h2e : h2 eBlk = none := by
            refine sepList_slot_eBlk_none ?_ hl2
            intro P hP hP0 hPh
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
            rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact slot_ne_eBlk (by dsimp [BlockId] at *; omega) hPh
            · exact slot_ne_eBlk (by dsimp [BlockId] at *; omega) hPh
            · exact slot_ne_eBlk (by dsimp [BlockId] at *; omega) hPh
            · exact slot_ne_eBlk (by dsimp [BlockId] at *; omega) hPh
            · exact slot_ne_eBlk (by dsimp [BlockId] at *; omega) hPh
            · exact slot_ne_eBlk (by dsimp [BlockId] at *; omega) hPh
            · exact slot_ne_eBlk (by dsimp [BlockId] at *; omega) hPh
            · exact optBlockPair_ne hlblkNe hPh
          refine ⟨by simp [PMem.union, h2e, hFe], ?_⟩
          obtain ⟨hs1, h1', hd1, rfl, _, ⟨hs2, h2', hd2, rfl, _, ⟨hs3, h3', hd3, rfl, _, ⟨hs4, h4', hd4, rfl, _,
            ⟨hs5, h5', hd5, rfl, _, ⟨hs6, h6', hd6, rfl, _, ⟨hs7, h7', hd7, rfl, _, hLp⟩⟩⟩⟩⟩⟩⟩ := hl2
          have hLp' : optBlockPair lblk? h7' := by simpa [sepList, sep_emp_right] using hLp
          have h7sub : PMem.Sub h7' (PMem.union hs1 (PMem.union hs2 (PMem.union hs3
              (PMem.union hs4 (PMem.union hs5 (PMem.union hs6 (PMem.union hs7 h7'))))))) := by
            intro x bx hL
            have h7n : hs7 x = none := by rcases hd7 x with h | h; exact h; rw [h] at hL; cases hL
            have hx7 := PMem.union_some.mpr (.inr ⟨h7n, hL⟩)
            have h6n : hs6 x = none := by rcases hd6 x with h | h; exact h; rw [h] at hx7; cases hx7
            have hx6 := PMem.union_some.mpr (.inr ⟨h6n, hx7⟩)
            have h5n : hs5 x = none := by rcases hd5 x with h | h; exact h; rw [h] at hx6; cases hx6
            have hx5 := PMem.union_some.mpr (.inr ⟨h5n, hx6⟩)
            have h4n : hs4 x = none := by rcases hd4 x with h | h; exact h; rw [h] at hx5; cases hx5
            have hx4 := PMem.union_some.mpr (.inr ⟨h4n, hx5⟩)
            have h3n : hs3 x = none := by rcases hd3 x with h | h; exact h; rw [h] at hx4; cases hx4
            have hx3 := PMem.union_some.mpr (.inr ⟨h3n, hx4⟩)
            have h2n : hs2 x = none := by rcases hd2 x with h | h; exact h; rw [h] at hx3; cases hx3
            have hx2 := PMem.union_some.mpr (.inr ⟨h2n, hx3⟩)
            have h1n : hs1 x = none := by rcases hd1 x with h | h; exact h; rw [h] at hx2; cases hx2
            exact PMem.union_some.mpr (.inr ⟨h1n, hx2⟩)
          cases heblk : eblk? with
          | none =>
              have hOwn : sepList [optBlock eBlk none, optBlockPair lblk?] h7' := by
                simpa [sepList, optBlock, sep_emp_left, sep_emp_right] using hLp'
              have hFstr0 := hfstrRo sb so sn rfl h7' (by simpa [heblk] using hOwn)
              refine hFstr0.mono (fun x bx hx => ?_)
              rcases PMem.union_some.mp hx with hL | hR
              · exact PMem.union_some.mpr (.inl (h7sub x bx hL))
              · exact hsub x bx hR.2
          | some eblk =>
              have hdisjEL : PMem.Disj (PMem.single eBlk eblk) h7' := by
                intro x
                by_cases hx : x = eBlk
                · subst hx; right; exact optBlockPair_ne hlblkNe hLp'
                · left; simp [PMem.single, hx]
              have hOwn : sepList [optBlock eBlk (some eblk), optBlockPair lblk?]
                  (PMem.union (PMem.single eBlk eblk) h7') := by
                refine ⟨PMem.single eBlk eblk, h7', hdisjEL, rfl, rfl, ?_⟩
                simpa [sepList, sep_emp_right] using hLp'
              have hFstr0 := hfstrRo sb so sn rfl _ (by simpa [heblk] using hOwn)
              refine hFstr0.mono (fun x bx hx => ?_)
              rcases PMem.union_some.mp hx with hL | hR
              · rcases PMem.union_some.mp hL with hE | hLb
                · exact PMem.union_some.mpr (.inl hE)
                · exact PMem.union_some.mpr (.inr ⟨hLb.1, PMem.union_some.mpr (.inl (h7sub x bx hLb.2))⟩)
              · have hE0 : PMem.single eBlk eblk x = none := by
                  by_cases hxE : x = eBlk
                  · subst hxE; rw [hFe] at hR; cases hR.2
                  · simp [PMem.single, hxE]
                exact PMem.union_some.mpr (.inr ⟨hE0, hsub x bx hR.2⟩)
        intro rvD m3 os3 hS
        obtain ⟨h1, hpost, hre⟩ := hS.head_elim
        rcases hpost with ⟨rfl, hany⟩ | ⟨hb, vals0, rfl, hstr0, hpair⟩
        · -- `psl_strdup` returned `NULL` → `return PSL_ERR_NO_MEM;`
          replace hS := hre (optAnyBlock eBlk eblk?.isSome) hany
          c_steps
          c_exit (fun _ _ => .inl ⟨BitVec.ofInt 32 (-6), rfl, by decide⟩)
        · -- `psl_strdup` returned `.ptr hb 0` with `IsStr vals0 sn`
          obtain ⟨hE0, hA0, hdisjEA, rfl, hOpt0, hArr0⟩ := hpair
          replace hS := hre (sepList [optBlock eBlk eblk?, arr prog.tags .heap hb (.int .i8) (sn + 1) vals0])
            ⟨hE0, hA0, hdisjEA, rfl, hOpt0, by simpa [sepList, sep_emp_right] using hArr0⟩
          replace hS := St.flat_head hS
          simp only [List.cons_append, List.nil_append] at hS
          c_steps
          -- Normalize `atoms` so `rawBlock lb lblk` is at index 0, `arr` at index 1, `p` at index 3
          obtain ⟨otherAtom, hS⟩ := St.norm_head_last10 hS hlbEq hlbNe
          -- `*lower = tmp;`
          c_steps
          refine SafeN.rawBlock_assign_ptr hS (i := 0) rfl hperm hin hal rfl ?_
          intro m4 lblk' hreadLower hS
          c_steps
          -- `p = *lower;`
          refine SafeN.rawBlock_deref_read_ptr hS (i := 0) rfl rfl rfl rfl hreadLower ?_
          c_steps
          -- `for (; *p; p++) if (*p >= 'A' && *p <= 'Z') *p += 'a' - 'A';`
          c_loop (fun (a : LowerLoopV sn) =>
            [_, arr _ _ _ _ _ a.vals, _,
             slot _ _ _ _ (some (.ptr hb (Int64.ofInt (a.idx : Int)))),
             _, _, _, _, _, _]) ⟨0, Nat.zero_le sn, vals0, hstr0⟩
          obtain ⟨idx, hidx, vals, hstr⟩ := a
          dsimp only at hS
          obtain ⟨bv, hvalIdx, hbvZero⟩ := isStr_eval_at hstr hidx
          -- Evaluate loop condition `*p`
          c_steps
          refine SafeN.arr_deref_read_i8 hS (i := 1) rfl rfl rfl rfl (by omega) hvalIdx ?_
          c_steps
          · -- `*p != 0` (`bv ≠ 0`, so `idx < sn`)
            have hbvNe0 : bv ≠ 0 := by
              intro h0; subst h0; c_norm at *
            have hidxLt : idx < sn := by
              have hne := mt hbvZero.mpr hbvNe0; omega
            have hsz1 : sizeofTy prog.tags (.int .i8) = 1 := sizeofTy_int prog.tags .i8
            -- Evaluate `if (*p >= 'A' && *p <= 'Z')`
            c_steps
            refine SafeN.arr_deref_read_i8 hS (i := 1) rfl rfl rfl rfl (by omega) hvalIdx ?_
            c_steps
            · -- `*p >= 'A'` (`65 ≤ bv.toInt`)
              c_steps
              refine SafeN.arr_deref_read_i8 hS (i := 1) rfl rfl rfl rfl (by omega) hvalIdx ?_
              c_steps
              · -- `*p <= 'Z'` (`bv.toInt ≤ 90`): execute `*p += 'a' - 'A';`
                have hbv8 := toInt_range8 bv
                have hbmod : bv.toInt.bmod 4294967296 = bv.toInt :=
                  Int.bmod_eq_of_le (by omega) (by omega)
                have hlo65 : 65 ≤ bv.toInt := by c_norm at *; omega
                have hhi90 : bv.toInt ≤ 90 := by c_norm at *; omega
                c_steps
                refine SafeN.arr_assign_add_upper hS (i := 1) rfl rfl (by omega) hvalIdx hlo65 hhi90 ?_
                intro m5 bv' hbv'Nz hS
                c_steps
                -- `p++`
                obtain ⟨hblk, hmb, hsz⟩ := hS.arr_block (i := 1) rfl
                have hszSn : sn + 1 ≤ hblk.size := by rw [hsz1] at hsz; omega
                have hadd := evalPtrAdd_arr_step (prog := prog) hmb hszSn hidxLt
                apply SafeN.inc_dec (hS := hS) (i := 3) (nv := .ptr hb (Int64.ofInt ((idx + 1 : Nat) : Int)))
                  rfl rfl rfl rfl rfl (by change (evalPtrAdd _ _ _ _ _ 1).map _ = _; rw [hadd]; rfl)
                  trivial (.inr ⟨rfl, rfl⟩)
                intro m6 hS
                c_steps
                c_continue ⟨idx + 1, by omega, setAt vals idx (some (.int .i8 bv')),
                  isStr_setAt_nonzero hstr hidxLt hbv'Nz⟩
              · -- `*p > 'Z'`: `p++`
                c_steps
                obtain ⟨hblk, hmb, hsz⟩ := hS.arr_block (i := 1) rfl
                have hszSn : sn + 1 ≤ hblk.size := by rw [hsz1] at hsz; omega
                have hadd := evalPtrAdd_arr_step (prog := prog) hmb hszSn hidxLt
                apply SafeN.inc_dec (hS := hS) (i := 3) (nv := .ptr hb (Int64.ofInt ((idx + 1 : Nat) : Int)))
                  rfl rfl rfl rfl rfl (by change (evalPtrAdd _ _ _ _ _ 1).map _ = _; rw [hadd]; rfl)
                  trivial (.inr ⟨rfl, rfl⟩)
                intro m6 hS
                c_steps
                c_continue ⟨idx + 1, by omega, vals, hstr⟩
            · -- `*p < 'A'`: `p++`
              c_steps
              obtain ⟨hblk, hmb, hsz⟩ := hS.arr_block (i := 1) rfl
              have hszSn : sn + 1 ≤ hblk.size := by rw [hsz1] at hsz; omega
              have hadd := evalPtrAdd_arr_step (prog := prog) hmb hszSn hidxLt
              apply SafeN.inc_dec (hS := hS) (i := 3) (nv := .ptr hb (Int64.ofInt ((idx + 1 : Nat) : Int)))
                rfl rfl rfl rfl rfl (by change (evalPtrAdd _ _ _ _ _ 1).map _ = _; rw [hadd]; rfl)
                trivial (.inr ⟨rfl, rfl⟩)
              intro m6 hS
              c_steps
              c_continue ⟨idx + 1, by omega, vals, hstr⟩
          · -- `*p == 0`: exit loop → `return PSL_SUCCESS;`
            c_steps
            c_exit (fun hRet hlRet => by
              obtain ⟨hRaw, hRest1, hdisj1, rfl, hRawEq, hArr, hRest2, hdisj2, rfl, hArrOk, _⟩ := hlRet
              have hRawEq' : hRaw = PMem.single lb lblk' := hRawEq
              subst hRawEq'
              refine .inr ⟨rfl, .inr ⟨lb, lo, lblk', hb, vals, sn, rfl, hreadLower, hstr, ?_, ?_⟩⟩
              · exact PMem.union_some.mpr (.inl (by simp [PMem.single]))
              · refine ⟨hArr, fun x bx hx => ?_, hArrOk⟩
                have hrawN : PMem.single lb lblk' x = none := by
                  rcases hdisj1 x with h | h
                  · exact h
                  · simp [PMem.union, hx] at h
                exact PMem.union_some.mpr (.inr ⟨hrawN, PMem.union_some.mpr (.inl hx)⟩))
    · -- `str_is_ascii(str) == 0` → `return ret;` (`PSL_ERR_INVALID_ARG = -1`)
      c_steps
      c_exit (fun _ _ => .inl ⟨BitVec.ofInt 32 (-1), rfl, by decide⟩)

/-! ## 5. Linking Facts, Table Validity, and Complete `ApiCallSafeAt` -/

private theorem utf8Lower_not_defined {f : String} (hf : f ∈ ["strlen", "malloc", "strcpy"]) :
    (progOfTUs Libpsl.allFiles).fns f = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rw [progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]
  rcases hf with rfl | rfl | rfl <;>
  simp [progOfScopedTUs, Libpsl.allFiles, Libpsl.lookupFiles,
    Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, Libpsl.Psl.pslTU,
    pslTU_fn_vector_alloc, pslTU_fn_vector_free, pslTU_fn_vector_get, pslTU_fn_vector_find,
    pslTU_fn_vector_add, pslTU_fn_vector_sort, pslTU_fn_suffix_compare,
    pslTU_fn_suffix_compare_array, pslTU_fn_suffix_merge_duplicates, pslTU_fn_suffix_init,
    pslTU_fn_psl_strdup, pslTU_fn_encode_digit, pslTU_fn_adapt, pslTU_fn_punycode_encode,
    pslTU_fn_utf8_to_utf32, pslTU_fn_mem_is_ascii, pslTU_fn_domain_to_punycode,
    pslTU_fn_isspace_ascii, pslTU_fn_str_is_ascii, pslTU_fn_psl_idna_open,
    pslTU_fn_psl_idna_close, pslTU_fn_psl_idna_toASCII, pslTU_fn_add_punycode_if_needed,
    pslTU_fn_lookup_suffix, pslTU_fn_is_public_suffix, pslTU_fn_psl_is_public_suffix,
    pslTU_fn_psl_is_public_suffix2, pslTU_fn_psl_unregistrable_domain,
    pslTU_fn_psl_registrable_domain, pslTU_fn_psl_load_file, pslTU_fn_psl_load_fp,
    pslTU_fn_psl_free, pslTU_fn_psl_builtin, pslTU_fn_psl_suffix_count,
    pslTU_fn_psl_suffix_exception_count, pslTU_fn_psl_suffix_wildcard_count,
    pslTU_fn_psl_builtin_file_time, pslTU_fn_psl_builtin_sha1sum,
    pslTU_fn_psl_builtin_filename, pslTU_fn_psl_builtin_outdated,
    pslTU_fn_psl_dist_filename, pslTU_fn_psl_get_version, pslTU_fn_psl_check_version_number,
    pslTU_fn_is_ip4, pslTU_fn_hexval, pslTU_fn_is_ip6, pslTU_fn_isip,
    pslTU_fn_psl_is_cookie_domain_acceptable, pslTU_fn_psl_free_string,
    pslTU_fn_psl_str_to_utf8lower, pslTU_fn_insert_file, pslTU_fn_psl_latest,
    Libpsl.Lookup.lookupTU_fn_GetMultibyteLength, Libpsl.Lookup.lookupTU_fn_NextPos,
    Libpsl.Lookup.lookupTU_fn_GetNextOffset, Libpsl.Lookup.lookupTU_fn_IsEOL,
    Libpsl.Lookup.lookupTU_fn_IsMatchUnchecked, Libpsl.Lookup.lookupTU_fn_IsMatch,
    Libpsl.Lookup.lookupTU_fn_IsEndCharMatch, Libpsl.Lookup.lookupTU_fn_GetReturnValue,
    Libpsl.Lookup.lookupTU_fn_LookupStringInFixedSet, Libpsl.Lookup.lookupTU_fn_GetUtfMode]

private theorem utf8Lower_enums :
    enumConst? (progOfTUs Libpsl.allFiles).tags "strlen" = none ∧
    enumConst? (progOfTUs Libpsl.allFiles).tags "malloc" = none ∧
    enumConst? (progOfTUs Libpsl.allFiles).tags "strcpy" = none ∧
    enumConst? (progOfTUs Libpsl.allFiles).tags "str_is_ascii" = none ∧
    enumConst? (progOfTUs Libpsl.allFiles).tags "psl_strdup" = none ∧
    enumConst? (progOfTUs Libpsl.allFiles).tags "PSL_SUCCESS" = some 0 ∧
    enumConst? (progOfTUs Libpsl.allFiles).tags "PSL_ERR_INVALID_ARG" = some (-1) ∧
    enumConst? (progOfTUs Libpsl.allFiles).tags "PSL_ERR_NO_MEM" = some (-6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [enumConst?_eq_C]; decide)

private theorem utf8Lower_not_in_globalEnv {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    {name : String}
    (hname : name ∈ ["strlen", "malloc", "strcpy", "str_is_ascii", "psl_strdup",
      "PSL_SUCCESS", "PSL_ERR_INVALID_ARG", "PSL_ERR_NO_MEM"]) :
    prog.globalEnv.lookup name = none := by
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, _, hg, _, rfl, rfl, _, hgenv, _⟩ :=
    Libpsl.Proof.initProg_stages init
  rw [hgenv]
  have hnot : name ∉ (progOfTUs Libpsl.allFiles).globals.map (fun item => item.2.name) := by
    rw [Libpsl.Proof.linked_globalEntries, Libpsl.Proof.psl_globalEntries]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hname
    rcases hname with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Libpsl.Lookup.lookupTU_global_multibyte_length_table,
        pslTU_global_kDafsa, pslTU_global__psl_file_time, pslTU_global__psl_nsuffixes,
        pslTU_global__psl_nexceptions, pslTU_global__psl_nwildcards,
        pslTU_global__psl_sha1_checksum, pslTU_global__psl_filename,
        pslTU_global_builtin_psl, pslTU_global__psl_dist_filename, pslTU_global_maxint]
  have hwalk : ∀ {items : List (Linkage × VarDecl)} {idx ns : Nat} {e e' : Env}
      {mem mem' : Mem} {ns' : Nat},
      name ∉ items.map (fun item => item.2.name) →
      e.lookup name = none →
      initProg.initGlobs gb lb (progOfTUs Libpsl.allFiles) idx ns e mem items =
        some (e', mem', ns') →
      e'.lookup name = none := by
    intro items
    induction items with
    | nil =>
      intro idx ns e e' mem mem' ns' _ hnone hgo
      simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hgo
      rcases hgo with ⟨rfl, rfl, rfl⟩; exact hnone
    | cons item rest ih =>
      intro idx ns e e' mem mem' ns' hnm hnone hgo
      rcases item with ⟨link, d⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hnm
      unfold initProg.initGlobs at hgo
      split at hgo
      · exact ih hnm.2 hnone hgo
      · simp only [bind, Option.bind] at hgo
        cases ha : allocVarInit (progOfTUs Libpsl.allFiles)
            ((progOfTUs Libpsl.allFiles).globalFnScope d.name ++ e) mem gb lb idx ns d with
        | none => simp [ha] at hgo
        | some res =>
          rcases res with ⟨bid, ty, mNext, nsNext⟩
          simp only [ha] at hgo
          refine ih hnm.2 ?_ hgo
          have hbeq : (name == d.name) = false := beq_false_of_ne hnm.1
          simp only [List.lookup, hbeq]
          exact hnone
  have hbase : List.lookup name [("errno", eBid, CTy.int IntKind.i32)] = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hname
    rcases hname with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact hwalk hnot hbase hg

private theorem initStatics_mem_eq' {sb lb : Nat → UInt64} {prog0 : Prog} {gEnv : Env}
    {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)} {fns : List FnDef}
    (hno : ∀ f ∈ fns, collectFnStatics f.body = [])
    (h : initProg.initStatics sb lb prog0 gEnv idx ns m acc fns = some (acc', m')) :
    m' = m := by
  induction fns generalizing idx ns m acc with
  | nil =>
      simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  | cons f rest ih =>
      have hf0 : collectFnStatics f.body = [] := hno f (by simp)
      unfold initProg.initStatics at h
      rw [hf0] at h
      simp only [bind, Option.bind] at h
      exact ih (fun g hg => hno g (by simp [hg])) h

private theorem init_ro_block_gt_errno {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    ∃ bG blkG, m0.blocks bG = some blkG ∧ blkG.kind = .global ∧ blkG.perm = .ro ∧
      os0.errnoBlk < bG := by
  obtain ⟨bG, _, _, _, _, blkG, hm0G, hkindG, hpermG⟩ := init_filename_cstring init
  obtain ⟨eBid, mE, env1, m1, ns1, fnStat, m2, he, hg, hs, _, hm02, hos0, _, _⟩ :=
    Libpsl.Proof.initProg_stages init
  have heBid0 : eBid = 0 ∧ ∃ blkE, mE.blocks eBid = some blkE ∧ blkE.perm = .rw := by
    unfold allocChecked at he
    split at he
    · next hsz =>
      split at he
      · next hal =>
        split at he
        · next hba =>
          simp only [Option.some.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          refine ⟨rfl, ⟨4, 4, .rw, .global, eb, (fun _ => .byte 0), hsz, hal, hba⟩, ?_, rfl⟩
          simp [Mem.empty]
        · simp at he
      · simp at he
    · simp at he
  obtain ⟨he0, blkE, hmE, hpermE⟩ := heBid0
  have hglobsPres : ∀ {items : List (Linkage × VarDecl)} {idx ns : Nat} {e e' : Env}
      {mem mem' : Mem} {ns' : Nat},
      mem.blocks eBid = some blkE →
      initProg.initGlobs gb lb (progOfTUs Libpsl.allFiles) idx ns e mem items =
        some (e', mem', ns') →
      mem'.blocks eBid = some blkE := by
    intro items
    induction items with
    | nil =>
        intro idx ns e e' mem mem' ns' hblk hgo
        simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hgo
        rcases hgo with ⟨rfl, rfl, rfl⟩; exact hblk
    | cons item rest ih =>
        intro idx ns e e' mem mem' ns' hblk hgo
        rcases item with ⟨link, d⟩
        unfold initProg.initGlobs at hgo
        split at hgo
        · exact ih hblk hgo
        · simp only [bind, Option.bind] at hgo
          cases ha : allocVarInit (progOfTUs Libpsl.allFiles)
              ((progOfTUs Libpsl.allFiles).globalFnScope d.name ++ e) mem gb lb idx ns d with
          | none => simp [ha] at hgo
          | some res =>
              rcases res with ⟨bid, ty, mNext, nsNext⟩
              simp only [ha] at hgo
              exact ih (C99.Proof.allocVarInit_preserves_block hblk ha) hgo
  have hm1E : m1.blocks eBid = some blkE := hglobsPres hmE hg
  have hm01 : m0 = m1 := hm02.trans (initStatics_mem_eq' Libpsl.Proof.allFiles_noStatics hs)
  have hm0E : m0.blocks os0.errnoBlk = some blkE := by rw [hm01, hos0]; exact hm1E
  have hne : bG ≠ os0.errnoBlk := by
    intro heq
    rw [heq] at hm0G
    rw [hm0G] at hm0E; cases hm0E
    rw [hpermG] at hpermE; cases hpermE
  have hlt : os0.errnoBlk < bG := by
    rw [hos0, he0] at hne ⊢; dsimp [BlockId] at hne ⊢; omega
  exact ⟨bG, blkG, hm0G, hkindG, hpermG, hlt⟩

private def mkE (eBlk : BlockId) : Option Block → PMem
  | none => PMem.empty
  | some eblk => PMem.single eBlk eblk

private def mkL : Option (BlockId × Block) → PMem
  | none => PMem.empty
  | some (lb, lblk) => PMem.single lb lblk

private theorem utf8Lower_tableValid {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView} {bG : BlockId} {blkG : Block}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (runtime : Libpsl.External.RuntimeContracts prog strictPointerConfig ext isOpen)
    (hGt : view.errnoBlock < bG)
    (obs : String) (Q : Val → Mem → OSState → Prop)
    (hobs : obs ∉ ["strlen", "malloc", "strcpy"])
    (_hobsDef : prog.fns obs = none) :
    ∀ n, TableValid prog strictPointerConfig
      (withObserver (restrictExtErrno ext ["strlen", "malloc", "strcpy"] view.errnoBlock) obs Q)
      (PMem.single bG blkG)
      (utf8LowerTable view.errnoBlock prog.tags (utf8LowerSpec view.errnoBlock prog.tags)) n := by
  have hp := VCGen.Call.initProg_progOfTUs init
  have hstSD := Libpsl.Proof.initialized_static_env_empty (name := "psl_strdup") init
  have hstUL := Libpsl.Proof.initialized_static_env_empty (name := "psl_str_to_utf8lower") init
  have hnfStrlen : prog.fns "strlen" = none := by
    rw [hp.2.1]
    exact utf8Lower_not_defined (f := "strlen") (by simp)
  have hnfMalloc : prog.fns "malloc" = none := by
    rw [hp.2.1]
    exact utf8Lower_not_defined (f := "malloc") (by simp)
  have hnfStrcpy : prog.fns "strcpy" = none := by
    rw [hp.2.1]
    exact utf8Lower_not_defined (f := "strcpy") (by simp)
  have hfAscii : prog.fns "str_is_ascii" = some pslTU_fn_str_is_ascii := by
    rw [hp.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  have hfStrdup : prog.fns "psl_strdup" = some pslTU_fn_psl_strdup := by
    rw [hp.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  have hfUtf8 : prog.fns "psl_str_to_utf8lower" = some pslTU_fn_psl_str_to_utf8lower := by
    rw [hp.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  have hpStrlen : prog.fnProtos "strlen" =
      some (strlenSpec.retTy, strlenSpec.paramTys, strlenSpec.variadic) := by rw [hp.2.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  have hpMalloc : prog.fnProtos "malloc" =
      some ((mallocSpecE view.errnoBlock).retTy, (mallocSpecE view.errnoBlock).paramTys,
        (mallocSpecE view.errnoBlock).variadic) := by rw [hp.2.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  have hpStrcpy : prog.fnProtos "strcpy" =
      some ((strcpySpec prog.tags).retTy, (strcpySpec prog.tags).paramTys,
        (strcpySpec prog.tags).variadic) := by rw [hp.2.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  have hpAscii : prog.fnProtos "str_is_ascii" =
      some (Libpsl.Proof.strIsAsciiSpec.retTy, Libpsl.Proof.strIsAsciiSpec.paramTys,
        Libpsl.Proof.strIsAsciiSpec.variadic) := by rw [hp.2.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  have hpStrdup : prog.fnProtos "psl_strdup" =
      some ((strdupSpecE view.errnoBlock prog.tags).retTy,
        (strdupSpecE view.errnoBlock prog.tags).paramTys,
        (strdupSpecE view.errnoBlock prog.tags).variadic) := by rw [hp.2.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  obtain ⟨heStrlen, heMalloc, heStrcpy, heAscii, heStrdup, heSucc, heInv, heNomem⟩ := utf8Lower_enums
  rw [← hp.1] at heStrlen heMalloc heStrcpy heAscii heStrdup heSucc heInv heNomem
  have huSD_strlen : (prog.fnStatics "psl_strdup" ++ prog.globalEnv).lookup "strlen" = none := by
    rw [hstSD, List.nil_append]; exact utf8Lower_not_in_globalEnv init (by simp)
  have huSD_malloc : (prog.fnStatics "psl_strdup" ++ prog.globalEnv).lookup "malloc" = none := by
    rw [hstSD, List.nil_append]; exact utf8Lower_not_in_globalEnv init (by simp)
  have huSD_strcpy : (prog.fnStatics "psl_strdup" ++ prog.globalEnv).lookup "strcpy" = none := by
    rw [hstSD, List.nil_append]; exact utf8Lower_not_in_globalEnv init (by simp)
  have huUL_ascii : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "str_is_ascii" = none := by
    rw [hstUL, List.nil_append]; exact utf8Lower_not_in_globalEnv init (by simp)
  have huUL_strdup : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "psl_strdup" = none := by
    rw [hstUL, List.nil_append]; exact utf8Lower_not_in_globalEnv init (by simp)
  have huUL_succ : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "PSL_SUCCESS" = none := by
    rw [hstUL, List.nil_append]; exact utf8Lower_not_in_globalEnv init (by simp)
  have huUL_inv : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "PSL_ERR_INVALID_ARG" = none := by
    rw [hstUL, List.nil_append]; exact utf8Lower_not_in_globalEnv init (by simp)
  have huUL_nomem : (prog.fnStatics "psl_str_to_utf8lower" ++ prog.globalEnv).lookup "PSL_ERR_NO_MEM" = none := by
    rw [hstUL, List.nil_append]; exact utf8Lower_not_in_globalEnv init (by simp)
  have hobsNeStrlen : "strlen" ≠ obs := fun h => hobs (h ▸ by simp)
  have hobsNeMalloc : "malloc" ≠ obs := fun h => hobs (h ▸ by simp)
  have hobsNeStrcpy : "strcpy" ≠ obs := fun h => hobs (h ▸ by simp)
  let extR := withObserver (restrictExtErrno ext ["strlen", "malloc", "strcpy"] view.errnoBlock) obs Q
  have hfvStrlen : ∀ k, FnValid prog strictPointerConfig extR (PMem.single bG blkG) k "strlen" strlenSpec := by
    intro k
    refine strlen_fnValid hnfStrlen ?_ ?_ k
    · intro args m1 o1 rv m2 o2 hext
      simp only [extR, withObserver, hobsNeStrlen, ↓reduceIte, restrictExtErrno,
        List.mem_cons, true_or] at hext
      exact (runtime.coreLibc.strlen args m1 o1 (.ok rv m2 o2)).mp hext.2
    · intro args m1 o1 hext
      simp only [extR, withObserver, hobsNeStrlen, ↓reduceIte, restrictExtErrno,
        List.mem_cons, true_or] at hext
      exact (runtime.coreLibc.strlen args m1 o1 .ub).mp hext.2
  have hfvMalloc : ∀ k, FnValid prog strictPointerConfig extR (PMem.single bG blkG) k "malloc"
      (mallocSpecE view.errnoBlock) := by
    intro k
    refine malloc_fnValid_E hnfMalloc ?_ ?_ k
    · intro args m1 o1 rv m2 o2 hext
      simp only [extR, withObserver, hobsNeMalloc, ↓reduceIte, restrictExtErrno,
        List.mem_cons, true_or, or_true] at hext
      exact ⟨hext.1, (runtime.coreLibc.malloc args m1 o1 (.ok rv m2 o2)).mp hext.2⟩
    · intro args m1 o1 hext
      simp only [extR, withObserver, hobsNeMalloc, ↓reduceIte, restrictExtErrno,
        List.mem_cons, true_or, or_true] at hext
      exact (runtime.coreLibc.malloc args m1 o1 .ub).mp hext.2
  have hfvStrcpy : ∀ k, FnValid prog strictPointerConfig extR (PMem.single bG blkG) k "strcpy"
      (strcpySpec prog.tags) := by
    intro k
    refine strcpy_fnValid hnfStrcpy ?_ ?_ k
    · intro args m1 o1 rv m2 o2 hext
      simp only [extR, withObserver, hobsNeStrcpy, ↓reduceIte, restrictExtErrno,
        List.mem_cons, true_or, or_true] at hext
      exact (runtime.strings.strcpy args m1 o1 (.ok rv m2 o2)).mp hext.2
    · intro args m1 o1 hext
      simp only [extR, withObserver, hobsNeStrcpy, ↓reduceIte, restrictExtErrno,
        List.mem_cons, true_or, or_true] at hext
      exact (runtime.strings.strcpy args m1 o1 .ub).mp hext.2
  have hfvAscii : ∀ k, FnValid prog strictPointerConfig extR (PMem.single bG blkG) k "str_is_ascii"
      Libpsl.Proof.strIsAsciiSpec :=
    fun k => Libpsl.Proof.str_is_ascii_fnValid hfAscii
  have hGb : PMem.single bG blkG bG = some blkG := by simp [PMem.single]
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro f S hf
    unfold utf8LowerTable at hf
    split at hf
    · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hf; exact hfvStrlen n
    split at hf
    · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hf; exact hfvMalloc n
    split at hf
    · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hf; exact hfvStrcpy n
    split at hf
    · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hf; exact hfvAscii n
    split at hf
    · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hf
      cases n with
      | zero => exact FnValid.zero _ _
      | succ k =>
        exact fnValid_succ_of_body hfStrdup ⟨rfl, rfl, rfl⟩
          (fun j hj => psl_strdup_body_E hGb hGt hpStrlen hpMalloc hpStrcpy
            heStrlen heMalloc heStrcpy huSD_strlen huSD_malloc huSD_strcpy j
            (ih j (Nat.lt_succ_of_le hj)))
    split at hf
    · rename_i h; simp only [beq_iff_eq] at h; subst h; cases hf
      cases n with
      | zero => exact FnValid.zero _ _
      | succ k =>
        exact fnValid_succ_of_body hfUtf8 ⟨rfl, rfl, rfl⟩
          (fun j hj => psl_str_to_utf8lower_body hGb hGt hpAscii hpStrdup
            heAscii heStrdup heSucc heInv heNomem
            huUL_ascii huUL_strdup huUL_succ huUL_inv huUL_nomem j
            (ih j (Nat.lt_succ_of_le hj)))
    · cases hf

/-- Complete public API safety for `psl_str_to_utf8lower` under `RuntimeContracts`,
`ApiViewBound`, and `ApiGlobalsKept`, directly against the source contract
`psl_str_to_utf8lower_contract`. Unconditional across all caller inputs (including
`str = NULL`, `lower = NULL`, non-ASCII `str`, nonzero `lower` offset, and arbitrary aliasing
among `str`, `lower`, and `view.errnoBlock`). -/
theorem psl_str_to_utf8lower_safe_with_restrict {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (runtime : Libpsl.External.RuntimeContracts prog strictPointerConfig ext isOpen)
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (hkeep : ApiGlobalsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_str_to_utf8lower_contract ∧
    (∀ os args s0, os.errnoBlk = view.errnoBlock →
      psl_str_to_utf8lower_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_str_to_utf8lower_contract.paramTys args →
      callState prog gEnv m os "psl_str_to_utf8lower" args = some s0 →
      Safe prog strictPointerConfig (restrictExtErrno ext ["strlen", "malloc", "strcpy"] view.errnoBlock) s0) := by
  have hp := VCGen.Call.initProg_progOfTUs init
  obtain ⟨bG, blkG, hm0G, hkindG, hpermG, hltG⟩ := init_ro_block_gt_errno init
  have hmG : m.blocks bG = some blkG := hkeep.1 bG blkG hm0G hkindG hpermG
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hErrnoEq⟩ := viewBound
  have hGt : view.errnoBlock < bG := by rw [hErrnoEq]; exact hltG
  have hproto : prog.fnProtos "psl_str_to_utf8lower" =
      some ((utf8LowerSpec view.errnoBlock prog.tags).retTy,
        (utf8LowerSpec view.errnoBlock prog.tags).paramTys,
        (utf8LowerSpec view.errnoBlock prog.tags).variadic) := by
    rw [hp.2.2.1, progOfTUs, allFiles_noFunctionAliases]; rfl
  have hpk : ∀ ty ∈ (utf8LowerSpec view.errnoBlock prog.tags).paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False := by
    intro ty hty
    simp only [utf8LowerSpec, pslTU_fn_psl_str_to_utf8lower, List.map, List.mem_cons,
      List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl | rfl <;> trivial
  have hOS_ext : ∀ sym ∈ ["strlen", "malloc", "strcpy"], ∀ args' m1 o1 rv m2 o2,
      ext sym args' m1 o1 (.ok rv m2 o2) → o2.errnoBlk = o1.errnoBlk := by
    intro sym hsym args' m1 o1 rv m2 o2 hext
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
    rcases hsym with rfl | rfl | rfl
    · have h : Libc.ExtOk "strlen" args' m1 o1 rv m2 o2 :=
        (runtime.coreLibc.strlen args' m1 o1 (.ok rv m2 o2)).mp hext
      generalize hfn : "strlen" = fn at h
      cases h
      case strlen_ok => rfl
      case lseek_ok =>
        subst hfn; exact absurd (by assumption : "strlen" = "lseek" ∨ "strlen" = "lseek64") (by decide)
      case printf_zero =>
        subst hfn; exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
      case printf_ok =>
        subst hfn; exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
      all_goals exact absurd hfn (by decide)
    · have h : External.MallocOk args' m1 o1 rv m2 o2 :=
        (runtime.coreLibc.malloc args' m1 o1 (.ok rv m2 o2)).mp hext
      rw [h.1]
    · have h : External.Strings.StrcpyStep args' m1 o1 rv m2 o2 := by
        simpa [External.Strings.StringOutcome] using
          (runtime.strings.strcpy args' m1 o1 (.ok rv m2 o2)).mp hext
      cases h; rfl
  suffices hprep : ∀ (os : OSState) (args : List Val), os.errnoBlk = view.errnoBlock →
      psl_str_to_utf8lower_contract.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped psl_str_to_utf8lower_contract.paramTys args →
      (∀ b, m.blocks b = none → psl_str_to_utf8lower_contract.modSet prog.tags (fun _ => False) view m args b) ∧
      ∃ (g : (utf8LowerSpec view.errnoBlock prog.tags).ghost) (h : PMem),
        (utf8LowerSpec view.errnoBlock prog.tags).pre g args h ∧
        (∀ b blk, h b = some blk → m.blocks b = some blk ∧
          psl_str_to_utf8lower_contract.modSet prog.tags (fun _ => False) view m args b) ∧
        (utf8LowerSpec view.errnoBlock prog.tags).ro g args
          (frameOutside m (psl_str_to_utf8lower_contract.modSet prog.tags (fun _ => False) view m args)) ∧
        (∀ b blk, (PMem.single bG blkG) b = some blk → m.blocks b = some blk ∧
          ¬ psl_str_to_utf8lower_contract.modSet prog.tags (fun _ => False) view m args b) ∧
        (∀ rv h' m', (utf8LowerSpec view.errnoBlock prog.tags).post g args rv h' →
          (utf8LowerSpec view.errnoBlock prog.tags).retTy.isVoid = true ∨
            ∃ cv, castVal m' (utf8LowerSpec view.errnoBlock prog.tags).retTy rv = some cv) ∧
        (∀ ret m', RetPost (utf8LowerSpec view.errnoBlock prog.tags) g args
            (frameOutside m (psl_str_to_utf8lower_contract.modSet prog.tags (fun _ => False) view m args)) ret m' →
          psl_str_to_utf8lower_contract.post prog.tags (fun _ => False) view m args ret m' view) by
    refine ⟨apiCallSafe_of_restrict_errno_fresh_table init ["strlen", "malloc", "strcpy"]
        (Γ := utf8LowerTable view.errnoBlock prog.tags (utf8LowerSpec view.errnoBlock prog.tags))
        (S := utf8LowerSpec view.errnoBlock prog.tags)
        (G := PMem.single bG blkG)
        (fun obs Q hobs hobsDef => utf8Lower_tableValid init runtime hGt obs Q hobs hobsDef)
        rfl hproto rfl rfl hpk hOS_ext hprep, ?_⟩
    intro os args s0 herrno hpre htyped hcs
    obtain ⟨defs, hundef⟩ := initProg_fin_fns init
    let reserved := defs ++ ["strlen", "malloc", "strcpy"]
    have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
      fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
    have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
        TableValid prog strictPointerConfig
          (withObserver (restrictExtErrno ext ["strlen", "malloc", "strcpy"] view.errnoBlock) obs Q)
          (PMem.single bG blkG)
          (utf8LowerTable view.errnoBlock prog.tags (utf8LowerSpec view.errnoBlock prog.tags)) n :=
      fun obs Q hnr => utf8Lower_tableValid init runtime hGt obs Q
        (fun hm => hnr (List.mem_append_right _ hm)) (hundefR obs hnr)
    have hco : coerceCallArgs m (utf8LowerSpec view.errnoBlock prog.tags).paramTys
        (utf8LowerSpec view.errnoBlock prog.tags).variadic (args.map (·, .void)) = some args :=
      coerceCallArgs_of_valHasCTy m htyped.1 hpk htyped.2
    obtain ⟨_, g, h, hSpre, hdom, hro, hG, hret, _⟩ := hprep os args herrno hpre htyped
    have hd := stepDet_of_callState (cfg := strictPointerConfig) hproto hcs
    exact (tableValid_adequacy (cfg := strictPointerConfig)
      (ext := restrictExtErrno ext ["strlen", "malloc", "strcpy"] view.errnoBlock)
      (G := PMem.single bG blkG)
      (Γ := utf8LowerTable view.errnoBlock prog.tags (utf8LowerSpec view.errnoBlock prog.tags))
      (f := "psl_str_to_utf8lower") (S := utf8LowerSpec view.errnoBlock prog.tags)
      reserved hundefR hΓR rfl hd rfl hco hSpre hro
      (holds_frameOutside hdom) (sub_frameOutside hG) hret).1
  intro os args _ hpre htyped
  simp only [psl_str_to_utf8lower_contract] at hpre htyped ⊢
  obtain ⟨hlen, _⟩ := htyped
  match args with
  | [strV, encV, locV, lowerV] =>
    obtain ⟨hstrPre, hlowPre⟩ := hpre
    unfold OptTypedCell TypedCell at hlowPre
    -- Fresh blocks are always allowed by `ptrFreshErrno`
    refine ⟨fun b hnone => Or.inl (Or.inl (by simp [hnone])), ?_⟩
    -- Build `strInfo` from `strV == NULL ∨ CString m strV`
    have hstrInfoEx : ∃ strInfo : Option (BlockId × Int × Nat),
        (strV = .null ∧ strInfo = none) ∨
        (∃ sb so sn, strV = .ptr sb (Int64.ofInt so) ∧ strInfo = some (sb, so, sn) ∧
          0 ≤ so ∧ ∃ sblk, m.blocks sb = some sblk ∧ StrBlk sblk so.toNat sn) := by
      rcases hstrPre with rfl | hcs
      · exact ⟨none, .inl ⟨rfl, rfl⟩⟩
      · obtain ⟨sb, off, sn, rfl, hlen'⟩ := hcs
        obtain ⟨h0, sblk, hmsb, hsb⟩ := strBlk_of_strlenAt' hlen'
        refine ⟨some (sb, off.toInt, sn), .inr ⟨sb, off.toInt, sn, ?_, rfl, h0, sblk, hmsb, hsb⟩⟩
        rw [Int64.ofInt_toInt]
    obtain ⟨strInfo, hstrInfo⟩ := hstrInfoEx
    -- Build `eblk?` and `lblk?`
    let eblk? : Option Block := m.blocks view.errnoBlock
    have hlowInfoEx : ∃ lblk? : Option (BlockId × Block),
        (∀ lb lblk, lblk? = some (lb, lblk) → lb ≠ view.errnoBlock ∧ m.blocks lb = some lblk ∧ lblk.perm = .rw) ∧
        ((lowerV = .null ∧ lblk? = none) ∨
          ∃ lb lo lblk, lowerV = .ptr lb lo ∧
            lblk.perm = .rw ∧
            Mem.inBounds lblk lo (sizeofTy prog.tags (.ptr (.int .i8))) = true ∧
            Mem.isAligned lblk lo (alignofTy prog.tags (.ptr (.int .i8))) = true ∧
            (lb = view.errnoBlock → eblk? = some lblk ∧ lblk? = none) ∧
            (lb ≠ view.errnoBlock → lblk? = some (lb, lblk))) := by
      rcases hlowPre with rfl | ⟨lb, lo, lblk, rfl, hmlb, hperm, hin, hal⟩
      · exact ⟨none, (fun _ _ h => by cases h), .inl ⟨rfl, rfl⟩⟩
      · by_cases hEq : lb = view.errnoBlock
        · refine ⟨none, (fun _ _ h => by cases h), .inr ⟨lb, lo, lblk, rfl, hperm, hin, hal,
            fun _ => ⟨by simp [eblk?, ← hEq, hmlb], rfl⟩,
            fun hne => absurd hEq hne⟩⟩
        · refine ⟨some (lb, lblk), (fun lb' lblk' h => by cases h; exact ⟨hEq, hmlb, hperm⟩),
            .inr ⟨lb, lo, lblk, rfl, hperm, hin, hal,
              fun heq => absurd heq hEq, fun _ => rfl⟩⟩
    obtain ⟨lblk?, hlblkProp, hlowInfo⟩ := hlowInfoEx
    have hdisjEL : PMem.Disj (mkE view.errnoBlock eblk?) (mkL lblk?) := by
      intro x
      cases hEeq : eblk? with
      | none => left; simp [mkE, PMem.empty]
      | some eblk =>
          cases hLeq : lblk? with
          | none => right; simp [mkL, PMem.empty]
          | some p =>
              rcases p with ⟨lb, lblk⟩
              have hne := (hlblkProp lb lblk hLeq).1
              by_cases hx : x = view.errnoBlock
              · subst hx; right; simp [mkL, PMem.single, Ne.symm hne]
              · left; simp [mkE, PMem.single, hx]
    let hOwn : PMem := PMem.union (mkE view.errnoBlock eblk?) (mkL lblk?)
    have hsepOwn : sepList [optBlock view.errnoBlock eblk?, optBlockPair lblk?] hOwn := by
      refine ⟨mkE view.errnoBlock eblk?, mkL lblk?, hdisjEL, rfl, ?_, ?_⟩
      · cases eblk? <;> simp [mkE, optBlock, rawBlock, emp]
      · simp only [sepList, sep_emp_right]
        cases lblk? with
        | none => simp [mkL, optBlockPair, emp]
        | some p => rcases p with ⟨lb, lblk⟩; simp [mkL, optBlockPair, rawBlock]
    let g : Utf8LowerG := ⟨strV, encV, locV, lowerV, strInfo, eblk?, lblk?⟩
    refine ⟨g, hOwn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `S.pre`
      refine ⟨rfl, ?_, hlowInfo, hsepOwn⟩
      rcases hstrInfo with ⟨r1, r2⟩ | ⟨sb, so, sn, r1, r2, _⟩
      · exact .inl ⟨r1, r2⟩
      · exact .inr ⟨sb, so, sn, r1, r2⟩
    · -- `hdom`: every block in `hOwn` is live in `m` and in `ptrFreshErrno`
      intro b blk hb
      rcases PMem.union_some.mp hb with h1 | h2
      · cases hEeq : eblk? with
        | none => rw [hEeq] at h1; simp [mkE, PMem.empty] at h1
        | some eblk =>
            rw [hEeq] at h1
            have ⟨hbeq, hblkeq⟩ : b = view.errnoBlock ∧ blk = eblk := by
              simp only [mkE, PMem.single] at h1; split at h1 <;> simp_all
            subst hbeq hblkeq
            exact ⟨hEeq, Or.inl (Or.inr rfl)⟩
      · cases hLeq : lblk? with
        | none => rw [hLeq] at h2; simp [mkL, PMem.empty] at h2
        | some p =>
            rcases p with ⟨lb0, lblk0⟩
            rw [hLeq] at h2
            have ⟨hbeq, hblkeq⟩ : b = lb0 ∧ blk = lblk0 := by
              simp only [mkL, PMem.single] at h2; split at h2 <;> simp_all
            subst lb0 lblk0
            obtain ⟨_, hmlb, hperm⟩ := hlblkProp b blk hLeq
            have hptrEq : PtrBlock lowerV = some b := by
              rcases hlowInfo with ⟨_, hnone⟩ | ⟨lb', lo', _, rfl, _, _, _, hEq', hne'⟩
              · rw [hnone] at hLeq; cases hLeq
              · by_cases hEq : lb' = view.errnoBlock
                · obtain ⟨_, hnone⟩ := hEq' hEq
                  rw [hnone] at hLeq; cases hLeq
                · have := hne' hEq; rw [this] at hLeq; cases hLeq; rfl
            exact ⟨hmlb, Or.inr ⟨hptrEq, blk, hmlb, hperm⟩⟩
    · -- `S.ro`
      refine ⟨by simp [frameOutside, Libpsl.Contract.ptrFreshErrno, Libpsl.Contract.freshErrno],
        fun lb lblk h => (hlblkProp lb lblk h).1, ?_⟩
      intro sb so sn hsInfo hO hsepO
      dsimp only [g] at hsInfo hsepO
      rcases hstrInfo with ⟨_, hnone⟩ | ⟨sb', so', sn', _, hsome, hso0, sblk, hmsb, hsb⟩
      · rw [hnone] at hsInfo; cases hsInfo
      · rw [hsome] at hsInfo; cases hsInfo
        refine ⟨hso0, sblk, ?_, hsb⟩
        -- `hO` equals `hOwn` because `optBlock` and `optBlockPair` are exact singletons
        have hOeq : hO = hOwn := by
          obtain ⟨h1, h2, _, rfl, hopt1, hopt2⟩ := hsepO
          have h1eq : h1 = mkE view.errnoBlock eblk? := by
            cases hEeq : eblk? <;> rw [hEeq] at hopt1 <;> simpa [mkE, optBlock, rawBlock, emp] using hopt1
          have h2eq : h2 = mkL lblk? := by
            have hopt2' : optBlockPair lblk? h2 := by simpa [sepList, sep_emp_right] using hopt2
            cases hLeq : lblk? with
            | none => rw [hLeq] at hopt2'; simpa [mkL, optBlockPair, emp] using hopt2'
            | some p =>
                rcases p with ⟨lb, lblk⟩
                rw [hLeq] at hopt2'
                simpa [mkL, optBlockPair, rawBlock] using hopt2'
          rw [h1eq, h2eq]
        rw [hOeq]
        by_cases hAll : Libpsl.Contract.ptrFreshErrno view m lowerV sb
        · apply PMem.union_some.mpr; left
          rcases hAll with (hnone | heqE) | ⟨hptr, lblk', hmlb', hperm'⟩
          · rw [hmsb] at hnone; simp at hnone
          · subst heqE
            dsimp only [hOwn]
            apply PMem.union_some.mpr; left
            simp [mkE, eblk?, hmsb, PMem.single]
          · by_cases hEq : sb = view.errnoBlock
            · subst hEq
              dsimp only [hOwn]
              apply PMem.union_some.mpr; left
              simp [mkE, eblk?, hmsb, PMem.single]
            · dsimp only [hOwn]
              have hEnone : mkE view.errnoBlock eblk? sb = none := by
                cases eblk? <;> simp [mkE, PMem.empty, PMem.single, hEq]
              apply PMem.union_some.mpr; right; refine ⟨hEnone, ?_⟩
              rcases hlowInfo with ⟨rfl, _⟩ | ⟨lb, lo, lblk, rfl, _, _, _, _, hne'⟩
              · cases hptr
              · cases hptr
                have hLeq := hne' hEq
                rw [hmsb] at hmlb'; cases hmlb'
                have hlbEq : lblk = sblk := by
                  have := (hlblkProp sb lblk hLeq).2.1
                  rw [hmsb] at this; cases this; rfl
                subst hlbEq
                rw [hLeq]; simp [mkL, PMem.single]
        · have hOwnNone : hOwn sb = none := by
            have h1 : mkE view.errnoBlock eblk? sb = none := by
              have hneE : sb ≠ view.errnoBlock := fun h => hAll (Or.inl (Or.inr h))
              cases eblk? <;> simp [mkE, PMem.empty, PMem.single, hneE]
            have h2 : mkL lblk? sb = none := by
              cases hLeq : lblk? with
              | none => simp [mkL, PMem.empty]
              | some p =>
                  rcases p with ⟨lb, lblk⟩
                  have hneL : sb ≠ lb := by
                    intro hEq; subst hEq
                    obtain ⟨_, hmlb, hperm⟩ := hlblkProp sb lblk hLeq
                    have hptrEq : PtrBlock lowerV = some sb := by
                      rcases hlowInfo with ⟨_, hnone⟩ | ⟨lb', lo', _, rfl, _, _, _, hEq', hne'⟩
                      · rw [hnone] at hLeq; cases hLeq
                      · by_cases hE : lb' = view.errnoBlock
                        · obtain ⟨_, hnone⟩ := hEq' hE; rw [hnone] at hLeq; cases hLeq
                        · have := hne' hE; rw [this] at hLeq; cases hLeq; rfl
                    exact hAll (Or.inr ⟨hptrEq, lblk, hmlb, hperm⟩)
                  simp [mkL, PMem.single, hneL]
            simp [hOwn, PMem.union, h1, h2]
          apply PMem.union_some.mpr; right; refine ⟨hOwnNone, ?_⟩
          simp [frameOutside, hAll, hmsb]
    · -- `hG`: `bG` is live in `m` and NOT in `ptrFreshErrno`
      intro b blk hGb
      have ⟨hbeq, hblkeq⟩ : b = bG ∧ blk = blkG := by
        simp only [PMem.single] at hGb; split at hGb <;> simp_all
      subst hbeq hblkeq
      refine ⟨hmG, ?_⟩
      rintro ((hnone | heqE) | ⟨_, blk', hmb', hperm'⟩)
      · rw [hmG] at hnone; simp at hnone
      · exact Nat.ne_of_gt hGt heqE
      · rw [hmG] at hmb'; cases hmb'; rw [hpermG] at hperm'; cases hperm'
    · -- `hret`: `castVal` succeeds on `psl_error_t` (an `i32` enum)
      intro rv h' m' hpost
      right
      rcases hpost with ⟨r, rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨.int .i32 r, by simp [utf8LowerSpec, pslTU_fn_psl_str_to_utf8lower, castVal,
          CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]⟩
      · exact ⟨.int .i32 0, by simp [utf8LowerSpec, pslTU_fn_psl_str_to_utf8lower, castVal,
          CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed, IntKind.bits]⟩
    · -- `hpost`
      intro ret m' hretPost
      obtain ⟨rv, h', hpost, hH', hcast⟩ := hretPost
      have hnv : (utf8LowerSpec view.errnoBlock prog.tags).retTy.isVoid = false := rfl
      simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hcast
      rcases hpost with ⟨r, rfl, hrnz⟩ | ⟨rfl, hlowPost⟩
      · have hretEq : ret = .int .i32 r := by
          have hc0 : castVal m' (utf8LowerSpec view.errnoBlock prog.tags).retTy (.int .i32 r) = some (.int .i32 r) := by
            simp [utf8LowerSpec, pslTU_fn_psl_str_to_utf8lower, castVal,
              CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]
          rw [hc0] at hcast; cases hcast; rfl
        rw [hretEq]
        refine ⟨trivial, .inl ?_⟩
        intro hEq
        have hbv := congrArg Int32.toBitVec hEq
        exact hrnz (by simpa using hbv)
      · have hretEq : ret = .int .i32 0 := by
          have hc0 : castVal m' (utf8LowerSpec view.errnoBlock prog.tags).retTy (.int .i32 0) = some (.int .i32 0) := by
            simp [utf8LowerSpec, pslTU_fn_psl_str_to_utf8lower, castVal,
              CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed, IntKind.bits]
          rw [hc0] at hcast; cases hcast; rfl
        rw [hretEq]
        refine ⟨trivial, .inr ?_⟩
        rcases hlowPost with rfl | ⟨lb, lo, lblk', hb, vals, sn, rfl, hreadL, hstrL, hhlb, hArr, hArrSub, hArrOk⟩
        · exact .inl rfl
        · right
          have hmlb' : m'.blocks lb = some lblk' := hH'.2 lb lblk' (.inl hhlb)
          refine ⟨lb, lo, .ptr hb 0, rfl, hreadL m' hmlb', ?_⟩
          exact arr_isStr_to_ownedCString hArrOk hstrL (fun b blk hb' => hH'.2 b blk (.inl (hArrSub b blk hb')))
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [pslTU_fn_psl_str_to_utf8lower] at hlen

theorem psl_str_to_utf8lower_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {isOpen : Libpsl.External.Stdio.OpenStream}
    {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (runtime : Libpsl.External.RuntimeContracts prog strictPointerConfig ext isOpen)
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (hkeep : ApiGlobalsKept prog m0 m) :
    ApiCallSafeAt prog gEnv ext view m psl_str_to_utf8lower_contract :=
  (psl_str_to_utf8lower_safe_with_restrict init runtime viewBound hkeep).1

end Libpsl.Proof.Psl
