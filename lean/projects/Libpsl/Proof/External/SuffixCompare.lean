import Libpsl.Proof.External.Strings
import Libpsl.Proof.Loader.Slots
import Libpsl.Code.src.«psl.c»
import Libpsl.External.Sort
import VCGen.AutoCore
import VCGen.Call
import VCGen.LibcSpecs

/-! Source-derived readable-byte obligations for the suffix comparator. -/

namespace Libpsl.Proof.External

open C99 Machine C99.Spec C99.Sem C99.Proof VCGen VCGen.Call Libpsl.External.Strings Libpsl.Proof.Loader

open Libpsl.External.Sort

private theorem strncmpStep_read_only {args : List Val} {m m' : Mem} {os os' : OSState}
    {rv : Val} (h : StringStep "strncmp" args m os rv m' os') : m' = m ∧ os' = os := by
  generalize hname : "strncmp" = name at h
  cases h <;> simp_all

private theorem comparisonByte_has_block {m : Mem} {b : BlockId} {off : Int64} {i : Nat}
    {v : UInt8} (h : comparisonByte m b off i = some v) :
    ∃ blk, m.blocks b = some blk := by
  unfold comparisonByte at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk => exact ⟨blk, rfl⟩

private theorem strncmpAt_has_blocks {m : Mem} {b1 b2 : BlockId} {o1 o2 : Int64}
    {fuel : Nat} {result : Int32}
    (h : strncmpAt m b1 b2 o1 o2 0 fuel = some result) (hfuel : 0 < fuel) :
    (∃ blk, m.blocks b1 = some blk) ∧ (∃ blk, m.blocks b2 = some blk) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [strncmpAt] at h
    cases hx : comparisonByte m b1 o1 0 with
    | none => simp [hx] at h
    | some x =>
      have hblock1 := comparisonByte_has_block hx
      cases hy : comparisonByte m b2 o2 0 with
      | none => simp [hx, hy] at h
      | some y => exact ⟨hblock1, comparisonByte_has_block hy⟩

private theorem comparisonByte_blocks_eq {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {i : Nat} (hblocks : m1.blocks b = m2.blocks b) :
    comparisonByte m1 b off i = comparisonByte m2 b off i := by
  unfold comparisonByte
  rw [hblocks]

private theorem strncmpAt_blocks_eq {m1 m2 : Mem} {b1 b2 : BlockId}
    {o1 o2 : Int64} {start fuel : Nat}
    (h1 : m1.blocks b1 = m2.blocks b1) (h2 : m1.blocks b2 = m2.blocks b2) :
    strncmpAt m1 b1 b2 o1 o2 start fuel = strncmpAt m2 b1 b2 o1 o2 start fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    simp only [strncmpAt]
    rw [comparisonByte_blocks_eq h1, comparisonByte_blocks_eq h2]
    cases comparisonByte m2 b1 o1 start with
    | none => simp
    | some x =>
      cases comparisonByte m2 b2 o2 start with
      | none => simp
      | some y =>
        by_cases hxy : x < y
        · simp [hxy]
        · by_cases hyx : y < x
          · simp [hxy, hyx]
          · by_cases hz : x = 0
            · simp [hz]
            · simp [hxy, hyx, hz, ih]

private theorem strncmpPre_stack_mono {mClean m : Mem} {args : List Val}
    {bs : List BlockId} (hslot : StackSlotExt bs mClean m)
    (hpre : strncmpPre args mClean) : strncmpPre args m := by
  rcases hpre with ⟨b1, b2, o1, o2, n, expected, hargs, hread⟩
  by_cases hzero : n.toNat = 0
  · have hn : n = 0 := BitVec.eq_of_toNat_eq hzero
    subst n
    have hread' : strncmpAt m b1 b2 o1 o2 0 0 = some expected := by
      simpa [strncmpAt] using hread
    exact ⟨b1, b2, o1, o2, 0, expected, hargs, hread'⟩
  · have hpositive : 0 < n.toNat := by omega
    obtain ⟨⟨blk1, hb1⟩, ⟨blk2, hb2⟩⟩ := strncmpAt_has_blocks hread hpositive
    have hnot1 : b1 ∉ bs := hslot.not_mem_of_some hb1
    have hnot2 : b2 ∉ bs := hslot.not_mem_of_some hb2
    have hblocks1 : mClean.blocks b1 = m.blocks b1 := (hslot.agree b1 hnot1).symm
    have hblocks2 : mClean.blocks b2 = m.blocks b2 := (hslot.agree b2 hnot2).symm
    have hread' : strncmpAt m b1 b2 o1 o2 0 n.toNat = some expected := by
      rw [← strncmpAt_blocks_eq hblocks1 hblocks2]
      exact hread
    exact ⟨b1, b2, o1, o2, n, expected, hargs, hread'⟩

/-- Call contract for the `strncmp` leaf used by `suffix_compare`. -/
def suffixCompareStrncmpCallSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "strncmp" = none)
    (hc : StringsContracts ext) : CallSpec prog cfg ext := by
  refine {
    sym := "strncmp"
    paramTys := [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8)), .int .u64]
    retTy := .int .i32
    variadic := false
    pre := fun m _ args => strncmpPre args m
    post := fun m os _ _ m' os' => os' = os ∧ MemUnchanged m m'
    pre_mono := ?_
    post_stack := ?_
    post_drop := ?_
    sound := ?_
    sound_safe := ?_ }
  · intro mClean m os args bs hnext habs hagree hlt hstack hpre
    exact strncmpPre_stack_mono ⟨hnext, habs, hagree, hlt, hstack⟩ hpre
  · intro mClean m m' os os' args rv bs hnext habs hagree hlt hstack hpre hpost
    obtain ⟨hnext', hstack'⟩ := MemUnchanged.post_stack hpost.2
    exact ⟨hnext', fun b hb blk hblk hk => hstack' b blk hblk hk,
      fun b blk hblk hk => ⟨blk, hstack' b blk hblk hk, hk⟩⟩
  · intro mClean m mAfter os os' args rv bs hnext habs hagree hlt hstack hpre hpost
    exact ⟨hpost.1, MemUnchanged.post_drop hnext habs hagree hpost.2⟩
  · intro s fnTy ptys argVals args fs ctx env blks m os k Q hd hsig hptys hco hpre hcont
    have hco' : coerceCallArgs m ptys false argVals = some args :=
      (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    rcases hpre with ⟨b1, b2, o1, o2, n, expected, hargs, hread⟩
    subst args
    let ret : Val := .int .i32 expected.toBitVec
    have hstep : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n]
        m os ret m os := .strncmp b1 b2 o1 o2 n expected expected m os hread rfl
    have hok : ext "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os
        (.ok ret m os) := (hc.strncmp _ _ _ _).mpr (by simpa [StringOutcome] using hstep)
    have hno : ¬ ext "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os .ub := by
      intro hub
      have hu := (hc.strncmp _ _ _ _).mp hub
      have hu' : ¬ ∃ r m' os', StringStep "strncmp"
          [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os r m' os' := by
        simpa [StringOutcome] using hu
      exact hu' ⟨ret, m, os, hstep⟩
    apply WPTerm.of_call_ext hd hnfn hsig hco' ⟨ret, m, os, hok⟩ hno
    intro rv m' os' hout
    have hstep' : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n]
        m os rv m' os' := by
      simpa [StringOutcome] using (hc.strncmp _ _ _ _).mp hout
    have hstate := strncmpStep_read_only hstep'
    rw [hstate.1, hstate.2]
    exact hcont rv m os ⟨rfl, MemUnchanged.refl m⟩
  · intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hptys hco hpre hcont
    have hco' : coerceCallArgs m ptys false argVals = some args :=
      (Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    rcases hpre with ⟨b1, b2, o1, o2, n, expected, hargs, hread⟩
    subst args
    let ret : Val := .int .i32 expected.toBitVec
    have hstep : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n]
        m os ret m os := .strncmp b1 b2 o1 o2 n expected expected m os hread rfl
    have hno : ¬ ext "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os .ub := by
      intro hub
      have hu := (hc.strncmp _ _ _ _).mp hub
      have hu' : ¬ ∃ r m' os', StringStep "strncmp"
          [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os r m' os' := by
        simpa [StringOutcome] using hu
      exact hu' ⟨ret, m, os, hstep⟩
    apply SafeUntil.of_call_ext hd hnfn hsig hco' hno
    intro rv m' os' hout
    have hstep' : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n]
        m os rv m' os' := by
      simpa [StringOutcome] using (hc.strncmp _ _ _ _).mp hout
    have hstate := strncmpStep_read_only hstep'
    rw [hstate.1, hstate.2]
    exact hcont rv m os ⟨rfl, MemUnchanged.refl m⟩

/-- Readability is monotone in the requested length. -/
theorem readable_mono {m : Mem} {p : Val} {small large : Nat}
    (hread : Readable m p large) (hle : small ≤ large) : Readable m p small := by
  rcases hread with ⟨b, off, blk, hp, hb, hbound, hbytes⟩
  refine ⟨b, off, blk, hp, hb, ?_, ?_⟩
  · exact C99.Proof.inBounds_mono hbound hle
  · intro i hi
    exact hbytes i (by omega)

/-- A readable label field cannot be null: `Readable` witnesses an actual pointer
and allocated byte range. This is the fact used by the source conditional
`label ? label : label_buf`; on the memory-safe domain the first arm is selected. -/
theorem entryReadable_label_data {tags : TypeEnv} {m : Mem} {p : Val}
    (h : Libpsl.Contract.entryReadable tags m p) :
    ∃ label len, Libpsl.Contract.field? tags m p Libpsl.Contract.entryTy "label" = some label ∧
      Libpsl.Contract.natField? tags m p Libpsl.Contract.entryTy "length" = some len ∧
      Readable m label (len + 1) := by
  rcases h.2 with ⟨label, len, nlabels, flags, hlabel, hlen, hread, _, _⟩
  exact ⟨label, len, hlabel, hlen, hread⟩

/-- In the `entryReadable` domain, the source's `label ? label : label_buf`
conditional always selects its pointer field. -/
theorem entryReadable_label_nonnull {tags : TypeEnv} {m : Mem} {p : Val}
    (h : Libpsl.Contract.entryReadable tags m p) :
    ∃ b off len,
      Libpsl.Contract.field? tags m p Libpsl.Contract.entryTy "label" = some (.ptr b off) ∧
      Libpsl.Contract.natField? tags m p Libpsl.Contract.entryTy "length" = some len ∧
      Readable m (.ptr b off) (len + 1) := by
  rcases entryReadable_label_data h with ⟨label, len, hlabel, hlen, hread⟩
  rcases hread with ⟨b, off, blk, rfl, hblk, hbound, hbytes⟩
  exact ⟨b, off, len, hlabel, hlen, ⟨b, off, blk, rfl, hblk, hbound, hbytes⟩⟩

/-- The parsed entry facts imply the source `strncmp` call has enough initialized
bytes whenever its length field is the same for both entries. This is the key
call-safety obligation for the final arm of `suffix_compare`. -/
theorem suffixCompare_strncmpPre_of_entryReadable {tags : TypeEnv} {m : Mem}
    {left right : Val} {leftLen rightLen : Nat}
    {n : BitVec 64}
    (hlive : Libpsl.Contract.entryReadable tags m left)
    (hrlive : Libpsl.Contract.entryReadable tags m right)
    (hln : Libpsl.Contract.natField? tags m left Libpsl.Contract.entryTy "length" = some leftLen)
    (hrn : Libpsl.Contract.natField? tags m right Libpsl.Contract.entryTy "length" = some rightLen)
    (hlen : leftLen = rightLen) (hn : n.toNat = leftLen) :
    ∃ leftLabel rightLabel,
      Libpsl.Contract.field? tags m left Libpsl.Contract.entryTy "label" = some leftLabel ∧
      Libpsl.Contract.field? tags m right Libpsl.Contract.entryTy "label" = some rightLabel ∧
      strncmpPre [leftLabel, rightLabel, .int .u64 n] m := by
  rcases entryReadable_label_data hlive with ⟨leftLabel, leftFieldLen, hll, hleftFieldLen, hleft⟩
  rcases entryReadable_label_data hrlive with ⟨rightLabel, rightFieldLen, hrl, hrightFieldLen, hright⟩
  have hleftLen : leftFieldLen = leftLen := by
    exact Option.some.inj (hleftFieldLen.symm.trans hln)
  have hrightLen : rightFieldLen = rightLen := by
    exact Option.some.inj (hrightFieldLen.symm.trans hrn)
  rcases hleft with ⟨lb, lo, lblk, hlp, hlblk, hlbound, hlbytes⟩
  rcases hright with ⟨rb, ro, rblk, hrp, hrblk, hrbound, hrbytes⟩
  have lread : Readable m (.ptr lb lo) n.toNat := by
    rw [hn, ← hleftLen]
    exact readable_mono ⟨lb, lo, lblk, rfl, hlblk, hlbound, hlbytes⟩ (by omega)
  have rread : Readable m (.ptr rb ro) n.toNat := by
    rw [hn, hlen, ← hrightLen]
    exact readable_mono ⟨rb, ro, rblk, rfl, hrblk, hrbound, hrbytes⟩ (by omega)
  subst leftLabel
  subst rightLabel
  exact ⟨.ptr lb lo, .ptr rb ro, hll, hrl, strncmpPre_of_readable n lread rread⟩

/-- The external leaf call used by the source comparator has a successful,
read-only transition and cannot take the UB outcome under the two entry
preconditions. -/
theorem suffixCompare_strncmp_safe {ext : ExtHandler} (hc : StringsContracts ext)
    {tags : TypeEnv} {m : Mem} {os : OSState} {left right : Val} {leftLen rightLen : Nat}
    {n : BitVec 64}
    (hlive : Libpsl.Contract.entryReadable tags m left)
    (hrlive : Libpsl.Contract.entryReadable tags m right)
    (hln : Libpsl.Contract.natField? tags m left Libpsl.Contract.entryTy "length" = some leftLen)
    (hrn : Libpsl.Contract.natField? tags m right Libpsl.Contract.entryTy "length" = some rightLen)
    (hlen : leftLen = rightLen) (hn : n.toNat = leftLen) :
    ∃ leftLabel rightLabel ret,
      Libpsl.Contract.field? tags m left Libpsl.Contract.entryTy "label" = some leftLabel ∧
      Libpsl.Contract.field? tags m right Libpsl.Contract.entryTy "label" = some rightLabel ∧
      ext "strncmp" [leftLabel, rightLabel, .int .u64 n] m os (.ok ret m os) ∧
      ¬ ext "strncmp" [leftLabel, rightLabel, .int .u64 n] m os .ub := by
  obtain ⟨leftLabel, rightLabel, hll, hrl, hpre⟩ :=
    suffixCompare_strncmpPre_of_entryReadable hlive hrlive hln hrn hlen hn
  rcases hpre with ⟨b1, b2, o1, o2, n0, expected, hargs, hread⟩
  cases hargs
  let ret : Val := .int .i32 expected.toBitVec
  have hstep : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n]
      m os ret m os := .strncmp b1 b2 o1 o2 n expected expected m os hread rfl
  have hok : ext "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os
      (.ok ret m os) := (hc.strncmp _ _ _ _).mpr (by simpa [StringOutcome] using hstep)
  exact ⟨.ptr b1 o1, .ptr b2 o2, ret, hll, hrl, hok,
    fun fault => ((hc.strncmp _ _ _ _).mp fault) ⟨ret, m, os, hstep⟩⟩

/-- When the lengths agree, both live suffix entries provide every byte that the
actual `strncmp` call can inspect. This derives the external call precondition
from the loader's heap and readable-label invariant; it does not assume a NUL. -/
theorem suffixCompare_strncmpPre_of_live {tags : TypeEnv} {m : Mem}
    {left right : MergeEntry} {n : BitVec 64}
    (hlive : left.Live tags m) (hrlive : right.Live tags m)
    (hlen : left.length = right.length) (hn : n.toNat = left.length) :
    strncmpPre [.ptr left.object 0, .ptr right.object 0, .int .u64 n] m := by
  rcases hlive with ⟨_, hleft, _, _, _, _, hleftRead⟩
  rcases hrlive with ⟨_, hright, _, _, _, _, hrightRead⟩
  have hleftRead' : Readable m (.ptr left.object 0) left.length := by
    simpa [hleft] using readable_mono hleftRead (Nat.le_succ left.length)
  have hrightRead' : Readable m (.ptr right.object 0) right.length := by
    simpa [hright, hlen] using readable_mono hrightRead (Nat.le_succ right.length)
  have hleftN : Readable m (.ptr left.object 0) n.toNat := by
    rw [hn]
    exact hleftRead'
  have hrightN : Readable m (.ptr right.object 0) n.toNat := by
    rw [hn, hlen]
    exact hrightRead'
  exact strncmpPre_of_readable n hleftN hrightN

/-- `qsortPre` exposes comparator safety as a real callback execution obligation:
at the initial array state, every in-range pair must call the named internal
function safely and preserve the whole memory. -/
theorem qsortPre_initial_comparator_call {prog : Prog} {cfg : PointerConfig}
    {ext : ExtHandler} {gEnv : Env} {args : List Val} {m : Mem} {os : OSState}
    (hpre : qsortPre prog cfg ext gEnv args m os) :
    ∃ a comparator, args = [a.ptr, .int .u64 (BitVec.ofNat 64 a.count),
      .int .u64 (BitVec.ofNat 64 a.width), .fnPtr comparator] ∧
      ∀ i j, i < a.count → j < a.count →
        ComparatorCall prog cfg ext gEnv a comparator m os i j := by
  rcases hpre with ⟨a, comparator, hargs, hvalid, hcallback⟩
  rcases hcallback with ⟨initial, hinitial, hinit, hsafe⟩
  rcases hvalid with ⟨_, _, _, ⟨blk, hblk, _, _, _, _⟩⟩
  have hframe : FrameOutsideRegion a m m := by
    refine ⟨fun _ _ => rfl, ⟨blk, blk, hblk, hblk, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
    intro i _
    rfl
  refine ⟨a, comparator, hargs, ?_⟩
  intro i j hi hj
  exact hsafe initial m os rfl hinitial (List.Perm.refl _) hframe i j hi hj

end Libpsl.Proof.External
