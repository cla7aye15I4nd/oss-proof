import Libpsl.Proof.External.Strings
import Libpsl.Proof.Loader.Slots
import Libpsl.Code.src.«psl.c»
import Libpsl.External.Sort

/-! Source-derived readable-byte obligations for the suffix comparator. -/

namespace Libpsl.Proof.External

open C99 Machine C99.Spec Libpsl.External.Strings Libpsl.Proof.Loader

open Libpsl.External.Sort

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
  have hno := noUB hc "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ⟨ret, m, os, hstep⟩
  exact ⟨.ptr b1 o1, .ptr b2 o2, ret, hll, hrl, hok, hno⟩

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
