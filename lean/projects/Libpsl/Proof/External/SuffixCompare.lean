import Libpsl.Proof.External.Strings
import Libpsl.Proof.Loader.Slots

/-! Source-derived readable-byte obligations for the suffix comparator. -/

namespace Libpsl.Proof.External

open C99 Machine C99.Spec Libpsl.External.Strings Libpsl.Proof.Loader

/-- Readability is monotone in the requested length. -/
theorem readable_mono {m : Mem} {p : Val} {small large : Nat}
    (hread : Readable m p large) (hle : small ≤ large) : Readable m p small := by
  rcases hread with ⟨b, off, blk, hp, hb, hbound, hbytes⟩
  refine ⟨b, off, blk, hp, hb, ?_, ?_⟩
  · exact C99.Proof.inBounds_mono hbound hle
  · intro i hi
    exact hbytes i (by omega)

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

end Libpsl.Proof.External
