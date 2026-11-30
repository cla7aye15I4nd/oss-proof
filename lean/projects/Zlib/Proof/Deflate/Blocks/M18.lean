import Zlib.Proof.Core.FrozenSpecs
import Zlib.Proof.Trees.Build

/-!
# M18: the byte-level frame of `longest_match` (`Zlib.Proof.DeflateBlocksM18`)

The frozen postcondition records the byte range of the `match_start` field.
The loop composes that range through each assignment. Fast and slow deflate
use the resulting frame for arrays and padding as well as scalar fields.
-/

namespace Zlib.Proof.DeflateBlocks

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Proof.TreesBuild

/-- Byte `i` of the state block lies in some schema field. -/
def dbM18_covered (i : Nat) : Bool :=
  internalStateSchema.fields.any (fun f => decide (f.off ≤ i) && decide (i < f.off + f.sz))

/-- The padding bytes of `internal_state` (first byte of each gap and its length check). -/
theorem dbM18_gaps :
    ([12, 13, 14, 15, 52, 53, 54, 55, 73, 74, 75, 92, 93, 94, 95, 148, 149, 150, 151,
      5881, 5882, 5883, 5884, 5885, 5886, 5887, 5908, 5909, 5910, 5911, 5938, 5939,
      5948, 5949, 5950, 5951, 5964, 5965, 5966, 5967].all (fun i => !dbM18_covered i)) = true := by
  decide

/-- Array-typed reads do not look at the bytes. -/
theorem dbM18_readVal_array (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (el : CTy) (n : Option Nat) :
    Sem.readVal tags m b off (.array el n) = some (.ptr b off) := by
  simp [Sem.readVal, CTy.unqual]

/-- The consumer premise (same shape as Q3's `dbQ3_LmByteFrame`). -/
def dbM18_LmByteFrame (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m3 os stBid cm v m4, FrozenLongestMatchPost prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .u32 cm] (.int .u32 v) m4 os →
    BlkMut m3 m4 stBid (fun i => 176 ≤ i ∧ i < 180)

/-- Byte frame exported to the block-function proofs: `longest_match` changes only bytes `176..180`
(`match_start`) of the state block and no other block. -/
def dbM18_LmByteEffect (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os args ret m' os', FrozenLongestMatchPost prog gEnv m0 os0 m os args ret m' os' →
    ∃ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) ∧
      BlkMut m m' dw.stBid (fun i => 176 ≤ i ∧ i < 180)

theorem longestMatch_byteEffect {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    dbM18_LmByteEffect prog gEnv m0 os0 := by
  intro m os args ret m' os' hpost
  obtain ⟨dw, harg, hrange, _⟩ := hpost.2
  exact ⟨dw, harg, BlkMut.of_memMutRange hrange⟩

theorem dbM18_byteFrame_of_clause {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hC : dbM18_LmByteEffect prog gEnv m0 os0) : dbM18_LmByteFrame prog gEnv m0 os0 := by
  intro m3 os stBid cm v m4 hpost
  obtain ⟨dw, hhd, hbm⟩ := hC m3 os _ _ m4 os hpost
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hhd
  rw [hhd]; exact hbm

end Zlib.Proof.DeflateBlocks
