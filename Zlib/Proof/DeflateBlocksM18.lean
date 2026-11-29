import Zlib.Proof.FrozenSpecs
import Zlib.Proof.TreesBuild

/-!
# M18: the byte-level frame of `longest_match` (`Zlib.Proof.DeflateBlocksM18`)

Verdict: the byte frame `BlkMut m m' stBid (176..180)` (only `match_start` changed) is NOT derivable from
`FrozenLongestMatchPost`. That post gives
* a field-level frame: `readField? … fld` unchanged for every `fld ≠ "match_start"`, and
* `LocalEffect m m' … [] (fun b => b = dw.stBid) …`, i.e. the whole state block is mutable.
Field reads do not determine the bytes, for three reasons:
1. array-typed fields (`dyn_ltree`, `dyn_dtree`, `bl_tree`, `bl_count`, `heap`, `depth`) read as
   `.ptr b off` independently of their contents (`dbM18_readVal_array`);
2. struct-typed fields (`l_desc`, `d_desc`, `bl_desc`) read as `none`;
3. `internalStateSchema` leaves padding bytes uncovered: `12..16`, `52..56`, `73..76`, `92..96`,
   `148..152`, `5881..5888`, `5908..5912`, `5938..5940`, `5948..5952`, `5964..5968`
   (`dbM18_gaps`).
Moreover `LocalEffect` lets new `.global .ro` blocks appear, which a `BlkMut` frame forbids.

Clause for the next spec pass (`longest_match` only writes `s->match_start`, bytes 176..180):
`dbM18_LmByteEffect` below; with it the consumer's premise (Q3's `dbQ3_LmByteFrame`, restated as
`dbM18_LmByteFrame`) follows (`dbM18_byteFrame_of_clause`). Alternative for consumers: use the
field-level frame together with the post's `DeflateStateInv m → DeflateStateInv m'` (tree
frequencies are then read off `DeflateSymTreeInv` at `m'`, whose pending block is unchanged by the
`LocalEffect`), avoiding byte reasoning about the state block altogether.
-/

namespace Zlib.Proof.DeflateBlocks

open C99 C99.Sem C99.Proof Zlib.Spec Zlib.Proof.TreesBuild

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

/-- Proposed clause for the next spec pass: `longest_match` changes only bytes `176..180`
(`match_start`) of the state block and no other block. -/
def dbM18_LmByteEffect (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os args ret m' os', FrozenLongestMatchPost prog gEnv m0 os0 m os args ret m' os' →
    ∃ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) ∧
      BlkMut m m' dw.stBid (fun i => 176 ≤ i ∧ i < 180)

theorem dbM18_byteFrame_of_clause {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hC : dbM18_LmByteEffect prog gEnv m0 os0) : dbM18_LmByteFrame prog gEnv m0 os0 := by
  intro m3 os stBid cm v m4 hpost
  obtain ⟨dw, hhd, hbm⟩ := hC m3 os _ _ m4 os hpost
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hhd
  rw [hhd]; exact hbm

end Zlib.Proof.DeflateBlocks
