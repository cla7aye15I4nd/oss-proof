import Zlib.Proof.Gzread.Load.VC5

/-! # `gz_load` loop rule (`Zlib.Proof.GzreadLoadVC6`)

The `do`-`while` loop in both modes (one proof generic in `strict`), composing `gzLoad_body_read`,
`gzLoad_body_tail`, `gzLoad_cond` and `gzLoadLoopRel_step`; the two loop exits are hypotheses
`Hbrk` (`ret <= 0`) and `Hdone` (`*have == len`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Loop invariant. -/
def gzLoadInv6 (tags : TypeEnv) (strict : Bool) : SymState → Nat → SymState → Prop := fun s0 n s1 =>
  ∃ (gz bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) (gv rv : Val) (hv : BitVec 32),
    s0.regs = gzLoadRegs1 gz (.ptr bb (Int64.ofNat bo)) len hb hoff ∧ bo + len.toNat < 2 ^ 63 ∧
    s1.regs = gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff gv rv ∧ s1.stack = [] ∧
    Sem.readVal tags s1.mem hb hoff (.int .u32) = some (.int .u32 hv) ∧ hv.toNat ≤ len.toNat ∧
    GzLoadLoopRel strict bb bo len hb hoff s0.mem s0.os s1.mem s1.os hv ∧ (strict = true → len.toNat - hv.toNat ≤ n)

/-- The annotated loop statement. -/
def gzLoadLoopStmt (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  ((gzLoadBodyList inv meas).drop 5).headD .nop

theorem OSLocalEffect.some_of_some {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb a : BlockId → Prop} (heff : OSLocalEffect m m' os os' mr mb a (fun _ => False)) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hne : b ≠ os.errnoBlk) (hs : os.strerrorBlk ≠ some b) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' := by
  by_cases ht : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', h1, h2, _⟩ := heff.2.2.2.2.2.1 b blk hb hne ht id (fun h => absurd h hs)
    exact ⟨blk', h1, h2⟩
  · have hn := not_or.mp ht
    exact ⟨blk, (heff.2.2.2.2.1 b (by simp [hb]) hn.1 hn.2 id hne (fun h => absurd h hs)).trans hb, BlockMetaEq.refl _⟩

theorem gzr_int64_ofNat_inj_lt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : Int64.ofNat a = Int64.ofNat b) :
    a = b := by
  have h1 := int64_ofNat_toInt_toNat ha
  have h2 := int64_ofNat_toInt_toNat hb
  rw [h] at h1; omega

theorem typedCell_of_metaEq {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {t : CTy} {blk blk' : Block}
    (hc : TypedCell tags m (.ptr b off) t) (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hmeta : BlockMetaEq blk blk') : TypedCell tags m' (.ptr b off) t := by
  obtain ⟨b1, o1, blk1, hp, hb1, hrw, hin, hal⟩ := hc
  cases hp; rw [hb] at hb1; cases hb1
  refine ⟨b, off, blk', rfl, hb', hmeta.2.2.1.trans hrw, ?_, ?_⟩
  · simpa [Mem.inBounds, hmeta.1] using hin
  · simpa [Mem.isAligned, hmeta.2.2.2.2, hmeta.2.1] using hal

end Zlib.Proof
