import Zlib.Proof.Gzread.Pub.Close.R9
import Zlib.Proof.Gzread.Look.ResetRel

/-! # `gzclose_r` semantics: block splicing for field transport (`Zlib.Proof.GzreadPubCloseR10`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `m` with block `b` taken from `m'`. -/
def gzrpSplice (m m' : Mem) (b : BlockId) : Mem where
  blocks := fun x => if x = b then m'.blocks b else m.blocks x
  nextBlock := max m.nextBlock m'.nextBlock
  fresh := fun x hx => by
    by_cases h : x = b
    · subst h; simp only [↓reduceIte]; exact m'.fresh x (Nat.le_trans (Nat.le_max_right _ _) hx)
    · simp only [h, ↓reduceIte]; exact m.fresh x (Nat.le_trans (Nat.le_max_left _ _) hx)

theorem gzrpSplice_b (m m' : Mem) (b : BlockId) : (gzrpSplice m m' b).blocks b = m'.blocks b := by
  simp [gzrpSplice]

theorem gzrpSplice_mut {m m' : Mem} {b : BlockId} {lo hi : Nat} {blk blk' : Block}
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk') (hmeta : BlockMetaEq blk blk')
    (hbytes : ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i) :
    MemMutRange m (gzrpSplice m m' b) b lo hi :=
  ⟨Nat.le_max_left _ _, fun x hx => by simp [gzrpSplice, hx], fun blk0 hb0 => by
    rw [hb] at hb0; cases hb0
    exact ⟨blk', by rw [gzrpSplice_b]; exact hb', hmeta, hbytes⟩⟩

/-- Reads of block `b` fields outside `[lo, hi)` are unchanged when the block keeps its metadata and those bytes. -/
theorem gzrp_rf_outside {prog : Prog}
    {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat} {blk blk' : Block}
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk') (hmeta : BlockMetaEq blk blk')
    (hbytes : ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i) (hne : b ≠ os.errnoBlk)
    {schema : StructSchema} {st : String} (hty : schema.ty = .structTy st)
    (hcomp : StructSchemaComplete prog.tags schema) (hok : StructLayoutOK prog.tags schema)
    {off : Int64} {base : Nat} (hoff : off.toInt = base) (hsmall : base + schema.size < 2 ^ 62) {fld : String}
    (hdisj : ∀ fd ∈ schema.fields, fd.name = fld → hi ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ lo) :
    readField? prog.tags m' (.ptr b off) st fld = readField? prog.tags m (.ptr b off) st fld := by
  have e1 := readField?_congr_block prog.tags (m1 := gzrpSplice m m' b) (m2 := m') (off := off) (st := st) (fld := fld)
    (gzrpSplice_b m m' b).symm
  rw [e1]
  exact Zlib.Proof.Gzread.gzr_rf_mut (os := os) (gzrpSplice_mut hb hb' hmeta hbytes) hb hne hty hcomp hok hoff hsmall hdisj

theorem gzrp_structAt_outside {tags : TypeEnv} {m m' : Mem} {b : BlockId} {lo hi : Nat} {blk blk' : Block}
    {vals : FieldVals} {fld : String} {fd : FieldDesc}
    (hs : StructAt tags m b 0 gzStateSchema true vals)
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk') (hmeta : BlockMetaEq blk blk')
    (hbytes : ∀ i, (i < lo ∨ hi ≤ i) → blk'.bytes i = blk.bytes i)
    (hf : gzStateSchema.field? fld = some fd) (hlo : fd.off ≤ lo) (hhi : hi ≤ fd.off + fd.sz) :
    StructAt tags m' b 0 gzStateSchema true (vals.clear fld) :=
  (hs.of_memMut_field (gzrpSplice_mut hb hb' hmeta hbytes) hf (by simpa using hlo) (by simpa using hhi)).of_blocks_eq
    (gzrpSplice_b m m' b).symm

end Zlib.Proof.GzreadPub
