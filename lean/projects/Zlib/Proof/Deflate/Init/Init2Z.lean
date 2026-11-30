import Zlib.Proof.Deflate.Init.Init2Seg3

/-!
# `deflateInit2_` byte tracking (`Zlib.Proof.DeflateInit2Z`)

`DZ m st`: every byte of the (memset-zeroed) state block that lies outside the fields written
by `deflateInit2_` is still `0`. Field writes through `d3_eq2Z` / `d3_eq1Z` preserve it.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Byte offsets of the state fields written by `deflateInit2_` after the `memset`
(`strm` … `pending_buf_size`, `wrap`, `method`, `w_size`/`w_bits`/`w_mask`, `window`, `prev`/`head`,
`hash_*`, `level`/`strategy`, `sym_buf`/`lit_bufsize`, `sym_end`, `high_water`). -/
def dzIn (i : Nat) : Bool :=
  decide (i < 32 ∨ (48 ≤ i ∧ i < 52) ∨ (72 ≤ i ∧ i < 73) ∨ (80 ≤ i ∧ i < 92) ∨ (96 ≤ i ∧ i < 104) ∨
    (112 ≤ i ∧ i < 128) ∨ (132 ≤ i ∧ i < 148) ∨ (196 ≤ i ∧ i < 204) ∨ (5888 ≤ i ∧ i < 5900) ∨
    (5904 ≤ i ∧ i < 5908) ∨ (5952 ≤ i ∧ i < 5960))

macro "dz_tac" : tactic => `(tactic| (
  intro i h1 h2
  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
  simp only [h0, Nat.zero_add] at h1 h2
  try dsimp only at h1 h2
  simp only [dzIn, decide_eq_true_eq]
  omega))

def DZ (m : Mem) (st : BlockId) : Prop :=
  ∃ blk, m.blocks st = some blk ∧ ∀ i < 5968, dzIn i = false → blk.bytes i = .byte 0

theorem DZ.congr {m m' : Mem} {st : BlockId} (h : DZ m st) (he : m'.blocks st = m.blocks st) : DZ m' st := by
  obtain ⟨blk, hb, hz⟩ := h
  exact ⟨blk, he.trans hb, hz⟩

theorem DZ.write {m m' : Mem} {st : BlockId} {lo hi : Nat} (h : DZ m st) (hmut : MemMutRange m m' st lo hi)
    (hW : ∀ i, lo ≤ i → i < hi → dzIn i = true) : DZ m' st := by
  obtain ⟨blk, hb, hz⟩ := h
  obtain ⟨blk', hb', _, hby⟩ := hmut.2.2 blk hb
  refine ⟨blk', hb', fun i hi5 hn => ?_⟩
  have hout : i < lo ∨ hi ≤ i := by
    rcases Nat.lt_or_ge i lo with h1 | h1
    · exact Or.inl h1
    · rcases Nat.lt_or_ge i hi with h2 | h2
      · rw [hW i h1 h2] at hn; cases hn
      · exact Or.inr h2
  rw [hby i hout]; exact hz i hi5 hn

theorem DZ.of_memset {m : Mem} {st : BlockId} {blk : Block} (hb : m.blocks st = some blk)
    (hz : ∀ i < 5968, blk.bytes i = .byte 0) : DZ m st :=
  ⟨blk, hb, fun i hi _ => hz i hi⟩

/-- Write one tracked field of the state struct, keeping `DZ`. -/
theorem d3_eq2Z {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {mInit : Mem} {osInit : OSState}
    {sb st : BlockId} {soff addr : Int64} {v1 v2 : FieldVals} {w1 w2 : List String} {fr : BlockId → Prop}
    {fld : String} {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os sb soff zStreamSchema v1 w1 st 0 internalStateSchema v2 w2 fr)
    (hz : DZ s.mem st)
    (hf : internalStateSchema.field? fld = some fd)
    (hdz : ∀ i, (0 : Int64).toInt.toNat + fd.off ≤ i → i < (0 : Int64).toInt.toNat + fd.off + fd.sz →
      dzIn i = true) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt ((0 : Int64).toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ st ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt ∨
      (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', SymHeap2 prog.tags mInit osInit m' s.os sb soff zStreamSchema v1 w1 st 0 internalStateSchema
        (v2.set fd.name cv) (fd.name :: w2) fr → DZ m' st →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((st, Int64.ofInt ((0 : Int64).toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh st addr fty rval rty K := by
  subst htyeq
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
  have hf' := sh.s2.layoutOK.field?_of_mem hmem
  refine sh.s2.vc_write_match_at hf' haddr hnc hmh ?_
  unfold vcCast
  rw [hcast]
  refine ⟨ht, fun m' _ hs2' hmut => ?_⟩
  exact hk m' (sh.step_writeField2 hf' hs2' hmut) (hz.write hmut hdz)

/-- Write one field of the `z_stream` struct, keeping `DZ` of the state block. -/
theorem d3_eq1Z {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {mInit : Mem} {osInit : OSState}
    {sb st : BlockId} {soff addr : Int64} {v1 v2 : FieldVals} {w1 w2 : List String} {fr : BlockId → Prop}
    {fld : String} {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os sb soff zStreamSchema v1 w1 st 0 internalStateSchema v2 w2 fr)
    (hz : DZ s.mem st)
    (hf : zStreamSchema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (soff.toInt + fd.off)) (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ sb ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (soff.toInt + fd.off)).toInt ∨
      (Int64.ofInt (soff.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', SymHeap2 prog.tags mInit osInit m' s.os sb soff zStreamSchema
        (v1.set fd.name cv) (fd.name :: w1) st 0 internalStateSchema v2 w2 fr → DZ m' st →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((sb, Int64.ofInt (soff.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh sb addr fty rval rty K := by
  subst htyeq
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
  have hf' := sh.s1.layoutOK.field?_of_mem hmem
  refine sh.s1.vc_write_match_at hf' haddr hnc hmh ?_
  unfold vcCast
  rw [hcast]
  refine ⟨ht, fun m' _ hs1' hmut => ?_⟩
  exact hk m' (sh.step_writeField1 hf' hs1' hmut) (hz.congr (hmut.2.1 st (fun e => sh.hne e.symm)))

end Zlib.Proof
