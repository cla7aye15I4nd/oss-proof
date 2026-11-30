import Zlib.Proof.Deflate.Reset.KeepSpec

/-!
# `deflateResetKeep` body: symbolic heap and entry segment (`Zlib.Proof.DeflateResetKeepVC`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Byte range `[lo, hi)` of block `b` kept (with block metadata). -/
def KeepRange (m m' : Mem) (b : BlockId) (lo hi : Nat) : Prop :=
  ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
    ∀ i, lo ≤ i → i < hi → blk'.bytes i = blk.bytes i

theorem KeepRange.refl (m : Mem) (b : BlockId) (lo hi : Nat) : KeepRange m m b lo hi :=
  fun blk hb => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩

theorem KeepRange.trans {m1 m2 m3 : Mem} {b : BlockId} {lo hi : Nat}
    (h12 : KeepRange m1 m2 b lo hi) (h23 : KeepRange m2 m3 b lo hi) : KeepRange m1 m3 b lo hi := by
  intro blk1 hb1
  obtain ⟨blk2, hb2, hm12, hby12⟩ := h12 blk1 hb1
  obtain ⟨blk3, hb3, hm23, hby23⟩ := h23 blk2 hb2
  exact ⟨blk3, hb3, hm12.trans hm23, fun i h1 h2 => (hby23 i h1 h2).trans (hby12 i h1 h2)⟩

theorem KeepRange.of_blocks_eq {m m' : Mem} {b : BlockId} {lo hi : Nat}
    (heq : m'.blocks b = m.blocks b) : KeepRange m m' b lo hi :=
  fun blk hb => ⟨blk, heq ▸ hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩

theorem KeepRange.of_memMut {m m' : Mem} {b : BlockId} {lo hi lo' hi' : Nat}
    (hmut : MemMutRange m m' b lo' hi') (hd : hi' ≤ lo ∨ hi ≤ lo') : KeepRange m m' b lo hi := by
  intro blk hb
  obtain ⟨blk', hb', hm, hby⟩ := hmut.2.2 blk hb
  exact ⟨blk', hb', hm, fun i h1 h2 => hby i (by omega)⟩

/-- Symbolic heap for `deflateResetKeep`: `SymHeap2` over `z_stream_s` / `internal_state`, plus
`z_stream_s` framing and preservation of the `internal_state` tree region `[212, 5900)`. -/
structure RKH (tags : TypeEnv) (mI : Mem) (os : OSState) (m : Mem)
    (sb : BlockId) (soff : Int64) (stBid : BlockId)
    (v1 : FieldVals) (w1 : List String) (v2 : FieldVals) (w2 : List String) : Prop where
  sh : SymHeap2 tags mI os m os sb soff zStreamSchema v1 w1 stBid 0 internalStateSchema v2 w2
  p1 : PreservesOutsideRange mI m sb soff 112
  k2 : KeepRange mI m stBid 212 5900

theorem RKH.init {tags : TypeEnv} {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} (hne : sb ≠ stBid)
    (hs1 : StructAt tags m sb soff zStreamSchema true v1)
    (hs2 : StructAt tags m stBid 0 internalStateSchema true v2) :
    RKH tags m os m sb soff stBid v1 [] v2 [] :=
  ⟨SymHeap2.init hne hs1 hs2, PreservesOutsideRange.refl _ _ _ _, KeepRange.refl _ _ _ _⟩

theorem RKH.vc_eq1
    {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mI : Mem} {sb : BlockId} {addr soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : RKH prog.tags mI s.os s.mem sb soff stBid v1 w1 v2 w2) (fld : String)
    (hf : zStreamSchema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (soff.toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ sb ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (soff.toInt + fd.off)).toInt ∨
      (Int64.ofInt (soff.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hsoff : 0 ≤ soff.toInt) (hfd : fd.off + fd.sz ≤ 112)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', RKH prog.tags mI s.os m' sb soff stBid (v1.set fld cv) (fld :: w1) v2 w2 →
      K cv fty { s with mem := m' } mv ((sb, Int64.ofInt (soff.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh sb addr fty rval rty K := by
  subst htyeq
  refine sh.sh.s1.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast; rw [hcast]
  exact ⟨ht, fun m' _ hs' hmut => hk m' ⟨sh.sh.step_writeField1 hf hs' hmut,
    sh.p1.trans (pres_of_memMut_dr hmut (by omega) (by omega)),
    sh.k2.trans (KeepRange.of_blocks_eq (hmut.2.1 stBid sh.sh.hne.symm))⟩⟩

theorem RKH.vc_eq2
    {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mI : Mem} {sb : BlockId} {addr soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : RKH prog.tags mI s.os s.mem sb soff stBid v1 w1 v2 w2) (fld : String)
    (hf : internalStateSchema.field? fld = some fd) (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt ((0 : Int64).toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ stBid ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt ∨
      (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hfd : fd.off + fd.sz ≤ 212 ∨ 5900 ≤ fd.off)
    (hcast : vcPureCast? fd.ty rval = some cv) (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m', RKH prog.tags mI s.os m' sb soff stBid v1 w1 (v2.set fld cv) (fld :: w2) →
      K cv fty { s with mem := m' } mv ((stBid, Int64.ofInt ((0 : Int64).toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh stBid addr fty rval rty K := by
  subst htyeq
  refine sh.sh.s2.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast; rw [hcast]
  exact ⟨ht, fun m' _ hs' hmut => hk m' ⟨sh.sh.step_writeField2 hf hs' hmut,
    sh.p1.trans (PreservesOutsideRange.of_blocks_eq (hmut.2.1 sb sh.sh.hne)),
    sh.k2.trans (KeepRange.of_memMut hmut (by rw [show (0 : Int64).toInt = 0 from rfl]; omega))⟩⟩

theorem RKH.other {tags : TypeEnv} {mI m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {stBid : BlockId}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    (sh : RKH tags mI os m sb soff stBid v1 w1 v2 w2) {x : BlockId}
    (hx : (mI.blocks x).isSome = true) (h1 : x ≠ sb) (h2 : x ≠ stBid) :
    m.blocks x = mI.blocks x := by
  refine sh.sh.eff.2.2.1 x hx ?_ id id
  rintro ⟨r, hr, hrb⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h1 hrb.symm
  · exact h2 hrb.symm

end Zlib.Proof
