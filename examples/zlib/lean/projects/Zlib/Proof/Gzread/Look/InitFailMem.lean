import Zlib.Proof.Gzread.Look.Top.Top8

/-! # `gz_look`, failed `inflateInit2`: the memory facts of `GzLookInitFailObl`
(`Zlib.Proof.GzreadLookInitFailMem`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- A `MemMutRange` to an auxiliary memory agreeing with `m'` on block `b` only. -/
theorem gzL_structAt_of_preservesOutside {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fld : String} {fd : FieldDesc}
    {poff : Int64} {len : Nat}
    (hs : StructAt tags m b off schema reqRW vals) (hpr : PreservesOutsideRange m m' b poff len)
    (hpo : 0 ≤ poff.toInt) (hf : schema.field? fld = some fd)
    (hlo : off.toInt.toNat + fd.off ≤ poff.toInt.toNat) (hhi : poff.toInt.toNat + len ≤ off.toInt.toNat + fd.off + fd.sz) :
    StructAt tags m' b off schema reqRW (vals.clear fld) := by
  let mA : Mem :=
    { blocks := fun x => if x = b then m'.blocks b else m.blocks x
      nextBlock := max m.nextBlock m'.nextBlock
      fresh := fun x hx => by
        by_cases hxb : x = b
        · subst hxb; simp only [ite_true]; exact m'.fresh x (Nat.le_trans (Nat.le_max_right _ _) hx)
        · simp only [hxb, ite_false]; exact m.fresh x (Nat.le_trans (Nat.le_max_left _ _) hx) }
  have hmut : MemMutRange m mA b poff.toInt.toNat (poff.toInt.toNat + len) := by
    refine ⟨Nat.le_max_left _ _, fun x hx => by simp [mA, hx], fun blk hb => ?_⟩
    obtain ⟨blk', hb', hby⟩ := hpr.2 blk hb
    obtain ⟨blk2, hb2, h1, h2, h3, h4, h5⟩ := hpr.1 blk hb
    rw [hb'] at hb2; cases hb2
    refine ⟨blk', by simp [mA, hb'], ⟨h1, h2, h3, h4, h5⟩, fun i hi => hby i ?_⟩
    omega
  have hsA := hs.of_memMut_field hmut hf hlo hhi
  exact hsA.of_blocks_eq (by simp [mA])

/-- Failed `inflateInit2_`: every memory fact of `GzLookInitFailObl`; what remains is the `gz_error`
obligation after both `free`s and `state->size = 0`. -/
theorem gzLookInitFail_mem {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {c2 : CallContract} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {vals0 : FieldVals} {w : BitVec 32}
    {rv1 rv2 : Val} {m4 : Mem} {os4 : OSState} {m5 : Mem}
    {hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit} {vb : BlockId} {hle : m5.nextBlock ≤ vb} {base : UInt64}
    {r : BitVec 32} {m' : Mem} {os' : OSState}
    (hgz : (m.blocks gz).isSome = true)
    (hA : GzLookAfterAlloc prog.tags m os gz vals0 w rv1 rv2 m4 os4)
    (hS : GzLookAfterStores prog.tags m4 gz ((vals0.set "in" rv1).set "out" rv2) w m5)
    (hpo : FrozenInflateInit2Post prog gEnv m0 os0 (gzLookVerMem m5 hsz vb hle base) os4
      (gzLookInit2Args prog gz vb) (.int .i32 r) m' os') (hr : r.toInt ≠ 0)
    (HO : ∀ rv1' m1 os1 rv2' m2 os2, FreePost m' os' [rv2] rv1' m1 os1 → FreePost m1 os1 [rv1] rv2' m2 os2 →
      ∀ m3 vals3, StructAt prog.tags m3 gz 0 gzStateSchema true vals3 →
        vals3 "size" = some (.int .u32 (BitVec.ofInt 32 0)) → MemMutRange m2 m3 gz 40 44 →
        GzLookOomObl c2 K m3 os2 gz) :
    GzLookInitFailObl prog c2 K m' os' gz := by
  obtain ⟨_, _, _, hkeep4, hf1, hf2, hdist, _⟩ := hA
  obtain ⟨mS, hsS, hr1, hr2, _⟩ := hS
  have hs5 := hsS.of_memMut_field hr2 (fld := "strm") (by gz_schema_field_tac) (by decide) (by decide)
  obtain ⟨hro, _⟩ := gzL_verStr_alloc (base := base) hle hsz
  have hsV := hs5.of_roExt hro
  obtain ⟨_, _, strmPtr, wb, streamSz, verPtr, r', hargs, hret, _, hcase⟩ := hpo.1.1
  simp only [gzLookInit2Args, List.cons.injEq] at hargs
  obtain ⟨hstrm, _, _, _⟩ := hargs
  subst hstrm
  cases hret
  rcases hcase with ⟨h0, _⟩ | ⟨_, hpres, hfr, _⟩
  · exact absurd h0 hr
  have hpres' := hpres gz _ rfl
  have hs' := gzL_structAt_of_preservesOutside (fld := "strm") hsV hpres' (by decide) (by gz_schema_field_tac) (by decide) (by decide)
  have hkeep : ∀ b, b ≠ gz → (m4.blocks b).isSome = true → m'.blocks b = m4.blocks b := by
    intro b hb hs
    have e1 : m5.blocks b = m4.blocks b := (hr2.2.1 b hb).trans (hr1.2.1 b hb)
    have hs5 : (m5.blocks b).isSome = true := by rw [e1]; exact hs
    rcases Option.isSome_iff_exists.mp hs5 with ⟨blk, hblk⟩
    have e2 := hro.2.1 b (lt_nextBlock_of_some hblk)
    have hsV' : ((gzLookVerMem m5 hsz vb hle base).blocks b).isSome = true := by rw [e2, hblk]; rfl
    rw [hfr.1 b hsV' (fun hp => hb (by simp [PtrBlock] at hp; exact hp.symm)), e2, e1]
  have hne_gz : ∀ {rv : Val} {n : Nat}, GzFreshHeap m m4 rv n → rv = .null ∨ ∃ b, rv = .ptr b 0 ∧ b ≠ gz := by
    intro rv n hf
    rcases hf with h0 | ⟨b, _, hr, hn, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, hr, fun he => by subst he; rw [hn] at hgz; cases hgz⟩
  have hfreePre : ∀ {rv : Val} {n : Nat} {m1 : Mem} {os1 : OSState}, GzFreshHeap m m4 rv n →
      (∀ b, rv = .ptr b 0 → m1.blocks b = m'.blocks b) → C99.Proof.VCGen.FreePre m1 os1 [rv] := by
    intro rv n m1 os1 hf hk
    rcases hf with rfl | ⟨b, blk, rfl, hbn, hb, hk', _⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨b, rfl, blk, ?_, hk'⟩
      have hbg : b ≠ gz := fun he => by subst he; rw [hbn] at hgz; cases hgz
      rw [hk b rfl, hkeep b hbg (by rw [hb]; rfl)]; exact hb
  refine ⟨_, rv1, rv2, hs', by simp [FieldVals.clear, FieldVals.set], gzL_freshHeap_shape hf1,
    gzL_freshHeap_shape hf2, hfreePre hf2 (fun _ _ => rfl), fun rv m1 os1 hp1 => ?_,
    fun rv1' m1 os1 rv2' m2 os2 hp1 hp2 => ?_⟩
  · refine ⟨_, hs'.of_blocks_eq (gzL_freePost_keep hp1 (hne_gz hf2)), by simp [FieldVals.clear, FieldVals.set],
      hfreePre hf1 (fun b1 hb1 => gzL_freePost_keep hp1 ?_)⟩
    rcases hf2 with rfl | ⟨b2, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b2, rfl, fun he => hdist b1 b2 hb1 rfl he.symm⟩
  · exact ⟨_, hs'.of_blocks_eq ((gzL_freePost_keep hp2 (hne_gz hf1)).trans (gzL_freePost_keep hp1 (hne_gz hf2))),
      fun m3 h3 h4 => HO rv1' m1 os1 rv2' m2 os2 hp1 hp2 m3 _ h3 (by simp [FieldVals.set]) h4⟩

end Zlib.Proof
