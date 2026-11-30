import Zlib.Proof.Gzwrite.Zero.Help

/-! # `gz_zero`: the coherent-step bookkeeping across local updates (`Zlib.Proof.GzwriteZeroWitStep`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_skip_nonneg {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∀ s, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some s → 0 ≤ s := by
  intro s hs
  obtain ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, _⟩ := hinv
  rw [f10] at hs; cases hs; exact b6

theorem gzw_heapRw_of_meta {m m1 : Mem} {b : BlockId} {n a : Nat} (hh : HeapRwBlock m b n a)
    (hm : ∀ blk, m.blocks b = some blk → ∃ blk1, m1.blocks b = some blk1 ∧ BlockMetaEq blk blk1) :
    HeapRwBlock m1 b n a := by
  obtain ⟨blk, hb, hk, hp, hs, hal⟩ := hh
  obtain ⟨blk1, hb1, e⟩ := hm blk hb
  exact ⟨blk1, hb1, e.2.2.2.1.trans hk, e.2.2.1.trans hp, by rw [e.1]; exact hs, by rw [e.2.1]; exact hal⟩

/-- A local update of the `gz_state` block keeps the coherent step from the loop entry. -/
theorem gzw_wit_step_gz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {gz : BlockId} {mm : Mem} {osm : OSState} {m m1 : Mem} {os : OSState} {ib : BlockId} {sz : Nat}
    {mr : List (BlockId × Nat × Nat)}
    (W : GzwZeroWit prog gEnv m0 os0 gz mm osm m os ib)
    (E : OSLocalEffect m m1 os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hmr : ∀ r ∈ mr, r.1 = gz)
    (hoth1 : ∀ b, b ≠ gz → m1.blocks b = m.blocks b)
    (hgz1 : ∀ blk, m.blocks gz = some blk → ∃ blk1, m1.blocks gz = some blk1 ∧ BlockMetaEq blk blk1)
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin : readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "skip" →
      readField? prog.tags m1 (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld)
    (hX : ∀ fld, (fld = "have" ∨ fld = "next") → readField? prog.tags m1 (.ptr gz 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gz 0) "gzFile_s" fld)
    (hSP : ∀ s p, readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some s →
      readIntField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" = some p → 0 ≤ s →
      ∃ s3 p3, readIntField? prog.tags m1 (.ptr gz 0) "gz_state" "skip" = some s3 ∧
        readIntField? prog.tags m1 (.ptr gz 0) "gzFile_s" "pos" = some p3 ∧
        s3 + p3 = s + p ∧ 0 ≤ s3 ∧ p ≤ p3)
    (hS : ∀ fld fd, zStreamSchema.field? fld = some fd → 16 ≤ fd.off →
      readField? prog.tags m1 (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld)
    (hmode1 : readIntField? prog.tags m1 (.ptr gz 0) "gz_state" "mode" = some 31153) :
    GzwZeroWit prog gEnv m0 os0 gz mm osm m1 os ib := by
  refine ⟨W.1, fun gwM hgM hpM => ?_⟩
  obtain ⟨gw, hg, hinw, F⟩ := W.2 gwM hgM hpM
  subst hg
  have inv := F.1.2.2.2.2.2.1
  have hnd := inv.1
  have hib_ne : ib ≠ gw.gzBid := fun e => gzw_ne_in hnd hinw (b := gw.gzBid) (by simp [GzWitness.ownedList]) e.symm
  have inv1 : GzStateInvBase true true false prog.tags gEnv m1 gw :=
    gzwInv_transfer inv F.1.2.2.2.2.2.2.1 hsz hpos hin hG hX
      (fun s p hs hp => hSP s p hs hp (gzw_skip_nonneg inv s hs)) hS (gzw_heapRw_of_meta inv.2.1 hgz1)
      (fun b _ hb _ => hoth1 b hb)
      (fun blk1 hb => ⟨blk1, by rw [hoth1 ib hib_ne]; exact hb, BlockMetaEq.refl _, fun hc => by cases hc⟩)
  have S := gzw_frozenStep_local (gzw_pre_of_post F.1) E
    (fun b ⟨r, hr, hrb⟩ => by rw [← hrb, hmr r hr]; simp [GzWitness.ownedList])
    inv1 hmode1 (gzStrmMsgSafe_of_write hmode1)
  exact ⟨gw, rfl, hinw, gzw_frozenStepPost_trans F S⟩

/-- `memset(state->in, 0, n)` keeps the coherent step from the loop entry. -/
theorem gzw_wit_step_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {gz : BlockId} {mm : Mem} {osm : OSState} {m m1 : Mem} {os : OSState} {ib : BlockId} {n sz : Nat}
    (W : GzwZeroWit prog gEnv m0 os0 gz mm osm m os ib)
    (hmut : MemMutRange m m1 ib 0 n)
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin : readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0)) :
    GzwZeroWit prog gEnv m0 os0 gz mm osm m1 os ib := by
  refine ⟨W.1, fun gwM hgM hpM => ?_⟩
  obtain ⟨gw, hg, hinw, F⟩ := W.2 gwM hgM hpM
  subst hg
  have inv := F.1.2.2.2.2.2.1
  have hnd := inv.1
  have hib_ne : gw.gzBid ≠ ib := fun e => gzw_ne_in hnd hinw (b := gw.gzBid) (by simp [GzWitness.ownedList]) e
  have hgzeq : m1.blocks gw.gzBid = m.blocks gw.gzBid := hmut.2.1 _ hib_ne
  have hmode1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
    rw [readIntField?_congr_block prog.tags hgzeq]; exact F.1.2.2.2.2.2.2.1
  have inv1 : GzStateInvBase true true false prog.tags gEnv m1 gw :=
    gzwInv_transfer inv F.1.2.2.2.2.2.2.1 hsz hpos hin (fun _ _ _ _ _ _ => readField?_congr_block prog.tags hgzeq)
      (fun _ _ => readField?_congr_block prog.tags hgzeq)
      (fun s p hs hp => ⟨s, p, by rw [readIntField?_congr_block prog.tags hgzeq]; exact hs,
        by rw [readIntField?_congr_block prog.tags hgzeq]; exact hp, rfl, gzw_skip_nonneg inv s hs, Int.le_refl _⟩)
      (fun _ _ _ _ => readField?_congr_block prog.tags hgzeq)
      (gzw_heapRw_of_meta inv.2.1 (fun blk hb => ⟨blk, by rw [hgzeq]; exact hb, BlockMetaEq.refl _⟩))
      (fun b _ _ hb => hmut.2.1 b hb)
      (fun blk1 hb => by
        obtain ⟨blk3, hb3, hmeta, _⟩ := hmut.2.2 blk1 hb
        exact ⟨blk3, hb3, hmeta, fun hc => by cases hc⟩)
  have hib_own : ib ∈ gw.ownedList := by simp [GzWitness.ownedList, hinw]
  have hibS : (m.blocks ib).isSome = true := by
    obtain ⟨blk, hb, _⟩ := inv.owned_heap ib hib_own; rw [hb]; rfl
  have E : OSLocalEffect m m1 os os [(ib, 0, n)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m os _).step_range_mem hmut hibS (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have S := gzw_frozenStep_local (gzw_pre_of_post F.1) E
    (fun b ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; rw [← hrb]; exact hib_own)
    inv1 hmode1 (gzStrmMsgSafe_of_write hmode1)
  exact ⟨gw, rfl, hinw, gzw_frozenStepPost_trans F S⟩

/-- `memset(p, c, n)` on `[0, n)` of `ib`: a range mutation leaving the bytes initialised. -/
theorem gzw_memset_facts {m : Mem} {os : OSState} {ib : BlockId} {c : BitVec 32} {n : BitVec 64} {rv : Val}
    {m' : Mem} {os' : OSState}
    (hpo : MemsetPost m os [.ptr ib 0, .int .i32 c, .int .u64 n] rv m' os') :
    os' = os ∧ MemMutRange m m' ib 0 n.toNat ∧
      ∀ blk, m.blocks ib = some blk → ∃ blk', m'.blocks ib = some blk' ∧ ∀ j < n.toNat, ∃ u : UInt8, blk'.bytes j = .byte u := by
  obtain ⟨bd, od, c', n', hargs, _, hos, hnb, hne, hw⟩ := hpo
  cases hargs
  refine ⟨hos, MemMutRange.of_blockWrittenAt (pos := 0) hnb hne (by decide) (Nat.le_refl _) (by simp) hw,
    fun blk hb => ?_⟩
  obtain ⟨blk', hb', hW⟩ := hw blk hb
  refine ⟨blk', hb', fun j hj => ⟨UInt8.ofNat (c.toNat % 256), ?_⟩⟩
  rw [hW.2 j]
  simp [hj]

end Zlib.Proof
