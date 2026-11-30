import Zlib.Proof.Gzread.Rd.Loop.Loop28

/-! # `gz_read` loop exit: the function post `FrozenGzReadPostCoh` from the exit facts (`GzrdReadRetObl`)
(`Zlib.Proof.GzreadRdLoop29`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_read_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : GzrdReadRetObl prog gEnv m0 os0 := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E gwX gotX lenX boffX mX osX HF
  obtain ⟨hpre, hst, hne, hslot, I⟩ := E
  obtain ⟨_, F1, T1, B1, B2⟩ := I
  obtain ⟨_, F2, b1, b2, ht, hsum, _, hrd, hpres, hd, hslotX, -, hSHX⟩ := HF
  obtain ⟨gwP, bufP, lenP, hargsP, hstP, _, hdj⟩ := hpre
  have eP := hargsP
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at eP
  obtain ⟨eP1, eP2, -⟩ := eP
  have eu := GzStateInvBase.gzr_witness_unique hst.2.1 hstP.2.1 eP1 hst.2.2.1
  subst eu
  subst eP2
  refine ⟨?coh, fun gz b l ha _ => ?sh⟩
  case sh =>
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
    obtain ⟨rfl, -⟩ := ha
    have hgX : gwX.gzBid = gw.gzBid := F2.1.2.2.1.trans F1.1.2.2.1
    obtain ⟨gblk, hgb, _⟩ := hst.2.1.2.1
    have hnb : gw.gzBid ∉ [bid] := hslot.not_mem_of_some hgb
    rw [hgX] at hSHX
    exact hSHX.congr (freeStack_blocks_not_mem _ _ hnb)
  intro gw' bufX lenX' hX hsX
  have e1 := hX
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at e1
  obtain ⟨e1a, e1b, e1c⟩ := e1
  subst e1b
  cases e1c
  have e := GzStateInvBase.gzr_witness_unique hst.2.1 hsX.2.1 e1a hst.2.2.1
  subst e
  obtain ⟨sblk, hsb, _, hsk, _⟩ := hslotX
  have hstk : ∀ x ∈ [bid], ∃ b0, mX.blocks x = some b0 ∧ b0.kind = .stack := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact ⟨sblk, hsb, hsk⟩
  rw [gzAv_freeStack_single hsb hsk]
  have hownA : ∀ b ∈ gw.ownedList, (mA.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hst.2.1.owned_heap b hb
    rw [hslot.agree b (hslot.not_mem_of_some h1), h1]; rfl
  have hbbne : bb ≠ bid := fun h => hd (Or.inr (Or.inr (Or.inr h)))
  have hbbnm : bb ∉ [bid] := by simpa using hbbne
  have FT := gzrd_frozenStep_mono (Y := fun b => b = bb ∨ b = bid) (fun b h => h.elim False.elim id)
    (gzrd_frozenStep_trans hownA F1 F2)
  have FD := gzrd_frozenStep_dropX (gzrd_frozenStep_dropW hslot hstk hst.1 FT)
    (hslot.abs_clean bid (List.mem_singleton.mpr rfl)) (dropBlks_blocks_mem _ _ (List.mem_singleton.mpr rfl))
  have hlen : len.toNat > 0 := Nat.pos_of_ne_zero (fun h0 => hne (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)))
  have hbbeq : (dropBlks mX [bid]).blocks bb = mX.blocks bb := dropBlks_blocks_not_mem _ _ hbbnm
  refine ⟨gotX, gwX, rfl, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hsum),
    fun hi => gzrd_drop_gzStateInvBase hstk (ht (T1 (hslot.mono_gzStateInv hi))),
    hrd.imp id (Readable.congr_block hbbeq), fun bb' boff' hbp => ?_, fun rb h => ?_, fun h => b2 (B2.1 h),
    gzrd_frozenStep_mono (fun b hb => ⟨hlen, by rw [hb]; rfl⟩) FD⟩
  · simp only [Val.ptr.injEq] at hbp
    obtain ⟨rfl, rfl⟩ := hbp
    have P0 : PreservesOutsideRange m mA bb boff len.toNat :=
      PreservesOutsideRange.congr_block rfl (hslot.agree bb hbbnm) (PreservesOutsideRange.refl m bb boff _)
    have P1 : PreservesOutsideRange mA m2 bb boff len.toNat := gzrd_preserves_of_step F1 hdj (fun h => h)
    have P3 : PreservesOutsideRange mX (dropBlks mX [bid]) bb boff len.toNat :=
      PreservesOutsideRange.congr_block rfl hbbeq (PreservesOutsideRange.refl mX bb boff _)
    exact ((P0.trans P1).trans hpres).trans P3
  · obtain ⟨rb', h1, hle⟩ := B1 rb h
    obtain ⟨rb'', h2, hle'⟩ := b1 rb' h1
    exact ⟨rb'', h2, Nat.le_trans hle' hle⟩

end Zlib.Proof.GzreadRd
