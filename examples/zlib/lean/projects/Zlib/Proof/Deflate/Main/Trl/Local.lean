import Zlib.Proof.Deflate.Main.Trl.Ctx
import Zlib.Proof.Deflate.Main.Trl.Inv

/-!
# `deflate()` — `DMLocal` from the concrete local steps (`Zlib.Proof.DeflateMainTrlLocal`)

`dmt_local_psm` (a `putShortMSB` call), `dmt_local_bytes` (a run of `put_byte`s, `DMTrlGzOut` / `DMGzBytesOut`
shape), `dmt_local_mut` (a field write `MemMutRange` on the state block), `dmt_local_trans`, `dmt_local_refl`.
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dmt_local_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mA os) (hinv : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hsl : DeflateRestSlack prog.tags mA dw) : DMLocal prog gEnv m0 os0 mA mA os sb soff dw :=
  ⟨hlib, hinv, hsl, rfl, fun w hw hw0 => ⟨w, hw, hw0⟩,
    (LocalEffect.refl mA os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
      (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h.elim) (fun _ h => h),
    StackPostPreserved.refl mA _⟩

theorem dmt_local_trans {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB mC : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (h1 : DMLocal prog gEnv m0 os0 mA mB os sb soff dw) (h2 : DMLocal prog gEnv m0 os0 mB mC os sb soff dw) :
    DMLocal prog gEnv m0 os0 mA mC os sb soff dw := by
  refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, fun w hw hw0 => ?_,
    LocalEffect.trans_noAlloc h1.2.2.2.2.2.1 h2.2.2.2.2.2.1 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) (fun _ h => h),
    stackPost_trans_bl h1.2.2.2.2.2.2 h2.2.2.2.2.2.2 (fun _ h => h) (fun _ h => h)⟩
  obtain ⟨w1, hw1, hw10⟩ := h1.2.2.2.2.1 w hw hw0
  exact h2.2.2.2.2.1 w1 hw1 hw10

theorem dmt_local_psm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {v : BitVec IntKind.u32.bits}
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw) (hslA : DeflateRestSlack prog.tags mA dw)
    (hpo : FrozenPutShortMSBPost prog gEnv m0 os0 mA os [.ptr dw.stBid 0, .int .u32 v] .void mB os) :
    DMLocal prog gEnv m0 os0 mA mB os sb soff dw ∧
    (∀ fld, fld ≠ "pending" → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld) := by
  obtain ⟨⟨_, _, hlibB, sP, bval, strmP, dw', pend, hargs, hsp, hinvA', hinvB, _, _, hT, hfp, hspp, _⟩, dwL, _,
    hleL⟩ := hpo
  subst hsp
  injection hargs with e1 _
  injection e1 with e2 _
  have hs1 := dm_inv_strm hinvA
  have hs2 := dm_inv_strm hinvA'
  rw [← e2] at hs2
  rw [hs1] at hs2; injection hs2 with e5; subst e5
  have e6 := deflateStateInv_unique_de hinvA hinvA'; subst e6
  have hT' : ∀ fld, fld ≠ "pending" → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld := hT
  refine ⟨⟨hlibB, hinvB, dm_slack_of_ne "pending" hT' (by simp [restSlackFields]) hslA,
    hT' "gzhead" (by decide), fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hT' "wrap" (by decide)]; exact hw,
    hw0⟩, localEffect_tighten_gen hleL hfp, hspp⟩, hT'⟩

theorem dmt_local_bytes {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hslA : DeflateRestSlack prog.tags mA dw)
    (hlib : LibGlobalsOk prog gEnv m0 os0 mB os) (hinvB : DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw)
    (hT : ∀ fld, fld ≠ "pending" → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld)
    (hle : LocalEffect mA mB os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False))
    (hspp : StackPostPreserved mA mB (fun _ => False)) :
    DMLocal prog gEnv m0 os0 mA mB os sb soff dw :=
  ⟨hlib, hinvB, dm_slack_of_ne "pending" hT (by simp [restSlackFields]) hslA, hT "gzhead" (by decide),
    fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hT "wrap" (by decide)]; exact hw, hw0⟩, hle, hspp⟩

theorem dmt_local_mut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {lo hi : Nat} (fx : String)
    (hlibA : LibGlobalsOk prog gEnv m0 os0 mA os) (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hslA : DeflateRestSlack prog.tags mA dw) (hfresh : (m0.blocks dw.stBid).isNone = true)
    (hmut : MemMutRange mA mB dw.stBid lo hi) (hinvB : DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw)
    (hT : ∀ fld, fld ≠ fx → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld)
    (hfx : fx ∉ restSlackFields) (hgz : "gzhead" ≠ fx)
    (hwr : ∀ w, readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "wrap" = some w → w ≠ 0 →
      ∃ w', readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "wrap" = some w' ∧ w' ≠ 0) :
    DMLocal prog gEnv m0 os0 mA mB os sb soff dw := by
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, hstk, _⟩ := hinvA.owned_heap dw.stBid hstO
  have hle0 := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstb])
  have hlibB := LocalEffect.to_libGlobalsOk hlibA hle0 (fun b hb _ => ⟨fun ht => (by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp hfresh] at hb; simp at hb), id, id⟩)
  have hfp : FramePreserved mA mB (fun b => b = dw.stBid ∨ b = dw.pbufBid) :=
    ⟨fun b _ hna => hmut.2.1 b (fun e => hna (Or.inl e)),
     fun b blk hn hs hna => by rw [hmut.2.1 b (fun e => hna (Or.inl e)), hn] at hs; cases hs⟩
  refine ⟨hlibB, hinvB, dm_slack_of_ne fx hT hfx hslA, hT "gzhead" hgz, hwr, localEffect_tighten_gen hle0 hfp,
    ⟨hmut.1, fun b blk hb hk => ?_⟩⟩
  have hbne : b ≠ dw.stBid := fun e => by subst e; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  exact ⟨fun _ => (hmut.2.1 b hbne).trans hb, blk, (hmut.2.1 b hbne).trans hb, hk⟩

/-- Reads and slack at a boundary memory, from `DMMid`. -/
theorem dmt_mid_reads0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hmid1 : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) mm os)
    (hinvm1 : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw) :
    ∃ nO aO aI aO3, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3 ∧ aO ≤ aO3 ∧
      DeflateRestSlack prog.tags mm dw ∧
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" := by
  obtain ⟨⟨⟨_, _, sp, fl, r0, hargs, _, hor⟩, _⟩, _, hinvm, _⟩ : _ ∧ True ∧ _ ∧ True := ⟨hmid1, trivial, hinvm1, trivial⟩
  cases hargs
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', nI, nI1, nO, nO1, aI, aI1, aO, aO1, wrap0, hd0, e, _, hinvB,
    _, _, hgz, hgz1, _, _, _, _, s_ao, _, s_ai1, s_no1, s_ao1, _, haO1, _, _, _, _, _, _, _, _, _, _, _, _, _, hsl⟩
  · cases hbad
  cases e
  have e2 := deflateStateInv_unique_de hinvm hinvB; subst e2
  exact ⟨nO1, aO1, aI1, aO, s_no1, s_ao1, s_ai1, s_ao, haO1, hsl, hgz.trans hgz1.symm⟩

theorem dmt_mid_reads {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hmid : DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf) :
    ∃ nO aO aI aO3, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3 ∧ aO ≤ aO3 ∧
      DeflateRestSlack prog.tags mm dw ∧
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" :=
  dmt_mid_reads0 hmid.1 hmid.2.2.1

theorem dmt_mid_readsL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hmid : DMMidL prog gEnv m0 os0 m3 mm os sb soff flush dw lf) :
    ∃ nO aO aI aO3, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3 ∧ aO ≤ aO3 ∧
      DeflateRestSlack prog.tags mm dw ∧
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" :=
  dmt_mid_reads0 hmid.1 hmid.2.2.1

end Zlib.Proof.DeflateMainTrl
