import Zlib.Proof.Gzread.Dc.TailZ
import Zlib.Proof.Gzread.Dc.OblA

/-! # `gz_decomp` (4): exit states after `gz_avail` (`Zlib.Proof.GzreadDcExit1`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- The exit state after any `gz_avail` return (and `how` is still `GZIP`). -/
theorem gzd_exitSt_avail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {aout : Nat} {r : BitVec 32} {gw2 : GzWitness}
    {m2 : Mem} {os2 : OSState}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    (hS : GzdState prog gEnv m0 os0 m os gw had ob ooff m1 os1 gw1 aout)
    (W : GzrAvailPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2) :
    GzdExitSt prog gEnv m0 os0 m os gw had ob ooff m2 os2 gw2 aout ∧
      readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "how" = some 2 := by
  obtain ⟨S1, F1, hao, _, hle, hno, hrd, hwr, hpor, hdj, hsz, hhow, hhave, hpos, hskip, hout, hin, hb1, hb2,
    _⟩ := hS
  obtain ⟨_, win, wout, wstrm, wob, wf1, wf2, wf3, _, _, wbud1, wbud2, _⟩ := W
  have Fc := F.1
  obtain ⟨_, err2, gz2, pa2, inv2, _, _, _, _, str2, _, _, _, _⟩ := id Fc
  have hg1 : gw1.gzBid = gw.gzBid := F1.1.2.2.1
  rw [hg1] at wf1 wf2 wf3
  rw [gz2.trans hg1] at wf1 wf2 wf3
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hE.1.2.1.owned_heap b hb; rw [h1]; rfl
  obtain ⟨_, _, blk, hpeq, hblk, _⟩ := id hwr
  simp only [gzdOutPtr, Val.ptr.injEq] at hpeq
  obtain ⟨rfl, _⟩ := hpeq
  have hkeep : m2.blocks ob = m1.blocks ob ∧ gw2.msg? ≠ some ob ∧ os2.strerrorBlk ≠ some ob := by
    by_cases hob : gw1.out? = some ob
    · refine ⟨wob ob hob, fun hm => gzd_msg_ne_out inv2.1 hm (by rw [wout]; exact hob), fun hs => ?_⟩
      rcases str2 ob hs with h | h
      · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · rw [hblk] at h; cases h
    · obtain ⟨n2, s2, e2⟩ := gzd_step_keeps Fc hblk (gzd_not_owned hdj hob) (fun h => h)
        (fun h => hdj (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun h => hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      exact ⟨e2, fun hm => n2 (by simp [GzWitness.ownedList, hm]), s2⟩
  obtain ⟨hk, hkm, hks⟩ := hkeep
  have mem1 : "size" ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) := by decide
  refine ⟨⟨gzd_pre_of_post Fc, gzd_stepPost_mono (fun b h => by rcases h with h | h; exact h; exact h.elim)
      (gzd_stepPost_trans hown F1 F),
    (gzd_readNat_congr (wf3 "avail_out" (by decide))).trans hao, hle,
    (wf3 "next_out" (by decide)).trans hno, ?_, gzd_por_congr hk hpor, ?_,
    (gzd_readNat_congr (wf1 "size" mem1)).trans hsz,
    (gzd_readNat_congr (wf2 "have" (by decide))).trans hhave,
    (gzd_readInt_congr (wf2 "pos" (by decide))).trans hpos,
    (gzd_readInt_congr (wf1 "skip" (by decide))).trans hskip,
    wout.trans hout, win.trans hin, fun rb hb => ?_, fun hb => wbud2 (hb2 hb)⟩,
    (gzd_readInt_congr (wf1 "how" (by decide))).trans hhow⟩
  · rcases hrd with h | h
    · exact Or.inl h
    · exact Or.inr (gzd_readable_congr hk h)
  · rintro (h | h | h | h | h | h | h)
    · exact hdj (Or.inl (h.trans gz2))
    · exact hdj (Or.inr (Or.inl (h.trans pa2)))
    · exact hkm h
    · exact hdj (Or.inr (Or.inr (Or.inr (Or.inl (h.trans err2)))))
    · exact hks h
    · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (win ▸ h)))))))
    · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (wstrm ▸ h)))))))
  · obtain ⟨rb1, e1, l1⟩ := hb1 rb hb
    obtain ⟨rb2, e2, l2⟩ := wbud1 rb1 e1
    exact ⟨rb2, e2, Nat.le_trans l2 l1⟩

/-- `hErrRange`: `state->err` of a live `GZ_READ` handle is one of `Z_OK`, `Z_ERRNO`, `Z_STREAM_ERROR`,
`Z_DATA_ERROR`, `Z_MEM_ERROR`, `Z_BUF_ERROR` (D3; to become a clause of `GzStateInv`). -/
def GzdErrRange (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness) e, GzReadStepPre prog gEnv m0 os0 m os gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "err" = some e → -5 ≤ e ∧ e ≤ 0

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

theorem gzd_exit_fail (hErr : GzdErrRange prog gEnv m0 os0) {strict : Bool}
    {m : Mem} {os : OSState} {gwE : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64} {n : Nat}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {aout : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gwE had ob ooff)
    (hS : GzdState prog gEnv m0 os0 m os gwE had ob ooff m1 os1 gw1 aout)
    {r : BitVec 32} {gw2 : GzWitness} {m2 : Mem} {os2 : OSState}
    (W : GzrAvailPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2) (hr : r.toInt = -1)
    {e : Int} (he : readIntField? prog.tags m2 (.ptr gwE.gzBid 0) "gz_state" "err" = some e) :
    GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
      ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 (BitVec.ofInt 32 e)) m2 os2) := by
  obtain ⟨hX, hhow⟩ := gzd_exitSt_avail hE hS W F
  have hg2 : gw2.gzBid = gwE.gzBid := hX.2.1.1.2.2.1
  have hS2 := hX.1
  have herr := hErr m2 os2 gw2 e hS2 (by rw [hg2]; exact he)
  obtain ⟨e', he', hne'⟩ := W.2.2.2.2.2.2.2.2.1 hr
  rw [F.1.2.2.1, hS.2.1.1.2.2.1, he] at he'; cases he'
  have hti : (BitVec.ofInt 32 e).toInt = e := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine gzd_tail_of _ h (gzd_tailObl_exit h userExt A Inf hE hX ⟨2, hhow, Or.inr rfl⟩ (fun h0 => ?_) (fun h1 => ?_))
  · rw [hti] at h0; exact absurd h0 hne'
  · rw [hti] at h1; omega

theorem gzd_exit_eofAgain {strict : Bool}
    {m : Mem} {os : OSState} {gwE : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64} {n : Nat}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {aout : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gwE had ob ooff)
    (hS : GzdState prog gEnv m0 os0 m os gwE had ob ooff m1 os1 gw1 aout)
    {r : BitVec 32} {gw2 : GzWitness} {m2 : Mem} {os2 : OSState}
    (W : GzrAvailPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2) (hr : r.toInt ≠ -1)
    (ha : readNatField? prog.tags m2 (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some 0) :
    GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
      ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 0) m2 os2) := by
  obtain ⟨hX, hhow⟩ := gzd_exitSt_avail hE hS W F
  have hg1 : gw1.gzBid = gwE.gzBid := hS.2.1.1.2.2.1
  have hg2 : gw2.gzBid = gwE.gzBid := hX.2.1.1.2.2.1
  have hr0 : r.toInt = 0 := by rcases W.1 with e | e; exact e; exact absurd e hr
  obtain ⟨sz, hsz0, _⟩ := hE.2.1
  have hsz1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz := by
    rw [hg1, hS.2.2.2.2.2.2.2.2.2.2.1]; exact hsz0
  obtain ⟨a0, _, _, _, _, ha0, _⟩ := gzd_readsB h hS.1 hsz1 (by omega)
  obtain ⟨c1, _⟩ := W.2.2.2.2.2.2.2.2.2.1 hr0 a0 0 ha0 (by rw [hg2]; exact ha)
  obtain ⟨eof', he1, he2⟩ := c1 rfl
  rw [hg2] at he1
  refine gzd_tail_of _ h (gzd_tailObl_exit h userExt A Inf hE hX ⟨2, hhow, Or.inr rfl⟩
    (fun _ _ => Or.inl ⟨⟨eof', he1, he2⟩, ha⟩) (fun h1 => absurd h1 (by decide)))

end

end Zlib.Proof.GzreadDc
