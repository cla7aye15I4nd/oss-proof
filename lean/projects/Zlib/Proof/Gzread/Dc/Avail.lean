import Zlib.Proof.Gzread.Dc.Trans

/-! # `gz_decomp` (1): the loop-head state across `gz_avail` (`Zlib.Proof.GzreadDcAvail`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_pre_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {e : BlockSet}
    (hp : GzReadStepPostCore true prog gEnv m0 os0 m os gw e m' os' gw') : GzReadStepPre prog gEnv m0 os0 m' os' gw' := by
  obtain ⟨L2, _, _, _, inv2, mo2, hf2, _, sv2, _, _, _, _, ms2⟩ := hp
  exact ⟨L2, inv2, mo2, hf2, sv2, ms2⟩

theorem gzd_readable_congr {m1 m2 : Mem} {b : BlockId} {o : Int64} {n : Nat}
    (heq : m2.blocks b = m1.blocks b) (h : Readable m1 (.ptr b o) n) : Readable m2 (.ptr b o) n := by
  obtain ⟨b', off, blk, hp, hb, rest⟩ := h
  cases hp
  exact ⟨b, o, blk, rfl, heq.trans hb, rest⟩

theorem gzd_writable_congr {m1 m2 : Mem} {b : BlockId} {o : Int64} {n : Nat}
    (heq : m2.blocks b = m1.blocks b) (h : Writable m1 (.ptr b o) n) : Writable m2 (.ptr b o) n := by
  obtain ⟨b', off, blk, hp, hb, rest⟩ := h
  cases hp
  exact ⟨b, o, blk, rfl, heq.trans hb, rest⟩

theorem gzd_por_congr {m m1 m2 : Mem} {b : BlockId} {o : Int64} {n : Nat}
    (heq : m2.blocks b = m1.blocks b) (h : PreservesOutsideRange m m1 b o n) : PreservesOutsideRange m m2 b o n := by
  unfold PreservesOutsideRange PreservesBlockMeta at h ⊢
  rw [heq]; exact h

theorem gzd_readNat_congr {tags : TypeEnv} {m1 m2 : Mem} {p : Val} {st fld : String}
    (h : readField? tags m2 p st fld = readField? tags m1 p st fld) :
    readNatField? tags m2 p st fld = readNatField? tags m1 p st fld := by
  unfold readNatField?; rw [h]

theorem gzd_readInt_congr {tags : TypeEnv} {m1 m2 : Mem} {p : Val} {st fld : String}
    (h : readField? tags m2 p st fld = readField? tags m1 p st fld) :
    readIntField? tags m2 p st fld = readIntField? tags m1 p st fld := by
  unfold readIntField?; rw [h]

theorem gzd_msg_ne_out {gw : GzWitness} {x : BlockId} (hnd : gw.ownedList.Nodup) (hm : gw.msg? = some x)
    (ho : gw.out? = some x) : False := by
  unfold GzWitness.ownedList at hnd
  rw [hm, ho] at hnd
  simp only [Option.toList_some] at hnd
  have h2 := (List.nodup_cons.mp hnd).2
  have h3 := (List.nodup_append.mp h2).1
  have h4 := List.nodup_append.mp h3
  exact h4.2.2 x (by simp) x (by simp) rfl

/-- A block that exists, is not owned before, not the errno or strerror buffer, is not owned / strerror after a
`GZ_READ` step and is unchanged by it. -/
theorem gzd_step_keeps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cX : Bool}
    {m1 m2 : Mem} {os1 os2 : OSState} {gw1 gw2 : GzWitness} {e : BlockSet} {ob : BlockId} {blk : Block}
    (P : GzReadStepPostCore cX prog gEnv m0 os0 m1 os1 gw1 e m2 os2 gw2) (hb : m1.blocks ob = some blk)
    (hno : ob ∉ gw1.ownedList) (he : ¬ e ob) (herr : ob ≠ os1.errnoBlk) (hstr : os1.strerrorBlk ≠ some ob) :
    ob ∉ gw2.ownedList ∧ os2.strerrorBlk ≠ some ob ∧ m2.blocks ob = m1.blocks ob := by
  obtain ⟨_, _, _, _, _, _, _, new2, _, str2, fp, _, _, _⟩ := P
  have n2 : ob ∉ gw2.ownedList := fun h => by
    have := new2 ob h hno; rw [hb] at this; cases this
  have s2 : os2.strerrorBlk ≠ some ob := fun h => by
    rcases str2 ob h with h' | h'
    · exact hstr h'
    · rw [hb] at h'; cases h'
  refine ⟨n2, s2, fp.1 ob (by rw [hb]; rfl) ?_⟩
  rintro (h | h | h | h | h | h)
  · exact hno h
  · exact n2 h
  · exact he h
  · exact herr h
  · exact hstr h
  · exact s2 h


theorem gzd_not_owned {gw : GzWitness} {ob : BlockId} {os : OSState}
    (hdj : ¬ (ob = gw.gzBid ∨ ob = gw.pathBid ∨ gw.msg? = some ob ∨ ob = os.errnoBlk ∨
      os.strerrorBlk = some ob ∨ gw.in? = some ob ∨ ob ∈ GzWitness.streamOwnedList gw.stream?))
    (hout : gw.out? ≠ some ob) : ob ∉ gw.ownedList := by
  intro h
  simp only [GzWitness.ownedList, List.mem_cons, List.mem_append, Option.mem_toList] at h
  simp only [not_or] at hdj
  obtain ⟨d1, d2, d3, _, _, d6, d7⟩ := hdj
  simp [d1, d2, d3, d6, d7, hout] at h

/-- The loop-head state after a successful `gz_avail` that refilled the input. -/
theorem gzd_state_avail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {aout : Nat} {r : BitVec 32} {gw2 : GzWitness}
    {m2 : Mem} {os2 : OSState} {a2 : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    (hS : GzdState prog gEnv m0 os0 m os gw had ob ooff m1 os1 gw1 aout)
    (W : GzrAvailPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2)
    (hr0 : r.toInt = 0)
    (ha1 : readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (ha2 : readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a2) (ha2p : 0 < a2) :
    GzdState prog gEnv m0 os0 m os gw had ob ooff m2 os2 gw2 aout := by
  obtain ⟨S1, F1, hao, hao0, hle, hno, hrd, hwr, hpor, hdj, hsz, hhow, hhave, hpos, hskip, hout, hin, hb1, hb2,
    _⟩ := hS
  obtain ⟨_, win, wout, wstrm, wob, wf1, wf2, wf3, _, wr0, wbud1, wbud2, _⟩ := W
  have Fc := F.1
  obtain ⟨_, err2, gz2, pa2, inv2, _, _, _, _, str2, _, _, _, _⟩ := id Fc
  have hg1 : gw1.gzBid = gw.gzBid := F1.1.2.2.1
  have hg2 : gw2.gzBid = gw.gzBid := gz2.trans hg1
  rw [hg1] at wf1 wf2 wf3 wr0
  rw [hg2] at wf1 wf2 wf3 wr0
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hE.1.2.1.owned_heap b hb; rw [h1]; rfl
  obtain ⟨_, _, blk, hpeq, hblk, _⟩ := id hwr
  simp only [gzdOutPtr, Val.ptr.injEq] at hpeq
  obtain ⟨rfl, _⟩ := hpeq
  -- the output block is unchanged by `gz_avail`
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
  refine ⟨gzd_pre_of_post Fc, gzd_stepPost_mono (fun b h => by rcases h with h | h; exact h; exact h.elim)
      (gzd_stepPost_trans hown F1 F),
    (gzd_readNat_congr (wf3 "avail_out" (by decide))).trans hao, hao0, hle,
    (wf3 "next_out" (by decide)).trans hno,
    ?_, gzd_writable_congr hk hwr, gzd_por_congr hk hpor, ?_,
    (gzd_readNat_congr (wf1 "size" mem1)).trans hsz,
    (gzd_readInt_congr (wf1 "how" (by decide))).trans hhow,
    (gzd_readNat_congr (wf2 "have" (by decide))).trans hhave,
    (gzd_readInt_congr (wf2 "pos" (by decide))).trans hpos,
    (gzd_readInt_congr (wf1 "skip" (by decide))).trans hskip,
    wout.trans hout, win.trans hin, fun rb hb => ?_, fun hb => wbud2 (hb2 hb), fun rb a0 a h0 h2 _ _ => ?_⟩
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
  · exfalso
    obtain ⟨rb1, e1, l1⟩ := hb1 rb h0
    obtain ⟨_, _, c3, _⟩ := wr0 hr0 0 a2 ha1 ha2
    obtain ⟨rb', e', l'⟩ := c3 ha2p rb1 e1
    rw [h2] at e'; cases e'
    omega

end Zlib.Proof.GzreadDc
