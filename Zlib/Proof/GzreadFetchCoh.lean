import Zlib.Proof.GzreadLookCoh

/-! # `gz_fetch`: witness-coherent callee posts, the loop invariant, and its transfer through a
`gz_look` call (`Zlib.Proof.GzreadFetchCoh`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The empty `GZ_READ` step (reflexivity). -/
theorem gzr_frozenStepPost_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw) :
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m os gw := by
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, hms⟩ := hstep
  refine ⟨⟨hlib, rfl, rfl, rfl, hinv, hmode, hfresh, fun b hb hn => absurd hb hn, hsv, fun b hb => Or.inl hb,
    ⟨fun _ _ _ => rfl, fun b blk h1 h2 _ => by rw [h1] at h2; cases h2⟩, StackPostPreserved.refl m _,
    fun b blk hb _ => Or.inl (by rw [hb]; rfl), hms⟩, [], fun _ => False, ?_, fun b hb => ?_⟩
  · exact gzAv_osEff_congr (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩)
      (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩) (OSLocalEffect.refl m os)
  · rcases hb with ⟨r, hr, _⟩ | hb
    · cases hr
    · exact hb.elim

/-- Witness-coherent `gz_decomp` post: the frozen post's step for the precondition's witness. -/
def FrozenGzDecompPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzDecompPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gw, args = [.ptr gw.gzBid 0] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ gw' nextOut, readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some nextOut ∧
      FrozenGzReadStepPostCore false prog gEnv m0 os0 m os gw (fun b => PtrBlock nextOut = some b) m' os' gw'

theorem frozenGzDecompPost_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzDecompPre prog gEnv m0 os0 m os args) (h : FrozenGzDecompPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzDecompPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, _, _, _, hargs, hstep, _⟩ := hp
  obtain ⟨gw', nextOut, hno, hst⟩ := h.2 gw hargs hstep
  exact ⟨h.1, gw, gw', nextOut, hargs, hno, hst⟩

/-- Witness-coherent `gz_fetch` post. -/
def FrozenGzFetchPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzFetchPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gw, args = [.ptr gw.gzBid 0] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ gw', FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

theorem frozenGzFetchPost_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzFetchPre prog gEnv m0 os0 m os args) (h : FrozenGzFetchPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzFetchPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, hargs, hstep, _⟩ := hp
  obtain ⟨gw', hst⟩ := h.2 gw hargs hstep
  exact ⟨h.1, gw, gw', hargs, hst⟩

/-- `gz_fetch` loop invariant relative to the entry `(m, os, gw)`: the current state satisfies the
step precondition for `gw1`, the composed step from the entry, and `pos`/`skip`/budget bookkeeping. -/
def GzrFetchInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 ∧
  FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m1 os1 gw1 ∧
  readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" =
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
  readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" =
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
  (∀ rb, os.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os.readBudget.isSome = true → os1.readBudget.isSome = true)

theorem gzr_fetchInv_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw) :
    GzrFetchInv prog gEnv m0 os0 m os gw m os gw :=
  ⟨hstep, gzr_frozenStepPost_refl hstep, rfl, rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id⟩

/-- One `gz_look` call inside the `gz_fetch` loop, against the coherent post: the invariant is
re-established for the callee's post witness (given the step precondition there). -/
theorem gzr_fetchInv_look {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    {rv : Val} {m2 : Mem} {os2 : OSState}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrFetchInv prog gEnv m0 os0 m os gw m1 os1 gw1)
    (H : FrozenGzLookPostCoh prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 0] rv m2 os2)
    (hstep2 : ∀ r gw2, GzLookPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2 →
      GzReadStepPre prog gEnv m0 os0 m2 os2 gw2) :
    ∃ r gw2, rv = .int .i32 r ∧ GzLookPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2 ∧
      GzrFetchInv prog gEnv m0 os0 m os gw m2 os2 gw2 := by
  obtain ⟨S1, F1, p1, s1, b1, b2⟩ := I
  obtain ⟨r, gw2, hrv, W⟩ := H gw1 rfl S1
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hstep0.2.1.owned_heap b hb; rw [h1]; rfl
  obtain ⟨_, _, w3, w4, _, _, w7, w8, w9, _⟩ := id W
  refine ⟨r, gw2, hrv, W, hstep2 r gw2 W, frozenGzReadStepPost_trans hown F1 w9, w3.trans p1, w4.trans s1,
    fun rb hb => ?_, fun hb => w8 (b2 hb)⟩
  obtain ⟨rb1, h1, h2⟩ := b1 rb hb
  obtain ⟨rb2, h3, h4⟩ := w7 rb1 h1
  exact ⟨rb2, h3, Nat.le_trans h4 h2⟩

/-- One `gz_decomp` call inside the `gz_fetch` loop, against the coherent post. `U` is the remaining
narrowed step: dropping the `next_out` extra block (it is `state->out`) and upgrading `checkReadX`
(from the `x.have`/`next` facts of `GzDecompPost`), plus the step precondition after the call. -/
theorem gzr_fetchInv_decomp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    {rv : Val} {m2 : Mem} {os2 : OSState}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrFetchInv prog gEnv m0 os0 m os gw m1 os1 gw1)
    (H : FrozenGzDecompPostCoh prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 0] rv m2 os2)
    (U : ∀ gw2 nextOut, FrozenGzReadStepPostCore false prog gEnv m0 os0 m1 os1 gw1
        (fun b => PtrBlock nextOut = some b) m2 os2 gw2 →
      FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2 ∧
      GzReadStepPre prog gEnv m0 os0 m2 os2 gw2) :
    ∃ gw2, GzrFetchInv prog gEnv m0 os0 m os gw m2 os2 gw2 := by
  obtain ⟨S1, F1, p1, s1, b1, b2⟩ := I
  obtain ⟨gw2, nextOut, _, hC⟩ := H.2 gw1 rfl S1
  obtain ⟨F2, S2⟩ := U gw2 nextOut hC
  obtain ⟨gwA, r, gwB, _, _, _, _, hargs, _, _, _, _, _, _, _, _, _, _, _, hpos, hskip, _, _, _, _, hb1, hb2,
    hcore⟩ := H.1
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  have hA : gwA.gzBid = gw1.gzBid := hargs.symm
  have hB : gwB.gzBid = gw1.gzBid := hcore.2.2.1.trans hA
  have h2 : gw2.gzBid = gw1.gzBid := hC.1.2.2.1
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hstep0.2.1.owned_heap b hb; rw [h1]; rfl
  rw [hB, ← h2] at hpos hskip
  rw [hA, ← h2] at hpos hskip
  refine ⟨gw2, S2, frozenGzReadStepPost_trans hown F1 F2, ?_, ?_, fun rb hb => ?_, fun hb => hb2 (b2 hb)⟩
  · rw [hpos, h2]; exact p1
  · rw [hskip, h2]; exact s1
  · obtain ⟨rb1, e1, e2⟩ := b1 rb hb
    obtain ⟨rb2, e3, e4⟩ := hb1 rb1 e1
    exact ⟨rb2, e3, Nat.le_trans e4 e2⟩

/-- Dropping an extra modified set whose blocks are owned (before or after) and not stack blocks. -/
theorem gzr_frozenStep_shrinkExtra {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m'' : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet}
    (hext : ∀ b, extra b → (b ∈ gw.ownedList ∨ b ∈ gw'.ownedList) ∧ ∀ blk, m.blocks b = some blk → blk.kind ≠ .stack)
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m'' os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw (fun _ => False) m'' os' gw' := by
  obtain ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := hp
  refine ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, ?_, ?_, hnhl, hsafe⟩, mr, mb, heff, ?_⟩
  · refine ⟨fun b hs hna => hfp.1 b hs (fun hS' => hna ?_), fun b blk hn hs hna => hfp.2 b blk hn hs (fun hS' => hna ?_)⟩
    · rcases hS' with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases (hext b h).1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hS' with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases (hext b h).1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  · exact ⟨hspp.1, fun b blk hb hk => ⟨fun _ => (hspp.2 b blk hb hk).1 (fun he => (hext b he).2 blk hb hk),
      (hspp.2 b blk hb hk).2⟩⟩
  · intro b hb
    rcases hmod b hb with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases (hext b h).1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

end Zlib.Proof.Gzread
