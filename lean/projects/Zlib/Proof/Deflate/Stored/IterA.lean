import Zlib.Proof.Deflate.Fill.WindowReadMid

/-!
# `deflate_stored`: footprint algebra for one loop iteration (`Zlib.Proof.DeflateStoredIterA`)

Every step of the loop body is put into the canonical effect form
`LocalEffect m m' os os [(sb, soff, soff + 112)] S ∅ ∅` (the stream struct bytes plus whole blocks in `S`),
which composes with `fw_eff_trans2`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Canonical per-step effect. -/
abbrev DsCanon (m m' : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (S : BlockId → Prop) : Prop :=
  LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] S (fun _ => False) (fun _ => False)

theorem ds_por_of_eq {m m' : Mem} {b : BlockId} {off : Int64} {len : Nat} (h : m'.blocks b = m.blocks b) :
    PreservesOutsideRange m m' b off len :=
  ⟨fun blk hb => ⟨blk, h.trans hb, rfl, rfl, rfl, rfl, rfl⟩, fun blk hb => ⟨blk, h.trans hb, fun _ _ => rfl⟩⟩

/-- Any local effect plus a frame outside `sb ∪ S` and the stream-range preservation gives the canonical form. -/
theorem ds_canon {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {sb : BlockId} {soff : Int64} {S : BlockId → Prop}
    (hle : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hfr : ∀ x, (m.blocks x).isSome = true → x ≠ sb → ¬ S x → m'.blocks x = m.blocks x)
    (hpor : PreservesOutsideRange m m' sb soff 112) : DsCanon m m' os sb soff S := by
  rcases hle with ⟨hn, hos, hp, hm, hfrd, hal⟩
  refine ⟨hn, hos, ?_, ?_, hfrd, hal⟩
  · intro b hs hnt hnS _
    have hb : b ≠ sb := fun e => hnt ⟨_, List.mem_singleton_self _, e.symm⟩
    exact hfr b hs hb hnS
  · intro b blk hb ht _
    by_cases hbs : b = sb
    · subst hbs
      obtain ⟨blk', hb', e1, e2, e3, e4, e5⟩ := hpor.1 blk hb
      obtain ⟨blk'', hb'', hby⟩ := hpor.2 blk hb
      rw [hb'] at hb''; cases hb''
      refine ⟨blk', hb', ⟨e1, e2, e3, e4, e5⟩, fun _ i hi => hby i ?_⟩
      have hn : ¬ (soff.toInt.toNat ≤ i ∧ i < soff.toInt.toNat + 112) :=
        fun hc => hi ⟨_, List.mem_singleton_self _, rfl, hc.1, hc.2⟩
      omega
    · rcases ht with ht | hS
      · exact absurd (fw_touches_single ht) hbs
      · by_cases hmt : TouchesBlock mr b ∨ mb b
        · obtain ⟨blk', h1, h2, _⟩ := hm b blk hb hmt id
          exact ⟨blk', h1, h2, fun hn => absurd hS hn⟩
        · have e := hp b (by rw [hb]; rfl) (fun h => hmt (Or.inl h)) (fun h => hmt (Or.inr h)) id
          exact ⟨blk, e.trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩

/-- Footprint-checked form: a local effect whose footprint is inside `sb ∪ S`. -/
theorem ds_canon_of_sub {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    {sb : BlockId} {soff : Int64} {S : BlockId → Prop}
    (hle : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hsub : ∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ S b)
    (hpor : PreservesOutsideRange m m' sb soff 112) : DsCanon m m' os sb soff S :=
  ds_canon hle (fun x hs h1 h2 => hle.2.2.1 x hs (fun ht => (hsub x (Or.inl ht)).elim h1 h2)
    (fun hm => (hsub x (Or.inr hm)).elim h1 h2) id) hpor

/-- A single `writeVal` into an existing block `b`. -/
theorem ds_eff_writeVal {m m' : Mem} {os : OSState} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    {blk0 : Block} (hb : m.blocks b = some blk0) (hw : Sem.writeVal m b off ty v = some m') :
    LocalEffect m m' os os [] (fun x => x = b) (fun _ => False) (fun _ => False) := by
  refine ⟨Nat.le_of_eq (writeVal_nextBlock hw).symm, rfl, fun x _ _ hx _ => writeVal_blocks_ne hw hx,
    fun x blk hx hmt _ => ?_, fun _ hf => hf.elim, fun x blk h0 h1 => ?_⟩
  · have hxb : x = b := by
      rcases hmt with ⟨r, hr, _⟩ | h
      · simp at hr
      · exact h
    subst hxb
    obtain ⟨bs, _, hb'⟩ := writeVal_blocks_eq hx hw
    exact ⟨_, hb', ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hn => absurd rfl hn⟩
  · exfalso
    by_cases hxb : x = b
    · subst hxb; rw [hb] at h0; cases h0
    · rw [writeVal_blocks_ne hw hxb, h0] at h1; cases h1

/-- Canonical form is closed under composition. -/
theorem ds_canon_trans {m m1 m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {S : BlockId → Prop}
    (h1 : DsCanon m m1 os sb soff S) (h2 : DsCanon m1 m2 os sb soff S) : DsCanon m m2 os sb soff S :=
  fw_eff_trans2 h1 h2

theorem ds_readable_concat {m : Mem} {b : BlockId} {off : Int64} {d1 d2 : Nat}
    (hr1 : Readable m (.ptr b off) d1)
    (hr2 : Readable m (.ptr b (Int64.ofInt (off.toInt + d1))) d2) :
    Readable m (.ptr b off) (d1 + d2) := by
  rcases hr1 with ⟨_, _, blk, hp, hb, hin, hby⟩; cases hp
  rcases hr2 with ⟨_, _, blk2, hp2, hb2, hin2, hby2⟩; cases hp2
  rw [hb] at hb2; cases hb2
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  obtain ⟨h0', hsz'⟩ := inBounds_iff.mp hin2
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff : (Int64.ofInt (off.toInt + d1)).toInt = off.toInt + d1 :=
    int64_ofInt_toInt (by omega) (by omega)
  rw [hoff] at hsz' hby2
  refine ⟨b, off, blk, rfl, hb, inBounds_iff.mpr ⟨h0, by omega⟩, fun i hi => ?_⟩
  by_cases hi1 : i < d1
  · exact hby i hi1
  · obtain ⟨u, hu⟩ := hby2 (i - d1) (by omega)
    exact ⟨u, by rw [show off.toInt.toNat + i = (off.toInt + d1).toNat + (i - d1) by omega]; exact hu⟩

theorem ds_readable_of_pres {m m' : Mem} {b : BlockId} {off off' : Int64} {d len : Nat}
    (hr : Readable m (.ptr b off) d) (hp : PreservesOutsideRange m m' b off' len)
    (hle : off.toInt + d ≤ off'.toInt) : Readable m' (.ptr b off) d := by
  rcases hr with ⟨_, _, blk, hpp, hb, hin, hby⟩; cases hpp
  obtain ⟨blk', hb', hby'⟩ := hp.2 blk hb
  obtain ⟨blk'', hb'', hsz, _⟩ := hp.1 blk hb
  rw [hb'] at hb''; cases hb''
  obtain ⟨h0, _⟩ := inBounds_iff.mp hin
  refine ⟨b, off, blk', rfl, hb', inBounds_iff.mpr ⟨h0, by omega⟩, fun i hi => ?_⟩
  rw [hby' _ (Or.inl (by omega))]; exact hby i hi

theorem ds_pres_widen {m m' : Mem} {b : BlockId} {off off' : Int64} {len len' : Nat}
    (h : PreservesOutsideRange m m' b off len) (h1 : off'.toInt ≤ off.toInt)
    (h2 : off.toInt + len ≤ off'.toInt + len') : PreservesOutsideRange m m' b off' len' := by
  refine ⟨h.1, fun blk hb => ?_⟩
  obtain ⟨blk', hb', hby⟩ := h.2 blk hb
  exact ⟨blk', hb', fun i hi => hby i (by omega)⟩

/-- Output-side relation of the loop state (entry `nOE`/`aOE`, current `nOut`/`aOut`). -/
def DsOutRel (mE m : Mem) (nOE : Val) (aOE : Nat) (nOut : Val) (aOut : Nat) : Prop :=
  aOut ≤ aOE ∧ (aOut = aOE → nOut = nOE ∧
    (0 < aOE → ∀ ob ooff, nOE = .ptr ob ooff → PreservesOutsideRange mE m ob ooff aOE)) ∧
  (aOut < aOE → ∃ ob ooff, nOE = .ptr ob ooff ∧
    nOut = .ptr ob (Int64.ofInt (ooff.toInt + (aOE - aOut))) ∧
    Readable m nOE (aOE - aOut) ∧ PreservesOutsideRange mE m ob ooff aOE)

/-- `k` bytes are written at the current output position. -/
theorem ds_out_write {mE m m' : Mem} {nOE : Val} {aOE aOut k : Nat} {ob : BlockId} {ooff : Int64}
    (hrel : DsOutRel mE m nOE aOE (.ptr ob ooff) aOut) (hk : k ≤ aOut)
    (hwr : Writable m (.ptr ob ooff) aOut)
    (hrd : Readable m' (.ptr ob ooff) k) (hpor : PreservesOutsideRange m m' ob ooff aOut) :
    DsOutRel mE m' nOE aOE (.ptr ob (Int64.ofInt (ooff.toInt + k))) (aOut - k) := by
  obtain ⟨_, _, blkW, hpW, hbW, _, hinW⟩ := hwr
  cases hpW
  obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hinW
  have hlim := blkW.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hok : (Int64.ofInt (ooff.toInt + k)).toInt = ooff.toInt + k := int64_ofInt_toInt (by omega) (by omega)
  rcases Nat.eq_zero_or_pos aOE with hE0 | hEpos
  · have hz : aOut = 0 := by have := hrel.1; omega
    subst hz
    have hk0 : k = 0 := by omega
    subst hk0
    have e1 := (hrel.2.1 (by omega)).1
    refine ⟨by omega, fun _ => ⟨?_, fun hp => absurd hp (by omega)⟩, fun h => absurd h (by omega)⟩
    rw [← e1]; congr 1; apply Int64.toInt_inj.mp; rw [hok]; omega
  -- unify the two cases of `hrel` into one description of the entry offset
  obtain ⟨ooffE, hnOE, hoffE, hrdE, hporE⟩ : ∃ ooffE : Int64, nOE = .ptr ob ooffE ∧
      ooff.toInt = ooffE.toInt + (aOE - aOut) ∧ Readable m (.ptr ob ooffE) (aOE - aOut) ∧
      PreservesOutsideRange mE m ob ooffE aOE := by
    obtain ⟨hle, heq, hlt⟩ := hrel
    rcases Nat.lt_or_ge aOut aOE with h | h
    · obtain ⟨ob', ooffE, e1, e2, hr, hp⟩ := hlt h
      simp only [Val.ptr.injEq] at e2
      obtain ⟨rfl, e2⟩ := e2
      refine ⟨ooffE, e1, ?_, e1 ▸ hr, hp⟩
      have hr' := hr
      rw [e1] at hr'
      rcases hr' with ⟨_, _, blkR, hpR, hbR, hinR, _⟩
      cases hpR
      rw [hbW] at hbR; cases hbR
      obtain ⟨h0R, _⟩ := inBounds_iff.mp hinR
      rw [e2]; exact int64_ofInt_toInt (by omega) (by omega)
    · obtain ⟨e1, hbe⟩ := heq (by omega)
      refine ⟨ooff, e1.symm, by omega, ⟨ob, ooff, blkW, rfl, hbW, inBounds_iff.mpr ⟨hi0, by omega⟩,
        fun i hi => absurd hi (by omega)⟩, hbe hEpos ob ooff e1.symm⟩
  subst hnOE
  have hleO := hrel.1
  have hrdE' := hrdE
  obtain ⟨_, _, blkE, hpE, hbE, hinE, _⟩ := hrdE'
  cases hpE
  rw [hbW] at hbE; cases hbE
  obtain ⟨hE0, hEsz⟩ := inBounds_iff.mp hinE
  refine ⟨by omega, fun h => ⟨?_, fun _ ob' ooff' he => ?_⟩, fun h => ⟨ob, ooffE, rfl, ?_, ?_, ?_⟩⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    congr 1; apply Int64.toInt_inj.mp; rw [hok]; omega
  · simp only [Val.ptr.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hporE.trans (ds_pres_widen hpor (by omega) (by omega))
  · congr 1; apply Int64.toInt_inj.mp; rw [hok, int64_ofInt_toInt (by omega) (by omega)]; omega
  · have h1 := ds_readable_of_pres hrdE hpor (by omega)
    have h2 : Readable m' (.ptr ob (Int64.ofInt (ooffE.toInt + (aOE - aOut : Nat)))) k := by
      rw [show Int64.ofInt (ooffE.toInt + ((aOE - aOut : Nat) : Int)) = ooff from by
        apply Int64.toInt_inj.mp; rw [int64_ofInt_toInt (by omega) (by omega)]; omega]
      exact hrd
    rw [show aOE - (aOut - k) = (aOE - aOut) + k by omega]
    exact ds_readable_concat h1 h2
  · exact hporE.trans (ds_pres_widen hpor (by omega) (by omega))

/-- A step that leaves the output block untouched. -/
theorem ds_out_frame {mE m m' : Mem} {nOE nOut : Val} {aOE aOut : Nat}
    (hrel : DsOutRel mE m nOE aOE nOut aOut)
    (heq : ∀ b, PtrBlock nOE = some b → m'.blocks b = m.blocks b) :
    DsOutRel mE m' nOE aOE nOut aOut := by
  obtain ⟨hle, h1, h2⟩ := hrel
  refine ⟨hle, fun h => ⟨(h1 h).1, fun hp ob ooff he => ((h1 h).2 hp ob ooff he).trans
    (ds_por_of_eq (heq ob (by rw [he]; rfl)))⟩, fun h => ?_⟩
  obtain ⟨ob, ooff, e1, e2, hr, hp⟩ := h2 h
  have hb := heq ob (by rw [e1]; rfl)
  exact ⟨ob, ooff, e1, e2, by rw [e1] at hr ⊢; exact readable_congr_block hb hr,
    hp.trans (ds_por_of_eq hb)⟩

/-- Footprint conjuncts of `StoredLoopState` from the canonical effect. -/
theorem ds_foot {tags : TypeEnv} {gEnv : Env} {mE m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {nOE : Val} {aOut aOE : Nat}
    (hc : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b))
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw)
    (hsoff : 0 ≤ soff.toInt) (hsbo : sb ∉ dw.ownedList) (hsbN : PtrBlock nOE ≠ some sb) (hlt : aOut < aOE) :
    PreservesOutsideRange mE m sb soff 112 ∧
    FramePreserved mE m (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    StackPostPreserved mE m (fun b => b = sb ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    NoHeapLeak mE m (fun _ => False) ∧
    ∃ mr mb, LocalEffect mE m os os mr mb (fun _ => False) (fun _ => False) ∧
      (∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) := by
  refine ⟨LocalEffect.to_preservesOutsideRange hc (fun h => h.elim hsbo hsbN) id (fun i hi => ?_),
    LocalEffect.to_framePreserved hc (fun b _ hna => ⟨fun ht => hna (Or.inl (fw_touches_single ht)),
      fun hS => hna (Or.inr (hS.elim Or.inl (fun h => Or.inr ⟨hlt, h⟩))), id⟩) (fun _ _ _ h => h),
    ⟨hc.1, fun b blk hb hk => ?_⟩, LocalEffect.to_noHeapLeak hc (fun _ h => h), _, _, hc, fun b h => ?_⟩
  · rcases hi with ⟨r, hr, hrb, h1, h2⟩
    simp only [List.mem_singleton] at hr
    subst hr
    simp only at h1 h2
    constructor <;> omega
  · have hnown : b ∉ dw.ownedList := by
      intro hown
      obtain ⟨blk', hb', hk', _⟩ := hinv.owned_heap b hown
      obtain ⟨blk'', hb'', hmeta, _⟩ := hc.2.2.2.1 b blk hb (Or.inr (Or.inl hown)) id
      rw [hb'] at hb''; cases hb''
      rw [hmeta.2.2.2.1, hk] at hk'; cases hk'
    refine ⟨fun hnm => ?_, ?_⟩
    · have hbs : b ≠ sb := fun e => hnm (Or.inl e)
      have hnp : ¬ PtrBlock nOE = some b := fun e => hnm (Or.inr ⟨hlt, e⟩)
      rw [hc.2.2.1 b (by rw [hb]; rfl) (fun ht => hbs (fw_touches_single ht))
        (fun hS => hS.elim hnown hnp) id]; exact hb
    · by_cases ht : TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨
          (b ∈ dw.ownedList ∨ PtrBlock nOE = some b)
      · obtain ⟨blk', hb', hmeta, _⟩ := hc.2.2.2.1 b blk hb ht id
        exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
      · rw [hc.2.2.1 b (by rw [hb]; rfl) (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) id]
        exact ⟨blk, hb, hk⟩
  · rcases h with h | h
    · exact Or.inl (fw_touches_single h)
    · exact h.elim (fun h' => Or.inr (Or.inl h')) (fun h' => Or.inr (Or.inr ⟨hlt, h'⟩))

end Zlib.Proof
