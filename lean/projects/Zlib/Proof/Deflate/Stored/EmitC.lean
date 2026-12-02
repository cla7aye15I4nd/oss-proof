import Zlib.Proof.Deflate.Stored.EmitB

/-!
# `deflate_stored` final block: `DsTailSt` across `flush_pending` (`Zlib.Proof.DeflateStoredEmitC`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The entry input block exists when the entry `avail_in` is positive. -/
theorem ds_pre_inSome {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE : Mem} {os : OSState}
    {dw : DeflateWitness} {flush : BitVec 32} {sb : BlockId} {soff : Int64} {nInE : Val} {aInE : Nat}
    {ib : BlockId} {ioff : Int64}
    (hpreE : DeflateStoredPre2 prog gEnv m0 os0 mE os [.ptr dw.stBid 0, .int .i32 flush])
    (hstrmE : readField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (rniE : readField? prog.tags mE (.ptr sb soff) "z_stream_s" "next_in" = some nInE)
    (raiE : readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_in" = some aInE)
    (hpos : 0 < aInE) (f1 : nInE = .ptr ib ioff) : (mE.blocks ib).isSome = true := by
  obtain ⟨⟨⟨_, sPE, flE, strmPE, sbE, soffE, dwE, nIE, nOE', aIE, aOE', hargsE, hspE, hstrmPE, _, _, _, hinvE, _,
    _, _, _, _, _, _, _, _, _, r_niE, r_aiE, _, _, _, _, _, hin_orE, _, _⟩, _⟩, _⟩ := hpreE
  subst hstrmPE hspE
  have eE : dwE.stBid = dw.stBid := by
    have := (List.cons.inj hargsE).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  have esE := Option.some.inj (hinvE.1.2.2.2.2.2.2.2.1.symm.trans (by rw [eE]; exact hstrmE))
  simp only [Val.ptr.injEq] at esE
  obtain ⟨esE1, esE2⟩ := esE
  subst sbE soffE
  have ee1 := Option.some.inj (r_niE.symm.trans rniE)
  have ee2 := Option.some.inj (r_aiE.symm.trans raiE)
  subst nIE aIE
  rcases hin_orE with hE0 | ⟨hrdE, _⟩
  · omega
  obtain ⟨_, _, blkE, hpE, hbE, _⟩ := hrdE
  rw [f1] at hpE; simp only [Val.ptr.injEq] at hpE; obtain ⟨rfl, rfl⟩ := hpE
  rw [hbE]; rfl

theorem ds_por_keep {m m1 : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (hk : (m.blocks b).isSome = true → m1.blocks b = m.blocks b) : PreservesOutsideRange m m1 b off n := by
  rcases hb : m.blocks b with _ | blk
  · exact ⟨fun blk h => (by rw [hb] at h; cases h), fun blk h => (by rw [hb] at h; cases h)⟩
  · exact ds_por_of_eq (hk (by rw [hb]; rfl))

/-- The output relation across a step that keeps every existing block of the entry output buffer. -/
theorem ds_out_keep {mE m m1 : Mem} {nOE nOut : Val} {aOE aOut : Nat}
    (hrel : DsOutRel mE m nOE aOE nOut aOut)
    (hk : 0 < aOE → ∀ b, PtrBlock nOE = some b → (m.blocks b).isSome = true → m1.blocks b = m.blocks b) :
    DsOutRel mE m1 nOE aOE nOut aOut := by
  obtain ⟨hle, h1, h2⟩ := hrel
  refine ⟨hle, fun h => ⟨(h1 h).1, fun hp ob ooff he => ((h1 h).2 hp ob ooff he).trans
    (ds_por_keep (hk hp ob (by rw [he]; rfl)))⟩, fun h => ?_⟩
  obtain ⟨ob, ooff, e1, e2, hr, hp⟩ := h2 h
  have hs : (m.blocks ob).isSome = true := by
    rw [e1] at hr; obtain ⟨_, _, blk, hpb, hb, _⟩ := hr
    simp only [Val.ptr.injEq] at hpb; obtain ⟨rfl, rfl⟩ := hpb; rw [hb]; rfl
  have hb := hk (by omega) ob (by rw [e1]; rfl) hs
  exact ⟨ob, ooff, e1, e2, by rw [e1] at hr ⊢; exact readable_congr_block hb hr, hp.trans (ds_por_of_eq hb)⟩

/-- `DsTailSt` across `flush_pending(strm)`. -/
theorem ds_tailSt_flush {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m m1 : Mem}
    {os os1 : OSState} {stBid : BlockId} {flush : BitVec 32} {sb : BlockId} {soff : Int64}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hpo : FrozenFlushPendingPost prog gEnv m0 os0 m os [.ptr sb soff] .void m1 os1) :
    os1 = os ∧ DsTailSt prog gEnv m0 os0 mE m1 os stBid flush ∧
    (∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) →
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
    (∀ aO pend, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending" = some pend →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "bi_valid" = some 0 →
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some (aO - min pend aO) ∧
      readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "pending" = some (pend - min pend aO) ∧
      readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "bi_valid" = some 0) := by
  obtain ⟨⟨_, hos1, hlibF, strmP, sbq, soffq, dwq, nO, nO', aO, aO', pd, pd', bvq, bvq', hargs, hsp, hinvq, hinvq',
    haccF, hzF, hstF, rnoq, raoq, rnoq', raoq', rpd, rpd', rbv, rbv', hbv', _, hav', hpd', _, hlen0, hlenP, hporS,
    hfrF, hstkF, hnlF⟩, sbR, soffR, dwR, nOR, aOR, pdR, bvR, mrR, mbR, hargsR, hinvR, rnoR, raoR, rpdR, rbvR, hleR,
    hsubR, hErrF⟩ := hpo
  have e1 := (List.cons.inj hargs).1
  subst e1
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨hq1, hq2⟩ := hsp
  subst sbq soffq
  have eR := (List.cons.inj hargsR).1
  simp only [Val.ptr.injEq] at eR
  obtain ⟨eR1, eR2⟩ := eR
  subst sbR soffR
  subst os1
  obtain ⟨hlib, dw, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  have esL := Option.some.inj (hinv.1.2.2.2.2.2.2.2.1.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esL
  obtain ⟨esL1, esL2⟩ := esL
  subst sbL soffL
  have hdwst : ∀ d : DeflateWitness, DeflateStateInv prog.tags gEnv m (.ptr sb soff) d → d = dw := fun d hd =>
    ds_dw_unique hd.1 hinv.1 (by
      have := hd.1.2.2.1.symm.trans hinv.1.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
      exact this)
  have e2 := hdwst dwq hinvq
  have e3 := hdwst dwR hinvR
  subst dwq dwR
  have eno := Option.some.inj (rnoq.symm.trans rno)
  have eao := Option.some.inj (raoq.symm.trans rao)
  subst nO aO
  have eno2 := Option.some.inj (rnoR.symm.trans rno)
  have eao2 := Option.some.inj (raoR.symm.trans rao)
  have epd := Option.some.inj (rpdR.symm.trans rpd)
  have ebv := Option.some.inj (rbvR.symm.trans rbv)
  subst nOR aOR pdR bvR
  have hinv1 := hinvq'
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hblkO : ∀ b, PtrBlock nOut = some b → PtrBlock nOE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aOut aOE with h1 | h1
    · obtain ⟨ob, ooff, f1, f2, _, _⟩ := hnol h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnoe (by omega)]; exact hb
  -- blocks other than the stream, the owned ones and (if written) the output block
  have hkeepG : ∀ b, b ≠ sb → b ∉ dw.ownedList →
      (min (pd + (if bvq = 16 then 2 else if 8 ≤ bvq then 1 else 0)) aOut = 0 ∨ PtrBlock nOE ≠ some b) →
      (m.blocks b).isSome = true → m1.blocks b = m.blocks b := fun b h1 h2 h3 hs => hfrF.1 b hs (by
    rintro (e | e | ⟨_, e⟩ | ⟨hp, e⟩)
    · exact h1 e
    · exact h2 (e ▸ hstO)
    · exact h2 (e ▸ hpbO)
    · rcases h3 with h3 | h3
      · omega
      · exact h3 (hblkO b e))
  have hrel0 : DsOutRel mE m nOE aOE nOut aOut := by
    refine ⟨haOle, fun h => ⟨hnoe h, fun hp ob ooff he => ?_⟩, hnol⟩
    refine ds_por_keep (fun hs => ?_)
    exact hfr.1 ob hs (by
      rintro (e | e | ⟨hlt, _⟩)
      · exact (ds_or0 hdisjO hp) ob (by rw [he]; rfl) (Or.inr e)
      · exact (ds_or0 hdisjO hp) ob (by rw [he]; rfl) (Or.inl e)
      · omega)
  obtain ⟨hrel1, hwr1⟩ : DsOutRel mE m1 nOE aOE nO' aO' ∧ (aO' = 0 ∨ Writable m1 nO' aO') := by
    rcases Nat.eq_zero_or_pos (min (pd + (if bvq = 16 then 2 else if 8 ≤ bvq then 1 else 0)) aOut) with hk0 | hkp
    · have hn' := hlen0 hk0
      rw [hk0, Nat.sub_zero] at hav'
      subst hav' hn'
      have hk : 0 < aOE → ∀ b, PtrBlock nOE = some b → (m.blocks b).isSome = true → m1.blocks b = m.blocks b :=
        fun hp b hb hs => hkeepG b (fun e => (ds_or0 hdisjO hp) b hb (Or.inr e)) (fun e => (ds_or0 hdisjO hp) b hb (Or.inl e)) (Or.inl hk0) hs
      refine ⟨ds_out_keep hrel0 hk, ?_⟩
      rcases hwr with h0 | hw
      · exact Or.inl h0
      · by_cases hz : aO' = 0
        · exact Or.inl hz
        refine Or.inr (writable_congr_dr (fun b hb => hk (by omega) b (hblkO b hb) ?_) hw)
        obtain ⟨_, _, blkW, hpW, hbW, _⟩ := hw
        rw [hpW] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb; rw [hbW]; rfl
    · obtain ⟨ob, ooff, hnO, hnO', hrdO, hporO, hwrO⟩ := hlenP hkp
      subst hnO hnO'
      have hwW : Writable m (.ptr ob ooff) aOut := by
        rcases hwr with h0 | hw
        · omega
        · exact hw
      rw [hav']
      exact ⟨ds_out_write hrel0 (Nat.min_le_right _ _) hwW hrdO hporO, by rw [← hav']; exact hwrO⟩
  -- the input slice preservation across flush_pending
  have hsubI := ds_in_subrange haIle hnie hnil
  have hblkI : ∀ b, PtrBlock nIn = some b → PtrBlock nInE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aIn aInE with h1 | h1
    · obtain ⟨ib, ioff, f1, f2, _⟩ := hnil h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnie (by omega)]; exact hb
  have hkeepIn : ∀ p n, aInE ≠ 0 → Readable m p n → SeparatedSlices p n nOE aOE →
      (∀ b, PtrBlock p = some b → PtrBlock nInE = some b) → Readable m1 p n := by
    intro p n hne hrdP hsepP hblkP
    rcases hinE with h0 | ⟨hd, _⟩
    · exact absurd h0 hne
    rcases Nat.eq_zero_or_pos (min (pd + (if bvq = 16 then 2 else if 8 ≤ bvq then 1 else 0)) aOut) with hk0 | hkp
    · obtain ⟨ib, ioff, iblk, rfl, hib, hrest⟩ := hrdP
      exact readable_congr_block (hkeepG ib (fun e => hd ib (hblkP ib rfl) (Or.inr e))
        (fun e => hd ib (hblkP ib rfl) (Or.inl e)) (Or.inl hk0) (by rw [hib]; rfl))
        ⟨ib, ioff, iblk, rfl, hib, hrest⟩
    · obtain ⟨ob, ooff, hnO, _, _, hporO, _⟩ := hlenP hkp
      have hsubO := ds_out_subrange haOle (by rw [← hnO]; exact hnoe) (by rw [← hnO]; exact hnol)
      refine ds_readable_of_out_write hrdP hsepP hsubO hporO (fun ib hib hbo hsome => ?_)
      have hneO : PtrBlock nOE ≠ some ib := by
        intro heq
        rcases hsubO with ⟨_, hnoE⟩ | ⟨ooff0, hnoE, _, _⟩
        · rw [hnoE] at heq; simp only [PtrBlock, Option.some.injEq] at heq; exact hbo heq.symm
        · rw [hnoE] at heq; simp only [PtrBlock, Option.some.injEq] at heq; exact hbo heq.symm
      exact hkeepG ib (fun e => hd ib (hblkP ib hib) (Or.inr e))
        (fun e => hd ib (hblkP ib hib) (Or.inl e)) (Or.inr hneO) hsome
  have hz : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) →
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    hzF
  -- footprint
  have hsoff : 0 ≤ soff.toInt := by
    obtain ⟨_, _, blkT, hpT, _, _, hinT, _⟩ := htc
    cases hpT
    exact (inBounds_iff.mp hinT).1
  obtain ⟨mr, mb, hle0, hsub⟩ := hleE
  have hfoot : PreservesOutsideRange mE m1 sb soff 112 ∧
      FramePreserved mE m1 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aOE ∧ PtrBlock nOE = some b)) ∧
      StackPostPreserved mE m1 (fun b => b = sb ∨ (aO' < aOE ∧ PtrBlock nOE = some b)) ∧
      NoHeapLeak mE m1 (fun _ => False) ∧
      ∃ mr mb, LocalEffect mE m1 os os mr mb (fun _ => False) (fun _ => False) ∧
        (∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aOE ∧ PtrBlock nOE = some b)) := by
    rcases Nat.lt_or_ge aO' aOE with hlt | hge
    · have c5 : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) :=
        ds_canon_of_sub hle0 (fun b h => (hsub b h).elim Or.inl
          (fun h' => Or.inr (h'.elim Or.inl (fun hp => Or.inr hp.2)))) hpor
      have cr : DsCanon m m1 os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) :=
        ds_canon_of_sub hleR (fun b h => by
          rcases hsubR b h with e | e | ⟨_, e⟩ | ⟨_, e⟩
          · exact Or.inl e
          · exact Or.inr (Or.inl (e ▸ hstO))
          · exact Or.inr (Or.inl (e ▸ hpbO))
          · exact Or.inr (Or.inr (hblkO b e))) hporS
      exact ds_foot (ds_canon_trans c5 cr) hinv1 hsoff hsbo (fun hh => (ds_or0 hdisjO (by omega)) sb hh (Or.inr rfl)) hlt
    · have hk0 : min (pd + (if bvq = 16 then 2 else if 8 ≤ bvq then 1 else 0)) aOut = 0 := by
        have hk_le := Nat.min_le_right (pd + (if bvq = 16 then 2 else if 8 ≤ bvq then 1 else 0)) aOut
        rw [hav'] at hge
        generalize min (pd + (if bvq = 16 then 2 else if 8 ≤ bvq then 1 else 0)) aOut = k at hge hk_le ⊢
        omega
      have hge' : aOE ≤ aOut := by rw [hav', hk0, Nat.sub_zero] at hge; exact hge
      have c5 : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList) :=
        ds_canon_of_sub hle0 (fun b h => (hsub b h).elim Or.inl
          (fun h' => Or.inr (h'.elim id (fun hp => absurd hp.1 (by omega))))) hpor
      have cr : DsCanon m m1 os sb soff (fun b => b ∈ dw.ownedList) :=
        ds_canon_of_sub hleR (fun b h => by
          rcases hsubR b h with e | e | ⟨_, e⟩ | ⟨hp, _⟩
          · exact Or.inl e
          · exact Or.inr (e ▸ hstO)
          · exact Or.inr (e ▸ hpbO)
          · omega) hporS
      exact ds_foot_own (ds_canon_trans c5 cr) hinv1 hsoff hsbo
  refine ⟨rfl, ⟨hlibF, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nO', aO', rfl, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, fw_typedCell_meta' htc hporS, hinv1, (hz "next_in" (by simp)).trans rni,
    by unfold readNatField?; rw [hz "avail_in" (by simp)]; exact rai, rnoq', raoq', haIle, hrel1.1,
    hnie, fun h1 => ?_, ?_, fun h => (hrel1.2.1 h).1, hrel1.2.2, hwr1,
    fun fld hf => (hstF fld (by
      simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      (hfz fld hf),
    fun hA => haccF (hacc hA), (hz "msg" (by simp)).trans hmsg,
    hfoot.1, hfoot.2.1, hfoot.2.2.1, hfoot.2.2.2.1, hsbo, hdisjO, hinE, hfoot.2.2.2.2,
    fun h0 => hErrF (hErrE h0)⟩, hstF, hz, ?_⟩
  · obtain ⟨ib, ioff, f1, f2, f3⟩ := hnil h1
    rcases hinE with hE0 | ⟨_, hsepE⟩
    · omega
    exact ⟨ib, ioff, f1, f2, hkeepIn (.ptr ib ioff) aInE (by omega) f3 (by rw [← f1]; exact hsepE)
      (fun b hb => by rw [f1]; exact hb)⟩
  · rcases hrdi with h0 | hr
    · exact Or.inl h0
    rcases Nat.eq_zero_or_pos aIn with h0 | hpos
    · exact Or.inl h0
    right
    rcases hinE with hE0 | ⟨_, hsepE⟩
    · omega
    have hsepCur : SeparatedSlices nIn aIn nOE aOE := by
      rcases hsubI with ⟨rfl, rfl⟩ | ⟨ib0, io0, io, hniE, hni, hlo, hhi⟩
      · exact hsepE
      · rw [hni]; rw [hniE] at hsepE
        cases hnOEv : nOE with
        | ptr ob0 oo0 =>
          rw [hnOEv] at hsepE
          exact separatedSlices_subranges' hsepE hlo hhi (Int.le_refl _) (Int.le_refl _)
        | _ => simp [SeparatedSlices]
    exact hkeepIn nIn aIn (by omega) hr hsepCur hblkI
  · intro aOv pend hao hpend hbv0
    have e4 := Option.some.inj (hao.symm.trans rao)
    have e5 := Option.some.inj (hpend.symm.trans rpd)
    have e6 := Option.some.inj (hbv0.symm.trans rbv)
    subst e4 e5
    subst e6
    simp only [show ¬ ((0 : Nat) = 16) from by decide, show ¬ (8 ≤ (0 : Nat)) from by decide, ↓reduceIte,
      Nat.add_zero] at hav' hpd' hbv'
    exact ⟨by rw [← hav']; exact raoq', by rw [← hpd']; exact rpd', by rw [← hbv']; exact rbv'⟩

end Zlib.Proof
