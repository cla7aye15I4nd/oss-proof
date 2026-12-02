import Zlib.Proof.Deflate.Blocks.Exit

/-!
# Loop-step composition for block functions (`Zlib.Proof.DeflateBlocksStep`)

`DeflateBlockStep m m'` is the relational content of one or more loop iterations of a block function
(fill / emit symbols / possibly `FLUSH_BLOCK`) that did not return: it is `dbA1_BlockPostO` minus the
return-value clauses, with progress: either `deflateEmitTuple` strictly decreases lexicographically
(an emitted symbol consumes a byte of `avail_in + lookahead`; a `FLUSH_BLOCK` resets a non-zero
`sym_next`), or the whole tuple is unchanged and no output was written (a bare `fill_window`).
`deflateBlockPost_of_step` shows that a frozen block post from `m'` composes with a step `m → m'` into a
frozen block post from `m`; this discharges the `BlockPostComposes` part of `blockLoopInv` for every
iteration. The footprint of the composed post is rebuilt from the (inv-pinned) `FramePreserved` clause,
which sidesteps the unpinned witness of the frozen post's second conjunct (M6).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

theorem localEffect_tighten_gen {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb S : BlockId → Prop}
    (heff : LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False))
    (hfp : FramePreserved m m' S) :
    LocalEffect m m' os os' [] S (fun _ => False) (fun _ => False) := by
  refine ⟨heff.1, heff.2.1, ?_, ?_, heff.2.2.2.2.1, heff.2.2.2.2.2⟩
  · intro b hs _ hnm _; exact hfp.1 b hs hnm
  · intro b blk hb htm _
    rcases htm with ht | hS
    · exact False.elim (touchesBlock_nil b ht)
    · by_cases hT : TouchesBlock mr b ∨ mb b
      · obtain ⟨blk', hb', hm, _⟩ := heff.2.2.2.1 b blk hb hT id
        exact ⟨blk', hb', hm, fun hne => False.elim (hne hS)⟩
      · have hbeq := heff.2.2.1 b (by simp [hb]) (fun ht => hT (Or.inl ht)) (fun h => hT (Or.inr h)) id
        exact ⟨blk, hbeq.trans hb, BlockMetaEq.refl blk, fun hne => False.elim (hne hS)⟩

theorem pres_widen_bl {m m' : Mem} {b : BlockId} {off off' : Int64} {len len' : Nat}
    (h : PreservesOutsideRange m m' b off len) (h1 : off'.toInt ≤ off.toInt)
    (h2 : off.toInt + len ≤ off'.toInt + len') : PreservesOutsideRange m m' b off' len' := by
  refine ⟨h.1, fun blk hb => ?_⟩
  obtain ⟨blk', hb', hby⟩ := h.2 blk hb
  exact ⟨blk', hb', fun i hi => hby i (by omega)⟩

theorem stackPost_trans_bl {m m1 m2 : Mem} {T1 T2 T : BlockId → Prop}
    (h1 : StackPostPreserved m m1 T1) (h2 : StackPostPreserved m1 m2 T2)
    (hT1 : ∀ b, T1 b → T b) (hT2 : ∀ b, T2 b → T b) : StackPostPreserved m m2 T := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun b blk hb hk => ⟨fun hn => ?_, ?_⟩⟩
  · have e1 := (h1.2 b blk hb hk).1 (fun h => hn (hT1 b h))
    exact (h2.2 b blk e1 hk).1 (fun h => hn (hT2 b h))
  · obtain ⟨blk1, hb1, hk1⟩ := (h1.2 b blk hb hk).2
    exact (h2.2 b blk1 hb1 hk1).2

theorem readable_concat_bl {m : Mem} {b : BlockId} {off : Int64} {d1 d2 : Nat}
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

theorem readable_of_pres_bl {m m' : Mem} {b : BlockId} {off off' : Int64} {d len : Nat}
    (hr : Readable m (.ptr b off) d) (hp : PreservesOutsideRange m m' b off' len)
    (hle : off.toInt + d ≤ off'.toInt) : Readable m' (.ptr b off) d := by
  rcases hr with ⟨_, _, blk, hpp, hb, hin, hby⟩; cases hpp
  obtain ⟨blk', hb', hby'⟩ := hp.2 blk hb
  obtain ⟨blk'', hb'', hsz, _⟩ := hp.1 blk hb
  rw [hb'] at hb''; cases hb''
  obtain ⟨h0, _⟩ := inBounds_iff.mp hin
  refine ⟨b, off, blk', rfl, hb', inBounds_iff.mpr ⟨h0, by omega⟩, fun i hi => ?_⟩
  rw [hby' _ (Or.inl (by omega))]; exact hby i hi

theorem tuple5Lt_trans {a b c : Nat × Nat × Nat × Nat × Nat} (h1 : Tuple5Lt a b) (h2 : Tuple5Lt b c) :
    Tuple5Lt a c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  obtain ⟨c1, c2, c3, c4, c5⟩ := c
  simp only [Tuple5Lt] at *
  omega

theorem tuple5Le_lt_trans {a b c : Nat × Nat × Nat × Nat × Nat} (h1 : Tuple5Le a b) (h2 : Tuple5Lt b c) :
    Tuple5Lt a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact tuple5Lt_trans h1 h2

theorem tuple5Lt_first {a b : Nat × Nat × Nat × Nat × Nat} (h : Tuple5Lt a b) :
    a.1 ≤ b.1 ∧ (a.1 = b.1 → a.2.1 ≤ b.2.1) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [Tuple5Lt] at *
  omega

/-- Relational content of non-returning loop iterations (see module docstring). -/
def DeflateBlockStep (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (m' : Mem) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m' os ∧
  ∃ flush sb soff dw nI nI' nO nO' aI aI' aO aO',
    args = [.ptr dw.stBid 0, .int .i32 flush] ∧
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
    DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m' (.ptr sb soff)) ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "msg" =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "msg" ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" = some nI' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_out" = some nO' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' ∧
    aI' ≤ aI ∧ aO' ≤ aO ∧
    (aI' = aI → nI' = nI) ∧
    (aI' < aI → ∃ ib ioff, nI = .ptr ib ioff ∧
      nI' = .ptr ib (Int64.ofInt (ioff.toInt + (aI - aI'))) ∧ (aI' = 0 ∨ Readable m' nI' aI')) ∧
    (aO' = aO → nO' = nO) ∧
    (aO' < aO → ∃ ob ooff, nO = .ptr ob ooff ∧
      nO' = .ptr ob (Int64.ofInt (ooff.toInt + (aO - aO'))) ∧
      Readable m' nO (aO - aO') ∧ PreservesOutsideRange m m' ob ooff aO ∧
      (aO' = 0 ∨ Writable m' nO' aO') ∧ (ErrnoReadable m os → ErrnoReadable m' os)) ∧
    (Tuple5Lt (deflateEmitTuple prog.tags m' dw aI' flush.toInt) (deflateEmitTuple prog.tags m dw aI flush.toInt) ∨
      (deflateEmitTuple prog.tags m' dw aI' flush.toInt = deflateEmitTuple prog.tags m dw aI flush.toInt ∧
        aO' = aO)) ∧
    (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    StackPostPreserved m m' (fun b => b = sb ∨ (aO' < aO ∧ PtrBlock nO = some b)) ∧
    LocalEffect m m' os os [] (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b))
      (fun _ => False) (fun _ => False)

/-- `dbP1x_Y` composes with a non-returning step `m → m1`. -/
theorem dbP1x_Y_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hst : DeflateBlockStep prog gEnv m0 os0 m os args m1)
    (hpo : dbN1_FrozenBlockPostOld prog gEnv m0 os0 m1 os args rv m2 os')
    (hy : dbP1x_Y prog m1 args rv m2) :
    dbP1x_Y prog m args rv m2 := by
  rcases hst with ⟨_, flush, sb, soff, dw, nI, nI1, nO, nO1, aI, aI1, aO, aO1, hargs, hinv0, hinv1, _,
    _, _, s_ai, _, s_ao, _, s_ai1, _, s_ao1, _, _, _, _, _, _, hprogS, -⟩
  rcases hpo with ⟨⟨_, _, sP', fl', stP', sb', soff', dw', nI1', nI2, nO1', nO2, aI1', aI2, aO1', aO2,
      look2, mav2, pend2, r', hargs2, hsp2, hst2, hret, _, hinv1', hinv2, _, _, _, r_ai1, _,
      r_ao1, _, r_ai2, _, r_ao2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htup, -⟩, -⟩
  subst hsp2 hst2
  intro stBid fl r sbx soffx ha hrr hs
  obtain ⟨f1, f2, f3⟩ := hy stBid fl r sbx soffx ha hrr hs
  refine ⟨f1, f2, fun dwx aIx aIx' aOx aOx' hdwx h0 h5 hr01 rA rA' rO rO' hlt => ?_⟩
  have eA : dw.stBid = stBid ∧ flush = fl := by
    rw [hargs] at ha
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at ha
    exact ha
  obtain ⟨eA1, eA2⟩ := eA
  subst eA1; subst eA2
  have eB : dw'.stBid = dw.stBid ∧ flush = fl' := by
    rw [hargs] at hargs2
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs2
    exact ⟨hargs2.1.symm, hargs2.2⟩
  obtain ⟨eB1, eB2⟩ := eB
  subst eB2
  have er : r' = r := by
    rw [hret] at hrr; simp only [Val.int.injEq, heq_eq_eq, true_and] at hrr; exact hrr
  subst er
  -- stream block agreement
  have g1 := hs.symm.trans (eB1 ▸ hinv2.1.2.2.2.2.2.2.2.1)
  have g1' : sbx = sb' ∧ soffx = soff' := by
    injection g1 with g; injection g with g3 g4; exact ⟨g3, g4⟩
  obtain ⟨rfl, rfl⟩ := g1'
  have g2 := hinv1.1.2.2.2.2.2.2.2.1.symm.trans (eB1 ▸ hinv1'.1.2.2.2.2.2.2.2.1)
  have g2' : sb = sbx ∧ soff = soffx := by
    injection g2 with g; injection g with g3 g4; exact ⟨g3, g4⟩
  obtain ⟨rfl, rfl⟩ := g2'
  have q1 : aIx = aI := Option.some.inj (rA.symm.trans s_ai)
  have q2 : aOx = aO := Option.some.inj (rO.symm.trans s_ao)
  have q3 : aIx' = aI2 := Option.some.inj (rA'.symm.trans r_ai2)
  have q4 : aOx' = aO2 := Option.some.inj (rO'.symm.trans r_ao2)
  have q5 : aI1' = aI1 := Option.some.inj (r_ai1.symm.trans s_ai1)
  have q6 : aO1' = aO1 := Option.some.inj (r_ao1.symm.trans s_ao1)
  subst q1 q2 q3 q4 q5 q6
  have tw : ∀ (mm : Mem) (a : Nat), deflateEmitTuple prog.tags mm dw a flush.toInt =
      deflateEmitTuple prog.tags mm dwx a flush.toInt := fun mm a => dbP1x_tuple_stBid hdwx.symm a _
  have tw' : ∀ (mm : Mem) (a : Nat), deflateEmitTuple prog.tags mm dw' a flush.toInt =
      deflateEmitTuple prog.tags mm dwx a flush.toInt := fun mm a => dbP1x_tuple_stBid (eB1.trans hdwx.symm) a _
  have hle : Tuple5Le (deflateEmitTuple prog.tags m2 dwx aIx' flush.toInt)
      (deflateEmitTuple prog.tags m1 dwx aI1' flush.toInt) := by
    have := ((htup h0 h5).2.1 hr01).1
    rw [tw', tw'] at this; exact this
  rcases hprogS with hlt0 | ⟨heq0, haO0⟩
  · rw [tw, tw] at hlt0
    exact tuple5Le_lt_trans hle hlt0
  · rw [tw, tw] at heq0
    rw [← heq0]
    exact f3 dwx aI1' aIx' aO1' aOx' hdwx h0 h5 hr01 s_ai1 rA' s_ao1 rO' (by omega)

/-- A frozen block post from `m1` composes with a non-returning step `m → m1`. -/
theorem deflateBlockPost_of_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os args)
    (hst : DeflateBlockStep prog gEnv m0 os0 m os args m1)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m1 os args rv m2 os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨hpo, dbM3_hx⟩ := hpo
  refine ⟨?_, dbM3_hx.1, dbP1x_Y_step hst hpo dbM3_hx.2⟩
  rcases hst with ⟨_, flush, sb, soff, dw, nI, nI1, nO, nO1, aI, aI1, aO, aO1, hargs, hinv0, hinv1, haccS,
    hmsgS, s_ni, s_ai, s_no, s_ao, s_ni1, s_ai1, s_no1, s_ao1, haIS, haOS, hniS_eq, hniS_lt, hnoS_eq, hnoS_lt,
    hprogS, hfldS, hpresS, hsppS, heffS⟩
  subst hargs
  rcases hp with ⟨⟨hlibp, sPp, flp, strmPp, sbp, soffp, dwp, nIp, nOp, aIp, aOp, hargsp, hspp_, hstrmp, _, _,
      _, hinvp, _, _, _, _, _, _, _, hfreshp, _, hsberrp, r_nip, r_aip, r_nop, r_aop, _, hwrp, hdisjOp, hin_orp⟩, _⟩
  subst hspp_ hstrmp
  have ep : dwp.stBid = dw.stBid := by
    have := (List.cons.inj hargsp).1; injection this with e; exact e.symm
  have hdwp : dwp = dw := deflateWitness_eq_of_inv hinvp hinv0 ep
  subst dwp
  have hstrm0 := hinv0.1.2.2.2.2.2.2.2.1
  have es := hinvp.1.2.2.2.2.2.2.2.1.symm.trans hstrm0
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbp soffp
  have e1 : nIp = nI := Option.some.inj (r_nip.symm.trans s_ni)
  have e2 : aIp = aI := Option.some.inj (r_aip.symm.trans s_ai)
  have e3 : nOp = nO := Option.some.inj (r_nop.symm.trans s_no)
  have e4 : aOp = aO := Option.some.inj (r_aop.symm.trans s_ao)
  subst nIp aIp nOp aOp
  rcases hpo with ⟨⟨hos, hlib2, sP', fl', stP', sb', soff', dw', nI1', nI2, nO1', nO2, aI1', aI2, aO1', aO2,
      look2, mav2, pend2, r, hargs2, hsp2, hst2, hret, hr, hinv1', hinv2, hacc2, hmsg2, r_ni1, r_ai1, r_no1,
      r_ao1, r_ni2, r_ai2, r_no2, r_ao2, r_lk2, r_mav2, r_pd2, haI2, haO2, hni2_eq, hni2_lt, hno2_eq, hno2_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds2, hpres2, hfp2, hspp2, _, hslk2⟩, fz⟩
  subst hsp2 hst2
  subst os'
  have hA : dw.stBid = dw'.stBid ∧ flush = fl' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs2
    exact hargs2
  obtain ⟨hA1, hA2⟩ := hA
  subst fl'
  have hdw' : dw = dw' := deflateWitness_eq_of_inv hinv1 hinv1' hA1
  subst dw'
  have es' := hinv1.1.2.2.2.2.2.2.2.1.symm.trans hinv1'.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es'
  obtain ⟨es1', es2'⟩ := es'
  subst sb' soff'
  have f1 : nI1' = nI1 := Option.some.inj (r_ni1.symm.trans s_ni1)
  have f2 : aI1' = aI1 := Option.some.inj (r_ai1.symm.trans s_ai1)
  have f3 : nO1' = nO1 := Option.some.inj (r_no1.symm.trans s_no1)
  have f4 : aO1' = aO1 := Option.some.inj (r_ao1.symm.trans s_ao1)
  subst nI1' aI1' nO1' aO1'
  rcases fz with ⟨_, _, _, _, _, _, mr2, mb2, _, _, _, _, _, heff2, _⟩
  have heff2' := localEffect_tighten_gen heff2 hfp2
  -- the output buffer
  have hnO1blk : ∀ b, PtrBlock nO1 = some b → PtrBlock nO = some b := by
    intro b hb
    by_cases h10 : aO1 = aO
    · rw [hnoS_eq h10] at hb; exact hb
    · obtain ⟨ob1, ooff1, g1, g2, _⟩ := hnoS_lt (by omega)
      rw [g2] at hb; rw [g1]; exact hb
  have hEN := dbE_errno_ne hlibp hfreshp hsberrp
  have hE1 : ErrnoReadable m os → ErrnoReadable m1 os := fun h0 => by
    by_cases h10 : aO1 = aO
    · exact dbE_errno_of_localEffect heffS (by
        rintro (h | h | ⟨h, _⟩)
        · exact hEN.1 h
        · exact hEN.2 h
        · omega) h0
    · obtain ⟨_, _, _, _, _, _, _, hE⟩ := hnoS_lt (by omega)
      exact hE h0
  have hE2 : ErrnoReadable m1 os → ErrnoReadable m2 os := fun h0 => by
    by_cases h21 : aO2 = aO1
    · exact dbE_errno_of_frame hfp2 (by
        rintro (h | h | ⟨h, _⟩)
        · exact hEN.1 h
        · exact hEN.2 h
        · omega) h0
    · obtain ⟨_, _, _, _, _, _, _, hE⟩ := hno2_lt (by omega)
      exact hE h0
  let S : BlockId → Prop := fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO ∧ PtrBlock nO = some b)
  have hs1 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO1 < aO ∧ PtrBlock nO = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
  have hs2 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO1 ∧ PtrBlock nO1 = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      exact hnO1blk b h2
  have heffAll : LocalEffect m m2 os os [] S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heffS heff2' (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      hs1 hs2
  refine ⟨⟨rfl, hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nI2, nO, nO2,
    aI, aI2, aO, aO2, look2, mav2, pend2, r, rfl, rfl, rfl, hret, hr, hinv0, hinv2,
    fun h => hacc2 (haccS h), hmsg2.trans hmsgS, s_ni, s_ai, s_no, s_ao, r_ni2, r_ai2, r_no2, r_ao2,
    r_lk2, r_mav2, r_pd2, by omega, by omega,
    fun h => (hni2_eq (by omega)).trans (hniS_eq (by omega)), fun h => ?_,
    fun h => (hno2_eq (by omega)).trans (hnoS_eq (by omega)), fun h => ?_,
    hr13, hr1, hr2, hr23, hr0, fun h1 h2 => ?_, fun fld hm => (hflds2 fld hm).trans (hfldS fld hm),
    hpresS.trans hpres2,
    LocalEffect.to_framePreserved heffAll (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    stackPost_trans_bl hsppS hspp2 (fun b hb => ?_) (fun b hb => ?_),
    LocalEffect.to_noHeapLeak heffAll (fun _ h => h.elim), hslk2⟩,
    dw, sb, soff, nO, aO, aO2, [], S, rfl, hstrm0, s_no, s_ao, r_ao2, heffAll,
    fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) id⟩
  · -- input advance
    obtain ⟨⟨ib, ioff, iblk, hnIeq, hib, hiin, _⟩, hdisjI, hneIO⟩ := hin_orp.resolve_left (by omega)
    subst hnIeq
    have hib_n := hdisjI ib rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hib_n
    obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hiin
    have hlimI := iblk.sizeLt; rw [ptrDiffLimit_val] at hlimI
    have hnI1 : nI1 = .ptr ib (Int64.ofInt (ioff.toInt + ((aI : Int) - (aI1 : Int)))) := by
      by_cases h10 : aI1 = aI
      · rw [hniS_eq h10, h10, Int.sub_self, Int.add_zero, int64_ofInt_toInt_self]
      · obtain ⟨ib1, ioff1, g1, g2, _⟩ := hniS_lt (by omega)
        simp only [Val.ptr.injEq] at g1
        obtain ⟨rfl, rfl⟩ := g1
        exact g2
    have hRI : (Int64.ofInt (ioff.toInt + ((aI : Int) - (aI1 : Int)))).toInt = ioff.toInt + ((aI : Int) - (aI1 : Int)) :=
      int64_ofInt_toInt (by omega) (by omega)
    by_cases h21 : aI2 = aI1
    · refine ⟨ib, ioff, rfl, by rw [hni2_eq h21, hnI1, h21], ?_⟩
      by_cases hz : aI2 = 0
      · exact Or.inl hz
      · right
        obtain ⟨ib1, ioff1, g1, g2, g3⟩ := hniS_lt (by omega)
        have hr1 := g3.resolve_left (by omega)
        rw [hni2_eq h21, h21]
        by_cases h20 : aO2 < aO1
        · obtain ⟨ob2, ooff2, k1, _, _, k4, _⟩ := hno2_lt h20
          by_cases hib_ob : ib = ob2
          · subst hib_ob
            obtain ⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩ := hwrp.resolve_left (by omega)
            subst hnOeq
            obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hoin
            have hlimO := oblk.sizeLt; rw [ptrDiffLimit_val] at hlimO
            have hrelO : ib = ob ∧ ooff.toInt ≤ ooff2.toInt ∧ ooff2.toInt + aO1 ≤ ooff.toInt + aO := by
              by_cases h10 : aO1 = aO
              · have hk := (hnoS_eq h10).symm.trans k1; simp only [Val.ptr.injEq] at hk
                exact ⟨hk.1.symm, by rw [hk.2]; exact Int.le_refl _, by rw [hk.2, h10]; exact Int.le_refl _⟩
              · obtain ⟨ob1, ooff1, g1, g2, _⟩ := hnoS_lt (by omega)
                simp only [Val.ptr.injEq] at g1; obtain ⟨rfl, rfl⟩ := g1
                have hk := g2.symm.trans k1; simp only [Val.ptr.injEq] at hk
                have htiO : (Int64.ofInt (ooff.toInt + ((aO : Int) - (aO1 : Int)))).toInt = ooff.toInt + ((aO : Int) - (aO1 : Int)) :=
                  int64_ofInt_toInt (by omega) (by omega)
                exact ⟨hk.1.symm, by rw [← hk.2, htiO]; omega, by rw [← hk.2, htiO]; omega⟩
            obtain ⟨rfl, hloO, hhiO⟩ := hrelO
            have hsep1 : SeparatedSlices nI1 aI1 (.ptr ib ooff2) aO1 := by
              rw [hnI1]
              exact separatedSlices_subranges' hneIO (by rw [hRI]; omega) (by rw [hRI]; omega) hloO hhiO
            rw [hnI1] at hr1 hsep1 ⊢
            exact readable_of_preservesOutsideRange hr1 k4 (fun h => absurd rfl h) hsep1
          · refine readable_congr_dr (fun b hb => ?_) hr1
            rw [hnI1] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
            have hs1' : (m1.blocks ib).isSome = true := by
              rcases hr1 with ⟨_, _, blk, hp1, hb1, _⟩; rw [hnI1] at hp1
              simp only [Val.ptr.injEq] at hp1; rw [← hp1.1] at hb1; simp [hb1]
            refine hfp2.1 ib hs1' ?_
            rintro (h | h | ⟨_, h⟩)
            · exact hib_n.2 h
            · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h | h | h | h
              · exact hib_n.1.1 h
              · exact hib_n.1.2.1 h
              · exact hib_n.1.2.2.1 h
              · exact hib_n.1.2.2.2.1 h
              · exact hib_n.1.2.2.2.2 h
            · rw [k1] at h; simp only [PtrBlock, Option.some.injEq] at h; exact hib_ob h.symm
        · refine readable_congr_dr (fun b hb => ?_) hr1
          rw [hnI1] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
          have hs1' : (m1.blocks ib).isSome = true := by
            rcases hr1 with ⟨_, _, blk, hp1, hb1, _⟩; rw [hnI1] at hp1
            simp only [Val.ptr.injEq] at hp1; rw [← hp1.1] at hb1; simp [hb1]
          refine hfp2.1 ib hs1' ?_
          rintro (h | h | ⟨hlt', _⟩)
          · exact hib_n.2 h
          · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h | h | h
            · exact hib_n.1.1 h
            · exact hib_n.1.2.1 h
            · exact hib_n.1.2.2.1 h
            · exact hib_n.1.2.2.2.1 h
            · exact hib_n.1.2.2.2.2 h
          · exact h20 hlt'
    · obtain ⟨ib2, ioff2, g1, g2, g3⟩ := hni2_lt (by omega)
      rw [hnI1] at g1
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨ib, ioff, rfl, ?_, g3⟩
      rw [g2, hRI]
      congr 2
      omega
  · -- output advance
    obtain ⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩ := hwrp.resolve_left (by omega)
    subst hnOeq
    have hob_n := (hdisjOp.resolve_left (by omega)) ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hoin
    have hlimO := oblk.sizeLt; rw [ptrDiffLimit_val] at hlimO
    have hob_isS : (m.blocks ob).isSome = true := by simp [hob]
    have hm1ob_of : aO1 = aO → m1.blocks ob = m.blocks ob := fun h10 =>
      heffS.2.2.1 ob hob_isS (touchesBlock_nil _) (by
        rintro (h | h | ⟨h, _⟩)
        · exact hob_n.2 h
        · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h
          · exact hob_n.1.1 h
          · exact hob_n.1.2.1 h
          · exact hob_n.1.2.2.1 h
          · exact hob_n.1.2.2.2.1 h
          · exact hob_n.1.2.2.2.2 h
        · omega) id
    have hm2ob_of : aO2 = aO1 → (m1.blocks ob).isSome = true → m2.blocks ob = m1.blocks ob := fun h21 hs =>
      hfp2.1 ob hs (by
        rintro (h | h | ⟨h, _⟩)
        · exact hob_n.2 h
        · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h
          · exact hob_n.1.1 h
          · exact hob_n.1.2.1 h
          · exact hob_n.1.2.2.1 h
          · exact hob_n.1.2.2.2.1 h
          · exact hob_n.1.2.2.2.2 h
        · omega)
    have hRO : ∀ d : Int, 0 ≤ d → d ≤ aO →
        (Int64.ofInt (ooff.toInt + d)).toInt = ooff.toInt + d :=
      fun d hd0 hd => int64_ofInt_toInt (by omega) (by omega)
    by_cases h10 : aO1 = aO
    · have hnO1' : nO1 = .ptr ob ooff := hnoS_eq h10
      subst hnO1'
      obtain ⟨ob2, ooff2, g1, g2, g3, g4, g5⟩ := hno2_lt (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨ob, ooff, rfl, by rw [g2, h10], by rw [h10] at g3; exact g3, ?_, g5.1, fun h0 => hE2 (hE1 h0)⟩
      exact (PreservesOutsideRange.of_blocks_eq (hm1ob_of h10)).trans (h10 ▸ g4)
    · obtain ⟨ob1, ooff1, g1, g2, g3, g4, g5⟩ := hnoS_lt (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      by_cases h21 : aO2 = aO1
      · have hs1' : (m1.blocks ob).isSome = true := by
          obtain ⟨blk1, hb1, _⟩ := g4.1 oblk hob; simp [hb1]
        have hm2ob := hm2ob_of h21 hs1'
        refine ⟨ob, ooff, rfl, by rw [hno2_eq h21, g2, h21], ?_, ?_, ?_, fun h0 => hE2 (hE1 h0)⟩
        · rw [h21]; exact readable_congr_dr (fun b hb => by cases hb; exact hm2ob) g3
        · exact g4.trans (PreservesOutsideRange.of_blocks_eq hm2ob)
        · rcases g5.1 with h0 | hw
          · exact Or.inl (by omega)
          · right; rw [hno2_eq h21, h21]
            exact writable_congr_dr (fun b hb => by rw [g2] at hb; cases hb; exact hm2ob) hw
      · obtain ⟨ob2, ooff2, k1, k2, k3, k4, k5⟩ := hno2_lt (by omega)
        rw [g2] at k1
        simp only [Val.ptr.injEq] at k1
        obtain ⟨rfl, rfl⟩ := k1
        rw [g2] at k3
        have hR1 := hRO ((aO : Int) - (aO1 : Int)) (by omega) (by omega)
        refine ⟨ob, ooff, rfl, ?_, ?_, ?_, k5.1, fun h0 => hE2 (hE1 h0)⟩
        · rw [k2, hR1]; congr 2; omega
        · have hr1 : Readable m2 (.ptr ob ooff) (aO - aO1) :=
            readable_of_pres_bl g3 k4 (by rw [hR1]; omega)
          have k3' : Readable m2 (.ptr ob (Int64.ofInt (ooff.toInt + ((aO - aO1 : Nat) : Int)))) (aO1 - aO2) := by
            rw [show ((aO - aO1 : Nat) : Int) = (aO : Int) - (aO1 : Int) by omega]; exact k3
          have := readable_concat_bl hr1 k3'
          rwa [show aO - aO1 + (aO1 - aO2) = aO - aO2 by omega] at this
        · exact g4.trans (pres_widen_bl k4 (by rw [hR1]; omega) (by rw [hR1]; omega))
  · -- emit tuple
    have hp2 := htup h1 h2
    dsimp only at hp2 ⊢
    obtain ⟨c1, c2, c3⟩ := hp2
    rcases hprogS with hlt1 | ⟨hteq, haeq⟩
    · obtain ⟨d1, d2⟩ := tuple5Lt_first hlt1
      refine ⟨by rcases c1 with c | ⟨c, c'⟩ <;> omega,
        fun h0 => ⟨Or.inr (tuple5Le_lt_trans (c2 h0).1 hlt1), fun _ _ _ => tuple5Le_lt_trans (c2 h0).1 hlt1⟩,
        fun heq hr13' => c3 (by omega) hr13'⟩
    · rw [hteq] at c1 c2
      subst aO1
      exact ⟨c1, c2, c3⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h2⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨by omega, ?_⟩
      exact hnO1blk _ h2

end Zlib.Proof
