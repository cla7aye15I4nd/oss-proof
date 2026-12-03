import Zlib.Proof.Deflate.Api.Params.Params30

/-!
# `deflateParams`: the `ensures` half of the `ZlibInv` bridge (`Zlib.Proof.DeflateApiParams31`)

`dap_postImp`: `FrozenDeflateParamsPost` ⇒ contract `ensures` + `ZlibInv`, given the P9 clause `DapNextOutHyp`
(`next_out` does not alias the `z_stream_s` cell of a live stream).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- P9: the clause missing from `stream_ready` (stated on the `ZlibInv` states `deflateParams` is entered in). -/
def DapNextOutHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ v owned m os sb so (nO : Val) (aO : Nat), ZlibInv prog gEnv m0 os0 v owned m os →
    ((sb, so), StreamKind.deflate) ∈ v.streams →
    readField? prog.tags m (.ptr sb so) "z_stream_s" "next_out" = some nO →
    readNatField? prog.tags m (.ptr sb so) "z_stream_s" "avail_out" = some aO → 0 < aO →
    ∀ b, PtrBlock nO = some b → ∀ p ∈ v.streams, p.1.1 ≠ b

theorem dap_postImp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (hP9 : DapNextOutHyp prog gEnv m0 os0) : DapPostImp prog gEnv m0 os0 userWrite := by
  intro v owned m os args ret m' os' hInv hcp hawt hpo
  obtain ⟨strm, a1, a2, rfl, _, ⟨b1, rfl⟩, ⟨b2, rfl⟩⟩ := argsWellTyped_3 hawt
  have hcp0 := hcp
  dsimp only [deflateParams_contract] at hcp
  rcases hpo with ⟨⟨⟨hos, _, strm1, lv1, st1, r, hargs, hret, hor⟩, strm2, mr, mb, hhd, heff, hnull, hfoot⟩, hErr⟩
  subst hos
  injection hargs with e1 _; subst e1
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  subst hret
  rcases hor with ⟨rfl, _, hmu⟩ | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', e, hinv0, hinv', hacc, hgz',
    hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, hpor, hfp, hspp, hnhl, hslk'⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h <;> first | exact False.elim (touchesBlock_nil b h) | exact h.elim),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), ?_,
      (fun key _ _ _ => by simp [Mem.readBytes, hmu.2 key.1]),
      hInv.roExt (MemUnchanged.roExt hmu)⟩
    dsimp only [deflateParams_contract]
    exact ⟨rfl, Or.inl rfl⟩
  · subst e
    rcases hcp with ⟨hsr, _⟩
    rcases hsr with hbad | ⟨⟨sb', so', hzp, hhas⟩, htc, hdisj, ⟨ti, hti⟩, ⟨to_, hto⟩, nI0, aI0, nO0, aO0, hni0,
      hai0, hno0, hao0, hrd, hwr, hsep⟩
    · cases hbad
    injection hzp with e1 e2; subst e1 e2
    rw [hni0] at hni; injection hni with e; subst nI0
    rw [hai0] at hai; injection hai with e; subst aI0
    rw [hno0] at hno; injection hno with e; subst nO0
    rw [hao0] at hao; injection hao with e; subst aO0
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | inflate _ | inflateBack _ => cases hk
    | deflate dw0 =>
    obtain ⟨hdw0, ⟨dt, hdt⟩, _⟩ := hsw_inv
    have e := deflateStateInv_unique_de hdw0 hinv0; subst e
    have hown : ∀ b ∈ dw0.ownedList, owned b := fun b hb => hsw_own b (by simpa [StreamWit.ownedList] using hb)
    have hfoot' := fun b hb => hfoot sb soff dw0 nO aO aO' rfl hinv0 hno0 hao0 hao' b hb
    obtain ⟨ad, had⟩ := hinv0.1.2.2.2.2.2.2.1
    have hacc' := hacc ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
    have hNBo : ∀ b, (aO' < aO ∧ PtrBlock nO = some b) → ¬ owned b := by
      rintro b ⟨hlt, hpb⟩ hob
      rcases hwr with h0 | ⟨_, hdj⟩
      · omega
      · exact hdj b hpb (Or.inl hob)
    have hNB : ∀ b, (aO' < aO ∧ PtrBlock nO = some b) →
        ¬ owned b ∧ (∀ p ∈ v.streams, p.1.1 ≠ b) ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw := by
      rintro b ⟨hlt, hpb⟩
      refine ⟨hNBo b ⟨hlt, hpb⟩, hP9 v owned m os' sb soff nO aO hInv hhas hno0 hao0 (by omega) b hpb, ?_⟩
      rcases hwr with h0 | ⟨⟨b5, o5, blk5, hp5, hb5, hrw5, _⟩, _⟩
      · omega
      · subst hp5; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact ⟨blk5, hb5, hrw5⟩
    have hInv' := dap_zlibInv hInv hhas hinv0 hinv' ⟨hacc'.2.2.2, hslk'⟩ htc heff hpor hfoot' hNB
      (hErr hInv.errnoReadable)
    have hnt : ∀ key k, (key, k) ∈ v.streams →
        ([Val.ptr sb soff, .int .i32 b1, .int .i32 b2][0]? ≠ some (.ptr key.1 key.2) ∨
          (match deflateParams_contract.paramTys[0]?.map CTy.unqual with
           | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
      intro key k hmem hne_or
      have hne : key ≠ (sb, soff) := by
        rcases hne_or with hne | hbad
        · intro heq; subst heq; exact hne rfl
        · dsimp only [deflateParams_contract, Option.map, CTy.unqual] at hbad; exact absurd rfl hbad
      by_cases hkb : key.1 = sb
      · have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init hInv.toAllProps).sizeEq
        rw [hsz]
        obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hmem)
        have hk0 : 0 ≤ key.2.toInt := hInv.streamsDisjoint.2.1 _ hmem
        have hblk_sb : m.blocks sb = some blk := hkb ▸ hblk
        obtain ⟨blk', hblk', hbytes⟩ := hpor.2 blk hblk_sb
        have hmeta : BlockMetaEq blk blk' := by
          obtain ⟨blk'', hblk'', h1, h2, h3, h4, h5⟩ := hpor.1 blk hblk_sb
          rw [hblk'] at hblk''; cases hblk''; exact ⟨h1, h2, h3, h4, h5⟩
        have hsep_k := hInv.streamsDisjoint.2.2 ((sb, soff), .deflate) hhas (key, k) hmem (Ne.symm hne)
        simp only [SeparatedSlices, DisjointByteRanges, Nat.reduceEqDiff, false_or] at hsep_k
        have hbytes' : ∀ i, key.2.toInt.toNat ≤ i → i < key.2.toInt.toNat + 112 → blk'.bytes i = blk.bytes i := by
          intro i h1 h2
          apply hbytes i
          rcases hsep_k with h | h | h
          · exact absurd hkb.symm h
          · right; omega
          · left; omega
        exact readBytes_eq_of_block_bytes_eq hblk (hkb ▸ hblk') hmeta hk0 hbytes'
      · have hnot_own : ¬ owned key.1 := by
          rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
          rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
        have hnt_k : ¬ TouchesBlock mr key.1 ∧ ¬ mb key.1 := by
          refine ⟨fun ht => ?_, fun hm => ?_⟩
          · rcases hfoot' key.1 (Or.inl ht) with heq | hm | hnb
            · exact hkb heq
            · exact hnot_own (hown _ hm)
            · exact (hNB key.1 hnb).2.1 (key, k) hmem rfl
          · rcases hfoot' key.1 (Or.inr hm) with heq | hmo | hnb
            · exact hkb heq
            · exact hnot_own (hown _ hmo)
            · exact (hNB key.1 hnb).2.1 (key, k) hmem rfl
        have hbeq : m'.blocks key.1 = m.blocks key.1 :=
          heff.2.2.1 key.1 (hInv.stream_blk_some hmem) hnt_k.1 hnt_k.2 id
        simp [Mem.readBytes, hbeq]
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r, mr, mb, (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff, fun b _ htm => ?_, (fun _ h => False.elim h), (fun _ ho => Or.inl ho), ?_,
      hnt, hInv'⟩
    · have htm' : TouchesBlock mr b ∨ mb b := by rcases htm with h | h | h; exact Or.inl h; exact Or.inr h; exact h.elim
      rcases hfoot' b htm' with rfl | hm | ⟨_, hpb⟩
      · right; right; left
        dsimp only [deflateParams_contract, writesStream, writes]
        exact ⟨.ptr b soff, List.mem_cons_self .., rfl⟩
      · exact Or.inl (hown b hm)
      · right; right; left
        dsimp only [deflateParams_contract, writesStream, writes]
        rw [hno0]
        exact ⟨nO, List.mem_cons_of_mem _ (List.mem_cons_self ..), hpb⟩
    · dsimp only [deflateParams_contract]
      have hrdT : ∀ (p : Val) n b, PtrBlock p = some b → m'.blocks b = m.blocks b → Readable m p n → Readable m' p n := by
        rintro p n b hpb heq ⟨b1, o1, blk1, rfl, hb1, hin, hby⟩
        simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        exact ⟨b1, o1, blk1, rfl, heq.trans hb1, hin, hby⟩
      have hwrT : ∀ (p : Val) n b, PtrBlock p = some b → m'.blocks b = m.blocks b → Writable m p n → Writable m' p n := by
        rintro p n b hpb heq ⟨b1, o1, blk1, rfl, hb1, hp, hin⟩
        simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        exact ⟨b1, o1, blk1, rfl, heq.trans hb1, hp, hin⟩
      have hstO : owned dw0.stBid := hown _ (by simp [DeflateWitness.ownedList])
      obtain ⟨_, _, sblk, hpt, hsb, hrw, hin, hal⟩ := htc; cases hpt
      obtain ⟨blk', hb', ms, ma, mp, _, mbs⟩ := hpor.1 sblk hsb
      refine ⟨rfl, Or.inr ⟨⟨sb, soff, blk', rfl, hb', mp.trans hrw, ?_, ?_⟩, hacc'.1, hacc'.2.1,
        hinv'.1.2.2.1.trans hinv0.1.2.2.1.symm, nI, nI', aI, aI', nO, nO', aO, aO', hni0, hai0, hni', hai', hno0, hao0,
        hno', hao', hle1, hle2, ?_, ?_, ?_, ?_, dw0.stBid, fun h => hnot_sb (by
          simp only [PtrBlock, Option.some.injEq] at h; rw [h]; exact hstO), hinv'.1.2.2.1, hgz'⟩⟩
      · unfold Mem.inBounds at hin ⊢; rw [ms]; exact hin
      · unfold Mem.isAligned at hal ⊢; rw [mbs]; exact hal
      · by_cases he : aI' = aI
        · rw [h19 he]
        · obtain ⟨ib, ioff, a, b, _⟩ := h20 (by omega)
          rw [a, b]; rfl
      · by_cases he : aO' = aO
        · rw [h21 he]
        · obtain ⟨ob, ooff, a, b, _⟩ := h22 (by omega)
          rw [a, b]; rfl
      · by_cases he : aI' = aI
        · subst he; rw [h19 rfl]
          rcases hrd with h0 | ⟨hr1, hdj⟩
          · exact Or.inl h0
          · by_cases hz : aI' = 0
            · exact Or.inl hz
            right
            by_cases hltO : aO' < aO
            · obtain ⟨ob, ooff, hnOb, _, _, hporO, _⟩ := h22 hltO
              obtain ⟨b1, o1, blk1, hp1, hb1, _⟩ := id hr1
              subst hp1
              rw [hnOb] at hsep
              exact readable_of_preservesOutsideRange hr1 hporO
                (fun hne => hfp.1 b1 (by simp [hb1]) (by
                  rintro (h1 | h1 | ⟨_, hpb⟩)
                  · exact hdj b1 rfl (Or.inr (by rw [h1]; rfl))
                  · exact hdj b1 rfl (Or.inl (hown _ h1))
                  · rw [hnOb] at hpb; simp only [PtrBlock, Option.some.injEq] at hpb; exact hne hpb.symm))
                hsep
            · obtain ⟨b1, o1, blk1, hp1, hb1, _⟩ := id hr1
              refine hrdT nI _ b1 (by rw [hp1]; rfl) (hfp.1 b1 (by simp [hb1]) ?_) hr1
              rintro (h1 | h1 | ⟨hlt, _⟩)
              · exact hdj b1 (by rw [hp1]; rfl) (Or.inr (by rw [h1]; rfl))
              · exact hdj b1 (by rw [hp1]; rfl) (Or.inl (hown _ h1))
              · exact hltO hlt
        · obtain ⟨_, _, _, _, c⟩ := h20 (by omega)
          exact c
      · by_cases he : aO' = aO
        · subst he; rw [h21 rfl]
          rcases hwr with h0 | ⟨hw1, hdj⟩
          · exact Or.inl h0
          · right
            obtain ⟨b1, o1, blk1, hp1, hb1, _⟩ := id hw1
            refine hwrT nO _ b1 (by rw [hp1]; rfl) (hfp.1 b1 (by simp [hb1]) ?_) hw1
            rintro (h1 | h1 | ⟨hlt, _⟩)
            · exact hdj b1 (by rw [hp1]; rfl) (Or.inr (by rw [h1]; rfl))
            · exact hdj b1 (by rw [hp1]; rfl) (Or.inl (hown _ h1))
            · omega
        · obtain ⟨_, _, _, _, _, _, c⟩ := h22 (by omega)
          exact c

end Zlib.Proof.DeflateApiParams
