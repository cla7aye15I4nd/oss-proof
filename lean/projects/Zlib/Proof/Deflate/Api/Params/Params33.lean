import Zlib.Proof.Deflate.Api.Params.Params32

/-!
# `deflateParams`: P9 discharged (`Zlib.Proof.DeflateApiParams33`)

`ContractSafe` hands every call the premise that the only live stream block in the contract's `modSet`
(`writesStream … .deflate = writes [strm, next_out]`) is the stream argument's own block.  With `StreamReady`
(`next_out` disjoint from `strm`'s block when `avail_out ≠ 0`) this excludes `next_out` aliasing another live
stream.  `dap_to_contractSafe_inv` is `FrozenCallSpec.to_contractSafe_inv` passing that premise to `postImp`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dap_postImp_mod {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (v : ClientView) (owned : BlockSet) (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem)
    (os' : OSState) (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hcp : deflateParams_contract.pre prog.tags owned v m args)
    (hawt : Zlib.Spec.ArgsWellTyped prog deflateParams_contract.paramTys false args)
    (hmodS : StreamCallGuard prog.tags owned v m deflateParams_contract args)
    (hpo : DapPostE prog gEnv m0 os0 m os args ret m' os') :
    ∃ cv,
      (if deflateTU_fn_deflateParams.retTy.isVoid = true then cv = .void
        else Sem.castVal m' deflateTU_fn_deflateParams.retTy ret = some cv) ∧
      ∃ mr mb alloced freed owned' v',
        OSLocalEffect m m' os os' mr mb alloced freed ∧
        (∀ b, (m.blocks b).isSome = true →
          (TouchesBlock mr b ∨ mb b ∨ freed b) →
          owned b ∨ owned' b ∨ deflateParams_contract.modSet prog.tags owned v m args b ∨
          userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        (∀ b, alloced b → owned' b) ∧
        OwnedFresh m owned owned' ∧
        deflateParams_contract.post prog.tags owned v m args cv m' v' ∧
        (∀ key k, (key, k) ∈ v.streams →
          (args[0]? ≠ some (.ptr key.1 key.2) ∨
            (match deflateParams_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
        ZlibInv prog gEnv m0 os0 v' owned' m' os' := by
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
      refine ⟨hNBo b ⟨hlt, hpb⟩, (fun p hp heq => by
        obtain ⟨_, h2⟩ := hmodS p.1 p.2 hp (by
          dsimp only [deflateParams_contract, writesStream, writes]
          rw [hno0]; exact ⟨nO, List.mem_cons_of_mem _ (List.mem_cons_self ..), heq ▸ hpb⟩)
        rcases h2 with harg | ⟨target, htar, _, _, hdp, _⟩
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at harg
          rcases hwr with h0 | ⟨_, hdj⟩
          · omega
          · exact hdj b hpb (Or.inr (by rw [← heq, ← harg.1]; rfl))
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at htar; subst htar
          rcases hdp (by simp [deflateParams_contract]) with hav0 | hno_ne
          · rw [hao0] at hav0; injection hav0 with hav0; omega
          · rw [hno0] at hno_ne; exact hno_ne (by simpa [heq] using hpb)), ?_⟩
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


/-- The `deflateParams_safe` field of `FrozenDeflateExportSpecs`; remaining: `fd`, `DapSymHyp`. -/
theorem deflateParams_safe_final_sym {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (hSym : DapSymHyp prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  dap2_to_contractSafe_inv (deflateParamsSpec h userExt fd hSym) rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_deflateParams rfl
    (fun p hp => by
      simp [deflateTU_fn_deflateParams] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => dap_preImp v owned m os args hInv hcp hawt)
    (fun v owned m os args ret m' os' hInv hcp hawt hmodS hpo =>
      dap_postImp_mod v owned m os args ret m' os' hInv hcp hawt hmodS hpo)

/-- P2 is clause I5 of the frozen rest predicate. -/
theorem dap_symClause_of_slack {tags : TypeEnv} {gEnv : Env} {m : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strm dw) (hslk : DeflateRestSlack tags m dw) : DapSymClause tags m dw := by
  intro sn ss bs h1 h2 h3
  obtain ⟨_, se, _, _, lv, bv, ma, pl, ml, st, lf, _, q2, _, _, q5, q6, q7, q8, q9, q10, q11⟩ := dap_core_reads hinv.1
  exact (hslk sn se ss bs lv bv ma pl ml st lf h1 q2 h2 h3 q5 q6 q7 q8 q9 q10 q11).2.2.2.2.1

/-- `DapSymHyp` (P2) discharged: I5 from `DeflateParamsPre`'s rest predicate at the entry and from
`deflate`'s post at its exit. -/
theorem dapSymHyp_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : DapSymHyp prog gEnv m0 os0 := by
  refine ⟨fun m os sb soff lv st dw hpre hinv => ?_, fun mc os sb soff r m1 dw hpoW hinv1 => ?_⟩
  · exact dap_symClause_of_slack hinv (dap_pre_slack ((dap_pre_iff (fl := lv)).1 hpre) hinv)
  · obtain ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩ := hpoW.1
    injection hargs with eh _; subst eh
    rcases hor with ⟨hbad, _⟩ | ⟨_, _, dw', _, _, _, _, _, _, _, _, _, _, e, _, hinv', _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslk'⟩
    · cases hbad
    have e3 := deflateStateInv_unique_de hinv' hinv1; subst e3
    exact dap_symClause_of_slack hinv1 hslk'

/-- The `deflateParams_safe` field of `FrozenDeflateExportSpecs`; remaining: only `fd`, `deflate`'s internal spec
(frozen `DeflatePre` → `FrozenDeflatePost`: the type of `DeflateMain.deflateSpecWFD` / `FrozenDeflateExportSpecs.deflate`). -/
theorem deflateParams_safe_final {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (fd : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  deflateParams_safe_final_sym h fd dapSymHyp_proved

end Zlib.Proof.DeflateApiParams
