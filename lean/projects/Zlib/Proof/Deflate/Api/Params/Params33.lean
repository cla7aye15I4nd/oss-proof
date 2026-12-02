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

private theorem dap_args_map_void_rev (args : List Val) :
    match args.reverse with
    | [] => args = []
    | last :: revInit => revInit.reverse.map (fun v => (v, CTy.void)) ++ [(last, CTy.void)] =
        args.map (fun v => (v, CTy.void)) := by
  split
  · rename_i hr; have := congrArg List.reverse hr; simpa using this
  · rename_i last revInit hr
    have hrev : args = revInit.reverse ++ [last] := by have := congrArg List.reverse hr; simpa using this
    rw [hrev, List.map_append, List.map_singleton]

private theorem dap_callState_bridge
    {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState} {fnName : String}
    {args : List Val} {s0 : Sem.RunState}
    {protoRetTy : CTy} {protoParamTys : List CTy} {variadic : Bool}
    (hproto : prog.fnProtos fnName = some (protoRetTy, protoParamTys, variadic))
    (hcs : Zlib.Spec.callState prog gEnv m os fnName args = some s0) :
    Sem.stepDet prog Zlib.Spec.zlibPointerConfig s0 =
      some (.callFn fnName (CTy.fnPtr protoRetTy protoParamTys variadic)
        (args.map (fun v => (v, CTy.void))) [] .returnVal gEnv [] m os (.stop protoRetTy)) := by
  unfold Zlib.Spec.callState at hcs
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
  have hm := dap_args_map_void_rev args
  cases hr : args.reverse with
  | nil => simp only [hr] at hcs hm; cases hcs; rw [hm]; rfl
  | cons last revInit => simp only [hr] at hcs hm; cases hcs; rw [← hm]; unfold Sem.stepDet; simp only []

private theorem dap_simple_cast_ok {ty : CTy} (h : IsSimpleParamTy ty) :
    match ty.unqual with
    | .void | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ | .vaList => True
    | _ => False := by
  unfold IsSimpleParamTy at h
  cases hu : ty.unqual <;> simp [hu] at h <;> trivial

/-- Lift any terminating `FrozenCallSpec` directly to `Zlib.Spec.ContractSafe` over an arbitrary
invariant `Inv` (including `ZlibInv` or `ZlibInvSafe`) using `CallSpec.sound` + `LocalEffect`! -/
theorem dap_to_contractSafe_inv
    {prog : Prog} {gEnv : Env} {ext : ExtHandler} {userWrite : BlockSet}
    {Inv : ClientView → BlockSet → Mem → OSState → Prop}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (fspec : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig ext fn Pre Post)
    {c : FnContract Zlib.Spec.ClientView}
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hempty_inv : ∀ v' owned' m' os', Inv v' owned' m' os' → v'.isEmpty → ∀ b, ¬ owned' b)
    (hpreImp : ∀ v owned m os args,
      Inv v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      Pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      Inv v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ b k, (b, k) ∈ v.streams → c.modSet prog.tags owned v m args b →
        (match c.paramTys[0]?.map CTy.unqual with
         | some (.ptr inner) => match inner.unqual with | .structTy "z_stream_s" => true | _ => false
         | _ => false) ∧
        args[0]?.bind PtrBlock = some b) →
      Post m os args ret m' os' →
      ∃ cv,
        (if fn.retTy.isVoid = true then cv = .void else Sem.castVal m' fn.retTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnedFresh m owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          Inv v' owned' m' os') :
    Zlib.Spec.ContractSafe prog gEnv ext Inv userWrite c := by
  intro v owned m os args s0 hInv hcp hawt _ hmodS hcs
  have hawt' : Zlib.Spec.ArgsWellTyped prog c.paramTys false args := by simpa [hnonvar.1] using hawt
  have hd := dap_callState_bridge hproto hcs
  rw [← hname, ← fspec.sym_eq] at hd
  have hmapTy : (fn.params.map (·.ty)).map CTy.unqual = c.paramTys.map CTy.unqual := by
    simpa [List.map_map, Function.comp_def] using hptys
  have hco : Sem.coerceCallArgs m fspec.spec.paramTys fspec.spec.variadic (args.map (·, .void)) = some args := by
    rw [fspec.paramTys_eq, fspec.variadic_eq, hnonvar.2]
    exact coerceCallArgs_of_argsWellTyped hmapTy (argsWellTyped_to_haveCTy hawt') (fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact dap_simple_cast_ok (hsimple q hq))
  let Q : Val → Mem → OSState → Prop := fun cv m' os' =>
    ∃ owned' v',
      c.post prog.tags owned v m args cv m' v' ∧
      Inv v' owned' m' os' ∧
      OwnedFresh m owned owned' ∧
      OSStepPreserved m os os' ∧
      FramePreserved m m' (fun b =>
        owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
        userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
      NoHeapLeak m m' owned' ∧
      (v'.isEmpty → ∀ b, ¬ owned' b)
  have hwp : C99.Proof.WPTerm prog Zlib.Spec.zlibPointerConfig ext Q s0 := by
    refine fspec.spec.sound hd
      (by rw [fspec.retTy_eq, fspec.variadic_eq, hnonvar.2]; rfl)
      (by rw [fspec.paramTys_eq])
      hco
      (by rw [fspec.pre_eq]; exact hpreImp v owned m os args hInv hcp hawt')
      (fun ret m' os' hpo => ?_)
    rw [fspec.post_eq] at hpo
    obtain ⟨cv, hcv, mr, mb, alloced, freed, owned', v', heff, hmut_ok, hown_alloc, hownf, hpost, hInv'⟩ :=
      hpostImp v owned m os args ret m' os' hInv hcp hawt' hmodS hpo
    have hq : Q cv m' os' := by
      refine ⟨owned', v', hpost, hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
        ?_, OSLocalEffect.to_noHeapLeak heff hown_alloc, hempty_inv v' owned' m' os' hInv'⟩
      refine OSLocalEffect.to_framePreserved heff (fun b hsome hna => ⟨?_, ?_, ?_, ?_, ?_⟩)
        (fun b _ hna ha => hna (Or.inr (Or.inl (hown_alloc b ha))))
      · exact fun htr => hna (hmut_ok b hsome (Or.inl htr))
      · exact fun hmb => hna (hmut_ok b hsome (Or.inr (Or.inl hmb)))
      · exact fun hfr => hna (hmut_ok b hsome (Or.inr (Or.inr hfr)))
      · exact fun herr => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr)))))
      · exact fun hstr => False.elim (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr)))))))
    have hdet_ret : Sem.stepDet prog Zlib.Spec.zlibPointerConfig
        (.running (.expr (.ret (.rval ret fspec.spec.retTy) []) .returnVal []) gEnv [] m' os' (.stop fn.retTy)) =
        some (.next (.returned cv m' os')) := by
      unfold Sem.stepDet; dsimp only [bind, Option.bind]
      by_cases hv : fn.retTy.isVoid = true
      · simp only [hv, ↓reduceIte] at hcv; subst hcv
        simp only [Sem.Cont.topRetTy, hv, ↓reduceIte, Sem.unwindReturn, freeStack_nil]
      · have hnv : fn.retTy.isVoid = false := Bool.eq_false_iff.mpr hv
        simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hcv
        simp only [Sem.Cont.topRetTy, hnv, Bool.false_eq_true, ↓reduceIte, Sem.unwindReturn,
          hcv, Option.map_some, freeStack_nil]
    exact C99.Proof.WPTerm.of_det hdet_ret (.returned hq)
  exact ⟨hwp.safe, fun _ => hwp.terminatesSafely, fun _ _ _ hstar => hwp.post hstar⟩

theorem dap_postImp_mod {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (v : ClientView) (owned : BlockSet) (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem)
    (os' : OSState) (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hcp : deflateParams_contract.pre prog.tags owned v m args)
    (hawt : Zlib.Spec.ArgsWellTyped prog deflateParams_contract.paramTys false args)
    (hmodS : ∀ b k, (b, k) ∈ v.streams → deflateParams_contract.modSet prog.tags owned v m args b →
      (match deflateParams_contract.paramTys[0]?.map CTy.unqual with
       | some (.ptr inner) => match inner.unqual with | .structTy "z_stream_s" => true | _ => false
       | _ => false) ∧
      args[0]?.bind PtrBlock = some b)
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
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), ?_, hInv.roExt (MemUnchanged.roExt hmu)⟩
    dsimp only [deflateParams_contract]
    exact ⟨rfl, Or.inl rfl⟩
  · subst e
    rcases hcp with ⟨hsr, _⟩
    rcases hsr with hbad | ⟨⟨sb0, hz⟩, ⟨sb', hpb, hhas⟩, htc, hdisj, ⟨ti, hti⟩, ⟨to_, hto⟩, nI0, aI0, nO0, aO0, hni0,
      hai0, hno0, hao0, hrd, hwr, hsep⟩
    · cases hbad
    injection hz with e1 e2; subst e1 e2
    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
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
    have hfoot' := fun b hb => hfoot sb 0 dw0 nO aO aO' rfl hinv0 hno0 hao0 hao' b hb
    obtain ⟨ad, had⟩ := hinv0.1.2.2.2.2.2.2.1
    have hacc' := hacc ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
    have hNBo : ∀ b, (aO' < aO ∧ PtrBlock nO = some b) → ¬ owned b := by
      rintro b ⟨hlt, hpb⟩ hob
      rcases hwr with h0 | ⟨_, hdj⟩
      · omega
      · exact hdj b hpb (Or.inl hob)
    have hNB : ∀ b, (aO' < aO ∧ PtrBlock nO = some b) →
        ¬ owned b ∧ (∀ p ∈ v.streams, p.1 ≠ b) ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw := by
      rintro b ⟨hlt, hpb⟩
      refine ⟨hNBo b ⟨hlt, hpb⟩, (fun p hp heq => by
        obtain ⟨_, h2⟩ := hmodS p.1 p.2 hp (by
          dsimp only [deflateParams_contract, writesStream, writes]
          rw [hno0]; exact ⟨nO, List.mem_cons_of_mem _ (List.mem_cons_self ..), heq ▸ hpb⟩)
        simp only [List.getElem?_cons_zero, Option.bind_some, PtrBlock, Option.some.injEq] at h2
        rcases hwr with h0 | ⟨_, hdj⟩
        · omega
        · exact hdj b hpb (Or.inr (by rw [← heq, ← h2]; rfl))), ?_⟩
      rcases hwr with h0 | ⟨⟨b5, o5, blk5, hp5, hb5, hrw5, _⟩, _⟩
      · omega
      · subst hp5; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact ⟨blk5, hb5, hrw5⟩
    have hInv' := dap_zlibInv hInv hhas hinv0 hinv' ⟨hacc'.2.2.2, hslk'⟩ htc heff hfoot' hNB
      (hErr hInv.errnoReadable)
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r, mr, mb, (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff, fun b _ htm => ?_, (fun _ h => False.elim h), (fun _ ho => Or.inl ho), ?_,
      hInv'⟩
    · have htm' : TouchesBlock mr b ∨ mb b := by rcases htm with h | h | h; exact Or.inl h; exact Or.inr h; exact h.elim
      rcases hfoot' b htm' with rfl | hm | ⟨_, hpb⟩
      · right; right; left
        dsimp only [deflateParams_contract, writesStream, writes]
        exact ⟨.ptr b 0, List.mem_cons_self .., rfl⟩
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
      refine ⟨rfl, Or.inr ⟨⟨sb, 0, blk', rfl, hb', mp.trans hrw, ?_, ?_⟩, hacc'.1, hacc'.2.1,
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
  dap_to_contractSafe_inv (deflateParamsSpec h userExt fd hSym) rfl ⟨rfl, rfl⟩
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
