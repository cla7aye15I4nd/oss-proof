import Zlib.Proof.Deflate.Init.Init2Safe

/-!
# `deflateInit_`: corrected post and public API safety (`Zlib.Proof.DeflateInitSafe`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Corrected post for `deflateInit_` (now the frozen `FrozenDeflateInitPost`). -/
abbrev DeflateInitPost2 := @FrozenDeflateInitPost

theorem deflateInitPost2_of_init2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {strmPtr ver rv : Val} {level ss : BitVec IntKind.i32.bits}
    (hpo : DeflateInit2Post2 prog gEnv m0 os0 m os
      [strmPtr, .int .i32 level, .int .i32 (BitVec.ofInt IntKind.i32.bits 8),
       .int .i32 (BitVec.ofInt IntKind.i32.bits 15), .int .i32 (BitVec.ofInt IntKind.i32.bits 8),
       .int .i32 0, ver, .int .i32 ss] rv m' os') :
    DeflateInitPost2 prog gEnv m0 os0 m os [strmPtr, .int .i32 level, ver, .int .i32 ss] rv m' os' :=
  ⟨deflateInitPost_of_init2 hpo.1, fun sp r hhd hr => hpo.2 sp r hhd hr⟩

noncomputable def deflateInitSpecs2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (userExt : ExtHandler)
    (f2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2Post2 prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) f2.spec

theorem deflateInit_vcFn2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (f2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2Post2 prog gEnv m0 os0)) :
    vcFn prog zlibPointerConfig (deflateInitSpecs2 userExt f2)
      deflateTU_fn_deflateInit_ deflateInitAnn
      (DeflateInitPre prog gEnv m0 os0) (DeflateInitPost2 prog gEnv m0 os0) := by
  have hsym : f2.spec.sym = "deflateInit2_" := f2.sym_eq
  have hctr : (deflateInitSpecs2 userExt f2).toContracts "deflateInit2_" = some f2.spec.toCallContract := by
    dsimp only [deflateInitSpecs2]; rw [SpecEnv.toContracts_apply, ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, level, ss, ver, rfl, hver, hst⟩
  dsimp only [deflateTU_fn_deflateInit_, deflateInitAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateInit_, List.nil_append, h.globalEnv_eq]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk,
    vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateInit2_ ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, f2.retTy_eq.symm, by rw [f2.paramTys_eq], f2.variadic_eq.symm, ?_⟩
  vc_steps
  have hstrm_ne : strmPtr ≠ .undef := by rcases hst with rfl | ⟨sb, so, rfl, _⟩ <;> exact Val.noConfusion
  have hver_ne : ver ≠ .undef := by rcases hver with rfl | ⟨vb, voff, len, rfl, _⟩ <;> exact Val.noConfusion
  refine ⟨hstrm_ne, hver_ne, ?_⟩
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  vc_steps
  have hco : Sem.coerceCallArgs m f2.spec.paramTys f2.spec.variadic
      [(strmPtr, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr),
        (Val.int IntKind.i32 level, CTy.int IntKind.i32),
        (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8), CTy.int IntKind.i32),
        (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 15), CTy.int IntKind.i32),
        (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8), CTy.int IntKind.i32),
        (Val.int IntKind.i32 0, CTy.int IntKind.i32), (ver, (CTy.int IntKind.i8).const_.ptr),
        (Val.int IntKind.i32 ss, CTy.int IntKind.i32)] =
      some [strmPtr, .int .i32 level, .int .i32 (BitVec.ofInt IntKind.i32.bits 8),
        .int .i32 (BitVec.ofInt IntKind.i32.bits 15), .int .i32 (BitVec.ofInt IntKind.i32.bits 8),
        .int .i32 0, ver, .int .i32 ss] := by
    rw [f2.paramTys_eq, f2.variadic_eq]
    rcases hst with rfl | ⟨sb, so, rfl, _⟩ <;> rcases hver with rfl | ⟨vb, voff, len, rfl, _⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, deflateTU_fn_deflateInit2_,
        dinit_cast, dinit_cast0] <;> exact ⟨rfl, rfl, rfl⟩
  rw [hco]; dsimp only; rw [f2.pre_eq]
  refine ⟨⟨hlib, strmPtr, level, _, _, _, _, ss, ver, rfl, hver, hst⟩, ?_⟩
  intro rv m' os' hpo
  rw [f2.post_eq] at hpo
  have hp := deflateInitPost2_of_init2 hpo
  obtain ⟨_, _, _, _, _, _, r, _, hret, _⟩ := hp.1.1
  subst hret
  vc_steps
  exact hp

noncomputable def deflateInitSpec2X {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (f2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2Post2 prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit_
      (DeflateInitPre prog gEnv m0 os0) (DeflateInitPost2 prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateInitSpecs2 userExt f2)
    deflateTU_fn_deflateInit_ deflateInitAnn
    (DeflateInitPre prog gEnv m0 os0) (DeflateInitPost2 prog gEnv m0 os0)
    h.prog_fns_deflateInit_ deflateInitAnn_erase
    (fun p hp => by
      simp [deflateTU_fn_deflateInit_] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inl rfl) ?heff ?ext ?mono ?drop (deflateInit_vcFn2 h userExt f2)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨_, strm0, _, _, _, rfl, _, hst0⟩ ⟨⟨_, strm1, mr, mb, alloced, hhd, heff, htouch, _⟩, _⟩
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    refine ⟨mr, mb, alloced, (fun _ => False), heff, fun x hx => ⟨?_, ?_⟩⟩
    · intro ht; have hpb := htouch x (Or.inl ht)
      rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
      · simp [PtrBlock] at hpb
      · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx
    · intro hm; have hpb := htouch x (Or.inr hm)
      rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
      · simp [PtrBlock] at hpb
      · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx
  case ext =>
    rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hfroz, htot⟩
    refine ⟨frozenDeflateInitPost_ext hle hblks hfroz, fun sp r hhd hr => (htot sp r hhd hr).imp ?_ ?_⟩
    · rintro ⟨hr0, sb, so, dw, hsp0, ht1, ht2, hinv, heff0, hslk0⟩
      subst hsp0
      exact ⟨hr0, sb, so, dw, rfl, (readNatField?_congr_block prog.tags (hblks sb)).trans ht1,
        (readNatField?_congr_block prog.tags (hblks sb)).trans ht2,
        Zlib.Proof.TreesCore.deflateStateInv_congr_all hblks hinv, heff0.post_ext hle hblks,
        hslk0.congr_block (hblks _)⟩
    · rintro ⟨hne0, hnull, hptr⟩
      exact ⟨hne0, fun hn => (hnull hn).post_ext hle hblks, fun sb so hp =>
        ⟨(hptr sb so hp).1.post_ext hle hblks,
         fun fld hf => by
           have := (hptr sb so hp).2.1 fld hf
           rw [hp] at this ⊢; rw [readField?_congr_block prog.tags (hblks sb)]; exact this,
         by
           have := (hptr sb so hp).2.2
           rw [hp] at this ⊢; rw [readField?_congr_block prog.tags (hblks sb)]
           exact this⟩⟩
  case mono => exact fun hslot hpre => deflateInitPre_stack_ext hslot hpre
  case drop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk hpre ⟨hfroz, htot⟩
    have hfd := frozenDeflateInitPost_stack_drop hslot hstk hpre hfroz
    rcases hpre with ⟨_, strm0, _, _, _, rfl, _, hst0⟩
    have hos_eq : os' = os := hfroz.1.1; subst hos_eq
    refine ⟨hfd, fun sp r hhd hr => ?_⟩
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    exact (htot strm0 r rfl hr).imp
      (fun ⟨hr0, sb, so, dw, hsp0, ht1, ht2, hinv_a, heff0, hslk0⟩ => by
        subst hsp0
        rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hp2
        have hnot_sb := hslot.not_mem_of_some hsb0
        have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
        exact ⟨hr0, sb, so, dw, rfl,
          (readNatField?_congr_block prog.tags hdsb).trans ht1,
          (readNatField?_congr_block prog.tags hdsb).trans ht2,
          Zlib.Proof.TreesCore.stackSlotExt_drop_deflateStateInv hslot hstk hnot_sb hinv_a,
          heff0.post_drop hslot (fun _ _ h => False.elim h), by
            have hst_nm : dw.stBid ∉ bs := fun hm => by
              obtain ⟨b0, hb0, hk0⟩ := hslot.is_stack _ hm
              have hb1 := hstk _ hm b0 hb0 hk0
              obtain ⟨stb, hstb, hstk', _⟩ := hinv_a.1.2.1
              rw [hb1] at hstb; cases hstb; rw [hk0] at hstk'; cases hstk'
            exact hslk0.congr_block (dropBlks_blocks_not_mem m_after bs hst_nm)⟩)
      (fun ⟨hne0, hnull, hptr⟩ =>
        ⟨hne0, fun hn => (hnull hn).post_drop hslot (fun _ _ h => False.elim h),
          fun sb so hp => by
            have hnot : sb ∉ bs := by
              rcases hst0 with hbad | ⟨sb', so', hpt, ⟨b2, o2, sblk0, hp2, hsb0, _⟩, _⟩
              · rw [hp] at hbad; cases hbad
              · have e : sb = b2 := (Val.ptr.inj (hp.symm.trans hp2)).1
                rw [e]; exact hslot.not_mem_of_some hsb0
            subst hp
            have hd := dropBlks_blocks_not_mem m_after bs hnot
            have hc := hslot.agree sb hnot
            refine ⟨(hptr sb so rfl).1.post_drop hslot (fun _ _ h => False.elim h), fun fld hf => ?_, ?_⟩
            · rw [readField?_congr_block prog.tags hd, (hptr sb so rfl).2.1 fld hf,
                readField?_congr_block prog.tags hc]
            · rw [readField?_congr_block prog.tags hd, ← readField?_congr_block prog.tags hc]
              exact (hptr sb so rfl).2.2⟩)

theorem deflateInit__safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hvc : DeflateInit2VC2 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit__contract := by
  refine (deflateInitSpec2X h userExt (deflateInit2Spec2 h userExt hvc)).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateInit_ rfl
    (fun p hp => by
      simp [deflateTU_fn_deflateInit_] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, lv, ver, ss, rfl, _, ⟨lvB, rfl⟩, _, ⟨ssB, rfl⟩⟩ := argsWellTyped_4 hawt
      rcases hcp with ⟨hisr, hver⟩
      refine ⟨hInv.toLibGlobalsOk, strm, lvB, ssB, ver, rfl, hver, hisr.imp id ?_⟩
      rintro ⟨htc, _, _, hza, hzf⟩
      rcases id htc with ⟨sb, so, _, rfl, _⟩
      obtain ⟨hm0_none, hne_err⟩ := Zlib.Proof.InflateSyncCopy.zStream_cell_fresh_m0 h hInv htc
      exact ⟨sb, so, rfl, htc, hm0_none, hne_err, ⟨.null, hza, Or.inl rfl⟩, ⟨.null, hzf, Or.inl rfl⟩⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, lv, ver, ss, rfl, _, ⟨lvB, rfl⟩, _, ⟨ssB, rfl⟩⟩ := argsWellTyped_4 hawt
  rcases hpo with ⟨⟨⟨hos_eq, _, strm1, _, _, _, r, hargs1, rfl, _, hor⟩, _⟩, htot⟩
  subst os'
  have hs1 : strm1 = strm := by injection hargs1 with h1; exact h1.symm
  subst hs1
  rcases htot strm1 r rfl rfl with
    ⟨hr0, sb, so, dw, rfl, htin, htout, hinv0, heff0, hslk0⟩ | ⟨hne0, hnull_eff, hptr_eff⟩
  · rcases hor with ⟨_, sb', so', dw', hpt, hsbn, hnone, hfresh, hinv', hacc, hgz, _, h4f, _, _, _, _⟩ | ⟨hbad, _⟩
    · injection hpt with h1 h2; subst h1 h2
      have := deflateStateInv_unique_de hinv' hinv0; subst this
      have hr0_bv : r = 0 := BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr0]; rfl)
      subst hr0_bv
      rcases hcp.1 with hbad | ⟨htc0, hdisj0, hsep_st, _, _⟩
      · cases hbad
      have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
      have hso0 : 0 ≤ so.toInt := by
        rcases htc0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
      have heff_dw : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun b => b ∈ dw'.ownedList)
          (fun _ => False) := by simpa using heff0
      have hdw_fresh : ∀ b ∈ dw'.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
          b ≠ os0.errnoBlk ∧ b ≠ sb := fun b hb =>
        ⟨hnone b hb, (hfresh b hb).1, (hfresh b hb).2, fun e => hsbn (e ▸ hb)⟩
      have hsep112 : ∀ key k, (key, k) ∈ v.streams → SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112 := by
        intro key k hmem
        have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
        simpa only [hsz] using hsep_st (key, k) hmem
      obtain ⟨owned', hown_iff, hownf, hInv'⟩ :=
        ZlibInv.add_deflate_stream hInv hsep112 htc0 hsb_not_own hinv0 hacc.2.2.2 hslk0 hdw_fresh heff_dw
      have htc' : TypedCell prog.tags m' (.ptr sb so) (.structTy "z_stream_s") := by
        rcases htc0 with ⟨_, _, sblk0, hp, hsb0, hp0, hin0, hal0⟩; cases hp
        obtain ⟨sblk', hsb, hmeta, _⟩ := heff_dw.2.2.2.1 sb sblk0 hsb0 (Or.inl ⟨_, .head _, rfl⟩) id
        exact ⟨sb, so, sblk', rfl, hsb, hmeta.2.2.1.trans hp0,
          by simpa [Mem.inBounds, hmeta.1] using hin0, by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal0⟩
      obtain ⟨stblk', hst', hstk', _⟩ := hinv0.1.2.1
      have hsip : StreamInitPost prog.tags m m' (.ptr sb so) true :=
        ⟨htc', htin, htout, h4f, dw'.stBid, stblk', hnone _ (by simp [DeflateWitness.ownedList]), hst', hstk',
          hinv0.1.2.2.1, hgz⟩
      refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun b => b ∈ dw'.ownedList), (fun _ => False),
        owned', v.addStream (.ptr sb so) .deflate,
        LocalEffect.to_osLocalEffect heff_dw,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h' | h'
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h'
          · exact False.elim h'),
        (fun b ha => (hown_iff b).mpr (Or.inr ha)), hownf, ?_, hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
      simp only [Zlib.Deflate.deflateInit__contract,
        show (Int32.ofBitVec (0 : BitVec IntKind.i32.bits) == 0) = true from rfl, ↓reduceIte]
      exact ⟨trivial, Or.inr hsip⟩
    · exact absurd hr0 hbad
  · have hr_ne0 : Int32.ofBitVec r ≠ 0 := fun h0 => hne0 (by
      have hbv0 : r = 0 := congrArg Int32.toBitVec h0
      dsimp only [IntKind.bits] at *; rw [hbv0]; rfl)
    have hr_beq : (Int32.ofBitVec r == 0) = false := beq_false_of_ne hr_ne0
    rcases hcp.1 with rfl | ⟨htc0, hdisj0, hsep_st, _, _⟩
    · have heff_n := hnull_eff rfl
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_n,
        (fun b _ htm => by
          rcases htm with h' | h' | h'
          · exact False.elim (touchesBlock_nil b h')
          · exact False.elim h'
          · exact False.elim h'),
        (fun _ h' => False.elim h'), (fun _ ho => Or.inl ho),
        by simp only [Zlib.Deflate.deflateInit__contract, hr_beq, Bool.false_eq_true, ↓reduceIte]
           exact ⟨trivial, Or.inl hr_ne0⟩,
        hInv.roExt (le_roExt_empty_i2 heff_n),
        fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
    · obtain ⟨sb, so, sblk0, rfl, hsb0, hp0, hin0, _⟩ := htc0
      have hso0 : 0 ≤ so.toInt := (inBounds_iff.mp hin0).1
      have heff_p : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun _ => False) (fun _ => False) := by
        simpa using (hptr_eff sb so rfl).1
      have hsb_ne_e := hInv.ne_errno_of_zstream ⟨sb, so, sblk0, rfl, hsb0, hp0, hin0, ‹_›⟩
      have hnd_v : StreamsDisjoint v := hInv.streamsDisjoint
      have hInv' : ZlibInv prog gEnv m0 os0 v owned m' os :=
        Zlib.Proof.InflateAux.ZlibInv.mut_user_ranges (hmr_err := (errno_fp_single (mb := fun _ => False) hsb_ne_e id).1) hInv heff_p
          (fun rg hrg => by simp at hrg; subst hrg; exact ⟨sblk0, hsb0, hp0⟩)
          (fun b hb => by rcases hb with ⟨rg, hrg, hrb⟩; simp at hrg; subst hrg; subst hrb; exact hdisj0 sb rfl)
          (fun key k hbk => Or.inr (by
            have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
            have hsep : SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112 := by
              simpa only [hsz] using hsep_st (key, k) hbk
            have hko0 : 0 ≤ key.2.toInt := hnd_v.2.1 (key, k) hbk
            obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hbk)
            obtain ⟨blk', hblk', hmeta, hbytes⟩ := OSLocalEffect.block_bytes_eq_on_range
              (LocalEffect.to_osLocalEffect heff_p) hblk
              (lo := key.2.toInt.toNat) (hi := key.2.toInt.toNat + 112)
              (fun rg hrg hrb => by
                simp only [List.mem_singleton] at hrg; subst hrg; dsimp only at hrb ⊢
                simp only [SeparatedSlices, DisjointByteRanges] at hsep
                rcases hsep with h1 | h1 | h1 | h1 | h1
                · omega
                · omega
                · exact False.elim (h1 hrb)
                · exact Or.inl (by omega)
                · exact Or.inr (by omega))
              id id (hInv.stream_ne_errno hbk) (fun _ => rfl)
            exact readField?_zstream_protected_eq (zStreamLayoutOK_of_init h) hblk hblk' hmeta hko0 hbytes))
          (fun _ h' => False.elim h')
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_p,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h' | h'
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h'
          · exact False.elim h'),
        (fun _ h' => False.elim h'), (fun _ ho => Or.inl ho),
        by simp only [Zlib.Deflate.deflateInit__contract, hr_beq, Bool.false_eq_true, ↓reduceIte]
           exact ⟨trivial, Or.inl hr_ne0⟩,
        hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩

end Zlib.Proof
