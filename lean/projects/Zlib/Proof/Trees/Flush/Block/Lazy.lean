import Zlib.Proof.Trees.Flush.Block.LazyDyn

/-!
# `_tr_flush_block` under the Lazy invariant (`Zlib.Proof.TreesFlushBlockLazy`)

`trFlushBlockSpecLazy h userExt : FrozenCallSpec … _tr_flush_block TrFlushBlockPreLazy TrFlushBlockPostLazy`.
The Lazy content contract `trFlushBlockSpecLazyC` is assembled exactly as the closed
`TreesFlushBlock.trFlushBlockSpecFib`, from the Lazy copies of the stage lemmas
(`TreesFlushBlockLazy{Frame,Tail,Arm,Pro,ArmPos,Stored,Dyn}`) and the unchanged invariant-free callee
specs and stage lemmas; `FrozenCallSpec.dominate` with `trFlushBlockSpecF_closed0` then adds the frozen
post whenever the frozen pre held (`trFlushBlock_frozen_of_lazy`, via `deflateStateInv_of_lazy`).
-/

namespace Zlib.Proof.TreesFlushBlockLazy

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore

/-- `_tr_flush_block`, Lazy content contract. -/
noncomputable def trFlushBlockSpecLazyC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPreLazy prog gEnv m0 os0) (TrFlushBlockPostLazyC prog gEnv m0 os0) :=
  trFlushBlockSpec_of_vcFn h userExt
    (trFlushBlock_vcFn_of_rest h userExt
      (tfbRest_of_stages h userExt (TreesFlushBlock.TfbJ0 prog (TfbJ0pos prog gEnv m0 os0))
        (TfbJ3 prog gEnv m0 os0)
        (tfb_hpro h userExt _ (tfb_proPos_of_rest h userExt _
          (tfb_proPosRest_of_tail h userExt _ (tfb_proPosTail h userExt))))
        (tfb_harm h userExt _ (tfb_armPos h userExt (tfb_storedPos h userExt)
          (tfb_elsePos h userExt (tfb_dynPos h userExt (tf_dynSem h)))))
        (tfb_htail h userExt)))

/-- The frozen `_tr_flush_block` post from the Lazy content post when the frozen pre held. -/
theorem trFlushBlock_frozen_of_lazy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hq : TrFlushBlockPostLazyC prog gEnv m0 os0 m os args rv m' os')
    (hF : TrFlushBlockPre prog gEnv m0 os0 m os args) :
    FrozenTrFlushBlockPost prog gEnv m0 os0 m os args rv m' os' := by
  rcases hq with ⟨⟨hrv, hos, hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, hargs, hsp, hstrm,
    hinv_m, hinv_a, hacc, hsn, hflds, hsflds, hpor, hfp, hspp, hnhl⟩, dw2, sb2, soff2, hhd2, hstrm2, heff⟩
  rcases hF with ⟨_, sPtrF, _, _, _, strmPtrF, sbF, soffF, dwF, lvl, _, _, _, hargsF, _, hspF, hstrmF,
    hinvF, _, _, hlvl, _, hsbF, _, _, _, _, _, hlvl0, _, _⟩
  subst hsp hstrm hspF hstrmF
  have hst : dw.stBid = dwF.stBid := by
    rw [hargs] at hargsF; injection hargsF with e; injection e with e1
  obtain ⟨es, ed⟩ := tfb_inv_unique hinv_m (DeflateStateInv.toLazy hinvF) hst
  subst ed
  injection es with e1 e2
  subst e1 e2
  obtain ⟨_, _, hhead_st, _, _, _, hhead_pb, _, _⟩ := tfb_distinct hinv_m hsbF
  have hhead_sb : dw.headBid ≠ sb := fun he => hsbF (he ▸ by simp [DeflateWitness.ownedList])
  have hhead_some : (m.blocks dw.headBid).isSome = true := by
    obtain ⟨b, hb, _⟩ := DeflateStateInvLazy.owned_heap hinv_m dw.headBid (by simp [DeflateWitness.ownedList])
    rw [hb]; rfl
  have hhd : m'.blocks dw.headBid = m.blocks dw.headBid :=
    hfp.1 dw.headBid hhead_some (by
      rintro (h1 | h1 | h1); exact hhead_sb h1; exact hhead_st h1; exact hhead_pb h1)
  have hlvl_eq : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "level" =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" := by
    unfold readIntField?; rw [hflds "level" (by simp)]
  have hinv_a' : DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw :=
    deflateStateInv_of_lazy hinvF hinv_a
      (fun fld hfl => hflds fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl ⊢
        rcases hfl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      hhd
      (fun lv _ hl _ ho => by
        rw [hlvl_eq, hlvl] at hl
        have hlv : lvl = lv := Option.some.inj hl
        subst hlv
        by_cases hle : lvl ≤ 0
        · exact ⟨0, (hlvl0 hle).1, Or.inr rfl⟩
        · rcases hinvF.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, hmt, _⟩
          exact ⟨mt, hmt, Or.inl (by omega)⟩)
  exact ⟨⟨hrv, hos, hlib, _, bufPtr, storedLen, last, _, sb, soff, dw, hargs, rfl, rfl,
    hinvF, hinv_a', hacc, hsn, hflds, hsflds, hpor, hfp, hspp, hnhl⟩, dw2, sb2, soff2, hhd2, hstrm2, heff⟩

/-- **`_tr_flush_block` under the Lazy invariant** (no hypothesis beyond `InitLibzAllProps`). -/
noncomputable def trFlushBlockSpecLazy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn__tr_flush_block
      (TrFlushBlockPreLazy prog gEnv m0 os0) (TrFlushBlockPostLazy prog gEnv m0 os0) :=
  FrozenCallSpec.dominate (trFlushBlockSpecLazyC h userExt) (trFlushBlockSpecF_closed0 h userExt)
    (fun _ _ _ _ _ _ _ hq hF => trFlushBlock_frozen_of_lazy hq hF)

/-- Errno readability across `_tr_flush_block` at a Lazy-pre site (footprint: the caller's `z_stream`
cell, not the 4-byte `errno` block, and `stBid` / `pending_buf`, heap blocks; the frozen post has no
errno conjunct, this is the same footprint argument). -/
theorem TrFlushBlockPostLazyC.errnoReadable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpre : TrFlushBlockPreLazy prog gEnv m0 os0 m os args)
    (hq : TrFlushBlockPostLazyC prog gEnv m0 os0 m os args rv m' os') :
    ErrnoReadable m os → ErrnoReadable m' os' := by
  obtain ⟨⟨_, hos, _, _, _, _, _, _, sb, soff, dw, hargs, hsp, hstrm, hinv, _, _, _, _, _, _, hfp, _, _⟩, _⟩ := hq
  obtain ⟨hlib, _, _, _, _, _, sbP, soffP, dwP, _, _, _, _, hargsP, _, hspP, hstrmP, hinvP, htcP, _⟩ := hpre
  subst hos hsp hspP hstrm hstrmP
  have hst : dw.stBid = dwP.stBid := by
    rw [hargs] at hargsP; injection hargsP with e; injection e
  obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := hinv.1
  obtain ⟨_, _, _, _, _, _, _, hsP, _⟩ := hinvP.1
  rw [hst] at hs
  have e := Option.some.inj (hs.symm.trans hsP)
  injection e with esb esoff
  subst esb esoff
  intro h0
  refine h0.of_framePreservedLz hfp ?_
  obtain ⟨b0, hb0, hk0, _⟩ := hinv.1.2.1
  obtain ⟨p0, hp0, hpk, _⟩ := DeflateStateInvCoreLazy.owned_heap hinv.1 dw.pbufBid (by simp [DeflateWitness.ownedList])
  rintro (he | he | he)
  · exact errno_ne_zstreamLz h hlib htcP he.symm
  · exact errno_ne_heapLz hlib hb0 hk0 he.symm
  · exact errno_ne_heapLz hlib hp0 hpk he.symm

end Zlib.Proof.TreesFlushBlockLazy
