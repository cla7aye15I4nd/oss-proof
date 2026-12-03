import Zlib.Proof.Inflate.Main.SafeTop
import Zlib.Proof.Inflate.Main.SafePre
import Zlib.Proof.Inflate.Main.ZInv

/-!
# `Zlib.Proof.InflateMainSafe` — `inflate_safe`: `ContractSafe … inflate_contract`

From `inflateSpecG` through `CallSafeSpec.to_contractSafe`: the pre bridge is `ifs_pre`
(`InflateMainSafePre`, no gap), the `ZlibInv` bridge `ZlibInv.inflate_step`
(`InflateMainZInv`; the window allocated by `updatewindow` joins `owned'`, the view is unchanged).
The `wsize` clause of `stream_step_post` comes from the post's B3 clause.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifz_rd0 {m m' : Mem} {p : Val} (h : Readable m p 0)
    (hM : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    Readable m' p 0 := by
  obtain ⟨b, off, blk, hp, hb, hin, _⟩ := h
  obtain ⟨blk', hb', hs, _⟩ := hM b blk hb
  refine ⟨b, off, blk', hp, hb', ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  unfold Mem.inBounds at hin ⊢; rw [hs]; exact hin

private theorem ifz_meta {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb al : BlockId → Prop} (h : LocalEffect m m' os os' mr mb al (fun _ => False))
    {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' := by
  by_cases ht : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', h1, h2, _⟩ := h.2.2.2.1 b blk hb ht (fun h => h)
    exact ⟨blk', h1, h2⟩
  · rw [not_or] at ht
    exact ⟨blk, (h.2.2.1 b (by rw [hb]; rfl) ht.1 ht.2 (fun h => h)).trans hb, rfl, rfl, rfl, rfl, rfl⟩

private theorem ifz_wr {m m' : Mem} {p : Val} {n : Nat} (h : Writable m p n)
    (hM : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    Writable m' p n := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := h
  obtain ⟨blk', hb', hs, _, hpe, _, _⟩ := hM b blk hb
  refine ⟨b, off, blk', hp, hb', hpe.trans hperm, ?_⟩
  unfold Mem.inBounds at hin ⊢; rw [hs]; exact hin

private theorem ifz_tc {tags : TypeEnv} {m m' : Mem} {p : Val} {ty : CTy} (h : TypedCell tags m p ty)
    (hM : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    TypedCell tags m' p ty := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin, hal⟩ := h
  obtain ⟨blk', hb', hs, ha, hpe, _, hba⟩ := hM b blk hb
  refine ⟨b, off, blk', hp, hb', hpe.trans hperm, ?_, ?_⟩
  · unfold Mem.inBounds at hin ⊢; rw [hs]; exact hin
  · unfold Mem.isAligned at hal ⊢; rw [hba]; exact hal

private theorem ifz_rd {m m' : Mem} {p : Val} {n : Nat} (h : Readable m p n)
    (heq : ∀ b o, p = .ptr b o → m'.blocks b = m.blocks b) : Readable m' p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, (heq b off hp).trans hb, hin, hby⟩

/-- A pointer disjoint from the header (and its buffers) is outside every header block. -/
private theorem ifz_hdisj {tags : TypeEnv} {m : Mem} {h q : Val} {b : BlockId}
    (hd : HeaderDisjoint tags m h q) (hb : IfHeadBlk tags m h b) : PtrBlock q ≠ some b := by
  obtain ⟨d0, de, dn, dc⟩ := hd
  rcases hb with hb | ⟨f, hf, p, hrd, hpb⟩
  · exact d0 b hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact de p hrd b hpb
    · exact dn p hrd b hpb
    · exact dc p hrd b hpb

private theorem ifz_hb_null {tags : TypeEnv} {m : Mem} {b : BlockId} : ¬ IfHeadBlk tags m .null b := by
  rintro (h | ⟨f, _, p, hrd, _⟩)
  · simp [PtrBlock] at h
  · simp [readField?] at hrd

/-- Header blocks named by a ready header are library-unowned and writable. -/
private theorem ifz_head_W {tags : TypeEnv} {owned : BlockSet} {m : Mem} {hd : Val} {b : BlockId}
    (hr : InflateHeaderReady tags owned m hd) (hb : IfHeadBlk tags m hd b) :
    ¬ owned b ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw := by
  obtain ⟨⟨b0, off0, blk0, hp0, hb0, hperm0, _, _⟩, hdj, ep, emax, np, nmax, cp, cmax, he, _, hn, _, hc, _,
    hew, hnw, hcw, _⟩ := hr
  have wr : ∀ q mx, (q = .null ∨ (Writable m q mx ∧ DisjointFrom q owned)) → PtrBlock q = some b →
      ¬ owned b ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw := by
    intro q mx hq hpb
    rcases hq with rfl | ⟨⟨wb, wo, wblk, hwp, hwb, hwperm, _⟩, hwd⟩
    · simp [PtrBlock] at hpb
    · subst hwp
      simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
      exact ⟨hwd _ rfl, wblk, hwb, hwperm⟩
  rcases hb with hb | ⟨f, hf, p, hrd, hpb⟩
  · subst hp0
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    exact ⟨hdj _ rfl, blk0, hb0, hperm0⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [he] at hrd; cases hrd; exact wr _ _ hew hpb
    · rw [hn] at hrd; cases hrd; exact wr _ _ hnw hpb
    · rw [hc] at hrd; cases hrd; exact wr _ _ hcw hpb

private theorem ifz_ws_strm {tags : TypeEnv} {m : Mem} {strm : Val} {b : BlockId}
    (hb : PtrBlock strm = some b) : writesStream tags m strm .inflate b :=
  ⟨strm, by simp, hb⟩

private theorem ifz_ws_out {tags : TypeEnv} {m : Mem} {strm nOut : Val} {b : BlockId}
    (hno : readField? tags m strm "z_stream_s" "next_out" = some nOut)
    (hb : PtrBlock nOut = some b) : writesStream tags m strm .inflate b := by
  unfold writesStream
  simp only [hno, Option.getD]
  exact ⟨nOut, by simp, hb⟩

private theorem ifz_ws_head {tags : TypeEnv} {m : Mem} {strm st hd : Val} {b : BlockId}
    (hst : readField? tags m strm "z_stream_s" "state" = some st)
    (hhd : readField? tags m st "inflate_state" "head" = some hd)
    (hb : IfHeadBlk tags m hd b) : writesStream tags m strm .inflate b := by
  unfold writesStream
  simp only [hst, hhd, Option.getD]
  rcases hb with hb | ⟨f, hf, p, hrd, hpb⟩
  · exact ⟨hd, by simp, hb⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨p, by simp [hrd], hpb⟩
    · exact ⟨p, by simp [hrd], hpb⟩
    · exact ⟨p, by simp [hrd], hpb⟩

/-- **`inflate()` public API safety** (`ContractSafe … inflate_contract`), the type of the
`inflate_safe` field of `FrozenInflateExportSpecs`, from the callee specs and the open inputs. -/
theorem inflate_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (isc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_inflateStateCheck
      (InflateStateCheckPre prog gEnv m0 os0) (InflateStateCheckPost prog gEnv m0 os0))
    (upd : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_updatewindow
      (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0))
    (fixed : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inftrees.inftreesTU_fn_inflate_fixed
      (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0))
    (table : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0))
    (fast : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inffast.inffastTU_fn_inflate_fast
      (InflateFastPre prog gEnv m0 os0) (FrozenInflateFastPost prog gEnv m0 os0)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflate_contract := by
  have hspec := inflateSpecG h isc upd fixed table fast
  have hcs : Zlib.Proof.CallSafeSpec prog zlibPointerConfig (zlibExt userExt) inflateTU_fn_inflate
      (InflatePreG prog gEnv m0 os0) (FrozenInflatePostLG prog gEnv m0 os0) := by
    refine hspec.toZlibCallSafeSpec h.prog_fns_inflate rfl
      (fun m os args ret m' os' _ hpo hb => by rw [hpo.1.1.1]; exact hb) ?_
    intro m os args hp
    obtain ⟨_, sp, fl, rfl, hc⟩ := hp
    refine ⟨rfl, ?_⟩
    intro pv hpv
    simp only [inflateTU_fn_inflate, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · show ValScalarTyped strmParamTy sp
      rcases hc with rfl | ⟨sb, soff, _, _, _, _, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨sb, soff, rfl⟩
    · exact ⟨fl, rfl⟩
  refine CallSafeSpec.to_contractSafe h.prog_fns_inflate rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflate
    (by simp [inflateTU_fn_inflate, Zlib.Inflate.inflate_contract])
    (fun p hp => by
      simp only [inflateTU_fn_inflate, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    hcs
    (fun v owned m os args hInv hpre _ _ _ => ifs_pre h hInv hpre)
    (fun v owned m os args ret m' os' hInv hcp _ _ hmodS hpo => ?_)
  obtain ⟨⟨⟨hos, _, sp, fl, r, hargs, hret, hcase⟩, sp2, mr, mb, al, hsp2, heff, hnullE, hptrE, hErrK⟩, _⟩ := hpo
  subst hargs hret hos
  simp only [List.head?, Option.some.injEq] at hsp2
  subst hsp2
  have hosl := LocalEffect.to_osLocalEffect heff
  refine ⟨.int .i32 r, by
    simpa [inflateTU_fn_inflate, fnDefSig, CTy.isVoid, castVal_unqual, CTy.unqual] using
      C99.Proof.castVal_int_self m' .i32 r, ?_⟩
  rcases hcase with ⟨rfl, _, hmu⟩ | ⟨sb, soff, iw, iw', nIn, nIn', nOut, nOut', aIn, aIn', aOut, aOut',
    rfl, hiw, hiw', hti', hto', _, hhead, hstEq, hwin, hni, hai, hno, hao, hni', hai', hno', hao',
    hlei, hleo, heqi, hlti, heqo, hlto, _, _, _, _, hpor, _, _, _, hwsC⟩
  · -- `strm == Z_NULL`
    obtain ⟨hmr, hmb, hal⟩ := hnullE rfl
    subst hmr
    refine ⟨owned, v, ⟨rfl, Or.inl rfl⟩,
      fun key k _ _ => by unfold Mem.readBytes; rw [hmu.2 key.1],
      hInv.roExt (MemUnchanged.roExt ⟨hmu.1, hmu.2⟩),
      fun b hb => Or.inl hb, OSLocalEffect.to_osStepPreserved hosl, ?_,
      OSLocalEffect.to_noHeapLeak hosl (fun b hb => (hal b hb).elim), fun he => hInv.empty_owned he⟩
    exact OSLocalEffect.to_framePreserved hosl
      (fun b _ hna => ⟨touchesBlock_nil b, hmb b, fun h => h,
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))),
        fun hs => (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs))))))).elim⟩)
      (fun b _ _ ha => (hal b ha).elim)
  -- `strm` is a pointer
  obtain ⟨hmtouch, hmalloc⟩ := hptrE sb soff iw nOut aOut aOut' rfl hiw hno hao hao'
  dsimp only [Zlib.Inflate.inflate_contract] at hcp
  obtain ⟨hsr, hrest⟩ := hcp
  rcases hsr with hbad | ⟨⟨sb0, soff0, hpt, hhas⟩, htc, hdisj, _, _, nIn0, aIn0, nOut0, aOut0,
    hni0, hai0, hno0, hao0, hinb, houtb, hio⟩
  · cases hbad
  injection hpt with h1 h2; subst h1 h2
  rw [hni] at hni0; cases hni0
  rw [hai] at hai0; cases hai0
  rw [hno] at hno0; cases hno0
  rw [hao] at hao0; cases hao0
  obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hkind, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
  cases sw with
  | deflate _ | inflateBack _ => cases hkind
  | inflate iw0 =>
  have hiw0 : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw0 := hsw_inv
  have he0 := hiw0.toPreReset.unique hiw.toPreReset
  subst he0
  have hown : ∀ b, b ∈ iw0.ownedList → owned b := hsw_own
  have hsb_no : ¬ owned sb := hdisj sb rfl
  have hst : readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr iw0.stBid 0) := hiw.2.2.1
  have hiw2 := hiw
  rcases hiw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hd0, hhd0, _⟩, _⟩
  have hH := (hrest.resolve_left (fun h => by cases h)) _ hst hd0 hhd0
  have hM : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' :=
    fun b blk hb => ifz_meta heff hb
  have hsb_ne_st : sb ≠ iw0.stBid := fun he => hsb_no (hown _ (by rw [he]; simp [InflateWitness.ownedList]))
  -- the window witness
  have hwin' : iw'.win? = iw0.win? ∨ (iw0.win? = none ∧ ∃ wb, iw'.win? = some wb ∧
      (m.blocks wb).isNone = true ∧ wb ≠ sb ∧ (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk) := by
    rcases hwin with he | ⟨_, a, wb, b, c, d, e, f, _⟩
    · exact Or.inl he
    · exact Or.inr ⟨a, wb, b, c, d, e, f⟩
  have halloc : ∀ b, al b → iw0.win? = none ∧ iw'.win? = some b ∧
      (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
    intro b hb
    obtain ⟨hnone, hm0, herr, _, _, iw'', hinv'', hw''⟩ := hmalloc b hb
    have := hinv''.toPreReset.unique hiw'.toPreReset
    subst this
    refine ⟨?_, hw'', hnone, hm0, herr⟩
    rcases hwin' with he | ⟨hn, _⟩
    · exfalso
      rw [hw''] at he
      have hmem : b ∈ iw0.ownedList := by simp [InflateWitness.ownedList, ← he]
      obtain ⟨blk, hblk, _⟩ := hiw.owned_heap b hmem
      rw [hblk] at hnone; cases hnone
    · exact hn
  -- the user blocks written
  let W : BlockId → Prop := fun b => (aOut' < aOut ∧ PtrBlock nOut = some b) ∨
    (∃ hh, readField? prog.tags m (.ptr iw0.stBid 0) "inflate_state" "head" = some hh ∧
      IfHeadBlk prog.tags m hh b)
  have hWmod : ∀ b, W b → writesStream prog.tags m (.ptr sb soff) .inflate b := by
    rintro b (⟨_, hb⟩ | ⟨hh, hhh, hb⟩)
    · exact ifz_ws_out hno hb
    · exact ifz_ws_head hst hhh hb
  have hW : ∀ b, W b → ¬ owned b ∧ (∀ key k, (key, k) ∈ v.streams → b ≠ key.1) ∧
      ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw := by
    intro b hWb
    have hnsb : b ≠ sb := by
      rcases hWb with ⟨hlt, hb⟩ | ⟨hh, hhh, hb⟩
      · rcases houtb with h0 | ⟨_, hd⟩
        · omega
        · intro he; subst he; exact hd _ hb (Or.inr rfl)
      · rw [hhd0] at hhh; cases hhh
        rcases hH.2 with hn | ⟨_, hdjS, _⟩
        · subst hn; exact absurd hb ifz_hb_null
        · intro he; subst he; exact ifz_hdisj hdjS hb rfl
    have hstr : ∀ key k, (key, k) ∈ v.streams → b ≠ key.1 := by
      intro key k hm he
      subst he
      by_cases hk_eq : key = (sb, soff)
      · exact hnsb (congrArg Prod.fst hk_eq)
      · obtain ⟨_, hor⟩ := hmodS key k hm (hWmod key.1 hWb)
        rcases hor with harg0 | ⟨target, harg0, _, _, hno_guard, hhd_guard⟩
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at harg0
          exact hk_eq (Prod.ext harg0.1.symm harg0.2.symm)
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at harg0
          subst target
          rcases hWb with ⟨hlt, hpo⟩ | ⟨hh, hhh, hb⟩
          · rcases hno_guard (by decide) with ha0 | hne
            · rw [hao] at ha0; cases ha0; omega
            · rw [hno] at hne; exact hne hpo
          · have hhd_g := hhd_guard rfl
            rw [hst] at hhd_g; dsimp only [Option.getD] at hhd_g
            rw [hhh] at hhd_g; dsimp only [Option.getD] at hhd_g
            rcases hb with hpb | ⟨f, hf, p, hrd, hpb⟩
            · exact hhd_g hh (by simp) hpb
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · exact hhd_g p (by simp [hrd]) hpb
              · exact hhd_g p (by simp [hrd]) hpb
              · exact hhd_g p (by simp [hrd]) hpb
    rcases hWb with ⟨hlt, hb⟩ | ⟨hh, hhh, hb⟩
    · rcases houtb with h0 | ⟨⟨ob, oo, oblk, hop, hob, hoperm, _⟩, hd⟩
      · omega
      · subst hop
        simp only [PtrBlock, Option.some.injEq] at hb; subst hb
        exact ⟨fun ho => hd _ rfl (Or.inl ho), hstr, oblk, hob, hoperm⟩
    · rw [hhd0] at hhh; cases hhh
      rcases hH.2 with hn | ⟨hrdy, _⟩
      · subst hn; exact absurd hb ifz_hb_null
      · obtain ⟨h1, h2⟩ := ifz_head_W hrdy hb
        exact ⟨h1, hstr, h2⟩
  have htouch : ∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ iw0.ownedList ∨ W b := by
    intro b hb
    rcases hmtouch b hb with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  have hsb_rw : ∃ blk, m.blocks sb = some blk ∧ blk.perm = .rw := by
    obtain ⟨_, _, blk, hp, hb, hperm, _⟩ := htc
    cases hp; exact ⟨blk, hb, hperm⟩
  have hso0 : 0 ≤ soff.toInt := by
    obtain ⟨_, _, _, hp, _, _, hin, _⟩ := htc
    cases hp; exact (inBounds_iff.mp hin).1
  obtain ⟨owned', _, halo, hownf, hInv'⟩ :=
    ZlibInv.inflate_step hInv hhas hsb_no hsb_rw hiw hiw' hstEq hwin' halloc heff hpor htouch hW
      (fun _ => hErrK hInv.errnoReadable)
  -- untouched blocks
  have huntouched : ∀ b, (m.blocks b).isSome = true → ¬ (b = sb ∨ b ∈ iw0.ownedList ∨ W b) →
      m'.blocks b = m.blocks b := by
    intro b hs hn
    refine heff.2.2.1 b hs (fun ht => hn (htouch b (Or.inl ht))) (fun hm => hn (htouch b (Or.inr hm)))
      (fun h => h)
  have hnt_streams : ∀ key k, (key, k) ∈ v.streams →
      ([Val.ptr sb soff, .int .i32 fl][0]? ≠ some (.ptr key.1 key.2) ∨
        (match Zlib.Inflate.inflate_contract.paramTys[0]?.map CTy.unqual with
         | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
      m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
      m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
    intro key k hmem hne_or
    have hne : [Val.ptr sb soff, .int .i32 fl][0]? ≠ some (.ptr key.1 key.2) := by
      rcases hne_or with h1 | h2
      · exact h1
      · exfalso; dsimp only [Zlib.Inflate.inflate_contract, Option.map, CTy.unqual] at h2; exact h2 rfl
    have hnot_own_k : ¬ owned key.1 := by
      rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst', _⟩
      rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
      have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst' p hp).2.1
    by_cases hkb : key.1 = sb
    · exact nonTarget_readBytes_of_por hInv hmodS rfl hso0 hpor
        (fun key' k' hmem' _ hne_b => huntouched key'.1 (hInv.stream_blk_some hmem') (by
          rintro (h1 | h2 | h3)
          · exact hne_b h1
          · rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst', _⟩
            rw [← hms] at hmem'; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem'
            have hkey : p.1 = key' := congrArg Prod.fst hpe; subst hkey
            exact (hst' p hp).2.1 (hown _ h2)
          · exact (hW _ h3).2.1 key' k' hmem' rfl))
        key k hmem (ifz_ws_strm (by simp [PtrBlock, hkb])) (by decide) hne
    · have hbeq : m'.blocks key.1 = m.blocks key.1 :=
        huntouched key.1 (hInv.stream_blk_some hmem) (by
          rintro (h1 | h2 | h3)
          · exact hkb h1
          · exact hnot_own_k (hown _ h2)
          · exact (hW _ h3).2.1 key k hmem rfl)
      unfold Mem.readBytes; rw [hbeq]
  have hstM' : readField? prog.tags m' (.ptr sb soff) "z_stream_s" "state" = some (.ptr iw0.stBid 0) := by
    rw [hiw'.2.2.1, hstEq]
  refine ⟨owned', v, ⟨rfl, Or.inr ⟨ifz_tc htc hM, hti', hto', by rw [hstM', hst], nIn, nIn', aIn, aIn',
    nOut, nOut', aOut, aOut', hni, hai, hni', hai', hno, hao, hno', hao', hlei, hleo, ?_, ?_, ?_, ?_,
    iw0.stBid, fun he => hsb_ne_st (by simpa [PtrBlock] using he), hstM', ?_, ?_⟩⟩,
    hnt_streams, hInv', hownf, OSLocalEffect.to_osStepPreserved hosl, ?_,
    OSLocalEffect.to_noHeapLeak hosl halo, fun he => hInv'.empty_owned he⟩
  · rcases Nat.lt_or_eq_of_le hlei with hlt | heq
    · obtain ⟨ib, ioff, rfl, rfl, _⟩ := hlti hlt; rfl
    · rw [heqi heq]
  · rcases Nat.lt_or_eq_of_le hleo with hlt | heq
    · obtain ⟨ob, ooff, rfl, rfl, _⟩ := hlto hlt; rfl
    · rw [heqo heq]
  · rcases Nat.lt_or_eq_of_le hlei with hlt | heq
    · obtain ⟨_, _, _, _, hr⟩ := hlti hlt; exact hr
    · rw [heqi heq, heq]
      rcases hinb with h0 | ⟨hrd, hdI⟩
      · exact Or.inl h0
      by_cases hz : aIn = 0
      · exact Or.inl hz
      by_cases hltO : aOut' < aOut
      · obtain ⟨ob, ooff, hnOb, _, _, hporO, _⟩ := hlto hltO
        have ⟨b, o, blk, hp, hb, _⟩ := hrd
        subst hp
        rw [hnOb] at hio
        refine Or.inr (readable_of_preservesOutsideRange hrd hporO (fun hne =>
          huntouched b (by rw [hb]; rfl) (by
            rintro (rfl | ho | ⟨_, hpo⟩ | ⟨hh, hhh, hhb⟩)
            · exact hdI _ rfl (Or.inr rfl)
            · exact hdI _ rfl (Or.inl (hown _ ho))
            · rw [hnOb] at hpo; simp only [PtrBlock, Option.some.injEq] at hpo; exact hne hpo.symm
            · rw [hhd0] at hhh; cases hhh
              rcases hH.2 with hn | ⟨_, _, hin, _⟩
              · subst hn; exact ifz_hb_null hhb
              · rcases hin with hA | hB
                · exact hz (hA aIn hai)
                · exact ifz_hdisj (hB (.ptr b o) hni) hhb rfl)) hio)
      · refine Or.inr (ifz_rd hrd (fun b o hp => ?_))
        obtain ⟨_, _, blk, hp', hb, _⟩ := hrd
        rw [hp] at hp'; cases hp'
        have hpbI : PtrBlock nIn = some b := by rw [hp]; rfl
        refine huntouched b (by rw [hb]; rfl) ?_
        rintro (rfl | ho | ⟨hlt, _⟩ | ⟨hh, hhh, hhb⟩)
        · exact hdI _ hpbI (Or.inr rfl)
        · exact hdI _ hpbI (Or.inl (hown _ ho))
        · exact hltO hlt
        · rw [hhd0] at hhh; cases hhh
          rcases hH.2 with hn | ⟨_, _, hin, _⟩
          · subst hn; exact ifz_hb_null hhb
          · rcases hin with hA | hB
            · exact hz (hA aIn hai)
            · exact ifz_hdisj (hB nIn hni) hhb hpbI
  · rcases Nat.lt_or_eq_of_le hleo with hlt | heq
    · obtain ⟨_, _, _, _, _, _, hw⟩ := hlto hlt; exact hw
    · rw [heqo heq, heq]
      rcases houtb with h0 | ⟨hw, _⟩
      · exact Or.inl h0
      · exact Or.inr (ifz_wr hw hM)
  · rw [hstEq] at hhead; exact hhead
  · intro hentry
    rcases Nat.eq_zero_or_pos aOut' with h0 | hpos
    · rcases Nat.lt_or_eq_of_le hleo with hlt | heq
      · obtain ⟨ob, ooff, rfl, rfl, hrd, _⟩ := hlto hlt
        obtain ⟨_, _, _, _, hr0⟩ := Readable.advance hrd (Nat.le_refl _)
        rw [Nat.sub_self] at hr0
        have hc : ((aOut - aOut' : Nat) : Int) = (aOut : Int) - (aOut' : Int) := by omega
        rw [hc] at hr0
        exact Or.inr (Or.inr hr0)
      · subst h0
        rw [heqo heq]
        have ha0 : aOut = 0 := heq.symm
        subst ha0
        rcases hentry with hpos | hws | hrd
        · omega
        · have hws' := hwsC rfl hws
          rw [hstEq] at hws'
          exact Or.inr (Or.inl hws')
        · exact Or.inr (Or.inr (ifz_rd0 hrd hM))
    · exact Or.inl hpos
  · refine OSLocalEffect.to_framePreserved hosl (fun b hs hna => ?_)
      (fun b _ hna ha => hna (Or.inr (Or.inl (halo b ha))))
    have cls : (b = sb ∨ b ∈ iw0.ownedList ∨ W b) →
        owned b ∨ owned' b ∨ Zlib.Inflate.inflate_contract.modSet prog.tags owned v m
          [.ptr sb soff, .int .i32 fl] b ∨ userWrite b ∨ b = os'.errnoBlk ∨ os'.strerrorBlk = some b ∨
          os'.strerrorBlk = some b := by
      rintro (rfl | ho | hw)
      · exact Or.inr (Or.inr (Or.inl (ifz_ws_strm rfl)))
      · exact Or.inl (hown _ ho)
      · exact Or.inr (Or.inr (Or.inl (hWmod b hw)))
    exact ⟨fun ht => hna (cls (htouch b (Or.inl ht))), fun hm => hna (cls (htouch b (Or.inr hm))),
      fun h => h, fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))),
      fun hs' => (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))))).elim⟩

end Zlib.Proof.InflateMain
