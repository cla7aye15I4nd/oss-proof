import Zlib.Proof.Gzwrite.Api.Printf2

/-! # `gzprintf`: body spec and `ContractSafe` (`Zlib.Proof.GzwriteApiPrintf3`)

`gzwaPrintfSpecG`: the body spec of the variadic `gzprintf` (callee `gzvprintf` by `gzwaVprintfSpecG`);
`gzwa_toCallWPTermSpec_var`: the variadic counterpart of `FrozenCallSpec.toCallWPTermSpec` (the fixed parameters
only, the variadic tail empty); `gzwa_gzprintf_safe`: `ContractSafe` through `CallSafeSpec.to_contractSafe_variadic`. -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwa_extraPf_mono {m_clean m : Mem} {os : OSState} {bs : List BlockId} (file : Val) (own : BlockSet)
    (args : List Val) (hslot : StackSlotExt bs m_clean m) (hx : GzwaExtraPf file own m_clean os args) :
    GzwaExtraPf file own m os args := by
  obtain ⟨f, r, ha, ht, hc⟩ := hx
  refine ⟨f, r, ha, ht, hc.imp id ?_⟩
  rintro ⟨⟨b, off, rfl, hok⟩, hd⟩
  have hok' := hok
  obtain ⟨flen, _, _, hs, _⟩ := hok'
  obtain ⟨blk, hb, _⟩ := strlenAt_spec hs
  exact ⟨⟨b, off, rfl, printfFmtOk_of_blocks_eq ((hslot.blocks_eq_of_some hb).trans hb.symm) hok⟩, hd⟩

/-- The callee environment of `gzprintf`. -/
noncomputable def gzwaPrintfSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (gzlibLibcSpecEnv h userExt) (gzwaVprintfSpecG h userExt I Zc V).spec

/-- **`gzprintf` body spec, closed.** -/
noncomputable def gzwaPrintfSpecG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzprintf
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPf) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  have hv : (gzwaPrintfSpecs h userExt I Zc V).toContracts "gzvprintf" =
      some (gzwaVprintfSpecG h userExt I Zc V).spec.toCallContract := by
    have h1 : gzwaPrintfSpecs h userExt I Zc V "gzvprintf" = some (gzwaVprintfSpecG h userExt I Zc V).spec :=
      (gzwaVprintfSpecG h userExt I Zc V).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  gzwaSpecOfVC (gzwaPrintfSpecs h userExt I Zc V) gzwriteTU_fn_gzprintf gzwaPrintfCfg h.prog_fns_gzprintf
    (fun q hq => by
      simp only [gzwriteTU_fn_gzprintf, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl)
    rfl (fun file own args hslot hx => gzwa_extraPf_mono file own args hslot hx)
    (gzwa_printf_vc h userExt _ (gzwaVprintfSpecG h userExt I Zc V) hv)

private theorem gzwa_wpTerm_step_callFn {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {s s' : Sem.RunState}
    {sym : String} {fnTy : CTy} {argVals : List (Val × CTy)} {fs : List Sem.ExprFrame}
    {ctx : Sem.ExprCtx} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Sem.Cont}
    (hd : Sem.stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hw : WPTerm prog cfg ext Q s) (hst : Sem.Step prog cfg ext s s') :
    WPTerm prog cfg ext Q s' := by
  cases hw with
  | returned _ => cases hd
  | step _ _ hnext => exact hnext s' hst

/-- A variadic `FrozenCallSpec` as a `CallWPTermSpec` (fixed parameters, empty variadic tail). -/
theorem gzwa_toCallWPTermSpec_var {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (c : FrozenCallSpec prog cfg ext fn Pre Post)
    (hfn : prog.fns fn.name = some fn) (hvar : fn.variadic = true)
    (hvt : ∀ m os args, Pre m os args → args.length = fn.params.length →
      ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2) :
    Zlib.Proof.CallWPTermSpec prog cfg ext fn Pre Post := by
  intro args env blks m m1 os base callEnv callBlks fs ctx k Q hpre hlen hpush hcont
  have hfn' : prog.fns c.spec.sym = some fn := c.sym_eq ▸ hfn
  have hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) true (args.map (·, .void)) = some args :=
    coerceCallArgs_variadic_of_valScalarTyped (by omega)
      (by rw [List.take_of_length_le (by omega)]; exact hvt m os args hpre hlen)
      (by intro a ha; rw [List.drop_of_length_le (by omega)] at ha; cases ha)
  let fnTy := CTy.fnPtr c.spec.retTy c.spec.paramTys c.spec.variadic
  let sEntry := callEntryAtState c.spec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k
  have hd : Sem.stepDet prog cfg sEntry =
      some (.callFn c.spec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k) :=
    stepDet_callEntryAtState prog cfg c.spec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k
  have hco_spec : Sem.coerceCallArgs m c.spec.paramTys c.spec.variadic (args.map (·, .void)) = some args := by
    rw [c.variadic_eq, hvar, c.paramTys_eq]; exact hco
  have hw0 : WPTerm prog cfg ext Q sEntry := by
    refine c.spec.sound hd rfl (by simp) hco_spec (by rw [c.pre_eq]; exact hpre) ?_
    intro rv m' os' hpost
    rw [c.retTy_eq]
    exact hcont rv m' os' (by rw [← c.post_eq]; exact hpost)
  have hpush' : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
      (prog.fnStatics c.spec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) :=
    c.sym_eq ▸ hpush
  have hstep : Sem.Step prog cfg ext sEntry
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) :=
    Sem.Step.call_internal hd hfn'
      (Sem.coerceInternalArgs_eq_some.mpr ⟨internalCallCompatible_of_safe hw0.safe hd hfn',
        by simpa [hvar] using hco⟩)
      (by rw [List.take_of_length_le (by omega)]; exact hpush')
  exact gzwa_wpTerm_step_callFn hd hw0 hstep

private theorem gzwa_disjP {p : Val} {owned own : BlockSet} {os : OSState}
    (h1 : DisjointFrom p owned) (h2 : DisjointFrom p (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b))
    (hsub : ∀ b, own b → owned b) :
    DisjointFrom p (fun b => own b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) :=
  fun b hb hbad => hbad.elim (fun ho => h1 b hb (hsub b ho)) (fun he => h2 b hb he)

/-- The `ContractSafe` post bundle from a local effect inside the owned set. -/
private theorem gzwa_q_of_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    {c : FnContract ClientView} {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {args : List Val} {cv : Val} {mr : List (BlockId × Nat × Nat)} {mb al fr : BlockId → Prop}
    {owned' : BlockSet} {v' : ClientView}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' mr mb al fr)
    (hmut_ok : ∀ b, (m.blocks b).isSome = true → (TouchesBlock mr b ∨ mb b ∨ fr b) →
      owned b ∨ owned' b)
    (hown_alloc : ∀ b, al b → owned' b) (hownf : OwnedFresh m owned owned')
    (hpost : c.post prog.tags owned v m args cv m' v') (hInv' : ZlibInv prog gEnv m0 os0 v' owned' m' os') :
    ∃ owned' v', c.post prog.tags owned v m args cv m' v' ∧
      (∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with
           | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
      ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
      OwnedFresh m owned owned' ∧ OSStepPreserved m os os' ∧
      FramePreserved m m' (fun b => owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨ userWrite b ∨
        b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
      NoHeapLeak m m' owned' ∧ (v'.isEmpty → ∀ b, ¬ owned' b) := by
  have hmut' : ∀ b, (m.blocks b).isSome = true → (TouchesBlock mr b ∨ mb b ∨ fr b) →
      owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨ userWrite b ∨ b = os.errnoBlk ∨
        os.strerrorBlk = some b ∨ os'.strerrorBlk = some b := fun b hs h =>
    (hmut_ok b hs h).elim Or.inl (fun h2 => Or.inr (Or.inl h2))
  refine ⟨owned', v', hpost, ?_, hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
    OSLocalEffect.to_framePreserved heff (fun b hsome hna => ⟨fun htr => hna (hmut' b hsome (Or.inl htr)),
      fun hmb => hna (hmut' b hsome (Or.inr (Or.inl hmb))),
      fun hfr => hna (hmut' b hsome (Or.inr (Or.inr hfr))), fun herr => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr))))),
      fun hstr => False.elim (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr)))))))⟩)
      (fun b _ hna ha => hna (Or.inr (Or.inl (hown_alloc b ha)))),
    OSLocalEffect.to_noHeapLeak heff hown_alloc, hInv'.empty_owned⟩
  intro key k hmem _
  have hsome := hInv.stream_blk_some hmem
  have hnot_own : ¬ owned key.1 := by
    rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
    rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
    have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
  have hnot_own' : ¬ owned' key.1 := fun ho' =>
    (hownf key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
  have hbeq : m'.blocks key.1 = m.blocks key.1 :=
    OSLocalEffect.blocks_eq_of_isSome heff hsome
      (fun ht => (hmut_ok key.1 hsome (Or.inl ht)).elim hnot_own hnot_own')
      (fun hm => (hmut_ok key.1 hsome (Or.inr (Or.inl hm))).elim hnot_own hnot_own')
      (fun hf => (hmut_ok key.1 hsome (Or.inr (Or.inr hf))).elim hnot_own hnot_own')
      (hInv.stream_ne_errno hmem)
      (fun hs => False.elim (hInv.strerrorApart key k hmem hs))
  simp [Mem.readBytes, hbeq]

/-- **`gzprintf_safe`** from the body spec and `GzwaInvStep`. -/
theorem gzwa_gzprintf_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hstep : GzwaInvStep prog gEnv m0 os0)
    (hbody : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzprintf
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPf) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract := by
  have hvt : ∀ m os args, GzwaPre prog gEnv m0 os0 0 GzwaExtraPf m os args →
      args.length = gzwriteTU_fn_gzprintf.params.length →
      ∀ pv ∈ gzwriteTU_fn_gzprintf.params.zip args, ValScalarTyped pv.1.ty pv.2 := by
    intro m os args hpre hlen pv hpv
    obtain ⟨_, file, _, hc⟩ := hpre
    have hx : GzwaExtraPf file (fun _ => False) m os args ∨ ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧
        GzwaExtraPf file (fun b => b ∈ gw.ownedList) m os args := by
      rcases hc with ⟨_, hx⟩ | ⟨gw, hf, _, _, _, _, hx, _⟩
      · exact Or.inl hx
      · exact Or.inr ⟨gw, hf, hx⟩
    have hfile : file = .null ∨ ∃ b, file = .ptr b 0 := by
      rcases hc with ⟨hn, _⟩ | ⟨gw, hf, _⟩
      · exact Or.inl hn
      · exact Or.inr ⟨_, hf⟩
    obtain ⟨fmtPtr, rest, rfl, htm⟩ : ∃ fmtPtr rest, args = file :: fmtPtr :: rest ∧
        ValScalarTyped ((CTy.int .i8).const_.ptr) fmtPtr := by
      rcases hx with ⟨f, r, ha, ht, _⟩ | ⟨_, _, ⟨f, r, ha, ht, _⟩⟩ <;> exact ⟨f, r, ha, ht⟩
    simp only [gzwriteTU_fn_gzprintf, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · rcases hfile with rfl | ⟨b, rfl⟩ <;> simp [ValScalarTyped, CTy.unqual]
    · exact htm
  have hwp := gzwa_toCallWPTermSpec_var hbody h.prog_fns_gzprintf rfl hvt
  have hcs : CallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzprintf
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPf) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) := by
    refine CallWPTermSpec.to_callSafeSpec hwp (by intro hf; simp [gzwriteTU_fn_gzprintf, CTy.isVoid, CTy.unqual] at hf)
      ?_ ?_
    · intro m os args ret m' os' _ hpo
      obtain ⟨⟨r, rfl⟩, _⟩ := hpo
      simpa [gzwriteTU_fn_gzprintf, CTy.isVoid, castVal_unqual, CTy.unqual] using
        C99.Proof.castVal_int_self m' .i32 r
    · intro m os args ret m' os' hpre hbud hpo
      obtain ⟨_, hcase⟩ := hpo
      rcases hcase with ⟨heff, _⟩ | ⟨gb, hgb, hall⟩
      · exact heff.2.2.1 hbud
      · obtain ⟨_, file, hfile, hc⟩ := hpre
        rw [hgb] at hfile; cases hfile
        rcases hc with ⟨hn, _⟩ | ⟨gw, hf, hinv, _⟩
        · cases hn
        · simp only [Val.ptr.injEq, and_true] at hf
          obtain ⟨gw', F, _⟩ := hall gw hf.symm hinv
          rw [F.1.2.2.1]; exact hbud
  refine CallSafeSpec.to_contractSafe_variadic h.prog_fns_gzprintf rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzprintf
    (by simp [gzwriteTU_fn_gzprintf, gzprintf_contract])
    (fun p hp => by
      simp only [gzwriteTU_fn_gzprintf, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    hcs ?_ ?_
  · intro v owned m os args hInv hcp hawt hdo _
    rcases args with _ | ⟨file, _ | ⟨format, vaArgs⟩⟩ <;> dsimp only [gzprintf_contract] at hcp
    all_goals try exact False.elim hcp
    obtain ⟨⟨hrdy, hdf, hsafe⟩, _⟩ := hcp
    have hawt' : ArgsWellTyped prog (gzwriteTU_fn_gzprintf.params.map (·.ty)) true (file :: format :: vaArgs) := hawt
    have hty := (argsWellTyped_take_of_params_scalar (fun q hq => by
      simp only [gzwriteTU_fn_gzprintf, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl) hawt').2
    simp only [gzwriteTU_fn_gzprintf, List.length, List.take, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hty
    obtain ⟨_, htm⟩ := hty
    simp only [gzwriteTU_fn_gzprintf, List.length, List.take]
    refine ⟨hInv.toLibGlobalsOk, file, rfl, ?_⟩
    rcases hrdy with rfl | ⟨⟨gb, rfl⟩, ⟨gb', hpb, hhas⟩⟩
    · exact Or.inl ⟨rfl, format, [], rfl, htm, Or.inl rfl⟩
    · injection hpb with hgb; subst hgb
      obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hinv, hown, hfr⟩ := hInv.lookup_gz hhas
      subst hbid
      refine Or.inr ⟨gw, rfl, hinv, hfr, fun b hb => ?_, hInv.gzMsgSafe _ hhas,
        ⟨format, [], rfl, htm, Or.inr ⟨hsafe.resolve_left Val.noConfusion,
          gzwa_disjP hdf (hdo format (by simp)) hown⟩⟩, hstep.1 v owned m os gw.gzBid hInv hhas⟩
      obtain ⟨hno, h0, hne, hblk⟩ := hInv.strerrorValid hb
      exact ⟨fun hm => hno (hown b hm), h0, hne, hblk⟩
  · intro v owned m os args ret m' os' hInv hcp _ _ _ hpo
    rcases args with _ | ⟨file, _ | ⟨format, vaArgs⟩⟩ <;> dsimp only [gzprintf_contract] at hcp
    all_goals try exact False.elim hcp
    obtain ⟨⟨hrdy, _, _⟩, _⟩ := hcp
    obtain ⟨⟨r, rfl⟩, hdisj⟩ := hpo
    refine ⟨.int .i32 r, by simpa [gzwriteTU_fn_gzprintf, fnDefSig, CTy.isVoid, castVal_unqual, CTy.unqual] using
      C99.Proof.castVal_int_self m' .i32 r, ?_⟩
    have hpost : gzprintf_contract.post prog.tags owned v m (file :: format :: vaArgs) (.int .i32 r) m' v := by
      simp [gzprintf_contract]
    rcases hdisj with ⟨heff, hstr⟩ | ⟨gb, hhd, hall⟩
    · exact gzwa_q_of_eff hInv heff
        (fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim))
        (fun _ hf => False.elim hf) (fun _ h => Or.inl h) hpost (hInv.os_ro heff hstr)
    · simp only [gzwriteTU_fn_gzprintf, List.length, List.take, List.getElem?_cons_zero, Option.some.injEq] at hhd
      subst hhd
      rcases hrdy with hc | ⟨_, ⟨gb', hpb, hhas⟩⟩
      · cases hc
      injection hpb with hgb; subst hgb
      obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hinv, hown, _⟩ := hInv.lookup_gz hhas
      obtain ⟨gw', F, hR⟩ := hall gw hbid hinv
      obtain ⟨owned', hownf, hown', hInv'⟩ := hstep.2 v owned m os m' os' gw gw' hInv (by rw [hbid]; exact hhas) hinv F
        (by rw [F.1.2.2.2.1, hbid]; exact hR)
      obtain ⟨_, mr, mb, heff, hbnd⟩ := F
      refine gzwa_q_of_eff (owned' := owned') hInv heff (fun b _ hb => ?_) (fun b ha => hown' b ha.1) hownf hpost hInv'
      rcases hb with h1 | h1 | h1
      · rcases hbnd b (Or.inl h1) with h2 | h2
        · exact Or.inl (hown b h2)
        · exact Or.inr (hown' b h2)
      · rcases hbnd b (Or.inr h1) with h2 | h2
        · exact Or.inl (hown b h2)
        · exact Or.inr (hown' b h2)
      · exact Or.inl (hown b h1.1)

end Zlib.Proof.GzwriteApi
