import Zlib.Proof.Gzread.Api.Inv

/-! # Public `gzread.c` functions: a common body pre/post and the `ContractSafe` bridge
(`Zlib.Proof.GzreadApiBase`)

`GzraPre` / `GzraPost` are the pre/post of the body VC of a public read function that writes no caller block:
either nothing observable happens (`OSLocalEffect … [] False False False`: `NULL`, wrong mode, early returns), or
the handle is a `GZ_READ` handle and a coherent read step `FrozenGzReadStepPost m os gw (fun _ => False) m' os' gw'`
with a tight post invariant is taken.  `gzra_postImp` rebuilds `ZlibInv` from it (through
`gzra_invStep_of_apart`, under W10 = `StreamsApartStrerror`). -/

namespace Zlib.Proof.GzreadApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def GzraPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧ ∃ file rest, args = file :: rest ∧
    (file = .null ∨ ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧ GzStateInv prog.tags gEnv m gw ∧
      HeapBlocksFreshFromLib m0 os0 gw.ownedList ∧ OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) ∧
      GzStrmMsgSafe prog.tags m os gw.gzBid)

def GzraPost (retOk : Val → Prop) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  retOk ret ∧ (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
  ((OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∧
      os'.strerrorBlk = os.strerrorBlk) ∨
    ∃ gb, args.head? = some (.ptr gb 0) ∧
      readIntField? prog.tags m (.ptr gb 0) "gz_state" "mode" = some 7247 ∧
      ∀ gw : GzWitness, gw.gzBid = gb → GzStateInv prog.tags gEnv m gw → GzReadStepPre prog gEnv m0 os0 m os gw →
        ∃ gw', FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw' ∧
          GzStateInv prog.tags gEnv m' gw')

/-- `GzraPre` with the read-side rest clause of the handle at entry. -/
def GzraPreR (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  GzraPre prog gEnv m0 os0 m os args ∧ ∀ gb, args[0]? = some (.ptr gb 0) → GzReadRest prog.tags m gb

/-- `GzraPost` with the read-side rest clause carried from entry to exit (handle at argument 0). -/
def GzraPostR (retOk : Val → Prop) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzraPost retOk prog gEnv m0 os0 m os args ret m' os' ∧ GzraRestImp 0 prog.tags m args m'

/-- The step precondition of a live read handle of `ZlibInv`. -/
theorem gzra_stepPre_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {gw : GzWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) (hhas : gw.gzBid ∈ v.gzFiles)
    (hgw : GzStateInv prog.tags gEnv m gw) (hown : ∀ b ∈ gw.ownedList, owned b)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    GzReadStepPre prog gEnv m0 os0 m os gw :=
  ⟨hInv.toLibGlobalsOk, GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hgw, hmode, hfresh,
    fun b hb => let ⟨h1, h2, h3, h4⟩ := hInv.strerrorValid hb; ⟨fun hm => h1 (hown b hm), h2, h3, h4⟩,
    hInv.gzMsgSafe gw.gzBid hhas⟩

/-- `hpostImp` of `vcFnSafeSplit_to_contractSafe` for `GzraPost`. -/
theorem gzra_postImp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    {c : FnContract ClientView} {retOk : Val → Prop} {protoRetTy : CTy}
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    (hrdy : ∀ owned v m args, c.pre prog.tags owned v m args → ∃ file rest, args = file :: rest ∧ GzReady v file)
    (hcast : ∀ owned v m args m' ret, c.pre prog.tags owned v m args → retOk ret →
      ∃ cv, (if protoRetTy.isVoid = true then cv = .void else Sem.castVal m' protoRetTy ret = some cv) ∧
        c.post prog.tags owned v m args cv m' v) :
    ∀ v owned m os args ret m' os',
      ZlibInv prog gEnv m0 os0 v owned m os → c.pre prog.tags owned v m args →
      GzraPost retOk prog gEnv m0 os0 m os args ret m' os' ∧ GzraRestImp 0 prog.tags m args m' →
      ∃ cv,
        (if protoRetTy.isVoid = true then cv = .void else Sem.castVal m' protoRetTy ret = some cv) ∧
        (∃ owned' v',
          c.post prog.tags owned v m args cv m' v' ∧
          (∀ key k, (key, k) ∈ v.streams →
            (args[0]? ≠ some (.ptr key.1 key.2) ∨
              (match c.paramTys[0]?.map CTy.unqual with
               | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
            m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
            m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
          Zlib.Spec.OwnershipStep m m' owned owned' ∧
          Zlib.Spec.OSStepPreserved m os os' ∧
          Zlib.Spec.FramePreserved m m' (fun b =>
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          Zlib.Spec.NoHeapLeak m m' owned' ∧
          (v'.isEmpty → ∀ b, ¬ owned' b)) := by
  intro v owned m os args ret m' os' hInv hcp hpo
  obtain ⟨⟨hr, _, _, hcase⟩, hRI⟩ := hpo
  obtain ⟨cv, hcv, hcpost⟩ := hcast owned v m args m' ret hcp hr
  refine ⟨cv, hcv, ?_⟩
  rcases hcase with ⟨heff, hstr⟩ | ⟨gb, hhd, hmode, hstep⟩
  · have hInv' := hInv.os_ro heff hstr
    exact ⟨owned, v, hcpost,
      fun key k hmem _ => by
        have hbeq : m'.blocks key.1 = m.blocks key.1 :=
          OSLocalEffect.blocks_eq_of_isSome heff (hInv.stream_blk_some hmem)
            (touchesBlock_nil _) id id (hInv.stream_ne_errno hmem) (fun _ => hstr)
        simp [Mem.readBytes, hbeq],
      hInv', ownershipStep_same, OSLocalEffect.to_osStepPreserved heff,
      OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨touchesBlock_nil b, id, id,
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))), fun _ => hstr⟩) (fun _ _ _ h => h),
      OSLocalEffect.to_noHeapLeak heff (fun _ h => h.elim), hInv'.empty_owned⟩
  · obtain ⟨file, rest, rfl, hrd⟩ := hrdy owned v m args hcp
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases hrd with hc | ⟨_, gb', hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, hgw_own, hfresh⟩ := hInv.lookup_gz hhas
    subst hgb
    obtain ⟨gw', F, hT⟩ := hstep gw rfl hgwinv (gzra_stepPre_of_inv hInv hhas hgwinv hgw_own hfresh hmode)
    have hrr : GzReadRest prog.tags m' gw'.gzBid := by
      rw [F.1.2.2.1]; exact hRI _ rfl (hInv.gzReadRest _ hhas)
    obtain ⟨owned', hfr, hgw'own, hInv'⟩ := gzra_invStep_of_apart hInv hhas hgwinv (hW10 _ _ _ _ hInv) F hT hrr
    obtain ⟨_, mr, mb, heff, hmodF⟩ := F
    have hnt_streams : ∀ key k, (key, k) ∈ v.streams →
        ( (Val.ptr gw.gzBid 0 :: rest)[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with
           | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
      intro key k hmem _
      have hsome := hInv.stream_blk_some hmem
      have hnot_own : ¬ owned key.1 := by
        rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
        rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
        have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
      have hnot_own' : ¬ owned' key.1 := fun ho' =>
        (hfr.1 key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
      have hbeq : m'.blocks key.1 = m.blocks key.1 :=
        OSLocalEffect.blocks_eq_of_isSome heff hsome
          (fun ht => by
            rcases hmodF key.1 (Or.inl ht) with h | h | h
            · exact hnot_own (hgw_own _ h)
            · exact hnot_own' (hgw'own _ h)
            · exact h.elim)
          (fun hm => by
            rcases hmodF key.1 (Or.inr hm) with h | h | h
            · exact hnot_own (hgw_own _ h)
            · exact hnot_own' (hgw'own _ h)
            · exact h.elim)
          (fun hf => hnot_own (hgw_own _ hf.1))
          (hInv.stream_ne_errno hmem)
          (fun hs => False.elim (hInv.strerrorApart key k hmem hs))
      simp [Mem.readBytes, hbeq]
    refine ⟨owned', v, hcpost, hnt_streams, hInv', hfr, OSLocalEffect.to_osStepPreserved heff, ?_,
      OSLocalEffect.to_noHeapLeak heff (fun b ha => hgw'own b ha.1), hInv'.empty_owned⟩
    refine OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna ?_, fun hm => hna ?_,
      fun hf => hna (Or.inl (hgw_own b hf.1)), fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))),
      fun hs => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))) hna⟩)
      (fun b _ hna ha => hna (Or.inr (Or.inl (hgw'own b ha.1))))
    · rcases hmodF b (Or.inl ht) with h | h | h
      · exact Or.inl (hgw_own b h)
      · exact Or.inr (Or.inl (hgw'own b h))
      · exact h.elim
    · rcases hmodF b (Or.inr hm) with h | h | h
      · exact Or.inl (hgw_own b h)
      · exact Or.inr (Or.inl (hgw'own b h))
      · exact h.elim

theorem gzra_post_ext {retOk : Val → Prop} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzraPost retOk prog gEnv m0 os0 m os args rv m1 os') : GzraPost retOk prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨hr, hb1, hb2, hcase⟩ := hpo
  refine ⟨hr, hb1, hb2, ?_⟩
  rcases hcase with ⟨heff, hstr⟩ | ⟨gb, hhd, hmode, hstep⟩
  · exact Or.inl ⟨heff.post_ext hle hblks, hstr⟩
  · refine Or.inr ⟨gb, hhd, hmode, fun gw hgb hgw hst => ?_⟩
    obtain ⟨gw', F, hT⟩ := hstep gw hgb hgw hst
    exact ⟨gw', F.post_ext hle hblks, GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hT⟩

/-- `ContractSafe` of a public read function from its body VC against `GzraPre` / `GzraPost`. -/
theorem gzra_contractSafe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} {c : FnContract ClientView}
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)}
    {fn : FnDef} {annS annT : AnnStmt} {protoRetTy : CTy} {protoParamTys : List CTy} {retOk : Val → Prop}
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    (hfn : prog.fns c.fnName = some fn) (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (heS : annS.erase = fn.body) (heT : annT.erase = fn.body)
    (hretTy : fn.retTy.isVoid = false) (hrv : ∀ rv, retOk rv → ValScalarTyped fn.retTy rv)
    (hrdy : ∀ owned v m args, c.pre prog.tags owned v m args → ∃ file rest, args = file :: rest ∧ GzReady v file)
    (hcast : ∀ owned v m args m' ret, c.pre prog.tags owned v m args → retOk ret →
      ∃ cv, (if protoRetTy.isVoid = true then cv = .void else Sem.castVal m' protoRetTy ret = some cv) ∧
        c.post prog.tags owned v m args cv m' v)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs fn annS annT (GzraPreR prog gEnv m0 os0)
      (GzraPostR retOk prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine vcFnSafeSplit_to_contractSafe (pre := GzraPreR prog gEnv m0 os0) (post := GzraPostR retOk prog gEnv m0 os0)
    hfn hname hnonvar hproto hptys hsimple heS heT
    (Or.inr ⟨hretTy, fun _ _ _ rv _ _ (hp : GzraPostR retOk prog gEnv m0 os0 _ _ _ rv _ _) => hrv rv hp.1.1⟩)
    (fun _ _ _ _ _ _ _ hle hblks hpo => ⟨gzra_post_ext hle hblks hpo.1, hpo.2.congr_post hblks⟩)
    (fun _ _ _ _ _ _ _ hb (hp : GzraPostR retOk prog gEnv m0 os0 _ _ _ _ _ _) => hp.1.2.2.1 hb) hvc ?_
    (fun v owned m os args ret m' os' hInv hcp _ _ _ hpo => gzra_postImp hW10 hrdy hcast v owned m os args
      ret m' os' hInv hcp hpo)
  intro v owned m os args hInv hcp _ _ _
  obtain ⟨file, rest, rfl, hrd⟩ := hrdy owned v m args hcp
  refine ⟨⟨hInv.toLibGlobalsOk, file, rest, rfl, ?main⟩, fun gb hg => ?rst⟩
  case rst =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    rcases hrd with hc | ⟨_, gb', hpb, hhas⟩
    · cases hc
    · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hInv.gzReadRest _ hhas
  rcases hrd with rfl | ⟨⟨b0, rfl⟩, gb, hpb, hhas⟩
  · exact Or.inl rfl
  simp only [PtrBlock, Option.some.injEq] at hpb
  subst hpb
  obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, hgw_own, hfresh⟩ := hInv.lookup_gz hhas
  subst hgb
  exact Or.inr ⟨gw, rfl, hgwinv, hfresh,
    fun b hb => let ⟨h1, h2, h3, h4⟩ := hInv.strerrorValid hb; ⟨fun hm => h1 (hgw_own b hm), h2, h3, h4⟩,
    hInv.gzMsgSafe gw.gzBid hhas⟩

end Zlib.Proof.GzreadApi
