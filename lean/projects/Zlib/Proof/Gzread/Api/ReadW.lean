import Zlib.Proof.Gzread.Api.InvW

/-! # `gzra_safe_of_bodyW` with an OS-dependent caller fact (`Zlib.Proof.GzreadApiReadW`)

`GzraPreWX extra fi` / `gzra_safe_of_bodyWX`: as `GzraPreW` / `gzra_safe_of_bodyW`, but the caller fact
`extra m os args` may use the OS state, the invariant and the `ContractSafe` premise that the arguments avoid
`errno` and the current `strerror` buffer (needed for `GzReadPre`'s disjointness of the buffer). -/

namespace Zlib.Proof.GzreadApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Body precondition of a public read function with the handle at argument `fi` and an extra
caller fact `extra` (which may use the OS state) (e.g. writability of the buffer, from the contract's `requires`). -/
def GzraPreWX (extra : Mem → OSState → List Val → Prop) (fi : Nat) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧ extra m os args ∧ ∃ file, args[fi]? = some file ∧
    (file = .null ∨ ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧ GzStateInv prog.tags gEnv m gw ∧
      HeapBlocksFreshFromLib m0 os0 gw.ownedList ∧ OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) ∧
      GzStrmMsgSafe prog.tags m os gw.gzBid)

/-- `ContractSafe` of a public read function (handle at argument `fi`, written buffer at argument `bi`)
from its body VC against `GzraPreW` / `GzraPostW`. -/
private theorem osLocalEffect_meta_of_not_freed {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hnf : ¬ f b) (hne : b ≠ os.errnoBlk)
    (hns : os.strerrorBlk ≠ some b) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' := by
  by_cases htm : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.2.2.1 b blk hb hne htm hnf (fun h => absurd h hns)
    exact ⟨blk', hb', hmeta⟩
  · have hnot := not_or.mp htm
    exact ⟨blk, (heff.2.2.2.2.1 b (by simp [hb]) hnot.1 hnot.2 hnf hne (fun h => absurd h hns)).trans hb,
      BlockMetaEq.refl blk⟩

/-- Variant of `gzra_safe_of_bodyWX` whose postcondition obligation also receives
block-metadata preservation for untouched/mutated non-owned caller blocks. -/
theorem gzra_safe_of_bodyWX_meta {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} {c : FnContract ClientView}
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)}
    {fn : FnDef} {annS annT : AnnStmt} {protoRetTy : CTy} {protoParamTys : List CTy}
    {retOk : List Val → Val → Prop} {extra : Mem → OSState → List Val → Prop} {fi bi : Nat}
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    (hfn : prog.fns c.fnName = some fn) (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (heS : annS.erase = fn.body) (heT : annT.erase = fn.body)
    (hretTy : fn.retTy.isVoid = false) (hrv : ∀ args rv, retOk args rv → ValScalarTyped fn.retTy rv)
    (hp0 : ¬ (match c.paramTys[0]?.map CTy.unqual with
         | some (.ptr inner) => match inner.unqual with | .structTy "z_stream_s" => true | _ => false
         | _ => false))
    (hrdy : ∀ owned v m args, c.pre prog.tags owned v m args → ∃ file, args[fi]? = some file ∧ GzReady v file)
    (hextra : ∀ v owned m os args, ZlibInv prog gEnv m0 os0 v owned m os → c.pre prog.tags owned v m args →
      (∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) → extra m os args)
    (hdisj : ∀ owned v m args b, c.pre prog.tags owned v m args → (args[bi]?).bind PtrBlock = some b → ¬ owned b)
    (hmod : ∀ owned v m args b, c.pre prog.tags owned v m args → (args[bi]?).bind PtrBlock = some b →
      c.modSet prog.tags owned v m args b)
    (hcast : ∀ owned v m (os : OSState) args m' ret, c.pre prog.tags owned v m args → retOk args ret →
      (∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      (∀ b blk, m.blocks b = some blk → ¬ owned b → b ≠ os.errnoBlk → os.strerrorBlk ≠ some b →
        ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') →
      ∃ cv, (if protoRetTy.isVoid = true then cv = .void else Sem.castVal m' protoRetTy ret = some cv) ∧
        c.post prog.tags owned v m args cv m' v)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs fn annS annT (GzraPreWX extra fi prog gEnv m0 os0)
      (fun m os args ret m' os' => GzraPostW retOk fi bi prog gEnv m0 os0 m os args ret m' os' ∧
        GzraRestImp fi prog.tags m args m')) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine vcFnSafeSplit_to_contractSafe (pre := GzraPreWX extra fi prog gEnv m0 os0)
    (post := fun m os args ret m' os' => GzraPostW retOk fi bi prog gEnv m0 os0 m os args ret m' os' ∧
      GzraRestImp fi prog.tags m args m')
    hfn hname hnonvar hproto hptys hsimple heS heT
    (Or.inr ⟨hretTy, fun _ _ args rv _ _ hp => hrv args rv hp.1.1⟩)
    (fun _ _ _ _ _ _ _ hle hblks hpo => ⟨gzraW_post_ext hle hblks hpo.1, hpo.2.congr_post hblks⟩)
    (fun _ _ _ _ _ _ _ hb hp => hp.1.2.2.1 hb) hvc ?_ ?_
  · intro v owned m os args hInv hcp _ hdis _
    obtain ⟨file, hfile, hrd⟩ := hrdy owned v m args hcp
    refine ⟨hInv.toLibGlobalsOk, hextra v owned m os args hInv hcp hdis, file, hfile, ?_⟩
    rcases hrd with rfl | ⟨⟨b0, rfl⟩, gb, hpb, hhas⟩
    · exact Or.inl rfl
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, hgw_own, hfresh⟩ := hInv.lookup_gz hhas
    subst hgb
    exact Or.inr ⟨gw, rfl, hgwinv, hfresh,
      fun b hb => let ⟨h1, h2, h3, h4⟩ := hInv.strerrorValid hb; ⟨fun hm => h1 (hgw_own b hm), h2, h3, h4⟩,
      hInv.gzMsgSafe gw.gzBid hhas⟩
  · intro v owned m os args ret m' os' hInv hcp _ hdo hstrm hpo
    obtain ⟨⟨hr, _, _, hcase⟩, hRI⟩ := hpo
    rcases hcase with ⟨heff, hstr⟩ | ⟨gb, hhd, hmode, hstep⟩
    · obtain ⟨cv, hcv, hcpost⟩ := hcast owned v m os args m' ret hcp hr hdo
        (fun b blk hb _ hne hns => osLocalEffect_meta_of_not_freed heff hb id hne hns)
      have hInv' := hInv.os_ro heff hstr
      exact ⟨cv, hcv, owned, v, hcpost,
        fun key k hmem _ => by
          have hbeq : m'.blocks key.1 = m.blocks key.1 :=
            OSLocalEffect.blocks_eq_of_isSome heff (hInv.stream_blk_some hmem)
              (touchesBlock_nil _) id id (hInv.stream_ne_errno hmem) (fun _ => hstr)
          simp [Mem.readBytes, hbeq],
        hInv', fun b hb => Or.inl hb, OSLocalEffect.to_osStepPreserved heff,
        OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨touchesBlock_nil b, id, id,
          fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))), fun _ => hstr⟩) (fun _ _ _ h => h),
        OSLocalEffect.to_noHeapLeak heff (fun _ h => h.elim), hInv'.empty_owned⟩
    obtain ⟨file, hfile, hrd⟩ := hrdy owned v m args hcp
    rw [hfile, Option.some.injEq] at hhd
    subst hhd
    rcases hrd with hc | ⟨_, gb', hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, hgw_own, hfresh⟩ := hInv.lookup_gz hhas
    subst hgb
    obtain ⟨gw', F, hT⟩ := hstep gw rfl hgwinv (gzraW_stepPre_of_inv hInv hhas hgwinv hgw_own hfresh hmode)
    have hrr : GzReadRest prog.tags m' gw'.gzBid := by
      rw [F.1.2.2.1]; exact hRI _ hfile (hInv.gzReadRest _ hhas)
    have hU_str : ∀ key k, gzraBufSet m args bi key.1 → (key, k) ∉ v.streams := fun key k hb hk => by
      have h := (hstrm key k hk (hmod owned v m args key.1 hcp hb.1)).1
      exact hp0 (by
        cases h0 : c.paramTys[0]?.map CTy.unqual with
        | none => simp [h0] at h
        | some t =>
          cases t with
          | ptr inner => simp [h0] at h ⊢; simp [h]
          | _ => simp [h0] at h)
    obtain ⟨owned', hfr, hgw'own, hInv'⟩ := gzra_invStepW_of_apart hInv hhas hgwinv (hW10 _ _ _ _ hInv)
      (fun b hb => hdisj owned v m args b hcp hb.1) (fun b hb => hb.2) hU_str F hT hrr (gzraBufSet_ne_errno hdo)
    obtain ⟨_, mr, mb, heff, hmodF⟩ := F
    have hnt_streams : ∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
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
        (hfr key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
      have hbeq : m'.blocks key.1 = m.blocks key.1 :=
        OSLocalEffect.blocks_eq_of_isSome heff hsome
          (fun ht => by
            rcases hmodF key.1 (Or.inl ht) with h | h | h
            · exact hnot_own (hgw_own _ h)
            · exact hnot_own' (hgw'own _ h)
            · exact hU_str key k h hmem)
          (fun hm => by
            rcases hmodF key.1 (Or.inr hm) with h | h | h
            · exact hnot_own (hgw_own _ h)
            · exact hnot_own' (hgw'own _ h)
            · exact hU_str key k h hmem)
          (fun hf => hnot_own (hgw_own _ hf.1))
          (hInv.stream_ne_errno hmem)
          (fun hs => False.elim (hInv.strerrorApart key k hmem hs))
      simp [Mem.readBytes, hbeq]
    obtain ⟨cv, hcv, hcpost⟩ := hcast owned v m os args m' ret hcp hr hdo
      (fun b blk hb hno hne hns => osLocalEffect_meta_of_not_freed heff hb (fun hf => hno (hgw_own b hf.1)) hne hns)
    refine ⟨cv, hcv, owned', v, hcpost, hnt_streams, hInv', hfr, OSLocalEffect.to_osStepPreserved heff, ?_,
      OSLocalEffect.to_noHeapLeak heff (fun b ha => hgw'own b ha.1), hInv'.empty_owned⟩
    refine OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna ?_, fun hm => hna ?_,
      fun hf => hna (Or.inl (hgw_own b hf.1)), fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))),
      fun hs => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))) hna⟩)
      (fun b _ hna ha => hna (Or.inr (Or.inl (hgw'own b ha.1))))
    · rcases hmodF b (Or.inl ht) with h | h | h
      · exact Or.inl (hgw_own b h)
      · exact Or.inr (Or.inl (hgw'own b h))
      · exact Or.inr (Or.inr (Or.inl (hmod owned v m args b hcp h.1)))
    · rcases hmodF b (Or.inr hm) with h | h | h
      · exact Or.inl (hgw_own b h)
      · exact Or.inr (Or.inl (hgw'own b h))
      · exact Or.inr (Or.inr (Or.inl (hmod owned v m args b hcp h.1)))

theorem gzra_safe_of_bodyWX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} {c : FnContract ClientView}
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)}
    {fn : FnDef} {annS annT : AnnStmt} {protoRetTy : CTy} {protoParamTys : List CTy}
    {retOk : List Val → Val → Prop} {extra : Mem → OSState → List Val → Prop} {fi bi : Nat}
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    (hfn : prog.fns c.fnName = some fn) (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (heS : annS.erase = fn.body) (heT : annT.erase = fn.body)
    (hretTy : fn.retTy.isVoid = false) (hrv : ∀ args rv, retOk args rv → ValScalarTyped fn.retTy rv)
    (hp0 : ¬ (match c.paramTys[0]?.map CTy.unqual with
         | some (.ptr inner) => match inner.unqual with | .structTy "z_stream_s" => true | _ => false
         | _ => false))
    (hrdy : ∀ owned v m args, c.pre prog.tags owned v m args → ∃ file, args[fi]? = some file ∧ GzReady v file)
    (hextra : ∀ v owned m os args, ZlibInv prog gEnv m0 os0 v owned m os → c.pre prog.tags owned v m args →
      (∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) → extra m os args)
    (hdisj : ∀ owned v m args b, c.pre prog.tags owned v m args → (args[bi]?).bind PtrBlock = some b → ¬ owned b)
    (hmod : ∀ owned v m args b, c.pre prog.tags owned v m args → (args[bi]?).bind PtrBlock = some b →
      c.modSet prog.tags owned v m args b)
    (hcast : ∀ owned v m args m' ret, c.pre prog.tags owned v m args → retOk args ret →
      ∃ cv, (if protoRetTy.isVoid = true then cv = .void else Sem.castVal m' protoRetTy ret = some cv) ∧
        c.post prog.tags owned v m args cv m' v)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs fn annS annT (GzraPreWX extra fi prog gEnv m0 os0)
      (fun m os args ret m' os' => GzraPostW retOk fi bi prog gEnv m0 os0 m os args ret m' os' ∧
        GzraRestImp fi prog.tags m args m')) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c :=
  gzra_safe_of_bodyWX_meta hW10 hfn hname hnonvar hproto hptys hsimple heS heT hretTy hrv hp0 hrdy hextra hdisj hmod
    (fun owned v m _ args m' ret hcp hr _ _ => hcast owned v m args m' ret hcp hr) hvc

end Zlib.Proof.GzreadApi
