import Zlib.Proof.Deflate.Api.Set.Dict

/-!
# `deflateSetDictionary`: pre/post, `FrozenCallSpec`, and `ContractSafe` lift
(`Zlib.Proof.DeflateApiSetDict2`)

`deflateSetDictionary_safe_of` lifts the body VC `DeflateSetDictVC` (the remaining segment) to
`ContractSafe` for `Zlib.Deflate.deflateSetDictionary_contract`.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Entry facts carried from `StreamStateInv` (`data_type` initialised and the rest slack). -/
abbrev SDEnt (tags : TypeEnv) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  (∃ dt, readIntField? tags m strmPtr "z_stream_s" "data_type" = some dt) ∧ DeflateRestSlack tags m dw

theorem sdEnt_congr {tags : TypeEnv} {m1 m2 : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hb : ∀ b, m2.blocks b = m1.blocks b) (h : SDEnt tags m1 (.ptr sb soff) dw) : SDEnt tags m2 (.ptr sb soff) dw :=
  ⟨let ⟨dt, hdt⟩ := h.1; ⟨dt, (readIntField?_congr_block tags (hb sb)).trans hdt⟩,
    DeflateRestSlack.congr_block (hb _) h.2⟩

theorem dapi_lookup_deflate_ent {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) {sb : BlockId} {so : Int64}
    (hhas : ((sb, so), .deflate) ∈ v.streams) :
    ∃ dw, DeflateStateInv prog.tags gEnv m (.ptr sb so) dw ∧ SDEnt prog.tags m (.ptr sb so) dw ∧
      ¬ owned sb ∧ (∀ b ∈ dw.ownedList, owned b) := by
  obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, _⟩ := hInv.lookup_stream hhas
  cases sw with
  | inflate _ | inflateBack _ => cases hk
  | deflate dw => exact ⟨dw, hsw_inv.1, hsw_inv.2, hnot_sb, hsw_own⟩

/-- Post-state shape of `deflateSetDictionary` (mutates the `z_stream` cell and the owned blocks). -/
def SetDictMutPost (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (strmPtr : Val) (m' : Mem) : Prop :=
  MemBlocksUnchanged m m' ∨
  ∃ sb soff dw, strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    ((∃ dt, readIntField? prog.tags m' strmPtr "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags m' dw) ∧
    LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] (fun b => b ∈ dw.ownedList)
      (fun _ => False) (fun _ => False)

def DeflateSetDictPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (strmPtr dictPtr : Val) (dlen : BitVec IntKind.u32.bits), args = [strmPtr, dictPtr, .int .u32 dlen] ∧
    (strmPtr = .null ∨
     ∃ sb soff dw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m strmPtr dw ∧ SDEnt prog.tags m strmPtr dw ∧ sb ∉ dw.ownedList ∧
       (∃ v, readField? prog.tags m strmPtr "z_stream_s" "next_in" = some v) ∧
       (∃ n, readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some n) ∧
       (∃ n, readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some n) ∧
       (dictPtr = .null ∨
        (Readable m dictPtr dlen.toNat ∧ DisjointFrom dictPtr (fun b => b ∈ dw.ownedList ∨ b = sb))))

def DeflateSetDictPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (strmPtr dictPtr : Val) (dlen r : BitVec IntKind.u32.bits), args = [strmPtr, dictPtr, .int .u32 dlen] ∧
    ret = .int .i32 r ∧ SetDictMutPost prog gEnv m os strmPtr m'

/-- Remaining segment of `deflateSetDictionary`: an annotation of its body and the body VC. -/
def DeflateSetDictVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∃ (ann : AnnStmt) (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)),
    ann.erase = deflateTU_fn_deflateSetDictionary.body ∧
    vcFn prog zlibPointerConfig specs deflateTU_fn_deflateSetDictionary ann
      (DeflateSetDictPre prog gEnv m0 os0) (DeflateSetDictPost prog gEnv m0 os0)

noncomputable def deflateSetDictSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hvc : DeflateSetDictVC h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateSetDictionary
      (DeflateSetDictPre prog gEnv m0 os0) (DeflateSetDictPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect hvc.choose_spec.choose
    deflateTU_fn_deflateSetDictionary hvc.choose
    (DeflateSetDictPre prog gEnv m0 os0) (DeflateSetDictPost prog gEnv m0 os0)
    h.prog_fns_deflateSetDictionary hvc.choose_spec.choose_spec.1
    (fun p hp => by simp [deflateTU_fn_deflateSetDictionary] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, dp0, l0, rfl, hpre_or⟩ ⟨hos, _, sp1, dp1, l1, r, hargs1, _, hpost⟩
      injection hargs1 with ha1 _; subst ha1 hos
      rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', _, heff⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, dw0, hpt, htc, hdw0, _⟩
        · cases hbad
        injection hpt with e1 e2; subst sb so
        obtain ⟨sblk, hsb⟩ : ∃ sblk, m_clean.blocks sb0 = some sblk := by
          rcases htc with ⟨_, _, sblk, hpt', hsb, _⟩; cases hpt'; exact ⟨sblk, hsb⟩
        have hdw0m := DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hdw0
        have hst_eq : dw0.stBid = dw.stBid := by
          have e := hdw0m.1.2.2.1.symm.trans hdw.1.2.2.1
          injection e with e1; injection e1
        have := DeflateWitness.unique_of_alloc hst_eq hdw0m.1.toAllocInv hdw.1.toAllocInv; subst this
        refine ⟨_, (fun b => b ∈ dw0.ownedList), (fun _ => False), (fun _ => False), heff,
          fun x hx => ⟨?_, fun hm => ?_⟩⟩
        · rintro ⟨r', hr', hrb⟩; simp only [List.mem_singleton] at hr'; subst hr'
          dsimp only at hrb; subst hrb; exact hslot.not_mem_of_some hsb hx
        · obtain ⟨blk, hbm, _⟩ := DeflateStateInv.owned_heap hdw0 x hm
          exact hslot.not_mem_of_some hbm hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, dp, l, r, hargs, hret, hpost⟩
      refine ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, dp, l, r, hargs, hret, ?_⟩
      rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', ⟨⟨dt, hdt⟩, hslk⟩, heff⟩
      · exact Or.inl ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩
      · exact Or.inr ⟨sb, so, dw, rfl, hdw, DeflateStateInv.congr_all hblks hdw',
          ⟨⟨dt, (readIntField?_congr_block prog.tags (hblks sb)).trans hdt⟩,
            DeflateRestSlack.congr_block (hblks _) hslk⟩, heff.post_ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, dp, l, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, dp, l, rfl, hor.imp id fun ⟨sb, so, dw, h1, htc, hdw, hent, hn, hni, hai, hti, hd⟩ => ?_⟩
      subst h1
      have hsb : ∃ sblk, m_clean.blocks sb = some sblk := by
        rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
      obtain ⟨sblk, hsb'⟩ := hsb
      have hag := hslot.agree sb (hslot.not_mem_of_some hsb')
      refine ⟨sb, so, dw, rfl, TypedCell.slot hslot htc, DeflateStateInv.slot hslot ⟨sblk, hsb'⟩ hdw,
        ⟨let ⟨dt, hdt⟩ := hent.1; ⟨dt, (readIntField?_congr_block prog.tags hag).trans hdt⟩,
          DeflateRestSlack.congr_block (by
            obtain ⟨sb', hsb'', _⟩ := hdw.1.2.1; exact (hslot.blocks_eq_of_some hsb'').trans hsb''.symm) hent.2⟩,
        hn, ?_, ?_, ?_,
        hd.imp id fun ⟨hrd, hdj⟩ => ⟨hslot.readable hrd, hdj⟩⟩
      · obtain ⟨v, hv⟩ := hni; exact ⟨v, (readField?_congr_block prog.tags hag).trans hv⟩
      · obtain ⟨v, hv⟩ := hai; exact ⟨v, (readNatField?_congr_block prog.tags hag).trans hv⟩
      · obtain ⟨v, hv⟩ := hti; exact ⟨v, (readNatField?_congr_block prog.tags hag).trans hv⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, dp0, l0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, dp1, l1, r, hargs1, hret, hpost⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest; injection hrest with ha3
      injection ha3 with _ e3
      subst ha1 ha2 e3
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, dp0, l0, r, rfl, hret, ?_⟩
      rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', ⟨⟨dt, hdt⟩, hslk⟩, heff⟩
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · rcases hpre_or with hbad | ⟨sb0, so0, dw0, hpt, htc, hdw0, _⟩
        · cases hbad
        injection hpt with e1 e2; subst sb so
        obtain ⟨sblk, hsb⟩ : ∃ sblk, m_clean.blocks sb0 = some sblk := by
          rcases htc with ⟨_, _, sblk, hpt', hsb, _⟩; cases hpt'; exact ⟨sblk, hsb⟩
        have hdw0m := DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hdw0
        have hst_eq : dw0.stBid = dw.stBid := by
          have e := hdw0m.1.2.2.1.symm.trans hdw.1.2.2.1
          injection e with e1; injection e1
        have := DeflateWitness.unique_of_alloc hst_eq hdw0m.1.toAllocInv hdw.1.toAllocInv; subst this
        have hnot_sb := hslot.not_mem_of_some hsb
        have hnot_st : dw0.stBid ∉ bs := by
          obtain ⟨blk, hbm, _⟩ := DeflateStateInv.owned_heap hdw0 dw0.stBid (by simp [DeflateWitness.ownedList])
          exact hslot.not_mem_of_some hbm
        refine Or.inr ⟨sb0, so0, dw0, rfl, hdw0, DeflateStateInv.drop (fun b hb => ?_) hnot_sb hdw',
          ⟨⟨dt, (readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hnot_sb)).trans hdt⟩,
            DeflateRestSlack.congr_block (dropBlks_blocks_not_mem m_after bs hnot_st) hslk⟩,
          heff.post_drop hslot (fun _ _ h => False.elim h)⟩
        obtain ⟨blk, hbm, _⟩ := DeflateStateInv.owned_heap hdw0 b hb
        exact hslot.not_mem_of_some hbm)
    hvc.choose_spec.choose_spec.2

/-- `ContractSafe` for `deflateSetDictionary`, given the body VC segment `DeflateSetDictVC`. -/
theorem deflateSetDictionary_safe_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hvc : DeflateSetDictVC h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract := by
  refine (deflateSetDictSpec h userExt hvc).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateSetDictionary rfl
    (fun p hp => by simp [deflateTU_fn_deflateSetDictionary] at hp; rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, dict, dlen, rfl, _, _, ⟨dBv, rfl⟩⟩ := argsWellTyped_3 hawt
      rcases hcp with ⟨hsa, hinit, hdict_or⟩
      refine ⟨hInv.toLibGlobalsOk, strm, dict, dBv, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc, _⟩
      · exact Or.inl rfl
      · obtain ⟨dw, hdw, hent, hnot_sb, hown⟩ := dapi_lookup_deflate_ent hInv hhas
        rcases hinit with hbad | ⟨hni, hai, hti⟩
        · cases hbad
        refine Or.inr ⟨sb, so, dw, rfl, htc, hdw, hent, fun hm => hnot_sb (hown sb hm), hni, hai, hti, ?_⟩
        rcases hdict_or with hbad | rfl | ⟨hrd, hdisj_o, hpd⟩
        · cases hbad
        · exact Or.inl rfl
        · right; refine ⟨hrd, fun b hpb_d hm => ?_⟩
          rcases hm with hown_b | rfl
          · exact hdisj_o b hpb_d (hown b hown_b)
          · exact hpd b hpb_d rfl)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, dict, dlen, rfl, _, _, ⟨dBv, rfl⟩⟩ := argsWellTyped_3 hawt
  rcases hpo with ⟨hos, _, strm1, d1, l1, r, hargs1, rfl, hpost⟩
  subst os'; injection hargs1 with ha1 _; subst ha1
  rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', hdt, heff⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by dsimp only [Zlib.Deflate.deflateSetDictionary_contract]; try simp,
      hInv.roExt (MemUnchanged.roExt hmu),
      fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
  · rcases hcp with ⟨hsa, _⟩
    rcases hsa with hbad | ⟨⟨sb', so', hzp, hhas⟩, htc, _⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    have hso0 : 0 ≤ so.toInt := by
      rcases htc with ⟨_, _, _, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
    obtain ⟨dw0, hdw0, _, hown0, _⟩ := ZlibInv.lookup_deflate hInv hhas
    have hst_eq : dw0.stBid = dw.stBid := by
      have e := hdw0.1.2.2.1.symm.trans hdw.1.2.2.1
      injection e with e1; injection e1
    have := DeflateWitness.unique_of_alloc hst_eq hdw0.1.toAllocInv hdw.1.toAllocInv; subst this
    have heff0 : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun b => b ∈ dw0.ownedList) (fun _ => False) (fun _ => False) := by
      simpa using heff
    have hInv' := ZlibInv.mut_deflate_strm_sd hInv hhas hdw hdw' hdt htc heff0
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun b => b ∈ dw0.ownedList), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff0,
      (fun b _ htm => by
        rcases htm with ⟨rg, hrg, hrb⟩ | hm | h
        · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
        · exact Or.inl (hown0 b hm)
        · exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by dsimp only [Zlib.Deflate.deflateSetDictionary_contract]; try simp, hInv',
      fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
        fun b hb => Or.inl (hown0 b hb), (fun _ h => h.elim)⟩⟩

end Zlib.Proof.DeflateApi
