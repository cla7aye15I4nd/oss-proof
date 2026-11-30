import Zlib.Proof.Deflate.Api.Prime.Basic
import Zlib.Proof.Inflate.Copy
import Zlib.Proof.Deflate.Api.Copy.Add

/-!
# `deflateCopy`: pre/post, `FrozenCallSpec`, and `ContractSafe` lift (`Zlib.Proof.DeflateApiCopy`)

`deflateCopy_safe_of` lifts the remaining segment `DeflateCopyVC` (an annotation of the body and
the body VC against `DeflateCopyPre` / `DeflateCopyPost`) to `ContractSafe` for
`Zlib.Deflate.deflateCopy_contract`. The new stream is registered in `ZlibInv` by the local
`ZlibInv.add_deflate_stream_local` (`DeflateApiCopyAdd`).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def DeflateCopyPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ destPtr srcPtr, args = [destPtr, srcPtr] ∧
    (destPtr = .null ∨
     ∃ db doff, destPtr = .ptr db doff ∧
       TypedCell prog.tags m destPtr (.structTy "z_stream_s") ∧
       (m0.blocks db).isNone = true ∧ db ≠ os0.errnoBlk) ∧
    (srcPtr = .null ∨
     ∃ sb soff dw, srcPtr = .ptr sb soff ∧
       TypedCell prog.tags m srcPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m srcPtr dw ∧
       ((∃ dt, readIntField? prog.tags m srcPtr "z_stream_s" "data_type" = some dt) ∧
         DeflateRestSlack prog.tags m dw) ∧
       sb ∉ dw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList ∧
       (∀ db doff, destPtr = .ptr db doff → db ≠ sb ∧ db ∉ dw.ownedList))

def DeflateCopyPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ destPtr srcPtr r, args = [destPtr, srcPtr] ∧ ret = .int .i32 r ∧
    ((destPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ db doff, destPtr = .ptr db doff ∧
       ((r.toInt = 0 ∧ ∃ dw_c,
           DeflateStateInv prog.tags gEnv m' destPtr dw_c ∧
           ((∃ dt, readIntField? prog.tags m' destPtr "z_stream_s" "data_type" = some dt) ∧
             DeflateRestSlack prog.tags m' dw_c) ∧
           (∀ b ∈ dw_c.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
             b ≠ os0.errnoBlk ∧ b ≠ db) ∧
           LocalEffect m m' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
             (fun _ => False) (fun b => b ∈ dw_c.ownedList) (fun _ => False)) ∨
        (r.toInt ≠ 0 ∧
           LocalEffect m m' os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
             (fun _ => False) (fun _ => False) (fun _ => False)))))

/-- Remaining segment: an annotation of the `deflateCopy` body and its body VC. -/
def DeflateCopyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∃ (ann : AnnStmt) (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)),
    ann.erase = deflateTU_fn_deflateCopy.body ∧
    vcFn prog zlibPointerConfig specs deflateTU_fn_deflateCopy ann
      (DeflateCopyPre prog gEnv m0 os0) (DeflateCopyPost prog gEnv m0 os0)

noncomputable def deflateCopySpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hvc : DeflateCopyVC h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateCopy
      (DeflateCopyPre prog gEnv m0 os0) (DeflateCopyPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect hvc.choose_spec.choose
    deflateTU_fn_deflateCopy hvc.choose
    (DeflateCopyPre prog gEnv m0 os0) (DeflateCopyPost prog gEnv m0 os0)
    h.prog_fns_deflateCopy hvc.choose_spec.choose_spec.1
    (fun p hp => by simp [deflateTU_fn_deflateCopy] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, d0, s0, rfl, hd0, _⟩ ⟨hos, _, d1, s1, _, hargs1, _, hor⟩
      subst os'
      injection hargs1 with h1 h2; injection h2 with h2; subst h1 h2
      rcases hor with ⟨_, _, hmu⟩ | ⟨db, doff, rfl, hres⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hd0 with hbad | ⟨db', doff', hpt, ⟨_, _, dblk, hp2, hdb0, _⟩, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hp2
        rcases hres with ⟨_, iw_c, _, _, _, heff⟩ | ⟨_, heff⟩ <;>
        · refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, id⟩⟩
          rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx; exact hslot.not_mem_of_some hdb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, d, s, r, hargs, hret, hor⟩
      subst os'
      refine ⟨rfl, LibGlobalsOk.congr_blocks hblks hlib, d, s, r, hargs, hret, hor.imp
        (fun ⟨h1, h2, hmu⟩ => ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩)
        (fun ⟨db, doff, hpt, hres⟩ => by
          subst hpt
          exact ⟨db, doff, rfl, hres.imp
            (fun ⟨hr0, iw_c, hiw_c, ⟨⟨dt, hdt⟩, hslk⟩, hfr, heff⟩ => ⟨hr0, iw_c, DeflateStateInv.congr_all hblks hiw_c,
              ⟨⟨dt, (readIntField?_congr_block prog.tags (hblks db)).trans hdt⟩,
                DeflateRestSlack.congr_block (hblks _) hslk⟩, hfr, heff.post_ext hle hblks⟩)
            (fun ⟨hne0, heff⟩ => ⟨hne0, heff.post_ext hle hblks⟩)⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, d, s, rfl, hd, hs⟩
      refine ⟨hslot.libGlobalsOk hlib, d, s, rfl,
        hd.imp id fun ⟨db, doff, hpt, ⟨_, _, dblk, hp2, hdb, h1, h2, h3⟩, hm0, hne⟩ => by
          subst hpt; cases hp2
          exact ⟨db, doff, rfl, ⟨db, doff, dblk, rfl, hslot.blocks_eq_of_some hdb, h1, h2, h3⟩, hm0, hne⟩,
        hs.imp id fun ⟨sb, soff, iw, hpt, ⟨_, _, sblk, hp2, hsb, h1, h2, h3⟩, hiw, ⟨⟨dt, hdt⟩, hslk⟩, hnot, hfr, hdisj⟩ => by
          subst hpt; cases hp2
          exact ⟨sb, soff, iw, rfl, ⟨sb, soff, sblk, rfl, hslot.blocks_eq_of_some hsb, h1, h2, h3⟩,
            DeflateStateInv.slot hslot ⟨_, hsb⟩ hiw,
            ⟨⟨dt, (readIntField?_congr_block prog.tags ((hslot.blocks_eq_of_some hsb).trans hsb.symm)).trans hdt⟩,
              DeflateRestSlack.congr_block (by
                obtain ⟨sb', hsb', _⟩ := hiw.1.2.1; exact (hslot.blocks_eq_of_some hsb').trans hsb'.symm) hslk⟩,
            hnot, hfr, hdisj⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, d0, s0, rfl, hd0, _⟩ ⟨hos_a, hlib_a, d1, s1, r, hargs1, hret, hor⟩
      subst os'
      injection hargs1 with h1 h2; injection h2 with h2; subst h1 h2
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, d0, s0, r, rfl, hret, ?_⟩
      rcases hor with ⟨h1, h2, hmu⟩ | ⟨db, doff, rfl, hres⟩
      · exact Or.inl ⟨h1, h2, hslot.drop_memBlocksUnchanged hmu⟩
      · rcases hd0 with hbad | ⟨db', doff', hpt, ⟨_, _, dblk, hp2, hdb0, _⟩, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hp2
        have hnot_db := hslot.not_mem_of_some hdb0
        exact Or.inr ⟨db, doff, rfl, hres.imp
          (fun ⟨hr0, iw_c, hiw_c, ⟨⟨dt, hdt⟩, hslk⟩, hfr, heff⟩ =>
            ⟨hr0, iw_c, DeflateStateInv.drop (fun b hb => let ⟨_, hb', hk', _⟩ := hiw_c.owned_heap b hb
                (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1) hnot_db hiw_c,
              ⟨⟨dt, (readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hnot_db)).trans hdt⟩,
                DeflateRestSlack.congr_block (dropBlks_blocks_not_mem m_after bs
                  (by
                    obtain ⟨_, hb', hk', _⟩ := hiw_c.owned_heap iw_c.stBid (by simp [DeflateWitness.ownedList])
                    exact (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1)) hslk⟩,
              fun b hb => let ⟨hnm, hm0, hne_e, hne_d⟩ := hfr b hb
                have hnot_b : b ∉ bs := fun hm => by
                  obtain ⟨b0, hb0, _⟩ := hslot.is_stack b hm
                  rw [hb0] at hnm; simp at hnm
                ⟨by rw [← hslot.agree b hnot_b]; exact hnm, hm0, hne_e, hne_d⟩,
              heff.post_drop hslot (fun _ _ h => False.elim h)⟩)
          (fun ⟨hne0, heff⟩ => ⟨hne0, heff.post_drop hslot (fun _ _ h => False.elim h)⟩)⟩)
    hvc.choose_spec.choose_spec.2

/-- `ContractSafe` for `deflateCopy`, given the remaining body-VC segment `DeflateCopyVC`. -/
theorem deflateCopy_safe_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hvc : DeflateCopyVC h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract := by
  refine (deflateCopySpec h userExt hvc).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateCopy rfl
    (fun p hp => by simp [deflateTU_fn_deflateCopy] at hp; rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨dest, src, rfl, _, _⟩ := argsWellTyped_2 hawt
      rcases hcp with ⟨hdest, hsrc, hne_ds⟩
      refine ⟨hInv.toLibGlobalsOk, dest, src, rfl, ?_, ?_⟩
      · rcases hdest with rfl | ⟨⟨db, rfl⟩, htc_d, _, _⟩
        · exact Or.inl rfl
        · obtain ⟨hm0, hne_e⟩ := Zlib.Proof.InflateSyncCopy.zStream_cell_fresh_m0 h hInv htc_d
          exact Or.inr ⟨db, 0, rfl, htc_d, hm0, hne_e⟩
      · rcases hsrc with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc_s, _⟩
        · exact Or.inl rfl
        · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
          obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
          cases sw with
          | inflate _ | inflateBack _ => cases hk
          | deflate iw =>
            refine Or.inr ⟨sb, 0, iw, rfl, htc_s, hsw_inv.1, hsw_inv.2, fun hm => hnot_sb (hsw_own sb hm), hfr,
              fun db doff hdp => ?_⟩
            subst hdp
            rcases hne_ds with hbad | hne_p
            · cases hbad
            have hdb_ne_sb : db ≠ sb := fun heq => hne_p (by simp [PtrBlock, heq])
            rcases hdest with hbad | ⟨_, _, hdisj_d, _⟩
            · cases hbad
            exact ⟨hdb_ne_sb, fun hm => hdisj_d db rfl (hsw_own db hm)⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨dest, src, rfl, _, _⟩ := argsWellTyped_2 hawt
  rcases hpo with ⟨hos_eq, _, d1, s1, r, hargs1, rfl, hor⟩
  subst os'
  injection hargs1 with h1 h2; injection h2 with h2; subst h1 h2
  rcases hor with ⟨rfl, hrm2, hmu⟩ | ⟨db, doff, rfl, hres⟩
  · have hrm2_bv : r = BitVec.ofInt 32 (-2) := BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hrm2]; decide)
    subst hrm2_bv
    refine ⟨.int .i32 _, C99.Proof.castVal_int_self m' .i32 _,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by simp [Zlib.Deflate.deflateCopy_contract],
      hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp.1 with hbad | ⟨⟨db', hzp⟩, htc_d, hdisj_d, hno_st⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    have hdb_not_own : ¬ owned db := hdisj_d db rfl
    rcases hres with ⟨hr0, iw_c, hiw_c, hdt, hfr, heff⟩ | ⟨hne0, heff⟩
    · have hr0_bv : r = 0 := BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr0]; rfl)
      subst hr0_bv
      have heff0 : LocalEffect m m' os os [(db, 0, 112)] (fun _ => False) (fun b => b ∈ iw_c.ownedList) (fun _ => False) := by
        simpa using heff
      obtain ⟨owned', hown_iff, hownf, hInv'⟩ :=
        ZlibInv.add_deflate_stream_local hInv hno_st htc_d hdb_not_own hiw_c hdt hfr heff0
      refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
        [(db, 0, 112)], (fun _ => False), (fun b => b ∈ iw_c.ownedList), (fun _ => False),
        owned', v.addStream (.ptr db 0) .deflate,
        LocalEffect.to_osLocalEffect heff0,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | h
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr db 0, .head _, rfl⟩))
          · exact False.elim h
          · exact False.elim h),
        (fun b ha => (hown_iff b).mpr (Or.inr ha)), hownf,
        by simp [Zlib.Deflate.deflateCopy_contract]; intro h0; exact False.elim (h0 rfl), hInv'⟩
    · have heff0 : LocalEffect m m' os os [(db, 0, 112)] (fun _ => False) (fun _ => False) (fun _ => False) := by
        simpa using heff
      rcases htc_d with ⟨b_d, off_d, dblk, hpt_d, hdb0, hdp0, hin_d, _⟩
      injection hpt_d with h1 h2; subst b_d off_d
      have hdb_ne_e : db ≠ os.errnoBlk := hInv.ne_errno_of_inBounds hdb0 hin_d
        (by have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init hInv.toAllProps).sizeEq; omega)
      have hInv' : ZlibInv prog gEnv m0 os0 v owned m' os :=
        Zlib.Proof.InflateAux.ZlibInv.mut_user_blocks (hmr_err := (errno_fp_single (mb := fun _ => False) hdb_ne_e id).1) hInv heff0
          (fun rg hrg => by simp at hrg; subst hrg; exact ⟨dblk, hdb0, hdp0⟩)
          (fun b hb => by rcases hb with ⟨rg, hrg, hrb⟩; simp at hrg; subst hrg; subst hrb; exact hdb_not_own)
          (fun b k hbk ht => by
            rcases ht with ⟨rg, hrg, hrb⟩; simp at hrg; subst hrg; subst hrb
            exact hno_st k ⟨db, by simp [PtrBlock], hbk⟩)
          (fun _ h => False.elim h)
      have hr_ne0 : Int32.ofBitVec r ≠ 0 := fun h0 => hne0 (by
        have hbv0 : r = 0 := congrArg Int32.toBitVec h0
        dsimp only [IntKind.bits] at *; rw [hbv0]; rfl)
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(db, 0, 112)], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff0,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h | h
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr db 0, .head _, rfl⟩))
          · exact False.elim h
          · exact False.elim h),
        (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
        by simp [Zlib.Deflate.deflateCopy_contract, hr_ne0], hInv'⟩


end Zlib.Proof.DeflateApi
