import Zlib.Proof.Gzread.Rd.Loop.Loop12

/-! # `gz_read` loop: `GzrdReadIterObl` from `GzrdReadAfterRoomObl` (`Zlib.Proof.GzreadRdLoop13`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_read_iterObl {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {c : CallContract}
    (hc : contracts "gz_room" = some c) (hsym : c.sym = "gz_room") (hret : c.retTy = .int .u32)
    (hpt : c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hva : c.variadic = false)
    (HC : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzRoomPre prog gEnv m0 os0 m1 os1 args →
      c.pre m1 os1 args ∧ ∀ rv m2 os2, c.post m1 os1 args rv m2 os2 → GzRoomPostS prog m1 os1 args rv m2 os2)
    (HA : GzrdReadAfterRoomObl strict prog contracts gEnv m0 os0) :
    GzrdReadIterObl strict prog contracts gEnv m0 os0 := by
  intro m os gw bufPtr len bid mA m2 os2 gw2 E hbud n s1 hn
  have hcore : GzrdReadLoopCore prog gEnv m0 os0
      { regs := gzrdReadRegs gw.gzBid bufPtr len (.int .u64 0) (.int .i32 0), stack := [("n", bid, .int .u32)],
        mem := m2, os := os2 } s1 ∧ (strict = true → n = gzrdReadMeas prog s1) := by
    cases strict
    · exact ⟨hn.2, fun h => absurd h (by decide)⟩
    · exact ⟨hn.1, fun _ => hn.2⟩
  obtain ⟨⟨gwE, bb, boff, len0, bid', hs0r, hs0s, hst2, gw1, got, lenC, boffC, hs1r, hs1s, hH⟩, hmeas⟩ := hcore
  dsimp only at hs0r hs0s hst2 hH
  simp only [gzrdReadRegs, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq, true_and, and_true] at hs0r hs0s
  obtain ⟨hl0, hbuf, hgzE⟩ := hs0r
  cases hl0
  subst hbuf hs0s
  obtain ⟨hpre, hst, hne, hslotE, I⟩ := E
  have hgz2 : gw2.gzBid = gw.gzBid := I.2.1.1.2.2.1
  have e2 : gw2 = gwE := GzStateInvBase.gzr_witness_unique I.1.2.1 hst2.2.1 (hgz2.trans hgzE) I.1.2.2.1
  subst e2
  rcases s1 with ⟨r1, stk1, m1, os1⟩
  dsimp only at hs1r hs1s hH hmeas
  subst hs1r hs1s
  have hm0 : (m0.blocks bid).isNone = true :=
    gzrd_m0_none hst.1 (hslotE.abs_clean bid (List.mem_singleton.mpr rfl))
  have hgz12 : gw1.gzBid = gw2.gzBid := hH.2.1.1.2.2.1
  have hb1 : strict = true → os1.readBudget.isSome = true := fun hs => hH.2.2.2.1 (I.2.2.2.2.1 (hbud hs))
  have hslot : GzrdSlotOK m1 bid := hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlenpos : 0 < lenC.toNat := hH.2.2.2.2.2.2.1
  rw [gzrd_readLoopBody_eq, show ([gzrdS1, gzrdS2, gzrdS3, gzrdS4, gzrdS5] ++ gzrdAcct) =
    gzrdS1 :: gzrdS2 :: gzrdS3 :: gzrdS4 :: gzrdS5 :: gzrdAcct from rfl, vcStmtGen_block_cons_mk]
  refine vcStmtListGen_mono (k1 := gzrdBlk51 _) ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h,
    fun _ _ h => h⟩ ?_
  refine gzrd_read_s1 rfl hslot (fun mA' hwA => ?_)
  obtain ⟨hsA', hrA', -, -⟩ := gzrd_slot_after_write (prog := prog) hslot hwA
  refine gzrd_read_s2 hsA' hrA' (fun m' v hs' hr' hv hmut' => ?_)
  have hmut1 : MemMutRange m1 m' bid 0 4 := gzL_memMut_trans (lo := 0) (hi := 4) (lo1 := 0) (hi1 := 4)
    (lo2 := 0) (hi2 := 4) (gzrd_mut_of_write hslot hwA) hmut' (by decide) (by decide) (by decide) (by decide)
  have hH' := gzrd_head_slotMut hH hm0 hmut1
  have hv1 : v.toNat ≥ 1 := by rw [hv]; omega
  rw [← hgz12]
  refine gzrd_read_s3 h hc hsym hret hpt hva (HC _ _ _ hb1) hH'.1 hv1 hs' hr' (fun mR r hsR hrR hle hpos hposS hmutR => ?_)
  have hmutR' : MemMutRange m1 mR bid 0 4 := gzL_memMut_trans (lo := 0) (hi := 4) (lo1 := 0) (hi1 := 4)
    (lo2 := 0) (hi2 := 4) hmut1 hmutR (by decide) (by decide) (by decide) (by decide)
  have hHR := gzrd_head_slotMut hH hm0 hmutR'
  have hgzne : gw1.gzBid ≠ bid := by
    obtain ⟨sblk, hsb, _, hsk, _⟩ := hslot
    obtain ⟨blk, h1, h2, _⟩ := hH.1.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
    exact gzrd_ne_of_stack h1 hsb hsk (by rw [h2]; decide)
  rw [hgz12, hgz2]
  refine HA m os gw bb boff len bid mA m2 os2 gw2 ⟨hpre, hst, hne, hslotE, I⟩ hbud n gw1 got lenC boffC m1 os1
    (fun hs => by rw [hmeas hs, hgz2]) mR r hHR hmutR' hrR (Nat.le_trans hle (Nat.le_of_eq hv)) (fun xPos hx => ?_)
    (fun hlt xPos hx => ?_)
  · refine hpos xPos ?_
    rw [← hgz2, ← hgz12] at hx
    rw [readIntField?_congr_block prog.tags (hmutR.2.1 _ hgzne)] at hx
    exact hx
  · refine hposS (by rw [hv]; exact hlt) xPos ?_
    rw [← hgz2, ← hgz12] at hx
    rw [readIntField?_congr_block prog.tags (hmutR.2.1 _ hgzne)] at hx
    exact hx

end Zlib.Proof.GzreadRd
