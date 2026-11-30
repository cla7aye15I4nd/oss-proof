import Zlib.Proof.Gzread.Avail.Wire

/-! # `gz_avail`: `GzAvailOOk` from the final-post obligation (`Zlib.Proof.GzreadAvailOOk`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- What remains of the success path: the two `strm` stores exist and the final state satisfies the
`gz_avail` post for `return 0`. -/
def GzAvailOOkPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ bid inBid A sz mm r m' os' (hv : BitVec 32), GzAvailCopied prog m bid inBid A mm →
    readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr inBid 0) →
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some A →
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
    FrozenGzLoadPostCoh prog gEnv m0 os0 mm os (gzAvailLoadArgs gz inBid A sz bid) (.int .i32 r) m' os' → r.toInt ≠ -1 →
    Sem.readVal prog.tags m' bid 0 (.int .u32) = some (.int .u32 hv) →
    (∃ m4, Sem.writeVal m' gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
        (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4) ∧
    ∀ m4, Sem.writeVal m' gz gzAvailOffA (CTy.typedef "uInt" (CTy.int IntKind.u32))
        (.int .u32 (BitVec.ofNat 32 A + hv)) = some m4 →
      (∃ m5, Sem.writeVal m4 gz gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5) ∧
      ∀ m5, Sem.writeVal m4 gz gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5 →
        FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 0)) (m5.freeStack [bid]) os'

theorem gzAvail_ook {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gz : BlockId} (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0])
    (OP : GzAvailOOkPost prog gEnv m0 os0 m os gz) : GzAvailOOk prog gEnv m0 os0 m os gz := by
  intro bid inBid A sz mm r m' os' hcop hin0 hav0 hszA heofA hpo hr
  have hpo0 := hpo
  obtain ⟨⟨gw1, bufPtr, len, havePtr, hb, hoff, r1, have', gw', hargs, hhp, _, _, hrd, _, _, _, _, _, _, _, _, _, _,
    _, hflds, hsflds, _, hstepP⟩, _⟩ := hpo.1
  subst hhp
  simp only [gzAvailLoadArgs, List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgz1, -, -, ⟨rfl, rfl⟩⟩ := hargs
  -- entry facts
  obtain ⟨gw, _, hargs0, hstep, hszf, hszpos, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs0
  subst hargs0
  rcases hstep.2.1 with ⟨hnd, _, ⟨_, _, _, hpath_f⟩, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszf] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hstep.2.2.1] at f1; cases f1; rfl
  obtain ⟨_, inBid0, _, _, _, _, hinw, _, _, hin_m, _, _, _, _, hin_f0, _⟩ := hread ⟨hszpos, hm7⟩
  rw [hin0] at hin_f0; cases hin_f0
  obtain ⟨_, hing, _⟩ := gw_owned_other_ne hnd (b := inBid) (by simp [hinw])
  obtain ⟨hle, base, hba, hmut, _⟩ := hcop
  have hgzb : (m.blocks gw.gzBid).isSome = true := by
    obtain ⟨b0, hb0, _⟩ := hstep.2.1.2.1; simp [hb0]
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hgzmm : mm.blocks gw.gzBid = m.blocks gw.gzBid :=
    (hmut.2.1 _ (Ne.symm hing)).trans (allocAt_blocks_ne m bid hle _ _ .rw .stack base _ _ _ hba hgzne)
  -- post-state facts
  have hbid' : gw'.gzBid = gw1.gzBid := hstepP.2.2.1
  rw [← hgz1] at hbid'
  obtain ⟨gblk, hgblk, hgk, hgp, hgs, hga⟩ := hstepP.2.2.2.2.1.2.1
  rw [hbid'] at hgblk
  have hbne : bid ≠ inBid := fun he => by rw [← he, m.fresh bid hle] at hin_m; cases hin_m
  have hbmm := (hmut.2.1 _ hbne).trans (allocAt_blocks_eq m bid hle _ _ .rw .stack base (fun _ => .undef) _ _ hba)
  have hgotb : (m'.blocks bid).isSome = true := by
    obtain ⟨_, blk', hb', _⟩ := hstepP.2.2.2.2.2.2.2.2.2.2.2.1.2 bid _ hbmm rfl
    simp [hb']
  have hav_mm : readField? prog.tags mm (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits A)) := by
    rw [readField?_congr_block prog.tags hgzmm]
    exact readField?_u32_of_readNat (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hav0
  have hav' : readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits A)) := by
    have := hsflds "avail_in" (by simp); rw [hbid', ← hgz1] at this; rw [this]; exact hav_mm
  have hold := readVal_of_readField?_schema (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) hav'
  obtain ⟨hw1, hrest⟩ := OP bid inBid A sz mm r m' os' have' ⟨hle, base, hba, hmut, by assumption⟩ hin0 hav0 hszA heofA hpo0 hr hrd
  refine ⟨gblk, have', hgblk, hgotb, hrd, by rw [show gzAvailOffA = Int64.ofInt ((136 : Int64).toInt + ((8 : Nat) : Int))
    from by simp only [gzAvailOffA, gzAvail_off136]]; exact hold, hw1, fun m4 hw4 => ?_⟩
  have hw4' : Sem.writeVal m' gw.gzBid gzAvailOffA (.int .u32) (.int .u32 (BitVec.ofNat IntKind.u32.bits A + have')) = some m4 := hw4
  have hmutW := memMutRange_of_writeVal_int hgblk hw4'
  have hoA : gzAvailOffA.toInt.toNat = 144 := by decide
  rw [hoA] at hmutW
  obtain ⟨g4, hg4, hmeta, _⟩ := hmutW.2.2 _ hgblk
  have effW : OSLocalEffect m' m4 os' os' [(gw.gzBid, 144, 144 + IntKind.u32.bytes)] (fun _ => False) (fun _ => False)
      (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m' os').mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmutW (by simp [hgblk]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hne : gw.gzBid ≠ os'.errnoBlk := by
    rw [hstepP.1.2.2.errnoBlkEq]; exact (hstep.2.2.2.1 gw.gzBid (by simp [GzWitness.ownedList])).2
  have hfm : ∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld hf
    have := hflds fld hf; rw [hbid', ← hgz1] at this; rw [this, readField?_congr_block prog.tags hgzmm]
  have hpath4 : readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    rw [readField?_gz_of_osLocalEffect h effW hgblk hne id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "path" = some _)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; right; decide),
      hfm "path" (by simp)]
    exact hpath_f
  have hin4 : readField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0) := by
    rw [readField?_gz_of_osLocalEffect h effW hgblk hne id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; right; decide),
      hfm "in" (by simp)]
    exact hin0
  have hsat4 := (gzState_to_structAt_empty h ⟨g4, hg4, hmeta.2.2.2.1.trans hgk, hmeta.2.2.1.trans hgp,
      hmeta.1.symm ▸ hgs, hmeta.2.1.symm ▸ hga⟩ hpath4).withField
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (readVal_of_readField?_schema (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) hin4)
  exact ⟨g4, _, hg4, hsat4, by vc_field_vals_tac, (hrest m4 hw4).1, (hrest m4 hw4).2⟩

end Zlib.Proof
