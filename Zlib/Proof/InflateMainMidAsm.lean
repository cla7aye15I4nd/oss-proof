import Zlib.Proof.InflateMainMidEntry

/-!
# `Zlib.Proof.InflateMainMidAsm` — `hmidQ` from the VC of statements 31..32 (`hvc`)

`ifq_hmidQ` builds the `hmidQ` input of `if_main_tail_epi` / `ifp_hrest`: `IfPostQ` is
established right after `RESTORE()` (`ifq_start`), carried through `updatewindow` when the window
exists (`IfPostQ.step_upd`) and through the three totals writes (`step_sbTot`, `step_st`), and
then handed to `hvc` (statements 31..32 preserve `IfPostQ`).  Inputs: `hvc`, the gaps at the
restored state (`hgS`: G29b `IfMsgStrE`, `hacc`, `head`, G31), after `updatewindow` (`hgU`:
G32 `head`) and the window-allocating path (`hdir`, G33).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifqa_tin {ctx : IfCtx} {m : Mem}
    (h : ∃ a, Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) :
    ∃ v, readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "total_in" = some v := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a.toNat, ?_⟩
  unfold readNatField?; rw [readField?_strm_eq (ctx := ctx) (fld := "total_in")]
  dsimp only
  erw [ha]; simp only [IntKind.signed]; simp

private theorem ifqa_tout {ctx : IfCtx} {m : Mem}
    (h : ∃ a, Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) :
    ∃ v, readNatField? ctx.prog.tags m ctx.strm "z_stream_s" "total_out" = some v := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a.toNat, ?_⟩
  unfold readNatField?; rw [readField?_strm_eq (ctx := ctx) (fld := "total_out")]
  dsimp only
  erw [ha]; simp only [IntKind.signed]; simp

private theorem ifqa_rdN {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readNatField? ctx.prog.tags m' p t f = readNatField? ctx.prog.tags m p t f := by
  unfold readNatField?; rw [h]

private theorem ifqa_ck {ctx : IfCtx} {m2 mF : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m2 ctx.strm ctx.iw)
    (h3 : MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) :
    ∃ c, readNatField? ctx.prog.tags mF (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c := by
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hinv.1
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨c, hc⟩, _⟩
  exact ⟨c, (ctx.st_readNat_pres h3 ⟨stblk, hstb, hstsz⟩ (by zlib_schema_field_tac)
    (Or.inl (by decide))).trans hc⟩

private theorem ifqa_tot {ctx : IfCtx} {mF : Mem}
    (hr3 : ∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) :
    ∃ t, readNatField? ctx.prog.tags mF (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t := by
  obtain ⟨a, ha⟩ := hr3
  refine ⟨a.toNat, ?_⟩
  unfold readNatField?
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "total")]
  dsimp only
  erw [ha]; simp only [IntKind.signed]; simp

/-- The totals writes (statements 28..30) carry `IfPostQ`. -/
theorem IfPostQ.step_totals {ctx : IfCtx} {rv : IfRegs} {m0 m1 m2 mF : Mem} {os : OSState}
    (hq : IfPostQ ctx rv m0 os)
    (h1 : MemMutRange m0 m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8))
    (h2 : MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8))
    (h3 : MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8))
    (hr1 : ∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a))
    (hr2 : ∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a))
    (hr3 : ∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) :
    IfPostQ ctx rv mF os := by
  obtain ⟨sblk, hsb, _, h0, hsize⟩ := ifq_sb_bounds hq.frame
  have h8u : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hsbF : mF.blocks ctx.sb = m2.blocks ctx.sb := h3.2.1 _ ctx.sb_ne_st
  have tiF := ifqa_tin hr1
  have toF := ifqa_tout hr2
  have RF : ∀ f, readNatField? ctx.prog.tags mF ctx.strm "z_stream_s" f =
      readNatField? ctx.prog.tags m2 ctx.strm "z_stream_s" f :=
    fun _ => ifqa_rdN (readField?_congr_block _ hsbF)
  have to1 : ∃ v, readNatField? ctx.prog.tags m1 ctx.strm "z_stream_s" "total_out" = some v := by
    obtain ⟨v, hv⟩ := hq.to_
    exact ⟨v, (ifqa_rdN (ctx.strm_field_pres (fld := "total_out")
      (fd := ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩) hsb h0 hsize h1
      (by rw [h8u]; decide) (Or.inl (by dsimp only; omega)))).trans hv⟩
  obtain ⟨blk1, hb1, ⟨ms1, _, _, _, _⟩, _⟩ := h1.2.2 sblk hsb
  have hsize1 : ctx.soff.toInt.toNat + 112 ≤ blk1.size := by rw [ms1]; exact hsize
  have Rti12 := ctx.strm_field_pres (fld := "total_in")
    (fd := ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩) hb1 h0 hsize1 h2
    (by rw [h8u]; decide) (Or.inr (by dsimp only; rw [h8u]; omega))
  have ti2 : ∃ v, readNatField? ctx.prog.tags m2 ctx.strm "z_stream_s" "total_in" = some v := by
    obtain ⟨v, hv⟩ := tiF; exact ⟨v, (RF _).symm.trans hv⟩
  have to2 : ∃ v, readNatField? ctx.prog.tags m2 ctx.strm "z_stream_s" "total_out" = some v := by
    obtain ⟨v, hv⟩ := toF; exact ⟨v, (RF _).symm.trans hv⟩
  have ti1 : ∃ v, readNatField? ctx.prog.tags m1 ctx.strm "z_stream_s" "total_in" = some v := by
    obtain ⟨v, hv⟩ := ti2; exact ⟨v, (ifqa_rdN Rti12).symm.trans hv⟩
  have q1 := hq.step_sbTot h1 (Or.inl ⟨Nat.le_refl _, by omega⟩) ti1 to1
  have q2 := q1.step_sbTot h2 (Or.inr ⟨Nat.le_refl _, by omega⟩) ti2 to2
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := q2.inv.1
  have ck := ifqa_ck q2.inv h3
  have tot := ifqa_tot hr3
  exact q2.step_st h3 (by omega) (by omega) ck tot

theorem ifq_hmidQ {ctx : IfCtx} {strict : Bool} {kp : ContPost}
    (hvc : ∀ s rv sf sv (m : Mem) os', IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      IfPostQ ctx rv m os' →
      ∀ J : SymState → Prop, (∀ m'', IfPostQ ctx rv m'' os' → J (ifTailSt ctx rv m'' os')) →
        vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv m os') ((ifLeaveAnn.drop 7).take 2))
    (hgS : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b))
    (hgU : ∀ s rv sf sv m' os', IfCore ctx rv (restoreFields rv sf) sv s →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win?.isSome = true →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hdir : ∀ s rv sf sv m' os' mF, (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      IfWinCond ctx rv (restoreFields rv sf) →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win? = none →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      ∀ J : SymState → Prop,
        (∀ m'', IfPostQ ctx rv m'' os' ∨ IfPostDirect ctx kp rv m'' os' → J (ifTailSt ctx rv m'' os')) →
        vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv mF os') ((ifLeaveAnn.drop 7).take 2)) :
    ∀ s rv sf sv m' os' mF, IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      ((m' = s.mem ∧ os' = s.os ∧ ¬ IfWinCond ctx rv (restoreFields rv sf)) ∨
        (IfWinCond ctx rv (restoreFields rv sf) ∧
          FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')) →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      ∀ J : SymState → Prop,
        (∀ m'', IfPostQ ctx rv m'' os' ∨ IfPostDirect ctx kp rv m'' os' → J (ifTailSt ctx rv m'' os')) →
        vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv mF os') ((ifLeaveAnn.drop 7).take 2) := by
  intro s rv sf sv m' os' mF hc hok hinv hmsg hres hlf hhd hupd hch hr1 hr2 hr3 J hJ
  obtain ⟨m1, m2, h1, h2, h3⟩ := hch
  obtain ⟨hstr, hacc, hhead, hout⟩ := hgS s rv sf sv hc
  have q0 := ifq_start hc hinv hmsg hres hlf.2.2 hstr hacc hhead hout
  rcases hupd with ⟨rfl, rfl, _⟩ | ⟨hwc, hpo⟩
  · exact hvc s rv sf sv mF s.os hc hok (q0.step_totals h1 h2 h3 hr1 hr2 hr3) J
      (fun m'' hq => hJ m'' (Or.inl hq))
  · cases hw : ctx.iw.win? with
    | none =>
      exact hdir s rv sf sv m' os' mF hhd hc hok hinv hmsg hres hlf hwc hpo hw ⟨m1, m2, h1, h2, h3⟩
        hr1 hr2 hr3 J hJ
    | some w =>
      have hh' := hgU s rv sf sv m' os' hc hpo (by rw [hw]; rfl)
      obtain ⟨q1, hos⟩ := q0.step_upd (by rw [hw]; rfl) hpo rfl hh'
      subst hos
      exact hvc s rv sf sv mF s.os hc hok (q1.step_totals h1 h2 h3 hr1 hr2 hr3) J
        (fun m'' hq => hJ m'' (Or.inl hq))


/-- `hmgap` of `ifp_hmem` from the restored-state gaps (`hgS`) and G32 after a failed
`updatewindow` (`hgUf`: `state->head` survives). -/
theorem ifq_hmgap {ctx : IfCtx}
    (hgS : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b))
    (hgUf : ∀ s rv sf sv (r : BitVec 32) m' os', IfCore ctx rv (restoreFields rv sf) sv s →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head") :
    ∀ s rv sf sv (r : BitVec 32) m' os' m3, IfCore ctx rv (restoreFields rv sf) sv s →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 → MemMutRange m' m3 ctx.iw.stBid 8 (8 + 4) →
      IfMsgStr ctx m3 ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags m3 ctx.strm) ∧
      readField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        m3.blocks b = ctx.mIn.blocks b) := by
  intro s rv sf sv r m' os' m3 hc hinv hupd hr hmut
  obtain ⟨hstr, hacc, _, hout⟩ := hgS s rv sf sv hc
  have hh' := hgUf s rv sf sv r m' os' hc hupd hr
  obtain ⟨_, sb2, soff2, iw2, mb, alloced, hhd2, hiw2, heff, hmb, _⟩ := hupd
  have h2 : Val.ptr ctx.sb ctx.soff = .ptr sb2 soff2 := by simpa [ifUpdArgs, IfCtx.strm] using hhd2
  cases h2
  have e2 : iw2 = ctx.iw := InflateStateInv.wit_eq hiw2 hinv
  subst e2
  obtain ⟨mb, heff, hmb⟩ := ifuw_coarse heff hmb
  have hun : ∀ b, (s.mem.blocks b).isSome = true → b ∉ ctx.iw.ownedList → m'.blocks b = s.mem.blocks b :=
    fun b hs hn => heff.2.2.1 b hs (touchesBlock_nil b) (fun h => hn (hmb b h)) id
  obtain ⟨sblk, hsb, _⟩ := hc.strm_bounds
  have hsb3 : m3.blocks ctx.sb = s.mem.blocks ctx.sb :=
    (hmut.2.1 _ ctx.sb_ne_st).trans (hun _ (by rw [hsb]; rfl) ctx.hsb_not_own)
  have R : ∀ f, readField? ctx.prog.tags m3 ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsb3
  have hg : ∀ b blk, s.mem.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m3.blocks b = s.mem.blocks b := by
    intro b blk hb hk _
    have hno : b ∉ ctx.iw.ownedList := fun ho => by
      obtain ⟨blk', hb', hk', _⟩ := hinv.owned_heap b ho
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
    have hne : b ≠ ctx.iw.stBid := fun he => hno (he ▸ ctx.st_mem_owned)
    exact (hmut.2.1 b hne).trans (hun b (by rw [hb]; rfl) hno)
  refine ⟨(hstr.congr (R _) hg).toStr, fun h0 => ?_, ?_, ?_⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc'⟩, ⟨d, hd⟩⟩ := hacc h0
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
    · unfold readNatField? at ha ⊢; rw [R]; exact ha
    · unfold readNatField? at hb ⊢; rw [R]; exact hb
    · unfold readNatField? at hc' ⊢; rw [R]; exact hc'
    · unfold readIntField? at hd ⊢; rw [R]; exact hd
  · have hstm' : ∃ blk, m'.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := by
      obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hinv.1
      by_cases hm : mb ctx.iw.stBid
      · obtain ⟨blk', hb', ⟨e1, _⟩, _⟩ := heff.2.2.2.1 _ stblk hstb (Or.inr hm) id
        exact ⟨blk', hb', by rw [e1]; exact hstsz⟩
      · exact ⟨stblk, (heff.2.2.1 _ (by rw [hstb]; rfl) (touchesBlock_nil _) hm id).trans hstb, hstsz⟩
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
      ctx.st_read_pres hmut hstm' (by zlib_schema_field_tac) (Or.inr (by decide))]
    exact hh'
  · intro b hpos hob hlt
    have he := hout b hpos hob hlt
    obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, hdisj⟩ := ctx.out_writable hpos
    have hno : b ∉ ctx.iw.ownedList := fun h => hdisj b hob (Or.inl h)
    have hne : b ≠ ctx.iw.stBid := fun h => hno (h ▸ ctx.st_mem_owned)
    simp only [IfCtx.outBlk?, hptr, PtrBlock, Option.some.injEq] at hob
    subst hob
    exact (hmut.2.1 _ hne).trans ((hun _ (by rw [he, hwb]; rfl) hno).trans he)

end Zlib.Proof.InflateMain
