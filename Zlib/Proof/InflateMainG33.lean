import Zlib.Proof.InflateMainMidVC

/-!
# `Zlib.Proof.InflateMainG33` — G33: `updatewindow` on the no-window path

`ifg33_dir`: the `dir` obligation (`IfOpenGaps.dir` / `hdir` of `ifq_hmidQ`) when `updatewindow`
returned 0 with `ctx.iw.win? = none`.  Two sub-cases: no window was allocated (the witness is
unchanged; proved here through `IfPostQ.step_updN` and `ifm_hvc`), or a window block `wb` was
freshly allocated (the named obligation `IfG33Alloc`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifg_meta {m m' : Mem} {os : OSState} {mb alloced : BlockId → Prop}
    (heff : LocalEffect m m' os os [] mb alloced (fun _ => False)) {b : BlockId}
    (hs : (m.blocks b).isSome = true) : PreservesBlockMeta m m' b := by
  intro blk hb
  by_cases hm : mb b
  · obtain ⟨blk', hb', ⟨h1, h2, h3, h4, h5⟩, _⟩ := heff.2.2.2.1 b blk hb (Or.inr hm) id
    exact ⟨blk', hb', h1, h2, h3, h4, h5⟩
  · exact PreservesBlockMeta.of_blocks_eq (heff.2.2.1 b hs (touchesBlock_nil b) hm id) blk hb

private theorem ifg_rdN {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readNatField? ctx.prog.tags m' p t f = readNatField? ctx.prog.tags m p t f := by
  unfold readNatField?; rw [h]

private theorem ifg_rdI {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readIntField? ctx.prog.tags m' p t f = readIntField? ctx.prog.tags m p t f := by
  unfold readIntField?; rw [h]

theorem IfPostQ.step_updN {ctx : IfCtx} {rv : IfRegs} {m m' : Mem} {os os' : OSState}
    {args : List Val} (hq : IfPostQ ctx rv m os)
    (hupd : FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os args (.int .i32 0) m' os')
    (hargs : args.head? = some ctx.strm)
    (hhead : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hinvN : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw) :
    IfPostQ ctx rv m' os ∧ os' = os := by
  obtain ⟨⟨hos', hlib', strmPtr, sb1, soff1, endPtr, copy, iw1, r1, hargs1, hsp, hiw1, hret1, _,
    hcase⟩, sb2, soff2, iw2, mb, alloced, hhd2, hiw2, heff, hmb, hal⟩ := hupd
  rw [hargs] at hhd2
  have h2 : Val.ptr ctx.sb ctx.soff = .ptr sb2 soff2 := Option.some.inj hhd2
  cases h2
  have e2 : iw2 = ctx.iw := InflateStateInv.wit_eq hiw2 hq.inv
  subst e2
  obtain ⟨mb, heff, hmb⟩ := ifuw_coarse heff hmb
  rw [hos'] at heff hlib'
  have hr1 : r1 = 0 := by cases hret1; rfl
  subst hr1
  have hsp' : strmPtr = ctx.strm := by
    rw [hargs1] at hargs; exact Option.some.inj hargs
  subst hsp'
  have e1 : iw1 = ctx.iw := InflateStateInv.wit_eq hiw1 hq.inv
  subst e1
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw := hinvN
  have hnoal : ∀ b, ¬ alloced b := by
    intro b hb
    obtain ⟨hnone, _, _, _, hno, iw'', hinv2, hw2⟩ := hal b hb
    have e := InflateStateInv.wit_eq hinv2 hinv'
    subst e
    obtain ⟨blk, hblk, _⟩ := hq.inv.owned_heap b (by simp [InflateWitness.ownedList, hw2])
    rw [hblk] at hnone; cases hnone
  have hf' : IfFrame ctx m' os := hq.frame.step_owned_local heff hmb hnoal hlib'
  obtain ⟨sblk, hsb, hsp0, _⟩ := ifq_sb_bounds hq.frame
  have hun : ∀ b, (m.blocks b).isSome = true → b ∉ ctx.iw.ownedList → m'.blocks b = m.blocks b :=
    fun b hs hn => heff.2.2.1 b hs (touchesBlock_nil b) (fun h => hn (hmb b h)) id
  have hsbE : m'.blocks ctx.sb = m.blocks ctx.sb := hun _ (by rw [hsb]; rfl) ctx.hsb_not_own
  have R : ∀ f, readField? ctx.prog.tags m' ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsbE
  have hg : ∀ b blk, m.blocks b = some blk → blk.kind = .global → m'.blocks b = m.blocks b := by
    intro b blk hb hk
    refine hun b (by rw [hb]; rfl) (fun ho => ?_)
    obtain ⟨blk', hb', hk', _⟩ := hq.inv.owned_heap b ho
    rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
  have hfor : ∀ b, ctx.Foreign b → (m.blocks b).isSome = true → m'.blocks b = m.blocks b :=
    fun b hfb hs => hun b hs hfb.1
  refine ⟨⟨hf', hinv', IfMsgOk.of_pres hq.msg hsbE hg,
    hq.str.congr (R _) (fun b blk hb hk _ => hg b blk hb hk),
    (R _).trans hq.rni, (ifg_rdN (R _)).trans hq.rai, (R _).trans hq.rno, (ifg_rdN (R _)).trans hq.rao,
    IfInBuf.congr hq.ib hfor, IfOutBuf.congr hq.ob hfor, ?_, ?_, ?_, hhead, ?_, ?_,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (fun blk hb => ?_)).1 hq.stm, (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_eq hsbE)).2 hq.sbal⟩, hos'⟩
  · obtain ⟨ti, h⟩ := hq.ti; exact ⟨ti, (ifg_rdN (R _)).trans h⟩
  · obtain ⟨to_, h⟩ := hq.to_; exact ⟨to_, (ifg_rdN (R _)).trans h⟩
  · intro h0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hq.acc h0
    exact ⟨⟨a, (ifg_rdN (R _)).trans ha⟩, ⟨b, (ifg_rdN (R _)).trans hb⟩,
      ⟨c, (ifg_rdN (R _)).trans hc⟩, ⟨d, (ifg_rdI (R _)).trans hd⟩⟩
  · intro wb hwb
    have hwo : wb ∈ ctx.iw.ownedList := by simp [InflateWitness.ownedList, hwb]
    obtain ⟨wblk, hwbm, _⟩ := hq.inv.owned_heap wb hwo
    exact (hq.win wb hwb).trans (ifg_meta heff (by rw [hwbm]; rfl))
  · intro b hpos hob hlt
    have he := hq.out b hpos hob hlt
    obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, hdisj⟩ := ctx.out_writable hpos
    have hno : b ∉ ctx.iw.ownedList := fun h => hdisj b hob (Or.inl h)
    simp only [IfCtx.outBlk?, hptr, PtrBlock, Option.some.injEq] at hob
    subst hob
    exact (hun _ (by rw [he, hwb]; rfl) hno).trans he
  · obtain ⟨blk', hb', e1, e2, e3, e4, e5⟩ := ifg_meta heff (by rw [hb]; rfl) blk hb
    exact ⟨blk', hb', e1, e2, e3, e4, e5⟩


/-- The open sub-case of G33: `updatewindow` allocated a fresh window block `wb` (new witness
`iw'`); the tail VC and the post must be established at the new witness. -/
def IfG33Alloc (ctx : IfCtx) (strict : Bool) : Prop :=
  ∀ (kp : ContPost), IfRetKG ctx kp →
    ∀ s rv sf sv m' os' mF (wb : BlockId) (iw' : InflateWitness), (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      IfWinCond ctx rv (restoreFields rv sf) →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win? = none →
      iw'.stBid = ctx.iw.stBid → iw'.win? = some wb → (s.mem.blocks wb).isNone = true →
      InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm iw' →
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
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv mF os') ((ifLeaveAnn.drop 7).take 2)

/-- G32 on the no-window path: `updatewindow` (returning 0) keeps `state->head`. -/
def IfG32None (ctx : IfCtx) : Prop :=
  ∀ s rv sf sv m' os', IfCore ctx rv (restoreFields rv sf) sv s →
    FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
    ctx.iw.win? = none →
    readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head"

/-- **G33** (`dir`) with the three `readVal` facts at `mF` (available at the call site in
`ifq_hmidQ`, but not passed to `hdir` there). -/
theorem ifg33_dir {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hgS : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b))
    (hgUn : IfG32None ctx) (hAlloc : IfG33Alloc ctx strict) :
    ∀ (kp : ContPost), IfRetKG ctx kp →
    ∀ s rv sf sv m' os' mF, (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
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
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv mF os') ((ifLeaveAnn.drop 7).take 2) := by
  intro kp hR s rv sf sv m' os' mF hhd hc hok hinv hmsg hres hlf hwc hpo hw hch hr1 hr2 hr3 J hJ
  have hpo' := hpo
  obtain ⟨⟨_, _, sp, sb1, soff1, ep, cp, iw1, r1, hargs1, hsp, hiw1, hret1, _, hcase⟩, _⟩ := hpo'
  simp only [ifUpdArgs, List.cons.injEq] at hargs1
  obtain ⟨rfl, _⟩ := hargs1
  have e1 : iw1 = ctx.iw := InflateStateInv.wit_eq hiw1 hinv
  subst e1
  have hr10 : r1 = 0 := by cases hret1; rfl
  subst hr10
  rcases hcase with ⟨_, iw', hst, hwin, hinvw, _⟩ | ⟨h1, _⟩
  · rcases hwin with hweq | ⟨_, wb, hwb, hnone, _⟩
    · have hiw : iw' = ctx.iw := by
        cases iw'; cases e : ctx.iw; rw [e] at hst hweq; simp only at hst hweq; rw [hst, hweq]
      subst hiw
      obtain ⟨hstr, hacc, hhead, hout⟩ := hgS s rv sf sv hc
      have q0 := ifq_start hc hinv hmsg hres hlf.2.2 hstr hacc hhead hout
      obtain ⟨q1, hos⟩ := q0.step_updN hpo rfl (hgUn s rv sf sv m' os' hc hpo hw) hinvw
      subst hos
      obtain ⟨m1, m2, h1, h2, h3⟩ := hch
      exact ifm_hvc (ifm_crcC ctx strict) (ifm_adlC ctx strict) hbud s rv sf sv mF s.os hc hok
        (q1.step_totals h1 h2 h3 hr1 hr2 hr3) J (fun m'' hq => hJ m'' (Or.inl hq))
    · exact hAlloc kp hR s rv sf sv m' os' mF wb iw' hhd hc hok hinv hmsg hres hlf hwc hpo hw hst hwb hnone
        hinvw hch hr1 hr2 hr3 J hJ
  · exact absurd h1 (by decide)

end Zlib.Proof.InflateMain
