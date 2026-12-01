import Zlib.Proof.Deflate.FlushPendingLazyD

/-!
# Relaxed contract for `flush_pending` (`Zlib.Proof.DeflateFlushPendingLazy`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (BitStreamHeap BV16 deflateCoreLazy_bitStream_setup fd_pending
  internalStateSchemaComplete_of_init localEffect_tighten_of_framePreserved cmpOrd_gt_true cmpOrd_gt_false
  cmpOrd_eq_true cmpOrd_eq_false localEffect_of_mem_ext
  deflateStateInvLazy_congr_all stackSlotExt_deflateStateInvLazy stackSlotExt_deflateStateInvLazy_back
  stackSlotExt_drop_deflateStateInvLazy FramePreserved.dropBlks_step StackPostPreserved.dropBlks_step)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem flushUnion_congr {m m' n n' : Mem} {b : BlockId} {soff ooff : Int64} {len : Nat}
    (hleft : n.blocks b = m.blocks b) (hright : n'.blocks b = m'.blocks b)
    (h : FlushPreservesOutsideTwoRanges m m' b soff ooff len) :
    FlushPreservesOutsideTwoRanges n n' b soff ooff len := by
  constructor
  · intro blk hb
    obtain ⟨blk', hb', hsz, hal, hp, hk, hbase⟩ := h.1 blk (hleft.symm.trans hb)
    exact ⟨blk', hright.trans hb', hsz, hal, hp, hk, hbase⟩
  · intro blk hb
    obtain ⟨blk', hb', hbytes⟩ := h.2 blk (hleft.symm.trans hb)
    exact ⟨blk', hright.trans hb', hbytes⟩

theorem flushPending_post_extLz {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FlushPendingPostLazyC prog gEnv m0 os0 m os args rv m1 os') :
    FlushPendingPostLazyC prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hrv, hos, hlib, strmPtr, sb, soff, dw, nO, nO', aO, aO', pd, pd', bv, bv', harg, hsp,
      hinv0, hinvF, hacc, hstrm, hint, r_no, r_ao, r_no', r_ao', hp, hp', hbv, hbv', hbveq, hbb,
      haO, hpd, hpo0, hz, hpos, hpres, hunion, hfp, hspp, hnhl⟩, fz⟩
  subst hsp
  rcases fz with ⟨sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, r2a, r2b, r2c, r2d, heff, htouch, hErr⟩
  refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr sb soff, sb, soff, dw, nO, nO', aO, aO', pd, pd', bv, bv',
    harg, rfl, hinv0, deflateStateInvLazy_congr_all hblks hinvF,
    fun h => (hacc h).congr_block (hblks sb),
    fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (hstrm fld hm),
    fun fld hm => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hint fld hm),
    r_no, r_ao, (readField?_congr_block prog.tags (hblks sb)).trans r_no',
    (readNatField?_congr_block prog.tags (hblks sb)).trans r_ao', hp,
    (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hp', hbv,
    (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hbv', hbveq,
    fun h => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hbb h),
    haO, hpd, fun h => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hpo0 h), hz,
    fun hl => ?_, (fun hg => PreservesOutsideRange.congr_blocks_right hblks (hpres hg)),
    (fun ob oo hp hl hs => flushUnion_congr rfl (hblks sb) (hunion ob oo hp hl hs)),
    FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hle hblks hspp,
    NoHeapLeak.congr_blocks_right hblks hnhl⟩,
    sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, r2a, r2b, r2c, r2d, heff.post_ext hle hblks, htouch,
    fun h0 => (hErr h0).congr (hblks _)⟩
  obtain ⟨ob, ooff, e1, e2, hrd, hpr, hw⟩ := hpos hl
  exact ⟨ob, ooff, e1, e2, readable_congr_dr (fun b _ => hblks b) hrd,
    (fun hn => PreservesOutsideRange.congr_blocks_right hblks (hpr hn)),
    hw.imp id (writable_congr_dr (fun b _ => hblks b))⟩

theorem flushPending_pre_monoLz {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : FlushPendingPreLazy prog gEnv m0 os0 m_clean os args) :
    FlushPendingPreLazy prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, sb, soff, dw, nextOut, availOut, rfl, rfl, htc, hinv,
    ⟨to0, r_to⟩, hsb, r_no, r_ao, hout_or, hsym8⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb_some : (m_clean.blocks sb).isSome = true := by simp [hsblk]
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hinv.1.2.1.choose_spec.1)
  refine ⟨hslot.libGlobalsOk hlib, _, sb, soff, dw, nextOut, availOut, rfl, rfl,
    ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
    stackSlotExt_deflateStateInvLazy h hslot hinv,
    ⟨to0, hslot.readNatField?_of_some hsb_some r_to⟩, hsb,
    hslot.readField?_of_some hsb_some r_no, hslot.readNatField?_of_some hsb_some r_ao,
    hout_or.imp id (fun ⟨hw, hd⟩ => ⟨hslot.writable hw, hd⟩),
    fun bv h1 h2 => (readNatField?_congr_block prog.tags hst_eq).trans
      (hsym8 bv ((readNatField?_congr_block prog.tags hst_eq).symm.trans h1) h2)⟩

theorem flushPending_post_dropLz {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : FlushPendingPreLazy prog gEnv m0 os0 m_clean os args)
    (hpo : FlushPendingPostLazyC prog gEnv m0 os0 m os args rv m_after os') :
    FlushPendingPostLazyC prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hp with ⟨hlib_c, _, sb_c, soff_c, dw_c, nextOut_c, availOut_c, rfl, rfl, htc, hinv_c,
    _, hsb_c, r_no_c, r_ao_c, hout_or, _⟩
  rcases hpo with ⟨⟨hrv, hos, hlib_a, strmPtr, sb, soff, dw, nO, nO', aO, aO', pd, pd', bv, bv', harg, hsp,
      hinv0, hinvF, hacc, hstrm, hint, r_no, r_ao, r_no', r_ao', hp, hp', hbv, hbv', hbveq, hbb,
      haO, hpd, hpo0, hz, hpos, hpres, hunion, hfp, hspp, hnhl⟩, fz⟩
  subst hsp
  injection harg with e1; injection e1 with esb esoff; subst sb_c soff_c
  rcases fz with ⟨sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, r2a, r2b, r2c, r2d, heff, htouch, hErr⟩
  injection harg2 with e2; injection e2 with esb2 esoff2; subst sb2 soff2
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hsb_not : sb ∉ bs := hslot.not_mem_of_some hsblk0
  have hsb_c : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsb_not
  have hsb_d : (dropBlks m_after bs).blocks sb = m_after.blocks sb := dropBlks_blocks_not_mem m_after bs hsb_not
  have hst_not : dw.stBid ∉ bs := by
    obtain ⟨b0, hb0, hk0, _⟩ := hinv0.1.2.1
    intro hm; obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hm
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hslot.agree dw.stBid hst_not
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hst_not
  have hst2_not : dw2.stBid ∉ bs := by
    obtain ⟨b0, hb0, hk0, _⟩ := hinv2.1.2.1
    intro hm; obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hm
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  have hst2_c : m.blocks dw2.stBid = m_clean.blocks dw2.stBid := hslot.agree dw2.stBid hst2_not
  have hinv0_c := stackSlotExt_deflateStateInvLazy_back hslot hsb_not hinv0
  have hinv2_c := stackSlotExt_deflateStateInvLazy_back hslot hsb_not hinv2
  have hinvF_d := stackSlotExt_drop_deflateStateInvLazy hslot hstk hsb_not hinvF
  have heff_d := LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)
  refine ⟨⟨hrv, hos, hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a), .ptr sb soff, sb, soff, dw, nO, nO', aO, aO',
    pd, pd', bv, bv', rfl, rfl, hinv0_c, hinvF_d,
    fun hacc_c => (hacc (hacc_c.congr_block hsb_c)).congr_block hsb_d,
    fun fld hm => (readField?_congr_block prog.tags hsb_d).trans
      ((hstrm fld hm).trans (readField?_congr_block prog.tags hsb_c)),
    fun fld hm => (readField?_congr_block prog.tags hst_d).trans
      ((hint fld hm).trans (readField?_congr_block prog.tags hst_c)),
    (readField?_congr_block prog.tags hsb_c.symm).trans r_no,
    (readNatField?_congr_block prog.tags hsb_c.symm).trans r_ao,
    (readField?_congr_block prog.tags hsb_d).trans r_no',
    (readNatField?_congr_block prog.tags hsb_d).trans r_ao',
    (readNatField?_congr_block prog.tags hst_c.symm).trans hp,
    (readNatField?_congr_block prog.tags hst_d).trans hp',
    (readNatField?_congr_block prog.tags hst_c.symm).trans hbv,
    (readNatField?_congr_block prog.tags hst_d).trans hbv', hbveq,
    fun hl => (readField?_congr_block prog.tags hst_d).trans ((hbb hl).trans (readField?_congr_block prog.tags hst_c)),
    haO, hpd, fun h0 => (readField?_congr_block prog.tags hst_d).trans (hpo0 h0), hz,
    fun hl => ?_, (fun hg => hslot.drop_preservesOutsideRange hsb_not (hpres hg)),
    (fun ob oo hp hl hs => flushUnion_congr hsb_c.symm hsb_d (hunion ob oo hp hl hs)),
    FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp, hslot.drop_noHeapLeak hnhl⟩,
    sb, soff, dw2, nO2, aO2, pd2, bv2, mr, mb, rfl, hinv2_c,
    (readField?_congr_block prog.tags hsb_c.symm).trans r2a,
    (readNatField?_congr_block prog.tags hsb_c.symm).trans r2b,
    (readNatField?_congr_block prog.tags hst2_c.symm).trans r2c,
    (readNatField?_congr_block prog.tags hst2_c.symm).trans r2d, heff_d, htouch, fun h0 => by
      have hnot : os.errnoBlk ∉ bs := hslot.not_mem_of_isSome (by obtain ⟨b, hb, _⟩ := h0; simp [hb])
      have hA := hErr (h0.congr (hslot.agree _ hnot))
      rw [hos] at hA ⊢
      exact hA.congr (dropBlks_blocks_not_mem _ _ hnot)⟩
  obtain ⟨ob, ooff, e1, e2, hrd, hpr, hw⟩ := hpos hl
  subst e1
  have hno_eq : nextOut_c = .ptr ob ooff :=
    Option.some.inj (r_no_c.symm.trans ((readField?_congr_block prog.tags hsb_c.symm).trans r_no))
  have hao_eq : availOut_c = aO :=
    Option.some.inj (r_ao_c.symm.trans ((readNatField?_congr_block prog.tags hsb_c.symm).trans r_ao))
  subst hno_eq hao_eq
  have hob_not : ob ∉ bs := by
    rcases hout_or with h0 | ⟨⟨_, _, oblk, hpp, hob, _⟩, _⟩
    · exfalso; subst h0; omega
    · cases hpp; exact hslot.not_mem_of_some hob
  have hob_d : (dropBlks m_after bs).blocks ob = m_after.blocks ob := dropBlks_blocks_not_mem m_after bs hob_not
  exact ⟨ob, ooff, rfl, e2, readable_congr_dr (fun b hb => by cases hb; exact hob_d) hrd,
    (fun hn => hslot.drop_preservesOutsideRange hob_not (hpr hn)),
    hw.imp id (writable_congr_dr (fun b hb => by cases e2; cases hb; exact hob_d))⟩

/-- `flush_pending` over the Lazy invariant (content part of the relaxed post). -/
noncomputable def flushPendingSpecLz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_flush_pending
      (FlushPendingPreLazy prog gEnv m0 os0) (FlushPendingPostLazyC prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (flushPendingSpecsLz h userExt)
    deflateTU_fn_flush_pending flushPendingAnn
    (FlushPendingPreLazy prog gEnv m0 os0) (FlushPendingPostLazyC prog gEnv m0 os0)
    h.prog_fns_flush_pending flushPendingAnn_erase
    (fun p hp => by simp [deflateTU_fn_flush_pending] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff flushPending_post_extLz (flushPending_pre_monoLz h) flushPending_post_dropLz
    (flushPending_vcFnLz h userExt (flushPendingPosObl_holdsLz h userExt))
  rintro m_clean m m' os os' args rv bs hslot
    ⟨_, _, sb_c, soff_c, dw_c, nextOut_c, availOut_c, rfl, rfl, htc, _, _, _, r_no_c, r_ao_c, hout_or, _⟩
    ⟨_, sb, soff, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, r2a, r2b, _, _, heff, htouch, _⟩
  injection harg2 with e2; injection e2 with esb esoff; subst sb_c soff_c
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hsb_not : sb ∉ bs := hslot.not_mem_of_some hsblk0
  have hsb_c : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsb_not
  refine ⟨mr, mb, _, _, heff, fun x hx => ⟨fun ht => ?_, fun hm => ?_⟩⟩ <;>
  · rcases htouch x (by first | exact Or.inl ht | exact Or.inr hm) with h1 | h1 | ⟨_, h1⟩ | ⟨hlen, h1⟩
    · subst h1; exact hsb_not hx
    · subst h1
      obtain ⟨b0, hb0, hk0, _⟩ := hinv2.1.2.1
      obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hx
      rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
    · subst h1
      obtain ⟨b0, hb0, hk0, _⟩ := hinv2.1.owned_heap dw2.pbufBid (by simp [DeflateWitness.ownedList])
      obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hx
      rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
    · have hno_eq : nextOut_c = nO2 :=
        Option.some.inj (r_no_c.symm.trans ((readField?_congr_block prog.tags hsb_c.symm).trans r2a))
      have hao_eq : availOut_c = aO2 :=
        Option.some.inj (r_ao_c.symm.trans ((readNatField?_congr_block prog.tags hsb_c.symm).trans r2b))
      subst hno_eq hao_eq
      rcases hout_or with h0 | ⟨⟨ob, _, oblk, hpp, hob, _⟩, _⟩
      · subst h0; omega
      · subst hpp; cases h1; exact hslot.not_mem_of_some hob hx

/-- The Lazy content plus the frozen pre give the frozen post of `flush_pending`. -/
theorem flushPending_dominate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ m os args rv m' os', FlushPendingPreLazy prog gEnv m0 os0 m os args →
      FlushPendingPostLazyC prog gEnv m0 os0 m os args rv m' os' →
      FlushPendingPre prog gEnv m0 os0 m os args →
      FrozenFlushPendingPost prog gEnv m0 os0 m os args rv m' os' := by
  rintro m os args rv m' os' _
    ⟨⟨hrv, hos, hlib', strmPtr, sb, soff, dw, nextOut, nextOut', availOut, availOut', pend, pend', bv, bv',
      harg, hsp, hinv0, hinv1, hacc, hzf, hun, tail⟩,
     ⟨sb2, soff2, dw2, nO2, aO2, pd2, bv2, mr, mb, harg2, hinv2, s1, s2, s3, s4, s5, s6, s7⟩⟩
    ⟨_, strmP, sbP, soffP, dwP, nOP, aOP, hargP, hspP, _, hinvP, _, hsbP, r_noP, r_aoP, houtP, _⟩
  subst hsp hspP
  rw [harg] at hargP harg2
  obtain ⟨rfl, rfl⟩ : sb = sbP ∧ soff = soffP := by
    injection hargP with e; injection e with e1 e2; exact ⟨e1, e2⟩
  obtain ⟨rfl, rfl⟩ : sb = sb2 ∧ soff = soff2 := by
    injection harg2 with e; injection e with e1 e2; exact ⟨e1, e2⟩
  have hstP : dw.stBid = dwP.stBid := by
    have e := Option.some.inj (hinv0.1.2.2.1.symm.trans hinvP.1.2.2.1); injection e
  obtain ⟨rfl, -⟩ := hinv0.1.witness_eq hinvP.1 hstP
  have hst2 : dw2.stBid = dw.stBid := by
    have e := Option.some.inj (hinv2.1.2.2.1.symm.trans hinvP.1.2.2.1); injection e
  obtain ⟨rfl, -⟩ := hinv2.1.witness_eq hinvP.1 hst2
  obtain ⟨r_no, r_ao, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfp, _⟩ := id tail
  have hno : nextOut = nOP := Option.some.inj (r_no.symm.trans r_noP)
  have hao : availOut = aOP := Option.some.inj (r_ao.symm.trans r_aoP)
  subst hno hao
  obtain ⟨n1, n2, n3, n4⟩ := hinvP.1.head_prev_ne
  have hsbo : sb ∉ dw2.ownedList := hsbP
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsbo
  have hfr := hinvP.1.head_prev_of_frame hfp ?_ ?_
  rotate_left
  · intro hc
    rcases hc with h | h | ⟨_, h⟩ | ⟨hlen, h⟩
    · exact hsbo.2.2.2.1 h.symm
    · exact n1 h
    · exact n2 h
    · rcases houtP with h0 | ⟨_, hdis⟩
      · subst h0; simp at hlen
      · exact hdis _ h (Or.inl (by simp [DeflateWitness.ownedList]))
  · intro hc
    rcases hc with h | h | ⟨_, h⟩ | ⟨hlen, h⟩
    · exact hsbo.2.2.1 h.symm
    · exact n3 h
    · exact n4 h
    · rcases houtP with h0 | ⟨_, hdis⟩
      · subst h0; simp at hlen
      · exact hdis _ h (Or.inl (by simp [DeflateWitness.ownedList]))
  have hfull1 := hinv1.toFull hinvP.1 hinvP.2.2.1.1
    (fun fld hm => hun fld (by
      intro hc
      simp only [lazyClauseFields, List.mem_cons, List.not_mem_nil, or_false] at hm hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp at hm)) hfr.1 hfr.2
  rcases tail with ⟨rno, rao, rno', rao', hpend, hpend', hbv, hbv', hbveq, hbb,
    hao', hpd', hzero, houtEq, houtLt, hstream, hunion, hframe, hstack, hleak⟩
  have hsep : ∀ ob ooff, nextOut = .ptr ob ooff →
      0 < min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut → sb ≠ ob := by
    intro ob ooff heq hlen
    rcases houtP with hz | ⟨_, hdis⟩
    · subst hz; simp at hlen
    · intro he
      exact hdis ob (by rw [heq]; rfl) (Or.inr he.symm)
  have houtOld : min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut > 0 →
      ∃ ob ooff, nextOut = .ptr ob ooff ∧
        nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut)) ∧
        Readable m' nextOut (min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut) ∧
        PreservesOutsideRange m m' ob ooff availOut ∧ (availOut' = 0 ∨ Writable m' nextOut' availOut') := by
    intro hlen
    obtain ⟨ob, ooff, hp, hp', hr, hpr, hw⟩ := houtLt hlen
    exact ⟨ob, ooff, hp, hp', hr, hpr (hsep ob ooff hp hlen), hw⟩
  have hstreamOld : PreservesOutsideRange m m' sb soff 112 := by
    by_cases hz : min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut = 0
    · exact hstream (Or.inl hz)
    · have hl : 0 < min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut := by omega
      obtain ⟨ob, ooff, hp, _, _, _, _⟩ := houtLt hl
      have hne := hsep ob ooff hp hl
      apply hstream (Or.inr ?_)
      simp only [hp, PtrBlock]
      intro he; exact hne (Option.some.inj he).symm
  exact ⟨⟨hrv, hos, hlib', _, sb, soff, dw2, nextOut, nextOut', availOut, availOut', pend, pend', bv, bv',
      harg, rfl, hinvP, hfull1, hacc, hzf, hun,
      rno, rao, rno', rao', hpend, hpend', hbv, hbv', hbveq, hbb, hao', hpd', hzero, houtEq, houtOld,
      hstreamOld, hframe, hstack, hleak⟩,
    ⟨sb, soff, dw2, nO2, aO2, pd2, bv2, mr, mb, harg, hinvP, s1, s2, s3, s4, s5, s6, s7⟩⟩

/-- Relaxed contract of `flush_pending` (dominates `flushPendingSpec`; `FlushPendingPre2` is an
abbreviation of `FlushPendingPre`, so this covers both pre names). -/
noncomputable def flushPendingSpecLazy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_flush_pending
      (FlushPendingPreLazy prog gEnv m0 os0) (FlushPendingPostLazy prog gEnv m0 os0) :=
  FrozenCallSpec.dominate (flushPendingSpecLz h userExt) (flushPendingSpec h userExt) flushPending_dominate

end Zlib.Proof
