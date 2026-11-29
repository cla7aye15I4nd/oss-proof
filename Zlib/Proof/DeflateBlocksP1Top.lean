import Zlib.Proof.DeflateBlocksN1Top

/-! # Block functions against the Phase-2 frozen block post (`Zlib.Proof.DeflateBlocksP1Top`)

The chain post (`dbN1_BlockPostN`) now carries `dbP1x_Y` (finish clause, clause 21, clause 23); the M6-pinned
footprint witness comes from the chain's `FramePreserved` (`localEffect_tighten_gen`). The tops below have the
post exactly `FrozenDeflateBlockPost`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (stackSlotExt_deflateStateInv stackSlotExt_deflateStateInv_back
  stackSlotExt_drop_deflateStateInv deflateStateInv_congr_all FramePreserved.dropBlks_step)

theorem dbP1x_link {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateBlockPre prog gEnv m0 os0 m_clean os args) :
    ∃ sb soff stBid nO aO nI aI, args.head? = some (.ptr stBid 0) ∧
      readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
      sb ∉ bs ∧ stBid ∉ bs ∧ m.blocks sb = m_clean.blocks sb ∧ m.blocks stBid = m_clean.blocks stBid ∧
      (0 < aO → ∀ b, PtrBlock nO = some b → b ∉ bs) ∧ (0 < aI → ∀ b, PtrBlock nI = some b → b ∉ bs) := by
  rcases hp with ⟨_, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      htc, hinv, _, _, _, _, _, _, _, _, _, _, r_ni, r_ai, r_no, r_ao, hwr, hin_or, _, _, _⟩
  subst hsp hstrm hargs
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  have hst_not := hslot.not_mem_of_some hs0
  have hsb_not := hslot.not_mem_of_some hsblk
  have hst_eq := hslot.agree dw.stBid hst_not
  have hsb_eq := hslot.agree sb hsb_not
  refine ⟨sb, soff, dw.stBid, nO, aO, nI, aI, rfl,
    by rw [readField?_congr_block _ hst_eq]; exact hinv.1.2.2.2.2.2.2.2.1,
    by rw [readField?_congr_block _ hsb_eq]; exact r_no,
    by rw [readNatField?_congr_block _ hsb_eq]; exact r_ao,
    by rw [readField?_congr_block _ hsb_eq]; exact r_ni,
    by rw [readNatField?_congr_block _ hsb_eq]; exact r_ai,
    hsb_not, hst_not, hsb_eq, hst_eq, ?_, ?_⟩
  · intro hpos
    rcases hwr with h0 | ⟨⟨ob, ooff, oblk, rfl, hob, _⟩, _⟩
    · omega
    · intro b hb; cases hb; exact hslot.not_mem_of_some hob
  · intro hpos
    rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, rfl, hib, _⟩, _⟩
    · omega
    · intro b hb; cases hb; exact hslot.not_mem_of_some hib

theorem dbP1x_post_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateBlockPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, _, _, hsbL, _, _, _, hnoL_not, _⟩ :=
    dbP1x_link hslot hp
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, _, hr1, _, _, _, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, _⟩, _⟩
  subst hsp hstrm hargs
  injection hhd with e1; injection e1 with e2; subst e2
  have e3 := hstrmL.symm.trans hinv.1.2.2.2.2.2.2.2.1
  injection e3 with e3; injection e3 with e4 e5; subst e4 e5
  have e6 := Option.some.inj (hnoL.symm.trans r_no); subst e6
  refine ⟨hspp.1, fun b hb blk hblk hk => (hspp.2 b blk hblk hk).1 ?_,
    fun b blk hblk hk => (hspp.2 b blk hblk hk).2⟩
  have e7 : aOL = aO := Option.some.inj (haoL.symm.trans r_ao)
  rintro (rfl | ⟨hlt, hpb⟩)
  · exact hsbL hb
  · exact hnoL_not (by omega) b hpb hb

theorem dbP1x_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateBlockPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenDeflateBlockPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (dbP1x_post_stack hslot hp hpo).2.1
  have hlib_c := hp.1
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, hniL, haiL, hsbL, hstL, hsb_c, hst_c,
    hnoL_not, hniL_not⟩ := dbP1x_link hslot hp
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hrB, hr1, h21, h22, h23, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, fz⟩
  subst hsp hstrm hargs
  have e1 : stL = dw.stBid := by injection hhd with e1; injection e1 with e2; exact e2.symm
  subst stL
  have e3 := hstrmL.symm.trans hinv.1.2.2.2.2.2.2.2.1
  have e4 : sbL = sb ∧ soffL = soff := by
    injection e3 with e3; injection e3 with e4 e5; exact ⟨e4, e5⟩
  obtain ⟨rfl, rfl⟩ := e4
  have e6 : nOL = nO := Option.some.inj (hnoL.symm.trans r_no)
  have e7 : aOL = aO := Option.some.inj (haoL.symm.trans r_ao)
  have e8 : nIL = nI := Option.some.inj (hniL.symm.trans r_ni)
  have e9 : aIL = aI := Option.some.inj (haiL.symm.trans r_ai)
  subst e6 e7 e8 e9
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hstL
  have hsb_d : (dropBlks m_after bs).blocks sbL = m_after.blocks sbL :=
    dropBlks_blocks_not_mem m_after bs hsbL
  have rnc : ∀ (off : Int64) (st fld : String),
      readNatField? prog.tags m_clean (.ptr dw.stBid off) st fld =
        readNatField? prog.tags m (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readNatField?_congr_block prog.tags hst_c.symm
  have ric : ∀ (off : Int64) (st fld : String),
      readIntField? prog.tags m_clean (.ptr dw.stBid off) st fld =
        readIntField? prog.tags m (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readIntField?_congr_block prog.tags hst_c.symm
  have rnd : ∀ (off : Int64) (st fld : String),
      readNatField? prog.tags (dropBlks m_after bs) (.ptr dw.stBid off) st fld =
        readNatField? prog.tags m_after (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readNatField?_congr_block prog.tags hst_d
  have rid : ∀ (off : Int64) (st fld : String),
      readIntField? prog.tags (dropBlks m_after bs) (.ptr dw.stBid off) st fld =
        readIntField? prog.tags m_after (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readIntField?_congr_block prog.tags hst_d
  rcases fz with ⟨dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, f2, fI, f3, f4, f5, heff, htouch, hErr⟩
  have g1 : dw2.stBid = dw.stBid := by injection f1 with g; injection g with g1; exact g1.symm
  rw [g1] at f2
  have g2 : sb2 = sbL ∧ soff2 = soffL := by
    have g := f2.symm.trans hinv.1.2.2.2.2.2.2.2.1
    injection g with g; injection g with g3 g4; exact ⟨g3, g4⟩
  obtain ⟨rfl, rfl⟩ := g2
  refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib, .ptr dw.stBid 0, flush, .ptr sb2 soff2, sb2, soff2, dw,
    nIL, nI', nOL, nO', aIL, aI', aOL, aO', look', mav', pend', r, rfl, rfl, rfl, hret, hr,
    stackSlotExt_deflateStateInv_back hslot hsbL hinv, stackSlotExt_drop_deflateStateInv hslot hstk hsbL hinv',
    fun hc => (hacc (hc.congr_block hsb_c)).congr_block hsb_d,
    (readField?_congr_block _ hsb_d).trans (hmsg.trans (readField?_congr_block _ hsb_c)),
    (readField?_congr_block _ hsb_c.symm).trans r_ni, (readNatField?_congr_block _ hsb_c.symm).trans r_ai,
    (readField?_congr_block _ hsb_c.symm).trans r_no, (readNatField?_congr_block _ hsb_c.symm).trans r_ao,
    (readField?_congr_block _ hsb_d).trans r_ni', (readNatField?_congr_block _ hsb_d).trans r_ai',
    (readField?_congr_block _ hsb_d).trans r_no', (readNatField?_congr_block _ hsb_d).trans r_ao',
    (readNatField?_congr_block _ hst_d).trans r_lk', (readNatField?_congr_block _ hst_d).trans r_mav',
    (readNatField?_congr_block _ hst_d).trans r_pd', haI, haO, hni_eq, fun h => ?_, hno_eq, fun h => ?_,
    fun h => ?_, fun h => ?_, hr1, h21, fun a b c d => ?_, fun a b c d => ?_, hr2, hr23, hr0, fun h1 h2 => ?_,
    fun fld hm => ?_,
    hslot.drop_preservesOutsideRange hsbL hpres, FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp,
    hslot.drop_noHeapLeak hnhl, hslk.congr_block (dropBlks_blocks_not_mem _ _ hstL)⟩,
    dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, by rw [g1]; exact (readField?_congr_block _ hst_c.symm).trans f2,
    stackSlotExt_deflateStateInv_back hslot hsbL fI,
    (readField?_congr_block _ hsb_c.symm).trans f3, (readNatField?_congr_block _ hsb_c.symm).trans f4,
    (readNatField?_congr_block _ hsb_d).trans f5, LocalEffect.post_drop hslot heff (fun _ _ hf => hf), htouch, dbE_errno_drop hslot hos hErr⟩
  · obtain ⟨ib, ioff, e1, e2, e3⟩ := hni_lt h
    have hib := hniL_not (by omega) ib (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ib, ioff, rfl, rfl, e3.imp id (readable_drop_blk hib)⟩
  · obtain ⟨ob, ooff, e1, e2, e3, e4, e5⟩ := hno_lt h
    have hob := hnoL_not (by omega) ob (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ob, ooff, rfl, rfl, readable_drop_blk hob e3, hslot.drop_preservesOutsideRange hob e4,
      e5.imp id (writable_drop_blk hob)⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hr13 h
    refine ⟨e1, (readField?_congr_block _ hst_d).trans e2, (readNatField?_congr_block _ hst_d).trans e3,
      fun hl => ?_, e5, e6, e7⟩
    rw [rid, rnd]; exact e4 (by rw [rid] at hl; exact hl)
  · obtain ⟨e1, e0, e2, e3⟩ := hrB h
    exact ⟨e1, e0, (readNatField?_congr_block _ hst_d).trans e2, by rw [rid, rnd]; exact e3⟩
  · have := h22 a b c ((readIntField?_congr_block _ hst_c.symm).symm.trans d)
    simp only [deflateEmitTuple, rnc, ric, rnd, rid] at this ⊢
    exact this
  · have := h23 a b c d
    simp only [deflateEmitTuple, rnc, ric, rnd, rid] at this ⊢
    exact this
  · have := htup h1 h2
    simp only [deflateEmitTuple, rnc, ric, rnd, rid] at this ⊢
    exact this
  · exact (readField?_congr_block _ hst_d).trans ((hflds fld hm).trans (readField?_congr_block _ hst_c))


/-- `status ≠ FINISH_STATE` at entry (the only narrowing the frozen post needs: clause 22 and I11). -/
def dbP1x_StatusOk (prog : Prog) (m : Mem) (args : List Val) : Prop :=
  ∀ (stBid : BlockId) (fl : BitVec IntKind.i32.bits), args = [.ptr stBid 0, .int .i32 fl] →
    ∀ st, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "status" = some st → st ≠ 666

/-- The errno clause of the frozen block post from the chain post: without output the errno block is outside
the frame (it is neither the stream cell nor owned); with output the chain post carries it. -/
theorem dbP1x_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hp : DeflateBlockPre prog gEnv m0 os0 m os args)
    (hpo : dbN1_BlockPostOld prog gEnv m0 os0 m os args rv m' os') :
    ErrnoReadable m os → ErrnoReadable m' os' := by
  rcases hp with ⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      _, hinv, _, _, _, _, _, _, _, hfresh, _, hsberr, -⟩
  subst hsp hstrm
  obtain ⟨hne_sb, hne_own⟩ := dbE_errno_ne hlib hfresh hsberr
  rcases hpo with ⟨hos, _, sPtr2, flush2, strmPtr2, sb2, soff2, dw2, nI2, nI2', nO2, nO2', aI2, aI2', aO2, aO2',
      look', mav', pend', r, hargs2, hsp2, hstrm2, _, _, hinv2, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hno_lt, _, _, _, _, _, _, _, _, hfp, _, _, _⟩
  subst hsp2 hstrm2 hos
  have e1 : dw.stBid = dw2.stBid := (Val.ptr.inj (List.cons.inj (hargs.symm.trans hargs2)).1).1
  have es : Val.ptr sb soff = Val.ptr sb2 soff2 := by
    have g := hinv2.1.2.2.2.2.2.2.2.1
    rw [← e1] at g
    exact Option.some.inj (hinv.1.2.2.2.2.2.2.2.1.symm.trans g)
  injection es with es1 es2
  subst es1 es2
  obtain rfl := deflateWitness_eq_of_inv hinv hinv2 e1
  intro herr
  by_cases hlt : aO2' < aO2
  · obtain ⟨_, _, _, _, _, _, _, hE⟩ := hno_lt hlt
    exact hE herr
  · exact dbE_errno_of_frame hfp (by
      rintro (h | h | ⟨h, _⟩)
      · exact hne_sb h
      · exact hne_own h
      · exact hlt h) herr

/-- The chain post (with `dbP1x_Y`) is the Phase-2 frozen block post. -/
theorem dbP1x_frozenPost_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (he : dbP1x_StatusOk prog m args) (hp : DeflateBlockPre prog gEnv m0 os0 m os args)
    (hpo : dbN1_BlockPostN prog gEnv m0 os0 m os args rv m' os') :
    FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m' os' := by
  have hsl := hpo.2
  have hE := dbP1x_errno hp hpo.1.1.1
  obtain ⟨⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, _hslk⟩, fz⟩, hx, hy⟩ := hpo.1
  subst hsp hstrm
  have hstrm' := hinv'.1.2.2.2.2.2.2.2.1
  obtain ⟨of1, of21, of23⟩ := hy dw.stBid flush r sb soff hargs hret hstrm'
  obtain ⟨_, _, _, _, _, _, mr, mb, _, _, _, _, _, heff, _⟩ := fz
  have hslN : DeflateRestSlack prog.tags m' dw := hsl dw (by rw [hargs]; rfl)
  refine ⟨⟨hos, hlib, _, flush, _, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', look', mav', pend', r,
    hargs, rfl, rfl, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao, r_ni', r_ai', r_no', r_ao',
    r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq,
    fun h => (hno_lt h).imp fun _ => Exists.imp fun _ ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩, hr13,
    fun h => ⟨Option.some.inj (r_mav'.symm.trans (of1 h).1.1), Option.some.inj (r_lk'.symm.trans (of1 h).2),
      (of1 h).1.2.1, (of1 h).1.2.2⟩,
    fun h1 => ⟨hr1 h1, ?_⟩,
    fun h0 hne => of21 h0 aO' pend' r_ao' r_pd' hne,
    fun _ _ _ h6 => absurd rfl (he _ _ hargs 666 h6),
    fun h0 h5 hr01 hlt => of23 dw aI aI' aO aO' rfl h0 h5 hr01 r_ai r_ai' r_ao r_ao' hlt,
    hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslN⟩,
    dw, sb, soff, nO, aO, aO', [], _, by rw [hargs]; rfl, hinv.1.2.2.2.2.2.2.2.1, hinv, r_no, r_ao, r_ao',
    localEffect_tighten_gen heff hfp, fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) id, hE⟩
  have hr1v : r = 1 := BitVec.eq_of_toInt_eq (by rw [h1]; decide)
  exact (hx _ flush hargs (by rw [hret, hr1v])).2

/-- Retarget a `dbN1_BlockPostN` spec to the frozen block post. -/
noncomputable def dbP1x_toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    (f : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn Pre (dbN1_BlockPostN prog gEnv m0 os0))
    (hP : ∀ m os args, Pre m os args → DeflateBlockPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn Pre (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbA1_FrozenCallSpec_convert f (fun _ _ _ hp => hp)
    (fun _ _ _ _ _ _ hp hpo => dbP1x_frozenPost_of (fun st fl ha => (hP _ _ _ hp).2 st fl ha) (hP _ _ _ hp).1 hpo)
    (fun {mc m os args bs} hs hp => by
      have hm := f.spec.pre_mono (m_clean := mc) (m := m) (os := os) (args := args) bs hs.next_le hs.abs_clean
        hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq] at hm; exact hm hp)
    (fun hs hp hpo => dbP1x_post_stack hs (hP _ _ _ hp).1 hpo)
    (fun hs hp hpo => dbP1x_post_drop hs (hP _ _ _ hp).1 hpo)

/-- `deflate_huff`: frozen `DeflateFastPre` (narrowed by `dbN1_EntryOk`), post `FrozenDeflateBlockPost`. -/
noncomputable def dbP1x_deflateHuffSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (fun m os args => DeflateFastPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_toFrozen (dbN1_deflateHuffSpec h userExt) (fun _ _ _ hp => ⟨hp.1.1, hp.2⟩)

/-- `deflate_rle`: frozen `DeflateFastPre` (narrowed by `dbN1_EntryOk`), post `FrozenDeflateBlockPost`. -/
noncomputable def dbP1x_deflateRleSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (fun m os args => DeflateFastPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_toFrozen (dbN1_deflateRleSpec h userExt) (fun _ _ _ hp => ⟨hp.1.1, hp.2⟩)

/-- `deflate_fast`: frozen `DeflateFastPre` (narrowed by `dbN1_EntryOk`), post `FrozenDeflateBlockPost`;
open `hLmEff`, `hM11`. -/
noncomputable def dbP1x_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (fun m os args => DeflateFastPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_toFrozen (dbN1_deflateFastSpec h userExt hLmEff hM11) (fun _ _ _ hp => ⟨hp.1.1, hp.2⟩)

/-- `deflate_slow`: frozen `DeflateSlowPre` (narrowed by `dbN1_EntryOk`), post `FrozenDeflateBlockPost`;
open `hLmEff`, `hHor`, `hFl`, `hMa`, `hLv`. -/
noncomputable def dbP1x_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hHor : dbM2_SlowHorizon prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (fun m os args => DeflateSlowPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_toFrozen (dbN1_deflateSlowSpecS h userExt hLmEff hHor hFl hMa hLv) (fun _ _ _ hp => ⟨hp.1.1.1, hp.2⟩)

/-- The `status ≠ FINISH_STATE` narrowing follows from the Phase-2c frozen `DeflateBlockPre`. -/
theorem dbP1x_entry_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} (hp : DeflateBlockPre prog gEnv m0 os0 m os args) :
    dbN1_EntryOk prog m args := by
  rcases hp with ⟨_, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _, _, _,
    ⟨st, hst, _, h666⟩, -⟩
  subst hsp
  intro stBid fl ha st' hst'
  have e := (Val.ptr.inj (List.cons.inj (ha.symm.trans hargs)).1).1
  subst e
  obtain rfl := Option.some.inj (hst'.symm.trans hst)
  exact h666

/-- Drop the (now implied) `dbN1_EntryOk` conjunct of a block-function pre. -/
noncomputable def dbP1x_dropEntry {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {fn : FnDef} {P : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hPB : ∀ m os args, P m os args → DeflateBlockPre prog gEnv m0 os0 m os args)
    (f : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (fun m os args => P m os args ∧ dbN1_EntryOk prog m args) Post) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn P Post :=
  dbN1_strengthenPre f (fun _ _ _ hp => ⟨hp, dbP1x_entry_of_pre (hPB _ _ _ hp)⟩)
    (fun {mc m os args bs} hs hp => by
      have hm := f.spec.pre_mono (m_clean := mc) (m := m) (os := os) (args := args) bs hs.next_le hs.abs_clean
        hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq] at hm
      exact (hm ⟨hp, dbP1x_entry_of_pre (hPB _ _ _ hp)⟩).1)

end Zlib.Proof
