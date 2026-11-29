import Zlib.Proof.DeflateStoredBodyB3
import Zlib.Proof.DeflateFillWindowReadMid

/-!
# `deflate_stored` segment 2b-iv: the facts available after `flush_pending` (`Zlib.Proof.DeflateStoredBodyB4`)

`ds_postflush` collapses the chain `DsMidA → _tr_stored_block → 4 writes → flush_pending` into the concrete
facts statement 17 needs: registers, invariant, `next_out` / `avail_out` after the header was flushed
(`avail_out = have`), and the window / `strstart` / `block_start` reads.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Concrete facts after statement 16. -/
def DsPostFlush (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s4 : SymState) : Prop :=
  ∃ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (lft len hv : BitVec IntKind.u32.bits)
    (ss : Nat) (bks : Int) (nO : Val) (aO : Nat),
    s4.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) ∧
    s4.regs.lookup "left" = some (.int .u32 lft, .int .u32) ∧
    s4.regs.lookup "len" = some (.int .u32 len, .int .u32) ∧
    s4.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    (lft.toNat : Int) = (ss : Int) - bks ∧ len.toNat ≤ hv.toNat ∧ aO = hv.toNat ∧
    readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    DeflateStateInv prog.tags gEnv s4.mem (.ptr sb soff) dw ∧ LibGlobalsOk prog gEnv m0 os0 s4.mem s4.os ∧
    sb ∉ dw.ownedList ∧
    readNatField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
    readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "block_start" = some bks ∧
    readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
    readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
    Writable s4.mem nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
    0 ≤ bks ∧ TypedCell prog.tags s4.mem (.ptr sb soff) (.structTy "z_stream_s") ∧
    StreamAccumulatorsInit prog.tags s4.mem (.ptr sb soff) ∧
    readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) ∧
    (∃ wblk : Block, s4.mem.blocks dw.winBid = some wblk ∧ ss ≤ wblk.size ∧
      ∀ j < ss, ∃ u : UInt8, wblk.bytes j = .byte u)

theorem ds_postflush {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s4 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hmid : DsMidB3 prog gEnv m0 os0 s0 n s4) :
    DsPostFlush prog gEnv m0 os0 s4 := by
  have hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  obtain ⟨s3, hB2, hr4, _, stB3, sb3, soff3, hsr3, hstrm3, hpre3, hpost3⟩ := hmid
  obtain ⟨s2, hB1, hr3, _, ho3, stB2, pb, p, m1, m2, m3, x1, x2, x3, x4, hsr2, hpb2, hpd2, _, hw1, hw2, hw3, hw4⟩ :=
    hB2
  obtain ⟨sh, hA, hr2, _, stB1, sl, lastv, hsrh, _, hsl, hpost⟩ := hB1
  obtain ⟨_, _, hregsA, stA, _, _, sbA, soffA, lenA, leftA, hvA, _, _, bvA, _, aOutA, ssA, bksA, hsA, _, _,
    hlenA, hleftA, hhaveA, _, _, hstL, _, hstrmA, hbvA, _, haoA, hssA, hbksA, hleA, hhvA, hLA, hlenvA, _⟩ := hA
  have eA : stA = stBid := by
    have := hsA.symm.trans hs0s; cases this; rfl
  subst stA
  have hsh_s : sh.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := (hregsA "s" (by decide)).trans hs0s
  have e1 : stB1 = stBid := by
    have := hsrh.symm.trans hsh_s; cases this; rfl
  subst stB1
  have e2 : stB2 = stBid := by
    rw [hr2] at hsr2; have := hsr2.symm.trans hsh_s; cases this; rfl
  subst stB2
  have e3 : stB3 = stBid := by
    rw [hr3, hr2] at hsr3; have := hsr3.symm.trans hsh_s; cases this; rfl
  subst stB3
  obtain ⟨⟨_, hos2, hlib2, sPtr, bufPtr, storedLen, lst, strmPtr, dw, pend, bv, pend', hargs, hsp, hinv_h,
    hinv2, r_pd, r_bv, r_pd', hpend', r_bv0, _, hflds, hfp, _, _⟩, _⟩ := hpost
  subst hsp
  have est : dw.stBid = stBid := by
    have := congrArg List.head? hargs
    simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at this
    exact this.symm
  have esl : storedLen = sl := by
    obtain ⟨_, t1⟩ := List.cons.inj hargs
    obtain ⟨_, t2⟩ := List.cons.inj t1
    obtain ⟨e, _⟩ := List.cons.inj t2
    cases e; rfl
  subst esl
  obtain ⟨hlibh, dwL, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, _, _, _, _,
    htc, hinvL, hx, _, hpendL, _, hto, _, _, rno, rao, _, haOle, _, _, _, hnoe, hnol, hwr, hfz, _, _, haccL,
    _, _, _, _, _, hsbo, hdisjO, _, _⟩ := hstL
  have edw : dwL = dw := (ds_dw_unique hinv_h.1 hinvL.1 (est.trans hstd)).symm
  subst dwL
  have estrm : strmPtr = .ptr sbL soffL := by
    have := hinv_h.1.2.2.2.2.2.2.2.1.symm.trans hinvL.1.2.2.2.2.2.2.2.1
    exact Option.some.inj this
  subst estrm
  have esbA : sbA = sbL ∧ soffA = soffL := by
    have := hstrmA.symm.trans (hstd ▸ hinvL.1.2.2.2.2.2.2.2.1)
    cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := esbA
  have eaO : aOut = aOutA := Option.some.inj (rao.symm.trans haoA)
  subst eaO
  have epd : pend = 0 := Option.some.inj (r_pd.symm.trans hpendL)
  subst epd
  have ebv : bv = bvA := Option.some.inj (r_bv.symm.trans (est ▸ hbvA))
  subst ebv
  have hsym2 : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    have : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "sym_next" =
        readNatField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "sym_next" := by
      unfold readNatField?; rw [hflds "sym_next" (by decide)]
    rw [this]; exact hx.2
  have epb : pb = dw.pbufBid := by
    rcases hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r3, _⟩
    have := hpb2.symm.trans (est ▸ r3)
    cases this; rfl
  subst epb
  obtain ⟨i1, l1, e1, y1⟩ := ds_write_step hinv2 (hos2 ▸ hlib2) hsbo hsym2 hw1
  obtain ⟨i2, l2, e2, y2⟩ := ds_write_step i1 l1 hsbo y1 hw2
  obtain ⟨i3, l3, e3, y3⟩ := ds_write_step i2 l2 hsbo y2 hw3
  obtain ⟨i4, l4, e4, y4⟩ := ds_write_step i3 l3 hsbo y3 hw4
  have hnd := hinvL.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hs23 : ∀ b, b ≠ dw.pbufBid → s3.mem.blocks b = s2.mem.blocks b := fun b h2 =>
    (e4 b h2).trans ((e3 b h2).trans ((e2 b h2).trans (e1 b h2)))
  have hst23 := hs23 _ hnd.1.2.2.2
  have hframe : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → (sh.mem.blocks b).isSome →
      s3.mem.blocks b = sh.mem.blocks b := fun b h1 h2 hs =>
    (hs23 b h2).trans (hfp.1 b hs (fun h => h.elim h1 h2))
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsbS : (sh.mem.blocks sbA).isSome := by
    rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq; simp [hsblk]
  have hsbE := hframe sbA hsb'.1 hsb'.2.2.2.2 hsbS
  -- st fields: s3 = s2 = sh (except bit-buffer/pending)
  have hst_sh : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readField? prog.tags s3.mem (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (readField?_congr_block _ hst23).trans (hflds fld hf)
  have e3s : sbA = sb3 ∧ soffA = soff3 := by
    have := hstrm3.symm.trans (est ▸ ((hst_sh "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1))
    cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e3s
  obtain ⟨⟨_, hos4, hlib4, strmP, sb', soff', dw', nextOut, nextOut', availOut, availOut', pd3, pd4, bv3, bv4,
    hargs', hsp', hinv3', hinv4, hacc4, _, hstun, r_no, r_ao, r_no', r_ao', r_pd3, _, r_bv3, _, _, _, hao4, _, _, _,
    hlenpos, hpres4, _, _, _⟩, _⟩ := hpost3
  subst hsp'
  have esb' : sbA = sb' ∧ soffA = soff' := by
    have := (List.cons.inj hargs').1; cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := esb'
  have edw' : dw' = dw := by
    refine ds_dw_unique hinv3'.1 i4.1 ?_
    have := hinv3'.1.2.2.1.symm.trans i4.1.2.2.1
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
    exact this
  subst dw'
  have eao3 : availOut = aOut := Option.some.inj (r_ao.symm.trans ((readNatField?_congr_block _ hsbE).trans rao))
  subst availOut
  have epd3 : pd3 = pend' := Option.some.inj (r_pd3.symm.trans ((readNatField?_congr_block _ hst23).trans r_pd'))
  subst pd3
  have ebv3 : bv3 = 0 := by
    have := readNatField?_of_readIntField?_nonneg ((readIntField?_congr_block _ hst23).trans r_bv0) (by decide)
    exact Option.some.inj (r_bv3.symm.trans this)
  subst ebv3
  have eno3 : nextOut = nOut := Option.some.inj (r_no.symm.trans ((readField?_congr_block _ hsbE).trans rno))
  subst nextOut
  have hpab : (pend' + (if (0 : Nat) = 16 then 2 else if 8 ≤ (0 : Nat) then 1 else 0)) = pend' := by simp
  have hhdr : pend' = (bv + 42) / 8 := by rw [hpend', hsl]; omega
  have hmin : min pend' aOut = pend' := Nat.min_eq_left (by omega)
  rw [hpab, hmin] at hao4 hlenpos
  obtain ⟨ob, ooff, hob, hno', _, hpresO, _⟩ := hlenpos (by omega)
  have hdisO : DisjointFrom nOut (fun b => b ∈ dw.ownedList ∨ b = sbA) := by
    intro b hb
    rcases Nat.lt_or_ge aOut aOE with hlt | hge
    · obtain ⟨ob, ooff, rfl, rfl, _, _⟩ := hnol hlt
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact hdisjO _ rfl
    · rw [hnoe (by omega)] at hb; exact hdisjO b hb
  have hdis : DisjointFrom nextOut' (fun b => b ∈ dw.ownedList ∨ b = sbA) := by
    intro b hb
    rw [hno'] at hb
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    exact hdisO _ (by rw [hob]; rfl)
  have hrf4 : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid", "bi_used"] : List String) →
      readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
    refine (hstun fld ?_).trans (hst_sh fld ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, hf.1⟩
  have hregs4 : s4.regs = sh.regs := by rw [hr4, hr3, hr2]
  rw [← est] at hsh_s hssA hbksA
  -- `Writable` at the new `next_out` (from the pre-call writability and metadata preservation)
  obtain ⟨_, strmP3, sb3', soff3', dw3, nOut3, aOut3, hargs3, hsp3, htc3, _, _, _, rno3, rao3, hwr3, _⟩ := hpre3
  subst hsp3
  have e3' : sbA = sb3' ∧ soffA = soff3' := by
    have := (List.cons.inj hargs3).1; cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e3'
  have enO3 := Option.some.inj (rno3.symm.trans r_no)
  have eaO3 := Option.some.inj (rao3.symm.trans r_ao)
  subst nOut3 aOut3
  have hwr3' : Writable s3.mem nOut aOut := by
    rcases hwr3 with h0 | ⟨hw, _⟩
    · omega
    · exact hw
  have hwr4 : Writable s4.mem nextOut' (aOut - pend') := by
    rcases hwr3' with ⟨ob', ooff', blk3, hp, hb3, hperm3, hin3⟩
    rw [hob] at hp; cases hp
    obtain ⟨blk4, hb4, m1', _, m3', _, _⟩ := hpresO.1 blk3 hb3
    have hsz := blk3.sizeLt; rw [ptrDiffLimit_val] at hsz
    obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hin3
    have hto' : (Int64.ofInt (ooff.toInt + (pend' : Int))).toInt = ooff.toInt + pend' :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [hno']
    refine ⟨ob, _, blk4, rfl, hb4, m3'.trans hperm3, inBounds_iff.mpr ⟨by rw [hto']; omega, ?_⟩⟩
    rw [hto', m1']
    omega
  -- `0 ≤ block_start` (level 0)
  have hbks0 : 0 ≤ bksA := by
    obtain ⟨sPl, fll, hargsl, hlvl⟩ := hpreE.1.2
    have esp : sPl = .ptr stBid 0 := by
      have := (List.cons.inj hargsl).1; rw [hstd]; exact this.symm
    subst esp
    have hlvl_sh : readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
      have : readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "level" =
          readIntField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "level" := by
        unfold readIntField?; rw [hfz "level" (by decide)]
      rw [this, ← hstd]; exact hlvl
    rcases hinvL.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lkS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q7, _⟩
    rcases hinvL.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lf, _, _, _, _, _, hlf, _⟩
    exact ((hinvL.2.2.2 _ _ _ _ _ q7 hlvl_sh hlf hbksA hssA).1 rfl).2
  -- window facts at `s4`
  have hwinfacts : readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) ∧
      (∃ wblk : Block, s4.mem.blocks dw.winBid = some wblk ∧ ssA ≤ wblk.size ∧
        ∀ j < ssA, ∃ u : UInt8, wblk.bytes j = .byte u) := by
    rcases hinv4.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, winSize, _, _, _, _, _, _, _, _, _, w10, w11, _, _, _, _, _,
      _, _, _, _, ssS, _, lkS, _, _, _, _, _, _, _, hwS, wblk, _, _, _, _, q5, _, _, _, _, _, _, _, _, _, _,
      _, e2, _, e4, _, _, _, _, _, _, _, _, wb, wbytes⟩
    have hss4 : readNatField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ssA := by
      unfold readNatField?; rw [hrf4 "strstart" (by decide)]; exact hssA
    have ess : ssS = ssA := Option.some.inj (q5.symm.trans hss4)
    subst ess
    obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
    rw [wb] at hwb'; cases hwb'
    exact ⟨w10, wblk, wb, by omega, fun j hj => wbytes j (by omega)⟩
  -- accumulators
  have hacc_sh : StreamAccumulatorsInit prog.tags sh.mem (.ptr sbA soffA) := by
    obtain ⟨stE, flE, hargsE, _, haccE⟩ := hpreE.2
    have eE : stE = dw.stBid := by
      have := (List.cons.inj hargsE).1; cases this; rfl
    subst eE
    exact haccL (haccE _ _ hstrmE)
  have hacc3 : StreamAccumulatorsInit prog.tags s3.mem (.ptr sbA soffA) :=
    (hacc_sh.congr_block (hfp.1 sbA hsbS (fun h => h.elim hsb'.1 hsb'.2.2.2.2))).congr_block
      (hs23 sbA hsb'.2.2.2.2)
  refine ⟨dw, sbA, soffA, leftA, lenA, hvA, ssA, bksA, nextOut', availOut', by rw [hregs4]; exact hsh_s,
    by rw [hregs4]; exact hleftA, by rw [hregs4]; exact hlenA, by rw [hregs4]; exact hhaveA, hLA,
    by rw [hlenvA]; exact Nat.min_le_right _ _, by rw [hao4, hhvA, hhdr],
    (hrf4 "strm" (by decide)).trans hinvL.1.2.2.2.2.2.2.2.1, hinv4, hlib4, hsbo,
    by unfold readNatField?; rw [hrf4 "strstart" (by decide)]; exact hssA,
    by unfold readIntField?; rw [hrf4 "block_start" (by decide)]; exact hbksA,
    r_no', r_ao', by rw [hao4]; exact hwr4, hdis, hbks0, fw_typedCell_meta' htc3 hpres4, hacc4 hacc3,
    hwinfacts.1, hwinfacts.2⟩

end Zlib.Proof
