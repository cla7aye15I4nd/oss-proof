import Zlib.Proof.Deflate.Stored.Tail.P

/-!
# `deflate_stored` final block: the `flush_pending` precondition (`Zlib.Proof.DeflateStoredTailQ`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_writable_congr {m m' : Mem} {p : Val} {n : Nat} (h : Writable m p n)
    (heq : ∀ b, PtrBlock p = some b → m'.blocks b = m.blocks b) : Writable m' p n := by
  obtain ⟨b, off, blk, rfl, hb, hp, hin⟩ := h
  exact ⟨b, off, blk, rfl, (heq b rfl).trans hb, hp, hin⟩

/-- `LibGlobalsOk` across a write into a heap read-write block. -/
theorem ds_lib_stwrite {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {b : BlockId} {lo hi sz al : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hmut : MemMutRange m m' b lo hi) (hhb : HeapRwBlock m b sz al) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  obtain ⟨sblk, hsb, hk, hp, _, _⟩ := hhb
  refine LibGlobalsOk.of_framePreserved (modSet := fun x => x = b) hlib
    ⟨fun x _ hx => hmut.2.1 x hx, fun x blk h0 h1 hx => ?_⟩ (fun x hm0 hne0 hx => ?_) rfl ?_
  · rw [hmut.2.1 x hx, h0] at h1; cases h1
  · subst hx
    obtain ⟨blk0, hb0⟩ := Option.isSome_iff_exists.mp hm0
    have hro := (hlib.2.1.1 _ blk0 hb0 hne0).1
    have hm_eq := hlib.2.2.roGlobals _ hm0 hne0
    rw [hb0, hsb] at hm_eq; cases hm_eq; rw [hp] at hro; cases hro
  · obtain ⟨eblk, heblk, h1, h2, h3, h4⟩ := hlib.2.2.errnoValid
    refine ⟨eblk, ?_, h1, h2, h3, h4⟩
    by_cases he : os.errnoBlk = b
    · rw [he, hsb] at heblk; cases heblk; rw [hk] at h4; cases h4
    · rw [hmut.2.1 _ he]; exact heblk

theorem ds_fp_arith (bs : Int) (ss lftN lenN : Nat) (h0 : 0 ≤ bs) (e : (lftN : Int) = ss - bs)
    (hl : lenN ≤ lftN) (h30 : (ss : Int) - bs ≤ 2 ^ 30) :
    0 ≤ bs + lenN ∧ bs + lenN ≤ ss ∧ (ss : Int) - (bs + lenN) ≤ 2 ^ 30 := by omega

theorem dsTailFlushPreOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    DsTailFlushPreOk prog gEnv m0 os0 := by
  intro s0 s stBid flush mb used n _ _ _ hg2
  obtain ⟨r, stk, m4, os⟩ := s
  obtain ⟨s1, hg1, hreg, hstk, hos, bs, lenv, hlen1, hbs1, hmut, hbs4, hrf4⟩ := hg2
  obtain ⟨sh, hg, hreg1, hstk1, winBid, o, lenv', lastv, hlen, _, hpost⟩ := hg1
  obtain ⟨r0, lenv'', lft, hv, lastv', ai, hF, _, hstk0, _, hregs0, hL, _, _, elen, _⟩ := hg
  obtain ⟨⟨⟨_, _, hsr0, _, _, _, _, hT, _, hsym, _, _, _, _, _, _, hoth, ⟨bsB, hbsB, hbsB0⟩, _⟩, _, hregsD, _⟩,
    hv', mbk, lft', _, _, hL', bvN, pbs, wsz, ss, bs', _, _, _, rss, rbs, _, _, elft⟩ := hF
  simp only at hreg hstk hos hmut hbs4 hrf4 hsr0 hT hsym hoth hbsB hregsD hL' rss rbs
  have e2 := ds_reg_u32_uniq hL' hL
  subst lft'
  obtain ⟨vl, hvl⟩ := hregsD "len" (by simp)
  have hl2 : sh.regs.lookup "len" = some (.int .u32 lenv'', .int .u32) := by
    rw [hregs0, RegEnv.lookup_set_ne _ _ _ (by decide)]; exact RegEnv.lookup_set_eq _ hvl
  have e5 : lenv' = lenv'' := ds_reg_u32_uniq hlen hl2
  have e6 : lenv = lenv' := ds_reg_u32_uniq (by rw [← hreg1]; exact hlen1) hlen
  subst e5 e6
  obtain ⟨⟨_, hos1, hlib1, sPtr, bufPtr, sl, lst, strmPtr, dw', pd, bvv, pd', hargs, hsp, hinvPre, hinv1, _, _, _, _,
    _, _, hflds, hfr1, _, _⟩, _⟩ := hpost
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk', hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  have esp : sPtr = .ptr dw.stBid 0 := ((List.cons.inj hargs).1).symm
  subst esp
  have edw : dw'.stBid = dw.stBid := by
    simp only [Val.ptr.injEq, and_true] at hsp; exact hsp.symm
  have edw' : dw' = dw := ds_dw_unique hinvPre.1 hinv.1 edw
  subst dw'
  have hstrmSh := hinv.1.2.2.2.2.2.2.2.1
  have estrm : strmPtr = .ptr sb soff := Option.some.inj (hinvPre.1.2.2.2.2.2.2.2.1.symm.trans hstrmSh)
  subst estrm
  have e3 : bs' = bs := by
    have : readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "block_start" =
        readIntField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "block_start" := by
      unfold readIntField?; rw [hflds "block_start" (by decide)]
    exact Option.some.inj (rbs.symm.trans (this.symm.trans hbs1))
  subst bs'
  have ebB : bsB = bs := Option.some.inj (hbsB.symm.trans rbs)
  subst bsB
  -- blocks
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsbS : (sh.mem.blocks sb).isSome := by
    rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq; simp [hsblk]
  have hsb1 : s1.mem.blocks sb = sh.mem.blocks sb :=
    hfr1.1 sb hsbS (fun hh => hh.elim (fun e => hsb'.1 e) (fun e => hsb'.2.2.2.2 e))
  have hsb4 : m4.blocks sb = sh.mem.blocks sb := (hmut.2.1 sb hsb'.1).trans hsb1
  -- the invariant at `m4`
  obtain ⟨sblk, hsblk, hsk, hspm, hssz, hsal⟩ := hinv1.1.2.1
  obtain ⟨sblk', hsblk', hmeta, _⟩ := hmut.2.2 sblk hsblk
  have hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy prog.tags ty ≤ 5968 →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags s1.mem dw.stBid (Int64.ofNat off) ty := by
    intro off h1 h2 ty hsz
    have hto := int64_ofNat_toInt_dw (n := off) (by omega)
    exact ds_readVal_memMut hmut hsblk (by rw [hto]; omega) (by rw [hto, Int.toNat_natCast]; omega)
      (Or.inl (by rw [hto, Int.toNat_natCast]; omega))
  have hss1 : readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
    unfold readNatField?; rw [hflds "strstart" (by decide)]; exact rss
  obtain ⟨_, sP2, fl2, hargs2, hlvl⟩ := hpreE.1
  have esp2 : sP2 = .ptr dw.stBid 0 := ((List.cons.inj hargs2).1).symm
  subst esp2
  have hxE := ds_extra_of_pre hpreE.1
  have hI1 : ∀ fld, fld ∈ dsTailFixed → readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?
    rw [hflds fld (by
      simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
      hfz fld hf]
  have hlvl1 : readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    rw [hI1 "level" (by decide)]; exact hlvl
  have hlf1 : ∃ lf, readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      lf ≠ -2 := by
    obtain ⟨lf, hlf, hne⟩ := hxE.1
    exact ⟨lf, by rw [hI1 "last_flush" (by decide)]; exact hlf, hne⟩
  have hlenle : lenv.toNat ≤ lft.toNat := by rw [elen]; exact Nat.min_le_left _ _
  have h30 : (ss : Int) - bs ≤ 2 ^ 30 := by
    obtain ⟨_, _, ss2, _, bs2, _, _, rss2, rbs2, _, _, _, _, e6'⟩ := ds_inv_win hinv
    rw [Option.some.inj (rss.symm.trans rss2), Option.some.inj (rbs.symm.trans rbs2)]; exact e6'
  obtain ⟨A0, A1, A2⟩ := ds_fp_arith bs ss lft.toNat lenv.toNat hbsB0 elft hlenle h30
  have hinv4 : DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw :=
    ds_inv_setBlockStart0 hinv1 (fun _ _ => readField?_congr_block _ (hmut.2.1 sb hsb'.1))
      (hmut.2.1 _ (fun e => hnd.1.1 e.symm)) (hmut.2.1 _ (fun e => hnd.1.2.1 e.symm))
      (hmut.2.1 _ (fun e => hnd.1.2.2.1 e.symm)) (hmut.2.1 _ (fun e => hnd.1.2.2.2 e.symm))
      ⟨sblk', hsblk', hmeta.2.2.2.1.trans hsk, hmeta.2.2.1.trans hspm, by rw [hmeta.1]; exact hssz,
        by rw [hmeta.2.1]; exact hsal⟩
      hrf4 hrv hss1 hbs4 A0 A1 A2 hlvl1 rfl hlf1
  -- registers
  have hsr : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by
    rw [hreg, hreg1, hregs0, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]
    exact hsr0
  have hfp : r.lookup "flush_pending" = none := by
    rw [hreg, hreg1, hregs0, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]
    exact hoth _ (by simp)
  -- output buffer
  have hdisO : aOut ≠ 0 → DisjointFrom nOut (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro hne b hb
    rcases Nat.lt_or_ge aOut aOE with hlt | hge
    · obtain ⟨ob, ooff, rfl, rfl, _, _⟩ := hnol hlt
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact (ds_or0 hdisjO (by omega)) _ rfl
    · rw [hnoe (by omega)] at hb; exact (ds_or0 hdisjO (by omega)) b hb
  have hwr4 : aOut = 0 ∨ (Writable m4 nOut aOut ∧ DisjointFrom nOut (fun b => b ∈ dw.ownedList ∨ b = sb)) := by
    rcases hwr with h0 | ⟨b, off, blk, hpe, hb, hp, hin⟩
    · exact Or.inl h0
    · by_cases hz : aOut = 0
      · exact Or.inl hz
      right
      subst hpe
      have hnb := hdisO hz b rfl
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnb
      have hb1 : s1.mem.blocks b = sh.mem.blocks b :=
        hfr1.1 b (by simp [hb]) (fun hh => hh.elim (fun e => hnb.1.1 e) (fun e => hnb.1.2.2.2.2 e))
      exact ⟨⟨b, off, blk, rfl, ((hmut.2.1 b hnb.1.1).trans hb1).trans hb, hp, hin⟩, hdisO hz⟩
  have hsym4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField? at hsym ⊢; rw [hrf4 _ (by decide), hflds _ (by decide)]; exact hsym
  obtain ⟨stB3, fl3, hargs3, hacc3⟩ := hpreE.2
  have est3 : stB3 = dw.stBid := by
    have := (List.cons.inj hargs3).1
    simp only [Val.ptr.injEq, and_true] at this; exact this.symm
  subst est3
  obtain ⟨tout, hto⟩ := (hacc (hacc3 sb soff hstrmE)).2.1
  refine ⟨hstk.trans (hstk1.trans hstk0), hsr, hfp, sb, soff,
    (hrf4 "strm" (by decide)).trans ((hflds "strm" (by decide)).trans hstrmSh),
    by rw [hos]; exact ds_lib_stwrite hlib1 hmut hinv1.1.2.1, .ptr sb soff, sb, soff, dw, nOut, aOut, rfl, rfl,
    ds_typedCell_congr hsb4 htc, hinv4, ⟨tout, (readNatField?_congr_block _ hsb4).trans hto⟩, hsbo,
    (readField?_congr_block _ hsb4).trans rno, (readNatField?_congr_block _ hsb4).trans rao, hwr4,
    fun _ _ _ => hsym4⟩

end Zlib.Proof
