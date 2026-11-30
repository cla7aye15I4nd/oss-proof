import Zlib.Proof.Deflate.Stored.Tail.Y

/-!
# `deflate_stored` A1 sub-segment a: the state after the copy (`Zlib.Proof.DeflateStoredTailZ`)

`DsTailA1aEndOk`: after `matches = 2; zmemcpy(window, next_in - w_size, w_size); strstart = w_size;
insert = strstart;`, the `block_start` write and the `high_water` update give `DsTailB`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_readVal_blk {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (heq : m'.blocks b = m.blocks b) : Sem.readVal tags m' b off ty = Sem.readVal tags m b off ty := by
  unfold Sem.readVal Mem.readBytes; simp only [heq]

theorem ds_heapRw_eq {m m' : Mem} {b : BlockId} {sz al : Nat} (heq : m'.blocks b = m.blocks b)
    (h : HeapRwBlock m b sz al) : HeapRwBlock m' b sz al := by
  unfold HeapRwBlock at *; rw [heq]; exact h

theorem ds_typedCell_mm {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy} {lo hi : Nat}
    (hmut : MemMutRange m m' b lo hi) (htc : TypedCell tags m (.ptr b off) ty) : TypedCell tags m' (.ptr b off) ty := by
  obtain ⟨b', off', blk, hp, hb, hperm, hin, hal⟩ := htc
  cases hp
  obtain ⟨blk', hb', ⟨hsz, _, hp', _, hba⟩, _⟩ := hmut.2.2 blk hb
  refine ⟨b, off, blk', rfl, hb', by rw [hp']; exact hperm, ?_, ?_⟩
  · unfold Mem.inBounds at *; rw [hsz]; exact hin
  · unfold Mem.isAligned at *; rw [hba]; exact hal

theorem ds_aa_bytes {m1 m2 : Mem} {b : BlockId} {wblk1 wblk2 : Block} {wsz hw : Nat}
    (hb1 : m1.blocks b = some wblk1) (hb2 : m2.blocks b = some wblk2) (hmm : MemMutRange m1 m2 b 0 wsz)
    (hrd : Readable m2 (.ptr b (Int64.ofNat 0)) wsz) (hold : ∀ j < hw, ∃ u : UInt8, wblk1.bytes j = .byte u) :
    ∀ j < max hw wsz, ∃ u : UInt8, wblk2.bytes j = .byte u := by
  intro j hj
  have hto0 : (Int64.ofNat 0).toInt = 0 := rfl
  by_cases hin : j < wsz
  · obtain ⟨_, _, blk, hp, hbb, _, hby⟩ := hrd
    cases hp
    rw [hb2] at hbb; cases hbb
    obtain ⟨u, hu⟩ := hby j hin
    rw [hto0, show ((0 : Int)).toNat + j = j by simp] at hu
    exact ⟨u, hu⟩
  · obtain ⟨blk', hb', _, hout⟩ := hmm.2.2 wblk1 hb1
    rw [hb2] at hb'; cases hb'
    rw [hout j (Or.inr (by omega))]
    exact hold j (by omega)

theorem ds_tuple1_a1a {tags : TypeEnv} {m mX : Mem} {dw : DeflateWitness} {f : Int} {a wsz : Nat}
    (hN : ∀ fld, fld ∈ (["lookahead", "match_available"] : List String) →
      readNatField? tags mX (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hssX : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some wsz)
    (hbsX : readIntField? tags mX (.ptr dw.stBid 0) "internal_state" "block_start" = some (wsz : Int)) :
    (deflateEmitTuple tags mX dw a f).1 ≤ (deflateEmitTuple tags m dw a f).1 := by
  simp only [deflateEmitTuple]
  rw [hN "lookahead" (by simp), hN "match_available" (by simp), hssX, hbsX]
  simp only [Option.getD_some, Int.toNat_natCast, Nat.sub_self, ite_self, Nat.add_zero]
  omega

/-- `ds_inv_setA1` with the old-state reads taken from the invariant. -/
theorem ds_aa_inv {tags : TypeEnv} {gEnv : Env} {m mX : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {ss2 ins2 hw2 : Nat} {bs2 : Int} {wblkX : Block}
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hoth : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → mX.blocks x = m.blocks x)
    (hstX : HeapRwBlock mX dw.stBid 5968 8)
    (hwhX : ∀ blk, m.blocks dw.winBid = some blk → ∃ blkX, mX.blocks dw.winBid = some blkX ∧ BlockMetaEq blk blkX)
    (hwbX : mX.blocks dw.winBid = some wblkX)
    (hrf : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? tags mX (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy tags ty ≤ 5888 →
      Sem.readVal tags mX dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m dw.stBid (Int64.ofNat off) ty)
    (hss2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some ss2)
    (hins2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "insert" = some ins2)
    (hhw2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "high_water" = some hw2)
    (hmt2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "matches" = some 2)
    (hbs2 : readIntField? tags mX (.ptr dw.stBid 0) "internal_state" "block_start" = some bs2)
    (hinsle : ins2 ≤ ss2) (hbs20 : 0 ≤ bs2) (hsshw : ss2 ≤ hw2)
    (hbsA : 0 ≤ (ss2 : Int) - bs2) (hbsB : (ss2 : Int) - bs2 ≤ 2 ^ 30)
    (hws2 : ∀ wsz, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsz →
      ss2 ≤ 2 * wsz ∧ hw2 ≤ 2 * wsz)
    (hbytes : ∀ j < hw2, ∃ u : UInt8, wblkX.bytes j = .byte u)
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0)
    (hlf : ∃ lf, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv mX (.ptr sb soff) dw := by
  obtain ⟨_, _, ss, _, bs, _, _, hss, hbs, _, _, _, _, _⟩ := ds_inv_win hinv
  obtain ⟨ins, ss', hins, hss', _⟩ := ds_inv_ins hinv
  have e := Option.some.inj (hss'.symm.trans hss)
  subst e
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsize, _, winSize, _, hwsizeR, _, hwsR, _, _, _, _, ewin, _,
    hwh0, _⟩
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsbS : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hsbW : sb ≠ dw.winBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hwhR : HeapRwBlock mX dw.winBid winSize 1 := by
    obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hwh0
    obtain ⟨blkX, hbX, hmeta⟩ := hwhX blk hb
    exact ⟨blkX, hbX, hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp, by rw [hmeta.1]; exact hsz,
      by rw [hmeta.2.1]; exact hal⟩
  obtain ⟨w1, w2⟩ := hws2 wsize hwsizeR
  exact ds_inv_setA1 hinv (fun _ _ => readField?_congr_block _ (hoth sb hsbS hsbW)) hwhR hwbX
    (hoth _ (fun e => hnd.1.2.1 e.symm) (fun e => hnd.2.1.1 e.symm))
    (hoth _ (fun e => hnd.1.2.2.1 e.symm) (fun e => hnd.2.1.2.1 e.symm))
    (hoth _ (fun e => hnd.1.2.2.2 e.symm) (fun e => hnd.2.1.2.2 e.symm))
    hstX hrf hrv hss hins hbs hwsR hss2 hins2 hhw2 hmt2 hbs2 hinsle (by omega) hbs20 (by omega) hsshw hbsA hbsB
    (fun wb hb => by rw [hwbX] at hb; cases hb; exact hbytes) hlvl rfl hlf

theorem ds_sub_toNat_pos (a b : Nat) (hb : b ≤ a)
    (hu0 : BitVec.ofNat IntKind.u32.bits a - BitVec.ofNat IntKind.u32.bits b ≠ 0) : b < a := by
  rcases Nat.lt_or_ge b a with h1 | h1
  · exact h1
  · exfalso; apply hu0
    have e : a = b := by omega
    subst e; exact BitVec.sub_self _

/-- At the loop exit, input consumed by the loop (`used != 0`) means `block_start = strstart`. -/
theorem ds_m1_bkss {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {s0 s3 : SymState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used u : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used)
    (hent : DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used)
    (hm : DsTailM1 prog gEnv m0 os0 s0 s3) (hu : s3.regs.lookup "used" = some (.int .u32 u, .int .u32))
    (hu0 : u ≠ 0) :
    ∀ (bks : Int) (ss : Nat), readIntField? prog.tags s3.mem (.ptr stBid 0) "internal_state" "block_start" = some bks →
      readNatField? prog.tags s3.mem (.ptr stBid 0) "internal_state" "strstart" = some ss → bks = ss := by
  intro bks ss hb hs
  obtain ⟨s2, ⟨⟨_, _, hreg2, _, _⟩, l, stB, fl, mb', _, _, hs0s, _, _, hL, _⟩, hm3, _, _, _, _, u0, u', aI2, hu0r, hu',
    hueq, stB', sbA, soffA, hs0sB, hstrm2, hai2⟩ := hm
  rw [hm3] at hb hs
  obtain ⟨_, dwL, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstdL, _, hstrmE, _, raiE, _, _, _, hinvL, _,
    _, _, _, _, _, rai, _, _, haIle, _, _, _, _, _, _, _, _, hbkss, _⟩ := hL
  have e1 : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have hq := hs0s.symm.trans e1
  have hq' := hs0sB.symm.trans e1
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hq hq'
  subst hq hq'
  subst hstdL
  have eu : u' = u := ds_reg_u32_uniq hu' hu
  subst eu
  have hu0' : s0.regs.lookup "used" = some (.int .u32 used, .int .u32) := by rw [hr0]; rfl
  have eu0 : u0 = used := ds_reg_u32_uniq ((hreg2 "used" (by simp [dsLoopLocals])).symm.trans hu0r) hu0'
  subst eu0
  have hstrm3 := hinvL.1.2.2.2.2.2.2.2.1
  have es := Option.some.inj (hstrm2.symm.trans hstrm3)
  simp only [Val.ptr.injEq] at es
  obtain ⟨e2, e3⟩ := es
  subst sbA soffA
  have eai := Option.some.inj (hai2.symm.trans rai)
  subst aI2
  obtain ⟨_, sbE0, soffE0, _, _, aIE0, hstrmE0, _, _, haiE0, _, husedE⟩ := hent
  have es0 := Option.some.inj (hstrmE0.symm.trans hstrmE)
  simp only [Val.ptr.injEq] at es0
  obtain ⟨e4, e5⟩ := es0
  subst sbE0 soffE0
  have eaE := Option.some.inj (haiE0.symm.trans raiE)
  subst eaE
  obtain ⟨hai32, _⟩ := ds_rf_u32 (zStreamLayoutOK_of_init h) rfl (by deflate_schema_field_tac) rfl raiE
  have hlt : aIn < aIE0 := by
    apply ds_sub_toNat_pos aIE0 aIn haIle
    rw [hueq, show u0 = BitVec.ofNat IntKind.u32.bits aIE0 from by
      apply BitVec.eq_of_toNat_eq; rw [husedE, ds_toNat_ofNat32 aIE0 hai32]] at hu0
    exact hu0
  exact hbkss hlt bks ss hb hs

theorem dsTailA1aEndOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    DsTailA1aEndOk prog gEnv m0 os0 := by
  intro s0 s stBid flush mb used n hr0 hs0 hent hA
  obtain ⟨r, stk, m4, os⟩ := s
  obtain ⟨sp, u, m1, m2, m3, wsz, dw, sb, soff, wblk, hpre, hspstk, hsplen, hsreg, hsstk, hsos, hstd, hinv, hwz,
    _, hwb, hmut1, hmt1, hf1, hmm2, hrd2, hmut3, hss3, hf3, hmut4, hins4, hf4, htc4⟩ := hA
  obtain ⟨rp, stkp, mp, osp⟩ := sp
  simp only at hsreg hsstk hsos hmut4 hins4 hf4 htc4 hspstk hsplen hinv hwz hwb hmut1 hf1 hpre hmt1
  subst hsreg hsstk hstd hspstk hsos
  obtain ⟨hm, hu, hu0⟩ := hpre
  have hbkss := ds_m1_bkss h hr0 hent hm hu hu0
  have hm' := hm
  obtain ⟨s2, ⟨⟨hos2, _, hreg2, hloc2, _⟩, l, stB, fl, mb', hl, hl01, hs0s, hs0f, hs0m, hL, hlastF, hstrict, hbrk⟩,
    hm3, hos3, _, _, hregs3, _⟩ := hm'
  obtain ⟨_, hsr, hT⟩ := ds_m1_facts hr0 hs0 hm
  simp only at hm3 hos3 hregs3 hsr hT
  subst hm3 hos3
  have e1 : s0.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have e2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) := by rw [hr0]; rfl
  have hq := hs0s.symm.trans e1
  have hq2 := hs0f.symm.trans e2
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hq
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hq2
  subst hq hq2
  have hR3 : ∀ x, x ∉ dsLoopLocals → x ≠ "used" → r.lookup x = (dsRegs0 dw.stBid fl mb used).lookup x :=
    fun x h1 h2 => (hregs3 x h2).trans ((hreg2 x h1).trans (by rw [hr0]))
  obtain ⟨_, dwL, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstdL, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htcL, hinvL, hx, hpo, hpend, _, _, rni, rai, rno, rao, _, _, _, _, _, _, _, _, hfz, _, hemit, _, _, _, _, _,
    _, hsboL, _⟩ := hL
  have edw : dwL = dw := ds_dw_unique hinvL.1 hinv.1 hstdL.symm
  subst dwL
  have hstrm0 := hinv.1.2.2.2.2.2.2.2.1
  have esb := Option.some.inj (hinvL.1.2.2.2.2.2.2.2.1.symm.trans hstrm0)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e3, e4⟩ := esb
  subst sbL soffL
  -- the memory chain
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsbS : sb ≠ dw.stBid := fun e => hsboL (by simp [e, DeflateWitness.ownedList])
  have hsbW : sb ≠ dw.winBid := fun e => hsboL (by simp [e, DeflateWitness.ownedList])
  have hWS : dw.winBid ≠ dw.stBid := fun e => hnd.1.1 e.symm
  have hSW : dw.stBid ≠ dw.winBid := hnd.1.1
  have hm2s : m2.blocks dw.stBid = m1.blocks dw.stBid := hmm2.2.1 _ hSW
  have hR4 : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hf4 fld (fun e => hf (by simp [e]))).trans ((hf3 fld (fun e => hf (by simp [e]))).trans
      (readField?_congr_block _ hm2s))
  have hss4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some wsz := by
    unfold readNatField? at hss3 ⊢; rw [hf4 _ (by decide)]; exact hss3
  have hmt4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "matches" = some 2 := by
    unfold readNatField? at hmt1 ⊢
    rw [hf4 _ (by decide), hf3 _ (by decide), readField?_congr_block _ hm2s]; exact hmt1
  have h4sb : m4.blocks sb = s2.mem.blocks sb :=
    (hmut4.2.1 sb hsbS).trans ((hmut3.2.1 sb hsbS).trans ((hmm2.2.1 sb hsbW).trans (hmut1.2.1 sb hsbS)))
  rw [SymState.exitBlock_self_ds (SymState.mk r [] m4 s2.os) (S := 0) hsplen rfl]
  refine ⟨rfl, hsplen, hsr, ⟨wsz, hss4⟩, ⟨sb, soff, hsbS, ds_typedCell_congr h4sb htcL⟩, htc4,
    fun m5 hbsS => ?_⟩
  obtain ⟨ssB, hssB, mut5, hbs5, hf5⟩ := hbsS
  have essB := Option.some.inj (hssB.symm.trans hss4)
  subst essB
  obtain ⟨hw, ss, rhw, rss, hle⟩ := ds_inv_hw hinv
  have hf1' : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    hf1 fld (fun e => hf (by simp [e]))
  have hR5 : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hf5 fld (fun e => hf (by simp [e]))).trans (hR4 fld hf)
  have rhw5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "high_water" = some hw := by
    unfold readNatField? at rhw ⊢
    rw [hf5 _ (by decide), hf4 _ (by decide), hf3 _ (by decide), readField?_congr_block _ hm2s, hf1 _ (by decide)]
    exact rhw
  have hss5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssB := by
    unfold readNatField? at hss4 ⊢; rw [hf5 _ (by decide)]; exact hss4
  have h5sb : m5.blocks sb = s2.mem.blocks sb := (mut5.2.1 sb hsbS).trans h4sb
  refine ⟨rfl, hsr, ⟨hw, ssB, rhw5, hss5⟩, ⟨sb, soff, hsbS, ds_typedCell_congr h5sb htcL⟩,
    ds_typedCell_mm mut5 htc4, fun mF hstep => ?_⟩
  obtain ⟨mutF, hhwF, hfF⟩ := ds_hwstep_norm rhw5 hss5 hstep
  have hRF1 : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hfF fld (fun e => hf (by simp [e]))).trans (hR5 fld hf)
  have hRF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hRF1 fld hf).trans (hf1' fld hf)
  have hssF : readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "strstart" = some ssB := by
    unfold readNatField? at hss5 ⊢; rw [hfF _ (by decide)]; exact hss5
  have hinsF : readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "insert" = some ssB := by
    unfold readNatField? at hins4 ⊢; rw [hfF _ (by decide), hf5 _ (by decide)]; exact hins4
  have hmtF : readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "matches" = some 2 := by
    unfold readNatField? at hmt4 ⊢; rw [hfF _ (by decide), hf5 _ (by decide)]; exact hmt4
  have hbsF : readIntField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssB : Int) := by
    unfold readIntField? at hbs5 ⊢; rw [hfF _ (by decide)]; exact hbs5
  have hFsb : mF.blocks sb = s2.mem.blocks sb := (mutF.2.1 sb hsbS).trans h5sb
  have hmutS : MemMutRange m2 mF dw.stBid 0 5968 :=
    ((ds_memMut_widen hmut3 (Nat.zero_le _) (by decide)).trans (ds_memMut_widen hmut4 (Nat.zero_le _) (by decide))).trans
      ((ds_memMut_widen mut5 (Nat.zero_le _) (by decide)).trans (ds_memMut_widen mutF (Nat.zero_le _) (by decide)))
  have hothF : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → mF.blocks x = s2.mem.blocks x := fun x h1 h2 =>
    (hmutS.2.1 x h1).trans ((hmm2.2.1 x h2).trans (hmut1.2.1 x h1))
  have hFw : mF.blocks dw.winBid = m2.blocks dw.winBid := hmutS.2.1 _ hWS
  -- level / last_flush at the loop exit
  obtain ⟨_, sP2, fl2, hargs2, hlvl⟩ := hpreE.1
  have esp : sP2 = .ptr dw.stBid 0 := ((List.cons.inj hargs2).1).symm
  subst esp
  have hlvlm : readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    have : readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "level" =
        readIntField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "level" := by
      unfold readIntField?; rw [hfz "level" (by decide)]
    rw [this]; exact hlvl
  have hlf : ∃ lf, readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      lf ≠ -2 := by
    obtain ⟨lf, hlf0, hne⟩ := (ds_extra_of_pre hpreE.1).1
    refine ⟨lf, ?_, hne⟩
    unfold readIntField? at hlf0 ⊢; rw [hfz "last_flush" (by decide)]; exact hlf0
  -- old-state facts
  obtain ⟨wsz', ws', ss', look, bs, hwz', hws', hss', hbs, w9, _, l2, e5, e6⟩ := ds_inv_win hinv
  have ewz := Option.some.inj (hwz'.symm.trans hwz)
  have ess := Option.some.inj (hss'.symm.trans rss)
  subst wsz' ss'
  obtain ⟨ins, ssI, rins, rssI, hinsle⟩ := ds_inv_ins hinv
  have essI := Option.some.inj (rssI.symm.trans rss)
  subst ssI
  obtain ⟨wsW, hwW, wblk0, hwsW, hwin0, hwb0, _, rhwW, hhwws, _, hbytes0⟩ := ds_inv_win2 hinv
  have ewb := Option.some.inj (hwb0.symm.trans hwb)
  subst wblk0
  have ews := Option.some.inj (hwsW.symm.trans hws')
  have ehw := Option.some.inj (rhwW.symm.trans rhw)
  subst ews ehw
  obtain ⟨bs0, hbs0r, hbs0⟩ := ds_bs_nonneg hinv hlvlm
  have ebs := Option.some.inj (hbs0r.symm.trans hbs)
  subst ebs
  have hst0 := hinv.1.2.1
  have hst1 := ds_heapRw_mm hmut1 hst0
  have hst2 := ds_heapRw_eq hm2s hst1
  have hst3 := ds_heapRw_mm hmut3 hst2
  have hst4 := ds_heapRw_mm hmut4 hst3
  have hst5 := ds_heapRw_mm mut5 hst4
  have hstF := ds_heapRw_mm mutF hst5
  have hm1w : m1.blocks dw.winBid = some wblk := (hmut1.2.1 _ hWS).trans hwb
  obtain ⟨wblk2, hwb2, hmeta2, _⟩ := hmm2.2.2 wblk hm1w
  -- the invariant after `matches = 2`
  have hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw :=
    ds_aa_inv hinv hsboL (fun x h1 _ => hmut1.2.1 x h1) hst1
      (fun blk hb => ⟨blk, by rw [hmut1.2.1 _ hWS]; exact hb, BlockMetaEq.refl blk⟩) hm1w hf1'
      (fun off h1 _ ty hsz => ds_readVal_mm hmut1 hst0 (by omega) (Or.inr (by omega)))
      (by unfold readNatField? at rss ⊢; rw [hf1 _ (by decide)]; exact rss)
      (by unfold readNatField? at rins ⊢; rw [hf1 _ (by decide)]; exact rins)
      (by unfold readNatField? at rhw ⊢; rw [hf1 _ (by decide)]; exact rhw) hmt1
      (by unfold readIntField? at hbs ⊢; rw [hf1 _ (by decide)]; exact hbs)
      hinsle hbs0 hle (by omega) (by omega) (fun w hw' => by
        have := Option.some.inj (hw'.symm.trans hwz); subst this; omega) hbytes0 hlvlm hlf
  -- the invariant at the end
  have hinvF : DeflateStateInv prog.tags gEnv mF (.ptr sb soff) dw :=
    ds_aa_inv hinv hsboL hothF hstF
      (fun blk hb => by
        rw [hwb] at hb; cases hb
        exact ⟨wblk2, hFw.trans hwb2, hmeta2⟩) (hFw.trans hwb2) hRF
      (fun off h1 _ ty hsz =>
        (ds_readVal_mm mutF hst5 (by omega) (Or.inr (by omega))).trans
        ((ds_readVal_mm mut5 hst4 (by omega) (Or.inl (by omega))).trans
        ((ds_readVal_mm hmut4 hst3 (by omega) (Or.inr (by omega))).trans
        ((ds_readVal_mm hmut3 hst2 (by omega) (Or.inl (by omega))).trans
        ((ds_readVal_blk hm2s).trans
        (ds_readVal_mm hmut1 hst0 (by omega) (Or.inr (by omega))))))))
      hssF hinsF hhwF hmtF hbsF (Nat.le_refl _) (by omega) (Nat.le_max_right _ _) (by omega) (by omega)
      (fun w hw' => by
        have := Option.some.inj (hw'.symm.trans hwz); subst this; omega)
      (ds_aa_bytes hm1w hwb2 hmm2 hrd2 hbytes0) hlvlm hlf
  -- the tail state
  have hwin1 : readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) :=
    (hf1 _ (by decide)).trans hwin0
  have hT1 := ds_tailSt_two hT hwin0 (MemMutRange.refl s2.mem dw.winBid 0 0) hmut1
    (fun dw' sb' soff' e hinvm => by
      have ed := ds_dw_unique hinvm.1 hinv.1 e.symm
      subst dw'
      have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hstrm0)
      simp only [Val.ptr.injEq] at es
      obtain ⟨e1, e2⟩ := es
      subst sb' soff'
      exact hinv1)
    (fun fld hf => hf1' fld (by
      simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hTF := ds_tailSt_two hT1 hwin1 hmm2 hmutS
    (fun dw' sb' soff' e hinvm => by
      have ed := ds_dw_unique hinvm.1 hinv1.1 e.symm
      subst dw'
      have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hinv1.1.2.2.2.2.2.2.2.1)
      simp only [Val.ptr.injEq] at es
      obtain ⟨e1, e2⟩ := es
      subst sb' soff'
      exact hinvF)
    (fun fld hf => hRF1 fld (by
      simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  -- remaining `DsTailB` components
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, biValid, _, _,
      _, _, r3, _, _, _, _, _, _, _, _, _, r13, _, _, _, _, _, _, _, k7, _⟩
  obtain ⟨_, hsym, bvN, hbvN, hbv8⟩ := hx
  have ebv := Option.some.inj (hbvN.symm.trans (readNatField?_of_readIntField?_nonneg r13 k7))
  have hNF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hRF fld hf]
  have hIF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readIntField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hRF fld hf]
  have hzN : ∀ fld, readNatField? prog.tags mF (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hFsb
  refine ⟨rfl, hos2, hsr, (hR3 "flush" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "finish_done" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "block_done" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    ⟨l, (hregs3 "last" (by decide)).trans hl, hl01, fun h1 => ?_⟩, hTF,
    by rw [hNF _ (by decide)]; exact hpend, by rw [hNF _ (by decide)]; exact hsym,
    ⟨dw.pbufBid, (hRF _ (by decide)).trans r3, (hRF _ (by decide)).trans hpo⟩, ?_,
    ⟨biValid, by rw [hIF _ (by decide)]; exact r13, by omega⟩, fun x hx => ?_,
    (hR3 "finish_started" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "need_more" (by simp [dsLoopLocals]) (by decide)).trans rfl, fun x hx => ?_,
    ⟨ssB, hbsF, by omega⟩, ?_, ?_⟩
  · obtain ⟨hf4', sbX, soffX, hstrmX, haiX, _⟩ := hlastF h1
    have es := hstrmX.symm.trans hstrm0
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e1, e2⟩ := es
    subst sbX soffX
    refine ⟨hf4', sb, soff, (hRF _ (by decide)).trans hstrm0, by rw [hzN]; exact haiX, fun bks ss2 f1 f2 => ?_⟩
    have := Option.some.inj (f1.symm.trans hbsF)
    have := Option.some.inj (f2.symm.trans hssF)
    subst bks ss2; rfl
  · intro l' dw' sb' soff' aInE' aOE' aOut' hl' hl0 hst' f1 f2 f3 f4 hlt
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    have es := f1.symm.trans hstrmE
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    rw [hzN] at f4
    have := hstrict hl0 dw' sb' soff' aInE' aOE' aIn aOut' hst'.symm f1 f2 f3 rai f4 hlt
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · obtain ⟨v, hv⟩ := hloc2 "have" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
    · exact ⟨_, (hR3 "min_block" (by simp [dsLoopLocals]) (by decide)).trans rfl⟩
    · obtain ⟨v, hv⟩ := hloc2 "left" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
    · obtain ⟨v, hv⟩ := hloc2 "len" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
  · have hx' := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
    obtain ⟨n1, n2, n3, n4, n5, n6, _, _, _⟩ := hx'
    have hnl : x ∉ dsLoopLocals := by
      simp only [dsLoopLocals, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨n4, n3, n2, n5, n6⟩
    rw [hR3 x hnl n1]
    exact ds_regs0_none hx
  · intro l' hl' hl0 dw' sb' soff' aInE' aOE' aIn' aOut' hst' f1 f2 f3 f4 f5
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    rw [← hst'] at f1
    have es := f1.symm.trans hstrmE
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    rw [hzN] at f4 f5
    have ea1 : aInE' = aInE := Option.some.inj (f2.symm.trans raiE)
    have ea2 : aIn' = aIn := Option.some.inj (f4.symm.trans rai)
    subst aInE' aIn'
    have edw : ∀ mm a, deflateEmitTuple prog.tags mm dw' a fl.toInt = deflateEmitTuple prog.tags mm dw a fl.toInt :=
      fun mm a => by simp only [deflateEmitTuple, hst']
    have key : (deflateEmitTuple prog.tags mF dw aIn fl.toInt).1 ≤
        (deflateEmitTuple prog.tags s2.mem dw aIn fl.toInt).1 :=
      ds_tuple1_a1a (fun fld hf => hNF fld (by
          rcases (by simpa using hf : fld = "lookahead" ∨ fld = "match_available") with rfl | rfl <;> decide))
        hssF hbsF
    rw [edw, edw]
    refine ⟨Nat.le_trans key hemit, fun hlt => Nat.lt_of_le_of_lt key ?_⟩
    have := hstrict hl0 dw' sb' soff' aInE aOE' aIn aOut' hst'.symm f1 f2 f3 f4 f5 hlt
    rw [edw, edw] at this
    exact this
  · intro l' mbv hl' hl0 hmb
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    have emb := hmb.symm.trans hs0m
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at emb
    subst emb
    have ebs := hbkss bs0 ss hbs0r rss
    exact ds_brk_move (hbrk hl0) hstrm0 ((hRF _ (by decide)).trans hstrm0)
      (by unfold readNatField?; rw [hRF _ (by decide)]) (hzN _) rss hbs0r rai hssF hbsF (by rw [hzN]; exact rai)
      (by rw [ebs]; omega)

end Zlib.Proof
