import Zlib.Proof.Deflate.Stored.A1bcX

/-!
# `deflate_stored` A1bc end: frames (`Zlib.Proof.DeflateStoredA1bcT`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `DsTailSt` across state, window, state, window, state writes (the A1 slide and copy). Was: across a write into the window followed by a write into the `internal_state` block. -/
theorem ds_tailSt_five {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m mA m1 mB mW m2 : Mem} {os : OSState}
    {stBid winBid : BlockId} {flush : BitVec 32} {lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 : Nat}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush)
    (hwinR : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hmutS0 : MemMutRange m mA stBid lo0 hi0) (hmutW : MemMutRange mA m1 winBid lo1 hi1) (hmutS1 : MemMutRange m1 mB stBid lo2 hi2)
    (hmutW2 : MemMutRange mB mW winBid lo3 hi3) (hmutS : MemMutRange mW m2 stBid lo4 hi4)
    (hinv' : ∀ (dw : DeflateWitness) sb soff, stBid = dw.stBid →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hfix : ∀ fld, fld ∈ dsTailFixed →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) :
    DsTailSt prog gEnv m0 os0 mE m2 os stBid flush := by
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  obtain ⟨_, _, wblk, _, hwin0, hwb, _, _, _, _, _⟩ := ds_inv_win2 hinv
  have ew := Option.some.inj (hwin0.symm.trans hwinR)
  simp only [Val.ptr.injEq, and_true] at ew
  subst ew
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hown : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hownW : dw.winBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hSW : dw.stBid ≠ dw.winBid := hnd.1.1
  have heq : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → m2.blocks x = m.blocks x :=
    fun x h1 h2 => (hmutS.2.1 x h1).trans ((hmutW2.2.1 x h2).trans ((hmutS1.2.1 x h1).trans
      ((hmutW.2.1 x h2).trans (hmutS0.2.1 x h1))))
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (e ▸ hown)
  have hsbneW : sb ≠ dw.winBid := fun e => hsbo (e ▸ hownW)
  have hsbE := heq sb hsbne hsbneW
  obtain ⟨sblk, hsblk, hsk, hsp, _, _⟩ := hinv.1.2.1
  obtain ⟨sblkA, hsblkA, hmA, _⟩ := hmutS0.2.2 sblk hsblk
  have hsblk1 : m1.blocks dw.stBid = some sblkA := (hmutW.2.1 _ hSW).trans hsblkA
  obtain ⟨sblkB, hsblkB, hmB, _⟩ := hmutS1.2.2 sblkA hsblk1
  have hsblkW : mW.blocks dw.stBid = some sblkB := (hmutW2.2.1 _ hSW).trans hsblkB
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    hwin', ⟨wb0, hwb0, hwk, hwp, _, _⟩, _⟩
  have ewb : wb0 = wblk := Option.some.inj (hwb0.symm.trans hwb)
  subst wb0
  have hwbA : mA.blocks dw.winBid = some wblk := (hmutS0.2.1 _ (fun e => hSW e.symm)).trans hwb
  have hspA : sblkA.perm = .rw := hmA.2.2.1.trans hsp
  have hskA : sblkA.kind = .heap := hmA.2.2.2.1.trans hsk
  have hspB : sblkB.perm = .rw := hmB.2.2.1.trans hspA
  have hskB : sblkB.kind = .heap := hmB.2.2.2.1.trans hskA
  obtain ⟨wblk1, hwb1, hmW1, _⟩ := hmutW.2.2 wblk hwbA
  have hwbB : mB.blocks dw.winBid = some wblk1 := (hmutS1.2.1 _ (fun e => hSW e.symm)).trans hwb1
  have hwpB : wblk1.perm = .rw := hmW1.2.2.1.trans hwp
  have hwkB : wblk1.kind = .heap := hmW1.2.2.2.1.trans hwk
  have hz : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbE
  have hzN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld => by unfold readNatField?; rw [hz]
  have hnot : ∀ b, b ∉ dw.ownedList → m2.blocks b = m.blocks b :=
    fun b hb => heq b (fun e => hb (e ▸ hown)) (fun e => hb (e ▸ hownW))
  have hinblk : ∀ b, PtrBlock nInE = some b → aInE ≠ 0 → m2.blocks b = m.blocks b := by
    intro b hb hne
    rcases hinE with h0 | ⟨hd, _⟩
    · exact absurd h0 hne
    · exact hnot b (fun hm => hd b hb (Or.inl hm))
  have houtblk : 0 < aOE → ∀ b, PtrBlock nOE = some b → m2.blocks b = m.blocks b :=
    fun hpos b hb => hnot b (fun hm => (ds_or0 hdisjO hpos) b hb (Or.inl hm))
  have hblkI : ∀ b, PtrBlock nIn = some b → PtrBlock nInE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aIn aInE with h1 | h1
    · obtain ⟨ib, ioff, f1, f2, _⟩ := hnil h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnie (by omega)]; exact hb
  have hblkO : ∀ b, PtrBlock nOut = some b → PtrBlock nOE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aOut aOE with h1 | h1
    · obtain ⟨ob, ooff, f1, f2, _, _⟩ := hnol h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnoe (by omega)]; exact hb
  have hle' := ds_le_step (ds_le_step (ds_le_step (ds_le_step (ds_le_step hleE hmutS0 (by rw [hsblk]; rfl) (Or.inr (Or.inl hown)))
    hmutW (by rw [hwbA]; rfl) (Or.inr (Or.inl hownW))) hmutS1 (by rw [hsblk1]; rfl) (Or.inr (Or.inl hown)))
    hmutW2 (by rw [hwbB]; rfl) (Or.inr (Or.inl hownW))) hmutS (by rw [hsblkW]; rfl) (Or.inr (Or.inl hown))
  refine ⟨ds_lib_memMut (ds_lib_memMut (ds_lib_memMut (ds_lib_memMut (ds_lib_memMut hlib hmutS0 ⟨sblk, hsblk, hsp⟩)
      hmutW ⟨wblk, hwbA, hwp⟩) hmutS1 ⟨sblkA, hsblk1, hspA⟩) hmutW2 ⟨wblk1, hwbB, hwpB⟩)
      hmutS ⟨sblkB, hsblkW, hspB⟩, dw, sb, soff,
    nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, rfl,
    hpreE, hstrmE, rniE, raiE, rnoE, raoE, ds_typedCell_congr hsbE htc, hinv' dw sb soff rfl hinv,
    (hz _).trans rni, (hzN _).trans rai, (hz _).trans rno, (hzN _).trans rao, haIle, haOle, hnie,
    fun h1 => ?_, ?_, hnoe, fun h1 => ?_, ?_, fun fld hf => (hfix fld hf).trans (hfz fld hf),
    fun hA => (hacc hA).congr_block hsbE, (hz _).trans hmsg, hpor.trans (ds_por_of_eq hsbE),
    ds_fr_step (ds_fr_step (ds_fr_step (ds_fr_step (ds_fr_step hfr hmutS0.2.1 (Or.inr (Or.inl hown))) hmutW.2.1
      (Or.inr (Or.inl hownW))) hmutS1.2.1 (Or.inr (Or.inl hown))) hmutW2.2.1 (Or.inr (Or.inl hownW)))
      hmutS.2.1 (Or.inr (Or.inl hown)),
    ds_stk_step (ds_stk_step (ds_stk_step (ds_stk_step (ds_stk_step hstk hmutS0 hsblk hsk) hmutW hwbA hwk)
      hmutS1 hsblk1 hskA) hmutW2 hwbB hwkB) hmutS hsblkW hskB,
    ds_nhl_step (ds_nhl_step (ds_nhl_step (ds_nhl_step (ds_nhl_step hnl hmutS0 hsblk hsk) hmutW hwbA hwk)
      hmutS1 hsblk1 hskA) hmutW2 hwbB hwkB) hmutS hsblkW hskB,
    hsbo, hdisjO, hinE, hle',
    ds_errno_congr hErrE (fun _ => heq _ (Ne.symm (ds_errno_ne_owned hlib hinv hown))
      (Ne.symm (ds_errno_ne_owned hlib hinv hownW)))⟩
  · obtain ⟨ib, ioff, f1, f2, f3⟩ := hnil h1
    exact ⟨ib, ioff, f1, f2, readable_congr_block (hinblk ib (by rw [f1]; rfl) (by omega)) f3⟩
  · rcases hrdi with h0 | hr
    · exact Or.inl h0
    rcases Nat.eq_zero_or_pos aIn with h0 | hpos
    · exact Or.inl h0
    right
    obtain ⟨b, off, blk, rfl, hb, hrest⟩ := hr
    exact readable_congr_block (hinblk b (hblkI b rfl) (by omega)) ⟨b, off, blk, rfl, hb, hrest⟩
  · obtain ⟨ob, ooff, f1, f2, f3, f4⟩ := hnol h1
    have hb := houtblk (by omega) ob (by rw [f1]; rfl)
    exact ⟨ob, ooff, f1, f2, by rw [f1] at f3 ⊢; exact readable_congr_block hb f3, f4.trans (ds_por_of_eq hb)⟩
  · rcases hwr with h0 | hw
    · exact Or.inl h0
    · by_cases hz : aOut = 0
      · exact Or.inl hz
      · exact Or.inr (writable_congr_dr (fun b hb => houtblk (by omega) b (hblkO b hb)) hw)

/-- `ds_inv_setGen` with the old-state reads taken from the invariant. -/
theorem ds_gen_inv {tags : TypeEnv} {gEnv : Env} {m mX : Mem} {sb : BlockId} {soff : Int64}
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
    {mt2 : Nat} (hmt2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "matches" = some mt2)
    (hch : ∀ hs ws, readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      (mt2 = 0 → ValidPrevChain tags mX dw.headBid dw.prevBid hs ws ss2 ∧
        ∀ i < hs, ∃ hv : BitVec 16,
          Sem.readVal tags mX dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
          (hv.toNat = 0 ∨ hv.toNat + ins2 < ss2)) ∧
      (mt2 = 1 → SlidOnceValid tags mX dw.headBid dw.prevBid hs ws ss2 ins2))
    (hhz : DeflateHeadHorizon tags mX dw)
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
  exact ds_inv_setGen hinv (fun _ _ => readField?_congr_block _ (hoth sb hsbS hsbW)) hwhR hwbX
    (hoth _ (fun e => hnd.1.2.1 e.symm) (fun e => hnd.2.1.1 e.symm))
    (hoth _ (fun e => hnd.1.2.2.1 e.symm) (fun e => hnd.2.1.2.1 e.symm))
    (hoth _ (fun e => hnd.1.2.2.2 e.symm) (fun e => hnd.2.1.2.2 e.symm))
    hstX hrf hrv hss hins hbs hwsR hss2 hins2 hhw2 hmt2 hch hhz hbs2 hinsle (by omega) hbs20 (by omega) hsshw hbsA hbsB
    (fun wb hb => by rw [hwbX] at hb; cases hb; exact hbytes) hlvl rfl hlf


theorem ds_bc_bytes {m1 m2 : Mem} {b : BlockId} {wblk1 wblk2 : Block} {lo n hw : Nat}
    (hb1 : m1.blocks b = some wblk1) (hb2 : m2.blocks b = some wblk2) (hmm : MemMutRange m1 m2 b lo (lo + n))
    (hrd : Readable m2 (.ptr b (Int64.ofNat lo)) n) (hold : ∀ j < hw, ∃ u : UInt8, wblk1.bytes j = .byte u)
    (hlo : lo ≤ hw) (hlt : lo < 2 ^ 63) :
    ∀ j < max hw (lo + n), ∃ u : UInt8, wblk2.bytes j = .byte u := by
  intro j hj
  have hto := int64_ofNat_toInt_dw hlt
  by_cases hin : lo ≤ j ∧ j < lo + n
  · obtain ⟨_, _, blk, hp, hbb, _, hby⟩ := hrd
    cases hp
    rw [hb2] at hbb; cases hbb
    obtain ⟨u, hu⟩ := hby (j - lo) (by omega)
    rw [hto, Int.toNat_natCast, show lo + (j - lo) = j by omega] at hu
    exact ⟨u, hu⟩
  · obtain ⟨blk', hb', _, hout⟩ := hmm.2.2 wblk1 hb1
    rw [hb2] at hb'; cases hb'
    rw [hout j (by omega)]
    exact hold j (by omega)

/-- The A1 copy `zmemcpy(window + strstart, next_in - used, used)` into the window from the input block. -/
theorem ds_cp_mc {m m' : Mem} {os os' : OSState} {w ib : BlockId} {wblk iblk : Block} {ss io n hw : Nat}
    (hpost : MemcpyPost m os [.ptr w (Int64.ofNat ss), .ptr ib (Int64.ofNat (io - n)),
      .int .u64 (BitVec.ofNat 64 n)] (.ptr w (Int64.ofNat ss)) m' os')
    (hwb : m.blocks w = some wblk) (hsz : ss + n ≤ wblk.size) (hib : m.blocks ib = some iblk)
    (hio : n ≤ io) (hiosz : io ≤ iblk.size)
    (hbytes : ∀ j, io - n ≤ j → j < io → ∃ byte : UInt8, iblk.bytes j = .byte byte)
    (hold : ∀ j < hw, ∃ u : UInt8, wblk.bytes j = .byte u) :
    os' = os ∧ MemMutRange m m' w ss (ss + n) ∧
      ∃ wblk2, m'.blocks w = some wblk2 ∧ BlockMetaEq wblk wblk2 ∧ Readable m' (.ptr w (Int64.ofNat ss)) n ∧
        ∀ j < hw, ∃ u : UInt8, wblk2.bytes j = .byte u := by
  obtain ⟨bd, bs, od, os_, nn, hargs, _, hos, hnext, hother, hwr⟩ := hpost
  injection hargs with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; injection e1 with e_bs e_os
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd od bs os_ nn
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hszi := iblk.sizeLt; rw [ptrDiffLimit_val] at hszi
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hto := int64_ofNat_toInt_dw (n := io - n) (by omega)
  have htoS := int64_ofNat_toInt_dw (n := ss) (by omega)
  have hin : Mem.inBounds iblk (Int64.ofNat (io - n)) n = true :=
    inBounds_iff.mpr ⟨by rw [hto]; omega, by rw [hto, Int.toNat_natCast]; omega⟩
  have hrd := readBytes_of_bounds hib hin
  obtain ⟨wblk2, hwb2, hwa⟩ := hwr wblk _ hwb (by rw [hn]; exact hrd)
  obtain ⟨hmm, hrdd, hkeep⟩ := memcpy_post_facts (lenN := n) (by simp) (fun j hj => by
      obtain ⟨u, hu⟩ := hbytes (io - n + j) (by omega) (by omega)
      refine ⟨u, ?_⟩
      simp only [List.getElem?_map, List.getElem?_range, hj, hto, Int.toNat_natCast, Option.map_some, hu]) hwb
    (inBounds_iff.mpr ⟨by rw [htoS]; omega, by rw [htoS, Int.toNat_natCast]; omega⟩) hnext hother hwb2 hwa
  rw [htoS, Int.toNat_natCast] at hmm
  obtain ⟨b', hb', hmeta, _⟩ := hmm.2.2 wblk hwb
  rw [hwb2] at hb'; cases hb'
  exact ⟨hos, hmm, wblk2, hwb2, hmeta, hrdd, hkeep hw hold⟩

end Zlib.Proof
