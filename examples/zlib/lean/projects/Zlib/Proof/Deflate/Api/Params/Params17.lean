import Zlib.Proof.Deflate.Api.Params.Params16

/-!
# `deflateParams` segment 4g/5: the state before S8 and the final post (`Zlib.Proof.DeflateApiParams17`)

`DapPre8`: the state after S7 (memory `m2`), relative to the memory `m1` after S6: the `deflateParams` post up to
`m1`, the invariant at `m1`, the change `m1 → m2` (confined to the state / `head` / `prev` blocks, fields outside
`dapW` and the bytes in `[212, 5881)` kept) and the new-level clauses at `m2` (with the strategy to be stored).
`dap_final_post`: after S8 (`strategy` stored, memory `m3`), the frozen post holds for any return value.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- The facts of the state before S8 (memory `m2`), relative to the memory `m1` after S6. -/
structure DapR8 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m1 m2 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits) (dw : DeflateWitness) : Prop where
  pre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st]
  post1 : ∃ r0 : BitVec 32,
    DapPostE prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] (.int .i32 r0) m1 os
  inv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw
  slk1 : DeflateRestSlack prog.tags m1 dw
  lib2 : LibGlobalsOk prog gEnv m0 os0 m2 os
  eff2 : LocalEffect m1 m2 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid ∨ b = dw.prevBid)
    (fun _ => False) (fun _ => False)
  rf2 : ∀ fld, fld ∉ dapW → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
    readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld
  mid2 : MidBytesEq m1 m2 dw.stBid
  sa2 : StructAt prog.tags m2 dw.stBid 0 internalStateSchema true FieldVals.empty
  lv2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "level" = some lv'.toInt
  range : 0 ≤ lv'.toInt ∧ lv'.toInt ≤ 9 ∧ 0 ≤ st.toInt ∧ st.toInt ≤ 4
  mc2 : ∃ x, readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "max_chain_length" = some x
  ml2 : ∃ x, readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "max_lazy_match" = some x
  gm2 : ∃ x, readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "good_match" = some x
  nm2 : ∃ x, readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "nice_match" = some x
  sl2 : ∃ sl, readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "slid" = some sl ∧ (sl = 0 ∨ sl = 1)
  mt2 : ∃ x, readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some x
  prv2 : ∀ wsize, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    HeapRwBlock m2 dw.prevBid (2 * wsize) 2 ∧
    (∀ pblk, m2.blocks dw.prevBid = some pblk → pblk.baseAddr.toNat % 2 = 0) ∧
    NonPtrBytes m2 dw.prevBid (2 * wsize)
  hd2 : ∀ wsize hsize, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    ∃ hblk, m2.blocks dw.headBid = some hblk ∧ hblk.kind = .heap ∧ hblk.perm = .rw ∧
      2 * hsize ≤ hblk.size ∧ 2 ≤ hblk.align ∧ hblk.baseAddr.toNat % 2 = 0 ∧
      (∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        hv.toNat < 2 * wsize)
  chain2 : ∀ level matches_ wsize hsize strstart insert,
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "level" = some level →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
    ((level ≠ 0 ∨ matches_ = 0) → ValidPrevChain prog.tags m2 dw.headBid dw.prevBid hsize wsize strstart) ∧
    (level = 0 ∧ matches_ = 1 → SlidOnceValid prog.tags m2 dw.headBid dw.prevBid hsize wsize strstart insert)
  match2 : ∀ matchLen matchAvail lookahead level lastFlush blockStart strstart insert,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some matchLen →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" = some matchAvail →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lookahead →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "level" = some level →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lastFlush →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some blockStart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
    (3 ≤ matchLen → matchAvail = 1 ∧ matchLen ≤ lookahead + 1) ∧
    (matchAvail = 1 →
      4 ≤ level ∧ st.toInt ≠ 2 ∧ st.toInt ≠ 3 ∧ lastFlush ≠ -2 ∧ blockStart ≤ (strstart : Int)) ∧
    (3 ≤ lookahead → insert = 0)
  strict2 : DeflateStrictHeadExtra prog.tags m2 dw
  idle2 : DeflateIdleLookExtra prog.tags m2 dw
  i3 : lv'.toInt = 0 → ∀ sn, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
    sn = 0

theorem dap_bytes_mid {tags : TypeEnv} {m2 m3 : Mem} {b : BlockId}
    (hok : StructLayoutOK tags internalStateSchema)
    (hout : StBytesOutside m2 m3 b 0 internalStateSchema ["strategy"])
    (hsome : ∀ blk, m2.blocks b = some blk → ∃ blk', m3.blocks b = some blk') :
    MidBytesEq m2 m3 b := by
  intro blk hblk
  obtain ⟨blk', hblk'⟩ := hsome blk hblk
  obtain ⟨hmeta, hbytes⟩ := hout blk blk' hblk hblk'
  refine ⟨blk', hblk', hmeta, fun i h1 _ => hbytes i fun f hf hmem => ?_⟩
  have hfeq := hok.field?_of_mem hf
  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
  rw [h0, Nat.zero_add]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rw [hmem] at hfeq
  have hfd : internalStateSchema.field? "strategy" = some ⟨"strategy", 200, .int .i32, 4, 4⟩ := by
    deflate_schema_field_tac
  rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega

theorem MidBytesEq.trans {m1 m2 m3 : Mem} {b : BlockId} (h12 : MidBytesEq m1 m2 b) (h23 : MidBytesEq m2 m3 b) :
    MidBytesEq m1 m3 b := by
  intro blk hb
  obtain ⟨blk2, hb2, hm2, hy2⟩ := h12 blk hb
  obtain ⟨blk3, hb3, hm3, hy3⟩ := h23 blk2 hb2
  exact ⟨blk3, hb3, ⟨hm3.1.trans hm2.1, hm3.2.1.trans hm2.2.1, hm3.2.2.1.trans hm2.2.2.1,
    hm3.2.2.2.1.trans hm2.2.2.2.1, hm3.2.2.2.2.trans hm2.2.2.2.2⟩,
    fun i h1 h2 => (hy3 i h1 h2).trans (hy2 i h1 h2)⟩

/-- After S8: the frozen post (any return value). -/
theorem dap_final_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness}
    (R : DapR8 prog gEnv m0 os0 m m1 m2 os sb soff lv st lv' dw)
    (h3f : ∀ fld, fld ≠ "strategy" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld)
    (h3sg : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strategy" = some st.toInt)
    (h3eff : LocalEffect m2 m3 os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False))
    (h3mid : MidBytesEq m2 m3 dw.stBid)
    (h3heap : HeapRwBlock m3 dw.stBid 5968 8)
    (h3lib : LibGlobalsOk prog gEnv m0 os0 m3 os) (r : BitVec 32) :
    DapPostE prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] (.int .i32 r) m3 os := by
  have hok_s := zStreamLayoutOK_of_init h
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := R.inv1.1.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, _⟩ := hnd
  have heff13 : LocalEffect m1 m3 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_blocks_noAlloc R.eff2 h3eff (fun _ h => h) (fun _ h => Or.inl h)
  have hk : ∀ b, b ≠ dw.stBid → b ≠ dw.headBid → b ≠ dw.prevBid → (m1.blocks b).isSome = true →
      m3.blocks b = m1.blocks b := fun b h1 h2 h3 hs =>
    heff13.2.2.1 b hs (touchesBlock_nil b) (by rintro (h | h | h) <;> contradiction) id
  have hk23 : ∀ b, b ≠ dw.stBid → (m2.blocks b).isSome = true → m3.blocks b = m2.blocks b := fun b h1 hs =>
    h3eff.2.2.1 b hs (touchesBlock_nil b) h1 id
  obtain ⟨wblk, hwb, _⟩ := DeflateStateInv.owned_heap R.inv1 dw.winBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pbk, hpb, _⟩ := DeflateStateInv.owned_heap R.inv1 dw.pbufBid (by simp [DeflateWitness.ownedList])
  obtain ⟨hbk, hhb, _⟩ := DeflateStateInv.owned_heap R.inv1 dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pvk, hpv, _⟩ := DeflateStateInv.owned_heap R.inv1 dw.prevBid (by simp [DeflateWitness.ownedList])
  have hwin : m3.blocks dw.winBid = m1.blocks dw.winBid :=
    hk _ (Ne.symm n1) n6 n5 (by simp [hwb])
  have hpbf : m3.blocks dw.pbufBid = m1.blocks dw.pbufBid :=
    hk _ (Ne.symm n4) (Ne.symm n10) (Ne.symm n9) (by simp [hpb])
  obtain ⟨hbk2, hhb2, _⟩ := R.eff2.2.2.2.1 dw.headBid hbk hhb (Or.inr (Or.inr (Or.inl rfl))) id
  obtain ⟨pvk2, hpv2, _⟩ := R.eff2.2.2.2.1 dw.prevBid pvk hpv (Or.inr (Or.inr (Or.inr rfl))) id
  have hdh : m3.blocks dw.headBid = m2.blocks dw.headBid := hk23 _ (Ne.symm n3) (by simp [hhb2])
  have hdp : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hk23 _ (Ne.symm n2) (by simp [hpv2])
  -- the `z_stream` block
  obtain ⟨r0, hpo1⟩ := R.post1
  have hpo1c := hpo1
  have hpre := R.pre
  obtain ⟨_, sp0, lv0, st0, ea, hst⟩ := hpre
  injection ea with ea1 _; subst ea1
  rcases hst with hbad | ⟨sb0, soff0, dw0, _, _, _, _, _, _, hpt0, htc, hinvm, _, _, _, _, _, _, _, hsbo, _⟩
  · cases hbad
  injection hpt0 with e1 e2; subst e1 e2
  obtain ⟨⟨_, _, _, _, _, _, hargs, _, hor⟩, _⟩ := hpo1.1
  injection hargs with eh _; subst eh
  rcases hor with ⟨hbad, _⟩ | ⟨_, _, dw', _, _, _, _, _, _, _, _, e, hinv0, hinv', _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hpor, _⟩
  · cases hbad
  injection e with e1 e2; subst e1 e2
  have e3 := deflateStateInv_unique_de hinv' R.inv1; subst e3
  have e4 := deflateStateInv_unique_de hinvm hinv0; subst e4
  obtain ⟨_, _, sblk, hpt, hsbm, _⟩ := htc; cases hpt
  obtain ⟨sblk1, hsb1, _⟩ := hpor.1 sblk hsbm
  have hS : m3.blocks sb = m1.blocks sb :=
    hk sb (fun h => hsbo (h ▸ by simp [DeflateWitness.ownedList]))
      (fun h => hsbo (h ▸ by simp [DeflateWitness.ownedList]))
      (fun h => hsbo (h ▸ by simp [DeflateWitness.ownedList])) (by simp [hsb1])
  -- field transfer `m3 → m2 → m1`
  have hF2 : ∀ fld, fld ≠ "strategy" → readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readNatField? prog.tags m2 (.ptr dw0.stBid 0) "internal_state" fld := fun f hf => by
    unfold readNatField?; rw [h3f f hf]
  have hI2 : ∀ fld, fld ≠ "strategy" → readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readIntField? prog.tags m2 (.ptr dw0.stBid 0) "internal_state" fld := fun f hf => by
    unfold readIntField?; rw [h3f f hf]
  have hrf13 : ∀ fld, fld ∉ dapW → readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dw0.stBid 0) "internal_state" fld := fun f hf =>
    (h3f f (fun he => hf (he ▸ by simp [dapW]))).trans (R.rf2 f hf)
  have hN13 : ∀ fld, fld ∉ dapW → readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readNatField? prog.tags m1 (.ptr dw0.stBid 0) "internal_state" fld := fun f hf => by
    unfold readNatField?; rw [hrf13 f hf]
  have hI13 : ∀ fld, fld ∉ dapW → readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readIntField? prog.tags m1 (.ptr dw0.stBid 0) "internal_state" fld := fun f hf => by
    unfold readIntField?; rw [hrf13 f hf]
  obtain ⟨hr0, hr1, hr2, hr3⟩ := R.range
  have hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw0 := by
    refine dap_preserve R.inv1 hwin hpbf ⟨readField?_congr_block _ hS, readField?_congr_block _ hS,
      readField?_congr_block _ hS, readField?_congr_block _ hS, readNatField?_congr_block _ hS⟩
      h3heap (R.mid2.trans h3mid) (by rw [sizeofTy_int]; rfl) (by rw [sizeofTy_int]; rfl)
      (by rw [sizeofTy_int]; rfl) hrf13
      ⟨lv'.toInt, (hI2 _ (by decide)).trans R.lv2, hr0, hr1⟩ ⟨st.toInt, h3sg, hr2, hr3⟩
      (let ⟨sl, h1, h2⟩ := R.sl2; ⟨sl, (hI2 _ (by decide)).trans h1, h2⟩)
      (let ⟨x, h1⟩ := R.mt2; ⟨x, (hF2 _ (by decide)).trans h1⟩)
      (let ⟨x, h1⟩ := R.mc2; ⟨x, (hF2 _ (by decide)).trans h1⟩)
      (let ⟨x, h1⟩ := R.ml2; ⟨x, (hF2 _ (by decide)).trans h1⟩)
      (let ⟨x, h1⟩ := R.gm2; ⟨x, (hF2 _ (by decide)).trans h1⟩)
      (let ⟨x, h1⟩ := R.nm2; ⟨x, (hI2 _ (by decide)).trans h1⟩)
      (fun ws hws => ?_) (fun ws hs hws hhs => ?_) ?_ ?_ ?_ ?_
    · obtain ⟨⟨pb, hpb2, k1, k2, k3, k4⟩, hal, hnp⟩ := R.prv2 ws hws
      exact ⟨⟨pb, hdp.trans hpb2, k1, k2, k3, k4⟩, fun pblk hp => hal pblk (hdp ▸ hp), hnp.congr_block hdp⟩
    · obtain ⟨hb, hb2, k1, k2, k3, k4, k5, hrd⟩ := R.hd2 ws hs hws hhs
      exact ⟨hb, hdh.trans hb2, k1, k2, k3, k4, k5, fun i hi =>
        let ⟨hv, a, b⟩ := hrd i hi; ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact a, b⟩⟩
    · intro lv mt ws hs ss ins f1 f2 f3 f4 f5 f6
      rw [hI2 _ (by decide)] at f1; rw [hF2 _ (by decide)] at f2 f3 f4 f5 f6
      obtain ⟨c1, c2⟩ := R.chain2 lv mt ws hs ss ins f1 f2 f3 f4 f5 f6
      exact ⟨fun ho => (c1 ho).congr_blocks hdh hdp, fun ha => (c2 ha).congr_blocks hdh hdp⟩
    · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
      rw [h3sg] at f5; injection f5 with e5; subst e5
      rw [hF2 _ (by decide)] at f1 f3 f8 f9; rw [hI2 _ (by decide)] at f2 f4 f6 f7
      exact R.match2 ml ma lk lv lf bs ss ins f1 f2 f3 f4 f6 f7 f8 f9
    · refine ⟨?_, DeflateHeadHorizon.of_reads (hI2 _ (by decide)) (hF2 _ (by decide)) (hF2 _ (by decide))
        (hF2 _ (by decide)) (hF2 _ (by decide)) (hF2 _ (by decide)) hdh R.strict2.2⟩
      intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
      rw [hI2 _ (by decide)] at f1; rw [hF2 _ (by decide)] at f2 f3 f4 f5 f6
      obtain ⟨hh1, hh2⟩ := R.strict2.1 lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
      refine ⟨fun ho i hi' => ?_, fun ha => (hh2 ha).congr_blocks hdh hdp⟩
      obtain ⟨hv, hrv, hlt2⟩ := hh1 ho i hi'
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact hrv, hlt2⟩
    · intro lk lv lf bs ss f1 f2 f3 f4 f5
      rw [hF2 _ (by decide)] at f1 f5; rw [hI2 _ (by decide)] at f2 f3 f4
      exact R.idle2 lk lv lf bs ss f1 f2 f3 f4 f5
  have hslk3 : DeflateRestSlack prog.tags m3 dw0 := by
    intro sn se ss bs lvl bv ma pl ml stt lf f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
    rw [hN13 _ (by decide)] at f1 f2 f3 f8 f9; rw [hI13 _ (by decide)] at f4 f6 f7 f10 f11
    rw [hI2 _ (by decide), R.lv2] at f5; injection f5 with e5; subst e5
    obtain ⟨_, _, _, l1, _, _, _, _, _, rl1, _⟩ := R.inv1.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨a1, a2, _, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
      R.slk1 sn se ss bs l1 bv ma pl ml stt lf f1 f2 f3 f4 rl1 f6 f7 f8 f9 f10 f11
    exact ⟨a1, a2, fun h0 => R.i3 h0 sn f1, a4, a5, a6, a7, a8, a9, a10, a11,
      fun h => (hN13 _ (by decide)).trans (a12 h)⟩
  exact dap_post_comp R.pre hpo1c R.inv1 heff13 hinv3 hslk3 (hrf13 _ (by decide)) (hI13 _ (by decide)) h3lib r

end Zlib.Proof.DeflateApiParams
