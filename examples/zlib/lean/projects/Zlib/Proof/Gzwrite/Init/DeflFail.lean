import Zlib.Proof.Gzwrite.Init.DeflEff
import Zlib.Proof.Gzwrite.Init.DeflRet

/-! # `gz_init`: the failed-`deflateInit2_` branch, obligations of `gzInit_deflRet` (`Zlib.Proof.GzwriteInitDeflFail`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzInitDefl_fail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gz : BlockId} {m'' : Mem} {os' : OSState}
    (hok : GzInitInOk prog gEnv m0 os0 m os gz m'' os')
    {n : BitVec 64} {ob : BlockId} {m3 : Mem} {os3 : OSState} {m4 : Mem}
    (hpo3 : MallocPost m'' os' [.int .u64 n] (.ptr ob 0) m3 os3)
    (hw4 : Sem.writeVal m3 gz gzwOffOut (CTy.int IntKind.u8).ptr (.ptr ob 0) = some m4)
    {m1 m2 m5 : Mem} (hm1 : MemMutRange m4 m1 gz 200 208) (hm2 : MemMutRange m1 m2 gz 208 216)
    (hm5 : MemMutRange m2 m5 gz 216 224)
    {vb : BlockId} {hle : m5.nextBlock ≤ vb} {base : UInt64} {rest : List Val} {r : BitVec 32} {m6 : Mem} {os6 : OSState}
    (hpo : DeflateInit2PostW prog gEnv m0 os0 (gzwVerMem m5 vb hle base) os3 (.ptr gz 136 :: rest) (.int .i32 r) m6 os6)
    (hr : r.toInt ≠ 0) {ib : BlockId}
    (hib : readField? prog.tags m6 (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    {kret : Val → Mem → OSState → Prop}
    (hkret : ∀ rv mf osf, FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gz 0] rv mf osf → kret rv mf osf) :
    (∃ bo, m6.blocks ob = some bo ∧ bo.kind = .heap) ∧
      ∀ rv m7 os7, C99.Proof.VCGen.FreePost m6 os6 [.ptr ob 0] rv m7 os7 →
        (∃ bi, m7.blocks ib = some bi ∧ bi.kind = .heap) ∧ m7.blocks gz = m6.blocks gz ∧
        ∀ rv' m8 os8, C99.Proof.VCGen.FreePost m7 os7 [.ptr ib 0] rv' m8 os8 →
          ∀ (sb : BlockId) (hle' : m8.nextBlock ≤ sb) (base' : UInt64),
            GzErrorCorePre prog gEnv m0 os0 (gzwOomMem m8 sb hle' base') os8
              [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
            ∀ rv2 mf osf, GzErrorCorePost prog gEnv m0 os0 (gzwOomMem m8 sb hle' base') os8
              [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv2 mf osf →
              kret (.int .i32 (BitVec.ofInt 32 (-1))) mf osf := by
  obtain ⟨gw0, n0, bid, m', hgz0, hp, hpo0, _, hw0⟩ := hok
  obtain ⟨gw, hargs, hstep, hsize0⟩ := hp
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  subst hg
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, _⟩ := hstep
  obtain ⟨hos, hlei, hres⟩ := hpo0
  subst os'
  rcases hres with ⟨hnull, _⟩ | ⟨_, bid', blk, _, hrv, _, hge, hlt2, hnone, hsome, _, _, hbp, hbk, _, hoth⟩
  · cases hnull
  injection hrv with hrv1 _; subst hrv1
  obtain ⟨hos3, hle3, hres3⟩ := hpo3
  subst os3
  rcases hres3 with ⟨hnull, _⟩ | ⟨_, ob', blko, _, hrvo, _, hgeo, hlto, hnoneo, hsomeo, _, _, hbpo, hbko, _, hotho⟩
  · cases hnull
  injection hrvo with hrvo1 _; subst hrvo1
  obtain ⟨gzBlk, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := hinv.2.1
  have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hgz_ne : gw.gzBid ≠ bid := fun e => by rw [e, hnone] at hgzb; cases hgzb
  have hne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  have hgz' : m'.blocks gw.gzBid = some gzBlk := (hoth _ hgz_ne).trans hgzb
  obtain ⟨_, _, _, hpath⟩ := hinv.2.2.1
  have hsat' := gzState_to_structAt_empty h ⟨gzBlk, hgz', hgzk, hgzp, hgzsz, hgzal⟩
    (by rw [readField?_congr_block prog.tags (hoth _ hgz_ne)]; exact hpath)
  obtain ⟨m5', hw5, hsat5, hmutA⟩ := hsat'.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) bid 0)
  have hm5' : m5' = m'' := Option.some.inj (hw5.symm.trans hw0)
  subst m5'
  obtain ⟨gzB5, hgz5, _, _⟩ := hmutA.2.2 gzBlk hgz'
  have hgzob : gw.gzBid ≠ ob := fun e => by rw [← e, hgz5] at hnoneo; cases hnoneo
  have hbid'' : m''.blocks bid = some blk := (hmutA.2.1 bid hgz_ne.symm).trans hsome
  have hbidob : bid ≠ ob := fun e => by rw [e, hnoneo] at hbid''; cases hbid''
  have hsat3 := hsat5.of_blocks_eq (hotho _ hgzob)
  obtain ⟨m6', hw6, _, hmutB⟩ := hsat3.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) ob 0)
  have hm6' : m6' = m4 := Option.some.inj (hw6.symm.trans hw4)
  subst m6'
  have hgz3 : m3.blocks gw.gzBid = some gzB5 := (hotho _ hgzob).trans hgz5
  obtain ⟨gzB4, hgz4, _, _⟩ := hmutB.2.2 gzB5 hgz3
  obtain ⟨gzB1, hgz1, _, _⟩ := hm1.2.2 gzB4 hgz4
  obtain ⟨gzB2, hgz2, _, _⟩ := hm2.2.2 gzB1 hgz1
  have hob_m : m.blocks ob = none := by
    rw [← hoth ob hbidob.symm, ← hmutA.2.1 ob hgzob.symm]; exact hnoneo
  obtain ⟨eblk0, heb0, _⟩ := hlib.2.2.errnoValid
  have hob_err : ob ≠ os.errnoBlk := fun e => by rw [e, heb0] at hob_m; cases hob_m
  have hbid_err : bid ≠ os.errnoBlk := fun e => by rw [e, heb0] at hnone; cases hnone
  have hgz3 : m3.blocks gw.gzBid = some gzB5 := (hotho _ hgzob).trans hgz5
  obtain ⟨gzB4, hgz4, _, _⟩ := hmutB.2.2 gzB5 hgz3
  obtain ⟨gzB1, hgz1, _, _⟩ := hm1.2.2 gzB4 hgz4
  obtain ⟨gzB2, hgz2, _, _⟩ := hm2.2.2 gzB1 hgz1
  obtain ⟨gzBv, hgz5v, _, _⟩ := hm5.2.2 gzB2 hgz2
  -- effects
  let LB : List (BlockId × Nat × Nat) := [(gw.gzBid, 56, 64), (gw.gzBid, 200, 208), (gw.gzBid, 208, 216),
    (gw.gzBid, 216, 224)]
  have e1 : OSLocalEffect m m'' os os [(gw.gzBid, 48, 56)] (fun _ => False) (fun b => b = bid) (fun _ => False) :=
    ((OSLocalEffect.of_malloc_ok (os := os) hlei hge hlt2 hnone hsome hbp hbk hoth).mono
      (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h))
      (fun _ h => h) (fun _ h => h) (mr2 := [(gw.gzBid, 48, 56)])).step_range_mem hmutA (by simp [hgz']) (.head _)
        (Nat.le_refl _) (Nat.le_refl _)
  have hro := allocAt_strLit_roExt hle base "1.4.0.1-motley" (by decide)
  have eB5 : OSLocalEffect m'' (gzwVerMem m5 vb hle base) os os LB (fun _ => False) (fun b => b = ob)
      (fun _ => False) :=
    (((((OSLocalEffect.refl_mr m'' os LB).trans_clean
      (OSLocalEffect.of_malloc_ok (os := os) hle3 hgeo hlto hnoneo hsomeo hbpo hbko hotho)
      (fun _ _ h => h.elim) (fun x h => h.elim False.elim id)).step_range_mem hmutB (by simp [hgz3]) (.head _)
        (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hm1 (by simp [hgz4]) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hm2 (by simp [hgz1]) (.tail _ (.tail _ (.head _))) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
      hm5 (by simp [hgz2]) (.tail _ (.tail _ (.tail _ (.head _)))) (Nat.le_refl _) (Nat.le_refl _)
      |>.step_roExt_same hro
  have hgzv : (gzwVerMem m5 vb hle base).blocks gw.gzBid = some gzBv := (hro.2.1 _ (mem_lt_nextBlock hgz5v)).trans hgz5v
  -- the failed call
  have hpo0 := hpo
  obtain ⟨⟨hos6, _, strm', lv, me, wb, ml, st, ss, vp, r', hargs', hret', _, hcase⟩, strmPtr, mr, mb, al, hhead,
    hLE, htouch, _⟩ := hpo.1.1
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  have hos6' := hos6.symm
  subst hos6'
  have hs' : strm' = .ptr gw.gzBid 136 := by
    simp only [List.cons.injEq] at hargs'; exact hargs'.1.symm
  have hr' : r' = r := by cases hret'; rfl
  subst hr'
  rcases hcase with ⟨h0, _⟩ | ⟨_, hpor, _, hnhl⟩
  · exact absurd h0 hr
  have eD := gzw_osLE_deflInit2_fail hLE (fun b hb => by
    have := htouch b hb; simp only [PtrBlock, Option.some.injEq] at this; exact this.symm) (hpor _ _ hs') hnhl
  have hpres6 : ∀ b, ((gzwVerMem m5 vb hle base).blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os.errnoBlk →
      m6.blocks b = (gzwVerMem m5 vb hle base).blocks b := fun b hs hng hne =>
    eD.2.2.2.2.1 b hs (fun ⟨r0, hr0, hrb⟩ => by simp only [List.mem_singleton] at hr0; subst hr0; exact hng hrb.symm)
      id id hne (fun _ => rfl)
  have hblk5 : ∀ b, b ≠ gw.gzBid → m5.blocks b = m3.blocks b := fun b hb =>
    (hm5.2.1 b hb).trans ((hm2.2.1 b hb).trans ((hm1.2.1 b hb).trans (hmutB.2.1 b hb)))
  have hob6 : m6.blocks ob = some blko := by
    have h5 : m5.blocks ob = some blko := (hblk5 ob hgzob.symm).trans hsomeo
    have hv : (gzwVerMem m5 vb hle base).blocks ob = some blko := (hro.2.1 _ (mem_lt_nextBlock h5)).trans h5
    rw [hpres6 ob (by simp [hv]) hgzob.symm hob_err, hv]
  have hbid6 : m6.blocks bid = some blk := by
    have h5 : m5.blocks bid = some blk := (hblk5 bid hgz_ne.symm).trans ((hotho bid hbidob).trans hbid'')
    have hv : (gzwVerMem m5 vb hle base).blocks bid = some blk := (hro.2.1 _ (mem_lt_nextBlock h5)).trans h5
    rw [hpres6 bid (by simp [hv]) hgz_ne.symm hbid_err, hv]
  -- `state->in` and `avail_in` at `m6`
  have eB6 := osLE_drop_mb ((eB5.trans eD).mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h))
    (fun b hb => by rcases hb with h | h | ⟨h, _⟩ <;> first | exact h.elim | exact h)
  have hin6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr bid 0) := by
    rw [readField?_gz_of_osLocalEffect h eB6 hgz5 hne_err (fun hf => by rcases hf with h | ⟨h, _⟩ <;> exact h.elim)
      (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (fun r0 hr0 _ => by
        simp only [LB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr0
        rcases hr0 with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))]
    exact structAt_readField?_eq_i hsat5 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
  rw [hin6] at hib
  injection hib with hib1; injection hib1 with hib2; subst hib2
  -- `avail_in` at `m6`
  have hinv0 := hinv
  rcases hinv0 with ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, _, hsz0, _, _⟩
  rw [hsize0] at f3; cases f3
  obtain ⟨_, _, _, _, _, hav0, _, _⟩ := hsz0 rfl
  have hav'' : readNatField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField? at hav0 ⊢
    rw [readField?_strm_of_osLocalEffect h e1 hgzb hne_err id (fun _ => rfl)
      (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
      (fun r0 hr0 _ => by simp only [List.mem_singleton] at hr0; subst hr0; (dsimp only; omega))]
    exact hav0
  have havv : readNatField? prog.tags (gzwVerMem m5 vb hle base) (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField? at hav'' ⊢
    rw [readField?_strm_of_osLocalEffect h eB5 hgz5 hne_err id (fun _ => rfl)
      (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
      (fun r0 hr0 _ => by
        simp only [LB, List.mem_cons, List.not_mem_nil, or_false] at hr0
        rcases hr0 with rfl | rfl | rfl | rfl <;> (dsimp only; omega))]
    exact hav''
  have hav6 : readNatField? prog.tags m6 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    rw [(DeflateInit2PostW.fail_fields hpo0 hr).1]; exact havv
  refine ⟨⟨blko, hob6, hbko⟩, fun rv m7 os7 hpo7 => ?_⟩
  obtain ⟨_, hos7, hle7, _, hfr7⟩ := hpo7
  have hos7' := hos7.symm
  subst hos7'
  obtain ⟨hnone7, hoth7⟩ := hfr7 ob rfl
  have hbid7 : m7.blocks bid = some blk := (hoth7 bid hbidob).trans hbid6
  refine ⟨⟨blk, hbid7, hbk⟩, hoth7 _ hgzob, fun rv' m8 os8 hpo8 sb hle' base' => ?_⟩
  obtain ⟨_, hos8, hle8, _, hfr8⟩ := hpo8
  have hos8' := hos8.symm
  subst hos8'
  obtain ⟨hnone8, hoth8⟩ := hfr8 bid rfl
  have hF1 := OSLocalEffect.of_free_heap (os := os) hle7 hob6 hbko hnone7 hoth7
  have hF2 := OSLocalEffect.of_free_heap (os := os) hle8 hbid7 hbk hnone8 hoth8
  let L : List (BlockId × Nat × Nat) := [(gw.gzBid, 48, 56), (gw.gzBid, 56, 64), (gw.gzBid, 200, 208),
    (gw.gzBid, 208, 216), (gw.gzBid, 216, 224), (gw.gzBid, 136, 248)]
  have hall := ((e1.trans eB6).trans hF1).trans hF2
  have heffA := (hall.mono (mr2 := L) (mb2 := fun b => (m.blocks b).isNone = true) (a2 := fun _ => False)
    (fun b i hi => by
      obtain ⟨r0, hr0, hrb⟩ := hi
      simp only [LB, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr0
      refine ⟨r0, ?_, hrb⟩
      rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L])
    (fun b hb => by
      obtain ⟨r0, hr0, hrb⟩ := hb
      simp only [LB, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr0
      refine ⟨r0, ?_, hrb⟩
      rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L])
    (fun b hb => by
      rcases hb with ((h | h | ⟨h, _⟩) | h | ⟨h, _⟩) | h | ⟨h, _⟩ <;> first | exact h.elim | exact h)
    (fun b hb => by
      rcases hb with ⟨⟨⟨h1, _⟩ | ⟨h1, _⟩ | h1, h2⟩ | h2, h3⟩ | h3
      · exact h3 h1
      · exact h2 h1
      · exact h1.elim
      · exact h2.elim
      · exact h3.elim))
  have heff0 := osLE_drop_mb (heffA.congr_freed (f2 := fun _ => False) (fun b => ⟨fun hf => (by
      rcases hf with ((h | ⟨(h | ⟨h, _⟩), _⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · subst h1; rw [hob_m] at h2; cases h2
      · subst h1; rw [hnone] at h2; cases h2), False.elim⟩)) (fun b hb => hb)
  have hL0 : ∀ r0 ∈ L, r0.1 = gw.gzBid ∧ ((48 ≤ r0.2.1 ∧ r0.2.2 ≤ 64) ∨ 136 ≤ r0.2.1) := by
    intro r0 hr0
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr0
    rcases hr0 with h0 | h0 | h0 | h0 | h0 | h0 <;> (subst h0; exact ⟨rfl, by dsimp only; omega⟩)
  have hav8 : readNatField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    rw [readNatField?_congr_block prog.tags (hoth8 _ hgz_ne), readNatField?_congr_block prog.tags (hoth7 _ hgzob)]
    exact hav6
  obtain ⟨HP, HQ⟩ := gzInitErrRet2 h hlib hinv hmode hfresh hstr hsize0 heff0 hL0 hav8 sb hle' base'
  exact ⟨HP, fun rv2 mf osf hpo2 => hkret _ mf osf (HQ rv2 mf osf hpo2)⟩

end Zlib.Proof
