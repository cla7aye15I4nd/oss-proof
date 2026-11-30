import Zlib.Proof.Deflate.Main.DonePre

/-!
# `deflate()` — `FlushPendingPre` in the `block_done` branch (`Zlib.Proof.DeflateMainDoneFP`)

The stream facts `flush_pending` needs (typed stream cell, `total_out`, the output window, disjointness),
carried from the dispatch entry (`dmt_ctx` at `mm`) through the block step (`DMStepIn mm m2`, `dm_stepIn_ctx`)
and through state-local steps (`DMLocal`, `dm_local_ctx`), and assembled into `FlushPendingPre`
(`dm_fpPre_of_ctx`).
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

/-- The stream facts for `flush_pending` at a memory `mA`. -/
def DMFpCtx (prog : Prog) (mA : Mem) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) : Prop :=
  TypedCell prog.tags mA (.ptr sb soff) (.structTy "z_stream_s") ∧
  StreamAccumulatorsInit prog.tags mA (.ptr sb soff) ∧
  (∀ nO aO, readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO →
    readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
    DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) ∧ (aO = 0 ∨ Writable mA nO aO)) ∧
  ∃ nO aO, readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
    readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO

theorem dm_stepIn_ctx {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m2 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (C : DMFpCtx prog mm sb soff dw) (S : DMStepIn prog gEnv m0 os0 mm m2 os sb soff dw) :
    DMFpCtx prog m2 sb soff dw := by
  obtain ⟨Ctc, Csai, Cout, _⟩ := C
  obtain ⟨_, _, hacc, _, _, _, _, _, nO, nO', aO, aO', s_no, s_ao, t_no, t_ao, haO, hnoEq, hnoLt, hpor, _, heff,
    _⟩ := S
  refine ⟨typedCell_of_meta_dr hpor.1 Ctc, hacc Csai, fun nO2 aO2 h1 h2 => ?_, nO', aO', t_no, t_ao⟩
  rw [t_no] at h1; rw [t_ao] at h2
  injection h1 with h1; injection h2 with h2; subst h1 h2
  obtain ⟨hdj, hw⟩ := Cout nO aO s_no s_ao
  by_cases hq : aO' = aO
  · rw [hnoEq hq]
    refine ⟨hdj, ?_⟩
    rcases hw with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hop, hoin⟩
    · left; omega
    · right
      subst hnOeq
      have hobS : ob ≠ sb := fun e => hdj ob rfl (Or.inr e)
      have hobO : ob ∉ dw.ownedList := fun h => hdj ob rfl (Or.inl h)
      have hm : m2.blocks ob = mm.blocks ob := heff.2.2.1 ob (by simp [hob]) (touchesBlock_nil _) (by
        rintro (h | h | ⟨h, _⟩)
        · exact hobS h
        · exact hobO h
        · omega) id
      rw [hq]
      exact ⟨ob, ooff, oblk, rfl, hm.trans hob, hop, hoin⟩
  · obtain ⟨ob', ooff', g1, g2, _, _, g5⟩ := hnoLt (by omega)
    subst g1
    rw [g2]
    refine ⟨fun b hb => ?_, g5.imp id (fun hw => by rw [g2] at hw; exact hw)⟩
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    exact hdj _ rfl

theorem dm_local_ctx {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} (hsbo : sb ∉ dw.ownedList)
    (C : DMFpCtx prog mA sb soff dw) (hl : DMLocal prog gEnv m0 os0 mA mB os sb soff dw) :
    DMFpCtx prog mB sb soff dw := by
  obtain ⟨Ctc, Csai, Cout, nO0, aO0, hno0, hao0⟩ := C
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨b0, o0, blk0, hp0, hb0, _⟩ := id Ctc
  cases hp0
  have hS : mB.blocks sb = mA.blocks sb :=
    dmt_local_blk hl (by simp [hb0]) (fun e => hsbo (e ▸ hstO)) (fun e => hsbo (e ▸ hpbO))
  have rN : ∀ fld, readNatField? prog.tags mB (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hS
  have rF : ∀ fld, readField? prog.tags mB (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hS
  refine ⟨?_, ?_, fun nO aO h1 h2 => ?_, nO0, aO0, (rF _).trans hno0, (rN _).trans hao0⟩
  · rcases Ctc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; cases hp; exact ⟨_, _, blk, rfl, hS.trans hb, h1, h2, h3⟩
  · obtain ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩ := Csai
    exact ⟨⟨ti, (rN _).trans hti⟩, ⟨to_, (rN _).trans hto⟩, ⟨ad, (rN _).trans had⟩,
      ⟨dt, by unfold readIntField? at hdt ⊢; rw [rF]; exact hdt⟩⟩
  · rw [rF] at h1; rw [rN] at h2
    obtain ⟨hdj, hw⟩ := Cout nO aO h1 h2
    refine ⟨hdj, hw.imp id fun hw' => ?_⟩
    rcases hw' with ⟨ob, ooff, oblk, rfl, hob, hop, hoin⟩
    have hm : mB.blocks ob = mA.blocks ob := dmt_local_blk hl (by simp [hob])
      (fun e => hdj ob rfl (Or.inl (e ▸ hstO))) (fun e => hdj ob rfl (Or.inl (e ▸ hpbO)))
    exact ⟨ob, ooff, oblk, rfl, hm.trans hob, hop, hoin⟩

theorem dm_fpPre_of_ctx {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} (hsbo : sb ∉ dw.ownedList)
    (hlib : LibGlobalsOk prog gEnv m0 os0 mA os) (hinv : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (C : DMFpCtx prog mA sb soff dw)
    (hsn : ∀ bv, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      8 ≤ bv → readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) :
    FlushPendingPre prog gEnv m0 os0 mA os [.ptr sb soff] := by
  obtain ⟨Ctc, ⟨_, ⟨to_, hto⟩, _, _⟩, Cout, nO, aO, hno, hao⟩ := C
  refine ⟨hlib, .ptr sb soff, sb, soff, dw, nO, aO, rfl, rfl, Ctc, hinv, ⟨to_, hto⟩, hsbo, hno, hao, ?_, hsn⟩
  obtain ⟨hdj, hw⟩ := Cout nO aO hno hao
  rcases hw with h0 | hw
  · exact Or.inl h0
  · exact Or.inr ⟨hw, hdj⟩


/-- `DMFpCtx` at the dispatch-block entry `mm`. -/
theorem dm_done_ctx_mm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {mm : Mem}
    (E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm) : DMFpCtx prog mm sb soff dw := by
  obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut, _, hdw, hinv, hinv3, hd, _⟩ := E
  subst hdw
  obtain ⟨_, _, Ftc, _, _, _, Fout, _, _, _⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hd.1
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd0, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, hown, _, _, _, hsbo, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  have hob3 : ∀ x, x ≠ dw0.stBid → m3.blocks x = m.blocks x := fun x hx => (hmut.2.1 x hx).trans (hmu.2 x)
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS3 := hob3 sb hsbne
  have r3 : ∀ fld, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hS3
  have r3N : ∀ fld, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hS3
  have hacc3 : StreamAccumulatorsInit prog.tags m3 (.ptr sb soff) := by
    obtain ⟨ad, had⟩ := hinv3.1.2.2.2.2.2.2.1
    exact ⟨⟨ti, (r3N _).trans hti⟩, ⟨to_, (r3N _).trans hto⟩, ⟨ad, had⟩,
      ⟨dt, by unfold readIntField? at hdt ⊢; rw [r3]; exact hdt⟩⟩
  obtain ⟨⟨⟨_, _, sp', fl', r0, hargs', _, hor⟩, _⟩, _⟩ := hd.1
  cases hargs'
  rcases hor with ⟨hbad, _⟩ | ⟨sb'', soff'', dw', nI3, nIm, nO3, nOm, aI3, aIm, aO3, aOm, wrap0, hd1, e, hinvA, _,
    hacc, _, _, _, _, _, _, _, _, _, _, s_nom, s_aom, _⟩
  · cases hbad
  cases e
  exact ⟨Ftc, hacc hacc3, Fout, nOm, aOm, s_nom, s_aom⟩


/-- The state after a block function returned `block_done` (`m2 = m1`): the step from `mm`, the stream facts,
the invariant, `sym_next = 0`, and `flush_pending`'s precondition. -/
theorem dm_done_m2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {mm m1 : Mem} {os1 : OSState} {bs : BitVec IntKind.u32.bits} {m2 : Mem}
    (E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm)
    (hco : DMDBCallOut B mm os st flush m1 os1 bs) (h2 : DMDBSt2 prog m1 m2 st bs) (h1 : bs.toNat = 1) :
    os1 = os ∧ DMStepIn prog gEnv m0 os0 mm m2 os sb soff dw ∧ DMFpCtx prog m2 sb soff dw ∧
    sb ∉ dw.ownedList ∧ LibGlobalsOk prog gEnv m0 os0 m2 os ∧ DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw ∧
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
    FlushPendingPre prog gEnv m0 os0 m2 os [.ptr sb soff] ∧
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
  have C := dm_done_ctx_mm E
  obtain ⟨hsbo, hne, hfresh, hsbp3, hwr3, hin3, hrd3, hin3', hao3⟩ := dm_db_m3 E
  have hdw : dw.stBid = st := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨⟨hpo, _, hinvm, _⟩, _⟩ := hd
  obtain ⟨hsbpm, hobw, hdO, hdI⟩ := dm_mm_facts hpo hinv3 hsbp3 hwr3 hin3'
  obtain ⟨c, hc, hpo'⟩ := hco
  have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
      m1 os1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo'; exact hpo'
    · rw [B.huff.post_eq] at hpo'; exact hpo'
    · rw [B.rle.post_eq] at hpo'; exact hpo'
    · rw [B.fast.post_eq] at hpo'; exact hpo'
    · rw [B.slow.post_eq] at hpo'; exact hpo'
  obtain ⟨hos, S, _⟩ := dm_db_step0 h hinvm hsbo hne hfresh hsbpm hobw hdO hdI hbp h2
  subst hos
  have em : m2 = m1 := by
    rcases h2 with ⟨hb, _⟩ | ⟨_, e⟩
    · omega
    · exact e
  subst em
  have hlib2 := S.1
  have hinv2 := S.2.1
  obtain ⟨hsn, hmv2⟩ : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
    obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
      hsp, hret, _, hinvA, _, _, _, _, _, _, _, _, _, _, _, _, r_mv, _, _, _, _, _, _, _, hr13, _, _⟩, _⟩ := hbp
    subst hsp hsP
    injection hargs with e1 e2
    injection e2 with e2 _
    injection e2 with _ e2
    subst e2
    injection hret with _ e3
    subst e3
    have hs1 := dm_inv_strm hinvm
    have hs2 := dm_inv_strm hinvA
    rw [← e1, hs1] at hs2
    simp only [Option.some.injEq, Val.ptr.injEq] at hs2
    obtain ⟨rfl, rfl⟩ := hs2
    have e := deflateStateInv_unique_de hinvm hinvA
    subst e
    obtain ⟨_, _, hs0, _, _, _, hmv0⟩ := hr13 (Or.inl (dm_u32_toInt h1 (by decide)))
    subst hmv0
    exact ⟨hs0, r_mv⟩
  have C2 := dm_stepIn_ctx C S
  exact ⟨rfl, S, C2, hsbo, hlib2, hinv2, hsn, dm_fpPre_of_ctx hsbo hlib2 hinv2 C2 (fun _ _ _ => hsn), hmv2⟩


/-- A state/`pending_buf`-local step from a frozen `_tr_*` post. -/
theorem dm_tr_local {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m2 m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw dw'' : DeflateWitness}
    (hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw) (hsl2 : DeflateRestSlack prog.tags m2 dw)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m' os) (hinv' : DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw)
    (hfld : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld)
    (hfp : FramePreserved m2 m' (fun b => b = dw.stBid ∨ b = dw.pbufBid))
    (hspp : StackPostPreserved m2 m' (fun _ => False))
    (hle : LocalEffect m2 m' os os [] (fun b => b = dw''.stBid ∨ b = dw''.pbufBid) (fun _ => False) (fun _ => False))
    (hbv : ∀ bv, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8) :
    DMLocal prog gEnv m0 os0 m2 m' os sb soff dw := by
  have hN : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hfld fld hf]
  have hI : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hfld fld hf]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, biValid, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13, _⟩ :=
    hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hlib, hinv', fun sn se ss bst lv bv ma pl ml st lf r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 => ?_,
    hfld "gzhead" (by decide), fun w hw hw0 => ⟨w, by rw [hI "wrap" (by decide)]; exact hw, hw0⟩, ?_, hspp⟩
  · rw [hN _ (by decide)] at r1 r2 r3 r8 r9
    rw [hI _ (by decide)] at r4 r5 r7 r10 r11
    obtain ⟨a1, a2, a3, _, a5, a6, a7, a8, a9, a10⟩ :=
      hsl2 sn se ss bst lv biValid ma pl ml st lf r1 r2 r3 r4 r5 r13 r7 r8 r9 r10 r11
    exact ⟨a1, a2, a3, hbv bv r6, a5, a6, a7, a8, a9, a10.1, a10.2.1,
      fun h66 => (hN "lookahead" (by decide)).trans (a10.2.2 h66)⟩
  · obtain ⟨hnext, hos, hpres, hmut, hfr, hall⟩ := hle
    refine ⟨hnext, hos, fun b hs _ hnm _ => hfp.1 b hs hnm, fun b blk hb htm _ => ?_, hfr, hall⟩
    by_cases hT : TouchesBlock [] b ∨ (b = dw''.stBid ∨ b = dw''.pbufBid)
    · obtain ⟨blk', hb', hme, _⟩ := hmut b blk hb hT id
      exact ⟨blk', hb', hme, fun hnm => absurd (htm.resolve_left (touchesBlock_nil _)) hnm⟩
    · refine ⟨blk, (hpres b (by simp [hb]) (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h)) id).trans hb,
        BlockMetaEq.refl blk, fun hnm => absurd (htm.resolve_left (touchesBlock_nil _)) hnm⟩

/-- `bi_valid < 8` from the rest predicate (reads from the invariant). -/
theorem dm_slack_bv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strm dw) (hsl : DeflateRestSlack tags m dw) :
    ∀ bv, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8 := by
  intro bv hbv
  obtain ⟨_, _, _, _, _, _, _, _, ⟨st0, rst, _⟩, _, _, ⟨_, _, lf0, lv0, _, _, _, _, rlf, rlv, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨bs0, ml0, _, ma0, ss0, _, _, pl0, _, _, _, _, _, _, _, _, rbs, rml, _, rma, rss, _, _, rpl, _⟩⟩,
    ⟨_, _, _, _, sn0, se0, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, rse, _⟩, _⟩ := hinv.1
  exact (hsl sn0 se0 ss0 bs0 lv0 bv ma0 pl0 ml0 st0 lf0 rsn rse rss rbs rlv hbv rma rpl rml rst rlf).2.2.2.1

theorem dm_bv_nat {tags : TypeEnv} {gEnv : Env} {m : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strm dw) (hsl : DeflateRestSlack tags m dw) :
    ∃ b, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b ∧ b < 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bvz, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rbvz, _, _, _, _, _, _, _,
    hbv0, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := dm_slack_bv hinv hsl bvz rbvz
  exact ⟨bvz.toNat, readNatField?_of_readIntField?_nonneg rbvz hbv0, by omega⟩

/-- The `internal_state` fields the `block_done` branch may change (`_tr_align` / `_tr_stored_block` /
`CLEAR_HASH` + the `lookahead == 0` reset). -/
def dmDoneW : List String := ["bi_buf", "bi_valid", "bi_used", "pending", "insert", "block_start", "strstart", "slid"]

theorem dm_notin_sub {l1 l2 : List String} (hs : ∀ x ∈ l1, x ∈ l2) {f : String} (h : f ∉ l2) : f ∉ l1 :=
  fun hm => h (hs _ hm)

theorem dm_tra_local {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m2 m' : Mem} {os os' : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw) (hsl2 : DeflateRestSlack prog.tags m2 dw)
    (hpo : FrozenTrAlignLocalPost prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m' os') :
    os' = os ∧ DMLocal prog gEnv m0 os0 m2 m' os sb soff dw ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" =
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld) ∧
    (∀ bv, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8) ∧
    (∀ p p', readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some p →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p + 1 ≤ p' ∧ p' ≤ p + 4) := by
  obtain ⟨⟨_, hos, hlib, sP, sp, dw', pd, pd', hargs, hsP, hinvA, hinvB, r_pd, r_pd', hple4, hplo, hbv, hfld, hfp, hspp,
    _⟩, dw'', hargs'', hle⟩ := hpo
  subst hos hsP
  injection hargs with e1 _
  have e1' : dw'.stBid = dw.stBid := by
    injection e1 with a; first | exact a | exact a.symm
  have hs1 := dm_inv_strm hinv2
  have hs2 := dm_inv_strm hinvA
  rw [e1', hs1] at hs2
  injection hs2 with hs2
  subst hs2
  have e := deflateStateInv_unique_de hinv2 hinvA
  subst e
  injection hargs'' with e2 _
  refine ⟨rfl, dm_tr_local hinv2 hsl2 hlib hinvB (fun fld hf => hfld fld (fun hm => hf (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h | h <;> simp [h]))) hfp hspp hle hbv, by unfold readNatField?; rw [hfld _ (by decide)],
    fun fld hf => hfld fld (dm_notin_sub (by decide) hf), hbv, fun p p' h1 h2 => ?_⟩
  rw [r_pd] at h1; rw [r_pd'] at h2
  injection h1 with h1; injection h2 with h2; subst h1 h2; exact ⟨hplo, hple4⟩

theorem dm_tsb_local {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m2 m' : Mem} {os os' : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw) (hsl2 : DeflateRestSlack prog.tags m2 dw)
    (hpo : FrozenTrStoredBlockPost prog gEnv m0 os0 m2 os (dmTsbArgs dw.stBid) .void m' os') :
    os' = os ∧ DMLocal prog gEnv m0 os0 m2 m' os sb soff dw ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" =
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "match_available" =
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld) ∧
    readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some 0 ∧
    (∀ p', readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p' → 4 ≤ p') ∧
    (∀ p b p', readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some p →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p' ≤ p + 6) := by
  obtain ⟨⟨_, hos, hlib, sP, _, sL, _, sp, dw', pdA, bvA, _, hargs, hsP, hinvA, hinvB, r_pd, r_bv, r_pd', heqP, hbv0,
    h4le, hfld, hfp, hspp, _⟩, dw'', _, hle⟩ := hpo
  have hsl0 : sL.toNat = 0 := by
    have hargs' := hargs
    simp only [dmTsbArgs, List.cons.injEq, Val.int.injEq] at hargs'
    obtain ⟨_, _, ⟨_, e⟩, _⟩ := hargs'
    subst e; decide
  subst hos hsP
  injection hargs with e1 _
  have e1' : dw'.stBid = dw.stBid := by
    injection e1 with a; first | exact a | exact a.symm
  have hs1 := dm_inv_strm hinv2
  have hs2 := dm_inv_strm hinvA
  rw [e1', hs1] at hs2
  injection hs2 with hs2
  subst hs2
  have e := deflateStateInv_unique_de hinv2 hinvA
  subst e
  refine ⟨rfl, dm_tr_local hinv2 hsl2 hlib hinvB hfld hfp hspp hle (fun bv h => ?_),
    by unfold readNatField?; rw [hfld _ (by decide)], by unfold readNatField?; rw [hfld _ (by decide)], hfld, hbv0,
    fun p' h => by rw [r_pd'] at h; injection h with h; subst h; omega,
    fun p b p' h1 h2 h3 h4 => by
      rw [r_pd] at h1; injection h1 with h1; subst h1
      rw [r_bv] at h2; injection h2 with h2; subst h2
      rw [r_pd'] at h4; injection h4 with h4; subst h4
      rw [heqP, hsl0]; omega⟩
  rw [hbv0] at h; injection h with h; omega

end Zlib.Proof.DeflateMain
