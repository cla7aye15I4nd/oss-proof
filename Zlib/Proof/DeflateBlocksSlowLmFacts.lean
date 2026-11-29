import Zlib.Proof.DeflateBlocksSlowLmBlock
import Zlib.Proof.DeflateBlocksFastLmPre

/-!
# `deflate_slow` `longest_match` block: the field-read obligations (`Zlib.Proof.DeflateBlocksSlowLmFacts`)

Discharges B4's `dbQ5_SlowLmFacts` and `dbB4_SlowLmMidReads` by frame transport from the pre-insert
invariant through the insertion frame, the `prev_*` / `match_length` writes and the `longest_match` post.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

private theorem dbC3_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["match_length", "prev_match", "prev_length"] : List String)) ||
      ((decide (f.off + f.sz ≤ 160) || decide (168 ≤ f.off)) &&
        (decide (f.off + f.sz ≤ 184) || decide (188 ≤ f.off)))) = true := by
  decide

private theorem dbC3_untouched {fld : String}
    (hnf : fld ∉ (["match_length", "prev_match", "prev_length"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz,
      ¬ ((184 ≤ fd.off + j ∧ fd.off + j < 188) ∨ (164 ≤ fd.off + j ∧ fd.off + j < 168) ∨
        (160 ≤ fd.off + j ∧ fd.off + j < 164)) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbC3_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h | ⟨h1 | h1, h2 | h2⟩
  · exact hnf h
  all_goals omega

private theorem dbC3_i32_of_int {tags : TypeEnv} {m : Mem} {b : BlockId} {fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags internalStateSchema) (hf : internalStateSchema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hri : readIntField? tags m (.ptr b 0) "internal_state" fld = some z) :
    readField? tags m (.ptr b 0) "internal_state" fld = some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok rfl hf hfty hri
  cases hrf : readField? tags m (.ptr b 0) "internal_state" fld with
  | none => unfold readIntField? at hri; rw [hrf] at hri; cases hri
  | some v => rw [readVal_of_readField?_schema hok rfl hf hrf] at hrv; rw [hrv]

/-- The memory frame of the arms context: `m → m5` touches only `ins_h`, `prev`/`head` entries and the
three lazy fields. -/
theorem dbC3_ctx_frame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {K : ContPost} {L : Nat} {s0 : SymState} {r r' : RegEnv} {m m3 m5 : Mem} {os : OSState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look ss ml ms hv : Nat}
    (hc : dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv) :
    ∃ (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (sblk sblk5 : Block),
      stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
      m.blocks stBid = some sblk ∧ m5.blocks stBid = some sblk5 ∧ BlockMetaEq sblk sblk5 ∧
      hv < 2 ^ 32 ∧
      (∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
        readField? prog.tags m5 (.ptr stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr stBid 0) "internal_state" fld) ∧
      (∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
        (∀ j < sizeofTy prog.tags ty, ¬ ((128 ≤ off + j ∧ off + j < 132) ∨ (160 ≤ off + j ∧ off + j < 168) ∨
          (184 ≤ off + j ∧ off + j < 188))) →
        Sem.readVal prog.tags m5 stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m stBid (Int64.ofNat off) ty) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hl1, _, _, _, _, hmid, hlk, hss, _, _, hins, _, _, _, hbm35, _⟩ := hc
  obtain ⟨_, _, _, _, stBid', flush', hl1', _, hpre, _⟩ := hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hpre
  rcases hpre with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨sblk0, hsb0, _, _, _, _⟩ := hinv.1.2.1
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  -- the insertion frame `m → m3`
  have hfr : FastInsFrame m m3 dw ∧ hv < 2 ^ 32 := by
    rcases hins with ⟨_, rfl, rfl⟩ | ⟨_, oldHv, hhv, hpost⟩
    · exact ⟨⟨fun _ _ _ _ => rfl, fun s0' hs0' => ⟨s0', hs0', BlockMetaEq.refl _, fun _ _ => rfl⟩⟩, by decide⟩
    obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold,
      hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6', _, _, _, hhash, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6', _⟩ := hhash
    have epb : pb = dw.prevBid := by
      have := Option.some.inj (hpv.symm.trans r6'); injection this
    have ehb : hb = dw.headBid := by
      have := Option.some.inj (hhd.symm.trans f6'); injection this
    subst epb ehb
    have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
    have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
    refine ⟨⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩,
      by rw [hhv]; have := oldHv.isLt; omega⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨hfr, hhv32⟩ := hfr
  obtain ⟨s3, hs3, hme3, _⟩ := hfr.2 sblk0 hsb0
  obtain ⟨s5, hs5, hme5, _⟩ := hbm35.blkRel s3 hs3
  refine ⟨sb, soff, dw, sblk0, s5, rfl, hinv, hsb0, hs5, hme3.trans hme5, hhv32, fun fld hf => ?_, fun off ty hlt hd => ?_⟩
  · have hf1 : fld ∉ (["match_length", "prev_match", "prev_length"] : List String) := by
      intro hm; exact hf (List.mem_append_left ["ins_h"] hm)
    have hf2 : fld ≠ "ins_h" := by
      intro e; exact hf (by subst e; decide)
    rw [hbm35.readField?_unchanged hok hcs hs3 (dbC3_untouched hf1)]
    exact hfr.readField?_st hok hcs hsb0 (fif_field_untouched hf2)
  · rw [hbm35.readVal_nat_unchanged hs3 hlt (fun j hj hP => hd j hj (by
      rcases hP with h1 | h1 | h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)))]
    exact hfr.readVal_st hsb0 hlt (fun j hj hP => hd j hj (Or.inl hP))

theorem dbC3_lmFacts_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbQ5_SlowLmFacts prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hc
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨sb, soff, dw, sblk, s5, hst, hinv, hsb0, hs5, hme, hhv32, hrf, hrv⟩ := dbC3_ctx_frame h hc
  subst hst
  obtain ⟨hl1, _, _, _, _, hmid, hlk, hss, hml, _, _, _, _, _, _, hrd184, _, hrd160, _⟩ := hc
  obtain ⟨_, _, _, _, stB, _, hl1', _, _, _, ⟨look', hlk', hlk1⟩, _⟩ := hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  have el : look' = look := Option.some.inj (hlk'.symm.trans hlk)
  subst look'
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsS, _, _, _, r2, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, mlS, _, maS, ssS, msS, lkS, _, _, mlzS, _, _, _, _, _, _,
    _, q2, _, q4, q5, q6, q7, _, _, q10, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cml, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, strategy, _, _, _, _, _, _, _, r6, _, _⟩
  have e1 : mlS = ml := Option.some.inj (q2.symm.trans hml)
  have e2 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e3 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst mlS ssS lkS
  obtain ⟨hss32, r_ss⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q5
  obtain ⟨hws32, r_ws⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl r2
  obtain ⟨_, r_mlz⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q10
  obtain ⟨hlk32, _⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q7
  have hplN := readNatField?_of_readVal_u32_bl hok (fld := "prev_length")
    (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd184 (by omega)
  obtain ⟨_, r_pl⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hplN
  have hrd160' : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 2)) := by rw [hrd160]; rfl
  have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd160' (by decide)
  obtain ⟨_, r_ml⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
  have r_stg := dbC3_i32_of_int hok (fd := ⟨"strategy", 200, .int .i32, 4, 4⟩) (by deflate_schema_field_tac) rfl r6
  have r_ma := dbC3_i32_of_int hok (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) (by deflate_schema_field_tac) rfl q4
  have hu32 : ∀ j < sizeofTy prog.tags (.int .u32), j < 4 := fun j hj => by
    rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; exact hj
  obtain ⟨sblkS, hsbS, _, hrwS, hszS, _⟩ := hinv.1.2.1
  rw [hsb0, Option.some.injEq] at hsbS; subst hsbS
  have hba0 : sblk.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have rd176 : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 176) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 msS)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q6
    simpa [Sem.readVal, CTy.unqual] using h1
  have rd172 : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    simpa [Sem.readVal, CTy.unqual] using h1
  have rd180 : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q7
    simpa [Sem.readVal, CTy.unqual] using h1
  refine ⟨wsS, mlzS, BitVec.ofInt IntKind.i32.bits strategy,
    (hrf _ (by decide)).trans r_ss, (hrf _ (by decide)).trans r_ws, (hrf _ (by decide)).trans r_mlz,
    r_pl, (hrf _ (by decide)).trans r_stg, hss32, hws32, hhv32, BitVec.ofInt IntKind.i32.bits maS,
    (BlkMut.refl m5 _).mono (fun _ h => h.elim), hrd160',
    ⟨msS, (hrv 176 _ (by omega) (fun j hj hP => by have := hu32 j hj; omega)).trans rd176⟩,
    fun h3 => absurd h3 (by decide), by decide, cml, r_ml, r_pl, (hrf _ (by decide)).trans r_ma,
    ⟨s5, hs5, hme.2.2.1.trans hrwS, by rw [hme.1]; exact hszS, by rw [hme.2.2.2.2]; exact hba0⟩,
    (hrv 172 _ (by omega) (fun j hj hP => by have := hu32 j hj; omega)).trans rd172,
    (hrv 180 _ (by omega) (fun j hj hP => by have := hu32 j hj; omega)).trans rd180,
    hlk1, hlk32⟩

theorem dbC3_midReads_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbB4_SlowLmMidReads prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hc v m4 m5' hpost hbm hrd
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨sb, soff, dw, sblk, s5, hst, hinv, hsb0, hs5, hme, hhv32, hrf, hrv⟩ := dbC3_ctx_frame h hc
  subst hst
  obtain ⟨_, _, _, _, _, _, _, hss, _⟩ := hc
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, strategy, _, _, _, _, _, _, _, r6, _, _⟩
  obtain ⟨_, r_ss⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hss
  have r_stg := dbC3_i32_of_int hok (fd := ⟨"strategy", 200, .int .i32, 4, 4⟩) (by deflate_schema_field_tac) rfl r6
  obtain ⟨⟨_, _, sPtr, curMatch, strmPtr, dw', wsize, strstart, lookahead, prevLen, ms', rr, hargs, hsp, _, _, hmi',
    _, _, _, _, _, hms', _, _, _, hoth, _⟩, _⟩ := hpost
  have esp : sPtr = .ptr dw.stBid 0 := by
    simp only [List.cons.injEq] at hargs; exact hargs.1.symm
  subst esp
  obtain ⟨s4, hs4, _⟩ := hmi'.1.2.1
  have est : dw'.stBid = dw.stBid := by injection hsp with e; exact e.symm
  rw [est] at hs4
  have h4 : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length"] : List String) →
      readField? prog.tags m5' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    hbm.readField?_unchanged hok hcs hs4 (fun fd hmem hname j hj hP =>
      dbC3_untouched hf fd hmem hname j hj (Or.inr (Or.inr hP)))
  obtain ⟨_, r_ms⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hms'
  refine ⟨ms', BitVec.ofInt IntKind.i32.bits strategy, ?_, ?_, (h4 _ (by decide)).trans r_ms⟩
  · rw [h4 _ (by decide), hoth _ (by decide), hrf _ (by decide)]; exact r_stg
  · rw [h4 _ (by decide), hoth _ (by decide), hrf _ (by decide)]; exact r_ss

/-- `deflate_slow` with the `longest_match` block's field-read obligations discharged. -/
noncomputable def dbC3_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hP : dbQ5_SlowLmPreObl prog gEnv m0 os0) (hQ : dbQ5_SlowLmPostObl prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hShort : dbP6_SlowElseShortVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hM : SlowElseMemObl prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbB4_deflateSlowSpec h userExt hHdrSmall insInv insMeas hH hfw (dbC3_lmFacts_holds h) hP hQ
    (dbC3_midReads_holds h) hPrev hMa hShort hM hB

end Zlib.Proof
