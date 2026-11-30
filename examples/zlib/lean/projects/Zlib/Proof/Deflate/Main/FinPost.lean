import Zlib.Proof.Deflate.Main.RetPost
import Zlib.Proof.Deflate.Main.ErrC

/-!
# `deflate()` segment 2c-err post (`Zlib.Proof.DeflateMainFinPost`): the corrected post of the FINISH
check's `ERR_RETURN` after the leading `flush_pending` produced output (`FrozenFlushPendingPost m3 m4`
then the `msg` write `m4 → m5`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dmFinFlushPost {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
  ∀ (m mc m3 m4 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os → MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0) →
    (∀ x, x ≠ st → m3.blocks x = m.blocks x) →
    FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os →
    ∀ m5 (vals : FieldVals) (msgv : Val),
    SymHeap1 prog.tags m4 os m5 os sb soff zStreamSchema vals ["msg"] (fun _ => False) →
    StructSchemaComplete prog.tags zStreamSchema →
    readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "msg" = some msgv →
    (∃ mb mblk, msgv = .ptr mb 0 ∧ m5.blocks mb = some mblk ∧ mblk.kind = .global ∧
      mblk.perm = .ro ∧ CString m5 msgv) →
    LibGlobalsOk prog gEnv m0 os0 m5 os →
    readIntField? prog.tags m4 (.ptr st 0) "internal_state" "status" = some 666 →
    FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-5)) m5 os ∧
    DeflateXCL0 prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 (-5)) m5 lf := by
  intro m mc m3 m4 os sb soff flush st lf dw hpre hx f1 f2 hao hmu hlibc hmut hrd hdw hinv hinv3 hpp hob hfp
    m5 vals msgv sh hcomp hmsgv hmsgok hlib5 hst666
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, _, _, _, hown, hgz, _, _,
    hsbo, hfr, _, _, hni, hai, hno, hao0, _, hwro, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw0.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS3 : m3.blocks sb = m.blocks sb := hob sb hsbne
  -- `bi_valid < 8` at `m3` (correction 10)
  have hbv8 : ∀ bv, readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bv →
      bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have heq : readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" =
        readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" "bi_valid" :=
      (dm_lf_rf h hmut hstc hne _ (by decide)).trans (readField?_congr_block _ (hmu.2 _))
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [heq, hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  -- `flush_pending` post
  obtain ⟨⟨_, _, hlib4, sp4, sb4, soff4, dw4, nO3, nO4, aO3, aO4, pend, pend', bv, bv', hargs4, hpt4, hinvA, hinv4,
    hacc4, hsf, hstf, hno3, hao3, hno4, hao4', hpd3, hpd4, hbv3, hbv4, hbvE, _, hlenA, hlenB, _, _, hlenP, hpor4, hfp4,
    hspp4, hnhl4⟩, sbF, soffF, dwF, nOF, aOF, pendF, bvF, mrF, mbF, hargsF, hinvF, hnoF, haoF, hpdF, hbvF, hleF,
    hfootF, _⟩ := hfp
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
  injection hargsF with e6 _; injection e6 with e6 e7; subst e6 e7
  have e8 := deflateStateInv_unique_de hinv3 hinvF; subst e8
  -- unify the reads
  have eN3 : nO3 = nO := by
    have := (readField?_congr_block _ hS3).symm.trans hno3; rw [hno] at this; exact (Option.some.inj this).symm
  have eA3 : aO3 = aO := by
    have := (readNatField?_congr_block _ hS3).symm.trans hao3; rw [hao0] at this; exact (Option.some.inj this).symm
  have eNF : nOF = nO := by
    have := (readField?_congr_block _ hS3).symm.trans hnoF; rw [hno] at this; exact (Option.some.inj this).symm
  have eAF : aOF = aO := by
    have := (readNatField?_congr_block _ hS3).symm.trans haoF; rw [hao0] at this; exact (Option.some.inj this).symm
  have ePF : pendF = pend := by rw [hpd3] at hpdF; exact (Option.some.inj hpdF).symm
  have eBF : bvF = bv := by rw [hbv3] at hbvF; exact (Option.some.inj hbvF).symm
  subst eN3 eA3 eNF eAF ePF eBF
  have hbvlt := hbv8 _ hbv3
  have hAO : aOF ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  obtain ⟨p0, hp0, hp0ne⟩ := hpp
  have ep : p0 = pendF := by rw [hpd3] at hp0; exact (Option.some.inj hp0).symm
  subst ep
  have h16 : ¬ bvF = 16 := by omega
  have h8 : ¬ 8 ≤ bvF := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hlenA hlenB hlenP hfootF hfp4 hspp4
  have hlenpos : 0 < min p0 aOF := by omega
  obtain ⟨ob, ooff, hnOb, hnO4, hrd4, hpor4o, hwr4⟩ := hlenP hlenpos
  have hA4lt : aO4 < aOF := by omega
  obtain ⟨st4blk, hst4, _, _⟩ := hinv4.owned_heap dw0.stBid hstO
  obtain ⟨st3blk, hst3, _, hst3p⟩ := hinv3.owned_heap dw0.stBid hstO
  -- the `msg` write `m4 → m5`
  have hle45 := sh.eff
  have hob5 : ∀ x, x ≠ sb → (m4.blocks x).isSome → m5.blocks x = m4.blocks x := fun x hx hs =>
    hle45.2.2.1 x hs (fun ⟨r, hr, h1⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact hx h1.symm)
      id id
  have hSF5 : ∀ fld, fld ≠ "msg" → readField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld :=
    fun fld hne => d7_rf_eq fun _ _ hfl => sh.readVal_unchanged hcomp hfl (by simpa using hne)
  have hSN5 : ∀ fld, fld ≠ "msg" → readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld :=
    fun fld hne => by unfold readNatField?; rw [hSF5 fld hne]
  have hSI5 : ∀ fld, fld ≠ "msg" → readIntField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld :=
    fun fld hne => by unfold readIntField?; rw [hSF5 fld hne]
  have hown5 : ∀ b ∈ dw0.ownedList, m5.blocks b = m4.blocks b := by
    intro b hbo
    obtain ⟨blk, hblk, _⟩ := hinv4.owned_heap b hbo
    exact hob5 b (fun e => hsbo (e ▸ hbo)) (by simp [hblk])
  have hT5 : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h2 => (readField?_congr_block _ (hown5 _ hstO)).trans (hstf fld h2)
  have hT5N : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h2 => by unfold readNatField?; rw [hT5 fld h2]
  have hT5I : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h2 => by unfold readIntField?; rw [hT5 fld h2]
  have hpd5 : readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "pending" = some pend' :=
    (readNatField?_congr_block _ (hown5 _ hstO)).trans hpd4
  have hT3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hsl3 : DeflateRestSlack prog.tags m3 dw0 :=
    dm_slack_lf hinv hT3 (dm_lf_new hrd f1 f2) (dm_pre_slack hpre0 hinv)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb48 : bv' < 8 := by simp only [h16, h8, ↓reduceIte] at hbvE; omega
  have hsl4 : DeflateRestSlack prog.tags m4 dw0 :=
    dm_slack_ffp hsl3 (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv4 hb48
  have hst3 : readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "status" = some 666 := by
    have := hst666; unfold readIntField? at this ⊢; rw [← hstf "status" (by decide)]; exact this
  have hinv5 : DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw0 :=
    DeflateStateInv.congr_blocks hown5 ⟨hSF5 _ (by decide), hSF5 _ (by decide), hSF5 _ (by decide),
      hSF5 _ (by decide), hSF5 _ (by decide)⟩ hinv4
  obtain ⟨wrap0, hwrap3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.1
  have hgz3 : readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "gzhead" = some hd :=
    (hT3 _ (by decide)).trans hgz
  have hni3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (readField?_congr_block _ hS3).trans hni
  have hai3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hS3).trans hai
  have hni5 : readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (hSF5 _ (by decide)).trans ((hsf "next_in" (by simp)).trans hni3)
  have hai5 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_in" = some aI := by
    have := hai3; unfold readNatField? at this ⊢; rw [hSF5 _ (by decide), hsf "avail_in" (by simp)]; exact this
  have hTup : Tuple5Lt (deflateEmitTuple prog.tags m5 dw0 aI flush.toInt)
      (deflateEmitTuple prog.tags m3 dw0 aI flush.toInt) := by
    apply dm_t5_lt4 <;> unfold deflateEmitTuple <;>
      simp only [hT5N "lookahead" (by decide), hT5N "match_available" (by decide),
        hT5I "level" (by decide), hT5N "strstart" (by decide),
        hT5I "block_start" (by decide), hT5N "sym_next" (by decide),
        hT5I "status" (by decide), hT5I "wrap" (by decide), hpd5, hp0,
        Option.getD_some] <;> omega
  have hmapS : ∀ b, (b = sb ∨ b = dw0.stBid ∨ (False ∧ b = dw0.pbufBid) ∨
      (min p0 aOF > 0 ∧ PtrBlock nOF = some b)) →
      (b = sb ∨ b ∈ dw0.ownedList ∨ (aO4 < aOF ∧ PtrBlock nOF = some b)) := by
    rintro b (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
    · exact Or.inl e
    · exact Or.inr (Or.inl (e ▸ hstO))
    · exact hf.elim
    · exact Or.inr (Or.inr ⟨hA4lt, e⟩)
  have hobsb : ob ≠ sb := by
    rcases hwro with h0 | ⟨_, hdj⟩
    · exact absurd h0 hAO
    · exact fun e => hdj ob (by rw [hnOb]; rfl) (Or.inr e)
  have hobB : ∀ blk, m4.blocks ob = some blk → m5.blocks ob = some blk :=
    fun blk hb => (hob5 ob hobsb (by simp [hb])).trans hb
  obtain ⟨blk4o, hob4⟩ : ∃ blk, m4.blocks ob = some blk := by
    obtain ⟨b', o', blk', hp', hb', _⟩ := hrd4; rw [hnOb] at hp'; injection hp' with e1 _; subst e1; exact ⟨_, hb'⟩
  have hsb3 : (m3.blocks sb).isSome := by
    obtain ⟨b', o', blk', hp', hb', _⟩ := htc; injection hp' with e1 _; subst e1; simp [hS3, hb']
  have hspp45 : StackPostPreserved m4 m5 (fun b => b = sb) :=
    LocalEffect.to_stackPostPreserved hle45 (fun b hb => by
      rcases hb with ⟨r, hr, h1⟩ | hb
      · simp only [List.mem_singleton] at hr; subst hr; exact h1.symm
      · exact hb.elim)
  have hnhl45 : NoHeapLeak m4 m5 (fun _ => False) := LocalEffect.to_noHeapLeak hle45 (fun _ h => h)
  have hhd : (Int.toNat (soff.toInt)) = soff.toInt.toNat := rfl
  have hsoff0 : 0 ≤ soff.toInt := by
    rcases htc with ⟨_, _, _, hpt, _, _, hin0, _⟩; cases hpt; exact (inBounds_iff.mp hin0).1
  have hlf3 : readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; simp
  have hX : DeflateXCL0 prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 (-5)) m5 lf := by
    refine ⟨fun sb' soff' fl r aI' aO' ha hr hf hr2 hst h1 h2 h3 => ?_,
      fun sb' soff' dw fl aI0 aI' aO aO' ha hi hg f0 f5 h1 h2 h3 h4 hlt _ => ?_,
      fun sb' soff' fl dw aO ha hi f0 f5 f4 hlf hai hpd hao hpos => ?_,
      fun sb' soff' fl r dw aO' p' ha hr hr2 hi h1 h2 h3 => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      exact absurd hst3 (hst _ hinv3)
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      rw [show aI0 = aI by rw [hai3] at h1; exact (Option.some.inj h1).symm,
        show aI' = aI by rw [hai5] at h2; exact (Option.some.inj h2).symm]
      apply dm_t5_lt4 <;> unfold deflateFlushMeasure deflateEmitTuple <;>
        simp only [hT5N "lookahead" (by decide), hT5N "match_available" (by decide),
          hT5I "level" (by decide), hT5N "strstart" (by decide),
          hT5I "block_start" (by decide), hT5N "sym_next" (by decide),
          hT5I "status" (by decide), hT5I "wrap" (by decide), hT5I "last_flush" (by decide), hpd5, hp0, hlf3,
          Option.getD_some, true_or, ↓reduceIte, Nat.add_zero] <;> omega
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      rw [hp0] at hpd; injection hpd with e; exact absurd e hp0ne
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      rw [(hSN5 _ (by decide)).trans hao4'] at h1; injection h1 with e1
      rw [hpd5] at h3; injection h3 with e2
      omega
  refine And.intro ?_ hX
  refine ⟨⟨rfl, hlib5, .ptr sb soff, flush, -5, rfl, rfl, Or.inr ⟨sb, soff, dw0, nI, nI, nOF, nO4, aI, aI, aOF, aO4,
    wrap0, hd, rfl, hinv3, hinv5, fun h0 => ?_, hwrap3, hgz3, (hT5 _ (by decide)).trans hgz3,
    fun hw => ⟨wrap0, (hT5I "wrap" (by decide)).trans hwrap3, hw⟩,
    hni3, hai3, hno3, hao3, hni5, hai5, (hSF5 _ (by decide)).trans hno4, (hSN5 _ (by decide)).trans hao4',
    Nat.le_refl _, by omega,
    fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl _), fun h0 => absurd h0 (by omega), fun _ => ?_,
    fun h0 => absurd h0 hAO, fun _ _ _ _ _ h0 => absurd h0 (by decide),
    fun _ _ _ _ => ⟨fun _ => Or.inr hTup, fun _ _ => hTup⟩,
    fun _ _ _ _ _ _ hs => absurd hst3 hs,
    fun _ _ _ => ⟨msgv, hmsgv, Or.inr hmsgok⟩,
    hpor4.trans (LocalEffect.to_preservesOutsideRange hle45 id id (fun i ⟨r, hr, h1, h2, h3⟩ => by
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h2 h3
      have := Int.toNat_of_nonneg hsoff0; rw [dm_zs] at h3; omega)), ?_, ?_, ?_⟩⟩,
    .ptr sb soff, mrF ++ [(sb, soff.toInt.toNat, soff.toInt.toNat + zStreamSchema.size)], mbF, rfl,
    dm_le_norm (hleF.trans hle45) (fun b => by simp) (fun b => by simp) (fun b => by simp),
    ⟨fun h0 => Val.noConfusion h0, fun sb2 soff2 dw2 nextOut availOut availOut' hp2 hi2 hno2 hao2 hao2' b hb => ?_⟩⟩
  · rcases hacc4 h0 with ⟨⟨a, ha⟩, ⟨b', hb'⟩, ⟨c, hc⟩, ⟨d, hd'⟩⟩
    exact ⟨⟨a, (hSN5 _ (by decide)).trans ha⟩, ⟨b', (hSN5 _ (by decide)).trans hb'⟩,
      ⟨c, (hSN5 _ (by decide)).trans hc⟩, ⟨d, (hSI5 _ (by decide)).trans hd'⟩⟩
  · have hlen' : aOF - aO4 = min p0 aOF := by omega
    have hlenI : ((aOF : Int) - (aO4 : Int)) = ((min p0 aOF : Nat) : Int) := by omega
    refine ⟨ob, ooff, hnOb, by rw [hlenI]; exact hnO4, ?_, ?_, ?_⟩
    · rw [hlen']
      rcases hrd4 with ⟨b', o', blk', hp', hb', rest⟩
      rw [hnOb] at hp'; injection hp' with e1 e2; subst e1 e2
      exact ⟨_, _, blk', by rw [hnOb], hobB _ hb', rest⟩
    · exact hpor4o.trans (PreservesOutsideRange.of_blocks_eq ((hobB _ hob4).trans hob4.symm))
    · rcases hwr4 with h0 | ⟨b', o', blk', hp', hb', rest⟩
      · exact Or.inl h0
      · rw [hnO4] at hp'; injection hp' with e1 e2; subst e1
        exact Or.inr ⟨_, _, blk', by rw [hnO4, e2], hobB _ hb', rest⟩
  · refine ⟨fun b hs hnS => ?_, fun b blk hb1 hb2 hnS => ?_⟩
    · have hbne : b ≠ sb := fun e => hnS (Or.inl e)
      have h4 := hfp4.1 b hs (fun hh => hnS (hmapS b hh))
      rw [← h4]; exact hob5 b hbne (by rw [h4]; exact hs)
    · have hbne : b ≠ sb := fun e => hnS (Or.inl e)
      cases h4 : m4.blocks b with
      | some blk4 =>
        rw [hob5 b hbne (by simp [h4]), h4] at hb2; cases hb2
        exact hfp4.2 b blk hb1 h4 (fun hh => hnS (hmapS b hh))
      | none =>
        obtain ⟨_, _, hk⟩ := hle45.2.2.2.2.2 b blk h4 hb2
        rcases hk with hk | ⟨hf, _⟩
        · exact hk
        · exact hf.elim
  · refine (StackPostPreserved.trans hspp4 hspp45).mono ?_
    rintro b ((e | ⟨_, e⟩) | e)
    · exact Or.inl e
    · exact Or.inr ⟨hA4lt, e⟩
    · exact Or.inl e
  · refine ⟨fun b blk hb hk => ?_, hsl4.congr_block (hown5 _ hstO)⟩
    rcases hnhl45 b blk hb hk with hs | hf
    · obtain ⟨blk4, hb4⟩ := Option.isSome_iff_exists.mp hs
      by_cases hbe : b = sb
      · subst hbe; exact Or.inl hsb3
      · rw [hob5 b hbe (by simp [hb4]), hb4] at hb; cases hb
        rcases hnhl4 b blk hb4 hk with hs3 | hf3
        · exact Or.inl hs3
        · exact hf3.elim
    · exact hf.elim
  · injection hp2 with e1 e2; subst e1 e2
    have e3 := deflateStateInv_unique_de hinv3 hi2; subst e3
    have eN : nextOut = nOF := by rw [hno3] at hno2; exact (Option.some.inj hno2).symm
    have eA : availOut = aOF := by rw [hao3] at hao2; exact (Option.some.inj hao2).symm
    have eA' : availOut' = aO4 := by
      rw [(hSN5 _ (by decide)).trans hao4'] at hao2'; exact (Option.some.inj hao2').symm
    subst eN eA eA'
    rcases hb with ⟨rr, hr, h1⟩ | hmb
    · rcases List.mem_append.mp hr with hr | hr
      · exact hmapS b (hfootF b (Or.inl ⟨rr, hr, h1⟩))
      · simp only [List.mem_singleton] at hr; subst hr
        exact Or.inl h1.symm
    · exact hmapS b (hfootF b (Or.inr hmb))

end Zlib.Proof
