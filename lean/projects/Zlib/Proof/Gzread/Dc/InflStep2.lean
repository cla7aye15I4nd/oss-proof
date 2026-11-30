import Zlib.Proof.Gzread.Dc.InflStep

/-! # `gz_decomp` (2): `GzReadStepPre` for the new witness after `inflate` (`Zlib.Proof.GzreadDcInflStep2`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- The new witness after `inflate` and its window facts. -/
def GzdNewWit (m1 : Mem) (m0 : Mem) (os0 : OSState) (gw1 : GzWitness) (iw iw' : InflateWitness) : Prop :=
  gw1.stream? = some (.inl iw) ∧ iw'.stBid = iw.stBid ∧
  (iw'.win? = iw.win? ∨ (iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧ (m1.blocks wb).isNone = true ∧
    (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk))

theorem gzd_stepPre_after_inflate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {sz : Nat} {ob : BlockId} {o : Int64} {r : BitVec 32}
    {m' : Mem} {os' : OSState}
    (hstep : GzReadStepPre prog gEnv m0 os0 m1 os1 gw1)
    (hsz : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hX0 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0)
    (hno : readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob o))
    (hdj : ¬ (ob = gw1.gzBid ∨ ob = gw1.pathBid ∨ gw1.msg? = some ob ∨ ob = os1.errnoBlk ∨
      os1.strerrorBlk = some ob ∨ gw1.in? = some ob ∨ ob ∈ GzWitness.streamOwnedList gw1.stream?))
    (hL : GzrInflatePostL prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 136, .int .i32 (BitVec.ofInt 32 0)]
      (.int .i32 r) m' os') :
    os' = os1 ∧ ∃ iw iw', GzdNewWit m1 m0 os0 gw1 iw iw' ∧
      InflateStateInv prog.tags gEnv m' (.ptr gw1.gzBid 136) iw' ∧
      (∀ fld, fld ≠ "strm" →
        readField? prog.tags m' (.ptr gw1.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" fld) ∧
      (∀ fld, readField? prog.tags m' (.ptr gw1.gzBid 0) "gzFile_s" fld =
        readField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" fld) ∧
      GzReadStepPre prog gEnv m0 os0 m' os1 { gw1 with stream? := some (.inl iw') } := by
  have hL0 := hL
  obtain ⟨⟨⟨hpost, _⟩, _⟩, _⟩ := hL
  obtain ⟨hos, hlib', sP, fl, r', hargs, _, hcase⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨hsP, _⟩ := hargs
  subst hsP
  rcases hcase with ⟨hnull, _⟩ | ⟨sb, soff, iwA, iw', nI, nI', nO, nO', aI, aI', aO, aO', hsp, hisiA, hisi', _, _,
    hacc, hhead', hstid, hwin, hni, hai, hno0, hao0, hni', hai', hno', hao', hle_in, hle_out, hin_eq, hin_lt, _, hout_lt,
    _, _, _, hmsgC, hporz, hfp, _, _⟩
  · cases hnull
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨rfl, rfl⟩ := hsp
  refine ⟨hos, ?_⟩
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, hms⟩ := hstep
  have hinv0 := hinv
  rcases hinv with ⟨hnd, hgzb, ⟨_, _, _, hpath_f⟩, _, mode, _, size, want, _, _, _, _, _, _, _, _, _,
    r1, _, r3, r4, _, _, _, _, _, _, _, _, _, _, _, c3, c4, c5, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, hin, hout, hstr, hinb, _, _, hinsz, _, _, houtb, _, _, _, _, _, hiw,
    hacc0, hhead0, hsmsg, hnext, _⟩ := c14 ⟨hpos, rfl⟩
  have e_iw : iwA = iw := InflateStateInv.gzr_witness_unique hisiA hiw
  subst e_iw
  have hown : ∀ b ∈ gw1.ownedList, ∃ blk, m1.blocks b = some blk := fun b hb =>
    let ⟨blk, h1, _⟩ := hinv0.owned_heap b hb; ⟨blk, h1⟩
  have hgzown : gw1.gzBid ∈ gw1.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨gzb, hgzb', _⟩ := hgzb
  have hne_err : gw1.gzBid ≠ os1.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgzown).2
  -- the window
  have hwin' : iw'.win? = iwA.win? ∨ (iwA.win? = none ∧ ∃ wb, iw'.win? = some wb ∧ (m1.blocks wb).isNone = true ∧
      (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk) := by
    rcases hwin with hw | ⟨_, hw0, wb, hw1, hwn, _, hw0n, hwe, _⟩
    · exact Or.inl hw
    · exact Or.inr ⟨hw0, wb, hw1, hwn, hw0n, hwe⟩
  have hwinG : iw'.win? = iwA.win? ∨ (iwA.win? = none ∧ ∃ wb, iw'.win? = some wb ∧ wb ∉ gw1.ownedList) := by
    rcases hwin' with hw | ⟨hw0, wb, hw1, hwn, _, _⟩
    · exact Or.inl hw
    · refine Or.inr ⟨hw0, wb, hw1, fun hm => ?_⟩
      obtain ⟨blk, hb⟩ := hown wb hm; rw [hb] at hwn; cases hwn
  refine ⟨iwA, iw', ⟨hstr, hstid, hwin'⟩, hisi', ?_⟩
  have hsub := gzL_stream_mem_owned hstr
  have hnO : nO = .ptr ob o := by rw [hno] at hno0; cases hno0; rfl
  subst hnO
  have hkeepG : ∀ b, (m1.blocks b).isSome = true → b ≠ gw1.gzBid → b ∉ iwA.ownedList → ¬ (aO' < aO ∧ b = ob) →
      m'.blocks b = m1.blocks b := by
    intro b hs hgz hiw hob
    refine hfp.1 b hs ?_
    rintro (h | h | ⟨hlt, h⟩ | ⟨hh, hhd, hib⟩)
    · exact hgz h
    · simp only [InflateWitness.ownedList, List.mem_cons, Option.mem_toList] at h
      rcases h with h | h
      · exact hiw (by simp [InflateWitness.ownedList, h, hstid])
      · rcases hwin' with hw | ⟨_, wb, hw1, hwn, _⟩
        · exact hiw (by simp [InflateWitness.ownedList, ← hw, h])
        · rw [hw1] at h; cases h; rw [Option.isNone_iff_eq_none] at hwn; rw [hwn] at hs; cases hs
    · simp only [PtrBlock, Option.some.injEq] at h
      exact hob ⟨hlt, h.symm⟩
    · rw [hhead0] at hhd; cases hhd; exact IfHeadBlk.not_null hib
  have hkeep : ∀ b, b ∈ gw1.ownedList → b ≠ gw1.gzBid → b ∉ iwA.ownedList → gw1.out? ≠ some b →
      (m1.blocks b).isSome = true → m'.blocks b = m1.blocks b := by
    intro b hb hgz hiw hno' hs
    refine hkeepG b hs hgz hiw fun ⟨_, he⟩ => ?_
    subst he
    exact gzd_not_owned hdj hno' hb
  have hout4 : ∀ ob' blk, gw1.out? = some ob' → m1.blocks ob' = some blk → ∃ blk', m'.blocks ob' = some blk' ∧
      blk'.kind = blk.kind ∧ blk'.perm = blk.perm ∧ blk'.size = blk.size ∧ blk'.align = blk.align := by
    intro ob' blk ho hb
    have hgzne : ob' ≠ gw1.gzBid := (gw_owned_other_ne hnd (b := ob') (by simp [ho])).2.1
    have hiwne : ob' ∉ iwA.ownedList := gzr_notin_stream hnd hstr (by simp [ho])
    by_cases hc : aO' < aO ∧ ob' = ob
    · obtain ⟨hlt, rfl⟩ := hc
      obtain ⟨ob2, ooff2, hp1, _, _, hpor, _⟩ := hout_lt hlt
      cases hp1
      obtain ⟨blk', h1, s1, a1, p1, k1, _⟩ := hpor.1 blk hb
      exact ⟨blk', h1, k1, p1, s1, a1⟩
    · exact ⟨blk, (hkeepG ob' (by rw [hb]; rfl) hgzne hiwne hc).trans hb, rfl, rfl, rfl, rfl⟩
  have hgzm : ∀ blk, m1.blocks gw1.gzBid = some blk → ∃ blk', m'.blocks gw1.gzBid = some blk' ∧ BlockMetaEq blk blk' :=
    fun blk hb => hporz.1 blk hb
  have hGS : ∀ fld, fld ≠ "strm" →
      readField? prog.tags m' (.ptr gw1.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" fld :=
    fun fld hf => gzd_gzState_m1 h hporz hgzb' hne_err hf
  have hGF : ∀ fld, readField? prog.tags m' (.ptr gw1.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" fld :=
    fun fld => gzd_gzFile_m1 h hporz hgzb' hne_err fld
  have hAIle : readNatField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some 0 →
      readNatField? prog.tags m' (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    intro h0; rw [hai] at h0; cases h0
    have : aI' = 0 := by omega
    rw [← this]; exact hai'
  have hwant : want < 2 ^ 31 := c4
  have hsw : sz ≤ want := by rcases c5 with h0 | h0 <;> omega
  have hNIC : ∀ inB inBk, gw1.in? = some inB → m1.blocks inB = some inBk →
      ∃ nextIn availIn, readField? prog.tags m' (.ptr gw1.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m' (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ sz, nextIn = .ptr inB (Int64.ofNat o))) ∨
         (∃ o : Nat, nextIn = .ptr inB (Int64.ofNat o) ∧ o + availIn ≤ sz ∧
           ∀ j < availIn, ∃ u : UInt8, inBk.bytes (o + j) = .byte u)) := by
    intro inB inBk hin' hinb'
    rw [hin] at hin'; cases hin'
    rw [hinb] at hinb'; cases hinb'
    obtain ⟨nextIn, availIn, hni0, hai0, hcase0⟩ := hnext
    rw [hni] at hni0; cases hni0
    rw [hai] at hai0; cases hai0
    refine ⟨nI', aI', hni', hai', ?_⟩
    by_cases heq : aI' = aI
    · rw [hin_eq heq, heq]; exact hcase0
    · have hlt : aI' < aI := by omega
      obtain ⟨ib, ioff, hnIeq, hnI'eq, _⟩ := hin_lt hlt
      rcases hcase0 with ⟨h0, _⟩ | ⟨o', ho', hoa, hby⟩
      · omega
      · rw [hnIeq] at ho'
        simp only [Val.ptr.injEq] at ho'
        obtain ⟨rfl, rfl⟩ := ho'
        refine Or.inr ⟨o' + (aI - aI'), ?_, by omega, fun j hj => ?_⟩
        · rw [hnI'eq, gzd_ofNat_toInt (by omega),
            show ((o' : Int) + ((aI : Int) - (aI' : Int))) = ((o' + (aI - aI') : Nat) : Int) by omega,
            Int64.ofInt_eq_ofNat]
        · obtain ⟨u, hu⟩ := hby ((aI - aI') + j) (by omega)
          exact ⟨u, by rw [Nat.add_assoc]; exact hu⟩
  have hmsgS : ∃ smsg, readField? prog.tags m' (.ptr gw1.gzBid 136) "z_stream_s" "msg" = some smsg ∧
      (smsg = .null ∨ ∃ mb mblk, smsg = .ptr mb 0 ∧ m'.blocks mb = some mblk ∧
        mblk.kind = .global ∧ mblk.perm = .ro ∧ ∃ mlen, m'.strlenAt mb 0 = some mlen) := by
    obtain ⟨smsg, hsm, hsh⟩ := hsmsg
    obtain ⟨msg', hm', hsh'⟩ := hmsgC smsg hsm (by
      rcases hsh with h0 | ⟨mb, mblk, rfl, hmb, hk, hp, mlen, hl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨mb, mblk, rfl, hmb, hk, hp, mb, 0, mlen, rfl, hl⟩)
    refine ⟨msg', hm', ?_⟩
    rcases hsh' with h0 | ⟨mb', mblk', rfl, hmb', hk', hp', b2, off2, len2, hpe, hl2⟩
    · exact Or.inl h0
    · simp only [Val.ptr.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      exact Or.inr ⟨mb', mblk', rfl, hmb', hk', hp', len2, hl2⟩
  have hjunk : ∃ j, readIntField? prog.tags m' (.ptr gw1.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1 := by
    obtain ⟨j, hj, hjr⟩ := gzd_junk_range hinv0 hmode
    exact ⟨j, readIntField?_of_field_eq (hGS "junk" (by decide)) hj, hjr⟩
  have inv' := gzd_inv_after_inflate hinv0 hstr hstid hwinG hsz hpos hmode hX0 hkeep hout4 hgzm
    (fun fld hf _ => hGS fld hf) hjunk hGF hAIle hNIC
    hisi' (hacc hacc0) (hhead'.trans hhead0) hmsgS
  refine ⟨hGS, hGF, hos ▸ hlib', inv', (gzd_readInt_congr (hGS "mode" (by decide))).trans hmode, fun b hb => ?_,
    fun b hb => ?_, ?_⟩
  · rcases gzd_owned_win_sub hstr hstid hb with h1 | h1
    · exact hfresh b h1
    · rcases hwin' with hw | ⟨_, wb, hw1, _, hw0n, hwe⟩
      · exact hfresh b (hsub b (by rw [hw] at h1; simp [InflateWitness.ownedList, h1]))
      · rw [hw1] at h1; cases h1; exact ⟨hw0n, hwe⟩
  · obtain ⟨hn1, h0, he, blk, hblk, hk, hp⟩ := hsv b hb
    have hgz : b ≠ gw1.gzBid := fun e => hn1 (e ▸ hgzown)
    have hiw : b ∉ iwA.ownedList := fun hm => hn1 (hsub b hm)
    have hob : ¬ (aO' < aO ∧ b = ob) := fun ⟨_, e⟩ => hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e ▸ hb))))))
    refine ⟨fun hm => ?_, h0, he, blk, (hkeepG b (by rw [hblk]; rfl) hgz hiw hob).trans hblk, hk, hp⟩
    rcases gzd_owned_win_sub hstr hstid hm with h1 | h1
    · exact hn1 h1
    · rcases hwin' with hw | ⟨_, wb, hw1, hwn, _⟩
      · exact hiw (by rw [hw] at h1; simp [InflateWitness.ownedList, h1])
      · rw [hw1] at h1; cases h1; rw [Option.isNone_iff_eq_none] at hwn; rw [hwn] at hblk; cases hblk
  · intro size hs hp hmo old hold mb hmb
    have hs1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some size := by
      rw [← gzd_readNat_congr (hGS "size" (by decide))]; exact hs
    have hmo1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 := hmode
    have hold' : os'.strerrorBlk = some old := by rw [hos]; exact hold
    exact gzr_strmMsgSafe_after_inflate hL0 (by rw [hos])
      (fun b hb => by obtain ⟨_, _, _, blk, hblk, _⟩ := hsv b hb; rw [hblk]; rfl)
      (fun mb' hmb' old' hold'' => hms size hs1 hp hmo1 old' hold'' mb' hmb') mb hmb old hold'
  
end Zlib.Proof.GzreadDc
