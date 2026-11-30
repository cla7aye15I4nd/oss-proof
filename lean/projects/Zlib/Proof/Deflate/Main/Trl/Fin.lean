import Zlib.Proof.Deflate.Main.Trl.Meas
import Zlib.Proof.Deflate.Main.Gz.Bytes

/-!
# `deflate()` trailer — `DMTrlFin` (`Zlib.Proof.DeflateMainTrlFin`)

The `flush_pending` precondition after the trailer bytes and the final post (both return values, all four
consumer clauses), via `dmt_step_lfl` and `dmt_compose`.
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxHeartbeats 1600000

/-- What `DMTrlEmit` gives: a local step and the state fields other than `pending` unchanged. -/
theorem dmt_emit_local {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m7 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {w : Int}
    (hinvm : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw) (hslm : DeflateRestSlack prog.tags mm dw)
    (hem : DMTrlEmit prog gEnv m0 os0 mm m7 os sb soff dw w) :
    DMLocal prog gEnv m0 os0 mm m7 os sb soff dw ∧
    (∀ fld, fld ≠ "pending" → readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld) := by
  rcases hem with ⟨_, a, b, m6, p1, p2⟩ | ⟨_, hlib, hinv, _, hT, hle, _, hspp, _⟩
  · obtain ⟨l1, t1⟩ := dmt_local_psm hinvm hslm p1
    obtain ⟨l2, t2⟩ := dmt_local_psm l1.2.1 l1.2.2.1 p2
    exact ⟨dmt_local_trans l1 l2, fun fld hf => (t2 fld hf).trans (t1 fld hf)⟩
  · exact ⟨dmt_local_bytes hslm hlib hinv hT hle hspp, hT⟩

theorem dmTrlFin_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMTrlFin prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
    hf4 w hwm hwp m7 hem
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  have hmid := hd.1.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctxL hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, _⟩ := dmt_mid_readsL hmid
  obtain ⟨hl1, hT7⟩ := dmt_emit_local hinvm hslm hem
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hS7 : m7.blocks sb = mm.blocks sb := dmt_local_blk hl1 (by simp [hsblk]) hsbst hsbpb
  have hinv7 := hl1.2.1
  have hN7 : ∀ fld, fld ≠ "pending" → readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT7 fld hf]
  have hI7 : ∀ fld, fld ≠ "pending" → readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hT7 fld hf]
  obtain ⟨bv, hbvm, hbv8⟩ := Zlib.Proof.DeflateMainGz.dmg_bv8 h hxm hinvm
  have hbv7 : ∀ b, readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb; rw [hN7 _ (by decide), hbvm] at hb; injection hb with e; omega
  have s_no7 : readField? prog.tags m7 (.ptr sb soff) "z_stream_s" "next_out" = some nOm := by
    rw [readField?_congr_block _ hS7]; exact s_nom
  have s_ao7 : readNatField? prog.tags m7 (.ptr sb soff) "z_stream_s" "avail_out" = some aOm := by
    rw [readNatField?_congr_block _ hS7]; exact s_aom
  obtain ⟨Fdj, Fwm⟩ := Fout nOm aOm s_nom s_aom
  have hobrw : ∀ nO aO ob, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, mm.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob h1 h2 h3 h4
    rcases (Fout nO aO h1 h2).2 with h0 | ⟨b, o, blk, hp, hb, hp', _⟩
    · exact absurd h0 h3
    · subst hp; simp only [PtrBlock, Option.some.injEq] at h4; subst h4; exact ⟨blk, hb, hp'⟩
  have hwr7 : aOm = 0 ∨ (Writable m7 nOm aOm ∧ DisjointFrom nOm (fun b => b ∈ dw.ownedList ∨ b = sb)) := by
    by_cases h0 : aOm = 0
    · exact Or.inl h0
    rcases Fwm with h0' | hw
    · exact absurd h0' h0
    right; refine ⟨writable_congr_dr (fun b hb => ?_) hw, Fdj⟩
    have hd' := Fdj b hb
    obtain ⟨blk, hb', _⟩ := hobrw nOm aOm b s_nom s_aom h0 hb
    exact dmt_local_blk hl1 (by simp [hb']) (fun e => hd' (Or.inl (e ▸ hstO))) (fun e => hd' (Or.inl (e ▸ hpbO)))
  have hwm7 : readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "wrap" = some w :=
    (hI7 _ (by decide)).trans hwm
  refine ⟨⟨hl1.1, .ptr sb soff, sb, soff, dw, nOm, aOm, rfl, rfl,
    by rcases Ftc with ⟨b, o, blk, hp, hb, h1', h2', h3'⟩; cases hp; exact ⟨_, _, blk, rfl, hS7.trans hb, h1', h2', h3'⟩,
    hinv7, ⟨to_, by rw [readNatField?_congr_block _ hS7]; exact hto⟩, Fsbo, s_no7, s_ao7, hwr7,
    fun b hb h8 => absurd (hbv7 b hb) (by omega)⟩, hinv7, hwm7, fun m8 hfp m9 hm9 hrd9 p9 hp9 => ?_⟩
  have hfp0 := hfp
  obtain ⟨⟨_, _, hlib8, sp, sbF, soffF, dwF, nO7', nO8, aO7', aO8, pend, pend', bv7, bv', hargs, hpt, hinvA, hinv8, _,
    hsf, hstf, s_no7', s_ao7', _, s_ao8, _, hpd8, hbv7r, hbv8r, hbvE, _, hlenA, hlenB, _, _, _, _, _, _, _⟩, _⟩ := hfp
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv7 hinvA; subst e5
  have eA7 : aO7' = aOm := by rw [s_ao7] at s_ao7'; exact (Option.some.inj s_ao7').symm
  subst eA7
  have hb7 := hbv7 _ hbv7r
  have h16 : ¬ bv7 = 16 := by omega
  have h8 : ¬ 8 ≤ bv7 := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hlenA hlenB hbvE
  generalize hLd : min pend aO7' = L at hlenA hlenB
  have hLle : L ≤ aO7' := hLd ▸ Nat.min_le_right _ _
  have hLle' : L ≤ pend := hLd ▸ Nat.min_le_left _ _
  have hLcases : L = pend ∨ L = aO7' := by rw [← hLd]; omega
  obtain ⟨st8blk, hst8, _⟩ := hinv8.owned_heap _ hstO
  have hT9 := dmt_wrap_rf h hm9 hst8 Fne
  obtain ⟨w0, hw0, hwr1, hwr2⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.1
  have ew : w0 = w := by rw [hwm] at hw0; exact (Option.some.inj hw0).symm
  subst ew
  have hw9I : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "wrap" = some (-w0) := by
    have hw12 : w0 = 1 ∨ w0 = 2 := by omega
    rcases hw12 with rfl | rfl <;> (unfold readIntField?; rw [hrd9]; rfl)
  have hinv9 := dmt_inv_after_wrap h hinv8 Fsbo Fne hm9 hw9I (by omega) (fun _ => by
    have h66 := hd.1.2.2.1 hf4
    rw [← hI7 _ (by decide)] at h66
    unfold readIntField? at h66 ⊢; rw [hstf "status" (by simp)]; exact h66)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinv7.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl8 : DeflateRestSlack prog.tags m8 dw :=
    dm_slack_ffp hl1.2.2.1 (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv8r
      (by omega)
  have hl2 := dmt_local_mut "wrap" hlib8 hinv8 hsl8 Ffresh hm9 hinv9 hT9 (by simp [restSlackFields]) (by decide)
    (fun _ _ _ => ⟨-w0, hw9I, by omega⟩)
  have hstep := dmt_step_lfl hinvm Fsbo ⟨sblk, hsblk, hsbp⟩ (fun nO h => (Fout nO aO7' h s_aom).1) hobrw hl1 hbv7
    hfp0 hl2
  -- reads at `m9`
  have hS9 : m9.blocks sb = m8.blocks sb := hm9.2.1 sb hsbst
  have s_ao9 : readNatField? prog.tags m9 (.ptr sb soff) "z_stream_s" "avail_out" = some aO8 := by
    rw [readNatField?_congr_block _ hS9]; exact s_ao8
  have s_ai9 : readNatField? prog.tags m9 (.ptr sb soff) "z_stream_s" "avail_in" = some aIm := by
    unfold readNatField? at s_aim ⊢
    rw [readField?_congr_block _ hS9, hsf "avail_in" (by simp), readField?_congr_block _ hS7]; exact s_aim
  have ep9 : p9 = pend' := by
    unfold readNatField? at hp9 hpd8; rw [hT9 _ (by decide)] at hp9; rw [hpd8] at hp9; exact (Option.some.inj hp9).symm
  subst ep9
  -- the measure
  have hTf : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
      "status"] : List String) → readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hT9 _ (by decide)).trans ((hstf _ (by simp)).trans (hT7 _ (by decide)))
  have hs666 := hd.1.2.2.1 hf4
  have hdrop := dmt_emit_drop (a := aIm) (f := flush.toInt) hTf hwm hwp hw9I hs666
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; simp
  have key : ∀ aI, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      (0 < aO7' ∨ 8 ≤ aO3 ∨ lf ≠ -1) →
      dmtLex3Lt (deflateEmitTuple prog.tags m9 dw aIm flush.toInt) (deflateEmitTuple prog.tags m3 dw aI flush.toInt) := by
    intro aI hai3 hg3 hX
    have hlex : dmLex3Le (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt) := by
      by_cases hq : aO7' = aO3
      · subst hq; exact hd.2.2.2 hf4 hg3 aI aIm aO7' hai3 s_aim s_ao3 s_aom
      · obtain ⟨⟨⟨_, _, spF, flF, r0F, hargsF, _, horF⟩, _⟩, _⟩ := id hmid
        cases hargsF
        rcases horF with ⟨hbadF, _⟩ | ⟨sbF', soffF', dwF', _, _, _, _, aIx, aIx', aOx, aOx', _, hd0x, eF, hinvF,
          hinvF', _, _, hgzF, _, _, _, haiF, _, haoF, _, haiF', _, haoF', _, _, _, _, _, _, _, _, h25F, _⟩
        · cases hbadF
        cases eF
        have eF2 := deflateStateInv_unique_de hmid.2.2.1 hinvF'; subst eF2
        have eI : aIx = aI := by rw [hai3] at haiF; exact (Option.some.inj haiF).symm
        have eI' : aIx' = aIm := by rw [s_aim] at haiF'; exact (Option.some.inj haiF').symm
        have eO : aOx = aO3 := by rw [s_ao3] at haoF; exact (Option.some.inj haoF).symm
        have eO' : aOx' = aO7' := by rw [s_aom] at haoF'; exact (Option.some.inj haoF').symm
        subst eI eI' eO eO'
        have hd0n : hd0x = .null := by rw [hg3] at hgzF; exact (Option.some.inj hgzF).symm
        have hlt7 : aOx' < aOx := by omega
        obtain ⟨hLe, hLt⟩ := h25F hd0n f1 f2 hlt7
        rcases hX with hX | hX | hX
        · exact dmt_lex3_of_t5le (hLe hX)
        · by_cases h0 : aOx' = 0
          · exact dmt_lex3_of_t5 (hLt h0 hX)
          · exact dmt_lex3_of_t5le (hLe (by omega))
        · first
            | exact dmt_lex_of_measL (hmid.2.1 sb soff dw flush aIx aIx' aOx aOx' rfl hinv3 hg3 f1 f2 hai3 s_aim s_ao3
                s_aom (by omega) (fun hl => absurd hl hX) (fun _ _ h4 => absurd hf4 h4))
            | exact dmt_lex_of_measL (hmid.2.1 sb soff dw flush aIx aIx' aOx aOx' rfl hinv3 hg3 f1 f2 hai3 s_aim s_ao3
                s_aom (by omega) (fun hl => absurd hl hX))
    exact dmt_lex3_step hdrop.1 hdrop.2.1 hdrop.2.2 hlex
  have hA3 : aO3 ≠ 0 := fun h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [s_ao3, h0])
  have hrT : ∀ (pp : Nat), (if pp = 0 then (1 : BitVec IntKind.i32.bits) else 0).toInt = if pp = 0 then 1 else 0 := by
    intro pp; split <;> rfl
  have hE : DeflateMain.DeflateXExtraC prog gEnv m3 [.ptr sb soff, .int .i32 flush]
      (.int .i32 (if p9 = 0 then 1 else 0)) m9 := by
    refine dmtXEC_of hinv3 (fun _ _ _ => ?_) (fun _ hf => absurd hf4 hf) (fun hs3 => dmt_symRest_tr hinv3
      (dmt_pre_sym hd.1 hs3) (hTf _ (by simp)) (hTf _ (by simp)) (hTf _ (by simp)))
    have hlfm := hmid.2.2.2.2.1
    unfold readIntField? at hlfm ⊢
    rw [(hT9 _ (by decide)).trans ((hstf _ (by simp)).trans (hT7 _ (by decide))), hlfm]
    intro e; injection e with e; omega
  refine dmtPostWCL_mkX (dmt_compose (if p9 = 0 then 1 else 0) hmid.1 hinv3 Fwr3 Fin3 hstep
    (fun aI aI' aO aO' wrap0 hd0 h1 h2 h3 h4 _ h6 => ?_)) ⟨?_, ?_, ?_, ?_⟩ hE
    (fun he => hstep.errno (hmid.errno he))
  · have eO : aO = aO3 := by rw [s_ao3] at h2; exact (Option.some.inj h2).symm
    have eI : aI' = aIm := by rw [s_ai9] at h3; exact (Option.some.inj h3).symm
    have eO' : aO' = aO8 := by rw [s_ao9] at h4; exact (Option.some.inj h4).symm
    subst eO eI eO'
    refine ⟨fun h0 => absurd h0 hA3, fun _ _ _ _ _ hr0 => ?_, fun hn _ _ _ => ?_, fun _ _ _ _ _ heq _ => ?_⟩
    · have hp : p9 ≠ 0 := fun h0 => by rw [hrT] at hr0; simp [h0] at hr0
      right; omega
    · have hg' : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by
        rw [← hn]; exact h6
      exact ⟨fun hpos => Or.inr (dmt_t5_of_lex3 (key aI h1 hg' (Or.inl (by omega)))),
        fun _ h8 => dmt_t5_of_lex3 (key aI h1 hg' (Or.inr (Or.inl h8)))⟩
    · exact hd.2.1 aO7' _ s_aom (by omega) s_aim
  · intro sb2 soff2 fl r2 aI2 aO2 ha _ hf
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    exact absurd hf (by omega)
  · intro sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha hi hg _ _ h1 h2 h3 _ _ hg8
    intros
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    have eI : aI9 = aIm := by rw [s_ai9] at h2; exact (Option.some.inj h2).symm
    subst eI
    have eO : aO0 = aO3 := by rw [s_ao3] at h3; exact (Option.some.inj h3).symm
    subst eO
    refine dmt_meas_lexL (key aI0 h1 hg ?_)
    by_cases hl : lf = -1
    · exact Or.inr (Or.inl (hg8 hl))
    · exact Or.inr (Or.inr hl)
  · intro sb2 soff2 fl dw2 aO2 ha _ _ _ f4
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    exact absurd hf4 f4
  · intro sb2 soff2 fl r2 dw2 aO2 p2 ha _ _ hi h1 h2 h3
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    have eA : aO2 = aO8 := by rw [s_ao9] at h1; exact (Option.some.inj h1).symm
    have eP : p2 = p9 := by rw [hp9] at h3; exact (Option.some.inj h3).symm
    subst eA eP
    omega

end Zlib.Proof.DeflateMainTrl
