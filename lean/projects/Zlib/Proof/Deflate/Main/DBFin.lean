import Zlib.Proof.Deflate.Main.DBRetT

/-!
# `deflate()` — the dispatch block's `finish_done` fall-through (`Zlib.Proof.DeflateMainDBFin`)

`dmDBFinDone_of`: `DMDBFinDone` from two named gaps, `DMDBGap19` (the `DMMid` conjunct
`status mm = 666 → status m3 = 666`, false on this path: correction 19) and `DMDBGapM11` (M11 after a block
call: correction 24).
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxHeartbeats 3200000

theorem dm_db_step0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mm m1 m2 : Mem} {os os1 : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {flush : BitVec IntKind.i32.bits} {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hne : dw.stBid ≠ os.errnoBlk) (hfresh : (m0.blocks dw.stBid).isNone = true)
    (hsbp : ∃ blk, mm.blocks sb = some blk ∧ blk.perm = .rw)
    (hobw : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 → Writable mm nO aO)
    (hdO : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))
    (hdI : ∀ nI aI, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      aI = 0 ∨ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb))
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m1 os1)
    (h2 : DMDBSt2 prog m1 m2 dw.stBid bs)
 :
    os1 = os ∧ DMStepIn prog gEnv m0 os0 mm m2 os sb soff dw ∧ m2.blocks sb = m1.blocks sb := by
  obtain ⟨hos, S1⟩ := dm_stepIn_of_blk hinv hsbp hobw hbp
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have S1c := S1
  obtain ⟨hlib1, hinv1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hleS, hsl1, _⟩ := S1c
  obtain ⟨stblk, hstb1, _, _⟩ := hinv1.owned_heap dw.stBid hstO
  have L12 : DMLocal prog gEnv m0 os0 m1 m2 os sb soff dw := by
    rcases h2 with ⟨hb, hmut, hrd⟩ | ⟨_, rfl⟩
    · have hinv2 := dmg_inv_after_statusK h hinv1 hsbo hne hmut hrd (by decide) (fun h => absurd h (by decide))
        (fun _ => by decide) (fun h => absurd rfl h)
      have hTs := dm_st_rf h hmut hstb1 hne
      exact dm_local_mut' "status" hlib1 hinv1 hfresh hmut hinv2 hTs
        (dm_slack_st (fun f _ h => hTs f h) (fun v hv hlt => by rw [hrd] at hv; injection hv with hv; omega)
          (by obtain ⟨_, _, _, _, _, _, _, _, ⟨v, hv, _⟩, _⟩ := hinv1.1; exact ⟨v, hv⟩)
          (dm_h11_fin hinv1 hTs (dm_blk_i11 hinv hbp (by
            rcases hb with e | e
            · exact Or.inl (by have := dm_u32_toInt e (by decide); simpa using this)
            · exact Or.inr (by have := dm_u32_toInt e (by decide); simpa using this))))
          (fun _ => Or.inl (by
            unfold readNatField?; rw [hTs _ (by decide)]
            exact dm_blk_look hinv hbp (by
              rcases hb with e | e
              · exact Or.inl (by have := dm_u32_toInt e (by decide); simpa using this)
              · exact Or.inr (by have := dm_u32_toInt e (by decide); simpa using this)))) hsl1)
        (by decide) (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
    · exact dmt_local_refl hlib1 hinv1 hsl1
  have L13 := L12
  obtain ⟨sblk, hsb, _⟩ := hsbp
  obtain ⟨sblk1, hsb1, _⟩ := dm_le_perm hleS hsb
  have hsb1s : (m1.blocks sb).isSome = true := by simp [hsb1]
  exact ⟨hos, dm_stepIn_local S1 L13 hsb1s hsbo hdO hdI,
    dmt_local_blk L13 hsb1s (fun e => hsbo (e ▸ hstO)) (fun e => hsbo (e ▸ hpbO))⟩

theorem dm_u32_toNat {bs : BitVec IntKind.u32.bits} {k : Nat} (h : bs.toInt = k) (hk : k < 8) :
    bs.toNat = k := by
  rw [BitVec.toInt_eq_toNat_cond] at h
  have : IntKind.u32.bits = 32 := rfl
  have hl := bs.isLt
  split at h <;> simp_all <;> omega

theorem dm_blk_r3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m1 : Mem} {os os1 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits}
    {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m1 os1) :
    (bs.toInt = 0 ∨ bs.toInt = 1 ∨ bs.toInt = 2 ∨ bs.toInt = 3) ∧
    (bs.toInt = 2 ∨ bs.toInt = 3 → flush.toInt = 4) ∧
    (bs.toInt = 1 ∨ bs.toInt = 3 →
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 ∧
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 ∧
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 ∧
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 ∧
      (readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some 0 →
        readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" =
          (readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast)) ∧
    (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld) := by
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, hret, hrng, hinvA, _, _, _, _, _, _, _, _, t_ai, _, _, t_lk, t_mv, t_pd, _, _, _, _, _, _, r13, _, _, _, _, _, _, r23,
    _, _, hflds, _⟩, _⟩ := hbp
  subst hsp hsP
  injection hargs with e1 e2
  injection e2 with e2 _
  injection e2 with _ e2
  subst e2
  injection hret with _ e3
  subst e3
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e1, hs1] at hs2
  simp only [Option.some.injEq, Val.ptr.injEq] at hs2
  obtain ⟨rfl, rfl⟩ := hs2
  have e4 := deflateStateInv_unique_de hinv hinvA
  subst e4
  refine ⟨hrng, r23, fun hr => ?_, hflds⟩
  obtain ⟨p0, _, _, hbk, a0, l0, m0'⟩ := r13 hr
  subst p0 a0 l0 m0'
  exact ⟨t_pd, t_ai, t_lk, t_mv, hbk⟩

theorem dm_t5_fin' (t1 tm t3 t2 u w : Nat × Nat × Nat × Nat × Nat) (aO aOm : Nat)
    (hb : t1.1 < tm.1 ∨ (t1.1 = tm.1 ∧ t1.2.1 ≤ tm.2.1))
    (hlex : aOm = aO → dmLex3Le tm t3)
    (hpg : aOm < aO → Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, 0) (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (hOm : aOm ≤ aO) (h1 : t2.1 = t1.1) (h2 : t2.2.1 = t1.2.1) (hs : t2.2.2.1 < tm.2.2.1 ∨ t1.1 < tm.1)
    (hu : u.1 = t2.1 ∧ u.2.1 = t2.2.1 ∧ u.2.2.1 = t2.2.2.1)
    (hw : w.1 = t3.1 ∧ w.2.1 = t3.2.1 ∧ w.2.2.1 = t3.2.2.1) : Tuple5Lt u w ∧ dmLex3Le u w := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t1
  obtain ⟨b1, b2, b3, b4, b5⟩ := tm
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  obtain ⟨d1, d2, d3, d4, d5⟩ := t2
  obtain ⟨e1, e2, e3, e4, e5⟩ := u
  obtain ⟨f1, f2, f3, f4, f5⟩ := w
  simp only [Tuple5Lt, dmLex3Le] at *
  rcases Nat.lt_or_ge aOm aO with hl | hl
  · have := hpg hl; omega
  · have := hlex (by omega); omega

theorem dm_t1_zero {tags : TypeEnv} {m : Mem} {dw : DeflateWitness} {f : Int}
    (hl : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0)
    (hm : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    {lv : Int} (hlv : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lv)
    (hbk : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0 →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" =
        (readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast) :
    (deflateEmitTuple tags m dw 0 f).1 = 0 := by
  unfold deflateEmitTuple
  simp only [hl, hm, hlv, Option.getD_some]
  by_cases h0 : lv = 0
  · subst h0
    have hb := hbk hlv
    cases hs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" with
    | none => rw [hs] at hb; simp [hb]
    | some ss => rw [hs] at hb; simp [hb]
  · simp [h0]

/-- Named gap (correction 19): the `DMMid` conjunct `status mm = 666 → status m3 = 666` at the `finish_done`
fall-through (false when `FINISH_STATE` is entered in this call). -/
def DMDBGap19 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs →
    ¬ (bs.toNat = 0 ∨ bs.toNat = 2) → bs.toNat ≠ 1 →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
    readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 666

/-- Named gap (correction 24): M11 after the block call. -/
def DMDBGapM11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs →
    ¬ (bs.toNat = 0 ∨ bs.toNat = 2) → bs.toNat ≠ 1 →
    ∀ lvl mt, readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m2 dw

/-- Named gap (spec pass, block post): the `sym_next` rest clause after a block function. -/
def DMBlockSymRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ mm os sb soff (flush : BitVec IntKind.i32.bits) dw (r : BitVec IntKind.u32.bits) m1 os1,
    DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw →
    FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 r) m1 os1 →
    ∀ sn, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn ≠ 0 →
      ∃ bs ss, readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ bs < ss

theorem dmDBFinDone_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (gm : DMDBGapM11 B)
    (gs : DMBlockSymRest prog gEnv m0 os0) :
    DMDBFinDone B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 hn02 hn1
  have GM := gm m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 hn02 hn1
  obtain ⟨hsbo, hne, hfresh, hsbp3, hwr3, hin3, hrd3, hin3', hao3⟩ := dm_db_m3 E
  obtain ⟨_, hx, f0, f5, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, hguard⟩ := E
  subst hdw
  obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, hidle, h7, h8, hmid9⟩, hstat, _, hlex, _⟩ := hd
  obtain ⟨hsbpm, hobw, hdO, hdI⟩ := dm_mm_facts hpo hinv3 hsbp3 hwr3 hin3'
  have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
      m1 os1 := by
    obtain ⟨c, hc, hpo'⟩ := hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo'; exact hpo'
    · rw [B.huff.post_eq] at hpo'; exact hpo'
    · rw [B.rle.post_eq] at hpo'; exact hpo'
    · rw [B.fast.post_eq] at hpo'; exact hpo'
    · rw [B.slow.post_eq] at hpo'; exact hpo'
  obtain ⟨hrng, hr23, hr13, _⟩ := dm_blk_r3 hinvm hbp
  have hb3 : bs.toInt = 3 := by
    rcases hrng with e | e | e | e
    · exact absurd (Or.inl (dm_u32_toNat e (by decide))) hn02
    · exact absurd (dm_u32_toNat e (by decide)) hn1
    · exact absurd (Or.inr (dm_u32_toNat e (by decide))) hn02
    · exact e
  have hf4 : flush.toInt = 4 := hr23 (Or.inr hb3)
  obtain ⟨p0, ai0, lk0, mv0, hbk⟩ := hr13 (Or.inr hb3)
  obtain ⟨hmut12, hst2⟩ : MemMutRange m1 m2 dw.stBid 8 12 ∧
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
    rcases h2 with ⟨_, hm, hs⟩ | ⟨hh, _⟩
    · exact ⟨hm, hs⟩
    · exact absurd (Or.inr (dm_u32_toNat hb3 (by decide))) hh
  obtain ⟨hos, S, hsb⟩ := dm_db_step0 h hinvm hsbo hne hfresh hsbpm hobw hdO hdI hbp h2
  refine ⟨hos, ?_⟩
  subst os1
  obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, hO1m, _, hlf1, hst1, hinv1⟩ := dm_blk_t hinvm hbp
  obtain ⟨aIm', aI1', r_aim', r_ai1', hb2, _⟩ := dm_blk_t2 hinvm hbp
  rw [r_aim] at r_aim'; injection r_aim' with r_aim'; subst r_aim'
  rw [r_ai1] at r_ai1'; injection r_ai1' with r_ai1'; subst r_ai1'
  rw [r_ai1] at ai0; injection ai0 with ai0; subst ai0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk1, hstb1, _, _⟩ := hinv1.owned_heap dw.stBid hstO
  have hTs := dm_st_rf h hmut12 hstb1 hne
  have hN : ∀ fld, fld ≠ "status" → readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld g => by
    unfold readNatField?; rw [hTs fld g]
  have hI : ∀ fld, fld ≠ "status" → readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld g => by
    unfold readIntField?; rw [hTs fld g]
  have v_ai : readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 :=
    (readNatField?_congr_block _ hsb).trans r_ai1
  have v_ao : readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 :=
    (readNatField?_congr_block _ hsb).trans r_ao1
  have hlf2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    rw [hI _ (by decide)]; unfold readIntField? at hlfm ⊢; rw [hlf1]; exact hlfm
  have hpd2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := by
    rw [hN _ (by decide)]; exact p0
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; rfl
  -- `avail` bounds `m3 → mm`
  obtain ⟨aI3, aO3, s_ai3, s_ao3, hIm, hOm⟩ : ∃ aI3 aO3,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI3 ∧
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3 ∧ aIm ≤ aI3 ∧ aOm ≤ aO3 := by
    have hpo' := hpo
    rcases hpo' with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
    cases hargs
    rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, aI1x, aOx, aO1x, _, _, e, hinvA, _, _, _, _, _,
      _, _, s_aix, _, s_aox, _, s_ai1x, _, s_ao1x, haI1x, haO1x, _⟩
    · cases hbad
    cases e
    rw [r_aim] at s_ai1x; injection s_ai1x with s_ai1x; subst s_ai1x
    rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
    exact ⟨aIx, aOx, s_aix, s_aox, haI1x, haO1x⟩
  -- the strict decrease of the first three components
  obtain ⟨_, _, _, lv1, _, _, _, _, _, r_lv1, _⟩ := hinv1.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hT10 := dm_t1_zero (f := flush.toInt) lk0 mv0 r_lv1 hbk
  have q1 : (deflateEmitTuple prog.tags m2 dw 0 flush.toInt).1 = (deflateEmitTuple prog.tags m1 dw 0 flush.toInt).1 := by
    unfold deflateEmitTuple
    simp only [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
      hN "strstart" (by decide), hI "block_start" (by decide)]
  have q2 : (deflateEmitTuple prog.tags m2 dw 0 flush.toInt).2.1 =
      (deflateEmitTuple prog.tags m1 dw 0 flush.toInt).2.1 := by
    unfold deflateEmitTuple; simp only [hN "sym_next" (by decide)]
  have hs : (deflateEmitTuple prog.tags m2 dw 0 flush.toInt).2.2.1 <
      (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1 ∨
      (deflateEmitTuple prog.tags m1 dw 0 flush.toInt).1 < (deflateEmitTuple prog.tags mm dw aIm flush.toInt).1 := by
    rcases hstat with h113 | h666
    · left
      unfold deflateEmitTuple; simp only [hst2, h113, Option.getD_some]
      simp only [deflatePhaseRank]; split <;> omega
    · right
      rw [hT10]
      have hai3 := h8 (h7 h666)
      rw [hai3] at s_ai3; injection s_ai3 with s_ai3; subst s_ai3
      have hIm0 : aIm = 0 := by omega
      subst hIm0
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, look, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, rlook, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hlk : look ≠ 0 := by
        rcases hguard with g | g | ⟨_, g⟩
        · exact absurd r_aim g
        · intro e; subst e; exact g rlook
        · exact absurd h666 g
      unfold deflateEmitTuple; simp only [rlook, Option.getD_some]; omega
  have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
      deflateFlushMeasure prog.tags x dw a' flush.toInt =
        ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
    intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
  have hL : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      (Tuple5Lt (deflateEmitTuple prog.tags m2 dw 0 flush.toInt) (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt) ∧
        dmLex3Le (deflateEmitTuple prog.tags m2 dw 0 flush.toInt) (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt)) ∧
      Tuple5Lt (deflateFlushMeasure prog.tags m2 dw 0 flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI3 flush.toInt) := by
    intro hgzn
    have hlexA : aOm = aO3 → dmLex3Le (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt) :=
      fun e => hlex hgzn aI3 aIm aO3 s_ai3 r_aim s_ao3 (by rw [← e]; exact r_aom)
    have hpgA : aOm < aO3 → Tuple5Lt
        ((deflateEmitTuple prog.tags mm dw aIm flush.toInt).1, (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1, 0)
        ((deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.2.1, 0) := by
      intro hl
      have := hprogG sb soff dw flush aI3 aIm aO3 aOm rfl hinv3 hgzn f0 f5 s_ai3 r_aim s_ao3 r_aom hl
        (fun h' => by rw [hlf3] at h'; injection h' with h'; omega)
      rwa [hM _ _ hlfm, hM _ _ hlf3] at this
    have hb := hb2 f0 f5
    exact ⟨dm_t5_fin' _ _ _ _ _ _ aO3 aOm hb hlexA hpgA hOm q1 q2 hs ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩,
      (dm_t5_fin' _ _ _ _ (deflateFlushMeasure prog.tags m2 dw 0 flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI3 flush.toInt) aO3 aOm hb hlexA hpgA hOm q1 q2 hs ⟨rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl⟩).1⟩
  have hC : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m2 os := by
    refine dm_compose_in (-2) hpo hinv3 hwr3 hin3 hrd3 S ?_
    intro aI0 aI' aO0 aO' _ hd0 s_ai s_ao t_ai _ _ hgz
    rw [v_ai] at t_ai; injection t_ai with t_ai; subst t_ai
    rw [s_ai3] at s_ai; injection s_ai with s_ai; subst s_ai
    exact ⟨fun h0 => absurd h0 (hao3 _ s_ao), fun _ _ _ _ _ hr => absurd hr (by decide),
      fun hn _ _ _ => ⟨fun _ => Or.inr (hL (by rw [hgz, hn])).1.1, fun _ _ => (hL (by rw [hgz, hn])).1.1⟩,
      fun _ _ _ _ hr => absurd rfl hr⟩
  have hprog : DeflateProgressG prog gEnv m3 [.ptr sb soff, .int .i32 flush] m2 := by
    intro sb' soff' dw' fl aI0 aI' aO0 aO' ha hi hg _ _ h1 h2' _ _ _ _
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [s_ai3] at h1; injection h1 with h1; subst h1
    rw [v_ai] at h2'; injection h2' with h2'; subst h2'
    exact (hL hg).2
  have hinv2 := S.2.1
  have hS2 := S
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsl2, _⟩ := hS2
  have hextra : DMExtra prog gEnv m0 m2 [.ptr sb soff, .int .i32 flush] := by
    refine ⟨hx.zerr, fun sb' soff' fl' dw' ha hi sn se ss bs' lvl bv r1 r2 r3 r4 r5 r6 => ?_,
      fun sb' soff' fl' dw' ha hi lf' hlf' => ?_, fun sb' soff' fl' dw' ha hi hp => ?_,
      fun sb' soff' fl' dw' ha hi lvl mt hl hm hc => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv2 hi; subst e
      exact dm_slack_st6 hi hsl2 sn se ss bs' lvl bv r1 r2 r3 r4 r5 r6
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv2 hi; subst e
      rw [hlf2] at hlf'; injection hlf' with e; subst e; omega
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv2 hi; subst e
      obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
        _, _, _, _, k9, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
      have epo : pOut = 0 := k9 epd
      subst epo; simpa using r4
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv2 hi; subst e
      exact GM lvl mt hl hm hc
  have hlf3 : ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt :=
    fun dw' hi => by
      have e := deflateStateInv_unique_de hinv3 hi; subst e; unfold readIntField?; rw [hrd]; simp
  have hkeep : DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 →
      DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m2 := by
    intro _ sb' soff' fl' dw' sn ha hi g1 g2
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [hN _ (by decide)] at g1
    obtain ⟨bs', ss', b1, b2', b3⟩ := gs mm os sb soff flush dw bs m1 os hinvm hbp sn g1 g2
    exact ⟨bs', ss', (hI _ (by decide)).trans b1, (hN _ (by decide)).trans b2', b3⟩
  refine ⟨⟨hC, DeflateProgressG.toL lf f0 hlf3 hprog, hinv2, hextra, hlf2, hidle, fun hf hs6 => absurd hf4 hf, h8, hkeep,
    fun he => S.errno (hmid9.2 he)⟩,
    Or.inr hst2, fun _ => hst2,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hlt4 _ _ => absurd hf4 (by omega),
    fun aI' aO' h1 _ _ => (by rw [v_ai] at h1; injection h1 with h1; exact h1.symm),
    fun aO' p' _ _ hp => (by rw [hpd2] at hp; injection hp with hp; exact hp.symm), fun _ => hpd2, fun _ => ?_,
    hkeep⟩
  intro hgzn aI0 aI' aO0 h1 h2' _ _
  rw [s_ai3] at h1; injection h1 with h1; subst h1
  rw [v_ai] at h2'; injection h2' with h2'; subst h2'
  exact (hL hgzn).1.2

end Zlib.Proof.DeflateMain
