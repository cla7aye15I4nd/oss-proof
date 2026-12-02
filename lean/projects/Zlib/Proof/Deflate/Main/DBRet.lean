import Zlib.Proof.Deflate.Main.DBStep
import Zlib.Proof.Deflate.Main.LocalMut
import Zlib.Proof.Deflate.Main.Trl.Inv
import Zlib.Proof.Deflate.Main.PsmPre
import Zlib.Proof.Deflate.Main.RankErr
import Zlib.Proof.Deflate.Main.LastFlushInv
import Zlib.Proof.Deflate.Main.DispBody
import Zlib.Proof.Deflate.Main.XLem

/-!
# `deflate()` — the dispatch block's `need_more` / `finish_started` return (`Zlib.Proof.DeflateMainDBRet`)

`dm_mm_facts`: the stream facts the block step needs, transported from `m3` along the accumulated post.
`dm_db_step`: block call + `status` write + `last_flush` write as one `DMStepIn`.
-/

namespace Zlib.Proof.DeflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxHeartbeats 1600000

theorem dm_mm_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpo : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) mm os)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hsbp3 : ∃ blk, m3.blocks sb = some blk ∧ blk.perm = .rw)
    (hwr3 : ∀ nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aO ≠ 0 ∧ Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))
    (hin3 : ∀ nI aI, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      aI = 0 ∨ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb)) :
    (∃ blk, mm.blocks sb = some blk ∧ blk.perm = .rw) ∧
    (∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 → Writable mm nO aO) ∧
    (∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
    (∀ nI aI, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      aI = 0 ∨ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb)) := by
  rcases hpo with ⟨⟨_, _, sp, fl, r0, hargs, _, hor⟩, sp2, mr, mb, _, hle, _, _⟩
  cases hargs
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', nI, nI1, nO, nO1, aI, aI1, aO, aO1, wrap0, hd0, e, hinvA, hinvB,
    hacc, hwrap, hgz, hgz1, hwr1, s_ni, s_ai, s_no, s_ao, s_ni1, s_ai1, s_no1, s_ao1, haI1, haO1, hniEq, hniLt,
    hnoEq, hnoLt, _, _, _, _, hmsg, hpres1, hfp1, hspp1, _, _⟩
  · cases hbad
  cases e
  have e2 := deflateStateInv_unique_de hinv3 hinvA
  subst e2
  obtain ⟨haO0, hW, hD⟩ := hwr3 nO aO s_no s_ao
  have hsameO : ∀ b, PtrBlock nO1 = some b → PtrBlock nO = some b := by
    intro b hb
    by_cases h10 : aO1 = aO
    · rw [hnoEq h10] at hb; exact hb
    · obtain ⟨ob, ooff, g1, g2, _⟩ := hnoLt (by omega)
      rw [g2] at hb; rw [g1]; exact hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨blk, hb, hp⟩ := hsbp3
    obtain ⟨blk', hb', hp'⟩ := dm_le_perm hle hb
    exact ⟨blk', hb', hp'.trans hp⟩
  · intro nO' aO' h1 h2 h3
    rw [s_no1] at h1; injection h1 with h1; subst h1
    rw [s_ao1] at h2; injection h2 with h2; subst h2
    by_cases h10 : aO1 = aO
    · rw [hnoEq h10, h10]
      refine writable_congr_dr (fun b hb => ?_) hW
      obtain ⟨_, _, blk, hp', hbk, _⟩ := hW
      rw [hp'] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      refine hfp1.1 _ (by simp [hbk]) ?_
      rintro (h | h | ⟨h, _⟩)
      · exact hD _ (by rw [hp']; rfl) (Or.inr h)
      · exact hD _ (by rw [hp']; rfl) (Or.inl h)
      · omega
    · obtain ⟨_, _, _, _, _, _, g5⟩ := hnoLt (by omega)
      rcases g5 with h0 | hw
      · exact absurd h0 h3
      · exact hw
  · intro nO' aO' h1 _ _ b hb
    rw [s_no1] at h1; injection h1 with h1; subst h1
    exact hD b (hsameO b hb)
  · intro nI' aI' h1 h2
    rw [s_ni1] at h1; injection h1 with h1; subst h1
    rw [s_ai1] at h2; injection h2 with h2; subst h2
    rcases hin3 nI aI s_ni s_ai with h0 | hd
    · left; omega
    right
    intro b hb
    by_cases h10 : aI1 = aI
    · rw [hniEq h10] at hb; exact hd b hb
    · obtain ⟨ib, ioff, g1, g2, _⟩ := hniLt (by omega)
      rw [g2] at hb; apply hd b; rw [g1]; exact hb

theorem dm_u32_toInt {bs : BitVec IntKind.u32.bits} {k : Nat} (h : bs.toNat = k) (hk : k < 8) :
    bs.toInt = k := by
  rw [BitVec.toInt_eq_toNat_cond]
  have : IntKind.u32.bits = 32 := rfl
  split <;> simp_all <;> omega

/-- The block post's `finish_*` clause (I11 at the exit). -/
theorem dm_blk_i11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m1 : Mem} {os os1 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits}
    {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m1 os1)
    (hb : bs.toInt = 2 ∨ bs.toInt = 3) :
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 ∧
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
    readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" =
      (readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast := by
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, hret, _, hinvA, _, _, _, _, _, _, _, _, _, _, _, _, t_mv, _, _, _, _, _, _, _, _, r11, _⟩, _⟩ := hbp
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
  obtain ⟨hm0, _, hsn, hbk⟩ := r11 hb
  subst hm0
  exact ⟨t_mv, hsn, hbk⟩

/-- The block post's `finish_*` clause: `lookahead = 0` at the exit (I12 after `status = FINISH_STATE`). -/
theorem dm_blk_look {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m1 : Mem} {os os1 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits}
    {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m1 os1)
    (hb : bs.toInt = 2 ∨ bs.toInt = 3) :
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 := by
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, hret, _, hinvA, _, _, _, _, _, _, _, _, _, _, _, t_lk, _, _, _, _, _, _, _, _, _, r11, _⟩, _⟩ := hbp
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
  obtain ⟨_, hl0, _, _⟩ := r11 hb
  subst hl0
  exact t_lk

/-- The I11 obligation of `dm_slack_st` after a `status = FINISH_STATE` store following `finish_*`. -/
theorem dm_h11_fin {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv1 : DeflateStateInv tags gEnv m1 strm dw)
    (hTs : ∀ fld, fld ≠ "status" → readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hi : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 ∧
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
      readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" =
        (readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast) :
    ∀ v, readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "status" = some v → (v = 42 ∨ v = 666) →
      readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "status" = some v ∨
      ∀ ma bs ss sn, readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" = some ma →
        readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
        readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
        readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
        ma = 0 ∧ bs = (ss : Int) ∧ sn = 0 := by
  intro v _ _
  right
  intro ma bs ss sn r1 r2 r3 r4
  have eI : ∀ f, f ≠ "status" → readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" f =
      readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" f := fun f hf => by
    unfold readIntField?; rw [hTs f hf]
  have eN : ∀ f, f ≠ "status" → readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" f =
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" f := fun f hf => by
    unfold readNatField?; rw [hTs f hf]
  rw [eI _ (by decide)] at r1 r2
  rw [eN _ (by decide)] at r3 r4
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, ma0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rma, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hma, _⟩⟩ := hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [rma] at r1; injection r1 with r1; subst r1
  have hle := dm_int_le_nat rma h1
  rw [r2, r3] at h3; injection h3 with h3
  rw [h2] at r4; injection r4 with r4
  exact ⟨by omega, h3, r4.symm⟩

theorem dm_db_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mm m1 m2 m3' : Mem} {os os1 : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {flush : BitVec IntKind.i32.bits} {bs : BitVec IntKind.u32.bits} {a : Nat}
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
    (hlf : (a = 0 ∧ MemMutRange m2 m3' dw.stBid 76 80 ∧
      readField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
      (a ≠ 0 ∧ m3' = m2)) :
    os1 = os ∧ DMStepIn prog gEnv m0 os0 mm m3' os sb soff dw ∧ m3'.blocks sb = m1.blocks sb := by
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
  obtain ⟨stblk2, hstb2, _, _⟩ := L12.2.1.owned_heap dw.stBid hstO
  have L23 : DMLocal prog gEnv m0 os0 m2 m3' os sb soff dw := by
    rcases hlf with ⟨_, hmut, hrd⟩ | ⟨_, rfl⟩
    · have hrdI : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
        unfold readIntField?; rw [hrd]; rfl
      have hinv3 := dm_inv_after_lastFlush h L12.2.1 hsbo hne hmut hrdI (by decide)
      have hTl := dm_lf_rf h hmut hstb2 hne
      exact dm_local_mut' "last_flush" L12.1 L12.2.1 hfresh hmut hinv3 hTl
        (dm_slack_lf L12.2.1 hTl (dm_lf_new1 hrd) L12.2.2.1) (by decide) (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTl _ (by decide)]; exact hw, hw0⟩)
    · exact dmt_local_refl L12.1 L12.2.1 L12.2.2.1
  have L13 := dmt_local_trans L12 L23
  obtain ⟨sblk, hsb, _⟩ := hsbp
  obtain ⟨sblk1, hsb1, _⟩ := dm_le_perm hleS hsb
  have hsb1s : (m1.blocks sb).isSome = true := by simp [hsb1]
  exact ⟨hos, dm_stepIn_local S1 L13 hsb1s hsbo hdO hdI,
    dmt_local_blk L13 hsb1s (fun e => hsbo (e ▸ hstO)) (fun e => hsbo (e ▸ hpbO))⟩

/-- The `m3` facts of the dispatch environment. -/
theorem dm_db_m3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {mm : Mem}
    (E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm) :
    sb ∉ dw.ownedList ∧ dw.stBid ≠ os.errnoBlk ∧ (m0.blocks dw.stBid).isNone = true ∧
    (∃ blk, m3.blocks sb = some blk ∧ blk.perm = .rw) ∧
    (∀ nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aO ≠ 0 ∧ Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
    (∀ nI aI nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aI = 0 ∨ (Readable m3 nI aI ∧ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
        SeparatedSlices nI aI nO aO)) ∧
    (∀ nI aI, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI → aI = 0 ∨ Readable m3 nI aI) ∧
    (∀ nI aI, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      aI = 0 ∨ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
    (∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0) := by
  obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut, _, hdw, hinv, hinv3, _, _⟩ := E
  subst hdw
  obtain ⟨hlib, sp, fl', hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hdd, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, _, _, _, hsbo, hfr, hm0, hsbe, hni, hai, hno0, hao0, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst dw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hob : ∀ x, x ≠ dw.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hS3 := hob sb hsbne
  have hno3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (readField?_congr_block _ hS3).trans hno0
  have hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO :=
    (readNatField?_congr_block _ hS3).trans hao0
  have hni3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (readField?_congr_block _ hS3).trans hni
  have hai3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hS3).trans hai
  have hAO : aO ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  obtain ⟨hwr3, hdj⟩ : Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    rcases hwro with h0 | ⟨⟨b, o, blk, rfl, hb, hp, hin⟩, hdj⟩
    · exact absurd h0 hAO
    · have hbne : b ≠ dw.stBid := fun e => hdj b rfl (Or.inl (by rw [e]; exact hstO))
      exact ⟨⟨b, o, blk, rfl, (hob b hbne).trans hb, hp, hin⟩, hdj⟩
  refine ⟨hsbo, by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw.stBid hstO).2, (hfr _ hstO).1, ?_, ?_, ?_, ?_, ?_,
    fun aO' h2 => by rw [hao3] at h2; injection h2 with h2; subst h2; exact hAO⟩
  · rcases htc with ⟨b, o, blk, hp', hb, hperm, _⟩; cases hp'; exact ⟨blk, hS3.trans hb, hperm⟩
  · intro nO' aO' h1 h2
    rw [hno3] at h1; injection h1 with h1; subst h1
    rw [hao3] at h2; injection h2 with h2; subst h2
    exact ⟨hAO, hwr3, hdj⟩
  · intro nI' aI' nO' aO' h1 h2 h3 h4
    rw [hni3] at h1; injection h1 with h1; subst h1
    rw [hai3] at h2; injection h2 with h2; subst h2
    rw [hno3] at h3; injection h3 with h3; subst h3
    rw [hao3] at h4; injection h4 with h4; subst h4
    rcases hrdi with h0 | ⟨hr, hdjI⟩
    · exact Or.inl h0
    · exact Or.inr ⟨readable_congr_dr (fun b hb => hob b (fun e => hdjI b hb (Or.inl (by rw [e]; exact hstO)))) hr,
        hdjI, hpb.1⟩
  · intro nI' aI' h1 h2
    rw [hni3] at h1; injection h1 with h1; subst h1
    rw [hai3] at h2; injection h2 with h2; subst h2
    rcases hrdi with h0 | ⟨hr, hdjI⟩
    · exact Or.inl h0
    right
    refine readable_congr_dr (fun b hb => hob b (fun e => hdjI b hb (Or.inl (by rw [e]; exact hstO)))) hr
  · intro nI' aI' h1 h2
    rw [hni3] at h1; injection h1 with h1; subst h1
    rw [hai3] at h2; injection h2 with h2; subst h2
    rcases hrdi with h0 | ⟨_, hdjI⟩
    · exact Or.inl h0
    · exact Or.inr hdjI

/-- The return-code facts of a block post, at the stream. -/
theorem dm_blk_r {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m1 : Mem} {os os1 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits}
    {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m1 os1) :
    ∃ aI1 aO1, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 ∧
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 ∧
      (bs.toInt = 0 → aO1 = 0 ∨ (aI1 = 0 ∧ flush.toInt = 0)) ∧ (bs.toInt = 2 → aO1 = 0) := by
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, hret, _, hinvA, _, _, _, _, _, _, _, _, t_ai, _, t_ao, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r2, _, r0, _⟩, _⟩ := hbp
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
  exact ⟨aI', aO', t_ai, t_ao, r0, r2⟩

/-- Named hypothesis (narrowed `DMDBRet`): the emit-tuple clause of `FrozenDeflatePostC` and the consumer clauses
`DeflateXCL` at the `need_more` / `finish_started` return. -/
def DMDBRetMeas {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3',
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → (bs.toNat = 0 ∨ bs.toNat = 2) →
    readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a →
    ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
      readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
     (a ≠ 0 ∧ m3' = m2)) →
    (∀ aI aI' aO aO' hd0,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 →
      hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      (aO' > 0 → Tuple5Le (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt)) ∧
      (aO' = 0 → aO ≥ 8 → Tuple5Lt (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt))) ∧
    DeflateXCL0 prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m3' lf

/-- Named hypothesis: the extra consumer clauses at the `need_more` / `finish_started` return
(proved: `dmDBRetXE_of`, from the block-post `sym_next` clause). -/
def DMDBRetXE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3',
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → (bs.toNat = 0 ∨ bs.toNat = 2) →
    readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a →
    ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
      readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
     (a ≠ 0 ∧ m3' = m2)) →
    DeflateMain.DeflateXExtraC prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m3'

theorem dmDBRet_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hM : DMDBRetMeas B)
    (hXE : DMDBRetXE B) : DMDBRet B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  have hM' := hM m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  have hXE' := hXE m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  obtain ⟨hsbo, hne, hfresh, hsbp3, hwr3, hin3, hrd3, hin3', hao3⟩ := dm_db_m3 E
  obtain ⟨_, _, f0, _, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
  subst hdw
  have hmidE := hd.1.errno
  obtain ⟨⟨hpo, _, hinvm, _⟩, _⟩ := hd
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
  obtain ⟨aI1, aO1, u_ai, u_ao, rb0, rb2⟩ := dm_blk_r hinvm hbp
  obtain ⟨hos, S, hsb⟩ := dm_db_step h hinvm hsbo hne hfresh hsbpm hobw hdO hdI hbp h2 hlf
  subst hos
  have v_ai : readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 :=
    (readNatField?_congr_block _ hsb).trans u_ai
  have v_ao : readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 :=
    (readNatField?_congr_block _ hsb).trans u_ao
  have hr0 : bs.toNat = 0 → bs.toInt = 0 := fun e => by have := dm_u32_toInt e (by decide); simpa using this
  have hr2 : bs.toNat = 2 → bs.toInt = 2 := fun e => by have := dm_u32_toInt e (by decide); simpa using this
  have hlf3 : ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt :=
    fun dw' hi => by
      have e := deflateStateInv_unique_de hinv3 hi; subst e; unfold readIntField?; rw [hrd]; simp
  refine ⟨⟨dm_compose_in 0 hpo hinv3 hwr3 hin3 hrd3 S ?_, DeflateXCL0.toL f0 hlf3 hM'.2⟩, hXE',
    fun he => S.errno (hmidE he)⟩
  intro aI aI' aO aO' wrap0 hd0 s_ai s_ao t_ai t_ao _ hgz
  rw [v_ai] at t_ai; injection t_ai with t_ai; subst t_ai
  rw [v_ao] at t_ao; injection t_ao with t_ao; subst t_ao
  have hAO := hao3 aO s_ao
  refine ⟨fun h0 => absurd h0 hAO, fun _ _ _ _ hpre _ => ?_,
    fun hn f0 f5 hlt => hM'.1 aI aI1 aO aO1 hd0 s_ai v_ai s_ao v_ao hgz hn f0 f5 hlt,
    fun _ _ _ _ _ heq _ => ?_⟩
  · rcases hb02 with e | e
    · rcases rb0 (hr0 e) with h0 | ⟨h0, hf⟩
      · right; omega
      · left
        rcases hpre with hp | hp | ⟨hp, _⟩
        · omega
        · rw [hf] at hp; cases hp
        · exact absurd hf hp
    · right; have := rb2 (hr2 e); omega
  · rcases hb02 with e | e
    · rcases rb0 (hr0 e) with h0 | ⟨h0, _⟩
      · omega
      · exact h0
    · have := rb2 (hr2 e); omega

/-- Named hypothesis (narrower than `DMDBRetMeas`): the emit-tuple clause, `DeflateProgressG` and
`DeflatePendingDrained` at the `need_more` / `finish_started` return (`DeflateNoFlushDrainsC` and
`DeflateRepeatIdleL` are proved by `dmDBRetMeas_of`). -/
def DMDBRetMeas2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3',
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → (bs.toNat = 0 ∨ bs.toNat = 2) →
    readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a →
    ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
      readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
     (a ≠ 0 ∧ m3' = m2)) →
    (∀ aI aI' aO aO' hd0,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 →
      hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      (aO' > 0 → Tuple5Le (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt)) ∧
      (aO' = 0 → aO ≥ 8 → Tuple5Lt (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt))) ∧
    DeflateProgressG prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3' ∧
    DeflateMain.DeflatePendingDrained prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m3'

theorem dmDBRetMeas_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hM : DMDBRetMeas2 B) :
    DMDBRetMeas B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  obtain ⟨hT, hP, hD⟩ := hM m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  obtain ⟨hsbo, hne, hfresh, hsbp3, hwr3, _, _, hin3', _⟩ := dm_db_m3 E
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdw, _, hinv3, hd, _⟩ := E
  subst hdw
  obtain ⟨⟨hpo, _, hinvm, _, _, hidle, _⟩, _⟩ := hd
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
  obtain ⟨aI1, aO1, u_ai, u_ao, rb0, rb2⟩ := dm_blk_r hinvm hbp
  obtain ⟨_, _, hsb⟩ := dm_db_step h hinvm hsbo hne hfresh hsbpm hobw hdO hdI hbp h2 hlf
  have v_ai : readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 :=
    (readNatField?_congr_block _ hsb).trans u_ai
  have v_ao : readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 :=
    (readNatField?_congr_block _ hsb).trans u_ao
  have hr0 : bs.toNat = 0 → bs.toInt = 0 := fun e => by have := dm_u32_toInt e (by decide); simpa using this
  have hr2 : bs.toNat = 2 → bs.toInt = 2 := fun e => by have := dm_u32_toInt e (by decide); simpa using this
  refine ⟨hT, fun sb' soff' fl r aI' aO' ha' _ _ _ _ h1 h2 h3 => ?_, hP,
    fun sb' soff' fl dw' aO ha' hi _ _ f4 hlf' hai' hpd _ _ => ?_, hD⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    rw [v_ai] at h1; injection h1 with h1; subst h1
    rw [v_ao] at h2; injection h2 with h2; subst h2
    rcases hb02 with e | e
    · rcases rb0 (hr0 e) with h0 | ⟨h0, _⟩
      · exact absurd h0 h3
      · exact h0
    · exact absurd (rb2 (hr2 e)) h3
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact (hidle hai' hlf' f4 hpd).elim

end Zlib.Proof.DeflateMain
