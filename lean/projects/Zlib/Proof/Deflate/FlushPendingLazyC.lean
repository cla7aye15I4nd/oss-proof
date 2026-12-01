import Zlib.Proof.Deflate.FlushPendingLazyB
import Zlib.Proof.Deflate.Reset.Flush

/-!
# `flush_pending` over `DeflateStateInvLazy`, part C (`Zlib.Proof.DeflateFlushPendingLazyC`): copy (suffix `Lz`) of
`DeflateResetFlush.flushPending_pos_post`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (BitStreamHeap BV16 deflateCoreLazy_bitStream_setup fd_pending
  internalStateSchemaComplete_of_init localEffect_tighten_of_framePreserved cmpOrd_gt_true cmpOrd_gt_false
  cmpOrd_eq_true cmpOrd_eq_false localEffect_of_mem_ext
  deflateStateInvLazy_congr_all stackSlotExt_deflateStateInvLazy stackSlotExt_deflateStateInvLazy_back
  stackSlotExt_drop_deflateStateInvLazy FramePreserved.dropBlks_step StackPostPreserved.dropBlks_step)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- The positive flush effect frames the union of stream and output slices,
including when both slices belong to the same allocation. -/
theorem flushPending_union_effect {m m' : Mem} {os : OSState}
    {sb ob st : BlockId} {slo shi olo ohi tlo thi : Nat} {S : BlockId → Prop}
    (h : LocalEffect m m' os os [(ob, olo, ohi), (sb, slo, shi), (st, tlo, thi)]
      S (fun _ => False) (fun _ => False))
    (hs : ¬ S sb) (hst : sb ≠ st) {blk : Block} (hb : m.blocks sb = some blk) :
    ∃ blk', m'.blocks sb = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ i, (i < slo ∨ shi ≤ i) → (ob = sb → i < olo ∨ ohi ≤ i) → blk'.bytes i = blk.bytes i := by
  obtain ⟨blk', hb', hm, hbytes⟩ := h.rangeFrame hb hs id
  refine ⟨blk', hb', hm, fun i hs' ho' => hbytes i ?_⟩
  rintro ⟨r, hr, hrb, hlo, hhi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · dsimp only at hrb hlo hhi
    have ho := ho' hrb
    omega
  · dsimp only at hlo hhi
    omega
  · exact hst hrb.symm

/-- A different stream slice in the same block is unchanged if it is separated
from both the target stream and the output. -/
theorem flushPending_preserves_other_slice {m m' : Mem} {os : OSState}
    {sb ob st : BlockId} {slo shi olo ohi tlo thi otherLo otherHi : Nat} {S : BlockId → Prop}
    (h : LocalEffect m m' os os [(ob, olo, ohi), (sb, slo, shi), (st, tlo, thi)]
      S (fun _ => False) (fun _ => False))
    (hs : ¬ S sb) (hst : sb ≠ st) {blk : Block} (hb : m.blocks sb = some blk)
    (hstream : otherHi ≤ slo ∨ shi ≤ otherLo)
    (hout : ob = sb → otherHi ≤ olo ∨ ohi ≤ otherLo) :
    ∃ blk', m'.blocks sb = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ i, otherLo ≤ i → i < otherHi → blk'.bytes i = blk.bytes i := by
  obtain ⟨blk', hb', hm, hbytes⟩ := flushPending_union_effect h hs hst hb
  refine ⟨blk', hb', hm, fun i hlo hhi => hbytes i ?_ ?_⟩
  · omega
  · intro heq
    have hout' := hout heq
    omega

/-- Every stream field read survives a disjoint output copy. -/
theorem flushPending_copy_stream_all {tags : TypeEnv} {m m' : Mem} {sb ob : BlockId}
    {soff ooff : Int64} {len : Nat} {vals : FieldVals}
    (hs : StructAt tags m sb soff zStreamSchema true vals)
    (complete : StructSchemaComplete tags zStreamSchema)
    (hoff : 0 ≤ ooff.toInt)
    (hmut : MemMutRange m m' ob ooff.toInt.toNat (ooff.toInt.toNat + len))
    (apart : sb ≠ ob ∨ ooff.toInt + len ≤ soff.toInt ∨ soff.toInt + 112 ≤ ooff.toInt) :
    ∀ fld, readField? tags m' (.ptr sb soff) "z_stream_s" fld =
      readField? tags m (.ptr sb soff) "z_stream_s" fld := by
  intro fld
  by_cases hne : sb ≠ ob
  · exact readField?_congr_block tags (hmut.2.1 sb hne)
  · have heq : sb = ob := Classical.not_not.mp hne
    subst ob
    have hpres : PreservesOutsideRange m m' sb ooff len := pres_of_memMut_dr hmut (by omega) (by omega)
    have hd : ooff.toInt + len ≤ soff.toInt ∨ soff.toInt + 112 ≤ ooff.toInt := by
      rcases apart with h | h
      · exact (hne h).elim
      · exact h
    cases hf : fieldLayout? tags (.structTy "z_stream_s") fld with
    | none => simp [readField?, hf]
    | some p =>
      obtain ⟨foff, fty⟩ := p
      obtain ⟨fd, hfd, hn, ho, ht⟩ := complete fld foff fty hf
      have hfits := (hs.layoutOK.fieldMeta hfd).2.1
      have hsz := (hs.layoutOK.fieldSizesAligns fd hfd).1
      obtain ⟨blk, hb, _, hin, _⟩ := hs.cell
      obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
      have hlim := blk.sizeLt
      rw [ptrDiffLimit_val] at hlim
      have hschema : zStreamSchema.size = 112 := rfl
      rw [hschema] at hfits hin
      subst ho
      subst ht
      exact hpres.readField?_outside tags hb hf (by omega) (by omega) (by omega)

/-- Assemble `FlushPendingPostLazyC` for the `len > 0` path. -/
theorem flushPending_pos_postLz {prog : Prog} {gEnv : Env} {m0 m m1 m2 mF : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {L : Nat}
    {ob : BlockId} {ooff : Int64} {availOut pend pd1 bv bv' po1 poF : Nat} {mb0 : BlockId → Prop}
    {v1 v1F v2F : FieldVals} {w1F w2F : List String}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInvLazy prog.tags gEnv m1 (.ptr sb soff) dw)
    (hsb' : sb ≠ dw.stBid ∧ sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid ∧ sb ≠ dw.pbufBid)
    (hob' : ob ≠ dw.stBid ∧ ob ≠ dw.winBid ∧ ob ≠ dw.prevBid ∧ ob ≠ dw.headBid ∧ ob ≠ dw.pbufBid)
    (hapart : ob ≠ sb ∨ ooff.toInt.toNat + L ≤ soff.toInt.toNat ∨
      soff.toInt.toNat + zStreamSchema.size ≤ ooff.toInt.toNat)
    (hsb1 : m1.blocks sb = m.blocks sb) (hob1 : m1.blocks ob = m.blocks ob)
    (hobk : ∃ obk, m.blocks ob = some obk ∧ obk.perm = .rw)
    (hsrw : ∃ sblk, m.blocks sb = some sblk ∧ sblk.perm = .rw)
    (r_no : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff))
    (r_ao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut)
    (hwr0 : Writable m (.ptr ob ooff) availOut)
    (hp0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hp1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some pd1)
    (hbv0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hbv1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv')
    (hbv_eq : bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv))
    (hp_eq : pd1 = pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0))
    (hbb_un : bv < 8 →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf")
    (hun1 : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hfp1 : FramePreserved m m1 (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)))
    (heff1 : LocalEffect m m1 os os [] mb0 (fun _ => False) (fun _ => False))
    (hbv'_lt : bv' < 8)
    (r4 : readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat po1)))
    (hpo_lt : po1 + pd1 < 2 ^ 63)
    (hlen : L = min pd1 availOut) (hlen_pos : 0 < L)
    (hmut_ob : MemMutRange m1 m2 ob ooff.toInt.toNat (ooff.toInt.toNat + L))
    (hread2 : Readable m2 (.ptr ob ooff) L)
    (hs1 : StructAt prog.tags m1 sb soff zStreamSchema true v1)
    (hm2_st : m2.blocks dw.stBid = m1.blocks dw.stBid)
    (hother2 : ∀ x, x ≠ ob → m2.blocks x = m1.blocks x)
    (fphF : FPH prog.tags m2 os mF sb soff dw.stBid v1F w1F v2F w2F)
    (hw1 : ∀ x ∈ w1F, x = "next_out" ∨ x = "total_out" ∨ x = "avail_out")
    (hw2 : ∀ x ∈ w2F, x = "pending_out" ∨ x = "pending")
    (hno_F : readField? prog.tags mF (.ptr sb soff) "z_stream_s" "next_out" =
      some (.ptr ob (Int64.ofInt (ooff.toInt + L))))
    (hao_F : readNatField? prog.tags mF (.ptr sb soff) "z_stream_s" "avail_out" = some (availOut - L))
    (hto_F : ∃ t, readNatField? prog.tags mF (.ptr sb soff) "z_stream_s" "total_out" = some t)
    (hpd_F : readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "pending" = some (pd1 - L))
    (hpo_F : readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat poF)))
    (hpoF0 : pd1 - L = 0 → poF = 0) (hpoF1 : pd1 - L ≠ 0 → poF = po1 + L) :
    FlushPendingPostLazyC prog gEnv m0 os0 m os [.ptr sb soff] .void mF os := by
  have hcomp_s := zStreamSchemaComplete_of_init h
  have hcomp_d := internalStateSchemaComplete_of_init h
  have hL_ao : L ≤ availOut := by rw [hlen]; exact Nat.min_le_right _ _
  have hL_pd : L ≤ pd1 := by rw [hlen]; exact Nat.min_le_left _ _
  have hoff0 : 0 ≤ ooff.toInt := by
    rcases hwr0 with ⟨_, _, _, hp, _, _, hin⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hsoff0 : 0 ≤ soff.toInt := by
    obtain ⟨_, _, _, hin, _⟩ := hs1.cell; exact (inBounds_iff.mp hin).1
  have hsep : sb ≠ ob ∨ ooff.toInt + L ≤ soff.toInt ∨ soff.toInt + 112 ≤ ooff.toInt := by
    rcases hapart with hne | h1 | h2
    · exact Or.inl hne.symm
    · right; left; omega
    · right; right
      have hsz : zStreamSchema.size = 112 := rfl
      rw [hsz] at h2
      omega
  have hcopy := flushPending_copy_stream_all hs1 hcomp_s hoff0 hmut_ob hsep

  have hst_pb : dw.stBid ≠ dw.pbufBid := Zlib.Proof.TreesCore.DeflateStateInvCoreLazy.stBid_ne_pbufBid hinv.1
  -- block-level frames
  have hFo : ∀ x, (m2.blocks x).isSome = true → x ≠ sb → x ≠ dw.stBid → mF.blocks x = m2.blocks x :=
    fun x hx h1 h2 => fphF.other hx h1 h2
  have hsome1 : ∀ x, (m1.blocks x).isSome = true → (m2.blocks x).isSome = true := by
    intro x hx
    by_cases hxo : x = ob
    · subst hxo; obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨blk', hb', _⟩ := hmut_ob.2.2 blk hb; simp [hb']
    · rw [hother2 x hxo]; exact hx
  have hown1 : ∀ x, x = dw.winBid ∨ x = dw.prevBid ∨ x = dw.headBid ∨ x = dw.pbufBid →
      mF.blocks x = m1.blocks x := by
    intro x hx
    have hxo : x ≠ ob := by rcases hx with rfl | rfl | rfl | rfl <;> intro e <;> simp_all
    have hxs : x ≠ sb := by rcases hx with rfl | rfl | rfl | rfl <;> intro e <;> simp_all
    have hxt : x ≠ dw.stBid := by
      have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hinv.1.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hx with rfl | rfl | rfl | rfl <;> intro e
      · exact hnd.1.1 e.symm
      · exact hnd.1.2.1 e.symm
      · exact hnd.1.2.2.1 e.symm
      · exact hnd.1.2.2.2 e.symm
    obtain ⟨blk, hb, _⟩ := hinv1.1.owned_heap x (by
      rcases hx with rfl | rfl | rfl | rfl <;> simp [DeflateWitness.ownedList])
    exact (hFo x (hsome1 x (by simp [hb])) hxs hxt).trans (hother2 x hxo)
  have hchain1 : ∀ fld, fld ∉ w1F →
      readField? prog.tags mF (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    fun fld hnw => (fphF.readField1 hcomp_s hnw).trans
      ((hcopy fld).trans (readField?_congr_block prog.tags hsb1))
  have hchain1m1 : ∀ fld, fld ∉ w1F →
      readField? prog.tags mF (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld :=
    fun fld hnw => (fphF.readField1 hcomp_s hnw).trans (hcopy fld)
  have hchain2 : ∀ fld, fld ∉ w2F →
      readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnw => (fphF.readField2 hcomp_d hnw).trans (readField?_congr_block prog.tags hm2_st)
  have hnw1 : ∀ fld, fld ≠ "next_out" → fld ≠ "total_out" → fld ≠ "avail_out" → fld ∉ w1F :=
    fun fld h1 h2 h3 hm => by rcases hw1 fld hm with e | e | e <;> contradiction
  have hnw2 : ∀ fld, fld ≠ "pending_out" → fld ≠ "pending" → fld ∉ w2F :=
    fun fld h1 h2 hm => by rcases hw2 fld hm with e | e <;> contradiction
  -- bi_valid in `m1`
  rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1', pd1', sn, se, ol, sl, mt, bb_, bvx, bu, pblk,
      r1, r2, r3, r4', r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hbvx : bvx.toNat = bv' :=
    Option.some.inj ((readNatField?_of_readIntField?_nonneg r13 k7).symm.trans hbv1)
  have hpo_eq : po1' = po1 := by
    rw [r4'] at r4
    have h0 := congrArg Int64.toInt (Val.ptr.inj (Option.some.inj r4)).2
    rw [int64_ofNat_toInt_dw (by omega), int64_ofNat_toInt_dw (by omega)] at h0
    omega
  subst hpo_eq
  have hpd_eq : pd1' = pd1 := Option.some.inj (r5.symm.trans hp1)
  subst hpd_eq
  -- invariant in `mF`
  have hinvF : DeflateStateInvLazy prog.tags gEnv mF (.ptr sb soff) dw := by
    refine deflateStateInv_pending_frameLz (pOutOff' := poF) (pending' := pd1' - L) hinv1
      (hchain1m1 "state" (hnw1 _ (by decide) (by decide) (by decide)))
      (hchain1m1 "zalloc" (hnw1 _ (by decide) (by decide) (by decide)))
      (hchain1m1 "zfree" (hnw1 _ (by decide) (by decide) (by decide)))
      (hchain1m1 "opaque" (hnw1 _ (by decide) (by decide) (by decide)))
      (by unfold readNatField?; rw [hchain1m1 "adler" (hnw1 _ (by decide) (by decide) (by decide))])
      (hown1 _ (Or.inl rfl)) (hown1 _ (Or.inr (Or.inl rfl))) (hown1 _ (Or.inr (Or.inr (Or.inl rfl))))
      (hown1 _ (Or.inr (Or.inr (Or.inr rfl)))) ?_ ?_ ?_
      ⟨po1', pd1', bvx, r4', r5, r13, by omega, by omega, by omega, hpoF0,
        fun hne => by have := hpoF1 hne; omega⟩ hpo_F hpd_F
    · intro s0 hs0
      have hs0' : m2.blocks dw.stBid = some s0 := hm2_st.trans hs0
      obtain ⟨s1, hs1, e1, e2, e3, e4, _⟩ := fphF.p2.1 s0 hs0'
      exact ⟨s1, hs1, e1, e2, e3, e4⟩
    · intro fld hfld
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hfld
      exact hchain2 fld (hnw2 fld hfld.2 hfld.1)
    · intro off ty h212 h5968
      obtain ⟨s0, hs0⟩ : ∃ s0, m2.blocks dw.stBid = some s0 := by
        obtain ⟨s0, hs0, _⟩ := hinv1.1.2.1; exact ⟨s0, hm2_st.trans hs0⟩
      have hofs : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt_dw (by omega)
      rw [fphF.p2.readVal_outside prog.tags hs0 (by rw [hofs]; omega)
        (Or.inr (by rw [hofs, show (32 : Int64).toInt = 32 from rfl]; omega))]
      exact readVal_eq_of_blocks_eq prog.tags hm2_st _ _
  -- local effect `m → mF`
  have heffA := localEffect_tighten_of_framePreserved heff1 hfp1
  have heffB : LocalEffect m1 m2 os os [(ob, ooff.toInt.toNat, ooff.toInt.toNat + L)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.of_memMutRange hmut_ob (by
      obtain ⟨obk, hob, _⟩ := hobk; rw [hob1, hob]; rfl)
  let mrAll : List (BlockId × Nat × Nat) :=
    [(ob, ooff.toInt.toNat, ooff.toInt.toNat + L),
     (sb, soff.toInt.toNat, soff.toInt.toNat + zStreamSchema.size),
     (dw.stBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + internalStateSchema.size)]
  let S : BlockId → Prop := fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)
  have heffAB : LocalEffect m m2 os os mrAll S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heffA heffB
      (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
      (fun _ _ => inMut_sub_dr (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [mrAll]))
      (fun _ h => False.elim (touchesBlock_nil _ h))
      (fun _ => touches_sub_dr (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [mrAll]))
      (fun _ h => h) (fun _ h => False.elim h)
  have heffAll : LocalEffect m mF os os mrAll S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heffAB fphF.sh.eff
      (fun _ _ h => h)
      (fun _ _ => inMut_sub_dr (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                   rcases hr with rfl | rfl <;> simp [mrAll]))
      (fun _ h => h)
      (fun _ => touches_sub_dr (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                   rcases hr with rfl | rfl <;> simp [mrAll]))
      (fun _ h => h) (fun _ h => False.elim h)
  have htouch : ∀ b, (TouchesBlock mrAll b ∨ S b) →
      b = sb ∨ b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid) ∨ (min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut > 0 ∧
        PtrBlock (.ptr ob ooff) = some b) := by
    intro b hb
    rcases hb with ⟨r, hr, hrb⟩ | hS
    · simp only [mrAll, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only at hrb <;> subst hrb
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [← hp_eq, ← hlen]; exact hlen_pos, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (hS.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hlib_F : LibGlobalsOk prog gEnv m0 os0 mF os := by
    have heff1F : LocalEffect m1 mF os os mrAll (fun _ => False) (fun _ => False) (fun _ => False) :=
      LocalEffect.trans_noAlloc heffB fphF.sh.eff
        (fun _ _ => inMut_sub_dr (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [mrAll]))
        (fun _ _ => inMut_sub_dr (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                     rcases hr with rfl | rfl <;> simp [mrAll]))
        (fun _ => touches_sub_dr (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [mrAll]))
        (fun _ => touches_sub_dr (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                     rcases hr with rfl | rfl <;> simp [mrAll]))
        (fun _ h => h) (fun _ h => h)
    refine LocalEffect.to_libGlobalsOk hlib1 heff1F (fun x hm0x hne => ⟨?_, id, id⟩)
    rintro ⟨r, hr, hrx⟩
    obtain ⟨blk0, hblk0⟩ := Option.isSome_iff_exists.mp hm0x
    have hro0 := hlib1.2.1.1 x blk0 hblk0 hne
    have hm_x := (hlib1.2.2.roGlobals x hm0x hne).trans hblk0
    simp only [mrAll, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only at hrx <;> subst hrx
    · obtain ⟨obk, hob, hop⟩ := hobk; rw [hob1, hob] at hm_x; cases hm_x; rw [hop] at hro0; cases hro0.1
    · obtain ⟨sblk, hsb0, hsp⟩ := hsrw; rw [hsb1, hsb0] at hm_x; cases hm_x; rw [hsp] at hro0; cases hro0.1
    · obtain ⟨s0, hs0, _, hsp, _⟩ := hinv1.1.2.1; rw [hs0] at hm_x; cases hm_x; rw [hsp] at hro0; cases hro0.1
  have hlenE : min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut = L := by
    rw [← hp_eq, ← hlen]
  have hob_F (hne : ob ≠ sb) : mF.blocks ob = m2.blocks ob := by
    obtain ⟨blk2, hb2, _⟩ : ∃ blk2, m2.blocks ob = some blk2 ∧ True := by
      rcases hread2 with ⟨_, _, blk2, hp, hb2, _⟩; cases hp; exact ⟨blk2, hb2, trivial⟩
    exact hFo ob (by simp [hb2]) hne hob'.1
  have hmetaF : PreservesBlockMeta m2 mF ob := by
    intro blk hb
    obtain ⟨blk', hb', hm, _⟩ := fphF.sh.eff.rangeFrame hb id id
    exact ⟨blk', hb', hm⟩
  have hreadF : Readable mF (.ptr ob ooff) L := by
    by_cases hne : ob ≠ sb
    · rcases hread2 with ⟨_, _, blk, hp, hb, hin, hby⟩; cases hp
      exact ⟨ob, ooff, blk, rfl, (hob_F hne).trans hb, hin, hby⟩
    · have heq : ob = sb := Classical.not_not.mp hne
      subst ob
      have hap : ooff.toInt + L ≤ soff.toInt ∨ soff.toInt + 112 ≤ ooff.toInt := by
        rcases hsep with h | h
        · exact (h rfl).elim
        · exact h
      exact fphF.p1.readable_outside hread2 hap
  have herrK : ErrnoReadable m os → ErrnoReadable mF os := by
    intro h0
    obtain ⟨eblk, heb, _, _, _, hek⟩ := hlib1.2.2.errnoValid
    have hne_st : os.errnoBlk ≠ dw.stBid := fun he => by
      obtain ⟨b0, hb0, hk0, _⟩ := hinv1.1.2.1
      rw [← he, heb] at hb0; cases hb0; rw [hek] at hk0; cases hk0
    have hne_pb : os.errnoBlk ≠ dw.pbufBid := fun he => by
      obtain ⟨b0, hb0, hk0, _⟩ := hinv1.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
      rw [← he, heb] at hb0; cases hb0; rw [hek] at hk0; cases hk0
    have hne_sb : os.errnoBlk ≠ sb := fun he => by
      obtain ⟨sblk, hsF, _, hin, _⟩ := fphF.sh.s1.cell
      obtain ⟨eF, hebF, heszF, _⟩ := hlib_F.2.2.errnoValid
      rw [← he, hebF] at hsF; cases hsF
      have h1 := inBounds_iff.mp hin
      have h112 : zStreamSchema.size = 112 := rfl
      omega
    have hs0 : (m.blocks os.errnoBlk).isSome = true := by obtain ⟨b, hb, _⟩ := h0; rw [hb]; rfl
    have h1 : ErrnoReadable m1 os :=
      h0.congr (hfp1.1 _ hs0 (fun hA => hA.elim hne_st (fun h => hne_pb h.2)))
    have h2 : ErrnoReadable m2 os := h1.step_range hother2
      (fun blk hb => let ⟨b', hb', _, hby⟩ := hmut_ob.2.2 blk hb; ⟨b', hb', hby⟩)
      (fun _ => BytesConcAt.of_readable hread2)
    have hs2 : (m2.blocks os.errnoBlk).isSome = true := by obtain ⟨b, hb, _⟩ := h2; rw [hb]; rfl
    exact h2.congr (hFo _ hs2 hne_sb hne_st)
  refine ⟨⟨rfl, rfl, hlib_F, .ptr sb soff, sb, soff, dw, .ptr ob ooff, .ptr ob (Int64.ofInt (ooff.toInt + L)),
    availOut, availOut - L, pend, pd1' - L, bv, bv', rfl, rfl, hinv, hinvF, ?_, ?_, ?_,
    r_no, r_ao, hno_F, hao_F, hp0, hpd_F, hbv0,
    (by unfold readNatField?; rw [hchain2 "bi_valid" (hnw2 _ (by decide) (by decide))]; exact hbv1),
    hbv_eq,
    fun hlt => (hchain2 "bi_buf" (hnw2 _ (by decide) (by decide))).trans (hbb_un hlt), ?_⟩,
    sb, soff, dw, .ptr ob ooff, availOut, pend, bv, mrAll, S, rfl, hinv, r_no, r_ao, hp0, hbv0, heffAll, ?_, herrK⟩
  · rintro ⟨⟨ti, hti⟩, _, ⟨ad, had⟩, ⟨dt, hdt⟩⟩
    refine ⟨⟨ti, ?_⟩, hto_F, ⟨ad, ?_⟩, ⟨dt, ?_⟩⟩
    · unfold readNatField? at hti ⊢; rw [hchain1 "total_in" (hnw1 _ (by decide) (by decide) (by decide))]; exact hti
    · unfold readNatField? at had ⊢; rw [hchain1 "adler" (hnw1 _ (by decide) (by decide) (by decide))]; exact had
    · unfold readIntField? at hdt ⊢; rw [hchain1 "data_type" (hnw1 _ (by decide) (by decide) (by decide))]; exact hdt
  · intro fld hfld
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
    refine hchain1 fld (hnw1 fld ?_ ?_ ?_) <;> rcases hfld with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro fld hfld
    have hn : fld ≠ "pending" ∧ fld ≠ "pending_out" ∧ fld ≠ "bi_buf" ∧ fld ≠ "bi_valid" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hfld; exact hfld
    refine (hchain2 fld (hnw2 fld hn.2.1 hn.1)).trans (hun1 fld ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hn.2.2.1, hn.2.2.2, hn.1⟩
  · dsimp only
    rw [hlenE]
    refine ⟨rfl, by rw [hp_eq], fun hz => by rw [hpo_F, hpoF0 hz]; rfl, fun hz => absurd hz (by omega),
      fun _ => ⟨ob, ooff, rfl, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, LocalEffect.to_noHeapLeak heffAll (fun _ h => h.elim)⟩
    · exact hreadF
    · intro hne
      exact ((PreservesOutsideRange.of_blocks_eq hob1).trans
        (pres_of_memMut_dr hmut_ob (by omega) (by omega))).trans (PreservesOutsideRange.of_blocks_eq (hob_F hne.symm))
    · by_cases hz : availOut - L = 0
      · exact Or.inl hz
      · right
        have hw := writable_advance_dr hwr0 hL_ao
        rcases hw with ⟨_, _, blk, hp, hb, hperm, hin⟩; cases hp
        have hbm1 : m1.blocks ob = some blk := hob1.trans hb
        obtain ⟨blk2, hb2, hm2, _⟩ := hmut_ob.2.2 blk hbm1
        obtain ⟨blkF, hbF, hsiz, _, hpermF, _, _⟩ := hmetaF blk2 hb2
        refine ⟨ob, _, blkF, rfl, hbF, hpermF.trans (hm2.2.2.1.trans hperm), ?_⟩
        rw [inBounds_iff] at hin ⊢; rw [hsiz, hm2.1]; exact hin
    · intro hguard
      have hob_sb : ob ≠ sb := by
        rcases hguard with hz | hn
        · omega
        · simpa [PtrBlock] using hn
      have hsS : ¬ S sb := by
        intro hs
        rcases hs with hs | ⟨_, hs⟩
        · exact hsb'.1 hs
        · exact hsb'.2.2.2.2 hs
      have hsoff : 0 ≤ soff.toInt := by
        obtain ⟨_, _, _, hin, _⟩ := fphF.sh.s1.cell
        exact (inBounds_iff.mp hin).1
      refine ⟨?_, ?_⟩
      · intro blk hb
        obtain ⟨blk', hb', hm, _⟩ := flushPending_union_effect heffAll hsS hsb'.1 hb
        exact ⟨blk', hb', hm⟩
      · intro blk hb
        obtain ⟨blk', hb', _, hby⟩ := flushPending_union_effect heffAll hsS hsb'.1 hb
        refine ⟨blk', hb', fun i hi => hby i ?_ (fun heq => (hob_sb heq).elim)⟩
        have : zStreamSchema.size = 112 := rfl
        omega
    · intro ob' ooff' heq _ hsame
      injection heq with h1 h2
      subst ob'; subst ooff'
      have hsS : ¬ S sb := by
        intro hs
        rcases hs with hs | ⟨_, hs⟩
        · exact hsb'.1 hs
        · exact hsb'.2.2.2.2 hs
      have hsoff : 0 ≤ soff.toInt := hsoff0
      refine ⟨?_, ?_⟩
      · intro blk hb
        obtain ⟨blk', hb', hm, _⟩ := flushPending_union_effect heffAll hsS hsb'.1 hb
        exact ⟨blk', hb', hm⟩
      · intro blk hb
        obtain ⟨blk', hb', _, hby⟩ := flushPending_union_effect heffAll hsS hsb'.1 hb
        refine ⟨blk', hb', fun i hi hj => hby i ?_ ?_⟩
        · have hsz : zStreamSchema.size = 112 := rfl
          omega
        · intro _
          omega
    · refine LocalEffect.to_framePreserved heffAll (fun b _ hna => ?_) (fun _ _ _ => id)
      refine ⟨fun ht => hna ?_, fun hs => hna ?_, id⟩
      · rcases htouch b (Or.inl ht) with h | h | h | ⟨_, hp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨by rw [← hlenE] at hlen_pos; omega, hp⟩))
      · rcases hs with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · refine ⟨heffAll.1, fun b blk hb hk => ?_⟩
      by_cases hT : TouchesBlock mrAll b ∨ S b
      · obtain ⟨blk', hb', hmeta, _⟩ := heffAll.2.2.2.1 b blk hb hT id
        refine ⟨fun hn => ?_, blk', hb', hmeta.2.2.2.1.trans hk⟩
        exfalso
        rcases htouch b hT with h | h | h | ⟨_, hp⟩
        · exact hn (Or.inl h)
        · subst h; obtain ⟨s0, hs0, hk0, _⟩ := hinv.1.2.1; rw [hs0] at hb; cases hb; rw [hk] at hk0; cases hk0
        · rcases h with ⟨_, rfl⟩
          obtain ⟨p0, hp0', hk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
          rw [hp0'] at hb; cases hb; rw [hk] at hk0; cases hk0
        · exact hn (Or.inr ⟨by rw [← hlenE] at hlen_pos; omega, hp⟩)
      · have := heffAll.2.2.1 b (by simp [hb]) (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h)) id
        exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  · try dsimp only
    intro b hb
    rcases htouch b hb with h | h | h | ⟨_, hp⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, hp⟩))

end Zlib.Proof
