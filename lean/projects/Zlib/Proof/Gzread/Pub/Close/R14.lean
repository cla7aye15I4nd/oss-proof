import Zlib.Proof.Gzread.Pub.Close.R13
import Zlib.Proof.Gzread.Look.CopyNe
import Zlib.Proof.Gzread.StrmLayout
import Zlib.Proof.Gzread.Look.Init2Pre

/-! # `gzclose_r` semantics: the whole chain `GzrpCloseRSem` (`Zlib.Proof.GzreadPubCloseR14`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrp_disj {l1 l2 : List BlockId} (h : (l1 ++ l2).Nodup) {a : BlockId}
    (h1 : a ∈ l1) (h2 : a ∈ l2) : False := by
  have hd := (List.nodup_append.mp h).2.2
  first | exact hd h1 h2 | exact hd a h1 a h2 rfl

theorem gzrp_rf_i32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    readField? tags m (.ptr b off) stTag fld = some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok hty hf hfty hri
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readIntField? at hri; rw [hrf] at hri; cases hri
  | some v => rw [readVal_of_readField?_schema hok hty hf hrf] at hrv; rw [hrv]

theorem gzrp_rf_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨_, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readNatField? at hrn; rw [hrf] at hrn; cases hrn
  | some v => rw [readVal_of_readField?_schema hok hty hf hrf] at hrv; rw [hrv]

theorem gzrp_readInt_of_rf {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {v : BitVec 32}
    (h : readField? tags m p st fld = some (.int .i32 v)) : readIntField? tags m p st fld = some v.toInt := by
  unfold readIntField?; rw [h]; rfl

/-- `gzclose_r`'s semantic chain, for any `free` / `close` contracts with the libc pre/posts. -/
theorem gzrp_closeR_sem {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} {userWrite : BlockSet} (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {cf cc : CallContract} (hpref : cf.pre = C99.Proof.VCGen.FreePre) (hprec : cc.pre = ClosePre) :
    GzrpCloseRSem prog gEnv m0 os0 hi.inflateEnd.spec.toCallContract cf cc := by
  intro m os v owned gw hInv hhas hgw hmode
  obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, _, hfresh0⟩ := hInv.lookup_gz hhas
  have e0 : gw0 = gw := GzStateInvBase.gzr_witness_unique hi0 hgw hb0 (by rw [hb0]; exact hmode)
  have hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList := e0 ▸ hfresh0
  have hlib := hInv.toLibGlobalsOk
  have hI := h
  have hgw' := hgw
  rcases hgw' with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb, hpk, hpp, _, _⟩, hplen, hpath_f⟩, hmsg_m,
    mode, fdI, size, want, _, _, _, _, _, _, err, _, _, f1, f2, f3, f4, _, _, _, _, _, _, f11, _, _,
    _, b2, _, b4, b5, _, _, _, _, _, _, _, hsz0, hread, _⟩
  rw [hmode] at f1; cases f1
  have hok := gzStateLayoutOK_of_init h
  have herrF := gzrp_rf_i32 hok rfl (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) rfl f11
  have hfdF := gzrp_rf_i32 hok rfl (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _) rfl f2
  have hszF := gzrp_rf_u32 hok rfl (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl f3
  have herrEq : (BitVec.ofInt IntKind.i32.bits err).toInt = err := by
    have := gzrp_readInt_of_rf herrF; rw [f11] at this; injection this with e; exact e.symm
  have hb2' : gw.msg?.isSome = true → (BitVec.ofInt 32 err).toInt ≠ -4 := fun hs => by
    have := b2.1 hs; rw [show (BitVec.ofInt 32 err).toInt = err from herrEq]; exact this
  have hmsgN : gw.msg? = none → readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some .null := fun hm => by
    rw [hm] at hmsg_m; exact hmsg_m
  have hmsgS : ∀ mb, gw.msg? = some mb → readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0) ∧
      ∃ mblk, m.blocks mb = some mblk ∧ mblk.kind = .heap ∧ mblk.perm = .rw ∧ ∃ mlen, m.strlenAt mb 0 = some mlen :=
    fun mb hm => by
      rw [hm] at hmsg_m
      obtain ⟨ml, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg_m
      exact ⟨hmf, mblk, hmb, hmk, hmp, ml, hml⟩
  have hpathB : ∃ pblk, m.blocks gw.pathBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
      ∃ plen, m.strlenAt gw.pathBid 0 = some plen := ⟨pblk, hpb, hpk, hpp, plen, hplen⟩
  have hsz32 : size < 2 ^ 32 := by rcases b5 with h0 | h0 <;> omega
  refine ⟨_, _, (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (readVal_of_readField?_schema hok rfl (by gz_schema_field_tac) hszF), by simp [FieldVals.set]; rfl,
    fun hw => ?_, fun hw => ?_⟩
  · -- `size == 0`
    have hs0 : size = 0 := by
      have := congrArg BitVec.toNat hw
      simp at this
      simp only [IntKind.bits, Nat.reducePow] at this; omega
    subst hs0
    obtain ⟨hin0, hout0, hst0, _⟩ := hsz0 rfl
    exact gzrp_closeR_J h hpref hprec hlib hgw hmode hfresh hpath_f hpathB herrF hmsgN hmsgS hb2' hfdF
      (GzrpEff.refl gw m os) (GzrpGzFrame.refl hgz_blk) (fun _ _ => rfl)
      (fun b hb => by simp [hin0, hout0, hst0, GzWitness.streamOwnedList] at hb)
  · -- `size != 0`: `inflateEnd(&state->strm); free(state->out); free(state->in);`
    have hpos : 0 < size := by
      rcases Nat.eq_zero_or_pos size with h0 | h0
      · subst h0; exact absurd rfl hw
      · exact h0
    obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, hin, hout, hst, hib, hik, _, _, _, hinF, hob, hok', _, _, _,
      houtF, hisi, _⟩ := hread ⟨hpos, rfl⟩
    have hgzO : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    have hpaO : gw.pathBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    have herr0 : os.errnoBlk = os0.errnoBlk := hlib.2.2.errnoBlkEq
    have hne_err : ∀ b ∈ gw.ownedList, b ≠ os.errnoBlk := fun b hb => by rw [herr0]; exact (hfresh b hb).2
    have hiwS : ∀ b ∈ iw.ownedList, b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? :=
      fun b hb => by simp [hst, GzWitness.streamOwnedList, hb]
    have hinS : inBid ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by simp [hin]
    have houS : outBid ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by simp [hout]
    have hgz_niw : gw.gzBid ∉ iw.ownedList := fun hm => (gw_owned_other_ne hnd (hiwS _ hm)).2.1 rfl
    have hob_niw : outBid ∉ iw.ownedList := fun hm =>
      Zlib.Proof.Gzread.gzr_ne_out_stream hnd hout (b := outBid) (by simp [hst, GzWitness.streamOwnedList, hm]) rfl
    have hib_niw : inBid ∉ iw.ownedList := fun hm => by
      simp only [GzWitness.ownedList] at hnd
      exact gzrp_disj hnd (a := inBid) (by simp [hin]) (by simp [hst, GzWitness.streamOwnedList, hm])
    have hib_ob : inBid ≠ outBid := Zlib.Proof.Gzread.gzr_ne_out_pre hnd hout (by simp [hin])
    have hpa_niw : gw.pathBid ∉ iw.ownedList := fun hm => by
      simp only [GzWitness.ownedList] at hnd
      exact gzrp_disj hnd (a := gw.pathBid) (by simp) (by simp [hst, GzWitness.streamOwnedList, hm])
    have hpa_ob : gw.pathBid ≠ outBid := Zlib.Proof.Gzread.gzr_ne_out_pre hnd hout (by simp)
    have hpa_ib : gw.pathBid ≠ inBid := fun he => by
      simp only [GzWitness.ownedList] at hnd
      exact gzrp_disj (List.nodup_append.mp (List.nodup_append.mp hnd).1).1 (a := gw.pathBid) (by simp)
        (by simp [hin, he])
    have hpa_gz : gw.pathBid ≠ gw.gzBid := fun heq => by
      dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
    -- the blocks kept by the three calls: path, msg
    have hK : ∀ b, (b = gw.pathBid ∨ gw.msg? = some b) →
        b ≠ gw.gzBid ∧ b ∉ iw.ownedList ∧ b ≠ outBid ∧ b ≠ inBid ∧ b ≠ os.errnoBlk := by
      rintro b (rfl | hm)
      · exact ⟨hpa_gz, hpa_niw, hpa_ob, hpa_ib, hne_err _ hpaO⟩
      · refine ⟨fun he => ?_, fun hb => ?_, fun he => ?_, fun he => ?_,
          hne_err _ (by simp [GzWitness.ownedList, hm])⟩
        · subst he; dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [hm])
        · exact Zlib.Proof.Gzread.gzr_ne_msg_tail hnd hm (hiwS b hb) rfl
        · exact Zlib.Proof.Gzread.gzr_ne_msg_tail hnd hm houS he.symm
        · exact Zlib.Proof.Gzread.gzr_ne_msg_tail hnd hm hinS he.symm
    have htc : TypedCell prog.tags m (.ptr gw.gzBid 136) (.structTy "z_stream_s") :=
      Zlib.Proof.gzL_structAt_typedCell_zStream (gzStrm_structAt h
        (gzState_to_structAt_empty h hgz_blk hpath_f))
    refine ⟨?_, fun rv1 m1 os1 hpo1 => ?_⟩
    · show hi.inflateEnd.spec.pre m os [.ptr gw.gzBid 136]
      rw [hi.inflateEnd.pre_eq]
      exact ⟨hlib, _, gw.gzBid, 136, iw, rfl, rfl, htc, hisi, hgz_niw,
        fun b hb => hfresh b (by simp [GzWitness.ownedList, hst, GzWitness.streamOwnedList, hb])⟩
    change hi.inflateEnd.spec.post m os [.ptr gw.gzBid 136] rv1 m1 os1 at hpo1
    rw [hi.inflateEnd.post_eq] at hpo1
    obtain ⟨_, sb, soff, iw1, hargs1, hisi1, LE1⟩ := hpo1
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs1
    obtain ⟨rfl, rfl⟩ := hargs1
    have e1 : iw1 = iw := InflateStateInv.gzr_witness_unique hisi1 hisi
    subst iw1
    have hos1 : os1 = os := LE1.2.1
    subst os1
    have heff1 := LE1.to_osLocalEffect
    have h136 : (136 : Int64).toInt.toNat = 136 := by decide
    have hmr1 : ∀ r ∈ [((gw.gzBid : BlockId), (136 : Int64).toInt.toNat, (136 : Int64).toInt.toNat + 112)],
        r.1 = gw.gzBid := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl
    have E1 := (GzrpEff.refl gw m os).step heff1 (fun b hb => by
        rcases hb with ⟨r, hr, hrb⟩ | hb
        · rw [← hrb, hmr1 r hr]; exact hgzO
        · exact (hb : False).elim)
      (fun b (hb : b ∈ iw.ownedList) => by simp [GzWitness.ownedList, hst, GzWitness.streamOwnedList, hb])
      (fun _ h => h) rfl rfl
    have F1 := (GzrpGzFrame.refl (tags := prog.tags) (L := 136) hgz_blk).step h heff1 (hne_err _ hgzO) hgz_niw
      (fun _ => rfl) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; rw [h136]; exact Nat.le_refl _)
    have hkeep1 : ∀ b, b ≠ gw.gzBid → b ∉ iw.ownedList → b ≠ os.errnoBlk → (m.blocks b).isSome = true →
        m1.blocks b = m.blocks b := fun b h1 h2 h3 hs =>
      heff1.2.2.2.2.1 b hs (fun ⟨r, hr, hrb⟩ => h1 (hrb.symm.trans (hmr1 r hr))) id h2 h3 (fun _ => rfl)
    have hob1 : m1.blocks outBid = some outBlk := by
      rw [hkeep1 _ (gw_owned_other_ne hnd houS).2.1 hob_niw (hne_err _ (gw_owned_other_ne hnd houS).1) (by simp [hob])]
      exact hob
    have hib1 : m1.blocks inBid = some inBlk := by
      rw [hkeep1 _ (gw_owned_other_ne hnd hinS).2.1 hib_niw (hne_err _ (gw_owned_other_ne hnd hinS).1) (by simp [hib])]
      exact hib
    have hiwG1 : ∀ b ∈ iw.ownedList, GzrpGone m1 b := fun b hb => by
      obtain ⟨blk, hb0, _, hn⟩ := heff1.2.2.2.2.2.2.2.1 b hb
      exact ⟨hn, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb0) heff1.1⟩
    refine ⟨_, .ptr outBid 0, gzrp_structAt_of_frame h F1 hpath_f
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) (by decide) (by decide) houtF,
      by simp [FieldVals.set], Or.inr ⟨outBid, rfl⟩,
      by rw [hpref]; exact Or.inr ⟨outBid, rfl, outBlk, hob1, hok'⟩, fun rv2 m2 os2 hpo2 => ?_⟩
    obtain ⟨_, hos2, hnb2, _, hfp2⟩ := hpo2
    subst os2
    obtain ⟨hon2, hoo2⟩ := hfp2 outBid rfl
    have heff2 := OSLocalEffect.of_free_heap (os := os) hnb2 hob1 hok' hon2 hoo2
    have E2 := E1.step heff2 (fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim)
      (fun b (hb : b = outBid) => hb ▸ (gw_owned_other_ne hnd houS).1) (fun _ h => h) rfl rfl
    have F2 := F1.step h heff2 (hne_err _ hgzO) (gw_owned_other_ne hnd houS).2.1.symm (fun _ => rfl)
      (fun r hr => by cases hr)
    have hib2 : m2.blocks inBid = some inBlk := by rw [hoo2 _ hib_ob]; exact hib1
    refine ⟨_, .ptr inBid 0, gzrp_structAt_of_frame h F2 hpath_f
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) (by decide) (by decide) hinF,
      by simp [FieldVals.set], Or.inr ⟨inBid, rfl⟩,
      by rw [hpref]; exact Or.inr ⟨inBid, rfl, inBlk, hib2, hik⟩, fun rv3 m3 os3 hpo3 => ?_⟩
    obtain ⟨_, hos3, hnb3, _, hfp3⟩ := hpo3
    subst os3
    obtain ⟨hin3, hio3⟩ := hfp3 inBid rfl
    have heff3 := OSLocalEffect.of_free_heap (os := os) hnb3 hib2 hik hin3 hio3
    have E3 := E2.step heff3 (fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim)
      (fun b (hb : b = inBid) => hb ▸ (gw_owned_other_ne hnd hinS).1) (fun _ h => h) rfl rfl
    have F3 := F2.step h heff3 (hne_err _ hgzO) (gw_owned_other_ne hnd hinS).2.1.symm (fun _ => rfl)
      (fun r hr => by cases hr)
    refine gzrp_closeR_J h hpref hprec hlib hgw hmode hfresh hpath_f hpathB herrF hmsgN hmsgS hb2' hfdF E3 F3
      (fun b hb => ?_) (fun b hb => ?_)
    · obtain ⟨k1, k2, k3, k4, k5⟩ := hK b hb
      have hs : (m.blocks b).isSome = true := by
        rcases hb with rfl | hm
        · simp [hpb]
        · obtain ⟨_, mblk, hmb, _⟩ := hmsgS b hm; simp [hmb]
      rw [hio3 _ k4, hoo2 _ k3, hkeep1 _ k1 k2 k5 hs]
    · simp only [hin, hout, hst, GzWitness.streamOwnedList, Option.toList_some, List.mem_append,
        List.mem_singleton] at hb
      rcases hb with (rfl | rfl) | hb
      · exact ⟨hin3, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hib2) hnb3⟩
      · exact GzrpGone.step heff3 (⟨hon2, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hob1) hnb2⟩ : GzrpGone m2 _)
      · exact (((hiwG1 b hb).step heff2).step heff3)

end Zlib.Proof.GzreadPub
