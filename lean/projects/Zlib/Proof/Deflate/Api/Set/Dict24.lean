import Zlib.Proof.Deflate.Api.Set.Dict23

/-!
# `deflateSetDictionary_safe` (`Zlib.Proof.DeflateApiSetDict24`)

`sdTailInv_holds`: the exit `DeflateStateInv` (window invariant by `dapiT_transfer` from the loop exit, the chain
bounds raised from `strstart` to `strstart + lookahead` with `insert = lookahead`, the horizon unchanged
(`strstart + lookahead` is the same sum), the idle-lookahead clause from `lookahead = 0`, `block_start = strstart`).
`deflateSetDictionary_safe_of_negWrap`: the contract from `SDNegWrap` alone.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapiM_slidReach_down' {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize ss S i p : Nat}
    (hle : ss ≤ S) (hv : SlidOnceValid tags m hb pb hsize wsize ss i)
    (hr : SlidPrevReachable tags m hb pb hsize wsize S p) :
    SlidPrevReachable tags m hb pb hsize wsize ss p ∧ p < ss := by
  induction hr with
  | @head j h0 hj hpos h1 h2 hrv =>
    obtain ⟨h0', hrv', hb'⟩ := hv.1 j hj
    have e : h0' = h0 := eq_of_heq (Val.int.inj (Option.some.inj (hrv'.symm.trans hrv))).2
    subst e
    have hlt : h0'.toNat - wsize < ss := by omega
    exact ⟨SlidPrevReachable.head hj hpos (by omega) (by omega) hrv, hlt⟩
  | @step q pv hq hpos h1 h2 hrv ih =>
    obtain ⟨ihr, ihlt⟩ := ih
    obtain ⟨pv', hrv', hlt'⟩ := hv.2 q ihr
    have e : pv' = pv := eq_of_heq (Val.int.inj (Option.some.inj (hrv'.symm.trans hrv))).2
    subst e
    have hw : wsize ≤ pv'.toNat := by omega
    simp only [hw, ↓reduceIte] at hlt'
    exact ⟨SlidPrevReachable.step ihr hpos (by omega) (by omega) hrv, by omega⟩

theorem dapiM_slidOnce_up' {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize ss i la : Nat}
    (hv : SlidOnceValid tags m hb pb hsize wsize ss i) :
    SlidOnceValid tags m hb pb hsize wsize (ss + la) la :=
  ⟨fun j hj => let ⟨h0, r, b⟩ := hv.1 j hj; ⟨h0, r, by omega⟩,
   fun p hp => hv.2 p (dapiM_slidReach_down' (Nat.le_add_right ss la) hv hp).1⟩

theorem dapiT_i32_toInt {x : Int} (h1 : -2 ≤ x) (h2 : x ≤ 2) : (BitVec.ofInt IntKind.i32.bits x).toInt = x := by
  change (BitVec.ofInt 32 x).toInt = x
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

set_option maxHeartbeats 40000000 in
theorem sdTailInv_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : SDTailInv prog gEnv m0 os0 := by
  intro mc os sb soff dw av nv w m' la ss mF mA mB mC hlib' hsbst hsZ hsS0 hla hss hnv hX shb hmA hsA hmB hsB hmC hsC
  obtain ⟨hwin', dictB, dictOff, dlen, mR, m1, m2, m3, dictOff', dlen', wsize, hsize, mA0, m4, m5, hp, he5⟩ := hX
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  have r_ss0 := dapiS_readNat_of_vals hok_d hsS0 (fld := "strstart") rfl (by vc_field_vals_tac) (by omega)
  have r_lk0 := dapiS_readNat_of_vals hok_d hsS0 (fld := "lookahead") rfl (by vc_field_vals_tac) (by omega)
  obtain ⟨lv, mt, ws, hs, ins, _, _, _, _, _, flv, fmt, fws, fhs, fins, _, _, _, _, _, hws0, hbd, hnp, _, _, _, _,
    _, _, _, _, hhv, hcA, hcB⟩ := dapiS_head hwin'.1 r_ss0 r_lk0
  -- frames of the tail (only the state block and the stream block are written)
  have hsbn := hp.2.2.2.2.1
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsbn
  obtain ⟨_, hsbw, hsbp, hsbh, hsbpb⟩ := hsbn
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hwin'.1.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hsw, hsp, hsh, hspb⟩, _, _, _⟩ := hnd
  have hfr : ∀ b, (m'.blocks b).isSome = true → b ≠ dw.stBid → b ≠ sb → mC.blocks b = m'.blocks b := by
    intro b hb h1 h2
    rw [hmC.2.1 _ h1, hmB.2.1 _ h2, hmA.2.1 _ h2]
    exact shb.sh.eff_block.2.2.1 b hb (touchesBlock_nil _) h1 id
  have hown_some : ∀ b ∈ dw.ownedList, (m'.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := DeflateStateInvCore'.owned_heap hwin'.1 b hb
    rw [hblk]; rfl
  have hwinC : mC.blocks dw.winBid = m'.blocks dw.winBid :=
    hfr _ (hown_some _ (by simp [DeflateWitness.ownedList])) (Ne.symm hsw) (Ne.symm hsbw)
  have hprvC : mC.blocks dw.prevBid = m'.blocks dw.prevBid :=
    hfr _ (hown_some _ (by simp [DeflateWitness.ownedList])) (Ne.symm hsp) (Ne.symm hsbp)
  have hhdC : mC.blocks dw.headBid = m'.blocks dw.headBid :=
    hfr _ (hown_some _ (by simp [DeflateWitness.ownedList])) (Ne.symm hsh) (Ne.symm hsbh)
  have hpbC : mC.blocks dw.pbufBid = m'.blocks dw.pbufBid :=
    hfr _ (hown_some _ (by simp [DeflateWitness.ownedList])) (Ne.symm hspb) (Ne.symm hsbpb)
  -- the state block: written fields only
  obtain ⟨st0, hst0, _⟩ := hwin'.1.2.1
  obtain ⟨stF, hstF⟩ := shb.sh.sAt.blk_some
  have hstB : mB.blocks dw.stBid = some stF := by
    rw [hmB.2.1 _ (Ne.symm hsbst), hmA.2.1 _ (Ne.symm hsbst)]; exact hstF
  obtain ⟨stC, hstC, hmeC, hbyC⟩ := hmC.2.2 stF hstB
  have hboC : StBytesOutside mB mC dw.stBid 0 internalStateSchema ["wrap"] := by
    intro b0 b hb0 hb
    rw [hstB] at hb0; cases hb0; rw [hstC] at hb; cases hb
    refine ⟨hmeC, fun idx hidx => hbyC idx ?_⟩
    have := hidx (dcFd "wrap")
      (StructSchema.field?_mem (show internalStateSchema.field? "wrap" = some (dcFd "wrap") from rfl)).1 (by decide)
    omega
  have hboB : StBytesOutside m' mB dw.stBid 0 internalStateSchema
      ["match_available", "match_length", "prev_length", "lookahead", "insert", "block_start", "strstart"] :=
    shb.bytesOut.of_blocks_eq (hstB.trans hstF.symm)
  have hbo := StBytesOutside.trans ⟨_, hstB⟩ hboB hboC
  obtain ⟨hF, _⟩ := dapiT_stFrame hok_d hcomp hbo (by decide) hst0 hstC
  -- the stream fields the invariant reads (`state` … `adler`) are untouched by `next_in` / `avail_in`
  obtain ⟨sbk, hsbk⟩ : ∃ sbk, m'.blocks sb = some sbk := by
    have := StructAt.blk_some hsZ; exact this
  have htcM : TypedCell prog.tags m' (.ptr sb soff) (.structTy "z_stream_s") := by
    obtain ⟨blk', hb', hrw, hin, hal⟩ := hsZ.cell
    refine ⟨sb, soff, blk', rfl, hb', hrw rfl, ?_, ?_⟩
    · rw [show sizeofTy prog.tags (.structTy "z_stream_s") = zStreamSchema.size from hsZ.layoutOK.sizeEq]
      exact hin
    · rw [show alignofTy prog.tags (.structTy "z_stream_s") = zStreamSchema.align from hsZ.layoutOK.alignEq]
      exact hal
  have hsbF' : mF.blocks sb = m'.blocks sb := shb.sh.eff_block.2.2.1 sb (by rw [hsbk]; rfl) (touchesBlock_nil _) hsbst id
  have htcF := dc_typedCell_of_metaEq htcM hsbk (hsbF'.trans hsbk) (BlockMetaEq.refl _)
  obtain ⟨sbA, hsbA, hmeA, _⟩ := hmA.2.2 sbk (hsbF'.trans hsbk)
  have htcA := dc_typedCell_of_metaEq htcM hsbk hsbA hmeA
  have hsbFld : ∀ g ∈ (["state", "zalloc", "zfree", "opaque", "adler"] : List String),
      readField? prog.tags mC (.ptr sb soff) "z_stream_s" g = readField? prog.tags m' (.ptr sb soff) "z_stream_s" g := by
    intro g hg
    rw [readField?_congr_block prog.tags (hmC.2.1 _ hsbst)]
    have hA : ∀ (fd : FieldDesc), zStreamSchema.field? g = some fd → dapiW_isArr fd.ty.unqual = false →
        12 ≤ fd.off → fd.off + fd.sz ≤ 112 →
        readField? prog.tags mB (.ptr sb soff) "z_stream_s" g = readField? prog.tags mF (.ptr sb soff) "z_stream_s" g :=
      fun fd hf hna h12 hlt => (dapiW_rdZ h htcA hmB g fd hf hna hlt (Or.inr (by omega))).trans
        (dapiW_rdZ h htcF hmA g fd hf hna hlt (Or.inr (by omega)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      exact (hA _ rfl (by decide) (by decide) (by decide)).trans (readField?_congr_block prog.tags hsbF')
  -- the tail's values at `mC`
  have r_ssC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + la) := by
    have hrv := dapiT_rf hok_d hsC (f := "strstart") rfl (by vc_field_vals_tac)
    unfold readNatField?; rw [hrv]
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq]
    simp only [IntKind.bits, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have r_bsC : readIntField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "block_start" =
      some ((ss + la : Nat) : Int) := by
    have hrv := dapiT_rf hok_d hsC (f := "block_start") rfl (by vc_field_vals_tac)
    unfold readIntField?; rw [hrv]
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.some.injEq]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_toInt]
    rw [i64_toInt_ofInt (by simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
        IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    simp only [IntKind.bits, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have r_lkC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 := by
    have hrv := dapiT_rf hok_d hsC (f := "lookahead") rfl (by vc_field_vals_tac)
    unfold readNatField?; rw [hrv]; rfl
  have r_insC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "insert" = some la :=
    dapiS_readNat_of_vals hok_d hsC rfl (by vc_field_vals_tac) (by omega)
  have r_mlC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "match_length" = some 2 := by
    have hrv := dapiT_rf hok_d hsC (f := "match_length") rfl (by vc_field_vals_tac)
    unfold readNatField?; rw [hrv]; rfl
  have r_plC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "prev_length" = some 2 := by
    have hrv := dapiT_rf hok_d hsC (f := "prev_length") rfl (by vc_field_vals_tac)
    unfold readNatField?; rw [hrv]; rfl
  have r_maC : readIntField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
    have hrv := dapiT_rf hok_d hsC (f := "match_available") rfl (by vc_field_vals_tac)
    unfold readIntField?; rw [hrv]; rfl
  obtain ⟨wc, hwc, hwc1, hwc2, hwcN⟩ := hp.2.2.1.1.2.2.2.2.2.2.2.2.2.1
  have heM := sdEF_trans' (sdEF_m5 h hp) he5 (sdEF_hex hp.2.2.1.toWindowInv hp.2.1)
  have hstM : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" =
      readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "status" :=
    dapiW_int_of_eq (heM.2.1 "status" (by simp [sdKeep]))
  have ewc : wc = w := Option.some.inj (hwc.symm.trans hp.2.2.2.2.2.2.2.2.2.2.1)
  subst w
  have r_wrC : readIntField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "wrap" = some wc := by
    have hrv := dapiT_rf hok_d hsC (f := "wrap") rfl (by vc_field_vals_tac)
    unfold readIntField?; rw [hrv]
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.some.injEq]
    rw [dapiT_i32_toInt hwc1 hwc2, dapiT_i32_toInt hwc1 hwc2]
  -- unchanged state fields
  have hN : ∀ g, g ∉ sdTChanged →
      readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" g =
        readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" g := fun g hg => dapiW_nat_of_eq (hF g hg)
  have hI : ∀ g, g ∉ sdTChanged →
      readIntField? prog.tags mC (.ptr dw.stBid 0) "internal_state" g =
        readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" g := fun g hg => dapiW_int_of_eq (hF g hg)
  have hhd_eq : ∀ i, Sem.readVal prog.tags mC dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal prog.tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) :=
    fun i => readVal_eq_of_blocks_eq prog.tags hhdC _ _
  have hwinW : DeflateWindowInv prog.tags gEnv mC (.ptr sb soff) dw := by
    refine dapiT_transfer hok_d hcomp hwin' hbo (by decide) ⟨_, hstC⟩ hsbFld hpbC hwinC
      (fun pb hpb => ⟨pb, hprvC.trans hpb, BlockMetaEq.refl _⟩) (fun hb hhb => ⟨hb, hhdC.trans hhb, BlockMetaEq.refl _⟩)
      fws fhs (NonPtrBytes.congr_block hprvC hnp)
      (fun i hi => let ⟨hv, r, b⟩ := hhv i hi; ⟨hv, (hhd_eq i).trans r, b⟩)
      r_ss0 r_lk0 r_ssC r_lkC r_insC r_bsC r_mlC r_plC r_maC ?_ ?_
      ⟨wc, r_wrC, hwc1, hwc2, fun hlt => ((hI _ (by decide)).trans hstM).trans (hwcN hlt)⟩
    · intro lv' mt' ws' hs' ss' ins' f1 f2 f3 f4 f5 f6
      rw [hI _ (by decide)] at f1
      rw [hN _ (by decide)] at f2 f3 f4
      have a1 : lv' = lv := Option.some.inj (f1.symm.trans flv)
      have a2 : mt' = mt := Option.some.inj (f2.symm.trans fmt)
      have a3 : ws' = ws := Option.some.inj (f3.symm.trans fws)
      have a4 : hs' = hs := Option.some.inj (f4.symm.trans fhs)
      have a5 : ss' = ss + la := Option.some.inj (f5.symm.trans r_ssC)
      have a6 : ins' = la := Option.some.inj (f6.symm.trans r_insC)
      subst lv' mt' ws' hs' ss' ins'
      exact ⟨fun a => (dapiM_validPrevChain_up (Nat.le_add_right ss la) (hcA a)).congr_blocks hhdC hprvC,
        fun b => (dapiM_slidOnce_up' (hcB b)).congr_blocks hhdC hprvC⟩
    · refine ⟨?_, ?_⟩
      · intro lv' mt' hs' ws' ss' ins' f1 f2 f3 f4 f5 f6
        rw [hI _ (by decide)] at f1
        rw [hN _ (by decide)] at f2 f3 f4
        have a1 : lv' = lv := Option.some.inj (f1.symm.trans flv)
        have a2 : mt' = mt := Option.some.inj (f2.symm.trans fmt)
        have a3 : hs' = hs := Option.some.inj (f3.symm.trans fhs)
        have a4 : ws' = ws := Option.some.inj (f4.symm.trans fws)
        have a5 : ss' = ss + la := Option.some.inj (f5.symm.trans r_ssC)
        have a6 : ins' = la := Option.some.inj (f6.symm.trans r_insC)
        subst lv' mt' hs' ws' ss' ins'
        have hstr := hwin'.2.2.1 lv mt hs ws ss ins flv fmt fhs fws r_ss0 fins
        refine ⟨fun a i hi => ?_, fun b => (dapiM_slidOnce_up' (hcB b)).congr_blocks hhdC hprvC⟩
        obtain ⟨hv, r, hb⟩ := hstr.1 a i hi
        exact ⟨hv, (hhd_eq i).trans r, by omega⟩
      · intro lv' mt' hs' ws' ss' lk' f1 f2 f3 f4 f5 f6
        rw [hI _ (by decide)] at f1
        rw [hN _ (by decide)] at f2 f3 f4
        have a1 : lv' = lv := Option.some.inj (f1.symm.trans flv)
        have a2 : mt' = mt := Option.some.inj (f2.symm.trans fmt)
        have a3 : hs' = hs := Option.some.inj (f3.symm.trans fhs)
        have a4 : ws' = ws := Option.some.inj (f4.symm.trans fws)
        have a5 : ss' = ss + la := Option.some.inj (f5.symm.trans r_ssC)
        have a6 : lk' = 0 := Option.some.inj (f6.symm.trans r_lkC)
        subst lv' mt' hs' ws' ss' lk'
        have hz := hwin'.2.2.2 lv mt hs ws ss la flv fmt fhs fws r_ss0 r_lk0
        refine ⟨fun a i hi => ?_, fun b i hi => ?_⟩
        · obtain ⟨hv, r, hb⟩ := hz.1 a i hi
          exact ⟨hv, (hhd_eq i).trans r, by omega⟩
        · obtain ⟨hv, r, hb⟩ := hz.2 b i hi
          exact ⟨hv, (hhd_eq i).trans r, by omega⟩
  refine ⟨hwinW.1, hwinW.2.1, hwinW.2.2, ?_⟩
  intro lk lv' lf bs ss' f1 f2 f3 f4 f5
  have a1 : lk = 0 := Option.some.inj (f1.symm.trans r_lkC)
  have a4 : bs = ((ss + la : Nat) : Int) := Option.some.inj (f4.symm.trans r_bsC)
  have a5 : ss' = ss + la := Option.some.inj (f5.symm.trans r_ssC)
  subst a1 a4 a5
  exact ⟨fun _ => ⟨rfl, by omega⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- `SDNegWrap` holds: the fourth conjunct of the `wrap` clause of `DeflateStateInvCore`
(`wrap < 0 → status = FINISH_STATE`). -/
theorem sdNegWrap_holds {prog : Prog} {gEnv : Env} : SDNegWrap prog gEnv := by
  intro m strmPtr dw w hinv hw hlt
  obtain ⟨w', hw', _, _, hneg⟩ := hinv.1.2.2.2.2.2.2.2.2.2.1
  have e : w' = w := Option.some.inj (hw'.symm.trans hw)
  subst e
  exact Or.inr (hneg hlt)

/-- `deflateSetDictionary` is safe given only the negative-`wrap` fact. -/
theorem deflateSetDictionary_safe_of_negWrap {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_tailInv h hneg (sdTailInv_holds h)

/-- `deflateSetDictionary` is safe (no hypothesis beyond `InitLibzAllProps`). -/
theorem deflateSetDictionary_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_negWrap h sdNegWrap_holds

end Zlib.Proof.DeflateApi
