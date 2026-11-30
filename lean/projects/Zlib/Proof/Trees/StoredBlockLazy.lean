import Zlib.Proof.Trees.StoredBlockLazyFrame

/-!
# `_tr_stored_block` under the Lazy invariant (`Zlib.Proof.TreesStoredBlockLazy`)

`trStoredBlockSpecLazy h userExt : FrozenCallSpec … _tr_stored_block TrStoredBlockPreLazy TrStoredBlockPostLazy`:
`trStoredBlock_vcFn'` / `trStoredBlockSpecLazyC` copied from `TreesCore` over `DeflateStateInvLazy`
(post `TrStoredBlockPostLazyC`), then `FrozenCallSpec.dominate` with the frozen `trStoredBlockSpecLazyC`.
-/

namespace Zlib.Proof.TreesFlushBlockLazy

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.Math.Trees
  Zlib.Proof.TreesCore

/-- Extract `BiFlushPre` / `BitStreamHeap` setup directly from `DeflateStateInvCoreLazy`. -/
theorem deflateCore_bitStream_setup {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {pend bv pbsz : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCoreLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hbv : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hpbsz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz) :
    ∃ (biBuf : BV16) (pblk : Block),
      dw.stBid ≠ dw.pbufBid ∧
      StructAt prog.tags m dw.stBid 0 internalStateSchema true FieldVals.empty ∧
      Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr dw.pbufBid 0) ∧
      Sem.readVal prog.tags m dw.stBid 40 (.typedef "ulg" (.int .u64)) =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
      Sem.readVal prog.tags m dw.stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
      Sem.readVal prog.tags m dw.stBid 5940 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv : Int))) ∧
      m.blocks dw.pbufBid = some pblk ∧ pblk.perm = .rw ∧ pbsz ≤ pblk.size ∧
      pend ≤ pbsz ∧ bv ≤ 16 ∧ pbsz < 2 ^ 63 := by
  have hok := internalStateLayoutOK_of_init h
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, pOutOff, pending0, _, _, _, _, _,
    biBuf0, biValid0, _, pblk,
    _, hpbs0, hpbufp, _, hp0, _, _, _, _, _, _, hbb0, hbv0, _,
    _, hl32k, hpbs_eq, _, _, hpo_le, hbv_lo, hbv_hi, _, _, _, _,
    hpblk, _, hprw, hpsz, _, _, _⟩
  have hpbs_eq' : pbufSize = pbsz := Option.some.inj (hpbs0.symm.trans hpbsz)
  rcases hpbs_eq'.symm with rfl
  have hpend_eq : pending0 = pend := Option.some.inj (hp0.symm.trans hpend)
  rcases hpend_eq.symm with rfl
  have hstAt := DeflateStateInvCoreLazy.to_structAt_empty h hinv
  have hne := DeflateStateInvCoreLazy.stBid_ne_pbufBid hinv
  have hpb_rv : Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw.pbufBid 0) := by
    have := readVal_of_readField?_schema hok rfl fd_pending_buf hpbufp
    simpa [bv_toInt_zero] using this
  have hpend_rv : Sem.readVal prog.tags m dw.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) := by
    have ⟨_, hrv⟩ := readVal_u64_of_readNatField?_schema hok rfl fd_pending rfl hp0
    simpa [bv_toInt_zero] using hrv
  have ⟨_, hbb_rv⟩ := readVal_u16_of_readNatField?_schema hok rfl fd_bi_buf rfl hbb0
  let biBuf : BV16 := BitVec.ofNat IntKind.u16.bits biBuf0
  have ⟨_, hbv_rv⟩ := readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv
  have hbv_eq_nat : (bv : Int) = biValid0 := by
    unfold readIntField? readField? at hbv0
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem fd_bi_valid).1
    dsimp only [internalStateSchema] at hfl
    simp only [hfl, bind, Option.bind] at hbv0
    have hrv' : Sem.readVal prog.tags m dw.stBid (Int64.ofInt ((0 : Int64).toInt + (5940 : Nat))) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv : Int))) := hbv_rv
    rw [hrv'] at hbv0
    have hi := Option.some.inj hbv0
    have hlt31 : bv < 2 ^ 31 := (readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv).1
    simp only [IntKind.bits, BitVec.toInt_ofInt] at hi
    rw [Int.bmod_eq_of_le (by omega) (by omega)] at hi
    exact hi
  exact ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv,
    by simpa [bv_toInt_zero, biBuf] using hbb_rv, by simpa [bv_toInt_zero] using hbv_rv,
    hpblk, hprw, hpsz, by omega, by omega, by omega⟩

private theorem not_mem_bs_of_heap {bs : List BlockId} {m_clean m : Mem} {b : BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hheap : ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap) : b ∉ bs := fun hm => by
  obtain ⟨sb, hsb, hsk⟩ := hslot.is_stack b hm
  obtain ⟨hb0, hhb0, hhk0⟩ := hheap
  rw [hhb0] at hsb; cases hsb; rw [hhk0] at hsk; cases hsk

abbrev TrStoredBlockPreLazy' := @TrStoredBlockPreLazy

theorem trStoredBlock_vcFn' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fbw := biWindupSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec)
      treesTU_fn__tr_stored_block trStoredBlockAnn
      (TrStoredBlockPreLazy' prog gEnv m0 os0) (TrStoredBlockPostLazyC prog gEnv m0 os0) := by
  intro fbw
  have hraw := trStoredBlockRaw_vcFn h userExt
  rw [vcFn_void rfl rfl] at hraw ⊢
  rintro m os args hwt hlen ⟨hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, pend, bv, pbsz,
    rfl, hlast, rfl, rfl, hinv, hsb, hpo0, hsn0, hpend, hbv, hpbsz, hroom, hbuf⟩
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, _, hbv16, hpbsz_lt⟩ :=
    deflateCore_bitStream_setup h hinv.1 hpend hbv hpbsz
  have hraw_pre : TrStoredBlockRawPre prog m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] := by
    refine ⟨dw.stBid, dw.pbufBid, bufPtr, storedLen, last, pbsz, pend, biBuf, bv,
      rfl, hlast, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, ⟨pblk, hpblk, hprw, hpsz⟩,
      hroom, hbv16, hpbsz_lt, ?_⟩
    rcases hbuf with hz | ⟨hrd, hdisj⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hrd, fun b hpb hb => hdisj b hpb (hb.imp id Or.inl)⟩
  have hpost_imp : ∀ rv m' os',
      TrStoredBlockRawPost prog m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] rv m' os' →
      TrStoredBlockPostLazyC prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] rv m' os' := by
    rintro _ m' os' ⟨rfl, hos', stBid', pbufBid', _, storedLen', _, pbsz', pend', _, bv',
      harg, hpend_rv', _, hbv_rv', _, ⟨bu, hbu⟩, sh⟩
    rcases hos'.symm with rfl
    injection harg with hptr htl1; injection hptr with hsb_eq _; rcases hsb_eq with rfl
    injection htl1 with _ htl2; injection htl2 with hsl_eq _; injection hsl_eq with _ hsl_bv
    rcases hsl_bv with rfl
    have hpend_eq : pend' = pend := by
      have heq := hpend_rv'.symm.trans hpend_rv; injection heq with hv; injection hv with _ hbv_eq
      have h1 := congrArg BitVec.toNat hbv_eq
      have hlt1 : pend' < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
      have hlt2 : pend < 2 ^ 64 := by omega
      simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      exact h1
    rcases hpend_eq.symm with rfl
    have hbv_eq : bv' = bv := by
      have heq := hbv_rv'.symm.trans hbv_rv; injection heq with hv; injection hv with _ hbv_eq
      have h1 := congrArg BitVec.toInt hbv_eq
      simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
      omega
    rcases hbv_eq.symm with rfl
    have hpbuf_eq : pbufBid' = dw.pbufBid := by
      obtain ⟨s0, hs0b⟩ := hstAt.blk_some
      have hpb' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
      have hpb_init : Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
          some (.ptr pbufBid' 0) := by
        have := sh.readVal_st_unchanged_range hs0b (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
          (fun i hi => outsideStFields_of_bitStream
            (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
            (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
        rw [← this]; simpa using hpb'
      have heq := hpb_init.symm.trans hpb_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
    rcases hpbuf_eq.symm with rfl
    let pendEnd := pend + (bv + 10) / 8 + 4 + storedLen.toNat
    have sh' : BitStreamHeap prog.tags m os m' os dw.stBid dw.pbufBid pbsz pend pendEnd 0#16 0
        ["bi_buf", "bi_valid", "bi_used", "pending"] :=
      sh.with_pbsz hpblk hroom hpsz hpbsz_lt
    have hinv' := BitStreamHeap.to_deflateStateInv h hinv.1 hinv.2.toRestTail hsb sh'
      (fun w hw => by simp at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
      hpbsz hpend (fun _ => hpo0) (fun _ => Or.inl hsn0) (by decide) (fun _ => ⟨bu, hbu⟩)
    have hlib' := sh'.libGlobalsOk hlib
    have hcomp := internalStateSchemaComplete_of_init h
    obtain ⟨sblk0, hsblk0, hsk0, _, _, _⟩ := hinv.1.2.1
    have hpb_heap : ∃ pb, m.blocks dw.pbufBid = some pb ∧ pb.kind = .heap := by
      obtain ⟨pb, hpb, hpk, _⟩ := DeflateStateInvCoreLazy.owned_heap hinv.1 dw.pbufBid (by simp [DeflateWitness.ownedList])
      exact ⟨pb, hpb, hpk⟩
    have hpend'_rd : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some pendEnd := by
      unfold readNatField?
      rw [sh'.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
      simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt (by omega : pendEnd < 2 ^ 64)]
    have hbv'_rd : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some 0 := by
      unfold readIntField?
      rw [sh'.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
      rfl
    exact ⟨⟨rfl, rfl, hlib', .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, dw,
        pend, bv, pendEnd, rfl, rfl, hinv, hinv', hpend, hbv, hpend'_rd, rfl, hbv'_rd, by omega,
        fun fld hnf => sh'.readField?_unchanged hcomp hsblk0 hnf,
        sh'.framePreserved (fun _ h => h.imp id (·.2)),
        sh'.stackPostPreserved ⟨sblk0, hsblk0, hsk0⟩ hpb_heap, sh'.noHeapLeak⟩,
      dw, rfl, sh'.eff_blocks_both⟩
  have hvc := hraw m os _ hwt hlen hraw_pre
  rw [vcStmt_eq_vcStmtGen] at hvc ⊢
  refine vcStmtGen_mono ?_ hvc
  exact ⟨fun s' hs' => hpost_imp _ _ _ hs', fun _ h => h, fun _ h => h,
    fun rv m' os' hr => hpost_imp rv m' os' hr, fun _ _ h => h⟩

noncomputable def trStoredBlockSpecLazyC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn__tr_stored_block (TrStoredBlockPreLazy' prog gEnv m0 os0) (TrStoredBlockPostLazyC prog gEnv m0 os0) := by
  let fbw := biWindupSpec h userExt
  refine FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (treesBaseSpecs h userExt) fbw.spec)
    treesTU_fn__tr_stored_block trStoredBlockAnn
    (TrStoredBlockPreLazy' prog gEnv m0 os0) (TrStoredBlockPostLazyC prog gEnv m0 os0)
    h.prog_fns__tr_stored_block trStoredBlockAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_stored_block] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff ?hext ?hpre ?hdrop (trStoredBlock_vcFn' h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot _
      ⟨⟨_, _, _, _, _, _, _, _, dw, _, _, _, _, _, hinv_m, _, _, _, _, _, _, _, _, hfp, _, _⟩, _, _, heff⟩
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
    have hpb_not : dw.pbufBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := DeflateStateInvCoreLazy.owned_heap hinv_m.1 dw.pbufBid (by simp [DeflateWitness.ownedList]); ⟨b0, hb0, hk0⟩)
    refine ⟨[], fun b => b = dw.stBid ∨ b = dw.pbufBid, fun _ => False, fun _ => False,
      localEffect_tighten_of_framePreserved heff hfp,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, ?_⟩⟩
    rintro (rfl | rfl); exact hst_not hx; exact hpb_not hx
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨⟨hrv, hos, hlib', sPtr, bufPtr, storedLen, last, strmPtr, dw, pend, bv, pend', harg, hsp,
        hinv0, hinv1, hp0, hbv0, hp1, hpeq, hbv1, h4le, hun, hfp, hspost, hnhl⟩, dw2, hhd2, heff⟩
    rcases hsp with rfl
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv1.1.2.2.1; simp [readField?] at this
    refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib', .ptr dw.stBid 0, bufPtr, storedLen, last,
        .ptr sb soff, dw, pend, bv, pend', harg, rfl, hinv0, deflateStateInv_congr_all hblks hinv1,
        hp0, hbv0, (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hp1, hpeq,
        (readIntField?_congr_block prog.tags (hblks dw.stBid)).trans hbv1, h4le,
        fun fld hnf => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hun fld hnf),
        FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hnb hblks hspost,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
      dw2, hhd2, localEffect_of_mem_ext heff hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, pend, bv, pbsz,
       rfl, hlast, rfl, rfl, hinv, hsb, hpo0, hsn0, hpend, hbv, hpbsz, hroom, hbuf⟩
    have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hinv.1.2.1.choose_spec.1)
    refine ⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, sb, soff,
      dw, pend, bv, pbsz, rfl, hlast, rfl, rfl, stackSlotExt_deflateStateInv h hslot hinv, hsb,
      (readField?_congr_block prog.tags hst_eq).trans hpo0,
      (readNatField?_congr_block prog.tags hst_eq).trans hsn0,
      (readNatField?_congr_block prog.tags hst_eq).trans hpend,
      (readNatField?_congr_block prog.tags hst_eq).trans hbv,
      (readNatField?_congr_block prog.tags hst_eq).trans hpbsz, hroom, ?_⟩
    rcases hbuf with hz | ⟨hrd, hdisj⟩
    · exact Or.inl hz
    · rcases hrd with ⟨bb, bo, bblk, hbp, hbb, hin, hby⟩
      have hbb_eq := hslot.agree bb (hslot.not_mem_of_some hbb)
      exact Or.inr ⟨⟨bb, bo, bblk, hbp, hbb_eq.trans hbb, hin, hby⟩, hdisj⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk
      ⟨hlib_c, _, _, _, _, _, sb_c, soff_c, dw_c, _, _, _, harg_c, _, rfl, rfl, hinv_c, _⟩
      ⟨⟨hrv, hos, hlib_a, sPtr, bufPtr, storedLen, last, strmPtr, dw, pend, bv, pend', harg, hsp,
        hinv_m, hinv_a, hp_m, hbv_m, hp_a, hpeq, hbv_a, h4le, hun, hfp, hspost, hnhl⟩, _, _, heff⟩
    rcases hsp with rfl
    have hst_not : dw.stBid ∉ bs :=
      not_mem_bs_of_heap hslot (let ⟨b0, hb0, hk0, _⟩ := hinv_m.1.2.1; ⟨b0, hb0, hk0⟩)
    have hst_c := hslot.agree dw.stBid hst_not
    have hst_d := dropBlks_blocks_not_mem m_after bs hst_not
    obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      cases strmPtr with
      | ptr sb soff => exact ⟨sb, soff, rfl⟩
      | _ => have := hinv_m.1.2.2.1; simp [readField?] at this
    have hsb_not : sb ∉ bs := by
      have hst_eq_c : dw.stBid = dw_c.stBid := by
        rw [harg_c] at harg; injection harg with hp; exact ((Val.ptr.inj hp).1).symm
      have hstrm_eq : (.ptr sb soff : Val) = .ptr sb_c soff_c := by
        have h1 := hinv_m.1.2.2.2.2.2.2.2.1
        rw [hst_eq_c, readField?_congr_block prog.tags (hslot.agree dw_c.stBid (hslot.not_mem_of_some hinv_c.1.2.1.choose_spec.1))] at h1
        exact Option.some.inj (h1.symm.trans hinv_c.1.2.2.2.2.2.2.2.1)
      injection hstrm_eq with hsb_eq _; subst hsb_eq
      exact hslot.not_mem_of_some (Option.isSome_iff_exists.mp (DeflateStateInvCoreLazy.strm_blk_some h hinv_c.1)).choose_spec
    have hinv_c' := stackSlotExt_deflateStateInv_back hslot hsb_not hinv_m
    have hinv_d := stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinv_a
    have hlib_d := hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a)
    have heff_d := (localEffect_tighten_of_framePreserved heff hfp).post_drop hslot (fun _ _ h => h)
    exact ⟨⟨hrv, hos, hos ▸ hlib_d, .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, dw,
        pend, bv, pend', harg, rfl, hinv_c', hinv_d,
        (readNatField?_congr_block prog.tags hst_c.symm).trans hp_m,
        (readNatField?_congr_block prog.tags hst_c.symm).trans hbv_m,
        (readNatField?_congr_block prog.tags hst_d).trans hp_a, hpeq,
        (readIntField?_congr_block prog.tags hst_d).trans hbv_a, h4le,
        fun fld hnf => (readField?_congr_block prog.tags hst_d).trans ((hun fld hnf).trans (readField?_congr_block prog.tags hst_c)),
        FramePreserved.dropBlks_step hslot hfp, StackPostPreserved.dropBlks_step hslot hspost,
        hslot.drop_noHeapLeak hnhl⟩,
      dw, by rw [harg]; rfl, heff_d⟩


/-- The frozen `_tr_stored_block` post from the Lazy content post when the frozen pre held. -/
theorem trStoredBlock_frozen_of_lazy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hq : TrStoredBlockPostLazyC prog gEnv m0 os0 m os args rv m' os')
    (hF : TrStoredBlockPre prog gEnv m0 os0 m os args) :
    FrozenTrStoredBlockPost prog gEnv m0 os0 m os args rv m' os' := by
  rcases hq with ⟨⟨hrv, hos, hlib', sPtr, bufPtr, storedLen, last, strmPtr, dw, pend, bv, pend', harg, hsp,
    hinv0, hinv1, hp0, hbv0, hp1, hpeq, hbv1, h4le, hun, hfp, hspost, hnhl⟩, dw2, hhd2, heff⟩
  rcases hF with ⟨_, sPtrF, _, _, _, strmPtrF, sbF, soffF, dwF, _, _, _,
    hargF, _, hspF, hstrmF, hinvF, hsbF, _⟩
  subst hsp hspF hstrmF
  have hst : dw.stBid = dwF.stBid := by
    rw [harg] at hargF; injection hargF with e; injection e with e1
  obtain ⟨es, ed⟩ := tfb_inv_unique hinv0 (DeflateStateInv.toLazy hinvF) hst
  subst es ed
  obtain ⟨_, _, hhead_st, _, _, _, hhead_pb, _, _⟩ := tfb_distinct hinv0 hsbF
  have hhead_some : (m.blocks dw.headBid).isSome = true := by
    obtain ⟨b, hb, _⟩ := DeflateStateInvLazy.owned_heap hinv0 dw.headBid (by simp [DeflateWitness.ownedList])
    rw [hb]; rfl
  have hhd : m'.blocks dw.headBid = m.blocks dw.headBid :=
    hfp.1 dw.headBid hhead_some (by rintro (h | h); exact hhead_st h; exact hhead_pb h)
  have hinv1F : DeflateStateInv prog.tags gEnv m' (.ptr sbF soffF) dw :=
    deflateStateInv_of_lazy hinvF hinv1
      (fun fld hfl => hun fld (by simp at hfl; rcases hfl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
      hhd
      (fun lv mt' _ hm ho => ⟨mt', by unfold readNatField? at hm ⊢; rw [← hun "matches" (by decide)]; exact hm, ho⟩)
  exact ⟨⟨hrv, hos, hlib', _, bufPtr, storedLen, last, _, dw, pend, bv, pend', harg, rfl,
    hinvF, hinv1F, hp0, hbv0, hp1, hpeq, hbv1, h4le, hun, hfp, hspost, hnhl⟩, dw2, hhd2, heff⟩

/-- Errno readability across `_tr_stored_block` at a Lazy-pre site (footprint `stBid` / `pending_buf`,
both heap blocks; the frozen post has no errno conjunct, this is the same footprint argument). -/
theorem TrStoredBlockPostLazyC.errnoReadable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpre : TrStoredBlockPreLazy prog gEnv m0 os0 m os args)
    (hq : TrStoredBlockPostLazyC prog gEnv m0 os0 m os args rv m' os') :
    ErrnoReadable m os → ErrnoReadable m' os' := by
  obtain ⟨⟨_, hos, _, _, _, _, _, _, dw, _, _, _, _, _, hinv, _, _, _, _, _, _, _, _, hfp, _, _⟩, _⟩ := hq
  subst hos
  intro h0
  refine h0.of_framePreservedLz hfp ?_
  obtain ⟨b0, hb0, hk0, _⟩ := hinv.1.2.1
  obtain ⟨p0, hp0, hpk, _⟩ := DeflateStateInvCoreLazy.owned_heap hinv.1 dw.pbufBid (by simp [DeflateWitness.ownedList])
  rintro (he | he)
  · exact errno_ne_heapLz hpre.1 hb0 hk0 he.symm
  · exact errno_ne_heapLz hpre.1 hp0 hpk he.symm

/-- **`_tr_stored_block` under the Lazy invariant.** -/
noncomputable def trStoredBlockSpecLazy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn__tr_stored_block
      (TrStoredBlockPreLazy prog gEnv m0 os0) (TrStoredBlockPostLazy prog gEnv m0 os0) :=
  FrozenCallSpec.dominate (trStoredBlockSpecLazyC h userExt) (TreesCore.trStoredBlockSpec' h userExt)
    (fun _ _ _ _ _ _ _ hq hF => trStoredBlock_frozen_of_lazy hq hF)

end Zlib.Proof.TreesFlushBlockLazy
