import Zlib.Proof.Gzread.Rd.Loop.Loop33

/-! # `gz_read` loop: the accounting and the back edge from the facts after an arm (`gzrd_read_afterArm`)
(`Zlib.Proof.GzreadRdLoop34`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_i64_toInt {x : Int} (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    (BitVec.ofInt IntKind.i64.bits x).toInt = x := by
  show (BitVec.ofInt 64 x).toInt = x
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzrd_i64_inRange {x : Int} {k : Nat} (h1 : -2 ^ 63 ≤ x) (h2 : x + k ≤ 2 ^ 63 - 1) :
    IntKind.i64.inRange (x + k) = true := by
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem gzrd_i64_addk_toInt {x : Int} {k : Nat} (hk : k < 2 ^ 32) (h1 : -2 ^ 63 ≤ x) (h2 : x + k ≤ 2 ^ 63 - 1) :
    (BitVec.ofInt 64 (BitVec.ofInt 64 x + BitVec.ofNat 64 k).toInt).toInt = x + k := by
  have e1 : (BitVec.ofInt 64 x).toInt = x := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have e2 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.ofInt_toInt, BitVec.toInt_add, e1, e2]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzrd_read_afterArm {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {bb : BlockId} {boff : Int64} {len : BitVec 64} {bid : BlockId}
    {mA m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    (E : GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2) {n : Nat}
    {m1 : Mem} {os1 : OSState} {gw3 : GzWitness} {got lenC : BitVec 64} {boffC : Int64} {e : BitVec 32}
    {m3 : Mem} {os3 : OSState} {k : BitVec 32}
    (hn : strict = true → n = gzrdReadMeas prog
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
        stack := [("n", bid, .int .u32)], mem := m1, os := os1 })
    (hbud1 : strict = true → os1.readBudget.isSome = true)
    (A : GzrdAfterArm strict prog gEnv m0 os0 bb boff len bid m2 os2 gw2 m1 os1 gw.gzBid m3 os3 gw3 got lenC boffC k e) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy
      (gzrdBlk51 (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n))
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 e),
        stack := [("n", bid, .int .u32)], mem := m3, os := os3 } gzrdAcct := by
  obtain ⟨S3, F3, b1, b2, T3, ⟨x, hv, hx, hhv, hxk, hxkh, hxkt⟩, hsum, hkl, hoff, hrd, hpres, hwr, hd, hslot, hk,
    hsk, hgz3, hmeas⟩ := A
  have hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true := gzrd_own_isSome E.2.2.2.2.1
  obtain ⟨b', o', bblk, hp, hbb, hrw, hin⟩ := hwr
  cases hp
  have hin' : 0 ≤ boffC.toInt ∧ boffC.toInt.toNat + lenC.toNat ≤ bblk.size := by
    simpa [Mem.inBounds] using hin
  have h0 := hin'.1
  have hle : boffC.toInt + k.toNat ≤ bblk.size := by omega
  have hinv3 := S3.2.1
  obtain ⟨-, hgz_blk, ⟨-, -, -, hpath_f⟩, -⟩ := hinv3
  obtain ⟨gzBlk, hgb, hgk, -⟩ := hgz_blk
  have hgz_blk := S3.2.1.2.1
  have hx' := hx; have hpath' := hpath_f; have hgz_blk' := hgz_blk
  rw [hgz3] at hx' hpath' hgz_blk'
  have hok_x := gzFileLayoutOK_of_init h
  obtain ⟨hx1, hx2, hxrv⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hx'
  have hsat0 := gzState_to_structAt_empty h hgz_blk' hpath'
  have hsx := (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m3 gw.gzBid 0 gzFileSchema true
    FieldVals.empty).withField (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hxrv
  have hxi : (BitVec.ofInt IntKind.i64.bits x).toInt = x := gzrd_i64_toInt hx1 hx2
  have hr : IntKind.i64.inRange ((BitVec.ofInt IntKind.i64.bits x).toInt + k.toNat) = true := by
    rw [hxi]; exact gzrd_i64_inRange hx1 hxk
  refine gzrd_acct_vc h hslot hk hbb h0 hle hsx (by vc_field_vals_tac) hr (fun off' m4 hoff' hs4 hmut4 => ?_)
  have hv4 : ((FieldVals.empty.set "pos" (Val.int IntKind.i64 (BitVec.ofInt 64 x))).set "pos"
      (Sem.ofIntCast IntKind.i64 (valIntNum IntKind.i64 (BitVec.ofInt 64 x + BitVec.ofNat 64 k.toNat : BitVec 64))))
      "pos" = some (.int .i64 (BitVec.ofInt 64 (BitVec.ofInt 64 x + BitVec.ofNat 64 k.toNat).toInt)) := by
    simp only [FieldVals.set, beq_self_eq_true, ↓reduceIte]; rfl
  have hpos4 : readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (x + k.toNat) :=
    hs4.readIntField?_i64 rfl (by gz_schema_field_tac) hv4 (gzrd_i64_addk_toInt k.isLt hx1 hxk)
  have hgS : (m3.blocks gw.gzBid).isSome = true := by rw [← hgz3, hgb]; rfl
  have heff4 : OSLocalEffect m3 m4 os3 os3 (gzrdPosMr gw3.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) := by
    rw [hgz3]
    exact OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr m3 os3 _) hmut4 hgS (.head _) (Nat.le_refl _)
      (Nat.le_refl _)
  rw [← hgz3] at hpos4
  have hpos3x : 0 ≤ x + (hv : Int) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xHave, xPos, _, _, _, _, _, _, _, _, _, _, _, f12, f13,
      _, _, _, _, _, _, _, b8, _⟩ := S3.2.1
    rw [hx] at f13; cases f13; rw [hhv] at f12; cases f12; exact b8
  obtain ⟨B4, hmode4, hhave4, hskip4, hph4⟩ := gzrd_posWrite_base (tP := false) h S3.1 S3.2.1 S3.2.2.1 S3.2.2.2.1
    heff4 hx hhv hsk hpos4 hxk (by omega) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hxkh)
  have hgz_ne_err : gw3.gzBid ≠ os3.errnoBlk := by
    rw [S3.1.2.2.errnoBlkEq]; exact (S3.2.2.2.1 gw3.gzBid (by simp [GzWitness.ownedList])).2
  have hsafe4 := gzStrmMsgSafe_of_osLocalEffect h heff4 hgb hgz_ne_err id rfl
    (fun r hr _ => by rcases gzrdPosMr_mem hr with rfl; (dsimp only; omega)) S3.2.2.2.2.2
  have F4 := frozenGzReadStepPost_of_gzOnly S3 heff4 (fun r hr => by rcases gzrdPosMr_mem hr with rfl; rfl) B4 hmode4
    hsafe4
  have hst4 := gzrd_stepPre_of_post F4.1
  have hT4 : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m4 gw3 := fun hi =>
    (gzrd_posWrite_base (tP := true) h S3.1 (T3 hi) S3.2.2.1 S3.2.2.2.1 heff4 hx hhv hsk hpos4 hxk (by omega)
      (by simp only [↓reduceIte]; exact hxkt hi)).1
  have hbbne : bb ≠ gw.gzBid := fun he => hd (Or.inl (by rw [he, ← hgz3]; simp [GzWitness.ownedList]))
  obtain ⟨sblk, hsb, hsr, hsk', hsal, hsin⟩ := hslot
  have hbidne : bid ≠ gw.gzBid := by
    rw [← hgz3]; exact (gzrd_ne_of_stack hgb hsb hsk' (by rw [hgk]; decide)).symm
  have hbb4 : m4.blocks bb = m3.blocks bb := hmut4.2.1 bb hbbne
  have hbid4 : m4.blocks bid = m3.blocks bid := hmut4.2.1 bid hbidne
  have hslot4 : GzrdSlotOK m4 bid := ⟨sblk, hbid4.trans hsb, hsr, hsk', hsal, hsin⟩
  have FT := gzrd_frozenStep_mono (fun b h => h.elim id False.elim) (gzrd_frozenStep_trans hown2 F3 F4)
  have hgot4 : (got + BitVec.setWidth 64 k).toNat = got.toNat + k.toNat :=
    gzrd_bv_add_toNat (Nat.lt_of_le_of_lt (by rw [← hsum]; exact Nat.add_le_add_left hkl _) len.isLt)
  have hlen4 : (lenC - BitVec.setWidth 64 k).toNat = lenC.toNat - k.toNat := gzrd_bv_sub_toNat hkl
  have hrd4 : (got + BitVec.setWidth 64 k).toNat = 0 ∨
      Readable m4 (.ptr bb boff) (got + BitVec.setWidth 64 k).toNat := by
    rw [hgot4]; exact hrd.imp id (Readable.congr_block hbb4)
  have hpres4 := hpres.trans (PreservesOutsideRange.congr_block rfl hbb4 (PreservesOutsideRange.refl m3 bb boff _))
  have hwr4 : Writable m4 (.ptr bb off') (lenC - BitVec.setWidth 64 k).toNat := by
    refine ⟨bb, off', bblk, rfl, hbb4.trans hbb, hrw, ?_⟩
    rw [hlen4]; simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hoff4 : off'.toInt = boff.toInt + (got + BitVec.setWidth 64 k).toNat := by
    rw [hgot4, hoff', hoff]; push_cast; omega
  have hsum4 : (got + BitVec.setWidth 64 k).toNat + (lenC - BitVec.setWidth 64 k).toNat = len.toNat := by
    rw [hgot4, hlen4]; omega
  have HXo := gzrd_read_exit (strict := strict) (contracts := contracts) h gzrd_read_ret
  dsimp only [gzrdBlk51]
  rw [gzrd_exitBlockR]
  · refine (gzrd_read_next HXo E (fun hl he0 => ⟨⟨hst4, FT, b1, b2, fun hi => Or.inl (hT4 hi), hsum4,
      Nat.pos_of_ne_zero (fun h0 => hl (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))), hoff4, hrd4, hpres4, hwr4, hd,
      hslot4, hskip4⟩, fun hs => ?_⟩) (fun _ => ⟨hst4, FT, b1, b2, hT4, hsum4, hoff4, hrd4, hpres4, hd, hslot4,
      by rw [hbb4, hbb]; rfl, GzrdSkipHaveOK.of_skip0 hskip4⟩)).1
    rw [hn hs, gzrdReadMeas_eq, gzrdReadMeas_eq]
    obtain ⟨hb13, hcase⟩ := hmeas hs
    obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp (hbud1 hs)
    obtain ⟨rb', hrb', hle'⟩ := hb13 rb hrb
    rw [hrb, hrb']
    dsimp only [Option.getD]
    rw [hlen4]
    have hph : gzrdReadPhase prog.tags m4 gw.gzBid = gzrdReadPhase prog.tags m3 gw.gzBid := by
      rw [← hgz3]; exact hph4
    rw [hph]
    refine gzrdReadMeasN_lt2 (gzrdReadPhase_le _ _ _) hle' (Nat.sub_le _ _) ?_
    rcases hcase he0 with hk0 | hlt | hp
    · left; omega
    · obtain ⟨rb'', h2, hlt'⟩ := hlt rb hrb; rw [hrb'] at h2; cases h2; exact Or.inr (Or.inl hlt')
    · exact Or.inr (Or.inr hp)
  · rfl
  · rfl

end Zlib.Proof.GzreadRd
