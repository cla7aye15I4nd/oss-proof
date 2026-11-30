import Zlib.Proof.Gzwrite.Api.Putc3
import Zlib.Proof.Gzread.Load.VC5
import Zlib.Proof.Gzwrite.Wr.Store
import Zlib.Proof.Gzwrite.Api.FlushTop
import Zlib.Proof.Gzwrite.Wr.W3

/-! # `gzputc`: `buf[0] = (unsigned char)c; if (gz_write(state, buf, 1) != 1) return -1; return c & 0xff;`
(`Zlib.Proof.GzwriteApiPutc4`) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzwa_evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {wb : BlockId} {off : Int64}
    {wblk : Block} {idx : Int} {el : CTy} (hsz1 : sizeofTy tags el = 1) (hb : m.blocks wb = some wblk)
    (h0 : 0 ≤ off.toInt + idx) (h1 : off.toInt + idx ≤ wblk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr wb off) el idx = some (.ptr wb (Int64.ofInt (off.toInt + idx))) := by
  unfold Sem.evalPtrAdd
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [hz, ↓reduceIte]
    have hi : idx = 0 := by simp at hz; exact hz.1
    subst hi; simp only [Int.add_zero, Int64.ofInt_toInt]
  · simp only [Bool.not_eq_true] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    simp [hb, hsz1, bind, Option.bind, guard, h0, h1, Pure.pure]

theorem gzwa_vcAssignPlaceFinish_u8 {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {blk : Block} {v : BitVec 8}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw) (hsz : 1 ≤ blk.size) (hmh : ∀ p ∈ mh, p.1 ≠ b)
    (hk : ∀ m', Sem.writeVal s.mem b 0 (.int .u8) (.int .u8 v) = some m' →
      K (.int .u8 v) (.int .u8) { s with mem := m' } mv ((b, 0, sizeofTy prog.tags (.int .u8)) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b 0 (.int .u8) (.int .u8 v) (.int .u8) K := by
  have hin' : Mem.inBounds blk 0 IntKind.u8.bytes = true := by
    simp only [Mem.inBounds, IntKind.bytes]; simp; omega
  have hal' : Mem.isAligned blk 0 IntKind.u8.align = true := by
    simp [Mem.isAligned, IntKind.align, IntKind.bytes, Nat.mod_one]
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := .int .u8) (v := .int .u8 v) rfl rfl hb hrw hal' hin' rfl
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk, hb⟩, fun p hp => Or.inl (hmh p hp), ?_⟩
  simp only [Sem.assignOpToBin?]
  refine Zlib.Proof.GzlibCore.vcCast_int rfl ?_
  have hc : Sem.ofIntCast IntKind.u8 (valIntNum IntKind.u8 v) = .int .u8 v := by
    simp [Sem.ofIntCast, valIntNum, IntKind.signed]
  rw [hc]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [hm']
  exact hk m' hm'

theorem gzwa_slot_of_write {m4 m5 : Mem} {bid : BlockId} {blk : Block} {lo hi : Nat}
    (hb4 : m4.blocks bid = some blk) (hk : blk.kind = .stack) (hmut : MemMutRange m4 m5 bid lo hi) :
    StackSlotExt [bid] (dropBlks m4 [bid]) m5 where
  next_le := by rw [dropBlks_nextBlock]; exact hmut.1
  abs_clean := fun b hb => dropBlks_blocks_mem _ _ hb
  agree := fun b hb => by
    rw [dropBlks_blocks_not_mem _ _ hb]
    exact hmut.2.1 b (fun e => hb (by simp [e]))
  lt_next := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b
    obtain ⟨blk', hb', _⟩ := hmut.2.2 blk hb4
    exact lt_nextBlock_of_some hb'
  is_stack := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b
    obtain ⟨blk', hb', hmeta, _⟩ := hmut.2.2 blk hb4
    exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩

theorem gzwa_stepPre_lift {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {bs : List BlockId}
    {mC m5 : Mem} {os : OSState} {gw : GzWitness}
    (hslot : StackSlotExt bs mC m5) (hp : GzWriteStepPre prog gEnv m0 os0 mC os gw) :
    GzWriteStepPre prog gEnv m0 os0 m5 os gw := by
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, hms⟩ := hp
  have hga : m5.blocks gw.gzBid = mC.blocks gw.gzBid :=
    hslot.agree gw.gzBid (hslot.not_mem_of_some hinv.2.1.choose_spec.1)
  exact ⟨hslot.libGlobalsOk hlib, hslot.mono_gzStateInv hinv,
    by rw [readIntField?_congr_block prog.tags hga]; exact hmode, hfresh, hslot.osStrerrorValid hsv,
    hms.congr_block hga rfl⟩

theorem gzwa_vcBinary_u64_ne1 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {t1 : CTy}
    (ht1 : t1.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk0 : a = 1 → K (.int .i32 0) (.int .i32)) (hk1 : a ≠ 1 → K (.int .i32 1) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .u64 a) t1 (Sem.ofIntCast .i32 1) (.int .i32) K := by
  have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, true_and]
  have h0 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
  rw [h0]
  by_cases ha : a = 1
  · subst ha; exact hk0 rfl
  · have hne : (a.toNat : Int) ≠ ((1 : Nat) : Int) := fun he => ha (BitVec.eq_of_toNat_eq (by
      have h1 : a.toNat = 1 := by exact_mod_cast he
      simpa using h1))
    have hc : Sem.cmpOrd BinOp.ne (a.toNat : Int) ((1 : Nat) : Int) = true := by
      unfold Sem.cmpOrd; simp only [bne_iff_ne, ne_eq]; exact decide_eq_true hne
    rw [hc]; exact hk1 ha

theorem gzwa_coerce_write_lit1 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {m : Mem}
    {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (C : FrozenCallSpec prog cfg ext gzwriteTU_fn_gz_write Pre Post) (gz bid : BlockId) (t1 t2 : CTy) :
    Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gz 0, t1), (.ptr bid 0, t2), (Sem.ofIntCast .i32 1, .int .i32)] =
      some [.ptr gz 0, .ptr bid 0, .int .u64 1] := by
  have h1 : Sem.castVal m (.typedef "gz_statep" (.ptr gzStateAnonTy)) (.ptr gz 0) = some (.ptr gz 0) :=
    (vst_ptr (ty := .typedef "gz_statep" (.ptr gzStateAnonTy)) gz 0).castVal_self m
  have h2 : Sem.castVal m (.typedef "voidpc" CTy.void.const_.ptr) (.ptr bid 0) = some (.ptr bid 0) :=
    (vst_ptr (ty := .typedef "voidpc" CTy.void.const_.ptr) bid 0).castVal_self m
  have h3 : Sem.castVal m (.typedef "z_size_t" (.int .u64)) (Sem.ofIntCast .i32 1) = some (.int .u64 1) := rfl
  rw [C.paramTys_eq, C.variadic_eq]
  dsimp only [gzwriteTU_fn_gz_write, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard,
    Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure, List.take, List.drop]
  rw [h1, h2, h3]; rfl

/-- Callee environment of `gzputc`: `gzwaSpecs` plus the corrected `gz_write`. -/
noncomputable def gzwaPutcSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (Zlib.Proof.GzwriteWr.GzWritePreT prog gEnv m0 os0) (Zlib.Proof.GzwriteWr.GzWritePostC prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (gzwaSpecs h userExt Zc Cc) Wc.spec

/-- `buf[0] = (unsigned char)c; if (gz_write(state, buf, 1) != 1) return -1; return c & 0xff;` -/
theorem gzwa_putc_slow {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (Zlib.Proof.GzwriteWr.GzWritePreT prog gEnv m0 os0) (Zlib.Proof.GzwriteWr.GzWritePostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_write" = some Wc.spec.toCallContract)
    {m : Mem} {os : OSState} {gw : GzWitness} {c : BitVec 32} {k : ContPost} {bid : BlockId} {mA : Mem}
    {m4 : Mem} {os4 : OSState} {gw4 : GzWitness} {hv : Val}
    (hpre : GzwaPre prog gEnv m0 os0 0 GzwaExtraI32 m os [.ptr gw.gzBid 0, .int .i32 c])
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzputc (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 c]).onReturn)
    (hslotA : StackSlotExt [bid] m mA) (hinvA : GzStateInv prog.tags gEnv mA gw)
    (hbufA : ∃ blk, mA.blocks bid = some blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧ 1 ≤ blk.size)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 mA os gw m4 os4 gw4) (hrest4 : GzwaRest prog.tags m4 gw.gzBid) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaPutcRegsH gw.gzBid c hv, stack := [("buf", bid, gzwaPutcBufTy)], mem := m4, os := os4 }
      ((gzwaPutcTail).drop 1) := by
  obtain ⟨blk, hbA, hkA, hrw, hsz1⟩ := hbufA
  have hbid4 : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hspp := F.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb4 : m4.blocks bid = some blk := (hspp.2 bid blk hbA hkA).1 (fun h => h)
  have hstkA : ∀ x ∈ [bid], ∀ b0, mA.blocks x = some b0 → b0.kind = .stack → m4.blocks x = some b0 :=
    fun x _ b0 hb0 hk0 => (hspp.2 x b0 hb0 hk0).1 (fun h => h)
  have F' := F.drop hslotA hstkA hpre.1
  dsimp only [gzwaPutcTail, gzwaPutcCfg, gzwriteTU_fn_gzputc, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  try simp only [List.elem, List.contains, BEq.beq, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  unfold vcReadHeapPlace
  dsimp only [gzwaPutcBufTy, CTy.unqual, CTy.decay]
  rw [vcExprR_lit_mk]
  dsimp only [CTy.unqual, Sem.valAsInt?, Sem.ofIntCast]
  rw [gzwa_evalPtrAdd_u8 (by rw [sizeofTy_int]; rfl) hb4 (by simp) (by simp <;> omega)]
  dsimp only
  simp only [isAggTy]
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine Zlib.Proof.GzlibCore.vcCast_int rfl ?_
  have hoff : (Int64.ofInt (Int64.toInt 0 + if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt
      else ↑(BitVec.ofInt IntKind.i32.bits 0).toNat)) = (0 : Int64) := by decide
  rw [hoff, show Sem.ofIntCast IntKind.u8 (valIntNum IntKind.i32 c) = Val.int .u8 (BitVec.ofInt 8 c.toInt) from rfl]
  refine gzwa_vcAssignPlaceFinish_u8 hb4 hrw hsz1 (fun _ hp => by cases hp) (fun m5 hw5 => ?_)
  have hmut5 := memMutRange_of_writeVal_int hb4 hw5
  have hgz_bid : gw.gzBid ≠ bid := fun he => by
    obtain ⟨gblk, hgb, hgk, _⟩ := hinvA.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
    rw [he, hbA] at hgb; cases hgb; rw [hkA] at hgk; cases hgk
  have hrest5 : GzwaRest prog.tags m5 gw.gzBid := hrest4.congr_block (hmut5.2.1 _ hgz_bid)
  have hslotC := gzwa_slot_of_write hb4 hkA hmut5
  have hpreC : GzWriteStepPre prog gEnv m0 os0 (dropBlks m4 [bid]) os4 gw4 := Zlib.Proof.GzwriteWr.gzww_pre_of_post F'.1
  have hpre5 := gzwa_stepPre_lift hslotC hpreC
  have hread : Readable m5 (.ptr bid 0) 1 := by
    refine ⟨bid, 0, _, rfl, writeBytes_blocks_eq hb4 (writeVal_int_writeBytes hb4 hw5), ?_, fun i hi => ?_⟩
    · simp only [Mem.inBounds]; simp; omega
    · have : i = 0 := by omega
      subst this
      simp [Mem.encodeInt, IntKind.bytes]
  have hdisj : DisjointFrom (.ptr bid 0)
      (fun b => b ∈ gw4.ownedList ∨ b = os4.errnoBlk ∨ os4.strerrorBlk = some b) := by
    intro b hb hbad
    simp only [PtrBlock, Option.some.injEq] at hb
    have hb' : b = bid := hb.symm
    subst hb'
    have hnone : (dropBlks m4 [b]).blocks b = none := dropBlks_blocks_mem _ _ (.head _)
    obtain ⟨hlibC, hinvC, _, _, hsvC, _⟩ := hpreC
    rcases hbad with e | e | e
    · obtain ⟨blk', hb', _⟩ := hinvC.owned_heap b e
      rw [hnone] at hb'; cases hb'
    · obtain ⟨eblk, heblk, _⟩ := hlibC.2.2.errnoValid
      rw [← e, hnone] at heblk; cases heblk
    · obtain ⟨_, _, _, blk', hb', _⟩ := hsvC b e
      rw [hnone] at hb'; cases hb'
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_write ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨Wc.sym_eq, Wc.retTy_eq.symm, by rw [Wc.paramTys_eq], Wc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  unfold vcReadHeapPlace
  dsimp only [gzwaPutcBufTy, CTy.unqual, CTy.decay]
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [gzwa_coerce_write_lit1 Wc gw.gzBid bid]
  dsimp only
  rw [Wc.pre_eq]
  have hpreT := gzwa_preT_of_rest (gz := gw.gzBid) ⟨gw4, .ptr bid 0, 1, by rw [hbid4] <;> rfl, hpre5, Or.inr hread, hdisj⟩
    hrest5
  refine ⟨hpreT, fun rv m6 os6 hpo => ?_⟩
  rw [Wc.post_eq] at hpo
  have hrest6 := HWr m5 os4 gw.gzBid (.ptr bid 0) _ _ m6 os6 hpreT hpo hrest5
  obtain ⟨gw6, _, F6, _⟩ := hpo.2 gw4 (.ptr bid 0) 1 (by rw [hbid4] <;> rfl) hpre5
  obtain ⟨r, hrv⟩ : ∃ r : BitVec 64, rv = .int .u64 r := by
    obtain ⟨⟨⟨_, _, _, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
  subst hrv
  obtain ⟨blk5, hb5, hmeta5, _⟩ := hmut5.2.2 blk hb4
  have hk5 : blk5.kind = .stack := hmeta5.2.2.2.1.trans hkA
  have hspp6 := F6.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb6 : m6.blocks bid = some blk5 := (hspp6.2 bid blk5 hb5 hk5).1 (fun h => h)
  have hstk6 : ∀ x ∈ [bid], ∀ b0, m5.blocks x = some b0 → b0.kind = .stack → m6.blocks x = some b0 :=
    fun x _ b0 hb0 hk0 => (hspp6.2 x b0 hb0 hk0).1 (fun h => h)
  have F6' := F6.drop hslotC hstk6 hpreC.1
  have Ftot := gzw_frozenStepPost_trans F' F6'
  have hret : ∀ x : BitVec 32, k.onReturn (.int .i32 x) (m6.freeStack [bid]) os6 := fun x => by
    rw [gzwa_freeStack_singleton ⟨blk5, hb6, hk5⟩, hk]
    exact ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => by
      cases gzWitness_eq_of_inv hb0 (hslotA.mono_gzStateInv hi0) hinvA
      exact ⟨_, Ftot, hrest6.congr_block (dropBlks_blocks_not_mem _ _ (by simpa using hgz_bid))⟩⟩⟩
  rw [vcExprR_lit_mk]
  rw [Wc.retTy_eq]
  refine gzwa_vcBinary_u64_ne1 rfl (fun _ => ?_) (fun _ => ?_)
  · refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine ⟨trivial, ?_⟩
    refine vcReturn_int (k := .i32) rfl ?_
    dsimp only [SymState.exitFn, List.map]
    exact hret _
  · refine vcBranch_int_ne_zero (by decide) ?_
    unfold vcStmtGen
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]
    exact hret _

end Zlib.Proof.GzwriteApi
