import Zlib.Proof.Deflate.Stored.Tail.K

/-!
# `deflate_stored` final block, sub-segment e1: `_tr_stored_block(s, (charf *)s->window + s->block_start,
len, last);` (`Zlib.Proof.DeflateStoredTailL`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsT13Call : AnnStmt := .expr ((CExpr.var "_tr_stored_block").call
  [CExpr.var "s", CExpr.binary .add (CExpr.cast (CTy.typedef "charf" (CTy.int IntKind.i8)).ptr ((CExpr.var "s").arrow "window"))
    ((CExpr.var "s").arrow "block_start"), CExpr.var "len", CExpr.var "last"])

def dsT13Bs : AnnStmt := .expr (.assign .addEq ((CExpr.var "s").arrow "block_start") (.var "len"))

def dsT13Fp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  (dsT13Rest prog gEnv m0 os0).getD 2 .nop

theorem dsT13Rest_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsT13Rest prog gEnv m0 os0 = [dsT13Call, dsT13Bs, dsT13Fp prog gEnv m0 os0] := rfl

/-! ## Helpers -/

theorem ds_evalPtrAdd_1 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {el : CTy} {o : Nat} {d : Int}
    (hb : m.blocks b = some blk) (hsz_ty : sizeofTy tags el = 1) (ho : o ≤ blk.size)
    (h0 : 0 ≤ (o : Int) + d) (h1 : (o : Int) + d ≤ (blk.size : Int)) :
    Sem.evalPtrAdd cfg tags m (.ptr b (Int64.ofNat o)) el d =
      some (.ptr b (Int64.ofNat ((o : Int) + d).toNat)) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hmax : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz_ty]; rfl
  have hoff := int64_ofNat_toInt_dw (n := o) (by omega)
  unfold Sem.evalPtrAdd
  by_cases hz : (d == 0 && cfg.allowAddZeroAny) = true
  · have hd : d = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hz; exact hz.1
    subst hd
    simp only [hz, ↓reduceIte, Int.add_zero, Int.toNat_natCast]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rw [hmax, hoff]
    have h2 : (0 ≤ (o : Int) + d * 1 && (o : Int) + d * 1 ≤ (blk.size : Int)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hb, h2, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, Option.pure_def]
    rw [ds_int64_ofNat_eq_ofInt, Int.toNat_of_nonneg h0, Int.mul_one]

theorem ds_sizeof_charf (tags : TypeEnv) : sizeofTy tags (.typedef "charf" (.int .i8)) = 1 := by
  rw [← sizeofTy_unqual, show (CTy.typedef "charf" (CTy.int IntKind.i8)).unqual = .int .i8 from rfl,
    sizeofTy_int]; decide

/-- Window facts of the invariant. -/
theorem ds_inv_win2 {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m sp dw) :
    ∃ (ws hw : Nat) (wblk : Block),
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "window_size" = some ws ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) ∧
      m.blocks dw.winBid = some wblk ∧ ws ≤ wblk.size ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧ hw ≤ ws ∧
      (∀ ss, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss → ss ≤ hw) ∧
      ∀ j < hw, ∃ u : UInt8, wblk.bytes j = .byte u := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsz, wmask, winSize, _, _, _, w4, _, _, _, _, _,
    hwin, ⟨blk, hblk, _, _, hbsz, _⟩, _, _, _, _, _, bsS, _, _, _, ssS, _, look, _, _, _, _, _, _, _, hwv, wblk,
    _, _, _, _, q5, _, _, _, _, _, _, _, _, _, rhw, _, _, l3, l4, _, _, _, _, _, _, _, _, hwb, hbytes⟩
  have e := hblk.symm.trans hwb
  simp only [Option.some.injEq] at e
  subst e
  exact ⟨winSize, hwv, blk, w4, hwin, hblk, hbsz, rhw, l3,
    fun ss hss => by rw [Option.some.inj (hss.symm.trans q5)]; omega, hbytes⟩

theorem ds_t13_coerce (m : Mem) (stBid winBid : BlockId) (o : Int64) (lenv : BitVec IntKind.u32.bits)
    (lastv : BitVec IntKind.i32.bits) (t1 t2 t3 t4 : CTy) :
    Sem.coerceCallArgs m (Zlib.Trees.treesTU_fn__tr_stored_block.params.map (·.ty))
      Zlib.Trees.treesTU_fn__tr_stored_block.variadic
      [(Val.ptr stBid 0, t1), (Val.ptr winBid o, t2), (.int .u32 lenv, t3), (.int .i32 lastv, t4)] =
      some [.ptr stBid 0, .ptr winBid o, .int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 lenv)),
        .int .i32 lastv] := by
  refine coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
    (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
      (coerceCallArgs_cons_nonvariadic ?_
        (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_) (coerceCallArgs_nil m))))
  · unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩
  · unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩
  · rfl
  · unfold ValScalarTyped; exact ⟨_, rfl⟩

theorem ds_u64_of_u32_toNat (v : BitVec IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 v)).toNat = v.toNat := by
  show (BitVec.ofInt IntKind.u64.bits (v.toNat : Int)).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (by decide))

/-! ## Sub-segment e1 -/

/-- State after `_tr_stored_block(...)`: a `DsTailG` state `sh` and the call's frozen post. -/
def DsTailG1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  ∃ sh : SymState, DsTailG prog gEnv m0 os0 s0 stBid flush n sh ∧ s.regs = sh.regs ∧ s.stack = sh.stack ∧
    ∃ (winBid : BlockId) (o : Int64) (lenv : BitVec IntKind.u32.bits) (lastv : BitVec IntKind.i32.bits),
      sh.regs.lookup "len" = some (.int .u32 lenv, .int .u32) ∧
      sh.regs.lookup "last" = some (.int .i32 lastv, .int .i32) ∧
      FrozenTrStoredBlockPost prog gEnv m0 os0 sh.mem sh.os
        [.ptr stBid 0, .ptr winBid o, .int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 lenv)),
          .int .i32 lastv] .void s.mem s.os

/-- Obligation (final block, sub-segment e2): `s->block_start += len; flush_pending(s->strm);` and the block
exit, from `DsTailG1` to `DsTailE`. -/
def DsTailEmit2VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits) (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailG1 prog gEnv m0 os0 s0 stBid flush n s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := fun t => DsTailE prog gEnv m0 os0 s0 stBid flush (t.exitBlock n 0) } s
      [dsT13Bs, dsT13Fp prog gEnv m0 os0]

/-- The `_tr_stored_block` call statement, given the callee precondition. -/
theorem ds_t13_call_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {dw : DeflateWitness} {bs : Int}
    {lenv : BitVec IntKind.u32.bits} {lastv : BitVec IntKind.i32.bits}
    (hsr' : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy))
    (hlen' : r.lookup "len" = some (.int .u32 lenv, .int .u32))
    (hlast' : r.lookup "last" = some (.int .i32 lastv, .int .i32))
    (hreg : r.lookup "_tr_stored_block" = none)
    (hwin : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0))
    (hbs_rf : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits bs)))
    (hbt : (BitVec.ofInt IntKind.i64.bits bs).toInt = bs)
    (hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr dw.winBid (Int64.ofNat 0))
      (.typedef "charf" (.int .i8)) bs = some (.ptr dw.winBid (Int64.ofNat bs.toNat)))
    (hpre : TrStoredBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, .ptr dw.winBid (Int64.ofNat bs.toNat),
      .int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 lenv)), .int .i32 lastv])
    (hk : ∀ m1 os1, FrozenTrStoredBlockPost prog gEnv m0 os0 m os [.ptr dw.stBid 0,
      .ptr dw.winBid (Int64.ofNat bs.toNat), .int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 lenv)),
      .int .i32 lastv] .void m1 os1 → Kc.normal (SymState.mk r [] m1 os1)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] m os) dsT13Call := by
  have hok := internalStateLayoutOK_of_init h
  let ftsb := TreesCore.trStoredBlockSpec' h userExt
  unfold dsT13Call
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos__tr_stored_block ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_trStoredBlock]; dsimp only [CallSpec.toCallContract]
  refine ⟨ftsb.sym_eq, ftsb.retTy_eq.symm, by rw [ftsb.paramTys_eq], ftsb.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hsr', vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk, vcExprR_cast_mk]
  refine vcExprR_arrow_readField?_schema hok hsr' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwin ?_
  refine vcCast_of_pure (rv := .ptr dw.winBid 0) rfl ?_
  refine vcExprR_arrow_readField?_schema hok hsr' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hbs_rf ?_
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl, hbt,
    show (Val.ptr dw.winBid 0) = Val.ptr dw.winBid (Int64.ofNat 0) from rfl, hadd, Option.map]
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlen', vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlast', vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [ftsb.paramTys_eq, ftsb.variadic_eq, ds_t13_coerce]
  dsimp only
  rw [ftsb.pre_eq]
  refine ⟨hpre, fun rv m1 os1 hp => ?_⟩
  rw [ftsb.post_eq] at hp
  have hrv : rv = .void := hp.1.1
  subst hrv
  exact hk m1 os1 hp

theorem ds_t13_arith (bs : Int) (ss hw ws bsz lftN lenN hvN bvN pbs : Nat)
    (hbs0 : 0 ≤ bs) (elft : (lftN : Int) = ss - bs) (hss : ss ≤ hw) (hhw : hw ≤ ws) (hws : ws ≤ bsz)
    (hbsz : bsz < 2 ^ 63) (hlen1 : lenN ≤ lftN) (hlen2 : lenN ≤ hvN)
    (hhv : hvN = min (pbs - (bvN + 42) / 8) 65535) (hbv : bvN < 8) (hp : 6 ≤ pbs) :
    bs.toNat < 2 ^ 63 ∧ (0 : Int) ≤ ((0 : Nat) : Int) + bs ∧ ((0 : Nat) : Int) + bs ≤ (bsz : Int) ∧
    (((0 : Nat) : Int) + bs).toNat = bs.toNat ∧ bs.toNat + lenN ≤ bsz ∧ bs.toNat + lenN ≤ hw ∧
    0 + (bvN + 10) / 8 + 4 + lenN ≤ pbs := by
  omega

theorem ds_toNat_lt8 (x : Int) (h0 : 0 ≤ x) (h : x < 8) : x.toNat < 8 := by omega

theorem dsTailEmitVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hE2 : DsTailEmit2VC h userExt) : DsTailEmitVC h userExt := by
  intro K s0 s stBid flush mb used n hr0 hs0 hent hg hR
  obtain ⟨r, stk, m, os⟩ := s
  have hg0 := hg
  obtain ⟨r0, lenv, lft, hv, lastv, ai, hF, _, hstk, _, hregs, hL, hH, _, elen, elast⟩ := hg
  obtain ⟨⟨⟨_, _, hsr, _, _, _, _, hT, hpend, hsym, ⟨pb, hpbuf, hpout⟩, _, ⟨bvI, hbvI, hbv8⟩, _, _, _, hoth,
    ⟨bs, hbsR, hbs0⟩, _⟩, hlast0, hregsD, _⟩, hv', mbk, lft', hH', _, hL', bvN, pbs, wsz, ss, bs', rbv, rpbs, _, rss,
    rbs, ehv, _, elft⟩ := hF
  simp only at hstk hregs hsr hT hpend hsym hpbuf hpout hbvI hoth hbsR hH' hL' rbv rpbs rss rbs hlast0 hregsD
  subst hstk
  have e1 := ds_reg_u32_uniq hH' hH
  have e2 := ds_reg_u32_uniq hL' hL
  have e3 : bs' = bs := Option.some.inj (rbs.symm.trans hbsR)
  subst hv' lft' bs'
  obtain ⟨hlib, dw, sbL, soffL, _, _, _, _, _, _, _, _, hstd, _, _, _, _, _, _, _, hinvm, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hT
  subst hstd
  obtain ⟨ws, hw, wblk, _, hwin, hwb, hwsz, _, hhw, hsshw, hbytes⟩ := ds_inv_win2 hinvm
  have hssle := hsshw ss rss
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hb1, hb2, hbs_rf⟩ := ds_rf_i64b hok rfl (by deflate_schema_field_tac) rfl hbsR
  rcases hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs2, _, _, _, _, _, _, _, _, biValid, _, _,
      _, r2, r3, _, _, _, _, _, _, _, _, _, r13, _, k1, k2, k3, _, _, _, k7, _⟩
  have hbvN' := readNatField?_of_readIntField?_nonneg r13 k7
  have ebv : bvN = biValid.toNat := Option.some.inj (rbv.symm.trans hbvN')
  have ebi : biValid = bvI := Option.some.inj (r13.symm.trans hbvI)
  have epbs : pbs2 = pbs := Option.some.inj (r2.symm.trans rpbs)
  have epb : pb = dw.pbufBid := by
    have e := hpbuf.symm.trans r3
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at e
    exact e
  subst epb
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, not_or] at hnd
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hlenle : lenv.toNat ≤ lft.toNat ∧ lenv.toNat ≤ hv.toNat := by
    rw [elen]; exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  have hbv8' : bvN < 8 := by rw [ebv, ebi]; exact ds_toNat_lt8 bvI (ebi ▸ k7) hbv8
  have hp6 : 6 ≤ pbs := by rw [← epbs, k3]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 4 k1)
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := ds_t13_arith bs ss hw ws wblk.size lft.toNat lenv.toNat hv.toNat bvN pbs
    hbs0 elft hssle hhw hwsz hszlt hlenle.1 hlenle.2 ehv hbv8' hp6
  have hto64 : (Int64.ofNat bs.toNat).toInt = (bs.toNat : Int) := int64_ofNat_toInt_dw A1
  have hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr dw.winBid (Int64.ofNat 0))
      (.typedef "charf" (.int .i8)) bs = some (.ptr dw.winBid (Int64.ofNat bs.toNat)) := by
    rw [ds_evalPtrAdd_1 hwb (ds_sizeof_charf _) (Nat.zero_le _) A2 A3, A4]
  have hbt := ds_i64_toInt bs hb1 hb2
  -- the registers of the current state
  have hsr' : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by
    rw [hregs, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
  have hlen' : r.lookup "len" = some (.int .u32 lenv, .int .u32) := by
    rw [hregs, RegEnv.lookup_set_ne _ _ _ (by decide)]
    obtain ⟨vl, hvl⟩ := hregsD "len" (by simp)
    exact RegEnv.lookup_set_eq _ hvl
  have hlast' : r.lookup "last" = some (.int .i32 lastv, .int .i32) := by
    rw [hregs]
    exact RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlast0)
  have hreg : r.lookup "_tr_stored_block" = none := by
    rw [hregs, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]
    exact hoth _ (by simp)
  have hsl : (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 lenv)).toNat = lenv.toNat := ds_u64_of_u32_toNat lenv
  rw [dsT13Rest_shape]
  have e : [dsT13Call, dsT13Bs, dsT13Fp prog gEnv m0 os0] = [dsT13Call] ++ [dsT13Bs, dsT13Fp prog gEnv m0 os0] := rfl
  rw [e]
  refine vcStmtListGen_append (J := DsTailG1 prog gEnv m0 os0 s0 dw.stBid flush n)
    (fun _ => rfl) (fun _ => rfl) (ds_list_single ?_)
    (fun s' hs' => hE2 K s0 s' dw.stBid flush mb used n hr0 hs0 hent hs' hR)
  refine ds_t13_call_vc h userExt hsr' hlen' hlast' hreg hwin hbs_rf hbt hadd
    ⟨hlib, .ptr dw.stBid 0, .ptr dw.winBid (Int64.ofNat bs.toNat),
    BitVec.ofInt IntKind.u64.bits (valIntNum .u32 lenv), lastv, .ptr sbL soffL, sbL, soffL, dw, 0, bvN, pbs,
    rfl, ?_, rfl, rfl, hinvm, hsbo, hpout, hsym, hpend, rbv, rpbs, ?_, Or.inr ⟨?_, ?_⟩⟩
    (fun m1 os1 hp => ⟨SymState.mk r [] m os, hg0, rfl, rfl, dw.winBid, _, lenv, lastv, hlen', hlast', hp⟩)
  · rw [elast]; split <;> decide
  · rw [hsl]; exact A7
  · refine ⟨dw.winBid, _, wblk, rfl, hwb, inBounds_iff.mpr ⟨by rw [hto64]; exact Int.natCast_nonneg _, by
      rw [hto64, Int.toNat_natCast, hsl]; exact A5⟩, fun i hi => ?_⟩
    rw [hto64, Int.toNat_natCast]
    rw [hsl] at hi
    exact hbytes _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) A6)
  · intro b hb
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    rintro (h1 | h1 | h1)
    · exact hnd.1.1 h1.symm
    · exact hnd.2.1.2.2 h1
    · exact hsbo (by rw [← h1]; simp [DeflateWitness.ownedList])
end Zlib.Proof
