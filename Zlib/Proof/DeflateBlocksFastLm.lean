import Zlib.Proof.DeflateBlocksFastLitIns

/-!
# `deflate_fast`: the `longest_match` guard after `INSERT_STRING` (`Zlib.Proof.DeflateBlocksFastLm`)

Old chain head `≠ NIL`: evaluates `hash_head != NIL && s->strstart - hash_head <= MAX_DIST(s)`.
Guard false → literal arm (`fastLitIns_holds`); guard true → narrowed `FastLmPathVCS`
(the `longest_match` call and both arms).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem vcExprR_arrow_paren_fl {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv mh} {e : CExpr} {fld : String} {K} :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.arrow (.paren e) fld) K =
      vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.arrow e fld) K := by
  rw [vcExprR_arrow_mk, vcExprR_paren_mk, vcExprR_arrow_mk]

theorem fastEBR_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastEBR prog gEnv m0 os0 insInv insMeas =
      .binary .le (.binary .sub ((CExpr.var "s").arrow "strstart") (.var "hash_head"))
        (.paren (.binary .sub ((CExpr.var "s").paren.arrow "w_size")
          (.paren (.binary .add (.binary .add (.lit 258) (.lit 3)) (.lit 1))))) := rfl

/-- `s->strstart - hash_head <= MAX_DIST(s)` in `uInt` arithmetic. -/
def fastDistGuard (ss H ws : Nat) : Prop :=
  (BitVec.ofNat 32 ss - BitVec.ofNat 32 H).toNat ≤ (BitVec.ofNat 32 ws - BitVec.ofNat 32 262).toNat

theorem fi_rt (A : BitVec IntKind.u32.bits) :
    valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 A)) = (A.toNat : Int) := by
  show ((BitVec.ofInt 32 (A.toNat : Int)).toNat : Int) = _
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show A.toNat < 2 ^ 32 from A.isLt)]

theorem fast_guard_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {ss ws H : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : r.lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 H), ipTy))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_ws : readField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some (.int .u32 (BitVec.ofNat 32 ws)))
    (hss : ss < 2 ^ 32) (hws : ws < 2 ^ 32) (hH : H < 2 ^ 32)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hk : ∀ c : Bool, (c = true ↔ fastDistGuard ss H ws) →
      K (.int .i32 (if c = true then 1 else 0)) (.int .i32) { regs := r, stack := [], mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] []
      (fastEBR prog gEnv m0 os0 insInv insMeas) K := by
  have hok := internalStateLayoutOK_of_init h
  rw [fastEBR_shape, vcExprR_binary_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  refine vcR_var hhh rfl Val.noConfusion ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty, ipTy]
  rw [show IntKind.u32.usualArith IntKind.u32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_paren_fl]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ws ?_
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast]
  refine vcBin_i32_arith (a := 258) (b := 3) (res := 261) (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  rw [vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast]
  refine vcBin_i32_arith (a := 261) (b := 1) (res := 262) (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  try dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  try rw [show IntKind.u32.usualArith IntKind.u32 = .u32 from rfl]
  refine ⟨trivial, hk _ ?_⟩
  rw [fi_val32 hss, fi_val32 hH, fi_val32 hws,
    show valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 262) = ((262 : Nat) : Int) from by decide,
    fi_rt, fi_rt]
  unfold fastDistGuard Sem.cmpOrd
  simp only [BitVec.ofInt_natCast, decide_eq_true_eq, Int.ofNat_le]
  rfl

/-- Narrowed: the guard holds; `s->match_length = longest_match(s, hash_head)` and both arms
(`deflateBlocksSpecEnv` has no `longest_match` contract yet: M12). -/
def FastLmPathVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss : Nat) (oldHv : BitVec 16) (m3 : Mem) (ws : Nat),
    FastInsCtx prog gEnv m0 os0 s0 n r m os stBid flush look ss oldHv m3 → oldHv ≠ 0 →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some ws →
    fastDistGuard ss oldHv.toNat ws →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m3 os)
      [fastEBT prog gEnv m0 os0 insInv insMeas, fastEC prog gEnv m0 os0 insInv insMeas]

theorem fastAfterInsNZ_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hP : FastLmPathVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FastAfterInsNZVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 r m os n stBid flush look ss oldHv m3 hctx hnz hN
  have hctx' := hctx
  obtain ⟨hl1, hl2, hr0, hs0, hmid, hhh, hlk, h3, hss, wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm,
    hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', _, hpre, _, _, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hregs hpre
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  rcases hpre with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  obtain ⟨sblk0, hsb0, _, _, _, _⟩ := hinv.1.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6', _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6', _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsS, _, _, _, r2, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _,
    q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
  have hm3 := (hmatch mlS maS lkS level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).1
  have ema : maS = 0 := Option.some.inj (q4.symm.trans hma)
  have hml2 : mlS ≤ 2 := by
    rcases Nat.lt_or_ge 2 mlS with hc | hc
    · have := (hm3 (by omega)).1
      omega
    · exact hc
  -- `uInt` reads at `m3` (state block only touched at `ins_h`)
  have hT : ∀ off, (off + 4 ≤ 128 ∨ 132 ≤ off) → off < 2 ^ 63 →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) (.int .u32) =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .u32) := fun off h1 h2 => by
    rw [readVal_eq_of_blocks_eq prog.tags (hmmH.2.1 _ hnd.1.2.2.1), readVal_eq_of_blocks_eq prog.tags (hmmP.2.1 _ hnd.1.2.1),
      hbm.readVal_nat_unchanged hsb0 h2 (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
  obtain ⟨hml32, hml_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q2
  obtain ⟨hss32, hss_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hss
  obtain ⟨hws32, hws_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"w_size", 80, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl r2
  have hss3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss)) := by
    rw [hT 172 (by omega) (by omega)]; simpa [Sem.readVal, CTy.unqual] using hss_rd_t
  have hws3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 80) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 wsS)) := by
    rw [hT 80 (by omega) (by omega)]; simpa [Sem.readVal, CTy.unqual] using hws_rd_t
  have hssN := readNatField?_of_readVal_u32_bl hok (fld := "strstart")
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hss3 hss32
  obtain ⟨_, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hssN
  have hwsN := readNatField?_of_readVal_u32_bl hok (fld := "w_size")
    (fd := ⟨"w_size", 80, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hws3 hws32
  obtain ⟨_, hws_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hwsN
  have hml3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 mlS)) := by
    rw [hT 160 (by omega) (by omega)]; simpa [Sem.readVal, CTy.unqual] using hml_rd_t
  have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hml3 hml32
  obtain ⟨_, hml_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
  have hs_r3 : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  have hhh3 : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "hash_head" =
      some (.int .u32 (BitVec.ofNat 32 oldHv.toNat), ipTy) := RegEnv.lookup_set_eq _ hhh
  -- the literal arm (when `longest_match` is skipped)
  have hEC : vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m3 os)
      [fastEC prog gEnv m0 os0 insInv insMeas] := by
    rw [vcStmtListGen_singleton_mk, fastEC_shape, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r3 (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hml_rf ?_
    rw [vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    rw [u32_rt_bl mlS hml32]
    refine vcBranch_ite_fb (fun hc => False.elim (by unfold Sem.cmpOrd at hc; simp at hc; omega)) (fun _ => ?_)
    rw [vcStmtGen_block_cons_mk]
    refine fastLitIns_holds h userExt ffw ftfb ffp flm _ s0 r m os n dw.stBid flush look ss oldHv m3 mlS hctx' hml3 hml2
      (fun s3 h1 h2 he => ?_)
    show K.normal (s3.exitBlock _ 0)
    rw [SymState.exitBlock_self_bl s3 (by rw [h1]; simp) h2]
    exact hN s3 h1 h2 he
  -- `if (hash_head != NIL && s->strstart - hash_head <= MAX_DIST(s))`
  rw [vcStmtListGen_cons_mk, fastEB_shape, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcR_var hhh3 rfl Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, ipTy]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun _ => ?_) (fun _ => vcBranch_zero_fb ?_)
  · refine fast_guard_vc h hs_r3 hhh3 hss_rf hws_rf hss32 hws32 (by omega) insInv insMeas (fun c hc => ?_)
    refine vcBranch_ite_fb (fun hct => vcBranch_one_fb ?_) (fun _ => vcBranch_zero_fb ?_)
    · have := hP K s0 r m os n dw.stBid flush look ss oldHv m3 wsS hctx' hnz r2 (hc.mp hct) hN
      rw [vcStmtListGen_cons_mk] at this
      exact this
    · exact hEC
  · exact hEC

/-- `deflate_fast` with the finished callees; remaining: the `longest_match` path and the tail. -/
noncomputable def deflateFastSpec_closedAll7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hP : FastLmPathVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateFastSpec_closedAll6 h userExt hHdrSmall insInv insMeas (fastAfterInsNZ_of h userExt _ _ _ _ hP) h3

end Zlib.Proof
