import Zlib.Proof.DeflateBlocksFastIns

/-!
# `deflate_fast` emission with `lookahead ≥ MIN_MATCH`: the `INSERT_STRING` step
(`Zlib.Proof.DeflateBlocksFastLook3`)

Reduces `FastEmitLook3VCS` to `FastAfterInsVCS` (the `longest_match` guard and the two arms, started
from the state right after `INSERT_STRING(s, s->strstart, hash_head)`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Narrowed: the rest of the emission after `INSERT_STRING`, from the explicit insertion facts. -/
def FastAfterInsVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss wm hm : Nat) (pb hb : BlockId) (pblk hblk : Block)
    (W : BitVec 32) (I : Nat) (oldHv : BitVec 16) (m1 m2 m3 : Mem) (blkP blkH : Block),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffMidS fastScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    r.lookup "hash_head" = some (.int .u32 0, ipTy) →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look → 3 ≤ look →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_mask" = some wm →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "hash_mask" = some hm →
    readField? prog.tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) →
    readField? prog.tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) →
    m.blocks pb = some pblk → m.blocks hb = some hblk →
    W.toNat ≤ hm → BlkMut m m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4) →
    Sem.readVal prog.tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) →
    Sem.readVal prog.tags m hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) →
    I = ss &&& wm → m2.blocks pb = some blkP →
    BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv) →
    MemMutRange m1 m2 pb (2 * I) (2 * I + 2) →
    Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * I)) (.int .u16) = some (.int .u16 oldHv) →
    (∀ j, j ≠ I → 2 * j + 2 ≤ pblk.size →
      Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal prog.tags m1 pb (Int64.ofNat (2 * j)) (.int .u16)) →
    m3.blocks hb = some blkH →
    BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 ss)) →
    MemMutRange m2 m3 hb (2 * W.toNat) (2 * W.toNat + 2) →
    Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 ss)) →
    (∀ j, j ≠ W.toNat → 2 * j + 2 ≤ hblk.size →
      Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal prog.tags m2 hb (Int64.ofNat (2 * j)) (.int .u16)) →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m3 os)
      [fastEB prog gEnv m0 os0 insInv insMeas, fastEC prog gEnv m0 os0 insInv insMeas]

theorem fastEmitLook3_of_afterIns {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hA : FastAfterInsVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FastEmitLook3VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 r m os n stBid flush look hl1 hl2 hr0 hs0 hmid hhh hlk h3 hN
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', _, hpre, _, _, _, hhw, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hregs hpre hhw
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, r1, r2, r3, r4, b1, b2, b3, b4, b5,
    r5, hwh, r6, hpbR, hpba, _, hhash, _, _, _, _, ssS, _, lkS, _, _, _, _, _, _, _, hwS, wblk,
    _, _, _, _, q5, _, q7, _, _, _, _, _, _, _, q15, _, c2, c3, c4, _, _, _, _, _, _, _, _, hwb, hwbytes⟩
  obtain ⟨ih, hbits, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6, hmb, k1, k2, k3, k4, k5,
    hrd⟩ := hhash
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst e7
  obtain ⟨hwv, hhwv, hhs1, hhs2, hhwle⟩ := hhw.1
  have e1 : hwv = ssS := Option.some.inj (hhs1.symm.trans q5)
  have e2 : hhwv = hwS := Option.some.inj (hhs2.symm.trans q15)
  subst hwv hhwv
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwh
  rw [hwb, Option.some.injEq] at hwb'; subst hwb'
  obtain ⟨pblk, hpb, _, hpp, hpsz, _⟩ := hpbR
  have hpev := hpba pblk hpb
  obtain ⟨sblk0, hsb0, _, hrw0, hsz0, _⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) b2
  have hpw2 : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) g2
  have hpos1 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpos2 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  subst b3 b4 b5 g3 g4
  obtain ⟨_, r_ih⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl f1
  obtain ⟨_, r_sh⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl f5
  obtain ⟨_, r_ss⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q5
  obtain ⟨_, r_hm⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl f4
  obtain ⟨_, r_wm⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl r3
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hlk
  rw [vcStmtListGen_cons_mk, fastEA_shape, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl lkS hlk32]
  refine vcBranch_ite_fb (fun _ => ?_) (fun hc => False.elim (by unfold Sem.cmpOrd at hc; simp at hc; omega))
  refine fast_insert_stmt_vc h hs_r hhh r_ih r_sh (by omega) r5 r_ss r_hm (by omega) r_wm r6 f6
    (by omega) (by omega) hwb (by omega) (hwbytes _ (by omega)) hsb0 hrw0 hsz0 hba0 hpb hpp (by omega) hpev
    hmb k2 (by omega) k5 (fun i hi => ⟨_, (hrd i (by omega)).choose_spec.1⟩)
    hnd.1.2.1 hnd.1.2.2.1 hnd.2.2.1.1
    (fun W I oldHv m1 m2 m3 blkP blkH hW hbm hrd1 hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH hothH => ?_)
  dsimp only
  exact hA K s0 r m os n dw.stBid flush lkS ssS _ _ dw.prevBid dw.headBid pblk hblk W I oldHv m1 m2 m3 blkP blkH
    hl1 hl2 hr0 hs0 hmid hhh hlk h3 q5 r3 f4 r6 f6 hpb hmb hW hbm hrd1 hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH hothH hN

/-- `deflate_fast` with the finished callees; remaining: the emission after `INSERT_STRING` and the tail. -/
noncomputable def deflateFastSpec_closedAll5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hA : FastAfterInsVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpec_closedAll4 h userExt hHdrSmall insInv insMeas (fastEmitLook3_of_afterIns h userExt _ _ _ _ hA) h3

end Zlib.Proof
