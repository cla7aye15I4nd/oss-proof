import Zlib.Proof.DeflateBlocksFastLook3

/-!
# `deflate_fast` after `INSERT_STRING`: the `hash_head == NIL` case (`Zlib.Proof.DeflateBlocksFastAfterIns`)

If the old chain head was `NIL`, `longest_match` is skipped (`&&` short-circuits) and, since
`match_length ≤ 2`, the literal arm runs. Reduces `FastAfterInsVCS` to `FastAfterInsNZVCS` (old head
`≠ NIL`: the distance guard, `longest_match`, both arms) and `FastLitInsVCS` (literal arm after an insert).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- The facts available right after `INSERT_STRING` (pre-insert memory `m`, post-insert `m3`). -/
def FastInsPost (prog : Prog) (m : Mem) (stBid : BlockId) (ss : Nat) (oldHv : BitVec 16) (m3 : Mem) : Prop :=
  ∃ (wm hm : Nat) (pb hb : BlockId) (pblk hblk : Block) (W : BitVec 32) (I : Nat) (m1 m2 : Mem) (blkP blkH : Block),
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_mask" = some wm ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "hash_mask" = some hm ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) ∧
    m.blocks pb = some pblk ∧ m.blocks hb = some hblk ∧
    W.toNat ≤ hm ∧ BlkMut m m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4) ∧
    Sem.readVal prog.tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) ∧
    Sem.readVal prog.tags m hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) ∧
    I = ss &&& wm ∧ m2.blocks pb = some blkP ∧
    BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv) ∧
    MemMutRange m1 m2 pb (2 * I) (2 * I + 2) ∧
    Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * I)) (.int .u16) = some (.int .u16 oldHv) ∧
    (∀ j, j ≠ I → 2 * j + 2 ≤ pblk.size →
      Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal prog.tags m1 pb (Int64.ofNat (2 * j)) (.int .u16)) ∧
    m3.blocks hb = some blkH ∧
    BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 ss)) ∧
    MemMutRange m2 m3 hb (2 * W.toNat) (2 * W.toNat + 2) ∧
    Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 ss)) ∧
    (∀ j, j ≠ W.toNat → 2 * j + 2 ≤ hblk.size →
      Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal prog.tags m2 hb (Int64.ofNat (2 * j)) (.int .u16))

/-- Common premises of the post-insert obligations. -/
def FastInsCtx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (look ss : Nat) (oldHv : BitVec 16) (m3 : Mem) : Prop :=
  s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
  s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
  s0.regs = fastRegs0S stBid flush ∧ s0.stack = [] ∧
  HuffMidS fastScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } ∧
  r.lookup "hash_head" = some (.int .u32 0, ipTy) ∧
  readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look ∧ 3 ≤ look ∧
  readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
  FastInsPost prog m stBid ss oldHv m3

/-- Narrowed: old chain head `≠ NIL` (distance guard, `longest_match`, both arms). -/
def FastAfterInsNZVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss : Nat) (oldHv : BitVec 16) (m3 : Mem),
    FastInsCtx prog gEnv m0 os0 s0 n r m os stBid flush look ss oldHv m3 → oldHv ≠ 0 →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m3 os)
      [fastEB prog gEnv m0 os0 insInv insMeas, fastEC prog gEnv m0 os0 insInv insMeas]

/-- Narrowed: the literal arm after an `INSERT_STRING` (`match_length ≤ 2`). -/
def FastLitInsVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss : Nat) (oldHv : BitVec 16) (m3 : Mem) (mlv : Nat),
    FastInsCtx prog gEnv m0 os0 s0 n r m os stBid flush look ss oldHv m3 →
    Sem.readVal prog.tags m3 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 mlv)) →
    mlv ≤ 2 →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m3 os)
      [huffTallyBlock, .expr (.incDec .postDec (.arrow (.var "s") "lookahead")),
        .expr (.incDec .postInc (.arrow (.var "s") "strstart"))]

theorem fastAfterIns_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hNZ : FastAfterInsNZVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hLit : FastLitInsVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    FastAfterInsVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 r m os n stBid flush look ss wm hm pb hb pblk hblk W I oldHv m1 m2 m3 blkP blkH hl1 hl2 hr0 hs0 hmid
    hhh hlk h3 hss hwm hhm hpv hhd hpb hhb hW hbm hrd1 hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH hothH hN
  have hctx : FastInsCtx prog gEnv m0 os0 s0 n r m os stBid flush look ss oldHv m3 :=
    ⟨hl1, hl2, hr0, hs0, hmid, hhh, hlk, h3, hss,
      wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
      hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩
  by_cases hz : oldHv ≠ 0
  · exact hNZ K s0 r m os n stBid flush look ss oldHv m3 hctx hz hN
  have hz' : oldHv = 0 := Decidable.of_not_not hz
  subst hz'
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', _, hpre, _, _, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hregs hpre
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  -- `match_length ≤ 2` at `m`, and unchanged at `m3`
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
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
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
  obtain ⟨hml32, hml_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q2
  have hml_rd : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 mlS)) := by simpa [Sem.readVal, CTy.unqual] using hml_rd_t
  have hml3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 mlS)) := by
    rw [readVal_eq_of_blocks_eq prog.tags (hmmH.2.1 _ hnd.1.2.2.1), readVal_eq_of_blocks_eq prog.tags (hmmP.2.1 _ hnd.1.2.1),
      hbm.readVal_nat_unchanged hsb0 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hml_rd
  have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hml3 hml32
  obtain ⟨_, hml_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
  have hs_r3 : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 (0 : BitVec 16).toNat)) ipTy).lookup "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  have hhh3 : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 (0 : BitVec 16).toNat)) ipTy).lookup "hash_head" =
      some (.int .u32 (BitVec.ofNat 32 (0 : BitVec 16).toNat), ipTy) := RegEnv.lookup_set_eq _ hhh
  -- `if (hash_head != NIL && …)`: false
  rw [vcStmtListGen_cons_mk, fastEB_shape, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcR_var hhh3 rfl Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, ipTy]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun hc => absurd hc (by decide)) (fun _ => ?_)
  refine vcBranch_zero_fb ?_
  try dsimp only
  -- `if (s->match_length >= MIN_MATCH)`: false, literal arm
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
  refine hLit _ s0 r m os n dw.stBid flush look ss 0 m3 mlS hctx hml3 hml2 (fun s3 h1 h2 he => ?_)
  show K.normal (s3.exitBlock _ 0)
  rw [SymState.exitBlock_self_bl s3 (by rw [h1]; simp) h2]
  exact hN s3 h1 h2 he

end Zlib.Proof
