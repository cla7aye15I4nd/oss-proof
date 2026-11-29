import Zlib.Proof.DeflateBlocksScratch

/-!
# `deflate_rle` with the scratch-register loop invariant (`Zlib.Proof.DeflateBlocksRleS`)

Replay of `DeflateBlocksRleVC` / `RleTail` / `RleBody` / `RleS1` / `RleRest` against
`blockLoopInvS rleScratch` (`prev`, `scan`, `strend` are free across iterations).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000


def rleBytePtrTyS : CTy := (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr

def rleRegs0S (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : RegEnv :=
  [("strend", .undef, rleBytePtrTyS), ("scan", .undef, rleBytePtrTyS), ("prev", .undef, .typedef "uInt" (.int .u32)),
   ("bflush", .undef, .int .i32), ("flush", .int .i32 flush, .int .i32), ("s", .ptr stBid 0, huffSPtrTy)]

/-- The annotated `for (;;)` body of `deflate_rle`. -/
def rleForBodyS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match deflateRleAnnS prog gEnv m0 os0 scanInv scanMeas with
  | .block (_ :: _ :: _ :: .forLoop _ _ _ b _ _ :: _) => b
  | _ => .nop

theorem deflateRleAnn_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    deflateRleAnnS prog gEnv m0 os0 scanInv scanMeas =
      .block (.decl { name := "bflush", ty := .int .i32 } ::
        .decl { name := "prev", ty := .typedef "uInt" (.int .u32) } ::
        .decls [{ name := "scan", ty := rleBytePtrTyS }, { name := "strend", ty := rleBytePtrTyS }] ::
        .forLoop none none none (rleForBodyS prog gEnv m0 os0 scanInv scanMeas) (blockLoopInvS rleScratch prog gEnv m0 os0)
          (blockLoopMeas prog.tags) :: huffTail0 prog gEnv m0 os0 :: huffTailRest prog gEnv m0 os0) := rfl

/-- Narrowed obligation 1: one iteration of the `deflate_rle` loop body from an invariant state. -/
def RleBodyVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    blockLoopInvS rleScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInvS rleScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInvS rleScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, HuffBreakStateS rleScratch prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (rleForBodyS prog gEnv m0 os0 scanInv scanMeas)

/-- Narrowed obligation 2: the statements after the loop, from a `break` state. -/
def RleTailVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffBreakStateS rleScratch prog gEnv m0 os0 s0 s2 →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (huffTail prog gEnv m0 os0)

theorem deflateRleVC_ofS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hbody : RleBodyVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas)
    (htail : RleTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    DeflateRleVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  unfold DeflateRleVCS
  rw [vcFn_nonVoid rfl rfl rfl, deflateRleAnn_shapeS]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_rle, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  dsimp only [List.map]
  rw [vcDeclList_reg_none_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [rleBytePtrTyS, sizeofTy, ptrDiffLimit_val], by simp [rleBytePtrTyS, alignofTy], rfl,
    by simp [rleBytePtrTyS, sizeofTy, ptrDiffLimit_val], by simp [rleBytePtrTyS, alignofTy], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · exact ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp, blockPostComposes_refl, rfl,
      (fun x hx => by simp only [rleScratch, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl, rfl⟩), dbK3_G_of_ne (by decide)⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb => htail _ _ s2 stBid flush rfl rfl rfl rfl hb (fun rv m' os' h => h)) (fun rv m' os' h => h)

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan
annotation and the two narrowed body obligations. -/
noncomputable def deflateRleSpec_closedS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hB : RleBodyVCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas)
    (hT : RleTailVCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpecS_fp h userExt ffw ftfb scanInv scanMeas
    (deflateRleVC_ofS h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas hB hT)





/-- Narrowed semantic obligation of the tail: after `insert = 0`, the `FLUSH_BLOCK` obligations for
both sites (for any continuation accepting the corresponding block post), and the `block_done` post
when `sym_next == 0`. -/
def RleTailGlueS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffBreakStateS rleScratch prog gEnv m0 os0 s0 { regs := r, stack := [], mem := m, os := os } →
    ∃ sblk, m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    ∀ m', BlkMut m m' stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 5932) (.int .u32) = some (.int .u32 0) →
      (valIntNum .i32 flush = 4 → ∀ K' : ContPost,
        (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
        (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          rv m3 os3 → K'.onReturn rv m3 os3) →
        FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 1) ∧
      (valIntNum .i32 flush ≠ 4 → ∃ sn, readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some sn ∧
        (sn ≠ 0 → ∀ K' : ContPost,
          (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            (.int .u32 1) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
          (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            rv m3 os3 → K'.onReturn rv m3 os3) →
          FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 0) ∧
        (sn = 0 → dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 1) m' os))

theorem rleTailVC_of_glueS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : RleTailGlueS prog gEnv m0 os0) :
    RleTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrk hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hbrk.2.1.trans hs0
  subst hstk
  have hregs := hbrk.2.2.1
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : r.lookup "flush" = some (.int .i32 flush, .int .i32) := (hregs "flush" (by decide)).trans hl2
  have hn_fd : r.lookup "finish_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  have hn_bd : r.lookup "block_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  obtain ⟨sblk, hsb, hrw, hsz, hal, hk⟩ := hG s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk
  rw [huffTail_shape, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_assign0_u32 (fld := "insert") (off := 5932) hs_r
    (fl_state_fb h (fd := ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb hrw hsz hal (fun m' hbm hrd => ?_)
  obtain ⟨hfin, hnfin⟩ := hk m' hbm hrd
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [i32_rt_bl]
  by_cases hf4 : valIntNum .i32 flush = 4
  · rw [cmpOrd_eq_true (by rw [hf4]; decide)]
    refine vcBranch_one_fb ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine flushBlock_vc h (hfin hf4 _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_var_enum h.base hn_fd rfl (by decide)
      enumConst_finish_done ?_
    simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 3) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact hR _ _ _ hp
  · rw [cmpOrd_eq_false (by rw [show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 4) = 4 from by decide]; exact hf4)]
    refine vcBranch_zero_fb ?_
    obtain ⟨sn, hsn, hsn1, hsn0⟩ := hnfin hf4
    have hok := internalStateLayoutOK_of_init h
    obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hsn
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hsn_rf ?_
    by_cases hz : sn = 0
    · subst hz
      unfold vcBranch vcTruthy
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      try dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hn_bd rfl (by decide)
        enumConst_block_done ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact hR _ _ _ (hsn0 rfl)
    · unfold vcBranch vcTruthy
      refine ⟨fun _ => ?_, fun hc => False.elim (hc ?_)⟩
      · refine flushBlock_vc h (hsn1 hz _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
        try dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
        refine vcExprR_var_enum h.base hn_bd rfl (by decide)
          enumConst_block_done ?_
        simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
        simp only [SymState.exitFn_of_stack_nil]
        exact hR _ _ _ hp
      · intro hc0
        apply hz
        have := congrArg BitVec.toNat hc0
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsn32] at this
        omega


/-- Narrowed obligation for the `flush == Z_FINISH` tail site (`FLUSH_BLOCK(s, 1)`; `sym_next` may be 0
here, so the flush is not a `DeflateBlockStep`). -/
def RleFinishOblS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    (∀ x, x ∉ rleScratch → r.lookup x = s0.regs.lookup x) →
    DeflateFastPre2 prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] m' →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some 0 →
    (∀ sb soff, readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    valIntNum .i32 flush = 4 → ∀ K' : ContPost,
      (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
      (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        rv m3 os3 → K'.onReturn rv m3 os3) →
      FlushBlockObl prog gEnv m0 os0 K' r m' s0.os stBid 1

theorem rleTailGlue_of_finishS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hF : RleFinishOblS prog gEnv m0 os0) :
    RleTailGlueS prog gEnv m0 os0 := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  intro s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk
  obtain ⟨hos, _, hregs, stBid', flush', sb, soff, hl1', hl2', hpre2, hcomp, hlk0, hstrm0, hai0, hfl0, -⟩ := hbrk
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hregs hpre2 hcomp hlk0 hstrm0 hai0
  subst hos
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _, _, _, _, _, _,
    hsbq, _⟩, _⟩, _⟩ := hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have es0 := hstrm0.symm.trans hinvq.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es0
  obtain ⟨rfl, rfl⟩ := es0
  have hsbne : sb ≠ dwq.stBid := by
    intro e; subst e; exact hsbq (by simp [DeflateWitness.ownedList])
  obtain ⟨sblk, hsb, hk0, hrw, hsz, _⟩ := hinvq.1.2.1
  have hba : sblk.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb (DeflateStateInvCore.to_structAt_empty h hinvq.1).toTypedCell
  refine ⟨sblk, hsb, hrw, hsz, hba, fun m' hbm hrd => ?_⟩
  obtain ⟨hstep1, hpre2', hrf', hun'⟩ := insert0_step_and_pre2 h hpre2 hbm hrd
  have hcomp' := blockPostComposes_step hcomp hpre2 hstep1
  have hlk' : readNatField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
    unfold readNatField? at hlk0 ⊢; rw [hrf' _ (by decide)]; exact hlk0
  have hai' : ∀ sb' soff', readField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      readNatField? prog.tags m' (.ptr sb' soff') "z_stream_s" "avail_in" = some 0 := by
    intro sb' soff' h'
    have e := ((hrf' "strm" (by decide)).symm.trans h').symm.trans hstrm0
    simp only [Option.some.injEq, Val.ptr.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [readNatField?_congr_block _ (hun' sb' hsbne)]; exact hai0
  have hfl0' : flush.toInt ≠ 0 := hfl0
  refine ⟨fun hf4 K' hKn hKr => hF s0 r m' dwq.stBid flush hl1 hl2 hr0 hs0 hregs hpre2' hcomp' hlk' hai' hf4 K'
    hKn hKr, fun hf4 => ?_⟩
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsn' : readNatField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "sym_next" = some snS := by
    unfold readNatField? at rsn ⊢; rw [hrf' _ (by decide)]; exact rsn
  refine ⟨snS, hsn', fun hsn0 K' hKn hKr => ?_, fun hz => ?_⟩
  · have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
    have hpre2'' := hpre2'
    obtain ⟨_, stB, fl, hargsX, hx⟩ := hpre2''
    have eB : stB = dwq.stBid := by
      have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
    subst eB
    refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
      (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
      (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hpre2'.1 hsn' (by omega) ⟨hx.1, hx.2.2.2.2⟩
      (fun m3 hstep hpre3 hlk hsn3 => ?_) (fun m3 hstep hao _ hsl => ?_) (fun _ _ _ hl => absurd hl (by decide))
      (fun _ _ _ hl => absurd hl (by decide))
    · exact hKn m3 s0.os (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre3) hpre3.1 hsn3 (hlk.trans hlk') (step_availIn_zero hstep hai') hfl0' hf4)))
    · exact hKr _ _ _ (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))))
  · subst hz
    exact hcomp' _ _ _ (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre2') hpre2'.1 hsn' hlk' hai' hfl0' hf4)


/-- Remaining narrowed obligation: the `flush == Z_FINISH` site when nothing is buffered
(`sym_next = 0`), where `FLUSH_BLOCK(s, 1)` is not a `DeflateBlockStep`. -/
def RleFinishEmptyOblS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    (∀ x, x ∉ rleScratch → r.lookup x = s0.regs.lookup x) →
    DeflateFastPre2 prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] m' →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some 0 →
    (∀ sb soff, readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
    valIntNum .i32 flush = 4 → ∀ K' : ContPost,
      (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
      (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        rv m3 os3 → K'.onReturn rv m3 os3) →
      FlushBlockObl prog gEnv m0 os0 K' r m' s0.os stBid 1

theorem rleFinishObl_of_emptyS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hE : RleFinishEmptyOblS prog gEnv m0 os0) :
    RleFinishOblS prog gEnv m0 os0 := by
  intro s0 r m' stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai hf4 K' hKn hKr
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _⟩, _⟩, stB, fl, hargsX, hx⟩ :=
    hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have eB : stB = dwq.stBid := by
    have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
  subst eB
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hz : snS = 0
  · subst hz
    exact hE s0 r m' dwq.stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai rsn hf4 K' hKn hKr
  have hf4' : flush.toInt = 4 := hf4
  have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨_, sP, fP, lvP, hargsP, hlvP, hlvP0, hmaP⟩ := hpre2.1
  have eP : sP = .ptr dwq.stBid 0 := (List.cons.inj hargsP).1.symm
  subst eP
  refine dbN2_flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn (by omega) ⟨hx.1, hx.2.2.2.2⟩
    (fun m3 hstep hpre3 hlk3 hsn3 hfin3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hsl hfinR => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl hfin3 => ?_)
  · have hsl := dbD1_slack_of_pre2 hpre3
    obtain ⟨⟨⟨_, _, _, _, _, _, dw3, _, _, _, _, hargs3, hsp3, _, _, _, _, hinv3, _, _, _, _, hpo3, hpd3, _⟩, _,
      _, lv3, hargs3', hlv3, hlv30, hma3⟩, _⟩ := hpre3
    subst hsp3
    have e3 : dwq.stBid = dw3.stBid := by
      have := (List.cons.inj hargs3).1; injection this
    have ep3 : (Val.ptr dwq.stBid 0) = _ := (List.cons.inj hargs3').1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← e3] at hpo3 hpd3 rpb3
    rw [← ep3] at hlv3 hma3
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd3 (hpo3.trans rpb3.symm) hsn3 (hlk3.trans hlk) hma3 ⟨lv3, hlv3, hlv30⟩
        (step_availIn_zero hstep hai) hfin3.2.2 hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hfinR))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zero hstep hai) hfin3.2.2 hf4')))


theorem rleFinishEmptyObl_holdsS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    RleFinishEmptyOblS prog gEnv m0 os0 := by
  intro s0 r m' stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai hsn0 hf4 K' hKn hKr
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _⟩, _⟩, stB, fl, hargsX, hx⟩ :=
    hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have eB : stB = dwq.stBid := by
    have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
  subst eB
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf4' : flush.toInt = 4 := hf4
  have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨_, sP, fP, lvP, hargsP, hlvP, hlvP0, hmaP⟩ := hpre2.1
  have eP : sP = .ptr dwq.stBid 0 := (List.cons.inj hargsP).1.symm
  subst eP
  refine dbN2_flushBlockObl_of_fastPreW h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn ⟨hx.1, hx.2.2.2.2⟩
    (fun m3 hstep hpre3 hlk3 hsn3 hfin3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hsl hfinR => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl hfin3 => ?_)
  · have hsl := dbD1_slack_of_pre2 hpre3
    obtain ⟨⟨⟨_, _, _, _, _, _, dw3, _, _, _, _, hargs3, hsp3, _, _, _, _, hinv3, _, _, _, _, hpo3, hpd3, _⟩, _,
      _, lv3, hargs3', hlv3, hlv30, hma3⟩, _⟩ := hpre3
    subst hsp3
    have e3 : dwq.stBid = dw3.stBid := by
      have := (List.cons.inj hargs3).1; injection this
    have ep3 : (Val.ptr dwq.stBid 0) = _ := (List.cons.inj hargs3').1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← e3] at hpo3 hpd3 rpb3
    rw [← ep3] at hlv3 hma3
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd3 (hpo3.trans rpb3.symm) hsn3 (hlk3.trans hlk) hma3 ⟨lv3, hlv3, hlv30⟩
        (step_availIn_zeroW hstep hai) hfin3.2.2 hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inl rfl)
      (blockPost_refl_of_stepW (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hfinR))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zeroW hstep hai) hfin3.2.2 hf4')))



theorem rleTailVC_holdsS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) :
    RleTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm :=
  rleTailVC_of_glueS h userExt ffw ftfb ffp flm
    (rleTailGlue_of_finishS h (rleFinishObl_of_emptyS h (rleFinishEmptyObl_holdsS h)))

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan annotation
and the narrowed loop-body obligation `RleBodyVCS`. -/
noncomputable def deflateRleSpec_closed2S {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hB : RleBodyVCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closedS h userExt ffw ftfb scanInv scanMeas hB
    (rleTailVC_holdsS h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))




def rleS1S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleForBodyS prog gEnv m0 os0 scanInv scanMeas with
  | .block (s :: _) => s
  | _ => .nop

def rleS2S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleForBodyS prog gEnv m0 os0 scanInv scanMeas with
  | .block (_ :: s :: _) => s
  | _ => .nop

def rleRest2S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : List AnnStmt :=
  match rleForBodyS prog gEnv m0 os0 scanInv scanMeas with
  | .block (_ :: _ :: t) => t
  | _ => []

theorem rleForBody_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleForBodyS prog gEnv m0 os0 scanInv scanMeas =
      .block (rleS1S prog gEnv m0 os0 scanInv scanMeas :: rleS2S prog gEnv m0 os0 scanInv scanMeas ::
        rleRest2S prog gEnv m0 os0 scanInv scanMeas) := rfl

/-- Narrowed obligation 1a: the prologue `if (s->lookahead <= MAX_MATCH) { fill_window(s); ... }`. -/
def RleS1VCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    blockLoopInvS rleScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffMidS rleScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffBreakStateS rleScratch prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (rleS1S prog gEnv m0 os0 scanInv scanMeas)

/-- Narrowed obligation 1b: `match_length = 0`, the run-length scan, the match / literal arms,
`if (bflush) FLUSH_BLOCK(s, 0)`, from a `HuffMid` state. -/
def RleRestVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      blockLoopMeas prog.tags s2 < n →
      blockLoopInvS rleScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (rleS2S prog gEnv m0 os0 scanInv scanMeas :: rleRest2S prog gEnv m0 os0 scanInv scanMeas)

theorem rleBodyVC_ofS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {scanInv : SymState → Nat → SymState → Prop} {scanMeas : SymState → Nat}
    (h1 : RleS1VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas)
    (h2 : RleRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas) :
    RleBodyVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN _ hB hR
  obtain ⟨r, stk, m, os⟩ := s1
  rw [rleForBody_shapeS, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine h1 _ s0 _ n stBid flush hl1 hl2 hr0 hs0 hinv ?_ ?_ hR
  · intro s2 hl hs hmid
    refine h2 _ s0 s2 n stBid flush hl1 hl2 hr0 hs0 hmid ?_ hR
    intro s3 hl3 hs3 hm3 hi3
    show K.normal (s3.exitBlock r.length stk.length)
    rw [SymState.exitBlock_self_bl s3 (hl3.trans hl) (hs3.trans hs)]
    exact hN s3 hm3 hi3
  · intro s2 hl hs hb
    show K.onBreak (s2.exitBlock r.length stk.length)
    rw [SymState.exitBlock_self_bl s2 hl hs]
    exact hB s2 hb

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan annotation and
the two narrowed body obligations (prologue `RleS1VCS`, rest `RleRestVCS`). -/
noncomputable def deflateRleSpec_closed3S {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (h1 : RleS1VCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas)
    (h2 : RleRestVCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closed2S h userExt ffw ftfb scanInv scanMeas (rleBodyVC_ofS h1 h2)





def rleS1ThenS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleS1S prog gEnv m0 os0 scanInv scanMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem rleS1_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleS1S prog gEnv m0 os0 scanInv scanMeas =
      .ifStmt (.binary .le ((CExpr.var "s").arrow "lookahead") (.lit 258))
        (rleS1ThenS prog gEnv m0 os0 scanInv scanMeas) none := rfl

theorem u32_258_rlS :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 258))) = 258 := by
  decide

theorem rleS1VC_holdsS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    RleS1VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN hB hR
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hos, hstk, hregs, hbfx, stBid', flush', hl1', hl2', hpre, hcomp, hk, hty, -⟩ := id hinv
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  obtain ⟨hl1'', -⟩ := hl1'
  subst stBid' flush'
  have hs_r : s1.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : s1.regs.lookup "flush" = some (.int .i32 flush, .int .i32) :=
    (hregs "flush" (by decide)).trans hl2
  -- the lookahead at the loop head
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinvS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨look, hlk⟩ : ∃ look, readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
    rcases hinvS.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lkS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q7, _⟩
    exact ⟨lkS, q7⟩
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl hlk
  obtain ⟨r, stk, m, os⟩ := s1
  rw [rleS1_shapeS, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl look hlk32, u32_258_rlS]
  by_cases hz : look ≤ 258
  · rw [cmpOrd_le_true (by omega)]
    refine vcBranch_one_fb ?_
    have hthen : rleS1ThenS prog gEnv m0 os0 scanInv scanMeas =
        .block [.expr ((CExpr.var "fill_window").call [CExpr.var "s"]),
          .ifStmt (.logAnd (.binary .le ((CExpr.var "s").arrow "lookahead") (.lit 258))
              (.binary .eq (CExpr.var "flush") (.lit 0)))
            (.block [.returnStmt (some (CExpr.var "need_more"))]) none,
          .ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := rfl
    have hsym_fw : ffw.spec.sym = "fill_window" := ffw.sym_eq
    have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "fill_window" =
        some ffw.spec.toCallContract := by
      dsimp only [deflateBlocksSpecEnv]
      rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffp.sym_eq]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ftfb.sym_eq]; decide), ← hsym_fw,
        Zlib.Proof.SpecEnv.insert_self]; rfl
    have hreg_fw : r.lookup "fill_window" = none := by
      have := hregs "fill_window" (by decide); simp only at this; rw [this, hr0]; rfl
    have hstk_fw : stk.lookup "fill_window" = none := by
      have : stk = s0.stack := hstk; rw [this, hs0]; rfl
    rw [hthen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk,
      vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base hreg_fw hstk_fw (by decide) (by decide) h.prog_fnProtos_fill_window ?_
    dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
    refine ⟨hsym_fw, ffw.retTy_eq.symm, by rw [ffw.paramTys_eq], ffw.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m ffw.spec.paramTys ffw.spec.variadic
        [(.ptr dw.stBid 0, huffSPtrTy.decay)] = some [.ptr dw.stBid 0] := by
      rw [ffw.paramTys_eq, ffw.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
    rw [hco]; dsimp only; rw [ffw.pre_eq]
    refine ⟨fillWindowPre_of_pre2 hpre hlk (by omega), ?_⟩
    intro rv m1 os1 hpo
    rw [ffw.post_eq] at hpo
    have hrv : rv = .void := hpo.1.1.1
    have hos1 : os1 = os := hpo.1.1.2.1
    subst hrv; subst os1
    obtain ⟨hstep, hpre1⟩ := fill_step_and_pre2 hpre hpo
    have hos0 : os = s0.os := hos
    have hcomp1 := blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep)
    have hpo' := hpo
    rcases hpo' with ⟨⟨⟨_, _, _, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, hwin', _, _, _, r_aif, _, r_aif', r_lkf, r_lkf', _, haI_sum, _, _, _, _, _, _, _, _,
      _, _⟩, _⟩, stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, hprog, _⟩
    subst hspf hstrmf
    have ef : dw.stBid = dwf.stBid := by
      have := (List.cons.inj hargsf).1; injection this
    have hstrm_m := hwin.1.2.2.2.2.2.2.2.1
    have hstrm_m1 := hwin'.1.2.2.2.2.2.2.2.1
    rw [← ef] at hstrm_m hstrm_m1 r_lkf r_lkf'
    have e5 : dw.stBid = stB5 := by
      have := (List.cons.inj hargs5).1; injection this
    subst stB5
    have es5 := hstrm5.symm.trans hstrm_m
    simp only [Option.some.injEq, Val.ptr.injEq] at es5
    obtain ⟨es51, es52⟩ := es5
    subst sb5 soff5
    have el5 : look5 = lkf' := Option.some.inj (hlk5.symm.trans r_lkf')
    have ea5 : aI5 = aIf' := Option.some.inj (hai5.symm.trans r_aif')
    have elk : lkf = look := Option.some.inj (r_lkf.symm.trans hlk)
    subst el5 ea5 elk
    have hmeas0 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m, os := os } = lkf + aIf :=
      blockLoopMeas_eq hs_r hlk hstrm_m r_aif
    have hmeas1 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m1, os := os } = n := by
      rw [blockLoopMeas_eq (s := { regs := r, stack := stk, mem := m1, os := os }) hs_r r_lkf' hstrm_m1 r_aif', hk, hmeas0]; omega
    obtain ⟨hlk1_32, hlk1_rf⟩ :=
      readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl r_lkf'
    have hstk0 : stk = [] := hstk.trans hs0
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
    rw [vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    rw [u32_rt_bl _ hlk1_32, u32_258_rlS]
    -- the `need_more` return
    have hret : flush.toInt = 0 → look5 ≤ 258 → ∀ K' : ContPost, K'.onReturn = K.onReturn →
        vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          K' { regs := r, stack := stk, mem := m1, os := os } (.block [.returnStmt (some (CExpr.var "need_more"))]) := by
      intro hf0 hle K' hK'
      have hreg_nm : r.lookup "need_more" = none := by
        have := hregs "need_more" (by decide); simp only at this; rw [this, hr0]; rfl
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hreg_nm (by rw [hstk0]; rfl) (by decide) enumConst_need_more ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
      · simp [huffRetTy, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      simp only [hstk0, SymState.exitFn_of_stack_nil]
      rw [hos0, hK']
      exact hR _ _ _ (hcomp _ _ _ (hos0 ▸ block_fill_needMore_post hpre hpo hpre1 r_lkf' (by omega) hf0))
    -- the rest: `if (s->lookahead == 0) break;` and the fall-through
    have hrest : ¬ (flush.toInt = 0 ∧ look5 ≤ 258) →
        vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          { normal := fun s' => K.normal (s'.exitBlock r.length stk.length),
            onBreak := fun s' => K.onBreak (s'.exitBlock r.length stk.length),
            onContinue := fun s' => K.onContinue (s'.exitBlock r.length stk.length), onReturn := K.onReturn,
            onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length stk.length) }
          { regs := r, stack := stk, mem := m1, os := os }
          [.ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := by
      intro hnot
      rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
      rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [u32_rt_bl _ hlk1_32, u32_zero_bl]
      by_cases hz1 : look5 = 0
      · rw [cmpOrd_eq_true (by omega)]
        refine vcBranch_one_fb ?_
        rw [vcStmtGen_breakStmt_mk]
        show K.onBreak (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        have hf0 : flush.toInt ≠ 0 := fun hf => hnot ⟨hf, by omega⟩
        exact hB _ rfl rfl ⟨hos, hstk, hregs, dw.stBid, flush, sbf, sofff, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          by rw [r_lkf', hz1], hstrm_m1, by rw [r_aif', hprog.resolve_left (by omega)], hf0, dbK3_G_of_ne (by decide)⟩
      · rw [cmpOrd_eq_false (by omega)]
        refine vcBranch_zero_fb ?_
        show K.normal (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          ⟨look5, r_lkf', by omega⟩, hmeas1, ⟨hwOk_of_fill hpo r_lkf' (by omega), fun hc => absurd hc (by decide)⟩, hty, dbK3_G_of_ne (by decide)⟩
    by_cases hle5 : look5 ≤ 258
    · rw [cmpOrd_le_true (by omega)]
      refine vcBranch_one_fb ?_
      rw [vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [i32_rt_bl, i32_zero_bl]
      by_cases hf0 : valIntNum .i32 flush = 0
      · rw [cmpOrd_eq_true hf0]
        exact vcBranch_one_fb (vcBranch_one_fb (hret hf0 hle5 _ rfl))
      · rw [cmpOrd_eq_false hf0]
        exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hf0 hc.1)))
    · rw [cmpOrd_le_false (by omega)]
      exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hle5 hc.2)))
  · rw [cmpOrd_le_false (by omega)]
    refine vcBranch_zero_fb ?_
    exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hpre, hcomp, ⟨look, hlk, by omega⟩, hk.symm, ⟨hwOk_of_pre hpre hlk (by omega), fun hc => absurd hc (by decide)⟩, hty, dbK3_G_of_ne (by decide)⟩

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan annotation
and the single narrowed obligation `RleRestVCS` (scan, match/literal arms, in-loop `FLUSH_BLOCK`). -/
noncomputable def deflateRleSpec_closed4S {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (h2 : RleRestVCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closed3S h userExt ffw ftfb scanInv scanMeas
    (rleS1VC_holdsS h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) h2





def rleEmitListS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : List AnnStmt :=
  match rleRest2S prog gEnv m0 os0 scanInv scanMeas with
  | [a, b, _] => [rleS2S prog gEnv m0 os0 scanInv scanMeas, a, b]
  | _ => []

def rleS6S (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleRest2S prog gEnv m0 os0 scanInv scanMeas with
  | [_, _, d] => d
  | _ => .nop

theorem rleRest_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleS2S prog gEnv m0 os0 scanInv scanMeas :: rleRest2S prog gEnv m0 os0 scanInv scanMeas =
      rleEmitListS prog gEnv m0 os0 scanInv scanMeas ++ [rleS6S prog gEnv m0 os0 scanInv scanMeas] := rfl

theorem rleS6_shapeS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleS6S prog gEnv m0 os0 scanInv scanMeas = .ifStmt (.var "bflush") (flushBlockAnn 0) none := rfl

/-- Narrowed obligation: `match_length = 0`, the run-length scan and the match / literal arms. -/
def RleEmitVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      HuffEmittedS rleScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (rleEmitListS prog gEnv m0 os0 scanInv scanMeas)

/-- Narrowed obligation 1b-ii: the `FLUSH_BLOCK(s, 0)` block when `bflush != 0`. -/
def RleFlushBlockVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (n : Nat) (stBid : BlockId) (flush bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffEmittedS rleScratch prog gEnv m0 os0 s0 n s2 →
    s2.regs.lookup "bflush" = some (.int .i32 bfv, .int .i32) → bfv.toInt ≠ 0 →
    (∀ s3, s3.regs.length = s2.regs.length → s3.stack.length = s2.stack.length →
      blockLoopMeas prog.tags s3 < n →
      blockLoopInvS rleScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s3) s3 → K.normal s3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (flushBlockAnn 0)

theorem rleRestVC_ofS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {scanInv : SymState → Nat → SymState → Prop} {scanMeas : SymState → Nat}
    (hE : RleEmitVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas)
    (hF : RleFlushBlockVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    RleRestVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid hN hR
  rw [rleRest_shapeS]
  refine vcStmtListGen_append (J := fun s2 => s2.regs.length = s1.regs.length ∧
      s2.stack.length = s1.stack.length ∧ HuffEmittedS rleScratch prog gEnv m0 os0 s0 n s2)
    (fun _ => rfl) (fun _ => rfl) (hE _ s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid
      (fun s2 hl hs he => ⟨hl, hs, he⟩)) ?_
  rintro s2 ⟨hl, hs, he⟩
  obtain ⟨r, stk, m, os⟩ := s2
  rw [vcStmtListGen_singleton_mk, rleS6_shapeS, vcStmtGen_ifStmt_none_mk]
  obtain ⟨hos, hstk, hregs, stBid', flush', bfv, hl1', hl2', hbf, hpre, hcomp, hmeas, hz, hnz, hty, -⟩ := id he
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  rw [vcExprR_var_mk, hbf, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  have key : bfv.toInt = 0 ↔ bfv = 0 := by
    constructor
    · intro h0; apply BitVec.eq_of_toInt_eq; simpa using h0
    · rintro rfl; rfl
  refine ⟨fun hne => hF K s0 _ n stBid flush bfv hl1 hl2 hr0 hs0 he hbf (fun h0 => hne (key.mp h0))
      (fun s3 h1 h2 hm hi => hN s3 (h1.trans hl) (h2.trans hs) hm hi) hR, fun hz0 => ?_⟩
  have hb0 : bfv = 0 := by simpa using hz0
  exact hN _ hl hs hmeas ⟨hos, hstk, hregs, ⟨_, hbf⟩, stBid, flush, hl1, hl2, hz (key.mpr hb0), hcomp, rfl, hty, dbK3_G_of_ne (by decide)⟩

/-- Narrowed semantic obligation for the in-loop `FLUSH_BLOCK(s, 0)`: from a post-emission state with
`bflush != 0`, the `FLUSH_BLOCK` obligations `FlushBlockObl` hold for the loop continuation. -/
def RleFlushGlueS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (n : Nat) (stBid : BlockId)
    (flush bfv : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffEmittedS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    r.lookup "bflush" = some (.int .i32 bfv, .int .i32) → bfv.toInt ≠ 0 →
    (∀ s3, s3.regs.length = r.length → s3.stack.length = 0 →
      blockLoopMeas prog.tags s3 < n →
      blockLoopInvS rleScratch prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s3) s3 → K.normal s3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    FlushBlockObl prog gEnv m0 os0 K r m os stBid 0

theorem rleFlushBlockVC_of_glueS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : RleFlushGlueS prog gEnv m0 os0) :
    RleFlushBlockVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s2 n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hem.2.1.trans hs0
  subst hstk
  exact flushBlock_vc h (hG K s0 r m os n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR)

/-- `RleFlushGlueS` holds. -/
theorem rleFlushGlue_holdsS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : RleFlushGlueS prog gEnv m0 os0 := by
  intro K s0 r m os n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR
  obtain ⟨hos, _, hregs, stBid', flush', bfv', hl1', hl2', hbf', hFP, hcomp, hmeas, _, hnz, hty, -⟩ := hem
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  have ebf : bfv' = bfv := by
    rw [hbf] at hbf'
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hbf'
    exact hbf'.symm
  subst ebf
  obtain ⟨⟨sn, hsn, hsn0⟩, hlf⟩ := hnz hbf0
  dsimp only at hos hregs hFP hcomp hmeas hsn hlf
  subst hos
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hn : ∀ x, x ∉ rleScratch → x ≠ "flush" → x ≠ "s" → r.lookup x = s0.regs.lookup x :=
    fun x h1 _ _ => hregs x h1
  refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hFP hsn hsn0 hlf
    (fun m3 hstep hpre2 hlk _ => ?_) (fun m3 hstep hao _ hsl => ?_) (fun _ _ _ hl => absurd hl (by decide))
    (fun _ _ _ hl => absurd hl (by decide))
  · have hle := blockLoopMeas_step_le (stk := []) (stk' := []) (os3 := s0.os) (os' := s0.os) hs_r hstep hlk
    refine hN _ rfl rfl (by omega) ⟨rfl, hs0.symm, hregs, ⟨_, hbf⟩, stBid, flush, hl1, hl2, hpre2,
      fun _ _ _ hh => hcomp _ _ _ (deflateBlockPost_of_step hFP hstep hh), rfl, hty, dbK3_G_of_ne (by decide)⟩
  · exact hR _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hFP hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))))

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan annotation
and the single narrowed obligation `RleEmitVCS` (`match_length = 0`, the scan, the match/literal arms). -/
noncomputable def deflateRleSpec_closed5S {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hE : RleEmitVCS prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closed4S h userExt ffw ftfb scanInv scanMeas
    (rleRestVC_ofS hE (rleFlushBlockVC_of_glueS h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) (rleFlushGlue_holdsS h)))


end Zlib.Proof
