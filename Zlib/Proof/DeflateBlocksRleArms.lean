import Zlib.Proof.DeflateBlocksFastS

/-!
# `deflate_rle` emission: scan / arms split and the literal arm (`Zlib.Proof.DeflateBlocksRleArms`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def rleScanIfS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleEmitListS prog gEnv m0 os0 scanInv scanMeas with
  | [_, b, _] => b
  | _ => .nop

def rleArmsIfS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleEmitListS prog gEnv m0 os0 scanInv scanMeas with
  | [_, _, c] => c
  | _ => .nop

def rleMatchArmS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleArmsIfS prog gEnv m0 os0 scanInv scanMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem rleEmitList_split (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleEmitListS prog gEnv m0 os0 scanInv scanMeas =
      [rleS2S prog gEnv m0 os0 scanInv scanMeas, rleScanIfS prog gEnv m0 os0 scanInv scanMeas] ++
        [rleArmsIfS prog gEnv m0 os0 scanInv scanMeas] := rfl

theorem rleArmsIf_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleArmsIfS prog gEnv m0 os0 scanInv scanMeas =
      .ifStmt (.binary .ge ((CExpr.var "s").arrow "match_length") (.lit 3))
        (rleMatchArmS prog gEnv m0 os0 scanInv scanMeas)
        (some (.block [huffTallyBlock, .expr (.incDec .postDec (.arrow (.var "s") "lookahead")),
          .expr (.incDec .postInc (.arrow (.var "s") "strstart"))])) := rfl

/-- What the match arm needs from the scan: a distance-1 match of length `ml ≤ lookahead`
(`strstart ≥ 1`). The scan is treated over-approximately (safety), so the byte equalities are not
recorded. -/
def RleRun (tags : TypeEnv) (m : Mem) (stBid : BlockId) (ml : Nat) : Prop :=
  ∃ look ss,
    readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look ∧ ml ≤ look ∧
    readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧ 1 ≤ ss

/-- State after `match_length = 0` and the run-length scan: only `match_length` (and the scratch
registers) changed since the post-prologue state. -/
def RleScanned (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.stack = [] ∧ ∃ m ml stBid, s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := s2.regs, stack := [], mem := m, os := s2.os } ∧
    BlkMut m s2.mem stBid (fun i => 160 ≤ i ∧ i < 160 + 4) ∧
    Sem.readVal prog.tags s2.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) ∧
    (ml = 0 ∨ (3 ≤ ml ∧ ml ≤ 258 ∧ RleRun prog.tags m stBid ml))

/-- Narrowed: `match_length = 0` and the run-length scan. -/
def RleScanVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      RleScanned prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 [rleS2S prog gEnv m0 os0 scanInv scanMeas, rleScanIfS prog gEnv m0 os0 scanInv scanMeas]

/-- Narrowed: the match arm (`_tr_tally_dist(s, 1, match_length - MIN_MATCH, bflush)`,
`lookahead -= match_length; strstart += match_length; match_length = 0`). -/
def RleMatchArmVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m ma : Mem) (os : OSState) (n ml : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    BlkMut m ma stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags ma stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) →
    3 ≤ ml → ml ≤ 258 → RleRun prog.tags m stBid ml →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS rleScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K { regs := r, stack := [], mem := ma, os := os } (rleMatchArmS prog gEnv m0 os0 scanInv scanMeas)

theorem rleLitArm_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {K : ContPost} {s0 : SymState} {r : RegEnv} {m ma : Mem} {os : OSState} {n : Nat} {stBid : BlockId}
    {flush : BitVec IntKind.i32.bits}
    (hl1 : s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hl2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32))
    (hmid : HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os })
    (hbmA : BlkMut m ma stBid (fun i => 160 ≤ i ∧ i < 160 + 4))
    (hrdA : Sem.readVal prog.tags ma stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 0))
    (hN : ∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS rleScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r, stack := [], mem := ma, os := os }
      [huffTallyBlock, .expr (.incDec .postDec (.arrow (.var "s") "lookahead")),
       .expr (.incDec .postInc (.arrow (.var "s") "strstart"))] := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨look, hlk, hlk1⟩, hmeas, _, htyM, -⟩ := id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlk hmeas
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, _, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, q2, _, _, q5, _, q7, _⟩
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst lkS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  obtain ⟨sA, hsA, hmA, _⟩ := hbmA.blkRel sblk0 hsb0
  have hrfA : ∀ fld, fld ≠ "match_length" →
      readField? prog.tags ma (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hfne
    refine hbmA.readField?_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP => ?_)
    subst hname
    have := List.all_eq_true.mp ml_untouched_bl fd hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (h1 | h1) | h1
    · exact hfne h1
    · omega
    · omega
  have hinvA : DeflateStateInv prog.tags gEnv ma (.ptr sb soff) dw :=
    deflateStateInv_setMatchLen0 hinv (hbmA.otherEq sb hsb'.1) (hbmA.otherEq _ (Ne.symm hnd.1.1))
      (hbmA.otherEq _ (Ne.symm hnd.1.2.1)) (hbmA.otherEq _ (Ne.symm hnd.1.2.2.1))
      (hbmA.otherEq _ (Ne.symm hnd.1.2.2.2))
      ⟨sA, hsA, hmA.2.2.2.1.trans hk0, hmA.2.2.1.trans hrw0, by rw [hmA.1]; exact hsz0,
        by rw [hmA.2.1]; exact hal0⟩ hrfA
      (fun off h1 _ ty => hbmA.readVal_nat_unchanged hsb0 (by omega) (fun j _ hP => by omega))
      (readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
        rfl rfl hrdA (by decide))
  have hnA : ∀ fld, fld ≠ "match_length" →
      readNatField? prog.tags ma (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfA fld hf]
  have hiA : ∀ fld, fld ≠ "match_length" →
      readIntField? prog.tags ma (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfA fld hf]
  -- the inline tally
  rw [vcStmtListGen_cons_mk]
  refine huff_tally_vc h hs_r hinvA ((hnA _ (by decide)).trans r7) ((hnA _ (by decide)).trans r8) hroom
    ((hnA _ (by decide)).trans q5) ((hnA _ (by decide)).trans hlk) hlk1
    (fun m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4 => ?_)
  -- `bflush = (s->sym_next == s->sym_end)`
  have hbf' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" =
      some (vbf, .int .i32) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hsA_some : ma.blocks dw.stBid = some sA := hsA
  have hcc256 : ccv.toNat < 256 := ccv.isLt
  have hcc573 : ccv.toNat < 573 := by omega
  have hsn4n : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) :=
    readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn4 (by omega)
  have hse4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_end" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" :=
    (htbm.readField?1_unchanged hok hcs hsA_some (fun fd hmem hname j hj hP =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))).trans (hrfA _ (by decide))
  obtain ⟨hse32, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl r8
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn4n
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) (hse4.trans hse_rf) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  -- the new `bflush` value
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((snS + 3 : Nat) : Int) (seS : Int) = true then 1 else 0)) = bfv
  have hbfv_prop : bfv.toInt ≠ 0 ↔ snS + 3 = seS := by
    subst hbfv
    by_cases hq : snS + 3 = seS
    · rw [cmpOrd_eq_true (by omega)]; simp only [↓reduceIte, hq, iff_true]; decide
    · rw [cmpOrd_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, hq, iff_false]; decide
  have hex : SymState.exitBlock
      { regs := RegEnv.set (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" (.int .i32 bfv) (.int .i32),
        stack := [], mem := m4, os := os } r.length 0 =
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m4, os := os } := by
    simp [SymState.exitBlock, RegEnv.set_cons]
  rw [hex]
  have hs_rB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  -- block facts at `m4`
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel sA hsA
  have hlk_rd : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk
    simpa [Sem.readVal, CTy.unqual] using h1
  have hss_rd : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ssS)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    simpa [Sem.readVal, CTy.unqual] using h1
  have hlk32 : look < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk).1
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  have hlk_rd4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    rw [htbm.readVal1_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega),
      hbmA.readVal_nat_unchanged hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hlk_rd
  -- `s->lookahead--`
  have hlk_tn : (BitVec.ofNat 32 look).toNat = look := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlk32]
  have hlkpos : 1 ≤ (BitVec.ofNat 32 look).toNat := by omega
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_postDec_u32 (fld := "lookahead") (off := 180) (oldV := BitVec.ofNat 32 look) hs_rB
    (fl_state_bl h (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs4 (hm4.2.2.1.trans (hmA.2.2.1.trans hrw0)) (by rw [hm4.1, hmA.1]; exact hsz0)
    (by rw [hm4.2.2.2.2, hmA.2.2.2.2]; exact hba0) hlk_rd4
    hlkpos (fun m5 hbm5 hrd5 => ?_)
  dsimp only
  obtain ⟨s5, hs5, hm5, _⟩ := hbm5.blkRel s4 hs4
  have hss_rd5 : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ssS)) := by
    rw [hbm5.readVal_nat_unchanged hs4 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega),
      hbmA.readVal_nat_unchanged hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hss_rd
  -- `s->strstart++`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_stField_postInc_u32 (fld := "strstart") (off := 172) (oldV := BitVec.ofNat 32 ssS) hs_rB
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs5 (hm5.2.2.1.trans (hm4.2.2.1.trans (hmA.2.2.1.trans hrw0))) (by rw [hm5.1, hm4.1, hmA.1]; exact hsz0)
    (by rw [hm5.2.2.2.2, hm4.2.2.2.2, hmA.2.2.2.2]; exact hba0) hss_rd5 (fun m6 hbm6 hrd6 => ?_)
  dsimp only
  refine hN _ (by simp) rfl ?_
  -- composed footprint `m → m6`
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hpb0m : m.blocks dw.pbufBid = some pblk0 := (hbmA.otherEq _ (Ne.symm hne)).symm.trans hpb0
  have hlb_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf :=
    (hnA _ (by decide)).symm.trans hlb
  have T6 := (((TwoBlkMut.of_blkMut1 hne hbmA).trans htbm).trans (TwoBlkMut.of_blkMut1 hne hbm5)).trans
    (TwoBlkMut.of_blkMut1 hne hbm6)
  have Tt : TwoBlkMut m m6 dw.stBid dw.pbufBid (HuffEmitMod ccv.toNat)
      (fun i => litBuf + snS ≤ i ∧ i < litBuf + snS + 3) :=
    T6.mono (fun i hi => by unfold HuffEmitMod; rcases hi with ((h1 | h1 | h1) | h1) | h1 <;> omega)
      (fun i hi => by rcases hi with ((h1 | h1) | h1) | h1 <;> first | exact h1.elim | exact h1)
  have T46 := (TwoBlkMut.of_blkMut1 hne hbm5).trans (TwoBlkMut.of_blkMut1 hne hbm6)
  have hrv46 : ∀ off ty, off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ ((180 ≤ off + j ∧ off + j < 184) ∨
      (172 ≤ off + j ∧ off + j < 176))) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => T46.readVal1_nat_unchanged hs4 hlt (fun j hj hP => hd j hj (by
      rcases hP with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1))
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => Tt.readField?1_unchanged hok hcs hsb0
      (fun fd hmem hname j hj => huffEmit_field_untouched hcc573 hnf fd hmem hname j hj)
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hiE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readIntField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfE fld hf]
  -- the four changed fields at `m6`
  have hml6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "match_length" = some 0 := by
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by decide)
    rw [hrv46 160 _ (by decide) (fun j hj hP => by rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsA (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    exact hrdA
  have hlk6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - 1) := by
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [hbm6.readVal_nat_unchanged (off := 180) hs5 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), hrd5]
    exact congrArg (fun x => some (Val.int IntKind.u32 (BitVec.ofNat 32 (x - 1)))) hlk_tn
  have hss6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 1) := by
    have hlt : ssS + 1 < 2 ^ 32 := by
      obtain ⟨wbits, wsize, _, winSize, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
        _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
        hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
      have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
      omega
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ hlt
    rw [hrd6]
    exact congrArg (fun x => some (Val.int IntKind.u32 x)) (BitVec.ofNat_add_ofNat (n := 32) ssS 1)
  have hsn6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) := by
    refine readNatField?_of_readVal_u32_bl hok fd_sym_next rfl ?_ (by omega)
    rw [hrv46 5900 _ (by decide) (fun j hj hP => by rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn4
  -- frames for the emission lemmas
  obtain ⟨s6, hs6, hm6, _⟩ := Tt.blk1Rel sblk0 hsb0
  obtain ⟨p6, hp6, hmp6, hbp6⟩ := Tt.blk2Rel pblk0 hpb0m
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ HuffEmitMod ccv.toNat (off + j)) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => Tt.readVal1_nat_unchanged hsb0 hlt hd
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [hpb0m, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  have hlbE : lbS = litBuf := Option.some.inj (rlb.symm.trans hlb_m)
  subst hlbE
  have hpbE : pblkS = pblk0 := Option.some.inj (pb1.symm.trans hpb0m)
  subst hpbE
  have hcc_u8 : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc256
  have hb4 := hbytes4 p6 ((hbm5.otherEq _ (Ne.symm hne)).symm.trans ((hbm6.otherEq _ (Ne.symm hne)).symm.trans hp6))
  have hfreq6 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblkS lbS (snS / 3) ccv.toNat + 1))) := by
    rw [hrv46 _ _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hfreq4
  have hsym2 : DeflateSymTreeInv prog.tags m6 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv hlb_m r7 hpb0m
      ((hnE _ (by decide)).trans hlb_m) hsn6 ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp6
      (fun j hj => hbp6 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP
        rw [hcc_u8] at hne'; omega))
      (fun v hv => ?_)
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
    rw [hcc_u8] at hv ⊢
    rw [hlt_rd0 _ (by omega)] at hv
    have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
    subst hv2
    rw [hfreq6, bv16_ofNat_succ]
  have hst2 : HeapRwBlock m6 dw.stBid 5968 8 :=
    ⟨s6, hs6, hm6.2.2.2.1.trans hk0, hm6.2.2.1.trans hrw0, by rw [hm6.1]; exact hsz0, by rw [hm6.2.1]; exact hal0⟩
  have hsb6 : m6.blocks sb = m.blocks sb := Tt.otherEq sb hsb'.1 hsb'.2.2.2.2
  have hcore : DeflateStateInvCore prog.tags gEnv m6 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emit (k := 1) (lc := ccv.toNat) hinv.1 hinv.2.2.1 hsb6
      (Tt.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2) (Tt.otherEq _ (Ne.symm hnd.1.2.1) hnd.2.2.1.2)
      (Tt.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1) hst2 hrfE hml6 hlk hlk6 q5 hss6 r7 hsn6 r8 hroom hlk1
      (fun bks hb => by obtain ⟨_, hmX, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; have := Option.some.inj (hmX.symm.trans hma); push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hcc256
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold HuffEmitMod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      ⟨_, hfreq6⟩ hsym2
    rw [hpb0m, Option.some.injEq] at hp; subst hp
    refine ⟨p6, hp6, hmp6.2.2.2.1, hmp6.2.2.1, hmp6.1, hmp6.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans hlb_m)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp6 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hinv6 : DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw :=
    deflateStateInv_emit hinv hcore hrfE (Tt.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1) q2 hml6 hlk hlk6 q5 hss6
      hma hlvl hlvl0 hx.1
  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [hpb0m, Option.some.injEq] at hpbk; subst hpbk
  have hlib6 : LibGlobalsOk prog gEnv m0 os0 m6 os := Tt.libGlobalsOk hsb0 hk0 hpb0m hpk0 hlibm
  obtain ⟨hstep, hFP, hP2⟩ := emit_step_and_pre2 (k := 1) hpre hlib6
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact Tt.to_localEffect hsb0 hpb0m)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv6)
    hrfE hlk hlk6 q5 hss6 r7 hsn6 r8 (Nat.le_refl _) hlk1 (by decide)
  have hstrm_m := hinv.1.2.2.2.2.2.2.2.1
  have hai6 : readNatField? prog.tags m6 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hsb6).trans r_ai
  have hmeasE : blockLoopMeas prog.tags { regs := r, stack := [], mem := m, os := os } = look + aI :=
    blockLoopMeas_eq hs_r hlk hstrm_m r_ai
  have hmeas6 : blockLoopMeas prog.tags
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m6, os := os } = (look - 1) + aI :=
    blockLoopMeas_eq hs_rB hlk6 ((hrfE _ (by decide)).trans hstrm_m) hai6
  have hos0 : os = s0.os := hos
  refine ⟨hos, hs0, fun x hx' => (RegEnv.lookup_set_ne r _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregs x hx'),
    dw.stBid, flush, bfv, hl1, hl2, RegEnv.lookup_set_eq _ hbf, hFP,
    blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep), by omega, fun hz => hP2 ?_, fun hnz => ?_,
    scratchTyped_set htyM hbf, dbK3_G_of_ne (by decide)⟩
  · have : ¬ (snS + 3 = seS) := fun hq => (hbfv_prop.mpr hq) hz
    omega
  · refine ⟨⟨snS + 3, hsn6, by omega⟩, ?_⟩
    obtain ⟨lf, hlf1, hlf2⟩ := hx.1
    exact ⟨⟨lf, (hiE _ (by decide)).trans hlf1, hlf2⟩,
      dbA2_loopX_emit hx.2.2.2.2 (fun fld hm => hrfE fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) r7 hsn6 q5 hss6 (by omega) hma hstatusA2⟩


theorem rleEmitVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hS : RleScanVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas)
    (hM : RleMatchArmVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas) :
    RleEmitVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid hN
  have hok := internalStateLayoutOK_of_init h
  rw [rleEmitList_split]
  refine vcStmtListGen_append (J := fun s2 => s2.regs.length = s1.regs.length ∧
      s2.stack.length = s1.stack.length ∧ RleScanned prog gEnv m0 os0 s0 n s2)
    (fun _ => rfl) (fun _ => rfl) (hS _ s0 s1 n stBid flush hl1 hl2 hr0 hs0 hmid
      (fun s2 a b c => ⟨a, b, c⟩)) ?_
  rintro s2 ⟨hl, hs, hstk, m, ml, stB, hlS, hmid2, hbm, hrd, hml⟩
  rw [hl1] at hlS
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hlS
  subst hlS
  obtain ⟨r, stk, ma, os⟩ := s2
  dsimp only at hstk hmid2 hbm hrd
  subst hstk
  have hml32 : ml < 2 ^ 32 := by rcases hml with h0 | ⟨_, h2, _⟩ <;> omega
  have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length") (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
    rfl rfl hrd hml32
  obtain ⟨_, hml_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hmid2.2.2.1 "s" (by decide)).trans hl1
  rw [vcStmtListGen_singleton_mk, rleArmsIf_shape, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hml_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl ml hml32]
  refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
  · have h3 : 3 ≤ ml := by
      unfold Sem.cmpOrd at hc; simp at hc; omega
    rcases hml with h0 | ⟨_, h258, hrun⟩
    · omega
    exact hM K s0 r m ma os n ml stBid flush hl1 hl2 hr0 hs0 hmid2 hbm hrd h3 h258 hrun
      (fun s3 h1 h2 he => hN s3 (h1.trans hl) (by rw [h2]; exact hs) he)
  · have h0 : ml = 0 := by
      rcases hml with h0 | ⟨h3, _, _⟩
      · exact h0
      · unfold Sem.cmpOrd at hc; simp at hc; omega
    subst h0
    rw [vcStmtGen_block_cons_mk]
    refine rleLitArm_vc h userExt ffw ftfb ffp flm hl1 hl2 hmid2 hbm hrd (fun s3 h1 h2 he => ?_)
    show K.normal (s3.exitBlock r.length 0)
    rw [SymState.exitBlock_self_bl s3 h1 h2]
    exact hN s3 (h1.trans hl) (by rw [h2]; exact hs) he

/-- `deflate_rle` with the finished callees, the emission split into the scan and the match arm
(literal arm, prologue, flush and tail proved). -/
noncomputable def deflateRleSpec_closedAll2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hS : RleScanVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas)
    (hM : RleMatchArmVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closedAll h userExt scanInv scanMeas (rleEmitVC_of h userExt _ _ _ _ scanInv scanMeas hS hM)

end Zlib.Proof
