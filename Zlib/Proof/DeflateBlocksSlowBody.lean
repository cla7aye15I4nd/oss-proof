import Zlib.Proof.DeflateBlocksSlowEntry
import Zlib.Proof.DeflateBlocksFastAfterIns

/-!
# `deflate_slow`: the loop body split and its front segments (`Zlib.Proof.DeflateBlocksSlowBody`)

Body: `[prologue, hash_head = NIL, if (lookahead ≥ 3) INSERT_STRING, prev_length = match_length,
prev_match = match_start, match_length = MIN_MATCH-1, if (…) longest_match …, the three arms]`.
Proved here: `hash_head = NIL`, `INSERT_STRING` (both guard outcomes), the `prev_*` save and
`match_length = 2`. Narrowed: the prologue (`SlowS1VCS`) and the `longest_match` block with the
three arms (`SlowArmsVCS`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def slowBodyList (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match slowForBodyS prog gEnv m0 os0 insInv insMeas with
  | .block l => l
  | _ => []

def slowBodyAt (i : Nat) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  (slowBodyList prog gEnv m0 os0 insInv insMeas).getD i .nop

theorem slowForBody_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowForBodyS prog gEnv m0 os0 insInv insMeas =
      .block [slowBodyAt 0 prog gEnv m0 os0 insInv insMeas,
        .expr (.assign .eq (.var "hash_head") (.lit 0)),
        .ifStmt (.binary .ge ((CExpr.var "s").arrow "lookahead") (.lit 3)) (.block [.expr fastInsExpr]) none,
        .expr ((CExpr.assign .eq ((CExpr.var "s").arrow "prev_length") ((CExpr.var "s").arrow "match_length")).comma
          (CExpr.assign .eq ((CExpr.var "s").arrow "prev_match") ((CExpr.var "s").arrow "match_start"))),
        .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.binary .sub (.lit 3) (.lit 1))),
        slowBodyAt 5 prog gEnv m0 os0 insInv insMeas, slowBodyAt 6 prog gEnv m0 os0 insInv insMeas] := rfl

/-- N3: the slow loop horizon `strstart + MIN_LOOKAHEAD ≤ window_size` after the prologue. -/
def dbN3_Hor (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∀ ss ws, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    readNatField? tags m (.ptr stBid 0) "internal_state" "window_size" = some ws → ss + 262 ≤ ws

theorem dbN3_hor_of_extra {tags : TypeEnv} {m : Mem} {stBid : BlockId}
    (h : HWOkExtra tags m stBid) : dbN3_Hor tags m stBid := by
  obtain ⟨ss0, _, h1, _, _, h4⟩ := h
  intro ss ws hs hw
  have := Option.some.inj (h1.symm.trans hs); subst this
  exact h4 ws hw

/-- Mid-iteration state after the prologue (the slow analog of `HuffMidS`: lazy state allowed). -/
def SlowMidS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ fastScratch → s2.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s2.regs.lookup "bflush" = some (v, .int .i32)) ∧
  ∃ stBid flush,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateSlowPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    (∃ look, readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "lookahead" = some look ∧
      1 ≤ look ∧ dbN3_Hor prog.tags s2.mem stBid) ∧
    blockLoopMeas prog.tags s2 = n ∧ HWOk prog.tags s2.mem stBid ∧ ScratchTyped fastScratch s0 s2 ∧
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv s2.mem (.ptr sb soff) dw →
      SlowLazyExtra prog.tags s2.mem dw ∧ FastHeadBound prog.tags s2.mem dw

/-- Narrowed: the prologue `if (lookahead < MIN_LOOKAHEAD) { fill_window(s); … }`. -/
def SlowS1VCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    slowLoopInvS prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      SlowMidS prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      SlowBreakStateS prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (slowBodyAt 0 prog gEnv m0 os0 insInv insMeas)

/-- How the `INSERT_STRING` guard left the state: skipped (`lookahead < 3`) or one insert. -/
def SlowInsRel (prog : Prog) (m : Mem) (stBid : BlockId) (look ss : Nat) (hv : Nat) (m3 : Mem) : Prop :=
  (look < 3 ∧ m3 = m ∧ hv = 0) ∨
  (3 ≤ look ∧ ∃ oldHv : BitVec 16, hv = oldHv.toNat ∧ FastInsPost prog m stBid ss oldHv m3)

/-- Narrowed: the `longest_match` block (with the `match_length ≤ 5` adjustment) and the three arms,
from the state after `match_length = MIN_MATCH - 1` (block-exit continuation of the body). -/
def SlowArmsVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] → r.length = L →
    SlowMidS prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "match_length" = some ml →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "match_start" = some ms →
    SlowInsRel prog m stBid look ss hv m3 →
    r'.length = L → r'.lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 hv), ipTy) →
    (∀ x, x ≠ "hash_head" → r'.lookup x = r.lookup x) →
    BlkMut m3 m5 stBid (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, SlowBreakStateS prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      { normal := fun s' => K.normal (s'.exitBlock L 0),
        onBreak := fun s' => K.onBreak (s'.exitBlock L 0),
        onContinue := fun s' => K.onContinue (s'.exitBlock L 0), onReturn := K.onReturn,
        onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock L 0) }
      (SymState.mk r' [] m5 os)
      [slowBodyAt 5 prog gEnv m0 os0 insInv insMeas, slowBodyAt 6 prog gEnv m0 os0 insInv insMeas]

theorem sb_pure_u32 (tn : String) (w : BitVec 32) :
    vcPureCast? (CTy.typedef tn (CTy.int IntKind.u32)) (.int .u32 w) = some (.int .u32 w) := by
  show some (Val.int .u32 (BitVec.ofInt 32 (w.toNat : Int))) = _
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `s->fld = rhs` for a `u32`-typedef field with a pure cast of the right-hand value. -/
theorem vc_stField_assign_gen
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld tn : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} {rhs : CExpr} {v : Val} {w : BitVec 32}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef tn (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hcast : vcPureCast? (CTy.typedef tn (CTy.int IntKind.u32)) v = some (.int .u32 w))
    (hR : ∀ Kr : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ t, Kr v t s [] []) → vcExprR prog cfg contracts baseEnv s [] [] rhs Kr)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 w) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var "s") fld) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hR _ (fun t => ?_)
  have hsz4 : sizeofTy prog.tags (.typedef tn (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (rv := .int .u32 w) hcast ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef tn (.int .u32))
      (k := .u32) w rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

theorem sb_field_untouched {fld : String} {lo hi : Nat}
    (hd : internalStateSchema.fields.all (fun f =>
      decide (f.name ≠ fld) || decide (f.off + f.sz ≤ lo) || decide (hi ≤ f.off)) = true) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (lo ≤ fd.off + j ∧ fd.off + j < hi) := by
  intro fd hmem hname j hj hmod
  have := List.all_eq_true.mp hd fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact h hname
  all_goals omega

/-- `prev_length = match_length, prev_match = match_start; match_length = MIN_MATCH - 1;` -/
theorem slow_save_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {Kb : ContPost}
    {r' : RegEnv} {m3 : Mem} {os : OSState} {stBid : BlockId} {sblk : Block} {ml ms : Nat}
    {r1 : AnnStmt} {rtl : List AnnStmt}
    (hs : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hsb : m3.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (r_ml : readField? prog.tags m3 (.ptr stBid 0) "internal_state" "match_length" =
      some (.int .u32 (BitVec.ofNat 32 ml)))
    (r_ms : readField? prog.tags m3 (.ptr stBid 0) "internal_state" "match_start" =
      some (.int .u32 (BitVec.ofNat 32 ms)))
    (hk : ∀ m5, BlkMut m3 m5 stBid (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms)) →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 2) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kb (SymState.mk r' [] m5 os) (r1 :: rtl)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy Kb (SymState.mk r' [] m3 os)
      (.expr ((CExpr.assign .eq ((CExpr.var "s").arrow "prev_length") ((CExpr.var "s").arrow "match_length")).comma
          (CExpr.assign .eq ((CExpr.var "s").arrow "prev_match") ((CExpr.var "s").arrow "match_start"))) ::
        .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.binary .sub (.lit 3) (.lit 1))) :: r1 :: rtl) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
  refine vc_stField_assign_gen (tn := "uInt") (off := 184) hs
    (fl_state_bl h (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb hsrw hssz hsba (sb_pure_u32 _ _)
    (fun Kr hKr => vcExprR_arrow_readField?_schema hok hs (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) r_ml (hKr _))
    (fun ma hbm1 hrd1 => ?_)
  dsimp only
  obtain ⟨sA, hsA, hmA, _⟩ := hbm1.blkRel sblk hsb
  have r_msA : readField? prog.tags ma (.ptr stBid 0) "internal_state" "match_start" =
      some (.int .u32 (BitVec.ofNat 32 ms)) :=
    (hbm1.readField?_unchanged hok hcs hsb (sb_field_untouched (by decide))).trans r_ms
  refine vc_stField_assign_gen (tn := "IPos") (off := 164) hs
    (fl_state_bl h (fd := ⟨"prev_match", 164, .typedef "IPos" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsA (hmA.2.2.1.trans hsrw) (by rw [hmA.1]; exact hssz) (by rw [hmA.2.2.2.2]; exact hsba) (sb_pure_u32 _ _)
    (fun Kr hKr => vcExprR_arrow_readField?_schema hok hs (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) r_msA (hKr _))
    (fun mb hbm2 hrd2 => ?_)
  dsimp only
  obtain ⟨sB, hsB, hmB, _⟩ := hbm2.blkRel sA hsA
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_assign_gen (tn := "uInt") (off := 160) (w := BitVec.ofNat 32 2)
    (v := Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)) -
      BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) hs
    (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsB (hmB.2.2.1.trans (hmA.2.2.1.trans hsrw)) (by rw [hmB.1, hmA.1]; exact hssz)
    (by rw [hmB.2.2.2.2, hmA.2.2.2.2]; exact hsba) (by first | rfl | decide)
    (fun Kr hKr => by
      rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.i32.usualArith IntKind.i32 = .i32 from rfl]
      exact ⟨fun _ => by decide, hKr _⟩)
    (fun m5 hbm3 hrd3 => ?_)
  dsimp only
  refine hk m5 ((hbm1.trans (hbm2.trans hbm3)).mono (fun i hi => by
      rcases hi with h1 | h1 | h1
      · exact Or.inl (by simpa using h1)
      · exact Or.inr (Or.inl (by simpa using h1))
      · exact Or.inr (Or.inr (by simpa using h1)))) ?_ ?_ hrd3
  · rw [hbm3.readVal_nat_unchanged hsB (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm2.readVal_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hrd1
  · rw [hbm3.readVal_nat_unchanged hsB (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hrd2

/-- After `hash_head = NIL`: the `INSERT_STRING` guard, the `prev_*` save and `match_length = 2`. -/
theorem slow_after_nil {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hA : SlowArmsVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    {K : ContPost} {L : Nat} {s0 : SymState} {r rN : RegEnv} {m : Mem} {os : OSState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hl1 : s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hl2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32))
    (hr0 : s0.regs = slowRegs0S stBid flush) (hs0 : s0.stack = []) (hlen : r.length = L)
    (hmid : SlowMidS prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os })
    (hlenN : rN.length = L) (hhN : rN.lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 0), ipTy))
    (hothN : ∀ x, x ≠ "hash_head" → rN.lookup x = r.lookup x)
    (hN : ∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2)
    (hC : ∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2)
    (hB : ∀ s2, SlowBreakStateS prog gEnv m0 os0 s0 s2 → K.onBreak s2)
    (hR : ∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      { normal := fun s' => K.normal (s'.exitBlock L 0),
        onBreak := fun s' => K.onBreak (s'.exitBlock L 0),
        onContinue := fun s' => K.onContinue (s'.exitBlock L 0), onReturn := K.onReturn,
        onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock L 0) }
      (SymState.mk rN [] m os)
      [.ifStmt (.binary .ge ((CExpr.var "s").arrow "lookahead") (.lit 3)) (.block [.expr fastInsExpr]) none,
        .expr ((CExpr.assign .eq ((CExpr.var "s").arrow "prev_length") ((CExpr.var "s").arrow "match_length")).comma
          (CExpr.assign .eq ((CExpr.var "s").arrow "prev_match") ((CExpr.var "s").arrow "match_start"))),
        .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.binary .sub (.lit 3) (.lit 1))),
        slowBodyAt 5 prog gEnv m0 os0 insInv insMeas, slowBodyAt 6 prog gEnv m0 os0 insInv insMeas] := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', _, hpre, _, ⟨look, hlk, _⟩, _, hhw, _, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hregs hpre hhw hlk
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hsN : rN.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hothN "s" (by decide)).trans hs_r
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, r1, r2, r3, r4, b1, b2, b3, b4, b5,
    r5, hwh, r6, hpbR, hpba, _, hhash, _, mlS, _, _, ssS, msS, lkS, _, _, _, _, _, _, _, hwS, wblk,
    _, q2, _, _, q5, q6, q7, _, _, _, _, _, _, _, q15, _, c2, c3, c4, _, _, _, _, _, _, _, _, hwb, hwbytes⟩
  obtain ⟨ih, hbits, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6, hmb, k1, k2, k3, k4, k5,
    hrd⟩ := hhash
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst e7
  obtain ⟨hwv, hhwv, hhs1, hhs2, hhwle⟩ := hhw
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
  obtain ⟨_, r_ml⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q2
  obtain ⟨_, r_ms⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q6
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hlk
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hsN (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl lkS hlk32]
  refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
  · have h3 : 3 ≤ lkS := by unfold Sem.cmpOrd at hc; simp at hc; omega
    refine fast_insert_stmt_vc (insInv := insInv) (insMeas := insMeas) h hsN hhN r_ih r_sh (by omega) r5 r_ss r_hm
      (by omega) r_wm r6 f6
      (by omega) (by omega) hwb (by omega) (hwbytes _ (by omega)) hsb0 hrw0 hsz0 hba0 hpb hpp (by omega) hpev
      hmb k2 (by omega) k5 (fun i hi => ⟨_, (hrd i (by omega)).choose_spec.1⟩)
      hnd.1.2.1 hnd.1.2.2.1 hnd.2.2.1.1
      (fun W I oldHv m1 m2 m3 blkP blkH hW hbm hrd1 hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH hothH => ?_)
    try dsimp only
    obtain ⟨s1b, hs1b, hm1b, _⟩ := hbm.blkRel sblk0 hsb0
    have hsb3 : m3.blocks dw.stBid = some s1b :=
      (hmmH.2.1 _ hnd.1.2.2.1).trans ((hmmP.2.1 _ hnd.1.2.1).trans hs1b)
    have hfr : ∀ fld, fld ≠ "ins_h" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
      (readField?_congr_block _ (hmmH.2.1 _ hnd.1.2.2.1)).trans ((readField?_congr_block _ (hmmP.2.1 _ hnd.1.2.1)).trans
        (hbm.readField?_unchanged hok hcs hsb0 (insh_field_untouched hf)))
    have hsN' : (rN.set "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "s" =
        some (.ptr dw.stBid 0, huffSPtrTy) := (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hsN
    refine slow_save_vc h hsN' hsb3 (hm1b.2.2.1.trans hrw0) (by rw [hm1b.1]; exact hsz0)
      (by rw [hm1b.2.2.2.2]; exact hba0) ((hfr _ (by decide)).trans r_ml) ((hfr _ (by decide)).trans r_ms)
      (fun m5 hbm5 hr1 hr2 hr3 => ?_)
    exact hA K L s0 r _ m m3 m5 os n dw.stBid flush lkS ssS mlS msS oldHv.toNat hl1 hl2 hr0 hs0 hlen hmid hlk q5 q2 q6
      (Or.inr ⟨h3, oldHv, rfl, _, _, _, _, pblk, hblk, W, I, m1, m2, blkP, blkH, r3, f4, r6, f6, hpb, hmb, hW, hbm,
        hrd1, hold, hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩)
      (by simp [hlenN]) (RegEnv.lookup_set_eq _ hhN)
      (fun x hx => (RegEnv.lookup_set_ne _ _ _ (Ne.symm hx)).trans (hothN x hx))
      hbm5 hr1 hr2 hr3 hN hC hB hR
  · have h3 : lkS < 3 := by unfold Sem.cmpOrd at hc; simp at hc; omega
    try dsimp only
    refine slow_save_vc h hsN hsb0 hrw0 hsz0 hba0 r_ml r_ms (fun m5 hbm5 hr1 hr2 hr3 => ?_)
    exact hA K L s0 r rN m m m5 os n dw.stBid flush lkS ssS mlS msS 0 hl1 hl2 hr0 hs0 hlen hmid hlk q5 q2 q6
      (Or.inl ⟨h3, rfl, rfl⟩) hlenN hhN hothN hbm5 hr1 hr2 hr3 hN hC hB hR

theorem slowBodyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hS1 : SlowS1VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hA : SlowArmsVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    SlowBodyVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN hC hB hR
  obtain ⟨r1, stk1, m1, os1⟩ := s1
  have hstk1 : stk1 = [] := by have := hinv.2.1; dsimp only at this; rw [this, hs0]
  subst hstk1
  rw [slowForBody_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine hS1 _ s0 _ n stBid flush hl1 hl2 hr0 hs0 hinv (fun s2 h1 h2 hmid => ?_) (fun s2 h1 h2 hb => ?_)
    (fun rv m' os' hp => hR rv m' os' hp)
  · obtain ⟨r, stk, m, os⟩ := s2
    obtain ⟨_, hstkE, _, _, _, _, _, _, _, _, _, _, _, hty, _⟩ := id hmid
    dsimp only at hstkE hty h1
    rw [hs0] at hstkE
    subst hstkE
    obtain ⟨v, t, v0, hlr, hl0⟩ := hty "hash_head" (by decide)
    rw [hr0] at hl0
    simp only [slowRegs0S, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl0
    obtain ⟨_, rfl⟩ := hl0
    dsimp only at hlr
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlr,
      vcDiscardAssignVarCont_some, vcExprR_lit_mk]
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    first | rw [hlr, vcDiscardAssignStepCont_some] | (dsimp only; rw [hlr, vcDiscardAssignStepCont_some])
    refine ⟨rfl, ?_⟩
    dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
    refine vcCast_int_pure (k2 := .u32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
    subst hnv
    try dsimp only
    exact slow_after_nil h userExt ffw ftfb ffp flm hA hl1 hl2 hr0 hs0 h1 hmid (by simp [h1])
      (by rw [RegEnv.lookup_set_eq _ hlr]; rfl) (fun x hx => RegEnv.lookup_set_ne _ _ _ (Ne.symm hx)) hN hC hB hR
  · try dsimp only
    rw [SymState.exitBlock_self_bl s2 h1 h2]
    exact hB s2 hb

/-- `deflate_slow` with its lazy-match loop invariant; remaining: the entry head bound (M11), the
prologue, the `longest_match` block with the three arms, and the tail. -/
noncomputable def deflateSlowSpec_closedS3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0)
    (hS1 : SlowS1VCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hA : SlowArmsVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (htail : SlowTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpec_closedS2 h userExt insInv insMeas hH (slowBodyVC_of h userExt _ _ _ _ hS1 hA) htail

end Zlib.Proof
