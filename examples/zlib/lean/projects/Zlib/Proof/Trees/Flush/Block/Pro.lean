import Zlib.Proof.Trees.Flush.Block.Spec

/-!
# `_tr_flush_block` stage (ii): the `if (s->level > 0) … else …` prologue (`Zlib.Proof.TreesFlushBlockPro`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def tfbThen0 : AnnStmt :=
  match tfbIf0 with
  | .ifStmt _ t _ => t
  | _ => .nop

def tfbElse0 : AnnStmt :=
  match tfbIf0 with
  | .ifStmt _ _ (some e) => e
  | _ => .nop

theorem tfbIf0_eq : tfbIf0 =
    .ifStmt (.binary .gt (.arrow (.var "s") "level") (.lit 0)) tfbThen0 (some tfbElse0) := rfl

theorem tfbElse0_eq : tfbElse0 =
    .block [.expr (.assign .eq (.var "opt_lenb")
      (.assign .eq (.var "static_lenb") (.binary .add (.var "stored_len") (.lit 5))))] := rfl

theorem tfb_readField_level {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {st : BlockId} {lvl : Int}
    (hl : readIntField? prog.tags m (.ptr st 0) "internal_state" "level" = some lvl) :
    readField? prog.tags m (.ptr st 0) "internal_state" "level" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits lvl)) ∧ -2 ^ 31 ≤ lvl ∧ lvl < 2 ^ 31 := by
  obtain ⟨h1, h2, hrv⟩ := readVal_i32_of_readIntField?_schema (internalStateLayoutOK_of_init h) rfl fd_level rfl hl
  refine ⟨?_, h1, h2⟩
  have hfl := (internalStateLayoutOK_of_init h).fieldLayoutSome _ (StructSchema.field?_mem fd_level).1
  rw [show internalStateSchema.ty = .structTy "internal_state" from rfl] at hfl
  unfold readField?; simp only [hfl, bind, Option.bind]; exact hrv

def tfbVNeg (storedLen : BV64) : BV64 :=
  storedLen + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 5).toInt

/-- Registers after the `level <= 0` branch. -/
def tfbRegsNeg (st : BlockId) (bufPtr : Val) (storedLen : BV64) (last : BV32) : RegEnv :=
  ("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits 0), .int .i32) ::
  ("static_lenb", .int .u64 (tfbVNeg storedLen), .typedef "ulg" (.int .u64)) ::
  ("opt_lenb", .int .u64 (tfbVNeg storedLen), .typedef "ulg" (.int .u64)) ::
  tfbParamRegs st bufPtr storedLen last

/-- Join after the prologue: the `level <= 0` state, or the caller's `level > 0` join. -/
def TfbJ0 (prog : Prog) (J0pos : TfbJoin) : TfbJoin :=
  fun m os dw bufPtr storedLen last s =>
    (s = { regs := tfbRegsNeg dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } ∧
      ∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ lvl ≤ 0) ∨
    J0pos m os dw bufPtr storedLen last s

/-- Remaining stage (ii) obligation: the `level > 0` branch reaches `J0pos`. -/
def TfbProPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last,
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl) →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (J0pos m os dw bufPtr storedLen last))
      { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbThen0

theorem tfb_else_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m : Mem} {os : OSState} {st : BlockId} {bufPtr : Val} {storedLen : BV64} {last : BV32}
    (hJ : J { regs := tfbRegsNeg st bufPtr storedLen last, stack := [], mem := m, os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegs0 st bufPtr storedLen last, stack := [], mem := m, os := os } tfbElse0 := by
  rw [tfbElse0_eq]
  dsimp only [tfbRegs0, tfbParamRegs]
  vc_steps
  rw [vcAssignStepCont_some]; refine ⟨rfl, ?_⟩; dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .u64) rfl ⟨⟨_, rfl⟩, fun _ hv => ?_⟩
  subst hv
  vc_steps
  exact ⟨by decide, ⟨_, rfl⟩, hJ⟩

theorem tfb_hpro {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin)
    (hpos : TfbProPosObl h userExt J0pos) : TfbProObl h userExt (TfbJ0 prog J0pos) := by
  intro m os dw bufPtr storedLen last hpre
  have hpre' := hpre
  rcases hpre' with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', lvl, _, _, _,
    hargs, _, hsp, _, _, _, _, hlvl, _⟩
  subst hsp
  have hst' : dw'.stBid = dw.stBid := tfb_args_head hargs.symm
  rw [hst'] at hlvl
  obtain ⟨hrf, hlo, hhi⟩ := tfb_readField_level h hlvl
  rw [tfbIf0_eq, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema (x := "s") (b := dw.stBid) (off := 0)
    (pty := .ptr (.typedef "deflate_state" (.structTy "internal_state"))) (internalStateLayoutOK_of_init h)
    rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) hrf ?_
  vc_steps
  have hti : (BitVec.ofInt IntKind.i32.bits lvl).toInt = lvl := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hti]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · by_cases hp : lvl > 0
    · exact vcStmtGen_mono (kJ_le _ _ (fun s hs => Or.inr hs))
        (hpos m os dw bufPtr storedLen last hpre ⟨lvl, hlvl, hp⟩)
    · simp [hp] at hc
  · have hle : lvl ≤ 0 := by
      by_cases hp : lvl > 0
      · simp [hp] at hc
      · omega
    exact tfb_else_vc h userExt _ (Or.inl ⟨rfl, lvl, hlvl, hle⟩)

end Zlib.Proof.TreesFlushBlock
