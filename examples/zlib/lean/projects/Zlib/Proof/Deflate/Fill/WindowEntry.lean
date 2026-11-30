import Zlib.Proof.Deflate.Fill.WindowTail

/-!
# `fill_window` loop-body statements 0–1 (`Zlib.Proof.DeflateFillWindowEntry`)

`more = (unsigned)(s->window_size - (ulg)s->lookahead - (ulg)s->strstart);` and the dead
`if (sizeof(int) <= 2) { ... }` branch.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "fw_reg_simp" : tactic => `(tactic| (
  simp only [RegEnv.lookup_cons, RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]))

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- The statements of the outer `do { ... }` body of `fill_window`. -/
def fwBody : List CStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt (.block b) _, _] => b
  | _ => []

def fwS0 : AnnStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt (.block (s :: _)) _, _] => (annotateCStmtAux {} 0 0 s).1
  | _ => .nop

def fwS1 : AnnStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt (.block (_ :: s :: _)) _, _] => (annotateCStmtAux {} 0 0 s).1
  | _ => .nop

theorem fw_val_i32_2 :
    valIntNum IntKind.u64 (BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2))) =
      2 := by decide

theorem fw_val_u64_4 :
    valIntNum IntKind.u64 (BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 (4#IntKind.u64.bits))) = 4 := by
  decide

theorem fw_sizeof_i32 {tags : TypeEnv} : sizeofTy tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl

theorem fw_more_vc {prog : Prog} {mI m : Mem} {osI os : OSState}
    {contracts : ContractEnv} {gEnv : Env} {stBid : BlockId} {vws vmore vn : Val}
    {vals : FieldVals} {wS : List String} {strstart look winSize : Nat}
    {K : ContPost} {r1 : AnnStmt} {rest : List AnnStmt}
    (shb : SymHeap1B prog.tags mI osI m os stBid 0 internalStateSchema vals wS)
    (hv_ws : vals "window_size" = some (.int .u64 (BitVec.ofNat 64 winSize)))
    (hv_ss : vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)))
    (hv_lk : vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)))
    (hfit : strstart + look ≤ winSize) (hws : winSize ≤ 65536)
    (hrest : vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
      { regs := fwRegs vws (.int .u32 (BitVec.ofNat 32 (winSize - look - strstart))) vn stBid,
        stack := [], mem := m, os := os } (r1 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
      { regs := fwRegs vws vmore vn stBid, stack := [], mem := m, os := os } (fwS0 :: fwS1 :: r1 :: rest) := by
  dsimp only [fwS0, fwS1, deflateTU_fn_fill_window, annotateCStmtAux, annotateCStmtListAux, fwRegs]
  try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  have hws64 : winSize < 2 ^ 64 := by omega
  have hlk32 : look < 2 ^ 32 := by omega
  have hss32 : strstart < 2 ^ 32 := by omega
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  fw_reg_simp
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  shb_read_fld shb
  rw [vcExprR_cast_mk]
  shb_read_fld shb
  refine vcCast_of_pure (fw_cast_u32_ulg hlk32) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  rw [fw_sub_u64 hws64 (by omega)]
  rw [vcExprR_cast_mk]
  shb_read_fld shb
  refine vcCast_of_pure (fw_cast_u32_ulg hss32) ?_
  try unfold vcBinary vcIntBinOp
  try dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  try rw [show IntKind.u64.usualArith .u64 = .u64 from rfl]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  rw [fw_sub_u64 (by omega) (by omega)]
  refine vcCast_of_pure (fw_cast_u64_u32 (by omega)) ?_
  refine ⟨by simp, rfl, ?_⟩
  refine ⟨by first | trivial | rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (vcPureCast_u32_self _) ?_
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  fw_reg_simp
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_sizeOfTy_mk,
    vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u64.usualArith .i32 = .u64 from rfl, fw_sizeof_i32, fw_val_i32_2, fw_val_u64_4]
  refine ⟨trivial, fw_branch_ite (fun hc => absurd hc (by decide)) (fun _ => hrest)⟩

end Zlib.Proof
