import Zlib.Proof.Inflate.Main.Dx.Distext
import Zlib.Proof.Inflate.Main.Tbl.Root
import Zlib.Proof.Inflate.Main.Tbl.Lt3

/-!
# `Zlib.Proof.InflateMainDxDistSt` — statement lemmas for `case DIST:`

* `dx_vc_back_add_u8`: `state->back += here.bits;` (`int += unsigned char`);
* `dxBackAddU8_toInt`.
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (infStatePtrTy CodeVal)

set_option maxRecDepth 200000

def dxBackAddU8 (b : BitVec 32) (w : BitVec 8) : BitVec 32 :=
  BitVec.ofInt 32 b.toInt + BitVec.ofInt 32 (w.toNat : Int)

theorem dxBackAddU8_toInt {b : BitVec 32} {w : BitVec 8} (h0 : 0 ≤ b.toInt)
    (hlt : b.toInt + w.toNat < 2 ^ 31) : (dxBackAddU8 b w).toInt = b.toInt + w.toNat := by
  have hbl := b.isLt
  have hwl := w.isLt
  have hbn : b.toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond] at h0 ⊢; split at h0 <;> simp_all <;> omega
  have hsum : (dxBackAddU8 b w).toNat = b.toNat + w.toNat := by
    unfold dxBackAddU8
    rw [BitVec.toNat_add, hbn, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_cond, hsum, hbn]
  split <;> omega

theorem dx_vcBinary_add_i32_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.i32.bits) (b : BitVec IntKind.u8.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .i32 a) (.int .i32) (.int .u8 b) (.int .u8) K =
      ((vcIntBinOp .add .i32 a .u8 b).1 ∧
        K (.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 a) +
          BitVec.ofInt IntKind.i32.bits (valIntNum .u8 b))) (.int .i32)) := rfl

/-- `state->back += here.bits;` -/
theorem dx_vc_back_add_u8 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv)
    (hB0 : 0 ≤ sf.back.toInt) (hB : sf.back.toInt + cv.bits.toNat < 2 ^ 31)
    (hk : ∀ s', IfCore ctx rv { sf with back := dxBackAddU8 sf.back cv.bits } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 8316 (8316 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.arrow (.var "state") "back") (.member (.var "here") "bits"))) := by
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "back" = some (8316, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "back" = some _)
  have hold : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 8316) (.int .i32) =
      some (.int .i32 sf.back) := hc.state_at (8316, 4, .int .i32, fun sf => .int .i32 sf.back) (by simp [ifFieldTable])
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL
  unfold vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy]
  refine tl_read_here hc0 (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((8316 : Nat) : Int)) = Int64.ofNat 8316 := rfl
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  rw [h0]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only at hold
  rw [hold]
  dsimp only
  erw [dx_vcBinary_add_i32_u8]
  have hbl := cv.bits.isLt
  have hv1 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 sf.back)) = sf.back.toInt := by
    show (BitVec.ofInt 32 sf.back.toInt).toInt = sf.back.toInt
    rw [BitVec.ofInt_toInt]
  have hv2 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .u8 cv.bits)) = (cv.bits.toNat : Int) := by
    show (BitVec.ofInt 32 (cv.bits.toNat : Int)).toInt = _
    rw [BitVec.toInt_ofInt]
    have : (cv.bits.toNat : Int) < 256 := by omega
    simp only [Int.bmod]
    have h32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
    rw [h32]
    have hx : (cv.bits.toNat : Int) % 4294967296 = (cv.bits.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hx]; split <;> omega
  refine ⟨fun _ => ?_, ?_⟩
  · show IntKind.i32.inRange (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 sf.back)) +
      valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .u8 cv.bits))) = true
    rw [hv1, hv2]
    have hbt := BitVec.le_toInt sf.back
    unfold IntKind.inRange
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> (simp [IntKind.minVal, IntKind.maxVal, IntKind.bits, IntKind.signed]; omega)
  have hsum : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 sf.back) +
      BitVec.ofInt IntKind.i32.bits (valIntNum .u8 cv.bits) = dxBackAddU8 sf.back cv.bits := rfl
  rw [hsum, vcCast_i32_id]
  have hsz4 : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  have hal4 : alignofTy ctx.prog.tags (.int .i32) = 4 := alignofTy_int _ _
  obtain ⟨m2, hwr, hrd, hmut⟩ := writeVal_st_scalar (m := m) hmeta 8316 (.int .i32)
    (.int .i32 (dxBackAddU8 sf.back cv.bits))
    (by rw [hsz4]; decide) (by rw [hal4]; decide) (by rw [hal4]) rfl ⟨_, rfl⟩
  rw [hsz4] at hmut
  have hsa := IfStateAt.write1 (sf' := { sf with back := dxBackAddU8 sf.back cv.bits }) (off := 8316) (sz := 4) hc.state_at hmeta hmut hrd
    (fun e he hd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc2 := hc.step_st_mut hmut hsa
  refine ⟨⟨_, rfl⟩, ?_⟩
  erw [hwr]
  try dsimp only
  exact hk _ hc2 rfl rfl rfl hmut

end Zlib.Proof.InflateMain.Dx
