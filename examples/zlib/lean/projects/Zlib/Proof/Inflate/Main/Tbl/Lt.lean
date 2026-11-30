import Zlib.Proof.Inflate.Main.Tbl.Root

/-!
# `Zlib.Proof.InflateMainTblLt` — CODELENS decode body, pieces for the `here.val < 16` arm

* `tl_vc_drop_here`: `DROPBITS(here.bits);` (`vc_dropbits_expr` with the `here.bits` read).
* `tl_vc_lens_have_assign`: `state->lens[state->have++] = rhs;` (port of
  `InfbackModesTable21.vc_lens_have_assign`).
* `tl_head_mk2`: `tl_head_mk` with the block side condition restricted to entry blocks (so the
  `here` stack cell may change).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

theorem tl_head_mk2 {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields} {sv sv' : IfStkVals}
    {s s' : SymState}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hc' : IfCore ctx rv' sf' sv' s')
    (hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw)
    (hmsg' : IfMsgOk ctx s'.mem)
    (hmr' : 16181 ≤ sf'.mode.toNat ∧ sf'.mode.toNat ≤ 16209 ∧ sf'.mode.toNat ≠ 16185)
    (hret' : sf'.mode.toNat ≠ M_BAD → rv'.ret = .int .i32 0)
    (hout : rv'.out = rv.out) (hhv : rv'.have_ ≤ rv.have_)
    (hhead : sf'.head = sf.head) (hws : sf'.wsize = sf.wsize)
    (hblk : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → (ctx.mIn.blocks b).isSome = true →
      s'.mem.blocks b = s.mem.blocks b)
    (ht : IfTotals ctx s'.mem) (hlft : rv'.left = rv.left) (hmc : IfMsgC ctx s'.mem) :
    IfHead ctx rv' sf' sv' s' := by
  have hle := hh.core.in_buf.1
  have hg' : IfGhost ctx rv' sf' := by
    refine ⟨fun hm0 hb0 hhv' => ?_, fun hlt => ?_⟩
    · have hmd0 := (hh.ghost.noInput hm0 hb0 (by omega)).2.2
      unfold M_HEAD M_TYPEDO at hmd0
      omega
    · have := hh.ghost.outReset (by rw [← hout]; exact hlt)
      unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
  exact IfHead.step_nonExtra (hent := by intro h; unfold IfEntryMode M_MEM M_HEAD at h; omega)
    hh hc' hinv' hg' hmsg' hret' hhead
    ⟨by unfold M_HEAD; omega, hmr'.2.2⟩
    (fun b hb => hblk b (hh.headBlk_ok hb).2.1 (hh.headBlk_ok hb).1 (hh.headBlk_ok hb).2.2)
    (IfLeaveFacts.step (hhd := hhead) hh.lf (Or.inl hmr'.1) hws ht (tl_ou_mIn hh.lf.1.2.1 hlft hblk) hmc)

/-- `DROPBITS(here.bits);` -/
def tlDropHere : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .shrEq (.var "hold") (.paren (.member (.var "here") "bits"))),
      .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren (.member (.var "here") "bits")))) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

theorem tl_vc_drop_here {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv)
    (hn_le : cv.bits.toNat ≤ rv.bits)
    (hk : ∀ s',
      IfCore ctx { rv with hold := rv.hold / 2 ^ cv.bits.toNat, bits := rv.bits - cv.bits.toNat } sf sv s' →
      s'.mem = s.mem → s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlDropHere := by
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  have hnbv : valIntNum IntKind.u8 cv.bits = (cv.bits.toNat : Int) := rfl
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hbits_lt32 : rv.bits < 2 ^ 32 := by have := hc.bits_le; omega
  have hn_lt64 : cv.bits.toNat < 64 := by have := hc.bits_le; omega
  have hn_lt32 : cv.bits.toNat < 2 ^ 32 := by omega
  unfold tlDropHere
  refine Zlib.Proof.Infback.vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  rw [hlu_h]
  dsimp only
  refine tl_read_here hc (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  rw [hlu_h]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_shr_u64 _ IntKind.u8 cv.bits]
  rw [hnbv, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (cv.bits.toNat : Int) < 64; omega⟩, ?_⟩
  rw [bv64_shr_eq hc.hold_lt, Zlib.Proof.Infback.vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let rv1 := { rv with hold := rv.hold / 2 ^ cv.bits.toNat }
  have hset_h : (mkIfRegs ctx rv).set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ cv.bits.toNat))) (.int .u64) =
      mkIfRegs ctx rv1 := rfl
  rw [hset_h]
  have hc1 : IfCore ctx rv1 sf sv { regs := mkIfRegs ctx rv1, stack := ctx.stkEnv, mem := m, os := os } :=
    hc.with_regs rv1 hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le (div_pow_lt64 hc.hold_lt)
      hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b1 : (mkIfRegs ctx rv1).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b1]
  dsimp only
  rw [vcExprR_paren_mk]
  refine tl_read_here hc1 (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  rw [hlu_b1]
  have hcast_n : vcCast m (.int .u32) (.int .u8 cv.bits) =
      fun K => K (.int .u32 (BitVec.ofNat IntKind.u32.bits cv.bits.toNat)) (.int .u32) := by
    funext K
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
    rw [hnbv, BitVec.ofInt_natCast]
  rw [hcast_n]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hsub_eq : BitVec.ofNat IntKind.u32.bits rv.bits - BitVec.ofNat IntKind.u32.bits cv.bits.toNat =
      BitVec.ofNat IntKind.u32.bits (rv.bits - cv.bits.toNat) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 rv.bits - BitVec.ofNat 32 cv.bits.toNat).toNat =
      (BitVec.ofNat 32 (rv.bits - cv.bits.toNat)).toNat
    rw [BitVec.toNat_sub_of_le
      (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32]; exact hn_le),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsub_eq, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := rv.hold / 2 ^ cv.bits.toNat, bits := rv.bits - cv.bits.toNat }
  have hset_b : (mkIfRegs ctx rv1).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits - cv.bits.toNat))) (.int .u32) =
      mkIfRegs ctx rv' := rfl
  rw [hset_b]
  exact ⟨rfl, rfl, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; have := hc.bits_le; omega) (div_pow_lt64 hc.hold_lt)
      hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl⟩

end Zlib.Proof.InflateMain.Tbl
