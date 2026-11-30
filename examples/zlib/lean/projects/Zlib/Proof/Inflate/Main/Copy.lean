import Zlib.Proof.Inflate.Main.CopyVC

/-!
# `Zlib.Proof.InflateMainCopy` — the COPY block (`IfCopyBody`, proved)

`if_copy_body`: `{ if (copy > have) copy = have; if (copy > left) copy = left;
if (copy == 0) goto inf_leave; memcpy(put, next, copy); have -= copy; next += copy;
left -= copy; put += copy; state->length -= copy; break; }` against `IfCtx.contracts`.
The `break` lowers `left` and `have` by `copy > 0` (measure strict); `copy == 0` leaves with
`have = 0 ∨ left = 0` (`IfRetOk`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy u8ConstPtrTy)

set_option maxRecDepth 200000

theorem IfHead.headBlk_mIn {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hh : IfHead ctx rv sf sv s) {b : BlockId}
    (hb : IfHeadBlk ctx.prog.tags s.mem ctx.head0 b) : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b := by
  rcases hb with h | ⟨f, hf, p, hrd, hp⟩
  · exact Or.inl h
  · rcases hh.headFix f (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) with h | ⟨_, hn⟩
    · exact Or.inr ⟨f, hf, p, by rw [← h]; exact hrd, hp⟩
    · rw [hn] at hrd; cases hrd; simp [PtrBlock] at hp

theorem mkIfRegs_lookup_next (ctx : IfCtx) (rv : IfRegs) :
    (mkIfRegs ctx rv).lookup "next" = some (rv.next, u8ConstPtrTy) := rfl
theorem mkIfRegs_lookup_put (ctx : IfCtx) (rv : IfRegs) :
    (mkIfRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl

/-- Registers after `have -= copy; next += copy; left -= copy; put += copy;`. -/
def copyRegs (rv : IfRegs) (c : Nat) (nx pt : Val) : IfRegs :=
  { rv with copy := .int .u32 (BitVec.ofNat 32 c), have_ := rv.have_ - c, next := nx, left := rv.left - c, put := pt }

theorem if_copy_body (ctx : IfCtx) (strict : Bool) (n : Nat)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfCopyBody ctx strict (ctx.contracts strict) n := by
  intro rv sf sv s k hh hmode hcp hL0 hn hbrk hgt
  have hc := hh.core
  have hret : rv.ret = .int .i32 0 := hh.ret0 (by rw [hmode]; decide)
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · rcases hh.ghost.outReset hlt with h | h | h | h <;> (rw [hmode] at h; cases h)
    · exact Nat.le_antisymm hc.out_le hge
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hL32 : sf.length.toNat < 2 ^ 32 := sf.length.isLt
  have hcopy0 : rv.copy = .int .u32 (BitVec.ofNat 32 sf.length.toNat) := by
    rw [hcp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hh32 : rv.have_ < 2 ^ 32 := hc.in_buf.have_lt hc.in_lt
  have hl32 : rv.left < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hc.left_le hc.out_le) hc.out_lt
  show vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k _
    (.block [
      .ifStmt (.binary .gt (.var "copy") (.var "have")) (.expr (.assign .eq (.var "copy") (.var "have"))) none,
      .ifStmt (.binary .gt (.var "copy") (.var "left")) (.expr (.assign .eq (.var "copy") (.var "left"))) none,
      .ifStmt (.binary .eq (.var "copy") (.lit 0 .i32 _ _ _)) (.gotoStmt "inf_leave") none,
      .expr (.call (.var "memcpy") [.var "put", .var "next", .var "copy"]),
      .expr (.assign .subEq (.var "have") (.var "copy")),
      .expr (.assign .addEq (.var "next") (.var "copy")),
      .expr (.assign .subEq (.var "left") (.var "copy")),
      .expr (.assign .addEq (.var "put") (.var "copy")),
      .expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy")),
      .breakStmt ])
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine vc_if_copy_min (x := "have") hc hcopy0 hL32 rfl hh32 (fun s1 hc1 hm1 ho1 => ?_)
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 := hc1.regs_eq
  have hs1 := hc1.stack_eq
  simp only at hr1 hs1 hm1 ho1
  subst r1 st1 m1 os1
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_if_copy_min (x := "left") hc1 rfl (by omega) rfl hl32 (fun s2 hc2 hm2 ho2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  have hr2 := hc2.regs_eq
  have hs2 := hc2.stack_eq
  simp only at hr2 hs2 hm2 ho2
  subst r2 st2 m2 os2
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  have hcmin_h : min (min sf.length.toNat rv.have_) rv.left ≤ rv.have_ := by omega
  have hcmin_l : min (min sf.length.toNat rv.have_) rv.left ≤ rv.left := by omega
  refine vc_if_copy_zero (c := min (min sf.length.toNat rv.have_) rv.left) hc2.regs_eq rfl (by omega)
    (fun hz => ?_) (fun hnz => ?_)
  · -- `copy == 0`: leave (`have == 0 ∨ left == 0`)
    have hL0' : sf.length.toNat ≠ 0 := fun h => hL0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rfl) (by rfl)]
    refine ⟨rfl, hgt _ ⟨_, sf, sv, hc2, hh.inv, ⟨hh.ghost.1, hh.ghost.2⟩, hh.msg,
      ⟨0, hret, fun _ => ?_, Or.inl rfl⟩, fun r hr h1 => ?_,
      hh.lf.step_eq (Or.inr ⟨rfl, rfl, rfl⟩) rfl (fun h => h)⟩⟩
    · by_cases h0 : rv.have_ = 0
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨by dsimp only; omega, hout_eq⟩)
    · change rv.ret = _ at hr
      rw [hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)
  -- `copy != 0`
  generalize hcd : min (min sf.length.toNat rv.have_) rv.left = c at hnz hcmin_h hcmin_l hc2 ⊢
  have hpos : 0 < c := Nat.pos_of_ne_zero hnz
  have hApos : 0 < ctx.availOut0 := by have := hc.out_buf.1; omega
  obtain ⟨ob, oo, po, oblk, hno, hput, hob, hoperm, hoo0, hoosz, hpo, hpo0, hpob⟩ :=
    hc.out_buf.put_bounds (by omega)
  obtain ⟨ib, io, iblk, hnx, hib, hio0, hiosz, _⟩ := hc.in_buf.next_bounds (by omega)
  have hne_io : ib ≠ ob := by
    intro he; subst he
    have hpbI : PtrBlock ctx.nextIn0 = some ib := by
      rcases hc.in_buf.2.2 with ⟨_, hn⟩ | ⟨ib0, io0, hn0, _, _, hn⟩
      · rw [← hn, hnx]; rfl
      · rw [hnx] at hn; injection hn with e1 _; rw [hn0, e1]; rfl
    rcases ctx.hio_disj with h | h | h
    · have := hc.in_buf.1; omega
    · omega
    · exact h (hpbI.trans (by rw [hno]; rfl))
  have hpbO : PtrBlock ctx.nextOut0 = some ob := by rw [hno]; rfl
  have hrw : ∀ blk, m.blocks ob = some blk → blk.perm = .rw := fun blk hb => by
    rw [hob] at hb; cases hb; exact hoperm
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_if_memcpy hbud hc2 (by rfl) hpos hcmin_h hcmin_l hput hnx
    (fun s4 hc4 ho4 hr4 hs4 hmut4 hrd4 => ?_)
  rcases s4 with ⟨r4, st4, m4, os4⟩
  simp only at hr4 hs4 ho4
  subst r4 st4 os4
  try dsimp only
  obtain ⟨oblk', hob', hmeta4, _⟩ := hmut4.2.2 oblk hob
  have hib4 : m4.blocks ib = some iblk := (hmut4.2.1 ib hne_io).trans hib
  -- `have -= copy;`
  rw [vcStmtListGen_cons_mk]
  refine vc_if_reg_sub_copy (x := "have") (xv := rv.have_) (rv' := { rv with copy := .int .u32 (BitVec.ofNat 32 c), have_ := rv.have_ - c }) rfl rfl hcmin_h hh32 rfl (by rfl) ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_if_ptr_add_copy (x := "next") (el := .const_ (.int .u8)) (rv' := { rv with copy := .int .u32 (BitVec.ofNat 32 c), have_ := rv.have_ - c, next := .ptr ib (Int64.ofInt (io.toInt + c)) }) rfl rfl (by omega)
    (by rw [mkIfRegs_lookup_next]; dsimp only; rw [hnx]) rfl rfl hib4 hio0 (by omega) (by rfl) ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_if_reg_sub_copy (x := "left") (xv := rv.left) (rv' := { rv with copy := .int .u32 (BitVec.ofNat 32 c), have_ := rv.have_ - c, next := .ptr ib (Int64.ofInt (io.toInt + c)), left := rv.left - c }) rfl rfl hcmin_l hl32 rfl (by rfl) ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_if_ptr_add_copy (x := "put") (el := .int .u8) (rv' := copyRegs rv c (.ptr ib (Int64.ofInt (io.toInt + c))) (.ptr ob (Int64.ofInt (po.toInt + c)))) rfl rfl (by omega)
    (by rw [mkIfRegs_lookup_put]; dsimp only; rw [hput]) rfl rfl hob' hpo0
    (by rw [hmeta4.1]; omega) (by rfl) ?_
  try dsimp only
  -- the core after the four register updates
  have hib8 : IfInBuf ctx m4 (rv.have_ - c) (.ptr ib (Int64.ofInt (io.toInt + c))) :=
    IfInBuf.advance (by rw [← hnx]; exact hc4.in_buf) hcmin_h (by omega)
  have hob8 : IfOutBuf ctx m4 (rv.left - c) (.ptr ob (Int64.ofInt (po.toInt + c))) :=
    IfOutBuf.advance hc4.out_buf hput hcmin_l (by omega) (by rw [hput]; exact hrd4)
  have hc8 := hc4.with_regs (copyRegs rv c (.ptr ib (Int64.ofInt (io.toInt + c)))
      (.ptr ob (Int64.ofInt (po.toInt + c))))
    hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩) hc.bits_le hc.hold_lt hc.in_eq
    (by have := hc.left_le; show rv.left - c ≤ rv.out; omega) hc.out_le hib8 hob8
  rw [vcStmtListGen_cons_mk]
  refine vc_if_length_sub_copy (c := c) hc8 rfl (fun s9 hc9 hr9 hs9 ho9 hmut9 => ?_)
  rcases s9 with ⟨r9, st9, m9, os9⟩
  simp only at hr9 hs9 ho9
  subst r9 st9 os9
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  try dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (by rfl) (by rfl)]
  -- the shared invariant at the `break`
  have inv4 := InflateStateInv.step_out (ctx := ctx) hh.inv hmut4 hApos hpbO hrw
  have hstb8 := hc8.st_blk8328
  have hlen9 : ∃ l, readNatField? ctx.prog.tags m9 (.ptr ctx.iw.stBid 0) "inflate_state" "length" = some l := by
    have hrd : Sem.readVal ctx.prog.tags m9 ctx.iw.stBid (Int64.ofNat 108) (.int .u32) =
        some (.int .u32 (sf.length - BitVec.ofNat 32 c)) :=
      hc9.state_at (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable])
    refine ⟨(sf.length - BitVec.ofNat 32 c).toNat, ?_⟩
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl]
    unfold readNatField?
    rw [readField?_state_eq (ctx := ctx) (fld := "length"), hrd]; rfl
  have inv9 := InflateStateInv.of_length (ctx := ctx) inv4 hmut9 hlen9 (fun mode h => by
    rw [hc8.readNat_mode] at h; injection h with h; rw [← h, hmode]; decide)
  have hmsg9 : IfMsgOk ctx m9 := IfMsgOk.of_pres
    (IfMsgOk.step_rw hh.msg hmut4 (ctx.out_foreign hApos ob hpbO).2.1 hrw)
    (hmut9.2.1 _ ctx.sb_ne_st) (fun b blk hb hk => hmut9.2.1 b (hc8.glob_ne_st hb hk))
  have hsbne : ctx.sb ≠ ob := fun h => (ctx.out_foreign hApos ob hpbO).2.1 h.symm
  refine hbrk _ _ _ _ (IfHead.step_nonExtra (hent := by dsimp only; rw [hmode]; decide)
    (hlf := hh.lf.step (Or.inl (by dsimp only; rw [hmode]; decide)) rfl
      (hh.lf.2.2.of_sb_eq ((hmut9.2.1 _ ctx.sb_ne_st).trans (hmut4.2.1 _ hsbne)))
      (IfOutUnch.of_ne (by have := hc.out_buf.1; simp only [copyRegs]; omega))
      ((hh.lf.1.2.2.1.step_rw hmut4 (ctx.out_foreign hApos ob hpbO).2.1 hrw).congr
        (readField?_congr_block _ (hmut9.2.1 _ ctx.sb_ne_st))
        (fun b blk hb hk _ => hmut9.2.1 b (hc8.glob_ne_st hb hk))))
    hh hc9 inv9
    ⟨fun _ _ hhv => absurd hhv (by have := hc.in_buf.1; simp only [copyRegs]; omega),
     fun hlt => absurd hlt (by simp only [copyRegs]; rw [hout_eq]; omega)⟩ hmsg9 (fun _ => hret) rfl
    ⟨by dsimp only; rw [hmode]; decide, by dsimp only; rw [hmode]; decide⟩ (fun b hb => ?_)) (fun hs => ?_)
  · have hb' := hh.headBlk_mIn hb
    have hne_ob : b ≠ ob := fun he => (ctx.hheadBlks b hb').2.2.2.1 hApos (he ▸ hpbO)
    exact (hmut9.2.1 b (hh.headBlk_ok hb).2.1).trans (hmut4.2.1 b hne_ob)
  · rw [hc9.ifMeas_eq']
    have h1 := hn hs
    rw [hc.ifMeas_eq'] at h1
    refine Nat.lt_of_lt_of_le ?_ h1
    refine ifMeasOf_lt_of_prog (by rw [hmode]; decide) ?_
    simp only [ifProg, copyRegs]
    omega


/-- `case COPY_:` / `case COPY:` as loop steps against `IfCtx.contracts` (no open obligations). -/
theorem if_copy_step (ctx : IfCtx) (strict : Bool) (n : Nat) (kp : ContPost)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hK : IfStepK ctx strict n kp) :
    IfCopyStep ctx strict (ctx.contracts strict) n kp :=
  if_step_copy_ (if_step_copy_entry (if_copy_arm hK (if_copy_body ctx strict n hbud)))

theorem if_copy_entry (ctx : IfCtx) (strict : Bool) (n : Nat) (kp : ContPost)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hK : IfStepK ctx strict n kp) :
    IfCopyEntry ctx strict (ctx.contracts strict) n kp :=
  if_step_copy_entry (if_copy_arm hK (if_copy_body ctx strict n hbud))

/-- STORED / COPY_ / COPY as a loop step against `IfCtx.contracts` (no open obligations). -/
theorem if_step_stored_ctx {ctx : IfCtx} {strict : Bool} {n : Nat} {kp : ContPost}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hK : IfStepK ctx strict n kp)
    (hh : IfHead ctx rv sf sv s) (hn : strict = true → n = ifMeas ctx s)
    (hmode : sf.mode.toNat = 16193) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
      (ifStoredAnn ctx strict) :=
  if_step_stored hK hh hn hmode (if_copy_step ctx strict n kp hbud hK)

/-- TYPEDO as a loop step against `IfCtx.contracts` (no open obligations). -/
theorem if_step_typedo_ctx {ctx : IfCtx} {strict : Bool} {n : Nat} {kp : ContPost}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hK : IfStepK ctx strict n kp)
    (hh : IfHead ctx rv sf sv s) (hn : strict = true → n = ifMeas ctx s)
    (hmode : sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
      (ifTypedoAnn ctx strict) :=
  if_step_typedo hK hh hn hmode (if_fixed_arm_ctx ctx strict hbud)

/-- TYPE as a loop step against `IfCtx.contracts` (no open obligations). -/
theorem if_step_type_ctx {ctx : IfCtx} {strict : Bool} {n : Nat} {kp : ContPost}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hK : IfStepK ctx strict n kp)
    (hh : IfHead ctx rv sf sv s) (hn : strict = true → n = ifMeas ctx s)
    (hmode : sf.mode.toNat = 16191 ∨ sf.mode.toNat = 16192) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
      (ifTypeAnn ctx strict) :=
  if_step_type hK hh hn hmode (if_fixed_arm_ctx ctx strict hbud)

end Zlib.Proof.InflateMain
