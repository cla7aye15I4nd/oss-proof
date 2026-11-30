import Zlib.Proof.Inflate.Main.Head.Extra
import Zlib.Proof.Inffast.Prologue

/-!
# `Zlib.Proof.InflateMainHeadExtraCopy` — the `if (copy) { ... }` statement of `case EXTRA:`

`have -= copy; next += copy; state->length -= copy;` and the `if (copy)` test are proved; the
`zmemcpy` into `head->extra` (`hG17m`) and the conditional `crc32` over `next` (`hG17c`) are open
hypotheses.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

def extraCopyBody : AnnStmt :=
  match extraCopyIf with
  | .ifStmt _ b _ => b
  | _ => .nop

def extraMemIf : AnnStmt :=
  match extraCopyBody with
  | .block (a :: _) => a
  | _ => .nop

def extraCrcIf : AnnStmt :=
  match extraCopyBody with
  | .block (_ :: b :: _) => b
  | _ => .nop

theorem extraCopyIf_eq : extraCopyIf = .ifStmt (.var "copy") (.block [ extraMemIf, extraCrcIf,
    .expr (.assign .subEq (.var "have") (.var "copy")),
    .expr (.assign .addEq (.var "next") (.var "copy")),
    .expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy")) ]) none :=
  rfl

/-- `next += c` on the input buffer. -/
theorem IfInBuf.hd_advance {ctx : IfCtx} {m : Mem} {h c : Nat} {nx : Val}
    (hib : IfInBuf ctx m h nx) (hc : c ≤ h) (hpos : 0 < c) :
    ∃ ib io blk, nx = .ptr ib io ∧ m.blocks ib = some blk ∧ 0 ≤ io.toInt ∧
      io.toInt.toNat + c ≤ blk.size ∧
      IfInBuf ctx m (h - c) (.ptr ib (Int64.ofInt (io.toInt + c))) := by
  obtain ⟨hle, hrd, hrel⟩ := hib
  rcases hrd with h0 | ⟨ib, io, blk, rfl, hblk, hin, hcon⟩
  · omega
  have hbs : BufSlice m ib io h := ⟨blk, hblk, hin, hcon⟩
  have hsz := blk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  obtain ⟨hio0, hioh⟩ := inBounds_iff.mp hin
  refine ⟨ib, io, blk, rfl, hblk, hio0, by omega, by omega, ?_, ?_⟩
  · by_cases hz : h - c = 0
    · exact Or.inl hz
    · right
      have hadv := (BufSlice.advance (cfg := zlibPointerConfig) (tags := ([] : TypeEnv))
        hbs (k := c) hc (el := .int .u8) rfl).2
      rcases hadv with ⟨blk', hb', hin', hcon'⟩
      exact ⟨ib, _, blk', rfl, hb', hin', hcon'⟩
  · rcases hrel with ⟨heq, hnx⟩ | ⟨ib', io', hn0, hio0', hioA, hnx⟩
    · right
      refine ⟨ib, io, hnx.symm, hio0, by omega, ?_⟩
      have h1 : ((ctx.availIn0 - (h - c) : Nat) : Int) = c := by omega
      rw [h1]
    · right
      injection hnx with hb_eq hio_eq
      subst hb_eq
      refine ⟨ib, io', hn0, hio0', hioA, ?_⟩
      have hio_t : io.toInt = io'.toInt + ((ctx.availIn0 - h : Nat) : Int) := by
        rw [hio_eq]; exact int64_ofInt_toInt (by omega) (by omega)
      have h2 : io.toInt + c = io'.toInt + ((ctx.availIn0 - (h - c) : Nat) : Int) := by
        rw [hio_t]; omega
      rw [h2]

/-- `have -= copy;` (register only; `IfCore` is rebuilt after `next += copy`). -/
theorem vc_have_sub_copy {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {k : ContPost} {c : Nat}
    (hregs : s.regs = mkIfRegs ctx rv)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ rv.have_) (hx32 : rv.have_ < 2 ^ 32)
    (hk : k.normal { s with regs := mkIfRegs ctx { rv with have_ := rv.have_ - c } }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (.var "have") (.var "copy"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hk
  subst hregs
  have hlu : (mkIfRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_), .int .u32) := rfl
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu, vcDiscardAssignVarCont_some,
    vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hsub := Zlib.Proof.Infback.ib_bv_sub hle hx32
  change k.normal ⟨(mkIfRegs ctx rv).set "have" (.int .u32 (BitVec.ofNat 32 rv.have_ - BitVec.ofNat 32 c))
    (.int .u32), stk, m, os⟩
  rw [hsub]
  exact hk

/-- `next += copy;` after `have -= copy;`. -/
theorem vc_next_add_copy_if {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ rv.have_) (hpos : 0 < c)
    (hk : ∀ nx' s', IfCore ctx { rv with have_ := rv.have_ - c, next := nx' } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { s with regs := mkIfRegs ctx { rv with have_ := rv.have_ - c } }
      (.expr (.assign .addEq (.var "next") (.var "copy"))) := by
  have hc32 : c < 2 ^ 32 := by have := hc.in_buf.1; have := hc.in_lt; omega
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  dsimp only
  let rv1 : IfRegs := { rv with have_ := rv.have_ - c }
  have hlu_nx : (mkIfRegs ctx rv1).lookup "next" = some (rv.next, u8ConstPtrTy) := rfl
  have hlu_cp : (mkIfRegs ctx rv1).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_nx, vcDiscardAssignVarCont_some,
    vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  rw [show ∀ r : IfRegs, (mkIfRegs ctx r).lookup "next" = some (r.next, u8ConstPtrTy) from fun _ => rfl,
    vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  obtain ⟨ib, io, blk, hnx, hblk, h0, hbnd, hib'⟩ := hc.in_buf.hd_advance hle hpos
  rw [hnx]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [vcBinary_ptr_add_u32 (el := .const_ (.int .u8)) rfl rfl rfl hblk h0 hbnd hc32]
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off2 hoff2 => ?_⟩
  subst hoff2
  have key := hk _ _ (hc.with_regs { rv with have_ := rv.have_ - c, next := .ptr ib (Int64.ofInt (io.toInt + c)) }
    hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le
    hib' hc.out_buf) rfl rfl
  rw [hcopy] at key
  exact key

/-- `state->length -= copy;` -/
theorem vc_length_sub_copy_if {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ sf.length.toNat)
    (hk : ∀ s', IfCore ctx rv { sf with length := BitVec.ofNat 32 (sf.length.toNat - c) } sv s' →
      SetFr ctx s s' → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy"))) := by
  have hL : sf.length.toNat < 2 ^ 32 := sf.length.isLt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_len : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" =
      some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_len]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = Int64.ofNat 108 := rfl
  rw [h108]
  obtain ⟨stblk2, hstb2, _⟩ := hc.base.st_meta
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 108) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.length.toNat)) := by
    rw [hc.state_at.rd_length, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  try dsimp only
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hsub := Zlib.Proof.Infback.ib_bv_sub hle hL
  erw [hsub]
  have hsz4 : sizeofTy ctx.prog.tags (.int .u32) = 4 := sizeofTy_int _ _
  have hal4 : alignofTy ctx.prog.tags (.int .u32) = 4 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m) hc.base.st_meta 108 (.int .u32)
    (.int .u32 (BitVec.ofNat 32 (sf.length.toNat - c))) (by rw [hsz4]; decide)
    (by rw [hal4]; decide) (by rw [hal4]) rfl ⟨_, rfl⟩
  rw [hsz4] at hmut8
  change Sem.writeVal m ctx.iw.stBid (Int64.ofNat 108) (.int .u32) _ = some m8 at hwr
  rw [hwr]
  have hsa8 : IfStateAt ctx m8 { sf with length := BitVec.ofNat 32 (sf.length.toNat - c) } :=
    IfStateAt.write1 (sf' := { sf with length := BitVec.ofNat 32 (sf.length.toNat - c) }) (off := 108) (sz := 4)
      hc.state_at hc.base.st_meta hmut8 hrd8
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  exact hk _ (hc.step_st_mut hmut8 hsa8) (SetFr.of_st (fun b hb => hmut8.2.1 b hb))

theorem bv32_ofNat_ne0 {c : Nat} (hc : c < 2 ^ 32) :
    (BitVec.ofNat IntKind.u32.bits c ≠ 0) ↔ c ≠ 0 := by
  constructor
  · intro h hz; apply h; rw [hz]; rfl
  · intro h he; apply h
    have := congrArg BitVec.toNat he
    change (BitVec.ofNat 32 c).toNat = (0 : BitVec 32).toNat at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
    exact this

/-- The `if (copy) { ... }` statement, given the `zmemcpy` (`hG17m`) and `crc32` (`hG17c`)
statements. -/
theorem vc_extra_copy_if {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {sf : IfFields} {sv : IfStkVals}
    (hG17m : ∀ (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (c : Nat), HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 (BitVec.ofNat 32 c) → 0 < c → c ≤ rv1.have_ → c ≤ sf.length.toNat →
      (ctx.head0 ≠ .null → ∃ elen, readNatField? ctx.prog.tags s1.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen) →
      (∀ s' rv', HdrState ctx n rv' sf sv s' → rv'.copy = rv1.copy → rv'.have_ = rv1.have_ →
        rv'.next = rv1.next → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraMemIf)
    (hG17c : ∀ (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (c : Nat), HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 (BitVec.ofNat 32 c) → 0 < c → c ≤ rv1.have_ →
      (∀ s' ck, HdrState ctx n rv1 { sf with check := ck } sv s' → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraCrcIf)
    (rv1 : IfRegs) (s1 : SymState) (h1 : HdrState ctx n rv1 sf sv s1)
    (hcp : rv1.copy = .int .u32 (BitVec.ofNat 32 (min sf.length.toNat rv1.have_)))
    (hel1 : ctx.head0 ≠ .null → ∃ elen, readNatField? ctx.prog.tags s1.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen)
    (k' : ContPost) (hk' : ∀ s', (∃ rv' sf', HdrState ctx n rv' sf' sv s' ∧
      (sf'.length.toNat = 0 ∨ rv'.have_ = 0)) → k'.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraCopyIf := by
  have hc1 := h1.core
  have hx32 : rv1.have_ < 2 ^ 32 := by have := hc1.in_buf.1; have := hc1.in_lt; omega
  have hL : sf.length.toNat < 2 ^ 32 := sf.length.isLt
  have hm32 : min sf.length.toNat rv1.have_ < 2 ^ 32 := by omega
  rcases s1 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv1 := hc1.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc1.stack_eq
  subst hregs0 hstk0
  have hlu_cp : (mkIfRegs ctx rv1).lookup "copy" = some (rv1.copy, .int .u32) := rfl
  rw [extraCopyIf_eq, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, by rw [hcp]; exact Val.noConfusion, ?_⟩
  rw [hcp]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hne => ?_, fun hz => ?_⟩
  · have hpos : 0 < min sf.length.toNat rv1.have_ :=
      Nat.pos_of_ne_zero ((bv32_ofNat_ne0 hm32).mp hne)
    have hle_h : min sf.length.toNat rv1.have_ ≤ rv1.have_ := Nat.min_le_right _ _
    have hle_L : min sf.length.toNat rv1.have_ ≤ sf.length.toNat := Nat.min_le_left _ _
    rw [vcStmtGen_block_cons_mk]
    refine if_seq1 (fun s2 => ∃ rv2, HdrState ctx n rv2 sf sv s2 ∧ rv2.copy = rv1.copy ∧
        rv2.have_ = rv1.have_ ∧ rv2.next = rv1.next) (fun _ => rfl) (fun _ => rfl)
      (hG17m rv1 _ _ _ h1 hcp hpos hle_h hle_L hel1 (fun s' rv' hs e1 e2 e3 => ⟨rv', hs, e1, e2, e3⟩)) ?_
    rintro s2 ⟨rv2, h2, e1, e2, _⟩
    have hcp2 : rv2.copy = .int .u32 (BitVec.ofNat 32 (min sf.length.toNat rv1.have_)) := e1.trans hcp
    have hle_h2 : min sf.length.toNat rv1.have_ ≤ rv2.have_ := by rw [e2]; exact hle_h
    have hx32' : rv2.have_ < 2 ^ 32 := by rw [e2]; exact hx32
    refine if_seq1 (fun s3 => ∃ ck, HdrState ctx n rv2 { sf with check := ck } sv s3) (fun _ => rfl)
      (fun _ => rfl) (hG17c rv2 _ _ _ h2 hcp2 hpos hle_h2 (fun s' ck hs => ⟨ck, hs⟩)) ?_
    rintro s3 ⟨ck, h3⟩
    have hc3 := h3.core
    let c := min sf.length.toNat rv1.have_
    refine if_seq1 (fun s4 => s4 = { s3 with regs := mkIfRegs ctx { rv2 with have_ := rv2.have_ - c } })
      (fun _ => rfl) (fun _ => rfl) (vc_have_sub_copy hc3.regs_eq hcp2 hle_h2 hx32' rfl) ?_
    intro s4 hs4
    rw [hs4]
    refine if_seq1 (fun s5 => ∃ nx', IfCore ctx { rv2 with have_ := rv2.have_ - c, next := nx' }
        { sf with check := ck } sv s5 ∧ s5.mem = s3.mem)
      (fun _ => rfl) (fun _ => rfl)
      (vc_next_add_copy_if hc3 hcp2 hle_h2 hpos (fun nx' s' hc' hm _ => ⟨nx', hc', hm⟩)) ?_
    rintro s5 ⟨nx', hc5, hm5⟩
    rcases s5 with ⟨regs5, stk5, m5, os5⟩
    rw [vcStmtListGen_singleton_mk]
    refine vc_length_sub_copy_if hc5 hcp2 hle_L (fun s6 hc6 hfr6 => ?_)
    have hfr : SetFr ctx s3 s6 := (SetFr.of_mem_eq' hm5).trans hfr6
    have h6 := hdr_step h3 hc6 rfl h3.lo h3.hi (h3.msg.of_fr h3.core.frame hfr) (h3.headOk.of_fr hfr)
      (by unfold ifProg; dsimp only; omega) (by dsimp only; omega) rfl rfl
    have hr6 := hc6.regs_eq; have hs6 := hc6.stack_eq
    rcases s6 with ⟨regs6, stk6, m6, os6⟩
    dsimp only at hr6 hs6
    subst hr6 hs6
    dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx { rv2 with have_ := rv2.have_ - c, next := nx' }, ctx.stkEnv, m6, os6⟩)
      (rLen := (mkIfRegs ctx rv1).length) (sLen := ctx.stkEnv.length) rfl rfl]
    refine hk' _ ⟨_, _, h6, ?_⟩
    dsimp only
    have hlt : sf.length.toNat - c < 2 ^ 32 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  · have hz' : min sf.length.toNat rv1.have_ = 0 :=
      Classical.byContradiction fun hne => hz ((bv32_ofNat_ne0 hm32).mpr hne)
    exact hk' _ ⟨rv1, sf, h1, by omega⟩

/-- `case EXTRA:` with the open parts reduced to the `zmemcpy` and `crc32` statements. -/
theorem vc_extra_case3 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16185) (hK : IfCaseK ctx n k)
    (hlen : hdrFlagX sf → ctx.head0 ≠ .null → ∃ elen,
      readNatField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen)
    (hG17m : hdrFlagX sf → ∀ (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (c : Nat),
      HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 (BitVec.ofNat 32 c) → 0 < c → c ≤ rv1.have_ → c ≤ sf.length.toNat →
      (ctx.head0 ≠ .null → ∃ elen, readNatField? ctx.prog.tags s1.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen) →
      (∀ s' rv', HdrState ctx n rv' sf sv s' → rv'.copy = rv1.copy → rv'.have_ = rv1.have_ →
        rv'.next = rv1.next → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraMemIf)
    (hG17c : hdrFlagX sf → ∀ (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (c : Nat),
      HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 (BitVec.ofNat 32 c) → 0 < c → c ≤ rv1.have_ →
      (∀ s' ck, HdrState ctx n rv1 { sf with check := ck } sv s' → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraCrcIf)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16186 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (extraTail ++ rest) :=
  vc_extra_case2 hrest h hmode hK
    (fun hX rv1 s1 h1 hcp _ _ hm1 k' hk' => vc_extra_copy_if (hG17m hX) (hG17c hX) rv1 s1 h1 hcp
      (by rw [hm1]; exact hlen hX) k' hk')
    hnext

end Zlib.Proof.InflateMain
