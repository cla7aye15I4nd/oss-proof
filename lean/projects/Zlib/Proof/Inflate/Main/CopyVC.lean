import Zlib.Proof.Inflate.Main.CopyBuf
import Zlib.Proof.Inflate.Main.Specs

/-!
# `Zlib.Proof.InflateMainCopyVC` — statement VCs of the COPY block

`vc_if_copy_min` (`if (copy > x) copy = x;`), `vc_if_copy_zero` (`if (copy == 0) goto inf_leave;`),
`vc_if_memcpy` (`memcpy(put, next, copy);` against libc `memcpy` in `IfCtx.contracts`),
`vc_if_reg_sub_copy` (`have -= copy;` / `left -= copy;`), `vc_if_ptr_add_copy`
(`next += copy;` / `put += copy;`), `vc_if_length_sub_copy` (`state->length -= copy;`).
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy u8ConstPtrTy contractsFor contractsFor_lookup)

set_option maxRecDepth 200000

theorem if_set_copy (ctx : IfCtx) (rv : IfRegs) (v : Val) :
    (mkIfRegs ctx rv).set "copy" v (.int .u32) = mkIfRegs ctx { rv with copy := v } := rfl

theorem IfCore.set_copy {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) (bv : BitVec 32) :
    IfCore ctx { rv with copy := .int .u32 bv } sf sv { s with regs := mkIfRegs ctx { rv with copy := .int .u32 bv } } :=
  hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩) hc.bits_le hc.hold_lt hc.in_eq
    hc.left_le hc.out_le hc.in_buf hc.out_buf

/-- `if (copy > x) copy = x;` for a `u32` register `x` (`have` or `left`). -/
theorem vc_if_copy_min {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {x : String} {xv c : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32)
    (hlu : (mkIfRegs ctx rv).lookup x = some (.int .u32 (BitVec.ofNat IntKind.u32.bits xv), .int .u32))
    (hx32 : xv < 2 ^ 32)
    (hk : ∀ s',
      IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (min c xv)) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .gt (.var "copy") (.var x)) (.expr (.assign .eq (.var "copy") (.var x))) none) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some]
  rw [hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [Zlib.Proof.Infback.vcBinary_gt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits c).toNat = c := by
    change (BitVec.ofNat 32 c).toNat = c; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  have e2 : (BitVec.ofNat IntKind.u32.bits xv).toNat = xv := by
    change (BitVec.ofNat 32 xv).toNat = xv; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hlt : xv < c := by
      refine Classical.byContradiction fun hcon => ?_
      have hng : ¬ ((c : Int) > (xv : Int)) := by omega
      apply hgt; simp [Sem.cmpOrd, hng]
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_cp, vcDiscardAssignVarCont_some,
      vcExprR_var_mk, hlu, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    refine ⟨by simp, rfl, ?_⟩
    rw [hlu_cp, vcDiscardAssignStepCont_some]
    dsimp only [Sem.assignOpToBin?, CTy.decay]
    erw [Zlib.Proof.Infback.vcCast_u32_id]
    refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
    subst hbv1
    have hmin : min c xv = xv := by omega
    have hset : (mkIfRegs ctx rv).set "copy" (.int .u32 (BitVec.ofNat IntKind.u32.bits xv)) (.int .u32) =
        mkIfRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (min c xv)) } := by
      rw [hmin]; rfl
    rw [hset]
    exact hk _ (hc.set_copy _) rfl rfl
  · have hle' : c ≤ xv := by
      refine Classical.byContradiction fun hcon => ?_
      have hg : ((c : Int) > (xv : Int)) := by omega
      apply hle; simp [Sem.cmpOrd, hg, IntKind.bits]
    have hmin : min c xv = c := by omega
    have hrv : ({ rv with copy := .int .u32 (BitVec.ofNat 32 (min c xv)) } : IfRegs) = rv := by
      rw [hmin, ← hcopy]
    exact hk _ (by rw [hrv]; exact hc) rfl rfl

/-- `if (copy == 0) goto inf_leave;` -/
theorem vc_if_copy_zero {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {k : ContPost} {c : Nat}
    {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hregs : s.regs = mkIfRegs ctx rv)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32)
    (hz : c = 0 → k.onGoto "inf_leave" s) (hnz : c ≠ 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .eq (.var "copy") (.lit 0 .i32 sfx lb raw)) (.gotoStmt "inf_leave") none) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs
  subst hregs
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_u32_i32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits c).toNat = c := by
    change (BitVec.ofNat 32 c).toNat = c; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  have e0 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  erw [e1, e0]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun h => ?_, fun h => hnz ?_⟩
  · have hc0 : c = 0 := by
      refine Classical.byContradiction fun hne => ?_
      apply h; simp [Sem.cmpOrd]; omega
    rw [vcStmtGen_gotoStmt_mk]; exact hz hc0
  · intro hc0; apply h; simp [Sem.cmpOrd, hc0, IntKind.bits]


/-- `memcpy(put, next, copy);` -/
theorem vc_if_memcpy {ctx : IfCtx} {strict : Bool}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {c : Nat}
    {ob : BlockId} {po : Int64} {ib : BlockId} {io : Int64}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hc : IfCore ctx rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hpos : 0 < c)
    (hle_h : c ≤ rv.have_) (hle_l : c ≤ rv.left)
    (hput : rv.put = .ptr ob po) (hnext : rv.next = .ptr ib io)
    (hk : ∀ s', IfCore ctx rv sf sv s' → s'.os = s.os → s'.regs = s.regs → s'.stack = s.stack →
      MemMutRange s.mem s'.mem ob po.toInt.toNat (po.toInt.toNat + c) →
      Readable s'.mem (.ptr ob po) c → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k s
      (.expr (.call (.var "memcpy") [.var "put", .var "next", .var "copy"])) := by
  have hc32 : c < 2 ^ 32 := Nat.lt_of_le_of_lt hle_h (hc.in_buf.have_lt hc.in_lt)
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hos0 : os = ctx.osIn := hc.frame.os_eq
  obtain ⟨ob', oo, po', oblk, hno, hput', hob, hoperm, hoo0, hoosz, hpo, hpo0, hpob⟩ :=
    hc.out_buf.put_bounds (by omega)
  rw [hput] at hput'; injection hput' with e1 e2; subst e1 e2
  obtain ⟨ib', io', iblk, hnx', hib, hio0, hiosz, hrdi⟩ := hc.in_buf.next_bounds (by omega)
  rw [hnext] at hnx'; injection hnx' with e1 e2; subst e1 e2
  have hApos : 0 < ctx.availOut0 := by have := hc.out_buf.1; omega
  have hIpos : 0 < ctx.availIn0 := by have := hc.in_buf.1; omega
  have hsep_io : SeparatedSlices (.ptr ib io) rv.have_ (.ptr ob po) c := by
    have hrel0 : ∃ io0, ctx.nextIn0 = .ptr ib io0 ∧
        io0.toInt ≤ io.toInt ∧ io.toInt + rv.have_ ≤ io0.toInt + ctx.availIn0 := by
      rcases hc.in_buf.2.2 with ⟨hh, hn⟩ | ⟨ib0, io0, hn0, hio0', _, hn⟩
      · exact ⟨io, by rw [← hn, hnext], Int.le_refl _, by omega⟩
      · rw [hnext] at hn; injection hn with e1 e2; subst e1
        obtain ⟨⟨_, _, iblk0, hp0, _, hin_i0, _⟩, _⟩ := ctx.hin_buf.resolve_left (by omega)
        rw [hn0] at hp0; injection hp0 with e1 e3; subst e1 e3
        have hsz0 := (inBounds_iff.mp hin_i0).2
        have hlt0 := iblk0.sizeLt; rw [ptrDiffLimit_val] at hlt0
        have hle_i := hc.in_buf.1
        have hti : io.toInt = io0.toInt + ((ctx.availIn0 - rv.have_ : Nat) : Int) := by
          rw [e2]; exact int64_ofInt_toInt (by omega) (by omega)
        exact ⟨io0, hn0, by omega, by omega⟩
    obtain ⟨io0, hn0, hlo_i, hhi_i⟩ := hrel0
    have hle_o := hc.out_buf.1
    have h0 := ctx.hio_disj; rw [hn0, hno] at h0
    exact separatedSlices_subranges' h0 hlo_i hhi_i (by omega) (by omega)
  have hwr : Writable m (.ptr ob po) c :=
    ⟨ob, po, oblk, rfl, hob, hoperm, inBounds_iff.mpr ⟨hpo0, by omega⟩⟩
  obtain ⟨bytes, bblk, hbb, _, hin_b, hrdb, hlen_b, hconcr, hpre⟩ :=
    memcpy_pre_of_readable_writable_sep (os := os) (n := BitVec.ofNat 64 c) (by rw [← hnext]; exact hrdi) hle_h hwr hsep_io
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [hob] at hbb; cases hbb
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  have hproto : ctx.prog.fnProtos "memcpy" =
      some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .int .u64], false) :=
    (congrFun ctx.h.base.prog_fnProtos_eq "memcpy").trans prog0_fnProtos_memcpy
  refine if_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  have hext_mc : ∀ args m os out, zlibExt ctx.userExt "memcpy" args m os out ↔
      Libc.ExtStep "memcpy" args m os out := by
    intro args m os out
    dsimp [zlibExt]
    have h2 : isStdLibcSym "memcpy" = true := by decide
    simp [h2]
  have hsp : ctx.specs "memcpy" = some (memcpySpec (cfg := zlibPointerConfig)
      ctx.h.prog_fns_memcpy hext_mc).toSafeSpec := by
    rw [ctx.specs_libc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      zlibLibcSafeSpecEnv_ne_LSEEK _ _ (by decide)]
    rfl
  obtain ⟨cm, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    contractsFor_lookup (strict := strict) hsp
  have hc_lu' : ctx.contracts strict "memcpy" = some cm := hc_lu
  dsimp only [CTy.unqual]
  rw [hc_lu']
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys]; rfl, hc_var.symm, ?_⟩
  have hlu_put : (mkIfRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  have hlu_nx : (mkIfRegs ctx rv).lookup "next" = some (rv.next, u8ConstPtrTy) := rfl
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_put, vcVarCont_some, hput]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_nx, vcVarCont_some, hnext]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hc_ptys, hc_var]
  dsimp only [memcpySpec, CallSpec.of_ext]
  erw [Zlib.Proof.Infback.ib_coerce_memcpy hc32]
  try dsimp only
  refine ⟨hc_pre m os _ (fun hs => by rw [hos0]; exact hbud hs) hpre, fun rv' m' os' hpo => ?_⟩
  rw [hc_post] at hpo
  obtain ⟨bd, bs', od, os_, n, hargs, _, hos, hnext', hother, hwr'⟩ := hpo
  injection hargs with h1 h2
  injection h2 with h2 h3
  injection h3 with h3 _
  injection h1 with hb1 ho1
  injection h2 with hb2 ho2
  injection h3 with _ hn3
  subst hb1 ho1 hb2 ho2 hn3 hos
  have hn64 : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hn64] at hwr' hrdb
  obtain ⟨oblk', hob', hwa⟩ := hwr' oblk _ hob hrdb
  obtain ⟨hmut, hrd', _⟩ := memcpy_post_facts hlen_b hconcr hob hin_b hnext' hother hob' hwa
  have hlA := hc.out_buf.1
  have hpoN : po.toInt.toNat = oo.toInt.toNat + (ctx.availOut0 - rv.left) := by omega
  have hc' := IfCore.step_out_mut hc hmut hno hApos (by rw [hpoN]; exact Nat.le_refl _) (by rw [hpoN]; omega)
    (by rw [hob]; rfl) (fun _ => BytesConcAt.of_readable hrd')
  exact hk _ hc' rfl rfl rfl hmut hrd'

/-- `x -= copy;` for a `u32` register `x` (`have` or `left`). -/
theorem vc_if_reg_sub_copy {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv rv' : IfRegs} {s : SymState} {k : ContPost} {x : String} {xv c : Nat}
    (hregs : s.regs = mkIfRegs ctx rv)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ xv) (hx32 : xv < 2 ^ 32)
    (hlu : (mkIfRegs ctx rv).lookup x = some (.int .u32 (BitVec.ofNat IntKind.u32.bits xv), .int .u32))
    (hset : (mkIfRegs ctx rv).set x (.int .u32 (BitVec.ofNat 32 (xv - c))) (.int .u32) =
      mkIfRegs ctx rv')
    (hk : k.normal { s with regs := mkIfRegs ctx rv' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (.var x) (.var "copy"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hk
  subst hregs
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu, vcDiscardAssignVarCont_some]
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hsub := Zlib.Proof.Infback.ib_bv_sub hle hx32
  change k.normal ⟨(mkIfRegs ctx rv).set x (.int .u32 (BitVec.ofNat 32 xv - BitVec.ofNat 32 c))
    (.int .u32), stk, m, os⟩
  rw [hsub, hset]
  exact hk

/-- `x += copy;` for a byte-pointer register `x` (`next` or `put`). -/
theorem vc_if_ptr_add_copy {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv rv' : IfRegs} {s : SymState} {k : ContPost} {x : String} {c : Nat} {b : BlockId}
    {off : Int64} {blk : Block} {ty el : CTy}
    (hregs : s.regs = mkIfRegs ctx rv)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32)
    (hlu : (mkIfRegs ctx rv).lookup x = some (.ptr b off, ty))
    (hty : ty = .ptr el) (hel : el.unqual = .int .u8)
    (hb : s.mem.blocks b = some blk) (h0 : 0 ≤ off.toInt)
    (hkb : off.toInt.toNat + c ≤ blk.size)
    (hset : (mkIfRegs ctx rv).set x (.ptr b (Int64.ofInt (off.toInt + c))) ty = mkIfRegs ctx rv')
    (hk : k.normal { s with regs := mkIfRegs ctx rv' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.var x) (.var "copy"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hb hk
  subst hregs hty
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu, vcDiscardAssignVarCont_some]
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [vcBinary_ptr_add_u32 (el := el) rfl hel rfl hb h0 hkb hc32]
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off2 hoff2 => ?_⟩
  subst hoff2
  rw [hset]
  exact hk


/-- `state->length -= copy;` -/
theorem vc_if_length_sub_copy {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hk : ∀ s', IfCore ctx rv { sf with length := sf.length - BitVec.ofNat 32 c } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv → s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.iw.stBid 108 (108 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((108 : Nat) : Int)) = Int64.ofNat 108 := rfl
  rw [h0]
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 108) (.int .u32) =
      some (.int .u32 sf.length) :=
    hc.state_at (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable])
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  try dsimp only
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m2, hwr, hrd2, hmut⟩ := writeVal_st_scalar (m := m) hmeta 108 (.int .u32)
    (.int .u32 (sf.length - BitVec.ofNat 32 c))
    (by rw [sizeofTy_int]; decide) (by rw [alignofTy_int]; decide) (by rw [alignofTy_int]; decide)
    rfl ⟨_, rfl⟩
  rw [sizeofTy_int] at hmut
  have hsa := IfStateAt.write1 (sf' := { sf with length := sf.length - BitVec.ofNat 32 c })
    (off := 108) (sz := 4) hc.state_at hmeta hmut hrd2
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc2 := hc.step_st_mut hmut hsa
  erw [hwr]
  exact hk _ hc2 rfl rfl rfl hmut

end Zlib.Proof.InflateMain
