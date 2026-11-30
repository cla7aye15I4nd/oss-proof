import Zlib.Proof.Inflate.Main.ProSt
import Zlib.Proof.Inflate.Main.CtxState
import Zlib.Proof.Inflate.Main.Pro2

/-!
# `Zlib.Proof.InflateMainProSt2` — statement 17 (`if (state->mode == TYPE) state->mode = TYPEDO;`)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifs2_br_one {Kt Kf : Prop} (h : Kt) : vcBranch (.int .i32 1) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => h, fun hn => absurd (by decide) hn⟩

private theorem ifs2_br_zero {Kt Kf : Prop} (h : Kf) : vcBranch (.int .i32 0) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun hn => absurd rfl hn, fun _ => h⟩

theorem ifs2_eqK {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {bv : BitVec 32} {c : Nat}
    (hc : c < 2 ^ 31) {K : Val → CTy → Prop}
    (h1 : bv.toNat = c → K (.int .i32 1) (.int .i32))
    (h0 : bv.toNat ≠ c → K (.int .i32 0) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u32 bv) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))) (.int .i32) K := by
  show (vcIntBinOp .eq .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))).1 ∧
    K (vcIntBinOp .eq .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))).2.1
      (vcIntBinOp .eq .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))).2.2
  refine ⟨trivial, ?_⟩
  have e1 : (vcIntBinOp .eq .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))).2.1 =
      .int .i32 (if Sem.cmpOrd .eq ((BitVec.ofInt IntKind.u32.bits (bv.toNat : Int)).toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits ((BitVec.ofInt IntKind.i32.bits (c : Int)).toInt)).toNat : Int)
        then 1 else 0) := rfl
  have e2 : (vcIntBinOp .eq .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))).2.2 = .int .i32 := rfl
  rw [e1, e2]
  have hb1 : (BitVec.ofInt IntKind.u32.bits (bv.toNat : Int)).toNat = bv.toNat := by
    change (BitVec.ofInt 32 (bv.toNat : Int)).toNat = bv.toNat
    rw [BitVec.toNat_ofInt]; have := bv.isLt; omega
  have hb2 : (BitVec.ofInt IntKind.u32.bits ((BitVec.ofInt IntKind.i32.bits (c : Int)).toInt)).toNat = c := by
    change (BitVec.ofInt 32 ((BitVec.ofInt 32 (c : Int)).toInt)).toNat = c
    rw [BitVec.ofInt_toInt, BitVec.toNat_ofInt]; omega
  rw [hb1, hb2]
  by_cases hz : bv.toNat = c
  · have hc' : Sem.cmpOrd .eq (bv.toNat : Int) (c : Int) = true := by
      simp only [Sem.cmpOrd, beq_iff_eq, decide_eq_true_eq]; exact_mod_cast hz
    rw [hc']; exact h1 hz
  · have hc' : Sem.cmpOrd .eq (bv.toNat : Int) (c : Int) = false := by
      simp only [Sem.cmpOrd, beq_iff_eq, decide_eq_false_iff_not]; exact_mod_cast hz
    rw [hc']; exact h0 hz

def ifPro17Ann : AnnStmt :=
  .ifStmt (.binary .eq (.arrow (.var "state") "mode") (.var "TYPE"))
    (.expr (.assign .eq (.arrow (.var "state") "mode") (.var "TYPEDO"))) none

theorem ifPro17Ann_erase : ifPro17Ann.erase = inflateFnStmts[17]! := rfl

theorem vc_if_typedo {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {R : RegEnv} {stk : Env} {m : Mem} {os : OSState} {k : ContPost} {bvm : BitVec 32}
    (hlu_st : R.lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy))
    (hlr : R.lookup "TYPE" = none) (hls : stk.lookup "TYPE" = none)
    (hlr2 : R.lookup "TYPEDO" = none) (hls2 : stk.lookup "TYPEDO" = none)
    (hmeta : StBlockMeta m ctx.iw.stBid)
    (hrd : readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some (.int .u32 bvm))
    (hk_no : bvm.toNat ≠ 16191 → k.normal ⟨R, stk, m, os⟩)
    (hk_yes : bvm.toNat = 16191 → ∀ m3, MemMutRange m m3 ctx.iw.stBid 8 (8 + 4) →
      readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16192 →
      k.normal ⟨R, stk, m3, os⟩) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k ⟨R, stk, m, os⟩
      ifPro17Ann := by
  have hok := inflateStateLayoutOK_of_init ctx.h
  have hbT : ctx.baseEnv.lookup "TYPE" = none :=
    ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have hbT2 : ctx.baseEnv.lookup "TYPEDO" = none :=
    ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have heT : Sem.enumConst? ctx.prog.tags "TYPE" = some ((16191 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE
  have heT2 : Sem.enumConst? ctx.prog.tags "TYPEDO" = some ((16192 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_TYPEDO
  unfold ifPro17Ann
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema (x := "state") (stTag := "inflate_state") (fld := "mode")
    (sty := .structTy "inflate_state") (schema := inflateStateSchema) (pty := infStatePtrTy) (mv := [])
    (s := ⟨R, stk, m, os⟩) hok hlu_st (hrf := hrd) (hk := ?_)
  rw [vcExprR_var_mk, hlr, vcVarCont_none]
  simp only [hls, hbT, heT]
  try dsimp only [CTy.decay, CTy.unqual, Sem.ofIntCast]
  refine ifs2_eqK (by decide) (fun h1 => ifs2_br_one ?_) (fun h0 => ifs2_br_zero (hk_no h0))
  exact vc_set_mode_raw (s := ⟨R, stk, m, os⟩) hlu_st hlr2 hls2 hbT2 heT2 (by decide) hmeta
    (fun m3 hmut hrd3 => hk_yes h1 m3 hmut hrd3)

/-- `dst = src;` for two `unsigned` registers. -/
theorem ifr_copy {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {dst src : String}
    {old : Val} {bv : BitVec IntKind.u32.bits}
    (hld : regs.lookup dst = some (old, .int .u32))
    (hls : regs.lookup src = some (.int .u32 bv, .int .u32))
    (hk : kp.normal ⟨regs.set dst (.int .u32 bv) (.int .u32), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var dst) (CExpr.var src))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hld]
  vc_unfold_to_loop
  rw [hls, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  refine ⟨by simp, ?_⟩
  rw [hld]
  refine ⟨rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  exact ⟨⟨_, rfl⟩, ifr_bind hk⟩

/-- Registers after statement 16. -/
def ifR16 (ctx : IfCtx) : RegEnv :=
  (ifDeclRegs ++ ifEntryRegs ctx.strm ctx.flush).set "state" (.ptr ctx.iw.stBid 0) (.ptr (.structTy "inflate_state"))

/-- Registers after `LOAD()` (statement 18). -/
def ifR18 (ctx : IfCtx) (vput : Val) (nl : Nat) (vnext : Val) (nh nho nbi : Nat) : RegEnv :=
  ((((((ifR16 ctx).set "put" vput (.ptr (.int .u8))).set "left" (.int .u32 (BitVec.ofNat 32 nl)) (.int .u32)).set
    "next" vnext u8ConstPtrTy).set "have" (.int .u32 (BitVec.ofNat 32 nh)) (.int .u32)).set
    "hold" (.int .u64 (BitVec.ofNat 64 nho)) (.int .u64)).set "bits" (.int .u32 (BitVec.ofNat 32 nbi)) (.int .u32)

/-- `LOAD()` from the raw registers after statement 16. -/
theorem vc_load_pro {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {stk : Env} {m : Mem} {os : OSState} {k : ContPost}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    {vput vnext : Val} {nl nh nho nbi : Nat}
    (hsb : ∃ blk, m.blocks ctx.sb = some blk)
    (hst : ∃ blk, m.blocks ctx.iw.stBid = some blk)
    (hno : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((24 : Nat) : Int)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some vput)
    (hao : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((32 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 nl)))
    (hni : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((0 : Nat) : Int)))
      (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some vnext)
    (hai : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((8 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 nh)))
    (hho : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 96) (.int .u64) =
      some (.int .u64 (BitVec.ofNat 64 nho)))
    (hbi : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 nbi)))
    (hvput : vput = .null ∨ ∃ b o, vput = .ptr b o)
    (hvnext : vnext = .null ∨ ∃ b o, vnext = .ptr b o)
    (hk : k.normal ⟨ifR18 ctx vput nl vnext nh nho nbi, stk, m, os⟩) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := ifR16 ctx, stack := stk, mem := m, os := os }
      (.doWhileLoop
        (.block [
          .expr (.assign .eq (.var "put") (.arrow (.var "strm") "next_out")),
          .expr (.assign .eq (.var "left") (.arrow (.var "strm") "avail_out")),
          .expr (.assign .eq (.var "next") (.arrow (.var "strm") "next_in")),
          .expr (.assign .eq (.var "have") (.arrow (.var "strm") "avail_in")),
          .expr (.assign .eq (.var "hold") (.arrow (.var "state") "hold")),
          .expr (.assign .eq (.var "bits") (.arrow (.var "state") "bits")) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  have hzs := zStreamLayoutOK_of_init ctx.h
  have hfl_no : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  have hfl_ao : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" =
      some (32, .typedef "uInt" (.int .u32)) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  have hfl_ni : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_in" =
      some (0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _)
  have hfl_ai : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
      some (8, .typedef "uInt" (.int .u32)) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
  have his := inflateStateLayoutOK_of_init ctx.h
  have hfl_ho : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "hold" = some (96, .int .u64) :=
    his.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _)
  have hfl_bi : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) :=
    his.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)
  have hho' : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((96 : Nat) : Int)))
      (.int .u64) = some (.int .u64 (BitVec.ofNat 64 nho)) := hho
  have hbi' : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((104 : Nat) : Int)))
      (.int .u32) = some (.int .u32 (BitVec.ofNat 32 nbi)) := hbi
  have hvtp : ∀ v : Val, (v = .null ∨ ∃ b o, v = .ptr b o) → ValScalarTyped (.ptr (.int .u8)) v := by
    intro v hv; rcases hv with rfl | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  have hvtc : ∀ v : Val, (v = .null ∨ ∃ b o, v = .ptr b o) → ValScalarTyped u8ConstPtrTy v := by
    intro v hv; rcases hv with rfl | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  refine Zlib.Proof.Infback.vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_no (by intro a n h; cases h) rfl hsb hno
    (fun m K => vcCast_ptrTy_id m _ vput hvput K) (hvtp _ hvput) rfl ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_ao (by intro a n h; cases h) rfl hsb hao
    (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_ni (by intro a n h; cases h) rfl hsb hni
    (fun m K => vcCast_ptrTy_id m _ vnext hvnext K) (hvtc _ hvnext) rfl ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_ai (by intro a n h; cases h) rfl hsb hai
    (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_ho (by intro a n h; cases h) rfl hst hho'
    (fun m K => Zlib.Proof.Infback.vcCast_u64_id _) ⟨_, rfl⟩ rfl ?_
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_bi (by intro a n h; cases h) rfl hst hbi'
    (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl ?_
  exact ⟨rfl, rfl, hk⟩

end Zlib.Proof.InflateMain
