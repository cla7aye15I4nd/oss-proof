import Zlib.Proof.Infback.Modes.Len.Len29

/-!
# `Zlib.Proof.InfbackModesLen30` — the register loads of `LOAD()`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_vcCast_u64_id {m : Mem} (bv : BitVec IntKind.u64.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u64) (.int .u64 bv) K = K (.int .u64 bv) (.int .u64) := by
  have hb : BitVec.ofInt IntKind.u64.bits (bv.toNat : Int) = bv := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change K (.int .u64 (BitVec.ofInt IntKind.u64.bits (bv.toNat : Int))) (.int .u64) = _
  rw [hb]

theorem vc_load_put {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState} {k : ContPost} {blkB : Block} {ob : BlockId} {oo : Int64}
    (hblk : m.blocks ctx.sb = some blkB)
    (hrd : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 24) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some (.ptr ob oo))
    (hk : k.normal { regs := mkIbRegs ctx { rv with put := .ptr ob oo }, stack := stk, mem := m, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var "put") (.arrow (.var "strm") "next_out"))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_x : (mkIbRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  rw [hlu_x, vcDiscardAssignVarCont_some, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_p : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_p, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" = some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) := (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
    (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd' : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + (24 : Nat)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some (.ptr ob oo) := hrd
  rw [hrd']
  refine ⟨rfl, ⟨blkB, hblk⟩, (fun _ hp => by cases hp), ?_⟩
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_x, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨rfl, Or.inr ⟨_, _, rfl⟩, fun off1 hoff1 => ?_⟩
  subst off1
  have hset : (mkIbRegs ctx rv).set "put" (.ptr ob oo) (.ptr (.int .u8)) = mkIbRegs ctx { rv with put := .ptr ob oo } := rfl
  rw [hset]
  exact hk

theorem vc_load_left {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState} {k : ContPost} {blkB : Block} {n : Nat}
    (hblk : m.blocks ctx.sb = some blkB)
    (hrd : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 32) (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 n)))
    (hk : k.normal { regs := mkIbRegs ctx { rv with left := n }, stack := stk, mem := m, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var "left") (.arrow (.var "strm") "avail_out"))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_x : (mkIbRegs ctx rv).lookup "left" = some ((.int .u32 (BitVec.ofNat 32 rv.left)), .int .u32) := rfl
  rw [hlu_x, vcDiscardAssignVarCont_some, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_p : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_p, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" = some (32, .typedef "uInt" (.int .u32)) := (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
    (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd' : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + (32 : Nat)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 n)) := hrd
  rw [hrd']
  refine ⟨rfl, ⟨blkB, hblk⟩, (fun _ hp => by cases hp), ?_⟩
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_x, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIbRegs ctx rv).set "left" (.int .u32 (BitVec.ofNat 32 n)) (.int .u32) = mkIbRegs ctx { rv with left := n } := rfl
  rw [hset]
  exact hk

theorem vc_load_have {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState} {k : ContPost} {blkB : Block} {n : Nat}
    (hblk : m.blocks ctx.sb = some blkB)
    (hrd : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 8) (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 n)))
    (hk : k.normal { regs := mkIbRegs ctx { rv with have_ := n }, stack := stk, mem := m, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var "have") (.arrow (.var "strm") "avail_in"))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_x : (mkIbRegs ctx rv).lookup "have" = some ((.int .u32 (BitVec.ofNat 32 rv.have_)), .int .u32) := rfl
  rw [hlu_x, vcDiscardAssignVarCont_some, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_p : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_p, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" = some (8, .typedef "uInt" (.int .u32)) := (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
    (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd' : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + (8 : Nat)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 n)) := hrd
  rw [hrd']
  refine ⟨rfl, ⟨blkB, hblk⟩, (fun _ hp => by cases hp), ?_⟩
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_x, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIbRegs ctx rv).set "have" (.int .u32 (BitVec.ofNat 32 n)) (.int .u32) = mkIbRegs ctx { rv with have_ := n } := rfl
  rw [hset]
  exact hk

theorem vc_load_hold {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState} {k : ContPost} {blkB : Block} {n : Nat}
    (hblk : m.blocks ctx.ibw.stBid = some blkB)
    (hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 96 (.int .u64) = some (.int .u64 (BitVec.ofNat 64 n)))
    (hk : k.normal { regs := mkIbRegs ctx { rv with hold := n }, stack := stk, mem := m, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var "hold") (.arrow (.var "state") "hold"))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_x : (mkIbRegs ctx rv).lookup "hold" = some ((.int .u64 (BitVec.ofNat 64 rv.hold)), .int .u64) := rfl
  rw [hlu_x, vcDiscardAssignVarCont_some, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_p : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_p, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "hold" = some (96, .int .u64) := (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
    (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hoff : Int64.ofInt ((0 : Int64).toInt + (96 : Nat)) = 96 := rfl
  rw [hoff, hrd]
  refine ⟨rfl, ⟨blkB, hblk⟩, (fun _ hp => by cases hp), ?_⟩
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_x, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [ib_vcCast_u64_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIbRegs ctx rv).set "hold" (.int .u64 (BitVec.ofNat 64 n)) (.int .u64) = mkIbRegs ctx { rv with hold := n } := rfl
  rw [hset]
  exact hk

theorem vc_load_bits {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState} {k : ContPost} {blkB : Block} {n : Nat}
    (hblk : m.blocks ctx.ibw.stBid = some blkB)
    (hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 104 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)))
    (hk : k.normal { regs := mkIbRegs ctx { rv with bits := n }, stack := stk, mem := m, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var "bits") (.arrow (.var "state") "bits"))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_x : (mkIbRegs ctx rv).lookup "bits" = some ((.int .u32 (BitVec.ofNat 32 rv.bits)), .int .u32) := rfl
  rw [hlu_x, vcDiscardAssignVarCont_some, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_p : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_p, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) := (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
    (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hoff : Int64.ofInt ((0 : Int64).toInt + (104 : Nat)) = 104 := rfl
  rw [hoff, hrd]
  refine ⟨rfl, ⟨blkB, hblk⟩, (fun _ hp => by cases hp), ?_⟩
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_x, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIbRegs ctx rv).set "bits" (.int .u32 (BitVec.ofNat 32 n)) (.int .u32) = mkIbRegs ctx { rv with bits := n } := rfl
  rw [hset]
  exact hk

end Zlib.Proof.Infback
