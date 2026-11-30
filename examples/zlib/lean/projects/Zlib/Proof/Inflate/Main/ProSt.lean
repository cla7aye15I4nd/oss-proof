import Zlib.Proof.Inflate.Main.ProChk

/-!
# `Zlib.Proof.InflateMainProSt` — statements 16..21 of `inflate()` at the raw register level

16 `state = (struct inflate_state FAR *)strm->state;`, 17 `if (state->mode == TYPE) state->mode =
TYPEDO;`, 18 `LOAD();`, 19 `in = have;`, 20 `out = left;`, 21 `ret = Z_OK;`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

def ifStAssignA : AnnStmt :=
  .expr (CExpr.assign AssignOp.eq (CExpr.var "state")
    (CExpr.cast (CTy.structTy "inflate_state").ptr ((CExpr.var "strm").arrow "state")))

theorem ifStAssignA_erase : ifStAssignA.erase = inflateFnStmts[16]! := rfl

theorem vc_if_state_assign {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {R : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {sb st : BlockId} {soff : Int64}
    (hRs : R.lookup "state" = some (.undef, .ptr (.structTy "inflate_state")))
    (hRm : R.lookup "strm" = some (.ptr sb soff, strmParamTy))
    (hok : StructLayoutOK prog.tags zStreamSchema)
    (hst : readField? prog.tags mem (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0))
    (hblk : ∃ blk, mem.blocks sb = some blk)
    (hk : kp.normal ⟨R.set "state" (.ptr st 0) (.ptr (.structTy "inflate_state")), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨R, stk, mem, os⟩
      ifStAssignA := by
  unfold ifStAssignA
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hRs]
  dsimp only
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hRm, vcVarCont_some]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "state" =
      some (56, .ptr (.structTy "internal_state")) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "state" = some _)
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "state" = some _) hst
  rw [hrd]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  vc_unfold_to_loop
  rw [hRs]
  exact ⟨rfl, Or.inr ⟨st, 0, rfl⟩, fun _ h => h ▸ hk⟩

end Zlib.Proof.InflateMain

namespace Zlib.Proof.InflateMain
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ifr_bind {v : Val} {K : Val → Prop} (h : K v) : vcBindVal v K := by
  cases v <;> first | exact h | (intro x hx; subst hx; exact h)

/-- `put = strm->next_out;` -/
theorem ifr_put {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    (hlu : regs.lookup "strm" = some (.ptr sb soff, strmParamTy))
    (hlp : regs.lookup "put" = some (.undef, .ptr (.int .u8)))
    (hok : StructLayoutOK prog.tags zStreamSchema)
    (hblk : ∃ blk, mem.blocks sb = some blk) {v : Val}
    (hrf : readField? prog.tags mem (.ptr sb soff) "z_stream_s" "next_out" = some v)
    (hv : v = .null ∨ ∃ b o, v = .ptr b o)
    (hk : kp.normal ⟨regs.set "put" v (.ptr (.int .u8)), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "put") ((CExpr.var "strm").arrow "next_out"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlp]
  vc_unfold_to_loop
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _) hrf
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  refine ⟨by simp, ?_⟩
  rw [hlp]
  refine ⟨rfl, ?_⟩
  rcases hv with rfl | ⟨b, o, rfl⟩
  · simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    exact ⟨Or.inl rfl, ifr_bind hk⟩
  · simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    exact ⟨Or.inr ⟨b, o, rfl⟩, ifr_bind hk⟩

/-- `next = strm->next_in;` -/
theorem ifr_next {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    (hlu : regs.lookup "strm" = some (.ptr sb soff, strmParamTy))
    (hlp : regs.lookup "next" = some (.undef, u8ConstPtrTy))
    (hok : StructLayoutOK prog.tags zStreamSchema)
    (hblk : ∃ blk, mem.blocks sb = some blk) {v : Val}
    (hrf : readField? prog.tags mem (.ptr sb soff) "z_stream_s" "next_in" = some v)
    (hv : v = .null ∨ ∃ b o, v = .ptr b o)
    (hk : kp.normal ⟨regs.set "next" v u8ConstPtrTy, stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "next") ((CExpr.var "strm").arrow "next_in"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlp]
  vc_unfold_to_loop
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_in" =
      some (0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _)
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _) hrf
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  refine ⟨by simp, ?_⟩
  rw [hlp]
  refine ⟨rfl, ?_⟩
  rcases hv with rfl | ⟨b, o, rfl⟩
  · simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    exact ⟨Or.inl rfl, ifr_bind hk⟩
  · simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    exact ⟨Or.inr ⟨b, o, rfl⟩, ifr_bind hk⟩

/-- `left = strm->avail_out;` (integer field) -/
theorem ifr_left {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {pb : BlockId} {po : Int64}
    (hlu : regs.lookup "strm" = some (.ptr pb po, strmParamTy))
    (hlp : regs.lookup "left" = some (.undef, .int .u32))
    (hok : StructLayoutOK prog.tags zStreamSchema)
    (hblk : ∃ blk, mem.blocks pb = some blk) {bv : BitVec IntKind.u32.bits}
    (hrf : readField? prog.tags mem (.ptr pb po) "z_stream_s" "avail_out" = some (.int .u32 bv))
    (hk : kp.normal ⟨regs.set "left" (.int .u32 bv) (.int .u32), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "left") ((CExpr.var "strm").arrow "avail_out"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlp]
  vc_unfold_to_loop
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" = some (32, .typedef "uInt" (.int .u32)) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _) hrf
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  refine ⟨by simp, ?_⟩
  rw [hlp]
  refine ⟨rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  exact ⟨⟨_, rfl⟩, ifr_bind hk⟩

/-- `have = strm->avail_in;` (integer field) -/
theorem ifr_have {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {pb : BlockId} {po : Int64}
    (hlu : regs.lookup "strm" = some (.ptr pb po, strmParamTy))
    (hlp : regs.lookup "have" = some (.undef, .int .u32))
    (hok : StructLayoutOK prog.tags zStreamSchema)
    (hblk : ∃ blk, mem.blocks pb = some blk) {bv : BitVec IntKind.u32.bits}
    (hrf : readField? prog.tags mem (.ptr pb po) "z_stream_s" "avail_in" = some (.int .u32 bv))
    (hk : kp.normal ⟨regs.set "have" (.int .u32 bv) (.int .u32), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "have") ((CExpr.var "strm").arrow "avail_in"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlp]
  vc_unfold_to_loop
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" = some (8, .typedef "uInt" (.int .u32)) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _) hrf
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  refine ⟨by simp, ?_⟩
  rw [hlp]
  refine ⟨rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  exact ⟨⟨_, rfl⟩, ifr_bind hk⟩

/-- `hold = state->hold;` (integer field) -/
theorem ifr_hold {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {pb : BlockId} {po : Int64}
    (hlu : regs.lookup "state" = some (.ptr pb po, infStatePtrTy))
    (hlp : regs.lookup "hold" = some (.undef, .int .u64))
    (hok : StructLayoutOK prog.tags inflateStateSchema)
    (hblk : ∃ blk, mem.blocks pb = some blk) {bv : BitVec IntKind.u64.bits}
    (hrf : readField? prog.tags mem (.ptr pb po) "inflate_state" "hold" = some (.int .u64 bv))
    (hk : kp.normal ⟨regs.set "hold" (.int .u64 bv) (.int .u64), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "hold") ((CExpr.var "state").arrow "hold"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlp]
  vc_unfold_to_loop
  have hfl : fieldLayout? prog.tags (.structTy "inflate_state") "hold" = some (96, .int .u64) :=
    hok.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _)
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _) hrf
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  refine ⟨by simp, ?_⟩
  rw [hlp]
  refine ⟨rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u64_id]
  exact ⟨⟨_, rfl⟩, ifr_bind hk⟩

/-- `bits = state->bits;` (integer field) -/
theorem ifr_bits {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {pb : BlockId} {po : Int64}
    (hlu : regs.lookup "state" = some (.ptr pb po, infStatePtrTy))
    (hlp : regs.lookup "bits" = some (.undef, .int .u32))
    (hok : StructLayoutOK prog.tags inflateStateSchema)
    (hblk : ∃ blk, mem.blocks pb = some blk) {bv : BitVec IntKind.u32.bits}
    (hrf : readField? prog.tags mem (.ptr pb po) "inflate_state" "bits" = some (.int .u32 bv))
    (hk : kp.normal ⟨regs.set "bits" (.int .u32 bv) (.int .u32), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "bits") ((CExpr.var "state").arrow "bits"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlp]
  vc_unfold_to_loop
  have hfl : fieldLayout? prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) :=
    hok.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _) hrf
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  refine ⟨by simp, ?_⟩
  rw [hlp]
  refine ⟨rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  exact ⟨⟨_, rfl⟩, ifr_bind hk⟩

end Zlib.Proof.InflateMain
