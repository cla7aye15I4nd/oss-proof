import Zlib.Proof.Infback.Main.Main15

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

section
variable {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState}

theorem p15 {sb : BlockId} {soff : Int64} (hlu : regs.lookup "strm" = some (.ptr sb soff, strmParamTy))
    (hok : StructLayoutOK prog.tags zStreamSchema) (hblk : ∃ blk, mem.blocks sb = some blk)
    (hwr : Sem.writeVal mem sb (Int64.ofInt (soff.toInt + ((48 : Nat) : Int))) (.ptr (.const_ (.int .i8))) .null = some m1)
    (hk : kp.normal ⟨regs, stk, m1, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq ((CExpr.var "strm").arrow "msg") (CExpr.lit 0))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlu, vcVarCont_some]
  vc_unfold_to_loop
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "msg" = some _)
  rw [hfl]
  simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  vc_unfold_to_loop
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨hblk, (fun _ hp => by cases hp), ?_⟩
  simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨Or.inl rfl, ?_⟩
  have h48 : Int64.ofInt (soff.toInt + ((48 : Nat) : Int)) = soff + 48 := by simp
  rw [← h48, hwr]
  exact hk

theorem p16 (hlu : regs.lookup "state" = some (.ptr st 0, infStatePtrTy))
    (hlr : regs.lookup "TYPE" = none) (hls : stk.lookup "TYPE" = none) (hlb : baseEnv.lookup "TYPE" = none)
    (hen : Sem.enumConst? prog.tags "TYPE" = some (MODE_TYPE : Int))
    (hfl : fieldLayout? prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)))
    (hblk : ∃ blk, mem.blocks st = some blk)
    (hwr : Sem.writeVal mem st 8 (.typedef "inflate_mode" (.int .u32)) (.int .u32 (BitVec.ofNat 32 16191)) =
      some m1)
    (hk : kp.normal ⟨regs, stk, m1, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (ibSetMode "TYPE")) := by
  unfold ibSetMode
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlu, vcVarCont_some]
  vc_unfold_to_loop
  rw [hfl]
  simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [hlr, vcVarCont_none]
  try dsimp only
  rw [hls]
  try dsimp only
  rw [hlb]
  try dsimp only
  rw [hen]
  try dsimp only
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨hblk, (fun _ hp => by cases hp), ?_⟩
  simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have e : (BitVec.ofInt IntKind.u32.bits
      (if IntKind.i32.signed = true then (16191#IntKind.i32.bits).toInt else 16191 % 2 ^ IntKind.i32.bits)) =
      BitVec.ofNat 32 16191 := rfl
  rw [e, hwr]
  exact hk

theorem p19 {sb : BlockId} {soff : Int64} (hlu : regs.lookup "strm" = some (.ptr sb soff, strmParamTy)) (hln : regs.lookup "next" = none)
    (hls : stk.lookup "next" = some (nb, inNextPtrTy))
    (hok : StructLayoutOK prog.tags zStreamSchema) (hblk : ∃ blk, mem.blocks sb = some blk)
    (hblkn : ∃ blk, mem.blocks nb = some blk) {nin : Val}
    (hrd : Sem.readVal prog.tags mem sb (Int64.ofInt (soff.toInt + ((0 : Nat) : Int)))
      (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some nin)
    (hnin : nin = .null ∨ ∃ b o, nin = .ptr b o)
    (hwr : Sem.writeVal mem nb 0 inNextPtrTy nin = some m1)
    (hk : kp.normal ⟨regs, stk, m1, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "next") (.cast inNextPtrTy ((CExpr.var "strm").arrow "next_in")))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hln]
  vc_unfold_to_loop
  rw [hls]
  simp only [inNextPtrTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_in" =
      some (0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  have hcast : vcPureCast? inNextPtrTy nin = some nin := by
    rcases hnin with rfl | ⟨b, o, rfl⟩ <;> rfl
  rw [vcCast, hcast]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨hblkn, (fun _ hp => by cases hp), ?_⟩
  rcases hnin with rfl | ⟨b, o, rfl⟩
  · simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨Or.inl rfl, ?_⟩
    rw [hwr]; exact hk
  · simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨Or.inr ⟨b, o, rfl⟩, ?_⟩
    rw [hwr]; exact hk

theorem p20 {sb : BlockId} {soff : Int64} (hlu : regs.lookup "strm" = some (.ptr sb soff, strmParamTy)) (hln : regs.lookup "next" = none)
    (hls : stk.lookup "next" = some (nb, inNextPtrTy)) (hlh : regs.lookup "have" = some (.undef, .int .u32))
    (hblkn : ∃ blk, mem.blocks nb = some blk) {nin : Val}
    (hrdn : Sem.readVal prog.tags mem nb 0 inNextPtrTy = some nin)
    (hnin : nin = .null ∨ ∃ b o, nin = .ptr b o)
    (hok : StructLayoutOK prog.tags zStreamSchema) (hblk : ∃ blk, mem.blocks sb = some blk) {av : BitVec 32}
    (hra : nin ≠ .null → Sem.readVal prog.tags mem sb (Int64.ofInt (soff.toInt + ((8 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 av))
    (hk0 : nin = .null → kp.normal ⟨regs.set "have" (.int .u32 0) (.int .u32), stk, mem, os⟩)
    (hk1 : nin ≠ .null → kp.normal ⟨regs.set "have" (.int .u32 av) (.int .u32), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "have")
          ((CExpr.binary BinOp.ne (CExpr.var "next") (CExpr.lit 0)).cond ((CExpr.var "strm").arrow "avail_in")
            (CExpr.lit 0)))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlh]
  vc_unfold_to_loop
  rw [hln, vcVarCont_none]
  try dsimp only
  rw [hls]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [inNextPtrTy, CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblkn, (fun _ hp => by cases hp), ?_⟩
  erw [hrdn]
  vc_unfold_to_loop
  rcases hnin with rfl | ⟨b, o, rfl⟩
  · vc_unfold_to_loop
    refine ⟨fun h => (h rfl).elim, fun _ => ?_⟩
    rw [hlh]
    exact ⟨rfl, ⟨_, rfl⟩, fun bv' h => h ▸ hk0 rfl⟩
  · vc_unfold_to_loop
    refine ⟨fun _ => ?_, fun h => (h (by decide)).elim⟩
    rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
    refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
    have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
        some (8, .typedef "uInt" (.int .u32)) :=
      hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
        (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    dsimp only [CTy.decay, CTy.unqual]
    rw [hfl]
    unfold vcReadHeapPlace
    dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
    refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
    rw [hra (by simp)]
    refine ⟨by simp, ?_⟩
    rw [hlh]
    refine ⟨rfl, ?_⟩
    erw [vcCast_u32_id]
    exact ⟨⟨_, rfl⟩, fun bv' h => h ▸ hk1 (by simp)⟩

theorem p23 (hlu : regs.lookup "state" = some (.ptr st 0, infStatePtrTy))
    (hlp : regs.lookup "put" = some (.undef, .ptr (.int .u8)))
    (hfl : fieldLayout? prog.tags (.structTy "inflate_state") "window" = some (88, .ptr (.int .u8)))
    (hblk : ∃ blk, mem.blocks st = some blk) {wb : BlockId} {wo : Int64}
    (hrd : Sem.readVal prog.tags mem st (Int64.ofInt (Int64.toInt 0 + ((88 : Nat) : Int))) (.ptr (.int .u8)) =
      some (.ptr wb wo))
    (hk : kp.normal ⟨regs.set "put" (.ptr wb wo) (.ptr (.int .u8)), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "put") ((CExpr.var "state").arrow "window"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlp]
  vc_unfold_to_loop
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  refine ⟨by simp, ?_⟩
  rw [hlp]
  refine ⟨rfl, ?_⟩
  simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨Or.inr ⟨wb, wo, rfl⟩, ?_⟩
  intro off' hoff'
  subst hoff'
  exact hk
/-- `state->fld = 0;` for an integer field. -/
theorem p_st_lit0 {fld : String} {off : Nat} {k : IntKind}
    (hlu : regs.lookup "state" = some (.ptr st 0, infStatePtrTy))
    (hfl : fieldLayout? prog.tags (.structTy "inflate_state") fld = some (off, .int k))
    (hblk : ∃ blk, mem.blocks st = some blk)
    (hwr : Sem.writeVal mem st (Int64.ofInt (off : Int)) (.int k) (Sem.ofIntCast k 0) = some m1)
    (hk : kp.normal ⟨regs, stk, m1, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq ((CExpr.var "state").arrow fld) (CExpr.lit 0))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlu, vcVarCont_some]
  vc_unfold_to_loop
  rw [hfl]
  simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  vc_unfold_to_loop
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨hblk, (fun _ hp => by cases hp), ?_⟩
  simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk

/-- `left = state->wsize;` -/
theorem p24 (hlu : regs.lookup "state" = some (.ptr st 0, infStatePtrTy))
    (hll : regs.lookup "left" = some (.undef, .int .u32))
    (hfl : fieldLayout? prog.tags (.structTy "inflate_state") "wsize" = some (72, .int .u32))
    (hblk : ∃ blk, mem.blocks st = some blk) {ws : BitVec 32}
    (hrd : Sem.readVal prog.tags mem st (Int64.ofInt (Int64.toInt 0 + ((72 : Nat) : Int))) (.int .u32) =
      some (.int .u32 ws))
    (hk : kp.normal ⟨regs.set "left" (.int .u32 ws) (.int .u32), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var "left") ((CExpr.var "state").arrow "wsize"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hll]
  vc_unfold_to_loop
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  refine ⟨by simp, ?_⟩
  rw [hll]
  refine ⟨rfl, ?_⟩
  erw [vcCast_u32_id]
  exact ⟨⟨_, rfl⟩, fun bv' h => h ▸ hk⟩
end

end Zlib.Proof.Infback
