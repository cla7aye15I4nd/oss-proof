import Zlib.Proof.Inflate.Main.Head.Crc

/-!
# `Zlib.Proof.InflateMainHeadGzip` — `state->check = crc32(0L, Z_NULL, 0);`
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

theorem vc_crc_init {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "check")
        (.call (.var "crc32") [.lit 0 .i64 .L, .lit 0, .lit 0]))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_cr : (mkIfRegs ctx rv).lookup "crc32" = none := rfl
  have hstk_cr : ctx.stkEnv.lookup "crc32" = none := rfl
  have hbe_cr : ctx.baseEnv.lookup "crc32" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ crc32_not_global)
  have hen_cr : Sem.enumConst? ctx.prog.tags "crc32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem crc32_not_enum
  have hpr_cr := Zlib.Proof.prog_fnProtos_crc32 ctx.h.base
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hctr.crc
  have hos0X : os = ctx.osIn := hc.frame.os_eq
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, vcExprR_call_mk,
    infStatePtrTy, CTy.decay, CTy.unqual, hfl_ck, isAggTy, Bool.false_eq_true, ↓reduceIte, hlu_cr,
    vcVarCont_none, hstk_cr, hbe_cr, hen_cr, hpr_cr, hluX]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, (by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hp_c : (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys =
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] := rfl
  have hv_c : (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic = false := rfl
  have hco : Sem.coerceCallArgs m (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic
      [(Sem.ofIntCast .i64 0, .int .i64), (Sem.ofIntCast .i32 0, .int .i32),
       (Sem.ofIntCast .i32 0, .int .i32)] = some [.int .u64 0, .null, .int .u32 0] := by
    rw [hp_c, hv_c]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed]
  rw [hpX, hvX, hco]; dsimp only
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hctr.bud hs) (crc32Pre_of_baseInv ctx.h.base hc.frame.libOk.2.2 (Or.inl rfl) (Or.inl rfl)), ?_⟩
  intro rv_cr m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_cr, rfl⟩ := hpoX
  have hc7 := hc.step_roExt hro7
  unfold vcAssignPlaceFinish
  obtain ⟨stblk7, hstb7, _⟩ := hc7.base.st_meta
  refine ⟨⟨stblk7, hstb7⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  refine cast (Zlib.Proof.Infback.vcCast_u64_id (m := m7) bv_cr).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m7) hc7.base.st_meta 40 (.int .u64)
    (.int .u64 bv_cr) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl
    ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m7 ctx.iw.stBid (Int64.ofNat 40) (.int .u64) (.int .u64 bv_cr) = some m8 at hwr
  rw [h40, hwr]
  have hsa8 : IfStateAt ctx m8 { sf with check := bv_cr } :=
    IfStateAt.write1 (sf' := { sf with check := bv_cr }) (off := 40) (sz := 8)
      hc7.state_at hc7.base.st_meta hmut8 hrd8
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc8 := hc7.step_st_mut hmut8 hsa8
  refine hk _ bv_cr hc8 ⟨fun b hs hne_st _ _ => ?_, ?_, ?_⟩
  · dsimp only
    rw [hmut8.2.1 b hne_st]
    rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro7.2.1 b (mem_lt_nextBlock hb)
  · dsimp only
    have hsb8 : m8.blocks ctx.sb = m7.blocks ctx.sb := hmut8.2.1 _ ctx.sb_ne_st
    have hsb7 : m7.blocks ctx.sb = m.blocks ctx.sb := by
      obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
      rw [hro7.2.1 _ (mem_lt_nextBlock hsb0)]
    show readField? ctx.prog.tags m8 (.ptr ctx.sb ctx.soff) _ _ = readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) _ _
    rw [readField?_congr_block _ hsb8, readField?_congr_block _ hsb7]
  · intro ht
    obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
    exact (ht.of_roExt hro7 (by rw [hsb0]; rfl)).of_sb_eq (hmut8.2.1 _ ctx.sb_ne_st)

end Zlib.Proof.InflateMain
