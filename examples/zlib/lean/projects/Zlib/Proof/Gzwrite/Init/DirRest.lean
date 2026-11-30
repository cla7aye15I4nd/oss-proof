import Zlib.Proof.Gzwrite.Init.Dir
import Zlib.Proof.Gzwrite.Init.Tail

/-! # `gz_init`, segment 7: allocator fields and the `deflateInit2` call (`Zlib.Proof.GzwriteInitDirRest`)

`strm->zalloc = Z_NULL; strm->zfree = Z_NULL; strm->opaque = Z_NULL;
 ret = deflateInit2(strm, state->level, Z_DEFLATED, MAX_WBITS + 16, DEF_MEM_LEVEL, state->strategy);`
reduced to the `deflateInit2_` pre at the call and the VC of the rest of the block for every post. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `ZLIB_VERSION` literal block. -/
abbrev gzwVerMem (m : Mem) (vb : BlockId) (hle : m.nextBlock ≤ vb) (base : UInt64) : Mem :=
  allocAt m vb hle ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)

abbrev gzwDeflArgs (prog : Prog) (gz vb : BlockId) (lv st : BitVec 32) : List Val :=
  [.ptr gz 136, .int .i32 lv, .int .i32 (BitVec.ofInt 32 8), .int .i32 (BitVec.ofInt 32 31),
    .int .i32 (BitVec.ofInt 32 8), .int .i32 st, .ptr vb 0,
    .int .i32 (BitVec.ofInt 32 ((BitVec.ofNat 64 (sizeofTy prog.tags (.typedef "z_stream" (.structTy "z_stream_s")))).toNat : Int))]

theorem ofInt_toInt_k {k : IntKind} (x : BitVec k.bits) : BitVec.ofInt k.bits x.toInt = x := BitVec.ofInt_toInt

theorem vcBinary_i32_15_16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (BitVec.ofInt 32 31)) (.int .i32)) :
    vcBinary cfg tags m .add (Sem.ofIntCast .i32 15) (.int .i32) (Sem.ofIntCast .i32 16) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [Sem.ofIntCast, CTy.intKind?, CTy.unqual, ↓reduceDIte]
  unfold vcIntBinOp; dsimp only [valIntNum]; rw [hua]
  exact ⟨fun _ => by decide, hk⟩

theorem gzInit_dirRest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler}
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0))
    {kk : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {vals : FieldVals} {lv st : BitVec 32}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hst : StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty)
    (hvl : vals "level" = some (.int .i32 lv)) (hvs : vals "strategy" = some (.int .i32 st))
    (HR : ∀ m1 m2 m3, MemMutRange m m1 gz 200 208 → MemMutRange m1 m2 gz 208 216 → MemMutRange m2 m3 gz 216 224 →
      readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "zalloc" = some .null →
      readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "zfree" = some .null →
      readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "opaque" = some .null →
      ∀ (vb : BlockId) (hle : m3.nextBlock ≤ vb) (base : UInt64),
        DeflateInit2Pre prog gEnv m0 os0 (gzwVerMem m3 vb hle base) os (gzwDeflArgs prog gz vb lv st) ∧
        ∀ rv m4 os4, DeflateInit2PostW prog gEnv m0 os0 (gzwVerMem m3 vb hle base) os
          (gzwDeflArgs prog gz vb lv st) rv m4 os4 →
          ∀ r : BitVec 32, rv = .int .i32 r →
          vcStmtListGen true prog zlibPointerConfig (gzInitSpecs h userExt D).toContracts gEnv (.int .i32) (gzwDirK kk)
            { regs := (gzInitRegs gz).set "ret" (.int .i32 r) (.int .i32), stack := [], mem := m4, os := os4 }
            (gzInitDirList.drop 6)) :
    vcStmtListGen true prog zlibPointerConfig (gzInitSpecs h userExt D).toContracts gEnv (.int .i32) (gzwDirK kk)
      { regs := gzInitRegs gz, stack := [], mem := m, os := os } (gzInitDirList.drop 2) := by
  dsimp only [gzInitDirList, gzInitDirBlock, gzInitBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzwriteTU_fn_gz_init] at HR ⊢
  simp only [List.drop] at HR ⊢
  -- `strm->zalloc = Z_NULL;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst
    (by gz_schema_field_tac : zStreamSchema.field? "zalloc" = some _) rfl ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at hst (by gz_schema_field_tac : zStreamSchema.field? "zalloc" = some _) rfl rfl
    (fun _ hp => by cases hp) ?_
  unfold vcCast; rw [show vcPureCast? _ (Sem.ofIntCast .i32 0) = some .null from rfl]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], fun m1 _ hst1 hmut1 => ?_⟩
  have hsat1 := hsat.of_memMut_field hmut1 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  try dsimp only
  -- `strm->zfree = Z_NULL;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst1
    (by gz_schema_field_tac : zStreamSchema.field? "zfree" = some _) rfl ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at hst1 (by gz_schema_field_tac : zStreamSchema.field? "zfree" = some _) rfl rfl
    (fun _ hp => by cases hp) ?_
  unfold vcCast; rw [show vcPureCast? _ (Sem.ofIntCast .i32 0) = some .null from rfl]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], fun m2 _ hst2 hmut2 => ?_⟩
  have hsat2 := hsat1.of_memMut_field hmut2 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  try dsimp only
  -- `strm->opaque = Z_NULL;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst2
    (by gz_schema_field_tac : zStreamSchema.field? "opaque" = some _) rfl ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at hst2 (by gz_schema_field_tac : zStreamSchema.field? "opaque" = some _) rfl rfl
    (fun _ hp => by cases hp) ?_
  refine vcCast_zero_ptr rfl ⟨vst_null, fun m3 _ hst3 hmut3 => ?_⟩
  have hsat3 := hsat2.of_memMut_field hmut3 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  have hza := structAt_readField?_eq_i hst3 rfl (by gz_schema_field_tac : zStreamSchema.field? "zalloc" = some _)
    (by vc_field_vals_tac)
  have hzf := structAt_readField?_eq_i hst3 rfl (by gz_schema_field_tac : zStreamSchema.field? "zfree" = some _)
    (by vc_field_vals_tac)
  have hop := structAt_readField?_eq_i hst3 rfl (by gz_schema_field_tac : zStreamSchema.field? "opaque" = some _)
    (by vc_field_vals_tac)
  have HR3 := HR m1 m2 m3 hmut1 hmut2 hmut3 hza hzf hop
  try dsimp only
  -- `ret = deflateInit2_(...)`
  have hctr : (gzInitSpecs h userExt D).toContracts "deflateInit2_" = some D.spec.toCallContract := rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzInitRegs]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateInit2_ ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨D.sym_eq, D.retTy_eq.symm, by rw [D.paramTys_eq], D.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk]
  gz_read h, hsat3, "level"
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk, vcExprR_lit_mk]
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  refine vcBinary_i32_15_16 ?_
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk, vcExprR_lit_mk]
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk]
  gz_read h, hsat3, "strategy"
  rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨by decide, fun vb hle base => ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_cast_mk, vcExprR_sizeOfTy_mk]
  refine vcCast_int rfl ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco : ∀ t1 t2 t3 t4 t5 t6 t7 t8 : CTy, Sem.coerceCallArgs (gzwVerMem m3 vb hle base) D.spec.paramTys D.spec.variadic
      [(.ptr gz 136, t1), (.int .i32 lv, t2), (Sem.ofIntCast .i32 8, t3),
       (.int .i32 (BitVec.ofInt 32 31), t4), (Sem.ofIntCast .i32 8, t5), (.int .i32 st, t6),
       (.ptr vb 0, t7),
       (Sem.ofIntCast .i32 (valIntNum .u64 (BitVec.ofNat IntKind.u64.bits
         (sizeofTy prog.tags (.typedef "z_stream" (.structTy "z_stream_s"))))), t8)] =
      some (gzwDeflArgs prog gz vb lv st) := by
    intro t1 t2 t3 t4 t5 t6 t7 t8
    rw [D.paramTys_eq, D.variadic_eq]
    simp only [Zlib.Deflate.deflateTU_fn_deflateInit2_, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, IntKind.signed, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      List.length_cons, List.length_nil, bind, Option.bind, guard, Pure.pure, List.zip, List.zipWith, List.mapM,
      List.mapM.loop, List.reverse, List.reverseAux, List.map, valIntNum, BitVec.ofInt_toInt]
    rw [ofInt_toInt_k (k := .i32) lv, ofInt_toInt_k (k := .i32) st, ofInt_toInt_k (k := .i32) (BitVec.ofInt 32 31)]
    rfl
  rw [hco]
  dsimp only
  rw [D.pre_eq]
  obtain ⟨Hpre, Hpost⟩ := HR3 vb hle base
  refine ⟨Hpre, fun rv m4 os4 hpo => ?_⟩
  rw [D.post_eq] at hpo
  have hpo' := hpo
  obtain ⟨⟨⟨⟨_, _, _, _, _, _, _, _, _, _, r, _, hret, _⟩, _⟩, _⟩, _⟩ := hpo
  subst hret
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  refine vcCast_int rfl ⟨vst_int _, fun bv' hbv' => ?_⟩
  have e : (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 r) : BitVec IntKind.i32.bits) = r := by
    show BitVec.ofInt 32 r.toInt = r; exact BitVec.ofInt_toInt
  subst hbv'
  rw [e]
  exact Hpost _ m4 os4 hpo' r rfl

end Zlib.Proof
