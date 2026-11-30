import Zlib.Proof.Deflate.Main.Init.Dict

/-!
# `deflate()` — INIT_STATE `strm->adler = adler32(0L, Z_NULL, 0);` (`Zlib.Proof.DeflateMainInitAdler`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dm_ctr_adler {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "adler32" =
      some (adler32_vcTermSpec (ext := zlibExt userExt) h.base).toCallContract := by
  have e1 : B.huff.spec.sym = "deflate_huff" := B.huff.sym_eq
  have e2 : B.rle.spec.sym = "deflate_rle" := B.rle.sym_eq
  have e3 : B.slow.spec.sym = "deflate_slow" := B.slow.sym_eq
  have e4 : B.fast.spec.sym = "deflate_fast" := B.fast.sym_eq
  have e5 : B.stored.spec.sym = "deflate_stored" := B.stored.sym_eq
  have key : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).sym = "adler32" := rfl
  simp only [deflateMainSpecs, SpecEnv.toContracts_apply]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e1]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e2]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e3]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e4]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e5]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "memset"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "memcpy"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "crc32_z"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "crc32"; decide)]
  first | erw [Zlib.Proof.SpecEnv.insert_self] | exact congrArg (Option.map CallSpec.toCallContract) (Zlib.Proof.SpecEnv.insert_self _ _)
  try rfl

/-- The `adler` statement of the INIT_STATE block. -/
def dmAdlerStmts : List AnnStmt := (dmInitStmts.drop 8).take 1

theorem dm_init_adler {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m7 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    (hv lfv : BitVec IntKind.u32.bits)
    {vals : FieldVals} (hsa : StructAt prog.tags m7 sb soff zStreamSchema true vals)
    (hK : ∀ m7' m8 (bv : BitVec IntKind.u64.bits), ROExt m7 m7' →
      StructAt prog.tags m8 sb soff zStreamSchema true (vals.set "adler" (.int .u64 bv)) →
      MemMutRange m7' m8 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) → K.normal
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m8, os := os }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m7, os := os }
      dmAdlerStmts := by
  dsimp only [dmAdlerStmts]
  rw [show (dmInitStmts.drop 8).take 1 = [match dmInitStmts.drop 8 with | s :: _ => s | [] => .block []] by rfl]
  rw [vcStmtListGen_singleton_mk]
  dsimp only [dmInitStmts, dmInitThen, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtGen_expr_mk]
  apply sh1_vcExprDiscard_assign_arrow (sty := .typedef "z_stream" (.structTy "z_stream_s")) hsa
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  vc_steps
  rw [h.base.gEnv_lookup_none "adler32" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "adler32" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [Zlib.Proof.prog_fnProtos_adler32 h.base]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "adler32" with
    | none => False | some spec => _
  rw [dm_ctr_adler h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  vc_steps
  have hco : coerceCallArgs m7 (adler32_vcTermSpec (ext := zlibExt userExt) h.base).paramTys
      (adler32_vcTermSpec (ext := zlibExt userExt) h.base).variadic
      [(Val.int IntKind.i64 0, CTy.int IntKind.i64), (Val.int IntKind.i32 0, CTy.int IntKind.i32),
        (Val.int IntKind.i32 0, CTy.int IntKind.i32)] = some [.int .u64 0, .null, .int .u32 0] := by
    have hp_a : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).paramTys = [.typedef "uLong" (.int .u64),
        .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), .typedef "uInt" (.int .u32)] := rfl
    have hv_a : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).variadic = false := rfl
    rw [hp_a, hv_a]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    try rfl
  rw [hco]; dsimp only
  refine ⟨⟨0, .null, 0, rfl, Or.inl rfl, fun h0 => absurd h0 (by decide), fun _ => Or.inl rfl⟩, ?_⟩
  rintro rv m7' os' ⟨rfl, hro, bv, rfl⟩
  refine StructAt.vc_write_match_at (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) (fld := "adler")
    (hsa.of_roExt hro) (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (vcPureCast_uLong_self bv) ?_
  refine ⟨⟨_, rfl⟩, fun m8 _ hs8 hmut8 => ?_⟩
  vc_steps
  first
    | exact hK _ _ bv hro hs8 hmut8
    | (simp only [SymState.exitBlock, freeStack_nil, dmRegs3]; exact hK _ _ bv hro hs8 hmut8)

end Zlib.Proof
