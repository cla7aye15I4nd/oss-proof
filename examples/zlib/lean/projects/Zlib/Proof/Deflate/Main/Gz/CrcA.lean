import Zlib.Proof.Deflate.Main.Gz.HcrcIf
import Zlib.Proof.Deflate.Main.Gz.Crc

/-!
# `deflate()` gzip states — `strm->adler = crc32(0L, Z_NULL, 0);` (`Zlib.Proof.DeflateMainGzCrcA`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def dmgCrcAssign : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "strm") "adler")
    ((CExpr.var "crc32").call [CExpr.lit 0 IntKind.i64 LitSuffix.L, CExpr.lit 0, CExpr.lit 0]))

theorem dmg_crc_assign {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mm os)
    (htc : TypedCell prog.tags mm (.ptr sb soff) (.structTy "z_stream_s"))
    (hs0 : 0 ≤ soff.toInt) (hs1 : soff.toInt + 112 < 2 ^ 63)
    (hK : ∀ m7 m1 (bv : BitVec 64), ROExt mm m7 →
      MemMutRange m7 m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104) →
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv) →
      K.normal (dmS sb soff flush st lf m1 os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush st lf mm os) dmgCrcAssign := by
  have hsS := typedCell_to_structAt_zStream h htc
  dsimp only [dmS, dmRegs3, dmgCrcAssign]
  rw [vcStmtGen_expr_mk]
  apply sh1_vcExprDiscard_assign_arrow hsS
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl crc32_not_global crc32_not_enum
    (Zlib.Proof.prog_fnProtos_crc32 h.base) ?_
  dsimp only [CTy.unqual]; rw [dm_ctr_crc h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs; rw [vcExprR_lit_mk]
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hp_c : (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).paramTys =
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] := rfl
  have hv_c : (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).variadic = false := rfl
  have hco_cr : Sem.coerceCallArgs mm (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).paramTys
      (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).variadic
      [(Sem.ofIntCast .i64 0, .int .i64), (Sem.ofIntCast .i32 0, .int .i32), (Sem.ofIntCast .i32 0, .int .i32)] =
      some [.int .u64 0, .null, .int .u32 0] := by
    rw [hp_c, hv_c]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed]
  rw [hco_cr]; dsimp only
  refine ⟨crc32Pre_of_baseInv h.base hlib.2.2 (Or.inl rfl) (Or.inl rfl), ?_⟩
  rintro rv_cr m7 os7 ⟨rfl, hro7, bv_cr, rfl⟩
  have hsb7 : m7.blocks sb = mm.blocks sb := by
    rcases htc with ⟨b, o, blk, hp, hb, _⟩; cases hp
    exact hro7.2.1 _ (lt_nextBlock_of_some hb)
  have hsS7 := hsS.of_blocks_eq hsb7
  refine StructAt.vc_write_match_at (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) (fld := "adler") hsS7
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (vcPureCast_uLong_self bv_cr) ?_
  refine ⟨⟨_, rfl⟩, fun m1 _ hs1' hmut1 => ?_⟩
  have hO : (Int64.ofInt (soff.toInt + ((96 : Nat) : Int))).toInt = soff.toInt + 96 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hm1 : MemMutRange m7 m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104) := by
    have e1 : (Int64.ofInt (soff.toInt + ((96 : Nat) : Int))).toInt.toNat = soff.toInt.toNat + 96 := by
      rw [hO]; omega
    simpa only [e1, Nat.add_assoc] using hmut1
  have hrd1 : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv_cr) :=
    structAt_readField?_eq hs1' rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  first
    | exact hK m7 m1 bv_cr hro7 hm1 hrd1
    | (vc_steps; exact hK m7 m1 bv_cr hro7 hm1 hrd1)

end Zlib.Proof.DeflateMainGz
