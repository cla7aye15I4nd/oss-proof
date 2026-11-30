import Zlib.Proof.Deflate.Main.Gz.ElseX

/-!
# `deflate()` GZIP_STATE with a header — `if (s->gzhead->hcrc) strm->adler = crc32_z(...)`
(`Zlib.Proof.DeflateMainGzElseH`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dmg_ctr_crcz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "crc32_z" =
      some (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base).toCallContract := by
  have e1 : B.huff.spec.sym = "deflate_huff" := B.huff.sym_eq
  have e2 : B.rle.spec.sym = "deflate_rle" := B.rle.sym_eq
  have e3 : B.slow.spec.sym = "deflate_slow" := B.slow.sym_eq
  have e4 : B.fast.spec.sym = "deflate_fast" := B.fast.sym_eq
  have e5 : B.stored.spec.sym = "deflate_stored" := B.stored.sym_eq
  have ec : (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base).sym = "crc32_z" := rfl
  simp only [deflateMainSpecs, SpecEnv.toContracts_apply]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e1]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e2]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e3]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e4]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e5]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show "crc32_z" ≠ "memset"; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show "crc32_z" ≠ "memcpy"; decide)]
  rw [← ec, Zlib.Proof.SpecEnv.insert_self]
  rfl

theorem dmg_crcz_not_global : "crc32_z" ∉ allGlobalVarNames := by not_mem_str_list_tac
theorem dmg_crcz_not_enum : "crc32_z" ∉ allEnumConstNames := by not_mem_str_list_tac

theorem dmg_pend_readable {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {p : Nat}
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw)
    (hpo : readField? tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hp : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending" = some p) :
    Readable m (.ptr dw.pbufBid 0) p := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, pd1, sn, se, ol, sl, mt, bb_, bvx, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hpd1 : pd1 = p := Option.some.inj (r5.symm.trans hp)
  subst hpd1
  have hpo_toInt : (Int64.ofNat po1).toInt = (po1 : Int) := int64_ofNat_toInt_dw (by omega)
  have e0 : Int64.ofNat po1 = 0 := by
    rw [r4] at hpo; injection hpo with e; injection e
  have hpo0 : po1 = 0 := by
    have := hpo_toInt; rw [e0] at this; simp at this; omega
  subst hpo0
  exact ⟨dw.pbufBid, 0, pblk, rfl, pb1, inBounds_iff.mpr ⟨by decide, by simp; omega⟩,
    fun i hi => by simpa using pb6 i hi⟩

theorem dmg_else_hcrc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m5 : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} {hb : BlockId} {ho : Int64}
    {p a : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m5 os)
    (hinv : DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw)
    (htc : TypedCell prog.tags m5 (.ptr sb soff) (.structTy "z_stream_s"))
    (hs0 : 0 ≤ soff.toInt) (hs1 : soff.toInt + 112 < 2 ^ 63)
    (hpo : readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpd : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "pending" = some p)
    (hadl : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "adler" = some a)
    (hgz : readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho))
    (hbS : hb ≠ dw.stBid) (H : DMGzHF prog m5 hb ho)
    (hK : ∀ m6, (m6 = m5 ∨ ((∃ m7, ROExt m5 m7 ∧
        MemMutRange m7 m6 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104)) ∧
        ∃ bv : BitVec 64, readField? prog.tags m6 (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv))) →
      K.normal (dmS sb soff flush dw.stBid lf m6 os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush dw.stBid lf m5 os) (dmgElse.getD 8 (.block [])) := by
  have hok_d := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have hok_z := zStreamLayoutOK_of_init h
  have hsa := dmg_structAt h hinv
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz)
  have F2 := hok_h.fieldLayoutSome ⟨"hcrc", 68, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "hcrc") (by rfl)).1
  dsimp only at F2
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (dw.stBid, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have hbk2 : ∃ blk, m5.blocks hb = some blk := by
    have := H.blk
    cases e : m5.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  rw [show dmgElse.getD 8 (.block []) = .ifStmt (.arrow (.arrow (.var "s") "gzhead") "hcrc")
    (.expr (.assign .eq (.arrow (.var "strm") "adler") ((CExpr.var "crc32_z").call
      [(CExpr.var "strm").arrow "adler", (CExpr.var "s").arrow "pending_buf", (CExpr.var "s").arrow "pending"])))
    none from rfl]
  dsimp only [dmS, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  obtain ⟨c, hhc⟩ := H.hcrc
  refine dmg_hfld M0 hsaG (by reg_lookup_tac) (by vc_field_vals_tac) hbS hbk2 F2 (Or.inl ⟨_, rfl⟩) hhc ?_
  simp only [vcBranch, vcTruthy]
  refine ⟨fun _ => ?_, fun _ => hK m5 (Or.inl rfl)⟩
  have hsS := typedCell_to_structAt_zStream h htc
  have rA := dm_rf_u64 hok_z rfl (by deflate_schema_field_tac) rfl hadl
  have hsSA := hsS.withField (fld := "adler") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_z rfl (by deflate_schema_field_tac) rA)
  rw [vcStmtGen_expr_mk]
  apply sh1_vcExprDiscard_assign_arrow hsSA
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl dmg_crcz_not_global dmg_crcz_not_enum
    (Zlib.Proof.prog_fnProtos_crc32_z h.base) ?_
  dsimp only [CTy.unqual]; rw [dmg_ctr_crcz h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, pd1, sn, se, ol, sl, mt, bb_, bvx, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have rP := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpd
  have hsaP := (hsa.withField (fld := "pending_buf") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r3)).withField (fld := "pending")
      (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rP)
  have hread := dmg_pend_readable hinv hpo hpd
  unfold vcCallArgs
  refine sh1_vcExprR_arrow (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hsSA (by reg_lookup_tac)
    (by decide) (by decide) rfl rfl (by deflate_schema_field_tac) (by decide) (fun _ hp => by cases hp)
    (by vc_field_vals_tac) ?_
  unfold vcCallArgs
  refine sh1_vcExprR_arrow (fd := ⟨"pending_buf", 16, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) hsaP (by reg_lookup_tac) (by decide) (by decide) rfl rfl (by deflate_schema_field_tac) (by decide)
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  unfold vcCallArgs
  refine sh1_vcExprR_arrow (fd := ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) hsaP (by reg_lookup_tac) (by decide) (by decide) rfl rfl (by deflate_schema_field_tac) (by decide)
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hpd1 : pd1 = p := Option.some.inj (r5.symm.trans hpd)
  subst hpd1
  have hplt : pd1 < 2 ^ 64 := by omega
  have hco : Sem.coerceCallArgs m5 (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base).paramTys
      (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base).variadic
      [(Val.int IntKind.u64 (BitVec.ofNat 64 a), CTy.int IntKind.u64),
        (Val.ptr dw.pbufBid 0, (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
        (Val.int IntKind.u64 (BitVec.ofNat 64 pd1), CTy.int IntKind.u64)] =
      some [.int .u64 (BitVec.ofNat 64 a), .ptr dw.pbufBid 0, .int .u64 (BitVec.ofNat 64 pd1)] := by
    simp [dmCrc32zProtoCallSpec, dmCrc32zProtoParamTys, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    constructor <;> congr 1 <;> apply BitVec.eq_of_toNat_eq <;> simp [BitVec.toNat_ofInt] <;> omega
  rw [hco]; dsimp only
  obtain ⟨_, _, _, _, _, _, T1, T2, T3⟩ := crc32Pre_of_baseInv (crc := 0) (len := 0) h.base hlib.2.2 (Or.inl rfl) (Or.inl rfl)
  refine ⟨⟨_, _, _, rfl, Or.inr ⟨_, _, rfl⟩, Or.inr (Or.inr (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplt]; exact hread)), T1, T2, T3⟩, ?_⟩
  rintro rv_cr m7 os7 ⟨rfl, hro7, bv_cr, rfl⟩
  have hsb7 : m7.blocks sb = m5.blocks sb := by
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
    | exact hK m1 (Or.inr ⟨⟨m7, hro7, hm1⟩, bv_cr, hrd1⟩)
    | (vc_steps; exact hK m1 (Or.inr ⟨⟨m7, hro7, hm1⟩, bv_cr, hrd1⟩))

end Zlib.Proof.DeflateMainGz
