import Zlib.Proof.Deflate.Main.Gz.LoopD

/-!
# `deflate()` NAME / COMMENT — `HCRC_UPDATE(beg)` on the loop state (`Zlib.Proof.DeflateMainGzLoopE`)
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

theorem dmg_vcbr {k : IntKind} {v : BitVec k.bits} {A B : Prop} (h1 : v ≠ 0 → A) (h2 : ¬ v ≠ 0 → B) :
    vcBranch (.int k v) A B := ⟨h1, h2⟩

theorem dmg_gt_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    {K : Val → CTy → Prop} (hk : K (.int .i32 (if b < a then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .u64 (BitVec.ofNat 64 a)) (.int .u64) (.int .u64 (BitVec.ofNat 64 b)) (.int .u64)
      K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .u64 .u64 = .u64 := rfl
  have ha' : (BitVec.ofNat 64 a).toNat = a := by simp [Nat.mod_eq_of_lt ha]
  have hb' : (BitVec.ofNat 64 b).toNat = b := by simp [Nat.mod_eq_of_lt hb]
  by_cases hab : b < a
  · simp only [hab, ↓reduceIte] at hk
    simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, ha', hb', hab, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hk
  · simp only [hab, ↓reduceIte] at hk
    simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, ha', hb', hab, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hk

theorem dmg_sub_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : Nat} (ha : a < 2 ^ 64) (hba : b ≤ a)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .u64) (ht2 : t2.intKind? = some .u64)
    {K : Val → CTy → Prop} (hk : ∀ r : BitVec IntKind.u64.bits, r.toNat = a - b → K (.int .u64 r) (.int .u64)) :
    vcBinary cfg tags m .sub (.int .u64 (BitVec.ofNat 64 a)) t1 (.int .u64 (BitVec.ofNat 64 b)) t2 K := by
  unfold vcBinary vcIntBinOp
  rw [ht1, ht2]
  refine ⟨fun h => absurd h (by decide), hk _ ?_⟩
  have hb : b < 2 ^ 64 := by omega
  have h1 : ((a : Int) % 18446744073709551616) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : ((b : Int) % 18446744073709551616) = (b : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  simp [valIntNum, IntKind.signed, IntKind.usualArith, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, h1, h2,
    BitVec.toNat_sub, BitVec.toNat_ofInt]
  change (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = a - b
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem dmg_ptr_add_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {idx : Nat}
    (hidx : idx < 2 ^ 64) (hb : m.blocks b = some blk) (hle : idx ≤ blk.size) {t2 : CTy} {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofInt idx)) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :
    vcBinary cfg tags m .add (.ptr b 0) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
      (.int .u64 (BitVec.ofNat 64 idx)) t2 K := by
  have hadd : Sem.evalPtrAdd cfg tags m (.ptr b 0) (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (idx : Int) =
      some (.ptr b (Int64.ofInt idx)) := by
    have := Zlib.Proof.DeflateApi.evalPtrAdd_u8 (cfg := cfg) (off := 0) (idx := (idx : Int))
      (Zlib.Proof.DeflateApi.sizeofTy_bytef tags) hb (by simp) (by simp; omega)
    simpa using this
  have hbin : Sem.applyBinary cfg tags m .add (.ptr b 0) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
      (.int .u64 (BitVec.ofNat 64 idx)) t2 =
      some (.ptr b (Int64.ofInt idx), .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) := by
    unfold Sem.applyBinary
    simp [CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed, Nat.mod_eq_of_lt hidx, hadd]
  have hne : (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false := rfl
  unfold vcBinary
  simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbin]
  exact hk

theorem dmg_hcrcU_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {KK : ContPost} {mA : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} {hb : BlockId} {ho : Int64}
    {vv : Val} {bg p a : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mA os)
    (hinv : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (htc : TypedCell prog.tags mA (.ptr sb soff) (.structTy "z_stream_s"))
    (hs0 : 0 ≤ soff.toInt) (hs1 : soff.toInt + 112 < 2 ^ 63)
    (hpo : readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpd : readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending" = some p) (hbg : bg ≤ p)
    (hadl : readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "adler" = some a)
    (hgz : readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho))
    (hbS : hb ≠ dw.stBid) (H : DMGzHF prog mA hb ho)
    (hK : ∀ m6, (m6 = mA ∨ ((∃ m7, ROExt mA m7 ∧
        MemMutRange m7 m6 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104)) ∧
        ∃ bv : BitVec 64, readField? prog.tags m6 (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv))) →
      KK.normal (dmSV vv bg sb soff flush dw.stBid lf m6 os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) KK
      (dmSV vv bg sb soff flush dw.stBid lf mA os) dmgHcrcU := by
  have hok_d := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have hsa := dmg_structAt h hinv
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz)
  have F2 := hok_h.fieldLayoutSome ⟨"hcrc", 68, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "hcrc") (by rfl)).1
  dsimp only at F2
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (dw.stBid, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have hbk2 : ∃ blk, mA.blocks hb = some blk := by
    have := H.blk
    cases e : mA.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  unfold dmgHcrcU
  dsimp only [dmSV, dmRegs3]
  rw [vcStmtGen_doWhileLoop_mk]
  dsimp only [↓reduceIte, dmgTrivLoop]
  refine ⟨rfl, fun n s1 hs1 => ?_⟩
  subst hs1
  vc_steps
  obtain ⟨c, hhc⟩ := H.hcrc
  refine dmg_hfld M0 hsaG (by reg_lookup_tac) (by vc_field_vals_tac) hbS hbk2 F2 (Or.inl ⟨_, rfl⟩) hhc ?_
  have rP := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpd
  refine dmg_vcbr (k := .i32) (fun hc0 => ?_) (fun hc0 => ?_)
  rotate_left
  · refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
    vc_steps
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    simpa [SymState.exitBlock, dmSV, dmRegs3] using hK mA (Or.inl rfl)
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP
  vc_steps
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, pd1, sn, se, ol, sl, mt, bb_, bvx, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hpd1 : pd1 = p := Option.some.inj (r5.symm.trans hpd)
  subst hpd1
  have hplt : pd1 < 2 ^ 64 := by omega
  refine ⟨fun hc => Val.noConfusion hc, dmg_gt_u64 hplt (by omega) ?_⟩
  by_cases hlt : bg < pd1
  · simp only [hlt, ↓reduceIte]
    refine dmg_vcbr (k := .i32) (fun _ => ?_) (fun h0 => absurd (by decide) h0)
    refine ⟨fun _ => ?_, fun h0 => absurd (by decide) h0⟩
    vc_steps
    have hok_z := zStreamLayoutOK_of_init h
    have hsS := typedCell_to_structAt_zStream h htc
    have rA := dm_rf_u64 hok_z rfl (by deflate_schema_field_tac) rfl hadl
    have hsSA := hsS.withField (fld := "adler") (by deflate_schema_field_tac)
        (readVal_of_readField?_schema hok_z rfl (by deflate_schema_field_tac) rA)
    have rPd := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpd
    have hsaP := (hsa.withField (fld := "pending_buf") (by deflate_schema_field_tac)
        (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r3)).withField (fld := "pending")
        (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rPd)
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
    unfold vcCallArgs
    refine sh1_vcExprR_arrow (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩)
      (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hsSA (by reg_lookup_tac)
      (by decide) (by decide) rfl rfl (by deflate_schema_field_tac) (by decide) (fun _ hp => by cases hp)
      (by vc_field_vals_tac) ?_
    unfold vcCallArgs
    vc_steps
    refine sh1_vcExprR_arrow (fd := ⟨"pending_buf", 16, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) hsaP (by reg_lookup_tac) (by decide)
      (by decide) rfl rfl (by deflate_schema_field_tac) (by decide)
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    vc_steps
    refine ⟨fun hc => Val.noConfusion hc, dmg_ptr_add_u64 (by omega) pb1 (by omega) ?_⟩
    vc_steps
    refine sh1_vcExprR_arrow (fd := ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) hsaP (by reg_lookup_tac) (by decide)
      (by decide) rfl rfl (by deflate_schema_field_tac) (by decide)
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    vc_steps
    refine ⟨fun hc => Val.noConfusion hc, dmg_sub_u64 hplt (by omega) rfl rfl (fun r hr => ?_)⟩
    try dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
    have hco : Sem.coerceCallArgs mA (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base).paramTys
        (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base).variadic
        [(Val.int IntKind.u64 (BitVec.ofNat 64 a), CTy.int IntKind.u64),
          (Val.ptr dw.pbufBid (Int64.ofInt ↑bg), (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
          (Val.int IntKind.u64 r, CTy.int IntKind.u64)] =
        some [.int .u64 (BitVec.ofNat 64 a), .ptr dw.pbufBid (Int64.ofInt ↑bg), .int .u64 r] := by
      simp [dmCrc32zProtoCallSpec, dmCrc32zProtoParamTys, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed]
      first
        | (constructor <;> congr 1 <;> apply BitVec.eq_of_toNat_eq <;> simp [BitVec.toNat_ofInt] <;> omega)
        | (congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega)
        | skip
    rw [hco]
    try dsimp only
    have e0 : Int64.ofNat po1 = 0 := by
      rw [r4] at hpo; injection hpo with e; injection e
    have hpo_toInt : (Int64.ofNat po1).toInt = (po1 : Int) := int64_ofNat_toInt_dw (by omega)
    have hpo0 : po1 = 0 := by
      have := hpo_toInt; rw [e0] at this; simp at this; omega
    subst hpo0
    have hbgI : (Int64.ofInt (bg : Int)).toInt = (bg : Int) := int64_ofInt_toInt (by omega) (by omega)
    have hread : Readable mA (.ptr dw.pbufBid (Int64.ofInt ↑bg)) r.toNat := by
      refine ⟨dw.pbufBid, _, pblk, rfl, pb1, inBounds_iff.mpr ⟨by rw [hbgI]; omega, by rw [hbgI]; omega⟩,
        fun i hi => ?_⟩
      rw [hbgI, Int.toNat_natCast]
      have := pb6 (bg + i) (by omega)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    obtain ⟨_, _, _, _, _, _, T1, T2, T3⟩ := crc32Pre_of_baseInv (crc := 0) (len := 0) h.base hlib.2.2 (Or.inl rfl)
      (Or.inl rfl)
    refine ⟨⟨_, _, _, rfl, Or.inr ⟨_, _, rfl⟩, Or.inr (Or.inr hread), T1, T2, T3⟩, ?_⟩
    rintro rv_cr m7 os7 ⟨rfl, hro7, bv_cr, rfl⟩
    have hsb7 : m7.blocks sb = mA.blocks sb := by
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
    vc_steps
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    simpa [SymState.exitBlock, dmSV, dmRegs3] using hK m1 (Or.inr ⟨⟨m7, hro7, hm1⟩, bv_cr, hrd1⟩)
  · simp only [hlt, ↓reduceIte]
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
    vc_steps
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    simpa [SymState.exitBlock, dmSV, dmRegs3] using hK mA (Or.inl rfl)

end Zlib.Proof.DeflateMainGz
