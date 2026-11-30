import Zlib.Proof.Deflate.Api.Set.Dict4
import Zlib.Proof.Deflate.WinReadHelpers

/-!
# `deflateSetDictionary`: `if (wrap == 1) strm->adler = adler32(strm->adler, dictionary, dictLength);`
and `s->wrap = 0;` (`Zlib.Proof.DeflateApiSetDict5`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

variable {L1 L2 : LoopAnn}

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem sdSpecs_adler {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (sdSpecs h userExt).toContracts "adler32" =
      some (adler32_vcTermSpec (ext := zlibExt userExt) h.base).toCallContract := by
  have hs : (fillWindowSpecStrong h userExt).spec.sym = "fill_window" := (fillWindowSpecStrong h userExt).sym_eq
  dsimp only [sdSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by show "adler32" ≠ "memset"; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hs]; decide),
    ← (show (adler32_vcTermSpec (ext := zlibExt userExt) h.base).sym = "adler32" from rfl),
    Zlib.Proof.SpecEnv.insert_self]
  rfl

theorem dapi_readVal_td64_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val} {nm : String}
    (h : Sem.readVal tags m b off (.typedef nm (.int .u64)) = some v) : ∃ bv, v = .int .u64 bv := by
  unfold Sem.readVal at h
  dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind, guard, pure, Pure.pure, failure,
    Alternative.failure] at h
  cases hm : m.blocks b with
  | none => rw [hm] at h; cases h
  | some blk =>
    rw [hm] at h; dsimp only at h
    by_cases ha : Mem.isAligned blk off IntKind.u64.align = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd ha h)] at h; dsimp only at h
      cases hrb : m.readBytes b off IntKind.u64.bytes with
      | none => rw [hrb] at h; cases h
      | some bs =>
        rw [hrb] at h; dsimp only at h
        cases hdec : Mem.decodeInt IntKind.u64 bs with
        | none => rw [hdec] at h; cases h
        | some bv => rw [hdec] at h; dsimp only at h; injection h with hval; exact ⟨bv, hval.symm⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)] at h; cases h

theorem dapi_readField_u64td {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld nm : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty = .typedef nm (.int .u64))
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    readField? tags m (.ptr b off) stTag fld = some (.int .u64 (BitVec.ofNat IntKind.u64.bits n)) := by
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readNatField? at hrn; rw [hrf] at hrn; cases hrn
  | some v =>
    have hrv := readVal_of_readField?_schema hok hty hf hrf
    rw [hfty] at hrv
    obtain ⟨bv, rfl⟩ := dapi_readVal_td64_shape hrv
    unfold readNatField? at hrn; rw [hrf] at hrn
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, bind, Option.bind] at hrn
    injection hrn with e; subst e
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dapi_readable_one {m : Mem} {p : Val} {n : Nat} (h : Readable m p n) (hn : 1 ≤ n) : Readable m p 1 := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  refine ⟨b, off, blk, hp, hb, ?_, fun i hi => hby i (by omega)⟩
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  exact inBounds_iff.mpr ⟨h0, by omega⟩

/-- `deflateSetDictionary` after `if (wrap == 1) strm->adler = adler32(...)` and `s->wrap = 0`. -/
def SDRest2Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (L1 L2 : LoopAnn) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 : Mem),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → SDEnt prog.tags mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) →
    Readable mc (.ptr dictB dictOff) dlen.toNat →
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w →
    SDGuardOK prog.tags mc dw.stBid w →
    ROExt mc mR → MemMutRange mR m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) →
    (∃ ad, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some ad) →
    MemMutRange m1 m2 dw.stBid ((0 : Int64).toInt.toNat + (dcFd "wrap").off)
      ((0 : Int64).toInt.toNat + (dcFd "wrap").off + (dcFd "wrap").sz) →
    StructAt prog.tags m2 dw.stBid 0 internalStateSchema true (FieldVals.empty.set "wrap" (.int .i32 0)) →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      SetDictMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := sdRegsW dw.stBid (.ptr dictB dictOff) dlen (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w),
        stack := [], mem := m2, os := os } ((sdRestAnn L1 L2).drop 4)

set_option maxHeartbeats 40000000 in
theorem sdRest1Seg_of_rest2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hr2 : SDRest2Seg h userExt L1 L2) :
    SDRest1Seg h userExt L1 L2 := by
  intro K mc os sb soff dw dictB dictOff dlen w hlib htc hdw hent hsb_not hni hai hti hrd hdisj hw hg hret
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have hsZ := Zlib.Proof.typedCell_to_structAt_zStream h htc
  have hsS := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hdw.1
  obtain ⟨ad, had⟩ := hdw.1.2.2.2.2.2.2.1
  have had_rf := dapi_readField_u64td (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) (nm := "uLong")
    hok_s rfl rfl rfl had
  have hsb_st : sb ≠ dw.stBid := fun e => hsb_not (by rw [e]; simp [DeflateWitness.ownedList])
  rw [show (sdRestAnn L1 L2).drop 2 = ((sdRestAnn L1 L2).drop 2).headD (.block []) :: ((sdRestAnn L1 L2).drop 3).headD (.block []) ::
    ((sdRestAnn L1 L2).drop 4).headD (.block []) :: ((sdRestAnn L1 L2).drop 5) from rfl]
  generalize hR : (sdRestAnn L1 L2).drop 5 = R
  dsimp only [sdRestAnn, sdRestC, sdBodyList, deflateTU_fn_deflateSetDictionary, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD, sdRegsW]
  refine vcStmtListGen_if_join (fun s' => s'.regs = sdRegsW dw.stBid (.ptr dictB dictOff) dlen (.ptr sb soff)
      (BitVec.ofInt IntKind.i32.bits w) ∧ s'.stack = [] ∧ s'.os = os ∧
      (∃ ad', readNatField? prog.tags s'.mem (.ptr sb soff) "z_stream_s" "adler" = some ad') ∧
      ∃ mR, ROExt mc mR ∧ MemMutRange mR s'.mem sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8)) ?_ ?_
  · dapi_steps
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    rotate_left
    · first
        | exact ⟨⟨ad, had⟩, mc, ROExt.refl _, MemMutRange.refl _ _ _ _⟩
        | exact ⟨rfl, ⟨ad, had⟩, mc, ROExt.refl _, MemMutRange.refl _ _ _ _⟩
        | exact ⟨rfl, rfl, ⟨ad, had⟩, mc, ROExt.refl _, MemMutRange.refl _ _ _ _⟩
        | exact ⟨rfl, rfl, rfl, ⟨ad, had⟩, mc, ROExt.refl _, MemMutRange.refl _ _ _ _⟩
    try rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt (x := "strm") (fld := "adler") rfl (by decide) List.not_mem_nil
      rfl rfl hsZ (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) rfl (by decide) ?_
    rw [vcExprR_call_mk]
    dapi_steps
    rw [h.base.gEnv_lookup_none "adler32" (by decide),
      (show Sem.enumConst? prog.tags "adler32" = none by
        rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
      Zlib.Proof.prog_fnProtos_adler32 h.base]; dsimp only
    change match (sdSpecs h userExt).toContracts "adler32" with | none => False | some spec => _
    rw [sdSpecs_adler]; dsimp only [CallSpec.toCallContract]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold vcCallArgs
    refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
      (by zlib_schema_field_tac) (by decide) had_rf ?_
    dapi_steps
    have hco : Sem.coerceCallArgs mc (adler32_vcTermSpec (ext := zlibExt userExt) h.base).paramTys
        (adler32_vcTermSpec (ext := zlibExt userExt) h.base).variadic
        [(.int .u64 (BitVec.ofNat IntKind.u64.bits ad), .typedef "uLong" (.int .u64)),
         (.ptr dictB dictOff, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
         (.int .u32 dlen, .typedef "uInt" (.int .u32))] =
        some [.int .u64 (BitVec.ofNat IntKind.u64.bits ad), .ptr dictB dictOff, .int .u32 dlen] := by
      have hp_a : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).paramTys = [.typedef "uLong" (.int .u64),
          .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), .typedef "uInt" (.int .u32)] := rfl
      have hv_a : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).variadic = false := rfl
      rw [hp_a, hv_a]
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
        IntKind.bits]
      refine ⟨?_, ?_⟩
      · congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
      · congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt dlen.isLt
    erw [hco]; dsimp only
    refine ⟨⟨_, .ptr dictB dictOff, dlen, rfl, Or.inr ⟨_, _, rfl⟩, fun h1 => dapi_readable_one hrd (Nat.le_of_eq h1.symm),
      fun _ => Or.inr (Or.inr hrd)⟩, ?_⟩
    rintro rv m7 os' ⟨rfl, hro, bv, rfl⟩
    refine (hsZ.of_roExt hro).vc_write_match (fld := "adler")
      (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (vcPureCast_uLong_self bv) ?_
    refine ⟨⟨_, rfl⟩, fun m8 _ hs8 hmut8 => ?_⟩
    have hadl8 : readNatField? prog.tags m8 (.ptr sb soff) "z_stream_s" "adler" = some bv.toNat := by
      have hrv := hs8.readField (fld := "adler") (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) rfl
        (by vc_field_vals_tac)
      have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "adler" = some (96, .typedef "uLong" (.int .u64)) := by
        have hf : zStreamSchema.field? "adler" = some ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩ := rfl
        have := hok_s.fieldLayoutSome _ (StructSchema.field?_mem hf).1
        rw [(StructSchema.field?_mem hf).2] at this; exact this
      have hrf : readField? prog.tags m8 (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv) := by
        unfold readField?; rw [hfl]; exact hrv
      unfold readNatField?; rw [hrf]; rfl
    dapi_steps
    dsimp only [kJoinOf]
    exact ⟨rfl, rfl, rfl, ⟨_, hadl8⟩, m7, hro, hmut8⟩
  · rintro ⟨r', stk', m1, os1⟩ ⟨hr', hstk', hos', hadl1, mR, hro, hmut1⟩
    dsimp only at hr' hstk' hos' hmut1 hadl1
    subst hr' hstk' hos'
    subst hR
    have hsS1 := (hsS.of_roExt hro).of_blocks_eq (hmut1.2.1 _ (Ne.symm hsb_st))
    dsimp only [sdRegsW]
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt (x := "s") (fld := "wrap") rfl (by decide) List.not_mem_nil
      rfl rfl hsS1 (fd := dcFd "wrap") rfl (by decide) ?_
    dapi_steps
    refine hsS1.vc_write_match (fld := "wrap") (fd := dcFd "wrap") rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (rv := .int .i32 0) rfl ?_
    refine ⟨⟨_, rfl⟩, fun m2 _ hsS2 hmut2 => ?_⟩
    dsimp only
    exact hr2 K mc _ sb soff dw dictB dictOff dlen w mR m1 m2 hlib htc hdw hent hsb_not hni hai hti hrd hdisj hw hg
      hro hmut1 hadl1 hmut2 hsS2 hret

theorem deflateSetDictionary_safe_of_rest2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hr2 : SDRest2Seg h userExt L1 L2) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_rest1 h (sdRest1Seg_of_rest2 h userExt hr2)

end Zlib.Proof.DeflateApi
