import Zlib.Proof.Deflate.Api.Set.Dict7
import Zlib.Proof.Deflate.Api.Copy.Copy23

/-!
# `deflateSetDictionary`: saving / redirecting the input and the first `fill_window`
(`Zlib.Proof.DeflateApiSetDict8`)

`avail = strm->avail_in; next = strm->next_in; strm->avail_in = dictLength;
strm->next_in = (z_const Bytef *)dictionary; fill_window(s);` against `fillWindowSpecStrong`.
The call mechanics are proved; establishing `FillWindowPre` at the call (after the oversize branch and the
two field writes) is the named hypothesis `SDWinInv`. Everything after the call (the insert loop and the
tail) is the named hypothesis `SDRest4Seg`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

variable {L1 L2 : LoopAnn}

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def sdRegsX (stBid : BlockId) (dictPtr : Val) (dlen : BitVec IntKind.u32.bits) (strmPtr : Val)
    (w : BitVec IntKind.i32.bits) (availV nextV : Val) : RegEnv :=
  [("next", nextV, (CTy.int IntKind.u8).const_.ptr),
   ("avail", availV, .int .u32), ("wrap", .int .i32 w, .int .i32),
   ("n", .undef, .typedef "uInt" (.int .u32)),
   ("str", .undef, .typedef "uInt" (.int .u32)),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("dictLength", .int .u32 dlen, .typedef "uInt" (.int .u32)),
   ("dictionary", dictPtr, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
   ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

def SDWinInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat),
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
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    SDOverPost prog.tags m2 m3 dw dictOff dictOff' dlen dlen' w wsize hsize →
    ∀ (mA m4 : Mem), MemMutRange m3 mA sb (soff.toInt.toNat + 8) (soff.toInt.toNat + 8 + 4) →
    MemMutRange mA m4 sb (soff.toInt.toNat + 0) (soff.toInt.toNat + 0 + 8) →
    StructAt prog.tags m4 sb soff zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 dlen')).set "next_in" (.ptr dictB dictOff')) →
    FillWindowPre prog gEnv m0 os0 m4 os [.ptr dw.stBid 0]

def SDRest4Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (L1 L2 : LoopAnn) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat) (mA m4 m5 : Mem) (av : Nat) (nv : Val),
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
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    SDOverPost prog.tags m2 m3 dw dictOff dictOff' dlen dlen' w wsize hsize →
    readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some av →
    readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some nv →
    MemMutRange m3 mA sb (soff.toInt.toNat + 8) (soff.toInt.toNat + 8 + 4) →
    MemMutRange mA m4 sb (soff.toInt.toNat + 0) (soff.toInt.toNat + 0 + 8) →
    StructAt prog.tags m4 sb soff zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 dlen')).set "next_in" (.ptr dictB dictOff')) →
    FillWindowPre prog gEnv m0 os0 m4 os [.ptr dw.stBid 0] →
    FrozenFillWindowPost prog gEnv m0 os0 m4 os [.ptr dw.stBid 0] .void m5 os →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      SetDictMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := sdRegsX dw.stBid (.ptr dictB dictOff') dlen' (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w)
          (.int .u32 (BitVec.ofNat IntKind.u32.bits av)) nv,
        stack := [], mem := m5, os := os } ((sdRestAnn L1 L2).drop 10)

theorem dapi_readVal_ptr_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {el : CTy} {v : Val}
    (hty : ty.unqual = .ptr el) (h : Sem.readVal tags m b off ty = some v) : v = .null ∨ ∃ pb po, v = .ptr pb po := by
  unfold Sem.readVal at h
  rw [hty] at h
  cases hb : m.blocks b with
  | none => simp [hb, bind, Option.bind] at h
  | some blk =>
    cases hal : Mem.isAligned blk off 8 <;> simp [hb, hal, guard, bind, Option.bind] at h
    cases hrb : m.readBytes b off 8 <;> simp [hrb] at h
    rename_i bs
    cases hd : Mem.decodePtr bs with
    | none => simp [hd] at h
    | some d =>
      cases d <;> simp [hd] at h
      · exact Or.inl h.symm
      · exact Or.inr ⟨_, _, h.symm⟩

theorem sdSpecs_fw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (sdSpecs h userExt).toContracts "fill_window" =
      some (fillWindowSpecStrong h userExt).spec.toCallContract := by
  have hs : (fillWindowSpecStrong h userExt).spec.sym = "fill_window" := (fillWindowSpecStrong h userExt).sym_eq
  dsimp only [sdSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by show "fill_window" ≠ "memset"; decide),
    ← hs, Zlib.Proof.SpecEnv.insert_self]; rfl

set_option maxHeartbeats 40000000 in
theorem sdRest3Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hwin : SDWinInv h userExt)
    (hr4 : SDRest4Seg h userExt L1 L2) : SDRest3Seg h userExt L1 L2 := by
  intro K mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize hlib htc hdw hent hsb_not hni hai
    hti hrd hdisj hw hg hro hmut1 hadl1 hmut2 hsS2 hws hhs hover hret
  have hwin4 := hwin mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize hlib htc
    hdw hent hsb_not hni hai hti hrd hdisj hw hg hro hmut1 hadl1 hmut2 hsS2 hws hhs hover
  have hok_s := zStreamLayoutOK_of_init h
  have hsb_st : sb ≠ dw.stBid := fun e => hsb_not (by rw [e]; simp [DeflateWitness.ownedList])
  have hsb_hd : sb ≠ dw.headBid := fun e => hsb_not (by rw [e]; simp [DeflateWitness.ownedList])
  obtain ⟨_, _, sblk, hsp, hsb0, hsrw, hsin, hsal⟩ := id htc
  cases hsp
  obtain ⟨blk1, hb1, hm1, hby1⟩ := hmut1.2.2 sblk ((hro.2.1 _ (mem_lt_nextBlock hsb0)).trans hsb0)
  have hsb2 : m2.blocks sb = some blk1 := (hmut2.2.1 _ hsb_st).trans hb1
  have hsb3 : m3.blocks sb = some blk1 := by
    rcases hover with ⟨_, rfl, _, _⟩ | ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, hcp⟩⟩
    · exact hsb2
    · exact hsb2
    · rw [hcp.2.1 _ (by rw [hsb2]; rfl) hsb_st hsb_hd]; exact hsb2
  have htc3 : TypedCell prog.tags m3 (.ptr sb soff) (.structTy "z_stream_s") :=
    dc_typedCell_of_metaEq htc hsb0 hsb3 hm1
  have hsZ3 := Zlib.Proof.typedCell_to_structAt_zStream h htc3
  -- `z_stream` fields below `adler` read the same at `m3`
  have rdZ : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd →
      (∀ e n, fd.ty.unqual ≠ .array e n) → fd.off + fd.sz ≤ 96 →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags mc (.ptr sb soff) "z_stream_s" fld := by
    intro fld fd hf hna hlt
    obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
    have hfl := hok_s.fieldLayoutSome fd hmem
    rw [hname] at hfl
    have hsz_fd := (hok_s.fieldSizesAligns fd hmem).1
    have hzs : sizeofTy prog.tags (CTy.structTy "z_stream_s") = 112 := hok_s.sizeEq
    rw [hzs] at hsin
    obtain ⟨hs0, hssz⟩ := inBounds_iff.mp hsin
    have hslt := sblk.sizeLt
    rw [ptrDiffLimit_val] at hslt
    unfold readField?
    rw [show (CTy.structTy "z_stream_s") = zStreamSchema.ty from rfl, hfl]
    dsimp only [bind, Option.bind]
    have es : (Int64.ofInt (soff.toInt + (fd.off : Int))).toInt = soff.toInt + fd.off :=
      int64_ofInt_toInt (by omega) (by omega)
    refine dapi_readVal_cross2 hsb0 hsb3 (fun al _ => by simp only [Mem.isAligned, hm1.2.2.2.2])
      (by rw [es]; omega) (by rw [es]; omega) (by rw [es, hsz_fd]; omega) (by rw [es, hsz_fd, hm1.1]; omega) hna ?_
    intro i hi
    rw [hsz_fd] at hi
    exact hby1 _ (by rw [es]; omega)
  obtain ⟨av, hav⟩ := hai
  obtain ⟨nv, hnv⟩ := hni
  have hav3 := (rdZ "avail_in" ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩ rfl (fun e n hh => by cases hh)
    (by decide)).trans (readField?_u32_of_readNatField? (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩)
      hok_s rfl rfl rfl hav)
  have hnv3 := (rdZ "next_in" ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩ rfl
    (fun e n hh => by cases hh) (by decide)).trans hnv
  have hnv_sh : nv = .null ∨ ∃ pb po, nv = .ptr pb po :=
    dapi_readVal_ptr_shape rfl (readVal_of_readField?_schema hok_s rfl rfl hnv)
  rw [show (sdRestAnn L1 L2).drop 5 = ((sdRestAnn L1 L2).drop 5).headD (.block []) :: ((sdRestAnn L1 L2).drop 6).headD (.block []) ::
    ((sdRestAnn L1 L2).drop 7).headD (.block []) :: ((sdRestAnn L1 L2).drop 8).headD (.block []) ::
    ((sdRestAnn L1 L2).drop 9).headD (.block []) :: ((sdRestAnn L1 L2).drop 10).headD (.block []) :: ((sdRestAnn L1 L2).drop 11) from rfl]
  generalize hR : (sdRestAnn L1 L2).drop 11 = R
  generalize hX : ((sdRestAnn L1 L2).drop 10).headD (.block []) = X
  dsimp only [sdRestAnn, sdRestC, sdBodyList, deflateTU_fn_deflateSetDictionary, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD, sdCfg]
  simp only [sdRegsW]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) hav3 ?_
  dapi_steps
  refine ⟨⟨_, rfl⟩, ?_⟩
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) hnv3 ?_
  dapi_steps
  have hsz_avail : zStreamSchema.field? "avail_in" = some ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
  have hsz_next : zStreamSchema.field? "next_in" =
      some ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩ := rfl
  rcases hnv_sh with rfl | ⟨pb, po, rfl⟩
  all_goals
    refine vcCast_of_pure rfl ?_
    refine ⟨by first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩, ?_⟩
    dapi_steps
    try rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt (x := "strm") (fld := "avail_in") rfl (by decide)
      List.not_mem_nil rfl rfl hsZ3 hsz_avail (by decide) ?_
    dapi_steps
    refine hsZ3.vc_write_match (fld := "avail_in") hsz_avail (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (rv := .int .u32 dlen') (by
      simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
        valIntNum, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]) ?_
    refine ⟨⟨_, rfl⟩, fun mA _ hsA hmA => ?_⟩
    try dsimp only
    try rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt (x := "strm") (fld := "next_in") rfl (by decide)
      List.not_mem_nil rfl rfl hsA hsz_next (by decide) ?_
    dapi_steps
    refine hsA.vc_write_match (fld := "next_in") hsz_next (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (rv := .ptr dictB dictOff') rfl ?_
    refine ⟨Or.inr ⟨_, _, rfl⟩, fun m4 _ hs4 hm4 => ?_⟩
    dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_fill_window ?_
    dsimp only [CTy.unqual]; rw [sdSpecs_fw h userExt]; dsimp only [CallSpec.toCallContract]
    refine ⟨(fillWindowSpecStrong h userExt).sym_eq.symm, (fillWindowSpecStrong h userExt).retTy_eq.symm,
      by rw [(fillWindowSpecStrong h userExt).paramTys_eq], (fillWindowSpecStrong h userExt).variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    try simp only [List.lookup, vcVarCont_some]
    try rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    try dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m4 (fillWindowSpecStrong h userExt).spec.paramTys
        (fillWindowSpecStrong h userExt).spec.variadic
        [(.ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr.decay)] =
        some [.ptr dw.stBid 0] := by
      rw [(fillWindowSpecStrong h userExt).paramTys_eq, (fillWindowSpecStrong h userExt).variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
    dsimp only [CTy.decay] at hco
    rw [hco]; dsimp only; rw [(fillWindowSpecStrong h userExt).pre_eq]
    have hpre4 := hwin4 mA m4 hmA hm4 hs4
    refine ⟨hpre4, ?_⟩
    intro rv m5 os5 hpo
    rw [(fillWindowSpecStrong h userExt).post_eq] at hpo
    have hrv : rv = .void := hpo.1.1.1
    have hos5 : os5 = os := hpo.1.1.2.1
    subst hrv os5
    subst hR hX
    exact hr4 K mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av _
      hlib htc hdw hent hsb_not ⟨_, hnv⟩ ⟨_, hav⟩ hti hrd hdisj hw hg hro hmut1 hadl1 hmut2 hsS2 hws hhs hover hav hnv hmA hm4 hs4 hpre4 hpo hret

end Zlib.Proof.DeflateApi
