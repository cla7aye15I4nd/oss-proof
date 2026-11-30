import Zlib.Proof.Deflate.Reset.KeepStatus

/-!
# `deflateResetKeep` body: `strm->adler` assignment (`Zlib.Proof.DeflateResetKeepAdler`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "lk_simp" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "cast_tac" : tactic => `(tactic|
  first
  | rfl
  | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]))

local macro "typed_tac" : tactic => `(tactic|
  (simp only [ValScalarTyped, CTy.unqual]
   first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro))

set_option hygiene false in
local macro "rk_eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply RKH.vc_eq1 $sh $fld
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (first
    | (intro _ hp; cases hp; done)
    | (intro _p _hp; simp only [List.mem_singleton] at _hp; subst _hp; dsimp only; right; right
       rw [mh_off_dr hsoff0 hsoffhi (by decide), mh_off_dr hsoff0 hsoffhi (by decide)]; omega))
  focus exact hsoff0
  focus decide
  focus cast_tac
  focus typed_tac))

local macro "rk_eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply RKH.vc_eq2 $sh $fld
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (first
    | (intro _ hp; cases hp; done)
    | (intro _p _hp; simp only [List.mem_singleton] at _hp; subst _hp; dsimp only; right; decide))
  focus decide
  focus cast_tac
  focus typed_tac))

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])


local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

theorem RKH.step_roExt {tags : TypeEnv} {mI m m' : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {stBid : BlockId} {v1 v2 : FieldVals} {w1 w2 : List String}
    (sh : RKH tags mI os m sb soff stBid v1 w1 v2 w2) (hro : ROExt m m') :
    RKH tags mI os m' sb soff stBid v1 w1 v2 w2 :=
  ⟨sh.sh.step_roExt hro, sh.p1.trans (PreservesOutsideRange.of_blocks_eq (hro.2.1 sb sh.sh.s1.lt_nextBlock)),
   sh.k2.trans (KeepRange.of_blocks_eq (hro.2.1 stBid sh.sh.s2.lt_nextBlock))⟩

theorem RKH.libGlobalsOk {prog : Prog} {gEnv : Env} {m0 mI m : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {stBid : BlockId} {v1 v2 : FieldVals} {w1 w2 : List String}
    (sh : RKH prog.tags mI os m sb soff stBid v1 w1 v2 w2)
    (hlib : LibGlobalsOk prog gEnv m0 os0 mI os)
    (hsrw : ∃ blk, mI.blocks sb = some blk ∧ blk.perm = .rw)
    (hstrw : ∃ blk, mI.blocks stBid = some blk ∧ blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m os := by
  refine LocalEffect.to_libGlobalsOk hlib sh.sh.eff (fun x hm0x hne => ⟨?_, id, id⟩)
  rintro ⟨r, hr, hrx⟩
  obtain ⟨blk0, hblk0⟩ := Option.isSome_iff_exists.mp hm0x
  have hro0 := hlib.2.1.1 x blk0 hblk0 hne
  have hm_x := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> dsimp only at hrx <;> subst hrx
  · obtain ⟨b, hb, hp⟩ := hsrw; rw [hb] at hm_x; cases hm_x; rw [hp] at hro0; cases hro0.1
  · obtain ⟨b, hb, hp⟩ := hstrw; rw [hb] at hm_x; cases hm_x; rw [hp] at hro0; cases hro0.1

/-- Remaining obligation of `deflateResetKeep` after the `adler` assignment. -/
def RKSeg4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m mc m6 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (k : ContPost)
    (v1 v2 : FieldVals) (w1 w2 : List String) (w0 wv st : Int),
    LibGlobalsOk prog gEnv m0 os0 m os →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateAllocInv prog.tags m (.ptr sb soff) dw →
    sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList →
    MemBlocksUnchanged m mc →
    LibGlobalsOk prog gEnv m0 os0 mc os →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w0 →
    RKH prog.tags mc os m6 sb soff dw.stBid v1 w1 v2 w2 →
    (∀ x ∈ w1, x = "data_type" ∨ x = "msg" ∨ x = "total_in" ∨ x = "total_out" ∨ x = "adler") →
    (∃ ad, v1 "adler" = some (.int .u64 ad)) →
    (∀ x ∈ w2, x = "pending" ∨ x = "pending_out" ∨ x = "wrap" ∨ x = "status") →
    RKVals1 v1 dw.stBid → RKVals2 v2 dw.pbufBid →
    v2 "wrap" = some (.int .i32 (BitVec.ofInt 32 wv)) → wv = (if w0 < 0 then -w0 else w0) →
    v2 "status" = some (.int .i32 (BitVec.ofInt 32 st)) → st = (if wv = 2 then 57 else 42) →
    (∀ m', FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os [.ptr sb soff] (.int .i32 0) m' os →
      k.onReturn (.int .i32 0) m' os) →
    vcStmtListGen true prog zlibPointerConfig (deflateResetKeepSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := rkRegs sb soff dw.stBid, stack := [], mem := m6, os := os } rkRest2.tail.tail

theorem rkSeg3_of_seg4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hseg4 : RKSeg4 h userExt) :
    RKSeg3 h userExt := by
  intro m mc m6 os sb soff dw k v1 v2 w1 w2 w0 wv st hlib htc halloc hsb hfresh hmu hlibc r_w0 rk hw1 hw2
    hv_st hv_pb hv_wrap hwv hv_stat hst hk
  obtain ⟨w', r', hlo, hhi⟩ := halloc.2.2.2.1
  have hw0 : w0 = w' := Option.some.inj (r_w0.symm.trans
    ((readIntField?_congr_block prog.tags (hmu.2 dw.stBid)).trans r'))
  subst w'
  have hwvlo : -2 ≤ wv := by rw [hwv]; split <;> omega
  have hwvhi : wv ≤ 2 := by rw [hwv]; split <;> omega
  have hsoff0 : 0 ≤ soff.toInt := by
    rcases htc with ⟨_, _, sblk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hsoffhi : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨sblk, hsblk, _, hin, _⟩ := (typedCell_to_structAt_zStream h htc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := sblk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  have hsrw : ∃ blk, mc.blocks sb = some blk ∧ blk.perm = .rw := by
    rcases htc with ⟨_, _, sblk, hp, hsblk, hperm, _⟩; cases hp; exact ⟨sblk, (hmu.2 sb).trans hsblk, hperm⟩
  have hstrw : ∃ blk, mc.blocks dw.stBid = some blk ∧ blk.perm = .rw := by
    obtain ⟨b0, hb0, _, hp0, _⟩ := halloc.2.1.2.2.2.1; exact ⟨b0, (hmu.2 _).trans hb0, hp0⟩
  have hlib6 := rk.libGlobalsOk hlibc hsrw hstrw
  have hsym_ad : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).sym = "adler32" := rfl
  have hsym_cr : (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).sym = "crc32" := rfl
  have hsym_tr : (Zlib.Proof.TreesBuild.trInitSpec h userExt).spec.sym = "_tr_init" :=
    (Zlib.Proof.TreesBuild.trInitSpec h userExt).sym_eq
  have hctr_cr : (deflateResetKeepSpecs h userExt).toContracts "crc32" =
      some (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).toCallContract := by
    dsimp only [deflateResetKeepSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_tr]; decide),
      ← hsym_cr, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_ad : (deflateResetKeepSpecs h userExt).toContracts "adler32" =
      some (adler32_vcTermSpec (ext := zlibExt userExt) h.base).toCallContract := by
    dsimp only [deflateResetKeepSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_tr]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_cr]; decide), ← hsym_ad, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hw1' : ∀ x ∈ "adler" :: w1,
      x = "data_type" ∨ x = "msg" ∨ x = "total_in" ∨ x = "total_out" ∨ x = "adler" := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · rcases hw1 x hx' with e | e | e | e <;> simp [e]
  rw [rkRest2]; dsimp only [List.tail, rkRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk.sh.s1
  rw [vcExprR_cond_mk, vcExprR_binary_mk]
  rd_arrow rk.sh.s2 , hv_wrap
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt 32 wv))) = wv from
      vi32_rt_dr wv hwvlo hwvhi,
    show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 2))) = 2
      by decide]
  by_cases hw : wv = 2
  · rw [Zlib.Proof.TreesCore.cmpOrd_eq_true hw]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl crc32_not_global crc32_not_enum
      (Zlib.Proof.prog_fnProtos_crc32 h.base) ?_
    dsimp only [CTy.unqual]; rw [hctr_cr]; dsimp only [CallSpec.toCallContract]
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
    have hco_cr : Sem.coerceCallArgs m6 (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).paramTys
        (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).variadic
        [(Sem.ofIntCast .i64 0, .int .i64), (Sem.ofIntCast .i32 0, .int .i32), (Sem.ofIntCast .i32 0, .int .i32)] =
        some [.int .u64 0, .null, .int .u32 0] := by
      rw [hp_c, hv_c]
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    rw [hco_cr]; dsimp only
    refine ⟨crc32Pre_of_baseInv h.base hlib6.2.2 (Or.inl rfl) (Or.inl rfl), ?_⟩
    rintro rv_cr m7 os7 ⟨rfl, hro7, bv_cr, rfl⟩
    have rk7 := rk.step_roExt hro7
    apply RKH.vc_eq1 rk7 "adler"
    focus deflate_schema_field_tac
    focus rfl
    focus rfl
    focus decide
    focus (intro _ hp; cases hp; done)
    focus exact hsoff0
    focus decide
    focus exact vcPureCast_uLong_self bv_cr
    focus typed_tac
    intro m8 rk8
    dsimp only
    exact hseg4 m mc m8 _ sb soff dw k _ _ _ _ w0 wv st hlib htc halloc hsb hfresh hmu hlibc r_w0 rk8 hw1'
      ⟨_, FieldVals.set_self _ _ _⟩ hw2 (hv_st.set _ (by decide) (by decide) (by decide) (by decide) (by decide))
      hv_pb hv_wrap hwv hv_stat hst hk
  · rw [Zlib.Proof.TreesCore.cmpOrd_eq_false hw]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl adler32_not_global adler32_not_enum
      (Zlib.Proof.prog_fnProtos_adler32 h.base) ?_
    dsimp only [CTy.unqual]; rw [hctr_ad]; dsimp only [CallSpec.toCallContract]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold vcCallArgs; rw [vcExprR_lit_mk]
    unfold vcCallArgs; rw [vcExprR_lit_mk]
    unfold vcCallArgs; rw [vcExprR_lit_mk]
    unfold vcCallArgs
    dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
    have hp_a : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).paramTys =
        [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
         .typedef "uInt" (.int .u32)] := rfl
    have hv_a : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).variadic = false := rfl
    have hco_ad : Sem.coerceCallArgs m6 (adler32_vcTermSpec (ext := zlibExt userExt) h.base).paramTys
        (adler32_vcTermSpec (ext := zlibExt userExt) h.base).variadic
        [(Sem.ofIntCast .i64 0, .int .i64), (Sem.ofIntCast .i32 0, .int .i32), (Sem.ofIntCast .i32 0, .int .i32)] =
        some [.int .u64 0, .null, .int .u32 0] := by
      rw [hp_a, hv_a]
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    rw [hco_ad]; dsimp only
    refine ⟨⟨0, .null, 0, rfl, Or.inl rfl, fun h1 => absurd h1 (by decide), fun _ => Or.inl rfl⟩, ?_⟩
    rintro rv_cr m7 os7 ⟨rfl, hro7, bv_cr, rfl⟩
    have rk7 := rk.step_roExt hro7
    apply RKH.vc_eq1 rk7 "adler"
    focus deflate_schema_field_tac
    focus rfl
    focus rfl
    focus decide
    focus (intro _ hp; cases hp; done)
    focus exact hsoff0
    focus decide
    focus exact vcPureCast_uLong_self bv_cr
    focus typed_tac
    intro m8 rk8
    dsimp only
    exact hseg4 m mc m8 _ sb soff dw k _ _ _ _ w0 wv st hlib htc halloc hsb hfresh hmu hlibc r_w0 rk8 hw1'
      ⟨_, FieldVals.set_self _ _ _⟩ hw2 (hv_st.set _ (by decide) (by decide) (by decide) (by decide) (by decide))
      hv_pb hv_wrap hwv hv_stat hst hk

end Zlib.Proof
