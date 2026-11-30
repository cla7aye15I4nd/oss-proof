import Zlib.Proof.Deflate.Reset.KeepEntry

/-!
# `deflateResetKeep` body: `status` assignment (`Zlib.Proof.DeflateResetKeepStatus`)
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

/-- Remaining obligation of `deflateResetKeep` after the `status` assignment. -/
def RKSeg3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    (∀ x ∈ w1, x = "data_type" ∨ x = "msg" ∨ x = "total_in" ∨ x = "total_out") →
    (∀ x ∈ w2, x = "pending" ∨ x = "pending_out" ∨ x = "wrap" ∨ x = "status") →
    RKVals1 v1 dw.stBid → RKVals2 v2 dw.pbufBid →
    v2 "wrap" = some (.int .i32 (BitVec.ofInt 32 wv)) → wv = (if w0 < 0 then -w0 else w0) →
    v2 "status" = some (.int .i32 (BitVec.ofInt 32 st)) → st = (if wv = 2 then 57 else 42) →
    (∀ m', FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os [.ptr sb soff] (.int .i32 0) m' os →
      k.onReturn (.int .i32 0) m' os) →
    vcStmtListGen true prog zlibPointerConfig (deflateResetKeepSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := rkRegs sb soff dw.stBid, stack := [], mem := m6, os := os } rkRest2.tail

theorem rkSeg2_of_seg3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hseg3 : RKSeg3 h userExt) :
    RKSeg2 h userExt := by
  intro m mc m6 os sb soff dw k v1 v2 w1 w2 w0 wv hlib htc halloc hsb hfresh hmu hlibc r_w0 rk hw1 hw2
    hv_st hv_pb hv_wrap hwv hk
  obtain ⟨w', r', hlo, hhi⟩ := halloc.2.2.2.1
  have hw0 : w0 = w' := Option.some.inj (r_w0.symm.trans
    ((readIntField?_congr_block prog.tags (hmu.2 dw.stBid)).trans r'))
  subst w'
  have hwvlo : -2 ≤ wv := by rw [hwv]; split <;> omega
  have hwvhi : wv ≤ 2 := by rw [hwv]; split <;> omega
  rw [rkRest2]; dsimp only [rkRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk.sh.s2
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
  have hw2' : ∀ x ∈ "status" :: w2, x = "pending" ∨ x = "pending_out" ∨ x = "wrap" ∨ x = "status" := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · rcases hw2 x hx' with e | e | e <;> simp [e]
  by_cases hw : wv = 2
  · rw [Zlib.Proof.TreesCore.cmpOrd_eq_true hw]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcExprR_lit_mk]
    rk_eq2 rk , "status"
    intro m7 rk7
    dsimp only
    exact hseg3 m mc m7 os sb soff dw k _ _ _ _ w0 wv 57 hlib htc halloc hsb hfresh hmu hlibc r_w0 rk7 hw1 hw2'
      hv_st (hv_pb.set _ (by decide) (by decide) (by decide))
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_wrap) hwv
      (by rw [FieldVals.set_self]; rfl) (by simp [hw]) hk
  · rw [Zlib.Proof.TreesCore.cmpOrd_eq_false hw]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcExprR_lit_mk]
    rk_eq2 rk , "status"
    intro m7 rk7
    dsimp only
    exact hseg3 m mc m7 os sb soff dw k _ _ _ _ w0 wv 42 hlib htc halloc hsb hfresh hmu hlibc r_w0 rk7 hw1 hw2'
      hv_st (hv_pb.set _ (by decide) (by decide) (by decide))
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_wrap) hwv
      (by rw [FieldVals.set_self]; rfl) (by simp [hw]) hk

end Zlib.Proof
