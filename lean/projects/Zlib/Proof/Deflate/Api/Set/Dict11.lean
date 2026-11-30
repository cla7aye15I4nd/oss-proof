import Zlib.Proof.Deflate.Api.Set.Dict10
import Zlib.Proof.Deflate.StateInit

/-!
# `deflateSetDictionary`: the tail after the insert loop (`Zlib.Proof.DeflateApiSetDict11`)

`s->strstart += s->lookahead; s->block_start = (long)s->strstart; s->insert = s->lookahead;
s->lookahead = 0; s->match_length = s->prev_length = MIN_MATCH-1; s->match_available = 0;
strm->next_in = next; strm->avail_in = avail; s->wrap = wrap; return Z_OK;`

The exit predicate `SDExitC X` fixes the register file and the two struct views the tail needs; `X` is the
rest of the loop's exit facts. The VC mechanics of the tail are proved (`sdTailSeg_holds`); the
post (`DeflateStateInv`, `data_type`, rest slack, frame) from the field values is `SDTailPost X`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapi_pure_uInt (w : BitVec 32) :
    vcPureCast? (CTy.typedef "uInt" (CTy.int IntKind.u32)) (.int .u32 w) = some (.int .u32 w) := by
  show some (Val.int .u32 (BitVec.ofInt 32 (w.toNat : Int))) = _
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dapi_bv_u32_rt (x : BitVec 32) : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 x) = x := by
  show BitVec.ofInt 32 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def sdRegsY (stBid : BlockId) (dictPtr : Val) (dlen : BitVec IntKind.u32.bits) (strmPtr : Val)
    (w : BitVec IntKind.i32.bits) (availV nextV strV nV : Val) : RegEnv :=
  [("next", nextV, (CTy.int IntKind.u8).const_.ptr),
   ("avail", availV, .int .u32), ("wrap", .int .i32 w, .int .i32),
   ("n", nV, .typedef "uInt" (.int .u32)),
   ("str", strV, .typedef "uInt" (.int .u32)),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("dictLength", .int .u32 dlen, .typedef "uInt" (.int .u32)),
   ("dictionary", dictPtr, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
   ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

/-- Extra loop-exit facts (parameters `mc os sb soff dw av nv w` and the exit memory). -/
abbrev SDExitX : Type :=
  Mem → OSState → BlockId → Int64 → DeflateWitness → Nat → Val → Int → Mem → Prop

/-- Exit predicate of the insert loop: register file, the struct views and bounds the tail uses, and `X`. -/
def SDExitC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (X : SDExitX) : SDExitT :=
  fun mc os sb soff dw av nv w s' =>
    ∃ (dictV : Val) (dlenV : BitVec IntKind.u32.bits) (strV nV : Val) (m' : Mem) (la ss : Nat),
      s' = { regs := sdRegsY dw.stBid dictV dlenV (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w)
               (.int .u32 (BitVec.ofNat IntKind.u32.bits av)) nv strV nV,
             stack := [], mem := m', os := os } ∧
      LibGlobalsOk prog gEnv m0 os0 m' os ∧ sb ≠ dw.stBid ∧
      StructAt prog.tags m' dw.stBid 0 internalStateSchema true
        ((FieldVals.empty.set "lookahead" (.int .u32 (BitVec.ofNat 32 la))).set "strstart"
          (.int .u32 (BitVec.ofNat 32 ss))) ∧
      StructAt prog.tags m' sb soff zStreamSchema true FieldVals.empty ∧
      la < 3 ∧ ss + la < 2 ^ 31 ∧ (nv = .null ∨ ∃ pb po, nv = .ptr pb po) ∧
      X mc os sb soff dw av nv w m'

/-- Field values of the `deflate_state` view after the six state writes of the tail. -/
def sdTailVals6 (la ss : Nat) : FieldVals :=
  ((((((((FieldVals.empty.set "lookahead" (Val.int IntKind.u32 (BitVec.ofNat 32 la))).set "strstart"
    (Val.int IntKind.u32 (BitVec.ofNat 32 ss))).set
    "strstart" (Val.int IntKind.u32 (BitVec.ofNat 32 ss + BitVec.ofNat 32 la))).set
    "block_start"
    (Sem.ofIntCast IntKind.i64 (valIntNum IntKind.i64 (BitVec.ofInt IntKind.i64.bits
      (valIntNum IntKind.u32 (BitVec.ofNat 32 ss + BitVec.ofNat 32 la)))))).set
    "insert" (Val.int IntKind.u32 (BitVec.ofNat 32 la))).set
    "lookahead" (Val.int IntKind.u32 (BitVec.ofInt IntKind.i32.bits 0))).set
    "prev_length"
    (Val.int IntKind.u32 (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt -
      BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt))).set
    "match_length"
    (Sem.ofIntCast IntKind.u32 (valIntNum IntKind.u32 (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt -
      BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt)))).set
    "match_available" (Sem.ofIntCast IntKind.i32 (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)))

/-- The tail's post: from the loop-exit facts and the write effects of the tail, the frozen post
(`LibGlobalsOk` and `SetDictMutPost`: `DeflateStateInv`, `data_type`, rest slack, local effect). -/
def SDTailPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (X : SDExitX) : Prop :=
  ∀ (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (av : Nat) (nv : Val) (w : Int)
    (m' : Mem) (la ss : Nat) (mF mA mB mC : Mem),
    LibGlobalsOk prog gEnv m0 os0 m' os → sb ≠ dw.stBid →
    StructAt prog.tags m' sb soff zStreamSchema true FieldVals.empty →
    StructAt prog.tags m' dw.stBid 0 internalStateSchema true
      ((FieldVals.empty.set "lookahead" (.int .u32 (BitVec.ofNat 32 la))).set "strstart"
        (.int .u32 (BitVec.ofNat 32 ss))) →
    la < 3 → ss + la < 2 ^ 31 → (nv = .null ∨ ∃ pb po, nv = .ptr pb po) → X mc os sb soff dw av nv w m' →
    SymHeap1B prog.tags m' os mF os dw.stBid 0 internalStateSchema (sdTailVals6 la ss)
      ["match_available", "match_length", "prev_length", "lookahead", "insert", "block_start", "strstart"] →
    MemMutRange mF mA sb (soff.toInt.toNat + 0) (soff.toInt.toNat + 0 + 8) →
    StructAt prog.tags mA sb soff zStreamSchema true (FieldVals.empty.set "next_in" nv) →
    MemMutRange mA mB sb (soff.toInt.toNat + 8) (soff.toInt.toNat + 8 + 4) →
    StructAt prog.tags mB sb soff zStreamSchema true
      ((FieldVals.empty.set "next_in" nv).set "avail_in" (.int .u32 (BitVec.ofNat IntKind.u32.bits av))) →
    MemMutRange mB mC dw.stBid ((0 : Int64).toInt.toNat + (dcFd "wrap").off)
      ((0 : Int64).toInt.toNat + (dcFd "wrap").off + (dcFd "wrap").sz) →
    StructAt prog.tags mC dw.stBid 0 internalStateSchema true
      ((sdTailVals6 la ss).set "wrap" (Sem.ofIntCast IntKind.i32 (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits w)))) →
    LibGlobalsOk prog gEnv m0 os0 mC os ∧ SetDictMutPost prog gEnv mc os (.ptr sb soff) mC

set_option hygiene false in
local macro "sdt_eq_step " shb:ident " , " fld:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide) | (intro _p _hp; cases _hp))
  focus (first | exact dapi_pure_uInt _ | rfl | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl))
  focus (simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)
  clear $shb; intro m_cur $shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 40000000 in
theorem sdTail_mech {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (X : SDExitX)
    (hpost : SDTailPost prog gEnv m0 os0 X) (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (av : Nat) (nv : Val) (w : Int) (s' : SymState)
    (hE : SDExitC prog gEnv m0 os0 X mc os sb soff dw av nv w s')
    (hret : ∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      SetDictMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) :
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) K s'
      ((sdRestAnn sdLA0 sdLA0).drop 11) := by
  obtain ⟨dictV, dlenV, strV, nV, m', la, ss, rfl, hlib, hsb_st, hsS, hsZ, hla, hss, hnv, hX⟩ := hE
  have shb := SymHeap1B.init (os := os) hsS
  dsimp only [sdRestAnn, sdRestC, sdBodyList, deflateTU_fn_deflateSetDictionary, annotateCStmtAux,
    annotateCStmtListAux, List.drop, sdCfg, sdRegsY]
  -- 1. `s->strstart += s->lookahead;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  shb_read_fld shb
  refine SymHeap1B.vc_assign_compound shb "strstart"
    (haddr := by first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
    (hbin := ?_)
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [dapi_bv_u32_rt, dapi_bv_u32_rt]
  refine vcCast_of_pure (dapi_pure_uInt _) ⟨⟨_, rfl⟩, ?_⟩
  clear shb; intro m_cur shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  -- 2. `s->block_start = (long)s->strstart;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  rw [vcExprR_cast_mk]
  shb_read_fld shb
  refine vcCast_of_pure rfl ?_
  sdt_eq_step shb , "block_start"
  -- 3. `s->insert = s->lookahead;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  shb_read_fld shb
  sdt_eq_step shb , "insert"
  -- 4. `s->lookahead = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]
  sdt_eq_step shb , "lookahead"
  -- 5. `s->match_length = s->prev_length = MIN_MATCH - 1;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  refine vcExprR_assign_arrow_var_structAt rfl shb.sh.sAt (by decide) (by decide) rfl rfl (by deflate_schema_field_tac) ?_
  rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  simp only [IntKind.signed, ↓reduceIte, IntKind.inRange, valIntNum]
  refine ⟨by decide, ?_⟩
  sdt_eq_step shb , "prev_length"
  apply shb_vc_assign_eq shb "match_length"
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (intro _p _hp; rcases _hp with _ | ⟨_, _hp⟩
         · first | (right; left; dsimp only; decide) | (right; right; dsimp only; decide)
         · cases _hp)
  focus (first | rfl | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl))
  focus (first | exact ⟨_, rfl⟩ | (simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩))
  clear shb; intro m_cur shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  -- 6. `s->match_available = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; shb_write_lhs shb; unfold vcExprR; dsimp only [Sem.ofIntCast]
  sdt_eq_step shb , "match_available"
  have hsz_next : zStreamSchema.field? "next_in" =
      some ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩ := rfl
  have hsz_avail : zStreamSchema.field? "avail_in" = some ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
  have hsb_eq : m_cur.blocks sb = m'.blocks sb := by
    obtain ⟨bz, hbz⟩ := hsZ.blk_some
    exact shb.sh.eff.2.2.1 sb (by rw [hbz]; rfl)
      (fun ⟨r, hr, hrb⟩ => by simp at hr; subst hr; exact hsb_st hrb.symm) id id
  have hsZc := hsZ.of_blocks_eq hsb_eq
  rcases hnv with rfl | ⟨pb, po, rfl⟩
  all_goals
    -- 7. `strm->next_in = next;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt (x := "strm") (fld := "next_in") rfl (by decide)
      List.not_mem_nil rfl rfl hsZc hsz_next (by decide) ?_
    rw [vcExprR_var_mk]
    simp only [List.lookup, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    try dsimp only
    refine hsZc.vc_write_match (fld := "next_in") hsz_next (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure rfl ?_
    refine ⟨by first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩, fun mA _ hsA hmA => ?_⟩
    try dsimp only
    -- 8. `strm->avail_in = avail;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt (x := "strm") (fld := "avail_in") rfl (by decide)
      List.not_mem_nil rfl rfl hsA hsz_avail (by decide) ?_
    rw [vcExprR_var_mk]
    simp only [List.lookup, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    try dsimp only
    refine hsA.vc_write_match (fld := "avail_in") hsz_avail (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (dapi_pure_uInt _) ?_
    refine ⟨⟨_, rfl⟩, fun mB _ hsB hmB => ?_⟩
    try dsimp only
    -- 9. `s->wrap = wrap;`
    have hsC := shb.sh.sAt.of_blocks_eq ((hmB.2.1 _ (Ne.symm hsb_st)).trans (hmA.2.1 _ (Ne.symm hsb_st)))
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt (x := "s") (fld := "wrap") rfl (by decide)
      List.not_mem_nil rfl rfl hsC (fd := dcFd "wrap") rfl (by decide) ?_
    rw [vcExprR_var_mk]
    simp only [List.lookup, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    try dsimp only
    refine hsC.vc_write_match (fld := "wrap") (fd := dcFd "wrap") rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure rfl ?_
    refine ⟨⟨_, rfl⟩, fun mC _ hsCC hmC => ?_⟩
    try dsimp only
    -- 10. `return Z_OK;`
    rw [vcStmtListGen_singleton_mk]
    dapi_steps
    obtain ⟨hlC, hmpC⟩ := hpost mc os sb soff dw av _ w m' la ss m_cur mA mB mC hlib hsb_st hsZ hsS hla hss
      (by first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩) hX shb hmA hsA hmB hsB hmC hsCC
    exact hret _ _ hlC hmpC

theorem sdTailSeg_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (X : SDExitX)
    (hpost : SDTailPost prog gEnv m0 os0 X) : SDTailSeg h userExt (SDExitC prog gEnv m0 os0 X) :=
  fun K mc os sb soff dw av nv w s' hE hret => sdTail_mech h userExt X hpost K mc os sb soff dw av nv w s' hE hret

/-- `deflateSetDictionary_safe` from the insert loop (to the concrete exit predicate `SDExitC X`) and the
tail's post `SDTailPost X`. -/
theorem deflateSetDictionary_safe_of_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hs : ∃ (L1 L2 : LoopAnn) (X : SDExitX),
      SDLoopSeg h userExt L1 L2 (SDExitC prog gEnv m0 os0 X) ∧ SDTailPost prog gEnv m0 os0 X) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract := by
  obtain ⟨L1, L2, X, hl, hp⟩ := hs
  exact deflateSetDictionary_safe_of_loopTail h ⟨L1, L2, _, hl, sdTailSeg_holds h userExt X hp⟩

end Zlib.Proof.DeflateApi
