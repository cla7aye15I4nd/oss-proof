import Zlib.Proof.Deflate.Api.Copy.Prev

/-!
# `deflateCopy` success path: the `prev` copy (`Zlib.Proof.DeflateApiCopy11`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.InflateInit

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option hygiene false in
local macro "pv_rd" : tactic => `(tactic| first
  | refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
      (by decide) hslid_rf ?_
  | refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
      (by decide) hss_rf ?_
  | refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
      (by decide) hins_rf ?_
  | refine vcExprR_arrow_var_structAt (x := "ds") (fld := "w_size") rfl (by decide) List.not_mem_nil rfl rfl hsB8
      (fd := dcFd "w_size") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_)

/-- `deflateCopy` success path after the partial `prev` copy. -/
def DCopyCont3Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 : Mem) (bW bP : BlockId) (cnt : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := dcRegs dw.stBid cBid sb soff db doff, stack := [], mem := m9, os := os } (dcContAnn.drop 5)

set_option maxHeartbeats 12000000 in
theorem dCopyCont2Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hc3 : DCopyCont3Seg h userExt) :
    DCopyCont2Seg h userExt := by
  intro K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 bW
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5
    hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hret
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, hst_rw, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsz, wmask, winSize, _, hws', _, _, _, hwb15, hwpow, _,
    hwin2, hwinp, hwinblk, hprvp, hprvblk, _, _, _, ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart,
    lookahead, prevLen, maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, _, _, _, _, hss, _, _, _,
    _, _, _, _, hins, hslid, hhw, hins_le, _, hhw_le, _, _, _, _, _, _, _, hslid01, _⟩⟩, _⟩ := hdw.1
  rw [r_ws] at hws'; injection hws' with e; subst e
  subst hbW
  -- frame for blocks of `mc` other than `db`
  have hl7 : DCLive mc m4 cBid [rvB, rvH, rvP, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  obtain ⟨stblk, hstb, _⟩ := hst_rw
  rw [show dcContAnn.drop 4 = (dcContAnn.drop 4).headD (.block []) :: (dcContAnn.drop 5).headD (.block []) ::
    dcContAnn.drop 6 from rfl]
  generalize hR : dcContAnn.drop 6 = R
  dsimp only [dcContAnn, dcRest4C, dcRest3C, dcRest2C, dcRestC, dcBodyList, deflateTU_fn_deflateCopy, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  have hdb_ne_c : db ≠ cBid := fun e => by
    subst e; obtain ⟨_, _, dblk, hdp, hdb0, _⟩ := htc_d; cases hdp; rw [hdb0] at hc_none; cases hc_none
  have hst_c : dw.stBid ≠ cBid := fun e => by rw [e, hc_none] at hstb; cases hstb
  have hst_d : dw.stBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hkeep4 : ∀ x blk, mc.blocks x = some blk → m4.blocks x = some blk := fun x blk hx => by
    have hxc : x ≠ cBid := fun e => by subst e; rw [hc_none] at hx; cases hx
    rw [hl7.2.2.1 x hxc (fun v hv hvx => by
      obtain ⟨_, hn, _⟩ := hl7.2.2.2.1 v hv x hvx; rw [hx] at hn; cases hn)]; exact hx
  have hkeep7 : ∀ x blk, mc.blocks x = some blk → x ≠ db → x ≠ cBid → m7.blocks x = some blk := fun x blk hx hxd hxc =>
    (hmut7.2.1 x hxc).trans ((hmut6.2.1 x hxd).trans ((hoth5 x hxd).trans (hkeep4 x blk hx)))
  have hst7 : m7.blocks dw.stBid = mc.blocks dw.stBid := (hkeep7 _ _ hstb hst_d hst_c).trans hstb.symm
  rw [h.base.gEnv_lookup_none "memcpy" (by decide),
      (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
      h.prog_fnProtos_memcpy]; dsimp only
  change match (dcSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
  rw [dcSpecs_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  have hc8 : m8.blocks cBid = m7.blocks cBid := hoth8 cBid (fun e => by
    obtain ⟨hn, _⟩ := zc_fresh hca1; rw [← e, hcb] at hn; cases hn)
  have hsB8 := hsB7.of_blocks_eq hc8
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "prev") rfl (by decide) List.not_mem_nil rfl rfl hsB8
    (fd := dcFd "prev") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  have hst8 : m8.blocks dw.stBid = mc.blocks dw.stBid := by
    rw [hoth8 _ (fun e => by obtain ⟨hn, _⟩ := zc_fresh hca1; rw [← e, hoth _ hst_c, hstb] at hn; cases hn)]
    exact hst7
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst8).trans hprvp) ?_
  have hslid_rf := (readField?_congr_block prog.tags hst8).trans
    (readField?_i32_of_readIntField? (fd := dcFd "slid") hok_d rfl rfl rfl hslid)
  have hss_rf := (readField?_congr_block prog.tags hst8).trans
    (readField?_u32_of_readNatField? (fd := dcFd "strstart") hok_d rfl rfl rfl hss)
  have hins_rf := (readField?_congr_block prog.tags hst8).trans
    (readField?_u32_of_readNatField? (fd := dcFd "insert") hok_d rfl rfl rfl hins)
  obtain ⟨bP, hbP⟩ : ∃ bP, rvP = .ptr bP 0 := by
    rcases zcallocPost_rv hca2 with e | e
    · exact absurd e hP
    · exact e
  subst hbP
  obtain ⟨hbP_m1, blkP, hbP_a2, _⟩ := zc_fresh hca2
  obtain ⟨bid2, blkP', he2, _, _, _, hbP_a2', _, hbP_p, hbP_sz, _⟩ : ∃ bid blk, Val.ptr bP 0 = .ptr bid 0 ∧
      m1.blocks bid = none ∧ m1.nextBlock ≤ bid ∧ a2.nextBlock = bid + 1 ∧ a2.blocks bid = some blk ∧
      blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = ((BitVec.ofNat 32 wsize).toNat * (BitVec.ofNat 32 2).toNat) % 2 ^ 32 ∧
      True := by
    rcases hca2 with ⟨hbad, _⟩ | ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, _⟩
    · cases hbad
    · exact ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, trivial⟩
  injection he2 with e1; subst e1
  rw [hbP_a2] at hbP_a2'; injection hbP_a2' with e2; subst e2
  have hcb1 : m1.blocks cBid ≠ none := by
    obtain ⟨_, h, _⟩ := mmr_meta hmut1 (zc_keep hca1 hcb); rw [h]; exact Option.some_ne_none _
  have hbP_c : bP ≠ cBid := fun e => hcb1 (e ▸ hbP_m1)
  have hbW1 : m1.blocks bW ≠ none := by
    rw [hmut1.2.1 bW (fun e => by obtain ⟨hn, _⟩ := zc_fresh hca1; rw [e, hcb] at hn; cases hn)]
    obtain ⟨_, blk, h, _⟩ := zc_fresh hca1; rw [h]; exact Option.some_ne_none _
  have hbP_W : bP ≠ bW := fun e => hbW1 (e ▸ hbP_m1)
  have hdb1 : m1.blocks db ≠ none := by
    obtain ⟨_, _, dblk, hdp, hdb0, _⟩ := htc_d; cases hdp
    rw [hmut1.2.1 db hdb_ne_c, zc_keep hca1 ((hoth db hdb_ne_c).trans hdb0)]; exact Option.some_ne_none _
  have hbP_d : bP ≠ db := fun e => hdb1 (e ▸ hbP_m1)
  have hbP8 : m8.blocks bP = some blkP := by
    rw [hoth8 bP hbP_W, hmut7.2.1 bP hbP_c, hmut6.2.1 bP hbP_d, hoth5 bP hbP_d, hmut4.2.1 bP hbP_c]
    refine zc_keep hca4 ?_
    rw [hmut3.2.1 bP hbP_c]; refine zc_keep hca3 ?_
    rw [hmut2.2.1 bP hbP_c]; exact hbP_a2
  have hws_le : wsize ≤ 32768 := by
    rw [hwpow]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hwb15) (by decide)
  have hbP_size : blkP.size = 2 * wsize := by
    rw [hbP_sz]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨pblk0, hpb0, _, _, hpsz0, _⟩ := hprvblk
  have hprv_c : dw.prevBid ≠ cBid := fun e => by rw [e, hc_none] at hpb0; cases hpb0
  have hprv_d : dw.prevBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hprv_W : dw.prevBid ≠ bW := fun e => by
    obtain ⟨hn, _⟩ := zc_fresh hca1; rw [← e, hoth _ hprv_c, hpb0] at hn; cases hn
  have hprv8 : m8.blocks dw.prevBid = some pblk0 := by
    rw [hoth8 _ hprv_W]; exact hkeep7 _ _ hpb0 hprv_d hprv_c
  have hbP_prv : bP ≠ dw.prevBid := fun e => by
    have := hbP_m1; rw [e, hmut1.2.1 _ hprv_c, zc_keep hca1 ((hoth _ hprv_c).trans hpb0)] at this; cases this
  have fin : ∀ (X : BitVec IntKind.u64.bits) (cnt : Nat), X.toNat = 2 * cnt →
      (cnt = wsize ∨ (strstart - insert ≤ wsize ∧ cnt = strstart - insert)) →
      match Sem.coerceCallArgs m8 (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy
          (zlibExt_memcpy_iff userExt)).paramTys
          (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).variadic
          [(.ptr bP 0, (dcFd "prev").ty.decay),
           (.ptr dw.prevBid 0, (CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16)))).ptr),
           (.int .u64 X, .int .u64)] with
      | some coerced =>
        (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).pre m8 os coerced ∧
          ∀ (rv : Val) (m' : Mem) (os' : OSState),
            (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).post
              m8 os coerced rv m' os' →
            vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
              { regs := dcRegs dw.stBid cBid sb soff db doff, stack := [], mem := m', os := os' }
              ((dcContAnn.drop 5).headD (.block []) :: R)
      | none => False := by
    intro X cnt hX hcnt
    have hcw : cnt ≤ wsize := by omega
    have hp : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).paramTys =
      [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).variadic =
      false := rfl
    have hd : (dcFd "prev").ty.decay =
      CTy.ptr (CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16)))) := rfl
    have hco : Sem.coerceCallArgs m8 [.ptr .void, .ptr (.const_ .void), .int .u64] false
        [(.ptr bP 0, CTy.ptr (CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))))),
         (.ptr dw.prevBid 0, (CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16)))).ptr),
         (.int .u64 X, .int .u64)] = some [.ptr bP 0, .ptr dw.prevBid 0, .int .u64 X] := by
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
        IntKind.bits]
      congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt X.isLt
    rw [hp, hv, hd, hco]; dsimp only
    have h0 : (0 : Int64).toInt = 0 := rfl
    have hp_in : Mem.inBounds pblk0 0 X.toNat = true := by
      rw [hX]; exact inBounds_iff.mpr ⟨by rw [h0]; exact Int.le_refl 0, by rw [h0]; simp; omega⟩
    have hbP_in : Mem.inBounds blkP 0 X.toNat = true := by
      rw [hX]; exact inBounds_iff.mpr ⟨by rw [h0]; exact Int.le_refl 0, by rw [h0]; simp; omega⟩
    have hrd : m8.readBytes dw.prevBid 0 X.toNat =
        some ((List.range X.toNat).map (fun i => pblk0.bytes ((0 : Int64).toInt.toNat + i))) := by
      change BitVec 64 at X
      change Mem.inBounds pblk0 (0 : Int64) X.toNat = true at hp_in
      unfold Mem.readBytes
      simp [hprv8, guard]
      rw [hp_in]
      rfl
    refine ⟨⟨bP, dw.prevBid, 0, 0, _, _, rfl, by simp [Libc.ptrDisjointOrEq, hbP_prv],
      hrd, validWritableRange_iff.mpr ⟨blkP, hbP8, hbP_p, hbP_in⟩⟩, ?_⟩
    rintro rv9 m9 os9 ⟨bd1, bs1, od1, os1_, n1, hargs9, _, hos9, hnext9, hoth9, hwr9⟩
    subst os9
    injection hargs9 with ha1 ha23; injection ha1 with e1 e2; subst e1 e2
    injection ha23 with ha2 ha3; injection ha2 with e1 e2; subst e1 e2
    injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
    obtain ⟨blkP9, hbP9, hwaP⟩ := hwr9 blkP _ hbP8 hrd
    rw [hX] at hrd hwaP
    subst hR
    exact hc3 K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit (.ptr bW 0) (.ptr bP 0) rvH rvB a1 m1 a2 m2
      a3 m3 a4 m4 m5 m6 m7 m8 m9 bW bP cnt hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb
      hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3
      hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 rfl hnext8 hoth8 hwcopy rfl hnext9
      hoth9 ⟨strstart, insert, hss, hins, hcnt⟩ ⟨blkP, blkP9, _, hbP8, hrd, hbP9, hwaP⟩ hret
  have hss32 : strstart < 2 ^ 32 :=
    (readVal_u32_of_readNatField?_schema (fd := dcFd "strstart") hok_d rfl rfl rfl hss).1
  have hsub : (BitVec.ofNat IntKind.u32.bits strstart - BitVec.ofNat IntKind.u32.bits insert).toNat =
      strstart - insert := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; show (2 ^ 32 - insert % 2 ^ 32 + strstart % 2 ^ 32) % 2 ^ 32 = _
    omega
  have hwz : (BitVec.ofNat IntKind.u32.bits wsize).toNat = wsize := by
    simp only [BitVec.toNat_ofNat]; show wsize % 2 ^ 32 = wsize; omega
  unfold vcCallArgs
  have hwty : (dcFd "w_size").ty.decay = CTy.int .u32 := rfl
  have hsz2 : sizeofTy prog.tags (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))) = 2 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  rcases hslid01 with rfl | rfl
  all_goals (iterate 60 (all_goals (try (first
    | exact fin _ wsize (by
        rw [hwz, BitVec.ofInt_natCast, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [IntKind.bits]; omega) (Or.inl rfl)
    | exact fin _ (strstart - insert) (by
        rw [hsub, BitVec.ofInt_natCast, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [IntKind.bits]; omega) (Or.inr ⟨by
          simp only [hsub, hwz, decide_eq_true_eq] at hc
          split at hc <;> first | exact absurd (by decide) hc | omega, rfl⟩)
    | pv_rd
    | (refine ⟨fun hc => absurd rfl hc, fun _ => ?_⟩)
    | (refine ⟨fun _ => ?_, fun hc => absurd (by decide) hc⟩)
    | (simp only [hwty, hsz2]; dapi_steps)
    | (refine ⟨fun hc => ?_, fun hc => ?_⟩)
    | dapi_steps))))

theorem deflateCopy_safe_of_cont3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hc3 : DCopyCont3Seg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_cont2 h (dCopyCont2Seg_of h userExt hc3)

end Zlib.Proof.DeflateApi
