import Zlib.Proof.Deflate.Api.Copy.Read
import Zlib.Proof.Deflate.Api.Prime.Prime7

/-!
# `deflateCopy` body VC, segment (d1): the four buffer allocations (`Zlib.Proof.DeflateApiCopy3`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof
  Zlib.Proof.InflateInit Zlib.Proof.InflateAux Zlib.Proof.InflateSyncCopy

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def dcBufAllocC : List CStmt :=
  match dcRest2C with
  | a0 :: a1 :: a2 :: a3 :: _ => [a0, a1, a2, a3]
  | _ => []

def dcRest3C : List CStmt :=
  match dcRest2C with
  | _ :: _ :: _ :: _ :: rest => rest
  | _ => []

def dcBufAllocAnn : List AnnStmt := (annotateCStmtListAux {} 0 0 dcBufAllocC).1

def dsTy : CTy := .ptr (.typedef "deflate_state" (.structTy "internal_state"))

/-- Copied `internal_state` field reads at the new block `cBid` equal those at `ss`. -/
theorem dc_copy_field {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc mcp : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {cBid : BlockId} {cblk : Block}
    (hdw : DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw)
    (hcb : mcp.blocks cBid = some cblk) (hcsz : 5968 ≤ cblk.size) (hcba : cblk.baseAddr.toNat % 16 = 0)
    (hcby : ∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i)
    {fld : String} {fd : FieldDesc} (hf : internalStateSchema.field? fld = some fd)
    (hna : ∀ e n, fd.ty.unqual ≠ .array e n) :
    readField? prog.tags mcp (.ptr cBid 0) "internal_state" fld =
      readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" fld := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hdw.1.2.1
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, pd, _, _, _, _, _, _, bvi, _, _,
      _, r2, _, _, r5, _, _, _, _, _, _, _, r13, _, _, _, _, _, _, _, k7, _⟩
  obtain ⟨_, _, _, hs0, _⟩ := Zlib.Proof.TreesCore.deflateCore_bitStream_setup h hdw.1 r5 (readNatField?_of_readIntField?_nonneg_pr r13 k7) r2
  obtain ⟨blk', hb', _, _, hal⟩ := hs0.cell
  rw [hstb] at hb'; cases hb'
  have hba1 : stblk.baseAddr.toNat % 8 = 0 := by
    have := hal; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at this; omega
  exact readField?_cross_internal hok hstb hcb hba1 (by omega) hstsz hcsz (hcby stblk hstb) hf hna

theorem zca_coerce {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {op : Val} {t1 : CTy} {x : BitVec IntKind.u32.bits}
    {y : BitVec IntKind.u64.bits}
    (hop : op = .null ∨ ∃ b o, op = .ptr b o) (_ht1 : t1.unqual = .int .u32) (_hy : y.toNat < 2 ^ 32) :
    Sem.coerceCallArgs m (zcallocCallSpec (userExt := userExt) h.base).paramTys
      (zcallocCallSpec (userExt := userExt) h.base).variadic
      [(op, .ptr .void), (.int .u32 x, t1), (.int .u64 y, .int .u64)] =
      some [op, .int .u32 x, .int .u32 (BitVec.ofNat IntKind.u32.bits y.toNat)] := by
  have hp : (zcallocCallSpec (userExt := userExt) h.base).paramTys =
      [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
  have hv : (zcallocCallSpec (userExt := userExt) h.base).variadic = false := rfl
  rw [hp, hv]
  have hx : BitVec.ofNat 32 x.toNat = x := by
    change BitVec.ofNat IntKind.u32.bits x.toNat = x
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases hop with rfl | ⟨ob, ooff, rfl⟩ <;>
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed] <;> exact congrArg (Val.int .u32) hx

theorem zca_coerce_i32 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {op : Val} {t1 : CTy} {x : BitVec IntKind.u32.bits}
    (hop : op = .null ∨ ∃ b o, op = .ptr b o) (_ht1 : t1.unqual = .int .u32) :
    Sem.coerceCallArgs m (zcallocCallSpec (userExt := userExt) h.base).paramTys
      (zcallocCallSpec (userExt := userExt) h.base).variadic
      [(op, .ptr .void), (.int .u32 x, t1), (.int .i32 (BitVec.ofInt IntKind.i32.bits 4), .int .i32)] =
      some [op, .int .u32 x, .int .u32 (BitVec.ofNat IntKind.u32.bits 4)] := by
  have hp : (zcallocCallSpec (userExt := userExt) h.base).paramTys =
      [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
  have hv : (zcallocCallSpec (userExt := userExt) h.base).variadic = false := rfl
  rw [hp, hv]
  have hx : BitVec.ofNat 32 x.toNat = x := by
    change BitVec.ofNat IntKind.u32.bits x.toNat = x
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases hop with rfl | ⟨ob, ooff, rfl⟩ <;>
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed] <;> exact ⟨congrArg (Val.int .u32) hx, by decide⟩

def dcFd (n : String) : FieldDesc := (internalStateSchema.field? n).getD ⟨"", 0, .void, 0, 0⟩

def dcAllocVals (wsize hsize lit : Nat) (rvW rvP rvH rvB : Val) : FieldVals :=
  (((((((FieldVals.empty.set "w_size" (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize))).set
    "hash_size" (.int .u32 (BitVec.ofNat IntKind.u32.bits hsize))).set
    "lit_bufsize" (.int .u32 (BitVec.ofNat IntKind.u32.bits lit))).set
    "window" rvW).set "prev" rvP).set "head" rvH).set "pending_buf" rvB)

/-- Remaining segment of `deflateCopy` after the four buffer allocations: the combined `NULL`
check with the free path, the `z_stream` copy, `dest->state = ds`, `ds->strm = dest`, the four buffer
copies, the pointer fix-ups, the invariant for the copy and `return Z_OK`. The allocations are carried
as the raw `zcalloc` posts and field writes. -/
def DCopyCheckSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annRest : List AnnStmt) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 : Mem),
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
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := [("ss", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("ds", .ptr cBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
          ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m4, os := os } annRest

set_option maxHeartbeats 40000000 in
theorem dCopyBufSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annB : AnnStmt) (annTl : List AnnStmt)
    (hchk : DCopyCheckSeg h userExt (annB :: annTl)) :
    DCopyBufSeg h userExt (dcBufAllocAnn ++ annB :: annTl) := by
  intro K mc os db doff sb soff dw cBid cblk mcp hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb
    hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby hret
  have hok_d := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, r_wb, r_ws, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hhash, _⟩
  obtain ⟨_, _, hsize, _, _, _, _, _, r_hs, _⟩ := hhash
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lit, _, _, _, _, _, _, _, _, _, _, _, _, r_lb, _⟩
  have hcp_rd : ∀ fld, internalStateSchema.field? fld = some (dcFd fld) → (∀ e n, (dcFd fld).ty.unqual ≠ .array e n) →
      readField? prog.tags mcp (.ptr cBid 0) "internal_state" fld =
        readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf hna => dc_copy_field h hdw hcb hcsz hcba hcby hf hna
  have hws_c : readNatField? prog.tags mcp (.ptr cBid 0) "internal_state" "w_size" = some wsize := by
    unfold readNatField?; rw [hcp_rd "w_size" rfl (fun e n hc => by cases hc)]; exact r_ws
  have hhs_c : readNatField? prog.tags mcp (.ptr cBid 0) "internal_state" "hash_size" = some hsize := by
    unfold readNatField?; rw [hcp_rd "hash_size" rfl (fun e n hc => by cases hc)]; exact r_hs
  have hlb_c : readNatField? prog.tags mcp (.ptr cBid 0) "internal_state" "lit_bufsize" = some lit := by
    unfold readNatField?; rw [hcp_rd "lit_bufsize" rfl (fun e n hc => by cases hc)]; exact r_lb
  obtain ⟨_, hws_rv⟩ := readVal_u32_of_readNatField?_schema (fld := "w_size") (fd := dcFd "w_size") hok_d rfl rfl rfl hws_c
  obtain ⟨_, hhs_rv⟩ := readVal_u32_of_readNatField?_schema (fld := "hash_size") (fd := dcFd "hash_size") hok_d rfl rfl rfl hhs_c
  obtain ⟨_, hlb_rv⟩ := readVal_u32_of_readNatField?_schema (fld := "lit_bufsize") (fd := dcFd "lit_bufsize") hok_d rfl rfl rfl hlb_c
  have hsA0 : StructAt prog.tags mcp cBid 0 internalStateSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned hok_d ⟨cblk, hcb, hck, hcp, hcsz, by rw [hcal]; decide⟩
      (fun blk hb => by rw [hcb] at hb; cases hb; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl]; omega)
  have hsA := ((hsA0.withField (fld := "w_size") (fd := dcFd "w_size") rfl hws_rv).withField (fld := "hash_size")
    (fd := dcFd "hash_size") rfl hhs_rv).withField (fld := "lit_bufsize") (fd := dcFd "lit_bufsize") rfl hlb_rv
  have hs_za := hdw.1.2.2.2.1
  obtain ⟨op0, hs_op, hop_ok⟩ := hdw.1.2.2.2.2.2.1
  have hsb_ne : sb ≠ cBid := fun e => by
    subst e; rcases htc_s with ⟨_, _, sblk, hp, hsb, _⟩; cases hp; rw [hsb] at hc_none; cases hc_none
  obtain ⟨sblk0, hsb0⟩ : ∃ sblk0, mc.blocks sb = some sblk0 := by
    rcases htc_s with ⟨_, _, sblk, hp, hsb, _⟩; cases hp; exact ⟨sblk, hsb⟩
  have hsbM0 : mcp.blocks sb = mc.blocks sb := hoth sb hsb_ne
  have hsz1 : sizeofTy prog.tags (CTy.typedef "Byte" (CTy.int IntKind.u8)) = 1 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  have hsz2 : sizeofTy prog.tags (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))) = 2 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  dsimp only [dcBufAllocAnn, dcBufAllocC, dcRest2C, dcRestC, dcBodyList, deflateTU_fn_deflateCopy, annotateCStmtAux,
    annotateCStmtListAux, List.cons_append, List.nil_append]
  -- allocation 1: `ds->window = ZALLOC(...)`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (x := "ds") (fld := "window") rfl (by decide) List.not_mem_nil rfl rfl hsA
    (fd := dcFd "window") rfl (by decide) ?_
  dapi_steps
  rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hsbM0).trans hs_za) ?_
  dsimp only [CTy.decay, CTy.unqual]
  change match (dcSpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
  rw [dcSpecs_zca]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hsbM0).trans hs_op) ?_
  dapi_steps
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "w_size") rfl (by decide) List.not_mem_nil rfl rfl hsA
    (fd := dcFd "w_size") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dapi_steps
  rw [hsz1]
  erw [zca_coerce h hop_ok rfl (by decide)]
  dsimp only
  refine ⟨⟨op0, _, _, rfl, hop_ok⟩, ?_⟩
  rintro rvW a1 os1 ⟨hos1, hca1⟩
  subst os1
  have hrvW : rvW = .null ∨ ∃ b, rvW = .ptr b 0 := by
    rcases hca1 with ⟨rfl, _, _⟩ | ⟨b, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl⟩
  have hkeep1 : ∀ x, (mcp.blocks x).isSome = true → a1.blocks x = mcp.blocks x := by
    rcases hca1 with ⟨_, _, hbl⟩ | ⟨b, _, _, hnone, _, _, _, _, _, _, _, _, _, _, hoth'⟩
    · exact fun x _ => hbl x
    · intro x hx; exact hoth' x (fun e => by subst e; rw [hnone] at hx; cases hx)
  refine vcCast_of_pure (rv := rvW)
    (by rcases hrvW with rfl | ⟨b, rfl⟩ <;> simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
  refine (hsA.of_blocks_eq (hkeep1 cBid (by first | simp [hcb] | (obtain ⟨_, hb, _⟩ := hsA.cell; simp [hb])))).vc_write_match
    (fld := "window") (fd := dcFd "window") rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := rvW) (by rcases hrvW with rfl | ⟨b, rfl⟩ <;> rfl) ?_
  refine ⟨by rcases hrvW with rfl | ⟨b, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨_, _, rfl⟩, fun m1 _ hsB1 hmut1 => ?_⟩
  dsimp only
  have hsbM1 : m1.blocks sb = mcp.blocks sb :=
    (hmut1.2.1 sb hsb_ne).trans (hkeep1 sb (by rw [hsbM0, hsb0]; rfl))
  -- allocation 2: `ds->prev = ZALLOC(...)`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (x := "ds") (fld := "prev") rfl (by decide) List.not_mem_nil rfl rfl hsB1
    (fd := dcFd "prev") rfl (by decide) ?_
  dapi_steps
  rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hsbM1.trans hsbM0)).trans hs_za) ?_
  dsimp only [CTy.decay, CTy.unqual]
  change match (dcSpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
  rw [dcSpecs_zca]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hsbM1.trans hsbM0)).trans hs_op) ?_
  dapi_steps
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "w_size") rfl (by decide) List.not_mem_nil rfl rfl hsB1
    (fd := dcFd "w_size") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dapi_steps
  rw [hsz2]
  erw [zca_coerce h hop_ok rfl (by decide)]
  dsimp only
  refine ⟨⟨op0, _, _, rfl, hop_ok⟩, ?_⟩
  rintro rvP a2 os2 ⟨hos2, hca2⟩
  subst os2
  have hrvP : rvP = .null ∨ ∃ b, rvP = .ptr b 0 := by
    rcases hca2 with ⟨rfl, _, _⟩ | ⟨b, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl⟩
  have hkeep2 : ∀ x, (m1.blocks x).isSome = true → a2.blocks x = m1.blocks x := by
    rcases hca2 with ⟨_, _, hbl⟩ | ⟨b, _, _, hnone, _, _, _, _, _, _, _, _, _, _, hoth'⟩
    · exact fun x _ => hbl x
    · intro x hx; exact hoth' x (fun e => by subst e; rw [hnone] at hx; cases hx)
  refine vcCast_of_pure (rv := rvP)
    (by rcases hrvP with rfl | ⟨b, rfl⟩ <;> simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
  refine (hsB1.of_blocks_eq (hkeep2 cBid (by first | simp [hcb] | (obtain ⟨_, hb, _⟩ := hsB1.cell; simp [hb])))).vc_write_match
    (fld := "prev") (fd := dcFd "prev") rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := rvP) (by rcases hrvP with rfl | ⟨b, rfl⟩ <;> rfl) ?_
  refine ⟨by rcases hrvP with rfl | ⟨b, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨_, _, rfl⟩, fun m2 _ hsB2 hmut2 => ?_⟩
  dsimp only
  have hsbM2 : m2.blocks sb = mcp.blocks sb :=
    (hmut2.2.1 sb hsb_ne).trans ((hkeep2 sb (by rw [hsbM1, hsbM0, hsb0]; rfl)).trans hsbM1)
  -- allocation 3: `ds->head = ZALLOC(...)`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (x := "ds") (fld := "head") rfl (by decide) List.not_mem_nil rfl rfl hsB2
    (fd := dcFd "head") rfl (by decide) ?_
  dapi_steps
  rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hsbM2.trans hsbM0)).trans hs_za) ?_
  dsimp only [CTy.decay, CTy.unqual]
  change match (dcSpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
  rw [dcSpecs_zca]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hsbM2.trans hsbM0)).trans hs_op) ?_
  dapi_steps
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "hash_size") rfl (by decide) List.not_mem_nil rfl rfl hsB2
    (fd := dcFd "hash_size") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dapi_steps
  rw [hsz2]
  erw [zca_coerce h hop_ok rfl (by decide)]
  dsimp only
  refine ⟨⟨op0, _, _, rfl, hop_ok⟩, ?_⟩
  rintro rvH a3 os3 ⟨hos3, hca3⟩
  subst os3
  have hrvH : rvH = .null ∨ ∃ b, rvH = .ptr b 0 := by
    rcases hca3 with ⟨rfl, _, _⟩ | ⟨b, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl⟩
  have hkeep3 : ∀ x, (m2.blocks x).isSome = true → a3.blocks x = m2.blocks x := by
    rcases hca3 with ⟨_, _, hbl⟩ | ⟨b, _, _, hnone, _, _, _, _, _, _, _, _, _, _, hoth'⟩
    · exact fun x _ => hbl x
    · intro x hx; exact hoth' x (fun e => by subst e; rw [hnone] at hx; cases hx)
  refine vcCast_of_pure (rv := rvH)
    (by rcases hrvH with rfl | ⟨b, rfl⟩ <;> simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
  refine (hsB2.of_blocks_eq (hkeep3 cBid (by first | simp [hcb] | (obtain ⟨_, hb, _⟩ := hsB2.cell; simp [hb])))).vc_write_match
    (fld := "head") (fd := dcFd "head") rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := rvH) (by rcases hrvH with rfl | ⟨b, rfl⟩ <;> rfl) ?_
  refine ⟨by rcases hrvH with rfl | ⟨b, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨_, _, rfl⟩, fun m3 _ hsB3 hmut3 => ?_⟩
  dsimp only
  have hsbM3 : m3.blocks sb = mcp.blocks sb :=
    (hmut3.2.1 sb hsb_ne).trans ((hkeep3 sb (by rw [hsbM2, hsbM0, hsb0]; rfl)).trans hsbM2)
  -- allocation 4: `ds->pending_buf = ZALLOC(...)`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (x := "ds") (fld := "pending_buf") rfl (by decide) List.not_mem_nil rfl rfl hsB3
    (fd := dcFd "pending_buf") rfl (by decide) ?_
  dapi_steps
  rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hsbM3.trans hsbM0)).trans hs_za) ?_
  dsimp only [CTy.decay, CTy.unqual]
  change match (dcSpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
  rw [dcSpecs_zca]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hsbM3.trans hsbM0)).trans hs_op) ?_
  dapi_steps
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "lit_bufsize") rfl (by decide) List.not_mem_nil rfl rfl hsB3
    (fd := dcFd "lit_bufsize") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dapi_steps
  skip
  erw [zca_coerce_i32 h hop_ok rfl]
  dsimp only
  refine ⟨⟨op0, _, _, rfl, hop_ok⟩, ?_⟩
  rintro rvB a4 os4 ⟨hos4, hca4⟩
  subst os4
  have hrvB : rvB = .null ∨ ∃ b, rvB = .ptr b 0 := by
    rcases hca4 with ⟨rfl, _, _⟩ | ⟨b, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl⟩
  have hkeep4 : ∀ x, (m3.blocks x).isSome = true → a4.blocks x = m3.blocks x := by
    rcases hca4 with ⟨_, _, hbl⟩ | ⟨b, _, _, hnone, _, _, _, _, _, _, _, _, _, _, hoth'⟩
    · exact fun x _ => hbl x
    · intro x hx; exact hoth' x (fun e => by subst e; rw [hnone] at hx; cases hx)
  refine vcCast_of_pure (rv := rvB)
    (by rcases hrvB with rfl | ⟨b, rfl⟩ <;> simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
  refine (hsB3.of_blocks_eq (hkeep4 cBid (by first | simp [hcb] | (obtain ⟨_, hb, _⟩ := hsB3.cell; simp [hb])))).vc_write_match
    (fld := "pending_buf") (fd := dcFd "pending_buf") rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := rvB) (by rcases hrvB with rfl | ⟨b, rfl⟩ <;> rfl) ?_
  refine ⟨by rcases hrvB with rfl | ⟨b, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨_, _, rfl⟩, fun m4 _ hsB4 hmut4 => ?_⟩
  dsimp only
  have hsbM4 : m4.blocks sb = mcp.blocks sb :=
    (hmut4.2.1 sb hsb_ne).trans ((hkeep4 sb (by rw [hsbM3, hsbM0, hsb0]; rfl)).trans hsbM3)
  exact hchk K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB4 hret

end Zlib.Proof.DeflateApi
