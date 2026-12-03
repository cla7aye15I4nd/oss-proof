import Zlib.Proof.Deflate.Api.Copy.Copy3

/-!
# `deflateCopy` body VC, segment (d2): the combined `NULL` check after the allocations
(`Zlib.Proof.DeflateApiCopy4`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof
  Zlib.Proof.InflateInit Zlib.Proof.InflateAux Zlib.Proof.InflateSyncCopy

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem zcallocPost_rv {m m' : Mem} {i s : BitVec 32} {rv : Val} (h : ZcallocPost m i s rv m') :
    rv = .null ∨ ∃ b, rv = .ptr b 0 := by
  rcases h with ⟨rfl, _, _⟩ | ⟨b, _, rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨b, rfl⟩

def dcCheckC : CStmt := match dcRest3C with | a :: _ => a | _ => .nop
def dcRest4C : List CStmt := match dcRest3C with | _ :: rest => rest | _ => []
def dcFreeBlockC : CStmt := match dcCheckC with | .ifStmt _ t _ => t | _ => .nop
def dcFreeBlockAnn : AnnStmt := (annotateCStmtAux {} 0 1 dcFreeBlockC).1

/-- The failure path: `TRY_FREE` of the four buffers, `ZFREE(source, ds)`, `dest->state = Z_NULL`,
`return Z_MEM_ERROR`, entered when one of the four allocations returned `NULL`. -/
def DCopyFreeSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (_K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 : Mem) (k : ContPost),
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
    (rvW = .null ∨ rvP = .null ∨ rvH = .null ∨ rvB = .null) →
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → k.onReturn (.int .i32 r) m' os) →
    vcStmtGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := [("ss", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("ds", .ptr cBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
          ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m4, os := os } dcFreeBlockAnn

/-- The rest of `deflateCopy` after the `NULL` check, with all four allocations non-`NULL`. -/
def DCopyContSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := [("ss", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("ds", .ptr cBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
          ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m4, os := os } annRest

set_option hygiene false in
local macro "dc_rd" : tactic => `(tactic| first
  | refine vcExprR_arrow_var_structAt (x := "ds") (fld := "window") rfl (by decide) List.not_mem_nil rfl rfl hsB
      (fd := dcFd "window") rfl (by decide) (fun _ hp => by cases hp) rfl ?_
  | refine vcExprR_arrow_var_structAt (x := "ds") (fld := "prev") rfl (by decide) List.not_mem_nil rfl rfl hsB
      (fd := dcFd "prev") rfl (by decide) (fun _ hp => by cases hp) rfl ?_
  | refine vcExprR_arrow_var_structAt (x := "ds") (fld := "head") rfl (by decide) List.not_mem_nil rfl rfl hsB
      (fd := dcFd "head") rfl (by decide) (fun _ hp => by cases hp) rfl ?_
  | refine vcExprR_arrow_var_structAt (x := "ds") (fld := "pending_buf") rfl (by decide) List.not_mem_nil rfl rfl hsB
      (fd := dcFd "pending_buf") rfl (by decide) (fun _ hp => by cases hp) rfl ?_)

macro "dc_disj" : tactic => `(tactic| first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))

set_option hygiene false in
macro "dc_free" : tactic => `(tactic| exact hfree K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB (by dc_disj) hret)

set_option hygiene false in
macro "dc_cont" : tactic => `(tactic| exact hcont _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB nofun nofun nofun nofun hret)

macro "dc_ptrs" : tactic => `(tactic| simp only [show (dcFd "window").ty.decay.isPtr = true from rfl, show (dcFd "prev").ty.decay.isPtr = true from rfl, show (dcFd "head").ty.decay.isPtr = true from rfl, show (dcFd "pending_buf").ty.decay.isPtr = true from rfl, true_or, ↓reduceIte])

set_option hygiene false in
macro "dc_split" : tactic => `(tactic| first | (rcases hP with rfl | ⟨bP, rfl⟩) | (rcases hH with rfl | ⟨bH, rfl⟩) | (rcases hB with rfl | ⟨bB, rfl⟩))

set_option maxHeartbeats 40000000 in
theorem dCopyCheckSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annB : AnnStmt) (annTl : List AnnStmt)
    (hfree : DCopyFreeSeg h userExt) (hcont : DCopyContSeg h userExt (annB :: annTl)) :
    DCopyCheckSeg h userExt ((annotateCStmtAux {} 0 0 dcCheckC).1 :: annB :: annTl) := by
  intro K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hret
  have hW := zcallocPost_rv hca1
  have hP := zcallocPost_rv hca2
  have hH := zcallocPost_rv hca3
  have hB := zcallocPost_rv hca4
  rw [show (annotateCStmtAux {} 0 0 dcCheckC).1 = AnnStmt.ifStmt
      ((((CExpr.binary BinOp.eq ((CExpr.var "ds").arrow "window") (CExpr.lit 0)).logOr
        (CExpr.binary BinOp.eq ((CExpr.var "ds").arrow "prev") (CExpr.lit 0))).logOr
        (CExpr.binary BinOp.eq ((CExpr.var "ds").arrow "head") (CExpr.lit 0))).logOr
        (CExpr.binary BinOp.eq ((CExpr.var "ds").arrow "pending_buf") (CExpr.lit 0))) dcFreeBlockAnn none from rfl]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  dapi_steps
  dc_rd
  rcases hW with rfl | ⟨bW, rfl⟩ <;> bz_steps <;> dc_ptrs <;>
  (repeat (first
    | (exact False.elim (hc rfl))
    | (exact False.elim (hc (by decide)))
    | dc_free
    | dc_cont
    | (refine ⟨fun hc => ?_, fun hc => ?_⟩)
    | (dc_rd; dc_split <;> bz_steps <;> dc_ptrs)))

/-- `ContractSafe` for `deflateCopy`, given the failure path (`DCopyFreeSeg`) and the rest after the
`NULL` check (`DCopyContSeg`). -/
theorem deflateCopy_safe_of_cont {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hfree : DCopyFreeSeg h userExt)
    (hcont : ∃ (annB : AnnStmt) (annTl : List AnnStmt),
      AnnStmt.eraseList (annB :: annTl) = dcRest4C ∧ DCopyContSeg h userExt (annB :: annTl)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract := by
  obtain ⟨annB, annTl, her, hc⟩ := hcont
  have hb := dCopyBufSeg_of h userExt _ _ (dCopyCheckSeg_of h userExt annB annTl hfree hc)
  refine deflateCopy_safe_of_buf h ⟨_, _, ?_, hb⟩
  show AnnStmt.eraseList (dcBufAllocAnn ++ (annotateCStmtAux {} 0 0 dcCheckC).1 :: annB :: annTl) = dcRest2C
  rw [eraseList_append_pr, AnnStmt.eraseList_cons, her]
  rfl

end Zlib.Proof.DeflateApi
