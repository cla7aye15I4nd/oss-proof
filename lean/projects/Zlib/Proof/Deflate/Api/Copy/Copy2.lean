import Zlib.Proof.Deflate.Api.Copy.Copy1

/-!
# `deflateCopy` body VC, segment (c) (`Zlib.Proof.DeflateApiCopy2`)

`ds = ZALLOC(source, 1, sizeof(deflate_state));`, the `NULL` check (`dest->state = Z_NULL;
return Z_MEM_ERROR;`), and `zmemcpy(ds, ss, sizeof(deflate_state));`.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof
  Zlib.Proof.InflateInit Zlib.Proof.InflateAux Zlib.Proof.InflateSyncCopy

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def dcAllocC : List CStmt :=
  match dcRestC with
  | a0 :: a1 :: a2 :: _ => [a0, a1, a2]
  | _ => []

def dcRest2C : List CStmt :=
  match dcRestC with
  | _ :: _ :: _ :: rest => rest
  | _ => []

def dcAllocAnn : List AnnStmt := (annotateCStmtListAux {} 0 0 dcAllocC).1

theorem dcSpecs_zca {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (dcSpecs h userExt).toContracts "zcalloc" = some (zcallocCallSpec (userExt := userExt) h.base).toCallContract := by
  dsimp only [dcSpecs]
  rw [SpecEnv.toContracts_apply,
    Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ "memcpy"; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by show "zcalloc" ≠ "zcfree"; decide),
    ← (show (zcallocCallSpec (userExt := userExt) h.base).sym = "zcalloc" from rfl), Zlib.Proof.SpecEnv.insert_self]
  rfl

theorem dcSpecs_mc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (dcSpecs h userExt).toContracts "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).toCallContract := by
  dsimp only [dcSpecs]
  rw [SpecEnv.toContracts_apply,
    ← (show (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).sym = "memcpy"
      from rfl), Zlib.Proof.SpecEnv.insert_self]
  rfl

/-- Remaining segment of `deflateCopy` after `zmemcpy(ds, ss, sizeof(deflate_state));`: the four
buffer allocations onward. `cBid` is the new `deflate_state` block, a byte copy of `ss`. -/
def DCopyBufSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annRest : List AnnStmt) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem),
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
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := [("ss", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("ds", .ptr cBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
          ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := mcp, os := os } annRest

set_option maxHeartbeats 12000000 in
theorem dCopyRestSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (annB : AnnStmt) (annTl : List AnnStmt)
    (hbuf : DCopyBufSeg h userExt (annB :: annTl)) :
    DCopyRestSeg h userExt (dcAllocAnn ++ annB :: annTl) := by
  intro K mc os db doff sb soff dw hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hret
  dsimp only [dcAllocAnn, dcAllocC, dcRestC, dcBodyList, deflateTU_fn_deflateCopy, annotateCStmtAux,
    annotateCStmtListAux, List.cons_append, List.nil_append]
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have hsz_ds : sizeofTy prog.tags (.typedef "deflate_state" (.structTy "internal_state")) = 5968 := by
    rw [← sizeofTy_unqual]; exact hok_d.sizeEq
  have hs_za := hdw.1.2.2.2.1
  obtain ⟨op0, hs_op, hop_ok⟩ := hdw.1.2.2.2.2.2.1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) hs_za ?_
  dsimp only [CTy.decay, CTy.unqual]
  change match (dcSpecs h userExt).toContracts "zcalloc" with | none => False | some spec => _
  rw [dcSpecs_zca]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) hs_op ?_
  dapi_steps
  rw [hsz_ds]
  let fzca : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcallocCallSpec h.base
  have hco_zca : Sem.coerceCallArgs mc fzca.paramTys fzca.variadic
      [(op0, .ptr .void), (.int .i32 (BitVec.ofInt IntKind.i32.bits 1), .int .i32),
        (.int .u64 (BitVec.ofNat IntKind.u64.bits 5968), .int .u64)] =
      some [op0, .int .u32 1, .int .u32 5968] := by
    have hp : fzca.paramTys = [.typedef "voidpf" (.ptr .void), .int .u32, .int .u32] := rfl
    have hv : fzca.variadic = false := rfl
    rw [hp, hv]
    rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
      (simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide)
  erw [hco_zca]; dsimp only
  refine ⟨⟨op0, 1, 5968, rfl, hop_ok⟩, ?_⟩
  rintro rv_c m_c os_c ⟨hos_c, hca1⟩
  subst os_c
  rcases hca1 with ⟨rfl, hro_c, hblks_c⟩ |
    ⟨cBid, cBlk0, rfl, hc_none1, hc_ge1, hnext_c, hc_some, hc_k, hc_p, hc_sz, hc_al, hc_ba16, _, _, hoth_c⟩
  · dapi_steps; refine ⟨Or.inl rfl, ?_⟩; (try vc_bind); dapi_steps
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have sh_d := SymHeap1.init (os := os) (typedCell_to_structAt_zStream h (typedCell_congr_blocks hblks_c htc_d))
    (try vc_unfold_to_loop); symheap_write; dapi_steps
    symheap_write_null1 sh_d , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
    rename_i _ sh_d
    dapi_steps
    have heff_oom : LocalEffect mc sh_d.mem os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
        (fun _ => False) (fun _ => False) (fun _ => False) :=
      (le_widen (LocalEffect.of_roExt hro_c) (fun _ h => by cases h)).trans_same sh_d.eff
    first
      | exact ⟨⟨by decide, by decide⟩, hret _ _ ⟨sh_d.libGlobalsOk (hlib.roExt hro_c), Or.inr ⟨by decide, heff_oom⟩⟩⟩
      | exact hret _ _ ⟨sh_d.libGlobalsOk (hlib.roExt hro_c), Or.inr ⟨by decide, heff_oom⟩⟩
  · dapi_steps
    refine ⟨Or.inr ⟨cBid, 0, rfl⟩, fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hc_none_mc : mc.blocks cBid = none := mc.fresh cBid hc_ge1
    obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hdw.1.2.1
    have hst_ne : dw.stBid ≠ cBid := fun e => by rw [e, hc_none_mc] at hstb; cases hstb
    have hstb_c : m_c.blocks dw.stBid = some stblk := (hoth_c _ hst_ne).trans hstb
    rw [h.base.gEnv_lookup_none "memcpy" (by decide),
        (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
        h.prog_fnProtos_memcpy]; dsimp only
    change match (dcSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
    rw [dcSpecs_mc]; dsimp only [CallSpec.toCallContract]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    dapi_steps
    rw [hsz_ds]
    let fmc : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
      memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)
    have hco_mc : Sem.coerceCallArgs m_c fmc.paramTys fmc.variadic
        [(.ptr cBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
         (.ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
         (.int .u64 (BitVec.ofNat IntKind.u64.bits 5968), .int .u64)] =
        some [.ptr cBid 0, .ptr dw.stBid 0, .int .u64 (BitVec.ofNat IntKind.u64.bits 5968)] := by
      have hp : fmc.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
      have hv : fmc.variadic = false := rfl
      rw [hp, hv]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide
    erw [hco_mc]; dsimp only
    have h0 : (0 : Int64).toInt = 0 := rfl
    have hsin : Mem.inBounds stblk 0 5968 = true := inBounds_iff.mpr ⟨by rw [h0]; exact Int.le_refl 0, by rw [h0]; simpa using hstsz⟩
    have hcsz : 5968 ≤ cBlk0.size := by rw [hc_sz]; decide
    have hcin : Mem.inBounds cBlk0 0 5968 = true := inBounds_iff.mpr ⟨by rw [h0]; exact Int.le_refl 0, by rw [h0]; simpa using hcsz⟩
    have hrd : m_c.readBytes dw.stBid 0 5968 =
        some ((List.range 5968).map (fun i => stblk.bytes ((0 : Int64).toInt.toNat + i))) := by
      unfold Mem.readBytes; simp [hstb_c, hsin]
    refine ⟨⟨cBid, dw.stBid, 0, 0, 5968, _, rfl, by simp [Libc.ptrDisjointOrEq, Ne.symm hst_ne],
      hrd, validWritableRange_iff.mpr ⟨cBlk0, hc_some, hc_p, hcin⟩⟩, ?_⟩
    rintro rv_mc m_mc os_mc ⟨bd1, bs1, od1, os1_, n1, hargs_mc1, _, hos_mc1, hnext_mc1, hoth_mc1, hwr_mc1⟩
    subst os_mc
    injection hargs_mc1 with ha1 ha23; injection ha1 with e1 e2; subst e1 e2
    injection ha23 with ha2 ha3; injection ha2 with e1 e2; subst e1 e2
    injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
    obtain ⟨cblk1, hc_mc1, hwa⟩ := hwr_mc1 cBlk0 _ hc_some hrd
    refine hbuf K mc os db doff sb soff dw cBid cblk1 m_mc hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
      hdb_ne_sb hdb_not_own hc_none_mc hc_ge1 ?_ (fun x hx => (hoth_mc1 x hx).trans (hoth_c x hx)) hc_mc1
      ((hwa.1.2.2.2.1).trans hc_k) ((hwa.1.2.2.1).trans hc_p) (by rw [hwa.1.1]; exact hcsz) ((hwa.1.2.1).trans hc_al)
      (by rw [hwa.1.2.2.2.2]; exact hc_ba16) ?_ hret
    · rw [hnext_c] at hnext_mc1
      exact Nat.le_trans hc_ge1 (Nat.le_trans (Nat.le_succ cBid) hnext_mc1)
    · intro stblk' hstb' i hi
      rw [hstb] at hstb'; cases hstb'
      have := hwa.written i (by simp; exact hi)
      simp only [h0, Int.toNat_zero, Nat.zero_add] at this
      rw [this]; simp

/-- `ContractSafe` for `deflateCopy`, given the body after the state copy (`DCopyBufSeg`). -/
theorem deflateCopy_safe_of_buf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hbuf : ∃ (annB : AnnStmt) (annTl : List AnnStmt),
      AnnStmt.eraseList (annB :: annTl) = dcRest2C ∧ DCopyBufSeg h userExt (annB :: annTl)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract := by
  obtain ⟨annB, annTl, her, hseg⟩ := hbuf
  refine deflateCopy_safe_of_rest h ⟨_, _, ?_, dCopyRestSeg_of h userExt annB annTl hseg⟩
  show AnnStmt.eraseList (dcAllocAnn ++ annB :: annTl) = dcRestC
  rw [eraseList_append_pr, her]
  rfl

end Zlib.Proof.DeflateApi
