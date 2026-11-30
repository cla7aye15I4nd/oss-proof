import Zlib.Proof.Deflate.Api.Prime.Copy

/-!
# `deflatePrime` segment (b), the inner copy block (`Zlib.Proof.DeflateApiPrimeCopyBlock`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def prBytefP : CTy := (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr

noncomputable def prCopyLoopRest : List AnnStmt :=
  match prCopyBlockAnn with
  | .block (_ :: _ :: rest) => rest
  | _ => []

noncomputable def prWhileAnn : AnnStmt := match prCopyLoopRest with | a :: _ => a | _ => .nop
noncomputable def prWriteAnn : AnnStmt := match prCopyLoopRest with | _ :: a :: _ => a | _ => .nop

/-- Remaining part of segment (b): `while (n--) *to++ = *from++; s->pending_out = s->pending_buf;`. -/
def PrimeCopyLoopSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K' : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (bits value : BitVec IntKind.i32.bits) (po pend : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat po)) → 0 < po → po < 2 ^ 63 →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend →
    ∀ (k : ContPost),
    (∀ s1, vcStmtListGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) K' s1
      [prWriteAnn] → k.normal s1) →
    (∀ s', s'.regs.drop 3 = prRegs dw.stBid bits value (.ptr sb soff) → s'.regs.length = 9 → s'.stack = [] →
      s'.os = os → LibGlobalsOk prog gEnv m0 os0 s'.mem os → PrimeMid prog gEnv mc os sb soff dw s'.mem →
      K'.normal s') →
    vcStmtGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := ("n", .int .u64 (BitVec.ofNat IntKind.u64.bits pend), .typedef "ulg" (.int .u64)) ::
          ("from", .ptr dw.pbufBid (Int64.ofNat po), prBytefP) :: ("to", .ptr dw.pbufBid 0, prBytefP) ::
          prRegs dw.stBid bits value (.ptr sb soff),
        stack := [], mem := mc, os := os } prWhileAnn

set_option maxHeartbeats 12000000 in
theorem primeCopyBlockSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hl : PrimeCopyLoopSeg h userExt) :
    PrimeCopyBlockSeg h userExt := by
  intro K mc os sb soff dw bits value po hlib hdw hsb hsn hpo hpo0 hpo63 hk
  have hok_d := internalStateLayoutOK_of_init h
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po', pd, sn, se, ol, sl, mt, bb, bvi, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  clear r4
  obtain ⟨hpd_lt, hpd_f⟩ := Zlib.Proof.InflateAux.readField?_u64_of_readNatField?_schema hok_d rfl
    (by deflate_schema_field_tac) rfl r5
  dsimp only [prCopyBlockAnn, prCopyBlockC, prCopyC, prRestC, prBodyList, deflateTU_fn_deflatePrime,
    annotateCStmtAux, annotateCStmtListAux, prCopyCfg, prRegs]
  simp only [List.contains_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  dapi_steps
  have hs8 : sizeofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  have ha8 : alignofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; rfl
  iterate 8 (
    try bz_rd
    bz_steps
    try simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val, hs8, ha8]
    repeat (first
      | (apply And.intro (by decide))
      | (apply And.intro (by exact rfl))
      | (apply And.intro (by exact ⟨_, rfl⟩))
      | (apply And.intro (by exact Or.inr ⟨_, _, rfl⟩))))
  refine hl _ mc os sb soff dw bits value po pd hlib hdw hsb hsn hpo hpo0 hpo63 r5 _ (fun _ hh => hh) ?_
  rintro ⟨r', stk', mm', oo'⟩ hdrop hlen hstk hoo hlib' hmid
  dsimp only at hdrop hlen hstk hoo hlib' hmid ⊢
  subst stk' oo'
  have e : ({ regs := r', stack := [], mem := mm', os := os } : SymState).exitBlock 6 0 =
      { regs := prRegs dw.stBid bits value (.ptr sb soff), stack := [], mem := mm', os := os } := by
    simp only [SymState.exitBlock, hlen, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero,
      List.map_nil, freeStack_nil, show 9 - 6 = 3 from rfl, hdrop]
  rw [e]
  exact hk _ rfl rfl rfl hlib' hmid

/-- `ContractSafe` for `deflatePrime`, given the copy loop and the `pending_out` reset
(`PrimeCopyLoopSeg`). -/
theorem deflatePrime_safe_of_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hl : PrimeCopyLoopSeg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_block h (primeCopyBlockSeg_of h userExt hl)

end Zlib.Proof.DeflateApi
