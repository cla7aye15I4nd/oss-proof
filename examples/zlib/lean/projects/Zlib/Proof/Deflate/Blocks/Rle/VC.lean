import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.FinishW

/-!
# `deflate_rle` body VC: function entry, loop introduction, and the narrowed obligations
(`Zlib.Proof.DeflateBlocksRleVC`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def rleBytePtrTy : CTy := (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr

def rleRegs0 (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : RegEnv :=
  [("strend", .undef, rleBytePtrTy), ("scan", .undef, rleBytePtrTy), ("prev", .undef, .typedef "uInt" (.int .u32)),
   ("bflush", .undef, .int .i32), ("flush", .int .i32 flush, .int .i32), ("s", .ptr stBid 0, huffSPtrTy)]

/-- The annotated `for (;;)` body of `deflate_rle`. -/
def rleForBody (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match deflateRleAnn prog gEnv m0 os0 scanInv scanMeas with
  | .block (_ :: _ :: _ :: .forLoop _ _ _ b _ _ :: _) => b
  | _ => .nop

theorem deflateRleAnn_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    deflateRleAnn prog gEnv m0 os0 scanInv scanMeas =
      .block (.decl { name := "bflush", ty := .int .i32 } ::
        .decl { name := "prev", ty := .typedef "uInt" (.int .u32) } ::
        .decls [{ name := "scan", ty := rleBytePtrTy }, { name := "strend", ty := rleBytePtrTy }] ::
        .forLoop none none none (rleForBody prog gEnv m0 os0 scanInv scanMeas) (blockLoopInv prog gEnv m0 os0)
          (blockLoopMeas prog.tags) :: huffTail0 prog gEnv m0 os0 :: huffTailRest prog gEnv m0 os0) := rfl

/-- Narrowed obligation 1: one iteration of the `deflate_rle` loop body from an invariant state. -/
def RleBodyVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0 stBid flush → s0.stack = [] →
    blockLoopInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      blockLoopInv prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, HuffBreakState prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (rleForBody prog gEnv m0 os0 scanInv scanMeas)

/-- Narrowed obligation 2: the statements after the loop, from a `break` state. -/
def RleTailVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0 stBid flush → s0.stack = [] →
    HuffBreakState prog gEnv m0 os0 s0 s2 →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (huffTail prog gEnv m0 os0)

theorem deflateRleVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hbody : RleBodyVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas)
    (htail : RleTailVC prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    DeflateRleVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  unfold DeflateRleVC
  rw [vcFn_nonVoid rfl rfl rfl, deflateRleAnn_shape]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_rle, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  dsimp only [List.map]
  rw [vcDeclList_reg_none_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [rleBytePtrTy, sizeofTy, ptrDiffLimit_val], by simp [rleBytePtrTy, alignofTy], rfl,
    by simp [rleBytePtrTy, sizeofTy, ptrDiffLimit_val], by simp [rleBytePtrTy, alignofTy], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · exact ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp, blockPostComposes_refl, rfl⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb => htail _ _ s2 stBid flush rfl rfl rfl rfl hb (fun rv m' os' h => h)) (fun rv m' os' h => h)

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan
annotation and the two narrowed body obligations. -/
noncomputable def deflateRleSpec_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hB : RleBodyVC prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas)
    (hT : RleTailVC prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_fp h userExt ffw ftfb scanInv scanMeas
    (deflateRleVC_of h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas hB hT)

end Zlib.Proof
