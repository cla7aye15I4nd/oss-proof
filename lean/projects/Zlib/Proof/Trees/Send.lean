import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup
import Zlib.Proof.Trees.BitlenRepair
import Zlib.Proof.Trees.Bitlen
import Zlib.Proof.Trees.BuildTreeSetup
import Zlib.Proof.Trees.Scan
import Zlib.Proof.Trees.BlTree
import Zlib.Proof.Trees.SendTree

/-!
# `send_all_trees`, `send_tree` Re-Exports & Bit-Stream Bounds (`Zlib.Proof.TreesSend`)

Re-exports `sendTreeSpec` (`Zlib.Proof.TreesSendTree`) and proves:
1. `sendAllTreesSpec : FrozenCallSpec` for `send_all_trees` (`Zlib/Code/trees.c.lean:388-400`).
2. Pure arithmetic bounds for static and dynamic compressed blocks (`static_compress_bounds`,
   `dyn_compress_total_fit`, `rleTotalBits_lit_sparse_le`, `dyn_compress_prefix_safe`), proving
   that the cumulative bit/byte position before symbol `k < symNext / 3` stays strictly below
   `litBuf + 3 * k` (never overwriting unread `sym_buf[3 * k .. symNext)`) and total bytes fit in
   `pbsz = 4 * litBuf`.
-/

namespace Zlib.Proof.TreesSend

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBitlenRepair Zlib.Proof.TreesBitlen
  Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesScan Zlib.Proof.TreesBlTree Zlib.Proof.TreesSendTree

export Zlib.Proof.TreesSendTree
  (loopAt2 sendBits_bit_inv bitStream_readVal_u16_eq bitStream_trans_bs
   vc_send_bits_bs vc_send_bl_code rleRun_freq_mono rleBitsRun_mono
   SendTreePre SendTreePost sendTreeAnn sendTreeAnn_erase sendTree_vcFn sendTreeSpec)

set_option maxRecDepth 4096

/-! ## 1. `send_all_trees` Verification (`sendAllTreesSpec`) -/

def sendAllRegs (stBid : BlockId) (lcodes dcodes blcodes : Nat) (r_rank : Val) : RegEnv :=
  [("rank", r_rank, .int .i32),
   ("blcodes", .int .i32 (BitVec.ofInt IntKind.i32.bits blcodes), .int .i32),
   ("dcodes", .int .i32 (BitVec.ofInt IntKind.i32.bits dcodes), .int .i32),
   ("lcodes", .int .i32 (BitVec.ofInt IntKind.i32.bits lcodes), .int .i32),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]

theorem sendAllRegs_len (st : BlockId) (lc dc bc : Nat) (r : Val) :
    (sendAllRegs st lc dc bc r).length = 5 := rfl

theorem sendAllRegs_set_rank (st : BlockId) (lc dc bc : Nat) (r v : Val) :
    RegEnv.set (sendAllRegs st lc dc bc r) "rank" v (.int .i32) =
      sendAllRegs st lc dc bc v := rfl

theorem sendAllRegs_inj {st1 st2 : BlockId} {lc1 lc2 dc1 dc2 bc1 bc2 : Nat}
    {hl1 : lc1 < 2 ^ 31} {hl2 : lc2 < 2 ^ 31}
    {hd1 : dc1 < 2 ^ 31} {hd2 : dc2 < 2 ^ 31}
    {hb1 : bc1 < 2 ^ 31} {hb2 : bc2 < 2 ^ 31}
    {r1 r2 : Val}
    (heq : sendAllRegs st1 lc1 dc1 bc1 r1 = sendAllRegs st2 lc2 dc2 bc2 r2) :
    st1 = st2 ∧ lc1 = lc2 ∧ dc1 = dc2 ∧ bc1 = bc2 ∧ r1 = r2 := by
  unfold sendAllRegs at heq
  injection heq with hr t1; injection t1 with hbc t2; injection t2 with hdc t3
  injection t3 with hlc t4; injection t4 with hs _
  have er : r1 = r2 := by injection hr with _ x; injection x with y _
  have est : st1 = st2 := by injection hs with _ x; injection x with y _; injection y
  have elc : lc1 = lc2 := by
    injection hlc with _ x; injection x with y _; injection y with _ hbv
    have hti := congrArg BitVec.toInt hbv; rw [bv32_ti_ofNat hl1, bv32_ti_ofNat hl2] at hti; omega
  have edc : dc1 = dc2 := by
    injection hdc with _ x; injection x with y _; injection y with _ hbv
    have hti := congrArg BitVec.toInt hbv; rw [bv32_ti_ofNat hd1, bv32_ti_ofNat hd2] at hti; omega
  have ebc : bc1 = bc2 := by
    injection hbc with _ x; injection x with y _; injection y with _ hbv
    have hti := congrArg BitVec.toInt hbv; rw [bv32_ti_ofNat hb1, bv32_ti_ofNat hb2] at hti; omega
  exact ⟨est, elc, edc, ebc, er⟩

def SendAllTreesPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (stBid pbufBid : BlockId) (sblk : Block)
    (lcodes dcodes blcodes pbsz pend0 biValid0 : Nat)
    (biBuf0 : BV16) (lLen dLen blLen : Nat → Nat),
    args = [.ptr stBid 0,
            .int .i32 (BitVec.ofInt IntKind.i32.bits lcodes),
            .int .i32 (BitVec.ofInt IntKind.i32.bits dcodes),
            .int .i32 (BitVec.ofInt IntKind.i32.bits blcodes)] ∧
    stBid ≠ pbufBid ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    StructAt prog.tags m stBid 0 internalStateSchema true FieldVals.empty ∧
    Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend0)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf0) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid0 : Int))) ∧
    (∃ pblk, m.blocks pbufBid = some pblk ∧ pblk.perm = .rw ∧ pbsz ≤ pblk.size) ∧
    biValid0 ≤ 16 ∧
    257 ≤ lcodes ∧ lcodes ≤ 286 ∧
    2 ≤ dcodes ∧ dcodes ≤ 30 ∧
    4 ≤ blcodes ∧ blcodes ≤ 19 ∧
    (∀ i < lcodes, lLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i)))) ∧
    Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * lcodes + 2)) (.int .u16) =
      some (.int .u16 65535#16) ∧
    (∀ i < dcodes, dLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i)))) ∧
    Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * dcodes + 2)) (.int .u16) =
      some (.int .u16 65535#16) ∧
    (∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
    (∀ b < 19, rleTotalFreq lLen (lcodes - 1) b + rleTotalFreq dLen (dcodes - 1) b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c))) ∧
    8 * pend0 + biValid0 +
      (14 + 3 * blcodes + rleTotalBits lLen (lcodes - 1) blLen + rleTotalBits dLen (dcodes - 1) blLen) ≤ 8 * pbsz

def SendAllTreesPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os ∧
  ∃ (stBid pbufBid : BlockId)
    (lcodes dcodes blcodes pbsz pend0 pend' biValid0 biValid' : Nat)
    (biBuf0 biBuf' : BV16) (lLen dLen blLen : Nat → Nat),
    args = [.ptr stBid 0,
            .int .i32 (BitVec.ofInt IntKind.i32.bits lcodes),
            .int .i32 (BitVec.ofInt IntKind.i32.bits dcodes),
            .int .i32 (BitVec.ofInt IntKind.i32.bits blcodes)] ∧
    257 ≤ lcodes ∧ lcodes ≤ 286 ∧ 2 ≤ dcodes ∧ dcodes ≤ 30 ∧ 4 ≤ blcodes ∧ blcodes ≤ 19 ∧
    Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend0)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf0) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid0 : Int))) ∧
    biValid0 ≤ 16 ∧ biValid' ≤ 16 ∧
    (∀ i < lcodes, lLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i)))) ∧
    (∀ i < dcodes, dLen i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i)))) ∧
    (∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
    8 * pend' + biValid' = 8 * pend0 + biValid0 +
      (14 + 3 * blcodes + rleTotalBits lLen (lcodes - 1) blLen + rleTotalBits dLen (dcodes - 1) blLen) ∧
    BitStreamHeap prog.tags m os m' os stBid pbufBid pbsz pend0 pend' biBuf' biValid'
      ["bi_buf", "bi_valid", "pending"]

def sendAllLoopAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid pbufBid : BlockId) (sblk0 : Block)
      (lcodes dcodes blcodes rk pbsz pend3 bv3 pendK bvK : Nat)
      (biBufK : BV16) (blLen : Nat → Nat) (r_rk0 : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      LibGlobalsOk prog gEnv m0 os0 s0.mem s0.os ∧
      257 ≤ lcodes ∧ lcodes ≤ 286 ∧ 2 ≤ dcodes ∧ dcodes ≤ 30 ∧
      4 ≤ blcodes ∧ blcodes ≤ 19 ∧ rk ≤ blcodes ∧ meas = blcodes - rk ∧
      s0.regs = sendAllRegs stBid lcodes dcodes blcodes r_rk0 ∧
      s1.regs = sendAllRegs stBid lcodes dcodes blcodes (.int .i32 (BitVec.ofInt IntKind.i32.bits rk)) ∧
      s0.mem.blocks stBid = some sblk0 ∧ 5968 ≤ sblk0.size ∧
      Sem.readVal prog.tags s0.mem stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pbufBid 0) ∧
      Sem.readVal prog.tags s0.mem stBid 40 (.typedef "ulg" (.int .u64)) =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend3)) ∧
      Sem.readVal prog.tags s0.mem stBid 5940 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv3 : Int))) ∧
      bv3 ≤ 16 ∧ bvK ≤ 16 ∧
      (∀ b < 19, blLen b ≤ 7 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
      8 * pend3 + bv3 + 3 * blcodes ≤ 8 * pbsz ∧
      8 * pendK + bvK = 8 * pend3 + bv3 + 3 * rk ∧
      BitStreamHeap prog.tags s0.mem s0.os s1.mem s0.os stBid pbufBid pbsz pend3 pendK biBufK bvK
        ["bi_buf", "bi_valid", "pending"]
  meas := fun s =>
    match s.regs.lookup "blcodes", s.regs.lookup "rank" with
    | some (.int .i32 bvb, _), some (.int .i32 bvr, _) => bvb.toInt.toNat - bvr.toInt.toNat
    | _, _ => 0 }

def sendAllTreesAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  annotateCStmt { loops := loopAt1 (sendAllLoopAnn prog gEnv m0 os0) }
    treesTU_fn_send_all_trees.body

theorem sendAllTreesAnn_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (sendAllTreesAnn prog gEnv m0 os0).erase = treesTU_fn_send_all_trees.body :=
  erase_annotateCStmt _ _

def sendAllTreesStmts (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match sendAllTreesAnn prog gEnv m0 os0 with
  | .block ss => ss
  | _ => []

noncomputable def sendAllTreesSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  let fst := sendTreeSpec h userExt
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fst.spec

/-- Step one `send_tree(s, (ct_data *)s->fld, codes - 1);` call inside `send_all_trees`. -/
private theorem vc_call_send_tree_core
    {prog : Prog} {gEnv : Env} {m0 mInit mCur : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {sblk0 : Block}
    {lcodes dcodes blcodes codes treeOff pbsz pend0 pendCur bvCur arrN : Nat}
    {biBufCur : BV16} {tLen blLen : Nat → Nat}
    {fld : String} {fd : FieldDesc} {kPost : ContPost}
    {codeVar : String}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hsb0 : mInit.blocks stBid = some sblk0) (hsrw0 : sblk0.perm = .rw)
    (hssz0 : 5968 ≤ sblk0.size) (hsba0 : sblk0.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd) (hoff : fd.off = treeOff)
    (harr : fd.ty = .array (.structTy "ct_data_s") (some arrN))
    (hto_al : treeOff % 2 = 0) (hto_lo : 212 ≤ treeOff) (hto_sz : treeOff + 4 * (codes + 1) ≤ 2748)
    (hc1 : 2 ≤ codes) (hc2 : codes ≤ 286)
    (hcode_lu : (sendAllRegs stBid lcodes dcodes blcodes
        (.int .i32 (BitVec.ofInt IntKind.i32.bits blcodes))).lookup codeVar =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits codes), .int .i32))
    (htLen0 : ∀ i < codes, tLen i ≤ 15 ∧
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (tLen i))))
    (h65_0 : Sem.readVal prog.tags mInit stBid (Int64.ofNat (treeOff + 4 * codes + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hblLen0 : ∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b))))
    (hblCode0 : ∀ b < 19, rleTotalFreq tLen (codes - 1) b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags mInit stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c)))
    (hroom : 8 * pendCur + bvCur + rleTotalBits tLen (codes - 1) blLen ≤ 8 * pbsz)
    (shCur : BitStreamHeap prog.tags mInit os mCur os stBid pbufBid pbsz pend0 pendCur biBufCur bvCur
      ["bi_buf", "bi_valid", "pending"])
    (hk : ∀ (mNext : Mem) (pendNext bvNext : Nat) (biBufNext : BV16),
      bvNext ≤ 16 →
      8 * pendNext + bvNext = 8 * pendCur + bvCur + rleTotalBits tLen (codes - 1) blLen →
      BitStreamHeap prog.tags mInit os mNext os stBid pbufBid pbsz pend0 pendNext biBufNext bvNext
        ["bi_buf", "bi_valid", "pending"] →
      kPost.normal
        { regs := sendAllRegs stBid lcodes dcodes blcodes (.int .i32 (BitVec.ofInt IntKind.i32.bits blcodes))
          stack := [], mem := mNext, os := os }) :
    vcStmtGen true prog zlibPointerConfig (sendAllTreesSpecEnv h userExt).toContracts gEnv .void kPost
      { regs := sendAllRegs stBid lcodes dcodes blcodes (.int .i32 (BitVec.ofInt IntKind.i32.bits blcodes))
        stack := [], mem := mCur, os := os }
      (.expr (.call (.var "send_tree")
        [.var "s", .cast (.ptr ctDataCTy) (.arrow (.var "s") fld),
         .binary .sub (.var codeVar) (.lit 1 .i32 .none .dec none)])) := by
  let fst := sendTreeSpec h userExt
  have hctr_st : (sendAllTreesSpecEnv h userExt).toContracts "send_tree" = some fst.spec.toCallContract := by
    dsimp only [sendAllTreesSpecEnv]
    rw [SpecEnv.toContracts_apply, ← show fst.spec.sym = "send_tree" from fst.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  obtain ⟨sblkC, hsbC, hszC, _, hrwC, _, hbaC⟩ := shCur.stBlk_meta hsb0
  have hpbC : Sem.readVal prog.tags mCur stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) := by simpa [bv_toInt_zero] using shCur.sAt.readField fd_pending_buf (by vc_field_vals_tac)
  have hpendC : Sem.readVal prog.tags mCur stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pendCur)) :=
    by simpa [bv_toInt_zero] using shCur.sAt.readField fd_pending (by vc_field_vals_tac)
  have hbbC : Sem.readVal prog.tags mCur stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBufCur) :=
    by simpa [bv_toInt_zero] using shCur.sAt.readField fd_bi_buf (by vc_field_vals_tac)
  have hbvC : Sem.readVal prog.tags mCur stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bvCur : Int))) :=
    by simpa [bv_toInt_zero] using shCur.sAt.readField fd_bi_valid (by vc_field_vals_tac)
  rcases shCur.pbufBlk with ⟨pblkC, hpblkC, hprwC, hpszC, _⟩
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_send_tree ?_
  dsimp only [CTy.unqual]; rw [hctr_st]; dsimp only [CallSpec.toCallContract]
  refine ⟨fst.sym_eq.symm, fst.retTy_eq.symm, by rw [fst.paramTys_eq], fst.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]; refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_cast_stTree h.prog_tags_eq (sVar := "s") rfl hsbC hfd harr (by rw [hoff]; omega) ?_
  rw [hoff]
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcR_var hcode_lu (by decide) Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_arith (a := codes) (b := 1) (res := ((codes - 1 : Nat) : Int))
    (Or.inr (Or.inl ⟨rfl, by omega⟩)) rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) (by decide)
    (by omega) (by decide) (by omega) ?_
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco : Sem.coerceCallArgs mCur fst.spec.paramTys fst.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
       (.ptr stBid (Int64.ofNat treeOff), .ptr ctDataCTy),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits ((codes - 1 : Nat) : Int)), .int .i32)] =
      some [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff),
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((codes - 1 : Nat) : Int))] := by
    rw [fst.paramTys_eq, fst.variadic_eq]
    dsimp only [treesTU_fn_send_tree, Sem.coerceCallArgs, List.map, List.length,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, guard_true, List.zip, List.zipWith,
      List.mapM, List.mapM.loop, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      Sem.valAsInt?, Sem.ofIntCast, show IntKind.i32.signed = true from rfl,
      bind, Option.bind, pure, Pure.pure, List.reverse, List.reverseAux]
    rw [bv32_ti_ofNat (by omega : codes - 1 < 2 ^ 31)]; rfl
  rw [hco]; dsimp only; rw [fst.pre_eq]
  refine ⟨⟨stBid, pbufBid, sblkC, treeOff, codes - 1, pbsz, pendCur, bvCur, biBufCur, tLen, blLen,
      rfl, shCur.hne, hsbC, hrwC ▸ hsrw0, hszC ▸ hssz0, hbaC ▸ hsba0, shCur.sAt.weaken_vals,
      hpbC, hpendC, hbbC, hbvC, ⟨pblkC, hpblkC, hprwC, hpszC⟩, shCur.bvLe,
      hto_al, hto_lo, by omega, by omega, by omega,
      fun i hi => ⟨(htLen0 i (by omega)).1,
        (bitStream_readVal_u16_eq shCur hsb0 (by omega) (by omega)).trans (htLen0 i (by omega)).2⟩,
      by rw [show codes - 1 + 1 = codes by omega]
         exact (bitStream_readVal_u16_eq shCur hsb0 (by omega) (by omega)).trans h65_0,
      fun b hb => ⟨(hblLen0 b hb).1,
        (bitStream_readVal_u16_eq shCur hsb0 (by omega) (by omega)).trans (hblLen0 b hb).2⟩,
      fun b hb hnz => let ⟨hp, c, hc, hrd⟩ := hblCode0 b hb hnz
        ⟨hp, c, hc, (bitStream_readVal_u16_eq shCur hsb0 (by omega) (by omega)).trans hrd⟩,
      hroom⟩, ?_⟩
  rintro rvN mN osN hpostN
  rw [fst.post_eq] at hpostN
  rcases hpostN with ⟨rfl, rfl, stBidN, pbufBidN, toN, mcN, pbszN, pendC', pendN, bvC', bvN,
    biBufC', biBufN, tLenN, blLenN, hargN, _, _, hpbC', hpendC', _, hbvC', _, hbvN_16,
    htLenN, hblLenN, hbitsN, shCN⟩
  injection hargN with h1 t1; injection h1 with hstN _; subst stBidN
  have hpbufN : pbufBidN = pbufBid := by
    have heq := hpbC'.symm.trans hpbC; injection heq with hp; exact (Val.ptr.inj hp).1
  subst pbufBidN
  have hmcN_eq : mcN = codes - 1 := by
    injection t1 with _ t2; injection t2 with hmc_v _; injection hmc_v with _ hbv
    have hti := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
  subst mcN
  have htoN_eq : toN = treeOff := by
    injection t1 with hto_v _; injection hto_v with _ hoff'
    have hti := congrArg Int64.toInt hoff'
    rw [TreesBuild.int64_ofNat_toInt toN (by omega), TreesBuild.int64_ofNat_toInt treeOff (by omega)] at hti; omega
  subst toN
  have hpendC_eq : pendC' = pendCur := by
    have heq := hpendC'.symm.trans hpendC; injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv
    have hlt1 : pendC' < 2 ^ 64 := by have := shCN.pendMono; have := shCN.pendLe; have := shCN.pbszLt; omega
    have hlt2 : pendCur < 2 ^ 64 := by have := shCur.pendLe; have := shCur.pbszLt; omega
    simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at htn; exact htn
  subst pendC'
  have hbvC_eq : bvC' = bvCur := by
    have heq := hbvC'.symm.trans hbvC; injection heq with hv; injection hv with _ hbv
    have hti := congrArg BitVec.toInt hbv; simp only [IntKind.bits, BitVec.toInt_ofInt] at hti
    rw [Int.bmod_eq_of_le (by omega) (by omega),
      Int.bmod_eq_of_le (by have := shCur.bvLe; omega) (by have := shCur.bvLe; omega)] at hti; omega
  subst bvC'
  have htLen_eq : ∀ i ≤ codes - 1, tLenN i = tLen i := fun i hi => by
    have hCi := (bitStream_readVal_u16_eq shCur hsb0 (by omega) (by omega)).trans (htLen0 i (by omega)).2
    have heq := (htLenN i hi).2.symm.trans hCi; injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (by have := (htLenN i hi).1; omega),
        bv16_tn_ofNat (by have := (htLen0 i (by omega)).1; omega)] at htn; exact htn
  have hblLen_eq : ∀ b < 19, blLenN b = blLen b := fun b hb => by
    have hCb := (bitStream_readVal_u16_eq shCur hsb0 (by omega) (by omega)).trans (hblLen0 b hb).2
    have heq := (hblLenN b hb).2.symm.trans hCb; injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (by have := (hblLenN b hb).1; omega),
        bv16_tn_ofNat (by have := (hblLen0 b hb).1; omega)] at htn; exact htn
  have hrle_eq := rleBitsRun_congr htLen_eq hblLen_eq (fun i hi => (htLenN i hi).1) (codes - 1 + 1) (by omega)
  change rleTotalBits tLenN (codes - 1) blLenN = rleTotalBits tLen (codes - 1) blLen at hrle_eq
  rw [hrle_eq] at hbitsN
  have sh0N := bitStream_trans_bs shCur (shCN.with_pbsz hpblkC (by omega) hpszC shCur.pbszLt)
  exact hk mN pendN bvN biBufN hbvN_16 hbitsN sh0N

/-- List-level wrapper of `vc_call_send_tree_core`. -/
private theorem vc_call_send_tree_st
    {prog : Prog} {gEnv : Env} {m0 mInit mCur : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {sblk0 : Block}
    {lcodes dcodes blcodes codes treeOff pbsz pend0 pendCur bvCur arrN : Nat}
    {biBufCur : BV16} {tLen blLen : Nat → Nat}
    {fld : String} {fd : FieldDesc} {rest : List AnnStmt} {kPost : ContPost}
    {codeVar : String}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hsb0 : mInit.blocks stBid = some sblk0) (hsrw0 : sblk0.perm = .rw)
    (hssz0 : 5968 ≤ sblk0.size) (hsba0 : sblk0.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd) (hoff : fd.off = treeOff)
    (harr : fd.ty = .array (.structTy "ct_data_s") (some arrN))
    (hto_al : treeOff % 2 = 0) (hto_lo : 212 ≤ treeOff) (hto_sz : treeOff + 4 * (codes + 1) ≤ 2748)
    (hc1 : 2 ≤ codes) (hc2 : codes ≤ 286)
    (hcode_lu : (sendAllRegs stBid lcodes dcodes blcodes
        (.int .i32 (BitVec.ofInt IntKind.i32.bits blcodes))).lookup codeVar =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits codes), .int .i32))
    (htLen0 : ∀ i < codes, tLen i ≤ 15 ∧
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (tLen i))))
    (h65_0 : Sem.readVal prog.tags mInit stBid (Int64.ofNat (treeOff + 4 * codes + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hblLen0 : ∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags mInit stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b))))
    (hblCode0 : ∀ b < 19, rleTotalFreq tLen (codes - 1) b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags mInit stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c)))
    (hroom : 8 * pendCur + bvCur + rleTotalBits tLen (codes - 1) blLen ≤ 8 * pbsz)
    (shCur : BitStreamHeap prog.tags mInit os mCur os stBid pbufBid pbsz pend0 pendCur biBufCur bvCur
      ["bi_buf", "bi_valid", "pending"])
    (hk : ∀ (mNext : Mem) (pendNext bvNext : Nat) (biBufNext : BV16),
      bvNext ≤ 16 →
      8 * pendNext + bvNext = 8 * pendCur + bvCur + rleTotalBits tLen (codes - 1) blLen →
      BitStreamHeap prog.tags mInit os mNext os stBid pbufBid pbsz pend0 pendNext biBufNext bvNext
        ["bi_buf", "bi_valid", "pending"] →
      vcStmtListGen true prog zlibPointerConfig (sendAllTreesSpecEnv h userExt).toContracts gEnv .void kPost
        { regs := sendAllRegs stBid lcodes dcodes blcodes (.int .i32 (BitVec.ofInt IntKind.i32.bits blcodes))
          stack := [], mem := mNext, os := os } rest) :
    vcStmtListGen true prog zlibPointerConfig (sendAllTreesSpecEnv h userExt).toContracts gEnv .void kPost
      { regs := sendAllRegs stBid lcodes dcodes blcodes (.int .i32 (BitVec.ofInt IntKind.i32.bits blcodes))
        stack := [], mem := mCur, os := os }
      (.expr (.call (.var "send_tree")
        [.var "s", .cast (.ptr ctDataCTy) (.arrow (.var "s") fld),
         .binary .sub (.var codeVar) (.lit 1 .i32 .none .dec none)]) :: rest) := by
  cases rest with
  | nil =>
    rw [vcStmtListGen_singleton_mk]
    refine vc_call_send_tree_core h userExt hsb0 hsrw0 hssz0 hsba0 hfd hoff harr hto_al hto_lo hto_sz
      hc1 hc2 hcode_lu htLen0 h65_0 hblLen0 hblCode0 hroom shCur
      (fun mN pN bN bbN h1 h2 h3 => ?_)
    have := hk mN pN bN bbN h1 h2 h3
    rwa [vcStmtListGen_nil_mk] at this
  | cons hd2 tl =>
    rw [vcStmtListGen_cons_mk]
    exact vc_call_send_tree_core h userExt hsb0 hsrw0 hssz0 hsba0 hfd hoff harr hto_al hto_lo hto_sz
      hc1 hc2 hcode_lu htLen0 h65_0 hblLen0 hblCode0 hroom shCur hk

theorem sendAllTrees_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (sendAllTreesSpecEnv h userExt)
      treesTU_fn_send_all_trees (sendAllTreesAnn prog gEnv m0 os0)
      (SendAllTreesPre prog gEnv m0 os0) (SendAllTreesPost prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlg0, stBid, pbufBid, sblk, lcodes, dcodes, blcodes, pbsz, pend0, biValid0,
    biBuf0, lLen, dLen, blLen, rfl, hne, hsb0, hsrw0, hssz0, hsba0, hs0,
    hpb0, hpend0, hbb0, hbv0, ⟨pblk0, hpblk0, hprw0, hpsz0⟩, hbv0_16,
    hlc1, hlc2, hdc1, hdc2, hbc1, hbc2, hlLen0, h65L, hdLen0, h65D, hblLen0, hblCode0, hroom0⟩
  have sh0 : BitStreamHeap prog.tags m os m os stBid pbufBid pbsz pend0 pend0 biBuf0 biValid0
      ["bi_buf", "bi_valid", "pending"] :=
    (BitStreamHeap.init hne hs0 hpb0 hpend0 hbb0 hbv0 ⟨pblk0, hpblk0, hprw0, hpsz0⟩ (by omega) hbv0_16).widen_written
      (fun _ hw => by cases hw)
  obtain ⟨b_blo, blk_blo, hblo_lu, hblo_b, hblo_ro, _, hblo_sz, _, _, hblo_rd⟩ := h.bl_order_prop
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hsz_cu8 : sizeofTy prog.tags (.const_ (.typedef "uch" (.int .u8))) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  dsimp only [treesTU_fn_send_all_trees, sendAllTreesAnn, loopAt1, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk]; dsimp only [vcDeclList]
  refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ?_⟩
  -- 1..3: three header `send_bits` calls (`5 + 5 + 4 = 14` bits)
  rw [vcStmtListGen_cons_mk]
  refine vc_send_bits_bs (lenVal := 5) sh0 rfl rfl (by decide) (by decide) (by omega)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, .i32, _, rfl, rfl⟩)
    (by
      rw [vcExprR_paren_mk, vcExprR_binary_mk]; refine vcR_var rfl (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := lcodes) (b := 257) (res := ((lcodes - 257 : Nat) : Int))
        (Or.inr (Or.inl ⟨rfl, by omega⟩)) rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) (by decide)
        (by omega) (by decide) (by omega) ⟨rfl, rfl, rfl, .i32, _, rfl, ?_⟩
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      rw [bv32_ti_ofNat (by omega : lcodes - 257 < 2 ^ 31)]
      simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : lcodes - 257 < 65536)]
      omega)
    (fun m1 pend1 bv1 biBuf1 hbv1_16 hb1 sh1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine vc_send_bits_bs (lenVal := 5) sh1 rfl rfl (by decide) (by decide) (by omega)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, .i32, _, rfl, rfl⟩)
    (by
      rw [vcExprR_paren_mk, vcExprR_binary_mk]; refine vcR_var rfl (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := dcodes) (b := 1) (res := ((dcodes - 1 : Nat) : Int))
        (Or.inr (Or.inl ⟨rfl, by omega⟩)) rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) (by decide)
        (by omega) (by decide) (by omega) ⟨rfl, rfl, rfl, .i32, _, rfl, ?_⟩
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      rw [bv32_ti_ofNat (by omega : dcodes - 1 < 2 ^ 31)]
      simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : dcodes - 1 < 65536)]
      omega)
    (fun m2 pend2 bv2 biBuf2 hbv2_16 hb2 sh2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine vc_send_bits_bs (lenVal := 4) sh2 rfl rfl (by decide) (by decide) (by omega)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, .i32, _, rfl, rfl⟩)
    (by
      rw [vcExprR_paren_mk, vcExprR_binary_mk]; refine vcR_var rfl (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := blcodes) (b := 4) (res := ((blcodes - 4 : Nat) : Int))
        (Or.inr (Or.inl ⟨rfl, by omega⟩)) rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) (by decide)
        (by omega) (by decide) (by omega) ⟨rfl, rfl, rfl, .i32, _, rfl, ?_⟩
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      rw [bv32_ti_ofNat (by omega : blcodes - 4 < 2 ^ 31)]
      simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : blcodes - 4 < 65536)]
      omega)
    (fun m3 pend3 bv3 biBuf3 hbv3_16 hb3 sh03 => ?_)
  -- 4. `for (rank = 0; rank < blcodes; rank++) { send_bits(s, s->bl_tree[bl_order[rank]].Len, 3); }`
  dsimp only; rw [vcStmtListGen_cons_mk]
  obtain ⟨sblk3, hsb3, hsz3, _, _, _, _⟩ := sh03.stBlk_meta hsb0
  have hpb3 : Sem.readVal prog.tags m3 stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) := by simpa [bv_toInt_zero] using sh03.sAt.readField fd_pending_buf (by vc_field_vals_tac)
  have hpend3 : Sem.readVal prog.tags m3 stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend3)) :=
    by simpa [bv_toInt_zero] using sh03.sAt.readField fd_pending (by vc_field_vals_tac)
  have hbb3 : Sem.readVal prog.tags m3 stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf3) :=
    by simpa [bv_toInt_zero] using sh03.sAt.readField fd_bi_buf (by vc_field_vals_tac)
  have hbv3 : Sem.readVal prog.tags m3 stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv3 : Int))) :=
    by simpa [bv_toInt_zero] using sh03.sAt.readField fd_bi_valid (by vc_field_vals_tac)
  rcases sh03.pbufBlk with ⟨pblk3, hpblk3, hprw3, hpsz3, _⟩
  have sh3_id : BitStreamHeap prog.tags m3 os m3 os stBid pbufBid pbsz pend3 pend3 biBuf3 bv3
      ["bi_buf", "bi_valid", "pending"] :=
    (BitStreamHeap.init sh03.hne sh03.sAt.weaken_vals hpb3 hpend3 hbb3 hbv3
      ⟨pblk3, hpblk3, hprw3, hpsz3⟩ sh03.pendLe hbv3_16).widen_written (fun _ hw => by cases hw)
  have hblLen3 : ∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags m3 stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b))) :=
    fun b hb => ⟨(hblLen0 b hb).1,
      (bitStream_readVal_u16_eq sh03 hsb0 (by omega) (by omega)).trans (hblLen0 b hb).2⟩
  refine vcStmtGen_forLoop_intro ?hinit ?hstep
  case hinit =>
    dsimp only [↓reduceIte]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    try dsimp only
    exact ⟨stBid, pbufBid, sblk3, lcodes, dcodes, blcodes, 0, pbsz, pend3, bv3, pend3, bv3, biBuf3, blLen, .undef,
      rfl, rfl, rfl, sh03.libGlobalsOk hlg0, hlc1, hlc2, hdc1, hdc2, hbc1, hbc2, by omega,
      by change (BitVec.ofInt IntKind.i32.bits blcodes).toInt.toNat -
           (BitVec.ofInt IntKind.i32.bits (0 : Nat)).toInt.toNat = blcodes - 0
         rw [bv32_toNat_ofInt (by omega)]; rfl,
      rfl, rfl, hsb3, hsz3 ▸ hssz0, hpb3, hpend3, hbv3, hbv3_16, hbv3_16,
      hblLen3, by omega, by omega, sh3_id⟩
  case hstep =>
    rintro measK ⟨rK, stkK, mK, osK⟩
      ⟨stBid', pbufBid', sblk3', lc', dc', bc', rk, pbsz', pend3', bv3', pendK, bvK, biBufK, blLen', _,
       hstkK, _, hosK, hlg3', _, hlc2', _, hdc2', _, hbc2', hrk_le, hmeasK, hr0, hr1,
       hsb3', hsz3', hpb3', hpend3', hbv3', hbv3'_16, hbvK_16, hblLen3', hroom3', hbitsK, sh3K⟩
    dsimp only at hstkK hosK hr0 hr1 hsb3' hpb3' hpend3' hbv3' sh3K
    subst stkK osK rK
    have ⟨est, elc, edc, ebc, _⟩ :=
      sendAllRegs_inj (st1 := stBid) (lc1 := lcodes) (dc1 := dcodes) (bc1 := blcodes) (r1 := .undef)
        (st2 := stBid') (lc2 := lc') (dc2 := dc') (bc2 := bc')
        (hl1 := by omega) (hl2 := by omega) (hd1 := by omega) (hd2 := by omega)
        (hb1 := by omega) (hb2 := by omega) hr0
    subst stBid' lc' dc' bc'
    rw [hsb3, Option.some.injEq] at hsb3'; subst sblk3'
    have hpbuf_eq : pbufBid' = pbufBid := by
      have heq := hpb3'.symm.trans hpb3; injection heq with hp; exact (Val.ptr.inj hp).1
    subst pbufBid'
    have hpend3_eq : pend3' = pend3 := by
      have heq := hpend3'.symm.trans hpend3; injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv
      have hlt1 : pend3' < 2 ^ 64 := by have := sh3K.pendMono; have := sh3K.pendLe; have := sh3K.pbszLt; omega
      have hlt2 : pend3 < 2 ^ 64 := by have := sh03.pendLe; have := sh03.pbszLt; omega
      simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at htn; exact htn
    subst pend3'
    have hbv3_eq : bv3' = bv3 := by
      have heq := hbv3'.symm.trans hbv3; injection heq with hv; injection hv with _ hbv
      have hti := congrArg BitVec.toInt hbv; simp only [IntKind.bits, BitVec.toInt_ofInt] at hti
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at hti; omega
    subst bv3'
    dsimp only [↓reduceIte]; rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcBin_i32_cmp (a := rk) (b := blcodes) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
    by_cases hrk_lt : rk < blcodes
    · rw [cmpOrd_lt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      obtain ⟨sblkK, hsbK, hszK, _, _, _, _⟩ := sh3K.stBlk_meta hsb3
      have hblo_mK := TreesCore.libGlobals_ro_block_eq h (sh3K.libGlobalsOk hlg3') hblo_b hblo_ro
      obtain ⟨bvo, hblo_r0, hbvo_eq, _⟩ := hblo_rd rk (by omega)
      have hblo_rK : Sem.readVal prog.tags mK b_blo (Int64.ofNat (0 + 1 * rk)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 (blOrderNat rk))) := by
        rw [Nat.zero_add, Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hblo_mK.trans hblo_b.symm),
          ← blOrderNat_bv_eq (by omega), ← hbvo_eq]
        exact hblo_r0
      have hbo_lt : blOrderNat rk < 19 := blOrderNat_lt_19 (by omega)
      have hdl_K := (bitStream_readVal_u16_eq sh3K hsb3 (by omega) (by omega)).trans (hblLen3' _ hbo_lt).2
      have hbl_rk7 : blLen' (blOrderNat rk) ≤ 7 := (hblLen3' _ hbo_lt).1
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
      refine vc_send_bits_bs (lenVal := 3) sh3K rfl rfl (by decide) (by decide) (by omega)
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, .i32, _, rfl, rfl⟩)
        (by
          refine TreesBuild.vcExprR_ctData_read
            (el := .structTy "ct_data_s") (baseOff := 2748) (idx := blOrderNat rk) (foff := 2)
            h.prog_tags_eq rfl hsz_ct hsbK (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
            (vcExprR_arrow_array h.prog_tags_eq rfl hsbK fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
            (vcExprR_arr_elem (el := .const_ (.typedef "uch" (.int .u8))) (baseOff := 0) (elemSz := 1) (idx := rk)
              rfl hsz_cu8 (by decide) hblo_mK (by omega) (by omega)
              (vcExprR_gArr rfl rfl hblo_lu ⟨rfl, rfl, rfl, rfl, rfl⟩)
              (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl,
                by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact bv32_ti_ofNat (by omega)⟩)
              hblo_rK
              ⟨rfl, rfl, rfl, .u8, _, rfl,
                by simp only [show IntKind.u8.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
                  IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : blOrderNat rk < 256)]⟩)
            hdl_K
            ⟨rfl, rfl, rfl, .u16, BitVec.ofNat 16 (blLen' (blOrderNat rk)), rfl, ?_⟩
          simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
            IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : blLen' (blOrderNat rk) < 65536)]
          omega)
        (fun mK2 pendK2 bvK2 biBufK2 hbvK2_16 hbK2 sh3K2 => ?_)
      dsimp only [SymState.exitBlock]
      simp only [sendAllRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      refine vcD_var_incDec_i32 (op := .postInc) (a := rk) (a' := ((rk + 1 : Nat) : Int))
        rfl (by dsimp only; omega) (by omega) (by omega) ?_
      dsimp only; rw [sendAllRegs_set_rank]
      have hmeasK2 : (sendAllLoopAnn prog gEnv m0 os0).meas {
          regs := sendAllRegs stBid lcodes dcodes blcodes (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rk + 1 : Nat) : Int)))
          stack := [], mem := mK2, os := os } = blcodes - (rk + 1) := by
        change (BitVec.ofInt IntKind.i32.bits blcodes).toInt.toNat -
          (BitVec.ofInt IntKind.i32.bits ((rk + 1 : Nat) : Int)).toInt.toNat = _
        rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)]
      exact ⟨by rw [hmeasK2, hmeasK]; omega,
        stBid, pbufBid, sblk3, lcodes, dcodes, blcodes, rk + 1, pbsz', pend3, bv3, pendK2, bvK2,
        biBufK2, blLen', .undef, rfl, rfl, rfl, hlg3', hlc1, hlc2, hdc1, hdc2, hbc1, hbc2,
        by omega, hmeasK2, rfl, rfl, hsb3, hsz3', hpb3, hpend3, hbv3, hbv3_16, hbvK2_16,
        hblLen3', hroom3', by omega, sh3K2⟩
    · obtain rfl : blcodes = rk := by omega
      rw [cmpOrd_lt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have sh04 := bitStream_trans_bs sh03 (sh3K.with_pbsz hpblk3 (by omega) hpsz3 sh03.pbszLt)
      refine vc_call_send_tree_st (codes := lcodes) (treeOff := 212) (codeVar := "lcodes")
        h userExt hsb0 hsrw0 hssz0 hsba0 fd_dyn_ltree rfl rfl
        (by decide) (by decide) (by omega) (by omega) hlc2 rfl hlLen0 h65L hblLen0
        (fun b hb hnz => hblCode0 b hb (by omega)) (by omega) sh04
        (fun m5 pend5 bv5 biBuf5 _ hbits5 sh05 => ?_)
      refine vc_call_send_tree_st (codes := dcodes) (treeOff := 2504) (codeVar := "dcodes")
        h userExt hsb0 hsrw0 hssz0 hsba0 fd_dyn_dtree rfl rfl
        (by decide) (by decide) (by omega) hdc1 (by omega) rfl hdLen0 h65D hblLen0
        (fun b hb hnz => hblCode0 b hb (by omega)) (by omega) sh05
        (fun m6 pend6 bv6 biBuf6 hbv6_16 hbits6 sh06 => ?_)
      rw [vcStmtListGen_nil_mk]
      dsimp only [SymState.exitBlock, SymState.exitFn]
      simp only [List.take_nil, List.drop_nil, List.map_nil, freeStack_nil]
      exact ⟨rfl, rfl, sh06.libGlobalsOk hlg0,
        stBid, pbufBid, lcodes, dcodes, blcodes, pbsz, pend0, pend6, biValid0, bv6,
        biBuf0, biBuf6, lLen, dLen, blLen, rfl, hlc1, hlc2, hdc1, hdc2, hbc1, hbc2,
        hpb0, hpend0, hbb0, hbv0, hbv0_16, hbv6_16, hlLen0, hdLen0, hblLen0,
        by omega, sh06⟩

noncomputable def sendAllTreesSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_send_all_trees
      (SendAllTreesPre prog gEnv m0 os0) (SendAllTreesPost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (sendAllTreesSpecEnv h userExt)
    treesTU_fn_send_all_trees (sendAllTreesAnn prog gEnv m0 os0)
    (SendAllTreesPre prog gEnv m0 os0) (SendAllTreesPost prog gEnv m0 os0)
    h.prog_fns_send_all_trees (sendAllTreesAnn_erase prog gEnv m0 os0)
    (fun p hp => by simp [treesTU_fn_send_all_trees] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (sendAllTrees_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨_, stBid, pbufBid, sblk, _, _, _, _, _, _, _, _, _, _, rfl, _, hsb, _, _, _, _, hpb_c, _, _, _, ⟨pblk, hpblk, _⟩, _⟩
      ⟨rfl, rfl, _, stBid', pbufBid', _, _, _, _, _, _, _, _, _, _, _, _, _, harg, _, _, _, _, _, _, hpb_m, _, _, _, _, _, _, _, _, _, sh⟩
    injection harg with h1 _; injection h1 with hst _; subst stBid'
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hsb
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hpb_eq : pbufBid' = pbufBid := by
      have heq := hpb_m.symm.trans ((readVal_eq_of_blocks_eq prog.tags (hslot.agree stBid hst_not) _ _).trans hpb_c)
      injection heq with hp; exact (Val.ptr.inj hp).1
    subst pbufBid'
    exact ⟨[], fun b => b = stBid ∨ b = pbufBid, fun _ => False, fun _ => False, sh.eff_blocks_both,
      fun x hx => ⟨fun ht => touchesBlock_nil x ht,
        fun hor => by rcases hor with rfl | rfl; exact hst_not hx; exact hpbuf_not hx⟩⟩
  case hext =>
    rintro m1 m1' m2' os1 os2 args rv hnb hblks
      ⟨rfl, rfl, hlg', stBid, pbufBid, lcodes, dcodes, blcodes, pbsz, pend0, pend', biValid0, biValid',
       biBuf0, biBuf', lLen, dLen, blLen, harg, hlc1, hlc2, hdc1, hdc2, hbc1, hbc2,
       hpb, hpend, hbb, hbv, hbv0, hbv', hlLen, hdLen, hblLen, hbits, sh⟩
    exact ⟨rfl, rfl, LibGlobalsOk.congr_blocks hblks hlg',
      stBid, pbufBid, lcodes, dcodes, blcodes, pbsz, pend0, pend', biValid0, biValid',
      biBuf0, biBuf', lLen, dLen, blLen, harg, hlc1, hlc2, hdc1, hdc2, hbc1, hbc2,
      hpb, hpend, hbb, hbv, hbv0, hbv', hlLen, hdLen, hblLen, hbits, sh.of_mem_ext hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlg, stBid, pbufBid, sblk, lcodes, dcodes, blcodes, pbsz, pend0, biValid0,
       biBuf0, lLen, dLen, blLen, rfl, hne, hsb, hsrw, hssz, hsba, hs0,
       hpb, hpend, hbb, hbv, ⟨pblk, hpblk, hprw, hpsz⟩, hbv0,
       hlc1, hlc2, hdc1, hdc2, hbc1, hbc2, hlLen0, h65L, hdLen0, h65D, hblLen0, hblCode0, hroom⟩
    have hst_eq := hslot.agree stBid (hslot.not_mem_of_some hsb)
    have hpb_eq := hslot.agree pbufBid (hslot.not_mem_of_some hpblk)
    exact ⟨hslot.libGlobalsOk hlg, stBid, pbufBid, sblk, lcodes, dcodes, blcodes, pbsz, pend0, biValid0,
      biBuf0, lLen, dLen, blLen, rfl, hne, hst_eq.trans hsb, hsrw, hssz, hsba, hs0.of_blocks_eq hst_eq,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpend,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbv,
      ⟨pblk, hpb_eq.trans hpblk, hprw, hpsz⟩, hbv0, hlc1, hlc2, hdc1, hdc2, hbc1, hbc2,
      fun i hi => ⟨(hlLen0 i hi).1, (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans (hlLen0 i hi).2⟩,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans h65L,
      fun i hi => ⟨(hdLen0 i hi).1, (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans (hdLen0 i hi).2⟩,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans h65D,
      fun b hb => ⟨(hblLen0 b hb).1, (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans (hblLen0 b hb).2⟩,
      fun b hb hnz => let ⟨hp, c, hc, hrd⟩ := hblCode0 b hb hnz
        ⟨hp, c, hc, (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hrd⟩,
      hroom⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨hlg_c, stBid, pbufBid, sblk, _, _, _, _, _, _, _, _, _, _, rfl, _, hsb, _, _, _, _, hpb_c, _, _, _, ⟨pblk, hpblk, _⟩, _⟩
      ⟨rfl, rfl, hlg_a, stBid', pbufBid', lcodes, dcodes, blcodes, pbsz, pend0, pend', biValid0, biValid',
       biBuf0, biBuf', lLen, dLen, blLen, harg, hlc1, hlc2, hdc1, hdc2, hbc1, hbc2,
       hpb_m, hpend, hbb, hbv, hbv0, hbv', hlLen, hdLen, hblLen, hbits, sh⟩
    have harg' := harg
    injection harg' with h1 _; injection h1 with hst _; subst stBid'
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hsb
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hst_eq := hslot.agree stBid hst_not
    have hpb_eq : pbufBid' = pbufBid := by
      have heq := hpb_m.symm.trans ((readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb_c)
      injection heq with hp; exact (Val.ptr.inj hp).1
    subst pbufBid'
    exact ⟨rfl, rfl, hslot.drop_libGlobalsOk hlg_c hlg_a,
      stBid, pbufBid, lcodes, dcodes, blcodes, pbsz, pend0, pend', biValid0, biValid',
      biBuf0, biBuf', lLen, dLen, blLen, harg, hlc1, hlc2, hdc1, hdc2, hbc1, hbc2,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hpb_m,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hpend,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbv,
      hbv0, hbv',
      fun i hi => ⟨(hlLen i hi).1, (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans (hlLen i hi).2⟩,
      fun i hi => ⟨(hdLen i hi).1, (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans (hdLen i hi).2⟩,
      fun b hb => ⟨(hblLen b hb).1, (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans (hblLen b hb).2⟩,
      hbits, sh.dropBlks_step hslot hst_not hpbuf_not⟩

/-! ## 2. Pure Bit-Stream Prefix Non-Overlap & `pbsz = 4 * litBuf` Fit Bounds -/

def staticLtreeLen (i : Nat) : Nat := (staticLtreeVals[i]!).2
def staticDtreeLen (_ : Nat) : Nat := 5

/-- Exact bits emitted by `compress_block` for one `(dist, lc)` triple. -/
def symStepBits (lLen dLen : Nat → Nat) (dist lc : Nat) : Nat :=
  if dist = 0 then
    lLen lc
  else
    let lcode := (Zlib.Tables.treesH_vals__length_code[lc]!).toNat
    let dm1 := dist - 1
    let dcode := (Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]!).toNat
    lLen (lcode + 257) + extraLbitsNat (lcode + 257) + dLen dcode + extraDbitsNat dcode

/-- Cumulative bits emitted by `compress_block` across the first `k` symbols in `sym_buf`. -/
def symCumBits (lLen dLen : Nat → Nat) (pblk : Block) (litBuf : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => symCumBits lLen dLen pblk litBuf k + symStepBits lLen dLen (symDistAt pblk litBuf k) (symLcAt pblk litBuf k)

private theorem symLcAt_lt256 (pblk : Block) (litBuf k : Nat) : symLcAt pblk litBuf k < 256 := by
  unfold symLcAt
  cases pblk.bytes (litBuf + 3 * k + 2) with
  | byte u => exact u.toBitVec.isLt
  | _ => exact (by decide : (0 : Nat) < 256)

private theorem lcode_lt_29 {lc : Nat} (hlc : lc < 256) :
    (Zlib.Tables.treesH_vals__length_code[lc]!).toNat < 29 := by
  have hall : (List.range 256).all (fun x => decide ((Zlib.Tables.treesH_vals__length_code[x]!).toNat < 29)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall lc (List.mem_range.mpr hlc))

private theorem dcode_lt_30 {dm1 : Nat} (hdm1 : dm1 < 32768) :
    (Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]!).toNat < 30 := by
  have hall : (List.range 512).all (fun j => decide ((Zlib.Tables.treesH_vals__dist_code[j]!).toNat < 30)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall (if dm1 < 256 then dm1 else 256 + dm1 / 128)
    (List.mem_range.mpr (by split <;> omega)))

/-- Exact identity between `symCumBits + lLen 256` and the `gen_bitlen` frequency-weighted bit sum. -/
theorem symCumBits_eq_freq_sum (lLen dLen : Nat → Nat) (pblk : Block) (litBuf : Nat) :
    ∀ n, (∀ k < n, symDistAt pblk litBuf k ≤ 32768) →
      symCumBits lLen dLen pblk litBuf n + lLen 256 =
        rs (fun i => symLtreeFreq pblk litBuf n i * (lLen i + extraLbitsNat i)) 286 +
        rs (fun i => symDtreeFreq pblk litBuf n i * (dLen i + extraDbitsNat i)) 30
  | 0, _ => by
    have hl : rs (fun i => symLtreeFreq pblk litBuf 0 i * (lLen i + extraLbitsNat i)) 286 = lLen 256 := by
      rw [rs_congr (G := fun i => if i = 256 then lLen i + extraLbitsNat i else 0)
        (fun i _ => by simp only [symLtreeFreq]; split <;> simp)]
      rw [rs_single, ite_eq_left (by decide : 256 < 286), show extraLbitsNat 256 = 0 from rfl, Nat.add_zero]
    have hd : rs (fun i => symDtreeFreq pblk litBuf 0 i * (dLen i + extraDbitsNat i)) 30 = 0 :=
      rs_eq_zero (fun _ _ => by simp [symDtreeFreq])
    simp [symCumBits, hl, hd]
  | n + 1, hdist => by
    have ih := symCumBits_eq_freq_sum lLen dLen pblk litBuf n (fun k hk => hdist k (by omega))
    let d := symDistAt pblk litBuf n
    let lc := symLcAt pblk litBuf n
    have hlc := symLcAt_lt256 pblk litBuf n
    have hd_le := hdist n (by omega)
    by_cases hd0 : d = 0
    · have hl_s : rs (fun i => symLtreeFreq pblk litBuf (n + 1) i * (lLen i + extraLbitsNat i)) 286 =
          rs (fun i => symLtreeFreq pblk litBuf n i * (lLen i + extraLbitsNat i)) 286 + lLen lc := by
        rw [rs_congr (G := fun i => symLtreeFreq pblk litBuf n i * (lLen i + extraLbitsNat i) +
            (if i = lc then lLen i + extraLbitsNat i else 0))
          (fun i _ => by
            simp only [symLtreeFreq, show symDistAt pblk litBuf n = 0 from hd0, beq_self_eq_true, ↓reduceIte]
            by_cases he : symLcAt pblk litBuf n = i
            · have he' : i = lc := he.symm
              rw [ite_eq_left he, ite_eq_left he', Nat.add_mul, Nat.one_mul]
            · have he' : ¬ i = lc := fun h => he h.symm
              rw [ite_eq_right he, ite_eq_right he', Nat.add_zero, Nat.add_zero])]
        rw [rs_add, rs_single, ite_eq_left (by omega : lc < 286),
          show extraLbitsNat lc = 0 by simp [extraLbitsNat, show lc < 257 by omega], Nat.add_zero]
      have hd_s : rs (fun i => symDtreeFreq pblk litBuf (n + 1) i * (dLen i + extraDbitsNat i)) 30 =
          rs (fun i => symDtreeFreq pblk litBuf n i * (dLen i + extraDbitsNat i)) 30 :=
        rs_congr (fun i _ => by simp [symDtreeFreq, show symDistAt pblk litBuf n = 0 from hd0])
      simp only [symCumBits, symStepBits, show symDistAt pblk litBuf n = 0 from hd0, ↓reduceIte, hl_s, hd_s]
      have : lLen lc = lLen (symLcAt pblk litBuf n) := rfl
      omega
    · let lcode := (Zlib.Tables.treesH_vals__length_code[lc]!).toNat
      let dm1 := d - 1
      let dcode := (Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]!).toNat
      have hlc29 : lcode < 29 := lcode_lt_29 hlc
      have hdc30 : dcode < 30 := dcode_lt_30 (by omega)
      have hl_s : rs (fun i => symLtreeFreq pblk litBuf (n + 1) i * (lLen i + extraLbitsNat i)) 286 =
          rs (fun i => symLtreeFreq pblk litBuf n i * (lLen i + extraLbitsNat i)) 286 +
            (lLen (lcode + 257) + extraLbitsNat (lcode + 257)) := by
        have hbeq : (symDistAt pblk litBuf n == 0) = false := beq_false_of_ne hd0
        rw [rs_congr (G := fun i => symLtreeFreq pblk litBuf n i * (lLen i + extraLbitsNat i) +
            (if i = lcode + 257 then lLen i + extraLbitsNat i else 0))
          (fun i _ => by
            simp only [symLtreeFreq, hbeq, Bool.false_eq_true, ↓reduceIte]
            change (symLtreeFreq pblk litBuf n i + if lcode + 257 = i then 1 else 0) * _ = _
            by_cases he : lcode + 257 = i
            · subst he; simp [Nat.add_mul]
            · simp [he, Ne.symm he])]
        rw [rs_add, rs_single, ite_eq_left (by omega : lcode + 257 < 286)]
      have hd_s : rs (fun i => symDtreeFreq pblk litBuf (n + 1) i * (dLen i + extraDbitsNat i)) 30 =
          rs (fun i => symDtreeFreq pblk litBuf n i * (dLen i + extraDbitsNat i)) 30 +
            (dLen dcode + extraDbitsNat dcode) := by
        rw [rs_congr (G := fun i => symDtreeFreq pblk litBuf n i * (dLen i + extraDbitsNat i) +
            (if i = dcode then dLen i + extraDbitsNat i else 0))
          (fun i _ => by
            simp only [symDtreeFreq]
            rw [ite_eq_left (show symDistAt pblk litBuf n ≠ 0 from hd0)]
            by_cases he : dcode = i
            · rw [ite_eq_left he, ite_eq_left he.symm, Nat.add_mul, Nat.one_mul]
            · rw [ite_eq_right he, ite_eq_right (fun h => he h.symm), Nat.add_zero, Nat.add_zero])]
        rw [rs_add, rs_single, ite_eq_left hdc30]
      have hst_b : symStepBits lLen dLen (symDistAt pblk litBuf n) (symLcAt pblk litBuf n) =
          lLen (lcode + 257) + extraLbitsNat (lcode + 257) + dLen dcode + extraDbitsNat dcode := by
        simp [symStepBits, show symDistAt pblk litBuf n ≠ 0 from hd0, lcode, dm1, dcode, d, lc]
      rw [symCumBits, hst_b, hl_s, hd_s]; omega

theorem static_symStepBits_bounds {dist lc : Nat} (hd : dist ≤ 32768) (hlc : lc < 256) :
    (dist = 0 → symStepBits staticLtreeLen staticDtreeLen dist lc ≤ 9) ∧
    symStepBits staticLtreeLen staticDtreeLen dist lc ≤ 31 := by
  by_cases hd0 : dist = 0
  · subst hd0
    have hl9 : staticLtreeLen lc ≤ 9 := staticLtreeLen_le lc (by omega)
    simp only [symStepBits, ↓reduceIte]
    exact ⟨fun _ => hl9, by omega⟩
  · refine ⟨fun h => False.elim (hd0 h), ?_⟩
    simp only [symStepBits, hd0, ↓reduceIte]
    have hlc29 := lcode_lt_29 hlc
    have hdc30 := dcode_lt_30 (dm1 := dist - 1) (by omega)
    have hl13 : (List.range 29).all (fun c => decide (staticLtreeLen (c + 257) + extraLbitsNat (c + 257) ≤ 13)) = true := by decide
    have h1 := of_decide_eq_true (List.all_eq_true.mp hl13 _ (List.mem_range.mpr hlc29))
    have h2 : ∀ x, staticDtreeLen x = 5 := fun _ => rfl
    simp only [h2]
    have h3 := extraDbitsNat_le _ hdc30
    omega

theorem static_symCumBits_le_31 {pblk : Block} {litBuf : Nat} :
    ∀ k, (∀ j < k, symDistAt pblk litBuf j ≤ 32768) →
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf k ≤ 31 * k
  | 0, _ => by simp [symCumBits]
  | k + 1, hd => by
    have ih := static_symCumBits_le_31 k (fun j hj => hd j (by omega))
    have hs := (static_symStepBits_bounds (hd k (by omega)) (symLcAt_lt256 pblk litBuf k)).2
    rw [symCumBits]; omega

/-- Unconditional bit-stream safety for `STATIC_TREES`:
1. Cumulative bit position at every symbol boundary `j ≤ n` (`n ≤ litBuf - 1`) stays strictly below
   `8 * (litBuf + 3 * j)` (so `pend_j < litBuf + 3 * j`, never overwriting unread `sym_buf[3 * j .. 3 * n)`).
2. Total bits (including `END_BLOCK` and up to 16 bits of `bi_windup`) fit in `pbsz = 4 * litBuf`. -/
theorem static_compress_bounds {pblk : Block} {litBuf pbsz n bv0 : Nat}
    (hlb : 128 ≤ litBuf) (hpbsz : pbsz = 4 * litBuf) (hn : n ≤ litBuf - 1) (hbv0 : bv0 ≤ 16)
    (hdist : ∀ k < n, symDistAt pblk litBuf k ≤ 32768) :
    (∀ j ≤ n, bv0 + 3 + symCumBits staticLtreeLen staticDtreeLen pblk litBuf j < 8 * (litBuf + 3 * j)) ∧
    bv0 + 3 + symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256 + 16 ≤ 8 * pbsz := by
  have h256 : staticLtreeLen 256 = 7 := by decide
  refine ⟨fun j hj => ?_, ?_⟩
  · have hle := static_symCumBits_le_31 j (fun i hi => hdist i (by omega))
    omega
  · have hle := static_symCumBits_le_31 n hdist
    rw [h256, hpbsz]; omega

/-- Unconditional total-size fit in `pbsz = 4 * litBuf` for `DYN_TREES` whenever `optLen < staticLen`. -/
theorem dyn_compress_total_fit {pblk : Block} {litBuf pbsz n bv0 optLen : Nat}
    (hlb : 128 ≤ litBuf) (hpbsz : pbsz = 4 * litBuf) (hn : n ≤ litBuf - 1) (hbv0 : bv0 ≤ 16)
    (hdist : ∀ k < n, symDistAt pblk litBuf k ≤ 32768)
    (hopt_lt : optLen < symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256) :
    bv0 + 3 + optLen + 16 ≤ 8 * pbsz := by
  have hle := static_symCumBits_le_31 n hdist
  have h256 : staticLtreeLen 256 = 7 := by decide
  rw [h256] at hopt_lt
  rw [hpbsz]; omega

/-! ### 2.2 Potential-Function RLE Bound & Dynamic-Tree Prefix Non-Overlap -/

private def rleZeroPot (st : RleState) : Nat :=
  if st.nextlen = 0 then 138 * 14 + 14 * st.count else 138 * 7 * st.count

private def rleTailPot (st : RleState) : Nat :=
  if st.nextlen = 0 then min 14 (7 * st.count) else 7 * st.count

private theorem rleFlushBits_zero_le {prev : Int} {c1 minCnt : Nat} {blLen : Nat → Nat}
    (hmin3 : minCnt = 3) (hbl : ∀ b < 19, blLen b ≤ 7) :
    rleFlushBits 0 prev c1 minCnt blLen ≤ min 14 (7 * c1) := by
  have hb0 := hbl 0 (by decide)
  have hm0 : c1 * blLen 0 ≤ c1 * 7 := Nat.mul_le_mul_left _ hb0
  have hb17 := hbl 17 (by decide)
  have hb18 := hbl 18 (by decide)
  unfold rleFlushBits
  by_cases hc : c1 < minCnt
  · rw [ite_eq_left hc]; omega
  · rw [ite_eq_right hc, ite_eq_right (by decide : ¬((0 : Nat) ≠ 0))]
    by_cases hc10 : c1 ≤ 10 <;> simp only [hc10, ↓reduceIte] <;> omega

private theorem rleBitsRun_lit_pot {lenFn : Nat → Nat} {maxCode : Nat} {blLen : Nat → Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) (hbl : ∀ b < 19, blLen b ≤ 7)
    (hmc256 : 256 ≤ maxCode) :
    ∀ n ≤ 256,
      138 * rleBitsRun lenFn maxCode blLen n + rleZeroPot (rleRun lenFn maxCode n).1 ≤
        138 * 14 + 138 * 21 * rs (fun i => if lenFn i ≠ 0 then 1 else 0) n + 14 * n
  | 0, _ => by unfold rleBitsRun rleRun rleInit rleZeroPot; dsimp only; split <;> simp [rs_zero]
  | n + 1, hn => by
    have ih := rleBitsRun_lit_pot hlen hbl hmc256 n (by omega)
    have hok := rleRun_ok hlen n (by omega)
    have hcur_eq : (rleRun lenFn maxCode n).1.nextlen = lenFn n := by
      rw [hok.2.2.1]; unfold rleExtLen; simp [show n ≤ maxCode by omega]
    have hcur_le : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := by rw [hcur_eq]; exact hlen n (by omega)
    have hmin3 : 3 ≤ (rleRun lenFn maxCode n).1.minCnt := hok.2.2.2.2.2.2.1
    have hmin4 : (rleRun lenFn maxCode n).1.nextlen ≠ 0 → ((rleRun lenFn maxCode n).1.nextlen : Int) ≠ (rleRun lenFn maxCode n).1.prevlen → 4 ≤ (rleRun lenFn maxCode n).1.minCnt :=
      fun h1 h2 => ((hok.2.2.2.2.2.2.2.2.2.2.2) ⟨h1, h2⟩).2 ▸ Nat.le_refl 4
    have hz_max : (rleRun lenFn maxCode n).1.nextlen = 0 → (rleRun lenFn maxCode n).1.maxCnt = 138 ∧ (rleRun lenFn maxCode n).1.minCnt = 3 := hok.2.2.2.2.2.2.2.2.2.1
    have hcnt_lt : (rleRun lenFn maxCode n).1.count < (rleRun lenFn maxCode n).1.maxCnt := hok.2.2.2.2.1
    rw [rs_succ]; simp only [rleBitsRun, rleRun, rleStep]
    by_cases hcont : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧ (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
    · rw [ite_eq_left hcont, ite_eq_left hcont]
      rcases hcont with ⟨_, hcn⟩
      unfold rleZeroPot at ih ⊢; dsimp only at ih ⊢
      by_cases hcz : lenFn n = 0
      · have hnxz : rleExtLen lenFn maxCode (n + 1) = 0 := by omega
        simp only [hcur_eq, hcz, hnxz, ne_eq, not_true_eq_false, ↓reduceIte] at ih ⊢; omega
      · have hnxnz : rleExtLen lenFn maxCode (n + 1) ≠ 0 := by omega
        simp only [hcur_eq, hcz, hnxnz, ne_eq, not_false_eq_true, ↓reduceIte] at ih ⊢; omega
    · rw [ite_eq_right hcont, ite_eq_right hcont]
      unfold rleZeroPot at ih ⊢; unfold rleNextAfterFlush; dsimp only at ih ⊢
      by_cases hcz : lenFn n = 0
      · have hst0 : (rleRun lenFn maxCode n).1.nextlen = 0 := hcur_eq.trans hcz
        have hfb := rleFlushBits_zero_le (prev := (rleRun lenFn maxCode n).1.prevlen) (c1 := (rleRun lenFn maxCode n).1.count + 1) (hz_max hst0).2 hbl
        simp only [hst0, hcz, ne_eq, not_true_eq_false, ↓reduceIte] at ih ⊢
        by_cases hnxz : rleExtLen lenFn maxCode (n + 1) = 0
        · have := (hz_max hst0).1; rw [ite_eq_left hnxz]; omega
        · rw [ite_eq_right hnxz]; omega
      · have hfb := rleFlushBits_le_7 (cur := (rleRun lenFn maxCode n).1.nextlen) (prev := (rleRun lenFn maxCode n).1.prevlen) (c1 := (rleRun lenFn maxCode n).1.count + 1)
          hcur_le hmin3 hmin4 (fun h0 _ => by omega) hbl
        have hnz : (rleRun lenFn maxCode n).1.nextlen ≠ 0 := by rw [hcur_eq]; exact hcz
        rw [ite_eq_right hnz] at ih; rw [ite_eq_left hcz]
        split <;> omega

private theorem rleBitsRun_tail_pot {lenFn : Nat → Nat} {maxCode : Nat} {blLen : Nat → Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) (hbl : ∀ b < 19, blLen b ≤ 7)
    (hmc256 : 256 ≤ maxCode) :
    ∀ k ≤ maxCode + 1 - 256,
      rleBitsRun lenFn maxCode blLen (256 + k) + rleTailPot (rleRun lenFn maxCode (256 + k)).1 ≤
        rleBitsRun lenFn maxCode blLen 256 + rleTailPot (rleRun lenFn maxCode 256).1 + 7 * k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := rleBitsRun_tail_pot hlen hbl hmc256 k (by omega)
    let m := 256 + k
    have hm_le : m ≤ maxCode := by omega
    have hok := rleRun_ok hlen m (by omega)
    have hcur_le : (rleRun lenFn maxCode m).1.nextlen ≤ 15 := by
      rw [hok.2.2.1]; unfold rleExtLen; simp only [hm_le, ↓reduceIte]; exact hlen m hm_le
    have hmin3 : 3 ≤ (rleRun lenFn maxCode m).1.minCnt := hok.2.2.2.2.2.2.1
    have hmin4 : (rleRun lenFn maxCode m).1.nextlen ≠ 0 → ((rleRun lenFn maxCode m).1.nextlen : Int) ≠ (rleRun lenFn maxCode m).1.prevlen → 4 ≤ (rleRun lenFn maxCode m).1.minCnt :=
      fun h1 h2 => ((hok.2.2.2.2.2.2.2.2.2.2.2) ⟨h1, h2⟩).2 ▸ Nat.le_refl 4
    change rleBitsRun lenFn maxCode blLen m + rleTailPot (rleRun lenFn maxCode m).1 ≤ _ at ih
    generalize rleBitsRun lenFn maxCode blLen 256 + rleTailPot (rleRun lenFn maxCode 256).1 = R at ih ⊢
    rw [show 256 + (k + 1) = m + 1 by omega]; simp only [rleBitsRun, rleRun, rleStep]
    by_cases hcont : (rleRun lenFn maxCode m).1.count + 1 < (rleRun lenFn maxCode m).1.maxCnt ∧ (rleRun lenFn maxCode m).1.nextlen = rleExtLen lenFn maxCode (m + 1)
    · rw [ite_eq_left hcont, ite_eq_left hcont]; rcases hcont with ⟨_, hcn⟩
      unfold rleTailPot at ih ⊢; dsimp only at ih ⊢
      by_cases hcz : (rleRun lenFn maxCode m).1.nextlen = 0
      · rw [ite_eq_left hcz] at ih; rw [ite_eq_left (hcn.symm.trans hcz)]; omega
      · rw [ite_eq_right hcz] at ih; rw [ite_eq_right (fun h0 => hcz (hcn.trans h0))]; omega
    · rw [ite_eq_right hcont, ite_eq_right hcont]
      have hpot0 : rleTailPot (rleNextAfterFlush (rleRun lenFn maxCode m).1.nextlen (rleExtLen lenFn maxCode (m + 1))) = 0 := by
        unfold rleTailPot rleNextAfterFlush; dsimp only; split <;> simp
      rw [hpot0, Nat.add_zero]; unfold rleTailPot at ih
      by_cases hcz : (rleRun lenFn maxCode m).1.nextlen = 0
      · have hfb := rleFlushBits_zero_le (prev := (rleRun lenFn maxCode m).1.prevlen) (c1 := (rleRun lenFn maxCode m).1.count + 1)
          ((hok.2.2.2.2.2.2.2.2.2.1) hcz).2 hbl
        rw [ite_eq_left hcz] at ih; rw [hcz]; omega
      · have hfb := rleFlushBits_le_7 (cur := (rleRun lenFn maxCode m).1.nextlen) (prev := (rleRun lenFn maxCode m).1.prevlen) (c1 := (rleRun lenFn maxCode m).1.count + 1)
          hcur_le hmin3 hmin4 (fun h0 => False.elim (hcz h0)) hbl
        rw [ite_eq_right hcz] at ih; omega

/-- Tight literal-sparsity RLE bit bound: `rleTotalBits lLen maxL blLen ≤ 21 * U_lit + 249`
where `U_lit` is the number of nonzero literal lengths in `0..255`. -/
theorem rleTotalBits_lit_sparse_le {lLen : Nat → Nat} {maxL : Nat} {blLen : Nat → Nat}
    (hmc1 : 256 ≤ maxL) (hmc2 : maxL ≤ 285)
    (hlen : ∀ i ≤ maxL, lLen i ≤ 15) (hbl : ∀ b < 19, blLen b ≤ 7) :
    rleTotalBits lLen maxL blLen ≤
      21 * rs (fun i => if lLen i ≠ 0 then 1 else 0) 256 + 249 := by
  have h1 := rleBitsRun_lit_pot hlen hbl hmc1 256 (Nat.le_refl _)
  have hpot_cmp : 138 * rleTailPot (rleRun lLen maxL 256).1 ≤ rleZeroPot (rleRun lLen maxL 256).1 := by
    unfold rleTailPot rleZeroPot; split <;> omega
  have h256 : rleBitsRun lLen maxL blLen 256 + rleTailPot (rleRun lLen maxL 256).1 ≤
      21 * rs (fun i => if lLen i ≠ 0 then 1 else 0) 256 + 39 := by omega
  have htail := rleBitsRun_tail_pot hlen hbl hmc1 (maxL + 1 - 256) (Nat.le_refl _)
  rw [show 256 + (maxL + 1 - 256) = maxL + 1 by omega] at htail
  unfold rleTotalBits; omega

/-- Length-limited Huffman near-optimality against Kraft-valid length assignments at scale `2 ^ 16`. -/
def DynTreeNearOpt (pblk : Block) (litBuf n : Nat) (lLen dLen : Nat → Nat) : Prop :=
  let gap := if litBuf ≤ 2582 then 0 else 2 * litBuf
  (∀ altL : Nat → Nat, (∀ i < 286, 1 ≤ altL i ∧ altL i ≤ 16) →
    rs (fun i => 2 ^ (16 - altL i)) 286 ≤ 2 ^ 16 →
    rs (fun i => symLtreeFreq pblk litBuf n i * lLen i) 286 ≤
      rs (fun i => symLtreeFreq pblk litBuf n i * altL i) 286 + gap) ∧
  (∀ altD : Nat → Nat, (∀ i < 30, 1 ≤ altD i ∧ altD i ≤ 16) →
    rs (fun i => 2 ^ (16 - altD i)) 30 ≤ 2 ^ 16 →
    rs (fun i => symDtreeFreq pblk litBuf n i * dLen i) 30 ≤
      rs (fun i => symDtreeFreq pblk litBuf n i * altD i) 30 + gap)

private def litCount (pblk : Block) (litBuf : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => litCount pblk litBuf k + if symDistAt pblk litBuf k = 0 then 1 else 0

private def matCount (pblk : Block) (litBuf : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => matCount pblk litBuf k + if symDistAt pblk litBuf k = 0 then 0 else 1

private theorem lit_add_mat_eq (pblk : Block) (litBuf : Nat) :
    ∀ k, litCount pblk litBuf k + matCount pblk litBuf k = k
  | 0 => rfl
  | k + 1 => by have := lit_add_mat_eq pblk litBuf k; unfold litCount matCount; split <;> omega

private theorem rs_le_rs {N : Nat} {F G : Nat → Nat} (h : ∀ i < N, F i ≤ G i) : rs F N ≤ rs G N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih => rw [rs_succ, rs_succ]; exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h N (Nat.lt_succ_self N))

private theorem symFreq_counts (pblk : Block) (litBuf : Nat)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768) :
    ∀ m ≤ n,
      rs (symLtreeFreq pblk litBuf m) 256 = litCount pblk litBuf m ∧
      symLtreeFreq pblk litBuf m 256 = 1 ∧
      rs (fun c => symLtreeFreq pblk litBuf m (257 + c)) 29 = matCount pblk litBuf m ∧
      rs (symDtreeFreq pblk litBuf m) 30 = matCount pblk litBuf m
  | 0, _ => by
    refine ⟨rs_eq_zero (fun i hi => by simp [symLtreeFreq, show i ≠ 256 by omega]), by simp [symLtreeFreq],
      rs_eq_zero (fun c _ => by simp [symLtreeFreq, show 257 + c ≠ 256 by omega]),
      rs_eq_zero (fun _ _ => by simp [symDtreeFreq])⟩
  | m + 1, hm => by
    obtain ⟨hl256, he256, hm29, hd30⟩ := symFreq_counts pblk litBuf hdist m (by omega)
    have hlc := symLcAt_lt256 pblk litBuf m
    rw [litCount, matCount]
    by_cases hd0 : symDistAt pblk litBuf m = 0
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ite_eq_left hd0, ← hl256, rs_congr (G := fun i => symLtreeFreq pblk litBuf m i +
            (if i = symLcAt pblk litBuf m then 1 else 0))
          (fun i _ => by
            simp only [symLtreeFreq, hd0, beq_self_eq_true, ↓reduceIte]
            by_cases e : symLcAt pblk litBuf m = i
            · rw [ite_eq_left e, ite_eq_left e.symm]
            · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)])]
        rw [rs_add, rs_single, ite_eq_left hlc]
      · simp only [symLtreeFreq, hd0, beq_self_eq_true, ↓reduceIte, he256]
        rw [ite_eq_right (show ¬ symLcAt pblk litBuf m = 256 by omega)]
      · have h3 : rs (fun c => symLtreeFreq pblk litBuf (m + 1) (257 + c)) 29 =
            rs (fun c => symLtreeFreq pblk litBuf m (257 + c)) 29 := rs_congr (fun c _ => by
          rw [symLtreeFreq]
          simp only [hd0, beq_self_eq_true, ↓reduceIte]
          rw [ite_eq_right (show ¬ symLcAt pblk litBuf m = 257 + c by omega), Nat.add_zero])
        rw [ite_eq_left hd0, Nat.add_zero, h3]; exact hm29
      · have h4 : rs (symDtreeFreq pblk litBuf (m + 1)) 30 = rs (symDtreeFreq pblk litBuf m) 30 :=
          rs_congr (fun d _ => by rw [symDtreeFreq]; simp [hd0])
        rw [ite_eq_left hd0, Nat.add_zero, h4]; exact hd30
    · let lcode := (Zlib.Tables.treesH_vals__length_code[symLcAt pblk litBuf m]!).toNat
      let dm1 := symDistAt pblk litBuf m - 1
      let dcode := (Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]!).toNat
      have hlc29 := lcode_lt_29 hlc
      have hdc30 := dcode_lt_30 (dm1 := dm1) (by have := hdist m (by omega); omega)
      have hbeq : (symDistAt pblk litBuf m == 0) = false := beq_false_of_ne hd0
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : rs (symLtreeFreq pblk litBuf (m + 1)) 256 = rs (symLtreeFreq pblk litBuf m) 256 :=
          rs_congr (fun i hi => by
            rw [symLtreeFreq]
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right (show ¬ lcode + 257 = i by omega), Nat.add_zero])
        rw [ite_eq_right hd0, Nat.add_zero, h1]; exact hl256
      · simp only [symLtreeFreq, hbeq, Bool.false_eq_true, ↓reduceIte, he256]
        rw [ite_eq_right (show ¬ lcode + 257 = 256 by omega)]
      · rw [ite_eq_right hd0, ← hm29, rs_congr (G := fun c => symLtreeFreq pblk litBuf m (257 + c) +
            (if c = lcode then 1 else 0))
          (fun c _ => by
            simp only [symLtreeFreq, hbeq, Bool.false_eq_true, ↓reduceIte]
            change _ + (if lcode + 257 = 257 + c then 1 else 0) = _
            by_cases e : c = lcode; (subst e; simp [Nat.add_comm]); simp [e, show lcode + 257 ≠ 257 + c by omega])]
        rw [rs_add, rs_single, ite_eq_left hlc29]
      · rw [ite_eq_right hd0, ← hd30, rs_congr (G := fun d => symDtreeFreq pblk litBuf m d +
            (if d = dcode then 1 else 0))
          (fun d _ => by
            simp only [symDtreeFreq]
            rw [ite_eq_left (show symDistAt pblk litBuf m ≠ 0 from hd0)]
            by_cases e : dcode = d
            · rw [ite_eq_left e, ite_eq_left e.symm]
            · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)])]
        rw [rs_add, rs_single, ite_eq_left hdc30]

private theorem symFreq_mono {pblk : Block} {litBuf a b : Nat} (hab : a ≤ b) :
    (∀ i, symLtreeFreq pblk litBuf a i ≤ symLtreeFreq pblk litBuf b i) ∧
    (∀ d, symDtreeFreq pblk litBuf a d ≤ symDtreeFreq pblk litBuf b d) ∧
    litCount pblk litBuf a ≤ litCount pblk litBuf b ∧
    matCount pblk litBuf a ≤ matCount pblk litBuf b := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction q with
  | zero => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | succ q ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨fun i => ?_, fun d => ?_, ?_, ?_⟩
    · rw [← Nat.add_assoc]; simp only [symLtreeFreq]; have := h1 i; omega
    · rw [← Nat.add_assoc]; simp only [symDtreeFreq]; have := h2 d; omega
    · rw [← Nat.add_assoc, litCount]; omega
    · rw [← Nat.add_assoc, matCount]; omega

private theorem dyn_triv_pref_bound {pblk : Block} {litBuf n : Nat} {lLen dLen : Nat → Nat}
    (hl : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15) :
    ∀ k ≤ n, (∀ j < k, symDistAt pblk litBuf j ≤ 32768) →
      symCumBits lLen dLen pblk litBuf k ≤ 15 * litCount pblk litBuf k + 48 * matCount pblk litBuf k
  | 0, _, _ => by simp [symCumBits, litCount, matCount]
  | k + 1, hk, hdist => by
    have ih := dyn_triv_pref_bound hl hd k (by omega) (fun j hj => hdist j (by omega))
    have hlc := symLcAt_lt256 pblk litBuf k
    have hd_le := hdist k (by omega)
    have hmono := symFreq_mono (pblk := pblk) (litBuf := litBuf) hk
    rw [symCumBits, litCount, matCount]
    by_cases hd0 : symDistAt pblk litBuf k = 0
    · have h15 := (hl (symLcAt pblk litBuf k) (by omega) (by
        have h1 : 1 ≤ symLtreeFreq pblk litBuf (k + 1) (symLcAt pblk litBuf k) := by simp [symLtreeFreq, hd0]
        have h2 := hmono.1 (symLcAt pblk litBuf k); omega)).2
      simp only [symStepBits, hd0, ↓reduceIte]; omega
    · let lcode := (Zlib.Tables.treesH_vals__length_code[symLcAt pblk litBuf k]!).toNat
      let dm1 := symDistAt pblk litBuf k - 1
      let dcode := (Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]!).toNat
      have hlc29 := lcode_lt_29 hlc; have hdc30 := dcode_lt_30 (dm1 := dm1) (by omega)
      have hl15 := (hl (lcode + 257) (by omega) (by
        have hbeq : (symDistAt pblk litBuf k == 0) = false := beq_false_of_ne hd0
        have h1 : 1 ≤ symLtreeFreq pblk litBuf (k + 1) (lcode + 257) := by simp [symLtreeFreq, hbeq, lcode]
        have h2 := hmono.1 (lcode + 257); omega)).2
      have hd15 := (hd dcode hdc30 (by
        have h1 : 1 ≤ symDtreeFreq pblk litBuf (k + 1) dcode := by simp [symDtreeFreq, hd0, dm1, dcode]
        have h2 := hmono.2.1 dcode; omega)).2
      have hel5 := extraLbitsNat_le (lcode + 257) (by omega)
      have hed13 := extraDbitsNat_le dcode hdc30
      simp only [lcode, dcode, dm1] at hl15 hd15 hel5 hed13
      simp only [symStepBits, hd0, ↓reduceIte]; omega

private theorem rs_update_add {F G : Nat → Nat} {N k d : Nat} (hk : k < N)
    (h : ∀ b < N, G b = F b + if b = k then d else 0) : rs G N = rs F N + d := by
  rw [rs_congr h, rs_add, rs_single, ite_eq_left hk]

private theorem kraft_sum_from_kc {lenFn : Nat → Nat} {elems : Nat}
    (hlen : ∀ i < elems, lenFn i ≤ 15)
    (hkc : kc (fun b => countBefore lenFn b elems) 15 ≤ 2 ^ 15) :
    rs (fun i => if lenFn i = 0 then 0 else 2 ^ (15 - lenFn i)) elems ≤ 2 ^ 15 := by
  have hrec : ∀ m ≤ elems,
      rs (fun i => if lenFn i = 0 then 0 else 2 ^ (15 - lenFn i)) m =
        rs (fun b => if b = 0 then 0 else countBefore lenFn b m * 2 ^ (15 - b)) 16 := by
    intro m hm; induction m with
    | zero => rw [rs_zero, rs_eq_zero (fun b _ => by split <;> simp [countBefore])]
    | succ m ihm =>
      rw [rs_succ, ihm (by omega)]
      by_cases hz : lenFn m = 0
      · rw [ite_eq_left hz, Nat.add_zero]
        exact rs_congr (fun b _ => by
          by_cases hb0 : b = 0
          · simp [hb0]
          · simp [hb0, countBefore_succ, show ¬ lenFn m = b by omega])
      · rw [ite_eq_right hz]; have hm15 := hlen m (by omega); symm
        refine rs_update_add (k := lenFn m) (d := 2 ^ (15 - lenFn m)) (by omega) (fun b _ => ?_)
        by_cases hb0 : b = 0
        · subst hb0; simp [Ne.symm hz]
        · rw [ite_eq_right hb0, ite_eq_right hb0, countBefore_succ]
          by_cases hbe : b = lenFn m
          · subst hbe; simp [Nat.add_mul]
          · rw [ite_eq_right (fun h : lenFn m = b => hbe h.symm), Nat.add_zero, ite_eq_right hbe, Nat.add_zero]
  rw [hrec elems (Nat.le_refl _)]; unfold kc at hkc
  exact Nat.le_trans (rs_le_rs (fun b _ => by
    show _ ≤ countBefore lenFn b elems * 2 ^ (15 - b); split <;> omega)) hkc

private theorem at_most_one_len1_of_three {lLen : Nat → Nat}
    (hlen : ∀ i < 286, lLen i ≤ 15)
    (hkc : kc (fun b => countBefore lLen b 286) 15 ≤ 2 ^ 15)
    (h3 : 3 ≤ rs (fun i => if lLen i ≠ 0 then 1 else 0) 286) :
    rs (fun i => if lLen i = 1 then 1 else 0) 286 ≤ 1 := by
  have hks := kraft_sum_from_kc hlen hkc
  have hpt : ∀ m ≤ 286,
      16384 * rs (fun i => if lLen i = 1 then 1 else 0) m +
        rs (fun i => if lLen i ≠ 0 ∧ lLen i ≠ 1 then 1 else 0) m ≤
        rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) m := by
    intro m hm; induction m with
    | zero => simp [rs_zero]
    | succ m ih =>
      rw [rs_succ, rs_succ, rs_succ]
      have ih' := ih (by omega); have hm15 := hlen m (by omega)
      have hpos : 1 ≤ 2 ^ (15 - lLen m) := Nat.one_le_pow _ 2 (by decide)
      by_cases hz : lLen m = 0
      · simp only [hz, ne_eq, not_true_eq_false, false_and, Nat.zero_ne_one, ↓reduceIte] at ih' ⊢; omega
      · by_cases h1 : lLen m = 1
        · simp only [h1, ne_eq, not_true_eq_false, and_false, Nat.one_ne_zero, ↓reduceIte] at ih' ⊢
          have hpow14 : (2 ^ (15 - 1) : Nat) = 16384 := by decide
          omega
        · simp only [hz, h1, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at ih' ⊢; omega
  have hs : rs (fun i => if lLen i ≠ 0 then 1 else 0) 286 =
      rs (fun i => if lLen i = 1 then 1 else 0) 286 +
      rs (fun i => if lLen i ≠ 0 ∧ lLen i ≠ 1 then 1 else 0) 286 := by
    rw [← rs_add]; apply rs_congr; intro i _
    by_cases hz : lLen i = 0; (simp [hz]); by_cases h1 : lLen i = 1 <;> simp [hz, h1]
  have hp := hpt 286 (Nat.le_refl _); omega

private theorem geometric_pref_bound {pblk : Block} {litBuf n : Nat} {lLen dLen : Nat → Nat}
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hksL0 : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hksD0 : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hopt : DynTreeNearOpt pblk litBuf n lLen dLen)
    {k : Nat} (hk : k ≤ n) :
    symCumBits lLen dLen pblk litBuf k ≤
      11 * litCount pblk litBuf k + 26 * matCount pblk litBuf k +
      2 * (litCount pblk litBuf n - litCount pblk litBuf k) +
      2 * (matCount pblk litBuf n - matCount pblk litBuf k) +
      1 + 2 * (if litBuf ≤ 2582 then 0 else 2 * litBuf) := by
  let baseL : Nat → Nat := fun i => if i < 257 then 11 else 10 - extraLbitsNat i
  let altL : Nat → Nat := fun i => if lLen i = 0 then baseL i else min (lLen i + 1) (baseL i)
  let baseD : Nat → Nat := fun d => 16 - extraDbitsNat d
  let altD : Nat → Nat := fun d => if dLen d = 0 then baseD d else min (dLen d + 1) (baseD d)
  have hbaseL_rng : ∀ i < 286, 1 ≤ baseL i ∧ baseL i ≤ 16 := fun i hi => by
    dsimp only [baseL]; split; omega; (have := extraLbitsNat_le i hi; omega)
  have hbaseD_rng : ∀ d < 30, 1 ≤ baseD d ∧ baseD d ≤ 16 := fun d hd => by
    dsimp only [baseD]; have := extraDbitsNat_le d hd; omega
  have haltL_rng : ∀ i < 286, 1 ≤ altL i ∧ altL i ≤ 16 := fun i hi => by
    have := hbaseL_rng i hi; have := hl15 i hi; dsimp only [altL]; split <;> omega
  have haltD_rng : ∀ d < 30, 1 ≤ altD d ∧ altD d ≤ 16 := fun d hd => by
    have := hbaseD_rng d hd; have := hd15 d hd; dsimp only [altD]; split <;> omega
  have hpow_min : ∀ a b : Nat, 2 ^ (16 - min a b) ≤ 2 ^ (16 - a) + 2 ^ (16 - b) := fun a b => by
    by_cases h : a ≤ b
    · rw [Nat.min_eq_left h]; exact Nat.le_add_right _ _
    · rw [Nat.min_eq_right (by omega)]; exact Nat.le_add_left _ _
  have hks_baseL : rs (fun i => 2 ^ (16 - baseL i)) 286 = 24672 := by decide
  have hks_baseD : rs (fun d => 2 ^ (16 - baseD d)) 30 = 32768 := by decide
  have hks_altL : rs (fun i => 2 ^ (16 - altL i)) 286 ≤ 2 ^ 16 := by
    have hle := rs_le_rs (N := 286) (F := fun i => 2 ^ (16 - altL i))
      (G := fun i => (if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) + 2 ^ (16 - baseL i)) (fun i hi => by
        dsimp only [altL]; split
        · omega
        · have := hpow_min (lLen i + 1) (baseL i); rw [show 16 - (lLen i + 1) = 15 - lLen i by omega] at this; omega)
    rw [rs_add, hks_baseL] at hle; omega
  have hks_altD : rs (fun d => 2 ^ (16 - altD d)) 30 ≤ 2 ^ 16 := by
    have hle := rs_le_rs (N := 30) (F := fun d => 2 ^ (16 - altD d))
      (G := fun d => (if dLen d = 0 then 0 else 2 ^ (15 - dLen d)) + 2 ^ (16 - baseD d)) (fun d hd => by
        dsimp only [altD]; split
        · omega
        · have := hpow_min (dLen d + 1) (baseD d); rw [show 16 - (dLen d + 1) = 15 - dLen d by omega] at this; omega)
    rw [rs_add, hks_baseD] at hle; omega
  have hnearL := hopt.1 altL haltL_rng hks_altL
  have hnearD := hopt.2 altD haltD_rng hks_altD
  obtain ⟨hfL_le, hfD_le, hl_mono, hm_mono⟩ := symFreq_mono (pblk := pblk) (litBuf := litBuf) hk
  have hcanL : rs (fun i => symLtreeFreq pblk litBuf k i * lLen i) 286 ≤
      rs (fun i => symLtreeFreq pblk litBuf k i * baseL i) 286 +
      rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 +
      (if litBuf ≤ 2582 then 0 else 2 * litBuf) := by
    have h1 := rs_le_rs (N := 286) (F := fun i => symLtreeFreq pblk litBuf n i * altL i)
      (G := fun i => symLtreeFreq pblk litBuf k i * baseL i +
        (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * (lLen i + 1)) (fun i hi => by
        by_cases hfnz : symLtreeFreq pblk litBuf n i = 0
        · have hfkz : symLtreeFreq pblk litBuf k i = 0 := by have := hfL_le i; omega
          simp [hfnz, hfkz]
        · have hlpos := (hl_act i hi hfnz).1
          have ha1 : altL i ≤ baseL i := by dsimp only [altL]; rw [ite_eq_right (by omega)]; exact Nat.min_le_right _ _
          have ha2 : altL i ≤ lLen i + 1 := by dsimp only [altL]; rw [ite_eq_right (by omega)]; exact Nat.min_le_left _ _
          obtain ⟨δ, hδ⟩ : ∃ δ, symLtreeFreq pblk litBuf n i = symLtreeFreq pblk litBuf k i + δ :=
            ⟨_, (Nat.add_sub_of_le (hfL_le i)).symm⟩
          rw [hδ, Nat.add_sub_cancel_left, Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ ha1) (Nat.mul_le_mul_left _ ha2))
    rw [rs_add] at h1
    have hs1 : rs (fun i => symLtreeFreq pblk litBuf n i * lLen i) 286 =
        rs (fun i => symLtreeFreq pblk litBuf k i * lLen i) 286 +
        rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * lLen i) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => by rw [← Nat.add_mul, Nat.add_sub_of_le (hfL_le i)])
    have hs2 : rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * (lLen i + 1)) 286 =
        rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * lLen i) 286 +
        rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => by rw [Nat.mul_add, Nat.mul_one])
    omega
  have hcanD : rs (fun d => symDtreeFreq pblk litBuf k d * dLen d) 30 ≤
      rs (fun d => symDtreeFreq pblk litBuf k d * baseD d) 30 +
      rs (fun d => symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) 30 +
      (if litBuf ≤ 2582 then 0 else 2 * litBuf) := by
    have h1 := rs_le_rs (N := 30) (F := fun d => symDtreeFreq pblk litBuf n d * altD d)
      (G := fun d => symDtreeFreq pblk litBuf k d * baseD d +
        (symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) * (dLen d + 1)) (fun d hd => by
        by_cases hfnz : symDtreeFreq pblk litBuf n d = 0
        · have hfkz : symDtreeFreq pblk litBuf k d = 0 := by have := hfD_le d; omega
          simp [hfnz, hfkz]
        · have hdpos := (hd_act d hd hfnz).1
          have ha1 : altD d ≤ baseD d := by dsimp only [altD]; rw [ite_eq_right (by omega)]; exact Nat.min_le_right _ _
          have ha2 : altD d ≤ dLen d + 1 := by dsimp only [altD]; rw [ite_eq_right (by omega)]; exact Nat.min_le_left _ _
          obtain ⟨δ, hδ⟩ : ∃ δ, symDtreeFreq pblk litBuf n d = symDtreeFreq pblk litBuf k d + δ :=
            ⟨_, (Nat.add_sub_of_le (hfD_le d)).symm⟩
          rw [hδ, Nat.add_sub_cancel_left, Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ ha1) (Nat.mul_le_mul_left _ ha2))
    rw [rs_add] at h1
    have hs1 : rs (fun d => symDtreeFreq pblk litBuf n d * dLen d) 30 =
        rs (fun d => symDtreeFreq pblk litBuf k d * dLen d) 30 +
        rs (fun d => (symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) * dLen d) 30 := by
      rw [← rs_add]; exact rs_congr (fun d _ => by rw [← Nat.add_mul, Nat.add_sub_of_le (hfD_le d)])
    have hs2 : rs (fun d => (symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) * (dLen d + 1)) 30 =
        rs (fun d => (symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) * dLen d) 30 +
        rs (fun d => symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) 30 := by
      rw [← rs_add]; exact rs_congr (fun d _ => by rw [Nat.mul_add, Nat.mul_one])
    omega
  obtain ⟨hlk256, hek256, hmk29, hdk30⟩ := symFreq_counts pblk litBuf hdist k hk
  obtain ⟨hln256, hen256, hmn29, hdn30⟩ := symFreq_counts pblk litBuf hdist n (Nat.le_refl _)
  have hcanL2 : rs (fun i => symLtreeFreq pblk litBuf k i * lLen i) 286 + 10 ≤
      rs (fun i => symLtreeFreq pblk litBuf k i * baseL i) 286 + lLen 256 +
      rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 +
      (if litBuf ≤ 2582 then 0 else 2 * litBuf) := by
    let bL' : Nat → Nat := fun i => if i = 256 then lLen i + 1 else baseL i
    have h1 := rs_le_rs (N := 286) (F := fun i => symLtreeFreq pblk litBuf n i * altL i)
      (G := fun i => symLtreeFreq pblk litBuf k i * bL' i +
        (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * (lLen i + 1)) (fun i hi => by
        by_cases hfnz : symLtreeFreq pblk litBuf n i = 0
        · have hfkz : symLtreeFreq pblk litBuf k i = 0 := by have := hfL_le i; omega
          simp [hfnz, hfkz]
        · have hlpos := (hl_act i hi hfnz).1
          have ha1 : altL i ≤ baseL i := by dsimp only [altL]; rw [ite_eq_right (by omega)]; exact Nat.min_le_right _ _
          have ha2 : altL i ≤ lLen i + 1 := by dsimp only [altL]; rw [ite_eq_right (by omega)]; exact Nat.min_le_left _ _
          have ha1' : altL i ≤ bL' i := by
            by_cases h256 : i = 256
            · have : bL' i = lLen i + 1 := ite_eq_left h256
              rw [this]; exact ha2
            · have : bL' i = baseL i := ite_eq_right h256
              rw [this]; exact ha1
          obtain ⟨δ, hδ⟩ : ∃ δ, symLtreeFreq pblk litBuf n i = symLtreeFreq pblk litBuf k i + δ :=
            ⟨_, (Nat.add_sub_of_le (hfL_le i)).symm⟩
          rw [hδ, Nat.add_sub_cancel_left, Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ ha1') (Nat.mul_le_mul_left _ ha2))
    rw [rs_add] at h1
    have hs1 : rs (fun i => symLtreeFreq pblk litBuf n i * lLen i) 286 =
        rs (fun i => symLtreeFreq pblk litBuf k i * lLen i) 286 +
        rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * lLen i) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => by rw [← Nat.add_mul, Nat.add_sub_of_le (hfL_le i)])
    have hs2 : rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * (lLen i + 1)) 286 =
        rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * lLen i) 286 +
        rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => by rw [Nat.mul_add, Nat.mul_one])
    have e := rs_congr (n := 286)
      (F := fun i => symLtreeFreq pblk litBuf k i * bL' i + (if i = 256 then symLtreeFreq pblk litBuf k i * baseL i else 0))
      (G := fun i => symLtreeFreq pblk litBuf k i * baseL i + (if i = 256 then symLtreeFreq pblk litBuf k i * (lLen i + 1) else 0))
      (fun i _ => by
        by_cases h256 : i = 256
        · have hb : bL' i = lLen i + 1 := ite_eq_left h256
          rw [hb, ite_eq_left h256, ite_eq_left h256]; exact Nat.add_comm _ _
        · have hb : bL' i = baseL i := ite_eq_right h256
          rw [hb, ite_eq_right h256, ite_eq_right h256])
    rw [rs_add, rs_add, rs_single, rs_single] at e
    simp only [ite_eq_left (show 256 < 286 by decide), hek256, Nat.one_mul] at e
    have hb256 : baseL 256 = 11 := rfl
    omega
  have hfL_sum_eq : ∀ m, rs (symLtreeFreq pblk litBuf m) 286 =
      rs (symLtreeFreq pblk litBuf m) 256 + symLtreeFreq pblk litBuf m 256 +
      rs (fun c => symLtreeFreq pblk litBuf m (257 + c)) 29 := fun m => by
    rw [show (286 : Nat) = 256 + (1 + 29) by decide, rs_split, rs_split]
    have e1 : rs (fun i => symLtreeFreq pblk litBuf m (256 + i)) 1 = symLtreeFreq pblk litBuf m 256 := by
      simp [rs_succ]
    have e2 : rs (fun i => symLtreeFreq pblk litBuf m (256 + (1 + i))) 29 =
        rs (fun c => symLtreeFreq pblk litBuf m (257 + c)) 29 :=
      rs_congr (fun c _ => by rw [show 256 + (1 + c) = 257 + c by omega])
    rw [e1, e2]; omega
  have hsubL : rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 = n - k := by
    have : rs (symLtreeFreq pblk litBuf k) 286 +
        rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 =
        rs (symLtreeFreq pblk litBuf n) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => Nat.add_sub_of_le (hfL_le i))
    rw [hfL_sum_eq k, hfL_sum_eq n, hlk256, hek256, hmk29, hln256, hen256, hmn29] at this
    have := lit_add_mat_eq pblk litBuf k; have := lit_add_mat_eq pblk litBuf n; omega
  have hsubD : rs (fun d => symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) 30 =
      matCount pblk litBuf n - matCount pblk litBuf k := by
    have : rs (symDtreeFreq pblk litBuf k) 30 +
        rs (fun d => symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) 30 =
        rs (symDtreeFreq pblk litBuf n) 30 := by
      rw [← rs_add]; exact rs_congr (fun d _ => Nat.add_sub_of_le (hfD_le d))
    rw [hdk30, hdn30] at this; omega
  have hbase_cum : ∀ m ≤ k, symCumBits baseL baseD pblk litBuf m =
      11 * litCount pblk litBuf m + 26 * matCount pblk litBuf m := by
    intro m hm; induction m with
    | zero => simp [symCumBits, litCount, matCount]
    | succ m ih =>
      rw [symCumBits, litCount, matCount, ih (by omega)]
      have hlc := symLcAt_lt256 pblk litBuf m
      by_cases hd0 : symDistAt pblk litBuf m = 0
      · simp only [symStepBits, hd0, ↓reduceIte, baseL, show symLcAt pblk litBuf m < 257 by omega]; omega
      · have hd_le := hdist m (by omega); have hlc29 := lcode_lt_29 hlc
        have hdc30 := dcode_lt_30 (dm1 := symDistAt pblk litBuf m - 1) (by omega)
        have hel := extraLbitsNat_le ((Zlib.Tables.treesH_vals__length_code[symLcAt pblk litBuf m]!).toNat + 257) (by omega)
        have hed := extraDbitsNat_le _ hdc30
        simp only [symStepBits, hd0, ↓reduceIte, baseL, baseD,
          show ¬((Zlib.Tables.treesH_vals__length_code[symLcAt pblk litBuf m]!).toNat + 257 < 257) by omega]
        omega
  have hcum_dyn := symCumBits_eq_freq_sum lLen dLen pblk litBuf k (fun j hj => hdist j (by omega))
  have hcum_base := symCumBits_eq_freq_sum baseL baseD pblk litBuf k (fun j hj => hdist j (by omega))
  have hdist_mul : ∀ (N : Nat) (f a b : Nat → Nat),
      rs (fun i => f i * (a i + b i)) N = rs (fun i => f i * a i) N + rs (fun i => f i * b i) N :=
    fun N f a b => by rw [← rs_add]; exact rs_congr (fun i _ => Nat.mul_add _ _ _)
  rw [hdist_mul, hdist_mul] at hcum_dyn hcum_base
  rw [hbase_cum k (Nat.le_refl _), show baseL 256 = 11 from rfl] at hcum_base
  have hl256_1 := (hl_act 256 (by decide) (by rw [hen256]; decide)).1
  have := lit_add_mat_eq pblk litBuf k; have := lit_add_mat_eq pblk litBuf n
  omega

/-- `dyn_compress_prefix_safe` with only the hypotheses its proof uses: the code-length facts
from `build_tree` (`hl_act`, `hd_act`, `hl15`, `hd15`, the Kraft sums `hkrL`, `hkrD` over the
nonzero lengths, `hnear`), `hbl7`, and the header bound `hhdr`. -/
theorem dyn_compress_prefix_safe' {pblk : Block}
    {litBuf n bv0 maxL maxD blcodes : Nat}
    {lLen dLen blLen : Nat → Nat}
    (hlb1 : 128 ≤ litBuf) (hlb2 : litBuf ≤ 32768)
    (hn : n ≤ litBuf - 1) (hbv0 : bv0 ≤ 16)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hbl7 : ∀ b < 19, blLen b ≤ 7)
    (hkrL : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hkrD : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hnear : DynTreeNearOpt pblk litBuf n lLen dLen)
    (hhdr : (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) + 19 ≤
      6 * litBuf) :
    ∀ k < n,
      bv0 + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf k < 8 * (litBuf + 3 * k) := by
  intro k hk
  have hlm_n := lit_add_mat_eq pblk litBuf n
  have hlm_k := lit_add_mat_eq pblk litBuf k
  obtain ⟨-, -, hLp_le, hMp_le⟩ := symFreq_mono (pblk := pblk) (litBuf := litBuf) (Nat.le_of_lt hk)
  have hrleL_7 := rleTotalBits_le_7 (maxCode := maxL) (fun i hi => hl15 i (by omega)) hbl7
  have hrleD_7 := rleTotalBits_le_7 (maxCode := maxD) (fun i hi => hd15 i (by omega)) hbl7
  have hdp_geom := geometric_pref_bound hdist hl_act hd_act hl15 hd15 hkrL hkrD hnear (Nat.le_of_lt hk)
  by_cases hsmall : litBuf ≤ 2582
  · rw [ite_eq_left hsmall] at hdp_geom; omega
  · rw [ite_eq_right hsmall] at hdp_geom; omega

/-- Dynamic-tree prefix non-overlap theorem: for dynamic trees built by `build_tree` + `build_bl_tree`
when `opt_len < static_len`, the cumulative bit position before symbol `k < n` (`n = symNext / 3 ≤ litBuf - 1`)
stays strictly below `8 * (litBuf + 3 * k)` (so `pend_k < litBuf + 3 * k`, never overwriting unread
`sym_buf[3 * k .. symNext)`).

`hhdr` (tree header plus 19 bits of `bv0 + 3` slack fits in `6 * litBuf` bits) is genuinely needed:
it is implied by `hhdr_2283` once `litBuf ≥ 384`, but without it the statement is false for small
`litBuf`, since `hbl7` permits an arbitrary (non-Huffman) bit-length tree. Counterexample:
`litBuf = 128`, `n = 127`, `bv0 = 16`, `blLen ≡ 7`, `blcodes = 19`, `maxL = 284`, `maxD = 29`,
symbols = 43 distinct literals `144, 147, …, 255, 1, 4, 7, 10, 13` (once each) then 84 matches with
length code 284 and distance code 29, `lLen`/`dLen` = Huffman lengths (so `DynTreeNearOpt` holds).
Then `hdrBits = 1016`, `hopt_lt` reads `2984 < 2993`, and at `k = 0` the goal is `1035 < 1024`.
With `hhdr`, the proof needs only `geometric_pref_bound`; `_hopt_lt` and `_hdummyL` go unused. -/
theorem dyn_compress_prefix_safe {pblk : Block}
    {litBuf n bv0 maxL maxD blcodes : Nat}
    {lLen dLen blLen : Nat → Nat}
    (hlb1 : 128 ≤ litBuf) (hlb2 : litBuf ≤ 32768)
    (hn : n ≤ litBuf - 1) (hbv0 : bv0 ≤ 16)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (_hdummyL : ∀ i < 256, lLen i ≠ 0 → symLtreeFreq pblk litBuf n i ≠ 0 ∨ i < 2)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hbl7 : ∀ b < 19, blLen b ≤ 7)
    (hkcL : kc (fun b => countBefore lLen b 286) 15 ≤ 2 ^ 15)
    (hkcD : kc (fun b => countBefore dLen b 30) 15 ≤ 2 ^ 15)
    (hnear : DynTreeNearOpt pblk litBuf n lLen dLen)
    (_hopt_lt :
      (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256)
    (hhdr : (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) + 19 ≤
      6 * litBuf) :
    ∀ k < n,
      bv0 + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf k < 8 * (litBuf + 3 * k) := by
  exact dyn_compress_prefix_safe' hlb1 hlb2 hn hbv0 hmaxL1 hmaxL2 hmaxD2 hbc hdist hl_act hd_act
    hl15 hd15 hbl7 (kraft_sum_from_kc hl15 hkcL) (kraft_sum_from_kc hd15 hkcD) hnear hhdr

end Zlib.Proof.TreesSend
