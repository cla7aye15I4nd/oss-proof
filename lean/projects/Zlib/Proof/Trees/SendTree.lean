import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build
import Zlib.Proof.Trees.BitlenSetup
import Zlib.Proof.Trees.BitlenRepair
import Zlib.Proof.Trees.Bitlen
import Zlib.Proof.Trees.Scan

/-!
# `send_tree` Verification & Bit-Stream Combinators (`Zlib.Proof.TreesSendTree`)

Provides:
1. Bit-stream `send_bits` / `send_code(..., s->bl_tree)` combinators (`vc_send_bits_bs`,
   `vc_send_bl_code`) and RLE monotonicity (`rleRun_freq_mono`, `rleBitsRun_mono`).
2. `sendTreeSpec : FrozenCallSpec` for `send_tree` (`Zlib/Code/trees.c.lean:334-370`).
-/

namespace Zlib.Proof.TreesSendTree

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBitlenRepair
  Zlib.Proof.TreesBitlen Zlib.Proof.TreesScan

set_option maxRecDepth 4096

/-! ## 1. Bit-Stream Combinators, Register Setters & RLE Monotonicity -/

def loopAt2 (l0 l1 : LoopAnn) : Nat → Option LoopAnn
  | 0 => some l0
  | n + 1 => match n with
    | 0 => some l1
    | _ + 1 => none

theorem scanTreeRegs_len (st : BlockId) (to mc : Nat) (a b c d e f g : Val) :
    (scanTreeRegs st to mc a b c d e f g).length = 10 := rfl

theorem scanTreeRegs_set_n (st : BlockId) (to mc : Nat) (a b c d e f g v : Val) :
    RegEnv.set (scanTreeRegs st to mc a b c d e f g) "n" v (.int .i32) =
      scanTreeRegs st to mc v b c d e f g := rfl

theorem scanTreeRegs_set_prev (st : BlockId) (to mc : Nat) (a b c d e f g v : Val) :
    RegEnv.set (scanTreeRegs st to mc a b c d e f g) "prevlen" v (.int .i32) =
      scanTreeRegs st to mc a v c d e f g := rfl

theorem scanTreeRegs_set_cur (st : BlockId) (to mc : Nat) (a b c d e f g v : Val) :
    RegEnv.set (scanTreeRegs st to mc a b c d e f g) "curlen" v (.int .i32) =
      scanTreeRegs st to mc a b v d e f g := rfl

theorem scanTreeRegs_set_next (st : BlockId) (to mc : Nat) (a b c d e f g v : Val) :
    RegEnv.set (scanTreeRegs st to mc a b c d e f g) "nextlen" v (.int .i32) =
      scanTreeRegs st to mc a b c v e f g := rfl

theorem scanTreeRegs_set_cnt (st : BlockId) (to mc : Nat) (a b c d e f g v : Val) :
    RegEnv.set (scanTreeRegs st to mc a b c d e f g) "count" v (.int .i32) =
      scanTreeRegs st to mc a b c d v f g := rfl

theorem scanTreeRegs_set_maxc (st : BlockId) (to mc : Nat) (a b c d e f g v : Val) :
    RegEnv.set (scanTreeRegs st to mc a b c d e f g) "max_count" v (.int .i32) =
      scanTreeRegs st to mc a b c d e v g := rfl

theorem scanTreeRegs_set_minc (st : BlockId) (to mc : Nat) (a b c d e f g v : Val) :
    RegEnv.set (scanTreeRegs st to mc a b c d e f g) "min_count" v (.int .i32) =
      scanTreeRegs st to mc a b c d e f v := rfl

theorem bv32_cast_id {x : Int} (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits x)) =
      BitVec.ofInt IntKind.i32.bits x := by
  rw [bv32_valIntNum hlo hhi]

theorem sendBits_bit_inv {pend bv L pbsz : Nat}
    (hbv : bv ≤ 16) (hL1 : 1 ≤ L) (hL15 : L ≤ 15) :
    let pend' := if 16 - L < bv then pend + 2 else pend
    let bv' := if 16 - L < bv then bv + L - 16 else bv + L
    bv' ≤ 16 ∧ 8 * pend' + bv' = 8 * pend + bv + L ∧
      (8 * pend + bv + L ≤ 8 * pbsz → 16 - L < bv → pend + 2 ≤ pbsz) := by
  dsimp only
  split <;> exact ⟨by omega, by omega, fun _ _ => by omega⟩

theorem bitStream_readVal_u16_eq {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend off : Nat} {biBuf : BV16} {biValid : Nat}
    {sblk0 : Block}
    (sh : BitStreamHeap tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf biValid
      ["bi_buf", "bi_valid", "pending"])
    (hs0 : mInit.blocks stBid = some sblk0)
    (hlo : 212 ≤ off) (hhi : off + 2 ≤ 5900) :
    Sem.readVal tags m stBid (Int64.ofNat off) (.int .u16) =
      Sem.readVal tags mInit stBid (Int64.ofNat off) (.int .u16) := by
  refine sh.readVal_st_unchanged_range hs0 (fun j hj => ?_)
  rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
  rw [TreesBuild.int64_ofNat_toInt off (by omega), Int.toNat_natCast]
  exact outsideStFields_of_bitStream
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with rfl | rfl | rfl <;> simp)
    (by omega) (by omega)

theorem bitStream_trans_bs {tags : TypeEnv} {m0 m1 m2 : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend1 pend2 : Nat}
    {biBuf1 biBuf2 : BV16} {biValid1 biValid2 : Nat}
    (sh1 : BitStreamHeap tags m0 os0 m1 os stBid pbufBid pbsz pend0 pend1 biBuf1 biValid1
      ["bi_buf", "bi_valid", "pending"])
    (sh2 : BitStreamHeap tags m1 os m2 os stBid pbufBid pbsz pend1 pend2 biBuf2 biValid2
      ["bi_buf", "bi_valid", "pending"]) :
    BitStreamHeap tags m0 os0 m2 os stBid pbufBid pbsz pend0 pend2 biBuf2 biValid2
      ["bi_buf", "bi_valid", "pending"] :=
  (sh1.trans sh2).widen_written (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp)

/-- Step `send_bits(s, valExpr, lenExpr)` while maintaining `writtenSt = ["bi_buf", "bi_valid", "pending"]`. -/
theorem vc_send_bits_bs
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {valExpr lenExpr : CExpr} {lenVal : Nat}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid
      ["bi_buf", "bi_valid", "pending"])
    (hsVar : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hstk : s.stack = [])
    (hlen1 : 1 ≤ lenVal) (hlen15 : lenVal ≤ 15)
    (hcap : 8 * pend + biValid + lenVal ≤ 8 * pbsz)
    (hlen : vcExprR prog cfg contracts baseEnv s [] [] lenExpr fun rv _ s2 _ _ =>
      s2 = s ∧ ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv ∧
        (if ik.signed then bv.toInt else (bv.toNat : Int)) = (lenVal : Int))
    (hval : vcExprR prog cfg contracts baseEnv
      { s with regs := ("len", .int .i32 (BitVec.ofInt IntKind.i32.bits (lenVal : Int)), .int .i32) :: s.regs }
      [] [] valExpr fun rv _ s2 mv2 mh2 =>
        s2 = { s with regs := ("len", .int .i32 (BitVec.ofInt IntKind.i32.bits (lenVal : Int)), .int .i32) :: s.regs } ∧
        mv2 = [] ∧ mh2 = [] ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv ∧
          (BitVec.ofInt IntKind.u16.bits (if ik.signed then bv.toInt else (bv.toNat : Int))).toNat < 2 ^ 15)
    (hk : ∀ (m' : Mem) (pend' bv' : Nat) (biBuf' : BV16),
      bv' ≤ 16 →
      8 * pend' + bv' = 8 * pend + biValid + lenVal →
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend' biBuf' bv'
        ["bi_buf", "bi_valid", "pending"] →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.block [
        .decl ⟨"len", .int .i32, false, some (.expr lenExpr)⟩,
        .ifStmt
          (.binary .gt (.arrow (.var "s") "bi_valid")
            (.binary .sub (.cast (.int .i32) (.lit 16 .i32 .none .dec none)) (.var "len")))
          (.block [
            .decl ⟨"val", .int .i32, false, some (.expr (.cast (.int .i32) valExpr))⟩,
            .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.var "val")) (.arrow (.var "s") "bi_valid"))),
            .block [
              .block [.expr (.assign .eq
                (.index (.arrow (.var "s") "pending_buf")
                  (.incDec .postInc (.arrow (.var "s") "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .bitAnd (.paren (.arrow (.var "s") "bi_buf"))
                      (.lit 255 .i32 .none .hex none))))))))],
              .block [.expr (.assign .eq
                (.index (.arrow (.var "s") "pending_buf")
                  (.incDec .postInc (.arrow (.var "s") "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.paren (.arrow (.var "s") "bi_buf")))
                      (.lit 8 .i32 .none .dec none))))))))]],
            .expr (.assign .eq (.arrow (.var "s") "bi_buf")
              (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.var "val"))
                (.paren (.binary .sub (.lit 16 .i32 .none .dec none) (.arrow (.var "s") "bi_valid"))))),
            .expr (.assign .addEq (.arrow (.var "s") "bi_valid")
              (.binary .sub (.var "len") (.lit 16 .i32 .none .dec none)))])
          (some (.block [
            .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.paren valExpr)) (.arrow (.var "s") "bi_valid"))),
            .expr (.assign .addEq (.arrow (.var "s") "bi_valid") (.var "len"))]))]) := by
  have ⟨hbv', hbits', hroom⟩ := sendBits_bit_inv (pbsz := pbsz) (pend := pend) sh.bvLe hlen1 hlen15
  refine sh.vc_send_bits (sVar := "s") hsVar (by decide) (by decide)
    (by rw [hstk]; rfl) (by rw [hstk]; rfl) hlen1 hlen15 (hroom hcap) hlen hval
    (fun m' biBuf' sh' => hk m' _ _ biBuf' hbv' hbits'
      (sh'.widen_written (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)))

/-- Step `send_code(s, idxExpr, s->bl_tree)` on `BitStreamHeap` using `mInit` reads on `s->bl_tree`. -/
theorem vc_send_bl_code
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {sblk0 : Block} {pbsz pend0 pend idx cVal lenVal : Nat}
    {biBuf : BV16} {biValid : Nat} {idxExpr : CExpr}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid
      ["bi_buf", "bi_valid", "pending"])
    (hs0 : mInit.blocks stBid = some sblk0) (hsz0 : 5968 ≤ sblk0.size)
    (hsVar : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hstk : s.stack = [])
    (hidx19 : idx < 19) (hlen1 : 1 ≤ lenVal) (hlen7 : lenVal ≤ 7) (hc_lt : cVal < 2 ^ lenVal)
    (hdl_init : Sem.readVal prog.tags mInit stBid (Int64.ofNat (2748 + 4 * idx + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 lenVal)))
    (hfc_init : Sem.readVal prog.tags mInit stBid (Int64.ofNat (2748 + 4 * idx)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 cVal)))
    (hcap : 8 * pend + biValid + lenVal ≤ 8 * pbsz)
    (hidx : ∀ r' : RegEnv, (∀ x, x ≠ "len" → r'.lookup x = s.regs.lookup x) →
      vcExprR prog cfg contracts baseEnv { s with regs := r' } [] [] idxExpr fun iv _ s2 mv2 mh2 =>
        s2 = { s with regs := r' } ∧ mv2 = [] ∧ mh2 = [] ∧
        ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
          (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hk : ∀ (m' : Mem) (pend' bv' : Nat) (biBuf' : BV16),
      bv' ≤ 16 →
      8 * pend' + bv' = 8 * pend + biValid + lenVal →
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend' biBuf' bv'
        ["bi_buf", "bi_valid", "pending"] →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.block [
        .decl ⟨"len", .int .i32, false,
          some (.expr (.member (.member (.index (.arrow (.var "s") "bl_tree") idxExpr) "dl") "len"))⟩,
        .ifStmt
          (.binary .gt (.arrow (.var "s") "bi_valid")
            (.binary .sub (.cast (.int .i32) (.lit 16 .i32 .none .dec none)) (.var "len")))
          (.block [
            .decl ⟨"val", .int .i32, false,
              some (.expr (.cast (.int .i32) (.member (.member (.index (.arrow (.var "s") "bl_tree") idxExpr) "fc") "code")))⟩,
            .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.var "val")) (.arrow (.var "s") "bi_valid"))),
            .block [
              .block [.expr (.assign .eq
                (.index (.arrow (.var "s") "pending_buf")
                  (.incDec .postInc (.arrow (.var "s") "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .bitAnd (.paren (.arrow (.var "s") "bi_buf"))
                      (.lit 255 .i32 .none .hex none))))))))],
              .block [.expr (.assign .eq
                (.index (.arrow (.var "s") "pending_buf")
                  (.incDec .postInc (.arrow (.var "s") "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.paren (.arrow (.var "s") "bi_buf")))
                      (.lit 8 .i32 .none .dec none))))))))]],
            .expr (.assign .eq (.arrow (.var "s") "bi_buf")
              (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.var "val"))
                (.paren (.binary .sub (.lit 16 .i32 .none .dec none) (.arrow (.var "s") "bi_valid"))))),
            .expr (.assign .addEq (.arrow (.var "s") "bi_valid")
              (.binary .sub (.var "len") (.lit 16 .i32 .none .dec none)))])
          (some (.block [
            .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16))
                (.paren (.member (.member (.index (.arrow (.var "s") "bl_tree") idxExpr) "fc") "code")))
                (.arrow (.var "s") "bi_valid"))),
            .expr (.assign .addEq (.arrow (.var "s") "bi_valid") (.var "len"))]))]) := by
  obtain ⟨sblk, hsb, hsz_eq, _, _, _, _⟩ := sh.stBlk_meta hs0
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by
    rw [htags]; exact sizeofTy_ct_data_s
  have hdl_cur : Sem.readVal prog.tags s.mem stBid (Int64.ofNat (2748 + 4 * idx + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 lenVal)) :=
    (bitStream_readVal_u16_eq sh hs0 (by omega) (by omega)).trans hdl_init
  have hfc_cur : Sem.readVal prog.tags s.mem stBid (Int64.ofNat (2748 + 4 * idx + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 cVal)) := by
    rw [Nat.add_zero]
    exact (bitStream_readVal_u16_eq sh hs0 (by omega) (by omega)).trans hfc_init
  have hc_lt15 : cVal < 2 ^ 15 := Nat.lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by decide) (by omega))
  refine vc_send_bits_bs sh hsVar hstk hlen1 (by omega) hcap ?hlen ?hval hk
  case hlen =>
    refine TreesBuild.vcExprR_ctData_read (el := .structTy "ct_data_s") (baseOff := 2748) (idx := idx) (foff := 2)
      htags rfl hsz_ct hsb (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
      (vcExprR_arrow_array htags hsVar hsb fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (hidx s.regs (fun _ _ => rfl))
      hdl_cur
      ⟨rfl, .u16, BitVec.ofNat 16 lenVal, rfl, ?_⟩
    simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
      IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lenVal < 65536)]
  case hval =>
    let rL : RegEnv := ("len", .int .i32 (BitVec.ofInt IntKind.i32.bits (lenVal : Int)), .int .i32) :: s.regs
    have hsVarL : rL.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) := by
      dsimp only [rL, RegEnv.lookup]; exact hsVar
    refine TreesBuild.vcExprR_ctData_read (s := { s with regs := rL })
      (el := .structTy "ct_data_s") (baseOff := 2748) (idx := idx) (foff := 0)
      htags rfl hsz_ct hsb (by omega) (by omega) (Or.inl ⟨rfl, Or.inl rfl, rfl⟩)
      (vcExprR_arrow_array htags hsVarL hsb fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (hidx rL (fun x hne => by dsimp only [rL, RegEnv.lookup]; rw [beq_false_of_ne hne.symm]; rfl))
      hfc_cur
      ⟨rfl, rfl, rfl, .u16, BitVec.ofNat 16 cVal, rfl, ?_⟩
    simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
      IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cVal < 65536)]
    exact hc_lt15

theorem rleRun_freq_mono (lenFn : Nat → Nat) (maxCode : Nat) :
    ∀ n k, n ≤ k → ∀ b, (rleRun lenFn maxCode n).2 b ≤ (rleRun lenFn maxCode k).2 b
  | n, 0, hnk, _ => by obtain rfl : n = 0 := (by omega); exact Nat.le_refl _
  | n, k + 1, hnk, b => by
    by_cases h : n = k + 1
    · subst h; exact Nat.le_refl _
    · have ih := rleRun_freq_mono lenFn maxCode n k (by omega) b
      simp only [rleRun]; omega

theorem rleBitsRun_mono (lenFn : Nat → Nat) (maxCode : Nat) (blLen : Nat → Nat) :
    ∀ n k, n ≤ k → rleBitsRun lenFn maxCode blLen n ≤ rleBitsRun lenFn maxCode blLen k
  | n, 0, hnk => by obtain rfl : n = 0 := (by omega); exact Nat.le_refl _
  | n, k + 1, hnk => by
    by_cases h : n = k + 1
    · subst h; exact Nat.le_refl _
    · have ih := rleBitsRun_mono lenFn maxCode blLen n k (by omega)
      simp only [rleBitsRun]; omega

theorem rleTotalFreq_ne_zero_of_flush {lenFn : Nat → Nat} {maxCode n b : Nat}
    (hn : n ≤ maxCode)
    (hcond : ¬((rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
      (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)))
    (hfb : rleFlushFreq (rleRun lenFn maxCode n).1.nextlen (rleRun lenFn maxCode n).1.prevlen
      ((rleRun lenFn maxCode n).1.count + 1) (rleRun lenFn maxCode n).1.minCnt b ≠ 0) :
    rleTotalFreq lenFn maxCode b ≠ 0 := by
  have hstep : (rleRun lenFn maxCode (n + 1)).2 b =
      (rleRun lenFn maxCode n).2 b +
        rleFlushFreq (rleRun lenFn maxCode n).1.nextlen (rleRun lenFn maxCode n).1.prevlen
          ((rleRun lenFn maxCode n).1.count + 1) (rleRun lenFn maxCode n).1.minCnt b := by
    simp only [rleRun, rleStep, ite_eq_right hcond]
  have hle := rleRun_freq_mono lenFn maxCode (n + 1) (maxCode + 1) (by omega) b
  unfold rleTotalFreq; omega

/-! ## 2. `send_tree` Verification (`sendTreeSpec`) -/

def SendTreePre (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (stBid pbufBid : BlockId) (sblk : Block) (treeOff maxCode pbsz pend0 biValid0 : Nat)
    (biBuf0 : BV16) (lenFn blLen : Nat → Nat),
    args = [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff),
            .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)] ∧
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
    treeOff % 2 = 0 ∧ 212 ≤ treeOff ∧ treeOff + 4 * (maxCode + 2) ≤ 2748 ∧
    1 ≤ maxCode ∧ maxCode ≤ 285 ∧
    (∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
    Sem.readVal prog.tags m stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16) ∧
    (∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
    (∀ b < 19, rleTotalFreq lenFn maxCode b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c))) ∧
    8 * pend0 + biValid0 + rleTotalBits lenFn maxCode blLen ≤ 8 * pbsz

def SendTreePost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (stBid pbufBid : BlockId) (treeOff maxCode pbsz pend0 pend' biValid0 biValid' : Nat)
    (biBuf0 biBuf' : BV16) (lenFn blLen : Nat → Nat),
    args = [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff),
            .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)] ∧
    maxCode ≤ 285 ∧ treeOff + 4 * (maxCode + 2) ≤ 2748 ∧
    Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) ∧
    Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend0)) ∧
    Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf0) ∧
    Sem.readVal prog.tags m stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid0 : Int))) ∧
    biValid0 ≤ 16 ∧ biValid' ≤ 16 ∧
    (∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
    (∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
    8 * pend' + biValid' = 8 * pend0 + biValid0 + rleTotalBits lenFn maxCode blLen ∧
    BitStreamHeap prog.tags m os m' os stBid pbufBid pbsz pend0 pend' biBuf' biValid'
      ["bi_buf", "bi_valid", "pending"]

def sendDoLoopAnn (prog : Prog) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid pbufBid : BlockId) (sblk0 : Block)
      (treeOff maxCode n cur nxt c1 rem maxc minc pbsz pendS bvS pend1 bv1 lCur cCur : Nat)
      (prev : Int) (biBuf1 : BV16),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      maxCode ≤ 285 ∧ treeOff < 2 ^ 63 ∧ cur ≤ 15 ∧
      1 ≤ rem ∧ rem ≤ c1 ∧ c1 ≤ 3 ∧ meas = rem ∧
      1 ≤ lCur ∧ lCur ≤ 7 ∧ cCur < 2 ^ lCur ∧
      s0.regs = scanTreeRegs stBid treeOff maxCode
        (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits prev))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits c1))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits minc)) ∧
      s1.regs = scanTreeRegs stBid treeOff maxCode
        (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits prev))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits rem))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits minc)) ∧
      s0.mem.blocks stBid = some sblk0 ∧ 5968 ≤ sblk0.size ∧
      Sem.readVal prog.tags s0.mem stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pbufBid 0) ∧
      Sem.readVal prog.tags s0.mem stBid 40 (.typedef "ulg" (.int .u64)) =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits pendS)) ∧
      Sem.readVal prog.tags s0.mem stBid 5940 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bvS : Int))) ∧
      bvS ≤ 16 ∧ bv1 ≤ 16 ∧
      Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2748 + 4 * cur + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 lCur)) ∧
      Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2748 + 4 * cur)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 cCur)) ∧
      8 * pendS + bvS + c1 * lCur ≤ 8 * pbsz ∧
      8 * pend1 + bv1 = 8 * pendS + bvS + (c1 - rem) * lCur ∧
      BitStreamHeap prog.tags s0.mem s0.os s1.mem s0.os stBid pbufBid pbsz pendS pend1 biBuf1 bv1
        ["bi_buf", "bi_valid", "pending"]
  meas := fun s =>
    match s.regs.lookup "count" with
    | some (.int .i32 bvc, _) => bvc.toInt.toNat
    | _ => 0 }

def sendLoopAnn (prog : Prog) : LoopAnn := {
  inv := fun s0 meas s1 =>
    ∃ (stBid pbufBid : BlockId) (sblk0 : Block)
      (treeOff maxCode n pbsz pend0 bv0 pend1 bv1 : Nat)
      (biBuf0 biBuf1 : BV16) (lenFn blLen : Nat → Nat) (r_cur0 r_cur : Val),
      s1.stack = [] ∧ s0.stack = [] ∧ s1.os = s0.os ∧
      1 ≤ maxCode ∧ maxCode ≤ 285 ∧ treeOff % 2 = 0 ∧
      212 ≤ treeOff ∧ treeOff + 4 * (maxCode + 2) ≤ 2748 ∧
      n ≤ maxCode + 1 ∧ meas = maxCode + 1 - n ∧
      let st0 := rleInit (rleExtLen lenFn maxCode 0)
      let st := (rleRun lenFn maxCode n).1
      s0.regs = scanTreeRegs stBid treeOff maxCode .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) r_cur0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt)) ∧
      s1.regs = scanTreeRegs stBid treeOff maxCode
        (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen)) r_cur
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt)) ∧
      s0.mem.blocks stBid = some sblk0 ∧ sblk0.perm = .rw ∧ 5968 ≤ sblk0.size ∧ sblk0.baseAddr.toNat % 8 = 0 ∧
      Sem.readVal prog.tags s0.mem stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pbufBid 0) ∧
      Sem.readVal prog.tags s0.mem stBid 40 (.typedef "ulg" (.int .u64)) =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend0)) ∧
      Sem.readVal prog.tags s0.mem stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf0) ∧
      Sem.readVal prog.tags s0.mem stBid 5940 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv0 : Int))) ∧
      bv0 ≤ 16 ∧ bv1 ≤ 16 ∧
      (∀ i ≤ maxCode, lenFn i ≤ 15 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
      Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
        some (.int .u16 65535#16) ∧
      (∀ b < 19, blLen b ≤ 7 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
      (∀ b < 19, rleTotalFreq lenFn maxCode b ≠ 0 →
        1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
          Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 c))) ∧
      8 * pend0 + bv0 + rleTotalBits lenFn maxCode blLen ≤ 8 * pbsz ∧
      8 * pend1 + bv1 = 8 * pend0 + bv0 + rleBitsRun lenFn maxCode blLen n ∧
      BitStreamHeap prog.tags s0.mem s0.os s1.mem s0.os stBid pbufBid pbsz pend0 pend1 biBuf1 bv1
        ["bi_buf", "bi_valid", "pending"]
  meas := fun s =>
    match s.regs.lookup "max_code", s.regs.lookup "n" with
    | some (.int .i32 bvm, _), some (.int .i32 bvn, _) => bvm.toInt.toNat + 1 - bvn.toInt.toNat
    | _, _ => 0 }

def sendTreeAnn (prog : Prog) : AnnStmt :=
  annotateCStmt { loops := loopAt2 (sendLoopAnn prog) (sendDoLoopAnn prog) }
    treesTU_fn_send_tree.body

theorem sendTreeAnn_erase (prog : Prog) :
    (sendTreeAnn prog).erase = treesTU_fn_send_tree.body :=
  erase_annotateCStmt _ _

def sendTreeStmts (prog : Prog) : List AnnStmt :=
  match sendTreeAnn prog with
  | .block ss => ss
  | _ => []

/-- Step `do { send_code(s, curlen, s->bl_tree); } while (--count != 0);` inside `send_tree`. -/
private theorem sendTree_doWhile_vc
    {prog : Prog} {gEnv : Env} {mS0 m1 : Mem} {os : OSState}
    {contracts : ContractEnv} {stBid pbufBid : BlockId} {sblkS0 : Block}
    {treeOff maxCode n cur nxt c1 maxc minc pbsz pend0 pend1 bv1 lCur cCur : Nat}
    {prev : Int} {biBuf1 : BV16} {kDo : ContPost}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsszS0 : 5968 ≤ sblkS0.size)
    (hmc285 : maxCode ≤ 285) (hto_lt : treeOff < 2 ^ 63) (hcur15 : cur ≤ 15)
    (hc1_1 : 1 ≤ c1) (hc1_3 : c1 ≤ 3)
    (hl1 : 1 ≤ lCur) (hl7 : lCur ≤ 7) (hc_lt : cCur < 2 ^ lCur)
    (hdl_init : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * cur + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 lCur)))
    (hfc_init : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * cur)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 cCur)))
    (hcap_do : 8 * pend1 + bv1 + c1 * lCur ≤ 8 * pbsz)
    (sh1 : BitStreamHeap prog.tags mS0 os m1 os stBid pbufBid pbsz pend0 pend1 biBuf1 bv1
      ["bi_buf", "bi_valid", "pending"])
    (hk : ∀ (m2 : Mem) (pend2 bv2 : Nat) (biBuf2 : BV16),
      bv2 ≤ 16 →
      8 * pend2 + bv2 = 8 * pend1 + bv1 + c1 * lCur →
      BitStreamHeap prog.tags mS0 os m2 os stBid pbufBid pbsz pend0 pend2 biBuf2 bv2
        ["bi_buf", "bi_valid", "pending"] →
      kDo.normal {
        regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits prev))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits minc))
        stack := [], mem := m2, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv .void kDo
      { regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits prev))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits c1))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits minc))
        stack := [], mem := m1, os := os }
      (match annStmtAt (sendTreeStmts prog) 8 with
       | .forLoop _ _ _ (.block ss) _ _ =>
         match annStmtAt ss 2 with
         | .ifStmt _ _ (some (.ifStmt _ (.block [doSt]) _)) => doSt
         | _ => .nop
       | _ => .nop) := by
  obtain ⟨sblk1, hsb1, hsz1_eq, _, _, _, _⟩ := sh1.stBlk_meta hsbS0
  have hpb1 := sh1.sAt.readField fd_pending_buf (by vc_field_vals_tac)
  have hpend1_rd := sh1.sAt.readField fd_pending (by vc_field_vals_tac)
  have hbb1_rd := sh1.sAt.readField fd_bi_buf (by vc_field_vals_tac)
  have hbv1_rd := sh1.sAt.readField fd_bi_valid (by vc_field_vals_tac)
  have hdl_1 := (bitStream_readVal_u16_eq sh1 hsbS0 (by omega) (by omega)).trans hdl_init
  have hfc_1 := (bitStream_readVal_u16_eq sh1 hsbS0 (by omega) (by omega)).trans hfc_init
  rcases sh1.pbufBlk with ⟨pblk1, hpblk1, hprw1, hpsz1, _⟩
  have sh1_id : BitStreamHeap prog.tags m1 os m1 os stBid pbufBid pbsz pend1 pend1 biBuf1 bv1
      ["bi_buf", "bi_valid", "pending"] :=
    (BitStreamHeap.init sh1.hne sh1.sAt.weaken_vals
      (by simpa [bv_toInt_zero] using hpb1) (by simpa [bv_toInt_zero] using hpend1_rd)
      (by simpa [bv_toInt_zero] using hbb1_rd) (by simpa [bv_toInt_zero] using hbv1_rd)
      ⟨pblk1, hpblk1, hprw1, hpsz1⟩ sh1.pendLe sh1.bvLe).widen_written (fun _ h => by cases h)
  dsimp only [sendTreeStmts, sendTreeAnn, loopAt2, treesTU_fn_send_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.any, List.contains, List.elem, Bool.or, annStmtAt]
  refine vcStmtGen_doWhileLoop_intro ?hinit ?hstep
  case hinit =>
    exact ⟨stBid, pbufBid, sblk1, treeOff, maxCode, n, cur, nxt, c1, c1, maxc, minc, pbsz,
      pend1, bv1, pend1, bv1, lCur, cCur, prev, biBuf1,
      rfl, rfl, rfl, hmc285, hto_lt, hcur15, hc1_1, Nat.le_refl _, hc1_3,
      by change (BitVec.ofInt IntKind.i32.bits c1).toInt.toNat = c1; exact bv32_toNat_ofInt (by omega),
      hl1, hl7, hc_lt, rfl, rfl, hsb1, hsz1_eq ▸ hsszS0,
      by simpa [bv_toInt_zero] using hpb1, by simpa [bv_toInt_zero] using hpend1_rd,
      by simpa [bv_toInt_zero] using hbv1_rd, sh1.bvLe, sh1.bvLe,
      hdl_1, hfc_1, hcap_do, by rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero], sh1_id⟩
  case hstep =>
    rintro measD ⟨rD, stkD, mD, osD⟩
      ⟨stBid', pbufBid', sblk0', to', mc', n', cur', nxt', c1', rem, maxc', minc', pbsz',
       pendS, bvS, pendD, bvD, lCur', cCur', prev', biBufD,
       hstkD, _, hosD, hmc', hto', hcur', hrem1, hrem_c1, hc1'_3, hmeasD,
       _, hl7', hc_lt', hs0_eq, hrD_eq, hsb0', _, hpbS, hpendS_rd, hbvS_rd,
       hbvS_16, hbvD_16, hdlS, hfcS, hcapS, hbitsD, shD⟩
    dsimp only at hstkD hosD hs0_eq hrD_eq hsb0' hpbS hpendS_rd hbvS_rd hdlS hfcS shD
    subst stkD osD rD
    have hinj := scanTreeRegs_inj (to1 := treeOff) (to2 := to') (mc1 := maxCode) (mc2 := mc')
      (hto1 := hto_lt) (hto2 := hto') (hmc1 := by omega) (hmc2 := by omega) hs0_eq
    rcases hinj with ⟨rfl, rfl, rfl, hn_i, hprev_i, hcur_i, hnxt_i, hc1_i, hmaxc_i, hminc_i⟩
    rw [hsb1, Option.some.injEq] at hsb0'; subst sblk0'
    have hcur_eq : cur' = cur := by
      injection hcur_i with _ hbv; have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    have hc1_eq : c1' = c1 := by
      injection hc1_i with _ hbv; have hti := congrArg BitVec.toInt hbv
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at hti; omega
    subst cur' c1'
    have hpbuf_eq : pbufBid' = pbufBid := by
      have heq := hpbS.symm.trans (by simpa [bv_toInt_zero] using hpb1); injection heq with hp; exact (Val.ptr.inj hp).1
    subst pbufBid'
    have hpendS_eq : pendS = pend1 := by
      have heq := hpendS_rd.symm.trans (by simpa [bv_toInt_zero] using hpend1_rd)
      injection heq with hv; injection hv with _ hbv; have htn := congrArg BitVec.toNat hbv
      have hltS : pendS < 2 ^ 64 := by have := shD.pendMono; have := shD.pendLe; have := shD.pbszLt; omega
      have hlt1 : pend1 < 2 ^ 64 := by have := sh1.pendLe; have := sh1.pbszLt; omega
      simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltS, Nat.mod_eq_of_lt hlt1] at htn; exact htn
    subst pendS
    have hbvS_eq : bvS = bv1 := by
      have heq := hbvS_rd.symm.trans (by simpa [bv_toInt_zero] using hbv1_rd)
      injection heq with hv; injection hv with _ hbv; have hti := congrArg BitVec.toInt hbv
      simp only [IntKind.bits, BitVec.toInt_ofInt] at hti
      rw [Int.bmod_eq_of_le (by omega) (by omega), bv32_toInt_ofNat (by have := sh1.bvLe; omega)] at hti; omega
    subst bvS
    have hl_eq : lCur' = lCur := by
      have heq := hdlS.symm.trans hdl_1; injection heq with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv; rw [bv16_tn_ofNat (by omega), bv16_tn_ofNat (by omega)] at htn; exact htn
    subst lCur'
    dsimp only; rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    have hstep_mul : (c1 - rem) * lCur + lCur = (c1 - (rem - 1)) * lCur := by
      rw [show c1 - (rem - 1) = (c1 - rem) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hle_mul : (c1 - (rem - 1)) * lCur ≤ c1 * lCur := Nat.mul_le_mul_right lCur (by omega)
    refine vc_send_bl_code (idx := cur) (lenVal := lCur) (cVal := cCur')
      htags shD hsb1 (hsz1_eq ▸ hsszS0) rfl rfl (by omega) hl1 hl7 hc_lt' hdl_1 hfcS (by omega)
      (fun r' hr' => by
        have hlu : r'.lookup "curlen" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits cur), .int .i32) := by
          rw [hr' "curlen" (by decide)]; rfl
        exact vcR_var hlu (by decide) Val.noConfusion
          ⟨rfl, rfl, rfl, .i32, _, rfl,
            by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact bv32_ti_ofNat (by omega)⟩)
      (fun m2 pend2 bv2 biBuf2 hbv2_16 hbits2 shD2 => ?_)
    dsimp only [SymState.exitBlock]
    simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    rw [vcExprR_binary_mk]
    refine vcR_var_incDec_i32 (op := .preDec) (x := "count") (a := rem) (a' := ((rem - 1 : Nat) : Int))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only; rw [scanTreeRegs_set_cnt, vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := ((rem - 1 : Nat) : Int)) (b := 0) (Or.inr (Or.inl rfl))
      rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    by_cases hrem2 : 2 ≤ rem
    · rw [cmpOrd_ne_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have hmeas2 : (sendDoLoopAnn prog).meas {
          regs := scanTreeRegs stBid treeOff maxCode
            (.int .i32 (BitVec.ofInt IntKind.i32.bits n'))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits prev'))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt'))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rem - 1 : Nat) : Int)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc'))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits minc'))
          stack := [], mem := m2, os := os } = rem - 1 := by
        change (BitVec.ofInt IntKind.i32.bits ((rem - 1 : Nat) : Int)).toInt.toNat = rem - 1
        exact bv32_toNat_ofInt (by omega)
      exact ⟨by rw [hmeas2, hmeasD]; omega,
        stBid, pbufBid, sblk1, treeOff, maxCode, n', cur, nxt', c1, rem - 1, maxc', minc', pbsz',
        pend1, bv1, pend2, bv2, lCur, cCur', prev', biBuf2,
        rfl, rfl, rfl, hmc285, hto_lt, hcur15, by omega, by omega, hc1_3, hmeas2,
        hl1, hl7, hc_lt', hs0_eq, rfl, hsb1, hsz1_eq ▸ hsszS0,
        by simpa [bv_toInt_zero] using hpb1, by simpa [bv_toInt_zero] using hpend1_rd,
        by simpa [bv_toInt_zero] using hbv1_rd, sh1.bvLe, hbv2_16, hdl_1, hfcS, hcapS,
        by rw [hbits2, hbitsD, Nat.add_assoc, hstep_mul], shD2⟩
    · have hrem_eq1 : rem = 1 := by omega
      subst hrem_eq1
      rw [cmpOrd_ne_false (by decide), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have htot_bits : 8 * pend2 + bv2 = 8 * pend1 + bv1 + c1 * lCur := by
        rw [hbits2, hbitsD, Nat.add_assoc, hstep_mul, Nat.sub_self, Nat.sub_zero]
      have sh02 := bitStream_trans_bs sh1 (shD2.with_pbsz hpblk1 (by omega) hpsz1 sh1.pbszLt)
      rw [← hn_i, ← hprev_i, ← hnxt_i, ← hmaxc_i, ← hminc_i]
      exact hk m2 pend2 bv2 biBuf2 hbv2_16 htot_bits sh02

/-- Tail of `send_tree` loop body after flush branches: `count = 0; prevlen = curlen; if (nextlen == 0) ...` + `n++`. -/
private theorem sendTree_loop_flush_tail
    {prog : Prog} {gEnv : Env} {mS0 m2 : Mem} {os : OSState}
    {contracts : ContractEnv} {stBid pbufBid : BlockId} {sblkS0 : Block}
    {treeOff maxCode n pbsz pend0 bv0 pend2 bv2 : Nat}
    {biBuf0 biBuf2 : BV16} {lenFn blLen : Nat → Nat} {r_cur0 r_cnt2 : Val}
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hmc1 : 1 ≤ maxCode) (hmc285 : maxCode ≤ 285)
    (hto_al : treeOff % 2 = 0) (hto_lo : 212 ≤ treeOff) (hto_sz : treeOff + 4 * (maxCode + 2) ≤ 2748)
    (hn_le : n ≤ maxCode)
    (hpbS0 : Sem.readVal prog.tags mS0 stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0))
    (hpendS0 : Sem.readVal prog.tags mS0 stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend0)))
    (hbbS0 : Sem.readVal prog.tags mS0 stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf0))
    (hbvS0 : Sem.readVal prog.tags mS0 stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv0 : Int))))
    (hbv0_16 : bv0 ≤ 16) (hbv2_16 : bv2 ≤ 16)
    (hlenS0 : ∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i))))
    (h65_S0 : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hblLenS0 : ∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b))))
    (hblCodeS0 : ∀ b < 19, rleTotalFreq lenFn maxCode b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c)))
    (hroomS0 : 8 * pend0 + bv0 + rleTotalBits lenFn maxCode blLen ≤ 8 * pbsz)
    (hcond_f : ¬((rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
      (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)))
    (hbits2 : 8 * pend2 + bv2 = 8 * pend0 + bv0 + rleBitsRun lenFn maxCode blLen (n + 1))
    (sh2 : BitStreamHeap prog.tags mS0 os m2 os stBid pbufBid pbsz pend0 pend2 biBuf2 bv2
      ["bi_buf", "bi_valid", "pending"])
    (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop) :
    let st := (rleRun lenFn maxCode n).1
    let cur := st.nextlen
    let nxt := rleExtLen lenFn maxCode (n + 1)
    let st0 := rleInit (rleExtLen lenFn maxCode 0)
    let s0 : SymState := {
      regs := scanTreeRegs stBid treeOff maxCode .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) r_cur0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt))
      stack := [], mem := mS0, os := os }
    let kBody : ContPost := {
      normal := fun s' =>
        vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
          (.incDec .postInc (.var "n")) fun s3 _ _ =>
          (sendLoopAnn prog).meas s3 < maxCode + 1 - n ∧
          (sendLoopAnn prog).inv s0 ((sendLoopAnn prog).meas s3) s3
      onBreak := fun s' => ob (s'.exitBlock 10 0)
      onContinue := fun s' =>
        vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
          (.incDec .postInc (.var "n")) fun s3 _ _ =>
          (sendLoopAnn prog).meas s3 < maxCode + 1 - n ∧
          (sendLoopAnn prog).inv s0 ((sendLoopAnn prog).meas s3) s3
      onReturn := oret
      onGoto := fun lbl s' => og lbl (s'.exitBlock 10 0) }
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void kBody
      { regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          r_cnt2
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt))
        stack := [], mem := m2, os := os }
      (match annStmtAt (sendTreeStmts prog) 8 with
       | .forLoop _ _ _ (.block ss) _ _ => ss.drop 3
       | _ => []) := by
  intro st cur nxt st0 s0 kBody
  have hok := rleRun_ok (fun i hi => (hlenS0 i hi).1) n (by omega)
  have hcur_le : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := by
    rw [hok.2.2.1]; unfold rleExtLen; simp only [hn_le, ↓reduceIte]; exact (hlenS0 n hn_le).1
  have hnxt_le : rleExtLen lenFn maxCode (n + 1) ≤ 65535 := by
    unfold rleExtLen; split; (have := (hlenS0 (n + 1) ‹_›).1; omega); omega
  dsimp only [kBody, st, cur, nxt, sendTreeStmts, sendTreeAnn, loopAt2, treesTU_fn_send_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.any, List.contains, List.elem, Bool.or, annStmtAt, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat))) rfl rfl ⟨_, rfl⟩
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
  dsimp only; rw [scanTreeRegs_set_cnt, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq
    (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
    rfl rfl ⟨_, rfl⟩
    (vcR_var rfl (by decide) Val.noConfusion
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl (congrArg (Val.int .i32) (bv32_cast_id (by omega) (by omega)))⟩) ?_
  dsimp only; rw [scanTreeRegs_set_prev]
  have hclose : ∀ (maxc' minc' : Nat),
      maxc' = (rleNextAfterFlush (rleRun lenFn maxCode n).1.nextlen (rleExtLen lenFn maxCode (n + 1))).maxCnt →
      minc' = (rleNextAfterFlush (rleRun lenFn maxCode n).1.nextlen (rleExtLen lenFn maxCode (n + 1))).minCnt →
      vcExprDiscard prog zlibPointerConfig contracts gEnv
        ({ regs := scanTreeRegs stBid treeOff maxCode
             (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc'))
             (.int .i32 (BitVec.ofInt IntKind.i32.bits minc'))
           stack := [], mem := m2, os := os } : SymState) [] []
        (.incDec .postInc (.var "n")) fun s3 _ _ =>
        (sendLoopAnn prog).meas s3 < maxCode + 1 - n ∧
        (sendLoopAnn prog).inv s0 ((sendLoopAnn prog).meas s3) s3 := by
    intro maxc' minc' hmx hmn
    refine vcD_var_incDec_i32 (op := .postInc) (a := n) (a' := ((n + 1 : Nat) : Int))
      rfl (by dsimp only; omega) (by omega) (by omega) ?_
    dsimp only; rw [scanTreeRegs_set_n]
    have hmeas : (sendLoopAnn prog).meas {
        regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits ((rleRun lenFn maxCode n).1.nextlen : Int)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (rleExtLen lenFn maxCode (n + 1))))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc'))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits minc'))
        stack := [], mem := m2, os := os } = maxCode + 1 - (n + 1) := by
      change (BitVec.ofInt IntKind.i32.bits maxCode).toInt.toNat + 1 -
        (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt.toNat = _
      rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)]
    have hrle_st : (rleRun lenFn maxCode (n + 1)).1 =
        rleNextAfterFlush (rleRun lenFn maxCode n).1.nextlen (rleExtLen lenFn maxCode (n + 1)) := by
      simp only [rleRun, rleStep, ite_eq_right hcond_f]
    exact ⟨by rw [hmeas]; omega, stBid, pbufBid, sblkS0, treeOff, maxCode, n + 1, pbsz,
      pend0, bv0, pend2, bv2, biBuf0, biBuf2, lenFn, blLen, r_cur0,
      .int .i32 (BitVec.ofInt IntKind.i32.bits (rleRun lenFn maxCode n).1.nextlen),
      rfl, rfl, rfl, hmc1, hmc285, hto_al, hto_lo, hto_sz, by omega, hmeas, rfl,
      by rw [hrle_st, hmx, hmn]; rfl,
      hsbS0, hsrwS0, hsszS0, hsbaS0, hpbS0, hpendS0, hbbS0, hbvS0, hbv0_16, hbv2_16,
      hlenS0, h65_S0, hblLenS0, hblCodeS0, hroomS0, hbits2, sh2⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := rleExtLen lenFn maxCode (n + 1)) (b := 0) (Or.inl rfl) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
  by_cases hnx0 : rleExtLen lenFn maxCode (n + 1) = 0
  · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (138 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    dsimp only; rw [scanTreeRegs_set_maxc]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (3 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    dsimp only; rw [scanTreeRegs_set_minc]; dsimp only [SymState.exitBlock]
    simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact hclose 138 3 (by simp [rleNextAfterFlush, hnx0]) (by simp [rleNextAfterFlush, hnx0])
  · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcBin_i32_cmp (a := (rleRun lenFn maxCode n).1.nextlen) (b := rleExtLen lenFn maxCode (n + 1))
      (Or.inl rfl) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
    by_cases hcn : (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
    · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (6 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only; rw [scanTreeRegs_set_maxc]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (3 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only; rw [scanTreeRegs_set_minc]; dsimp only [SymState.exitBlock]
      simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      exact hclose 6 3 (by simp [rleNextAfterFlush, hnx0, hcn]) (by simp [rleNextAfterFlush, hnx0, hcn])
    · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (7 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only; rw [scanTreeRegs_set_maxc]
      refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (4 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only; rw [scanTreeRegs_set_minc]; dsimp only [SymState.exitBlock]
      simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      exact hclose 7 4 (by simp [rleNextAfterFlush, hnx0, hcn]) (by simp [rleNextAfterFlush, hnx0, hcn])

/-- Helper for a two-call `send_code(s, sym, s->bl_tree); send_bits(s, count - sub, ebits);` block. -/
private theorem sendTree_rep_pair_vc
    {prog : Prog} {gEnv : Env} {mS0 mA : Mem} {os : OSState}
    {contracts : ContractEnv} {stBid pbufBid : BlockId} {sblkS0 : Block}
    {treeOff maxCode n cur nxt cntA maxc minc pbsz pend0 pendA bvA sym cSym lSym sub ebits : Nat}
    {prev : Int} {biBufA : BV16} {kBlk : ContPost}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsszS0 : 5968 ≤ sblkS0.size)
    (hsym19 : sym < 19) (hl1 : 1 ≤ lSym) (hl7 : lSym ≤ 7) (hc_lt : cSym < 2 ^ lSym)
    (heb1 : 1 ≤ ebits) (heb7 : ebits ≤ 7)
    (hcnt_lo : sub ≤ cntA) (hcnt_hi : cntA - sub < 2 ^ 15) (hcnt_i32 : cntA < 2 ^ 31)
    (hdl_sym : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * sym + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 lSym)))
    (hfc_sym : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * sym)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 cSym)))
    (hcap : 8 * pendA + bvA + lSym + ebits ≤ 8 * pbsz)
    (shA : BitStreamHeap prog.tags mS0 os mA os stBid pbufBid pbsz pend0 pendA biBufA bvA
      ["bi_buf", "bi_valid", "pending"])
    (symLit subLit ebitsLit : CExpr)
    (hsymL : symLit = .lit sym .i32 .none .dec none)
    (hsubL : subLit = .lit sub .i32 .none .dec none)
    (hebL : ebitsLit = .lit ebits .i32 .none .dec none)
    (hsub_v : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (sub : Int)) = (sub : Int))
    (heb_i : (BitVec.ofInt IntKind.i32.bits (ebits : Int)).toInt = (ebits : Int))
    (hsym_i : (BitVec.ofInt IntKind.i32.bits (sym : Int)).toInt = (sym : Int))
    (hk : ∀ (mC : Mem) (pendC bvC : Nat) (biBufC : BV16),
      bvC ≤ 16 →
      8 * pendC + bvC = 8 * pendA + bvA + lSym + ebits →
      BitStreamHeap prog.tags mS0 os mC os stBid pbufBid pbsz pend0 pendC biBufC bvC
        ["bi_buf", "bi_valid", "pending"] →
      kBlk.normal {
        regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits prev))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cntA))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits minc))
        stack := [], mem := mC, os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void kBlk
      { regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits prev))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cntA))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits minc))
        stack := [], mem := mA, os := os }
      [.block [
        .decl ⟨"len", .int .i32, false,
          some (.expr (.member (.member (.index (.arrow (.var "s") "bl_tree") symLit) "dl") "len"))⟩,
        .ifStmt
          (.binary .gt (.arrow (.var "s") "bi_valid")
            (.binary .sub (.cast (.int .i32) (.lit 16 .i32 .none .dec none)) (.var "len")))
          (.block [
            .decl ⟨"val", .int .i32, false,
              some (.expr (.cast (.int .i32) (.member (.member (.index (.arrow (.var "s") "bl_tree") symLit) "fc") "code")))⟩,
            .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.var "val")) (.arrow (.var "s") "bi_valid"))),
            .block [
              .block [.expr (.assign .eq
                (.index (.arrow (.var "s") "pending_buf")
                  (.incDec .postInc (.arrow (.var "s") "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .bitAnd (.paren (.arrow (.var "s") "bi_buf"))
                      (.lit 255 .i32 .none .hex none))))))))],
              .block [.expr (.assign .eq
                (.index (.arrow (.var "s") "pending_buf")
                  (.incDec .postInc (.arrow (.var "s") "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.paren (.arrow (.var "s") "bi_buf")))
                      (.lit 8 .i32 .none .dec none))))))))]],
            .expr (.assign .eq (.arrow (.var "s") "bi_buf")
              (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.var "val"))
                (.paren (.binary .sub (.lit 16 .i32 .none .dec none) (.arrow (.var "s") "bi_valid"))))),
            .expr (.assign .addEq (.arrow (.var "s") "bi_valid")
              (.binary .sub (.var "len") (.lit 16 .i32 .none .dec none)))])
          (some (.block [
            .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16))
                (.paren (.member (.member (.index (.arrow (.var "s") "bl_tree") symLit) "fc") "code")))
                (.arrow (.var "s") "bi_valid"))),
            .expr (.assign .addEq (.arrow (.var "s") "bi_valid") (.var "len"))]))],
       .block [
        .decl ⟨"len", .int .i32, false, some (.expr ebitsLit)⟩,
        .ifStmt
          (.binary .gt (.arrow (.var "s") "bi_valid")
            (.binary .sub (.cast (.int .i32) (.lit 16 .i32 .none .dec none)) (.var "len")))
          (.block [
            .decl ⟨"val", .int .i32, false, some (.expr (.cast (.int .i32) (.paren (.binary .sub (.var "count") subLit))))⟩,
            .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.var "val")) (.arrow (.var "s") "bi_valid"))),
            .block [
              .block [.expr (.assign .eq
                (.index (.arrow (.var "s") "pending_buf")
                  (.incDec .postInc (.arrow (.var "s") "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .bitAnd (.paren (.arrow (.var "s") "bi_buf"))
                      (.lit 255 .i32 .none .hex none))))))))],
              .block [.expr (.assign .eq
                (.index (.arrow (.var "s") "pending_buf")
                  (.incDec .postInc (.arrow (.var "s") "pending")))
                (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
                  (.paren (.paren (.cast (.typedef "uch" (.int .u8))
                    (.paren (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.paren (.arrow (.var "s") "bi_buf")))
                      (.lit 8 .i32 .none .dec none))))))))]],
            .expr (.assign .eq (.arrow (.var "s") "bi_buf")
              (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.var "val"))
                (.paren (.binary .sub (.lit 16 .i32 .none .dec none) (.arrow (.var "s") "bi_valid"))))),
            .expr (.assign .addEq (.arrow (.var "s") "bi_valid")
              (.binary .sub (.var "len") (.lit 16 .i32 .none .dec none)))])
          (some (.block [
            .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
              (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.paren (.paren (.binary .sub (.var "count") subLit))))
                (.arrow (.var "s") "bi_valid"))),
            .expr (.assign .addEq (.arrow (.var "s") "bi_valid") (.var "len"))]))]] := by
  subst hsymL hsubL hebL
  rw [vcStmtListGen_cons_mk]
  refine vc_send_bl_code (idx := sym) (lenVal := lSym) (cVal := cSym)
    htags shA hsbS0 hsszS0 rfl rfl hsym19 hl1 hl7 hc_lt hdl_sym hfc_sym (by omega)
    (fun _ _ => by
      rw [vcExprR_lit_mk]
      exact ⟨rfl, rfl, rfl, .i32, _, rfl,
        by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hsym_i⟩)
    (fun mB pendB bvB biBufB _ hbB shB => ?_)
  dsimp only; rw [vcStmtListGen_singleton_mk]
  refine vc_send_bits_bs (lenVal := ebits) shB rfl rfl heb1 (by omega) (by omega)
    (by
      rw [vcExprR_lit_mk]
      exact ⟨rfl, .i32, _, rfl,
        by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact heb_i⟩)
    (by
      rw [vcExprR_paren_mk, vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_arith (a := cntA) (b := sub) (res := ((cntA - sub : Nat) : Int))
        (Or.inr (Or.inl ⟨rfl, by omega⟩)) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) hsub_v (by omega) (by omega) (by omega)
        ⟨rfl, rfl, rfl, .i32, _, rfl, ?_⟩
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      rw [bv32_ti_ofNat (by omega : cntA - sub < 2 ^ 31)]
      simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : cntA - sub < 65536)]
      exact hcnt_hi)
    (fun mC pendC bvC biBufC hbvC_16 hbC shC => hk mC pendC bvC biBufC hbvC_16 (by omega) shC)

/-- Flush branches (`else if (count < min_count) ...`) of `send_tree` loop body. -/
private theorem sendTree_loop_flush_vc
    {prog : Prog} {gEnv : Env} {m0 mS0 m1 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid pbufBid : BlockId} {sblkS0 : Block}
    {treeOff maxCode n pbsz pend0 bv0 pend1 bv1 : Nat}
    {biBuf0 biBuf1 : BV16} {lenFn blLen : Nat → Nat} {r_cur0 : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hmc1 : 1 ≤ maxCode) (hmc285 : maxCode ≤ 285)
    (hto_al : treeOff % 2 = 0) (hto_lo : 212 ≤ treeOff) (hto_sz : treeOff + 4 * (maxCode + 2) ≤ 2748)
    (hn_le : n ≤ maxCode)
    (hpbS0 : Sem.readVal prog.tags mS0 stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0))
    (hpendS0 : Sem.readVal prog.tags mS0 stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend0)))
    (hbbS0 : Sem.readVal prog.tags mS0 stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf0))
    (hbvS0 : Sem.readVal prog.tags mS0 stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv0 : Int))))
    (hbv0_16 : bv0 ≤ 16) (_hbv1_16 : bv1 ≤ 16)
    (hlenS0 : ∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i))))
    (h65_S0 : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hblLenS0 : ∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b))))
    (hblCodeS0 : ∀ b < 19, rleTotalFreq lenFn maxCode b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c)))
    (hroomS0 : 8 * pend0 + bv0 + rleTotalBits lenFn maxCode blLen ≤ 8 * pbsz)
    (hbits1 : 8 * pend1 + bv1 = 8 * pend0 + bv0 + rleBitsRun lenFn maxCode blLen n)
    (sh1 : BitStreamHeap prog.tags mS0 os m1 os stBid pbufBid pbsz pend0 pend1 biBuf1 bv1
      ["bi_buf", "bi_valid", "pending"])
    (hcond_f : ¬((rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
      (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)))
    (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop)
    (og og_if : String → SymState → Prop) :
    let st := (rleRun lenFn maxCode n).1
    let c1 := st.count + 1
    let cur := st.nextlen
    let nxt := rleExtLen lenFn maxCode (n + 1)
    let st0 := rleInit (rleExtLen lenFn maxCode 0)
    let s0 : SymState := {
      regs := scanTreeRegs stBid treeOff maxCode .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) r_cur0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt))
      stack := [], mem := mS0, os := os }
    let kIf : ContPost := {
      normal := fun s1' =>
        vcStmtListGen true prog zlibPointerConfig contracts gEnv .void
          { normal := fun s' =>
              vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
                (.incDec .postInc (.var "n")) fun s3 _ _ =>
                (sendLoopAnn prog).meas s3 < maxCode + 1 - n ∧
                (sendLoopAnn prog).inv s0 ((sendLoopAnn prog).meas s3) s3
            onBreak := fun s' => ob (s'.exitBlock 10 0)
            onContinue := fun s' =>
              vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
                (.incDec .postInc (.var "n")) fun s3 _ _ =>
                (sendLoopAnn prog).meas s3 < maxCode + 1 - n ∧
                (sendLoopAnn prog).inv s0 ((sendLoopAnn prog).meas s3) s3
            onReturn := oret
            onGoto := fun lbl s' => og lbl (s'.exitBlock 10 0) }
          s1'
          (match annStmtAt (sendTreeStmts prog) 8 with
           | .forLoop _ _ _ (.block ss) _ _ => ss.drop 3
           | _ => [])
      onBreak := fun s' => ob (s'.exitBlock 10 0)
      onContinue := fun s' =>
        vcExprDiscard prog zlibPointerConfig contracts gEnv (s'.exitBlock 10 0) [] []
          (.incDec .postInc (.var "n")) fun s3 _ _ =>
          (sendLoopAnn prog).meas s3 < maxCode + 1 - n ∧
          (sendLoopAnn prog).inv s0 ((sendLoopAnn prog).meas s3) s3
      onReturn := oret
      onGoto := og_if }
    vcStmtGen true prog zlibPointerConfig contracts gEnv .void kIf
      { regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits cur))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits nxt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits c1))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt))
        stack := [], mem := m1, os := os }
      (match annStmtAt (sendTreeStmts prog) 8 with
       | .forLoop _ _ _ (.block ss) _ _ =>
         match annStmtAt ss 2 with
         | .ifStmt _ _ (some elseSt) => elseSt
         | _ => .nop
       | _ => .nop) := by
  intro st c1 cur nxt st0 s0 kIf
  have hst_def : st = (rleRun lenFn maxCode n).1 := rfl
  have hc1_def : c1 = st.count + 1 := rfl
  have hcur_def : cur = st.nextlen := rfl
  have hok := rleRun_ok (fun i hi => (hlenS0 i hi).1) n (by omega)
  have hcur_le : cur ≤ 15 := by
    rw [hcur_def, hst_def, hok.2.2.1]; unfold rleExtLen; simp only [hn_le, ↓reduceIte]; exact (hlenS0 n hn_le).1
  have hcnt_m : st.count < st.maxCnt := hst_def ▸ hok.2.2.2.2.1
  have hmin3 : 3 ≤ st.minCnt := hst_def ▸ hok.2.2.2.2.2.2.1
  have hmin4 : st.minCnt ≤ 4 := hst_def ▸ hok.2.2.2.2.2.2.2.1
  have hmax138 : st.maxCnt ≤ 138 := hst_def ▸ hok.2.2.2.2.2.2.2.2.1
  have hp1 : -1 ≤ st.prevlen := hst_def ▸ hok.1
  have hp2 : st.prevlen ≤ 15 := hst_def ▸ hok.2.1
  have e_cnt : st.count = (rleRun lenFn maxCode n).1.count := rfl
  have e_nl : st.nextlen = (rleRun lenFn maxCode n).1.nextlen := rfl
  have e_mx : st.maxCnt = (rleRun lenFn maxCode n).1.maxCnt := rfl
  have e_mn : st.minCnt = (rleRun lenFn maxCode n).1.minCnt := rfl
  have e_pl : st.prevlen = (rleRun lenFn maxCode n).1.prevlen := rfl
  have e_nxt : nxt = rleExtLen lenFn maxCode (n + 1) := rfl
  have hrle_bits : rleBitsRun lenFn maxCode blLen (n + 1) =
      rleBitsRun lenFn maxCode blLen n + rleFlushBits cur st.prevlen c1 st.minCnt blLen := by
    simp only [rleBitsRun, ite_eq_right hcond_f]; rfl
  have hbits_le_tot := rleBitsRun_mono lenFn maxCode blLen (n + 1) (maxCode + 1) (by omega)
  have hroom_flush : 8 * pend1 + bv1 + rleFlushBits cur st.prevlen c1 st.minCnt blLen ≤ 8 * pbsz := by
    unfold rleTotalBits at hroomS0; omega
  have htail := fun (m2 : Mem) (pend2 bv2 : Nat) (biBuf2 : BV16) (r_cnt2 : Val)
      (hbv2_16 : bv2 ≤ 16)
      (hb2 : 8 * pend2 + bv2 = 8 * pend0 + bv0 + rleBitsRun lenFn maxCode blLen (n + 1))
      (sh2 : BitStreamHeap prog.tags mS0 os m2 os stBid pbufBid pbsz pend0 pend2 biBuf2 bv2
        ["bi_buf", "bi_valid", "pending"]) =>
    sendTree_loop_flush_tail (contracts := contracts) (gEnv := gEnv) (r_cur0 := r_cur0) (r_cnt2 := r_cnt2)
      hsbS0 hsrwS0 hsszS0 hsbaS0 hmc1 hmc285 hto_al hto_lo hto_sz hn_le
      hpbS0 hpendS0 hbbS0 hbvS0 hbv0_16 hbv2_16 hlenS0 h65_S0 hblLenS0 hblCodeS0 hroomS0 hcond_f
      hb2 sh2 ob oret og
  have hdo_step := @sendTree_doWhile_vc prog gEnv mS0 m1 os contracts stBid pbufBid sblkS0
    treeOff maxCode n cur nxt c1 st.maxCnt st.minCnt pbsz pend0 pend1 bv1 (blLen cur)
  dsimp only [kIf, st0, s0, sendTreeStmts, sendTreeAnn, loopAt2, treesTU_fn_send_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.any, List.contains, List.elem, Bool.or, annStmtAt, List.drop]
    at htail hdo_step ⊢
  rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcBin_i32_cmp (a := c1) (b := st.minCnt) (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
  by_cases hc_min : c1 < st.minCnt
  · rw [cmpOrd_lt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    obtain ⟨hl_cur1, cCur, hcCur_lt, hfc_cur⟩ := hblCodeS0 cur (by omega)
      (rleTotalFreq_ne_zero_of_flush hn_le hcond_f (by unfold rleFlushFreq; rw [ite_eq_left hc_min, ite_eq_left rfl]; omega))
    have hfb_eq : rleFlushBits cur st.prevlen c1 st.minCnt blLen = c1 * blLen cur := by
      unfold rleFlushBits; rw [ite_eq_left hc_min]
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    exact @hdo_step cCur st.prevlen biBuf1 _ h.prog_tags_eq hsbS0 hsszS0 hmc285 (by omega) hcur_le
      (by omega) (by omega) hl_cur1 (hblLenS0 cur (by omega)).1 hcCur_lt
      (hblLenS0 cur (by omega)).2 hfc_cur (by rw [← hfb_eq]; exact hroom_flush) sh1
      (fun m2 pend2 bv2 biBuf2 hbv2_16 hb2 sh2 => by
        dsimp only [SymState.exitBlock]
        simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        exact htail m2 pend2 bv2 biBuf2 _ hbv2_16 (by rw [hrle_bits, hfb_eq]; omega) sh2)
  · rw [cmpOrd_lt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    rw [vcExprR_lit_mk]
    refine vcBin_i32_cmp (a := cur) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
    by_cases hcz : cur ≠ 0
    · rw [cmpOrd_ne_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      obtain ⟨hl16_1, c16, hc16_lt, hfc16⟩ := hblCodeS0 16 (by decide)
        (rleTotalFreq_ne_zero_of_flush hn_le hcond_f (by unfold rleFlushFreq; rw [ite_eq_right hc_min, ite_eq_left hcz]; simp))
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcBin_i32_cmp (a := cur) (b := st.prevlen) (Or.inr (Or.inl rfl)) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
      by_cases hcp : (cur : Int) ≠ st.prevlen
      · have hne_ok := (hst_def ▸ hok.2.2.2.2.2.2.2.2.2.2.2) ⟨hcz, hcp⟩
        obtain ⟨hl_cur1, cCur, hcCur_lt, hfc_cur⟩ := hblCodeS0 cur (by omega)
          (rleTotalFreq_ne_zero_of_flush hn_le hcond_f
            (by unfold rleFlushFreq; rw [ite_eq_right hc_min, ite_eq_left hcz]; simp [show ¬(cur = 16) by omega]; exact ⟨hcp, rfl⟩))
        have hfb_eq : rleFlushBits cur st.prevlen c1 st.minCnt blLen = blLen cur + blLen 16 + 2 := by
          unfold rleFlushBits; rw [ite_eq_right hc_min, ite_eq_left hcz, ite_eq_left hcp]
        rw [cmpOrd_ne_true hcp, show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
        refine vc_send_bl_code (idx := cur) (lenVal := blLen cur) (cVal := cCur)
          h.prog_tags_eq sh1 hsbS0 hsszS0 rfl rfl (by omega) hl_cur1 (hblLenS0 cur (by omega)).1 hcCur_lt
          (hblLenS0 cur (by omega)).2 hfc_cur (by omega)
          (fun r' hr' => by
            have hlu : r'.lookup "curlen" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits cur), .int .i32) := by
              rw [hr' "curlen" (by decide)]; rfl
            exact vcR_var hlu (by decide) Val.noConfusion
              ⟨rfl, rfl, rfl, .i32, _, rfl,
                by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact bv32_ti_ofNat (by omega)⟩)
          (fun mA pendA bvA biBufA _ hbA shA => ?_)
        dsimp only; rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
        refine vcD_var_incDec_i32 (op := .postDec) (a := c1) (a' := ((c1 - 1 : Nat) : Int))
          rfl (by dsimp only; omega) (by omega) (by omega) ?_
        dsimp only; rw [scanTreeRegs_set_cnt]; dsimp only [SymState.exitBlock]
        simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        exact sendTree_rep_pair_vc (sym := 16) (sub := 3) (ebits := 2) (cntA := c1 - 1)
          h.prog_tags_eq hsbS0 hsszS0 (by decide) hl16_1 (hblLenS0 16 (by decide)).1 hc16_lt
          (by decide) (by decide) (by omega) (by omega) (by omega)
          (hblLenS0 16 (by decide)).2 hfc16 (by omega) shA _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)
          (fun mC pendC bvC biBufC hbvC_16 hbC shC => by
            dsimp only [SymState.exitBlock]
            simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
            exact htail mC pendC bvC biBufC _ hbvC_16 (by rw [hrle_bits, hfb_eq]; omega) shC)
      · have heqp : (cur : Int) = st.prevlen := Classical.not_not.mp hcp
        have heq_ok := (hst_def ▸ hok.2.2.2.2.2.2.2.2.2.2.1) ⟨hcz, heqp⟩
        have hfb_eq : rleFlushBits cur st.prevlen c1 st.minCnt blLen = blLen 16 + 2 := by
          unfold rleFlushBits; rw [ite_eq_right hc_min, ite_eq_left hcz, ite_eq_right hcp, Nat.zero_add]
        rw [cmpOrd_ne_false heqp, show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        exact sendTree_rep_pair_vc (sym := 16) (sub := 3) (ebits := 2) (cntA := c1)
          h.prog_tags_eq hsbS0 hsszS0 (by decide) hl16_1 (hblLenS0 16 (by decide)).1 hc16_lt
          (by decide) (by decide) (by omega) (by omega) (by omega)
          (hblLenS0 16 (by decide)).2 hfc16 (by omega) sh1 _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)
          (fun mC pendC bvC biBufC hbvC_16 hbC shC => by
            dsimp only [SymState.exitBlock]
            simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
            exact htail mC pendC bvC biBufC _ hbvC_16 (by rw [hrle_bits, hfb_eq]; omega) shC)
    · have hc0 : cur = 0 := Classical.not_not.mp hcz
      have hz_ok := (hst_def ▸ hok.2.2.2.2.2.2.2.2.2.1) hc0
      rw [cmpOrd_ne_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      rw [vcExprR_lit_mk]
      refine vcBin_i32_cmp (a := c1) (b := 10) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
      by_cases hc10 : c1 ≤ 10
      · obtain ⟨hl17_1, c17, hc17_lt, hfc17⟩ := hblCodeS0 17 (by decide)
          (rleTotalFreq_ne_zero_of_flush hn_le hcond_f
            (by unfold rleFlushFreq; rw [ite_eq_right hc_min, ite_eq_right hcz, ite_eq_left hc10]; decide))
        have hfb_eq : rleFlushBits cur st.prevlen c1 st.minCnt blLen = blLen 17 + 3 := by
          unfold rleFlushBits; rw [ite_eq_right hc_min, ite_eq_right hcz, ite_eq_left hc10]
        rw [cmpOrd_le_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        rw [vcStmtGen_block_cons_mk]
        exact sendTree_rep_pair_vc (sym := 17) (sub := 3) (ebits := 3) (cntA := c1)
          h.prog_tags_eq hsbS0 hsszS0 (by decide) hl17_1 (hblLenS0 17 (by decide)).1 hc17_lt
          (by decide) (by decide) (by omega) (by omega) (by omega)
          (hblLenS0 17 (by decide)).2 hfc17 (by omega) sh1 _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)
          (fun mB pendB bvB biBufB hbvB_16 hbB shB => by
            dsimp only [SymState.exitBlock]
            simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
            exact htail mB pendB bvB biBufB _ hbvB_16 (by rw [hrle_bits, hfb_eq]; omega) shB)
      · obtain ⟨hl18_1, c18, hc18_lt, hfc18⟩ := hblCodeS0 18 (by decide)
          (rleTotalFreq_ne_zero_of_flush hn_le hcond_f
            (by unfold rleFlushFreq; rw [ite_eq_right hc_min, ite_eq_right hcz, ite_eq_right hc10]; decide))
        have hfb_eq : rleFlushBits cur st.prevlen c1 st.minCnt blLen = blLen 18 + 7 := by
          unfold rleFlushBits; rw [ite_eq_right hc_min, ite_eq_right hcz, ite_eq_right hc10]
        rw [cmpOrd_le_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        rw [vcStmtGen_block_cons_mk]
        exact sendTree_rep_pair_vc (sym := 18) (sub := 11) (ebits := 7) (cntA := c1)
          h.prog_tags_eq hsbS0 hsszS0 (by decide) hl18_1 (hblLenS0 18 (by decide)).1 hc18_lt
          (by decide) (by decide) (by omega) (by omega) (by omega)
          (hblLenS0 18 (by decide)).2 hfc18 (by omega) sh1 _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)
          (fun mB pendB bvB biBufB hbvB_16 hbB shB => by
            dsimp only [SymState.exitBlock]
            simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
            exact htail mB pendB bvB biBufB _ hbvB_16 (by rw [hrle_bits, hfb_eq]; omega) shB)

/-- Full loop body of `send_tree` (`for (n = 0; n <= max_code; n++)`). -/
private theorem sendTree_loop_body_vc
    {prog : Prog} {gEnv : Env} {m0 mS0 m1 : Mem} {os0 os : OSState}
    {contracts : ContractEnv} {stBid pbufBid : BlockId} {sblkS0 : Block}
    {treeOff maxCode n pbsz pend0 bv0 pend1 bv1 : Nat}
    {biBuf0 biBuf1 : BV16} {lenFn blLen : Nat → Nat} {r_cur0 r_cur : Val}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hsbS0 : mS0.blocks stBid = some sblkS0) (hsrwS0 : sblkS0.perm = .rw)
    (hsszS0 : 5968 ≤ sblkS0.size) (hsbaS0 : sblkS0.baseAddr.toNat % 8 = 0)
    (hmc1 : 1 ≤ maxCode) (hmc285 : maxCode ≤ 285)
    (hto_al : treeOff % 2 = 0) (hto_lo : 212 ≤ treeOff) (hto_sz : treeOff + 4 * (maxCode + 2) ≤ 2748)
    (hn_le : n ≤ maxCode)
    (hpbS0 : Sem.readVal prog.tags mS0 stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0))
    (hpendS0 : Sem.readVal prog.tags mS0 stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend0)))
    (hbbS0 : Sem.readVal prog.tags mS0 stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf0))
    (hbvS0 : Sem.readVal prog.tags mS0 stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv0 : Int))))
    (hbv0_16 : bv0 ≤ 16) (hbv1_16 : bv1 ≤ 16)
    (hlenS0 : ∀ i ≤ maxCode, lenFn i ≤ 15 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i))))
    (h65_S0 : Sem.readVal prog.tags mS0 stBid (Int64.ofNat (treeOff + 4 * (maxCode + 1) + 2)) (.int .u16) =
      some (.int .u16 65535#16))
    (hblLenS0 : ∀ b < 19, blLen b ≤ 7 ∧
      Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blLen b))))
    (hblCodeS0 : ∀ b < 19, rleTotalFreq lenFn maxCode b ≠ 0 →
      1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
        Sem.readVal prog.tags mS0 stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c)))
    (hroomS0 : 8 * pend0 + bv0 + rleTotalBits lenFn maxCode blLen ≤ 8 * pbsz)
    (hbits1 : 8 * pend1 + bv1 = 8 * pend0 + bv0 + rleBitsRun lenFn maxCode blLen n)
    (sh1 : BitStreamHeap prog.tags mS0 os m1 os stBid pbufBid pbsz pend0 pend1 biBuf1 bv1
      ["bi_buf", "bi_valid", "pending"])
    (ob : SymState → Prop) (oret : Val → Mem → OSState → Prop) (og : String → SymState → Prop) :
    let st := (rleRun lenFn maxCode n).1
    let st0 := rleInit (rleExtLen lenFn maxCode 0)
    let s0 : SymState := {
      regs := scanTreeRegs stBid treeOff maxCode .undef
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) r_cur0
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
        (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt))
      stack := [], mem := mS0, os := os }
    let afterBody := fun s2 =>
      vcExprDiscard prog zlibPointerConfig contracts gEnv s2 [] [] (.incDec .postInc (.var "n")) fun s3 _ _ =>
        (sendLoopAnn prog).meas s3 < maxCode + 1 - n ∧
        (sendLoopAnn prog).inv s0 ((sendLoopAnn prog).meas s3) s3
    vcStmtGen true prog zlibPointerConfig contracts gEnv .void
      { normal := afterBody, onBreak := ob, onContinue := afterBody, onReturn := oret, onGoto := og }
      { regs := scanTreeRegs stBid treeOff maxCode
          (.int .i32 (BitVec.ofInt IntKind.i32.bits n))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.prevlen)) r_cur
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.nextlen))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.count))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt))
          (.int .i32 (BitVec.ofInt IntKind.i32.bits st.minCnt))
        stack := [], mem := m1, os := os }
      (match annStmtAt (sendTreeStmts prog) 8 with
       | .forLoop _ _ _ body _ _ => body
       | _ => .nop) := by
  intro st st0 s0 afterBody
  have hst_def : st = (rleRun lenFn maxCode n).1 := rfl
  obtain ⟨sblk1, hsb1, hsz1_eq, _, _, _, _⟩ := sh1.stBlk_meta hsbS0
  have hok := rleRun_ok (fun i hi => (hlenS0 i hi).1) n (by omega)
  have hcur_le : st.nextlen ≤ 15 := by
    rw [hst_def, hok.2.2.1]; unfold rleExtLen; simp only [hn_le, ↓reduceIte]; exact (hlenS0 n hn_le).1
  have hcur_le_r : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := hcur_le
  have hcnt_le : st.count ≤ n := hst_def ▸ hok.2.2.2.1
  have hcnt_le_r : (rleRun lenFn maxCode n).1.count ≤ n := hcnt_le
  have hmax138_r : (rleRun lenFn maxCode n).1.maxCnt ≤ 138 := hst_def ▸ hok.2.2.2.2.2.2.2.2.1
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [h.prog_tags_eq, ← C99.Proof.sizeofTy_unqual]; exact sizeofTy_ct_data_s
  let cur := st.nextlen
  let nxt := rleExtLen lenFn maxCode (n + 1)
  let c1 := st.count + 1
  have hnxt_le : nxt ≤ 65535 := by
    dsimp only [nxt]; unfold rleExtLen; split; (have := (hlenS0 (n + 1) ‹_›).1; omega); omega
  have hnxt_le_r : rleExtLen lenFn maxCode (n + 1) ≤ 65535 := hnxt_le
  have e_cnt : st.count = (rleRun lenFn maxCode n).1.count := rfl
  have e_nl : st.nextlen = (rleRun lenFn maxCode n).1.nextlen := rfl
  have e_mx : st.maxCnt = (rleRun lenFn maxCode n).1.maxCnt := rfl
  have e_cur : cur = st.nextlen := rfl
  have e_nxt : nxt = rleExtLen lenFn maxCode (n + 1) := rfl
  have e_c1 : c1 = st.count + 1 := rfl
  have hrd_nxt_1 : Sem.readVal prog.tags m1 stBid (Int64.ofNat (treeOff + 4 * (n + 1) + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 nxt)) := by
    rw [bitStream_readVal_u16_eq sh1 hsbS0 (by omega) (by omega)]; dsimp only [nxt]; unfold rleExtLen
    by_cases h1 : n + 1 ≤ maxCode
    · rw [ite_eq_left h1]; exact (hlenS0 (n + 1) h1).2
    · rw [ite_eq_right h1, show n + 1 = maxCode + 1 by omega]; exact h65_S0
  have hfl := fun (og_if : String → SymState → Prop)
      (hcond_f : ¬((rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
        (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1))) =>
    sendTree_loop_flush_vc (contracts := contracts) (gEnv := gEnv) (r_cur0 := r_cur0)
      h hsbS0 hsrwS0 hsszS0 hsbaS0 hmc1 hmc285 hto_al hto_lo hto_sz hn_le
      hpbS0 hpendS0 hbbS0 hbvS0 hbv0_16 hbv1_16 hlenS0 h65_S0 hblLenS0 hblCodeS0 hroomS0
      hbits1 sh1 hcond_f ob oret og og_if
  dsimp only [afterBody, st0, s0, sendTreeStmts, sendTreeAnn, loopAt2, treesTU_fn_send_tree, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.any, List.contains, List.elem, Bool.or, annStmtAt, List.drop]
    at hfl ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits cur)) rfl rfl ⟨_, rfl⟩
    (vcR_var rfl (by decide) Val.noConfusion
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl (congrArg (Val.int .i32) (bv32_cast_id (by omega) (by omega)))⟩) ?_
  dsimp only; rw [scanTreeRegs_set_cur, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits nxt)) rfl rfl ⟨_, rfl⟩
    (TreesBuild.vcExprR_ctData_read (baseOff := treeOff) (idx := n + 1) (el := ctDataCTy)
      h.prog_tags_eq rfl hsz_ct hsb1 (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by
        rw [vcExprR_binary_mk]
        refine vcR_var rfl (by decide) Val.noConfusion ?_
        rw [vcExprR_lit_mk]
        exact vcBin_i32_arith (a := n) (b := 1) (res := ((n + 1 : Nat) : Int)) (Or.inl ⟨rfl, by omega⟩)
          rfl rfl rfl (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) (by omega)
          ⟨rfl, rfl, rfl, .i32, _, rfl, bv32_idx (by omega) (by omega)⟩)
      hrd_nxt_1
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl
        (congrArg (Val.int .i32) (congrArg (BitVec.ofInt IntKind.i32.bits) (u16_valIntNum (by omega))))⟩) ?_
  dsimp only; rw [scanTreeRegs_set_next, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_some_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcR_var_incDec_i32 (op := .preInc) (a := st.count) (a' := (c1 : Int))
    rfl (by dsimp only [c1]; omega) (by omega) (by omega) ?_
  dsimp only; rw [scanTreeRegs_set_cnt]
  rw [vcExprR_var_mk]
  change vcVarCont _ _ _ _ _ _ _ _ _ _
    (some (.int .i32 (BitVec.ofInt IntKind.i32.bits st.maxCnt), .int .i32))
  rw [vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  refine vcBin_i32_cmp (a := (rleRun lenFn maxCode n).1.count + 1) (b := st.maxCnt)
    (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
  by_cases hc_max : c1 < st.maxCnt
  · rw [cmpOrd_lt_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcExprR_binary_mk]
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcR_var rfl (by decide) Val.noConfusion ?_
    refine vcBin_i32_cmp (a := (rleRun lenFn maxCode n).1.nextlen) (b := rleExtLen lenFn maxCode (n + 1))
      (Or.inl rfl) rfl rfl rfl
      (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
    by_cases hcn : cur = nxt
    · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcBranch_i32]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_continueStmt_mk]
      dsimp only [SymState.exitBlock]
      simp only [scanTreeRegs_len, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
      refine vcD_var_incDec_i32 (op := .postInc) (a := n) (a' := ((n + 1 : Nat) : Int))
        rfl (by dsimp only; omega) (by omega) (by omega) ?_
      dsimp only; rw [scanTreeRegs_set_n]
      have hcont' : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
          (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1) := ⟨hc_max, hcn⟩
      have hrle1 : (rleRun lenFn maxCode (n + 1)).1 =
          { (rleRun lenFn maxCode n).1 with nextlen := nxt, count := c1 } := by
        rw [rleRun]; dsimp only; unfold rleStep; dsimp only; rw [ite_eq_left hcont']
      have hbits_next : rleBitsRun lenFn maxCode blLen (n + 1) = rleBitsRun lenFn maxCode blLen n := by
        simp only [rleBitsRun, ite_eq_left hcont', Nat.add_zero]
      exact ⟨by
          change (BitVec.ofInt IntKind.i32.bits maxCode).toInt.toNat + 1 -
            (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt.toNat < maxCode + 1 - n
          rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)]; omega,
        stBid, pbufBid, sblkS0, treeOff, maxCode, n + 1, pbsz, pend0, bv0, pend1, bv1,
        biBuf0, biBuf1, lenFn, blLen, r_cur0, .int .i32 (BitVec.ofInt IntKind.i32.bits cur),
        rfl, rfl, rfl, hmc1, hmc285, hto_al, hto_lo, hto_sz, by omega,
        by
          change (BitVec.ofInt IntKind.i32.bits maxCode).toInt.toNat + 1 -
            (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)).toInt.toNat = maxCode + 1 - (n + 1)
          rw [bv32_toNat_ofInt (by omega), bv32_toNat_ofInt (by omega)],
        rfl, by rw [hrle1],
        hsbS0, hsrwS0, hsszS0, hsbaS0, hpbS0, hpendS0, hbbS0, hbvS0, hbv0_16, hbv1_16,
        hlenS0, h65_S0, hblLenS0, hblCodeS0, hroomS0, by rw [hbits_next]; exact hbits1, sh1⟩
    · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      rw [vcBranch_i32]; refine ⟨fun hc => False.elim (hc rfl), fun _ => hfl _ (fun h => hcn h.2)⟩
  · rw [cmpOrd_lt_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcBranch_i32]; refine ⟨fun hc => False.elim (hc rfl), fun _ => hfl _ (fun h => hc_max h.1)⟩

theorem sendTree_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_send_tree (sendTreeAnn prog) (SendTreePre prog) (SendTreePost prog) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, pbufBid, sblk, treeOff, maxCode, pbsz, pend0, biValid0, biBuf0, lenFn, blLen,
    rfl, hne, hsb, hsrw, hssz, hsba, hs0, hpb0, hpend0, hbb0, hbv0, hpblk0,
    hbv0_16, hto_al, hto_lo, hto_sz, hmc1, hmc285, hlen0, h65_0, hblLen0, hblCode0, hroom0⟩
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [h.prog_tags_eq, ← C99.Proof.sizeofTy_unqual]; exact sizeofTy_ct_data_s
  have hl0_le := (hlen0 0 (by omega)).1
  have sh0 : BitStreamHeap prog.tags m os m os stBid pbufBid pbsz pend0 pend0 biBuf0 biValid0
      ["bi_buf", "bi_valid", "pending"] :=
    (BitStreamHeap.init hne hs0 hpb0 hpend0 hbb0 hbv0 hpblk0 (by omega) hbv0_16).widen_written
      (fun _ hw => by cases hw)
  dsimp only [sendTreeAnn, loopAt2, treesTU_fn_send_tree, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map,
    List.any, List.contains, List.elem, Bool.or]
  simp only [Bool.false_eq_true, ↓reduceIte]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_unary_mk, vcExprR_lit_mk]
  unfold vcUnary vcIntUnOp
  refine ⟨by decide, vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩⟩; subst hr
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by omega, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine TreesBuild.vcExprR_ctData_read (baseOff := treeOff) (idx := 0) (el := ctDataCTy)
    h.prog_tags_eq rfl hsz_ct hsb (by omega) (by omega) (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
    (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
    (hlen0 0 (by omega)).2 ?_
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [show BitVec.ofInt IntKind.i32.bits (valIntNum .u16 (BitVec.ofNat 16 (lenFn 0))) =
      BitVec.ofInt IntKind.i32.bits (lenFn 0) by
    simp [valIntNum, show IntKind.u16.signed = false from rfl, Nat.mod_eq_of_lt (by omega : lenFn 0 < 65536)]]
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  refine vcCast_int_pure rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hr => ?_⟩; subst hr
  rw [vcDeclList_nil_mk]; dsimp only
  rw [show BitVec.ofInt IntKind.i32.bits
        (valIntNum IntKind.i32.promote
          (BitVec.ofInt IntKind.i32.promote.bits (-valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) =
        BitVec.ofInt IntKind.i32.bits (-1) from by decide,
      show BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
        BitVec.ofInt IntKind.i32.bits (0 : Nat) from by decide,
      show BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 7)) =
        BitVec.ofInt IntKind.i32.bits (7 : Nat) from by decide,
      show BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 4)) =
        BitVec.ofInt IntKind.i32.bits (4 : Nat) from by decide]
  let st0 := rleInit (rleExtLen lenFn maxCode 0)
  have hl0_ext : rleExtLen lenFn maxCode 0 = lenFn 0 := by unfold rleExtLen; simp [show 0 ≤ maxCode by omega]
  let kFn : ContPost := {
    normal := fun s' =>
      SendTreePost prog m os
        [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff), .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)]
        .void (s'.exitBlock 3 0).exitFn (s'.exitBlock 3 0).os
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun rv m' os' =>
      SendTreePost prog m os
        [.ptr stBid 0, .ptr stBid (Int64.ofNat treeOff), .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)]
        rv m' os' }
  have hafter_if0 : ∀ (maxc0 minc0 : Nat),
      maxc0 = st0.maxCnt → minc0 = st0.minCnt →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts gEnv .void kFn
        { regs := scanTreeRegs stBid treeOff maxCode .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) .undef
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (lenFn 0)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc0))
            (.int .i32 (BitVec.ofInt IntKind.i32.bits minc0))
          stack := [], mem := m, os := os }
        ((sendTreeStmts prog).drop 8) := by
    intro maxc0 minc0 hmx0 hmn0
    dsimp only [sendTreeStmts, sendTreeAnn, loopAt2, treesTU_fn_send_tree, annotateCStmt,
      annotateCStmtAux, annotateCStmtListAux, List.any, List.contains, List.elem, Bool.or, List.drop]
    rw [vcStmtListGen_singleton_mk, vcStmtGen_forLoop_mk]; dsimp only [↓reduceIte]
    constructor
    · refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat))) rfl rfl ⟨_, rfl⟩
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
      dsimp only; rw [scanTreeRegs_set_n]
      exact ⟨stBid, pbufBid, sblk, treeOff, maxCode, 0, pbsz, pend0, biValid0, pend0, biValid0,
        biBuf0, biBuf0, lenFn, blLen, .undef, .undef,
        rfl, rfl, rfl, hmc1, hmc285, hto_al, hto_lo, hto_sz, by omega,
        by change (BitVec.ofInt IntKind.i32.bits maxCode).toInt.toNat + 1 -
             (BitVec.ofInt IntKind.i32.bits (0 : Nat)).toInt.toNat = _
           rw [bv32_toNat_ofInt (by omega)]; rfl,
        by simp [scanTreeRegs, st0, rleInit, hl0_ext, hmx0, hmn0],
        by simp [scanTreeRegs, rleRun, st0, rleInit, hl0_ext, hmx0, hmn0],
        hsb, hsrw, hssz, hsba, hpb0, hpend0, hbb0, hbv0, hbv0_16, hbv0_16,
        hlen0, h65_0, hblLen0, hblCode0, hroom0, by dsimp only [rleBitsRun]; omega, sh0⟩
    · intro meas0 ⟨rL, stkL, mL, osL⟩
        ⟨stBid', pbufBid', sblk', to', mc', n, pbsz', pend0', bv0', pend1, bv1,
         biBuf0', biBuf1, lenFn', blLen', r_cur0', r_cur',
         hstkL, _, hosL, _, hmc'_285, _, _, hto'_sz, hn_le, hmeas,
         hr0, hr1, hsb', _, _, _, hpb', hpend', hbb', hbv', hbv0'_16, hbv1_16,
         hlen', h65', hblLen', hblCode', hroom', hbits1, shL⟩
      dsimp only at hstkL hosL hr0 hr1 hsb' hpb' hpend' hbb' hbv' shL
      subst stkL osL rL
      have ⟨est, eto, emc, _, _, _, _, _, _, _⟩ :=
        scanTreeRegs_inj (hto1 := by omega) (hto2 := by omega) (hmc1 := by omega) (hmc2 := by omega) hr0.symm
      subst stBid' to' mc'
      rw [hsb, Option.some.injEq] at hsb'; subst sblk'
      have hpbuf_eq : pbufBid' = pbufBid := by
        have heq := hpb'.symm.trans hpb0; injection heq with hp; exact (Val.ptr.inj hp).1
      subst pbufBid'
      have hpend0_eq : pend0' = pend0 := by
        have heq := hpend'.symm.trans hpend0; injection heq with hv; injection hv with _ hbv
        have htn := congrArg BitVec.toNat hbv
        have hlt1 : pend0' < 2 ^ 64 := by have := shL.pendMono; have := shL.pendLe; have := shL.pbszLt; omega
        have hlt2 : pend0 < 2 ^ 64 := by have := sh0.pendLe; have := sh0.pbszLt; omega
        simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at htn; exact htn
      subst pend0'
      have hbv0_eq : bv0' = biValid0 := by
        have heq := hbv'.symm.trans hbv0; injection heq with hv; injection hv with _ hbv
        have hti := congrArg BitVec.toInt hbv; simp only [IntKind.bits, BitVec.toInt_ofInt] at hti
        rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at hti; omega
      subst bv0'
      have hlen_eq : ∀ i ≤ maxCode, lenFn' i = lenFn i := fun i hi => by
        have heq := (hlen' i hi).2.symm.trans (hlen0 i hi).2; injection heq with hv; injection hv with _ hbv
        have htn := congrArg BitVec.toNat hbv
        rw [bv16_tn_ofNat (by have := (hlen' i hi).1; omega), bv16_tn_ofNat (by have := (hlen0 i hi).1; omega)] at htn; exact htn
      have hbl_eq : ∀ b < 19, blLen' b = blLen b := fun b hb => by
        have heq := (hblLen' b hb).2.symm.trans (hblLen0 b hb).2; injection heq with hv; injection hv with _ hbv
        have htn := congrArg BitVec.toNat hbv
        rw [bv16_tn_ofNat (by have := (hblLen' b hb).1; omega), bv16_tn_ofNat (by have := (hblLen0 b hb).1; omega)] at htn; exact htn
      rw [vcExprR_binary_mk]
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcR_var rfl (by decide) Val.noConfusion ?_
      refine vcBin_i32_cmp (a := n) (b := maxCode) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl rfl rfl
        (bv32_valIntNum (by omega) (by omega)) (bv32_valIntNum (by omega) (by omega)) (by omega) (by omega) ?_
      by_cases hn_mc : n ≤ maxCode
      · rw [cmpOrd_le_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have hbody := sendTree_loop_body_vc
          (contracts := (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts)
          (gEnv := gEnv) (r_cur0 := .undef) (r_cur := r_cur')
          h hsb hsrw hssz hsba hmc1 hmc285 hto_al hto_lo hto_sz hn_mc
          hpb0 hpend0 hbb' hbv0 hbv0_16 hbv1_16 hlen' h65' hblLen' hblCode' hroom' hbits1 shL
        dsimp only [sendTreeStmts, sendTreeAnn, loopAt2, treesTU_fn_send_tree, annotateCStmt,
          annotateCStmtAux, annotateCStmtListAux, List.any, List.contains, List.elem, Bool.or, annStmtAt] at hbody
        have hl0_eq' : rleExtLen lenFn' maxCode 0 = lenFn 0 := by
          unfold rleExtLen; simp [show 0 ≤ maxCode by omega, hlen_eq 0 (by omega)]
        rw [show rleInit (rleExtLen lenFn' maxCode 0) = st0 by simp [st0, hl0_ext, hl0_eq']] at hbody
        rw [hmeas, show scanTreeRegs stBid treeOff maxCode .undef
              (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) .undef
              (.int .i32 (BitVec.ofInt IntKind.i32.bits (lenFn 0)))
              (.int .i32 (BitVec.ofInt IntKind.i32.bits (0 : Nat)))
              (.int .i32 (BitVec.ofInt IntKind.i32.bits maxc0))
              (.int .i32 (BitVec.ofInt IntKind.i32.bits minc0)) =
            scanTreeRegs stBid treeOff maxCode .undef
              (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.prevlen)) .undef
              (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.nextlen))
              (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.count))
              (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.maxCnt))
              (.int .i32 (BitVec.ofInt IntKind.i32.bits st0.minCnt)) by
            simp [st0, rleInit, hl0_ext, hmx0, hmn0]]
        exact hbody _ _ _
      · rw [cmpOrd_le_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        obtain rfl : n = maxCode + 1 := by omega
        dsimp only [kFn, SymState.exitBlock, SymState.exitFn]
        simp only [List.take_nil, List.drop_nil, List.map_nil, freeStack_nil]
        have hrle_bits_eq := rleBitsRun_congr hlen_eq hbl_eq (fun i hi => (hlen' i hi).1) (maxCode + 1) (Nat.le_refl _)
        rcases hpblk0 with ⟨pblk_m, hpblk_m, _, hpsz_m⟩
        have sh_fin := shL.with_pbsz hpblk_m (by unfold rleTotalBits at hroom0; omega) hpsz_m sh0.pbszLt
        exact ⟨rfl, rfl, stBid, pbufBid, treeOff, maxCode, pbsz, pend0, pend1, biValid0, bv1,
          biBuf0, biBuf1, lenFn, blLen, rfl, hmc285, hto_sz, hpb0, hpend0, hbb0, hbv0,
          hbv0_16, hbv1_16, hlen0, hblLen0, by unfold rleTotalBits; omega, sh_fin⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := lenFn 0) (b := 0) (Or.inl rfl) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) ?_
  by_cases hl0z : lenFn 0 = 0
  · rw [cmpOrd_eq_true (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl, vcBranch_i32]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_expr_mk, vcExprDiscard_comma_mk]
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (138 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    try dsimp only
    refine vcD_var_assign_eq (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits (3 : Nat))) rfl rfl ⟨_, rfl⟩
      (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, vcCast_int_pure rfl rfl⟩) ?_
    try dsimp only
    exact hafter_if0 138 3 (by simp [st0, rleInit, hl0_ext, hl0z]) (by simp [st0, rleInit, hl0_ext, hl0z])
  · rw [cmpOrd_eq_false (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl, vcBranch_i32]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    exact hafter_if0 7 4 (by simp [st0, rleInit, hl0_ext, hl0z]) (by simp [st0, rleInit, hl0_ext, hl0z])

noncomputable def sendTreeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_send_tree (SendTreePre prog) (SendTreePost prog) := by
  refine FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_send_tree (sendTreeAnn prog) (SendTreePre prog) (SendTreePost prog)
    h.prog_fns_send_tree (sendTreeAnn_erase prog)
    (fun p hp => by simp [treesTU_fn_send_tree] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (sendTree_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨stBid, pbufBid, sblk, _, _, _, _, _, _, _, _, rfl, _, hsb, _, _, _, _, hpb_c, _, _, _, ⟨pblk, hpblk, _⟩, _⟩
      ⟨rfl, rfl, stBid', pbufBid', _, _, _, _, _, _, _, _, _, _, _, harg, _, _, hpb_m, _, _, _, _, _, _, _, _, sh⟩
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
      ⟨rfl, rfl, stBid, pbufBid, treeOff, maxCode, pbsz, pend0, pend', biValid0, biValid',
       biBuf0, biBuf', lenFn, blLen, harg, hmc, hto, hpb, hpend, hbb, hbv, hbv0, hbv',
       hlen, hblLen, hbits, sh⟩
    exact ⟨rfl, rfl, stBid, pbufBid, treeOff, maxCode, pbsz, pend0, pend', biValid0, biValid',
      biBuf0, biBuf', lenFn, blLen, harg, hmc, hto, hpb, hpend, hbb, hbv, hbv0, hbv',
      hlen, hblLen, hbits, sh.of_mem_ext hnb hblks⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨stBid, pbufBid, sblk, treeOff, maxCode, pbsz, pend0, biValid0, biBuf0, lenFn, blLen,
       rfl, hne, hsb, hsrw, hssz, hsba, hs0, hpb, hpend, hbb, hbv, ⟨pblk, hpblk, hprw, hpsz⟩,
       hbv0, hto_al, hto_lo, hto_sz, hmc1, hmc285, hlen0, h65, hblLen0, hblCode0, hroom⟩
    have hst_eq := hslot.agree stBid (hslot.not_mem_of_some hsb)
    have hpb_eq := hslot.agree pbufBid (hslot.not_mem_of_some hpblk)
    exact ⟨stBid, pbufBid, sblk, treeOff, maxCode, pbsz, pend0, biValid0, biBuf0, lenFn, blLen,
      rfl, hne, hst_eq.trans hsb, hsrw, hssz, hsba, hs0.of_blocks_eq hst_eq,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpend,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hbv,
      ⟨pblk, hpb_eq.trans hpblk, hprw, hpsz⟩,
      hbv0, hto_al, hto_lo, hto_sz, hmc1, hmc285,
      fun i hi => ⟨(hlen0 i hi).1, (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans (hlen0 i hi).2⟩,
      (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans h65,
      fun b hb => ⟨(hblLen0 b hb).1, (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans (hblLen0 b hb).2⟩,
      fun b hb hnz => let ⟨hp, c, hc, hrd⟩ := hblCode0 b hb hnz
        ⟨hp, c, hc, (readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hrd⟩,
      hroom⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨stBid, pbufBid, sblk, _, _, _, _, _, _, _, _, rfl, _, hsb, _, _, _, _, hpb_c, _, _, _, ⟨pblk, hpblk, _⟩, _⟩
      ⟨rfl, rfl, stBid', pbufBid', treeOff, maxCode, pbsz, pend0, pend', biValid0, biValid',
       biBuf0, biBuf', lenFn, blLen, harg, hmc, hto, hpb_m, hpend, hbb, hbv, hbv0, hbv',
       hlen, hblLen, hbits, sh⟩
    have harg' := harg
    injection harg' with h1 _; injection h1 with hst _; subst stBid'
    have hst_not : stBid ∉ bs := hslot.not_mem_of_some hsb
    have hpbuf_not : pbufBid ∉ bs := hslot.not_mem_of_some hpblk
    have hst_eq := hslot.agree stBid hst_not
    have hpb_eq : pbufBid' = pbufBid := by
      have heq := hpb_m.symm.trans ((readVal_eq_of_blocks_eq prog.tags hst_eq _ _).trans hpb_c)
      injection heq with hp; exact (Val.ptr.inj hp).1
    subst pbufBid'
    exact ⟨rfl, rfl, stBid, pbufBid, treeOff, maxCode, pbsz, pend0, pend', biValid0, biValid',
      biBuf0, biBuf', lenFn, blLen, harg, hmc, hto,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hpb_m,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hpend,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbb,
      (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans hbv,
      hbv0, hbv',
      fun i hi => ⟨(hlen i hi).1, (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans (hlen i hi).2⟩,
      fun b hb => ⟨(hblLen b hb).1, (readVal_eq_of_blocks_eq prog.tags hst_eq.symm _ _).trans (hblLen b hb).2⟩,
      hbits, sh.dropBlks_step hslot hst_not hpbuf_not⟩

end Zlib.Proof.TreesSendTree
