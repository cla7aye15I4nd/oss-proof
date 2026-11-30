import Zlib.Proof.Deflate.Blocks.FieldOps
import Zlib.Proof.Trees.TallyDetect

/-!
# Inline `_tr_tally_lit` in `deflate_huff`: statement-level VC lemmas (`Zlib.Proof.DeflateBlocksHuffTally`)

`vcD_symBuf_push_byte_bl` (`s->sym_buf[s->sym_next++] = rhs`) and helpers are copies of private
lemmas of `Zlib.Proof.TreesTallyDetect` (proved there for `_tr_tally`), re-exported here.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect Zlib.Proof.Math.Trees

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem vcR_var_gen_bl
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String} {v : Val} {ty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (v, ty)) (hnonAgg : isScalarPlaceTy ty = true) (hx : x ∉ mv) (hne : v ≠ .undef)
    (hk : K v ty.decay s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.var x) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_var_mk, hl, vcVarCont_some]
  exact ⟨hnonAgg, hx, hne, hk⟩


theorem writeVal_u8_byte_bl {m : Mem} {b : BlockId} {blk : Block}
    {off : Nat} {ty : CTy} (u : BitVec 8) (hnc : ty.isConst = false) (hk : ty.unqual = .int .u8)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw) (hoff_sz : off + 1 ≤ blk.size) (hoff_lt : off < 2 ^ 63) :
    ∃ m' blk', Sem.writeVal m b (Int64.ofNat off) ty (.int .u8 u) = some m' ∧
      BlkMut m m' b (fun i => i = off) ∧ m'.blocks b = some blk' ∧ blk'.bytes off = .byte (UInt8.ofNat u.toNat) := by
  have hti : (Int64.ofNat off).toInt = (off : Int) := TreesBuild.int64_ofNat_toInt off hoff_lt
  have hal : Mem.isAligned blk (Int64.ofNat off) 1 = true := isAligned_of_dvd (by decide) (Nat.mod_one _) (Nat.mod_one _) hoff_lt
  have hin : Mem.inBounds blk (Int64.ofNat off) 1 = true := by
    unfold Mem.inBounds; rw [hti, Int.toNat_natCast]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hvi : Sem.valAsInt? (.int .u8 u) = some (.u8, (u.toNat : Int)) := rfl
  obtain ⟨m', hwr⟩ := writeVal_int_some hnc hk hb hrw hal hin hvi
  have hwb : m.writeBytes b (Int64.ofNat off) [.byte (UInt8.ofNat u.toNat)] = some m' := by
    have henc : Mem.encodeInt .u8 u = [.byte (UInt8.ofNat u.toNat)] := by
      unfold Mem.encodeInt; simp [IntKind.bytes, IntKind.bits, Nat.mod_eq_of_lt u.isLt]
    rw [← henc]; unfold Sem.writeVal at hwr; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits] at hwr
    simpa only [hnc, Bool.not_false, guard_true, hb, hk, CTy.unqual, CTy.intKind?, hal, hvi,
      bind, Option.bind, bitVec_ofInt_toNat] using hwr
  have hblk' := writeBytes_blocks_eq hb hwb
  refine ⟨m', _, hwr, ⟨Nat.le_of_eq (writeBytes_nextBlock hwb).symm, fun x hne => writeBytes_blocks_ne hwb hne,
    fun p0 hp0 => ?_⟩, hblk', ?_⟩
  · rw [hb, Option.some.injEq] at hp0; subst p0
    refine ⟨_, hblk', BlockMetaEq.refl blk, fun i hne => ?_⟩
    dsimp only; rw [hti, Int.toNat_natCast, List.length_singleton, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · dsimp only; rw [hti, Int.toNat_natCast, List.length_singleton,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.le_refl _, Nat.lt_succ_self _⟩), Nat.sub_self]; rfl


theorem vcD_symBuf_push_byte_bl
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {rhs : CExpr} {stBid pbufBid : BlockId} {sblk pblk : Block}
    {litBuf sn : Nat} {u : BitVec 8} {k : IntKind} {w : BitVec k.bits}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hu : BitVec.ofInt IntKind.u8.bits (valIntNum k w) = u)
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags) (hne : stBid ≠ pbufBid)
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : s.mem.blocks pbufBid = some pblk) (hprw : pblk.perm = .rw)
    (hpsz : litBuf + sn + 1 ≤ pblk.size) (hlim : litBuf + sn < 2 ^ 63) (hsn_lt : sn + 1 < 2 ^ 32)
    (hsymBuf_rd : Sem.readVal prog.tags s.mem stBid 5888
      (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) = some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hsn_rd : Sem.readVal prog.tags s.mem stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)))
    (hrhs : ∀ m_sn, vcExprR prog cfg contracts baseEnv
      { regs := s.regs, stack := s.stack, mem := m_sn, os := s.os } [] [(stBid, 5900, 4)] rhs
      fun rv _ s3 mv3 mh3 =>
        s3 = { regs := s.regs, stack := s.stack, mem := m_sn, os := s.os } ∧
        mv3 = [] ∧ mh3 = [(stBid, 5900, 4)] ∧ rv = .int k w)
    (hk : ∀ m' pblk',
      TwoBlkMut s.mem m' stBid pbufBid (fun i => 5900 ≤ i ∧ i < 5904) (fun i => i = litBuf + sn) →
      Sem.readVal prog.tags m' stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 1))) →
      m'.blocks pbufBid = some pblk' → pblk'.bytes (litBuf + sn) = .byte (UInt8.ofNat u.toNat) →
      K { s with mem := m' } [] [(pbufBid, Int64.ofNat (litBuf + sn), 1), (stBid, 5900, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.arrow (.var "s") "sym_next"))) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩; dsimp only at hlook hsb hpb hsymBuf_rd hsn_rd hrhs
  rw [vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_stField_read htags hlook hsb fd_sym_buf (by intro _ _ hc; cases hc) rfl (by simpa using hsymBuf_rd) ?_
  dsimp only [fd_sym_buf, CTy.decay]
  rw [vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl_sn : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "sym_next" =
      some (5900, .typedef "uInt" (.int .u32)) := by
    change fieldLayout? prog.tags internalStateSchema.ty "sym_next" = _
    rw [htags]; exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_sym_next).1
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl_sn]; dsimp only
  have hsz_u32 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcIncDecPlaceFinish
  rw [show Int64.ofInt ((0 : Int64).toInt + (5900 : Nat)) = (5900 : Int64) from rfl, hsz_u32]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  have hsn_rd' : Sem.readVal prog.tags m stBid 5900 (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits sn)) := by simpa [Sem.readVal, CTy.unqual] using hsn_rd
  rw [hsn_rd']; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
  have hsn_tn : (BitVec.ofNat IntKind.u32.bits sn).toNat = sn := bv32_tn_ofNat (by omega)
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hsn_tn]
  have hsn_add : BitVec.ofInt IntKind.u32.bits (sn : Int) +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits (sn + 1) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 32 (sn : Int) + BitVec.ofInt 32 1).toNat = (BitVec.ofNat 32 (sn + 1)).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have h1 : (BitVec.ofInt 32 1).toNat = 1 := rfl
    rw [h1, show ((2 ^ 32 : Nat) : Int) = 4294967296 from rfl, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  rw [hsn_add]
  obtain ⟨m_sn, hwr_sn, hbm_sn, hrd_sn1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := 5900) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (BitVec.ofNat IntKind.u32.bits (sn + 1)) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega) (by decide)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  change Sem.writeVal m stBid 5900 _ _ = some m_sn at hwr_sn; rw [hwr_sn]
  have hpb_sn : m_sn.blocks pbufBid = some pblk := (hbm_sn.otherEq pbufBid hne.symm).trans hpb
  have hvi_sn : Sem.valAsInt? (.int .u32 (BitVec.ofNat IntKind.u32.bits sn)) = some (.u32, (sn : Int)) := by
    unfold Sem.valAsInt?; dsimp only [IntKind.signed]; rw [hsn_tn]; simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [CTy.unqual]; rw [hvi_sn]
  let el := CTy.typedef "uchf" (.typedef "uch" (.int .u8))
  have hsz_u8 : sizeofTy prog.tags el = 1 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m_sn (.ptr pbufBid (Int64.ofNat litBuf)) el (sn : Int) =
      some (.ptr pbufBid (Int64.ofNat (litBuf + sn))) := by
    unfold Sem.evalPtrAdd
    by_cases hz : ((sn : Int) == 0 && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]; have hsn0 : sn = 0 := by simp at hz; omega
      subst hsn0; simp
    · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte, hpb_sn, hsz_u8,
        bind, Option.bind, guard, pure, Pure.pure]
      rw [TreesBuild.int64_ofNat_toInt litBuf (by omega), show max (1 : Int) ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
      simp only [decide_eq_true (by omega : (0 : Int) ≤ (litBuf : Int) + (sn : Int)),
        decide_eq_true (by omega : (litBuf : Int) + (sn : Int) ≤ (pblk.size : Int)), Bool.and_self, ↓reduceIte]
      congr 2
  dsimp only; rw [hptrAdd]; dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ (hrhs m_sn)
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, rfl⟩
  unfold vcAssignPlaceFinish; rw [hsz_u8]
  refine ⟨⟨pblk, hpb_sn⟩, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inl hne, ?_⟩
  dsimp only [Sem.assignOpToBin?]; refine vcCast_int_pure (k2 := .u8) rfl ⟨⟨_, rfl⟩, ?_⟩
  rw [hu]
  obtain ⟨m', pblk', hwr_u, hbm_u, hpb', hbyte⟩ := writeVal_u8_byte_bl (ty := el) u rfl rfl hpb_sn hprw hpsz hlim
  rw [hwr_u]
  exact hk m' pblk'
    (((TwoBlkMut.of_blkMut1 hne hbm_sn).trans (TwoBlkMut.of_blkMut2 hne hbm_u)).mono
      (fun _ hi => hi.elim id False.elim) (fun _ hi => hi.elim False.elim id))
    ((readVal_eq_of_blocks_eq prog.tags (hbm_u.otherEq stBid hne) _ _).trans hrd_sn1) hpb' hbyte


theorem symLtreeFreq_le_bl (pblk : Block) (litBuf : Nat) : ∀ n i, symLtreeFreq pblk litBuf n i ≤ n + 1
  | 0, _ => by unfold symLtreeFreq; split <;> omega
  | n + 1, i => by unfold symLtreeFreq; dsimp only; have := symLtreeFreq_le_bl pblk litBuf n i; split <;> split <;> omega

theorem symDtreeFreq_le_bl (pblk : Block) (litBuf : Nat) : ∀ n i, symDtreeFreq pblk litBuf n i ≤ n
  | 0, _ => by unfold symDtreeFreq; omega
  | n + 1, i => by
    unfold symDtreeFreq; dsimp only; have := symDtreeFreq_le_bl pblk litBuf n i
    split
    · split <;> split <;> omega
    · omega


end Zlib.Proof
