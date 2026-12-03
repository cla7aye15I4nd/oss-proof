import Zlib.Proof.Trees.Core

/-!
# Deflate Huffman Tree Construction & Block Encoding (`Zlib.Proof.TreesBuild`)

Method 2 (`BlkMut` + `StructAt` + `BitStreamHeap` + `Math.Trees`) proofs for
`init_block`, `_tr_init`, `gen_codes`, `pqdownheap`, `gen_bitlen`, `build_tree`,
`scan_tree`, `send_tree`, `build_bl_tree`, `send_all_trees`, and `compress_block`
from `Zlib/Code/trees.c.lean`.
-/

namespace Zlib.Proof.TreesBuild

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Trees Zlib.Proof
open Zlib.Proof.Math.Trees Zlib.Proof.TreesCore

theorem _root_.VCGen.BlockMetaEq.sizeEq {b1 b2 : Block} (h : BlockMetaEq b1 b2) :
    b2.size = b1.size := h.1

theorem _root_.VCGen.BlockMetaEq.permEq {b1 b2 : Block} (h : BlockMetaEq b1 b2) :
    b1.perm = b2.perm := h.2.2.1.symm

theorem _root_.VCGen.BlockMetaEq.kindEq {b1 b2 : Block} (h : BlockMetaEq b1 b2) :
    b2.kind = b1.kind := h.2.2.2.1

theorem _root_.VCGen.BlockMetaEq.baseAddrEq {b1 b2 : Block} (h : BlockMetaEq b1 b2) :
    b2.baseAddr = b1.baseAddr := h.2.2.2.2

/-! ## 1. Single-Block Mutation Framing (`BlkMut`) & Scalar Write Lemmas -/

/-- Memory `m'` differs from `m` only by bytes satisfying `modByte` inside block `bid`
(plus possibly advancing `nextBlock` across freed temporary stack allocations). -/
structure BlkMut (m m' : Mem) (bid : BlockId) (modByte : Nat → Prop) : Prop where
  nextLe : m.nextBlock ≤ m'.nextBlock
  otherEq : ∀ b, b ≠ bid → m'.blocks b = m.blocks b
  blkRel : ∀ s0, m.blocks bid = some s0 →
    ∃ s1, m'.blocks bid = some s1 ∧ BlockMetaEq s0 s1 ∧
      ∀ i, ¬ modByte i → s1.bytes i = s0.bytes i

theorem BlkMut.refl (m : Mem) (bid : BlockId) : BlkMut m m bid (fun _ => False) where
  nextLe := Nat.le_refl _
  otherEq := fun _ _ => rfl
  blkRel := fun s0 hs0 => ⟨s0, hs0, BlockMetaEq.refl s0, fun _ _ => rfl⟩

theorem BlkMut.mono {m m' : Mem} {bid : BlockId} {P Q : Nat → Prop}
    (h : BlkMut m m' bid P) (himp : ∀ i, P i → Q i) : BlkMut m m' bid Q where
  nextLe := h.nextLe
  otherEq := h.otherEq
  blkRel := fun s0 hs0 => by
    obtain ⟨s1, hs1, hmeta, hbytes⟩ := h.blkRel s0 hs0
    exact ⟨s1, hs1, hmeta, fun i hnq => hbytes i (fun hp => hnq (himp i hp))⟩

theorem BlkMut.trans {m1 m2 m3 : Mem} {bid : BlockId} {P Q : Nat → Prop}
    (h12 : BlkMut m1 m2 bid P) (h23 : BlkMut m2 m3 bid Q) :
    BlkMut m1 m3 bid (fun i => P i ∨ Q i) where
  nextLe := Nat.le_trans h12.nextLe h23.nextLe
  otherEq := fun b hne => (h23.otherEq b hne).trans (h12.otherEq b hne)
  blkRel := fun s0 hs0 => by
    obtain ⟨s1, hs1, hm12, hb12⟩ := h12.blkRel s0 hs0
    obtain ⟨s2, hs2, hm23, hb23⟩ := h23.blkRel s1 hs1
    exact ⟨s2, hs2, BlockMetaEq.trans hm12 hm23, fun i hnpq =>
      (hb23 i (fun hq => hnpq (Or.inr hq))).trans (hb12 i (fun hp => hnpq (Or.inl hp)))⟩

theorem BlkMut.of_memMutRange {m m' : Mem} {bid : BlockId} {lo hi : Nat}
    (h : MemMutRange m m' bid lo hi) : BlkMut m m' bid (fun i => lo ≤ i ∧ i < hi) where
  nextLe := h.1
  otherEq := h.2.1
  blkRel := fun s0 hs0 => by
    obtain ⟨s1, hs1, hmeta, hbytes⟩ := h.2.2 s0 hs0
    exact ⟨s1, hs1, hmeta, fun i hnot => hbytes i (by omega)⟩

theorem BlkMut.to_localEffect {m m' : Mem} {os : OSState} {bid : BlockId} {P : Nat → Prop}
    {s0 : Block} (hs0 : m.blocks bid = some s0) (h : BlkMut m m' bid P) :
    LocalEffect m m' os os [] (fun b => b = bid) (fun _ => False) (fun _ => False) := by
  refine ⟨h.nextLe, rfl, ?_, ?_, fun _ hc => False.elim hc, ?_⟩
  · intro b _ _ hne _
    exact h.otherEq b hne
  · intro b blk hb htouch _
    have hbb : b = bid := by
      rcases htouch with ht | hEq
      · exact False.elim (touchesBlock_nil b ht)
      · exact hEq
    subst hbb
    obtain ⟨s1, hs1, hmeta, _⟩ := h.blkRel blk hb
    exact ⟨s1, hs1, hmeta, fun hne => False.elim (hne rfl)⟩
  · intro b blk hnone hsome
    by_cases hbb : b = bid
    · subst hbb; rw [hs0] at hnone; cases hnone
    · rw [h.otherEq b hbb, hnone] at hsome; cases hsome

theorem BlkMut.to_framePreserved {m m' : Mem} {bid : BlockId} {P : Nat → Prop}
    (h : BlkMut m m' bid P) : FramePreserved m m' (fun b => b = bid) :=
  ⟨fun b _ hne => h.otherEq b hne,
   fun b _ hnone hsome hne => by rw [h.otherEq b hne, hnone] at hsome; cases hsome⟩

theorem BlkMut.to_stackPostPreserved {m m' : Mem} {bid : BlockId} {P : Nat → Prop}
    {s0 : Block} (hs0 : m.blocks bid = some s0) (hk : s0.kind = .heap) (h : BlkMut m m' bid P) :
    StackPostPreserved m m' (fun _ => False) := by
  refine ⟨h.nextLe, fun b blk hb hst => ?_⟩
  have hne : b ≠ bid := fun heq => by
    subst heq; rw [hs0, Option.some.injEq] at hb; subst hb; rw [hk] at hst; cases hst
  exact ⟨fun _ => (h.otherEq b hne).trans hb, blk, (h.otherEq b hne).trans hb, hst⟩

theorem BlkMut.to_noHeapLeak {m m' : Mem} {bid : BlockId} {P : Nat → Prop}
    {s0 : Block} (hs0 : m.blocks bid = some s0) (h : BlkMut m m' bid P) :
    NoHeapLeak m m' (fun _ => False) := by
  intro b blk hsome _
  by_cases hbb : b = bid
  · subst hbb; exact Or.inl (by simp [hs0])
  · rw [h.otherEq b hbb] at hsome; exact Or.inl (by simp [hsome])

theorem BlkMut.libGlobalsOk {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {bid : BlockId} {P : Nat → Prop} {s0 : Block}
    (hs0 : m.blocks bid = some s0) (hk : s0.kind = .heap)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (h : BlkMut m m' bid P) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  refine LocalEffect.to_libGlobalsOk hlib (h.to_localEffect (os := os) hs0)
    (fun x hm0x hne => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => False.elim hf⟩)
  intro heq; subst x
  rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
  have hro0 := hlib.2.1.1 bid blk0 hblk0 hne
  have hinit := (hlib.2.2.roGlobals bid hm0x hne).trans hblk0
  rw [hs0, Option.some.injEq] at hinit; subst hinit
  rw [hk] at hro0; cases hro0.2

theorem BlkMut.readVal_unchanged {tags : TypeEnv} {m m' : Mem} {bid : BlockId} {P : Nat → Prop}
    {s0 : Block} {off : Int64} {ty : CTy}
    (hs0 : m.blocks bid = some s0) (h : BlkMut m m' bid P)
    (hdisj : ∀ j < sizeofTy tags ty, ¬ P (off.toInt.toNat + j)) :
    Sem.readVal tags m' bid off ty = Sem.readVal tags m bid off ty := by
  obtain ⟨s1, hs1, hmeta, hbytes⟩ := h.blkRel s0 hs0
  exact readVal_eq_of_bytes_agree hs0 hs1 hmeta.1 hmeta.2.2.2.2 (fun j hj => hbytes _ (hdisj j hj))

theorem BlkMut.readField?_unchanged {tags : TypeEnv} {m m' : Mem} {stBid : BlockId} {P : Nat → Prop}
    {s0 : Block} {fld : String}
    (hok : StructLayoutOK tags internalStateSchema)
    (hcomp : StructSchemaComplete tags internalStateSchema)
    (hs0 : m.blocks stBid = some s0) (h : BlkMut m m' stBid P)
    (hdisj : ∀ fd ∈ internalStateSchema.fields, fd.name = fld →
      ∀ j < fd.sz, ¬ P (fd.off + j)) :
    readField? tags m' (.ptr stBid 0) "internal_state" fld =
      readField? tags m (.ptr stBid 0) "internal_state" fld := by
  unfold readField?
  cases hfl : fieldLayout? tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    rcases p with ⟨foff, fty⟩
    obtain ⟨fd, hfd_mem, hname, rfl, rfl⟩ := hcomp fld foff fty hfl
    have hsz : sizeofTy tags fd.ty = fd.sz := (hok.fieldSizesAligns fd hfd_mem).1
    have hoff_nat : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt.toNat = fd.off := by
      have h0 : (0 : Int64).toInt = 0 := rfl
      rw [h0, Int.zero_add]
      have hlt63 : (fd.off : Int) < 2 ^ 63 := by
        have : ∀ f ∈ internalStateSchema.fields, f.off < 5968 := by decide
        have := this fd hfd_mem; omega
      rw [int64_ofInt_toInt (by omega) hlt63]; exact Int.toNat_natCast fd.off
    dsimp only [bind, Option.bind]
    refine h.readVal_unchanged hs0 (fun j hj => ?_)
    rw [hoff_nat]
    exact hdisj fd hfd_mem hname j (hsz ▸ hj)

theorem BlkMut.of_mem_ext {m0 m1 m1' m2' : Mem} {bid : BlockId} {P : Nat → Prop}
    (h1 : BlkMut m0 m1' bid P)
    (hnext : m1.nextBlock ≤ m2'.nextBlock)
    (hagree_in : m1.blocks bid = m0.blocks bid)
    (hagree_out : m2'.blocks bid = m1'.blocks bid)
    (hother : ∀ b, b ≠ bid → m2'.blocks b = m1.blocks b) :
    BlkMut m1 m2' bid P where
  nextLe := hnext
  otherEq := hother
  blkRel := fun s0 hs0 => by
    obtain ⟨s1, hs1, hmeta, hbytes⟩ := h1.blkRel s0 (hagree_in ▸ hs0)
    exact ⟨s1, hagree_out.trans hs1, hmeta, hbytes⟩

theorem BlkMut.dropBlks_step {m_clean m m_after : Mem} {bid : BlockId} {P : Nat → Prop}
    {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hnot : bid ∉ bs)
    (hbm : BlkMut m m_after bid P) :
    BlkMut m_clean (dropBlks m_after bs) bid P where
  nextLe := by
    rw [dropBlks_nextBlock]
    exact Nat.le_trans hslot.next_le hbm.nextLe
  otherEq := fun b hne => by
    by_cases hmem : b ∈ bs
    · rw [dropBlks_blocks_mem _ _ hmem, hslot.abs_clean b hmem]
    · rw [dropBlks_blocks_not_mem _ _ hmem, hbm.otherEq b hne, hslot.agree b hmem]
  blkRel := fun s0 hs0 => by
    have hm : m.blocks bid = some s0 := (hslot.agree bid hnot).trans hs0
    obtain ⟨s1, hs1, hmeta, hbytes⟩ := hbm.blkRel s0 hm
    exact ⟨s1, (dropBlks_blocks_not_mem _ _ hnot).trans hs1, hmeta, hbytes⟩

/-! ### Alignment and Scalar Write-to-`BlkMut` Bridges -/

theorem int64_ofInt_natCast_b (n : Nat) : Int64.ofInt (n : Int) = Int64.ofNat n := rfl

theorem int64_ofNat_toInt (n : Nat) (hlt : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofInt (n : Int)).toInt = (n : Int)
  exact int64_ofInt_toInt (by omega) (by omega)

theorem BlkMut.readVal_nat_unchanged {tags : TypeEnv} {m m' : Mem} {bid : BlockId} {P : Nat → Prop}
    {s0 : Block} {off : Nat} {ty : CTy}
    (h : BlkMut m m' bid P) (hs0 : m.blocks bid = some s0) (hlt : off < 2 ^ 63)
    (hdisj : ∀ j < sizeofTy tags ty, ¬ P (off + j)) :
    Sem.readVal tags m' bid (Int64.ofNat off) ty = Sem.readVal tags m bid (Int64.ofNat off) ty := by
  refine h.readVal_unchanged hs0 (fun j hj => ?_)
  rw [int64_ofNat_toInt off hlt, Int.toNat_natCast]
  exact hdisj j hj

theorem isAligned_of_dvd {blk : Block} {off al : Nat}
    (halPos : 0 < al) (hba : blk.baseAddr.toNat % al = 0) (hoff_al : off % al = 0)
    (hoff_lt : off < 2 ^ 63) :
    Mem.isAligned blk (Int64.ofNat off) al = true := by
  have hti : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt off hoff_lt
  unfold Mem.isAligned
  rw [hti, Int.toNat_natCast]
  have h1 : (0 : Int) ≤ (off : Int) := by omega
  have h2 : (blk.baseAddr.toNat + off) % al = 0 := by
    rw [Nat.add_mod, hba, hoff_al, Nat.add_zero, Nat.zero_mod]
  simp [h1, halPos, h2]

theorem baseAddr_mod8_of_typedCell_internalState {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {stBid : BlockId} {blk : Block}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hb : m.blocks stBid = some blk)
    (htc : TypedCell prog.tags m (.ptr stBid 0) (.structTy "internal_state")) :
    blk.baseAddr.toNat % 8 = 0 := by
  rcases htc with ⟨b', off', blk', hptr, hb', _, _, hal⟩
  injection hptr with hbeq hoeq; subst hbeq; subst hoeq
  rw [hb, Option.some.injEq] at hb'; subst blk'
  have hal8 : alignofTy prog.tags (.structTy "internal_state") = 8 := by
    rw [h.prog_tags_eq]; exact alignofTy_internal_state
  rw [hal8] at hal
  unfold Mem.isAligned at hal
  simp only [show (0 : Int64).toInt = 0 from rfl, Int.toNat_zero, Nat.add_zero,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
  exact hal.2

theorem writeVal_int_blkMut {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Nat} {ty : CTy} {k : IntKind} (bv : BitVec k.bits)
    (hnc : ty.isConst = false) (hk : ty.unqual = .int k)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % k.align = 0) (hoff_al : off % k.align = 0)
    (hoff_sz : off + k.bytes ≤ blk.size) (hoff_lt : off < 2 ^ 63) :
    ∃ m', Sem.writeVal m b (Int64.ofNat off) ty (.int k bv) = some m' ∧
      BlkMut m m' b (fun i => off ≤ i ∧ i < off + k.bytes) ∧
      Sem.readVal tags m' b (Int64.ofNat off) (.int k) = some (.int k bv) := by
  have hti : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt off hoff_lt
  have hal_pos : 0 < k.align := by cases k <;> decide
  have hal : Mem.isAligned blk (Int64.ofNat off) k.align = true :=
    isAligned_of_dvd hal_pos hba hoff_al hoff_lt
  have hin : Mem.inBounds blk (Int64.ofNat off) k.bytes = true := by
    unfold Mem.inBounds; rw [hti, Int.toNat_natCast]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hvi : Sem.valAsInt? (.int k bv) = some (k, if k.signed then bv.toInt else (bv.toNat : Int)) := rfl
  obtain ⟨m', hwr⟩ := writeVal_int_some hnc hk hb hrw hal hin hvi
  have hwb : m.writeBytes b (Int64.ofNat off) (Mem.encodeInt k bv) = some m' := by
    unfold Sem.writeVal at hwr
    simp only [hnc, Bool.not_false, guard_true, hb, hk, CTy.unqual, CTy.intKind?, hal, hvi,
      bind, Option.bind] at hwr
    have heq : BitVec.ofInt k.bits (if k.signed then bv.toInt else (bv.toNat : Int)) = bv := by
      cases k.signed <;> simp
    simpa [heq] using hwr
  have hlen : (Mem.encodeInt k bv).length = k.bytes := encodeInt_length k bv
  have hbm : BlkMut m m' b (fun i => off ≤ i ∧ i < off + k.bytes) := by
    refine ⟨Nat.le_of_eq (writeBytes_nextBlock hwb).symm, fun x hne => writeBytes_blocks_ne hwb hne, fun s0 hs0 => ?_⟩
    rw [hb, Option.some.injEq] at hs0; subst s0
    refine ⟨_, writeBytes_blocks_eq hb hwb, BlockMetaEq.refl blk, fun i hnot => ?_⟩
    dsimp only
    rw [hti, Int.toNat_natCast, hlen, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hrd : Sem.readVal tags m' b (Int64.ofNat off) (.int k) = some (.int k bv) := by
    have hwr0 : Sem.writeVal m b (Int64.ofNat off) (.int k) (.int k bv) = some m' := by
      unfold Sem.writeVal
      simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?, hal, hvi,
        bind, Option.bind]
      have heq : BitVec.ofInt k.bits (if k.signed then bv.toInt else (bv.toNat : Int)) = bv := by
        cases k.signed <;> simp
      simpa [heq] using hwb
    exact readVal_writeVal_same_int tags hb hwr0
  exact ⟨m', hwr, hbm, hrd⟩

theorem writeVal_ptr_blkMut {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Nat} {ty el : CTy} (v : Val)
    (hnc : ty.isConst = false) (hptr : ty.unqual = .ptr el)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % 8 = 0) (hoff_al : off % 8 = 0)
    (hoff_sz : off + 8 ≤ blk.size) (hoff_lt : off < 2 ^ 63)
    (hv : v = .null ∨ ∃ pb poff, v = .ptr pb poff) :
    ∃ m', Sem.writeVal m b (Int64.ofNat off) ty v = some m' ∧
      BlkMut m m' b (fun i => off ≤ i ∧ i < off + 8) ∧
      ∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
        Sem.readVal tags m' b (Int64.ofNat off) tyr = some v := by
  have hti : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt off hoff_lt
  have hal : Mem.isAligned blk (Int64.ofNat off) 8 = true :=
    isAligned_of_dvd (by decide) hba hoff_al hoff_lt
  have hin : Mem.inBounds blk (Int64.ofNat off) 8 = true := by
    unfold Mem.inBounds; rw [hti, Int.toNat_natCast]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  obtain ⟨m', hwr⟩ := writeVal_ptr_some hnc hptr hb hrw hal hin hv
  rcases hv with rfl | ⟨pb, poff, rfl⟩
  · have hwb : m.writeBytes b (Int64.ofNat off) Mem.encodeNull = some m' := by
      unfold Sem.writeVal at hwr
      simp only [hnc, Bool.not_false, guard_true, hb, hptr, hal, bind, Option.bind] at hwr
      exact hwr
    have hbm : BlkMut m m' b (fun i => off ≤ i ∧ i < off + 8) := by
      refine ⟨Nat.le_of_eq (writeBytes_nextBlock hwb).symm, fun x hne => writeBytes_blocks_ne hwb hne, fun s0 hs0 => ?_⟩
      rw [hb, Option.some.injEq] at hs0; subst s0
      refine ⟨_, writeBytes_blocks_eq hb hwb, BlockMetaEq.refl blk, fun i hnot => ?_⟩
      dsimp only
      rw [hti, Int.toNat_natCast, encodeNull_length, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨m', hwr, hbm, fun tyr elr hrptr => ?_⟩
    have hrd := readBytes_writeBytes_same hb hwb
    have hblk' := writeBytes_blocks_eq hb hwb
    have hal' : Mem.isAligned { blk with bytes := (fun i =>
        if (Int64.ofNat off).toInt.toNat ≤ i ∧ i < (Int64.ofNat off).toInt.toNat + Mem.encodeNull.length then
          Mem.encodeNull[i - (Int64.ofNat off).toInt.toNat]?.getD .undef
        else blk.bytes i) } (Int64.ofNat off) 8 = true := by
      simpa [Mem.isAligned] using hal
    unfold Sem.readVal
    simp only [hrptr, hblk', hal', guard_true, bind, Option.bind]
    rw [← encodeNull_length, hrd]
    dsimp [pure]; rw [decodePtr_encodeNull]
  · have hwb : m.writeBytes b (Int64.ofNat off) (Mem.encodePtr pb poff) = some m' := by
      unfold Sem.writeVal at hwr
      simp only [hnc, Bool.not_false, guard_true, hb, hptr, hal, bind, Option.bind] at hwr
      exact hwr
    have hbm : BlkMut m m' b (fun i => off ≤ i ∧ i < off + 8) := by
      refine ⟨Nat.le_of_eq (writeBytes_nextBlock hwb).symm, fun x hne => writeBytes_blocks_ne hwb hne, fun s0 hs0 => ?_⟩
      rw [hb, Option.some.injEq] at hs0; subst s0
      refine ⟨_, writeBytes_blocks_eq hb hwb, BlockMetaEq.refl blk, fun i hnot => ?_⟩
      dsimp only
      rw [hti, Int.toNat_natCast, encodePtr_length, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨m', hwr, hbm, fun tyr elr hrptr => ?_⟩
    have hrd := readBytes_writeBytes_same hb hwb
    have hblk' := writeBytes_blocks_eq hb hwb
    have hal' : Mem.isAligned { blk with bytes := (fun i =>
        if (Int64.ofNat off).toInt.toNat ≤ i ∧ i < (Int64.ofNat off).toInt.toNat + (Mem.encodePtr pb poff).length then
          (Mem.encodePtr pb poff)[i - (Int64.ofNat off).toInt.toNat]?.getD .undef
        else blk.bytes i) } (Int64.ofNat off) 8 = true := by
      simpa [Mem.isAligned] using hal
    unfold Sem.readVal
    simp only [hrptr, hblk', hal', guard_true, bind, Option.bind]
    rw [← encodePtr_length pb poff, hrd]
    dsimp [pure]; rw [decodePtr_encodePtr]

private theorem cty_unqual_idem_b : ∀ ty : CTy, ty.unqual.unqual = ty.unqual
  | .const_ t => cty_unqual_idem_b t
  | .typedef _ t => cty_unqual_idem_b t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem fieldLayout_ctData_fc_b (tags : TypeEnv)
    (htags : tags = (progOfTUs Zlib.allFiles).tags) {ty : CTy} (hu : ty.unqual = .structTy "ct_data_s") :
    fieldLayout? tags ty "fc" = some (0, ctDataFcUnionTy) ∧
    fieldLayout? tags ctDataFcUnionTy "code" = some (0, .typedef "ush" (.int .u16)) ∧
    fieldLayout? tags ctDataFcUnionTy "freq" = some (0, .typedef "ush" (.int .u16)) := by
  subst htags
  refine ⟨?_, rfl, rfl⟩
  have hfl : fieldLayout? (progOfTUs Zlib.allFiles).tags ty "fc" =
      fieldLayout? (progOfTUs Zlib.allFiles).tags ty.unqual "fc" := by
    unfold fieldLayout?; rw [cty_unqual_idem_b]
  rw [hfl, hu]; exact fieldLayout_ct_data_s_fc

private theorem fieldLayout_ctData_dl_b (tags : TypeEnv)
    (htags : tags = (progOfTUs Zlib.allFiles).tags) {ty : CTy} (hu : ty.unqual = .structTy "ct_data_s") :
    fieldLayout? tags ty "dl" = some (2, ctDataDlUnionTy) ∧
    fieldLayout? tags ctDataDlUnionTy "len" = some (0, .typedef "ush" (.int .u16)) ∧
    fieldLayout? tags ctDataDlUnionTy "dad" = some (0, .typedef "ush" (.int .u16)) := by
  subst htags
  refine ⟨?_, rfl, rfl⟩
  have hfl : fieldLayout? (progOfTUs Zlib.allFiles).tags ty "dl" =
      fieldLayout? (progOfTUs Zlib.allFiles).tags ty.unqual "dl" := by
    unfold fieldLayout?; rw [cty_unqual_idem_b]
  rw [hfl, hu]; exact fieldLayout_ct_data_s_dl

/-! ## 2. Generic VCGen Combinators for Embedded Arrays, `ct_data`, & `internal_state` -/

/-- Evaluate `sVar->fld` when `fld` is an embedded fixed-size array field of `internal_state`
(`dyn_ltree`, `dyn_dtree`, `bl_tree`, `bl_count`, `heap`, `depth`). -/
theorem vcExprR_arrow_array
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar fld : String} {stBid : BlockId} {sblk : Block}
    {fd : FieldDesc} {el : CTy} {n : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk)
    (hfd : internalStateSchema.field? fld = some fd)
    (harr : fd.ty = .array el (some n))
    (_hsz_lt : fd.off < 2 ^ 63)
    (hk : K (.ptr stBid (Int64.ofNat fd.off)) (.ptr el) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.arrow (.var sVar) fld) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl, harr]
  dsimp only [vcReadHeapPlace, CTy.unqual, CTy.decay]
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  rw [hoff_eq]
  exact hk

/-- Recover a fixed tree member's extent from the `deflate_state` register and layout. -/
theorem internalState_containsIndex
    {prog : Prog} {baseEnv : Env} {s : SymState} {stBid : BlockId} {x fld : String}
    {fd : FieldDesc} {el : CTy} {n idx : Nat}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hreg : s.regs.lookup x = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hfd : internalStateSchema.field? fld = some fd)
    (harr : fd.ty = .array el (some n)) (hi : idx < n) :
    (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos (.arrow (.var x) fld)).containsIndex idx := by
  have hok : StructLayoutOK prog.tags internalStateSchema := htags ▸ internalStateLayoutOK
  exact hok.containsIndex_reg_arrow hreg rfl rfl hfd harr hi

/-- Discharge a tree lookup from the register type, field declaration and loop index invariant. -/
macro "trees_subscript" : tactic => `(tactic|
  first
  | assumption
  | exact True.intro
  | apply internalState_containsIndex
    · solve_by_elim [InitLibzAllProps.prog_tags_eq, InitLibzProps.prog_tags_eq]
    · first | assumption | rfl | simp [RegEnv.lookup]
    · first | assumption | exact fd_bl_tree | exact fd_dyn_ltree | exact fd_dyn_dtree | exact fd_heap |
        exact fd_depth | exact fd_bl_count
    · first | assumption | rfl
    · first | decide | omega)

/-- Evaluate `baseExpr[idxExpr]` as an L-value at `(b, Int64.ofNat (baseOff + elemSz * idx), el)`. -/
theorem vcExprL_arr_elem
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr : CExpr}
    {b : BlockId} {baseOff elemSz idx : Nat} {el : CTy} {blk : Block}
    {K : BlockId → Int64 → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hsz : sizeofTy prog.tags el = elemSz) (hszPos : 1 ≤ elemSz)
    (hb : s.mem.blocks b = some blk)
    (hbounds : baseOff + elemSz * idx ≤ blk.size)
    (hlim : baseOff + elemSz * idx < 2 ^ 63)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hk : K b (Int64.ofNat (baseOff + elemSz * idx)) el s [] [])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprL prog cfg contracts baseEnv s [] [] (.index baseExpr idxExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb
  rw [vcExprL_index_mk]
  refine vcExprR_mono ?_ hbase
  rintro p pty s1 mv1 mh1 ⟨rfl, hpty, rfl, rfl, rfl⟩
  refine vcExprR_mono ?_ hidx
  rintro iv _ s2 mv2 mh2 ⟨rfl, rfl, rfl, ik, ibv, rfl, hidx_eq⟩
  rw [hpty]
  have hvalAs : Sem.valAsInt? (.int ik ibv) = some (ik, (idx : Int)) := by
    unfold Sem.valAsInt?; dsimp only; rw [hidx_eq]
  rw [hvalAs]
  have hbase_i : (Int64.ofNat baseOff).toInt = (baseOff : Int) := int64_ofNat_toInt baseOff (by omega)
  have hmul_eq : (idx : Int) * (elemSz : Int) = ((elemSz * idx : Nat) : Int) := by
    rw [Nat.mul_comm]; push_cast; rfl
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofNat baseOff)) el (idx : Int) =
      some (.ptr b (Int64.ofNat (baseOff + elemSz * idx))) := by
    unfold Sem.evalPtrAdd
    by_cases hz : ((idx : Int) == 0 && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]
      have hi0 : idx = 0 := by simp at hz; omega
      subst hi0; simp
    · have hzf : ((idx : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, hb, hsz, bind, Option.bind, guard, pure, Pure.pure]
      rw [hbase_i, show max (1 : Int) (elemSz : Int) = (elemSz : Int) by omega]
      have h1 : (0 : Int) ≤ (baseOff : Int) + (idx : Int) * (elemSz : Int) := by omega
      have h2 : (baseOff : Int) + (idx : Int) * (elemSz : Int) ≤ (blk.size : Int) := by omega
      simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte]
      congr 2
      have hsum : (baseOff : Int) + (idx : Int) * (elemSz : Int) = ((baseOff + elemSz * idx : Nat) : Int) := by omega
      rw [hsum]; exact int64_ofInt_natCast_b (baseOff + elemSz * idx)
  dsimp only
  rw [Sem.evalSubscript_of_containsIndex hbound, hptrAdd]
  exact hk

/-- Evaluate `baseExpr[idxExpr]` as an R-value on an integer array. -/
theorem vcExprR_arr_elem
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr : CExpr}
    {b : BlockId} {baseOff elemSz idx : Nat} {el : CTy} {k : IntKind} {bv : BitVec k.bits} {blk : Block}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hel : el.unqual = .int k) (hsz : sizeofTy prog.tags el = elemSz) (hszPos : 1 ≤ elemSz)
    (hb : s.mem.blocks b = some blk)
    (hbounds : baseOff + elemSz * idx ≤ blk.size)
    (hlim : baseOff + elemSz * idx < 2 ^ 63)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrd : Sem.readVal prog.tags s.mem b (Int64.ofNat (baseOff + elemSz * idx)) (.int k) = some (.int k bv))
    (hk : K (.int k bv) el.decay s [] [])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprR prog cfg contracts baseEnv s [] [] (.index baseExpr idxExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb hrd
  rw [vcExprR_index_mk]
  refine vcExprR_mono ?_ hbase
  rintro p pty s1 mv1 mh1 ⟨rfl, hpty, rfl, rfl, rfl⟩
  refine vcExprR_mono ?_ hidx
  rintro iv _ s2 mv2 mh2 ⟨rfl, rfl, rfl, ik, ibv, rfl, hidx_eq⟩
  rw [hpty]
  have hvalAs : Sem.valAsInt? (.int ik ibv) = some (ik, (idx : Int)) := by
    unfold Sem.valAsInt?; dsimp only; rw [hidx_eq]
  rw [hvalAs]
  have hbase_i : (Int64.ofNat baseOff).toInt = (baseOff : Int) := int64_ofNat_toInt baseOff (by omega)
  have hmul_eq : (idx : Int) * (elemSz : Int) = ((elemSz * idx : Nat) : Int) := by
    rw [Nat.mul_comm]; push_cast; rfl
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofNat baseOff)) el (idx : Int) =
      some (.ptr b (Int64.ofNat (baseOff + elemSz * idx))) := by
    unfold Sem.evalPtrAdd
    by_cases hz : ((idx : Int) == 0 && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]
      have hi0 : idx = 0 := by simp at hz; omega
      subst hi0; simp
    · have hzf : ((idx : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, hb, hsz, bind, Option.bind, guard, pure, Pure.pure]
      rw [hbase_i, show max (1 : Int) (elemSz : Int) = (elemSz : Int) by omega]
      have h1 : (0 : Int) ≤ (baseOff : Int) + (idx : Int) * (elemSz : Int) := by omega
      have h2 : (baseOff : Int) + (idx : Int) * (elemSz : Int) ≤ (blk.size : Int) := by omega
      simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte]
      congr 2
      have hsum : (baseOff : Int) + (idx : Int) * (elemSz : Int) = ((baseOff + elemSz * idx : Nat) : Int) := by omega
      rw [hsum]; exact int64_ofInt_natCast_b (baseOff + elemSz * idx)
  dsimp only
  rw [Sem.evalSubscript_of_containsIndex hbound, hptrAdd]
  unfold vcReadHeapPlace
  rw [hel]; dsimp only
  have hna : isNonAggRvalTy el = true := by unfold isNonAggRvalTy; dsimp only; rw [hel]
  refine ⟨hna, ⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd_el : Sem.readVal prog.tags m b (Int64.ofNat (baseOff + elemSz * idx)) el = some (.int k bv) := by
    unfold Sem.readVal at hrd ⊢
    rw [hel]; exact hrd
  rw [hrd_el]
  exact hk

/-- Evaluate `baseExpr[idxExpr].fld1.fld2` as an L-value on a `ct_data` array
(`fc.freq`, `fc.code`, `dl.dad`, `dl.len`). -/
theorem vcExprL_ctData_field
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr : CExpr} {fld1 fld2 : String}
    {b : BlockId} {baseOff idx foff : Nat} {el : CTy} {blk : Block}
    {K : BlockId → Int64 → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hel : el.unqual = .structTy "ct_data_s")
    (hsz_el : sizeofTy prog.tags el = 4)
    (hb : s.mem.blocks b = some blk)
    (hbounds : baseOff + 4 * idx ≤ blk.size)
    (hlim : baseOff + 4 * idx + foff < 2 ^ 63)
    (hfld : (fld1 = "fc" ∧ (fld2 = "code" ∨ fld2 = "freq") ∧ foff = 0) ∨
            (fld1 = "dl" ∧ (fld2 = "len" ∨ fld2 = "dad") ∧ foff = 2))
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hk : K b (Int64.ofNat (baseOff + 4 * idx + foff)) (.typedef "ush" (.int .u16)) s [] [])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprL prog cfg contracts baseEnv s [] [] (.member (.member (.index baseExpr idxExpr) fld1) fld2) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprL_member_mk, vcExprL_member_mk]
  refine vcExprL_arr_elem hsz_el (by decide) hb hbounds (by omega) hbase hidx ?_
  have hoff_step : Int64.ofInt ((Int64.ofInt ((Int64.ofNat (baseOff + 4 * idx)).toInt + (foff : Nat))).toInt + (0 : Nat)) =
      Int64.ofNat (baseOff + 4 * idx + foff) := by
    have h1 := int64_ofNat_toInt (baseOff + 4 * idx) (by omega)
    have h2 : (Int64.ofInt (((baseOff + 4 * idx : Nat) : Int) + (foff : Nat))).toInt =
        ((baseOff + 4 * idx + foff : Nat) : Int) := by
      have heq : ((baseOff + 4 * idx : Nat) : Int) + (foff : Nat) = ((baseOff + 4 * idx + foff : Nat) : Int) := by omega
      rw [heq, int64_ofInt_natCast_b]; exact int64_ofNat_toInt (baseOff + 4 * idx + foff) hlim
    rw [h1, h2, show (((baseOff + 4 * idx + foff : Nat) : Int) + (0 : Nat)) = ((baseOff + 4 * idx + foff : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b (baseOff + 4 * idx + foff)
  rcases hfld with ⟨rfl, h2, rfl⟩ | ⟨rfl, h2, rfl⟩
  · obtain ⟨hfc, hcode, hfreq⟩ := fieldLayout_ctData_fc_b prog.tags htags hel
    rw [hfc]; dsimp only
    rcases h2 with rfl | rfl
    · rw [hcode]; dsimp only; rw [hoff_step]; exact hk
    · rw [hfreq]; dsimp only; rw [hoff_step]; exact hk
  · obtain ⟨hdl, hlen, hdad⟩ := fieldLayout_ctData_dl_b prog.tags htags hel
    rw [hdl]; dsimp only
    rcases h2 with rfl | rfl
    · rw [hlen]; dsimp only; rw [hoff_step]; exact hk
    · rw [hdad]; dsimp only; rw [hoff_step]; exact hk

/-- Bridge `Sem.castVal` to `vcCast` (works whether `vcPureCast?` fires or falls back). -/
theorem vcCast_of_castVal {m : Mem} {target : CTy} {v cv : Val} {K : Val → CTy → Prop}
    (h : Sem.castVal m target v = some cv) (hk : K cv target) : vcCast m target v K := by
  unfold vcCast
  cases hp : vcPureCast? target v with
  | none => rw [h]; exact hk
  | some rv =>
    have heq := (vcPureCast?_sound m hp).symm.trans h
    injection heq with hrv; subst hrv; exact hk

theorem vcCast_int_self (m : Mem) (ik : IntKind) (bv : BitVec ik.bits) (K : Val → CTy → Prop) :
    vcCast m (.int ik) (.int ik bv) K = K (.int ik bv) (.int ik) :=
  propext ⟨fun hc => by
    unfold vcCast at hc
    cases hp : vcPureCast? (.int ik) (.int ik bv) with
    | none => rw [hp, castVal_int_self] at hc; exact hc
    | some cv =>
      rw [hp] at hc
      have heq := (vcPureCast?_sound m hp).symm.trans (castVal_int_self m ik bv)
      injection heq with hcv; subst hcv; exact hc,
    fun hk => vcCast_of_castVal (castVal_int_self m ik bv) hk⟩

/-- Evaluate `baseExpr[idxExpr].fld1.fld2` as an R-value on a `ct_data` array (`u16`). -/
theorem vcExprR_ctData_read
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr : CExpr} {fld1 fld2 : String}
    {b : BlockId} {baseOff idx foff : Nat} {el : CTy} {blk : Block} {v : BV16}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hel : el.unqual = .structTy "ct_data_s")
    (hsz_el : sizeofTy prog.tags el = 4)
    (hb : s.mem.blocks b = some blk)
    (hbounds : baseOff + 4 * idx ≤ blk.size)
    (hlim : baseOff + 4 * idx + foff < 2 ^ 63)
    (hfld : (fld1 = "fc" ∧ (fld2 = "code" ∨ fld2 = "freq") ∧ foff = 0) ∨
            (fld1 = "dl" ∧ (fld2 = "len" ∨ fld2 = "dad") ∧ foff = 2))
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrd : Sem.readVal prog.tags s.mem b (Int64.ofNat (baseOff + 4 * idx + foff)) (.int .u16) = some (.int .u16 v))
    (hk : K (.int .u16 v) (.int .u16) s [] [])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprR prog cfg contracts baseEnv s [] [] (.member (.member (.index baseExpr idxExpr) fld1) fld2) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb hrd
  rw [vcExprR_member_mk, vcExprL_member_mk]
  refine vcExprL_arr_elem hsz_el (by decide) hb hbounds (by omega) hbase hidx ?_
  have hoff_step : Int64.ofInt ((Int64.ofInt ((Int64.ofNat (baseOff + 4 * idx)).toInt + (foff : Nat))).toInt + (0 : Nat)) =
      Int64.ofNat (baseOff + 4 * idx + foff) := by
    have h1 := int64_ofNat_toInt (baseOff + 4 * idx) (by omega)
    have h2 : (Int64.ofInt (((baseOff + 4 * idx : Nat) : Int) + (foff : Nat))).toInt =
        ((baseOff + 4 * idx + foff : Nat) : Int) := by
      have heq : ((baseOff + 4 * idx : Nat) : Int) + (foff : Nat) = ((baseOff + 4 * idx + foff : Nat) : Int) := by omega
      rw [heq, int64_ofInt_natCast_b]; exact int64_ofNat_toInt (baseOff + 4 * idx + foff) hlim
    rw [h1, h2, show (((baseOff + 4 * idx + foff : Nat) : Int) + (0 : Nat)) = ((baseOff + 4 * idx + foff : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b (baseOff + 4 * idx + foff)
  have hrd_ush : Sem.readVal prog.tags m b (Int64.ofNat (baseOff + 4 * idx + foff)) (.typedef "ush" (.int .u16)) =
      some (.int .u16 v) := by simpa [Sem.readVal, CTy.unqual] using hrd
  rcases hfld with ⟨rfl, h2, rfl⟩ | ⟨rfl, h2, rfl⟩
  · obtain ⟨hfc, hcode, hfreq⟩ := fieldLayout_ctData_fc_b prog.tags htags hel
    rw [hfc]; dsimp only
    rcases h2 with rfl | rfl
    · rw [hcode]; dsimp only [vcReadHeapPlace, CTy.decay]; rw [hoff_step, hrd_ush]
      exact ⟨by decide, ⟨blk, hb⟩, (fun _ hp => by cases hp), hk⟩
    · rw [hfreq]; dsimp only [vcReadHeapPlace, CTy.decay]; rw [hoff_step, hrd_ush]
      exact ⟨by decide, ⟨blk, hb⟩, (fun _ hp => by cases hp), hk⟩
  · obtain ⟨hdl, hlen, hdad⟩ := fieldLayout_ctData_dl_b prog.tags htags hel
    rw [hdl]; dsimp only
    rcases h2 with rfl | rfl
    · rw [hlen]; dsimp only [vcReadHeapPlace, CTy.decay]; rw [hoff_step, hrd_ush]
      exact ⟨by decide, ⟨blk, hb⟩, (fun _ hp => by cases hp), hk⟩
    · rw [hdad]; dsimp only [vcReadHeapPlace, CTy.decay]; rw [hoff_step, hrd_ush]
      exact ⟨by decide, ⟨blk, hb⟩, (fun _ hp => by cases hp), hk⟩

/-- Evaluate `baseExpr[idxExpr].fld1.fld2 = rhsExpr` on a `ct_data` array, writing `u16` value `v`. -/
theorem vcExprDiscard_ctData_write_eq
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr rhsExpr : CExpr} {fld1 fld2 : String}
    {b : BlockId} {baseOff idx foff : Nat} {el : CTy} {blk : Block} {v : BV16}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hel : el.unqual = .structTy "ct_data_s")
    (hsz_el : sizeofTy prog.tags el = 4)
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % 2 = 0) (hbase_al : baseOff % 2 = 0)
    (hbounds : baseOff + 4 * idx + foff + 2 ≤ blk.size)
    (hlim : baseOff + 4 * idx + foff < 2 ^ 63)
    (hfld : (fld1 = "fc" ∧ (fld2 = "code" ∨ fld2 = "freq") ∧ foff = 0) ∨
            (fld1 = "dl" ∧ (fld2 = "len" ∨ fld2 = "dad") ∧ foff = 2))
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhsExpr fun rv _ s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧
        Sem.castVal s.mem (.typedef "ush" (.int .u16)) rv = some (.int .u16 v))
    (hk : ∀ m',
      BlkMut s.mem m' b (fun i => baseOff + 4 * idx + foff ≤ i ∧ i < baseOff + 4 * idx + foff + 2) →
      Sem.readVal prog.tags m' b (Int64.ofNat (baseOff + 4 * idx + foff)) (.int .u16) = some (.int .u16 v) →
      K { s with mem := m' } [] [(b, Int64.ofNat (baseOff + 4 * idx + foff), 2)])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.member (.member (.index baseExpr idxExpr) fld1) fld2) rhsExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb
  rw [vcExprDiscard_assign_member_mk]
  refine vcExprL_ctData_field htags hel hsz_el hb (by omega) hlim hfld hbase hidx ?_
  dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, hcast⟩
  unfold vcAssignPlaceFinish
  have hsz2 : sizeofTy prog.tags (.typedef "ush" (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  rw [hsz2]
  refine ⟨⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_castVal hcast ?_
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  have hal_off : (baseOff + 4 * idx + foff) % 2 = 0 := by
    rcases hfld with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  obtain ⟨m', hwr, hbm, hrd⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .typedef "ush" (.int .u16)) v
    rfl rfl hb hrw hba hal_off hbounds hlim
  rw [hwr]
  exact hk m' hbm hrd

/-- Evaluate `sVar->fld = rhsExpr` on a scalar integer field of `internal_state`. -/
theorem vcExprDiscard_stField_write_int
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar fld : String} {rhsExpr : CExpr}
    {stBid : BlockId} {sblk : Block} {fd : FieldDesc} {k : IntKind} {v : BitVec k.bits}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk) (hrw : sblk.perm = .rw)
    (hsz_st : 5968 ≤ sblk.size) (hba : sblk.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd)
    (hnc : fd.ty.isConst = false) (hk_ty : fd.ty.unqual = .int k)
    (hoff_al : fd.off % k.align = 0) (hoff_sz : fd.off + k.bytes ≤ 5968)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhsExpr fun rv _ s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧ Sem.castVal s.mem fd.ty rv = some (.int k v))
    (hk : ∀ m',
      BlkMut s.mem m' stBid (fun i => fd.off ≤ i ∧ i < fd.off + k.bytes) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat fd.off) (.int k) = some (.int k v) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat fd.off, k.bytes)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var sVar) fld) rhsExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hnotAgg : isAggTy fd.ty = false := by unfold isAggTy; dsimp only; rw [hk_ty]
  rw [hnotAgg]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, hcast⟩
  unfold vcAssignPlaceFinish
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  have hsz_eq : sizeofTy prog.tags fd.ty = k.bytes := by
    rw [← sizeofTy_unqual, hk_ty, sizeofTy_int]
  rw [hoff_eq, hsz_eq]
  refine ⟨⟨sblk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_castVal hcast ?_
  refine ⟨by unfold ValScalarTyped; rw [hk_ty]; exact ⟨_, rfl⟩, ?_⟩
  have hba_k : sblk.baseAddr.toNat % k.align = 0 := by
    cases k <;> dsimp only [IntKind.align, IntKind.bytes, IntKind.bits] <;> omega
  obtain ⟨m', hwr, hbm, hrd⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := fd.ty) v
    hnc hk_ty hb hrw hba_k hoff_al (by omega) (by omega)
  rw [hwr]
  exact hk m' hbm hrd

/-- Evaluate `sVar->descFld.subFld = rhsExpr` on a pointer field of `l_desc`/`d_desc`/`bl_desc`. -/
theorem vcExprDiscard_treeDesc_write_ptr
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar descFld subFld : String} {rhsExpr : CExpr}
    {stBid : BlockId} {sblk : Block} {fd : FieldDesc} {subOff : Nat} {subTy el : CTy} {v : Val}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk) (hrw : sblk.perm = .rw)
    (hsz_st : 5968 ≤ sblk.size) (hba : sblk.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? descFld = some fd)
    (hdesc_ty : fd.ty = .structTy "tree_desc_s")
    (hsub : fieldLayout? prog.tags (.structTy "tree_desc_s") subFld = some (subOff, subTy))
    (hnc : subTy.isConst = false) (hptr : subTy.unqual = .ptr el)
    (hoff_al : (fd.off + subOff) % 8 = 0) (hoff_sz : fd.off + subOff + 8 ≤ 5968)
    (hv : v = .null ∨ ∃ pb poff, v = .ptr pb poff)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhsExpr fun rv _ s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧ Sem.castVal s.mem subTy rv = some v)
    (hk : ∀ m',
      BlkMut s.mem m' stBid (fun i => fd.off + subOff ≤ i ∧ i < fd.off + subOff + 8) →
      (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
        Sem.readVal prog.tags m' stBid (Int64.ofNat (fd.off + subOff)) tyr = some v) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat (fd.off + subOff), 8)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.member (.arrow (.var sVar) descFld) subFld) rhsExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb
  rw [vcExprDiscard_assign_member_mk, vcExprL_member_mk, vcExprL_arrow_mk, vcExprR_var_mk,
    hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) descFld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty descFld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl, hdesc_ty]; dsimp only; rw [hsub]
  have hnotAgg : isAggTy subTy = false := by unfold isAggTy; dsimp only; rw [hptr]
  dsimp only; rw [hnotAgg]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, hcast⟩
  unfold vcAssignPlaceFinish
  have hoff_eq : Int64.ofInt ((Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt + (subOff : Int)) =
      Int64.ofNat (fd.off + subOff) := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add, int64_ofInt_natCast_b,
      int64_ofNat_toInt fd.off (by omega),
      show (fd.off : Int) + (subOff : Int) = ((fd.off + subOff : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b (fd.off + subOff)
  have hsz_eq : sizeofTy prog.tags subTy = 8 := by
    rw [← sizeofTy_unqual, hptr, sizeofTy_ptr]
  rw [hoff_eq, hsz_eq]
  refine ⟨⟨sblk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_castVal hcast ?_
  refine ⟨by unfold ValScalarTyped; rw [hptr]; rcases hv with rfl | ⟨_, _, rfl⟩ <;> simp, ?_⟩
  obtain ⟨m', hwr, hbm, hrd⟩ := writeVal_ptr_blkMut (tags := prog.tags) v
    hnc hptr hb hrw hba hoff_al (by omega) (by omega) hv
  rw [hwr]
  exact hk m' hbm hrd

/-! ### Reusable `for (n = 0; n < N; n++) s->arr[n].Freq = 0;` Loop Lemma -/

private theorem vcFor_zero_ctData_freq
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost}
    {m0 : Mem} {os : OSState} {stBid : BlockId} {sblk0 : Block}
    {fld : String} {fd : FieldDesc} {N arrN : Nat}
    {limExpr : CExpr} {nv0 : Val}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hb0 : m0.blocks stBid = some sblk0) (hrw0 : sblk0.perm = .rw)
    (hsz0 : 5968 ≤ sblk0.size) (hba0 : sblk0.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd)
    (harr : fd.ty = .array (.structTy "ct_data_s") (some arrN))
    (hN_le : N ≤ arrN) (hN_lt : N < 2 ^ 30)
    (hfd_al : fd.off % 2 = 0) (hfd_sz : fd.off + 4 * N ≤ 5968)
    (hlim : ∀ (r : RegEnv) (m : Mem),
      vcExprR prog cfg contracts baseEnv { regs := r, stack := [], mem := m, os := os } [] [] limExpr
        fun v ty s' mv mh => v = .int .i32 (BitVec.ofInt IntKind.i32.bits N) ∧ ty = .int .i32 ∧
          s' = { regs := r, stack := [], mem := m, os := os } ∧ mv = [] ∧ mh = [])
    (hcont : ∀ m1,
      BlkMut m0 m1 stBid (fun off => ∃ i < N, fd.off + 4 * i ≤ off ∧ off < fd.off + 4 * i + 2) →
      (∀ i < N, Sem.readVal prog.tags m1 stBid (Int64.ofNat (fd.off + 4 * i)) (.int .u16) = some (.int .u16 0#16)) →
      k.normal { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits N), .int .i32),
                          ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
                 stack := [], mem := m1, os := os }) :
    let Inv : SymState → Nat → SymState → Prop := fun _ meas s1 =>
      ∃ (n : Nat) (m1 : Mem), n ≤ N ∧ meas = N - n ∧
        s1 = { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32),
                        ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
               stack := [], mem := m1, os := os } ∧
        BlkMut m0 m1 stBid (fun off => ∃ i < n, fd.off + 4 * i ≤ off ∧ off < fd.off + 4 * i + 2) ∧
        (∀ i < n, Sem.readVal prog.tags m1 stBid (Int64.ofNat (fd.off + 4 * i)) (.int .u16) = some (.int .u16 0#16))
    let meas : SymState → Nat := fun s1 =>
      match s1.regs.lookup "n" with
      | some (.int .i32 bv, _) => N - bv.toInt.toNat
      | _ => 0
    vcStmtGen true prog cfg contracts baseEnv retTy k
      { regs := [("n", nv0, .int .i32),
                 ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
        stack := [], mem := m0, os := os }
      (.forLoop
        (some (.assign .eq (.var "n") (.lit 0 .i32 .none .dec none)))
        (some (.binary .lt (.var "n") limExpr))
        (some (.incDec .postInc (.var "n")))
        (.expr (.assign .eq (.member (.member (.index (.arrow (.var "s") fld) (.var "n")) "fc") "freq")
          (.lit 0 .i32 .none .dec none)))
        Inv meas) := by
  intro Inv meas
  have hmeas_n : ∀ (n : Nat) (m1 : Mem), n ≤ N →
      meas { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32),
                      ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
             stack := [], mem := m1, os := os } = N - n := by
    intro n m1 hn
    simp only [meas, RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
    have hti : (BitVec.ofInt IntKind.i32.bits (n : Int)).toInt = (n : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hti, Int.toNat_natCast]
  refine vcStmtGen_forLoop_intro ?hinit ?hstep
  case hinit =>
    dsimp only
    rw [vcExprDiscard_assign_var_mk]
    simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
    rw [vcDiscardAssignStepCont_some]
    refine ⟨rfl, ?_⟩
    dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
    rw [vcCast_int_self]
    refine ⟨⟨_, rfl⟩, fun _ hr => ?_⟩
    subst hr
    simp only [RegEnv.set, beq_self_eq_true, ↓reduceIte]
    exact ⟨0, m0, Nat.zero_le N, hmeas_n 0 m0 (Nat.zero_le N), rfl,
      (BlkMut.refl m0 stBid).mono (fun _ hc => False.elim hc), fun _ hi => by omega⟩
  case hstep =>
    rintro mVal s1 ⟨n, m1, hn_le, hmVal, rfl, hbm1, hzero1⟩
    dsimp only
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine vcExprR_mono ?_ (hlim _ m1)
    rintro v ty s2 mv2 mh2 ⟨rfl, rfl, rfl, rfl, rfl⟩
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
    rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    have hn_ti : (BitVec.ofInt IntKind.i32.bits (n : Int)).toInt = (n : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have hN_ti : (BitVec.ofInt IntKind.i32.bits (N : Int)).toInt = (N : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hn_ti, hn_ti, hN_ti, hN_ti]
    dsimp only [vcBranch, vcTruthy]
    by_cases hlt : n < N
    · rw [cmpOrd_lt_true (by omega : (n : Int) < (N : Int)),
        show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_expr_mk]
      obtain ⟨sblk1, hsblk1, hmeta1, _⟩ := hbm1.blkRel sblk0 hb0
      have hsz1_st : 5968 ≤ sblk1.size := by rw [hmeta1.1]; exact hsz0
      have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by
        rw [htags]; exact sizeofTy_ct_data_s
      refine vcExprDiscard_ctData_write_eq (baseOff := fd.off) (idx := n) (foff := 0) (v := 0#16)
        htags rfl hsz_ct hsblk1 (hmeta1.2.2.1.trans hrw0)
        (by rw [hmeta1.2.2.2.2]; omega) hfd_al (by omega) (by omega)
        (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
        (vcExprR_arrow_array htags (by simp [RegEnv.lookup]) hsblk1 hfd harr (by omega)
          ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (by
          rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
          simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hn_ti)
        (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
        (fun m2 hbm12 hrd2 => ?_)
      dsimp only
      -- Step `n++`
      rw [vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
      simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
      rw [vcIncDecVarCont_some]
      refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum, IntKind.inRange,
        IntKind.minVal, IntKind.maxVal]
      rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hn_ti,
        show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
      have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
      have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
      rw [hmin32, hmax32, decide_eq_true (by omega), decide_eq_true (by omega)]
      refine ⟨fun _ => rfl, ?_⟩
      rw [vcCast_int_self]
      refine ⟨⟨_, rfl⟩, fun _ hr => ?_⟩
      subst hr
      simp only [RegEnv.set, beq_self_eq_true, ↓reduceIte]
      have hbv_succ : BitVec.ofInt IntKind.i32.bits (n : Int) + BitVec.ofInt IntKind.i32.bits 1 =
          BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int) := by
        rw [← BitVec.ofInt_add]; push_cast; rfl
      rw [hbv_succ]
      have hbm02 : BlkMut m0 m2 stBid (fun off => ∃ i < n + 1, fd.off + 4 * i ≤ off ∧ off < fd.off + 4 * i + 2) :=
        (hbm1.trans hbm12).mono (fun off hoff => by
          rcases hoff with ⟨i, hi, h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨i, by omega, h1, h2⟩
          · exact ⟨n, by omega, by omega, by omega⟩)
      refine ⟨by rw [hmeas_n (n + 1) m2 (by omega), hmVal]; omega,
        n + 1, m2, by omega, hmeas_n (n + 1) m2 (by omega), rfl, hbm02, fun i hi => ?_⟩
      by_cases hin : i = n
      · subst hin; simpa using hrd2
      · rw [hbm12.readVal_unchanged hsblk1 (fun j hj => by
          have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int _ .u16
          rw [hsz2] at hj
          rw [int64_ofNat_toInt (fd.off + 4 * i) (by omega), Int.toNat_natCast]
          omega)]
        exact hzero1 i (by omega)
    · rw [cmpOrd_lt_false (by omega : ¬ (n : Int) < (N : Int)),
        show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hEq : n = N := by omega
      subst hEq
      exact hcont m1 hbm1 hzero1

/-! ## 3. Function 8: `init_block` -/

/-- Exact byte offsets inside `internal_state` written by `init_block`. -/
def InitBlockModByte (off : Nat) : Prop :=
  (∃ i < 286, 212 + 4 * i ≤ off ∧ off < 212 + 4 * i + 2) ∨
  (∃ i < 30, 2504 + 4 * i ≤ off ∧ off < 2504 + 4 * i + 2) ∨
  (∃ i < 19, 2748 + 4 * i ≤ off ∧ off < 2748 + 4 * i + 2) ∨
  (5900 ≤ off ∧ off < 5904) ∨
  (5912 ≤ off ∧ off < 5920) ∨
  (5920 ≤ off ∧ off < 5928) ∨
  (5928 ≤ off ∧ off < 5932)

def InitBlockPre (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ stBid sblk, args = [.ptr stBid 0] ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧
    sblk.baseAddr.toNat % 8 = 0

def InitBlockPost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ stBid, args = [.ptr stBid 0] ∧
    BlkMut m m' stBid InitBlockModByte ∧
    (∀ i < 286, Sem.readVal prog.tags m' stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (if i = 256 then 1 else 0)))) ∧
    (∀ i < 30, Sem.readVal prog.tags m' stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 0#16)) ∧
    (∀ i < 19, Sem.readVal prog.tags m' stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) =
      some (.int .u16 0#16)) ∧
    Sem.readVal prog.tags m' stBid 5900 (.int .u32) = some (.int .u32 0#32) ∧
    Sem.readVal prog.tags m' stBid 5912 (.int .u64) = some (.int .u64 0#64) ∧
    Sem.readVal prog.tags m' stBid 5920 (.int .u64) = some (.int .u64 0#64) ∧
    Sem.readVal prog.tags m' stBid 5928 (.int .u32) = some (.int .u32 0#32)

private def initBlockLoopAnn (prog : Prog) (baseOff N : Nat) : LoopAnn where
  inv := fun s0 meas s1 =>
    ∃ (stBid : BlockId) (n : Nat), n ≤ N ∧ meas = N - n ∧
      s0.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) ∧
      s1 = { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32),
                      ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
             stack := [], mem := s1.mem, os := s0.os } ∧
      BlkMut s0.mem s1.mem stBid (fun off => ∃ i < n, baseOff + 4 * i ≤ off ∧ off < baseOff + 4 * i + 2) ∧
      (∀ i < n, Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (baseOff + 4 * i)) (.int .u16) = some (.int .u16 0#16))
  meas := fun s1 =>
    match s1.regs.lookup "n" with
    | some (.int .i32 bv, _) => N - bv.toInt.toNat
    | _ => 0

private def initBlockAnn (prog : Prog) : AnnStmt :=
  annotateCStmt { loops := fun
    | 0 => some (initBlockLoopAnn prog 212 286)
    | 1 => some (initBlockLoopAnn prog 2504 30)
    | 2 => some (initBlockLoopAnn prog 2748 19)
    | _ => none } treesTU_fn_init_block.body

private theorem initBlockAnn_erase (prog : Prog) :
    (initBlockAnn prog).erase = treesTU_fn_init_block.body :=
  erase_annotateCStmt _ treesTU_fn_init_block.body

/-- Wrapper adapting `vcFor_zero_ctData_freq` to `initBlockLoopAnn`. -/
private theorem vcFor_initBlockLoop
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost}
    {m0 : Mem} {os : OSState} {stBid : BlockId} {sblk0 : Block}
    {fld : String} {fd : FieldDesc} {N arrN : Nat}
    {limExpr : CExpr} {nv0 : Val}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hb0 : m0.blocks stBid = some sblk0) (hrw0 : sblk0.perm = .rw)
    (hsz0 : 5968 ≤ sblk0.size) (hba0 : sblk0.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd)
    (harr : fd.ty = .array (.structTy "ct_data_s") (some arrN))
    (hN_le : N ≤ arrN) (hN_lt : N < 2 ^ 30)
    (hfd_al : fd.off % 2 = 0) (hfd_sz : fd.off + 4 * N ≤ 5968)
    (hlim : ∀ (r : RegEnv) (m : Mem),
      vcExprR prog cfg contracts baseEnv { regs := r, stack := [], mem := m, os := os } [] [] limExpr
        fun v ty s' mv mh => v = .int .i32 (BitVec.ofInt IntKind.i32.bits N) ∧ ty = .int .i32 ∧
          s' = { regs := r, stack := [], mem := m, os := os } ∧ mv = [] ∧ mh = [])
    (hcont : ∀ m1,
      BlkMut m0 m1 stBid (fun off => ∃ i < N, fd.off + 4 * i ≤ off ∧ off < fd.off + 4 * i + 2) →
      (∀ i < N, Sem.readVal prog.tags m1 stBid (Int64.ofNat (fd.off + 4 * i)) (.int .u16) = some (.int .u16 0#16)) →
      k.normal { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits N), .int .i32),
                          ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
                 stack := [], mem := m1, os := os }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k
      { regs := [("n", nv0, .int .i32),
                 ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
        stack := [], mem := m0, os := os }
      (.forLoop
        (some (.assign .eq (.var "n") (.lit 0 .i32 .none .dec none)))
        (some (.binary .lt (.var "n") limExpr))
        (some (.incDec .postInc (.var "n")))
        (.expr (.assign .eq (.member (.member (.index (.arrow (.var "s") fld) (.var "n")) "fc") "freq")
          (.lit 0 .i32 .none .dec none)))
        (initBlockLoopAnn prog fd.off N).inv (initBlockLoopAnn prog fd.off N).meas) := by
  have hraw := vcFor_zero_ctData_freq (retTy := retTy) (k := k) (nv0 := nv0) htags hb0 hrw0 hsz0 hba0 hfd harr
    hN_le hN_lt hfd_al hfd_sz hlim hcont
  rw [vcStmtGen_forLoop_mk] at hraw ⊢
  rcases hraw with ⟨hinit, hstep⟩
  refine ⟨vcExprDiscard_mono ?_ hinit, fun n s1 hs1 => ?_⟩
  · rintro s' _ _ ⟨k', m', hk_le, hm_eq, rfl, hbm, hz⟩
    exact ⟨stBid, k', hk_le, hm_eq, by simp [RegEnv.lookup], rfl, hbm, hz⟩
  · rcases hs1 with ⟨stBid', k', hk_le, hm_eq, hs_lu, hs1_eq, hbm, hz⟩
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs_lu
    injection hs_lu.1 with hsb_eq _; subst hsb_eq
    have hstep' := hstep n s1 ⟨k', s1.mem, hk_le, hm_eq, hs1_eq, hbm, hz⟩
    refine vcExprR_mono ?_ hstep'
    rintro vc vt s2 _ _ hbr
    unfold vcBranch at hbr ⊢
    cases hvt : vcTruthy vc with
    | none => rw [hvt] at hbr; exact hbr
    | some P =>
      rw [hvt] at hbr
      refine ⟨fun hp => ?_, hbr.2⟩
      refine vcStmtGen_mono ?_ (hbr.1 hp)
      refine ⟨fun s' h => ?_, fun _ h => h, fun s' h => ?_, fun _ _ _ h => h, fun _ _ h => h⟩
      · refine vcExprDiscard_mono ?_ h
        rintro s3 _ _ ⟨hlt, k2, m2, hk2, hm2, rfl, hbm2, hz2⟩
        exact ⟨hlt, stBid, k2, hk2, hm2, by simp [RegEnv.lookup], rfl, hbm2, hz2⟩
      · refine vcExprDiscard_mono ?_ h
        rintro s3 _ _ ⟨hlt, k2, m2, hk2, hm2, rfl, hbm2, hz2⟩
        exact ⟨hlt, stBid, k2, hk2, hm2, by simp [RegEnv.lookup], rfl, hbm2, hz2⟩

theorem initBlock_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_init_block (initBlockAnn prog) InitBlockPre (InitBlockPost prog) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, sblk0, rfl, hb0, hrw0, hsz0, hba0⟩
  dsimp only [treesTU_fn_init_block, initBlockAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  dsimp only [vcDeclList, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk]
  -- Loop 0: `for (n = 0; n < L_CODES; n++) s->dyn_ltree[n].Freq = 0;`
  refine vcFor_initBlockLoop h.prog_tags_eq hb0 hrw0 hsz0 hba0 fd_dyn_ltree rfl
    (N := 286) (by decide) (by decide) (by decide) (by decide)
    ?hlim0
    (fun m1 hbm01 hlt1 => ?_)
  case hlim0 =>
    intro r m'
    rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk,
      vcExprR_lit_mk, vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
    refine ⟨by decide, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
    exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only; rw [vcStmtListGen_cons_mk]
  obtain ⟨sblk1, hb1, hmeta1, _⟩ := hbm01.blkRel sblk0 hb0
  -- Loop 1: `for (n = 0; n < D_CODES; n++) s->dyn_dtree[n].Freq = 0;`
  refine vcFor_initBlockLoop h.prog_tags_eq hb1 (hmeta1.2.2.1.trans hrw0) (by rw [hmeta1.1]; exact hsz0)
    (by rw [hmeta1.2.2.2.2]; exact hba0) fd_dyn_dtree rfl
    (N := 30) (by decide) (by decide) (by decide) (by decide)
    (fun r m' => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun m2 hbm12 hdt2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  obtain ⟨sblk2, hb2, hmeta2, _⟩ := hbm12.blkRel sblk1 hb1
  -- Loop 2: `for (n = 0; n < BL_CODES; n++) s->bl_tree[n].Freq = 0;`
  refine vcFor_initBlockLoop h.prog_tags_eq hb2 (hmeta2.2.2.1.trans (hmeta1.2.2.1.trans hrw0))
    (by rw [hmeta2.1, hmeta1.1]; exact hsz0)
    (by rw [hmeta2.2.2.2.2, hmeta1.2.2.2.2]; exact hba0) fd_bl_tree rfl
    (N := 19) (by decide) (by decide) (by decide) (by decide)
    (fun r m' => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun m3 hbm23 hbl3 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk3, hb3, hmeta3, _⟩ := hbm23.blkRel sblk2 hb2
  have hrw3 : sblk3.perm = .rw := hmeta3.2.2.1.trans (hmeta2.2.2.1.trans (hmeta1.2.2.1.trans hrw0))
  have hsz3 : 5968 ≤ sblk3.size := by rw [hmeta3.1, hmeta2.1, hmeta1.1]; exact hsz0
  have hba3 : sblk3.baseAddr.toNat % 8 = 0 := by
    rw [hmeta3.2.2.2.2, hmeta2.2.2.2.2, hmeta1.2.2.2.2]; exact hba0
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  -- Statement 4: `s->dyn_ltree[END_BLOCK].Freq = 1;`
  refine vcExprDiscard_ctData_write_eq (baseOff := 212) (idx := 256) (foff := 0) (v := 1#16)
    h.prog_tags_eq rfl hsz_ct hb3 hrw3 (by omega) (by decide) (by omega) (by decide)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩)
    (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hb3 fd_dyn_ltree rfl (by decide)
      ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, by decide⟩)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m4 hbm34 h256_4 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk4, hb4, hmeta4, _⟩ := hbm34.blkRel sblk3 hb3
  have hrw4 : sblk4.perm = .rw := hmeta4.2.2.1.trans hrw3
  have hsz4 : 5968 ≤ sblk4.size := by rw [hmeta4.1]; exact hsz3
  have hba4 : sblk4.baseAddr.toNat % 8 = 0 := by rw [hmeta4.2.2.2.2]; exact hba3
  -- Statement 5: `s->opt_len = s->static_len = 0L;`
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl_opt : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "opt_len" =
      some (5912, .typedef "ulg" (.int .u64)) := by
    unfold fieldLayout?; dsimp only [CTy.unqual]; rw [h.prog_tags_eq]
    exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_opt_len).1
  have hfl_stat : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "static_len" =
      some (5920, .typedef "ulg" (.int .u64)) := by
    unfold fieldLayout?; dsimp only [CTy.unqual]; rw [h.prog_tags_eq]
    exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_static_len).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl_opt]
  dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl_stat]
  dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  unfold vcAssignPlaceFinish
  have hsz_u64 : sizeofTy prog.tags (.typedef "ulg" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u64
  rw [hsz_u64, show Int64.ofInt ((0 : Int64).toInt + ((5920 : Nat) : Int)) = Int64.ofNat 5920 from rfl]
  refine ⟨⟨sblk4, hb4⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
    valIntNum, Sem.valAsInt?, Sem.ofIntCast]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [show BitVec.ofInt IntKind.u64.bits
    (if IntKind.i64.signed = true then (BitVec.ofInt IntKind.i64.bits 0).toInt
     else ↑(BitVec.ofInt IntKind.i64.bits 0).toNat) = 0#64 from rfl]
  obtain ⟨m5, hwr5, hbm45, hstat5⟩ := writeVal_int_blkMut (tags := prog.tags) (off := 5920)
    (ty := .typedef "ulg" (.int .u64)) (k := .u64) (0#64)
    rfl rfl hb4 hrw4 hba4 (by decide) (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  rw [hwr5]
  obtain ⟨sblk5, hb5, hmeta5, _⟩ := hbm45.blkRel sblk4 hb4
  rw [show Int64.ofInt ((0 : Int64).toInt + ((5912 : Nat) : Int)) = Int64.ofNat 5912 from rfl]
  refine ⟨⟨sblk5, hb5⟩, (fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; dsimp only; right; right
    rw [int64_ofNat_toInt 5920 (by decide), int64_ofNat_toInt 5912 (by decide)]; omega), ?_⟩
  dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
    valIntNum, Sem.valAsInt?, Sem.ofIntCast]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  dsimp only [IntKind.bits]
  simp only [show IntKind.u64.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [show BitVec.ofInt 64 ↑(0#64).toNat = 0#64 from rfl]
  obtain ⟨m6, hwr6, hbm56, hopt6⟩ := writeVal_int_blkMut (tags := prog.tags) (off := 5912)
    (ty := .typedef "ulg" (.int .u64)) (k := .u64) (0#64)
    rfl rfl hb5 (hmeta5.2.2.1.trans hrw4) (by rw [hmeta5.2.2.2.2]; exact hba4) (by decide)
    (by rw [hmeta5.1]; dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  rw [hwr6]
  dsimp only; rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk6, hb6, hmeta6, _⟩ := hbm56.blkRel sblk5 hb5
  have hrw6 : sblk6.perm = .rw := hmeta6.2.2.1.trans (hmeta5.2.2.1.trans hrw4)
  have hsz6 : 5968 ≤ sblk6.size := by rw [hmeta6.1, hmeta5.1]; exact hsz4
  have hba6 : sblk6.baseAddr.toNat % 8 = 0 := by rw [hmeta6.2.2.2.2, hmeta5.2.2.2.2]; exact hba4
  -- Statement 6: `s->sym_next = s->matches = 0;`
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl_sn : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "sym_next" =
      some (5900, .typedef "uInt" (.int .u32)) := by
    unfold fieldLayout?; dsimp only [CTy.unqual]; rw [h.prog_tags_eq]
    exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_sym_next).1
  have hfl_ma : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "matches" =
      some (5928, .typedef "uInt" (.int .u32)) := by
    unfold fieldLayout?; dsimp only [CTy.unqual]; rw [h.prog_tags_eq]
    exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_matches).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl_sn]
  dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl_ma]
  dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  unfold vcAssignPlaceFinish
  have hsz_u32 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  rw [hsz_u32, show Int64.ofInt ((0 : Int64).toInt + ((5928 : Nat) : Int)) = Int64.ofNat 5928 from rfl]
  refine ⟨⟨sblk6, hb6⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
    valIntNum, Sem.valAsInt?, Sem.ofIntCast]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [show BitVec.ofInt IntKind.u32.bits
    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt
     else ↑(BitVec.ofInt IntKind.i32.bits 0).toNat) = 0#32 from rfl]
  obtain ⟨m7, hwr7, hbm67, hma7⟩ := writeVal_int_blkMut (tags := prog.tags) (off := 5928)
    (ty := .typedef "uInt" (.int .u32)) (k := .u32) (0#32)
    rfl rfl hb6 hrw6 (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega) (by decide)
    (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  rw [hwr7]
  obtain ⟨sblk7, hb7, hmeta7, _⟩ := hbm67.blkRel sblk6 hb6
  rw [show Int64.ofInt ((0 : Int64).toInt + ((5900 : Nat) : Int)) = Int64.ofNat 5900 from rfl]
  refine ⟨⟨sblk7, hb7⟩, (fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; dsimp only; right; right
    rw [int64_ofNat_toInt 5928 (by decide), int64_ofNat_toInt 5900 (by decide)]; omega), ?_⟩
  dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
    valIntNum, Sem.valAsInt?, Sem.ofIntCast]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  dsimp only [IntKind.bits]
  simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [show BitVec.ofInt 32 ↑(0#32).toNat = 0#32 from rfl]
  obtain ⟨m8, hwr8, hbm78, hsn8⟩ := writeVal_int_blkMut (tags := prog.tags) (off := 5900)
    (ty := .typedef "uInt" (.int .u32)) (k := .u32) (0#32)
    rfl rfl hb7 (hmeta7.2.2.1.trans hrw6)
    (by rw [hmeta7.2.2.2.2]; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
    (by decide) (by rw [hmeta7.1]; dsimp only [IntKind.bytes, IntKind.bits]; omega) (by decide)
  rw [hwr8]
  -- Assemble `InitBlockPost`
  have hbm48 := ((hbm45.trans hbm56).trans hbm67).trans hbm78
  have hbm38 := hbm34.trans hbm48
  have hbm28 := hbm23.trans hbm38
  have hbm18 := hbm12.trans hbm28
  have hbm08 : BlkMut m m8 stBid InitBlockModByte :=
    (hbm01.trans hbm18).mono (fun off hoff => by
      rcases hoff with h0 | h1 | h2 | h3 | ((h4 | h5) | h6) | h7
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inl ⟨256, by decide, h3.1, h3.2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h7))))
  dsimp only [fd_dyn_dtree, fd_bl_tree, IntKind.bytes, IntKind.bits] at hbm18 hbm28 hbm38 hbm48 hbm56 hbm67 hbm78
  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int _ .u16
  have hsz4' : sizeofTy prog.tags (.int .u32) = 4 := sizeofTy_int _ .u32
  have hsz8' : sizeofTy prog.tags (.int .u64) = 8 := sizeofTy_int _ .u64
  dsimp only [SymState.exitBlock, SymState.exitFn]
  simp only [List.length_nil, Nat.sub_self, List.drop_zero,
    List.take_zero, List.map_nil, freeStack_nil]
  refine ⟨rfl, rfl, stBid, rfl, hbm08, ?_, ?_, ?_, hsn8, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h256 : i = 256
    · subst h256
      rw [hbm48.readVal_unchanged hb4 (fun j hj => by
        rw [hsz2] at hj; rw [int64_ofNat_toInt (212 + 4 * 256) (by decide), Int.toNat_natCast]
        rintro (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)]
      simpa using h256_4
    · rw [hbm18.readVal_unchanged hb1 (fun j hj => by
        rw [hsz2] at hj; rw [int64_ofNat_toInt (212 + 4 * i) (by omega), Int.toNat_natCast]
        rintro (⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩)) <;> omega)]
      simpa [h256] using hlt1 i hi
  · intro i hi
    rw [hbm28.readVal_unchanged hb2 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (2504 + 4 * i) (by omega), Int.toNat_natCast]
      rintro (⟨k, hk, _, _⟩ | ⟨_, _⟩ | (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩)) <;> omega)]
    exact hdt2 i hi
  · intro i hi
    rw [hbm38.readVal_unchanged hb3 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (2748 + 4 * i) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | (((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩)) <;> omega)]
    exact hbl3 i hi
  · rw [(hbm67.trans hbm78).readVal_unchanged hb6 (fun j hj => by
      rw [hsz8'] at hj; rw [show (Int64.toInt 5912).toNat = 5912 by decide]
      rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)]
    exact hopt6
  · rw [((hbm56.trans hbm67).trans hbm78).readVal_unchanged hb5 (fun j hj => by
      rw [hsz8'] at hj; rw [show (Int64.toInt 5920).toNat = 5920 by decide]
      rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)]
    exact hstat5
  · rw [hbm78.readVal_unchanged hb7 (fun j hj => by
      rw [hsz4'] at hj; rw [show (Int64.toInt 5928).toNat = 5928 by decide]
      rintro ⟨_, _⟩; omega)]
    exact hma7

noncomputable def initBlockSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_init_block InitBlockPre (InitBlockPost prog) := by
  refine FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_init_block (initBlockAnn prog) InitBlockPre (InitBlockPost prog)
    h.prog_fns_init_block (initBlockAnn_erase prog)
    (fun p hp => by simp [treesTU_fn_init_block] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (initBlock_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot ⟨stBid, sblk0, rfl, hb0, _⟩ ⟨_, rfl, stBid', harg, hbm, _⟩
    injection harg with hp; injection hp with hsb _; subst hsb
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hb0
    have hbm_m : m.blocks stBid = some sblk0 := (hslot.agree stBid hnot).trans hb0
    exact ⟨[], fun b => b = stBid, fun _ => False, fun _ => False,
      hbm.to_localEffect hbm_m, fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => hnot (h ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨rfl, rfl, stBid, harg, hbm, hlt, hdt, hbl, hsn, hopt, hstat, hma⟩
    have hag_out : m2.blocks stBid = m1.blocks stBid := hblks stBid
    refine ⟨rfl, rfl, stBid, harg,
      ⟨Nat.le_trans hbm.nextLe hnb, fun b hne => (hblks b).trans (hbm.otherEq b hne),
       fun s0 hs0 => by
         obtain ⟨s1, hs1, hmeta, hbytes⟩ := hbm.blkRel s0 hs0
         exact ⟨s1, (hblks stBid).trans hs1, hmeta, hbytes⟩⟩,
      fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hag_out]; exact hlt i hi,
      fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hag_out]; exact hdt i hi,
      fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hag_out]; exact hbl i hi,
      by rw [readVal_eq_of_blocks_eq prog.tags hag_out]; exact hsn,
      by rw [readVal_eq_of_blocks_eq prog.tags hag_out]; exact hopt,
      by rw [readVal_eq_of_blocks_eq prog.tags hag_out]; exact hstat,
      by rw [readVal_eq_of_blocks_eq prog.tags hag_out]; exact hma⟩
  case hpre =>
    rintro m_clean m os args bs hslot ⟨stBid, sblk0, rfl, hb0, hrw0, hsz0, hba0⟩
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hb0
    exact ⟨stBid, sblk0, rfl, (hslot.agree stBid hnot).trans hb0, hrw0, hsz0, hba0⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _ ⟨stBid, sblk0, rfl, hb0, _⟩
      ⟨rfl, rfl, stBid', harg, hbm, hlt, hdt, hbl, hsn, hopt, hstat, hma⟩
    injection harg with hp; injection hp with hsb _; subst hsb
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hb0
    have hblk_drop : (dropBlks m_after bs).blocks stBid = m_after.blocks stBid :=
      dropBlks_blocks_not_mem _ _ hnot
    exact ⟨rfl, rfl, stBid, rfl, hbm.dropBlks_step hslot hnot,
      fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hblk_drop]; exact hlt i hi,
      fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hblk_drop]; exact hdt i hi,
      fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hblk_drop]; exact hbl i hi,
      by rw [readVal_eq_of_blocks_eq prog.tags hblk_drop]; exact hsn,
      by rw [readVal_eq_of_blocks_eq prog.tags hblk_drop]; exact hopt,
      by rw [readVal_eq_of_blocks_eq prog.tags hblk_drop]; exact hstat,
      by rw [readVal_eq_of_blocks_eq prog.tags hblk_drop]; exact hma⟩

/-! ## 4. Function 9: `_tr_init` -/

/-- Exact byte offsets inside `internal_state` written by `_tr_init`. -/
def TrInitModByte (off : Nat) : Prop :=
  (2904 ≤ off ∧ off < 2912) ∨ (2920 ≤ off ∧ off < 2928) ∨
  (2928 ≤ off ∧ off < 2936) ∨ (2944 ≤ off ∧ off < 2952) ∨
  (2952 ≤ off ∧ off < 2960) ∨ (2968 ≤ off ∧ off < 2976) ∨
  (5936 ≤ off ∧ off < 5938) ∨ (5940 ≤ off ∧ off < 5944) ∨ (5944 ≤ off ∧ off < 5948) ∨
  InitBlockModByte off

private def trInitAnn : AnnStmt :=
  annotateCStmt {} treesTU_fn__tr_init.body

private theorem trInitAnn_erase :
    trInitAnn.erase = treesTU_fn__tr_init.body :=
  erase_annotateCStmt {} treesTU_fn__tr_init.body

private theorem trInit_untouched_field_disjoint {fld : String} {fd : FieldDesc}
    (hmem : fd ∈ internalStateSchema.fields) (hname : fd.name = fld)
    (hnf : fld ∉ (["l_desc", "d_desc", "bl_desc", "bi_buf", "bi_valid", "bi_used",
        "dyn_ltree", "dyn_dtree", "bl_tree", "opt_len", "static_len", "sym_next",
        "matches"] : List String))
    {j : Nat} (hj : j < fd.sz) : ¬ TrInitModByte (fd.off + j) := by
  subst hname
  have hdisj : ∀ f ∈ internalStateSchema.fields,
      f.name ∉ (["l_desc", "d_desc", "bl_desc", "bi_buf", "bi_valid", "bi_used",
        "dyn_ltree", "dyn_dtree", "bl_tree", "opt_len", "static_len", "sym_next",
        "matches"] : List String) →
      (f.off + f.sz ≤ 212 ∨
       (212 + 4 * 286 ≤ f.off ∧ f.off + f.sz ≤ 2504) ∨
       (2504 + 4 * 30 ≤ f.off ∧ f.off + f.sz ≤ 2748) ∨
       (2748 + 4 * 19 ≤ f.off ∧ f.off + f.sz ≤ 2904) ∨
       (2976 ≤ f.off ∧ f.off + f.sz ≤ 5900) ∨
       (5904 ≤ f.off ∧ f.off + f.sz ≤ 5912) ∨
       (5932 ≤ f.off ∧ f.off + f.sz ≤ 5936) ∨
       5948 ≤ f.off) := by decide
  have hr := hdisj fd hmem hnf
  rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
    ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega

theorem trInit_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fsi := trStaticInitSpec h userExt
    let fib := initBlockSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert
        (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fsi.spec)
        fib.spec)
      treesTU_fn__tr_init trInitAnn
      (TrInitPre prog gEnv m0 os0) (FrozenTrInitPost prog gEnv m0 os0) := by
  intro fsi fib
  have hctr_ib : (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fsi.spec)
      fib.spec).toContracts "init_block" = some fib.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply, ← show fib.spec.sym = "init_block" from fib.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_si : (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fsi.spec)
      fib.spec).toContracts "tr_static_init" = some fsi.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [fib.sym_eq]; decide),
      ← show fsi.spec.sym = "tr_static_init" from fsi.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, sPtr, stBid, rfl, rfl, ⟨sblk0, hb0, hk0, hrw0, hsz0, _⟩, htc0⟩
  have hba0 := baseAddr_mod8_of_typedCell_internalState h hb0 htc0
  obtain ⟨b_sld, _, _, _, hlu_sld, _⟩ := h.static_l_desc_prop
  obtain ⟨b_sdd, _, _, _, hlu_sdd, _⟩ := h.static_d_desc_prop
  obtain ⟨b_sbld, _, _, hlu_sbld, _⟩ := h.static_bl_desc_prop
  have hfd_dyn : treeDescSchema.field? "dyn_tree" = some ⟨"dyn_tree", 0, .ptr ctDataCTy, 8, 8⟩ := rfl
  have hfl_dyn : fieldLayout? prog.tags (.structTy "tree_desc_s") "dyn_tree" =
      some (0, .ptr ctDataCTy) := by
    rw [h.prog_tags_eq]
    exact treeDescLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem hfd_dyn).1
  have hfd_stat : treeDescSchema.field? "stat_desc" =
      some ⟨"stat_desc", 16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s"))), 8, 8⟩ := rfl
  have hfl_stat : fieldLayout? prog.tags (.structTy "tree_desc_s") "stat_desc" =
      some (16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) := by
    rw [h.prog_tags_eq]
    exact treeDescLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem hfd_stat).1
  dsimp only [treesTU_fn__tr_init, trInitAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk,
    vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  -- 1. `tr_static_init();`
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_tr_static_init ?_
  dsimp only [CTy.unqual]; rw [hctr_si]; dsimp only [CallSpec.toCallContract]
  refine ⟨fsi.sym_eq.symm, fsi.retTy_eq.symm, by rw [fsi.paramTys_eq], fsi.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append]
  have hco_si : Sem.coerceCallArgs m fsi.spec.paramTys fsi.spec.variadic [] = some [] := by
    rw [fsi.paramTys_eq, fsi.variadic_eq]; rfl
  rw [hco_si]; dsimp only; rw [fsi.pre_eq]
  refine ⟨rfl, fun rv m_si os_si hpost_si => ?_⟩
  rw [fsi.post_eq] at hpost_si
  rcases hpost_si with ⟨hmu_si, rfl, _, rfl⟩
  have hb0_si : m_si.blocks stBid = some sblk0 := (hmu_si.2 stBid).trans hb0
  -- 2. `s->l_desc.dyn_tree = s->dyn_ltree;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_treeDesc_write_ptr (v := .ptr stBid 212) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb0_si hrw0 hsz0 hba0 fd_l_desc rfl hfl_dyn rfl rfl (by decide) (by decide) (Or.inr ⟨stBid, 212, rfl⟩)
    (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hb0_si fd_dyn_ltree rfl (by decide)
      ⟨rfl, rfl, rfl, rfl⟩)
    (fun m1 hbm01 hld_dyn1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk1, hb1, hm1, _⟩ := hbm01.blkRel sblk0 hb0_si
  have hsz1_b : 5968 ≤ sblk1.size := by rw [hm1.1]; exact hsz0
  -- 3. `s->l_desc.stat_desc = &static_l_desc;`
  refine vcExprDiscard_treeDesc_write_ptr (v := .ptr b_sld 0) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb1 (hm1.2.2.1.trans hrw0) hsz1_b (by rw [hm1.2.2.2.2]; exact hba0) fd_l_desc rfl hfl_stat rfl rfl
    (by decide) (by decide) (Or.inr ⟨b_sld, 0, rfl⟩)
    (by rw [vcExprR_addrOf_mk, vcExprL_var_mk]; refine ⟨by simp [RegEnv.lookup], ?_⟩; dsimp only [List.lookup]; rw [hlu_sld]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m2 hbm12 hld_stat2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk2, hb2, hm2, _⟩ := hbm12.blkRel sblk1 hb1
  have hrw2 : sblk2.perm = .rw := hm2.2.2.1.trans (hm1.2.2.1.trans hrw0)
  have hsz2_b : 5968 ≤ sblk2.size := by rw [hm2.1]; exact hsz1_b
  have hba2 : sblk2.baseAddr.toNat % 8 = 0 := by rw [hm2.2.2.2.2, hm1.2.2.2.2]; exact hba0
  -- 4. `s->d_desc.dyn_tree = s->dyn_dtree;`
  refine vcExprDiscard_treeDesc_write_ptr (v := .ptr stBid 2504) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb2 hrw2 hsz2_b hba2 fd_d_desc rfl hfl_dyn rfl rfl (by decide) (by decide) (Or.inr ⟨stBid, 2504, rfl⟩)
    (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hb2 fd_dyn_dtree rfl (by decide)
      ⟨rfl, rfl, rfl, rfl⟩)
    (fun m3 hbm23 hdd_dyn3 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk3, hb3, hm3, _⟩ := hbm23.blkRel sblk2 hb2
  have hsz3_b : 5968 ≤ sblk3.size := by rw [hm3.1]; exact hsz2_b
  -- 5. `s->d_desc.stat_desc = &static_d_desc;`
  refine vcExprDiscard_treeDesc_write_ptr (v := .ptr b_sdd 0) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb3 (hm3.2.2.1.trans hrw2) hsz3_b (by rw [hm3.2.2.2.2]; exact hba2) fd_d_desc rfl hfl_stat rfl rfl
    (by decide) (by decide) (Or.inr ⟨b_sdd, 0, rfl⟩)
    (by rw [vcExprR_addrOf_mk, vcExprL_var_mk]; refine ⟨by simp [RegEnv.lookup], ?_⟩; dsimp only [List.lookup]; rw [hlu_sdd]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m4 hbm34 hdd_stat4 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk4, hb4, hm4, _⟩ := hbm34.blkRel sblk3 hb3
  have hrw4 : sblk4.perm = .rw := hm4.2.2.1.trans (hm3.2.2.1.trans hrw2)
  have hsz4_b : 5968 ≤ sblk4.size := by rw [hm4.1]; exact hsz3_b
  have hba4 : sblk4.baseAddr.toNat % 8 = 0 := by rw [hm4.2.2.2.2, hm3.2.2.2.2]; exact hba2
  -- 6. `s->bl_desc.dyn_tree = s->bl_tree;`
  refine vcExprDiscard_treeDesc_write_ptr (v := .ptr stBid 2748) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb4 hrw4 hsz4_b hba4 fd_bl_desc rfl hfl_dyn rfl rfl (by decide) (by decide) (Or.inr ⟨stBid, 2748, rfl⟩)
    (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hb4 fd_bl_tree rfl (by decide)
      ⟨rfl, rfl, rfl, rfl⟩)
    (fun m5 hbm45 hbld_dyn5 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk5, hb5, hm5, _⟩ := hbm45.blkRel sblk4 hb4
  have hsz5_b : 5968 ≤ sblk5.size := by rw [hm5.1]; exact hsz4_b
  -- 7. `s->bl_desc.stat_desc = &static_bl_desc;`
  refine vcExprDiscard_treeDesc_write_ptr (v := .ptr b_sbld 0) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb5 (hm5.2.2.1.trans hrw4) hsz5_b (by rw [hm5.2.2.2.2]; exact hba4) fd_bl_desc rfl hfl_stat rfl rfl
    (by decide) (by decide) (Or.inr ⟨b_sbld, 0, rfl⟩)
    (by rw [vcExprR_addrOf_mk, vcExprL_var_mk]; refine ⟨by simp [RegEnv.lookup], ?_⟩; dsimp only [List.lookup]; rw [hlu_sbld]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m6 hbm56 hbld_stat6 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk6, hb6, hm6, _⟩ := hbm56.blkRel sblk5 hb5
  have hrw6 : sblk6.perm = .rw := hm6.2.2.1.trans (hm5.2.2.1.trans hrw4)
  have hsz6_b : 5968 ≤ sblk6.size := by rw [hm6.1]; exact hsz5_b
  have hba6 : sblk6.baseAddr.toNat % 8 = 0 := by rw [hm6.2.2.2.2, hm5.2.2.2.2]; exact hba4
  -- 8. `s->bi_buf = 0;`
  refine vcExprDiscard_stField_write_int (k := .u16) (v := 0#16) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb6 hrw6 hsz6_b hba6 fd_bi_buf rfl rfl (by decide) (by decide)
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m7 hbm67 hbb7 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk7, hb7, hm7, _⟩ := hbm67.blkRel sblk6 hb6
  have hsz7_b : 5968 ≤ sblk7.size := by rw [hm7.1]; exact hsz6_b
  -- 9. `s->bi_valid = 0;`
  refine vcExprDiscard_stField_write_int (k := .i32) (v := 0#32) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb7 (hm7.2.2.1.trans hrw6) hsz7_b (by rw [hm7.2.2.2.2]; exact hba6) fd_bi_valid rfl rfl
    (by decide) (by decide) (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m8 hbm78 hbv8 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk8, hb8, hm8, _⟩ := hbm78.blkRel sblk7 hb7
  have hsz8_b : 5968 ≤ sblk8.size := by rw [hm8.1]; exact hsz7_b
  -- 10. `s->bi_used = 0;`
  refine vcExprDiscard_stField_write_int (k := .i32) (v := 0#32) h.prog_tags_eq (by simp [RegEnv.lookup])
    hb8 (hm8.2.2.1.trans (hm7.2.2.1.trans hrw6)) hsz8_b
    (by rw [hm8.2.2.2.2, hm7.2.2.2.2]; exact hba6) fd_bi_used rfl rfl
    (by decide) (by decide) (by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m9 hbm89 hbu9 => ?_)
  dsimp only; rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  obtain ⟨sblk9, hb9, hm9, _⟩ := hbm89.blkRel sblk8 hb8
  have hrw9 : sblk9.perm = .rw := hm9.2.2.1.trans (hm8.2.2.1.trans (hm7.2.2.1.trans hrw6))
  have hsz9_b : 5968 ≤ sblk9.size := by rw [hm9.1]; exact hsz8_b
  have hba9 : sblk9.baseAddr.toNat % 8 = 0 := by rw [hm9.2.2.2.2, hm8.2.2.2.2, hm7.2.2.2.2]; exact hba6
  -- 11. `init_block(s);`
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_init_block ?_
  dsimp only [CTy.unqual]; rw [hctr_ib]; dsimp only [CallSpec.toCallContract]
  refine ⟨fib.sym_eq.symm, fib.retTy_eq.symm, by rw [fib.paramTys_eq], fib.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, CTy.decay]
  have hco_ib : Sem.coerceCallArgs m9 fib.spec.paramTys fib.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr stBid 0] := by
    rw [fib.paramTys_eq, fib.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨stBid, 0, rfl⟩)
  rw [hco_ib]; dsimp only; rw [fib.pre_eq]
  refine ⟨⟨stBid, sblk9, rfl, hb9, hrw9, hsz9_b, hba9⟩, fun rv m10 os10 hpost_ib => ?_⟩
  rw [fib.post_eq] at hpost_ib
  rcases hpost_ib with ⟨rfl, hos10, stBid', harg, hbm910, hlt10, hdt10, hbl10, hsn10, hopt10, hstat10, hma10⟩
  rcases hos10.symm with rfl
  injection harg with hp; injection hp with hsb _; subst hsb
  -- Compose all 10 `BlkMut` steps
  have hbm1_10 := (((((((hbm12.trans hbm23).trans hbm34).trans hbm45).trans hbm56).trans
    hbm67).trans hbm78).trans hbm89).trans hbm910
  have hbm_si_10 : BlkMut m_si m10 stBid TrInitModByte :=
    (hbm01.trans hbm1_10).mono (fun off hoff => by
      rcases hoff with h0 | (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h9)))))))))
  have hbm0_10 : BlkMut m m10 stBid TrInitModByte :=
    ⟨Nat.le_trans hmu_si.1 hbm_si_10.nextLe,
     fun b hne => (hbm_si_10.otherEq b hne).trans (hmu_si.2 b),
     fun s0 hs0 => hbm_si_10.blkRel s0 ((hmu_si.2 stBid).trans hs0)⟩
  have hbm2_10 := ((((((hbm23.trans hbm34).trans hbm45).trans hbm56).trans hbm67).trans hbm78).trans hbm89).trans hbm910
  have hbm3_10 := (((((hbm34.trans hbm45).trans hbm56).trans hbm67).trans hbm78).trans hbm89).trans hbm910
  have hbm4_10 := ((((hbm45.trans hbm56).trans hbm67).trans hbm78).trans hbm89).trans hbm910
  have hbm5_10 := (((hbm56.trans hbm67).trans hbm78).trans hbm89).trans hbm910
  have hbm6_10 := ((hbm67.trans hbm78).trans hbm89).trans hbm910
  have hbm7_10 := (hbm78.trans hbm89).trans hbm910
  have hbm8_10 := hbm89.trans hbm910
  have hcomp := internalStateSchemaComplete_of_init h
  have hok_st : StructLayoutOK prog.tags internalStateSchema := by
    rw [h.prog_tags_eq]; exact internalStateLayoutOK
  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_int _ .u8
  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int _ .u16
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  have hsz8p : ∀ t, sizeofTy prog.tags (.ptr t) = 8 := fun _ => sizeofTy_ptr _ _
  have hreadNat : ∀ (fld : String) (fd : FieldDesc) (k : IntKind),
      internalStateSchema.field? fld = some fd → fd.ty.unqual = .int k →
      Sem.readVal prog.tags m10 stBid (Int64.ofNat fd.off) (.int k) = some (.int k 0) →
      readNatField? prog.tags m10 (.ptr stBid 0) "internal_state" fld = some 0 := by
    intro fld fd k hfd hku hrv
    unfold readNatField? readField?
    have hfl : fieldLayout? prog.tags (.structTy "internal_state") fld = some (fd.off, fd.ty) := by
      change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
      rw [h.prog_tags_eq, ← (StructSchema.field?_mem hfd).2]
      exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
    simp only [hfl, bind, Option.bind]
    have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
      rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
    rw [hoff_eq]
    have hrv_fd : Sem.readVal prog.tags m10 stBid (Int64.ofNat fd.off) fd.ty = some (.int k 0) := by
      unfold Sem.readVal at hrv ⊢; rw [hku]; exact hrv
    rw [hrv_fd]
    cases k <;> simp [IntKind.signed]
  dsimp only [SymState.exitBlock, SymState.exitFn, fd_l_desc, fd_d_desc, fd_bl_desc,
    fd_bi_buf, fd_bi_valid, fd_bi_used, IntKind.bytes] at *
  simp only [List.length_nil, Nat.sub_self, List.drop_zero,
    List.take_zero, List.map_nil, freeStack_nil]
  refine ⟨⟨rfl, rfl, hbm0_10.libGlobalsOk hb0 hk0 hlib, .ptr stBid 0, stBid, rfl, rfl,
      hbm0_10.to_framePreserved, hbm0_10.to_stackPostPreserved hb0 hk0, hbm0_10.to_noHeapLeak hb0,
      fun fld hnf => hbm0_10.readField?_unchanged hok_st hcomp hb0
        (fun fd hmem hnm j hj => trInit_untouched_field_disjoint hmem hnm hnf hj),
      ⟨b_sld, b_sdd, b_sbld, hlu_sld, hlu_sdd, hlu_sbld, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlt10, hdt10, hbl10,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    .ptr stBid 0, stBid, rfl, rfl, hbm0_10.to_localEffect hb0⟩
  · -- 2904: l_desc.dyn_tree
    rw [hbm1_10.readVal_unchanged hb1 (fun j hj => by
      rw [hsz8p] at hj; dsimp only [IntKind.bits, InitBlockModByte]
      rw [show (Int64.toInt 2904).toNat = 2904 by decide]
      intro hc; rcases hc with (((((((h | h) | h) | h) | h) | h) | h) | h) |
        (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)]
    exact hld_dyn1 _ _ rfl
  · -- 2920: l_desc.stat_desc
    rw [hbm2_10.readVal_unchanged hb2 (fun j hj => by
      rw [hsz8p] at hj; dsimp only [IntKind.bits, InitBlockModByte]
      rw [show (Int64.toInt 2920).toNat = 2920 by decide]
      intro hc; rcases hc with ((((((h | h) | h) | h) | h) | h) | h) |
        (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)]
    exact hld_stat2 _ _ rfl
  · -- 2928: d_desc.dyn_tree
    rw [hbm3_10.readVal_unchanged hb3 (fun j hj => by
      rw [hsz8p] at hj; dsimp only [IntKind.bits, InitBlockModByte]
      rw [show (Int64.toInt 2928).toNat = 2928 by decide]
      intro hc; rcases hc with (((((h | h) | h) | h) | h) | h) |
        (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)]
    exact hdd_dyn3 _ _ rfl
  · -- 2944: d_desc.stat_desc
    rw [hbm4_10.readVal_unchanged hb4 (fun j hj => by
      rw [hsz8p] at hj; dsimp only [IntKind.bits, InitBlockModByte]
      rw [show (Int64.toInt 2944).toNat = 2944 by decide]
      intro hc; rcases hc with ((((h | h) | h) | h) | h) |
        (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)]
    exact hdd_stat4 _ _ rfl
  · -- 2952: bl_desc.dyn_tree
    rw [hbm5_10.readVal_unchanged hb5 (fun j hj => by
      rw [hsz8p] at hj; dsimp only [IntKind.bits, InitBlockModByte]
      rw [show (Int64.toInt 2952).toNat = 2952 by decide]
      intro hc; rcases hc with (((h | h) | h) | h) |
        (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)]
    exact hbld_dyn5 _ _ rfl
  · -- 2968: bl_desc.stat_desc
    rw [hbm6_10.readVal_unchanged hb6 (fun j hj => by
      rw [hsz8p] at hj; dsimp only [IntKind.bits, InitBlockModByte]
      rw [show (Int64.toInt 2968).toNat = 2968 by decide]
      intro hc; rcases hc with ((h | h) | h) |
        (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)]
    exact hbld_stat6 _ _ rfl
  · -- 2912 unchanged
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz4] at hj; dsimp only [TrInitModByte, InitBlockModByte]
      rw [show (Int64.toInt 2912).toNat = 2912 by decide]
      intro hc; rcases hc with (h | h | h | h | h | h | h | h | h |
        ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)
  · -- 2936 unchanged
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz4] at hj; dsimp only [TrInitModByte, InitBlockModByte]
      rw [show (Int64.toInt 2936).toNat = 2936 by decide]
      intro hc; rcases hc with (h | h | h | h | h | h | h | h | h |
        ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)
  · -- 2960 unchanged
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz4] at hj; dsimp only [TrInitModByte, InitBlockModByte]
      rw [show (Int64.toInt 2960).toNat = 2960 by decide]
      intro hc; rcases hc with (h | h | h | h | h | h | h | h | h |
        ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | h | h | h | h) <;> omega)
  · -- bi_buf = 0
    refine hreadNat "bi_buf" _ .u16 fd_bi_buf rfl ?_
    rw [hbm7_10.readVal_unchanged hb7 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt 5936 (by decide), Int.toNat_natCast]
      rintro ((⟨_, _⟩ | ⟨_, _⟩) |
        ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)]
    exact hbb7
  · -- bi_valid = 0
    refine hreadNat "bi_valid" _ .i32 fd_bi_valid rfl ?_
    rw [hbm8_10.readVal_unchanged hb8 (fun j hj => by
      rw [hsz4] at hj; rw [int64_ofNat_toInt 5940 (by decide), Int.toNat_natCast]
      rintro (⟨_, _⟩ |
        ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)]
    exact hbv8
  · -- bi_used = 0
    refine hreadNat "bi_used" _ .i32 fd_bi_used rfl ?_
    rw [hbm910.readVal_unchanged hb9 (fun j hj => by
      rw [hsz4] at hj; rw [int64_ofNat_toInt 5944 (by decide), Int.toNat_natCast]
      rintro (⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)]
    exact hbu9
  · exact hreadNat "sym_next" _ .u32 fd_sym_next rfl hsn10
  · exact hreadNat "opt_len" _ .u64 fd_opt_len rfl hopt10
  · exact hreadNat "static_len" _ .u64 fd_static_len rfl hstat10
  · exact hreadNat "matches" _ .u32 fd_matches rfl hma10
  · -- dyn_ltree[0..572].Len unchanged
    intro i hi
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (212 + 4 * i + 2) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)
  · -- dyn_ltree[286..572].Freq unchanged
    intro i hi1 hi2
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (212 + 4 * i) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)
  · -- dyn_dtree[0..60].Len unchanged
    intro i hi
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (2504 + 4 * i + 2) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)
  · -- dyn_dtree[30..60].Freq unchanged
    intro i hi1 hi2
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (2504 + 4 * i) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)
  · -- bl_tree[0..38].Len unchanged
    intro i hi
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (2748 + 4 * i + 2) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)
  · -- bl_tree[19..38].Freq unchanged
    intro i hi1 hi2
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (2748 + 4 * i) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)
  · -- bl_count[0..15] unchanged
    intro i hi
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz2] at hj; rw [int64_ofNat_toInt (2976 + 2 * i) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)
  · -- depth[0..572] unchanged
    intro i hi
    exact hbm0_10.readVal_unchanged hb0 (fun j hj => by
      rw [hsz1] at hj; rw [int64_ofNat_toInt (5308 + i) (by omega), Int.toNat_natCast]
      rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨k, hk, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega)

noncomputable def trInitSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn__tr_init (TrInitPre prog gEnv m0 os0) (FrozenTrInitPost prog gEnv m0 os0) := by
  let fsi := trStaticInitSpec h userExt
  let fib := initBlockSpec h userExt
  refine FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fsi.spec)
      fib.spec)
    treesTU_fn__tr_init trInitAnn
    (TrInitPre prog gEnv m0 os0) (FrozenTrInitPost prog gEnv m0 os0)
    h.prog_fns__tr_init trInitAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_init] at hp; subst hp; rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    ?heff ?hext ?hpre ?hdrop (trInit_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot ⟨_, sPtr, stBid, rfl, rfl, ⟨sblk0, hb0, _⟩, _⟩
      ⟨_, sPtr', stBid', harg, rfl, heff⟩
    injection harg with h1; injection h1 with hsb _; subst hsb
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hb0
    exact ⟨[], fun b => b = stBid, fun _ => False, fun _ => False,
      heff, fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => hnot (h ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨⟨rfl, rfl, hlib1', _, stBid, harg, rfl, hfp, hsp, hnhl, hunf, hdescs,
        hmc1, hmc2, hmc3, hbb, hbv, hbu, hsn, hopt, hstat, hma, hlt, hdt, hbl,
        hll, hltail, hdl, hdtail, hbll, hbltail, hblc, hdp⟩, _, stBid', harg', rfl, heff⟩
    have hst_out : m2.blocks stBid = m1.blocks stBid := hblks stBid
    refine ⟨⟨rfl, rfl, LibGlobalsOk.congr_blocks hblks hlib1', .ptr stBid 0, stBid, harg, rfl,
        FramePreserved.congr_blocks_right hblks hfp,
        StackPostPreserved.congr_blocks_right hnb hblks hsp,
        NoHeapLeak.congr_blocks_right hblks hnhl,
        fun fld hnf => (readField?_congr_block prog.tags hst_out).trans (hunf fld hnf),
        ?_,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans hmc1,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans hmc2,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans hmc3,
        (readNatField?_congr_block prog.tags hst_out).trans hbb,
        (readNatField?_congr_block prog.tags hst_out).trans hbv,
        (readNatField?_congr_block prog.tags hst_out).trans hbu,
        (readNatField?_congr_block prog.tags hst_out).trans hsn,
        (readNatField?_congr_block prog.tags hst_out).trans hopt,
        (readNatField?_congr_block prog.tags hst_out).trans hstat,
        (readNatField?_congr_block prog.tags hst_out).trans hma,
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hlt i hi),
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hdt i hi),
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hbl i hi),
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hll i hi),
        fun i h1 h2 => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hltail i h1 h2),
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hdl i hi),
        fun i h1 h2 => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hdtail i h1 h2),
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hbll i hi),
        fun i h1 h2 => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hbltail i h1 h2),
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hblc i hi),
        fun i hi => (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans (hdp i hi)⟩,
      .ptr stBid' 0, stBid', harg', rfl, localEffect_of_mem_ext heff hnb hblks⟩
    · rcases hdescs with ⟨b1, b2, b3, l1, l2, l3, r1, r2, r3, r4, r5, r6⟩
      exact ⟨b1, b2, b3, l1, l2, l3,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans r1,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans r2,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans r3,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans r4,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans r5,
        (readVal_eq_of_blocks_eq prog.tags hst_out _ _).trans r6⟩
  case hpre =>
    rintro m_clean m os args bs hslot ⟨hlib, sPtr, stBid, rfl, rfl, ⟨sblk0, hb0, hk0, hrw0, hsz0, hal0⟩, htc0⟩
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hb0
    have hst_eq := hslot.agree stBid hnot
    refine ⟨hslot.libGlobalsOk hlib,
      .ptr stBid 0, stBid, rfl, rfl, ⟨sblk0, hst_eq.trans hb0, hk0, hrw0, hsz0, hal0⟩, ?_⟩
    rcases htc0 with ⟨b', off', blk', hptr, hb', hp', hin', hal'⟩
    injection hptr with hbeq hoeq; subst hbeq; subst hoeq
    exact ⟨stBid, 0, blk', rfl, hst_eq.trans hb', hp', hin', hal'⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _ ⟨hlib, sPtr, stBid, rfl, rfl, ⟨sblk0, hb0, _⟩, _⟩
      ⟨⟨rfl, rfl, hlib', _, stBid', harg, rfl, hfp, hsp, hnhl, hunf, hdescs,
        hmc1, hmc2, hmc3, hbb, hbv, hbu, hsn, hopt, hstat, hma, hlt, hdt, hbl,
        hll, hltail, hdl, hdtail, hbll, hbltail, hblc, hdp⟩, _, stBid'', harg', rfl, heff⟩
    injection harg with h1; injection h1 with hsb _; subst hsb
    injection harg' with h2; injection h2 with hsb' _; subst hsb'
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hb0
    have hst_in : m.blocks stBid = m_clean.blocks stBid := hslot.agree stBid hnot
    have hst_drop : (dropBlks m_after bs).blocks stBid = m_after.blocks stBid :=
      dropBlks_blocks_not_mem _ _ hnot
    have hlib_drop : LibGlobalsOk prog gEnv m0 os0 (dropBlks m_after bs) os' :=
      hslot.drop_libGlobalsOk hlib hlib'
    have hnhl_drop : NoHeapLeak m_clean (dropBlks m_after bs) (fun _ => False) :=
      hslot.drop_noHeapLeak hnhl
    refine ⟨⟨rfl, rfl, hlib_drop, .ptr stBid 0, stBid, rfl, rfl,
        FramePreserved.dropBlks_step hslot hfp,
        StackPostPreserved.dropBlks_step hslot hsp,
        hnhl_drop,
        fun fld hnf => by
          rw [readField?_congr_block prog.tags hst_drop, hunf fld hnf,
            readField?_congr_block prog.tags hst_in],
        ?_,
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hmc1, readVal_eq_of_blocks_eq prog.tags hst_in],
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hmc2, readVal_eq_of_blocks_eq prog.tags hst_in],
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hmc3, readVal_eq_of_blocks_eq prog.tags hst_in],
        by rw [readNatField?_congr_block prog.tags hst_drop]; exact hbb,
        by rw [readNatField?_congr_block prog.tags hst_drop]; exact hbv,
        by rw [readNatField?_congr_block prog.tags hst_drop]; exact hbu,
        by rw [readNatField?_congr_block prog.tags hst_drop]; exact hsn,
        by rw [readNatField?_congr_block prog.tags hst_drop]; exact hopt,
        by rw [readNatField?_congr_block prog.tags hst_drop]; exact hstat,
        by rw [readNatField?_congr_block prog.tags hst_drop]; exact hma,
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact hlt i hi,
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact hdt i hi,
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact hbl i hi,
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hll i hi, readVal_eq_of_blocks_eq prog.tags hst_in],
        fun i h1 h2 => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hltail i h1 h2, readVal_eq_of_blocks_eq prog.tags hst_in],
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hdl i hi, readVal_eq_of_blocks_eq prog.tags hst_in],
        fun i h1 h2 => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hdtail i h1 h2, readVal_eq_of_blocks_eq prog.tags hst_in],
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hbll i hi, readVal_eq_of_blocks_eq prog.tags hst_in],
        fun i h1 h2 => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hbltail i h1 h2, readVal_eq_of_blocks_eq prog.tags hst_in],
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hblc i hi, readVal_eq_of_blocks_eq prog.tags hst_in],
        fun i hi => by rw [readVal_eq_of_blocks_eq prog.tags hst_drop, hdp i hi, readVal_eq_of_blocks_eq prog.tags hst_in]⟩,
      .ptr stBid 0, stBid, rfl, rfl, heff.post_drop hslot (fun _ _ h => h)⟩
    · rcases hdescs with ⟨b1, b2, b3, l1, l2, l3, r1, r2, r3, r4, r5, r6⟩
      exact ⟨b1, b2, b3, l1, l2, l3,
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact r1,
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact r2,
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact r3,
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact r4,
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact r5,
        by rw [readVal_eq_of_blocks_eq prog.tags hst_drop]; exact r6⟩

/-! ### Extra Array Write & `smaller` Helpers for Tree Builders -/

/-- General integer write-to-`BlkMut` allowing any source integer kind `k'` (used by `++`/`--` on `ush`/`uch`). -/
theorem writeVal_int_blkMut_any {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Nat} {ty : CTy} {k k' : IntKind} {v : Val} {iv : Int}
    (hnc : ty.isConst = false) (hk : ty.unqual = .int k)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % k.align = 0) (hoff_al : off % k.align = 0)
    (hoff_sz : off + k.bytes ≤ blk.size) (hoff_lt : off < 2 ^ 63)
    (hvi : Sem.valAsInt? v = some (k', iv)) :
    ∃ m', Sem.writeVal m b (Int64.ofNat off) ty v = some m' ∧
      BlkMut m m' b (fun i => off ≤ i ∧ i < off + k.bytes) ∧
      Sem.readVal tags m' b (Int64.ofNat off) (.int k) = some (.int k (BitVec.ofInt k.bits iv)) := by
  have hti := int64_ofNat_toInt off hoff_lt
  have hal_pos : 0 < k.align := by cases k <;> decide
  have hal : Mem.isAligned blk (Int64.ofNat off) k.align = true :=
    isAligned_of_dvd hal_pos hba hoff_al hoff_lt
  have hin : Mem.inBounds blk (Int64.ofNat off) k.bytes = true := by
    unfold Mem.inBounds; rw [hti, Int.toNat_natCast]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  let bv : BitVec k.bits := BitVec.ofInt k.bits iv
  have hin2 : Mem.inBounds blk (Int64.ofNat off) (Mem.encodeInt k bv).length = true := by
    simpa [encodeInt_length] using hin
  obtain ⟨m', hwb⟩ := writeBytes_eq_some hb hrw hin2
  have hwr : Sem.writeVal m b (Int64.ofNat off) ty v = some m' := by
    unfold Sem.writeVal
    simp only [hnc, Bool.not_false, guard_true, hb, hk, CTy.unqual, CTy.intKind?, hal, hvi,
      bind, Option.bind]
    exact hwb
  have hbm : BlkMut m m' b (fun i => off ≤ i ∧ i < off + k.bytes) := by
    refine ⟨Nat.le_of_eq (writeBytes_nextBlock hwb).symm, fun x hne => writeBytes_blocks_ne hwb hne, fun s0 hs0 => ?_⟩
    rw [hb, Option.some.injEq] at hs0; subst s0
    refine ⟨_, writeBytes_blocks_eq hb hwb, BlockMetaEq.refl blk, fun i hnot => ?_⟩
    dsimp only
    rw [hti, Int.toNat_natCast, encodeInt_length, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hrd : Sem.readVal tags m' b (Int64.ofNat off) (.int k) = some (.int k bv) := by
    have hwr0 : Sem.writeVal m b (Int64.ofNat off) (.int k) (.int k bv) = some m' := by
      unfold Sem.writeVal
      simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?, hal,
        Sem.valAsInt?, bind, Option.bind]
      have heq : BitVec.ofInt k.bits (if k.signed then bv.toInt else (bv.toNat : Int)) = bv := by
        cases k.signed <;> simp
      simpa [heq] using hwb
    exact readVal_writeVal_same_int tags hb hwr0
  exact ⟨m', hwr, hbm, hrd⟩

/-- Evaluate `baseExpr[idxExpr] = rhsExpr` on a scalar integer array (`bl_count`, `heap`, `depth`, `next_code`). -/
theorem vcExprDiscard_arr_write_int
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr rhsExpr : CExpr}
    {b : BlockId} {baseOff elemSz idx : Nat} {el : CTy} {k : IntKind} {v : BitVec k.bits} {blk : Block}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hnc : el.isConst = false) (hel : el.unqual = .int k)
    (hsz : sizeofTy prog.tags el = elemSz) (hszEq : elemSz = k.bytes)
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % k.align = 0) (hoff_al : (baseOff + elemSz * idx) % k.align = 0)
    (hbounds : baseOff + elemSz * idx + elemSz ≤ blk.size)
    (hlim : baseOff + elemSz * idx < 2 ^ 63)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhsExpr fun rv _ s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧ Sem.castVal s.mem el rv = some (.int k v))
    (hk : ∀ m',
      BlkMut s.mem m' b (fun i => baseOff + elemSz * idx ≤ i ∧ i < baseOff + elemSz * idx + k.bytes) →
      Sem.readVal prog.tags m' b (Int64.ofNat (baseOff + elemSz * idx)) (.int k) = some (.int k v) →
      K { s with mem := m' } [] [(b, Int64.ofNat (baseOff + elemSz * idx), k.bytes)])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.index baseExpr idxExpr) rhsExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  dsimp only at hb
  subst hszEq
  have hpos : 1 ≤ k.bytes := by cases k <;> decide
  rw [vcExprDiscard_assign_index_mk]
  refine vcExprL_arr_elem hsz hpos hb (by omega) hlim hbase hidx ?_
  have hnotAgg : isAggTy el = false := by unfold isAggTy; dsimp only; rw [hel]
  rw [hnotAgg]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, hcast⟩
  unfold vcAssignPlaceFinish
  rw [hsz]
  refine ⟨⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_castVal hcast ?_
  refine ⟨by unfold ValScalarTyped; rw [hel]; exact ⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := el) v
    hnc hel hb hrw hba hoff_al (by omega) hlim
  rw [hwr]
  exact hk m' hbm hrd

/-- Evaluate `smaller(tree, e1, e2, s->depth)` to `Val.int .i32 (if smallerNat freq dep idx1 idx2 then 1 else 0)`. -/
theorem vcExprR_smaller
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {e1 e2 : CExpr}
    {stBid tBid : BlockId} {tOff treeN idx1 idx2 : Nat} {sblk tblk : Block}
    {freq dep : Nat → Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs_lu : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (ht_lu : s.regs.lookup "tree" = some (.ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy))
    (hsb : s.mem.blocks stBid = some sblk) (hsz_st : 5968 ≤ sblk.size)
    (htb : s.mem.blocks tBid = some tblk) (hsz_t : tOff + 4 * treeN ≤ tblk.size) (htlim : tOff + 4 * treeN < 2 ^ 63)
    (hi1 : idx1 < treeN) (hi2 : idx2 < treeN) (htN : treeN ≤ 573)
    (hf1 : freq idx1 < 65536) (hf2 : freq idx2 < 65536)
    (hd1 : dep idx1 < 256) (hd2 : dep idx2 < 256)
    (hrf1 : Sem.readVal prog.tags s.mem tBid (Int64.ofNat (tOff + 4 * idx1)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (freq idx1))))
    (hrf2 : Sem.readVal prog.tags s.mem tBid (Int64.ofNat (tOff + 4 * idx2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (freq idx2))))
    (hrd1 : Sem.readVal prog.tags s.mem stBid (Int64.ofNat (5308 + idx1)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 (dep idx1))))
    (hrd2 : Sem.readVal prog.tags s.mem stBid (Int64.ofNat (5308 + idx2)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 (dep idx2))))
    (he1 : vcExprR prog cfg contracts baseEnv s [] [] e1 fun iv _ s' mv mh =>
      s' = s ∧ mv = [] ∧ mh = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx1 : Int))
    (he2 : vcExprR prog cfg contracts baseEnv s [] [] e2 fun iv _ s' mv mh =>
      s' = s ∧ mv = [] ∧ mh = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx2 : Int))
    (hk : K (.int .i32 (if smallerNat freq dep idx1 idx2 then 1 else 0)) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.paren (.logOr
        (.binary .lt (.member (.member (.index (.var "tree") e1) "fc") "freq")
                     (.member (.member (.index (.var "tree") e2) "fc") "freq"))
        (.paren (.logAnd
          (.binary .eq (.member (.member (.index (.var "tree") e1) "fc") "freq")
                       (.member (.member (.index (.var "tree") e2) "fc") "freq"))
          (.binary .le (.index (.arrow (.var "s") "depth") e1)
                       (.index (.arrow (.var "s") "depth") e2)))))) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [htags]; exact sizeofTy_ct_data_s
  have hsz_u8 : sizeofTy prog.tags (.typedef "uch" (.int .u8)) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  have htree_r : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] [] (.var "tree")
      (fun p pty s1 mv1 mh1 => p = .ptr tBid (Int64.ofNat tOff) ∧ pty.unqual = .ptr ctDataCTy ∧
        s1 = { regs := r, stack := stk, mem := m, os := os } ∧ mv1 = [] ∧ mh1 = []) := by
    rw [vcExprR_var_mk, ht_lu, vcVarCont_some]
    exact ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl, rfl⟩
  have hf1_n : @BitVec.toNat IntKind.u16.bits (BitVec.ofNat 16 (freq idx1)) = freq idx1 := by
    change (BitVec.ofNat 16 (freq idx1)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hf1
  have hf2_n : @BitVec.toNat IntKind.u16.bits (BitVec.ofNat 16 (freq idx2)) = freq idx2 := by
    change (BitVec.ofNat 16 (freq idx2)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hf2
  have hd1_n : @BitVec.toNat IntKind.u8.bits (BitVec.ofNat 8 (dep idx1)) = dep idx1 := by
    change (BitVec.ofNat 8 (dep idx1)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd1
  have hd2_n : @BitVec.toNat IntKind.u8.bits (BitVec.ofNat 8 (dep idx2)) = dep idx2 := by
    change (BitVec.ofNat 8 (dep idx2)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd2
  have hbi_f1 : (BitVec.ofInt IntKind.i32.bits (freq idx1 : Int)).toInt = (freq idx1 : Int) := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbi_f2 : (BitVec.ofInt IntKind.i32.bits (freq idx2 : Int)).toInt = (freq idx2 : Int) := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbi_d1 : (BitVec.ofInt IntKind.i32.bits (dep idx1 : Int)).toInt = (dep idx1 : Int) := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbi_d2 : (BitVec.ofInt IntKind.i32.bits (dep idx2 : Int)).toInt = (dep idx2 : Int) := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbranch1 : ∀ {Kt Kf : Prop}, Kt → vcBranch (.int .i32 1) Kt Kf :=
    fun h => ⟨fun _ => h, fun hc => False.elim (hc (by decide))⟩
  have hbranch0 : ∀ {Kt Kf : Prop}, Kf → vcBranch (.int .i32 0) Kt Kf :=
    fun h => ⟨fun hc => False.elim (hc rfl), fun _ => h⟩
  rw [vcExprR_paren_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  refine vcExprR_ctData_read (el := ctDataCTy) htags rfl hsz_ct htb (by omega) (by omega)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) htree_r he1 hrf1 ?_
  refine vcExprR_ctData_read (el := ctDataCTy) htags rfl hsz_ct htb (by omega) (by omega)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) htree_r he2 hrf2 ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
  rw [show IntKind.usualArith .u16 .u16 = .i32 from rfl]
  simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show IntKind.i32.signed = true from rfl, hf1_n, hf2_n, hbi_f1, hbi_f2]
  refine ⟨trivial, ?_⟩
  by_cases hlt : freq idx1 < freq idx2
  · rw [cmpOrd_lt_true (by omega : (freq idx1 : Int) < (freq idx2 : Int)), ite_eq_left (rfl : true = true)]
    apply hbranch1
    have hsm : smallerNat freq dep idx1 idx2 = true := by
      unfold smallerNat; simp [hlt]
    simpa [hsm] using hk
  · rw [cmpOrd_lt_false (by omega : ¬ (freq idx1 : Int) < (freq idx2 : Int)), ite_eq_right Bool.false_ne_true]
    apply hbranch0
    rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
    refine vcExprR_ctData_read (el := ctDataCTy) htags rfl hsz_ct htb (by omega) (by omega)
      (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) htree_r he1 hrf1 ?_
    refine vcExprR_ctData_read (el := ctDataCTy) htags rfl hsz_ct htb (by omega) (by omega)
      (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) htree_r he2 hrf2 ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
    rw [show IntKind.usualArith .u16 .u16 = .i32 from rfl]
    simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show IntKind.i32.signed = true from rfl, hf1_n, hf2_n, hbi_f1, hbi_f2]
    refine ⟨trivial, ?_⟩
    by_cases heq : freq idx1 = freq idx2
    · rw [cmpOrd_eq_true (by omega : (freq idx1 : Int) = (freq idx2 : Int)), ite_eq_left (rfl : true = true)]
      apply hbranch1
      rw [vcExprR_binary_mk]
      refine vcExprR_arr_elem (el := .typedef "uch" (.int .u8)) (elemSz := 1) rfl hsz_u8 (by decide)
        hsb (by dsimp only [fd_depth]; omega) (by dsimp only [fd_depth]; omega)
        (vcExprR_arrow_array htags hs_lu hsb fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
        he1 (by simpa [Nat.one_mul] using hrd1) ?_
      refine vcExprR_arr_elem (el := .typedef "uch" (.int .u8)) (elemSz := 1) rfl hsz_u8 (by decide)
        hsb (by dsimp only [fd_depth]; omega) (by dsimp only [fd_depth]; omega)
        (vcExprR_arrow_array htags hs_lu hsb fd_depth rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
        he2 (by simpa [Nat.one_mul] using hrd2) ?_
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
      rw [show IntKind.usualArith .u8 .u8 = .i32 from rfl]
      simp only [show IntKind.u8.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
        show IntKind.i32.signed = true from rfl, hd1_n, hd2_n, hbi_d1, hbi_d2]
      refine ⟨trivial, ?_⟩
      by_cases hle : dep idx1 ≤ dep idx2
      · rw [cmpOrd_le_true (by omega : (dep idx1 : Int) ≤ (dep idx2 : Int)), ite_eq_left (rfl : true = true)]
        apply hbranch1; apply hbranch1
        have hsm : smallerNat freq dep idx1 idx2 = true := by
          unfold smallerNat; simp [heq, hle]
        simpa [hsm] using hk
      · rw [cmpOrd_le_false (by omega : ¬ (dep idx1 : Int) ≤ (dep idx2 : Int)), ite_eq_right Bool.false_ne_true]
        apply hbranch0; apply hbranch0
        have hsm : smallerNat freq dep idx1 idx2 = false := by
          unfold smallerNat; simp [heq, hle]
        simpa [hsm] using hk
    · rw [cmpOrd_eq_false (by omega : (freq idx1 : Int) ≠ (freq idx2 : Int)), ite_eq_right Bool.false_ne_true]
      apply hbranch0; apply hbranch0
      have hsm : smallerNat freq dep idx1 idx2 = false := by
        unfold smallerNat; simp [hlt, heq]
      simpa [hsm] using hk

/-! ## 5. Function 10: `gen_codes` -/

def GenCodesPre (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (tBid blBid : BlockId) (tOff blOff maxCode : Nat) (tblk blblk : Block)
    (blFn lenFn : Nat → Nat),
    args = [.ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode),
            .ptr blBid (Int64.ofNat blOff)] ∧
    maxCode < 286 ∧
    m.blocks tBid = some tblk ∧ tblk.perm = .rw ∧ tblk.baseAddr.toNat % 2 = 0 ∧
    tOff % 2 = 0 ∧ tOff + 4 * (maxCode + 1) ≤ tblk.size ∧ tOff + 4 * (maxCode + 1) < 2 ^ 63 ∧
    m.blocks blBid = some blblk ∧ blblk.baseAddr.toNat % 2 = 0 ∧
    blOff % 2 = 0 ∧ blOff + 32 ≤ blblk.size ∧ blOff + 32 < 2 ^ 63 ∧
    (tBid ≠ blBid ∨ tOff + 4 * (maxCode + 1) ≤ blOff ∨ blOff + 32 ≤ tOff) ∧
    (∀ b < 16, blFn b < 65536 ∧
      Sem.readVal prog.tags m blBid (Int64.ofNat (blOff + 2 * b)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (blFn b)))) ∧
    blFn 0 = 0 ∧ kc blFn MAX_BITS ≤ 2 ^ MAX_BITS ∧
    (∀ i ≤ maxCode, lenFn i ≤ MAX_BITS ∧
      Sem.readVal prog.tags m tBid (Int64.ofNat (tOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
    (∀ b, 1 ≤ b → b ≤ MAX_BITS → countBefore lenFn b (maxCode + 1) ≤ blFn b)

def GenCodesPost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (tBid blBid : BlockId) (tOff blOff maxCode : Nat) (lenFn : Nat → Nat),
    args = [.ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode),
            .ptr blBid (Int64.ofNat blOff)] ∧
    maxCode < 286 ∧ tOff < 2 ^ 63 ∧
    (∀ i ≤ maxCode, lenFn i ≤ MAX_BITS ∧
      Sem.readVal prog.tags m tBid (Int64.ofNat (tOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
    BlkMut m m' tBid (fun off => ∃ i ≤ maxCode, lenFn i ≠ 0 ∧ tOff + 4 * i ≤ off ∧ off < tOff + 4 * i + 2) ∧
    (∀ i ≤ maxCode, lenFn i ≠ 0 →
      ∃ c : Nat, c < 2 ^ (lenFn i) ∧
        Sem.readVal prog.tags m' tBid (Int64.ofNat (tOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c)))

private def genCodesLoop0Ann (prog : Prog) : LoopAnn where
  inv := fun s0 meas s1 =>
    ∃ (tBid blBid ncBid : BlockId) (tOff blOff maxCode bits : Nat)
      (tblk blblk ncblk : Block) (blFn lenFn : Nat → Nat),
      1 ≤ bits ∧ bits ≤ 16 ∧ meas = 16 - bits ∧
      s0.regs.lookup "tree" = some (.ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy) ∧
      s0.regs.lookup "max_code" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32) ∧
      s0.regs.lookup "bl_count" = some (.ptr blBid (Int64.ofNat blOff), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))) ∧
      s0.stack = [("next_code", ncBid, .array (.typedef "ush" (.int .u16)) (some 16))] ∧
      s1.stack = s0.stack ∧ s1.os = s0.os ∧
      s1.regs = [("n", .undef, .int .i32),
                 ("bits", .int .i32 (BitVec.ofInt IntKind.i32.bits bits), .int .i32),
                 ("code", .int .u32 (BitVec.ofNat IntKind.u32.bits (nextCode blFn (bits - 1))), .int .u32),
                 ("bl_count", .ptr blBid (Int64.ofNat blOff), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))),
                 ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
                 ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy)] ∧
      ncBid ≠ tBid ∧ ncBid ≠ blBid ∧
      s0.mem.blocks ncBid = some ncblk ∧ ncblk.kind = .stack ∧ ncblk.perm = .rw ∧
      32 ≤ ncblk.size ∧ ncblk.baseAddr.toNat % 2 = 0 ∧
      BlkMut s0.mem s1.mem ncBid (fun off => 2 ≤ off ∧ off < 2 * bits) ∧
      maxCode < 286 ∧
      s0.mem.blocks tBid = some tblk ∧ tblk.perm = .rw ∧ tblk.baseAddr.toNat % 2 = 0 ∧
      tOff % 2 = 0 ∧ tOff + 4 * (maxCode + 1) ≤ tblk.size ∧ tOff + 4 * (maxCode + 1) < 2 ^ 63 ∧
      s0.mem.blocks blBid = some blblk ∧ blblk.baseAddr.toNat % 2 = 0 ∧
      blOff % 2 = 0 ∧ blOff + 32 ≤ blblk.size ∧ blOff + 32 < 2 ^ 63 ∧
      (tBid ≠ blBid ∨ tOff + 4 * (maxCode + 1) ≤ blOff ∨ blOff + 32 ≤ tOff) ∧
      (∀ b < 16, blFn b < 65536 ∧
        Sem.readVal prog.tags s0.mem blBid (Int64.ofNat (blOff + 2 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blFn b)))) ∧
      blFn 0 = 0 ∧ kc blFn MAX_BITS ≤ 2 ^ MAX_BITS ∧
      (∀ i ≤ maxCode, lenFn i ≤ MAX_BITS ∧
        Sem.readVal prog.tags s0.mem tBid (Int64.ofNat (tOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
      (∀ b, 1 ≤ b → b ≤ MAX_BITS → countBefore lenFn b (maxCode + 1) ≤ blFn b) ∧
      (∀ b, 1 ≤ b → b < bits →
        Sem.readVal prog.tags s1.mem ncBid (Int64.ofNat (2 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (nextCode blFn b))))
  meas := fun s1 =>
    match s1.regs.lookup "bits" with
    | some (.int .i32 bv, _) => 16 - bv.toInt.toNat
    | _ => 0

private def genCodesLoop1Ann (prog : Prog) : LoopAnn where
  inv := fun s0 meas s1 =>
    ∃ (tBid blBid ncBid : BlockId) (tOff blOff maxCode n : Nat)
      (tblk ncblk : Block) (blFn lenFn : Nat → Nat),
      n ≤ maxCode + 1 ∧ meas = maxCode + 1 - n ∧
      s0.regs.lookup "tree" = some (.ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy) ∧
      s0.regs.lookup "max_code" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32) ∧
      s0.regs.lookup "bl_count" = some (.ptr blBid (Int64.ofNat blOff), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))) ∧
      s0.stack = [("next_code", ncBid, .array (.typedef "ush" (.int .u16)) (some 16))] ∧
      s1.stack = s0.stack ∧ s1.os = s0.os ∧
      s1.regs = [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32),
                 ("bits", .int .i32 (BitVec.ofInt IntKind.i32.bits 16), .int .i32),
                 ("code", .int .u32 (BitVec.ofNat IntKind.u32.bits (nextCode blFn 15)), .int .u32),
                 ("bl_count", .ptr blBid (Int64.ofNat blOff), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))),
                 ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
                 ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy)] ∧
      ncBid ≠ tBid ∧ maxCode < 286 ∧
      s0.mem.blocks ncBid = some ncblk ∧ ncblk.kind = .stack ∧ ncblk.perm = .rw ∧
      32 ≤ ncblk.size ∧ ncblk.baseAddr.toNat % 2 = 0 ∧
      s0.mem.blocks tBid = some tblk ∧ tblk.perm = .rw ∧ tblk.baseAddr.toNat % 2 = 0 ∧
      tOff % 2 = 0 ∧ tOff + 4 * (maxCode + 1) ≤ tblk.size ∧ tOff + 4 * (maxCode + 1) < 2 ^ 63 ∧
      s0.mem.nextBlock ≤ s1.mem.nextBlock ∧
      (∀ b, b ≠ tBid → b ≠ ncBid → s1.mem.blocks b = s0.mem.blocks b) ∧
      (∃ s1t, s1.mem.blocks tBid = some s1t ∧ BlockMetaEq tblk s1t ∧
        ∀ off, ¬ (∃ i < n, lenFn i ≠ 0 ∧ tOff + 4 * i ≤ off ∧ off < tOff + 4 * i + 2) → s1t.bytes off = tblk.bytes off) ∧
      (∃ s1nc, s1.mem.blocks ncBid = some s1nc ∧ BlockMetaEq ncblk s1nc) ∧
      blFn 0 = 0 ∧ kc blFn MAX_BITS ≤ 2 ^ MAX_BITS ∧
      (∀ i ≤ maxCode, lenFn i ≤ MAX_BITS ∧
        Sem.readVal prog.tags s0.mem tBid (Int64.ofNat (tOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (lenFn i)))) ∧
      (∀ b, 1 ≤ b → b ≤ MAX_BITS → countBefore lenFn b (maxCode + 1) ≤ blFn b) ∧
      (∀ b, 1 ≤ b → b ≤ MAX_BITS →
        Sem.readVal prog.tags s1.mem ncBid (Int64.ofNat (2 * b)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (nextCode blFn b + countBefore lenFn b n)))) ∧
      (∀ i < n, lenFn i ≠ 0 →
        ∃ c : Nat, c < 2 ^ (lenFn i) ∧
          Sem.readVal prog.tags s1.mem tBid (Int64.ofNat (tOff + 4 * i)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 c)))
  meas := fun s1 =>
    match s1.regs.lookup "max_code", s1.regs.lookup "n" with
    | some (.int .i32 bvm, _), some (.int .i32 bvn, _) => bvm.toInt.toNat + 1 - bvn.toInt.toNat
    | _, _ => 0

private def genCodesAnn (prog : Prog) : AnnStmt :=
  annotateCStmt {
    stkVars := ["next_code"],
    loops := fun
      | 0 => some (genCodesLoop0Ann prog)
      | 1 => some (genCodesLoop1Ann prog)
      | _ => none } treesTU_fn_gen_codes.body

private theorem genCodesAnn_erase (prog : Prog) :
    (genCodesAnn prog).erase = treesTU_fn_gen_codes.body :=
  erase_annotateCStmt _ treesTU_fn_gen_codes.body

theorem genCodes_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    let fbr := biReverseSpec h userExt
    vcFn prog zlibPointerConfig
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbr.spec)
      treesTU_fn_gen_codes (genCodesAnn prog) (GenCodesPre prog) (GenCodesPost prog) := by
  intro fbr
  have hctr_br : (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbr.spec).toContracts
      "bi_reverse" = some fbr.spec.toCallContract := by
    rw [SpecEnv.toContracts_apply, ← show fbr.spec.sym = "bi_reverse" from fbr.sym_eq,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨tBid, blBid, tOff, blOff, maxCode, tblk, blblk, blFn, lenFn,
    rfl, hmc_lt, htb, htrw, htba, htoff_al, htoff_sz, htoff_lim,
    hblb, hblba, hbloff_al, hbloff_sz, hbloff_lim, hdisj_tb, hbl_rd, hbl0, hkc, hlen_rd, hcnt_le⟩
  have hsz_u16 : sizeofTy prog.tags (.typedef "ush" (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  have hsz_u16f : sizeofTy prog.tags (.typedef "ushf" (.typedef "ush" (.int .u16))) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  have hsz_ct : sizeofTy prog.tags ctDataCTy = 4 := by
    rw [← sizeofTy_unqual]; change sizeofTy prog.tags (.structTy "ct_data_s") = 4
    rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  dsimp only [treesTU_fn_gen_codes, genCodesAnn, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [ite_eq_left (by decide : ["next_code"].contains "next_code" = true),
    ite_eq_right (by decide : ¬ (["next_code"].contains "code" = true)),
    ite_eq_right (by decide : ¬ (["next_code"].contains "bits" = true)),
    ite_eq_right (by decide : ¬ (["next_code"].contains "n" = true)),
    ite_eq_right (by decide : ¬ (["next_code"].contains "len" = true))]
  simp only [Nat.reduceAdd]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk,
    vcDeclList_stk_none_mk]
  have hsz_arr : sizeofTy prog.tags (.array (.typedef "ush" (.int .u16)) (some 16)) = 32 := by
    rw [sizeofTy_array_some, hsz_u16]
  have hal_arr : alignofTy prog.tags (.array (.typedef "ush" (.int .u16)) (some 16)) = 2 := by
    rw [alignofTy_array, ← alignofTy_unqual]; exact alignofTy_int _ .u16
  refine ⟨by rw [hsz_arr]; decide, by rw [hal_arr]; decide, by simp [RegEnv.lookup], ?_⟩
  intro ncBid hnc_ge ncBase hnc_ba
  dsimp only
  rw [vcDeclList_nil_mk]; dsimp only
  let m1 := allocAt m ncBid hnc_ge (max 1 (sizeofTy prog.tags (.array (.typedef "ush" (.int .u16)) (some 16))))
    (max 1 (alignofTy prog.tags (.array (.typedef "ush" (.int .u16)) (some 16)))) .rw .stack ncBase
    (fun _ => .undef) (by rw [hsz_arr]; decide) (by rw [hal_arr]; decide) hnc_ba
  have hnc_ne_t : ncBid ≠ tBid := Nat.ne_of_gt (Nat.lt_of_lt_of_le (mem_lt_nextBlock htb) hnc_ge)
  have hnc_ne_bl : ncBid ≠ blBid := Nat.ne_of_gt (Nat.lt_of_lt_of_le (mem_lt_nextBlock hblb) hnc_ge)
  have hm1_nc : ∃ ncblk, m1.blocks ncBid = some ncblk ∧ ncblk.kind = .stack ∧ ncblk.perm = .rw ∧
      32 ≤ ncblk.size ∧ ncblk.baseAddr.toNat % 2 = 0 := by
    refine ⟨_, allocAt_blocks_eq .., rfl, rfl, by dsimp only; rw [hsz_arr]; decide, ?_⟩
    rw [hal_arr] at hnc_ba; simpa using hnc_ba
  obtain ⟨ncblk, hncb1, hnck1, hncrw1, hncsz1, hncba1⟩ := hm1_nc
  have hm1_other : ∀ b, b ≠ ncBid → m1.blocks b = m.blocks b :=
    fun b hne => allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne
  have hm1_t : m1.blocks tBid = some tblk := (hm1_other tBid hnc_ne_t.symm).trans htb
  have hm1_bl : m1.blocks blBid = some blblk := (hm1_other blBid hnc_ne_bl.symm).trans hblb
  -- Decls: `unsigned code = 0; int bits; int n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  unfold vcCast
  rw [show vcPureCast? (CTy.int .u32).stripConst (Sem.ofIntCast .i32 0) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits 0)) by decide]
  dsimp only
  refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, by simp [List.lookup], ⟨_, rfl⟩, fun _ hrc => ?_⟩
  subst hrc; rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, by simp [List.lookup], ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, by simp [List.lookup], ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk]
  -- Loop 0: `for (bits = 1; bits <= MAX_BITS; bits++) { code = (code + bl_count[bits - 1]) << 1; next_code[bits] = (ush)code; }`
  refine vcStmtGen_forLoop_intro ?hinit0 ?hstep0
  case hinit0 =>
    dsimp only
    rw [vcExprDiscard_assign_var_mk]
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
    rw [vcDiscardAssignStepCont_some]
    refine ⟨rfl, ?_⟩
    dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
    rw [vcCast_int_self]
    refine ⟨⟨_, rfl⟩, fun _ hr => ?_⟩
    subst hr
    simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]
    exact ⟨tBid, blBid, ncBid, tOff, blOff, maxCode, 1, tblk, blblk, ncblk, blFn, lenFn,
      by decide, by decide, by simp [genCodesLoop0Ann, RegEnv.lookup]; decide,
      by simp [RegEnv.lookup]; rfl, by simp [RegEnv.lookup], by simp [RegEnv.lookup], rfl, rfl, rfl,
      rfl, hnc_ne_t, hnc_ne_bl, hncb1, hnck1, hncrw1, hncsz1, hncba1,
      (BlkMut.refl m1 ncBid).mono (fun _ hc => False.elim hc),
      hmc_lt, hm1_t, htrw, htba, htoff_al, htoff_sz, htoff_lim,
      hm1_bl, hblba, hbloff_al, hbloff_sz, hbloff_lim, hdisj_tb,
      fun b hb => ⟨(hbl_rd b hb).1, (readVal_eq_of_blocks_eq prog.tags (hm1_other blBid hnc_ne_bl.symm) _ _).trans (hbl_rd b hb).2⟩,
      hbl0, hkc,
      fun i hi => ⟨(hlen_rd i hi).1, (readVal_eq_of_blocks_eq prog.tags (hm1_other tBid hnc_ne_t.symm) _ _).trans (hlen_rd i hi).2⟩,
      hcnt_le, fun _ h1 h2 => by omega⟩
  case hstep0 =>
    rintro mv0 s1 ⟨tBid', blBid', ncBid', tOff', blOff', maxCode', bits, tblk', blblk', ncblk', blFn', lenFn',
      hbits1, hbits16, hmv0, hlu_t, hlu_mc, hlu_bl, hstk0, hstk1, hos1, hregs1,
      hnc_t', hnc_bl', hncb0', hnck0', hncrw0', hncsz0', hncba0', hbm_nc,
      hmc_lt', htb', htrw', htba', htoff_al', htoff_sz', htoff_lim',
      hblb', hblba', hbloff_al', hbloff_sz', hbloff_lim', hdisj', hbl_rd', hbl0', hkc', hlen_rd', hcnt_le', hnc_rd⟩
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlu_t hlu_mc hlu_bl
    have htoff'_eq : tOff' = tOff := by
      have := congrArg Int64.toInt (Val.ptr.inj hlu_t.1).2
      rw [int64_ofNat_toInt tOff' (by omega), int64_ofNat_toInt tOff (by omega)] at this; omega
    have hbloff'_eq : blOff' = blOff := by
      have := congrArg Int64.toInt (Val.ptr.inj hlu_bl.1).2
      rw [int64_ofNat_toInt blOff' (by omega), int64_ofNat_toInt blOff (by omega)] at this; omega
    injection hlu_t.1 with ht_eq _; subst tBid'
    injection hlu_bl.1 with hbl_eq _; subst blBid'
    injection hstk0 with hnc_pair; injection hnc_pair with _ hnc_eq'; injection hnc_eq' with hnc_eq _; subst ncBid'
    have hmc_eq : maxCode' = maxCode := by
      injection hlu_mc.1 with _ hbv; have h1 := congrArg BitVec.toInt hbv
      simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
    subst maxCode'
    rcases s1 with ⟨r1, stk1, mCur, os1⟩
    dsimp only at hstk1 hos1 hregs1 hbm_nc hnc_rd
    subst stk1; subst os1; subst r1
    dsimp only
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
    rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    have hbits_ti : (BitVec.ofInt IntKind.i32.bits (bits : Int)).toInt = (bits : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hbits_ti, hbits_ti, show (BitVec.ofInt IntKind.i32.bits 15).toInt = 15 from rfl,
      show (BitVec.ofInt IntKind.i32.bits 15).toInt = 15 from rfl]
    have hMB : MAX_BITS = 15 := rfl
    dsimp only [vcBranch, vcTruthy]
    by_cases hle15 : bits ≤ 15
    · rw [cmpOrd_le_true (by omega : (bits : Int) ≤ 15),
        show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have hfit := nextCode_u16_fit blFn' hbl0' hkc' (bits - 1) (by omega)
      have hfit_b := nextCode_u16_fit blFn' hbl0' hkc' bits (by omega)
      have hnc_step : nextCode blFn' bits = (nextCode blFn' (bits - 1) + blFn' (bits - 1)) * 2 := by
        cases bits with | zero => omega | succ b => rfl
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
        vcExprDiscard_assign_var_mk]
      simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
      rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk,
        vcExprR_var_mk]
      simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      have hbl_cur : mCur.blocks blBid = some blblk' := (hbm_nc.otherEq blBid hnc_bl'.symm).trans hblb'
      have hbl_rd_cur : Sem.readVal prog.tags mCur blBid (Int64.ofNat (blOff' + 2 * (bits - 1))) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blFn' (bits - 1)))) := by
        rw [readVal_eq_of_blocks_eq prog.tags (hbm_nc.otherEq blBid hnc_bl'.symm)]
        exact (hbl_rd' (bits - 1) (by omega)).2
      refine vcExprR_arr_elem (el := .typedef "ushf" (.typedef "ush" (.int .u16))) (elemSz := 2)
        rfl hsz_u16f (by decide) hbl_cur (by omega) (by omega)
        (by
          rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
          exact ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl, rfl⟩)
        (by
          rw [vcExprR_binary_mk, vcExprR_var_mk]
          simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
          rw [vcExprR_lit_mk]
          unfold vcBinary vcIntBinOp
          dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum,
            IntKind.inRange, IntKind.minVal, IntKind.maxVal]
          rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
          simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hbits_ti,
            show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
          have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
          have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
          refine ⟨fun _ => by rw [hmin32, hmax32, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl,
            trivial, trivial, trivial, .i32, _, rfl, ?_⟩
          simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
          have hsub32 : BitVec.ofInt IntKind.i32.bits (bits : Int) - BitVec.ofInt IntKind.i32.bits 1 =
              BitVec.ofInt IntKind.i32.bits ((bits - 1 : Nat) : Int) := by
            have hadd : BitVec.ofInt IntKind.i32.bits ((bits - 1 : Nat) : Int) + BitVec.ofInt IntKind.i32.bits 1 =
                BitVec.ofInt IntKind.i32.bits (bits : Int) := by
              rw [← BitVec.ofInt_add]; congr 1; omega
            rw [← hadd, BitVec.add_sub_cancel]
          rw [hsub32, BitVec.toInt_ofInt]; dsimp only [IntKind.bits]
          rw [Int.bmod_eq_of_le (by omega) (by omega)])
        hbl_rd_cur ?_
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
      rw [show IntKind.usualArith .u32 .u16 = .u32 from rfl]
      simp only [show IntKind.u32.signed = false from rfl, show IntKind.u16.signed = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hc => False.elim hc, ?_⟩
      rw [vcExprR_lit_mk]
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
      rw [show IntKind.u32.promote = .u32 from rfl]
      simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
        Bool.false_eq_true, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
      refine ⟨⟨by decide, by decide⟩, List.not_mem_nil, rfl, ?_⟩
      simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
      rw [vcDiscardAssignStepCont_some]
      refine ⟨rfl, ?_⟩
      dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
        valIntNum, Sem.valAsInt?, Sem.ofIntCast]
      simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hlt1 : nextCode blFn' (bits - 1) < 2 ^ 32 := by omega
      have hlt2 : blFn' (bits - 1) < 2 ^ 16 := (hbl_rd' (bits - 1) (by omega)).1
      have hlt3 : nextCode blFn' (bits - 1) + blFn' (bits - 1) < 2 ^ 32 := by omega
      have hlt4 : nextCode blFn' bits < 2 ^ 32 := by omega
      have h1_eq : BitVec.ofInt IntKind.u32.bits ↑(@BitVec.toNat IntKind.u32.bits
          (BitVec.ofNat IntKind.u32.bits (nextCode blFn' (bits - 1)))) =
          BitVec.ofNat IntKind.u32.bits (nextCode blFn' (bits - 1)) := by
        rw [BitVec.ofInt_natCast]
        apply BitVec.eq_of_toNat_eq
        dsimp only [IntKind.bits]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
      have h2_eq : BitVec.ofInt IntKind.u32.bits ↑(@BitVec.toNat IntKind.u16.bits
          (BitVec.ofNat 16 (blFn' (bits - 1)))) =
          BitVec.ofNat IntKind.u32.bits (blFn' (bits - 1)) := by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.ofInt 32 ↑(BitVec.ofNat 16 (blFn' (bits - 1))).toNat).toNat = _
        simp [IntKind.bits, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega : blFn' (bits - 1) < 2 ^ 32)]
      rw [h1_eq, h2_eq, ← BitVec.ofNat_add]
      have hsh_eq : BitVec.ofInt IntKind.u32.bits
          ↑(BitVec.ofInt IntKind.u32.bits
              ↑(@BitVec.toNat IntKind.u32.bits
                  (BitVec.ofNat IntKind.u32.bits (nextCode blFn' (bits - 1) + blFn' (bits - 1)))) <<<
              (1 : Int).toNat).toNat =
          BitVec.ofNat IntKind.u32.bits (nextCode blFn' bits) := by
        rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
        apply BitVec.eq_of_toNat_eq
        dsimp only [IntKind.bits]
        rw [show (1 : Int).toNat = 1 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt3]
        change ((BitVec.ofNat 32 (nextCode blFn' (bits - 1) + blFn' (bits - 1))).toNat <<< 1) % 2 ^ 32 % 2 ^ 32 =
          nextCode blFn' bits % 2 ^ 32
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt3, Nat.shiftLeft_eq, Nat.pow_one, ← hnc_step,
          Nat.mod_eq_of_lt hlt4, Nat.mod_eq_of_lt hlt4]
      rw [hsh_eq]
      refine ⟨⟨_, rfl⟩, fun _ hrc => ?_⟩
      subst hrc
      simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]
      rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
      obtain ⟨ncblkCur, hncb_cur, hm_nc, _⟩ := hbm_nc.blkRel ncblk' hncb0'
      have hncsz_cur : 32 ≤ ncblkCur.size := by rw [hm_nc.1]; exact hncsz0'
      refine vcExprDiscard_arr_write_int (b := ncBid) (baseOff := 0) (elemSz := 2) (idx := bits)
        (el := .typedef "ush" (.int .u16)) (k := .u16) (v := BitVec.ofNat 16 (nextCode blFn' bits))
        rfl rfl hsz_u16 rfl hncb_cur (hm_nc.2.2.1.trans hncrw0') (by rw [hm_nc.2.2.2.2]; exact hncba0')
        (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega) (by omega) (by omega)
        (by
          rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
          rw [show (Int64.ofNat 0 : Int64) = 0 from rfl]
          simp [vcVarCont, List.lookup, vcReadHeapPlace, CTy.decay, CTy.unqual])
        (by
          rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
          simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hbits_ti)
        (by
          rw [vcExprR_cast_mk, vcExprR_var_mk]
          simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
          dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, valIntNum, Sem.valAsInt?, Sem.ofIntCast]
          simp only [show IntKind.u32.signed = false from rfl, show IntKind.u16.signed = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, trivial, trivial, ?_⟩
          apply congrArg (some ∘ Val.int .u16)
          apply BitVec.eq_of_toNat_eq
          have hlt32 : nextCode blFn' bits < 2 ^ 32 := by omega
          have hlt16 : nextCode blFn' bits < 2 ^ 16 := by omega
          dsimp only [IntKind.bits]
          simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt16])
        (fun mNext hbm_step hrd_next => ?_)
      dsimp only [SymState.exitBlock]
      simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
        List.take_zero, List.map_nil, freeStack_nil]
      rw [vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
      simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
      rw [vcIncDecVarCont_some]
      refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum, IntKind.inRange,
        IntKind.minVal, IntKind.maxVal]
      rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hbits_ti,
        show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
      have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
      have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
      rw [hmin32, hmax32, decide_eq_true (by omega), decide_eq_true (by omega)]
      refine ⟨fun _ => rfl, ?_⟩
      rw [vcCast_int_self]
      refine ⟨⟨_, rfl⟩, fun _ hrb => ?_⟩
      subst hrb
      simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]
      have hbv_succ : BitVec.ofInt IntKind.i32.bits (bits : Int) + BitVec.ofInt IntKind.i32.bits 1 =
          BitVec.ofInt IntKind.i32.bits ((bits + 1 : Nat) : Int) := by
        rw [← BitVec.ofInt_add]; push_cast; rfl
      rw [hbv_succ]
      have hmeas_next : (genCodesLoop0Ann prog).meas
          { regs := [("n", .undef, .int .i32),
                     ("bits", .int .i32 (BitVec.ofInt IntKind.i32.bits ((bits + 1 : Nat) : Int)), .int .i32),
                     ("code", .int .u32 (BitVec.ofNat IntKind.u32.bits (nextCode blFn' bits)), .int .u32),
                     ("bl_count", .ptr blBid (Int64.ofNat blOff'), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))),
                     ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
                     ("tree", .ptr tBid (Int64.ofNat tOff'), .ptr ctDataCTy)],
            stack := [("next_code", ncBid, .array (.typedef "ush" (.int .u16)) (some 16))],
            mem := mNext, os := os } = 16 - (bits + 1) := by
        simp only [genCodesLoop0Ann, RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte,
          IntKind.bits, BitVec.toInt_ofInt]
        rw [Int.bmod_eq_of_le (by omega) (by omega), Int.toNat_natCast]
      dsimp only [IntKind.bytes, IntKind.bits] at hbm_step
      have hbm_all : BlkMut m1 mNext ncBid (fun off => 2 ≤ off ∧ off < 2 * (bits + 1)) :=
        (hbm_nc.trans hbm_step).mono (fun off hoff => by rcases hoff with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      refine ⟨by rw [hmeas_next, hmv0]; omega,
        tBid, blBid, ncBid, tOff', blOff', maxCode, bits + 1, tblk', blblk', ncblk', blFn', lenFn',
        by omega, by omega, hmeas_next,
        by simp [RegEnv.lookup, htoff'_eq]; rfl, by simp [RegEnv.lookup], by simp [RegEnv.lookup, hbloff'_eq], rfl, rfl, rfl,
        by simp, hnc_t', hnc_bl', hncb0', hnck0', hncrw0', hncsz0', hncba0', hbm_all,
        hmc_lt', htb', htrw', htba', htoff_al', htoff_sz', htoff_lim',
        hblb', hblba', hbloff_al', hbloff_sz', hbloff_lim', hdisj', hbl_rd', hbl0', hkc', hlen_rd', hcnt_le',
        fun b hb1 hb2 => ?_⟩
      by_cases hbeq : b = bits
      · subst hbeq; simpa using hrd_next
      · rw [hbm_step.readVal_unchanged hncb_cur (fun j hj => by
          have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int _ .u16
          rw [hsz2] at hj; rw [int64_ofNat_toInt (2 * b) (by omega), Int.toNat_natCast]; omega)]
        exact hnc_rd b hb1 (by omega)
    · rw [cmpOrd_le_false (by omega : ¬ (bits : Int) ≤ 15),
        show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hb16 : bits = 16 := by omega
      subst hb16
      rw [vcStmtListGen_singleton_mk]
      obtain ⟨ncblk2, hncb2, hm_nc2, _⟩ := hbm_nc.blkRel ncblk' hncb0'
      have htb_cur : mCur.blocks tBid = some tblk' := (hbm_nc.otherEq tBid hnc_t'.symm).trans htb'
      refine vcStmtGen_forLoop_intro ?hinit1 ?hstep1
      case hinit1 =>
        dsimp only
        rw [vcExprDiscard_assign_var_mk]
        simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
        rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
        refine ⟨List.not_mem_nil, rfl, ?_⟩
        simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
        rw [vcDiscardAssignStepCont_some]
        refine ⟨rfl, ?_⟩
        dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
        rw [vcCast_int_self]
        refine ⟨⟨_, rfl⟩, fun _ hrn => ?_⟩
        subst hrn
        simp only [RegEnv.set, beq_self_eq_true, ↓reduceIte]
        have hmeas0 : (genCodesLoop1Ann prog).meas
            { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits 0), .int .i32),
                       ("bits", .int .i32 (BitVec.ofInt IntKind.i32.bits 16), .int .i32),
                       ("code", .int .u32 (BitVec.ofNat IntKind.u32.bits (nextCode blFn' 15)), .int .u32),
                       ("bl_count", .ptr blBid (Int64.ofNat blOff'), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))),
                       ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
                       ("tree", .ptr tBid (Int64.ofNat tOff'), .ptr ctDataCTy)],
              stack := [("next_code", ncBid, .array (.typedef "ush" (.int .u16)) (some 16))],
              mem := mCur, os := os } = maxCode + 1 - 0 := by
          simp only [genCodesLoop1Ann, RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte,
            IntKind.bits, BitVec.toInt_ofInt]
          rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega),
            Int.toNat_natCast]; rfl
        exact ⟨tBid, blBid, ncBid, tOff', blOff', maxCode, 0, tblk', ncblk2, blFn', lenFn',
          by omega, hmeas0, by simp [RegEnv.lookup], by simp [RegEnv.lookup], by simp [RegEnv.lookup],
          rfl, rfl, rfl, rfl, hnc_t', hmc_lt', hncb2, hm_nc2.2.2.2.1.trans hnck0',
          hm_nc2.2.2.1.trans hncrw0', by rw [hm_nc2.1]; exact hncsz0', by rw [hm_nc2.2.2.2.2]; exact hncba0',
          htb_cur, htrw', htba', htoff_al', htoff_sz', htoff_lim', Nat.le_refl _,
          fun _ _ _ => rfl, ⟨tblk', htb_cur, BlockMetaEq.refl tblk', fun _ _ => rfl⟩,
          ⟨ncblk2, hncb2, BlockMetaEq.refl ncblk2⟩, hbl0', hkc',
          fun i hi => ⟨(hlen_rd' i hi).1, (readVal_eq_of_blocks_eq prog.tags (hbm_nc.otherEq tBid hnc_t'.symm) _ _).trans (hlen_rd' i hi).2⟩,
          hcnt_le', fun b hb1 hb2 => by simpa [countBefore_zero] using hnc_rd b hb1 (by omega),
          fun _ hi => by omega⟩
      case hstep1 =>
        rintro mv1 s2 ⟨tBid2, blBid2, ncBid2, tOff2, blOff2, maxCode2, n, tblk2, ncblk2', blFn2, lenFn2,
          hn_le, hmv1, hlu_t2, hlu_mc2, hlu_bl2, hstk02, hstk2, hos2, hregs2,
          hnc_t2, hmc_lt2, hncb02, hnck02, hncrw02, hncsz02, hncba02,
          htb02, htrw02, htba02, htoff_al2, htoff_sz2, htoff_lim2,
          hnext_12, hother_12, ⟨s1t, hs1t, hmt_12, hbytes_t12⟩, ⟨s1nc, hs1nc, hmnc_12⟩,
          hbl0_2, hkc_2, hlen_rd2, hcnt_le2, hnc_rd2, hcode_rd2⟩
        simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlu_t2 hlu_mc2 hlu_bl2
        injection hlu_t2.1 with ht2_eq htoff2_eq; subst tBid2
        have htoff2_nat : tOff2 = tOff' := by
          have := congrArg Int64.toInt htoff2_eq
          rw [int64_ofNat_toInt tOff2 (by omega), int64_ofNat_toInt tOff' (by omega)] at this; omega
        subst tOff2
        injection hlu_bl2.1 with hbl2_eq _; subst blBid2
        injection hstk02 with hnc2_p; injection hnc2_p with _ hnc2_p2; injection hnc2_p2 with hnc2_eq _; subst ncBid2
        have hmc2_eq : maxCode2 = maxCode := by
          injection hlu_mc2.1 with _ hbv; have h1 := congrArg BitVec.toInt hbv
          simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
          rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
        subst maxCode2
        rcases s2 with ⟨r2, stk2, mLoop, os2⟩
        dsimp only at hstk2 hos2 hregs2 hnext_12 hother_12 hs1t hbytes_t12 hs1nc hnc_rd2 hcode_rd2
        subst stk2; subst os2; subst r2
        dsimp only
        rw [vcExprR_binary_mk, vcExprR_var_mk]
        simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
        refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
        rw [vcExprR_var_mk]
        simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
        refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
        unfold vcBinary vcIntBinOp
        dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
        rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
        simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        have hn_ti : (BitVec.ofInt IntKind.i32.bits (n : Int)).toInt = (n : Int) := by
          simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        have hmc_ti : (BitVec.ofInt IntKind.i32.bits (maxCode : Int)).toInt = (maxCode : Int) := by
          simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        rw [hn_ti, hn_ti, hmc_ti, hmc_ti]
        dsimp only [vcBranch, vcTruthy]
        by_cases hle_mc : n ≤ maxCode
        · rw [cmpOrd_le_true (by omega : (n : Int) ≤ (maxCode : Int)),
            show (if true = true then (1 : BV32) else 0) = 1 from rfl]
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
          have hlen_cur : Sem.readVal prog.tags mLoop tBid (Int64.ofNat (tOff' + 4 * n + 2)) (.int .u16) =
              some (.int .u16 (BitVec.ofNat 16 (lenFn2 n))) := by
            have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int _ .u16
            rw [readVal_eq_of_bytes_agree htb02 hs1t hmt_12.1 hmt_12.2.2.2.2 (fun j hj => by
              rw [hsz2] at hj; rw [int64_ofNat_toInt (tOff' + 4 * n + 2) (by omega), Int.toNat_natCast]
              exact hbytes_t12 _ (by rintro ⟨i, hi, _, h1, h2⟩; omega))]
            exact (hlen_rd2 n hle_mc).2
          have hsz_s1t : tOff' + 4 * (maxCode + 1) ≤ s1t.size := by rw [hmt_12.1]; exact htoff_sz2
          have hsz_s1nc : 32 ≤ s1nc.size := by rw [hmnc_12.1]; exact hncsz02
          have hlen_le15 : lenFn2 n ≤ 15 := (hlen_rd2 n hle_mc).1
          refine vcExprR_ctData_read (el := ctDataCTy) h.prog_tags_eq rfl hsz_ct hs1t (by omega) (by omega)
            (Or.inr ⟨rfl, Or.inl rfl, rfl⟩)
            (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]; exact ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl, rfl⟩)
            (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
                refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
                simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hn_ti)
            hlen_cur ?_
          dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, valIntNum, Sem.valAsInt?,
            Sem.ofIntCast, CTy.stripConst]
          simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
          have hlen_bv16 : (BitVec.ofNat 16 (lenFn2 n)).toNat = lenFn2 n := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [show @BitVec.toNat IntKind.u16.bits (BitVec.ofNat 16 (lenFn2 n)) = lenFn2 n from hlen_bv16]
          refine ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, by simp [List.lookup], ⟨_, rfl⟩, fun _ hrlen => ?_⟩
          subst hrlen; rw [vcDeclList_nil_mk]; dsimp only
          rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
          simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
          rw [vcExprR_lit_mk]
          unfold vcBinary vcIntBinOp
          dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
          rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
          simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
          refine ⟨trivial, ?_⟩
          have hlen_ti : (BitVec.ofInt IntKind.i32.bits (lenFn2 n : Int)).toInt = (lenFn2 n : Int) := by
            simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
          rw [hlen_ti, hlen_ti, show (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 from rfl,
            show (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 from rfl]
          dsimp only [vcBranch, vcTruthy]
          have hstep_n : ∀ (mEnd : Mem),
              mCur.nextBlock ≤ mEnd.nextBlock →
              (∀ b, b ≠ tBid → b ≠ ncBid → mEnd.blocks b = mCur.blocks b) →
              (∃ sEt, mEnd.blocks tBid = some sEt ∧ BlockMetaEq tblk2 sEt ∧
                ∀ off, ¬ (∃ i < n + 1, lenFn2 i ≠ 0 ∧ tOff' + 4 * i ≤ off ∧ off < tOff' + 4 * i + 2) → sEt.bytes off = tblk2.bytes off) →
              (∃ sEnc, mEnd.blocks ncBid = some sEnc ∧ BlockMetaEq ncblk2' sEnc) →
              (∀ b, 1 ≤ b → b ≤ MAX_BITS →
                Sem.readVal prog.tags mEnd ncBid (Int64.ofNat (2 * b)) (.int .u16) =
                  some (.int .u16 (BitVec.ofNat 16 (nextCode blFn2 b + countBefore lenFn2 b (n + 1))))) →
              (∀ i < n + 1, lenFn2 i ≠ 0 →
                ∃ c : Nat, c < 2 ^ (lenFn2 i) ∧
                  Sem.readVal prog.tags mEnd tBid (Int64.ofNat (tOff' + 4 * i)) (.int .u16) =
                    some (.int .u16 (BitVec.ofNat 16 c))) →
              vcExprDiscard prog zlibPointerConfig
                (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbr.spec).toContracts
                gEnv
                { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32),
                           ("bits", .int .i32 (BitVec.ofInt IntKind.i32.bits 16), .int .i32),
                           ("code", .int .u32 (BitVec.ofNat IntKind.u32.bits (nextCode blFn2 15)), .int .u32),
                           ("bl_count", .ptr blBid (Int64.ofNat blOff2), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))),
                           ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
                           ("tree", .ptr tBid (Int64.ofNat tOff'), .ptr ctDataCTy)],
                  stack := [("next_code", ncBid, .array (.typedef "ush" (.int .u16)) (some 16))],
                  mem := mEnd, os := os }
                [] [] (.incDec .postInc (.var "n"))
                (fun s3 _ _ => (genCodesLoop1Ann prog).meas s3 < mv1 ∧
                  (genCodesLoop1Ann prog).inv
                    { regs := [("n", .undef, .int .i32),
                               ("bits", .int .i32 (BitVec.ofInt IntKind.i32.bits 16), .int .i32),
                               ("code", .int .u32 (BitVec.ofNat IntKind.u32.bits (nextCode blFn' 15)), .int .u32),
                               ("bl_count", .ptr blBid (Int64.ofNat blOff'), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))),
                               ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
                               ("tree", .ptr tBid (Int64.ofNat tOff'), .ptr ctDataCTy)],
                      stack := [("next_code", ncBid, .array (.typedef "ush" (.int .u16)) (some 16))],
                      mem := mCur, os := os }
                    ((genCodesLoop1Ann prog).meas s3) s3) := by
            intro mEnd hne_end hoth_end ht_end hnc_end hncrd_end hcrd_end
            rw [vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
            simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
            rw [vcIncDecVarCont_some]
            refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
            unfold vcBinary vcIntBinOp
            dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
            rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
            simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hn_ti,
              show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
            have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
            have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
            rw [hmin32, hmax32, decide_eq_true (by omega), decide_eq_true (by omega)]
            refine ⟨fun _ => rfl, ?_⟩
            rw [vcCast_int_self]
            refine ⟨⟨_, rfl⟩, fun _ hrn => ?_⟩
            subst hrn
            simp only [RegEnv.set, beq_self_eq_true, ↓reduceIte]
            have hbv_s : BitVec.ofInt IntKind.i32.bits (n : Int) + BitVec.ofInt IntKind.i32.bits 1 =
                BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int) := by
              rw [← BitVec.ofInt_add]; push_cast; rfl
            rw [hbv_s]
            have hmeas_s : (genCodesLoop1Ann prog).meas
                { regs := [("n", .int .i32 (BitVec.ofInt IntKind.i32.bits ((n + 1 : Nat) : Int)), .int .i32),
                           ("bits", .int .i32 (BitVec.ofInt IntKind.i32.bits 16), .int .i32),
                           ("code", .int .u32 (BitVec.ofNat IntKind.u32.bits (nextCode blFn2 15)), .int .u32),
                           ("bl_count", .ptr blBid (Int64.ofNat blOff2), .ptr (.typedef "ushf" (.typedef "ush" (.int .u16)))),
                           ("max_code", .int .i32 (BitVec.ofInt IntKind.i32.bits maxCode), .int .i32),
                           ("tree", .ptr tBid (Int64.ofNat tOff'), .ptr ctDataCTy)],
                  stack := [("next_code", ncBid, .array (.typedef "ush" (.int .u16)) (some 16))],
                  mem := mEnd, os := os } = maxCode + 1 - (n + 1) := by
              simp only [genCodesLoop1Ann, RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte,
                IntKind.bits, BitVec.toInt_ofInt]
              rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega),
                Int.toNat_natCast, Int.toNat_natCast]
            exact ⟨by rw [hmeas_s, hmv1]; omega,
              tBid, blBid, ncBid, tOff', blOff2, maxCode, n + 1, tblk2, ncblk2', blFn2, lenFn2,
              by omega, hmeas_s, by simp [RegEnv.lookup], by simp [RegEnv.lookup],
              by simpa [RegEnv.lookup] using hlu_bl2, rfl, rfl, rfl, rfl,
              hnc_t2, hmc_lt2, hncb02, hnck02, hncrw02, hncsz02, hncba02,
              htb02, htrw02, htba02, htoff_al2, htoff_sz2, htoff_lim2,
              hne_end, hoth_end, ht_end, hnc_end, hbl0_2, hkc_2, hlen_rd2, hcnt_le2, hncrd_end, hcrd_end⟩
          by_cases hlen0 : lenFn2 n = 0
          · rw [cmpOrd_eq_true (by omega : (lenFn2 n : Int) = 0),
              show (if true = true then (1 : BV32) else 0) = 1 from rfl]
            refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
            rw [vcStmtGen_continueStmt_mk]
            dsimp only [SymState.exitBlock]
            simp only [List.length_cons, List.length_nil, show 7 - 6 = 1 from rfl,
              Nat.sub_self, List.drop_one, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
            refine hstep_n mLoop hnext_12 hother_12 ⟨s1t, hs1t, hmt_12, fun off hoff =>
              hbytes_t12 off (fun ⟨i, hi, hnz, h1, h2⟩ => hoff ⟨i, by omega, hnz, h1, h2⟩)⟩
              ⟨s1nc, hs1nc, hmnc_12⟩
              (fun b hb1 hb2 => by
                rw [countBefore_succ, ite_eq_right (by omega), Nat.add_zero]
                exact hnc_rd2 b hb1 hb2)
              (fun i hi hnz => by
                have hilt : i < n := by
                  by_cases heq : i = n; · subst heq; exact False.elim (hnz hlen0)
                  · omega
                exact hcode_rd2 i hilt hnz)
          · rw [cmpOrd_eq_false (by omega : (lenFn2 n : Int) ≠ 0),
              show (if false = true then (1 : BV32) else 0) = 0 from rfl]
            refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
            rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
            refine vcExprL_ctData_field (b := tBid) (baseOff := tOff') (idx := n)
              h.prog_tags_eq rfl hsz_ct hs1t (by omega) (by omega)
              (Or.inl ⟨rfl, Or.inl rfl, rfl⟩)
              (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]; exact ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, rfl, rfl⟩)
              (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
                  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
                  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hn_ti) ?_
            dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [vcExprR_cast_mk, vcExprR_call_mk]
            refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_bi_reverse ?_
            dsimp only [CTy.unqual]; rw [hctr_br]; dsimp only [CallSpec.toCallContract]
            refine ⟨fbr.sym_eq.symm, fbr.retTy_eq.symm, by rw [fbr.paramTys_eq], fbr.variadic_eq.symm, ?_⟩
            rw [vcCallArgs_cons_mk, vcExprR_incDec_index_mk]
            refine vcExprL_arr_elem (b := ncBid) (baseOff := 0) (elemSz := 2) (idx := lenFn2 n)
              hsz_u16 (by decide) hs1nc (by omega) (by omega)
              (by
                rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
                rw [show (Int64.ofNat 0 : Int64) = 0 from rfl]
                simp [vcVarCont, List.lookup, vcReadHeapPlace, CTy.decay, CTy.unqual])
              (by
                rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
                refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
                simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hlen_ti) ?_
            let oldCode := nextCode blFn2 (lenFn2 n) + countBefore lenFn2 (lenFn2 n) n
            have hcnt_lt : countBefore lenFn2 (lenFn2 n) n < blFn2 (lenFn2 n) := by
              have h1 := countBefore_lt lenFn2 n (lenFn2 n) rfl
              have h2 := countBefore_mono lenFn2 (lenFn2 n) (by omega : n + 1 ≤ maxCode + 1)
              have h3 := hcnt_le2 (lenFn2 n) (by omega) hlen_le15
              omega
            have hold_lt : oldCode < 2 ^ (lenFn2 n) :=
              canonicalCode_lt blFn2 lenFn2 MAX_BITS hbl0_2 hkc_2 n (by omega) hlen_le15 hcnt_lt
            have hpow_le : 2 ^ (lenFn2 n) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hlen_le15
            have hold_u16 : oldCode + 1 < 65536 := by omega
            unfold vcIncDecPlaceFinish
            rw [hsz_u16]
            refine ⟨⟨s1nc, hs1nc⟩, (fun _ hp => by cases hp), ?_⟩
            have hnc_cur := hnc_rd2 (lenFn2 n) (by omega) hlen_le15
            rw [show Sem.readVal prog.tags mLoop ncBid (Int64.ofNat (0 + 2 * lenFn2 n)) (.typedef "ush" (.int .u16)) =
              some (.int .u16 (BitVec.ofNat 16 oldCode)) by simpa [Sem.readVal, CTy.unqual, oldCode] using hnc_cur]
            unfold vcBinary vcIntBinOp
            dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum,
              IntKind.inRange, IntKind.minVal, IntKind.maxVal]
            rw [show IntKind.usualArith .u16 .i32 = .i32 from rfl]
            simp only [show IntKind.u16.signed = false from rfl, show IntKind.i32.signed = true from rfl,
              Bool.false_eq_true, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
            have hold_tn : @BitVec.toNat IntKind.u16.bits (BitVec.ofNat 16 oldCode) = oldCode := by
              change (BitVec.ofNat 16 oldCode).toNat = oldCode
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hold_ti : (BitVec.ofInt IntKind.i32.bits (oldCode : Int)).toInt = (oldCode : Int) := by
              simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
            have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
            have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
            refine ⟨fun _ => by rw [hold_tn, hold_ti, hmin32, hmax32, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl, ?_⟩
            rw [hold_tn, show BitVec.ofInt IntKind.i32.bits (oldCode : Int) + BitVec.ofInt IntKind.i32.bits 1 =
              BitVec.ofInt IntKind.i32.bits ((oldCode + 1 : Nat) : Int) by rw [← BitVec.ofInt_add]; push_cast; rfl]
            have hvi_inc : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits ((oldCode + 1 : Nat) : Int))) =
                some (.i32, ((oldCode + 1 : Nat) : Int)) := by
              unfold Sem.valAsInt?
              simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, IntKind.bits, BitVec.toInt_ofInt]
              rw [Int.bmod_eq_of_le (by omega) (by omega)]
            obtain ⟨mInc, hwr_nc, hbm_nc_step, hrd_nc_step⟩ := writeVal_int_blkMut_any (tags := prog.tags)
              (b := ncBid) (off := 0 + 2 * lenFn2 n) (ty := .typedef "ush" (.int .u16)) (k := .u16)
              rfl rfl hs1nc (hmnc_12.2.2.1.trans hncrw02) (by rw [hmnc_12.2.2.2.2]; exact hncba02)
              (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
              (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega) hvi_inc
            rw [hwr_nc]; dsimp only
            rw [vcCallArgs_cons_mk, vcExprR_var_mk]
            simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
            refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
            rw [vcCallArgs_nil_mk]
            dsimp only [List.nil_append, List.cons_append, CTy.decay]
            have hco_br : Sem.coerceCallArgs mInc fbr.spec.paramTys fbr.spec.variadic
                [(.int .u16 (BitVec.ofNat 16 oldCode), .typedef "ush" (.int .u16)),
                 (.int .i32 (BitVec.ofInt IntKind.i32.bits (lenFn2 n : Int)), .int .i32)] =
                some [.int .u32 (BitVec.ofNat IntKind.u32.bits oldCode),
                      .int .i32 (BitVec.ofInt IntKind.i32.bits (lenFn2 n : Int))] := by
              unfold Sem.coerceCallArgs
              rw [fbr.paramTys_eq, fbr.variadic_eq]
              dsimp only [treesTU_fn_bi_reverse, List.map, List.length, guard,
                List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux,
                Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, Sem.ofIntCast,
                bind, Option.bind, pure, Pure.pure]
              simp only [beq_self_eq_true, ↓reduceIte, show IntKind.u16.signed = false from rfl,
                show IntKind.i32.signed = true from rfl, Bool.false_eq_true,
                hold_tn, BitVec.ofInt_natCast, BitVec.ofInt_toInt]
            rw [hco_br]; dsimp only; rw [fbr.pre_eq]
            refine ⟨⟨BitVec.ofNat IntKind.u32.bits oldCode, BitVec.ofInt IntKind.i32.bits (lenFn2 n : Int),
              rfl, by rw [hlen_ti]; omega, by rw [hlen_ti]; omega⟩, fun rv mCall osCall hpost_br => ?_⟩
            rw [fbr.post_eq] at hpost_br
            rcases hpost_br with ⟨⟨hnb_br, hblks_br⟩, hos_call, c_arg, l_arg, harg_br, hrv_br⟩
            subst osCall
            injection harg_br with hc_a htail; injection htail with hl_a _
            injection hc_a with _ hc_eq; injection hl_a with _ hl_eq
            subst c_arg; subst l_arg
            have hbm_nc_call : BlkMut mLoop mCall ncBid
                (fun i => 0 + 2 * lenFn2 n ≤ i ∧ i < 0 + 2 * lenFn2 n + IntKind.u16.bytes) :=
              ⟨Nat.le_trans hbm_nc_step.nextLe hnb_br,
               fun b hne => (hblks_br b).trans (hbm_nc_step.otherEq b hne),
               fun s0 hs0 => by
                 obtain ⟨s1, hs1, hm1, hb1⟩ := hbm_nc_step.blkRel s0 hs0
                 exact ⟨s1, (hblks_br ncBid).trans hs1, hm1, hb1⟩⟩
            have hrd_nc_call : Sem.readVal prog.tags mCall ncBid (Int64.ofNat (0 + 2 * lenFn2 n)) (.int .u16) =
                some (.int .u16 (BitVec.ofInt IntKind.u16.bits ((oldCode + 1 : Nat) : Int))) :=
              (readVal_eq_of_blocks_eq prog.tags (hblks_br ncBid) _ _).trans hrd_nc_step
            clear hbm_nc_step hrd_nc_step
            rename_i _
            have hbm_nc_step := hbm_nc_call
            have hrd_nc_step := hrd_nc_call
            have hrev_lt : revBits (BitVec.ofNat IntKind.u32.bits oldCode).toNat
                (BitVec.ofInt IntKind.i32.bits (lenFn2 n : Int)).toInt.toNat < 2 ^ (lenFn2 n) := by
              rw [hlen_ti, Int.toNat_natCast]; exact revBits_lt _ _
            let revVal := revBits (BitVec.ofNat IntKind.u32.bits oldCode).toNat
              (BitVec.ofInt IntKind.i32.bits (lenFn2 n : Int)).toInt.toNat
            have hrev_u16 : revVal < 65536 := by omega
            have hrv_br' : rv = .int .u32 (BitVec.ofNat IntKind.u32.bits revVal) := hrv_br
            rw [hrv_br']
            dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, valIntNum, Sem.valAsInt?,
              Sem.ofIntCast]
            simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
            unfold vcAssignPlaceFinish
            rw [hsz_u16]
            have ht_inc : mCall.blocks tBid = some s1t := (hbm_nc_step.otherEq tBid hnc_t2.symm).trans hs1t
            refine ⟨⟨s1t, ht_inc⟩, (fun _ hp => by cases hp), ?_⟩
            dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
              valIntNum, Sem.valAsInt?, Sem.ofIntCast]
            simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by dsimp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
            have hrev_bv : BitVec.ofInt IntKind.u16.bits
                ↑(@BitVec.toNat IntKind.u16.bits
                  (BitVec.ofInt IntKind.u16.bits
                    ↑(@BitVec.toNat IntKind.u32.bits (BitVec.ofNat IntKind.u32.bits revVal)))) =
                BitVec.ofNat IntKind.u16.bits revVal := by
              apply BitVec.eq_of_toNat_eq
              change (BitVec.ofInt 16 ↑(BitVec.ofInt 16 ↑(BitVec.ofNat 32 revVal).toNat).toNat).toNat =
                (BitVec.ofNat 16 revVal).toNat
              simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : revVal < 2 ^ 32), Nat.mod_eq_of_lt hrev_u16]
            rw [hrev_bv]
            obtain ⟨mWr, hwr_t, hbm_t_step, hrd_t_step⟩ := writeVal_int_blkMut (tags := prog.tags)
              (b := tBid) (off := tOff' + 4 * n + 0) (ty := .typedef "ush" (.int .u16)) (k := .u16)
              (BitVec.ofNat IntKind.u16.bits revVal) rfl rfl ht_inc (hmt_12.2.2.1.trans htrw02)
              (by rw [hmt_12.2.2.2.2]; exact htba02)
              (by dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
              (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
            dsimp only [IntKind.bytes, IntKind.bits] at hbm_nc_step hrd_nc_step hbm_t_step hrd_t_step
            rw [BitVec.ofInt_natCast] at hrd_nc_step
            rw [hwr_t]
            dsimp only [SymState.exitBlock]
            simp only [List.length_cons, List.length_nil, show 7 - 6 = 1 from rfl,
              Nat.sub_self, List.drop_one, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
            obtain ⟨s2nc, hs2nc, hm_nc_step, _⟩ := hbm_nc_step.blkRel s1nc hs1nc
            obtain ⟨s2t, hs2t, hm_t_step, hbytes_t_step⟩ := hbm_t_step.blkRel s1t ht_inc
            refine hstep_n mWr
              (Nat.le_trans hnext_12 (Nat.le_trans hbm_nc_step.nextLe hbm_t_step.nextLe))
              (fun b hbt hbnc => (hbm_t_step.otherEq b hbt).trans ((hbm_nc_step.otherEq b hbnc).trans (hother_12 b hbt hbnc)))
              ⟨s2t, hs2t, BlockMetaEq.trans hmt_12 hm_t_step, fun off hoff =>
                (hbytes_t_step off (fun ⟨h1, h2⟩ => hoff ⟨n, by omega, hlen0, by omega, by omega⟩)).trans
                  (hbytes_t12 off (fun ⟨i, hi, hnz, h1, h2⟩ => hoff ⟨i, by omega, hnz, h1, h2⟩))⟩
              ⟨s2nc, (hbm_t_step.otherEq ncBid hnc_t2).trans hs2nc, BlockMetaEq.trans hmnc_12 hm_nc_step⟩
              (fun b hb1 hb2 => ?_) (fun i hi hnz => ?_)
            · rw [readVal_eq_of_blocks_eq prog.tags (hbm_t_step.otherEq ncBid hnc_t2)]
              by_cases hbeq : b = lenFn2 n
              · subst hbeq
                rw [countBefore_succ, ite_eq_left rfl, ← Nat.add_assoc]
                simpa [oldCode, BitVec.ofInt_natCast] using hrd_nc_step
              · rw [countBefore_succ, ite_eq_right (Ne.symm hbeq), Nat.add_zero]
                rw [hbm_nc_step.readVal_unchanged hs1nc (fun j hj => by
                  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int _ .u16
                  rw [hsz2] at hj; rw [int64_ofNat_toInt (2 * b) (by omega), Int.toNat_natCast]; omega)]
                exact hnc_rd2 b hb1 hb2
            · by_cases hin : i = n
              · subst hin; exact ⟨revVal, hrev_lt, by simpa using hrd_t_step⟩
              · obtain ⟨c, hc_lt, hc_rd⟩ := hcode_rd2 i (by omega) hnz
                refine ⟨c, hc_lt, ?_⟩
                rw [hbm_t_step.readVal_unchanged ht_inc (fun j hj => by
                  have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int _ .u16
                  rw [hsz2] at hj; rw [int64_ofNat_toInt (tOff' + 4 * i) (by omega), Int.toNat_natCast]; omega)]
                rw [readVal_eq_of_blocks_eq prog.tags (hbm_nc_step.otherEq tBid hnc_t2.symm)]
                exact hc_rd
        · rw [cmpOrd_le_false (by omega : ¬ (n : Int) ≤ (maxCode : Int)),
            show (if false = true then (1 : BV32) else 0) = 0 from rfl]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          have hn_eq : n = maxCode + 1 := by omega
          subst hn_eq
          dsimp only [SymState.exitBlock, SymState.exitFn]
          simp only [List.length_cons, List.length_nil]
          have hfree_t : (mLoop.freeStack [ncBid]).blocks tBid = mLoop.blocks tBid :=
            freeStack_blocks_not_mem _ _ (by simp [hnc_t2.symm])
          have hbm_final : BlkMut m (mLoop.freeStack [ncBid]) tBid
              (fun off => ∃ i ≤ maxCode, lenFn2 i ≠ 0 ∧ tOff' + 4 * i ≤ off ∧ off < tOff' + 4 * i + 2) := by
            have hnb1 : m.nextBlock ≤ m1.nextBlock := by
              rw [show m1.nextBlock = ncBid + 1 from allocAt_nextBlock ..]
              exact Nat.le_trans hnc_ge (Nat.le_succ ncBid)
            refine ⟨by rw [freeStack_nextBlock]; exact Nat.le_trans hnb1 (Nat.le_trans hbm_nc.nextLe hnext_12),
              fun b hbt => ?_, fun s0 hs0 => ?_⟩
            · by_cases hbc : b = ncBid
              · subst b
                rw [freeStack_blocks_mem_stack _ _ (List.mem_singleton.mpr rfl) hs1nc
                  (hmnc_12.2.2.2.1.trans hnck02), m.fresh ncBid hnc_ge]
              · rw [freeStack_blocks_not_mem _ _ (by simp [hbc]), hother_12 b hbt hbc,
                  hbm_nc.otherEq b hbc, hm1_other b hbc]
            · rw [htb, Option.some.injEq] at hs0; subst s0
              have htb_eq : tblk2 = tblk := by
                have h1 : tblk2 = tblk' := Option.some.inj (htb02.symm.trans htb_cur)
                have h2 : tblk' = tblk := Option.some.inj (htb'.symm.trans hm1_t)
                exact h1.trans h2
              subst htb_eq
              exact ⟨s1t, hfree_t.trans hs1t, hmt_12, fun off hoff =>
                hbytes_t12 off (fun ⟨i, hi, hnz, h1, h2⟩ => hoff ⟨i, by omega, hnz, h1, h2⟩)⟩
          have hlen_m : ∀ i ≤ maxCode, lenFn2 i ≤ MAX_BITS ∧
              Sem.readVal prog.tags m tBid (Int64.ofNat (tOff' + 4 * i + 2)) (.int .u16) =
                some (.int .u16 (BitVec.ofNat 16 (lenFn2 i))) := by
            intro i hi
            refine ⟨(hlen_rd2 i hi).1, ?_⟩
            have h1 := (hlen_rd2 i hi).2
            rw [readVal_eq_of_blocks_eq prog.tags ((hbm_nc.otherEq tBid hnc_t2.symm).trans (hm1_other tBid hnc_t2.symm))] at h1
            exact h1
          subst tOff'; subst blOff'
          exact ⟨rfl, rfl, tBid, blBid, tOff, blOff, maxCode, lenFn2, rfl, hmc_lt, by omega, hlen_m, hbm_final,
            fun i hi hnz => by
              obtain ⟨c, hc_lt, hc_rd⟩ := hcode_rd2 i (by omega) hnz
              exact ⟨c, hc_lt, (readVal_eq_of_blocks_eq prog.tags hfree_t _ _).trans hc_rd⟩⟩

noncomputable def genCodesSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_gen_codes (GenCodesPre prog) (GenCodesPost prog) := by
  let fbr := biReverseSpec h userExt
  refine FrozenCallSpec.of_vcFn_localEffect
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) fbr.spec)
    treesTU_fn_gen_codes (genCodesAnn prog) (GenCodesPre prog) (GenCodesPost prog)
    h.prog_fns_gen_codes (genCodesAnn_erase prog)
    (fun p hp => by simp [treesTU_fn_gen_codes] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (genCodes_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨tBid, blBid, tOff, blOff, maxCode, tblk, _, _, _, rfl, _, htb, _⟩
      ⟨_, rfl, tBid', _, _, _, _, _, harg, _, _, _, hbm, _⟩
    injection harg with h1 _; injection h1 with htb_eq _; subst htb_eq
    have hnot : tBid ∉ bs := hslot.not_mem_of_some htb
    have htb_m : m.blocks tBid = some tblk := (hslot.agree tBid hnot).trans htb
    exact ⟨[], fun b => b = tBid, fun _ => False, fun _ => False,
      hbm.to_localEffect htb_m, fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => hnot (h ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨rfl, rfl, tBid, blBid, tOff, blOff, maxCode, lenFn, harg, hmc, htoff, hlen, hbm, hcode⟩
    have hag : m2.blocks tBid = m1.blocks tBid := hblks tBid
    exact ⟨rfl, rfl, tBid, blBid, tOff, blOff, maxCode, lenFn, harg, hmc, htoff, hlen,
      ⟨Nat.le_trans hbm.nextLe hnb, fun b hne => (hblks b).trans (hbm.otherEq b hne),
       fun s0 hs0 => by
         obtain ⟨s1, hs1, hmeta, hbytes⟩ := hbm.blkRel s0 hs0
         exact ⟨s1, hag.trans hs1, hmeta, hbytes⟩⟩,
      fun i hi hnz => by
        obtain ⟨c, hc_lt, hc_rd⟩ := hcode i hi hnz
        exact ⟨c, hc_lt, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans hc_rd⟩⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨tBid, blBid, tOff, blOff, maxCode, tblk, blblk, blFn, lenFn, rfl, hmc,
       htb, htrw, htba, htoff_al, htoff_sz, htoff_lim, hblb, hblba, hbloff_al, hbloff_sz, hbloff_lim,
       hdisj, hbl_rd, hbl0, hkc, hlen_rd, hcnt_le⟩
    have ht_eq := hslot.agree tBid (hslot.not_mem_of_some htb)
    have hbl_eq := hslot.agree blBid (hslot.not_mem_of_some hblb)
    exact ⟨tBid, blBid, tOff, blOff, maxCode, tblk, blblk, blFn, lenFn, rfl, hmc,
      ht_eq.trans htb, htrw, htba, htoff_al, htoff_sz, htoff_lim,
      hbl_eq.trans hblb, hblba, hbloff_al, hbloff_sz, hbloff_lim, hdisj,
      fun b hb => ⟨(hbl_rd b hb).1, (readVal_eq_of_blocks_eq prog.tags hbl_eq _ _).trans (hbl_rd b hb).2⟩,
      hbl0, hkc,
      fun i hi => ⟨(hlen_rd i hi).1, (readVal_eq_of_blocks_eq prog.tags ht_eq _ _).trans (hlen_rd i hi).2⟩,
      hcnt_le⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨tBid, _, _, _, _, tblk, _, _, _, rfl, _, htb, _⟩
      ⟨rfl, rfl, tBid', blBid', tOff', blOff', maxCode', lenFn, harg, hmc, htoff, hlen, hbm, hcode⟩
    have harg' := harg
    injection harg' with h1 _; injection h1 with htb_eq _; subst htb_eq
    have hnot : tBid ∉ bs := hslot.not_mem_of_some htb
    have ht_in : m.blocks tBid = m_clean.blocks tBid := hslot.agree tBid hnot
    have ht_drop : (dropBlks m_after bs).blocks tBid = m_after.blocks tBid :=
      dropBlks_blocks_not_mem _ _ hnot
    exact ⟨rfl, rfl, tBid, blBid', tOff', blOff', maxCode', lenFn, harg, hmc, htoff,
      fun i hi => ⟨(hlen i hi).1, (readVal_eq_of_blocks_eq prog.tags ht_in.symm _ _).trans (hlen i hi).2⟩,
      hbm.dropBlks_step hslot hnot,
      fun i hi hnz => by
        obtain ⟨c, hc_lt, hc_rd⟩ := hcode i hi hnz
        exact ⟨c, hc_lt, (readVal_eq_of_blocks_eq prog.tags ht_drop _ _).trans hc_rd⟩⟩

/-! ## 6. Function 11: `pqdownheap` -/

def PqdownheapPre (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) : Prop :=
  ∃ (stBid tBid : BlockId) (tOff k0 heapLen treeN : Nat) (sblk tblk : Block)
    (H0 freq dep : Nat → Nat),
    args = [.ptr stBid 0, .ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits k0)] ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    m.blocks tBid = some tblk ∧ tOff % 2 = 0 ∧ tOff + 4 * treeN ≤ tblk.size ∧ tOff + 4 * treeN < 2 ^ 63 ∧
    treeN ≤ 573 ∧ (tBid = stBid → tOff + 4 * treeN ≤ 3008) ∧
    1 ≤ k0 ∧ k0 ≤ heapLen ∧ heapLen ≤ L_CODES ∧
    Sem.readVal prog.tags m stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits heapLen)) ∧
    (∀ i, 1 ≤ i → i ≤ heapLen → H0 i < treeN ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H0 i)))) ∧
    (∀ u < treeN, freq u < 65536 ∧
      Sem.readVal prog.tags m tBid (Int64.ofNat (tOff + 4 * u)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq u)))) ∧
    (∀ u < treeN, dep u < 256 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (5308 + u)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (dep u)))) ∧
    HeapOK (smallerNat freq dep) H0 heapLen k0

def PqdownheapPost (prog : Prog) (m : Mem) (os : OSState) (args : List Val) (rv : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧
  ∃ (stBid tBid : BlockId) (tOff k0 heapLen treeN : Nat) (H0 H1 freq dep : Nat → Nat),
    args = [.ptr stBid 0, .ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits k0)] ∧
    tOff < 2 ^ 63 ∧ treeN ≤ 573 ∧
    1 ≤ k0 ∧ k0 ≤ heapLen ∧ heapLen ≤ L_CODES ∧
    Sem.readVal prog.tags m stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits heapLen)) ∧
    (∀ i, 1 ≤ i → i ≤ heapLen → H0 i < treeN ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H0 i)))) ∧
    (∀ u < treeN, freq u < 65536 ∧
      Sem.readVal prog.tags m tBid (Int64.ofNat (tOff + 4 * u)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (freq u)))) ∧
    (∀ u < treeN, dep u < 256 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (5308 + u)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (dep u)))) ∧
    BlkMut m m' stBid (fun off => ∃ i, 1 ≤ i ∧ i ≤ heapLen ∧ 3008 + 4 * i ≤ off ∧ off < 3008 + 4 * i + 4) ∧
    PermOn H1 H0 heapLen ∧
    HeapOK (smallerNat freq dep) H1 heapLen (k0 - 1) ∧
    (∀ i, 1 ≤ i → i ≤ heapLen → H1 i < treeN ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H1 i))))

private def pqdownheapLoopAnn (prog : Prog) : LoopAnn where
  inv := fun s0 meas s1 =>
    ∃ (stBid tBid : BlockId) (tOff k0 k heapLen treeN : Nat) (sblk tblk : Block)
      (H0 A freq dep : Nat → Nat),
      1 ≤ k0 ∧ k0 ≤ k ∧ k ≤ heapLen ∧ heapLen ≤ L_CODES ∧
      meas = heapLen + 1 - k ∧
      s0.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) ∧
      s0.regs.lookup "tree" = some (.ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy) ∧
      s0.regs.lookup "k" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits k0), .int .i32) ∧
      s0.stack = [] ∧ s1.stack = [] ∧ s1.os = s0.os ∧
      s1.regs = [("j", .int .i32 (BitVec.ofInt IntKind.i32.bits ((2 * k : Nat) : Int)), .int .i32),
                 ("v", .int .i32 (BitVec.ofInt IntKind.i32.bits (H0 k0)), .int .i32),
                 ("k", .int .i32 (BitVec.ofInt IntKind.i32.bits k), .int .i32),
                 ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy),
                 ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] ∧
      s0.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
      s0.mem.blocks tBid = some tblk ∧ tOff % 2 = 0 ∧ tOff + 4 * treeN ≤ tblk.size ∧ tOff + 4 * treeN < 2 ^ 63 ∧
      treeN ≤ 573 ∧ (tBid = stBid → tOff + 4 * treeN ≤ 3008) ∧
      Sem.readVal prog.tags s0.mem stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits heapLen)) ∧
      (∀ i, 1 ≤ i → i ≤ heapLen → H0 i < treeN ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (H0 i)))) ∧
      (∀ u < treeN, freq u < 65536 ∧
        Sem.readVal prog.tags s0.mem tBid (Int64.ofNat (tOff + 4 * u)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq u)))) ∧
      (∀ u < treeN, dep u < 256 ∧
        Sem.readVal prog.tags s0.mem stBid (Int64.ofNat (5308 + u)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 (dep u)))) ∧
      BlkMut s0.mem s1.mem stBid (fun off => ∃ i, 1 ≤ i ∧ i ≤ heapLen ∧ 3008 + 4 * i ≤ off ∧ off < 3008 + 4 * i + 4) ∧
      PermOn A H0 heapLen ∧
      HoleInv (smallerNat freq dep) A heapLen k0 k ∧
      A k = H0 k0 ∧
      (∀ i, 1 ≤ i → i ≤ heapLen → A i < treeN) ∧
      (∀ i, 1 ≤ i → i ≤ heapLen → i ≠ k →
        Sem.readVal prog.tags s1.mem stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (A i))))
  meas := fun s1 =>
    match s1.regs.lookup "s", s1.regs.lookup "k" with
    | some (.ptr stBid _, _), some (.int .i32 bvk, _) =>
      match Sem.readVal prog.tags s1.mem stBid 5300 (.int .i32) with
      | some (.int .i32 bvl) => bvl.toInt.toNat + 1 - bvk.toInt.toNat
      | _ => 0
    | _, _ => 0

private def pqdownheapAnn (prog : Prog) : AnnStmt :=
  annotateCStmt { loops := fun | 0 => some (pqdownheapLoopAnn prog) | _ => none }
    treesTU_fn_pqdownheap.body

private theorem pqdownheapAnn_erase (prog : Prog) :
    (pqdownheapAnn prog).erase = treesTU_fn_pqdownheap.body :=
  erase_annotateCStmt _ treesTU_fn_pqdownheap.body

set_option maxHeartbeats 300000 in
theorem pqdownheap_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_pqdownheap (pqdownheapAnn prog) (PqdownheapPre prog) (PqdownheapPost prog) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨stBid, tBid, tOff, k0, heapLen, treeN, sblk, tblk, H0, freq, dep,
    rfl, hsb, hsrw, hssz, hsba, htb, htoff_al, htoff_sz, htoff_lim, htreeN, hdisj_t,
    hk0_1, hk0_le, hlen_le, hhl_rd, hH0_rd, hfreq_rd, hdep_rd, hheapOK⟩
  have hL : L_CODES = 286 := rfl
  rw [hL] at hlen_le
  have hsz_i32 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  have hfl_hl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "heap_len" =
      some (5300, .int .i32) := by
    unfold fieldLayout?; dsimp only [CTy.unqual]; rw [h.prog_tags_eq]
    exact internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem fd_heap_len).1
  have hk0_ti : (BitVec.ofInt IntKind.i32.bits (k0 : Int)).toInt = (k0 : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hhl_ti : (BitVec.ofInt IntKind.i32.bits (heapLen : Int)).toInt = (heapLen : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hmeas_fn : ∀ (mX : Mem) (kX : Nat) (rRest : RegEnv), kX ≤ heapLen →
      Sem.readVal prog.tags mX stBid 5300 (.int .i32) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits heapLen)) →
      (pqdownheapLoopAnn prog).meas
        { regs := ("j", .int .i32 (BitVec.ofInt IntKind.i32.bits (2 * kX)), .int .i32) ::
                  ("v", .int .i32 (BitVec.ofInt IntKind.i32.bits (H0 k0)), .int .i32) ::
                  ("k", .int .i32 (BitVec.ofInt IntKind.i32.bits kX), .int .i32) ::
                  ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy) ::
                  ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) :: rRest,
          stack := [], mem := mX, os := os } = heapLen + 1 - kX := by
    intro mX kX rRest hkX hhlX
    have hkX_ti : (BitVec.ofInt IntKind.i32.bits (kX : Int)).toInt = (kX : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    simp only [pqdownheapLoopAnn, RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte, hhlX,
      hhl_ti, hkX_ti, Int.toNat_natCast]
  have hfinish : ∀ (mCur : Mem) (k : Nat) (A : Nat → Nat),
      1 ≤ k0 → k0 ≤ k → k ≤ heapLen →
      BlkMut m mCur stBid (fun off => ∃ i, 1 ≤ i ∧ i ≤ heapLen ∧ 3008 + 4 * i ≤ off ∧ off < 3008 + 4 * i + 4) →
      PermOn A H0 heapLen →
      HeapOK (smallerNat freq dep) A heapLen (k0 - 1) →
      A k = H0 k0 →
      (∀ i, 1 ≤ i → i ≤ heapLen → A i < treeN) →
      (∀ i, 1 ≤ i → i ≤ heapLen → i ≠ k →
        Sem.readVal prog.tags mCur stBid (Int64.ofNat (3008 + 4 * i)) (.int .i32) =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits (A i)))) →
      ∀ (jVal : Val),
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts gEnv .void
        { normal := fun s' => PqdownheapPost prog m os
            [.ptr stBid 0, .ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits k0)] .void
            (s'.exitBlock 3 0).exitFn
            (s'.exitBlock 3 0).os,
          onBreak := fun _ => False, onContinue := fun _ => False,
          onReturn := fun rv m' os' => PqdownheapPost prog m os
            [.ptr stBid 0, .ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits k0)] rv m' os' }
        { regs := [("j", jVal, .int .i32),
                   ("v", .int .i32 (BitVec.ofInt IntKind.i32.bits (H0 k0)), .int .i32),
                   ("k", .int .i32 (BitVec.ofInt IntKind.i32.bits k), .int .i32),
                   ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy),
                   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
          stack := [], mem := mCur, os := os }
        [AnnStmt.expr (.assign .eq (.index (.arrow (.var "s") "heap") (.var "k")) (.var "v"))] := by
    intro mCur k A _ _ hk_le hbm_cur hperm hok_end hAk hA_lt hA_rd jVal
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    obtain ⟨sblkC, hsbC, hmC, _⟩ := hbm_cur.blkRel sblk hsb
    have hsszC : 5968 ≤ sblkC.size := by rw [hmC.1]; exact hssz
    have hk_ti : (BitVec.ofInt IntKind.i32.bits (k : Int)).toInt = (k : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    refine vcExprDiscard_arr_write_int (b := stBid) (baseOff := 3008) (elemSz := 4) (idx := k)
      (el := .int .i32) (k := .i32) (v := BitVec.ofInt IntKind.i32.bits (H0 k0))
      rfl rfl hsz_i32 rfl hsbC (hmC.2.2.1.trans hsrw) (by rw [hmC.2.2.2.2]; change sblk.baseAddr.toNat % 4 = 0; omega)
      (by change (3008 + 4 * k) % 4 = 0; omega) (by omega) (by omega)
      (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hsbC fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
          simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hk_ti)
      (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, ?_⟩
          exact castVal_int_self _ .i32 _)
      (fun mEnd hbm_step hrd_k => ?_)
    dsimp only [SymState.exitBlock, SymState.exitFn, IntKind.bytes, IntKind.bits] at *
    simp only [List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    have hbm_all : BlkMut m mEnd stBid (fun off => ∃ i, 1 ≤ i ∧ i ≤ heapLen ∧ 3008 + 4 * i ≤ off ∧ off < 3008 + 4 * i + 4) :=
      (hbm_cur.trans hbm_step).mono (fun off hoff => by
        rcases hoff with h1 | ⟨h1, h2⟩
        · exact h1
        · exact ⟨k, by omega, hk_le, h1, h2⟩)
    refine ⟨rfl, rfl, stBid, tBid, tOff, k0, heapLen, treeN, H0, A, freq, dep,
      rfl, by omega, htreeN, hk0_1, hk0_le, hlen_le, hhl_rd, hH0_rd, hfreq_rd, hdep_rd, hbm_all, hperm, hok_end, fun i hi1 hi2 => ?_⟩
    refine ⟨hA_lt i hi1 hi2, ?_⟩
    by_cases hik : i = k
    · subst hik; rw [hAk]; exact hrd_k
    · rw [hbm_step.readVal_unchanged hsbC (fun j hj => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
        rw [int64_ofNat_toInt (3008 + 4 * i) (by omega), Int.toNat_natCast]; omega)]
      exact hA_rd i hi1 hi2 hik
  dsimp only [treesTU_fn_pqdownheap, pqdownheapAnn, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine vcExprR_arr_elem (el := .int .i32) (elemSz := 4) rfl hsz_i32 (by decide)
    hsb (by dsimp only [fd_heap]; omega) (by dsimp only [fd_heap]; omega)
    (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hsb fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
        refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
        simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hk0_ti)
    (hH0_rd k0 hk0_1 hk0_le).2 ?_
  dsimp only [CTy.stripConst]; rw [vcCast_int_self]
  refine ⟨by rw [hsz_i32]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hrv => ?_⟩
  subst hrv; rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
  rw [show IntKind.i32.promote = .i32 from rfl]
  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hk0_ti,
    show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
  have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
  have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
  refine ⟨⟨by decide, by decide, by omega, by
      rw [show (2 : Int) ^ (1 : Int).toNat = 2 from rfl]
      unfold IntKind.inRange IntKind.minVal IntKind.maxVal
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hmin32, hmax32]
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl⟩, ?_⟩
  dsimp only [CTy.stripConst]; rw [vcCast_int_self]
  refine ⟨by rw [hsz_i32]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hrj => ?_⟩
  subst hrj; rw [vcDeclList_nil_mk]; dsimp only
  have h2k0_bv : BitVec.ofInt IntKind.i32.bits ((k0 : Int) * 2 ^ (1 : Int).toNat) =
      BitVec.ofInt IntKind.i32.bits ((2 * k0 : Nat) : Int) := by
    rw [show (2 : Int) ^ (1 : Int).toNat = 2 from rfl]; congr 1; omega
  rw [h2k0_bv]
  rw [vcStmtListGen_cons_mk]
  refine vcStmtGen_whileLoop_intro ?hinit_pq ?hstep_pq
  case hinit_pq =>
    exact ⟨stBid, tBid, tOff, k0, k0, heapLen, treeN, sblk, tblk, H0, H0, freq, dep,
      hk0_1, Nat.le_refl _, hk0_le, hlen_le, hmeas_fn m k0 [] hk0_le hhl_rd,
      by simp [RegEnv.lookup], by simp [RegEnv.lookup]; rfl, by simp [RegEnv.lookup],
      rfl, rfl, rfl, rfl, hsb, hsrw, hssz, hsba, htb, htoff_al, htoff_sz, htoff_lim, htreeN, hdisj_t,
      hhl_rd, hH0_rd, hfreq_rd, hdep_rd,
      (BlkMut.refl m stBid).mono (fun _ hc => False.elim hc),
      PermOn.refl H0 heapLen, hole_init hheapOK, rfl,
      fun i hi1 hi2 => (hH0_rd i hi1 hi2).1, fun i hi1 hi2 _ => (hH0_rd i hi1 hi2).2⟩
  case hstep_pq =>
    rintro mv s1 ⟨stBid', tBid', tOff', k0', k, heapLen', treeN', sblk', tblk', H0', A, freq', dep',
      hk0_1', hk0_k, hk_le, hlen_le', hmv, hlu_s, hlu_t, hlu_k, _, hstk1, hos1, hregs1,
      hsb', hsrw', hssz', hsba', htb', htoff_al', htoff_sz', htoff_lim', htreeN', hdisj_t',
      hhl_rd', hH0_rd', hfreq_rd', hdep_rd', hbm_cur, hperm, hhole, hAk, hA_lt, hA_rd⟩
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlu_s hlu_t hlu_k
    injection hlu_s.1 with hsb_eq _; subst hsb_eq
    injection hlu_t.1 with htb_eq htoff_eq; subst htb_eq
    have htoff_nat : tOff' = tOff := by
      have := congrArg Int64.toInt htoff_eq
      rw [int64_ofNat_toInt tOff' (by omega), int64_ofNat_toInt tOff (by omega)] at this; omega
    subst tOff'
    have hk0_eq : k0' = k0 := by
      injection hlu_k.1 with _ hbv; have h1 := congrArg BitVec.toInt hbv
      simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
    subst k0'
    have hhl_eq : heapLen' = heapLen := by
      have heq := hhl_rd'.symm.trans hhl_rd; injection heq with hv; injection hv with _ hbv
      have h1 := congrArg BitVec.toInt hbv; simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
    subst heapLen'
    rcases s1 with ⟨r1, stk1, mCur, os1⟩
    dsimp only at hstk1 hos1 hregs1 hbm_cur hA_rd
    subst stk1; subst os1; subst r1
    obtain ⟨sblkC, hsbC, hmC, _⟩ := hbm_cur.blkRel sblk' hsb'
    have hsszC : 5968 ≤ sblkC.size := by rw [hmC.1]; exact hssz'
    have hhl_cur : Sem.readVal prog.tags mCur stBid 5300 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits heapLen)) := by
      rw [hbm_cur.readVal_unchanged hsb' (fun j hj => by
        rw [hsz_i32] at hj; rw [show (Int64.toInt 5300).toNat = 5300 by decide]
        rintro ⟨i, _, hi2, _, _⟩; omega)]
      exact hhl_rd'
    have h2k_ti : (BitVec.ofInt IntKind.i32.bits ((2 * k : Nat) : Int)).toInt = ((2 * k : Nat) : Int) := by
      simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_arrow_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay, CTy.unqual]; rw [hfl_hl]
    dsimp only [vcReadHeapPlace, CTy.decay]
    refine ⟨by decide, ⟨sblkC, hsbC⟩, (fun _ hp => by cases hp), ?_⟩
    rw [show Int64.ofInt ((0 : Int64).toInt + ((5300 : Nat) : Int)) = 5300 from rfl, hhl_cur]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
    rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, h2k_ti, hhl_ti]
    refine ⟨trivial, ?_⟩
    dsimp only [vcBranch, vcTruthy]
    by_cases h2k_le : 2 * k ≤ heapLen
    · rw [cmpOrd_le_true (by omega : ((2 * k : Nat) : Int) ≤ (heapLen : Int)),
        show (if true = true then (1 : BV32) else 0) = 1 from rfl]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      have ht_cur : ∃ tblkC, mCur.blocks tBid = some tblkC ∧ tOff + 4 * treeN' ≤ tblkC.size := by
        by_cases hteq : tBid = stBid
        · subst hteq; exact ⟨sblkC, hsbC, by have := hdisj_t' rfl; omega⟩
        · exact ⟨tblk', (hbm_cur.otherEq tBid hteq).trans htb', htoff_sz'⟩
      obtain ⟨tblkC, htbC, htszC⟩ := ht_cur
      have hfreq_cur : ∀ u < treeN', Sem.readVal prog.tags mCur tBid (Int64.ofNat (tOff + 4 * u)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (freq' u))) := by
        intro u hu
        by_cases hteq : tBid = stBid
        · subst hteq
          have hdisj_u := hdisj_t' rfl
          rw [hbm_cur.readVal_unchanged hsb' (fun j hj => by
            have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := sizeofTy_int _ .u16
            rw [hsz2] at hj; rw [int64_ofNat_toInt (tOff + 4 * u) (by omega), Int.toNat_natCast]
            rintro ⟨i, _, _, _, _⟩; omega)]
          exact (hfreq_rd' u hu).2
        · rw [readVal_eq_of_blocks_eq prog.tags (hbm_cur.otherEq tBid hteq)]
          exact (hfreq_rd' u hu).2
      have hdep_cur : ∀ u < treeN', Sem.readVal prog.tags mCur stBid (Int64.ofNat (5308 + u)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 (dep' u))) := by
        intro u hu
        rw [hbm_cur.readVal_unchanged hsb' (fun j hj => by
          have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_int _ .u8
          rw [hsz1] at hj; rw [int64_ofNat_toInt (5308 + u) (by omega), Int.toNat_natCast]
          rintro ⟨i, _, hi2, _, _⟩; omega)]
        exact (hdep_rd' u hu).2
      have hbody_after_j : ∀ {og : String → SymState → Prop} (j' : Nat),
          MinChild (smallerNat freq' dep') A heapLen k j' →
          vcStmtListGen true prog zlibPointerConfig
            (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts gEnv .void
            { normal := fun s' =>
                (pqdownheapLoopAnn prog).meas (s'.exitBlock 5 0) < mv ∧
                (pqdownheapLoopAnn prog).inv
                  { regs := [("j", .int .i32 (BitVec.ofInt IntKind.i32.bits ((2 * k0 : Nat) : Int)), .int .i32),
                             ("v", .int .i32 (BitVec.ofInt IntKind.i32.bits (H0 k0)), .int .i32),
                             ("k", .int .i32 (BitVec.ofInt IntKind.i32.bits k0), .int .i32),
                             ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy),
                             ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
                    stack := [], mem := m, os := os }
                  ((pqdownheapLoopAnn prog).meas (s'.exitBlock 5 0)) (s'.exitBlock 5 0),
              onBreak := fun s' =>
                vcStmtListGen true prog zlibPointerConfig
                  (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts gEnv .void
                  { normal := fun s'' => PqdownheapPost prog m os
                      [.ptr stBid 0, .ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits k0)] .void
                      (s''.exitBlock 3 0).exitFn (s''.exitBlock 3 0).os,
                    onBreak := fun _ => False, onContinue := fun _ => False,
                    onReturn := fun rv m' os' => PqdownheapPost prog m os
                      [.ptr stBid 0, .ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits k0)] rv m' os' }
                  (s'.exitBlock 5 0)
                  [AnnStmt.expr (.assign .eq (.index (.arrow (.var "s") "heap") (.var "k")) (.var "v"))],
              onContinue := fun s' =>
                (pqdownheapLoopAnn prog).meas (s'.exitBlock 5 0) < mv ∧
                (pqdownheapLoopAnn prog).inv
                  { regs := [("j", .int .i32 (BitVec.ofInt IntKind.i32.bits ((2 * k0 : Nat) : Int)), .int .i32),
                             ("v", .int .i32 (BitVec.ofInt IntKind.i32.bits (H0 k0)), .int .i32),
                             ("k", .int .i32 (BitVec.ofInt IntKind.i32.bits k0), .int .i32),
                             ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy),
                             ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
                    stack := [], mem := m, os := os }
                  ((pqdownheapLoopAnn prog).meas (s'.exitBlock 5 0)) (s'.exitBlock 5 0),
              onReturn := fun rv m' os' => PqdownheapPost prog m os
                [.ptr stBid 0, .ptr tBid (Int64.ofNat tOff), .int .i32 (BitVec.ofInt IntKind.i32.bits k0)] rv m' os',
              onGoto := og }
            { regs := [("j", .int .i32 (BitVec.ofInt IntKind.i32.bits j'), .int .i32),
                       ("v", .int .i32 (BitVec.ofInt IntKind.i32.bits (H0' k0)), .int .i32),
                       ("k", .int .i32 (BitVec.ofInt IntKind.i32.bits k), .int .i32),
                       ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy),
                       ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
              stack := [], mem := mCur, os := os }
            [AnnStmt.ifStmt
                (.paren (.logOr
                  (.binary .lt (.member (.member (.index (.var "tree") (.var "v")) "fc") "freq")
                               (.member (.member (.index (.var "tree") (.index (.arrow (.var "s") "heap") (.var "j"))) "fc") "freq"))
                  (.paren (.logAnd
                    (.binary .eq (.member (.member (.index (.var "tree") (.var "v")) "fc") "freq")
                                 (.member (.member (.index (.var "tree") (.index (.arrow (.var "s") "heap") (.var "j"))) "fc") "freq"))
                    (.binary .le (.index (.arrow (.var "s") "depth") (.var "v"))
                                 (.index (.arrow (.var "s") "depth") (.index (.arrow (.var "s") "heap") (.var "j"))))))))
                .breakStmt none,
             AnnStmt.expr (.assign .eq (.index (.arrow (.var "s") "heap") (.var "k"))
                                       (.index (.arrow (.var "s") "heap") (.var "j"))),
             AnnStmt.expr (.assign .eq (.var "k") (.var "j")),
             AnnStmt.expr (.assign .shlEq (.var "j") (.lit 1 .i32 .none .dec none))] := by
        intro _og j' hmin
        have ⟨hj'div, hj'2, hj'le, _⟩ := hmin
        have hj'ne : j' ≠ k := by omega
        have hj'_ti : (BitVec.ofInt IntKind.i32.bits (j' : Int)).toInt = (j' : Int) := by
          simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        have hAj'_lt : A j' < treeN' := hA_lt j' (by omega) hj'le
        have hAj'_ti : (BitVec.ofInt IntKind.i32.bits (A j' : Int)).toInt = (A j' : Int) := by
          simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        have hAk_lt : A k < treeN' := hA_lt k (by omega) hk_le
        have hAk_ti : (BitVec.ofInt IntKind.i32.bits (A k : Int)).toInt = (A k : Int) := by
          simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        have hheap_j'_rd := hA_rd j' (by omega) hj'le hj'ne
        rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
        refine vcExprR_smaller (idx1 := A k) (idx2 := A j') (freq := freq') (dep := dep')
          h.prog_tags_eq (by simp [RegEnv.lookup]) (by simp [RegEnv.lookup]) hsbC (by omega)
          htbC htszC htoff_lim' hAk_lt hAj'_lt htreeN'
          (hfreq_rd' _ hAk_lt).1 (hfreq_rd' _ hAj'_lt).1 (hdep_rd' _ hAk_lt).1 (hdep_rd' _ hAj'_lt).1
          (hfreq_cur _ hAk_lt) (hfreq_cur _ hAj'_lt) (hdep_cur _ hAk_lt) (hdep_cur _ hAj'_lt)
          (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
              refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
              simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, ← hAk]; exact hAk_ti)
          (vcExprR_arr_elem (el := .int .i32) (elemSz := 4) rfl hsz_i32 (by decide) hsbC
            (by dsimp only [fd_heap]; omega) (by dsimp only [fd_heap]; omega)
            (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hsbC fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
            (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
                refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
                simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hj'_ti)
            hheap_j'_rd
            ⟨rfl, rfl, rfl, .i32, _, rfl, by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hAj'_ti⟩) ?_
        dsimp only [vcBranch, vcTruthy]
        cases hsm : smallerNat freq' dep' (A k) (A j')
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
          have hk_ti : (BitVec.ofInt IntKind.i32.bits (k : Int)).toInt = (k : Int) := by
            simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
          refine vcExprDiscard_arr_write_int (b := stBid) (baseOff := 3008) (elemSz := 4) (idx := k)
            (el := .int .i32) (k := .i32) (v := BitVec.ofInt IntKind.i32.bits (A j'))
            rfl rfl hsz_i32 rfl hsbC (hmC.2.2.1.trans hsrw') (by rw [hmC.2.2.2.2]; change sblk'.baseAddr.toNat % 4 = 0; omega)
            (by change (3008 + 4 * k) % 4 = 0; omega) (by omega) (by omega)
            (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hsbC fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
            (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
                refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
                simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hk_ti)
            (vcExprR_arr_elem (el := .int .i32) (elemSz := 4) rfl hsz_i32 (by decide) hsbC
              (by dsimp only [fd_heap]; omega) (by dsimp only [fd_heap]; omega)
              (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hsbC fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
              (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
                  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
                  simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hj'_ti)
              hheap_j'_rd ⟨rfl, rfl, rfl, castVal_int_self _ .i32 _⟩)
            (fun mNext hbm_step hrd_k_next => ?_)
          dsimp only [IntKind.bytes, IntKind.bits] at hbm_step
          dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
          simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
          rw [vcDiscardAssignVarCont_some, vcExprR_var_mk]
          simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
          refine ⟨by decide, List.not_mem_nil, Val.noConfusion, List.not_mem_nil, rfl, ?_⟩
          simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]
          rw [vcDiscardAssignStepCont_some]
          refine ⟨rfl, ?_⟩
          dsimp only [Sem.assignOpToBin?]; rw [vcCast_int_self]
          refine ⟨⟨_, rfl⟩, fun _ hrk => ?_⟩
          subst hrk
          simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]
          rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
          simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
          rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
          refine ⟨List.not_mem_nil, rfl, ?_⟩
          simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
          rw [vcDiscardAssignStepCont_some]
          refine ⟨rfl, Val.noConfusion, ?_⟩
          dsimp only [Sem.assignOpToBin?]
          unfold vcBinary vcIntBinOp
          dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
          rw [show IntKind.i32.promote = .i32 from rfl]
          simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hj'_ti,
            show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
          have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
          have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
          refine ⟨⟨by decide, by decide, by omega, by
              rw [show (2 : Int) ^ (1 : Int).toNat = 2 from rfl]
              unfold IntKind.inRange IntKind.minVal IntKind.maxVal
              simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hmin32, hmax32]
              rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl⟩, ?_⟩
          rw [vcCast_int_self]
          refine ⟨⟨_, rfl⟩, fun _ hrj => ?_⟩
          subst hrj
          simp only [RegEnv.set, beq_self_eq_true, ↓reduceIte]
          have h2j'_bv : BitVec.ofInt IntKind.i32.bits ((j' : Int) * 2 ^ (1 : Int).toNat) =
              BitVec.ofInt IntKind.i32.bits ((2 * j' : Nat) : Int) := by
            rw [show (2 : Int) ^ (1 : Int).toNat = 2 from rfl]; congr 1; omega
          rw [h2j'_bv]
          dsimp only [SymState.exitBlock]
          simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
            List.take_zero, List.map_nil, freeStack_nil]
          have hbm_all : BlkMut m mNext stBid (fun off => ∃ i, 1 ≤ i ∧ i ≤ heapLen ∧ 3008 + 4 * i ≤ off ∧ off < 3008 + 4 * i + 4) :=
            (hbm_cur.trans hbm_step).mono (fun off hoff => by
              rcases hoff with h1 | ⟨h1, h2⟩
              · exact h1
              · exact ⟨k, by omega, hk_le, h1, h2⟩)
          have hhl_next : Sem.readVal prog.tags mNext stBid 5300 (.int .i32) =
              some (.int .i32 (BitVec.ofInt IntKind.i32.bits heapLen)) := by
            rw [hbm_step.readVal_unchanged hsbC (fun j hj => by
              rw [hsz_i32] at hj; rw [show (Int64.toInt 5300).toNat = 5300 by decide]; omega)]
            exact hhl_cur
          have hH0'_k0 : H0' k0 = H0 k0 := by
            have := (hH0_rd' k0 hk0_1 hk0_le).1; have := (hH0_rd k0 hk0_1 hk0_le).1
            have heq := (hH0_rd' k0 hk0_1 hk0_le).2.symm.trans (hH0_rd k0 hk0_1 hk0_le).2
            injection heq with hv; injection hv with _ hbv; have h1 := congrArg BitVec.toInt hbv
            simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
            rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
          have hmeas_next : (pqdownheapLoopAnn prog).meas
              { regs := [("j", .int .i32 (BitVec.ofInt IntKind.i32.bits ((2 * j' : Nat) : Int)), .int .i32),
                         ("v", .int .i32 (BitVec.ofInt IntKind.i32.bits (H0' k0)), .int .i32),
                         ("k", .int .i32 (BitVec.ofInt IntKind.i32.bits j'), .int .i32),
                         ("tree", .ptr tBid (Int64.ofNat tOff), .ptr ctDataCTy),
                         ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))],
                stack := [], mem := mNext, os := os } = heapLen + 1 - j' := by
            rw [hH0'_k0]; exact hmeas_fn mNext j' [] hj'le hhl_next
          refine ⟨by rw [hmeas_next, hmv]; omega,
            stBid, tBid, tOff, k0, j', heapLen, treeN', sblk', tblk', H0', swapAt A k j', freq', dep',
            hk0_1, by omega, hj'le, hlen_le, hmeas_next,
            by simp [RegEnv.lookup], by simp [RegEnv.lookup], by simp [RegEnv.lookup],
            rfl, rfl, rfl, rfl, hsb', hsrw', hssz', hsba', htb', htoff_al', htoff_sz', htoff_lim', htreeN', hdisj_t',
            hhl_rd', hH0_rd', hfreq_rd', hdep_rd', hbm_all,
            hperm.swap ⟨by omega, hk_le⟩ ⟨by omega, hj'le⟩,
            hole_step (smallerNat_ok freq' dep') ⟨hk0_1, hk0_k⟩ hhole hmin hsm,
            by simp [swapAt, hj'ne, hAk],
            fun i hi1 hi2 => by
              unfold swapAt; by_cases h1 : i = k
              · simp [h1]; exact hAj'_lt
              · by_cases h2 : i = j'
                · subst h2; simp only [hj'ne, ↓reduceIte]; exact hAk_lt
                · simp only [h1, h2, ↓reduceIte]; exact hA_lt i hi1 hi2,
            fun i hi1 hi2 hine => ?_⟩
          unfold swapAt
          by_cases hik : i = k
          · subst hik; simp only [↓reduceIte]; exact hrd_k_next
          · simp only [hik, hine, ↓reduceIte]
            rw [hbm_step.readVal_unchanged hsbC (fun j hj => by
              rw [hsz_i32] at hj; rw [int64_ofNat_toInt (3008 + 4 * i) (by omega), Int.toNat_natCast]; omega)]
            exact hA_rd i hi1 hi2 hik
        · simp only [↓reduceIte]
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          rw [vcStmtGen_breakStmt_mk]
          dsimp only [SymState.exitBlock]
          simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
            List.take_zero, List.map_nil, freeStack_nil]
          have hH0'_k0 : H0' k0 = H0 k0 := by
            have := (hH0_rd' k0 hk0_1 hk0_le).1; have := (hH0_rd k0 hk0_1 hk0_le).1
            have heq := (hH0_rd' k0 hk0_1 hk0_le).2.symm.trans (hH0_rd k0 hk0_1 hk0_le).2
            injection heq with hv; injection hv with _ hbv; have h1 := congrArg BitVec.toInt hbv
            simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
            rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
          have hok_br : HeapOK (smallerNat freq' dep') A heapLen (k0 - 1) :=
            hole_break (smallerNat_ok freq' dep') ⟨hk0_1, hk0_k⟩ hhole hmin hsm
          have hH0_eq : ∀ i, 1 ≤ i → i ≤ heapLen → H0' i = H0 i := by
            intro i hi1 hi2
            have := (hH0_rd' i hi1 hi2).1; have := (hH0_rd i hi1 hi2).1
            have heq := (hH0_rd' i hi1 hi2).2.symm.trans (hH0_rd i hi1 hi2).2
            injection heq with hv; injection hv with _ hbv; have h1 := congrArg BitVec.toInt hbv
            simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
            rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
          have hA_lt_orig : ∀ i, 1 ≤ i → i ≤ heapLen → A i < treeN := by
            intro i hi1 hi2
            obtain ⟨σ, hσr, _, hσe⟩ := hperm
            rw [hσe i hi1 hi2, hH0_eq _ (hσr i hi1 hi2).1 (hσr i hi1 hi2).2]
            exact (hH0_rd _ (hσr i hi1 hi2).1 (hσr i hi1 hi2).2).1
          have hkey_eq : ∀ u v, u < treeN → v < treeN → u < treeN' → v < treeN' →
              smallerNat freq' dep' u v = smallerNat freq dep u v := by
            intro u v hu hv hu' hv'
            have hfu : freq' u = freq u := by
              have heq := (hfreq_rd' u hu').2.symm.trans (hfreq_rd u hu).2
              injection heq with hval; injection hval with _ hbv; have h1 := congrArg BitVec.toNat hbv
              simp only [BitVec.toNat_ofNat] at h1
              rw [Nat.mod_eq_of_lt (hfreq_rd' u hu').1, Nat.mod_eq_of_lt (hfreq_rd u hu).1] at h1; exact h1
            have hfv : freq' v = freq v := by
              have heq := (hfreq_rd' v hv').2.symm.trans (hfreq_rd v hv).2
              injection heq with hval; injection hval with _ hbv; have h1 := congrArg BitVec.toNat hbv
              simp only [BitVec.toNat_ofNat] at h1
              rw [Nat.mod_eq_of_lt (hfreq_rd' v hv').1, Nat.mod_eq_of_lt (hfreq_rd v hv).1] at h1; exact h1
            have hdu : dep' u = dep u := by
              have heq := (hdep_rd' u hu').2.symm.trans (hdep_rd u hu).2
              injection heq with hval; injection hval with _ hbv; have h1 := congrArg BitVec.toNat hbv
              simp only [BitVec.toNat_ofNat] at h1
              rw [Nat.mod_eq_of_lt (hdep_rd' u hu').1, Nat.mod_eq_of_lt (hdep_rd u hu).1] at h1; exact h1
            have hdv : dep' v = dep v := by
              have heq := (hdep_rd' v hv').2.symm.trans (hdep_rd v hv).2
              injection heq with hval; injection hval with _ hbv; have h1 := congrArg BitVec.toNat hbv
              simp only [BitVec.toNat_ofNat] at h1
              rw [Nat.mod_eq_of_lt (hdep_rd' v hv').1, Nat.mod_eq_of_lt (hdep_rd v hv).1] at h1; exact h1
            simp [smallerNat, hfu, hfv, hdu, hdv]
          have hperm_orig : PermOn A H0 heapLen := by
            obtain ⟨σ, h1, h2, h3⟩ := hperm
            exact ⟨σ, h1, h2, fun i a b => (h3 i a b).trans (hH0_eq _ (h1 i a b).1 (h1 i a b).2)⟩
          have hok_orig : HeapOK (smallerNat freq dep) A heapLen (k0 - 1) := fun c h2 hcl hcp => by
            rw [← hkey_eq _ _ (hA_lt_orig _ (by omega) (by omega)) (hA_lt_orig _ (by omega) hcl)
              (hA_lt _ (by omega) (by omega)) (hA_lt _ (by omega) hcl)]
            exact hok_br c h2 hcl hcp
          rw [hH0'_k0]
          exact hfinish mCur k A hk0_1 hk0_k hk_le hbm_cur hperm_orig hok_orig
            (hAk.trans hH0'_k0) hA_lt_orig hA_rd _
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk,
        vcExprR_binary_mk, vcExprR_var_mk]
      simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_arrow_mk, vcExprR_var_mk]
      simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      dsimp only [CTy.decay, CTy.unqual]; rw [hfl_hl]
      dsimp only [vcReadHeapPlace, CTy.decay]
      refine ⟨by decide, ⟨sblkC, hsbC⟩, (fun _ hp => by cases hp), ?_⟩
      rw [show Int64.ofInt ((0 : Int64).toInt + ((5300 : Nat) : Int)) = 5300 from rfl, hhl_cur]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum]
      rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, h2k_ti, hhl_ti]
      refine ⟨trivial, ?_⟩
      dsimp only [vcBranch, vcTruthy]
      by_cases h2k_lt : 2 * k < heapLen
      · rw [cmpOrd_lt_true (by omega : ((2 * k : Nat) : Int) < (heapLen : Int)),
          show (if true = true then (1 : BV32) else 0) = 1 from rfl]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have hA2k_lt := hA_lt (2 * k) (by omega) (by omega)
        have hA2k1_lt := hA_lt (2 * k + 1) (by omega) (by omega)
        have hA2k_ti : (BitVec.ofInt IntKind.i32.bits (A (2 * k) : Int)).toInt = (A (2 * k) : Int) := by
          simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        have hA2k1_ti : (BitVec.ofInt IntKind.i32.bits (A (2 * k + 1) : Int)).toInt = (A (2 * k + 1) : Int) := by
          simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        refine vcExprR_smaller (idx1 := A (2 * k + 1)) (idx2 := A (2 * k)) (freq := freq') (dep := dep')
          h.prog_tags_eq (by simp [RegEnv.lookup]) (by simp [RegEnv.lookup]) hsbC (by omega)
          htbC htszC htoff_lim' hA2k1_lt hA2k_lt htreeN'
          (hfreq_rd' _ hA2k1_lt).1 (hfreq_rd' _ hA2k_lt).1 (hdep_rd' _ hA2k1_lt).1 (hdep_rd' _ hA2k_lt).1
          (hfreq_cur _ hA2k1_lt) (hfreq_cur _ hA2k_lt) (hdep_cur _ hA2k1_lt) (hdep_cur _ hA2k_lt)
          (vcExprR_arr_elem (el := .int .i32) (elemSz := 4) rfl hsz_i32 (by decide) hsbC
            (by dsimp only [fd_heap]; omega) (by dsimp only [fd_heap]; omega)
            (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hsbC fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
            (by
              rw [vcExprR_binary_mk, vcExprR_var_mk]
              simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
              refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
              rw [vcExprR_lit_mk]
              unfold vcBinary vcIntBinOp
              dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum,
                IntKind.inRange, IntKind.minVal, IntKind.maxVal]
              rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
              simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, h2k_ti,
                show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
              have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
              have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
              refine ⟨fun _ => by rw [hmin32, hmax32, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl,
                trivial, trivial, trivial, .i32, _, rfl, ?_⟩
              simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
              rw [← BitVec.ofInt_add]
              dsimp only [IntKind.bits]
              rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega)
            (hA_rd (2 * k + 1) (by omega) (by omega) (by omega))
            ⟨rfl, rfl, rfl, .i32, _, rfl, by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hA2k1_ti⟩)
          (vcExprR_arr_elem (el := .int .i32) (elemSz := 4) rfl hsz_i32 (by decide) hsbC
            (by dsimp only [fd_heap]; omega) (by dsimp only [fd_heap]; omega)
            (vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hsbC fd_heap rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
            (by rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]; rw [vcVarCont_some]
                refine ⟨by decide, List.not_mem_nil, Val.noConfusion, rfl, rfl, rfl, .i32, _, rfl, ?_⟩
                simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact h2k_ti)
            (hA_rd (2 * k) (by omega) (by omega) (by omega))
            ⟨rfl, rfl, rfl, .i32, _, rfl, by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]; exact hA2k_ti⟩) ?_
        dsimp only [vcBranch, vcTruthy]
        cases hsm_c : smallerNat freq' dep' (A (2 * k + 1)) (A (2 * k))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
          have hmin : MinChild (smallerNat freq' dep') A heapLen k (2 * k) := by
            refine ⟨by omega, by omega, h2k_le, fun c hc _ _ => ?_⟩
            rcases (by omega : c = 2 * k ∨ c = 2 * k + 1) with rfl | rfl
            · rcases (smallerNat_ok freq' dep').total (A (2 * k)) (A (2 * k)) with h | h <;> exact h
            · rcases (smallerNat_ok freq' dep').total (A (2 * k + 1)) (A (2 * k)) with h | h
              · rw [hsm_c] at h; cases h
              · exact h
          exact hbody_after_j (2 * k) hmin
        · simp only [↓reduceIte]
          refine ⟨fun _ => ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
          rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
            vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
          simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
          rw [vcIncDecVarCont_some]
          refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
          unfold vcBinary vcIntBinOp
          dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, valIntNum, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
          rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
          simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, h2k_ti,
            show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
          have hmin32 : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
          have hmax32 : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
          rw [hmin32, hmax32, decide_eq_true (by omega), decide_eq_true (by omega)]
          refine ⟨fun _ => rfl, ?_⟩
          rw [vcCast_int_self]
          refine ⟨⟨_, rfl⟩, fun _ hrj => ?_⟩
          subst hrj
          simp only [RegEnv.set, beq_self_eq_true, ↓reduceIte]
          dsimp only [SymState.exitBlock]
          simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
            List.take_zero, List.map_nil, freeStack_nil]
          have hbv_2k1 : BitVec.ofInt IntKind.i32.bits ((2 * k : Nat) : Int) + BitVec.ofInt IntKind.i32.bits 1 =
              BitVec.ofInt IntKind.i32.bits ((2 * k + 1 : Nat) : Int) := by
            rw [← BitVec.ofInt_add]; push_cast; rfl
          rw [hbv_2k1]
          have hmin : MinChild (smallerNat freq' dep') A heapLen k (2 * k + 1) := by
            refine ⟨by omega, by omega, by omega, fun c hc _ _ => ?_⟩
            rcases (by omega : c = 2 * k ∨ c = 2 * k + 1) with rfl | rfl
            · exact hsm_c
            · rcases (smallerNat_ok freq' dep').total (A (2 * k + 1)) (A (2 * k + 1)) with h | h <;> exact h
          exact hbody_after_j (2 * k + 1) hmin
      · rw [cmpOrd_lt_false (by omega : ¬ ((2 * k : Nat) : Int) < (heapLen : Int)),
          show (if false = true then (1 : BV32) else 0) = 0 from rfl]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
        have hmin : MinChild (smallerNat freq' dep') A heapLen k (2 * k) := by
          refine ⟨by omega, by omega, h2k_le, fun c hc _ hcl => ?_⟩
          have heqc : c = 2 * k := by omega
          subst heqc
          rcases (smallerNat_ok freq' dep').total (A (2 * k)) (A (2 * k)) with h | h <;> exact h
        exact hbody_after_j (2 * k) hmin
    · rw [cmpOrd_le_false (by omega : ¬ ((2 * k : Nat) : Int) ≤ (heapLen : Int)),
        show (if false = true then (1 : BV32) else 0) = 0 from rfl]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      have hH0'_k0 : H0' k0 = H0 k0 := by
        have := (hH0_rd' k0 hk0_1 hk0_le).1; have := (hH0_rd k0 hk0_1 hk0_le).1
        have heq := (hH0_rd' k0 hk0_1 hk0_le).2.symm.trans (hH0_rd k0 hk0_1 hk0_le).2
        injection heq with hv; injection hv with _ hbv; have h1 := congrArg BitVec.toInt hbv
        simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
        rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
      have hH0_eq : ∀ i, 1 ≤ i → i ≤ heapLen → H0' i = H0 i := by
        intro i hi1 hi2
        have := (hH0_rd' i hi1 hi2).1; have := (hH0_rd i hi1 hi2).1
        have heq := (hH0_rd' i hi1 hi2).2.symm.trans (hH0_rd i hi1 hi2).2
        injection heq with hv; injection hv with _ hbv; have h1 := congrArg BitVec.toInt hbv
        simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
        rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
      have hA_lt_orig : ∀ i, 1 ≤ i → i ≤ heapLen → A i < treeN := by
        intro i hi1 hi2
        obtain ⟨σ, hσr, _, hσe⟩ := hperm
        rw [hσe i hi1 hi2, hH0_eq _ (hσr i hi1 hi2).1 (hσr i hi1 hi2).2]
        exact (hH0_rd _ (hσr i hi1 hi2).1 (hσr i hi1 hi2).2).1
      have hkey_eq : ∀ u v, u < treeN → v < treeN → u < treeN' → v < treeN' →
          smallerNat freq' dep' u v = smallerNat freq dep u v := by
        intro u v hu hv hu' hv'
        have hfu : freq' u = freq u := by
          have heq := (hfreq_rd' u hu').2.symm.trans (hfreq_rd u hu).2
          injection heq with hval; injection hval with _ hbv; have h1 := congrArg BitVec.toNat hbv
          simp only [BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (hfreq_rd' u hu').1, Nat.mod_eq_of_lt (hfreq_rd u hu).1] at h1; exact h1
        have hfv : freq' v = freq v := by
          have heq := (hfreq_rd' v hv').2.symm.trans (hfreq_rd v hv).2
          injection heq with hval; injection hval with _ hbv; have h1 := congrArg BitVec.toNat hbv
          simp only [BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (hfreq_rd' v hv').1, Nat.mod_eq_of_lt (hfreq_rd v hv).1] at h1; exact h1
        have hdu : dep' u = dep u := by
          have heq := (hdep_rd' u hu').2.symm.trans (hdep_rd u hu).2
          injection heq with hval; injection hval with _ hbv; have h1 := congrArg BitVec.toNat hbv
          simp only [BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (hdep_rd' u hu').1, Nat.mod_eq_of_lt (hdep_rd u hu).1] at h1; exact h1
        have hdv : dep' v = dep v := by
          have heq := (hdep_rd' v hv').2.symm.trans (hdep_rd v hv).2
          injection heq with hval; injection hval with _ hbv; have h1 := congrArg BitVec.toNat hbv
          simp only [BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (hdep_rd' v hv').1, Nat.mod_eq_of_lt (hdep_rd v hv).1] at h1; exact h1
        simp [smallerNat, hfu, hfv, hdu, hdv]
      have hperm_orig : PermOn A H0 heapLen := by
        obtain ⟨σ, h1, h2, h3⟩ := hperm
        exact ⟨σ, h1, h2, fun i a b => (h3 i a b).trans (hH0_eq _ (h1 i a b).1 (h1 i a b).2)⟩
      have hok_leaf := hole_leaf ⟨hk0_1, hk0_k⟩ hhole (by omega)
      have hok_orig : HeapOK (smallerNat freq dep) A heapLen (k0 - 1) := fun c h2 hcl hcp => by
        rw [← hkey_eq _ _ (hA_lt_orig _ (by omega) (by omega)) (hA_lt_orig _ (by omega) hcl)
          (hA_lt _ (by omega) (by omega)) (hA_lt _ (by omega) hcl)]
        exact hok_leaf c h2 hcl hcp
      rw [hH0'_k0]
      exact hfinish mCur k A hk0_1 hk0_k hk_le hbm_cur hperm_orig hok_orig
        (hAk.trans hH0'_k0) hA_lt_orig hA_rd _

noncomputable def pqdownheapSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_pqdownheap (PqdownheapPre prog) (PqdownheapPost prog) := by
  refine FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_pqdownheap (pqdownheapAnn prog) (PqdownheapPre prog) (PqdownheapPost prog)
    h.prog_fns_pqdownheap (pqdownheapAnn_erase prog)
    (fun p hp => by simp [treesTU_fn_pqdownheap] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩)
    ?heff ?hext ?hpre ?hdrop (pqdownheap_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨stBid, _, _, _, _, _, sblk, _, _, _, _, rfl, hsb, _⟩
      ⟨_, rfl, stBid', _, _, _, _, _, _, _, _, _, harg, _, _, _, _, _, _, _, _, _, hbm, _⟩
    injection harg with h1 _; injection h1 with hsb_eq _; subst hsb_eq
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    exact ⟨[], fun b => b = stBid, fun _ => False, fun _ => False,
      hbm.to_localEffect ((hslot.agree stBid hnot).trans hsb),
      fun x hx => ⟨fun ht => touchesBlock_nil x ht, fun h => hnot (h ▸ hx)⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨rfl, rfl, stBid, tBid, tOff, k0, heapLen, treeN, H0, H1, freq, dep,
       harg, htoff, htreeN, hk1, hk2, hl, hhl, hH0, hfr, hdp, hbm, hperm, hok, hH1⟩
    have hag : m2.blocks stBid = m1.blocks stBid := hblks stBid
    exact ⟨rfl, rfl, stBid, tBid, tOff, k0, heapLen, treeN, H0, H1, freq, dep,
      harg, htoff, htreeN, hk1, hk2, hl, hhl, hH0, hfr, hdp,
      ⟨Nat.le_trans hbm.nextLe hnb, fun b hne => (hblks b).trans (hbm.otherEq b hne),
       fun s0 hs0 => by
         obtain ⟨s1, hs1, hmeta, hbytes⟩ := hbm.blkRel s0 hs0
         exact ⟨s1, hag.trans hs1, hmeta, hbytes⟩⟩,
      hperm, hok,
      fun i hi1 hi2 => ⟨(hH1 i hi1 hi2).1, (readVal_eq_of_blocks_eq prog.tags hag _ _).trans (hH1 i hi1 hi2).2⟩⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨stBid, tBid, tOff, k0, heapLen, treeN, sblk, tblk, H0, freq, dep, rfl,
       hsb, hsrw, hssz, hsba, htb, htoff_al, htoff_sz, htoff_lim, htreeN, hdisj,
       hk1, hk2, hl, hhl, hH0, hfr, hdp, hok⟩
    have hs_eq := hslot.agree stBid (hslot.not_mem_of_some hsb)
    have ht_eq := hslot.agree tBid (hslot.not_mem_of_some htb)
    exact ⟨stBid, tBid, tOff, k0, heapLen, treeN, sblk, tblk, H0, freq, dep, rfl,
      hs_eq.trans hsb, hsrw, hssz, hsba, ht_eq.trans htb, htoff_al, htoff_sz, htoff_lim, htreeN, hdisj,
      hk1, hk2, hl, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans hhl,
      fun i hi1 hi2 => ⟨(hH0 i hi1 hi2).1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hH0 i hi1 hi2).2⟩,
      fun u hu => ⟨(hfr u hu).1, (readVal_eq_of_blocks_eq prog.tags ht_eq _ _).trans (hfr u hu).2⟩,
      fun u hu => ⟨(hdp u hu).1, (readVal_eq_of_blocks_eq prog.tags hs_eq _ _).trans (hdp u hu).2⟩, hok⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨stBid, tBid, _, _, _, _, sblk, tblk, _, _, _, rfl, hsb, _, _, _, htb, _⟩
      ⟨rfl, rfl, stBid', tBid', tOff', k0', heapLen', treeN', H0, H1, freq, dep,
       harg, htoff, htreeN, hk1, hk2, hl, hhl, hH0, hfr, hdp, hbm, hperm, hok, hH1⟩
    have harg' := harg
    injection harg' with h1 h2; injection h1 with hsb_eq _; subst hsb_eq
    injection h2 with h21 _; injection h21 with htb_eq _; subst htb_eq
    have hnot : stBid ∉ bs := hslot.not_mem_of_some hsb
    have htnot : tBid ∉ bs := hslot.not_mem_of_some htb
    have hs_in := hslot.agree stBid hnot
    have ht_in := hslot.agree tBid htnot
    have hs_drop : (dropBlks m_after bs).blocks stBid = m_after.blocks stBid :=
      dropBlks_blocks_not_mem _ _ hnot
    exact ⟨rfl, rfl, stBid, tBid, tOff', k0', heapLen', treeN', H0, H1, freq, dep,
      harg, htoff, htreeN, hk1, hk2, hl,
      (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans hhl,
      fun i hi1 hi2 => ⟨(hH0 i hi1 hi2).1, (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hH0 i hi1 hi2).2⟩,
      fun u hu => ⟨(hfr u hu).1, (readVal_eq_of_blocks_eq prog.tags ht_in.symm _ _).trans (hfr u hu).2⟩,
      fun u hu => ⟨(hdp u hu).1, (readVal_eq_of_blocks_eq prog.tags hs_in.symm _ _).trans (hdp u hu).2⟩,
      hbm.dropBlks_step hslot hnot, hperm, hok,
      fun i hi1 hi2 => ⟨(hH1 i hi1 hi2).1, (readVal_eq_of_blocks_eq prog.tags hs_drop _ _).trans (hH1 i hi1 hi2).2⟩⟩

/-! ## 7. Compact VCGen Expression & Statement Combinators (Shared with `Trees.lean`) -/

section CompactVC

@[simp] theorem intKind_bits_u8 : IntKind.u8.bits = 8 := rfl
@[simp] theorem intKind_bits_u16 : IntKind.u16.bits = 16 := rfl
@[simp] theorem intKind_bits_u32 : IntKind.u32.bits = 32 := rfl
@[simp] theorem intKind_bits_u64 : IntKind.u64.bits = 64 := rfl

theorem bv32_ti_ofNat {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofInt IntKind.i32.bits (n : Int)).toInt = (n : Int) := by
  simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv32_ti_ofInt {z : Int} (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    (BitVec.ofInt IntKind.i32.bits z).toInt = z := by
  simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv16_tn_ofNat {n : Nat} (hn : n < 65536) :
    (BitVec.ofNat 16 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn

theorem bv8_tn_ofNat {n : Nat} (hn : n < 256) :
    (BitVec.ofNat 8 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn

theorem bv32_tn_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn

theorem bv64_tn_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn

theorem bv16_ofInt_natCast (n : Nat) :
    BitVec.ofInt 16 (n : Int) = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

theorem bv64_ofInt_natCast (n : Nat) :
    BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

theorem bv32_ofInt_add (a b : Int) :
    BitVec.ofInt IntKind.i32.bits a + BitVec.ofInt IntKind.i32.bits b =
      BitVec.ofInt IntKind.i32.bits (a + b) :=
  (BitVec.ofInt_add a b).symm

theorem bv32_ofInt_sub (a b : Int) :
    BitVec.ofInt IntKind.i32.bits a - BitVec.ofInt IntKind.i32.bits b =
      BitVec.ofInt IntKind.i32.bits (a - b) := by
  have hadd : BitVec.ofInt IntKind.i32.bits (a - b) + BitVec.ofInt IntKind.i32.bits b =
      BitVec.ofInt IntKind.i32.bits a := by
    rw [← BitVec.ofInt_add, Int.sub_add_cancel]
  rw [← hadd, BitVec.add_sub_cancel]

/-- 64-bit modular finite sum (`F 0 + … + F (n - 1)` in `BitVec 64`), used for exact `opt_len`/`static_len` accounting. -/
def rs64 (F : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => rs64 F n + F n

@[simp] theorem rs64_zero (F : Nat → BitVec 64) : rs64 F 0 = 0#64 := rfl
theorem rs64_succ (F : Nat → BitVec 64) (n : Nat) : rs64 F (n + 1) = rs64 F n + F n := rfl

theorem rs64_congr {F G : Nat → BitVec 64} {n : Nat} (h : ∀ i < n, F i = G i) : rs64 F n = rs64 G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rs64_succ, rs64_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem rs64_add (F G : Nat → BitVec 64) (n : Nat) :
    rs64 (fun i => F i + G i) n = rs64 F n + rs64 G n := by
  induction n with
  | zero => simp [rs64]
  | succ n ih => rw [rs64_succ, rs64_succ, rs64_succ, ih]; bv_omega

theorem rs64_eq_zero {F : Nat → BitVec 64} {n : Nat} (h : ∀ i < n, F i = 0#64) : rs64 F n = 0#64 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rs64_succ, ih (fun i hi => h i (by omega)), h n (by omega), BitVec.add_zero]

theorem rs64_single (G : Nat → BitVec 64) (k n : Nat) :
    rs64 (fun i => if i = k then G i else 0#64) n = if k < n then G k else 0#64 := by
  induction n with
  | zero => simp [rs64]
  | succ n ih =>
    rw [rs64_succ, ih]
    by_cases e : n = k
    · subst e; simp
    · rw [ite_eq_right e]
      by_cases h1 : k < n
      · rw [ite_eq_left h1, ite_eq_left (by omega : k < n + 1), BitVec.add_zero]
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ k < n + 1), BitVec.add_zero]

theorem rs64_ofNat_eq (F : Nat → Nat) (n : Nat) :
    rs64 (fun i => BitVec.ofNat 64 (F i)) n = BitVec.ofNat 64 (rs F n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rs64_succ, rs_succ, ih, BitVec.ofNat_add]

theorem rs64_update_add {F G : Nat → BitVec 64} {n k : Nat} {d : BitVec 64}
    (hk : k < n) (heq : ∀ i < n, G i = if i = k then F i + d else F i) :
    rs64 G n = rs64 F n + d := by
  have h1 : rs64 G n = rs64 (fun i => F i + (if i = k then d else 0#64)) n := by
    apply rs64_congr; intro i hi; rw [heq i hi]; split <;> simp
  rw [h1, rs64_add, rs64_single (fun _ => d) k n, ite_eq_left hk]

theorem bv64_optLen_adjust (x f oldL newL xb : Nat) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 f * BitVec.ofNat 64 (oldL + xb)) +
      (BitVec.ofNat 64 newL - BitVec.ofNat 64 oldL) * BitVec.ofNat 64 f =
    BitVec.ofNat 64 x + BitVec.ofNat 64 f * BitVec.ofNat 64 (newL + xb) := by
  have h1 : BitVec.ofNat 64 (oldL + xb) = BitVec.ofNat 64 oldL + BitVec.ofNat 64 xb := BitVec.ofNat_add _ _
  have h2 : BitVec.ofNat 64 (newL + xb) = BitVec.ofNat 64 newL + BitVec.ofNat 64 xb := BitVec.ofNat_add _ _
  rw [h1, h2]
  have hcomm : (BitVec.ofNat 64 newL - BitVec.ofNat 64 oldL) * BitVec.ofNat 64 f =
      BitVec.ofNat 64 f * (BitVec.ofNat 64 newL - BitVec.ofNat 64 oldL) := BitVec.mul_comm _ _
  rw [hcomm, BitVec.add_assoc, ← BitVec.mul_add]
  congr 2
  bv_omega

/-- Pure integer cast lemma for `vcCast`. -/
theorem vcCast_int_pure {m : Mem} {target : CTy} {k1 k2 : IntKind} {bv1 : BitVec k1.bits}
    {K : Val → CTy → Prop}
    (hnt : target.unqual = .int k2)
    (hk : K (.int k2 (BitVec.ofInt k2.bits (valIntNum k1 bv1))) target) :
    vcCast m target (.int k1 bv1) K := by
  unfold vcCast vcPureCast?
  have hnv : target.unqual.isVoid = false := by rw [hnt]; rfl
  have hik : target.unqual.intKind? = some k2 := by unfold CTy.intKind?; rw [cty_unqual_idem, hnt]
  simp only [hnv, Bool.false_eq_true, ↓reduceIte, hik, Sem.ofIntCast]
  exact hk

/-- Evaluate register variable `x` as an R-value. -/
theorem vcR_var
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {x : String} {v : Val} {ty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (v, ty))
    (hnonAgg : isScalarPlaceTy ty = true) (hne : v ≠ .undef)
    (hk : K v ty.decay s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.var x) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_var_mk, hl, vcVarCont_some]
  exact ⟨hnonAgg, List.not_mem_nil, hne, hk⟩

/-- Evaluate integer binary comparison whose `usualArith` is `.i32`. -/
theorem vcBin_i32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 t2 : CTy}
    {a b : Int} {K : Val → CTy → Prop}
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    (ht1 : t1.intKind?.isSome = true) (ht2 : t2.intKind?.isSome = true)
    (hua : IntKind.usualArith k1 k2 = .i32)
    (ha : valIntNum k1 bv1 = a) (hb : valIntNum k2 bv2 = b)
    (ha_r : -2147483648 ≤ a ∧ a ≤ 2147483647) (hb_r : -2147483648 ≤ b ∧ b ≤ 2147483647)
    (hk : K (.int .i32 (if Sem.cmpOrd op a b then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) t2 K := by
  obtain ⟨k1', hk1'⟩ := Option.isSome_iff_exists.mp ht1
  obtain ⟨k2', hk2'⟩ := Option.isSome_iff_exists.mp ht2
  unfold vcBinary; rw [hk1', hk2']; unfold vcIntBinOp
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; rw [hua, ha, hb]; dsimp only [valIntNum]
     simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte,
       bv32_ti_ofInt ha_r.1 ha_r.2, bv32_ti_ofInt hb_r.1 hb_r.2]
     exact ⟨trivial, hk⟩)

/-- Evaluate integer binary arithmetic (`.add`, `.sub`, `.mul`) whose `usualArith` is `.i32`. -/
theorem vcBin_i32_arith {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 t2 : CTy}
    {a b res : Int} {K : Val → CTy → Prop}
    (hop : (op = .add ∧ res = a + b) ∨ (op = .sub ∧ res = a - b) ∨ (op = .mul ∧ res = a * b))
    (ht1 : t1.intKind?.isSome = true) (ht2 : t2.intKind?.isSome = true)
    (hua : IntKind.usualArith k1 k2 = .i32)
    (ha : valIntNum k1 bv1 = a) (hb : valIntNum k2 bv2 = b)
    (ha_r : -2147483648 ≤ a ∧ a ≤ 2147483647) (hb_r : -2147483648 ≤ b ∧ b ≤ 2147483647)
    (hres_r : -2147483648 ≤ res ∧ res ≤ 2147483647)
    (hk : K (.int .i32 (BitVec.ofInt IntKind.i32.bits res)) (.int .i32)) :
    vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) t2 K := by
  obtain ⟨k1', hk1'⟩ := Option.isSome_iff_exists.mp ht1
  obtain ⟨k2', hk2'⟩ := Option.isSome_iff_exists.mp ht2
  have hmin : (-2 ^ (IntKind.i32.bits - 1) : Int) = -2147483648 := by decide
  have hmax : (2 ^ (IntKind.i32.bits - 1) - 1 : Int) = 2147483647 := by decide
  unfold vcBinary; rw [hk1', hk2']; unfold vcIntBinOp
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only; rw [hua, ha, hb]; dsimp only [valIntNum, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte,
      bv32_ti_ofInt ha_r.1 ha_r.2, bv32_ti_ofInt hb_r.1 hb_r.2, hmin, hmax]
    rw [decide_eq_true hres_r.1, decide_eq_true hres_r.2, bv32_ofInt_add]
    exact ⟨fun _ => rfl, hk⟩
  · dsimp only; rw [hua, ha, hb]; dsimp only [valIntNum, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte,
      bv32_ti_ofInt ha_r.1 ha_r.2, bv32_ti_ofInt hb_r.1 hb_r.2, hmin, hmax]
    rw [decide_eq_true hres_r.1, decide_eq_true hres_r.2, bv32_ofInt_sub]
    exact ⟨fun _ => rfl, hk⟩
  · dsimp only; rw [hua, ha, hb]; dsimp only [valIntNum, IntKind.inRange, IntKind.minVal, IntKind.maxVal]
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte,
      bv32_ti_ofInt ha_r.1 ha_r.2, bv32_ti_ofInt hb_r.1 hb_r.2, hmin, hmax]
    rw [decide_eq_true hres_r.1, decide_eq_true hres_r.2]
    have hmul : BitVec.ofInt IntKind.i32.bits a * BitVec.ofInt IntKind.i32.bits b =
        BitVec.ofInt IntKind.i32.bits (a * b) := (BitVec.ofInt_mul a b).symm
    rw [hmul]; exact ⟨fun _ => rfl, hk⟩

/-- Evaluate `u64` arithmetic (`.add`, `.sub`, `.mul`): unsigned `u64` never has UB! -/
theorem vcBin_u64_arith {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 t2 : CTy}
    {v1 v2 res : BitVec 64} {K : Val → CTy → Prop}
    (hop : (op = .add ∧ res = v1 + v2) ∨ (op = .sub ∧ res = v1 - v2) ∨ (op = .mul ∧ res = v1 * v2))
    (ht1 : t1.intKind?.isSome = true) (ht2 : t2.intKind?.isSome = true)
    (hua : IntKind.usualArith k1 k2 = .u64)
    (hv1 : BitVec.ofInt 64 (valIntNum k1 bv1) = v1) (hv2 : BitVec.ofInt 64 (valIntNum k2 bv2) = v2)
    (hk : K (.int .u64 res) (.int .u64)) :
    vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) t2 K := by
  obtain ⟨k1', hk1'⟩ := Option.isSome_iff_exists.mp ht1
  obtain ⟨k2', hk2'⟩ := Option.isSome_iff_exists.mp ht2
  unfold vcBinary; rw [hk1', hk2']; unfold vcIntBinOp
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (dsimp only; rw [hua]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
     dsimp only [IntKind.bits]; rw [hv1, hv2]; exact hk)

/-- Evaluate `sVar->fld` as an R-value on a non-array field of `internal_state`. -/
theorem vcExprR_stField_read
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar fld : String} {stBid : BlockId} {sblk : Block} {fd : FieldDesc} {rv : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk)
    (hfd : internalStateSchema.field? fld = some fd)
    (hnonArr : ∀ el n, fd.ty.unqual ≠ .array el n)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat fd.off) fd.ty = some rv)
    (hk : K rv fd.ty.decay s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.arrow (.var sVar) fld) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  rw [hoff_eq]; unfold vcReadHeapPlace
  cases hu : fd.ty.unqual with
  | array el n => exact False.elim (hnonArr el n hu)
  | _ => exact ⟨hnonAgg, ⟨sblk, hb⟩, (fun _ hp => by cases hp), by rw [hrd]; exact hk⟩

private theorem cty_decay_unqual_ptr : ∀ (t sty : CTy), t.unqual = .ptr sty → t.decay.unqual = .ptr sty
  | .const_ t, sty, h => cty_decay_unqual_ptr t sty h
  | .typedef _ t, sty, h => cty_decay_unqual_ptr t sty h
  | .ptr _, _, h => h
  | .void, _, h => by cases h
  | .int _, _, h => by cases h
  | .enumTy _ _, _, h => by cases h
  | .array _ _, _, h => by cases h
  | .structTy _, _, h => by cases h
  | .unionTy _, _, h => by cases h
  | .anonStruct _, _, h => by cases h
  | .anonUnion _, _, h => by cases h
  | .fnPtr _ _ _, _, h => by cases h
  | .vaList, _, h => by cases h
  | .bitField _ _ _, _, h => by cases h
  | .bool, _, h => by cases h
  | .flt _, _, h => by cases h
  | .aligned _ _, _, h => by cases h
  | .atomic _, _, h => by cases h
  | .int128 _, _, h => by cases h
  | .vector _ _, _, h => by cases h

/-- Evaluate `descVar->fld` as an R-value on `tree_desc *desc`. -/
theorem vcExprR_treeDesc_read
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {descVar fld : String} {dBid : BlockId} {dOff : Nat} {dblk : Block}
    {fd : FieldDesc} {rv : Val} {dty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hdty : dty.unqual = .ptr (.structTy "tree_desc_s") ∨
            dty.unqual = .ptr (.typedef "tree_desc" (.structTy "tree_desc_s")))
    (hlook : s.regs.lookup descVar = some (.ptr dBid (Int64.ofNat dOff), dty))
    (hnonAggD : isScalarPlaceTy dty = true)
    (hb : s.mem.blocks dBid = some dblk) (hlim : dOff + fd.off < 2 ^ 63)
    (hfd : treeDescSchema.field? fld = some fd)
    (hnonArr : ∀ el n, fd.ty.unqual ≠ .array el n)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hrd : Sem.readVal prog.tags s.mem dBid (Int64.ofNat (dOff + fd.off)) fd.ty = some rv)
    (hk : K rv fd.ty.decay s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.arrow (.var descVar) fld) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨hnonAggD, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hdec : dty.decay.unqual = dty.unqual := by
    rcases hdty with h | h <;> rw [h] <;> exact cty_decay_unqual_ptr dty _ h
  have hfl : ∀ sty, dty.unqual = .ptr sty → fieldLayout? prog.tags sty fld = some (fd.off, fd.ty) := by
    intro sty hst
    have hst_eq : fieldLayout? prog.tags sty fld = fieldLayout? prog.tags treeDescSchema.ty fld := by
      rcases hdty with h | h <;> rw [h] at hst <;> injection hst with he <;> subst he <;> rfl
    rw [hst_eq, htags, ← (StructSchema.field?_mem hfd).2]
    exact treeDescLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  have hoff_eq : Int64.ofInt ((Int64.ofNat dOff).toInt + (fd.off : Int)) = Int64.ofNat (dOff + fd.off) := by
    rw [int64_ofNat_toInt dOff (by omega), show (dOff : Int) + (fd.off : Int) = ((dOff + fd.off : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b (dOff + fd.off)
  rw [hdec]
  rcases hdty with h | h <;> rw [h] <;> dsimp only <;> rw [hfl _ h] <;> dsimp only <;> rw [hoff_eq] <;>
    unfold vcReadHeapPlace <;>
    (cases hu : fd.ty.unqual with
     | array el n => exact False.elim (hnonArr el n hu)
     | _ => exact ⟨hnonAgg, ⟨dblk, hb⟩, (fun _ hp => by cases hp), by rw [hrd]; exact hk⟩)

/-- Evaluate `baseExpr->fld` as an R-value on `const static_tree_desc *`. -/
theorem vcExprR_statDesc_read
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr : CExpr} {fld : String} {sdBid : BlockId} {sdblk : Block}
    {fd : FieldDesc} {rv : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hb : s.mem.blocks sdBid = some sdblk)
    (hfd : staticTreeDescSchema.field? fld = some fd)
    (hnonArr : ∀ el n, fd.ty.unqual ≠ .array el n)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr sdBid 0 ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [] ∧
        ∃ sty, pty.unqual = .ptr sty ∧ sty.unqual = .structTy "static_tree_desc_s")
    (hrd : Sem.readVal prog.tags s.mem sdBid (Int64.ofNat fd.off) fd.ty = some rv)
    (hk : K rv fd.ty.decay s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.arrow baseExpr fld) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_arrow_mk]
  refine vcExprR_mono ?_ hbase
  rintro p pty s1 mv1 mh1 ⟨rfl, rfl, rfl, rfl, sty, hpty, hsty⟩
  rw [hpty]; dsimp only
  have hfl : fieldLayout? prog.tags sty fld = some (fd.off, fd.ty) := by
    have hst_eq : fieldLayout? prog.tags sty fld = fieldLayout? prog.tags staticTreeDescSchema.ty fld := by
      unfold fieldLayout?; rw [hsty]; rfl
    rw [hst_eq, htags, ← (StructSchema.field?_mem hfd).2]
    exact staticTreeDescLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  rw [hfl]; dsimp only
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  rw [hoff_eq]; unfold vcReadHeapPlace
  cases hu : fd.ty.unqual with
  | array el n => exact False.elim (hnonArr el n hu)
  | _ => exact ⟨hnonAgg, ⟨sdblk, hb⟩, (fun _ hp => by cases hp), by rw [hrd]; exact hk⟩

/-- Evaluate `x = rhs` (discard) on a register variable `x`. -/
theorem vcD_var_assign_eq
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {x : String} {rhs : CExpr} {oldV cv : Val} {lty : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (oldV, lty))
    (hnc : lty.isConst = false) (htyp : ValScalarTyped lty cv)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv _ s1 mv1 mh1 =>
      s1 = s ∧ mv1 = [] ∧ mh1 = [] ∧ vcCast s.mem lty rv fun c _ => c = cv)
    (hk : K { s with regs := s.regs.set x cv lty } [x] []) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.var x) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_var_mk, hl, vcDiscardAssignVarCont_some]
  refine vcExprR_mono ?_ hrhs
  rintro rv _ s1 mv1 mh1 ⟨rfl, rfl, rfl, hcast⟩
  refine ⟨List.not_mem_nil, hnc, ?_⟩
  rw [hl, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  have hcast_m : vcCast m lty rv fun c _ =>
      ValScalarTyped lty c ∧ vcBindVal c fun nv =>
        K { regs := r.set x nv lty, stack := stk, mem := m, os := os } [x] [] := by
    unfold vcCast at hcast ⊢
    cases hp : vcPureCast? lty rv with
    | some c =>
      rw [hp] at hcast; subst hcast
      refine ⟨htyp, ?_⟩
      cases c <;> simp only [vcBindVal] <;> first | (intro _ he; subst he; exact hk) | exact hk
    | none =>
      rw [hp] at hcast
      cases hc : Sem.castVal m lty rv with
      | none => rw [hc] at hcast; exact False.elim hcast
      | some c =>
        rw [hc] at hcast; subst hcast
        refine ⟨htyp, ?_⟩
        cases c <;> simp only [vcBindVal] <;> first | (intro _ he; subst he; exact hk) | exact hk
  exact hcast_m

/-- Evaluate `x += rhs` or `x -= rhs` (discard) on an `i32` register variable `x`. -/
theorem vcD_var_addSub_i32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {x : String} {op : AssignOp} {rhs : CExpr} {a b res : Int}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hop : (op = .addEq ∧ res = a + b) ∨ (op = .subEq ∧ res = a - b))
    (hl : s.regs.lookup x = some (.int .i32 (BitVec.ofInt IntKind.i32.bits a), .int .i32))
    (ha_r : -2147483648 ≤ a ∧ a ≤ 2147483647) (hb_r : -2147483648 ≤ b ∧ b ≤ 2147483647)
    (hres_r : -2147483648 ≤ res ∧ res ≤ 2147483647)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv rty s1 mv1 mh1 =>
      s1 = s ∧ mv1 = [] ∧ mh1 = [] ∧ rty.intKind?.isSome = true ∧
      ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv ∧ IntKind.usualArith .i32 ik = .i32 ∧
        valIntNum ik bv = b)
    (hk : K { s with regs := s.regs.set x (.int .i32 (BitVec.ofInt IntKind.i32.bits res)) (.int .i32) } [x] []) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign op (.var x) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_var_mk, hl, vcDiscardAssignVarCont_some]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s1 mv1 mh1 ⟨rfl, rfl, rfl, hrty, ik, bv, rfl, hua, hvb⟩
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hl, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [Sem.assignOpToBin?]
    refine ⟨Val.noConfusion, vcBin_i32_arith (Or.inl ⟨rfl, rfl⟩) rfl hrty hua
      (by simp [valIntNum, show IntKind.i32.signed = true from rfl, bv32_ti_ofInt ha_r.1 ha_r.2]) hvb ha_r hb_r hres_r ?_⟩
    refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ he => ?_⟩
    subst he
    have hbv : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (a + b))) =
        BitVec.ofInt IntKind.i32.bits (a + b) := by
      simp [valIntNum, show IntKind.i32.signed = true from rfl, bv32_ti_ofInt hres_r.1 hres_r.2]
    rw [hbv]; exact hk
  · dsimp only [Sem.assignOpToBin?]
    refine ⟨Val.noConfusion, vcBin_i32_arith (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl hrty hua
      (by simp [valIntNum, show IntKind.i32.signed = true from rfl, bv32_ti_ofInt ha_r.1 ha_r.2]) hvb ha_r hb_r hres_r ?_⟩
    refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ he => ?_⟩
    subst he
    have hbv : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (a - b))) =
        BitVec.ofInt IntKind.i32.bits (a - b) := by
      simp [valIntNum, show IntKind.i32.signed = true from rfl, bv32_ti_ofInt hres_r.1 hres_r.2]
    rw [hbv]; exact hk

/-- Evaluate `++x`, `x++`, `--x`, `x--` as an R-value on an `i32` register variable `x`. -/
theorem vcR_var_incDec_i32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {op : IncDecOp} {x : String} {a a' : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (.int .i32 (BitVec.ofInt IntKind.i32.bits a), .int .i32))
    (ha' : a' = a + match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)
    (ha_r : -2147483648 ≤ a ∧ a ≤ 2147483647)
    (ha'_r : -2147483648 ≤ a' ∧ a' ≤ 2147483647)
    (hk : K (.int .i32 (BitVec.ofInt IntKind.i32.bits (match op with | .preInc | .preDec => a' | _ => a)))
      (.int .i32) { s with regs := s.regs.set x (.int .i32 (BitVec.ofInt IntKind.i32.bits a')) (.int .i32) } [x] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.incDec op (.var x)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_incDec_var_mk, hl, vcIncDecVarCont_some]
  refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
  have hbv : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits a')) =
      BitVec.ofInt IntKind.i32.bits a' := by
    simp [valIntNum, show IntKind.i32.signed = true from rfl, bv32_ti_ofInt ha'_r.1 ha'_r.2]
  cases op <;>
    (refine vcBin_i32_arith (Or.inl ⟨rfl, ha'⟩) rfl rfl rfl
       (by simp [valIntNum, show IntKind.i32.signed = true from rfl, bv32_ti_ofInt ha_r.1 ha_r.2])
       (by decide) ha_r (by decide) ha'_r ?_
     refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ he => ?_⟩
     subst he; rw [hbv]; exact hk)

/-- Evaluate `x++`, `++x`, `x--`, `--x` (discard) on an `i32` register variable `x`. -/
theorem vcD_var_incDec_i32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {op : IncDecOp} {x : String} {a a' : Int}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (.int .i32 (BitVec.ofInt IntKind.i32.bits a), .int .i32))
    (ha' : a' = a + match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)
    (ha_r : -2147483648 ≤ a ∧ a ≤ 2147483647)
    (ha'_r : -2147483648 ≤ a' ∧ a' ≤ 2147483647)
    (hk : K { s with regs := s.regs.set x (.int .i32 (BitVec.ofInt IntKind.i32.bits a')) (.int .i32) } [x] []) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.incDec op (.var x)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_incDec_mk]
  exact vcR_var_incDec_i32 hl ha' ha_r ha'_r hk

/-- Evaluate `baseExpr[idxExpr]++` or `baseExpr[idxExpr]--` (discard) on a `ush` (`u16`) array. -/
theorem vcD_arr_incDec_u16
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {op : IncDecOp} {baseExpr idxExpr : CExpr}
    {b : BlockId} {baseOff idx oldV newV : Nat} {el : CTy} {blk : Block}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hnc : el.isConst = false) (hel : el.unqual = .int .u16)
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % 2 = 0) (hoff_al : (baseOff + 2 * idx) % 2 = 0)
    (hbounds : baseOff + 2 * idx + 2 ≤ blk.size) (hlim : baseOff + 2 * idx < 2 ^ 63)
    (hold : oldV < 65536) (hnew_lt : newV < 65536)
    (hnew : (newV : Int) = (oldV : Int) + match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrd : Sem.readVal prog.tags s.mem b (Int64.ofNat (baseOff + 2 * idx)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldV)))
    (hk : ∀ m',
      BlkMut s.mem m' b (fun i => baseOff + 2 * idx ≤ i ∧ i < baseOff + 2 * idx + 2) →
      Sem.readVal prog.tags m' b (Int64.ofNat (baseOff + 2 * idx)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 newV)) →
      K { s with mem := m' } [] [(b, Int64.ofNat (baseOff + 2 * idx), 2)])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.incDec op (.index baseExpr idxExpr)) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz : sizeofTy prog.tags el = 2 := by rw [← sizeofTy_unqual, hel]; exact sizeofTy_int _ .u16
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_index_mk]
  refine vcExprL_arr_elem hsz (by decide) hb (by omega) hlim hbase hidx ?_
  unfold vcIncDecPlaceFinish; rw [hsz]
  refine ⟨⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd_el : Sem.readVal prog.tags m b (Int64.ofNat (baseOff + 2 * idx)) el =
      some (.int .u16 (BitVec.ofNat 16 oldV)) := by
    unfold Sem.readVal at hrd ⊢; rw [hel]; exact hrd
  rw [hrd_el]
  have ht_el : el.intKind?.isSome = true := by unfold CTy.intKind?; rw [hel]; rfl
  have hvi : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits (newV : Int))) =
      some (.i32, (newV : Int)) := by
    unfold Sem.valAsInt?
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, bv32_ti_ofNat (n := newV) (by omega)]
  obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut_any (tags := prog.tags) (k := .u16)
    hnc hel hb hrw hba hoff_al hbounds hlim hvi
  simp only [intKind_bits_u16, bv16_ofInt_natCast] at hrd'
  cases op <;>
    (refine vcBin_i32_arith (a := (oldV : Int)) (res := (newV : Int))
       (Or.inl ⟨rfl, hnew⟩) ht_el rfl rfl
       (by simp [valIntNum, show IntKind.u16.signed = false from rfl, Nat.mod_eq_of_lt hold])
       (by decide) (by omega) (by decide) (by omega) ?_
     rw [hwr]; exact hk m' hbm hrd')

/-- Evaluate `baseExpr[idxExpr] += rhsExpr` (discard) on a `ush` (`u16`) array. -/
theorem vcD_arr_addEq_u16
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr rhsExpr : CExpr}
    {b : BlockId} {baseOff idx oldV delta : Nat} {el : CTy} {blk : Block}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hnc : el.isConst = false) (hel : el.unqual = .int .u16)
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % 2 = 0) (hoff_al : (baseOff + 2 * idx) % 2 = 0)
    (hbounds : baseOff + 2 * idx + 2 ≤ blk.size) (hlim : baseOff + 2 * idx < 2 ^ 63)
    (hsum_lt : oldV + delta < 65536)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhsExpr fun rv rty s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧ rty.intKind?.isSome = true ∧
      ∃ (ik : IntKind) (ibv : BitVec ik.bits), rv = .int ik ibv ∧ IntKind.usualArith .u16 ik = .i32 ∧
        valIntNum ik ibv = (delta : Int))
    (hrd : Sem.readVal prog.tags s.mem b (Int64.ofNat (baseOff + 2 * idx)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldV)))
    (hk : ∀ m',
      BlkMut s.mem m' b (fun i => baseOff + 2 * idx ≤ i ∧ i < baseOff + 2 * idx + 2) →
      Sem.readVal prog.tags m' b (Int64.ofNat (baseOff + 2 * idx)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldV + delta))) →
      K { s with mem := m' } [] [(b, Int64.ofNat (baseOff + 2 * idx), 2)])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .addEq (.index baseExpr idxExpr) rhsExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hsz : sizeofTy prog.tags el = 2 := by rw [← sizeofTy_unqual, hel]; exact sizeofTy_int _ .u16
  rw [vcExprDiscard_assign_index_mk]
  refine vcExprL_arr_elem hsz (by decide) hb (by omega) hlim hbase hidx ?_
  have hnotAgg : isAggTy el = false := by unfold isAggTy; dsimp only; rw [hel]
  rw [hnotAgg]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, hrty, ik, ibv, rfl, hua, hvd⟩
  unfold vcAssignPlaceFinish; rw [hsz]
  refine ⟨⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  have hrd_el : Sem.readVal prog.tags m b (Int64.ofNat (baseOff + 2 * idx)) el =
      some (.int .u16 (BitVec.ofNat 16 oldV)) := by
    unfold Sem.readVal at hrd ⊢; rw [hel]; exact hrd
  rw [hrd_el]
  have ht_el : el.intKind?.isSome = true := by unfold CTy.intKind?; rw [hel]; rfl
  refine vcBin_i32_arith (a := (oldV : Int)) (b := (delta : Int)) (res := ((oldV + delta : Nat) : Int))
    (Or.inl ⟨rfl, by omega⟩) ht_el hrty hua
    (by simp [valIntNum, show IntKind.u16.signed = false from rfl, Nat.mod_eq_of_lt (by omega : oldV < 65536)])
    hvd (by omega) (by omega) (by omega) ?_
  refine vcCast_int_pure hel ⟨by unfold ValScalarTyped; rw [hel]; exact ⟨_, rfl⟩, ?_⟩
  have hbv : BitVec.ofInt IntKind.u16.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits ((oldV + delta : Nat) : Int))) =
      BitVec.ofNat 16 (oldV + delta) := by
    simp only [valIntNum, show IntKind.i32.signed = true from rfl, ↓reduceIte,
      bv32_ti_ofNat (n := oldV + delta) (by omega), intKind_bits_u16]
    exact bv16_ofInt_natCast (oldV + delta)
  rw [hbv]
  obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := el) (k := .u16)
    (BitVec.ofNat 16 (oldV + delta)) hnc hel hb hrw hba hoff_al hbounds hlim
  rw [hwr]; exact hk m' hbm hrd'

/-- Evaluate `sVar->fld += rhs` or `-=` on a `u64` field of `internal_state` (`opt_len`, `static_len`). -/
theorem vcD_stField_addSub_u64
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar fld : String} {op : AssignOp} {rhs : CExpr}
    {stBid : BlockId} {sblk : Block} {fd : FieldDesc} {oldV delta res : BitVec 64}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hop : (op = .addEq ∧ res = oldV + delta) ∨ (op = .subEq ∧ res = oldV - delta))
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk) (hrw : sblk.perm = .rw)
    (hsz_st : 5968 ≤ sblk.size) (hba : sblk.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd)
    (hnc : fd.ty.isConst = false) (hk_ty : fd.ty.unqual = .int .u64)
    (hoff_al : fd.off % 8 = 0) (hoff_sz : fd.off + 8 ≤ 5968)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat fd.off) (.int .u64) = some (.int .u64 oldV))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv rty s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧ rty.intKind?.isSome = true ∧
      ∃ (ik : IntKind) (ibv : BitVec ik.bits), rv = .int ik ibv ∧ IntKind.usualArith .u64 ik = .u64 ∧
        BitVec.ofInt 64 (valIntNum ik ibv) = delta)
    (hk : ∀ m',
      BlkMut s.mem m' stBid (fun i => fd.off ≤ i ∧ i < fd.off + 8) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat fd.off) (.int .u64) = some (.int .u64 res) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat fd.off, 8)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign op (.arrow (.var sVar) fld) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hnotAgg : isAggTy fd.ty = false := by unfold isAggTy; dsimp only; rw [hk_ty]
  rw [hnotAgg]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, hrty, ik, ibv, rfl, hua, hvd⟩
  unfold vcAssignPlaceFinish
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  have hsz_eq : sizeofTy prog.tags fd.ty = 8 := by rw [← sizeofTy_unqual, hk_ty]; exact sizeofTy_int _ .u64
  rw [hoff_eq, hsz_eq]
  refine ⟨⟨sblk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd_fd : Sem.readVal prog.tags m stBid (Int64.ofNat fd.off) fd.ty = some (.int .u64 oldV) := by
    unfold Sem.readVal at hrd ⊢; rw [hk_ty]; exact hrd
  have ht_fd : fd.ty.intKind?.isSome = true := by unfold CTy.intKind?; rw [hk_ty]; rfl
  have hv_old : BitVec.ofInt 64 (valIntNum .u64 oldV) = oldV := by
    simp [valIntNum, show IntKind.u64.signed = false from rfl, BitVec.ofInt_natCast]
  have hfinish : ∀ v : BitVec 64, v = res →
      vcCast m fd.ty (.int .u64 v) fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        match Sem.writeVal m stBid (Int64.ofNat fd.off) fd.ty cv with
        | some m' => K { regs := r, stack := stk, mem := m', os := os } [] [(stBid, Int64.ofNat fd.off, 8)]
        | none => False := by
    intro v hv; subst v
    refine vcCast_int_pure hk_ty ⟨by unfold ValScalarTyped; rw [hk_ty]; exact ⟨_, rfl⟩, ?_⟩
    have hbv : BitVec.ofInt IntKind.u64.bits (valIntNum .u64 res) = res := by
      simp [valIntNum, show IntKind.u64.signed = false from rfl, BitVec.ofInt_natCast]
    rw [hbv]
    obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := fd.ty) (k := .u64) res
      hnc hk_ty hb hrw hba hoff_al (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
    rw [hwr]; exact hk m' hbm hrd'
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [Sem.assignOpToBin?]; rw [hrd_fd]
    exact vcBin_u64_arith (Or.inl ⟨rfl, rfl⟩) ht_fd hrty hua hv_old hvd (hfinish _ rfl)
  · dsimp only [Sem.assignOpToBin?]; rw [hrd_fd]
    exact vcBin_u64_arith (Or.inr (Or.inl ⟨rfl, rfl⟩)) ht_fd hrty hua hv_old hvd (hfinish _ rfl)

/-- Evaluate `sVar->fld--` (discard) on a `u64` field of `internal_state` (`s->opt_len--`). -/
theorem vcD_stField_dec_u64
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {sVar fld : String} {stBid : BlockId} {sblk : Block} {fd : FieldDesc} {oldV : BitVec 64}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk) (hrw : sblk.perm = .rw)
    (hsz_st : 5968 ≤ sblk.size) (hba : sblk.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd)
    (hnc : fd.ty.isConst = false) (hk_ty : fd.ty.unqual = .int .u64)
    (hoff_al : fd.off % 8 = 0) (hoff_sz : fd.off + 8 ≤ 5968)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat fd.off) (.int .u64) = some (.int .u64 oldV))
    (hk : ∀ m',
      BlkMut s.mem m' stBid (fun i => fd.off ≤ i ∧ i < fd.off + 8) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat fd.off) (.int .u64) = some (.int .u64 (oldV - 1#64)) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat fd.off, 8)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.incDec .postDec (.arrow (.var sVar) fld)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  have hsz_eq : sizeofTy prog.tags fd.ty = 8 := by rw [← sizeofTy_unqual, hk_ty]; exact sizeofTy_int _ .u64
  unfold vcIncDecPlaceFinish; rw [hoff_eq, hsz_eq]
  refine ⟨⟨sblk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd_fd : Sem.readVal prog.tags m stBid (Int64.ofNat fd.off) fd.ty = some (.int .u64 oldV) := by
    unfold Sem.readVal at hrd ⊢; rw [hk_ty]; exact hrd
  rw [hrd_fd]
  have ht_fd : fd.ty.intKind?.isSome = true := by unfold CTy.intKind?; rw [hk_ty]; rfl
  have hm1 : BitVec.ofInt 64 (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (-1))) = BitVec.ofInt 64 (-1) := by decide
  refine vcBin_u64_arith (v1 := oldV) (v2 := BitVec.ofInt 64 (-1)) (res := oldV + BitVec.ofInt 64 (-1))
    (Or.inl ⟨rfl, rfl⟩) ht_fd rfl rfl
    (by simp [valIntNum, show IntKind.u64.signed = false from rfl, BitVec.ofInt_natCast]) hm1 ?_
  have hsub : oldV + BitVec.ofInt 64 (-1) = oldV - 1#64 := by bv_omega
  rw [hsub]
  obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := fd.ty) (k := .u64) (oldV - 1#64)
    hnc hk_ty hb hrw hba hoff_al (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  rw [hwr]; exact hk m' hbm hrd'

/-- Evaluate `++(sVar->fld)`, `--(sVar->fld)`, `(sVar->fld)--` as an R-value on an `i32` field (`heap_len`, `heap_max`). -/
theorem vcR_stField_incDec_i32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {op : IncDecOp} {sVar fld : String}
    {stBid : BlockId} {sblk : Block} {fd : FieldDesc} {a a' : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hb : s.mem.blocks stBid = some sblk) (hrw : sblk.perm = .rw)
    (hsz_st : 5968 ≤ sblk.size) (hba : sblk.baseAddr.toNat % 8 = 0)
    (hfd : internalStateSchema.field? fld = some fd)
    (hnc : fd.ty.isConst = false) (hk_ty : fd.ty.unqual = .int .i32)
    (hoff_al : fd.off % 4 = 0) (hoff_sz : fd.off + 4 ≤ 5968)
    (ha' : a' = a + match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)
    (ha_r : -2147483648 ≤ a ∧ a ≤ 2147483647) (ha'_r : -2147483648 ≤ a' ∧ a' ≤ 2147483647)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat fd.off) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits a)))
    (hk : ∀ m',
      BlkMut s.mem m' stBid (fun i => fd.off ≤ i ∧ i < fd.off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat fd.off) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits a')) →
      K (.int .i32 (BitVec.ofInt IntKind.i32.bits (match op with | .preInc | .preDec => a' | _ => a)))
        fd.ty { s with mem := m' } [] [(stBid, Int64.ofNat fd.off, 4)]) :
    vcExprR prog cfg contracts baseEnv s [] [] (.incDec op (.paren (.arrow (.var sVar) fld))) K := by
  rcases s with ⟨r, stk, m, os⟩
  have hr_unfold : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.incDec op (.paren (.arrow (.var sVar) fld))) K =
      vcExprL prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
        (.paren (.arrow (.var sVar) fld))
        fun blk off lty s1 mv1 mh1 => vcIncDecPlaceFinish prog cfg op s1 mv1 mh1 blk off lty K := by
    conv => lhs; unfold vcExprR
  rw [hr_unfold]
  have hl_paren : vcExprL prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.paren (.arrow (.var sVar) fld))
      (fun blk off lty s1 mv1 mh1 => vcIncDecPlaceFinish prog cfg op s1 mv1 mh1 blk off lty K) =
      vcExprL prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
        (.arrow (.var sVar) fld)
        (fun blk off lty s1 mv1 mh1 => vcIncDecPlaceFinish prog cfg op s1 mv1 mh1 blk off lty K) := by
    conv => lhs; unfold vcExprL
  rw [hl_paren, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (fd.off, fd.ty) := by
    change fieldLayout? prog.tags internalStateSchema.ty fld = some (fd.off, fd.ty)
    rw [htags, ← (StructSchema.field?_mem hfd).2]
    exact internalStateLayoutOK.fieldLayoutSome fd (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hoff_eq : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b fd.off
  have hsz_eq : sizeofTy prog.tags fd.ty = 4 := by rw [← sizeofTy_unqual, hk_ty]; exact sizeofTy_int _ .i32
  unfold vcIncDecPlaceFinish; rw [hoff_eq, hsz_eq]
  refine ⟨⟨sblk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd_fd : Sem.readVal prog.tags m stBid (Int64.ofNat fd.off) fd.ty =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits a)) := by
    unfold Sem.readVal at hrd ⊢; rw [hk_ty]; exact hrd
  rw [hrd_fd]
  have ht_fd : fd.ty.intKind?.isSome = true := by unfold CTy.intKind?; rw [hk_ty]; rfl
  have hba4 : sblk.baseAddr.toNat % 4 = 0 := by omega
  obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := fd.ty) (k := .i32)
    (BitVec.ofInt IntKind.i32.bits a') hnc hk_ty hb hrw hba4 hoff_al
    (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  cases op <;>
    (refine vcBin_i32_arith (a := a) (res := a') (Or.inl ⟨rfl, ha'⟩) ht_fd rfl rfl
       (by simp [valIntNum, show IntKind.i32.signed = true from rfl, bv32_ti_ofInt ha_r.1 ha_r.2])
       (by decide) ha_r (by decide) ha'_r ?_
     rw [hwr]; exact hk m' hbm hrd')

/-- Evaluate `baseExpr[idxExpr].fld1.fld2++` (discard) on a `ct_data` array (`Freq++`). -/
theorem vcD_ctData_inc_u16
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr : CExpr} {fld1 fld2 : String}
    {b : BlockId} {baseOff idx foff oldV : Nat} {el : CTy} {blk : Block}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hel : el.unqual = .structTy "ct_data_s") (hsz_el : sizeofTy prog.tags el = 4)
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % 2 = 0) (hbase_al : baseOff % 2 = 0)
    (hbounds : baseOff + 4 * idx + foff + 2 ≤ blk.size)
    (hlim : baseOff + 4 * idx + foff < 2 ^ 63)
    (hfld : (fld1 = "fc" ∧ (fld2 = "code" ∨ fld2 = "freq") ∧ foff = 0) ∨
            (fld1 = "dl" ∧ (fld2 = "len" ∨ fld2 = "dad") ∧ foff = 2))
    (hold : oldV + 1 < 65536)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrd : Sem.readVal prog.tags s.mem b (Int64.ofNat (baseOff + 4 * idx + foff)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldV)))
    (hk : ∀ m',
      BlkMut s.mem m' b (fun i => baseOff + 4 * idx + foff ≤ i ∧ i < baseOff + 4 * idx + foff + 2) →
      Sem.readVal prog.tags m' b (Int64.ofNat (baseOff + 4 * idx + foff)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldV + 1))) →
      K { s with mem := m' } [] [(b, Int64.ofNat (baseOff + 4 * idx + foff), 2)])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.incDec .postInc (.member (.member (.index baseExpr idxExpr) fld1) fld2)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_member_mk]
  refine vcExprL_ctData_field htags hel hsz_el hb (by omega) hlim hfld hbase hidx ?_
  have hsz2 : sizeofTy prog.tags (.typedef "ush" (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  unfold vcIncDecPlaceFinish; rw [hsz2]
  refine ⟨⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd_ush : Sem.readVal prog.tags m b (Int64.ofNat (baseOff + 4 * idx + foff)) (.typedef "ush" (.int .u16)) =
      some (.int .u16 (BitVec.ofNat 16 oldV)) := by simpa [Sem.readVal, CTy.unqual] using hrd
  rw [hrd_ush]
  refine vcBin_i32_arith (a := (oldV : Int)) (b := 1) (res := ((oldV + 1 : Nat) : Int))
    (Or.inl ⟨rfl, by omega⟩) rfl rfl rfl
    (by simp [valIntNum, show IntKind.u16.signed = false from rfl, Nat.mod_eq_of_lt (by omega : oldV < 65536)])
    (by decide) (by omega) (by omega) (by omega) ?_
  have hvi : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits ((oldV + 1 : Nat) : Int))) =
      some (.i32, ((oldV + 1 : Nat) : Int)) := by
    unfold Sem.valAsInt?
    simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, bv32_ti_ofNat (n := oldV + 1) (by omega)]
  have hal_off : (baseOff + 4 * idx + foff) % 2 = 0 := by rcases hfld with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut_any (tags := prog.tags) (ty := .typedef "ush" (.int .u16))
    (k := .u16) rfl rfl hb hrw hba hal_off hbounds hlim hvi
  simp only [intKind_bits_u16, bv16_ofInt_natCast] at hrd'
  rw [hwr]; exact hk m' hbm hrd'

/-- Evaluate `baseExpr[idxExpr].fld1.fld2 += rhsExpr` (discard) on a `ct_data` array (`Freq += count`). -/
theorem vcD_ctData_addEq_u16
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {baseExpr idxExpr rhsExpr : CExpr} {fld1 fld2 : String}
    {b : BlockId} {baseOff idx foff oldV delta : Nat} {el : CTy} {blk : Block}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hel : el.unqual = .structTy "ct_data_s") (hsz_el : sizeofTy prog.tags el = 4)
    (hb : s.mem.blocks b = some blk) (hrw : blk.perm = .rw)
    (hba : blk.baseAddr.toNat % 2 = 0) (hbase_al : baseOff % 2 = 0)
    (hbounds : baseOff + 4 * idx + foff + 2 ≤ blk.size)
    (hlim : baseOff + 4 * idx + foff < 2 ^ 63)
    (hfld : (fld1 = "fc" ∧ (fld2 = "code" ∨ fld2 = "freq") ∧ foff = 0) ∨
            (fld1 = "dl" ∧ (fld2 = "len" ∨ fld2 = "dad") ∧ foff = 2))
    (hsum_lt : oldV + delta < 65536)
    (hbase : vcExprR prog cfg contracts baseEnv s [] [] baseExpr fun p pty s1 mv1 mh1 =>
      p = .ptr b (Int64.ofNat baseOff) ∧ pty.unqual = .ptr el ∧ s1 = s ∧ mv1 = [] ∧ mh1 = [])
    (hidx : vcExprR prog cfg contracts baseEnv s [] [] idxExpr fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = [] ∧ mh2 = [] ∧ ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧
        (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhsExpr fun rv rty s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧ rty.intKind?.isSome = true ∧
      ∃ (ik : IntKind) (ibv : BitVec ik.bits), rv = .int ik ibv ∧ IntKind.usualArith .u16 ik = .i32 ∧
        valIntNum ik ibv = (delta : Int))
    (hrd : Sem.readVal prog.tags s.mem b (Int64.ofNat (baseOff + 4 * idx + foff)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldV)))
    (hk : ∀ m',
      BlkMut s.mem m' b (fun i => baseOff + 4 * idx + foff ≤ i ∧ i < baseOff + 4 * idx + foff + 2) →
      Sem.readVal prog.tags m' b (Int64.ofNat (baseOff + 4 * idx + foff)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (oldV + delta))) →
      K { s with mem := m' } [] [(b, Int64.ofNat (baseOff + 4 * idx + foff), 2)])
    (hbound : (Sem.subscriptBound prog.tags (s.typeEnv baseEnv) prog.fnProtos baseExpr).containsIndex idx := by
      trees_subscript) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .addEq (.member (.member (.index baseExpr idxExpr) fld1) fld2) rhsExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_member_mk]
  refine vcExprL_ctData_field htags hel hsz_el hb (by omega) hlim hfld hbase hidx ?_
  dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty s3 mv3 mh3 ⟨rfl, rfl, rfl, hrty, ik, ibv, rfl, hua, hvd⟩
  have hsz2 : sizeofTy prog.tags (.typedef "ush" (.int .u16)) = 2 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u16
  unfold vcAssignPlaceFinish; rw [hsz2]
  refine ⟨⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  have hrd_ush : Sem.readVal prog.tags m b (Int64.ofNat (baseOff + 4 * idx + foff)) (.typedef "ush" (.int .u16)) =
      some (.int .u16 (BitVec.ofNat 16 oldV)) := by simpa [Sem.readVal, CTy.unqual] using hrd
  rw [hrd_ush]
  refine vcBin_i32_arith (a := (oldV : Int)) (b := (delta : Int)) (res := ((oldV + delta : Nat) : Int))
    (Or.inl ⟨rfl, by omega⟩) rfl hrty hua
    (by simp [valIntNum, show IntKind.u16.signed = false from rfl, Nat.mod_eq_of_lt (by omega : oldV < 65536)])
    hvd (by omega) (by omega) (by omega) ?_
  refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, ?_⟩
  have hbv : BitVec.ofInt IntKind.u16.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits ((oldV + delta : Nat) : Int))) =
      BitVec.ofNat 16 (oldV + delta) := by
    simp only [valIntNum, show IntKind.i32.signed = true from rfl, ↓reduceIte,
      bv32_ti_ofNat (n := oldV + delta) (by omega), intKind_bits_u16]
    exact bv16_ofInt_natCast (oldV + delta)
  rw [hbv]
  have hal_off : (baseOff + 4 * idx + foff) % 2 = 0 := by rcases hfld with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .typedef "ush" (.int .u16))
    (k := .u16) (BitVec.ofNat 16 (oldV + delta)) rfl rfl hb hrw hba hal_off hbounds hlim
  rw [hwr]; exact hk m' hbm hrd'

/-- Evaluate `descVar->max_code = rhsExpr` on `tree_desc *desc`. -/
theorem vcD_treeDesc_write_maxCode
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {descVar : String} {rhsExpr : CExpr}
    {dBid : BlockId} {dOff : Nat} {dblk : Block} {v : BV32}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hlook : s.regs.lookup descVar = some (.ptr dBid (Int64.ofNat dOff), .ptr (.typedef "tree_desc" (.structTy "tree_desc_s"))))
    (hb : s.mem.blocks dBid = some dblk) (hrw : dblk.perm = .rw)
    (hba : dblk.baseAddr.toNat % 8 = 0) (hoff_al : dOff % 8 = 0)
    (hbounds : dOff + 12 ≤ dblk.size) (hlim : dOff + 8 < 2 ^ 63)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhsExpr fun rv _ s3 mv3 mh3 =>
      s3 = s ∧ mv3 = [] ∧ mh3 = [] ∧ vcCast s.mem (.int .i32) rv fun c _ => c = .int .i32 v)
    (hk : ∀ m',
      BlkMut s.mem m' dBid (fun i => dOff + 8 ≤ i ∧ i < dOff + 12) →
      Sem.readVal prog.tags m' dBid (Int64.ofNat (dOff + 8)) (.int .i32) = some (.int .i32 v) →
      K { s with mem := m' } [] [(dBid, Int64.ofNat (dOff + 8), 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var descVar) "max_code") rhsExpr) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hfd : treeDescSchema.field? "max_code" = some ⟨"max_code", 8, .int .i32, 4, 4⟩ := rfl
  have hfl : fieldLayout? prog.tags (.typedef "tree_desc" (.structTy "tree_desc_s")) "max_code" =
      some (8, .int .i32) := by
    unfold fieldLayout?; dsimp only [CTy.unqual]; rw [htags]
    exact treeDescLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem hfd).1
  dsimp only [CTy.decay, CTy.unqual]; rw [hfl]
  dsimp only [isAggTy, CTy.unqual]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcExprR_mono ?_ hrhs
  rintro rv _ s3 mv3 mh3 ⟨rfl, rfl, rfl, hcast⟩
  unfold vcAssignPlaceFinish
  have hoff_eq : Int64.ofInt ((Int64.ofNat dOff).toInt + (8 : Nat)) = Int64.ofNat (dOff + 8) := by
    rw [int64_ofNat_toInt dOff (by omega), show (dOff : Int) + (8 : Nat) = ((dOff + 8 : Nat) : Int) by omega]
    exact int64_ofInt_natCast_b (dOff + 8)
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  rw [hoff_eq, hsz4]
  refine ⟨⟨dblk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  have hba4 : dblk.baseAddr.toNat % 4 = 0 := by omega
  have hal4 : (dOff + 8) % 4 = 0 := by omega
  obtain ⟨m', hwr, hbm, hrd'⟩ := writeVal_int_blkMut (tags := prog.tags) (ty := .int .i32) v
    rfl rfl hb hrw hba4 hal4 hbounds hlim
  unfold vcCast at hcast ⊢
  cases hp : vcPureCast? (.int .i32) rv with
  | some c => rw [hp] at hcast; subst hcast; exact ⟨⟨_, rfl⟩, by rw [hwr]; exact hk m' hbm hrd'⟩
  | none =>
    rw [hp] at hcast
    cases hc : Sem.castVal m (.int .i32) rv with
    | none => rw [hc] at hcast; exact False.elim hcast
    | some c => rw [hc] at hcast; subst hcast; exact ⟨⟨_, rfl⟩, by rw [hwr]; exact hk m' hbm hrd'⟩

end CompactVC

end Zlib.Proof.TreesBuild
