import Curl.Code.Smoke.CleanseCaller
import OpenSSL.Proofs.Cleanse
import Curl.Target
import C99.Proof

/-!
# End-to-End C99 ↔ x86-64 Safety Proof (`Curl.Smoke.CleanseCallerProof`)

Proves `C99.Sem.Safe`, `C99.Sem.TerminatesSafely`, functional zeroing
(`ZeroedRange`), `FramePreserved`, and `NoHeapLeak` for the C99 function
`curl_secure_zero(unsigned char *buf, unsigned long len)` executing under
`X86_64.ABI.asmExt OpenSSL.opensslAsmProg`.
-/

namespace Curl.Smoke

open C99 C99.Sem C99.Proof X86_64 X86_64.ABI X86_64.Proof OpenSSL Spec

def curlSmokeExt : ExtHandler :=
  asmExt opensslAsmProg curlSmokeProg.fnProtos Libc.ExtStep

private theorem curlSmokeProg_fns_secure_zero :
    curlSmokeProg.fns "curl_secure_zero" = some curlSmokeTU_fn_curl_secure_zero := rfl

private theorem curlSmokeProg_fns_cleanse :
    curlSmokeProg.fns "OPENSSL_cleanse" = none := rfl

private theorem curlSmokeProg_fnProtos_cleanse :
    curlSmokeProg.fnProtos "OPENSSL_cleanse" = some opensslCleanseSig := rfl

private theorem curlSmokeProg_tags : curlSmokeProg.tags = [] := rfl

private theorem curlSmokeProg_fnStatics_secure_zero :
    curlSmokeProg.fnStatics "curl_secure_zero" = [] := rfl

private theorem curlSmokeProg_globalEnv : curlSmokeProg.globalEnv = [] := rfl

private theorem sizeof_ptr_u8 : sizeofTy [] (.ptr (.int .u8)) = 8 := by
  simp [sizeofTy, sizeofAux]

private theorem alignof_ptr_u8 : alignofTy [] (.ptr (.int .u8)) = 8 := by
  simp [alignofTy, alignofAux]

private theorem sizeof_u64 : sizeofTy [] (.int .u64) = 8 := by
  simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]

private theorem alignof_u64 : alignofTy [] (.int .u64) = 8 := by
  simp [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]

private theorem castVal_u64_self (m : Mem) (len : BitVec 64) :
    Sem.castVal m (.int .u64) (.int .u64 len) = some (.int .u64 len) :=
  castVal_int_self m .u64 len

private theorem readVal_writeVal_same_ptr (tags : TypeEnv) {m m' : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {el : CTy} {v : Val}
    (hb : m.blocks b = some blk)
    (hv : v = .null ∨ ∃ pb poff, v = .ptr pb poff)
    (hwr : Sem.writeVal m b off (.ptr el) v = some m') :
    Sem.readVal tags m' b off (.ptr el) = some v := by
  unfold Sem.writeVal at hwr
  simp only [CTy.isConst, hb, CTy.unqual, bind, Option.bind, guard, Pure.pure] at hwr
  dsimp at hwr
  have hal : Mem.isAligned blk off 8 = true := by
    cases hg : Mem.isAligned blk off 8
    · simp [hg] at hwr
    · rfl
  simp only [hal, ↓reduceIte] at hwr
  rcases hv with rfl | ⟨pb, poff, rfl⟩
  · have hrd := readBytes_writeBytes_same hb hwr
    have hblk' := writeBytes_blocks_eq hb hwr
    have hal' : Mem.isAligned { blk with bytes := (fun i =>
        if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + Mem.encodeNull.length then
          Mem.encodeNull[i - off.toInt.toNat]?.getD .undef
        else blk.bytes i) } off 8 = true := by simpa [Mem.isAligned] using hal
    unfold Sem.readVal
    simp only [CTy.unqual, hblk', hal', guard_true, bind, Option.bind]
    rw [show (8 : Nat) = Mem.encodeNull.length from rfl, hrd]
    dsimp [pure]
    rw [decodePtr_encodeNull]
  · have hrd := readBytes_writeBytes_same hb hwr
    have hblk' := writeBytes_blocks_eq hb hwr
    have hal' : Mem.isAligned { blk with bytes := (fun i =>
        if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + (Mem.encodePtr pb poff).length then
          (Mem.encodePtr pb poff)[i - off.toInt.toNat]?.getD .undef
        else blk.bytes i) } off 8 = true := by simpa [Mem.isAligned] using hal
    unfold Sem.readVal
    simp only [CTy.unqual, hblk', hal', guard_true, bind, Option.bind]
    rw [show (8 : Nat) = (Mem.encodePtr pb poff).length from rfl, hrd]
    dsimp [pure]
    rw [decodePtr_encodePtr pb poff]

private theorem alloc_write_two_cleanse_props (m m1 m2 : Mem) (base : Nat → UInt64)
    (buf : Val) (len : BitVec 64)
    (hbuf : buf = .null ∨ ∃ b off, buf = .ptr b off)
    (hsz1 : max 1 (sizeofTy [] (.ptr (.int .u8))) < ptrDiffLimit)
    (hal1 : 0 < max 1 (alignofTy [] (.ptr (.int .u8))))
    (hba0' : (base 0).toNat % max 1 (alignofTy [] (.ptr (.int .u8))) = 0)
    (hwr1 : writeVal
      (m.alloc (max 1 (sizeofTy [] (.ptr (.int .u8)))) (max 1 (alignofTy [] (.ptr (.int .u8))))
        .rw .stack (base 0) (fun _ => .undef) hsz1 hal1 hba0').2
      m.nextBlock 0 (CTy.stripConst (.ptr (.int .u8))) buf = some m1)
    (hsz2 : max 1 (sizeofTy [] (.int .u64)) < ptrDiffLimit)
    (hal2 : 0 < max 1 (alignofTy [] (.int .u64)))
    (hba1' : (base 1).toNat % max 1 (alignofTy [] (.int .u64)) = 0)
    (hwr2 : writeVal
      (m1.alloc (max 1 (sizeofTy [] (.int .u64))) (max 1 (alignofTy [] (.int .u64)))
        .rw .stack (base 1) (fun _ => .undef) hsz2 hal2 hba1').2
      m1.nextBlock 0 (CTy.stripConst (.int .u64)) (.int .u64 len) = some m2) :
    m2.nextBlock = m.nextBlock + 2 ∧
    (∃ blkB, m2.blocks m.nextBlock = some blkB ∧ blkB.kind = .stack) ∧
    (∃ blkL, m2.blocks (m.nextBlock + 1) = some blkL ∧ blkL.kind = .stack) ∧
    Sem.readVal [] m2 m.nextBlock 0 (.ptr (.int .u8)) = some buf ∧
    Sem.readVal [] m2 (m.nextBlock + 1) 0 (.int .u64) = some (.int .u64 len) ∧
    (∀ b < m.nextBlock, m2.blocks b = m.blocks b) ∧
    (∀ b ≥ m.nextBlock + 2, m2.blocks b = none) := by
  let al1 := m.alloc (max 1 (sizeofTy [] (.ptr (.int .u8))))
    (max 1 (alignofTy [] (.ptr (.int .u8)))) .rw .stack (base 0) (fun _ => .undef)
    hsz1 hal1 hba0'
  have hblk1 : al1.2.blocks m.nextBlock = some ⟨max 1 (sizeofTy [] (.ptr (.int .u8))),
      max 1 (alignofTy [] (.ptr (.int .u8))), .rw, .stack, base 0, (fun _ => .undef),
      hsz1, hal1, hba0'⟩ := alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hm1_nb : m1.nextBlock = m.nextBlock + 1 := by
    rw [writeVal_nextBlock hwr1]; exact alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _
  let al2 := m1.alloc (max 1 (sizeofTy [] (.int .u64)))
    (max 1 (alignofTy [] (.int .u64))) .rw .stack (base 1) (fun _ => .undef)
    hsz2 hal2 hba1'
  have hblk2 : al2.2.blocks m1.nextBlock = some ⟨max 1 (sizeofTy [] (.int .u64)),
      max 1 (alignofTy [] (.int .u64)), .rw, .stack, base 1, (fun _ => .undef),
      hsz2, hal2, hba1'⟩ := alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have hm2_nb : m2.nextBlock = m.nextBlock + 2 := by
    rw [writeVal_nextBlock hwr2, alloc_snd_nextBlock, hm1_nb]
  have hneBL : m.nextBlock ≠ m.nextBlock + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  have hrdBuf1 : Sem.readVal [] m1 m.nextBlock 0 (.ptr (.int .u8)) = some buf :=
    readVal_writeVal_same_ptr [] hblk1 hbuf hwr1
  have hbeq : m2.blocks m.nextBlock = m1.blocks m.nextBlock := by
    rw [writeVal_blocks_ne hwr2 (by rw [hm1_nb]; exact hneBL)]
    exact alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (by rw [hm1_nb]; exact hneBL)
  have hrdBuf2 : Sem.readVal [] m2 m.nextBlock 0 (.ptr (.int .u8)) = some buf := by
    unfold Sem.readVal Mem.readBytes at hrdBuf1 ⊢
    rw [hbeq]; exact hrdBuf1
  have hrdLen2 : Sem.readVal [] m2 (m.nextBlock + 1) 0 (.int .u64) = some (.int .u64 len) := by
    rw [← hm1_nb]
    exact readVal_writeVal_same_int [] hblk2 hwr2
  obtain ⟨blkB, hbB, hkB⟩ : ∃ blkB, m2.blocks m.nextBlock = some blkB ∧ blkB.kind = .stack := by
    obtain ⟨bs1, hbs1⟩ := writeVal_writeBytes hwr1
    have hb1 := writeBytes_blocks_eq hblk1 hbs1
    rw [hbeq, hb1]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨blkL, hbL, hkL⟩ : ∃ blkL, m2.blocks (m.nextBlock + 1) = some blkL ∧ blkL.kind = .stack := by
    obtain ⟨bs2, hbs2⟩ := writeVal_writeBytes hwr2
    have hb2 := writeBytes_blocks_eq hblk2 hbs2
    rw [hm1_nb] at hb2
    rw [hb2]
    exact ⟨_, rfl, rfl⟩
  have hpres : ∀ b < m.nextBlock, m2.blocks b = m.blocks b := by
    intro b hlt
    have hne1 : b ≠ m.nextBlock := Nat.ne_of_lt hlt
    have hne2 : b ≠ m.nextBlock + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hlt)
    rw [writeVal_blocks_ne hwr2 (by rw [hm1_nb]; exact hne2)]
    rw [alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (by rw [hm1_nb]; exact hne2)]
    rw [writeVal_blocks_ne hwr1 hne1]
    exact alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne1
  have hnone : ∀ b ≥ m.nextBlock + 2, m2.blocks b = none := by
    intro b hb
    exact m2.fresh b (hm2_nb ▸ hb)
  exact ⟨hm2_nb, ⟨blkB, hbB, hkB⟩, ⟨blkL, hbL, hkL⟩, hrdBuf2, hrdLen2, hpres, hnone⟩

private theorem pushCallParams_two_cleanse (m : Mem) (base : Nat → UInt64)
    (buf : Val) (len : BitVec 64)
    (hbuf : buf = .null ∨ ∃ b off, buf = .ptr b off)
    (hba0 : (base 0).toNat % 8 = 0) (hba1 : (base 1).toNat % 8 = 0) :
    ∃ callEnv callBlks m2,
      pushCallParams [] m base 0
        [(⟨"buf", .ptr (.int .u8)⟩, buf), (⟨"len", .int .u64⟩, .int .u64 len)] [] [] =
        some (callEnv, callBlks, m2) := by
  have hsz1 : max 1 (sizeofTy [] (.ptr (.int .u8))) < ptrDiffLimit := by
    rw [sizeof_ptr_u8, ptrDiffLimit_val]; decide
  have hal1 : 0 < max 1 (alignofTy [] (.ptr (.int .u8))) := by
    rw [alignof_ptr_u8]; decide
  have hba0' : (base 0).toNat % max 1 (alignofTy [] (.ptr (.int .u8))) = 0 := by
    rw [alignof_ptr_u8]; exact hba0
  let al1 := m.alloc (max 1 (sizeofTy [] (.ptr (.int .u8))))
    (max 1 (alignofTy [] (.ptr (.int .u8)))) .rw .stack (base 0) (fun _ => .undef)
    hsz1 hal1 hba0'
  have hblk1 : al1.2.blocks m.nextBlock = some ⟨max 1 (sizeofTy [] (.ptr (.int .u8))),
      max 1 (alignofTy [] (.ptr (.int .u8))), .rw, .stack, base 0, (fun _ => .undef),
      hsz1, hal1, hba0'⟩ := alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have halign1 : Mem.isAligned ⟨max 1 (sizeofTy [] (.ptr (.int .u8))),
      max 1 (alignofTy [] (.ptr (.int .u8))), .rw, .stack, base 0, (fun _ => .undef),
      hsz1, hal1, hba0'⟩ 0 8 = true := by
    rw [isAligned_iff]; refine ⟨Int.le_refl _, by decide, ?_⟩; simpa [Int64.toInt_zero] using hba0
  have hin1 : Mem.inBounds ⟨max 1 (sizeofTy [] (.ptr (.int .u8))),
      max 1 (alignofTy [] (.ptr (.int .u8))), .rw, .stack, base 0, (fun _ => .undef),
      hsz1, hal1, hba0'⟩ 0 8 = true := by
    rw [inBounds_iff]; refine ⟨Int.le_refl _, ?_⟩
    simp [Int64.toInt_zero]
  obtain ⟨m1, hwr1⟩ := writeVal_ptr_some (ty := CTy.stripConst (.ptr (.int .u8))) (el := .int .u8)
    rfl rfl hblk1 rfl halign1 hin1 hbuf
  have hm1_nb : m1.nextBlock = m.nextBlock + 1 := by
    rw [writeVal_nextBlock hwr1]; exact alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _
  have hsz2 : max 1 (sizeofTy [] (.int .u64)) < ptrDiffLimit := by
    rw [sizeof_u64, ptrDiffLimit_val]; decide
  have hal2 : 0 < max 1 (alignofTy [] (.int .u64)) := by
    rw [alignof_u64]; decide
  have hba1' : (base 1).toNat % max 1 (alignofTy [] (.int .u64)) = 0 := by
    rw [alignof_u64]; exact hba1
  let al2 := m1.alloc (max 1 (sizeofTy [] (.int .u64)))
    (max 1 (alignofTy [] (.int .u64))) .rw .stack (base 1) (fun _ => .undef)
    hsz2 hal2 hba1'
  have hblk2 : al2.2.blocks m1.nextBlock = some ⟨max 1 (sizeofTy [] (.int .u64)),
      max 1 (alignofTy [] (.int .u64)), .rw, .stack, base 1, (fun _ => .undef),
      hsz2, hal2, hba1'⟩ := alloc_blocks_eq _ _ _ _ _ _ _ _ _ _
  have halign2 : Mem.isAligned ⟨max 1 (sizeofTy [] (.int .u64)),
      max 1 (alignofTy [] (.int .u64)), .rw, .stack, base 1, (fun _ => .undef),
      hsz2, hal2, hba1'⟩ 0 8 = true := by
    rw [isAligned_iff]; refine ⟨Int.le_refl _, by decide, ?_⟩; simpa [Int64.toInt_zero] using hba1
  have hin2 : Mem.inBounds ⟨max 1 (sizeofTy [] (.int .u64)),
      max 1 (alignofTy [] (.int .u64)), .rw, .stack, base 1, (fun _ => .undef),
      hsz2, hal2, hba1'⟩ 0 8 = true := by
    rw [inBounds_iff]; refine ⟨Int.le_refl _, ?_⟩
    simp [Int64.toInt_zero, IntKind.bytes, IntKind.bits]
  obtain ⟨m2, hwr2⟩ := writeVal_int_some (ty := CTy.stripConst (.int .u64)) (k := .u64)
    (v := .int .u64 len) (iv := (len.toNat : Int))
    rfl rfl hblk2 rfl halign2 hin2 rfl
  refine ⟨[("len", m.nextBlock + 1, .int .u64), ("buf", m.nextBlock, .ptr (.int .u8))],
    [m.nextBlock + 1, m.nextBlock], m2, ?_⟩
  rw [pushCallParams_cons hsz1 hal1 hba0' hwr1]
  rw [pushCallParams_cons (idx := 1) hsz2 hal2 hba1' hwr2]
  rw [hm1_nb, pushCallParams_zero]

private theorem pushCallParams_two_cleanse_inv (m m2 : Mem) (base : Nat → UInt64)
    (buf : Val) (len : BitVec 64) (callEnv : Env) (callBlks : List BlockId)
    (hbuf : buf = .null ∨ ∃ b off, buf = .ptr b off)
    (hpush : pushCallParams [] m base 0
      [(⟨"buf", .ptr (.int .u8)⟩, buf), (⟨"len", .int .u64⟩, .int .u64 len)] [] [] =
      some (callEnv, callBlks, m2)) :
    callEnv = [("len", m.nextBlock + 1, .int .u64), ("buf", m.nextBlock, .ptr (.int .u8))] ∧
    callBlks = [m.nextBlock + 1, m.nextBlock] ∧
    m2.nextBlock = m.nextBlock + 2 ∧
    (∃ blkB, m2.blocks m.nextBlock = some blkB ∧ blkB.kind = .stack) ∧
    (∃ blkL, m2.blocks (m.nextBlock + 1) = some blkL ∧ blkL.kind = .stack) ∧
    Sem.readVal [] m2 m.nextBlock 0 (.ptr (.int .u8)) = some buf ∧
    Sem.readVal [] m2 (m.nextBlock + 1) 0 (.int .u64) = some (.int .u64 len) ∧
    (∀ b < m.nextBlock, m2.blocks b = m.blocks b) ∧
    (∀ b ≥ m.nextBlock + 2, m2.blocks b = none) := by
  obtain ⟨hsz1, hal1, hba0', m1, hwr1, hrest1⟩ := pushCallParams_cons_inv hpush
  have hm1_nb : m1.nextBlock = m.nextBlock + 1 := by
    rw [writeVal_nextBlock hwr1]; exact alloc_snd_nextBlock _ _ _ _ _ _ _ _ _ _
  obtain ⟨hsz2, hal2, hba1', m2', hwr2, hrest2⟩ := pushCallParams_cons_inv hrest1
  rw [hm1_nb, pushCallParams_zero, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hrest2
  rcases hrest2 with ⟨rfl, rfl, rfl⟩
  have hprops := alloc_write_two_cleanse_props m m1 m2' base buf len hbuf
    hsz1 hal1 hba0' hwr1 hsz2 hal2 hba1' hwr2
  exact ⟨rfl, rfl, hprops⟩

private theorem writable_mono_lt {m1 m2 : Mem} {p : Val} {n : Nat}
    (hw : Writable m1 p n) (hpres : ∀ b < m1.nextBlock, m2.blocks b = m1.blocks b) :
    Writable m2 p n := by
  rcases hw with ⟨b, off, blk, rfl, hb, hrw, hin⟩
  have hlt : b < m1.nextBlock := lt_nextBlock_of_some hb
  exact ⟨b, off, blk, rfl, (hpres b hlt).trans hb, hrw, hin⟩

private theorem freeStack_two_zeroedRange {m m2 m3 : Mem} {bBuf bLen : BlockId}
    {blkB blkL : Block} {buf : Val} {len : Nat}
    (hbBuf : bBuf = m.nextBlock) (hbLen : bLen = m.nextBlock + 1)
    (hm2B : m2.blocks bBuf = some blkB) (hkB : blkB.kind = .stack)
    (hm2L : m2.blocks bLen = some blkL) (hkL : blkL.kind = .stack)
    (hm2Pres : ∀ b < m.nextBlock, m2.blocks b = m.blocks b)
    (hm2None : ∀ b ≥ m.nextBlock + 2, m2.blocks b = none)
    (hpre : len = 0 ∨ Writable m buf len)
    (hzr : ZeroedRange m2 m3 buf len) :
    let m' := m3.freeStack [bLen, bBuf]
    (∀ b, len = 0 → m'.blocks b = m.blocks b) ∧
    (len > 0 → ZeroedRange m m' buf len) ∧
    FramePreserved m m' (fun b => len > 0 ∧ PtrBlock buf = some b) ∧
    NoHeapLeak m m' EmptySet := by
  intro m'
  subst hbBuf hbLen
  have hzero : len = 0 → ∀ b, m'.blocks b = m.blocks b := by
    intro hl0
    simp only [ZeroedRange, hl0, ↓reduceIte] at hzr
    intro b
    dsimp [m']
    rw [hzr]
    by_cases hbb : b = m.nextBlock
    · subst hbb
      have hnone : m.blocks m.nextBlock = none := m.fresh m.nextBlock (Nat.le_refl _)
      rw [freeStack_blocks_mem_stack m2 [m.nextBlock + 1, m.nextBlock] (by simp) hm2B hkB, hnone]
    · by_cases hbl : b = m.nextBlock + 1
      · subst hbl
        have hnone : m.blocks (m.nextBlock + 1) = none := m.fresh (m.nextBlock + 1) (Nat.le_succ _)
        rw [freeStack_blocks_mem_stack m2 [m.nextBlock + 1, m.nextBlock] (by simp) hm2L hkL, hnone]
      · rw [freeStack_blocks_not_mem m2 [m.nextBlock + 1, m.nextBlock] (by simp [hbb, hbl])]
        by_cases hlt : b < m.nextBlock
        · exact hm2Pres b hlt
        · have h1 : m.nextBlock ≤ b := Nat.le_of_not_lt hlt
          have h2 : m.nextBlock + 1 ≤ b := Nat.lt_of_le_of_ne h1 (Ne.symm hbb)
          have hge : b ≥ m.nextBlock + 2 := Nat.lt_of_le_of_ne h2 (Ne.symm hbl)
          rw [hm2None b hge, m.fresh b (Nat.le_trans (Nat.le_add_right _ 2) hge)]
  by_cases hl0 : len = 0
  · subst hl0
    refine ⟨fun b _ => hzero rfl b, fun h => absurd h (Nat.lt_irrefl 0), ?_, ?_⟩
    · refine ⟨fun b _ _ => hzero rfl b, fun b blk hnone hsome _ => ?_⟩
      rw [hzero rfl b, hnone] at hsome; cases hsome
    · intro b blk hsome _
      left; rw [hzero rfl b] at hsome; simp [hsome]
  · have hlpos : len > 0 := Nat.pos_of_ne_zero hl0
    have hw : Writable m buf len := by rcases hpre with h0 | h <;> first | exact absurd h0 hl0 | exact h
    rcases hw with ⟨pb, poff, pblk, rfl, hpb, _, _⟩
    have hltpb : pb < m.nextBlock := lt_nextBlock_of_some hpb
    have hneBuf : pb ≠ m.nextBlock := Nat.ne_of_lt hltpb
    have hneLen : pb ≠ m.nextBlock + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hltpb)
    simp only [ZeroedRange, hl0, ↓reduceIte] at hzr
    rcases hzr with ⟨pb', poff', pblk2, pblk3, hpeq, hm2pb, hm3pb, hs, ha, hp, hk, hba, hby0, hbyOther, hoth⟩
    cases hpeq
    rw [hm2Pres pb hltpb, hpb, Option.some.injEq] at hm2pb
    subst hm2pb
    have hm3B : m3.blocks m.nextBlock = some blkB := (hoth m.nextBlock hneBuf.symm).trans hm2B
    have hm3L : m3.blocks (m.nextBlock + 1) = some blkL := (hoth (m.nextBlock + 1) hneLen.symm).trans hm2L
    have hm'pb : m'.blocks pb = some pblk3 :=
      (freeStack_blocks_not_mem m3 [m.nextBlock + 1, m.nextBlock] (by simp [hneBuf, hneLen])).trans hm3pb
    have hoth' : ∀ x, x ≠ pb → m'.blocks x = m.blocks x := by
      intro x hxp
      by_cases hxb : x = m.nextBlock
      · subst hxb; rw [freeStack_blocks_mem_stack m3 [m.nextBlock + 1, m.nextBlock] (by simp) hm3B hkB,
          m.fresh m.nextBlock (Nat.le_refl _)]
      · by_cases hxl : x = m.nextBlock + 1
        · subst hxl; rw [freeStack_blocks_mem_stack m3 [m.nextBlock + 1, m.nextBlock] (by simp) hm3L hkL,
            m.fresh (m.nextBlock + 1) (Nat.le_succ _)]
        · rw [freeStack_blocks_not_mem m3 [m.nextBlock + 1, m.nextBlock] (by simp [hxb, hxl]), hoth x hxp]
          by_cases hlt : x < m.nextBlock
          · exact hm2Pres x hlt
          · have h1 : m.nextBlock ≤ x := Nat.le_of_not_lt hlt
            have h2 : m.nextBlock + 1 ≤ x := Nat.lt_of_le_of_ne h1 (Ne.symm hxb)
            have hge : x ≥ m.nextBlock + 2 := Nat.lt_of_le_of_ne h2 (Ne.symm hxl)
            rw [hm2None x hge, m.fresh x (Nat.le_trans (Nat.le_add_right _ 2) hge)]
    refine ⟨fun _ h => absurd h hl0, ?_, ?_, ?_⟩
    · intro _
      simp only [ZeroedRange, hl0, ↓reduceIte]
      exact ⟨pb, poff, pblk, pblk3, rfl, hpb, hm'pb, hs, ha, hp, hk, hba, hby0, hbyOther, hoth'⟩
    · refine ⟨?_, ?_⟩
      · intro x _ hnot
        exact hoth' x (fun heq => hnot ⟨hlpos, by simp [PtrBlock, heq]⟩)
      · intro x blkx hxnone hxsome hnot
        rw [hoth' x (fun heq => hnot ⟨hlpos, by simp [PtrBlock, heq]⟩), hxnone] at hxsome
        cases hxsome
    · intro x blkx hxsome _
      by_cases hxp : x = pb
      · subst hxp; left; simp [hpb]
      · left; rw [hoth' x hxp] at hxsome; simp [hxsome]

private theorem asmExt_cleanse_det {prog : AsmProg} {sigs : String → Option FnSig}
    {fallback : ExtHandler} {args : List Val} {m m0 m1 : Mem} {os os1 : OSState}
    {ret0 ret1 : Val} {a0 a1 : AsmVal}
    (hfn : (prog.fns "OPENSSL_cleanse").isSome = true)
    (hasm : args.mapM cValToAsmVal = some [a0, a1])
    (h0 : asmExt prog sigs fallback "OPENSSL_cleanse" args m os (.ok ret0 m0 os))
    (h1 : asmExt prog sigs fallback "OPENSSL_cleanse" args m os (.ok ret1 m1 os1)) :
    ret1 = ret0 ∧ m1 = m0 ∧ os1 = os := by
  simp only [asmExt, hfn, ↓reduceIte] at h0 h1
  rcases h0 with ⟨fn0, rt0, ps0, aa0, hfn0, hsig0, _, hasm0, _, hall0⟩
  rcases h1 with ⟨fn1, rt1, ps1, aa1, hfn1, hsig1, _, hasm1, hos1, hall1⟩
  rw [hfn0] at hfn1; cases hfn1
  rw [hsig0] at hsig1; cases hsig1
  rw [hasm] at hasm0 hasm1; cases hasm0; cases hasm1
  let ir : RegFile := fun r => if r == .rsp then .retSentinel else .int 0
  have hir : initRegFileValid [a0, a1] ir := by
    refine ⟨rfl, ?_, rfl, ?_⟩
    · intro r hr
      simp only [Reg64.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨0, rfl⟩
    · intro r hr
      simp only [Reg64.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨s0, rv0, hinit0, hstar0, hret0⟩ := hall0 ir hir
  obtain ⟨s1, rv1, hinit1, hstar1, hret1⟩ := hall1 ir hir
  rw [hinit0] at hinit1; cases hinit1
  obtain ⟨hrv, hm⟩ := asmStar_returned_unique hstar1 hstar0
  subst hrv hm
  rw [hret0] at hret1; cases hret1
  exact ⟨rfl, rfl, hos1⟩

/-- End-to-end safety, termination, and zeroing postcondition theorem for
`curl_secure_zero(buf, len)` calling verified x86-64 assembly `OPENSSL_cleanse`,
parameterized over `PointerConfig` (in particular `C99.Policy.strictC17`). -/
theorem curl_secure_zero_safe_and_terminates
    (cfg : PointerConfig) (gEnv : Env) (m : Mem) (os : OSState) (buf : Val) (len : BitVec 64)
    (hbuf : buf = .null ∨ ∃ b off, buf = .ptr b off)
    (hpre : len.toNat = 0 ∨ Writable m buf len.toNat) :
    let fnTy := CTy.fnPtr .void [.ptr (.int .u8), .int .u64] false
    let s0 : RunState := .running
      (.expr (.ret (.rval (.int .u64 len) .void)
        [.callArgF "curl_secure_zero" fnTy [(buf, .void)] []]) .returnVal [])
      gEnv [] m os (.stop .void)
    Safe curlSmokeProg cfg curlSmokeExt s0 ∧
    TerminatesSafely curlSmokeProg cfg curlSmokeExt s0 ∧
    ∀ ret m' os', Star (Step curlSmokeProg cfg curlSmokeExt) s0 (.returned ret m' os') →
      ret = .void ∧ os' = os ∧
      (len.toNat = 0 → ∀ b, m'.blocks b = m.blocks b) ∧
      (len.toNat > 0 → ZeroedRange m m' buf len.toNat) ∧
      FramePreserved m m' (fun b => len.toNat > 0 ∧ PtrBlock buf = some b) ∧
      NoHeapLeak m m' EmptySet := by
  intro fnTy s0
  let Q : Val → Mem → OSState → Prop := fun ret m' os' =>
    ret = .void ∧ os' = os ∧
    (len.toNat = 0 → ∀ b, m'.blocks b = m.blocks b) ∧
    (len.toNat > 0 → ZeroedRange m m' buf len.toNat) ∧
    FramePreserved m m' (fun b => len.toNat > 0 ∧ PtrBlock buf = some b) ∧
    NoHeapLeak m m' EmptySet
  suffices hwp : WPTerm curlSmokeProg cfg curlSmokeExt Q s0 by
    exact ⟨hwp.safe, hwp.terminatesSafely, fun ret m' os' hstar => hwp.post hstar⟩
  have hstep0 : stepDet curlSmokeProg cfg s0 =
      some (.callFn "curl_secure_zero" fnTy [(buf, .void), (.int .u64 len, .void)]
        [] .returnVal gEnv [] m os (.stop .void)) := rfl
  have hcastBuf : castVal m (.ptr .void) buf = some buf := by
    rcases hbuf with rfl | ⟨pb, poff, rfl⟩ <;> simp
  have hcastU8 : castVal m (.ptr (.int .u8)) buf = some buf := by
    rcases hbuf with rfl | ⟨pb, poff, rfl⟩ <;> simp
  have hcastLen : castVal m (.int .u64) (.int .u64 len) = some (.int .u64 len) :=
    castVal_u64_self m len
  have hcoerce0 : coerceCallArgs m [.ptr (.int .u8), .int .u64] false
      [(buf, .void), (.int .u64 len, .void)] = some [buf, .int .u64 len] :=
    coerceCallArgs_cons_nonvariadic hcastU8 (coerceCallArgs_cons_nonvariadic hcastLen (coerceCallArgs_nil m))
  have hwit : ∃ cEnv cBlks cm,
      pushCallParams curlSmokeProg.tags m (fun _ => 0) 0
        (curlSmokeTU_fn_curl_secure_zero.params.zip [buf, .int .u64 len])
        ((curlSmokeProg.fnStatics "curl_secure_zero") ++ curlSmokeProg.globalEnv) [] =
      some (cEnv, cBlks, cm) := by
    obtain ⟨cEnv, cBlks, m2, hpush⟩ :=
      pushCallParams_two_cleanse m (fun _ => 0) buf len hbuf (by decide) (by decide)
    exact ⟨cEnv, cBlks, m2, by
      simpa [curlSmokeProg_tags, curlSmokeTU_fn_curl_secure_zero,
        curlSmokeProg_fnStatics_secure_zero, curlSmokeProg_globalEnv] using hpush⟩
  refine WPTerm.of_call_internal (coerced := [buf, .int .u64 len]) hstep0 curlSmokeProg_fns_secure_zero
    (by simpa [curlSmokeTU_fn_curl_secure_zero] using hcoerce0) hwit ?_
  intro base callEnv callBlks m2 hpush
  rw [curlSmokeProg_tags, curlSmokeProg_fnStatics_secure_zero, curlSmokeProg_globalEnv] at hpush
  change pushCallParams [] m base 0
      [(⟨"buf", .ptr (.int .u8)⟩, buf), (⟨"len", .int .u64⟩, .int .u64 len)] [] [] =
    some (callEnv, callBlks, m2) at hpush
  obtain ⟨rfl, rfl, _, ⟨blkB, hm2B, hkB⟩, ⟨blkL, hm2L, hkL⟩,
      hrdBuf2, hrdLen2, hm2Pres, hm2None⟩ :=
    pushCallParams_two_cleanse_inv m m2 base buf len callEnv callBlks hbuf hpush
  apply WPTerm.of_det (by rfl)
  apply WPTerm.of_det (by rfl)
  apply WPTerm.of_exprPure (by rfl)
  have henum : enumConst? curlSmokeProg.tags "OPENSSL_cleanse" = none := by
    simp [curlSmokeProg_tags, enumConst?]
  apply WPTerm.of_exprPure (by
    simp [stepExprPure, List.lookup, henum, curlSmokeProg_fnProtos_cleanse, opensslCleanseSig]
    exact ⟨rfl, rfl, rfl⟩)
  apply WPTerm.of_exprPure (by rfl)
  apply WPTerm.of_exprPure (by rfl)
  let fnCleanseTy := CTy.fnPtr .void [.ptr .void, .int .u64] false
  apply WPTerm.of_exprPure (m' := m2) (mods' := [])
    (es' := .ret (.rval buf (.ptr (.int .u8)))
      [.castF (.ptr .void), .callArgF "OPENSSL_cleanse" fnCleanseTy [] [.var "len"]])
    (by simp [stepExprPure, readPlace, CTy.unqual, List.lookup, ModSet.conflicts, CTy.decay, curlSmokeProg_tags, hrdBuf2, fnCleanseTy])
  have hcastBuf2 : castVal m2 (.ptr .void) buf = some buf := by
    rcases hbuf with rfl | ⟨pb, poff, rfl⟩ <;> simp
  apply WPTerm.of_exprPure (m' := m2) (mods' := [])
    (es' := .ret (.rval buf (.ptr .void))
      [.callArgF "OPENSSL_cleanse" fnCleanseTy [] [.var "len"]])
    (by simp [stepExprPure, hcastBuf2, fnCleanseTy])
  apply WPTerm.of_exprPure (by rfl)
  apply WPTerm.of_exprPure (m' := m2) (mods' := [])
    (es' := .ret (.rval (.int .u64 len) (.int .u64))
      [.callArgF "OPENSSL_cleanse" fnCleanseTy [(buf, .ptr .void)] []])
    (by simp [stepExprPure, readPlace, CTy.unqual, List.lookup, ModSet.conflicts, CTy.decay, curlSmokeProg_tags, hrdLen2, fnCleanseTy])
  have hcoerce2 : coerceCallArgs m2 [.ptr .void, .int .u64] false
      [(buf, .ptr .void), (.int .u64 len, .int .u64)] = some [buf, .int .u64 len] :=
    coerceCallArgs_cons_nonvariadic hcastBuf2
      (coerceCallArgs_cons_nonvariadic (castVal_u64_self m2 len) (coerceCallArgs_nil m2))
  obtain ⟨a0, a1, hasm⟩ : ∃ a0 a1, [buf, .int .u64 len].mapM cValToAsmVal = some [a0, a1] := by
    rcases hbuf with rfl | ⟨pb, poff, rfl⟩
    · exact ⟨.int 0, .int len, by simp [cValToAsmVal, IntKind.signed]; apply BitVec.eq_of_toNat_eq; simp; exact Nat.mod_eq_of_lt len.isLt⟩
    · exact ⟨.ptr pb poff, .int len, by simp [cValToAsmVal, IntKind.signed]; apply BitVec.eq_of_toNat_eq; simp; exact Nat.mod_eq_of_lt len.isLt⟩
  have hpre2 : opensslCleanseContract.pre m2 [buf, .int .u64 len] := by
    refine ⟨buf, len, rfl, ?_⟩
    rcases hpre with h0 | hw
    · exact Or.inl h0
    · exact Or.inr (writable_mono_lt hw hm2Pres)
  have hsafeExt := asmExt_safe_of_contract (fallback := Libc.ExtStep)
    (openssl_cleanse_contract_safe curlSmokeProg.fnProtos curlSmokeProg_fnProtos_cleanse)
    (m := m2) (os := os) (args := [buf, .int .u64 len]) (asmArgsVal := [a0, a1])
    rfl hpre2 hasm
  obtain ⟨⟨ret0, m30, hext0, hpost0⟩, hnoub⟩ := hsafeExt
  refine WPTerm.of_call_ext (by rfl) curlSmokeProg_fns_cleanse rfl hcoerce2
    ⟨ret0, m30, os, hext0⟩ hnoub ?_
  intro ret m3 os' hext
  have hfnIs : (opensslAsmProg.fns "OPENSSL_cleanse").isSome = true := rfl
  obtain ⟨rfl, rfl, rfl⟩ := asmExt_cleanse_det hfnIs hasm hext0 hext
  rcases hpost0 with ⟨rfl, ptr', len', hargsEq, hzr, _, _⟩
  cases hargsEq
  apply WPTerm.of_det (by rfl)
  have hfsNil : m3.freeStack [] = m3 := by
    cases m3; simp [Mem.freeStack]
  have hblkEnd : stepDet curlSmokeProg cfg
      (.running (.stmt .nop)
        [("len", m.nextBlock + 1, .int .u64), ("buf", m.nextBlock, .ptr (.int .u8))]
        [] m3 os'
        (.blockEnd [("len", m.nextBlock + 1, .int .u64), ("buf", m.nextBlock, .ptr (.int .u8))]
          [m.nextBlock + 1, m.nextBlock]
          (.callFrame gEnv [] .void curlSmokeTU_fn_curl_secure_zero.body [] .returnVal (.stop .void)))) =
      some (.next (.running (.stmt .nop)
        [("len", m.nextBlock + 1, .int .u64), ("buf", m.nextBlock, .ptr (.int .u8))]
        [m.nextBlock + 1, m.nextBlock] m3 os'
        (.callFrame gEnv [] .void curlSmokeTU_fn_curl_secure_zero.body [] .returnVal (.stop .void)))) := by
    unfold stepDet
    dsimp only
    rw [hfsNil]
  apply WPTerm.of_det_state hblkEnd
  apply WPTerm.of_det (by rfl)
  have hretVoid : stepDet curlSmokeProg cfg
      (.running (.expr (.ret (.rval .void .void) []) .returnVal [])
        gEnv [] (m3.freeStack [m.nextBlock + 1, m.nextBlock]) os' (.stop .void)) =
      some (.next (.returned .void (m3.freeStack [m.nextBlock + 1, m.nextBlock]) os')) := by
    unfold stepDet
    simp [Cont.topRetTy, CTy.isVoid, CTy.unqual, unwindReturn]
  apply WPTerm.of_det_state hretVoid
  apply WPTerm.returned
  have hfree := freeStack_two_zeroedRange rfl rfl hm2B hkB hm2L hkL hm2Pres hm2None hpre hzr
  exact ⟨rfl, rfl, fun hl0 b => hfree.1 b hl0, hfree.2.1, hfree.2.2.1, hfree.2.2.2⟩

end Curl.Smoke
