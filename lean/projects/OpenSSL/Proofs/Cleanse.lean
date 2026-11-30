import OpenSSL.Code.crypto.Cleanse
import X86_64.Proof
import C99.Proof.Mem

/-!
# Safety, Termination & Functional Zeroing Proof for `OPENSSL_cleanse` (`OpenSSL.CleanseProof`)

Machine-checked proof (0 `sorry`, 0 custom `axiom`) of `opensslCleanseFn`
over `X86_64.Sem` and `C99.Mem`, covering all input lengths (`0`, `1..14`, and
`≥ 15` with arbitrary initial pointer alignment) and lifting to `X86_64.ABI.asmExt`.
-/

namespace OpenSSL

open C99 C99.Proof X86_64 X86_64.Sem X86_64.ABI X86_64.Proof Spec

/-! ## 1. Reusable Single-Step `stepDet` Lemmas -/

private theorem stepDet_endbr64 {fn : AsmFn} {pc : Nat} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some .endbr64) :
    stepDet (.running fn pc regs fl m ir) = .running fn (pc + 1) regs fl m ir := by
  simp [stepDet, hi]

private theorem stepDet_xor64_self {fn : AsmFn} {pc : Nat} {r : Reg64} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.xor64 r r)) :
    stepDet (.running fn pc regs fl m ir) =
      .running fn (pc + 1) (regs.set r (.int 0)) (logicFlags 0) m ir := by
  simp [stepDet, hi]

private theorem stepDet_cmpImm64 {fn : AsmFn} {pc : Nat} {imm : Int64} {r : Reg64}
    {regs : RegFile} {fl : Flags} {m : Mem} {ir : RegFile} {v : BitVec 64}
    (hi : fn.instrList[pc]? = some (.cmpImm64 imm r)) (hr : regs r = .int v) :
    stepDet (.running fn pc regs fl m ir) =
      .running fn (pc + 1) regs (subFlags v (BitVec.ofInt 64 imm.toInt)) m ir := by
  simp [stepDet, hi, hr]

private theorem stepDet_subImm64 {fn : AsmFn} {pc : Nat} {imm : Int64} {r : Reg64}
    {regs : RegFile} {fl : Flags} {m : Mem} {ir : RegFile} {v : BitVec 64}
    (hi : fn.instrList[pc]? = some (.subImm64 imm r)) (hr : regs r = .int v) :
    stepDet (.running fn pc regs fl m ir) =
      .running fn (pc + 1) (regs.set r (.int (v - BitVec.ofInt 64 imm.toInt)))
        (subFlags v (BitVec.ofInt 64 imm.toInt)) m ir := by
  simp [stepDet, hi, hr]

private theorem stepDet_testImm64_int {fn : AsmFn} {pc : Nat} {imm : Int64} {r : Reg64}
    {regs : RegFile} {fl : Flags} {m : Mem} {ir : RegFile} {v : BitVec 64}
    (hi : fn.instrList[pc]? = some (.testImm64 imm r)) (hr : regs r = .int v) :
    stepDet (.running fn pc regs fl m ir) =
      .running fn (pc + 1) regs (logicFlags (v &&& BitVec.ofInt 64 imm.toInt)) m ir := by
  simp [stepDet, hi, hr]

private theorem stepDet_testImm64_ptr {fn : AsmFn} {pc : Nat} {imm : Int64} {r : Reg64}
    {regs : RegFile} {fl : Flags} {m : Mem} {ir : RegFile} {b : BlockId} {off : Int64} {addr : UInt64}
    (hi : fn.instrList[pc]? = some (.testImm64 imm r)) (hr : regs r = .ptr b off)
    (haddr : m.addrOf b off = some addr) :
    stepDet (.running fn pc regs fl m ir) =
      .running fn (pc + 1) regs (logicFlags (BitVec.ofNat 64 addr.toNat &&& BitVec.ofInt 64 imm.toInt)) m ir := by
  simp [stepDet, hi, hr, haddr]

private theorem stepDet_lea_int {fn : AsmFn} {pc : Nat} {disp : Int64} {base dst : Reg64}
    {regs : RegFile} {fl : Flags} {m : Mem} {ir : RegFile} {v : BitVec 64}
    (hi : fn.instrList[pc]? = some (.lea disp base dst)) (hr : regs base = .int v) :
    stepDet (.running fn pc regs fl m ir) =
      .running fn (pc + 1) (regs.set dst (.int (v + BitVec.ofInt 64 disp.toInt))) fl m ir := by
  simp [stepDet, hi, hr]

private theorem stepDet_lea_ptr {fn : AsmFn} {pc : Nat} {disp : Int64} {base dst : Reg64}
    {regs : RegFile} {fl : Flags} {m : Mem} {ir : RegFile} {b : BlockId} {off : Int64} {blk : Block}
    (hi : fn.instrList[pc]? = some (.lea disp base dst)) (hr : regs base = .ptr b off)
    (hb : m.blocks b = some blk) (hlo : 0 ≤ off.toInt + disp.toInt)
    (hhi : off.toInt + disp.toInt ≤ (blk.size : Int)) :
    stepDet (.running fn pc regs fl m ir) =
      .running fn (pc + 1) (regs.set dst (.ptr b (Int64.ofInt (off.toInt + disp.toInt)))) fl m ir := by
  simp [stepDet, hi, hr, hb, hlo, hhi]

private theorem int64_ofInt_toInt_self (off : Int64) : Int64.ofInt (off.toInt + 0) = off := by
  rw [Int.add_zero]
  cases off with | ofUInt64 u =>
  cases u with | ofBitVec bv =>
  apply congrArg (fun x => Int64.ofUInt64 (UInt64.ofBitVec x))
  apply BitVec.eq_of_toInt_eq
  change (BitVec.ofInt 64 bv.toInt).toInt = bv.toInt
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (BitVec.le_toInt (x := bv)) (BitVec.toInt_lt (x := bv))

private theorem stepDet_movStore8_zero {fn : AsmFn} {pc : Nat} {src : Reg8} {base : Reg64}
    {regs : RegFile} {fl : Flags} {m m' : Mem} {ir : RegFile} {b : BlockId} {off : Int64}
    (hi : fn.instrList[pc]? = some (.movStore8 src base 0))
    (hs : regs src.parent = .int 0) (hb : regs base = .ptr b off)
    (hoff0 : 0 ≤ off.toInt) (hwr : m.writeBytes b off [.byte 0] = some m') :
    stepDet (.running fn pc regs fl m ir) = .running fn (pc + 1) regs fl m' ir := by
  have h0i : (0 : Int64).toInt = 0 := rfl
  simp [stepDet, hi, hs, hb, h0i, hoff0, hwr]

private theorem stepDet_movStore64_zero {fn : AsmFn} {pc : Nat} {src base : Reg64}
    {regs : RegFile} {fl : Flags} {m m' : Mem} {ir : RegFile} {b : BlockId} {off : Int64}
    (hi : fn.instrList[pc]? = some (.movStore64 src base 0))
    (hs : regs src = .int 0) (hb : regs base = .ptr b off)
    (hoff0 : 0 ≤ off.toInt) (hwr : m.writeBytes b off (Mem.encodeInt .u64 0) = some m') :
    stepDet (.running fn pc regs fl m ir) = .running fn (pc + 1) regs fl m' ir := by
  have h0i : (0 : Int64).toInt = 0 := rfl
  dsimp only [stepDet]
  rw [hi]; dsimp only
  rw [hs, hb]; dsimp only
  rw [h0i, int64_ofInt_toInt_self off, Int.add_zero]
  simp only [hoff0, ↓reduceIte]
  erw [hwr]

private theorem stepDet_jmp {fn : AsmFn} {pc npc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.jmp lbl))
    (hl : fn.labelPc lbl = some npc) :
    stepDet (.running fn pc regs fl m ir) = .running fn npc regs fl m ir := by
  simp [stepDet, hi, hl]

private theorem stepDet_je_true {fn : AsmFn} {pc npc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.je lbl))
    (hzf : fl.zf = true) (hl : fn.labelPc lbl = some npc) :
    stepDet (.running fn pc regs fl m ir) = .running fn npc regs fl m ir := by
  simp [stepDet, hi, hzf, hl]

private theorem stepDet_jz_true {fn : AsmFn} {pc npc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.jz lbl))
    (hzf : fl.zf = true) (hl : fn.labelPc lbl = some npc) :
    stepDet (.running fn pc regs fl m ir) = .running fn npc regs fl m ir := by
  simp [stepDet, hi, hzf, hl]

private theorem stepDet_jz_false {fn : AsmFn} {pc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.jz lbl)) (hzf : fl.zf = false) :
    stepDet (.running fn pc regs fl m ir) = .running fn (pc + 1) regs fl m ir := by
  simp [stepDet, hi, hzf]

private theorem stepDet_jne_true {fn : AsmFn} {pc npc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.jne lbl))
    (hzf : fl.zf = false) (hl : fn.labelPc lbl = some npc) :
    stepDet (.running fn pc regs fl m ir) = .running fn npc regs fl m ir := by
  simp [stepDet, hi, hzf, hl]

private theorem stepDet_jnz_true {fn : AsmFn} {pc npc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.jnz lbl))
    (hzf : fl.zf = false) (hl : fn.labelPc lbl = some npc) :
    stepDet (.running fn pc regs fl m ir) = .running fn npc regs fl m ir := by
  simp [stepDet, hi, hzf, hl]

private theorem stepDet_jnz_false {fn : AsmFn} {pc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.jnz lbl)) (hzf : fl.zf = true) :
    stepDet (.running fn pc regs fl m ir) = .running fn (pc + 1) regs fl m ir := by
  simp [stepDet, hi, hzf]

private theorem stepDet_jae_true {fn : AsmFn} {pc npc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.jae lbl))
    (hcf : fl.cf = false) (hl : fn.labelPc lbl = some npc) :
    stepDet (.running fn pc regs fl m ir) = .running fn npc regs fl m ir := by
  simp [stepDet, hi, hcf, hl]

private theorem stepDet_jae_false {fn : AsmFn} {pc : Nat} {lbl : String} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.jae lbl)) (hcf : fl.cf = true) :
    stepDet (.running fn pc regs fl m ir) = .running fn (pc + 1) regs fl m ir := by
  simp [stepDet, hi, hcf]

private theorem stepDet_ret {fn : AsmFn} {pc : Nat} {rep : Bool} {regs : RegFile} {fl : Flags}
    {m : Mem} {ir : RegFile} (hi : fn.instrList[pc]? = some (.ret rep))
    (hcs : calleeSavedOk regs ir = true) :
    stepDet (.running fn pc regs fl m ir) = .returned (regs .rax) m := by
  simp [stepDet, hi, hcs]

/-! ## 2. Static Control-Flow & Instruction Lookup for `opensslCleanseFn` -/

private theorem lbl_Little : opensslCleanseFn.labelPc ".Little" = some 6 := by decide
private theorem lbl_Lret : opensslCleanseFn.labelPc ".Lret" = some 10 := by decide
private theorem lbl_Lot : opensslCleanseFn.labelPc ".Lot" = some 11 := by decide
private theorem lbl_Laligned : opensslCleanseFn.labelPc ".Laligned" = some 17 := by decide

private theorem instr_0 : opensslCleanseFn.instrList[0]? = some .endbr64 := by decide
private theorem instr_1 : opensslCleanseFn.instrList[1]? = some (.xor64 .rax .rax) := by decide
private theorem instr_2 : opensslCleanseFn.instrList[2]? = some (.cmpImm64 15 .rsi) := by decide
private theorem instr_3 : opensslCleanseFn.instrList[3]? = some (.jae ".Lot") := by decide
private theorem instr_4 : opensslCleanseFn.instrList[4]? = some (.cmpImm64 0 .rsi) := by decide
private theorem instr_5 : opensslCleanseFn.instrList[5]? = some (.je ".Lret") := by decide
private theorem instr_6 : opensslCleanseFn.instrList[6]? = some (.movStore8 .al .rdi 0) := by decide
private theorem instr_7 : opensslCleanseFn.instrList[7]? = some (.subImm64 1 .rsi) := by decide
private theorem instr_8 : opensslCleanseFn.instrList[8]? = some (.lea 1 .rdi .rdi) := by decide
private theorem instr_9 : opensslCleanseFn.instrList[9]? = some (.jnz ".Little") := by decide
private theorem instr_10 : opensslCleanseFn.instrList[10]? = some (.ret true) := by decide
private theorem instr_11 : opensslCleanseFn.instrList[11]? = some (.testImm64 7 .rdi) := by decide
private theorem instr_12 : opensslCleanseFn.instrList[12]? = some (.jz ".Laligned") := by decide
private theorem instr_13 : opensslCleanseFn.instrList[13]? = some (.movStore8 .al .rdi 0) := by decide
private theorem instr_14 : opensslCleanseFn.instrList[14]? = some (.lea (-1) .rsi .rsi) := by decide
private theorem instr_15 : opensslCleanseFn.instrList[15]? = some (.lea 1 .rdi .rdi) := by decide
private theorem instr_16 : opensslCleanseFn.instrList[16]? = some (.jmp ".Lot") := by decide
private theorem instr_17 : opensslCleanseFn.instrList[17]? = some (.movStore64 .rax .rdi 0) := by decide
private theorem instr_18 : opensslCleanseFn.instrList[18]? = some (.lea (-8) .rsi .rsi) := by decide
private theorem instr_19 : opensslCleanseFn.instrList[19]? = some (.testImm64 (-8) .rsi) := by decide
private theorem instr_20 : opensslCleanseFn.instrList[20]? = some (.lea 8 .rdi .rdi) := by decide
private theorem instr_21 : opensslCleanseFn.instrList[21]? = some (.jnz ".Laligned") := by decide
private theorem instr_22 : opensslCleanseFn.instrList[22]? = some (.cmpImm64 0 .rsi) := by decide
private theorem instr_23 : opensslCleanseFn.instrList[23]? = some (.jne ".Little") := by decide
private theorem instr_24 : opensslCleanseFn.instrList[24]? = some (.ret true) := by decide

private theorem mapM_two_some {α β : Type} (f : α → Option β) (x y : α) (res : List β)
    (h : [x, y].mapM f = some res) :
    ∃ a b, f x = some a ∧ f y = some b ∧ res = [a, b] := by
  dsimp [List.mapM, List.mapM.loop] at h
  cases hx : f x with
  | none => rw [hx] at h; simp at h
  | some a =>
    cases hy : f y with
    | none => rw [hx, hy] at h; simp at h
    | some b =>
      rw [hx, hy] at h
      simp only [Option.bind_some, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append] at h
      cases h
      exact ⟨a, b, rfl, rfl, rfl⟩

private def regsInv (ir regs : RegFile) (b : BlockId) (off : Int64) (k : Nat) : Prop :=
  regs .rax = .int 0 ∧
  regs .rdi = .ptr b off ∧
  regs .rsi = .int (BitVec.ofNat 64 k) ∧
  regs .rsp = ir .rsp ∧
  ∀ r ∈ Reg64.calleeSaved, regs r = ir r

private theorem calleeSavedOk_of_regsInv {ir regs : RegFile} {b : BlockId} {off : Int64} {k : Nat}
    (h : regsInv ir regs b off k) :
    calleeSavedOk regs ir = true := by
  rcases h with ⟨_, _, _, hrsp, hcs⟩
  simp only [calleeSavedOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨hrsp, fun r hr => hcs r hr⟩

private theorem regsInv_set_rdi {ir regs : RegFile} {b : BlockId} {off off' : Int64} {k : Nat}
    (h : regsInv ir regs b off k) :
    regsInv ir (regs.set .rdi (.ptr b off')) b off' k := by
  rcases h with ⟨hrax, _, hrsi, hrsp, hcs⟩
  refine ⟨hrax, rfl, hrsi, hrsp, fun r hr => ?_⟩
  have hne : r ≠ .rdi := by cases r <;> simp_all [Reg64.calleeSaved]
  simp [RegFile.set_ne _ _ hne, hcs r hr]

private theorem regsInv_set_rsi {ir regs : RegFile} {b : BlockId} {off : Int64} {k k' : Nat}
    (h : regsInv ir regs b off k) :
    regsInv ir (regs.set .rsi (.int (BitVec.ofNat 64 k'))) b off k' := by
  rcases h with ⟨hrax, hrdi, _, hrsp, hcs⟩
  refine ⟨hrax, hrdi, rfl, hrsp, fun r hr => ?_⟩
  have hne : r ≠ .rsi := by cases r <;> simp_all [Reg64.calleeSaved]
  simp [RegFile.set_ne _ _ hne, hcs r hr]

private theorem regsInv_set_rax_zero {ir regs : RegFile} {b : BlockId} {off : Int64} {k : Nat}
    (hrdi : regs .rdi = .ptr b off) (hrsi : regs .rsi = .int (BitVec.ofNat 64 k))
    (hrsp : regs .rsp = ir .rsp) (hcs : ∀ r ∈ Reg64.calleeSaved, regs r = ir r) :
    regsInv ir (regs.set .rax (.int 0)) b off k := by
  refine ⟨rfl, hrdi, hrsi, hrsp, fun r hr => ?_⟩
  have hne : r ≠ .rax := by cases r <;> simp_all [Reg64.calleeSaved]
  simp [RegFile.set_ne _ _ hne, hcs r hr]

/-! ## 3. Slice Zeroing & `writeBytes` Lemmas -/

def ZeroedSlice (m m' : Mem) (b : BlockId) (start len : Nat) : Prop :=
  if len = 0 then m' = m
  else
    m'.nextBlock = m.nextBlock ∧
    ∃ blk blk',
      m.blocks b = some blk ∧
      m'.blocks b = some blk' ∧
      blk'.size = blk.size ∧
      blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧
      blk'.kind = blk.kind ∧
      blk'.baseAddr = blk.baseAddr ∧
      (∀ i, blk'.bytes i = if start ≤ i ∧ i < start + len then .byte 0 else blk.bytes i) ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x)

theorem zeroedSlice_trans {m0 m1 m2 : Mem} {b : BlockId} {s k1 k2 : Nat}
    (h1 : ZeroedSlice m0 m1 b s k1) (h2 : ZeroedSlice m1 m2 b (s + k1) k2) :
    ZeroedSlice m0 m2 b s (k1 + k2) := by
  by_cases hk1 : k1 = 0
  · subst hk1
    simp only [ZeroedSlice, ↓reduceIte] at h1
    subst h1
    simpa [Nat.zero_add] using h2
  · by_cases hk2 : k2 = 0
    · subst hk2
      simp only [ZeroedSlice, ↓reduceIte] at h2
      subst h2
      simpa [Nat.add_zero] using h1
    · have hk12 : k1 + k2 ≠ 0 := by omega
      simp only [ZeroedSlice, hk1, hk2, hk12, ↓reduceIte] at h1 h2 ⊢
      rcases h1 with ⟨hnb1, blk0, blk1, hb0, hb1, hs1, ha1, hp1, hknd1, hba1, hby1, hoth1⟩
      rcases h2 with ⟨hnb2, blk1', blk2, hb1', hb2, hs2, ha2, hp2, hknd2, hba2, hby2, hoth2⟩
      rw [hb1] at hb1'
      cases hb1'
      refine ⟨hnb2.trans hnb1, blk0, blk2, hb0, hb2, hs2.trans hs1, ha2.trans ha1, hp2.trans hp1,
        hknd2.trans hknd1, hba2.trans hba1, ?_, ?_⟩
      · intro i
        rw [hby2 i, hby1 i]
        by_cases hA : s ≤ i ∧ i < s + k1
        · have hB : ¬ (s + k1 ≤ i ∧ i < s + k1 + k2) := by omega
          have hC : s ≤ i ∧ i < s + (k1 + k2) := by omega
          simp [hA, hB, hC]
        · by_cases hB : s + k1 ≤ i ∧ i < s + k1 + k2
          · have hC : s ≤ i ∧ i < s + (k1 + k2) := by omega
            simp [hB, hC]
          · have hC : ¬ (s ≤ i ∧ i < s + (k1 + k2)) := by omega
            simp [hA, hB, hC]
      · intro x hxb
        rw [hoth2 x hxb, hoth1 x hxb]

theorem mem_eq_of_zeroedSlice {m m1 m2 : Mem} {b : BlockId} {s k : Nat}
    (h1 : ZeroedSlice m m1 b s k) (h2 : ZeroedSlice m m2 b s k) : m1 = m2 := by
  by_cases hk0 : k = 0
  · simp only [ZeroedSlice, hk0, ↓reduceIte] at h1 h2
    rw [h1, h2]
  · simp only [ZeroedSlice, hk0, ↓reduceIte] at h1 h2
    rcases h1 with ⟨hnb1, blk0, blk1, hb0, hb1, hs1, ha1, hp1, hknd1, hba1, hby1, hoth1⟩
    rcases h2 with ⟨hnb2, blk0', blk2, hb0', hb2, hs2, ha2, hp2, hknd2, hba2, hby2, hoth2⟩
    rw [hb0] at hb0'
    cases hb0'
    have hblk : blk1 = blk2 := by
      cases blk1 with | mk sz1 al1 pm1 kd1 ba1 by1 sl1 ap1 baa1 =>
      cases blk2 with | mk sz2 al2 pm2 kd2 ba2 by2 sl2 ap2 baa2 =>
      simp only at hs1 hs2 ha1 ha2 hp1 hp2 hknd1 hknd2 hba1 hba2 hby1 hby2
      have hby : by1 = by2 := funext fun i => (hby1 i).trans (hby2 i).symm
      subst hby
      cases hs1.trans hs2.symm
      cases ha1.trans ha2.symm
      cases hp1.trans hp2.symm
      cases hknd1.trans hknd2.symm
      cases hba1.trans hba2.symm
      rfl
    cases m1 with | mk bks1 nb1 f1 =>
    cases m2 with | mk bks2 nb2 f2 =>
    simp only at hnb1 hnb2 hb1 hb2 hoth1 hoth2
    have hblks : bks1 = bks2 := by
      funext x
      by_cases hx : x = b
      · subst hx; rw [hb1, hb2, hblk]
      · rw [hoth1 x hx, hoth2 x hx]
    cases hblks
    cases hnb1.trans hnb2.symm
    rfl

theorem zeroedSlice_write_one {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hoff0 : 0 ≤ off.toInt) (hoff1 : off.toInt.toNat + 1 ≤ blk.size) :
    ∃ m', m.writeBytes b off [.byte 0] = some m' ∧
      ZeroedSlice m m' b off.toInt.toNat 1 ∧
      (∀ blk', m'.blocks b = some blk' →
        blk'.size = blk.size ∧ blk'.perm = blk.perm ∧ blk'.baseAddr = blk.baseAddr) := by
  have hin : Mem.inBounds blk off ([MemByte.byte 0] : List MemByte).length = true :=
    inBounds_iff.mpr ⟨hoff0, by simpa using hoff1⟩
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hrw hin
  have hbeq := writeBytes_blocks_eq hb hwr
  have hnb := writeBytes_nextBlock hwr
  refine ⟨m', hwr, ?_, ?_⟩
  · simp only [ZeroedSlice, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨hnb, blk, _, hb, hbeq, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro i
      dsimp only
      simp only [List.length_singleton]
      by_cases hi : off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + 1
      · have hieq : i - off.toInt.toNat = 0 := by omega
        simp only [hi, hieq, List.getElem?_cons_zero, Option.getD_some]
      · simp only [hi, ↓reduceIte]
    · intro x hxb
      exact writeBytes_blocks_ne hwr hxb
  · intro blk' hblk'
    rw [hbeq, Option.some.injEq] at hblk'
    subst hblk'
    exact ⟨rfl, rfl, rfl⟩

theorem zeroedSlice_write_eight {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hoff0 : 0 ≤ off.toInt) (hoff8 : off.toInt.toNat + 8 ≤ blk.size) :
    ∃ m', m.writeBytes b off (Mem.encodeInt .u64 0) = some m' ∧
      ZeroedSlice m m' b off.toInt.toNat 8 ∧
      (∀ blk', m'.blocks b = some blk' →
        blk'.size = blk.size ∧ blk'.perm = blk.perm ∧ blk'.baseAddr = blk.baseAddr) := by
  have henc : Mem.encodeInt .u64 0 = List.replicate 8 (.byte 0) := by decide
  rw [henc]
  have hin : Mem.inBounds blk off (List.replicate 8 (MemByte.byte 0)).length = true :=
    inBounds_iff.mpr ⟨hoff0, by simpa using hoff8⟩
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hrw hin
  have hbeq := writeBytes_blocks_eq hb hwr
  have hnb := writeBytes_nextBlock hwr
  refine ⟨m', hwr, ?_, ?_⟩
  · simp only [ZeroedSlice, show (8 : Nat) ≠ 0 by decide, ↓reduceIte]
    refine ⟨hnb, blk, _, hb, hbeq, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro i
      dsimp only
      simp only [List.length_replicate]
      by_cases hi : off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + 8
      · have hlt : i - off.toInt.toNat < 8 := by omega
        simp only [hi, ↓reduceIte, List.getElem?_replicate, hlt, Option.getD_some]
      · simp only [hi, ↓reduceIte]
    · intro x hxb
      exact writeBytes_blocks_ne hwr hxb
  · intro blk' hblk'
    rw [hbeq, Option.some.injEq] at hblk'
    subst hblk'
    exact ⟨rfl, rfl, rfl⟩

/-! ## 4. BitVec & Int64 Arithmetic Helpers -/

private theorem int64_ofInt_toInt_bound {x : Int} (h0 : 0 ≤ x) (hlt : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x :=
  int64_ofInt_toInt (by omega) hlt

private theorem bv64_nat_lt_2p63 {k : Nat} (hk : k < 2 ^ 63) :
    (BitVec.ofNat 64 k).toNat = k := by
  have hk64 : k < 2 ^ 64 := by omega
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]

private theorem bv64_sub_one {k : Nat} (hk : 1 ≤ k) (hlt : k < 2 ^ 63) :
    BitVec.ofNat 64 k - BitVec.ofInt 64 1 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 64 1).toNat = 1 := by decide
  rw [BitVec.toNat_sub, bv64_nat_lt_2p63 hlt, bv64_nat_lt_2p63 (by omega), h1]
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  omega

private theorem bv64_add_neg_one {k : Nat} (hk : 1 ≤ k) (hlt : k < 2 ^ 63) :
    BitVec.ofNat 64 k + BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_add, bv64_nat_lt_2p63 hlt, bv64_nat_lt_2p63 (by omega), hm1]
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  omega

private theorem bv64_add_neg_eight {k : Nat} (hk : 8 ≤ k) (hlt : k < 2 ^ 63) :
    BitVec.ofNat 64 k + BitVec.ofInt 64 (-8) = BitVec.ofNat 64 (k - 8) := by
  apply BitVec.eq_of_toNat_eq
  have hm8 : (BitVec.ofInt 64 (-8)).toNat = 2 ^ 64 - 8 := by decide
  rw [BitVec.toNat_add, bv64_nat_lt_2p63 hlt, bv64_nat_lt_2p63 (by omega), hm8]
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  omega

private theorem bv64_and_neg_eight_eq_zero_iff {k : Nat} (hlt : k < 2 ^ 63) :
    (BitVec.ofNat 64 k &&& BitVec.ofInt 64 (-8) == 0#64) = decide (k < 8) := by
  have hm8 : BitVec.ofInt 64 (-8) = BitVec.ofNat 64 (2 ^ 64 - 8) := by decide
  rw [hm8]
  by_cases h : k < 8
  · simp only [h, decide_true, beq_iff_eq]
    match k with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide
    | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have h0 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_and, bv64_nat_lt_2p63 hlt] at h0
    have hm : (BitVec.ofNat 64 (2 ^ 64 - 8)).toNat = 2 ^ 64 - 8 := by decide
    rw [hm] at h0
    have hto : (0#64 : BitVec 64).toNat = 0 := by decide
    rw [hto] at h0
    have h3 : (k &&& (2 ^ 64 - 8)) >>> 3 = 0 := by rw [h0]; decide
    rw [Nat.shiftRight_and_distrib] at h3
    have hsh : (2 ^ 64 - 8) >>> 3 = 2 ^ 61 - 1 := by decide
    rw [hsh] at h3
    have hklt : k >>> 3 < 2 ^ 61 := by
      have : k >>> 3 = k / 8 := Nat.shiftRight_eq_div_pow k 3
      omega
    have hand : (k >>> 3) &&& (2 ^ 61 - 1) = k >>> 3 := by
      exact (Nat.and_two_pow_sub_one_eq_mod (k >>> 3) 61).trans (Nat.mod_eq_of_lt hklt)
    rw [hand] at h3
    have hd : k >>> 3 = k / 8 := Nat.shiftRight_eq_div_pow k 3
    omega

/-! ## 5. Inductive Proofs for `.Little`, `.Lot`, and `.Laligned` -/

theorem little_loop_spec (ir regs : RegFile) (fl : Flags) (m : Mem) (b : BlockId)
    (off : Int64) (k : Nat) (blk : Block)
    (hkpos : 0 < k) (hinv : regsInv ir regs b off k)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hoff0 : 0 ≤ off.toInt) (hkbd : off.toInt.toNat + k ≤ blk.size) :
    ∃ m', AsmStar (.running opensslCleanseFn 6 regs fl m ir) (.returned (.int 0) m') ∧
      ZeroedSlice m m' b off.toInt.toNat k := by
  induction k generalizing regs fl m off blk with
  | zero => exact absurd hkpos (Nat.lt_irrefl 0)
  | succ k' ih =>
    have hblk_lt := blk.sizeLt
    rw [ptrDiffLimit_val] at hblk_lt
    have hk_lt : k' + 1 < 2 ^ 63 := by omega
    obtain ⟨m1, hwr, hzs1, hblk1⟩ := zeroedSlice_write_one hb hrw hoff0 (by omega)
    have ⟨blk1, hmb1⟩ : ∃ blk1, m1.blocks b = some blk1 := by
      rcases hzs1 with ⟨_, _, blk1, _, hb1, _⟩
      exact ⟨blk1, hb1⟩
    obtain ⟨hs1, hrw1, _⟩ := hblk1 blk1 hmb1
    have hstep6 := stepDet_movStore8_zero instr_6 hinv.1 hinv.2.1 hoff0 hwr (fl := fl) (ir := ir)
    have hstep7 := stepDet_subImm64 instr_7 hinv.2.2.1 (fl := fl) (m := m1) (ir := ir)
    have h1i : (1 : Int64).toInt = 1 := rfl
    rw [h1i, bv64_sub_one (by omega) hk_lt, Nat.add_sub_cancel] at hstep7
    let regs7 := regs.set .rsi (.int (BitVec.ofNat 64 k'))
    let fl7 := subFlags (BitVec.ofNat 64 (k' + 1)) 1
    have hoff1 : (Int64.ofInt (off.toInt + 1)).toInt = off.toInt + 1 :=
      int64_ofInt_toInt_bound (by omega) (by omega)
    have hrdi7 : regs7 .rdi = .ptr b off := by simp [regs7, RegFile.set_ne, hinv.2.1]
    have hstep8 := stepDet_lea_ptr instr_8 hrdi7 hmb1 (by rw [h1i]; omega) (by rw [h1i]; omega) (fl := fl7) (ir := ir)
    rw [h1i] at hstep8
    let regs8 := regs7.set .rdi (.ptr b (Int64.ofInt (off.toInt + 1)))
    have hinv' : regsInv ir regs8 b (Int64.ofInt (off.toInt + 1)) k' :=
      regsInv_set_rdi (regsInv_set_rsi hinv)
    by_cases hk0 : k' = 0
    · subst hk0
      have hzf : fl7.zf = true := by simp [fl7, subFlags]
      have hstep9 := stepDet_jnz_false instr_9 hzf (regs := regs8) (m := m1) (ir := ir)
      have hstep10 := stepDet_ret instr_10 (calleeSavedOk_of_regsInv hinv') (fl := fl7) (m := m1)
      rw [hinv'.1] at hstep10
      refine ⟨m1, ?_, hzs1⟩
      exact asm_step_reach hstep6 <| asm_step_reach hstep7 <| asm_step_reach hstep8 <|
        asm_step_reach hstep9 <| asmStar_of_running_det hstep10
    · have hkpos' : 0 < k' := Nat.pos_of_ne_zero hk0
      have hzf : fl7.zf = false := by
        have hne : BitVec.ofNat 64 k' ≠ 0#64 := by
          intro heq
          have h0 := congrArg BitVec.toNat heq
          rw [bv64_nat_lt_2p63 (by omega)] at h0
          have : (0#64 : BitVec 64).toNat = 0 := by decide
          omega
        have h1bv : (1 : BitVec 64) = BitVec.ofInt 64 1 := rfl
        simp only [fl7, subFlags, h1bv, bv64_sub_one (by omega) hk_lt, Nat.add_sub_cancel]
        exact beq_false_of_ne hne
      have hstep9 := stepDet_jnz_true instr_9 hzf lbl_Little (regs := regs8) (m := m1) (ir := ir)
      have hoff_nat : (Int64.ofInt (off.toInt + 1)).toInt.toNat = off.toInt.toNat + 1 := by
        rw [hoff1]; omega
      obtain ⟨mf, hstar, hzs_rest⟩ :=
        ih regs8 fl7 m1 (Int64.ofInt (off.toInt + 1)) blk1 hkpos' hinv' hmb1
          (hrw1.trans hrw) (by rw [hoff1]; omega) (by rw [hoff_nat, hs1]; omega)
      rw [hoff_nat] at hzs_rest
      refine ⟨mf, ?_, Nat.add_comm 1 k' ▸ zeroedSlice_trans hzs1 hzs_rest⟩
      exact asm_step_reach hstep6 <| asm_step_reach hstep7 <| asm_step_reach hstep8 <|
        asm_step_reach hstep9 hstar

theorem aligned_loop_spec (ir regs : RegFile) (fl : Flags) (m : Mem) (b : BlockId)
    (off : Int64) (k : Nat) (blk : Block)
    (hk8 : 8 ≤ k) (hinv : regsInv ir regs b off k)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hoff0 : 0 ≤ off.toInt) (hkbd : off.toInt.toNat + k ≤ blk.size) :
    ∃ m', AsmStar (.running opensslCleanseFn 17 regs fl m ir) (.returned (.int 0) m') ∧
      ZeroedSlice m m' b off.toInt.toNat k := by
  have hgen : ∀ bound : Nat, ∀ k regs fl m off (blk : Block),
      k ≤ bound → 8 ≤ k → regsInv ir regs b off k →
      m.blocks b = some blk → blk.perm = .rw →
      0 ≤ off.toInt → off.toInt.toNat + k ≤ blk.size →
      ∃ m', AsmStar (.running opensslCleanseFn 17 regs fl m ir) (.returned (.int 0) m') ∧
        ZeroedSlice m m' b off.toInt.toNat k := by
    intro bound
    induction bound with
    | zero => intro k _ _ _ _ _ hk _ _; omega
    | succ bd ih =>
      intro k regs fl m off blk hkle hk8 hinv hb hrw hoff0 hkbd
      have hblk_lt := blk.sizeLt
      rw [ptrDiffLimit_val] at hblk_lt
      have hk_lt : k < 2 ^ 63 := by omega
      obtain ⟨m1, hwr, hzs1, hblk1⟩ := zeroedSlice_write_eight hb hrw hoff0 (by omega)
      have ⟨blk1, hmb1⟩ : ∃ blk1, m1.blocks b = some blk1 := by
        rcases hzs1 with ⟨_, _, blk1, _, hb1, _⟩
        exact ⟨blk1, hb1⟩
      obtain ⟨hs1, hrw1, _⟩ := hblk1 blk1 hmb1
      have hstep17 := stepDet_movStore64_zero instr_17 hinv.1 hinv.2.1 hoff0 hwr (fl := fl) (ir := ir)
      have hstep18 := stepDet_lea_int instr_18 hinv.2.2.1 (fl := fl) (m := m1) (ir := ir)
      have hm8i : (-8 : Int64).toInt = -8 := by decide
      rw [hm8i, bv64_add_neg_eight hk8 hk_lt] at hstep18
      let regs18 := regs.set .rsi (.int (BitVec.ofNat 64 (k - 8)))
      have hrsi18 : regs18 .rsi = .int (BitVec.ofNat 64 (k - 8)) := by simp [regs18]
      have hstep19 := stepDet_testImm64_int instr_19 hrsi18 (fl := fl) (m := m1) (ir := ir)
      rw [hm8i] at hstep19
      let fl19 := logicFlags (BitVec.ofNat 64 (k - 8) &&& BitVec.ofInt 64 (-8))
      have hoff8 : (Int64.ofInt (off.toInt + 8)).toInt = off.toInt + 8 :=
        int64_ofInt_toInt_bound (by omega) (by omega)
      have hrdi18 : regs18 .rdi = .ptr b off := by simp [regs18, RegFile.set_ne, hinv.2.1]
      have h8i : (8 : Int64).toInt = 8 := rfl
      have hstep20 := stepDet_lea_ptr instr_20 hrdi18 hmb1 (by rw [h8i]; omega) (by rw [h8i]; omega) (fl := fl19) (ir := ir)
      rw [h8i] at hstep20
      let regs20 := regs18.set .rdi (.ptr b (Int64.ofInt (off.toInt + 8)))
      have hinv20 : regsInv ir regs20 b (Int64.ofInt (off.toInt + 8)) (k - 8) :=
        regsInv_set_rdi (regsInv_set_rsi hinv)
      have hoff_nat : (Int64.ofInt (off.toInt + 8)).toInt.toNat = off.toInt.toNat + 8 := by
        rw [hoff8]; omega
      by_cases hrem : k - 8 < 8
      · have hzf : fl19.zf = true := by
          simp only [fl19, logicFlags]
          exact (bv64_and_neg_eight_eq_zero_iff (by omega)).trans (by simp [hrem])
        have hstep21 := stepDet_jnz_false instr_21 hzf (regs := regs20) (m := m1) (ir := ir)
        have hstep22 := stepDet_cmpImm64 instr_22 hinv20.2.2.1 (fl := fl19) (m := m1) (ir := ir)
        have h0i : (0 : Int64).toInt = 0 := rfl
        rw [h0i] at hstep22
        let fl22 := subFlags (BitVec.ofNat 64 (k - 8)) (BitVec.ofInt 64 0)
        by_cases hkrem0 : k - 8 = 0
        · have hzf22 : fl22.zf = true := by simp [fl22, subFlags, hkrem0]
          have hstep23 : stepDet (.running opensslCleanseFn 23 regs20 fl22 m1 ir) =
              .running opensslCleanseFn 24 regs20 fl22 m1 ir := by
            simp [stepDet, instr_23, hzf22]
          have hstep24 := stepDet_ret instr_24 (calleeSavedOk_of_regsInv hinv20) (fl := fl22) (m := m1)
          rw [hinv20.1] at hstep24
          have hk8eq : k = 8 := by omega
          subst hk8eq
          refine ⟨m1, ?_, hzs1⟩
          exact asm_step_reach hstep17 <| asm_step_reach hstep18 <| asm_step_reach hstep19 <|
            asm_step_reach hstep20 <| asm_step_reach hstep21 <| asm_step_reach hstep22 <|
            asm_step_reach hstep23 <| asmStar_of_running_det hstep24
        · have hzf22 : fl22.zf = false := by
            have hne : BitVec.ofNat 64 (k - 8) ≠ 0#64 := by
              intro heq
              have hn := congrArg BitVec.toNat heq
              rw [bv64_nat_lt_2p63 (by omega)] at hn
              have : (0#64 : BitVec 64).toNat = 0 := by decide
              omega
            have h0 : BitVec.ofInt 64 0 = 0#64 := by decide
            simp only [fl22, subFlags, h0, BitVec.sub_zero]
            exact beq_false_of_ne hne
          have hstep23 := stepDet_jne_true instr_23 hzf22 lbl_Little (regs := regs20) (m := m1) (ir := ir)
          obtain ⟨mf, hstar, hzs_rest⟩ :=
            little_loop_spec ir regs20 fl22 m1 b (Int64.ofInt (off.toInt + 8)) (k - 8) blk1
              (by omega) hinv20 hmb1 (hrw1.trans hrw) (by rw [hoff8]; omega)
              (by rw [hoff_nat, hs1]; omega)
          rw [hoff_nat] at hzs_rest
          have hkadd : 8 + (k - 8) = k := by omega
          refine ⟨mf, ?_, hkadd ▸ zeroedSlice_trans hzs1 hzs_rest⟩
          exact asm_step_reach hstep17 <| asm_step_reach hstep18 <| asm_step_reach hstep19 <|
            asm_step_reach hstep20 <| asm_step_reach hstep21 <| asm_step_reach hstep22 <|
            asm_step_reach hstep23 hstar
      · have hzf : fl19.zf = false := by
          simp only [fl19, logicFlags]
          exact (bv64_and_neg_eight_eq_zero_iff (by omega)).trans (by simp [hrem])
        have hstep21 := stepDet_jnz_true instr_21 hzf lbl_Laligned (regs := regs20) (m := m1) (ir := ir)
        obtain ⟨mf, hstar, hzs_rest⟩ :=
          ih (k - 8) regs20 fl19 m1 (Int64.ofInt (off.toInt + 8)) blk1
            (by omega) (by omega) hinv20 hmb1 (hrw1.trans hrw) (by rw [hoff8]; omega)
            (by rw [hoff_nat, hs1]; omega)
        rw [hoff_nat] at hzs_rest
        have hkadd : 8 + (k - 8) = k := by omega
        refine ⟨mf, ?_, hkadd ▸ zeroedSlice_trans hzs1 hzs_rest⟩
        exact asm_step_reach hstep17 <| asm_step_reach hstep18 <| asm_step_reach hstep19 <|
          asm_step_reach hstep20 <| asm_step_reach hstep21 hstar
  exact hgen k k regs fl m off blk (Nat.le_refl k) hk8 hinv hb hrw hoff0 hkbd

private def alignDist (addr : UInt64) : Nat :=
  (8 - addr.toNat % 8) % 8

private theorem alignDist_lt (addr : UInt64) : alignDist addr < 8 := by
  unfold alignDist
  omega

private theorem alignDist_zero_iff (addr : UInt64) :
    alignDist addr = 0 ↔ (BitVec.ofNat 64 addr.toNat &&& BitVec.ofInt 64 7 == 0#64) = true := by
  have h7 : BitVec.ofInt 64 7 = 7#64 := by decide
  rw [h7]
  unfold alignDist
  have hmod : (BitVec.ofNat 64 addr.toNat &&& 7#64).toNat = addr.toNat % 8 := by
    rw [BitVec.toNat_and]
    have ha : (BitVec.ofNat 64 addr.toNat).toNat = addr.toNat :=
      uint64_ofNat_toNat addr.toBitVec.isLt
    have h7n : (7#64 : BitVec 64).toNat = 7 := by decide
    rw [ha, h7n, show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h
    have h0 : addr.toNat % 8 = 0 := by omega
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hmod, h0]
    rfl
  · intro h
    rw [beq_iff_eq] at h
    have h0 := congrArg BitVec.toNat h
    rw [hmod] at h0
    have hz : (0#64 : BitVec 64).toNat = 0 := by decide
    rw [hz] at h0
    omega

theorem lot_loop_spec (ir regs : RegFile) (fl : Flags) (m : Mem) (b : BlockId)
    (off : Int64) (k : Nat) (blk : Block)
    (hkbig : 15 ≤ k) (hinv : regsInv ir regs b off k)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hoff0 : 0 ≤ off.toInt) (hkbd : off.toInt.toNat + k ≤ blk.size) :
    ∃ m', AsmStar (.running opensslCleanseFn 11 regs fl m ir) (.returned (.int 0) m') ∧
      ZeroedSlice m m' b off.toInt.toNat k := by
  let addr := blk.baseAddr + UInt64.ofNat off.toInt.toNat
  have hgen : ∀ d : Nat, d < 8 →
      ∀ regs fl m (off : Int64) k (blk : Block),
        alignDist (blk.baseAddr + UInt64.ofNat off.toInt.toNat) = d →
        d + 8 ≤ k →
        regsInv ir regs b off k →
        m.blocks b = some blk →
        blk.perm = .rw →
        0 ≤ off.toInt →
        off.toInt.toNat + k ≤ blk.size →
        ∃ m', AsmStar (.running opensslCleanseFn 11 regs fl m ir) (.returned (.int 0) m') ∧
          ZeroedSlice m m' b off.toInt.toNat k := by
    intro d
    induction d with
    | zero =>
      intro _ regs fl m off k blk hdist hkge hinv hb hrw hoff0 hkbd
      have haddr : m.addrOf b off = some (blk.baseAddr + UInt64.ofNat off.toInt.toNat) := by
        have hle : off.toInt ≤ (blk.size : Int) := by omega
        simp [Mem.addrOf, hb, hoff0, hle]
      have hstep11 := stepDet_testImm64_ptr instr_11 hinv.2.1 haddr (fl := fl) (ir := ir)
      have h7i : (7 : Int64).toInt = 7 := rfl
      rw [h7i] at hstep11
      let fl11 := logicFlags (BitVec.ofNat 64 (blk.baseAddr + UInt64.ofNat off.toInt.toNat).toNat &&& BitVec.ofInt 64 7)
      have hzf : fl11.zf = true := by
        simp only [fl11, logicFlags]
        exact (alignDist_zero_iff _).mp hdist
      have hstep12 := stepDet_jz_true instr_12 hzf lbl_Laligned (regs := regs) (m := m) (ir := ir)
      obtain ⟨mf, hstar, hzs⟩ := aligned_loop_spec ir regs fl11 m b off k blk
        (by omega) hinv hb hrw hoff0 hkbd
      exact ⟨mf, asm_step_reach hstep11 <| asm_step_reach hstep12 hstar, hzs⟩
    | succ d' ih =>
      intro hd regs fl m off k blk hdist hkge hinv hb hrw hoff0 hkbd
      have hblk_lt := blk.sizeLt
      rw [ptrDiffLimit_val] at hblk_lt
      have hk_lt : k < 2 ^ 63 := by omega
      have haddr : m.addrOf b off = some (blk.baseAddr + UInt64.ofNat off.toInt.toNat) := by
        have hle : off.toInt ≤ (blk.size : Int) := by omega
        simp [Mem.addrOf, hb, hoff0, hle]
      have hstep11 := stepDet_testImm64_ptr instr_11 hinv.2.1 haddr (fl := fl) (ir := ir)
      have h7i : (7 : Int64).toInt = 7 := rfl
      rw [h7i] at hstep11
      let fl11 := logicFlags (BitVec.ofNat 64 (blk.baseAddr + UInt64.ofNat off.toInt.toNat).toNat &&& BitVec.ofInt 64 7)
      have hzf : fl11.zf = false := by
        simp only [fl11, logicFlags]
        cases hbeq : (BitVec.ofNat 64 (blk.baseAddr + UInt64.ofNat off.toInt.toNat).toNat &&& BitVec.ofInt 64 7 == 0#64)
        · rfl
        · exfalso
          have := (alignDist_zero_iff _).mpr hbeq
          omega
      have hstep12 := stepDet_jz_false instr_12 hzf (regs := regs) (m := m) (ir := ir)
      obtain ⟨m1, hwr, hzs1, hblk1⟩ := zeroedSlice_write_one hb hrw hoff0 (by omega)
      have ⟨blk1, hmb1⟩ : ∃ blk1, m1.blocks b = some blk1 := by
        rcases hzs1 with ⟨_, _, blk1, _, hb1, _⟩
        exact ⟨blk1, hb1⟩
      obtain ⟨hs1, hrw1, hba1⟩ := hblk1 blk1 hmb1
      have hstep13 := stepDet_movStore8_zero instr_13 hinv.1 hinv.2.1 hoff0 hwr (fl := fl11) (ir := ir)
      have hstep14 := stepDet_lea_int instr_14 hinv.2.2.1 (fl := fl11) (m := m1) (ir := ir)
      have hm1i : (-1 : Int64).toInt = -1 := by decide
      rw [hm1i, bv64_add_neg_one (by omega) hk_lt] at hstep14
      let regs14 := regs.set .rsi (.int (BitVec.ofNat 64 (k - 1)))
      have hoff1 : (Int64.ofInt (off.toInt + 1)).toInt = off.toInt + 1 :=
        int64_ofInt_toInt_bound (by omega) (by omega)
      have hrdi14 : regs14 .rdi = .ptr b off := by simp [regs14, RegFile.set_ne, hinv.2.1]
      have h1i : (1 : Int64).toInt = 1 := rfl
      have hstep15 := stepDet_lea_ptr instr_15 hrdi14 hmb1 (by rw [h1i]; omega) (by rw [h1i]; omega) (fl := fl11) (ir := ir)
      rw [h1i] at hstep15
      let regs15 := regs14.set .rdi (.ptr b (Int64.ofInt (off.toInt + 1)))
      have hstep16 := stepDet_jmp instr_16 lbl_Lot (regs := regs15) (fl := fl11) (m := m1) (ir := ir)
      have hinv15 : regsInv ir regs15 b (Int64.ofInt (off.toInt + 1)) (k - 1) :=
        regsInv_set_rdi (regsInv_set_rsi hinv)
      have hoff_nat : (Int64.ofInt (off.toInt + 1)).toInt.toNat = off.toInt.toNat + 1 := by
        rw [hoff1]; omega
      have hdist' : alignDist (blk1.baseAddr + UInt64.ofNat (Int64.ofInt (off.toInt + 1)).toInt.toNat) = d' := by
        rw [hoff_nat, hba1]
        unfold alignDist at hdist ⊢
        have hu1 : UInt64.ofNat (off.toInt.toNat + 1) = UInt64.ofNat off.toInt.toNat + 1 := by
          apply UInt64.eq_of_toBitVec_eq
          simp [UInt64.toBitVec_add]
        rw [hu1, ← UInt64.add_assoc]
        have hmod1 : ((blk.baseAddr + UInt64.ofNat off.toInt.toNat) + 1).toNat % 8 =
            ((blk.baseAddr + UInt64.ofNat off.toInt.toNat).toNat + 1) % 8 := by
          simp [UInt64.toNat_add]
          omega
        rw [hmod1]
        omega
      obtain ⟨mf, hstar, hzs_rest⟩ :=
        ih (by omega) regs15 fl11 m1 (Int64.ofInt (off.toInt + 1)) (k - 1) blk1
          hdist' (by omega) hinv15 hmb1 (hrw1.trans hrw) (by rw [hoff1]; omega)
          (by rw [hoff_nat, hs1]; omega)
      rw [hoff_nat] at hzs_rest
      have hkadd : 1 + (k - 1) = k := by omega
      refine ⟨mf, ?_, hkadd ▸ zeroedSlice_trans hzs1 hzs_rest⟩
      exact asm_step_reach hstep11 <| asm_step_reach hstep12 <| asm_step_reach hstep13 <|
        asm_step_reach hstep14 <| asm_step_reach hstep15 <| asm_step_reach hstep16 hstar
  exact hgen (alignDist addr) (alignDist_lt addr) regs fl m off k blk rfl
    (by have := alignDist_lt addr; omega) hinv hb hrw hoff0 hkbd

/-! ## 6. Top-Level `OPENSSL_cleanse` Safety, Termination & `AsmContractSafe` -/

private theorem zeroedSlice_to_post {m m' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hlen : len > 0) (hzs : ZeroedSlice m m' b off.toInt.toNat len) :
    ZeroedRange m m' (.ptr b off) len ∧
    FramePreserved m m' (fun x => len > 0 ∧ PtrBlock (.ptr b off) = some x) ∧
    NoHeapLeak m m' EmptySet := by
  have hne : len ≠ 0 := by omega
  simp only [ZeroedSlice, hne, ↓reduceIte] at hzs
  rcases hzs with ⟨_, blk, blk', hb, hb', hs, ha, hp, hk, hba, hby, hoth⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [ZeroedRange, hne, ↓reduceIte]
    refine ⟨b, off, blk, blk', rfl, hb, hb', hs, ha, hp, hk, hba, ?_, ?_, hoth⟩
    · intro i hi
      have h1 := hby (off.toInt.toNat + i)
      rw [h1]
      split
      · rfl
      · omega
    · intro i hi
      have h1 := hby i
      rw [h1]
      split
      · next h => exfalso; exact hi h
      · rfl
  · refine ⟨?_, ?_⟩
    · intro x _ hnot
      have hxb : x ≠ b := fun heq => hnot ⟨hlen, by simp [PtrBlock, heq]⟩
      exact hoth x hxb
    · intro x blkx hxnone hxsome hnot
      have hxb : x ≠ b := fun heq => hnot ⟨hlen, by simp [PtrBlock, heq]⟩
      rw [hoth x hxb, hxnone] at hxsome
      cases hxsome
  · intro x blkx hxsome _
    by_cases hxb : x = b
    · subst hxb; left; simp [hb]
    · left; rw [hoth x hxb] at hxsome; simp [hxsome]

private theorem cValToAsmVal_u64 (len : BitVec 64) :
    cValToAsmVal (.int .u64 len) = some (.int len) := by
  simp only [cValToAsmVal, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, Option.some.injEq, AsmVal.int.injEq]
  exact BitVec.eq_of_toNat_eq (by
    change len.toNat % 2 ^ 64 = len.toNat
    exact Nat.mod_eq_of_lt len.isLt)

theorem openssl_cleanse_run (m : Mem) (ptr : Val) (len : BitVec 64)
    (hpre : len.toNat = 0 ∨ Writable m ptr len.toNat)
    (asmArgs : List AsmVal) (hasm : [ptr, .int .u64 len].mapM cValToAsmVal = some asmArgs) :
    ∃ m',
      ZeroedRange m m' ptr len.toNat ∧
      FramePreserved m m' (fun b => len.toNat > 0 ∧ PtrBlock ptr = some b) ∧
      NoHeapLeak m m' EmptySet ∧
      ∀ ir, initRegFileValid asmArgs ir →
        ∃ s0, asmCallInit opensslCleanseFn [ptr, .int .u64 len] m ir = some s0 ∧
          AsmTerminatesSafely s0 ∧
          AsmStar s0 (.returned (.int 0) m') := by
  obtain ⟨a0, a1, h0, ha1_raw, hasmEq⟩ := mapM_two_some cValToAsmVal ptr (.int .u64 len) asmArgs hasm
  have ha1 := cValToAsmVal_u64 len
  rw [ha1, Option.some.injEq] at ha1_raw
  subst ha1_raw
  subst hasmEq
  by_cases hlen0 : len.toNat = 0
  · have hlenBV : len = 0#64 := BitVec.eq_of_toNat_eq hlen0
    subst hlenBV
    refine ⟨m, ?_, ?_, ?_, ?_⟩
    · simp [ZeroedRange]
    · exact ⟨fun _ _ _ => rfl, fun _ _ h1 h2 _ => by rw [h1] at h2; cases h2⟩
    · intro b blk hb _
      exact Or.inl (by simp [hb])
    · intro ir hir
      have hinit : asmCallInit opensslCleanseFn [ptr, .int .u64 0#64] m ir =
          some (.running opensslCleanseFn 0 (bindSysvArgs Reg64.sysvArgs [a0, .int 0#64] ir) {} m ir) := by
        simp [asmCallInit, Reg64.sysvArgs, h0, ha1]
      refine ⟨_, hinit, ?_⟩
      let regs0 := bindSysvArgs Reg64.sysvArgs [a0, .int 0#64] ir
      have hrsi0 : regs0 .rsi = .int 0#64 := by simp [regs0, bindSysvArgs, Reg64.sysvArgs]
      have hrsp0 : regs0 .rsp = ir .rsp := hir.2.2.1.trans hir.1.symm
      have hcs0 : ∀ r ∈ Reg64.calleeSaved, regs0 r = ir r := hir.2.2.2
      have hstep0 := stepDet_endbr64 instr_0 (regs := regs0) (fl := {}) (m := m) (ir := ir)
      have hstep1 := stepDet_xor64_self instr_1 (regs := regs0) (fl := {}) (m := m) (ir := ir)
      let regs1 := regs0.set .rax (.int 0)
      let fl1 := logicFlags 0
      have hrsi1 : regs1 .rsi = .int 0#64 := by simp [regs1, RegFile.set_ne, hrsi0]
      have hstep2 := stepDet_cmpImm64 instr_2 hrsi1 (fl := fl1) (m := m) (ir := ir)
      have h15i : (15 : Int64).toInt = 15 := rfl
      rw [h15i] at hstep2
      let fl2 := subFlags 0#64 (BitVec.ofInt 64 15)
      have hcf2 : fl2.cf = true := by simp [fl2, subFlags]
      have hstep3 := stepDet_jae_false instr_3 hcf2 (regs := regs1) (m := m) (ir := ir)
      have hstep4 := stepDet_cmpImm64 instr_4 hrsi1 (fl := fl2) (m := m) (ir := ir)
      have h0i : (0 : Int64).toInt = 0 := rfl
      rw [h0i] at hstep4
      let fl4 := subFlags 0#64 (BitVec.ofInt 64 0)
      have hzf4 : fl4.zf = true := by simp [fl4, subFlags]
      have hstep5 := stepDet_je_true instr_5 hzf4 lbl_Lret (regs := regs1) (m := m) (ir := ir)
      have hcs1 : ∀ r ∈ Reg64.calleeSaved, regs1 r = ir r := by
        intro r hr
        have hne : r ≠ .rax := by cases r <;> simp_all [Reg64.calleeSaved]
        simp [regs1, RegFile.set_ne _ _ hne, hcs0 r hr]
      have hrsp1 : regs1 .rsp = ir .rsp := by simp [regs1, RegFile.set_ne, hrsp0]
      have hcsok : calleeSavedOk regs1 ir = true := by
        simp only [calleeSavedOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        exact ⟨hrsp1, fun r hr => hcs1 r hr⟩
      have hstep10 := stepDet_ret instr_10 hcsok (fl := fl4) (m := m)
      have hrax1 : regs1 .rax = .int 0 := by simp [regs1]
      rw [hrax1] at hstep10
      have hstar : AsmStar (.running opensslCleanseFn 0 regs0 {} m ir) (.returned (.int 0) m) :=
        asm_step_reach hstep0 <| asm_step_reach hstep1 <| asm_step_reach hstep2 <|
        asm_step_reach hstep3 <| asm_step_reach hstep4 <| asm_step_reach hstep5 <|
        asmStar_of_running_det hstep10
      exact ⟨asmTerm_of_star_returned hstar, hstar⟩
  · have hkpos : 0 < len.toNat := Nat.pos_of_ne_zero hlen0
    have hw : Writable m ptr len.toNat := by
      rcases hpre with h0' | hw
      · exact absurd h0' hlen0
      · exact hw
    rcases hw with ⟨b, off, blk, rfl, hb, hrw, hin⟩
    have ha0eq : a0 = .ptr b off := by
      simp [cValToAsmVal] at h0
      exact h0.symm
    subst ha0eq
    obtain ⟨hoff0, hkbd⟩ := inBounds_iff.mp hin
    have hblk_lt := blk.sizeLt
    rw [ptrDiffLimit_val] at hblk_lt
    have hk_lt : len.toNat < 2 ^ 63 := by omega
    have hlenBV : BitVec.ofNat 64 len.toNat = len :=
      BitVec.eq_of_toNat_eq (bv64_nat_lt_2p63 hk_lt)
    have hrun_for_ir : ∀ ir, initRegFileValid [.ptr b off, .int len] ir →
        ∃ m', ZeroedSlice m m' b off.toInt.toNat len.toNat ∧
          ∃ s0, asmCallInit opensslCleanseFn [.ptr b off, .int .u64 len] m ir = some s0 ∧
            AsmStar s0 (.returned (.int 0) m') := by
      intro ir hir
      have hinit : asmCallInit opensslCleanseFn [.ptr b off, .int .u64 len] m ir =
          some (.running opensslCleanseFn 0 (bindSysvArgs Reg64.sysvArgs [.ptr b off, .int len] ir) {} m ir) := by
        simp [asmCallInit, Reg64.sysvArgs, h0, ha1]
      let regs0 := bindSysvArgs Reg64.sysvArgs [.ptr b off, .int len] ir
      have hrdi0 : regs0 .rdi = .ptr b off := by simp [regs0, bindSysvArgs, Reg64.sysvArgs]
      have hrsi0 : regs0 .rsi = .int (BitVec.ofNat 64 len.toNat) := by
        rw [hlenBV]; simp [regs0, bindSysvArgs, Reg64.sysvArgs]
      have hrsp0 : regs0 .rsp = ir .rsp := hir.2.2.1.trans hir.1.symm
      have hcs0 : ∀ r ∈ Reg64.calleeSaved, regs0 r = ir r := hir.2.2.2
      have hstep0 := stepDet_endbr64 instr_0 (regs := regs0) (fl := {}) (m := m) (ir := ir)
      have hstep1 := stepDet_xor64_self instr_1 (regs := regs0) (fl := {}) (m := m) (ir := ir)
      let regs1 := regs0.set .rax (.int 0)
      let fl1 := logicFlags 0
      have hinv1 : regsInv ir regs1 b off len.toNat :=
        regsInv_set_rax_zero hrdi0 hrsi0 hrsp0 hcs0
      have hrsi1 : regs1 .rsi = .int len := by rw [← hlenBV]; exact hinv1.2.2.1
      have hstep2 := stepDet_cmpImm64 instr_2 hrsi1 (fl := fl1) (m := m) (ir := ir)
      have h15i : (15 : Int64).toInt = 15 := rfl
      rw [h15i] at hstep2
      let fl2 := subFlags len (BitVec.ofInt 64 15)
      by_cases h15 : 15 ≤ len.toNat
      · have hcf2 : fl2.cf = false := by
          simp only [fl2, subFlags, decide_eq_false_iff_not, Nat.not_lt]
          have h15bv : (BitVec.ofInt 64 15).toNat = 15 := by decide
          rw [h15bv]
          exact h15
        have hstep3 := stepDet_jae_true instr_3 hcf2 lbl_Lot (regs := regs1) (m := m) (ir := ir)
        obtain ⟨m', hstar11, hzs⟩ :=
          lot_loop_spec ir regs1 fl2 m b off len.toNat blk h15 hinv1 hb hrw hoff0 hkbd
        exact ⟨m', hzs, _, hinit, asm_step_reach hstep0 <| asm_step_reach hstep1 <|
          asm_step_reach hstep2 <| asm_step_reach hstep3 hstar11⟩
      · have hcf2 : fl2.cf = true := by
          simp only [fl2, subFlags, decide_eq_true_eq]
          have h15bv : (BitVec.ofInt 64 15).toNat = 15 := by decide
          rw [h15bv]
          omega
        have hstep3 := stepDet_jae_false instr_3 hcf2 (regs := regs1) (m := m) (ir := ir)
        have hstep4 := stepDet_cmpImm64 instr_4 hrsi1 (fl := fl2) (m := m) (ir := ir)
        have h0i : (0 : Int64).toInt = 0 := rfl
        rw [h0i] at hstep4
        let fl4 := subFlags len (BitVec.ofInt 64 0)
        have hzf4 : fl4.zf = false := by
          have hne : len ≠ 0#64 := fun heq => hlen0 (by rw [heq]; rfl)
          simp [fl4, subFlags, hne]
        have hstep5 : stepDet (.running opensslCleanseFn 5 regs1 fl4 m ir) =
            .running opensslCleanseFn 6 regs1 fl4 m ir := by
          simp [stepDet, instr_5, hzf4]
        obtain ⟨m', hstar6, hzs⟩ :=
          little_loop_spec ir regs1 fl4 m b off len.toNat blk hkpos hinv1 hb hrw hoff0 hkbd
        exact ⟨m', hzs, _, hinit, asm_step_reach hstep0 <| asm_step_reach hstep1 <|
          asm_step_reach hstep2 <| asm_step_reach hstep3 <| asm_step_reach hstep4 <|
          asm_step_reach hstep5 hstar6⟩
    let ir0 : RegFile := fun r => if r == .rsp then .retSentinel else .int 0
    have hir0 : initRegFileValid [.ptr b off, .int len] ir0 := by
      refine ⟨rfl, ?_, rfl, ?_⟩
      · intro r hr
        have hne : r ≠ .rsp := by cases r <;> simp_all [Reg64.calleeSaved]
        exact ⟨0, by simp [ir0, hne]⟩
      · intro r hr
        have hne1 : r ≠ .rdi := by cases r <;> simp_all [Reg64.calleeSaved]
        have hne2 : r ≠ .rsi := by cases r <;> simp_all [Reg64.calleeSaved]
        simp [bindSysvArgs, Reg64.sysvArgs, RegFile.set_ne, hne1, hne2]
    obtain ⟨m', hzs0, _, _, _⟩ := hrun_for_ir ir0 hir0
    obtain ⟨hzr, hfr, hnl⟩ := zeroedSlice_to_post hkpos hzs0
    refine ⟨m', hzr, hfr, hnl, ?_⟩
    intro ir hir
    obtain ⟨mir, hzs_ir, s0, hinit, hstar⟩ := hrun_for_ir ir hir
    have hmeq : mir = m' := mem_eq_of_zeroedSlice hzs_ir hzs0
    subst hmeq
    exact ⟨s0, hinit, asmTerm_of_star_returned hstar, hstar⟩

/-- Top-level `AsmContractSafe` theorem for pinned OpenSSL `OPENSSL_cleanse`. -/
theorem openssl_cleanse_contract_safe (sigs : String → Option FnSig)
    (hsig : sigs "OPENSSL_cleanse" = some opensslCleanseSig) :
    AsmContractSafe opensslAsmProg sigs opensslCleanseContract := by
  refine ⟨opensslCleanseFn, rfl, hsig, ?_⟩
  intro m args asmArgs _ hpre hasm
  rcases hpre with ⟨ptr, len, rfl, hbuf⟩
  obtain ⟨m', hzr, hfr, hnl, hall⟩ := openssl_cleanse_run m ptr len hbuf asmArgs hasm
  refine ⟨.int 0, m', .void, rfl, ⟨rfl, ptr, len, rfl, hzr, hfr, hnl⟩, ?_⟩
  intro ir hir
  exact hall ir hir

end OpenSSL
