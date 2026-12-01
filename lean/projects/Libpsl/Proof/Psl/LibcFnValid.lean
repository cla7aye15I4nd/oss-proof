import Libpsl.Proof.Psl.SepErrno
import Libpsl.External.Runtime
import SepLogic.Arr
import SepLogic.Bytes
import SepLogic.CStr
import SepLogic.HeapArr
import SepLogic.LibcSpecs

/-!
# Verified Separation-Logic Specs for External Libc Calls (`Libpsl.Proof.Psl.LibcFnValid`)

Proves `C99.Logic.FnValid` against `Libpsl.External.RuntimeContracts` for all 8 external
libc functions used by `psl.c`'s query, IDNA, string, and destructor paths:
- `strlen` (`C99.Logic.strlenSpec`)
- `free` (`C99.Logic.freeSpec`)
- `malloc` (`mallocSpecErrno eBlk` under `restrictExtErrno`, plus pure `mallocSpecAt`)
- `strcpy` (`strcpySpec`, matching `origin/dev:Libpsl.PslSafety.strcpySpec`)
- `strcmp` (`strcmpSpec`, matching `origin/dev:Libpsl.PslSafety.strcmpSpec`)
- `strchr` (`C99.Logic.strchrSpec`)
- `memcpy` (`memcpySpec`, matching `origin/dev:Libpsl.PslSafety.memcpySpec`)
- `memchr` (`memchrSpec`, matching `origin/dev:Libpsl.PslSafety.memchrSpec`)

All lemmas are parameterized by `hsub_ok` / `hsub_ub` so they compose directly with
`withObserver (restrictExt ext syms) obs Q` and `withObserver (restrictExtErrno ext syms eBlk) obs Q`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.External

set_option maxRecDepth 2000000
set_option maxHeartbeats 1500000

/-! ## 1. Reusable `FnSpec` Definitions (Aligned with `origin/dev:Libpsl.PslSafety`) -/

/-- `malloc(size_t)` under `RuntimeContracts.coreLibc.malloc` (where NULL failure may write
`errno = ENOMEM`). Requires `F eBlk = none` so `Libc.writeErrno` preserves the caller frame `F`. -/
def mallocSpecErrno (eBlk : BlockId) : FnSpec where
  paramTys := [.typedef "size_t" (.int .u64)]
  retTy := .ptr .void
  pre := mallocSpec.pre
  ro := fun _ _ F => F eBlk = none
  post := mallocSpec.post

/-- First `n` elements of an owned `char` array are non-zero bytes and element `n` is NUL. -/
def IsStr (vals : Nat → Option Val) (n : Nat) : Prop :=
  (∃ x : BitVec 8, vals n = some (.int .i8 x) ∧ x.toNat = 0) ∧
  ∀ j, j < n → ∃ x : BitVec 8, vals j = some (.int .i8 x) ∧ x.toNat ≠ 0

/-- Logical variables of `strcpy` into an owned `char` array from a frame string. -/
structure StrcpyG where
  bd : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val
  bs : BlockId
  os : Int
  n : Nat

def strcpySpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .i8), .ptr (.const_ (.int .i8))]
  retTy := .ptr (.int .i8)
  ghost := StrcpyG
  pre := fun g args h => (args = [.ptr g.bd 0, .ptr g.bs (Int64.ofInt g.os)] ∧ g.n < g.cap) ∧
    sepList [arr tags g.kd g.bd (.int .i8) g.cap g.vals] h
  ro := fun g _ F => FStr F g.bs g.os g.n
  post := fun g _ rv h => ∃ vals' : Nat → Option Val,
    (rv = .ptr g.bd 0 ∧ IsStr vals' g.n ∧ ∀ i, g.n < i → vals' i = g.vals i) ∧
    sepList [arr tags g.kd g.bd (.int .i8) g.cap vals'] h

/-- Logical variables of `strcmp`. -/
structure StrCmpG where
  b1 : BlockId
  o1 : Int
  n1 : Nat
  b2 : BlockId
  o2 : Int
  n2 : Nat

def strcmpSpec : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))]
  retTy := .int .i32
  ghost := StrCmpG
  pre := fun g args h =>
    args = [.ptr g.b1 (Int64.ofInt g.o1), .ptr g.b2 (Int64.ofInt g.o2)] ∧ sepList [] h
  ro := fun g _ F => FStr F g.b1 g.o1 g.n1 ∧ FStr F g.b2 g.o2 g.n2
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- Logical variables of `memcpy` into an owned `char` array from a read-only frame buffer. -/
structure MemcpyG where
  bd : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val
  od : Int
  bs : BlockId
  os : Int
  len : Nat
  n : BitVec 64

def memcpySpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)]
  retTy := .ptr .void
  ghost := MemcpyG
  pre := fun g args h =>
    (args = [.ptr g.bd (Int64.ofInt g.od), .ptr g.bs (Int64.ofInt g.os), .int .u64 g.n] ∧
      0 ≤ g.od ∧ g.od + g.n.toNat ≤ g.cap ∧ 0 ≤ g.os ∧ g.os + g.n.toNat ≤ g.len) ∧
    sepList [arr tags g.kd g.bd (.int .i8) g.cap g.vals] h
  ro := fun g _ F => FArr tags F g.bs (.int .i8) g.len
  post := fun g _ rv h => ∃ vals' : Nat → Option Val,
    (rv = .ptr g.bd (Int64.ofInt g.od) ∧
      (∀ i : Nat, g.od ≤ i → (i : Int) < g.od + g.n.toNat →
        ∃ x : BitVec 8, vals' i = some (.int .i8 x)) ∧
      ∀ i : Nat, ((i : Int) < g.od ∨ g.od + g.n.toNat ≤ i) → vals' i = g.vals i) ∧
    sepList [arr tags g.kd g.bd (.int .i8) g.cap vals'] h

/-- Logical variables of `memchr` on a read-only frame buffer. -/
structure MemchrG where
  b : BlockId
  o : Int
  len : Nat
  n : BitVec 64

def memchrSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ .void), .int .i32, .typedef "size_t" (.int .u64)]
  retTy := .ptr .void
  ghost := MemchrG
  pre := fun g args h => (∃ c : BitVec 32,
      args = [.ptr g.b (Int64.ofInt g.o), .int .i32 c, .int .u64 g.n] ∧
      0 ≤ g.o ∧ g.o + g.n.toNat ≤ g.len) ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.b (.int .i8) g.len
  post := fun g _ rv h =>
    (rv = .null ∨ ∃ j : Nat, rv = .ptr g.b (Int64.ofInt (g.o + j)) ∧ j < g.n.toNat) ∧ sepList [] h

/-! ## 2. Low-Level Memory, Concrete-Byte, and `memchrStep` Helpers -/

private theorem allConcreteBytes_of_bytes (xs : List MemByte)
    (h : ∀ mb ∈ xs, ∃ u : UInt8, mb = .byte u) :
    ∃ bs : List UInt8, Libc.allConcreteBytes xs = some bs ∧
      bs.length = xs.length ∧ bs.map MemByte.byte = xs := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons hd tl ih =>
      obtain ⟨u, rfl⟩ := h hd (.head _)
      obtain ⟨bs, hbs, hlen, hmap⟩ := ih (fun mb hm => h mb (.tail _ hm))
      refine ⟨u :: bs, ?_, by simp [hlen], by simp [hmap]⟩
      simp [Libc.allConcreteBytes, hbs]

private theorem allConcreteBytes_map_byte (bs : List UInt8) :
    Libc.allConcreteBytes (bs.map MemByte.byte) = some bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [Libc.allConcreteBytes, ih]

private theorem cStringBytes_of_strBlk {m : Mem} {b : BlockId} {blk : Block} {o : Int} {n : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ o) (hs : StrBlk blk o.toNat n) :
    ∃ (bytes : List UInt8) (hlen : bytes.length = n),
      Strings.CStringBytes m b (Int64.ofInt o) = some bytes ∧
      (∀ i (hi : i < n), blk.bytes (o.toNat + i) = .byte (bytes[i]'(hlen ▸ hi)) ∧
        bytes[i]'(hlen ▸ hi) ≠ 0) := by
  have hlen := strlenAt_of_block hb h0 hs
  have hto : (Int64.ofInt o).toInt = o :=
    ofInt_off_toInt (n := blk.size) h0 (by have := hs.1; omega) blk.sizeLt
  have hin : Mem.inBounds blk (Int64.ofInt o) (n + 1) = true := by
    rw [inBounds_iff]; refine ⟨by rw [hto]; exact h0, ?_⟩
    rw [hto]; have := hs.1; omega
  have hrb := readBytes_of_bounds hb hin
  let raw := (List.range (n + 1)).map (fun i => blk.bytes ((Int64.ofInt o).toInt.toNat + i))
  have hall : ∀ mb ∈ raw, ∃ u : UInt8, mb = .byte u := by
    intro mb hm
    simp only [raw, List.mem_map, List.mem_range] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [hto]
    obtain ⟨u, hu, _⟩ := hs.byte_at (q := o.toNat + i) (by omega) (by omega)
    exact ⟨u, hu⟩
  obtain ⟨bs0, hbs0, hbs0Len, hbs0Map⟩ := allConcreteBytes_of_bytes raw hall
  have hlenEq : bs0.length = n + 1 := by simpa [raw] using hbs0Len
  have hget : ∀ i (hi : i < n + 1), blk.bytes (o.toNat + i) = .byte bs0[i] := by
    intro i hi
    have hidx : (bs0.map MemByte.byte)[i]'(by simp [hlenEq, hi]) = raw[i]'(by simp [raw, hi]) := by
      simp [hbs0Map]
    simp only [List.getElem_map, raw, List.getElem_range, hto] at hidx
    exact hidx.symm
  have hlast : bs0.getLast? = some 0 := by
    rw [List.getLast?_eq_getElem?]
    have hlt : bs0.length - 1 < bs0.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    have hlastIdx : bs0.length - 1 = n := by omega
    have hbyte := hget n (Nat.lt_succ_self n)
    rw [hs.2.2] at hbyte
    have h0eq : bs0[bs0.length - 1]'hlt = 0 := by
      have : bs0[n]'(by omega) = 0 := (MemByte.byte.inj hbyte).symm
      simpa [hlastIdx] using this
    exact congrArg some h0eq
  refine ⟨bs0.take n, by simp [List.length_take, hlenEq], ?_, ?_⟩
  · unfold Strings.CStringBytes
    have hrb' : m.readBytes b (Int64.ofInt o) (n + 1) = some raw := hrb
    simp only [hlen, hrb', hbs0, hlenEq, hlast, guard_true, bind, Option.bind, pure, Pure.pure]
  · intro i hi
    have hiTake : i < (bs0.take n).length := by simp [List.length_take, hlenEq, hi]
    have htakeEq : (bs0.take n)[i]'hiTake = bs0[i]'(by omega) := List.getElem_take
    rw [htakeEq]
    have hbyte := hget i (by omega)
    obtain ⟨u, hu, hu0⟩ := hs.2.1 i hi
    rw [hbyte] at hu
    have heqU : bs0[i]'(by omega) = u := MemByte.byte.inj hu
    exact ⟨hbyte, heqU ▸ hu0⟩

private theorem arrBlk_byte_at {tags : TypeEnv} {blk : Block} {len i : Nat}
    (harr : ArrBlk tags (.int .i8) len blk) (hi : i < len) :
    ∃ u : UInt8, blk.bytes i = .byte u := by
  have hsz1 : sizeofTy tags (.int .i8) = 1 := sizeofTy_int tags .i8
  let m0 : Mem := {
    blocks := fun b => if b = 0 then some blk else none
    nextBlock := 1
    fresh := fun b hb => by
      have hne : b ≠ 0 := Nat.ne_of_gt hb
      simp [hne]
  }
  have hm0 : m0.blocks 0 = some blk := by simp [m0]
  obtain ⟨v, hrd⟩ := harr.2 i hi m0 0 hm0
  rw [hsz1] at hrd
  simp only [Int.ofNat_one, Int.mul_one] at hrd
  unfold Sem.readVal at hrd
  simp only [CTy.unqual, CTy.intKind?, hm0, bind, Option.bind, pure, Pure.pure] at hrd
  cases hal : Mem.isAligned blk (Int64.ofInt (i : Int)) IntKind.i8.align with
  | false => rw [hal] at hrd; cases hrd
  | true =>
      simp only [hal, guard_true] at hrd
      have hiSz : i < blk.size := by have := harr.1; rw [hsz1] at this; omega
      have hto : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
        ofInt_off_toInt (n := blk.size) (by omega) (by omega) blk.sizeLt
      have hin : Mem.inBounds blk (Int64.ofInt (i : Int)) 1 = true := by
        rw [inBounds_iff]; refine ⟨by rw [hto]; omega, ?_⟩
        rw [hto]; omega
      have hrb : m0.readBytes 0 (Int64.ofInt (i : Int)) IntKind.i8.bytes =
          some [blk.bytes i] := by
        have h := readBytes_of_bounds (len := 1) hm0 hin
        simpa [IntKind.bytes, IntKind.bits, hto] using h
      rw [hrb] at hrd
      cases hbyte : blk.bytes i with
      | byte u => exact ⟨u, rfl⟩
      | undef => simp [hbyte, Mem.decodeInt, Mem.decodeInt.go] at hrd
      | ptrFrag _ _ _ => simp [hbyte, Mem.decodeInt, Mem.decodeInt.go] at hrd
      | fnFrag _ _ => simp [hbyte, Mem.decodeInt, Mem.decodeInt.go] at hrd

private theorem memchrStep_go_spec {blk : Block} {b : BlockId} {o : Int} {off : Int64}
    {target : UInt8} {n : Nat}
    (hoff : off.toInt = o)
    (hbytes : ∀ i, i < n → ∃ u : UInt8, blk.bytes (o.toNat + i) = .byte u) :
    ∀ d i, i + d = n →
      ∃ ret, Libc.memchrStep.go b off target n blk o.toNat i = some ret ∧
        (ret = .null ∨ ∃ j, i ≤ j ∧ j < n ∧ ret = .ptr b (Int64.ofInt (o + j)) ∧
          blk.bytes (o.toNat + j) = .byte target) := by
  intro d
  induction d with
  | zero =>
      intro i hi
      have hieq : i = n := by omega
      subst hieq
      rw [Libc.memchrStep.go]
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      exact ⟨.null, rfl, .inl rfl⟩
  | succ d ih =>
      intro i hi
      have hilt : i < n := by omega
      obtain ⟨u, hu⟩ := hbytes i hilt
      rw [Libc.memchrStep.go]
      simp only [hilt, ↓reduceDIte, hu]
      by_cases heq : (u == target) = true
      · simp only [heq, ↓reduceIte]
        have hut : u = target := beq_iff_eq.mp heq
        subst hut
        exact ⟨_, rfl, .inr ⟨i, Nat.le_refl _, hilt, by rw [hoff], hu⟩⟩
      · have heqf : (u == target) = false := Bool.eq_false_iff.mpr heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ret, hret, hspec⟩ := ih (i + 1) (by omega)
        refine ⟨ret, hret, ?_⟩
        rcases hspec with rfl | ⟨j, hle, hjlt, hptr, hbt⟩
        · exact .inl rfl
        · exact .inr ⟨j, by omega, hjlt, hptr, hbt⟩

private theorem memchrStep_of_bytes {m : Mem} {b : BlockId} {blk : Block} {o : Int}
    {target : UInt8} {n : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ o) (hsz : o.toNat + n ≤ blk.size)
    (hbytes : ∀ i, i < n → ∃ u : UInt8, blk.bytes (o.toNat + i) = .byte u) :
    ∃ ret, Libc.memchrStep m b (Int64.ofInt o) target n = some ret ∧
      (ret = .null ∨ ∃ j, j < n ∧ ret = .ptr b (Int64.ofInt (o + j)) ∧
        blk.bytes (o.toNat + j) = .byte target) := by
  have hto : (Int64.ofInt o).toInt = o :=
    ofInt_off_toInt (n := blk.size) h0 (by omega) blk.sizeLt
  have hguard : (decide (0 ≤ (Int64.ofInt o).toInt) &&
      decide ((Int64.ofInt o).toInt.toNat + n ≤ blk.size)) = true := by
    simp [hto, h0, hsz]
  obtain ⟨ret, hret, hspec⟩ := memchrStep_go_spec (b := b) (off := Int64.ofInt o) (target := target)
    hto hbytes n 0 (Nat.zero_add n)
  refine ⟨ret, ?_, ?_⟩
  · unfold Libc.memchrStep
    rw [hb]; dsimp only [bind, Option.bind]
    rw [hguard]; simp only [guard_true, hto]
    exact hret
  · rcases hspec with rfl | ⟨j, _, hjlt, hptr, hbt⟩
    · exact .inl rfl
    · exact .inr ⟨j, hjlt, hptr, hbt⟩

private theorem holds_after_writeBytes_single {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {off : Int64} {bytes : List MemByte} {F : PMem}
    (hH : Holds m (PMem.single b blk) F)
    (hwr : m.writeBytes b off bytes = some m')
    (hb' : m'.blocks b = some blk') :
    Holds m' (PMem.single b blk') F := by
  refine ⟨?_, ?_⟩
  · intro x
    rcases hH.1 x with hl | hr
    · by_cases hx : x = b
      · subst hx; simp [PMem.single] at hl
      · exact .inl (by simp [PMem.single, hx])
    · exact .inr hr
  · intro x bx hmem
    rcases hmem with hl | hr
    · simp only [PMem.single] at hl
      split at hl
      · rename_i heq; cases hl; subst x; exact hb'
      · cases hl
    · have hne : x ≠ b := by
        intro heq; subst heq
        rcases hH.1 x with h1 | h2
        · simp [PMem.single] at h1
        · rw [h2] at hr; cases hr
      rw [writeBytes_blocks_ne hwr hne]
      exact hH.2 x bx (.inr hr)

private theorem writeBytes_arr_char {tags : TypeEnv} {m m' : Mem} {kd : AllocKind}
    {bd : BlockId} {bdst : Block} {cap : Nat} {vals : Nat → Option Val}
    {od : Int} {bs : List UInt8}
    (hbd : m.blocks bd = some bdst)
    (harr : arr tags kd bd (.int .i8) cap vals (PMem.single bd bdst))
    (hod0 : 0 ≤ od) (hfit : od.toNat + bs.length ≤ cap)
    (hwr : m.writeBytes bd (Int64.ofInt od) (bs.map MemByte.byte) = some m') :
    ∃ (bdst' : Block) (vals' : Nat → Option Val),
      m'.blocks bd = some bdst' ∧
      arr tags kd bd (.int .i8) cap vals' (PMem.single bd bdst') ∧
      (∀ i (hi : i < bs.length), vals' (od.toNat + i) = some (.int .i8 bs[i].toBitVec)) ∧
      (∀ i, (i < od.toNat ∨ od.toNat + bs.length ≤ i) → vals' i = vals i) := by
  unfold arr at harr
  obtain ⟨blk0, hblkEq, hsz, hperm, hkind, hba, hread⟩ := harr
  have hbe : blk0 = bdst := by
    have := congrArg (· bd) hblkEq
    simpa [PMem.single] using this.symm
  subst blk0
  have hsz1 : sizeofTy tags (.int .i8) = 1 := sizeofTy_int tags .i8
  have hcapSz : cap ≤ bdst.size := by simpa [hsz1] using hsz
  have hto : (Int64.ofInt od).toInt = od :=
    ofInt_off_toInt (n := bdst.size) hod0 (by omega) bdst.sizeLt
  have hblk' := writeBytes_blocks_eq hbd hwr
  let bdst' : Block := { bdst with bytes := (fun i =>
    if (Int64.ofInt od).toInt.toNat ≤ i ∧ i < (Int64.ofInt od).toInt.toNat + (bs.map MemByte.byte).length
    then (bs.map MemByte.byte)[i - (Int64.ofInt od).toInt.toNat]?.getD .undef
    else bdst.bytes i) }
  let vals' : Nat → Option Val := fun i =>
    if hi : od.toNat ≤ i ∧ i < od.toNat + bs.length then
      some (.int .i8 (bs[i - od.toNat]'(by omega)).toBitVec)
    else vals i
  refine ⟨bdst', vals', hblk', ?_, ?_, ?_⟩
  · unfold arr
    refine ⟨bdst', rfl, hsz, hperm, hkind, hba, ?_⟩
    intro i x hi hvi m1 hm1
    rw [hsz1]
    simp only [Int.ofNat_one, Int.mul_one]
    by_cases hrange : od.toNat ≤ i ∧ i < od.toNat + bs.length
    · simp only [vals', hrange.1, hrange.2, and_self, ↓reduceDIte, Option.some.injEq] at hvi
      subst x
      have hbyte : bdst'.bytes i = .byte (bs[i - od.toNat]'(by omega)) := by
        simp only [bdst', hto, List.length_map, hrange.1, hrange.2, and_self, ↓reduceIte]
        have hlt : i - od.toNat < (bs.map MemByte.byte).length := by simp; omega
        rw [List.getElem?_eq_getElem hlt]
        simp
      have hito : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
        ofInt_off_toInt (n := bdst'.size) (by omega) (by dsimp [bdst']; omega) bdst'.sizeLt
      have hal : Mem.isAligned bdst' (Int64.ofInt (i : Int)) 1 = true := by
        rw [isAligned_iff]; refine ⟨by rw [hito]; omega, by decide, Nat.mod_one _⟩
      have hin : Mem.inBounds bdst' (Int64.ofInt (i : Int)) 1 = true := by
        rw [inBounds_iff]; refine ⟨by rw [hito]; omega, by rw [hito]; dsimp [bdst']; omega⟩
      have hrb : m1.readBytes bd (Int64.ofInt (i : Int)) 1 =
          some [.byte (bs[i - od.toNat]'(by omega))] := by
        simpa [hito, hbyte] using readBytes_of_bounds (len := 1) hm1 hin
      unfold Sem.readVal
      simp only [CTy.unqual, CTy.intKind?, hm1, show IntKind.i8.bytes = 1 from rfl,
        show IntKind.i8.align = 1 from rfl, hal, guard_true, hrb, bind, Option.bind]
      unfold Mem.decodeInt
      simp only [List.length_singleton, show IntKind.i8.bytes = 1 from rfl, beq_self_eq_true,
        guard_true, Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or, bind, Option.bind,
        pure, Pure.pure, Option.some.injEq]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have hlt256 : (bs[i - od.toNat]'(by omega)).toNat < 2 ^ IntKind.i8.bits :=
        (bs[i - od.toNat]'(by omega)).toBitVec.isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]; rfl
    · simp only [vals', hrange, ↓reduceDIte] at hvi
      have horig := hread i x hi hvi m hbd
      rw [hsz1] at horig
      simp only [Int.ofNat_one, Int.mul_one] at horig
      have hcongr := readVal_congr_range tags (sk := .int .i8) (m1 := m) (m2 := m1)
        (b := bd) (blk1 := bdst) (blk2 := bdst') (off := Int64.ofInt (i : Int)) (ty := .int .i8)
        rfl hbd hm1 rfl rfl (by
          intro j hjlo hjhi
          have hito : (Int64.ofInt (i : Int)).toInt = (i : Int) :=
            ofInt_off_toInt (n := bdst.size) (by omega) (by omega) bdst.sizeLt
          have hjeq : j = i := by
            simp only [ScalarKind.bytes, IntKind.bytes, IntKind.bits, hito, Int.toNat_natCast] at hjlo hjhi
            omega
          subst hjeq
          simp only [bdst', hto, List.length_map, hrange, ↓reduceIte])
      exact hcongr.symm.trans horig
  · intro i hi
    have hrange : od.toNat ≤ od.toNat + i ∧ od.toNat + i < od.toNat + bs.length := by omega
    simp only [vals', hrange.1, hrange.2, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
  · intro i hout
    have hnot : ¬ (od.toNat ≤ i ∧ i < od.toNat + bs.length) := by omega
    simp only [vals', hnot, ↓reduceDIte]

/-! ## 3. Verified `FnValid` Theorems for All 8 Libc Externals -/

private theorem extOk_strlen_inv' {b : BlockId} {off : Int64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "strlen")
    (hargs : args = [.ptr b off]) :
    mB = mA ∧ osB = osA ∧ ∃ len, mA.strlenAt b off = some len ∧
      retA = .int .u64 (BitVec.ofNat 64 len) := by
  cases hext
  case strlen_ok b' off' len hlen =>
    injection hargs with hhead; injection hhead with hb ho; subst hb ho
    exact ⟨rfl, rfl, len, hlen, rfl⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "strlen" = "lseek" ∨ "strlen" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "strlen" = "snprintf" ∨ "strlen" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem strlen_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "strlen" = none)
    (hok : ∀ args m os ret m' os', ext "strlen" args m os (.ok ret m' os') →
      Libc.ExtOk "strlen" args m os ret m' os')
    (hub : ∀ args m os, ext "strlen" args m os .ub →
      ¬ ∃ ret m' os', Libc.ExtOk "strlen" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "strlen" strlenSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨h0, blk, hF, hs⟩ := hro
  have hb : m.blocks g.b = some blk := hH.2 g.b blk (.inr hF)
  have hlen := strlenAt_of_block hb h0 hs
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨_, m, os, Libc.ExtOk.strlen_ok g.b _ g.n m os hlen⟩
  · intro ret m' os' hext
    obtain ⟨rfl, rfl, len, hlen', rfl⟩ := extOk_strlen_inv' (hok _ _ _ _ _ _ hext) rfl rfl
    rw [hlen] at hlen'; cases hlen'
    refine hk _ _ _ h ⟨⟨_, rfl, ?_⟩, hl⟩ hH
    have h63 : g.n < 2 ^ 63 := by
      have h1 := hs.1; have h2 := blk.sizeLt; rw [ptrDiffLimit_val] at h2; omega
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

private theorem extOk_free_inv' {ptr : Val} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "free") (hargs : args = [ptr]) :
    retA = .void ∧ osB = osA ∧
      ((ptr = .null ∧ mB = mA) ∨ ∃ b, ptr = .ptr b 0 ∧ mA.free b = some mB) := by
  cases hext
  case free_null => injection hargs with hhead; exact ⟨rfl, rfl, .inl ⟨hhead.symm, rfl⟩⟩
  case free_ok b hfree => injection hargs with hhead; exact ⟨rfl, rfl, .inr ⟨b, hhead.symm, hfree⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "free" = "lseek" ∨ "free" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "free" = "snprintf" ∨ "free" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "free" = "snprintf" ∨ "free" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem free_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "free" = none)
    (hok : ∀ args m os ret m' os', ext "free" args m os (.ok ret m' os') →
      Libc.ExtOk "free" args m os ret m' os')
    (hub : ∀ args m os, ext "free" args m os .ub →
      ¬ ∃ ret m' os', Libc.ExtOk "free" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "free" freeSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  rcases hpre with ⟨rfl, rfl⟩ | ⟨b, sz, rfl, blk, rfl, hkind, _, _⟩
  · refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
    · exact fun hbad => hub _ m os hbad ⟨.void, m, os, Libc.ExtOk.free_null m os⟩
    · intro ret m' os' hext
      obtain ⟨rfl, rfl, hcase⟩ := extOk_free_inv' (hok _ _ _ _ _ _ hext) rfl rfl
      rcases hcase with ⟨_, rfl⟩ | ⟨b, hb, _⟩
      · exact hk _ _ _ PMem.empty rfl hH
      · cases hb
  · have hb : m.blocks b = some blk := hH.block (PMem.single_self b blk)
    refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
    · intro hbad
      have hfree : ∃ m', m.free b = some m' := by simp [Mem.free, hb, hkind]
      obtain ⟨m', hfree⟩ := hfree
      exact hub _ m os hbad ⟨.void, m', os, Libc.ExtOk.free_ok b m m' os hfree⟩
    · intro ret m' os' hext
      obtain ⟨rfl, rfl, hcase⟩ := extOk_free_inv' (hok _ _ _ _ _ _ hext) rfl rfl
      rcases hcase with ⟨hnull, _⟩ | ⟨b', hb', hfree⟩
      · cases hnull
      · cases hb'
        have hH0 : Holds m (PMem.union (PMem.single b blk) PMem.empty) F := by
          rw [PMem.union_empty_right]; exact hH
        have hother : ∀ b', b' ≠ b → m'.blocks b' = m.blocks b' := by
          simp only [Mem.free, hb, hkind, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfree
          subst m'; intro b' hne; simp [beq_false_of_ne hne]
        exact hk _ _ _ PMem.empty rfl (hH0.drop_single (PMem.disj_empty_right _) hother)

private theorem extOk_malloc_inv' {n : BitVec 64} {fn : String} {args : List Val}
    {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "malloc")
    (hargs : args = [.int .u64 n]) :
    osB = osA ∧
      ((retA = .null ∧ mB = mA) ∨
       (retA = .ptr mA.nextBlock 0 ∧ mA.blocks mA.nextBlock = none ∧
         ∃ blk, mB.blocks mA.nextBlock = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
           blk.size = n.toNat ∧ ∀ b, b ≠ mA.nextBlock → mB.blocks b = mA.blocks b)) := by
  cases hext
  case malloc_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  case malloc_ok k hsz base hba bid halloc =>
    injection hargs with hhead; injection hhead with _ hbv
    have hkn : k = n.toNat := by
      have hto := congrArg BitVec.toNat hbv
      have hlt64 : k < 2 ^ 64 := Nat.lt_trans hsz (by rw [ptrDiffLimit_val]; decide)
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using hto
    subst hkn
    have hbid : bid = mA.nextBlock := (congrArg Prod.fst halloc).symm
    have hmB : mB = (mA.alloc n.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba).2 :=
      (congrArg Prod.snd halloc).symm
    subst hbid hmB
    exact ⟨rfl, .inr ⟨rfl, mA.fresh _ (Nat.le_refl _), _,
      alloc_blocks_eq _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl,
      fun b hne => alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ hne⟩⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "malloc" = "lseek" ∨ "malloc" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "malloc" = "snprintf" ∨ "malloc" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem malloc_errno_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    {eBlk : BlockId} (hnfn : prog.fns "malloc" = none)
    (hok : ∀ args m os ret m' os', ext "malloc" args m os (.ok ret m' os') →
      os.errnoBlk = eBlk ∧ MallocOk args m os ret m' os')
    (hub : ∀ args m os, ext "malloc" args m os .ub →
      ¬ ∃ ret m' os', MallocOk args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "malloc" (mallocSpecErrno eBlk) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨⟨bv, rfl⟩, rfl⟩ := hpre
  have hFe : F eBlk = none := hro
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨.null, m, os, rfl, .inl ⟨rfl, .inl rfl⟩⟩
  · intro ret m' os' hext
    obtain ⟨hos, rfl, hcase⟩ := hok _ _ _ _ _ _ hext
    rcases hcase with ⟨rfl, herr⟩ | ⟨b, off, rfl, hlib⟩
    · rcases herr with rfl | ⟨hwr, _⟩
      · exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH
      · unfold Libc.writeErrno at hwr
        rw [hos] at hwr
        have hH' : Holds m' PMem.empty F := by
          refine ⟨fun _ => .inl rfl, ?_⟩
          intro x bx hmem
          rcases hmem with hl | hr
          · cases hl
          · have hne : x ≠ eBlk := by intro heq; subst heq; rw [hFe] at hr; cases hr
            exact (writeBytes_blocks_ne hwr hne).trans (hH.2 x bx (.inr hr))
        exact hk _ _ _ PMem.empty (.inl ⟨rfl, rfl⟩) hH'
    · obtain ⟨_, hcase2⟩ := extOk_malloc_inv' (n := bv) hlib rfl rfl
      rcases hcase2 with ⟨hnull, _⟩ | ⟨hptr, hfresh, blk, hblk, hkind, hperm, hsize, hother⟩
      · cases hnull
      · cases hptr
        obtain ⟨hH', _⟩ := hH.add_fresh hfresh hother hblk
        rw [PMem.union_empty_right] at hH'
        exact hk _ _ _ _ (.inr ⟨_, bv, rfl, rfl, blk, rfl, hkind, hperm, hsize⟩) hH'

private theorem mem_writeBytes_exists {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    {bytes : List MemByte} (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hin : Mem.inBounds blk off bytes.length = true) :
    ∃ m', m.writeBytes b off bytes = some m' := by
  unfold Mem.writeBytes
  split
  · rename_i hnone; rw [hb] at hnone; cases hnone
  · rename_i blk' hsome
    rw [hb] at hsome; cases hsome
    simp [hp, hin]

theorem strcpy_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "strcpy" = none)
    (hok : ∀ args m os ret m' os', ext "strcpy" args m os (.ok ret m' os') →
      Strings.StrcpyStep args m os ret m' os')
    (hub : ∀ args m os, ext "strcpy" args m os .ub →
      ¬ ∃ ret m' os', Strings.StrcpyStep args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "strcpy" (strcpySpec prog.tags) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨⟨rfl, hncap⟩, hl⟩ := hpre
  have harr : arr prog.tags g.kd g.bd (.int .i8) g.cap g.vals h := by
    simpa [sepList, sep_emp_right] using hl
  unfold arr at harr
  obtain ⟨bdst, rfl, hsz, hperm, hkind, hba, hread⟩ := harr
  have hbd : m.blocks g.bd = some bdst := hH.2 g.bd bdst (.inl (by simp [PMem.single]))
  obtain ⟨hos0, bsrc, hFsrc, hs⟩ := hro
  have hbs : m.blocks g.bs = some bsrc := hH.2 g.bs bsrc (.inr hFsrc)
  have hne : g.bd ≠ g.bs := by
    intro heq
    rcases hH.1 g.bd with h1 | h2
    · simp [PMem.single] at h1
    · rw [heq] at h2; rw [h2] at hFsrc; cases hFsrc
  obtain ⟨bytes, hbytesLen, hcs, hbytesGet⟩ := cStringBytes_of_strBlk hbs hos0 hs
  have hcapSz : g.cap ≤ bdst.size := by
    simpa [IntKind.bytes, IntKind.bits] using hsz
  have hwritable : Writable m (.ptr g.bd 0) (bytes.length + 1) := by
    refine ⟨g.bd, 0, bdst, rfl, hbd, hperm, ?_⟩
    rw [inBounds_iff]; simp [hbytesLen]; omega
  have hin : Mem.inBounds bdst 0 ((bytes ++ [0]).map MemByte.byte).length = true := by
    rw [inBounds_iff]; simp [hbytesLen]; omega
  obtain ⟨m0', hwr0⟩ := mem_writeBytes_exists hbd hperm hin
  have hframe0 : FramePreserved m m0' (fun b => b = g.bd) :=
    FramePreserved.of_unchanged (fun b hnb => writeBytes_blocks_ne hwr0 hnb)
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨.ptr g.bd 0, m0', os,
      Strings.StrcpyStep.copy g.bd g.bs 0 (Int64.ofInt g.os) bytes m m0' os
        hcs hwritable (.inl hne) hwr0 hframe0⟩
  · intro ret m' os' hext
    have hstep := hok _ _ _ _ _ _ hext
    cases hstep with
    | copy _ _ _ _ bytes' _ _ _ hcs' _ _ hwr' _ =>
        rw [hcs] at hcs'; cases hcs'
        have harr0 : arr prog.tags g.kd g.bd (.int .i8) g.cap g.vals (PMem.single g.bd bdst) := by
          unfold arr; exact ⟨bdst, rfl, hsz, hperm, hkind, hba, hread⟩
        have hwr0' : m.writeBytes g.bd (Int64.ofInt 0) ((bytes ++ [0]).map MemByte.byte) = some m' := hwr'
        obtain ⟨bdst', vals', hbd', harr', hset, hrest⟩ :=
          writeBytes_arr_char hbd harr0 (Int.le_refl 0) (by simp [hbytesLen]; omega) hwr0'
        have hH' := holds_after_writeBytes_single hH hwr' hbd'
        have hisStr : IsStr vals' g.n := by
          constructor
          · have hlast := hset g.n (by simp [hbytesLen])
            have hget0 : (bytes ++ [0])[g.n]'(by simp [hbytesLen]) = 0 := by
              rw [List.getElem_append_right (by omega)]
              simp [hbytesLen]
            rw [hget0] at hlast
            exact ⟨(0 : UInt8).toBitVec, by simpa using hlast, rfl⟩
          · intro i hi
            have hitem := hset i (by simp [hbytesLen]; omega)
            have hgetI : (bytes ++ [0])[i]'(by simp [hbytesLen]; omega) = bytes[i]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [hgetI] at hitem
            have hnz := (hbytesGet i hi).2
            refine ⟨(bytes[i]'(by omega)).toBitVec, by simpa using hitem, ?_⟩
            intro hz
            apply hnz
            apply UInt8.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            simpa [UInt8.toNat_toBitVec] using hz
        have hpostRest : ∀ i, g.n < i → vals' i = g.vals i := by
          intro i hi
          exact hrest i (.inr (by simp [hbytesLen]; omega))
        exact hk _ _ _ (PMem.single g.bd bdst')
          ⟨vals', ⟨rfl, hisStr, hpostRest⟩, by simpa [sepList, sep_emp_right] using harr'⟩ hH'

theorem strcmp_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "strcmp" = none)
    (hok : ∀ args m os ret m' os', ext "strcmp" args m os (.ok ret m' os') →
      Strings.StringStep "strcmp" args m os ret m' os')
    (hub : ∀ args m os, ext "strcmp" args m os .ub →
      ¬ ∃ ret m' os', Strings.StringStep "strcmp" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "strcmp" strcmpSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨⟨h01, blk1, hF1, hs1⟩, ⟨h02, blk2, hF2, hs2⟩⟩ := hro
  obtain ⟨a, _, ha, _⟩ := cStringBytes_of_strBlk (hH.2 g.b1 blk1 (.inr hF1)) h01 hs1
  obtain ⟨b, _, hb, _⟩ := cStringBytes_of_strBlk (hH.2 g.b2 blk2 (.inr hF2)) h02 hs2
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨_, m, os,
      Strings.StringStep.strcmp g.b1 g.b2 _ _ a b m os (Strings.strcmpBytes a b) ha hb rfl⟩
  · intro ret m' os' hext
    have hstep := hok _ _ _ _ _ _ hext
    generalize hfn : "strcmp" = fn at hstep
    cases hstep with
    | strcmp _ _ _ _ _ _ _ _ r _ _ _ =>
        exact hk _ _ _ h ⟨⟨r.toBitVec, rfl⟩, hl⟩ hH
    | strstr => exact absurd hfn (by decide)

theorem strchr_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "strchr" = none)
    (hok : ∀ args m os ret m' os', ext "strchr" args m os (.ok ret m' os') →
      Strings.StringStep "strchr" args m os ret m' os')
    (hub : ∀ args m os, ext "strchr" args m os .ub →
      ¬ ∃ ret m' os', Strings.StringStep "strchr" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "strchr" strchrSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨h0, blk, hF, hs⟩ := hro
  have hb := hH.2 g.b blk (.inr hF)
  obtain ⟨bytes, hbytesLen, hcs, _⟩ := cStringBytes_of_strBlk hb h0 hs
  have hbytesAll : ∀ i, i < g.n + 1 → ∃ u : UInt8, blk.bytes (g.o.toNat + i) = .byte u := by
    intro i hi
    obtain ⟨u, hu, _⟩ := hs.byte_at (q := g.o.toNat + i) (by omega) (by omega)
    exact ⟨u, hu⟩
  obtain ⟨ret0, hmem0, hspec0⟩ := memchrStep_of_bytes hb h0 (by have := hs.1; omega) hbytesAll
    (target := UInt8.ofNat (g.c.toNat % 256))
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨ret0, m, os,
      Strings.StringStep.strchr g.b _ g.c bytes m os ret0 hcs (by simpa [hbytesLen] using hmem0)⟩
  · intro ret m' os' hext
    have hstep := hok _ _ _ _ _ _ hext
    generalize hfn : "strchr" = fn at hstep
    cases hstep
    case strchr bytes' hcs' hmem' =>
        rw [hcs] at hcs'; cases hcs'
        rw [hbytesLen] at hmem'
        rw [hmem0] at hmem'; cases hmem'
        refine hk _ _ _ h ⟨?_, hl⟩ hH
        rcases hspec0 with rfl | ⟨j, hjlt, hptr, hbt⟩
        · exact .inl rfl
        · refine .inr ⟨j, hptr, by omega, ?_⟩
          intro hcne
          by_cases hjeq : j = g.n
          · subst hjeq
            rw [hs.2.2] at hbt
            have h0eq : (0 : UInt8) = UInt8.ofNat (g.c.toNat % 256) := MemByte.byte.inj hbt
            have h0toNat : (UInt8.ofNat (g.c.toNat % 256)).toNat = 0 := congrArg UInt8.toNat h0eq.symm
            have hlt256 : g.c.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
            have hmodEq : (UInt8.ofNat (g.c.toNat % 256)).toNat = g.c.toNat % 256 := by
              simp [Nat.mod_eq_of_lt hlt256]
            omega
          · omega
    all_goals exact absurd hfn (by decide)

private theorem extOk_memcpy_inv' {bd bs : BlockId} {od os_ : Int64} {n : BitVec 64}
    {fn : String} {args : List Val} {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "memcpy")
    (hargs : args = [.ptr bd od, .ptr bs os_, .int .u64 n]) :
    retA = .ptr bd od ∧ osB = osA ∧
      ∃ bytes, mA.readBytes bs os_ n.toNat = some bytes ∧ mA.writeBytes bd od bytes = some mB := by
  cases hext
  case memcpy_ok bd' bs' od' os' k bytes _ hrd hwr =>
    injection hargs with h1 hrest; injection h1 with hbd hod; subst bd' od'
    injection hrest with h2 hrest2; injection h2 with hbs hos; subst bs' os'
    injection hrest2 with h3; injection h3 with _ hbv
    have hkn : k = n.toNat := by
      have hkLt : k < 2 ^ 64 := by
        unfold Mem.readBytes at hrd
        cases hm : mA.blocks bs with
        | none => rw [hm] at hrd; cases hrd
        | some blk =>
            rw [hm] at hrd; simp only [bind, Option.bind] at hrd
            cases hin : Mem.inBounds blk os_ k with
            | false => rw [hin] at hrd; simp [guard] at hrd
            | true =>
                have hle := (inBounds_iff.mp hin).2
                have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt; omega
      have hto := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt] using hto
    subst hkn
    exact ⟨rfl, rfl, bytes, hrd, hwr⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "memcpy" = "lseek" ∨ "memcpy" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "memcpy" = "snprintf" ∨ "memcpy" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "memcpy" = "snprintf" ∨ "memcpy" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem memcpy_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "memcpy" = none)
    (hok : ∀ args m os ret m' os', ext "memcpy" args m os (.ok ret m' os') →
      Libc.ExtOk "memcpy" args m os ret m' os')
    (hub : ∀ args m os, ext "memcpy" args m os .ub →
      ¬ ∃ ret m' os', Libc.ExtOk "memcpy" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "memcpy" (memcpySpec prog.tags) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨⟨rfl, hod0, hodFit, hos0, hosFit⟩, hl⟩ := hpre
  have harrD : arr prog.tags g.kd g.bd (.int .i8) g.cap g.vals h := by
    simpa [sepList, sep_emp_right] using hl
  unfold arr at harrD
  obtain ⟨bdst, rfl, hszD, hpermD, hkindD, hbaD, hreadD⟩ := harrD
  have hbd : m.blocks g.bd = some bdst := hH.2 g.bd bdst (.inl (by simp [PMem.single]))
  obtain ⟨bsrc, hFsrc, harrS⟩ := hro
  have hbs : m.blocks g.bs = some bsrc := hH.2 g.bs bsrc (.inr hFsrc)
  have hne : g.bd ≠ g.bs := by
    intro heq
    rcases hH.1 g.bd with h1 | h2
    · simp [PMem.single] at h1
    · rw [heq] at h2; rw [h2] at hFsrc; cases hFsrc
  have hszS : g.len ≤ bsrc.size := by have h1 := harrS.1; simpa [IntKind.bytes, IntKind.bits] using h1
  have hszD' : g.cap ≤ bdst.size := by simpa [IntKind.bytes, IntKind.bits] using hszD
  have htoS : (Int64.ofInt g.os).toInt = g.os :=
    ofInt_off_toInt (n := bsrc.size) hos0 (by omega) bsrc.sizeLt
  have htoD : (Int64.ofInt g.od).toInt = g.od :=
    ofInt_off_toInt (n := bdst.size) hod0 (by omega) bdst.sizeLt
  have hinS : Mem.inBounds bsrc (Int64.ofInt g.os) g.n.toNat = true := by
    rw [inBounds_iff]; refine ⟨by rw [htoS]; exact hos0, ?_⟩; rw [htoS]; omega
  have hrbS := readBytes_of_bounds hbs hinS
  let rawS := (List.range g.n.toNat).map (fun i => bsrc.bytes ((Int64.ofInt g.os).toInt.toNat + i))
  have hallS : ∀ mb ∈ rawS, ∃ u : UInt8, mb = .byte u := by
    intro mb hm
    simp only [rawS, List.mem_map, List.mem_range] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [htoS]
    exact arrBlk_byte_at harrS (by omega)
  obtain ⟨bsS, _, hbsSLen, hbsSMap⟩ := allConcreteBytes_of_bytes rawS hallS
  have hbsSLen' : bsS.length = g.n.toNat := by simpa [rawS] using hbsSLen
  have hrbS' : m.readBytes g.bs (Int64.ofInt g.os) g.n.toNat = some (bsS.map MemByte.byte) := by
    rw [hrbS, hbsSMap]
  have hinD : Mem.inBounds bdst (Int64.ofInt g.od) (bsS.map MemByte.byte).length = true := by
    rw [inBounds_iff]; simp only [List.length_map, hbsSLen', htoD]; exact ⟨hod0, by omega⟩
  obtain ⟨m0', hwr0⟩ := mem_writeBytes_exists hbd hpermD hinD
  have hdis : Libc.ptrDisjointOrEq g.bd (Int64.ofInt g.od) g.bs (Int64.ofInt g.os) g.n.toNat = true := by
    simp [Libc.ptrDisjointOrEq, hne]
  have hbvN : BitVec.ofNat 64 g.n.toNat = g.n := by
    apply BitVec.eq_of_toNat_eq; simp
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨_, m0', os, by
      simpa [hbvN] using Libc.ExtOk.memcpy_ok g.bd g.bs (Int64.ofInt g.od) (Int64.ofInt g.os)
        g.n.toNat (bsS.map MemByte.byte) m m0' os hdis hrbS' hwr0⟩
  · intro ret m' os' hext
    obtain ⟨rfl, rfl, bytes', hrb', hwr'⟩ := extOk_memcpy_inv' (hok _ _ _ _ _ _ hext) rfl rfl
    rw [hrbS'] at hrb'; cases hrb'
    have harr0 : arr prog.tags g.kd g.bd (.int .i8) g.cap g.vals (PMem.single g.bd bdst) := by
      unfold arr; exact ⟨bdst, rfl, hszD, hpermD, hkindD, hbaD, hreadD⟩
    obtain ⟨bdst', vals', hbd', harr', hset, hrest⟩ :=
      writeBytes_arr_char hbd harr0 hod0 (by omega) hwr'
    have hH' := holds_after_writeBytes_single hH hwr' hbd'
    refine hk _ _ _ (PMem.single g.bd bdst') ⟨vals', ⟨rfl, ?_, ?_⟩,
      by simpa [sepList, sep_emp_right] using harr'⟩ hH'
    · intro i hi1 hi2
      have hsub : i - g.od.toNat < bsS.length := by omega
      have hidx : g.od.toNat + (i - g.od.toNat) = i := by omega
      exact ⟨(bsS[i - g.od.toNat]'hsub).toBitVec, by simpa [hidx] using hset (i - g.od.toNat) hsub⟩
    · intro i hout
      exact hrest i (by omega)

private theorem extOk_memchr_inv' {b : BlockId} {off : Int64} {c : BitVec 32} {n : BitVec 64}
    {fn : String} {args : List Val} {mA mB : Mem} {osA osB : OSState} {retA : Val}
    (hext : Libc.ExtOk fn args mA osA retA mB osB) (hfn : fn = "memchr")
    (hargs : args = [.ptr b off, .int .i32 c, .int .u64 n]) :
    mB = mA ∧ osB = osA ∧
      Libc.memchrStep mA b off (UInt8.ofNat (c.toNat % 256)) n.toNat = some retA := by
  cases hext
  case memchr_ok b' off' c' k hres =>
    injection hargs with h1 hrest; injection h1 with hb hoff; subst b' off'
    injection hrest with h2 hrest2; injection h2 with _ hc; subst c'
    injection hrest2 with h3; injection h3 with _ hbv
    have hkn : k = n.toNat := by
      have hkLt : k < 2 ^ 64 := by
        unfold Libc.memchrStep at hres
        cases hm : mA.blocks b with
        | none => rw [hm] at hres; cases hres
        | some blk =>
            rw [hm] at hres; simp only [bind, Option.bind] at hres
            by_cases hg : (decide (0 ≤ off.toInt) && decide (off.toInt.toNat + k ≤ blk.size)) = true
            · have hle : off.toInt.toNat + k ≤ blk.size := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.2
              have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt; omega
            · have hgf : (decide (0 ≤ off.toInt) && decide (off.toInt.toNat + k ≤ blk.size)) = false :=
                Bool.eq_false_iff.mpr hg
              rw [hgf] at hres; simp [guard] at hres
      have hto := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt] using hto
    subst hkn
    exact ⟨rfl, rfl, hres⟩
  case lseek_ok =>
    subst hfn; exact absurd (by assumption : "memchr" = "lseek" ∨ "memchr" = "lseek64") (by decide)
  case printf_zero =>
    subst hfn
    exact absurd (by assumption : "memchr" = "snprintf" ∨ "memchr" = "vsnprintf") (by decide)
  case printf_ok =>
    subst hfn
    exact absurd (by assumption : "memchr" = "snprintf" ∨ "memchr" = "vsnprintf") (by decide)
  all_goals exact absurd hfn (by decide)

theorem memchr_fnValid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}
    (hnfn : prog.fns "memchr" = none)
    (hok : ∀ args m os ret m' os', ext "memchr" args m os (.ok ret m' os') →
      Libc.ExtOk "memchr" args m os ret m' os')
    (hub : ∀ args m os, ext "memchr" args m os .ub →
      ¬ ∃ ret m' os', Libc.ExtOk "memchr" args m os ret m' os') (n : Nat) :
    FnValid prog cfg ext G n "memchr" (memchrSpec prog.tags) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre hro hH _ hk
  obtain ⟨⟨c, rfl, ho0, hfit⟩, hl⟩ := hpre
  obtain ⟨blk, hF, harr⟩ := hro
  have hb := hH.2 g.b blk (.inr hF)
  have hsz : g.len ≤ blk.size := by
    have h1 := harr.1; simpa [IntKind.bytes, IntKind.bits] using h1
  have hbytesAll : ∀ i, i < g.n.toNat → ∃ u : UInt8, blk.bytes (g.o.toNat + i) = .byte u :=
    fun i hi => arrBlk_byte_at harr (by omega)
  obtain ⟨ret0, hmem0, hspec0⟩ := memchrStep_of_bytes hb ho0 (by omega) hbytesAll
    (target := UInt8.ofNat (c.toNat % 256))
  have hbvN : BitVec.ofNat 64 g.n.toNat = g.n := by
    apply BitVec.eq_of_toNat_eq; simp
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact hub _ m os hbad ⟨ret0, m, os, by
      simpa [hbvN] using Libc.ExtOk.memchr_ok g.b (Int64.ofInt g.o) c g.n.toNat ret0 m os hmem0⟩
  · intro ret m' os' hext
    obtain ⟨rfl, rfl, hmem'⟩ := extOk_memchr_inv' (hok _ _ _ _ _ _ hext) rfl rfl
    rw [hmem0] at hmem'; cases hmem'
    refine hk _ _ _ h ⟨?_, hl⟩ hH
    rcases hspec0 with rfl | ⟨j, hjlt, hptr, _⟩
    · exact .inl rfl
    · exact .inr ⟨j, hptr, hjlt⟩

end Libpsl.Proof.Psl
