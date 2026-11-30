-- asm-unit: openssl crypto/x86_64cpuid.pl OPENSSL_cleanse
import C99.Ownership
import X86_64

/-!
# Pinned OpenSSL `OPENSSL_cleanse` x86-64 Assembly (`OpenSSL.Cleanse`)

1-to-1 encoding of `OPENSSL_cleanse(void *ptr, size_t len)` from OpenSSL
(`crypto/x86_64cpuid.pl`),
as an ELF assembly translation unit.
-/

namespace OpenSSL

open C99 X86_64 X86_64.ABI

/-- Exact ELF x86-64 instruction stream for `OPENSSL_cleanse` from
`openssl@d94024ff` (`crypto/x86_64cpuid.pl`). -/
def opensslCleanseFn : AsmFn where
  name := "OPENSSL_cleanse"
  isGlobal := true
  align := some 16
  emitCfi := true
  items := [
    .instr .endbr64,
    .instr (.xor64 .rax .rax),
    .instr (.cmpImm64 15 .rsi),
    .instr (.jae ".Lot"),
    .instr (.cmpImm64 0 .rsi),
    .instr (.je ".Lret"),
    .label ".Little",
    .instr (.movStore8 .al .rdi 0),
    .instr (.subImm64 1 .rsi),
    .instr (.lea 1 .rdi .rdi),
    .instr (.jnz ".Little"),
    .label ".Lret",
    .instr (.ret true),
    .align 16,
    .label ".Lot",
    .instr (.testImm64 7 .rdi),
    .instr (.jz ".Laligned"),
    .instr (.movStore8 .al .rdi 0),
    .instr (.lea (-1) .rsi .rsi),
    .instr (.lea 1 .rdi .rdi),
    .instr (.jmp ".Lot"),
    .label ".Laligned",
    .instr (.movStore64 .rax .rdi 0),
    .instr (.lea (-8) .rsi .rsi),
    .instr (.testImm64 (-8) .rsi),
    .instr (.lea 8 .rdi .rdi),
    .instr (.jnz ".Laligned"),
    .instr (.cmpImm64 0 .rsi),
    .instr (.jne ".Little"),
    .instr (.ret true)
  ]

def opensslCleanseTU : AsmTU where
  fileName := "openssl_cleanse.s"
  fns := [opensslCleanseFn]

def opensslAsmProg : AsmProg :=
  AsmProg.ofTUs [opensslCleanseTU]

open Spec

def opensslCleanseSig : FnSig :=
  (.void, [.ptr .void, .int .u64], false)

/-- All `len` bytes in `[b + off, b + off + len)` are zeroed (`MemByte.byte 0`),
with all other blocks and all other offsets in `b` unchanged. -/
def ZeroedRange (m m' : Mem) (p : Val) (len : Nat) : Prop :=
  if len = 0 then m' = m
  else
    ∃ b off blk blk',
      p = .ptr b off ∧
      m.blocks b = some blk ∧
      m'.blocks b = some blk' ∧
      blk'.size = blk.size ∧
      blk'.align = blk.align ∧
      blk'.perm = blk.perm ∧
      blk'.kind = blk.kind ∧
      blk'.baseAddr = blk.baseAddr ∧
      (∀ i < len, blk'.bytes (off.toInt.toNat + i) = .byte 0) ∧
      (∀ i, ¬ (off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + len) → blk'.bytes i = blk.bytes i) ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x)

def opensslCleanseContract : AsmContract where
  fnName := "OPENSSL_cleanse"
  retTy := .void
  paramTys := [.ptr .void, .int .u64]
  pre := fun m args =>
    ∃ (ptr : Val) (len : BitVec 64),
      args = [ptr, .int .u64 len] ∧
      (len.toNat = 0 ∨ Writable m ptr len.toNat)
  modSet := fun _ args b =>
    ∃ (ptr : Val) (len : BitVec 64),
      args = [ptr, .int .u64 len] ∧ len.toNat > 0 ∧ PtrBlock ptr = some b
  post := fun m args ret m' =>
    ret = .void ∧
    ∃ (ptr : Val) (len : BitVec 64),
      args = [ptr, .int .u64 len] ∧
      ZeroedRange m m' ptr len.toNat ∧
      FramePreserved m m' (fun b => len.toNat > 0 ∧ PtrBlock ptr = some b) ∧
      NoHeapLeak m m' EmptySet

end OpenSSL
