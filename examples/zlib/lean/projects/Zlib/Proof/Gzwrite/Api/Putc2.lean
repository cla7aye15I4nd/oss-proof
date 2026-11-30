import Zlib.Proof.Gzwrite.Api.Putc
import Zlib.Proof.Gzwrite.Api.ZeroIf
import Zlib.Proof.Gzwrite.Api.Spec

/-! # `gzputc` with the `buf[1]` stack slot, segment 2 (`Zlib.Proof.GzwriteApiPutc2`)

The prefix after the stack slot: the two declarations, `file == NULL`, `state = (gz_statep)file`,
`strm = &(state->strm)`, the mode / error test, `gz_error(state, Z_OK, NULL)`, the `gz_zero` exit, all at the
allocated memory `mA` (`GzwaPre` lifted by `gzwaPre_mono`).  Every return goes through `gzwa_putc_ret`: a
`GzwaPost` from a memory `mS` with the slot (`StackSlotExt [bid] m mS`) gives the caller's post on
`mX.freeStack [bid]` (`gzwaPost_drop`).  Continuation: `GzwaPutcSzHyp` (the `size` fast path and the
`gz_write(state, buf, 1)` path). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwa_stackSlotExt_allocAt {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {sz al : Nat} {base : UInt64} {init : Nat → MemByte}
    (hsz : sz < ptrDiffLimit) (hal : 0 < al) (hba : base.toNat % al = 0) :
    StackSlotExt [bid] m (allocAt m bid hle sz al .rw .stack base init hsz hal hba) where
  next_le := Nat.le_trans hle (Nat.le_succ _)
  abs_clean := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b; exact m.fresh bid hle
  agree := fun b hb => by
    simp only [List.mem_singleton] at hb
    exact allocAt_blocks_ne m bid hle sz al .rw .stack base init hsz hal hba hb
  lt_next := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b; exact Nat.lt_succ_self bid
  is_stack := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b
    exact ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩

theorem gzwa_freeStack_singleton {m : Mem} {bid : BlockId}
    (hstk : ∃ blk, m.blocks bid = some blk ∧ blk.kind = .stack) :
    m.freeStack [bid] = dropBlks m [bid] := by
  obtain ⟨blk, hb, hk⟩ := hstk
  rcases m with ⟨blocks, nextBlock, fresh⟩
  simp only [Mem.freeStack, dropBlks] at hb ⊢
  congr 1; funext b
  by_cases h : b = bid
  · subst h; simp [hb, hk]
  · simp [h]

/-- A return of `gzputc` from a memory with the slot. -/
theorem gzwa_putc_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {file : Val} {c : BitVec 32} {k : ContPost} {bid : BlockId}
    (hpre : GzwaPre prog gEnv m0 os0 0 GzwaExtraI32 m os [file, .int .i32 c])
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzputc (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [file, .int .i32 c]).onReturn)
    {mS mX : Mem} {osX : OSState} {v : Val} (hslot : StackSlotExt [bid] m mS)
    (hpo : GzwaPost prog gEnv m0 os0 0 GzwaRetI32 mS os [file, .int .i32 c] v mX osX) :
    k.onReturn v (mX.freeStack [bid]) osX := by
  have hstk := (gzwaPost_stack hslot hpre hpo).2.1
  obtain ⟨blk, hb, hkd⟩ := hslot.is_stack bid (.head _)
  rw [gzwa_freeStack_singleton ⟨blk, hstk bid (.head _) blk hb hkd, hkd⟩, hk]
  exact gzwaPost_drop hslot hpre hpo

end Zlib.Proof.GzwriteApi
