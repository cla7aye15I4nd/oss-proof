import Zlib.Proof.Trees.Flush.Block.Top
import Zlib.Proof.Trees.Flush.Block.StoredNeg

/-!
# `_tr_flush_block`: the arm choice for `level > 0` and `trFlushBlockSpec` (`Zlib.Proof.TreesFlushBlockArmPos`)

HAND-OFF: superseded. The current hand-off note and top-level theorem (`trFlushBlockSpecDyn`)
are in `Zlib.Proof.TreesFlushBlockFinal2`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def tfbSL4 (storedLen : BV64) : BV64 :=
  storedLen + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 4).toInt

/-- Evaluation of `stored_len + 4 <= opt_lenb && buf != (char *)0`. -/
theorem tfb_if3_split {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m4 : Mem} {os : OSState} {st : BlockId} {bufPtr : Val} {storedLen : BV64} {last bv : BV32} {olb slb : BV64}
    (hbt : bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff)
    (hT : ∀ pb poff, bufPtr = .ptr pb poff → (tfbSL4 storedLen).toNat ≤ olb.toNat →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bv olb slb, stack := [], mem := m4, os := os } tfbThen3)
    (hE : (bufPtr = .null ∨ ¬ (tfbSL4 storedLen).toNat ≤ olb.toNat) →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bv olb slb, stack := [], mem := m4, os := os } tfbElse3) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bv olb slb, stack := [], mem := m4, os := os } tfbIf3 := by
  rw [tfbIf3_eq]
  rcases hbt with rfl | ⟨pb, poff, rfl⟩
  · have hE' := hE (Or.inl rfl)
    dsimp only [tfbRegsMin, tfbParamRegs] at hE' ⊢
    vc_steps
    exact ⟨fun _ => ⟨fun h0 => absurd rfl h0, fun _ => ⟨fun h0 => absurd rfl h0, fun _ => hE'⟩⟩,
      fun _ => ⟨fun h0 => absurd rfl h0, fun _ => hE'⟩⟩
  · have hT' := hT pb poff rfl
    have hE' := fun hn => hE (Or.inr hn)
    dsimp only [tfbRegsMin, tfbParamRegs] at hT' hE' ⊢
    vc_steps
    refine ⟨fun hc => ⟨fun _ => ⟨fun _ => ?_, fun h1 => absurd (by decide) h1⟩, fun h1 => absurd (by decide) h1⟩,
      fun hc => ⟨fun h0 => absurd rfl h0, fun _ => ?_⟩⟩
    · split at hc
      · rename_i hd; exact hT' (Int.ofNat_le.mp (of_decide_eq_true hd))
      · exact absurd rfl hc
    · split at hc
      · exact absurd (by decide) hc
      · rename_i hd; exact hE' (fun hle => hd (decide_eq_true (Int.ofNat_le.mpr hle)))

/-- The facts of `TfbJ0pos` (without the state equation). -/
def TfbPosW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (dw : DeflateWitness)
    (sb : BlockId) (soff : Int64) (dwI : DeflateWitness) (m1 m2 m3 m4 : Mem) (bv : BV32)
    (litBuf n : Nat) (pblk : Block) (ol sl : BV64) (stg : BV32) (olb : BV64) : Prop :=
  dwI.stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dwI ∧
    TfbDtEff prog.tags m m1 sb soff ∧ TfbSymFacts prog.tags m1 dwI litBuf n pblk ∧
    BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os ∧
    BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os ∧
    TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os ∧
    readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "opt_len" = some (.int .u64 ol) ∧
    readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "static_len" = some (.int .u64 sl) ∧
    readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strategy" = some (.int .i32 stg) ∧
    (olb = tfbLenb sl ∨ olb = tfbLenb ol) ∧
    ((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4 → olb = tfbLenb sl) ∧
    (¬((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4) → olb = tfbLenb ol) ∧
    (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl)

/-- Remaining stage (iii) obligation: the stored arm when `level > 0`. -/
def TfbStoredPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb (pb : BlockId) (poff : Int64),
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    bufPtr = .ptr pb poff → (tfbSL4 storedLen).toNat ≤ olb.toNat →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
      { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }
      tfbThen3

/-- Remaining stages (iv)-(v) obligation: the static / dynamic arms when `level > 0`. -/
def TfbElsePosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb,
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    (bufPtr = .null ∨ ¬ (tfbSL4 storedLen).toNat ≤ olb.toNat) →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
      { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }
      tfbElse3

theorem tfb_armPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hS : TfbStoredPosObl h userExt) (hE : TfbElsePosObl h userExt) :
    TfbArmPosObl h userExt (TfbJ0pos prog gEnv m0 os0) := by
  intro m os dw bufPtr storedLen last s hpre hbt hJ
  rcases hJ with ⟨sb, soff, dwI, m1, m2, m3, m4, bv, litBuf, n, pblk, ol, sl, stg, olb,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, rfl⟩
  exact tfb_if3_split h userExt _ hbt
    (fun pb poff hp hle => hS m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb
      pb poff hpre ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ hp hle)
    (fun hc => hE m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb
      hpre ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ hc)

/-- **`_tr_flush_block`.** Remaining hypotheses: `HdrSmallObl` (mathematical), and the `level > 0`
arms `TfbStoredPosObl` / `TfbElsePosObl`. -/
noncomputable def trFlushBlockSpec_ofObls {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : HdrSmallObl) (hS : TfbStoredPosObl h userExt) (hE : TfbElsePosObl h userExt) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpec_ofArm h userExt hHdrSmall (tfb_armPos h userExt hS hE)

end Zlib.Proof.TreesFlushBlock
