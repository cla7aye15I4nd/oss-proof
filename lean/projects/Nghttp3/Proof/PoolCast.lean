import Nghttp3.Code.lib.«nghttp3_balloc.c»
import C99.Proof.LP64
import C99.Proof.WP
import Nghttp3.Proof.PoolAlignment

namespace Nghttp3.Proof.PoolAlignment

open C99 C99.Sem C99.Proof Machine Nghttp3.Pool

/-- The target casts the computed address back into the original block at the proven offset. -/
theorem payload_recover (prog : Prog) (m : Mem) (b : BlockId) (blk : Block)
    (live : m.blocks b = some blk) (header : BitVec 64) (len : Nat)
    (room : header.toNat + 15 + len ≤ blk.size) (positive : 0 < header.toNat)
    (fits : blk.baseAddr.toNat + header.toNat + 15 < 2^64)
    (ctx : ExprCtx) (mods : ModSet) (env : Env) (blks : List BlockId) (os : OSState)
    (k : Cont) (fs : List ExprFrame) :
    let addr := payloadAddress blk.baseAddr.toBitVec header
    let dst := CTy.ptr (.typedef "uint8_t" (.int .u8))
    let st es := RunState.running (.expr es ctx mods) env blks m os k
    LP64.recover prog (.result b) (st (.ret (.rval (.int .u64 addr) (.int .u64)) (.lp64PtrCastF dst :: fs))) =
      some (st (.ret (.rval (.ptr b (Int64.ofNat (addr.toNat - blk.baseAddr.toNat))) dst) fs)) := by
  let addr := payloadAddress blk.baseAddr.toBitVec header
  let d := addr.toNat - blk.baseAddr.toNat
  have bounds := payload_bounds blk.baseAddr.toBitVec header fits
  have lo : blk.baseAddr.toNat + header.toNat ≤ addr.toNat := bounds.2.1
  have hi : addr.toNat ≤ blk.baseAddr.toNat + header.toNat + 15 := bounds.2.2
  have dfits : d ≤ blk.size := by dsimp [d]; omega
  have off : (Int64.ofNat d).toInt = (d : Int) := Int64.toInt_ofNat_of_lt (by
    have := blk.sizeLt; change blk.size < 2^63 at this; omega)
  have al : Mem.isAligned blk (Int64.ofNat d) 1 = true := by simp [Mem.isAligned, off, Nat.mod_one]
  have baseLe : blk.baseAddr.toNat ≤ addr.toNat := by omega
  have addrPos : addr.toNat ≠ 0 := by omega
  have inblk : LP64.inBlock m b (UInt64.ofBitVec addr) 1 = some (.ptr b (Int64.ofNat d)) := by
    unfold LP64.inBlock
    rw [live]
    change (do
      guard (blk.baseAddr.toNat ≤ addr.toNat)
      guard (d ≤ blk.size)
      guard (Mem.isAligned blk (Int64.ofNat d) 1)
      pure (Val.ptr b (Int64.ofNat d)) : Option Val) = _
    simp [guard, baseLe, dfits, al]
  have alignment : max 1 (alignofTy prog.tags (.typedef "uint8_t" (.int .u8))) = 1 := by
    simp [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]
  dsimp only
  change LP64.recover _ _ (.running (.expr (.ret (.rval (.int .u64 addr) _) _) _ _) _ _ _ _ _) = _
  simp only [LP64.recover, CTy.unqual, alignment, inblk, guard]
  split <;> first | rfl | contradiction

private theorem unsigned_add (cfg : PointerConfig) (tags : TypeEnv) (m : Mem) (x y : BitVec 64) :
    applyBinary cfg tags m .add (.int .u64 x) (.typedef "uintptr_t" (.int .u64)) (.int .u64 y) (.int .u64) =
      some (.int .u64 (x + y), .int .u64) := by
  change some (Val.int .u64 (BitVec.ofInt 64
    ((BitVec.ofInt 64 x.toNat).toNat + ((BitVec.ofInt 64 y.toNat).toNat : Int))), _) = _
  simp [BitVec.ofInt_add] <;> rfl

private theorem add_fifteen (cfg : PointerConfig) (tags : TypeEnv) (m : Mem) (x : BitVec 64) :
    applyBinary cfg tags m .add (.int .u64 x) (.int .u64) (.int .u32 (15 : BitVec 32)) (.int .u32) =
      some (.int .u64 (x + (15 : BitVec 64)), .int .u64) := by
  change some (Val.int .u64 (BitVec.ofInt 64 ((BitVec.ofInt 64 x.toNat).toNat + (15 : Int))), _) = _
  simp [BitVec.ofInt_add] <;> rfl

private theorem unsigned_mask (cfg : PointerConfig) (tags : TypeEnv) (m : Mem) (x y : BitVec 64) :
    applyBinary cfg tags m .bitAnd (.int .u64 x) (.int .u64) (.int .u64 y) (.int .u64) =
      some (.int .u64 (x &&& y), .int .u64) := by
  change some (Val.int .u64 (BitVec.ofInt 64 x.toNat &&& BitVec.ofInt 64 y.toNat), _) = _
  simp <;> rfl

/-- The common operand of the annotated and unannotated source casts. -/
private def addressOperand : CExpr :=
  match payloadExpr with
  | .lp64PtrCast _ e => e
  | e => e

private theorem address_steps (prog : Prog) (cfg : PointerConfig) (m : Mem)
    (b slot : BlockId) (blk : Block) (live : m.blocks b = some blk)
    (pty : CTy) (ctx : ExprCtx) (mods : ModSet) (env : Env)
    (blks : List BlockId) (os : OSState) (k : Cont) (fs : List ExprFrame)
    (lookup : env.lookup "p" = some (slot, pty))
    (readable : readPlace prog.tags m mods .rval slot 0 pty = some (.rval (.ptr b 0) pty))
    (headerSize : sizeofTy prog.tags (.typedef "nghttp3_memblock_hd" (.structTy "nghttp3_memblock_hd")) = 8) :
    let addr := payloadAddress blk.baseAddr.toBitVec 8
    let st es := RunState.running (.expr es ctx mods) env blks m os k
    LP64.runSteps? prog cfg 22 (st (.eval .rval addressOperand fs), .untracked) =
      some (st (.ret (.rval (.int .u64 addr) (.int .u64)) fs), .result b) := by
  have expose : castVal m (.typedef "uintptr_t" (.int .u64)) (.ptr b 0) =
      some (.int .u64 blk.baseAddr.toBitVec) := by
    change (m.addrOf b 0).map _ = _
    simp [Mem.addrOf, live]
    congr 1
    change BitVec.ofNat 64 blk.baseAddr.toBitVec.toNat = _
    simp
  dsimp only
  simp only [LP64.runSteps?, LP64.detStep?, addressOperand, payloadExpr, LP64.recover.eq_def, stepDet.eq_def, stepExprPure.eq_def,
    lookup, readable, expose, headerSize, Option.bind_some, Option.map_some,
    unsigned_add, add_fifteen, ofIntCast,
    show BitVec.ofInt IntKind.u32.bits 15 = (15 : BitVec 32) from rfl,
    show castVal m (.typedef "uintptr_t" (.int .u64)) (.int .u32 (15 : BitVec 32)) = some (.int .u64 (15 : BitVec 64)) from rfl,
    show evalUnary .bitNot (.int .u64 (15 : BitVec 64)) = some (.int .u64 (~~~(15 : BitVec 64)), .int .u64) from rfl]
  rw (config := {transparency := .all}) [unsigned_mask]
  simp [LP64.advance.eq_def, LP64.constantOperand, CTy.intKind?, CTy.unqual, payloadAddress]

/-- Every execution of the annotated expression has 24 defined steps and returns the
aligned pointer in the original allocation. The enclosing continuation starts at the endpoint. -/
theorem payload_expression (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (m : Mem)
    (b slot : BlockId) (blk : Block) (live : m.blocks b = some blk)
    (pty : CTy) (len : Nat) (ctx : ExprCtx) (mods : ModSet) (env : Env)
    (blks : List BlockId) (os : OSState) (k : Cont) (fs : List ExprFrame)
    (lookup : env.lookup "p" = some (slot, pty))
    (readable : readPlace prog.tags m mods .rval slot 0 pty = some (.rval (.ptr b 0) pty))
    (headerSize : sizeofTy prog.tags (.typedef "nghttp3_memblock_hd" (.structTy "nghttp3_memblock_hd")) = 8)
    (room : 8 + 15 + len ≤ blk.size) (fits : blk.baseAddr.toNat + 8 + 15 < 2^64) :
    let addr := payloadAddress blk.baseAddr.toBitVec 8
    let dst := CTy.ptr (.typedef "uint8_t" (.int .u8))
    let st es := RunState.running (.expr es ctx mods) env blks m os k
    LP64.SafeSteps prog cfg ext
      (st (.ret (.rval (.ptr b (Int64.ofNat (addr.toNat - blk.baseAddr.toNat))) dst) fs), .untracked)
      24 (st (.eval .rval payloadExpr fs), .untracked) := by
  dsimp only
  let dst := CTy.ptr (.typedef "uint8_t" (.int .u8))
  have operandSteps := address_steps prog cfg m b slot blk live pty ctx mods env blks os k
    (.lp64PtrCastF dst :: fs) lookup readable headerSize
  have recover := payload_recover prog m b blk live 8 len room (by decide) fits ctx mods env blks os k fs
  have finish := LP64.runSteps_snoc operandSteps (LP64.detStep_of_recover cfg recover)
  exact LP64.runSteps_safe 24 (LP64.runSteps_cons rfl finish) Bool.false_ne_true

/-- Removing the source annotation reaches UB on the final cast, even when the target
tracks the same live block through the identical operand. -/
theorem payload_unmarked_ub (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (m : Mem)
    (b slot : BlockId) (blk : Block) (live : m.blocks b = some blk)
    (pty : CTy) (ctx : ExprCtx) (mods : ModSet) (env : Env)
    (blks : List BlockId) (os : OSState) (k : Cont) (fs : List ExprFrame)
    (lookup : env.lookup "p" = some (slot, pty))
    (readable : readPlace prog.tags m mods .rval slot 0 pty = some (.rval (.ptr b 0) pty))
    (headerSize : sizeofTy prog.tags (.typedef "nghttp3_memblock_hd" (.structTy "nghttp3_memblock_hd")) = 8)
    (fits : blk.baseAddr.toNat + 8 + 15 < 2^64) :
    let dst := CTy.ptr (.typedef "uint8_t" (.int .u8))
    let st es := RunState.running (.expr es ctx mods) env blks m os k
    LP64.Reaches prog cfg ext (st (.eval .rval (.cast dst addressOperand) fs)) .ub := by
  dsimp only
  let dst := CTy.ptr (.typedef "uint8_t" (.int .u8))
  have operandSteps := address_steps prog cfg m b slot blk live pty ctx mods env blks os k
    (.castF dst :: fs) lookup readable headerSize
  have rejected := payload_cast m blk.baseAddr.toBitVec 8 (by decide) fits
  refine ⟨_, .tail (star_head (.ordinary rfl (.det rfl)) (LP64.runSteps_sound 22 operandSteps)) (.ordinary rfl (.det_ub ?_))⟩
  change ((castVal m (.ptr (.int .u8)) (.int .u64 (payloadAddress _ _))).map _).map _ = none
  rw [rejected]
  rfl

end Nghttp3.Proof.PoolAlignment
