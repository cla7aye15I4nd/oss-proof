import Zlib.Proof.DeflateMainBusy

/-!
# `deflate()` — boundary predicates of the body after the INIT_STATE block (`Zlib.Proof.DeflateMainBoundary`)

See `DeflateMainMid` for the split. These definitions are the interface for the gzip-state, dispatch and trailer
parts; keep them stable.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def dmS (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int) (mm : Mem)
    (os : OSState) : SymState :=
  { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := mm, os := os }

/-- Accumulated-effect predicate at a boundary (see the module doc). -/
def DMMid (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) mm os ∧
  DeflateProgressG prog gEnv m3 [.ptr sb soff, .int .i32 flush] mm ∧
  DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw ∧
  DMExtra prog gEnv m0 mm [.ptr sb soff, .int .i32 flush] ∧
  readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt ∧
  (readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 → lf = flush.toInt →
    flush.toInt ≠ 4 → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 → False) ∧
  (readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
    readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 666)

def DMGzPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" ≠ some 42

def DMDispPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  (readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∧
  readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 ∧
  readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0

def DMTrlPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  (readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∧
  (flush.toInt = 4 → readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∧
  (∀ aI aI' aO aO' wrap0,
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
    readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
    readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap0 → wrap0 ≠ 0 →
    readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
    flush.toInt < 4 → (0 < aI ∨ flush.toInt ≠ 0) →
    readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666 → aI' < aI ∨ aO' < aO) ∧
  (flush.toInt = 0 → ∀ aI' aO',
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 → aI' = 0) ∧
  (∀ aO' p', readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some p' → p' = 0)

/-- Named hypothesis (pure assembly): when the INIT_STATE block is skipped (`status ≠ INIT_STATE` at `m5`), the
memory after the leading block and the BUSY write satisfies the gzip-states entry predicate. -/
def DMMidOf5 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" ≠ some 42 →
    DMGzPre prog gEnv m0 os0 m3 m5 os sb soff flush dw lf

end Zlib.Proof
