import Zlib.Proof.DeflateMainSpec
import Zlib.Proof.DeflateMainBoundary

/-!
# `deflate()` — the three extra consumer clauses (`Zlib.Proof.DeflateMainXExtra`)

Corrections 28, 29, 30 of `DeflateMainTop` as Lean definitions, for the spec pass to add to the frozen
`DeflateX` (`DeflateX ∧ DeflateXExtra`).  They are not yet a conjunct of `DeflateX` itself: `DeflateX` sits in
the return continuation `dmKBCL` of every return path, and the gzip-state and trailer proofs (second agent's
`DeflateMainGz*` / `DeflateMainTrl*`, imported by this chain) build `DeflatePostWCL` by anonymous constructors,
so adding a conjunct in place breaks every file of the chain until all return paths establish it.
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- 28 (gzwrite): a call that does not return `Z_STREAM_ERROR` and leaves output space has not left
`last_flush = -1`. -/
def DeflateLastFlushOut (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush r : BitVec IntKind.i32.bits) dw aO',
    args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r → r.toInt ≠ -2 →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' ≠ 0 →
    readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" ≠ some (-1)

/-- 29 (gzwrite): a call with `flush ≠ Z_FINISH` that does not return `Z_STREAM_ERROR` does not leave
`FINISH_STATE`. -/
def DeflateNotFinishState (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush r : BitVec IntKind.i32.bits) dw,
    args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r → r.toInt ≠ -2 → flush.toInt ≠ 4 →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666

/-- 30 (`deflateParams` P2): at exit, tallied symbols imply `block_start < strstart`. -/
def DeflateSymNextRest (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ sb soff (flush r : BitVec IntKind.i32.bits) dw sn,
    args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r → r.toInt ≠ -2 →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn ≠ 0 →
    ∃ bs ss, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ bs < ss

/-- The extra consumer clauses (28–30). -/
def DeflateXExtra (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  DeflateLastFlushOut prog gEnv m args ret m' ∧ DeflateNotFinishState prog gEnv m args ret m' ∧
    DeflateSymNextRest prog gEnv m args ret m'

/-- The consumer clauses as the spec pass should freeze them. -/
def DeflateXFull (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  DeflateX prog gEnv m args ret m' ∧ DeflateXExtra prog gEnv m args ret m'


/-- Trailer-entry fact (second agent's request): `FINISH_STATE` at `m3` only under `Z_FINISH`. -/
def DMTrlFinFlush (prog : Prog) (m3 : Mem) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) : Prop :=
  readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 666 → flush.toInt = 4

/-- Trailer-entry fact (second agent's request): the `sym_next` rest clause at the trailer entry `mm`. -/
def DMTrlSymRest (prog : Prog) (mm : Mem) (dw : DeflateWitness) : Prop :=
  ∀ sn, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn ≠ 0 →
    ∃ bs ss, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ bs < ss

/-- `DMTrlPre` with the two trailer-entry facts (to replace `DMTrlPre` in the dispatch / trailer interface at the
`DeflateX` flip; not appended in place because `dmt_extra_of` reads `DMTrlPre`'s last conjunct by position). -/
def DMTrlPreX (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧ DMTrlFinFlush prog m3 flush dw ∧ DMTrlSymRest prog mm dw

end Zlib.Proof.DeflateMain
