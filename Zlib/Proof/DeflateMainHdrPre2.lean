import Zlib.Proof.DeflateMainMid

/-!
# `deflate()` — strengthened gzip-state entry (`Zlib.Proof.DeflateMainHdrPre2`), findings Z7 / Z9

`DMGzPre2` = `DMGzPre` ∧ `sym_next = 0` (Z7) ∧ `dmGzIdx` (Z9: a NULL `extra` / `name` met in a resumed
`EXTRA_STATE` / `NAME_STATE` has `gzindex = 0`, as the public contract requires). `DMGzStates2` is `DMGzStates`
with entry `DMGzPre2`; `dmGzStates_of2pre` recovers `DMGzStates` from it and the two entry gaps, which are the
frozen-spec corrections 26 (invariant: header status ⇒ `sym_next = 0`) and 27 (`DeflatePre` must keep the
contract's NULL-field `gzindex = 0` clauses).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Z9: in a resumed `EXTRA_STATE` with NULL `extra`, or `NAME_STATE` with NULL `name`, `gzindex = 0`. -/
def dmGzIdx (prog : Prog) (mm : Mem) (dw : DeflateWitness) : Prop :=
  ∀ status gzidx hd,
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some status →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" = some gzidx →
    readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd →
    (status = 69 → readField? prog.tags mm hd "gz_header_s" "extra" = some .null → gzidx = 0) ∧
    (status = 73 → readField? prog.tags mm hd "gz_header_s" "name" = some .null → gzidx = 0)

def DMGzPre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMGzPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  (∀ s, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some s → s < 113 →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) ∧
  dmGzIdx prog mm dw

/-- `DMGzStates` with the strengthened entry `DMGzPre2`. -/
def DMGzStates2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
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
    ∀ mm, DMGzPre2 prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMDispPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) dmGzStmts

/-- Entry gap Z7 (correction 26): `sym_next = 0` in the gzip header states. -/
def DMGzGapZ7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m3 mm os sb soff flush dw lf, DMGzPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    ∀ s, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some s → s < 113 →
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0

/-- Entry gap Z9 (correction 27): the contract's NULL-field `gzindex = 0` clauses at the gzip-state entry. -/
def DMGzGapZ9 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m3 mm os sb soff flush dw lf, DMGzPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf → dmGzIdx prog mm dw

theorem dmGzStates_of2pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g7 : DMGzGapZ7 prog gEnv m0 os0) (g9 : DMGzGapZ9 prog gEnv m0 os0) (hs : DMGzStates2 h userExt B) :
    DMGzStates h userExt B :=
  fun m mc m3 os sb soff flush st lf hpre hx f0 f5 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hp =>
    hs m mc m3 os sb soff flush st lf hpre hx f0 f5 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm
      ⟨hp, g7 _ _ _ _ _ _ _ _ hp, g9 _ _ _ _ _ _ _ _ hp⟩

end Zlib.Proof
