import Zlib.Proof.DeflateMainGzXE

/-!
# `deflate()` — `DeflateXFull` at the gz-state and trailer returns (`Zlib.Proof.DeflateMainTrlXFull`)

The return posts (`DeflatePostWCL`, at `m3`) and the extra clauses (`DeflateXExtra`, at `m3`) give `DeflateXFull` at the
entry memory `m` through the owner's `last_flush` lift (`dmXC_lift_lf`, `DeflateXC.toX`).
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- `DeflateXExtra` moves from `m3` to `m` (it reads only the returned memory). -/
theorem dmtXE_lift {prog : Prog} {gEnv : Env} {m m3 m' : Mem} {ret : Val} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hx : DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] ret m') :
    DeflateMain.DeflateXExtra prog gEnv m [.ptr sb soff, .int .i32 flush] ret m' := by
  refine ⟨fun sb2 soff2 fl r2 dw2 aO' ha hr hr2 hi => ?_, fun sb2 soff2 fl r2 dw2 ha hr hr2 hf hi => ?_,
    fun r2 hr hr2 sb2 soff2 fl dw2 sn ha hi => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hx.1 _ _ _ _ _ aO' rfl hr hr2 hinv3
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hx.2.1 _ _ _ _ _ rfl hr hr2 hf hinv3
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv hi; subst e
    exact hx.2.2 r2 hr hr2 _ _ _ _ sn rfl hinv3

/-- At any return: the existing post and `DeflateXExtra` give `DeflateXFull` at the entry memory. -/
theorem dmtXFull_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m3 m' : Mem} {os os' : OSState}
    {ret : Val} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (f0 : 0 ≤ flush.toInt)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hS : m3.blocks sb = m.blocks sb)
    (hTF : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (hlf : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf)
    (hfact : ∀ sb' soff' (fl : BitVec IntKind.i32.bits) dw',
      [Val.ptr sb soff, .int .i32 flush] = [.ptr sb' soff', .int .i32 fl] →
      DeflateStateInv prog.tags gEnv m (.ptr sb' soff') dw' →
      readIntField? prog.tags m (.ptr dw'.stBid 0) "internal_state" "status" = some 666 → fl.toInt = 4)
    (hpost : DeflatePostWCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] ret m' os')
    (hxe : DeflateMain.DeflateXExtra prog gEnv m3 [.ptr sb soff, .int .i32 flush] ret m') :
    DeflateMain.DeflateXFull prog gEnv m [.ptr sb soff, .int .i32 flush] ret m' :=
  ⟨DeflateXC.toX hfact (dmXC_lift_lf f0 hinv hinv3 hS hTF hlf3 hlf hpost.2),
    dmtXE_lift hinv hinv3 hxe⟩

/-- Trailer, `return Z_OK` (`flush != Z_FINISH`) / `return Z_STREAM_END` (`wrap <= 0`): `DeflateXFull`. -/
theorem dmtXFull_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (r : BitVec IntKind.i32.bits) (f0 : 0 ≤ flush.toInt)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hS : m3.blocks sb = m.blocks sb)
    (hTF : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (hlf : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf)
    (hfact : ∀ sb' soff' (fl : BitVec IntKind.i32.bits) dw',
      [Val.ptr sb soff, .int .i32 flush] = [.ptr sb' soff', .int .i32 fl] →
      DeflateStateInv prog.tags gEnv m (.ptr sb' soff') dw' →
      readIntField? prog.tags m (.ptr dw'.stBid 0) "internal_state" "status" = some 666 → fl.toInt = 4)
    (hd : DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf)
    (hdr : dmtDrain prog mm sb soff)
    (hA3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0)
    (hr : r.toInt = 0 → flush.toInt ≠ 4)
    (hff : DMTrlFinFlush prog m3 flush dw) (hsr : DMTrlSymRest prog mm dw) :
    DeflateMain.DeflateXFull prog gEnv m [.ptr sb soff, .int .i32 flush] (.int .i32 r) mm :=
  dmtXFull_of f0 hinv hinv3 hS hTF hlf3 hlf hfact (dmt_post_ret r hd hdr hA3 hr f0).1 (dmtXE_ret r hinv3 f0 hd hff hsr)

end Zlib.Proof.DeflateMainTrl
