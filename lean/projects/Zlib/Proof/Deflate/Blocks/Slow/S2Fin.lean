import Zlib.Proof.Deflate.Blocks.Slow.TFOf
import Zlib.Proof.Deflate.Blocks.Slow.S2Top
import Zlib.Proof.Deflate.Blocks.Slow.S2H
import Zlib.Proof.Deflate.Blocks.Slow.R1

/-!
# `deflate_slow` with obligation 1 discharged (`Zlib.Proof.DeflateBlocksSlowS2Fin`)

`dbTF_deflateSlowSpec` with `hFlO` discharged by `dbS2_prevFlushObl2_holds`; the remaining hypothesis is the
lazy-literal arm's `dbQ1_MaContObl`.
-/

namespace Zlib.Proof.DeflateBlocks

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof
open Zlib.Proof.TreesTallyDetect

noncomputable def dbS2_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hMaC : dbQ1_MaContObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbTF_deflateSlowSpecOf h userExt (dbS2_prevFlushObl2_holds h) hMaC

/-- The lazy-literal arm's flush branch after the two (relaxed) callee posts: `block_start = strstart`,
`strstart++; lookahead--`, the `avail_out == 0` return and the loop re-entry (B(ii)). -/
def dbS2_MaFlushRestObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → ¬ (3 ≤ ml ∧ ml6 ≤ ml) → ma6 ≠ 0 →
    dbG7_LmDist prog m m6 stBid ss ml ml6 →
    ∀ (dw : DeflateWitness) (sn se ss6 look6 : Nat), dw.stBid = stBid → dbQ1_MaFacts prog m6 dw sn se ss6 look6 →
    ∀ (m4 : Mem) (ccv : BitVec IntKind.u8.bits) (litBuf : Nat) (pblk0 : Machine.Block),
    readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf →
    m6.blocks dw.pbufBid = some pblk0 →
    TwoBlkMut m6 m4 dw.stBid dw.pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m4 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) →
    (∀ pblk4, m4.blocks dw.pbufBid = some pblk4 →
      pblk4.bytes (litBuf + sn) = .byte (UInt8.ofNat 0) ∧ pblk4.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
      pblk4.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat ccv.toNat)) →
    sn + 3 = se →
    dbR1_MaFlushRest prog gEnv m0 os0 K (r'.set "bflush" (.int .i32 1) (.int .i32)) dw.stBid m4 os ss6 look6

/-- `dbR1_MaRestObl`: the `bflush = 0` branch is proved (`dbS2_maNoFlushMem2_holds`). -/
theorem dbS2_maRest_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hFR : dbS2_MaFlushRestObl prog gEnv m0 os0) :
    dbR1_MaRestObl prog gEnv m0 os0 :=
  fun K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dw sn se ss6 look6
    hst hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby =>
  ⟨fun hne => dbS2_maNoFlush_of h (dbS2_maNoFlushMem2_holds h) K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml
      ms hv ml6 ma6 hctx hpost hnp hma hLD dw sn se ss6 look6 hst hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby hne,
    fun heq => hFR K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dw sn se
      ss6 look6 hst hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby heq⟩

/-- `deflate_slow` with the two remaining lazy-literal flush obligations: the relaxed callee pres at the
flush site (`dbR1_C9CalleeObl`, B(iii)) and the state after the relaxed posts (`dbS2_MaFlushRestObl`, B(ii)). -/
noncomputable def dbS2_deflateSlowSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hC9 : dbR1_C9CalleeObl prog gEnv m0 os0) (hFR : dbS2_MaFlushRestObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbS2_deflateSlowSpec h userExt (dbR1_maCont_of hC9 (dbS2_maRest_of h hFR))

end Zlib.Proof.DeflateBlocks
