import Zlib.Proof.Gzwrite.Wr.LargeD

/-! # `gz_write`, large-write loop body: assembly of parts 1-2 (`Zlib.Proof.GzwriteWrLargeE`)

`gzww_large_body_of5 h Cc hctr hl1 HB5 : GzwwLargeBodyHyp`: the loop body from `gzww_large_n` (`n = min(len,
UINT_MAX)`), `gzww_large_b3` (`avail_in = n`, `ret = gz_comp(state, Z_NO_FLUSH)`) and the named continuation
`HB5 : GzwwLargeB5Hyp` (`n -= avail_in; x.pos += n; len -= n; if (ret == -1) { … }`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

/-- The remaining obligation of one large-write iteration, from the state after `ret = gz_comp(…)`. -/
def GzwwLargeB5Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) (roomV : Val)
    (m6 : Mem) (os6 : OSState) (gw6 : GzWitness),
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m6 os6 gw6 →
    ∀ (k : ContPost), k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn →
    ∀ (l : BitVec 64) (kk : ContPost), kk.onReturn = k.onReturn →
      (∀ l' rt' m' os', GzwwLargeP prog gEnv m0 os0 gw.gzBid bufPtr len m6 os6 bufPtr l' m' os' →
        (l' ≠ 0 → l'.toNat < l.toNat) →
        kk.normal { regs := gzwwRegs gw.gzBid bufPtr l' len roomV rt', stack := [], mem := m', os := os' }) →
    ∀ (nb : BitVec 32), nb.toNat = min l.toNat (2 ^ 32 - 1) →
    ∀ k' : ContPost, k'.onReturn = kk.onReturn → (∀ s, kk.normal (s.exitBlock 6 0) → k'.normal s) →
    ∀ (m8 : Mem) (os8 : OSState) (gw8 : GzWitness) (r : BitVec 32) (a8 : Nat) (bb : BlockId) (o' : Int64),
      FrozenGzWriteStepPostCore false prog gEnv m0 os0 m6 os6 gw6 m8 os8 gw8 → gw8.gzBid = gw.gzBid →
      l.toNat ≤ len.toNat →
      (∃ sz, readNatField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz) →
      readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
      (∃ p, readIntField? prog.tags m8 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some p ∧ 0 ≤ p ∧
        (l.toNat : Int) ≤ 2 ^ 63 - 1 - p) →
      readNatField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a8 → a8 ≤ nb.toNat →
      (r.toInt = 0 → a8 = 0) → (r.toInt = 0 ∨ r.toInt = -1) →
      (∃ boff : Int64, bufPtr = .ptr bb boff ∧ 0 ≤ boff.toInt ∧ boff.toInt + (len.toNat : Int) < 2 ^ 63 ∧
        o' = Int64.ofInt (boff.toInt + ((len.toNat - l.toNat : Nat) : Int))) →
      readField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "next_in" =
        some (.ptr bb (Int64.ofInt (o'.toInt + ((nb.toNat - a8 : Nat) : Int)))) →
      Readable m8 (.ptr bb o') l.toNat →
      DisjointFrom bufPtr (fun x => x ∈ gw8.ownedList ∨ x = os8.errnoBlk ∨ os8.strerrorBlk = some x) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := ("n", .int .u32 nb, .int .u32) :: gzwwRegs gw.gzBid bufPtr l len roomV (.int .i32 r), stack := [],
          mem := m8, os := os8 } (gzwwLargeBodyRest5 L)

theorem gzww_large_body_of5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some Cc.spec.toCallContract)
    {L : Nat → Option LoopAnn} (hl1 : L 1 = some (gzwwLargeAnn (GzwwLargeP prog gEnv m0 os0)))
    (HB5 : GzwwLargeB5Hyp prog gEnv m0 os0 contracts L) :
    GzwwLargeBodyHyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len roomV m6 os6 gw6 hstep F6 k hk l rt mm oss hP kk hkk hn
  refine gzww_large_n hl1 (fun nb hnb k' hk' hk'n => ?_)
  exact gzww_large_b3 h hl1 F6 hP F6.1.2.2.2.1 Cc hctr (by rw [hnb]; omega)
    (HB5 m os gw bufPtr len roomV m6 os6 gw6 hstep F6 k hk l kk hkk hn nb hnb k' hk' hk'n)

end Zlib.Proof.GzwriteWr
