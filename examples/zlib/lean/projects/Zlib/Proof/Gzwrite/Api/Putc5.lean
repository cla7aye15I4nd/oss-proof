import Zlib.Proof.Gzwrite.Api.Putc4
import Zlib.Proof.Gzwrite.Api.Top2

/-! # `gzputc` assembled (`Zlib.Proof.GzwriteApiPutc5`)

`GzwaPutcSzHyp` from the narrowed fast-path obligation `GzwaPutcFastHyp` (the `if (state->size) {…}` block,
which falls through to the `gz_write(state, buf, 1)` path `gzwa_putc_slow` with any value of `have` and any later
write step) and `gzwa_putc_slow`; the body spec `gzwaPutcSpecC` over `gzwaPutcSpecs`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

/-- Narrowed obligation: the `size` block of `gzputc` (fast path `state->in[have] = c; avail_in++; x.pos++;
return c & 0xff`), with the fall-through continuation `K`. -/
def GzwaPutcFastHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (c : BitVec 32) (k : ContPost) (bid : BlockId) (mA : Mem)
    (m4 : Mem) (os4 : OSState) (gw4 : GzWitness),
    GzwaPre prog gEnv m0 os0 0 GzwaExtraI32 m os [.ptr gw.gzBid 0, .int .i32 c] →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzputc (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 c]).onReturn →
    StackSlotExt [bid] m mA → GzStateInv prog.tags gEnv mA gw →
    (∃ blk, mA.blocks bid = some blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧ 1 ≤ blk.size) →
    FrozenGzWriteStepPost prog gEnv m0 os0 mA os gw m4 os4 gw4 →
    readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    GzwaRest prog.tags m4 gw.gzBid →
    (∀ hv m5 os5 gw5, FrozenGzWriteStepPost prog gEnv m0 os0 mA os gw m5 os5 gw5 → GzwaRest prog.tags m5 gw.gzBid →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        { regs := gzwaPutcRegsH gw.gzBid c hv, stack := [("buf", bid, gzwaPutcBufTy)], mem := m5, os := os5 }
        ((gzwaPutcTail).drop 1)) →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaPutcRegs gw.gzBid c, stack := [("buf", bid, gzwaPutcBufTy)], mem := m4, os := os4 } gzwaPutcTail

theorem gzwa_putc_szB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_write" = some Wc.spec.toCallContract)
    (HF : GzwaPutcFastHyp prog gEnv m0 os0 contracts) :
    GzwaPutcSzHyp prog gEnv m0 os0 contracts :=
  fun m os gw c k bid mA m4 os4 gw4 hpre hk hslotA hinvA hbufA F hsk hr =>
    HF m os gw c k bid mA m4 os4 gw4 hpre hk hslotA hinvA hbufA F hsk hr
      (fun _ _ _ _ F5 hr5 => gzwa_putc_slow h HWr Wc hctr hpre hk hslotA hinvA hbufA F5 hr5)

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0))

theorem gzwaPutcSpecs_err : (gzwaPutcSpecs h userExt Zc Cc Wc).toContracts "gz_error" =
    some (gz_errorCoreSpec h userExt).spec.toCallContract := by
  have h1 : gzwaPutcSpecs h userExt Zc Cc Wc "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
    dsimp only [gzwaPutcSpecs, gzwaSpecs]
    rw [SpecEnv.insert_ne _ _ (by rw [Wc.sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [Cc.sym_eq]; decide),
      SpecEnv.insert_ne _ _ (by rw [Zc.sym_eq]; decide)]
    exact (gz_errorCoreSpec h userExt).insert_lookup _
  simp [SpecEnv.toContracts, h1]

theorem gzwaPutcSpecs_zero : (gzwaPutcSpecs h userExt Zc Cc Wc).toContracts "gz_zero" = some Zc.spec.toCallContract := by
  have h1 : gzwaPutcSpecs h userExt Zc Cc Wc "gz_zero" = some Zc.spec := by
    dsimp only [gzwaPutcSpecs, gzwaSpecs]
    rw [SpecEnv.insert_ne _ _ (by rw [Wc.sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [Cc.sym_eq]; decide)]
    exact Zc.insert_lookup _
  simp [SpecEnv.toContracts, h1]

theorem gzwaPutcSpecs_write : (gzwaPutcSpecs h userExt Zc Cc Wc).toContracts "gz_write" = some Wc.spec.toCallContract := by
  have h1 : gzwaPutcSpecs h userExt Zc Cc Wc "gz_write" = some Wc.spec := Wc.insert_lookup _
  simp [SpecEnv.toContracts, h1]

/-- **`gzputc` body spec** from the narrowed fast-path obligation. -/
noncomputable def gzwaPutcSpecF (HZr : GzwaZeroRestHyp prog gEnv m0 os0) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (HF : GzwaPutcFastHyp prog gEnv m0 os0 (gzwaPutcSpecs h userExt Zc Cc Wc).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzputc
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  gzwaPutcSpecOf h userExt (gzwaPutcSpecs h userExt Zc Cc Wc)
    (gzwa_putc_rest h userExt Zc (gzwaPutcSpecs_err h userExt Zc Cc Wc) (gzwaPutcSpecs_zero h userExt Zc Cc Wc) HZr
      (gzwa_putc_szB h HWr Wc (gzwaPutcSpecs_write h userExt Zc Cc Wc) HF))

end

end Zlib.Proof.GzwriteApi
