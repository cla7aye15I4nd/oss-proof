import Zlib.Proof.Gzwrite.Init.DeflPre
import Zlib.Proof.Gzwrite.Init.Spec2

/-! # `gz_init`: `GzInitDeflHyp` from the precondition, the failure branch, and the success tail
(`Zlib.Proof.GzwriteInitDeflWire`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The successful-`deflateInit2_` tail: `strm->next_in = NULL; state->size = state->want;
strm->avail_out = state->size; strm->next_out = state->out; state->x.next = strm->next_out; return 0;`. -/
def GzInitDeflOkHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os gz m'' os', GzInitInOk prog gEnv m0 os0 m os gz m'' os' →
    ∀ n ob m3 os3 m4, MallocPost m'' os' [.int .u64 n] (.ptr ob 0) m3 os3 →
      Sem.writeVal m3 gz gzwOffOut (CTy.int IntKind.u8).ptr (.ptr ob 0) = some m4 →
      (∀ want, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some want → n.toNat = want) →
      readIntField? prog.tags m (.ptr gz 0) "gz_state" "direct" = some 0 →
      ∀ level strat, readIntField? prog.tags m (.ptr gz 0) "gz_state" "level" = some level →
        readIntField? prog.tags m (.ptr gz 0) "gz_state" "strategy" = some strat →
      ∀ m1 m2 m5, MemMutRange m4 m1 gz 200 208 → MemMutRange m1 m2 gz 208 216 → MemMutRange m2 m5 gz 216 224 →
        readField? prog.tags m5 (.ptr gz 136) "z_stream_s" "zalloc" = some .null →
        readField? prog.tags m5 (.ptr gz 136) "z_stream_s" "zfree" = some .null →
        readField? prog.tags m5 (.ptr gz 136) "z_stream_s" "opaque" = some .null →
        ∀ (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64) rv m6 os6,
          DeflateInit2PostW prog gEnv m0 os0 (gzwVerMem m5 vb hle base) os3
            (gzwDeflArgs prog gz vb (BitVec.ofInt 32 level) (BitVec.ofInt 32 strat)) rv m6 os6 →
          rv = .int .i32 0 →
          vcStmtListGen true prog zlibPointerConfig specs.toContracts gEnv (.int .i32)
            (gzInitK prog gEnv m0 os0 m os gz)
            { regs := gzInitRegsR gz (.int .i32 0), stack := [], mem := m6, os := os6 } (gzInitBodyList.drop 5)

theorem gzInitDeflHyp_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0))
    (HOK : GzInitDeflOkHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D)) :
    GzInitDeflHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D) := by
  intro m os gz m'' os' hok n ob m3 os3 m4 hpo3 hw4 hnw kk hkn hkr hdir level strat hlv hst m1 m2 m5 hm1 hm2 hm5 hza hzf hop
    vb hle base
  obtain ⟨Hpre, Hfld⟩ := gzInitDefl_pre h hok hpo3 hw4 hm1 hm2 hm5 hza hzf vb hle base
    (BitVec.ofInt 32 level) (BitVec.ofInt 32 strat)
  refine ⟨Hpre, fun rv m6 os6 hpo r hr => ?_⟩
  subst hr
  obtain ⟨vals, ib, hsat6, hvi, hvo⟩ := Hfld _ m6 os6 hpo
  rw [gzInitRegs_set_ret]
  refine gzInit_deflRet h D hsat6 hvo hvi (fun h0 => ?_) (fun h0 => ?_)
  · subst h0
    rw [hkn]
    exact HOK m os gz m'' os' hok n ob m3 os3 m4 hpo3 hw4 hnw hdir level strat hlv hst m1 m2 m5 hm1 hm2 hm5 hza hzf hop
      vb hle base _ m6 os6 hpo rfl
  · have hr : r.toInt ≠ 0 := fun e => h0 (BitVec.eq_of_toInt_eq (by rw [e]; rfl))
    exact gzInitDefl_fail h hok hpo3 hw4 hm1 hm2 hm5 hpo hr
      (structAt_readField?_eq_i hsat6 rfl (by gz_schema_field_tac) hvi)
      (fun rv' mf osf hp => by rw [hkr]; exact hp)

/-- `gz_init` against its frozen post, from the `deflateInit2_` spec (corrected post) and the success tail. -/
noncomputable def gzInitSpecD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0))
    (HOK : GzInitDeflOkHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC prog gEnv m0 os0) :=
  gzInitSpec2 h userExt D (gzInitDeflHyp_of h userExt D HOK)

end Zlib.Proof
