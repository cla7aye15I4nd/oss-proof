import Zlib.Proof.Gzwrite.Comp.Top

/-! # The compressed loop with the exit facts (`Zlib.Proof.GzwriteCompLoopX`)

`gzComp_loopX`: `gzComp_loop` whose exit obligation also receives the last iteration's facts with `have = 0`
(the exit of `do { ... } while (have)` is only reached with `have = 0`; without it the exit obligation would have
to hold at every invariant state, which is false for `GzCompPost`'s `flush ≠ Z_FINISH → r = 0 → avail_in = 0`).
`GzCompLoopResX`: the loop residual with that exit clause. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzComp_loopX {prog : Prog} {gEnv : Env} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none)
    {LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop} {μ : BlockId → BitVec 32 → Mem → OSState → Nat}
    {IF : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → BitVec 32 → Prop}
    (hl1 : cfg.loops 1 = some (gzCompLoopAnn LI μ))
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    (hrefl : LI gz flush mm osm mm osm)
    (HB : ∀ m os put hv writ (ret : BitVec 32), LI gz flush mm osm m os → ∀ kk : ContPost, kk.onReturn = K.onReturn →
      (∀ m' os' put' (hv' : BitVec 32) writ' (ret' : BitVec 32), IF gz flush m os m' os' hv' → LI gz flush mm osm m' os' →
        kk.normal { regs := (gzCompRegsV gz flush put' (.int .u32 hv') writ' (.int .i32 ret')), stack := [],
                    mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
        (gzCompIterBody cfg))
    (HT : ∀ m os m' os' (hv : BitVec 32), LI gz flush mm osm m os → IF gz flush m os m' os' hv → hv ≠ 0 →
      μ gz flush m' os' < μ gz flush m os)
    (HX : ∀ m1 os1 m' os' put writ (ret : BitVec 32), LI gz flush mm osm m1 os1 → IF gz flush m1 os1 m' os' 0 →
      LI gz flush mm osm m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := (gzCompRegsV gz flush put (.int .u32 0) writ (.int .i32 ret)), stack := [], mem := m', os := os' }
        ((gzCompBodyList cfg).drop 8)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzCompRegsRet gz flush, stack := [], mem := mm, os := osm } ((gzCompBodyList cfg).drop 7) := by
  unfold gzCompIterBody at HB
  unfold gzCompBodyList at HB HX ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HB HX ⊢
  simp only [List.drop, hjoins, hgl, hl1] at HB HX ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  simp only [gzCompLoopAnn, ↓reduceIte]
  refine ⟨fun gz' flush' he => ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := gzCompRegsRet_inj he
    exact ⟨rfl, rfl, _, _, _, _, gzCompRegsRet_eq _ _, hrefl⟩
  intro n s1 hinv
  obtain ⟨r1, st1, m1, os1⟩ := s1
  obtain ⟨hn, hst, put, hv, writ, ret, hr, hli⟩ := hinv gz flush rfl
  dsimp only at hn hst hr hli
  subst hst hr
  refine HB m1 os1 put hv writ ret hli _ rfl (fun m' os' put' hv' writ' ret' hif hli' => ?_)
  dsimp only
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  by_cases h0 : hv' = 0
  · subst h0
    refine vcBranch_int_eq_zero rfl ?_
    exact HX m1 os1 m' os' put' writ' ret' hli hif hli'
  · refine vcBranch_int_ne_zero h0 ⟨?_, fun gz' flush' he => ?_⟩
    · rw [hn]; exact HT m1 os1 m' os' hv' hli hif h0
    · obtain ⟨rfl, rfl⟩ := gzCompRegsRet_inj he
      exact ⟨rfl, rfl, _, _, _, _, rfl, hli'⟩

/-- Loop-level residual at the loop-entry state `(mm, osm)`, exit with the last iteration's facts. -/
def GzCompLoopResX (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (_userExt : ExtHandler)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (K : ContPost) (gz : BlockId) (flush : BitVec 32) (mm : Mem) (osm : OSState) : Prop :=
  LI gz flush mm osm mm osm ∧
  -- the pending-output block
  (∀ m os put hv writ (ret : BitVec 32), LI gz flush mm osm m os → ∀ kf : ContPost, kf.onReturn = K.onReturn →
    (∀ mp osp put' writ', GzCompFlushOut prog gEnv os0 gz m os mp osp →
      kf.normal { regs := (gzCompRegsV gz flush put' hv writ' (.int .i32 ret)), stack := [], mem := mp, os := osp }) →
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kf
      { regs := (gzCompRegsV gz flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
      (gzCompFlushStmt cfg)) ∧
  -- the facts the `deflate` step consumes and the invariant it must re-establish
  (∀ m os mp osp, LI gz flush mm osm m os → GzCompFlushOut prog gEnv os0 gz m os mp osp →
    StructAt prog.tags mp gz 136 zStreamSchema true FieldVals.empty ∧
    (∃ ao, readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some ao) ∧
    DeflatePre prog gEnv m0 os0 mp osp [.ptr gz 136, .int .i32 flush] ∧
    ∀ rv m' os', GzwDeflPostX prog gEnv m0 os0 mp osp [.ptr gz 136, .int .i32 flush] rv m' os' →
      ∃ r : BitVec 32, rv = .int .i32 r ∧
        (r = BitVec.ofInt 32 (-2) → ∀ (sb : BlockId) (hle : m'.nextBlock ≤ sb) (base : UInt64),
          GzErrorCorePre prog gEnv m0 os0 (gzwCorruptMem m' sb hle base) os'
            [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] ∧
          ∀ rv2 m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwCorruptMem m' sb hle base) os'
            [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] rv2 m2 os2 →
            K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) ∧
        (r ≠ BitVec.ofInt 32 (-2) → StructAt prog.tags m' gz 136 zStreamSchema true FieldVals.empty ∧
          (∃ ao', readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_out" = some ao') ∧
          LI gz flush mm osm m' os')) ∧
  -- loop exit and the `Z_FINISH` tail
  (∀ m1 os1 m' os', LI gz flush mm osm m1 os1 → GzCompIterFacts prog gEnv m0 os0 gz flush m1 os1 m' os' 0 →
    LI gz flush mm osm m' os' →
    StructAt prog.tags m' gz 0 gzStateSchema true FieldVals.empty ∧
    (flush = 4 → ∀ m2, MemMutRange m' m2 gz 104 108 →
      readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "reset" = some 1 → K.onReturn (.int .i32 0) m2 os') ∧
    (flush ≠ 4 → K.onReturn (.int .i32 0) m' os'))

end Zlib.Proof
