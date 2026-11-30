import Zlib.Proof.Gzread.Load.VC16

/-! # `gz_load` error exit reduced to semantic facts (`Zlib.Proof.GzreadLoadVC17`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Semantic facts needed at the error exit (`ret < 0` after a failed `read`). -/
def GzLoadErrSem {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (strict : Bool) : Prop :=
  ∀ m os (gw : GzWitness) bb bo len hb hoff m3 mc osc hv (fdv gv : BitVec 32) (v : BitVec 64) m' os',
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
    gv.toNat = min (len - hv).toNat (2 ^ 30) →
    ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
      (.int .i64 v) m' os' →
    (BitVec.ofInt 32 v.toInt).toInt < 0 →
    let args : List Val := [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
    ∃ e : BitVec 32,
      gw.gzBid ≠ os0.errnoBlk ∧ (strict = true → os'.readBudget.isSome = true) ∧
      (m'.blocks os0.errnoBlk).isSome = true ∧
      Sem.readVal prog.tags m' os0.errnoBlk 0 (.int .i32) = some (.int .i32 e) ∧
      (∀ old, os'.strerrorBlk = some old → ∃ sblk, m'.blocks old = some sblk ∧ sblk.kind ≠ .stack) ∧
      StructAt prog.tags m' gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
      (∀ m4, Sem.writeVal m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some m4 →
        Sem.readVal prog.tags m4 hb hoff (.int .u32) = some (.int .u32 hv) ∧ (m4.blocks hb).isSome = true) ∧
      (e.toInt = 35 → hv.toNat ≠ 0 → ∀ m4,
        Sem.writeVal m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some m4 →
        FrozenGzLoadPostCoh prog gEnv m0 os0 m os args (.int .i32 0) m4 os') ∧
      (∀ mX, (mX = m' ∨ (e.toInt = 35 ∧ hv.toNat = 0 ∧
          Sem.writeVal m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some mX)) →
        ∀ sb m'' os'', StrerrorPost mX os' [.int .i32 e] (.ptr sb 0) m'' os'' →
          GzErrorCorePre prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
          ∀ rv2 m3' os3', GzErrorCorePost prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0]
              rv2 m3' os3' →
            FrozenGzLoadPostCoh prog gEnv m0 os0 m os args (.int .i32 (BitVec.ofInt 32 (-1))) m3' os3')

theorem gzLoad_err_of_sem {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c2 c3 : CallContract}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hpre2 : ∀ m os a, GzErrorCorePre prog gEnv m0 os0 m os a → (strict = true → os.readBudget.isSome = true) → c2.pre m os a)
    (hpost2 : c2.post = GzErrorCorePost prog gEnv m0 os0)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : ∀ m os a, StrerrorPre m os a → (strict = true → os.readBudget.isSome = true) → c3.pre m os a)
    (hpost3 : c3.post = StrerrorPost)
    (S : GzLoadErrSem (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict) :
    ∀ m os gw bb bo len hb hoff m3 mc osc hv (fdv gv : BitVec 32) (v : BitVec 64) m' os' (K : ContPost),
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
    gv.toNat = min (len - hv).toNat (2 ^ 30) →
    ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
      (.int .i64 v) m' os' →
    (BitVec.ofInt 32 v.toInt).toInt < 0 →
    K.onReturn = (fnEntryPost gzreadTU_fn_gz_load (FrozenGzLoadPostCoh prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]).onReturn →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      (SymState.mk (gzLoadRegsL gw.gzBid (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv)
        (.int .i32 (BitVec.ofInt 32 v.toInt))) [] m' os')
      (gzLoadErrBlock (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags)) := by
  intro m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' K hctx hgv hpo hneg hK
  obtain ⟨e, hge, hbud, herrb, herrv, hold, hagain, hhv4, HA1, HE⟩ := S m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' hctx hgv hpo hneg
  refine gzLoad_errBlock h hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3 hpt3 hva3 (fun mm hp => hpre3 _ _ _ hp hbud) hpost3
    hge herrb herrv hold hagain hhv4 (fun hb1 hb2 m4 hw => by rw [hK]; exact HA1 hb1 hb2 m4 hw)
    (fun mX hmX sb m'' os'' hsp => ⟨hpre2 _ _ _ (HE mX hmX sb m'' os'' hsp).1 ?_, fun rv2 m3' os3' hp2 => by
      rw [hK]; rw [hpost2] at hp2; exact (HE mX hmX sb m'' os'' hsp).2 rv2 m3' os3' hp2⟩)
  obtain ⟨_, _, _, _, _, hos, _⟩ := hsp
  intro hs; rw [hos]; exact hbud hs

end Zlib.Proof
