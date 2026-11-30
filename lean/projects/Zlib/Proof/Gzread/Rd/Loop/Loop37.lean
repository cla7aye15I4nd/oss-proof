import Zlib.Proof.Gzread.Rd.Loop.Loop36

/-! # `gz_read` loop, `COPY` arm: the arm obligation from the `gz_load` post obligation `GzrdLoadPostObl`
(`Zlib.Proof.GzreadRdLoop37`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The facts after `err = gz_load(state, buf, n, &n)` (semantic part of the `COPY` arm). -/
def GzrdLoadPostObl (strict : Bool) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness) (bb : BlockId) (boff : Int64) len bid mA m2 os2 gw2,
    GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2 →
    ∀ (gw1 : GzWitness) (got lenC : BitVec 64) (boffC : Int64) (m1 : Mem) (os1 : OSState) (mR : Mem) (r : BitVec 32),
      GzrdReadHead prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mR os1 gw1 got lenC boffC →
      MemMutRange m1 mR bid 0 4 →
      Sem.readVal prog.tags mR bid 0 (.int .u32) = some (.int .u32 r) → r.toNat ≤ min lenC.toNat (2 ^ 32 - 1) →
      (∀ xPos, readIntField? prog.tags mR (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
        xPos + (r.toNat : Int) ≤ 2 ^ 63 - 1) →
      gw1.gzBid = gw.gzBid → GzrdBigArm prog.tags mR gw1.gzBid 1 r →
      ∀ rv m' os', FrozenGzLoadPostCoh prog gEnv m0 os0 mR os1
        [.ptr gw.gzBid 0, .ptr bb boffC, .int .u32 r, .ptr bid 0] rv m' os' →
      ∃ (e : BitVec 32) (gw3 : GzWitness) (k : BitVec 32), rv = .int .i32 e ∧
        GzrdAfterArm strict prog gEnv m0 os0 bb boff len bid m2 os2 gw2 m1 os1 gw.gzBid m' os' gw3 got lenC boffC k e

theorem gzrd_read_loadArm {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {c : CallContract}
    (hc : contracts "gz_load" = some c) (hsym : c.sym = "gz_load") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_load.params.map (·.ty)) (hva : c.variadic = false)
    (HCL : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzLoadPre prog gEnv m0 os0 mS osS args →
      c.pre mS osS args ∧ ∀ rv m'' os'', c.post mS osS args rv m'' os'' →
        FrozenGzLoadPostCoh prog gEnv m0 os0 mS osS args rv m'' os'')
    (HP : GzrdLoadPostObl strict prog gEnv m0 os0) :
    GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 1 r) (gzrdLoadArm :: gzrdAcct) := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut hrR hle hpos hgz hB
  have hb1 : strict = true → os1.readBudget.isSome = true := fun hs =>
    hHR.2.2.2.1 (E.2.2.2.2.2.2.2.2.1 (hbud hs))
  have hpre := gzrd_load_pre hHR (Nat.le_trans hle (Nat.min_le_left _ _)) hB
  rw [hgz] at hpre
  refine gzrd_read_loadCall h hc hsym hret hpt hva hHR.2.2.2.2.2.2.2.2.2.2.2.2.1 hrR (HCL _ _ _ hb1 hpre).1
    (fun rv m' os' hpo => ?_)
  obtain ⟨e, gw3, k, rfl, A⟩ := HP m os gw bb boff len bid mA m2 os2 gw2 E gw1 got lenC boffC m1 os1 mR r hHR hmut
    hrR hle hpos hgz hB rv m' os' ((HCL _ _ _ hb1 hpre).2 rv m' os' hpo)
  exact ⟨e, rfl, gzrd_read_afterArm h E hn hb1 A⟩

end Zlib.Proof.GzreadRd
