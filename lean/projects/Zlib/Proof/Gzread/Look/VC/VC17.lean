import Zlib.Proof.Gzread.Look.VC.VC7

/-! # `gz_look`, `size != 0`: `gz_avail` against its frozen spec, then the `avail_in` test
(`Zlib.Proof.GzreadLookVC17`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `if (gz_avail(state) == -1) return -1; if (strm->avail_in == 0 || ...) return 0;` with the
`gz_avail` contract given by `GzAvailPre` / `FrozenGzAvailPost`. -/
theorem gzLook_main_availF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    {sz : Nat}
    (hc : contracts "gz_avail" = some c) (hsym : c.sym = "gz_avail") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)) (hva : c.variadic = false)
    (hpre_c : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → c.pre m os [.ptr gz 0])
    (hpost_c : ∀ m os args rv m' os', c.post m os args rv m' os' → FrozenGzAvailPostE prog gEnv m0 os0 m os args rv m' os')
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (HF : ∀ m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
      k.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m' os')
    (HM : ∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∃ (vals : FieldVals) (ag : Int) (a : Nat),
        StructAt prog.tags m' gz 0 gzStateSchema true vals ∧
        vals "again" = some (.int .i32 (BitVec.ofInt 32 ag)) ∧ -2 ^ 31 ≤ ag ∧ ag < 2 ^ 31 ∧
        readField? prog.tags m' (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
          "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 ∧
        ((a = 0 ∨ (ag ≠ 0 ∧ a < 4)) → k.onReturn (.int .i32 (BitVec.ofInt 32 0)) m' os') ∧
        (a ≠ 0 → (ag = 0 ∨ 4 ≤ a) →
          vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
            { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
                ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' } (gzLookBodyList.drop 5))) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 3) := by
  refine gzLook_main_avail h hc hsym hret hpt hva (hpre_c (gzLook_availPre hp hsz hs0))
    (fun rv m' os' hpo => ?_) (fun m' os' hpo => HF m' os' (hpost_c _ _ _ _ _ _ hpo))
    (fun r m' os' hpo hr => ?_)
  · obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hpost_c _ _ _ _ _ _ hpo
    exact ⟨r, hrv⟩
  · obtain ⟨vals, ag, a, hsat, hvag, h1, h2, hav, ha, HZ, HN⟩ := HM r m' os' (hpost_c _ _ _ _ _ _ hpo) hr
    exact gzLook_main_zero h hsat hvag h1 h2 hav ha HZ HN

end Zlib.Proof
