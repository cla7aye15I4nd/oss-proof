import Zlib.Proof.Gzread.Look.VC.VC26
import Zlib.Proof.Gzread.Look.VC.VC27

/-! # `gz_look`: the `direct == -1 || junk == 0` block assembled (`HT` of `gzLook_main_dj`)
(`Zlib.Proof.GzreadLookVC28`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzLookDJT2 : AnnStmt :=
  match gzLookDJList with
  | _ :: st :: _ => st
  | _ => .nop

def gzLookDJT3 : List AnnStmt :=
  match gzLookDJList with
  | _ :: _ :: tl => tl
  | _ => []

theorem gzLookDJList_eq : gzLookDJList = gzLookDJIf :: gzLookDJT2 :: gzLookDJT3 := rfl
theorem gzLookDJList_drop1 : gzLookDJList.drop 1 = gzLookDJT2 :: gzLookDJT3 := rfl

abbrev gzLookRegs (gz : BlockId) : RegEnv :=
  [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
    ("state", .ptr gz 0, gzLookStateTy)]

theorem gzLook_djHT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    {vals : FieldVals} {j : Int} {a : Nat}
    (hc : contracts "gz_avail" = some c) (hsym : c.sym = "gz_avail") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)) (hva : c.variadic = false)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvj : vals "junk" = some (.int .i32 (BitVec.ofInt 32 j))) (hj1 : -2 ^ 31 ≤ j) (hj2 : j < 2 ^ 31)
    (hav : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (Hpre : j = 0 → a = 0 → c.pre m os [.ptr gz 0])
    (Hrv : ∀ rv m' os', c.post m os [.ptr gz 0] rv m' os' → ∃ r, rv = .int .i32 r)
    (HF : ∀ m' os', c.post m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
      K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m' os')
    (HR : ∀ r m' os', c.post m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∃ a' : Nat, readField? prog.tags m' (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))))
          "z_stream_s" "avail_in" = some (.int .u32 (BitVec.ofNat 32 a')) ∧ a' < 2 ^ 32 ∧
        (a' = 0 → K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m' os') ∧
        (a' ≠ 0 → vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK K)
          (({ regs := gzLookRegs gz, stack := [], mem := m', os := os' } : SymState).exitBlock 2 0)
          (gzLookDJList.drop 1)))
    (HTAIL : (j ≠ 0 ∨ a ≠ 0) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK K)
        { regs := gzLookRegs gz, stack := [], mem := m, os := os } (gzLookDJList.drop 1)) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzLookRegs gz, stack := [], mem := m, os := os } gzLookDJBlock := by
  refine gzLook_dj_block rfl rfl ?_
  rw [gzLookDJList_eq, vcStmtListGen_cons_mk]
  rw [gzLookDJList_drop1] at HR HTAIL
  refine gzLook_djIf h hsat hvj hj1 hj2 hav ha (fun hj0 ha0 => ?_) HTAIL
  refine gzLook_djInner_block rfl rfl ?_
  exact gzLook_djInner h hc hsym hret hpt hva (Hpre hj0 ha0) Hrv HF HR

end Zlib.Proof
