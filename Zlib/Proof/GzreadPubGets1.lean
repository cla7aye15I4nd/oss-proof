import Zlib.Proof.GzreadApiInvW
import Zlib.Proof.GzlibCore

/-! # `gzgets`: the public bridge (`Zlib.Proof.GzreadPubGets1`)

`ContractSafe` of `gzgets_contract` from its body VC against `GzraPreW gzrpGetsExtra 0` /
`GzraPostW gzrpGetsRetOk 0 1` (the generic write-buffer bridge `gzra_safe_of_bodyW`). -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

/-- The caller-buffer fact of the second `requires` clause. -/
def gzrpGetsExtra (m : Mem) (args : List Val) : Prop :=
  ∃ (file buf : Val) (bv : BitVec 32), args = [file, buf, .int .i32 bv] ∧
    (file = .null ∨ buf = .null ∨ (Int32.ofBitVec bv) < 1 ∨ Writable m buf (Int32.ofBitVec bv).toNatClampNeg)

/-- `gzgets` returns `NULL` or the caller's buffer pointer. -/
def gzrpGetsRetOk (args : List Val) (ret : Val) : Prop :=
  ret = .null ∨ ∃ b o, ret = .ptr b o ∧ args[1]? = some (.ptr b o)

/-- Body precondition / postcondition of `gzgets`. -/
abbrev GzrpGetsPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :=
  GzraPreW gzrpGetsExtra 0 prog gEnv m0 os0
abbrev GzrpGetsPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :=
  GzraPostW gzrpGetsRetOk 0 1 prog gEnv m0 os0

theorem gzrp_gzgets_safeOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)} {cfgS cfgT : AnnConfig}
    (V : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gzgets
      (annotateCStmt cfgS gzreadTU_fn_gzgets.body) (annotateCStmt cfgT gzreadTU_fn_gzgets.body)
      (GzrpGetsPre prog gEnv m0 os0) (GzrpGetsPost prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract := by
  refine gzra_safe_of_bodyW (fi := 0) (bi := 1) hW10 h.prog_fns_gzgets rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzgets rfl
    (fun q hq => by
      simp only [gzreadTU_fn_gzgets, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> trivial)
    (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) rfl
    (fun args rv hr => by
      rcases hr with rfl | ⟨b, o, rfl, _⟩
      · exact vst_null (ty := (CTy.int IntKind.i8).ptr)
      · exact vst_ptr (ty := (CTy.int IntKind.i8).ptr) b o)
    (by simp [gzgets_contract, gzreadTU_fn_gzgets, CTy.unqual]) ?_ ?_ ?_ ?_ ?_ V
  · intro owned v m args hcp
    dsimp only [gzgets_contract] at hcp
    split at hcp
    · exact ⟨_, rfl, hcp.1.1⟩
    · exact False.elim hcp
  · intro owned v m args hcp
    dsimp only [gzgets_contract] at hcp
    split at hcp
    · exact ⟨_, _, _, rfl, hcp.2⟩
    · exact False.elim hcp
  · intro owned v m args b hcp hb
    dsimp only [gzgets_contract] at hcp
    split at hcp
    · exact hcp.1.2 b hb
    · exact False.elim hcp
  · intro owned v m args b hcp hb
    dsimp only [gzgets_contract] at hcp ⊢
    split at hcp
    · exact ⟨_, List.mem_singleton_self _, hb⟩
    · exact False.elim hcp
  · intro owned v m args m' ret hcp hr
    dsimp only [gzgets_contract] at hcp ⊢
    split at hcp
    · refine ⟨ret, ?_, rfl⟩
      show Sem.castVal m' (CTy.int IntKind.i8).ptr ret = some ret
      rcases hr with rfl | ⟨b, o, rfl, _⟩
      · exact (vst_null (ty := (CTy.int IntKind.i8).ptr)).castVal_self m'
      · exact (vst_ptr (ty := (CTy.int IntKind.i8).ptr) b o).castVal_self m'
    · exact False.elim hcp

end Zlib.Proof.GzreadPub
