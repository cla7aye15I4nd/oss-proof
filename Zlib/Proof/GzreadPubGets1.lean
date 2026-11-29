import Zlib.Proof.GzreadApiReadW
import Zlib.Proof.GzlibCore
import Zlib.Proof.GzreadWitnessUnique
import Zlib.Proof.GzreadPubUngetc1

/-! # `gzgets`: the public bridge (`Zlib.Proof.GzreadPubGets1`)

`ContractSafe` of `gzgets_contract` from its body VC against `GzraPreW gzrpGetsExtra 0` /
`GzraPostW gzrpGetsRetOk 0 1` (the generic write-buffer bridge `gzra_safe_of_bodyW`). -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

/-- The caller-buffer facts: the second `requires` clause, the buffer apart from `errno` / the current
`strerror` buffer, and apart from the handle's owned blocks. -/
def gzrpGetsExtra (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ (file buf : Val) (bv : BitVec 32), args = [file, buf, .int .i32 bv] ∧
    (file = .null ∨ buf = .null ∨ (Int32.ofBitVec bv) < 1 ∨ Writable m buf (Int32.ofBitVec bv).toNatClampNeg) ∧
    DisjointFrom buf (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (∀ gw : GzWitness, file = .ptr gw.gzBid 0 → GzStateInv prog.tags gEnv m gw →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      DisjointFrom buf (fun b => b ∈ gw.ownedList))

/-- `gzgets` returns `NULL` or the caller's buffer pointer. -/
def gzrpGetsRetOk (args : List Val) (ret : Val) : Prop :=
  ret = .null ∨ ∃ b o, ret = .ptr b o ∧ args[1]? = some (.ptr b o)

/-- Body precondition / postcondition of `gzgets`. -/
abbrev GzrpGetsPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :=
  GzraPreWX (gzrpGetsExtra prog gEnv) 0 prog gEnv m0 os0
def GzrpGetsPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzraPostW gzrpGetsRetOk 0 1 prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gb, args.head? = some (.ptr gb 0) → GzrpRestOK prog.tags m gb → GzrpRestOK prog.tags m' gb

/-- A function VC survives weakening its postcondition. -/
theorem gzrp_vcFnSafeSplit_post_mono {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SafeSpecEnv prog cfg ext} {fn : FnDef} {aS aT : AnnStmt} {pre : Mem → OSState → List Val → Prop}
    {P Q : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hPQ : ∀ m os args rv m' os', P m os args rv m' os' → Q m os args rv m' os')
    (V : vcFnSafeSplit prog cfg specs fn aS aT pre P) : vcFnSafeSplit prog cfg specs fn aS aT pre Q := by
  intro m os args h1 h2 hp
  have hle : (fnEntryPost fn P m os args).Le (fnEntryPost fn Q m os args) := by
    refine ⟨fun s h => ?_, fun _ h => h, fun _ h => h, fun _ _ _ h => hPQ _ _ _ _ _ _ h, fun _ _ h => h⟩
    by_cases hv : fn.retTy.isVoid = true <;> simp only [fnEntryPost, hv, ↓reduceIte] at h ⊢ <;>
      exact hPQ _ _ _ _ _ _ h
  exact ⟨fun hb => vcStmtGen_mono hle ((V m os args h1 h2 hp).1 hb),
    fun hb => vcStmtGen_mono hle ((V m os args h1 h2 hp).2 hb)⟩

theorem gzrp_gzgets_safeOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)} {cfgS cfgT : AnnConfig}
    (V : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gzgets
      (annotateCStmt cfgS gzreadTU_fn_gzgets.body) (annotateCStmt cfgT gzreadTU_fn_gzgets.body)
      (GzrpGetsPre prog gEnv m0 os0) (GzrpGetsPost prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract := by
  refine gzra_safe_of_bodyWX (fi := 0) (bi := 1) hW10 h.prog_fns_gzgets rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzgets rfl
    (fun q hq => by
      simp only [gzreadTU_fn_gzgets, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> trivial)
    (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) rfl
    (fun args rv hr => by
      rcases hr with rfl | ⟨b, o, rfl, _⟩
      · exact vst_null (ty := (CTy.int IntKind.i8).ptr)
      · exact vst_ptr (ty := (CTy.int IntKind.i8).ptr) b o)
    (by simp [gzgets_contract, gzreadTU_fn_gzgets, CTy.unqual]) ?_ ?_ ?_ ?_ ?_
    (gzrp_vcFnSafeSplit_post_mono (fun _ _ _ _ _ _ h => h.1) V)
  · intro owned v m args hcp
    dsimp only [gzgets_contract] at hcp
    split at hcp
    · exact ⟨_, rfl, hcp.1.1⟩
    · exact False.elim hcp
  · intro v owned m os args hInv hcp hdis
    dsimp only [gzgets_contract] at hcp
    split at hcp
    · rename_i f b l
      refine ⟨f, b, l, rfl, hcp.2, hdis b (by simp), fun gw hf hgw hmode => ?_⟩
      obtain ⟨⟨hrd, hdo⟩, _⟩ := hcp
      rcases hrd with hn | ⟨_, gb, hpb, hhas⟩
      · subst hn; cases hf
      subst hf
      simp only [PtrBlock, Option.some.injEq] at hpb
      subst hpb
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hgb, hgw0, hgw0_own, _⟩ := hInv.lookup_gz hhas
      have e : gw0 = gw := GzStateInvBase.gzr_witness_unique hgw0 hgw hgb (by rw [hgb]; exact hmode)
      subst e
      exact fun x hx hm => hdo x hx (hgw0_own x hm)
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
