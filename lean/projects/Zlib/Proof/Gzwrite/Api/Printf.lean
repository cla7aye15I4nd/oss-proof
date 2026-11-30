import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf15
import Zlib.Proof.Gzwrite.Api.Putc2

/-! # `gzvprintf` as a body spec of the public-function shape (`Zlib.Proof.GzwriteApiPrintf`)

`gzwaVprintfSpecG`: `gzvprintf` against `GzwaPre 0 GzwaExtraVp` / `GzwaPost 0 GzwaRetI32` (the frame lemmas of
`gzwaSpecOfVC`), from the closed body `gzwa_vprintf_vcClosed` by `gzwa_vcFn_conseq` (`GzwaPre` gives
`GzwaVprintfPreC`; `GzwaVprintfPostC` and the entry rest point give `GzwaPost`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `vcFn` consequence: a stronger pre and, under the new pre, a weaker post. -/
theorem gzwa_vcFn_conseq {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig} {specs : SpecEnv prog cfg ext}
    {fn : FnDef} {ann : AnnStmt}
    {pre pre' : Mem → OSState → List Val → Prop} {post post' : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hvc : vcFn prog cfg specs fn ann pre post)
    (hpre : ∀ m os args, pre' m os args → pre m os args)
    (hpost : ∀ m os args rv m' os', pre' m os args → post m os args rv m' os' → post' m os args rv m' os') :
    vcFn prog cfg specs fn ann pre' post' := by
  intro m os args h1 h2 hp
  have H := hvc m os args h1 h2 (hpre _ _ _ hp)
  unfold vcStmt at H ⊢
  refine vcStmtGen_mono ?_ H
  refine ⟨fun s hs => ?_, fun _ h => h, fun _ h => h, fun v m' os' h => hpost _ _ _ _ _ _ hp h, fun _ _ h => h⟩
  dsimp only [fnEntryPost] at hs ⊢
  split at hs <;> split <;> first | exact hpost _ _ _ _ _ _ hp hs | contradiction

/-- `gzvprintf(file, format, va)` arguments: the format string safe and disjoint from the handle unless `NULL`. -/
def GzwaExtraVp (file : Val) (own : BlockSet) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ fmtPtr, args = [file, fmtPtr, .vaList true] ∧
    (file = .null ∨ (SafeFmtString m fmtPtr ∧
      DisjointFrom fmtPtr (fun b => own b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b)))

theorem gzwa_extraVp_mono {m_clean m : Mem} {os : OSState} {bs : List BlockId} (file : Val) (own : BlockSet)
    (args : List Val) (hslot : StackSlotExt bs m_clean m) (hx : GzwaExtraVp file own m_clean os args) :
    GzwaExtraVp file own m os args := by
  obtain ⟨f, ha, hc⟩ := hx
  refine ⟨f, ha, hc.imp id ?_⟩
  rintro ⟨⟨b, off, rfl, hok⟩, hd⟩
  have hok' := hok
  obtain ⟨flen, _, _, hs, _⟩ := hok'
  obtain ⟨blk, hb, _⟩ := strlenAt_spec hs
  exact ⟨⟨b, off, rfl, printfFmtOk_of_blocks_eq ((hslot.blocks_eq_of_some hb).trans hb.symm) hok⟩, hd⟩

theorem gzwa_vpPreC_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} (hp : GzwaPre prog gEnv m0 os0 0 GzwaExtraVp m os args) :
    GzwaVprintfPreC prog gEnv m0 os0 m os args := by
  obtain ⟨hlib, file, _, hc⟩ := hp
  rcases hc with ⟨rfl, fmtPtr, rfl, _⟩ | ⟨gw, rfl, hinv, hfr, hstrv, hms, ⟨fmtPtr, rfl, hx⟩, hrest⟩
  · exact ⟨⟨.null, fmtPtr, rfl, Or.inl rfl⟩, fun gz hgz => by simp at hgz⟩
  · rcases hx with hx | ⟨hfmt, hdj⟩
    · cases hx
    · refine ⟨⟨_, fmtPtr, rfl, Or.inr ⟨gw, rfl, hlib, hinv, hfr, hstrv, hms, hfmt, hdj⟩⟩, fun gz hgz => ?_⟩
      simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hgz
      subst hgz; exact hrest

theorem gzwa_vpPost_of_postC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hp : GzwaPre prog gEnv m0 os0 0 GzwaExtraVp m os args)
    (hpo : GzwaVprintfPostC prog gEnv m0 os0 m os args rv m' os') :
    GzwaPost prog gEnv m0 os0 0 GzwaRetI32 m os args rv m' os' := by
  obtain ⟨_, _, hr, hcase⟩ := hpo
  refine ⟨hr, ?_⟩
  rcases hcase with h1 | ⟨gb, hgb, hall⟩
  · exact Or.inl h1
  · refine Or.inr ⟨gb, hgb, fun gw hb hi => ?_⟩
    obtain ⟨gw', F, hR⟩ := hall gw hb hi
    refine ⟨gw', F, hR ?_⟩
    obtain ⟨_, file, hfile, hc⟩ := hp
    rw [hgb] at hfile; cases hfile
    rcases hc with ⟨hn, _⟩ | ⟨gw0, hf, _, _, _, _, _, hrest⟩
    · cases hn
    · simp only [Val.ptr.injEq, and_true] at hf; subst hf; exact hrest

/-- The callee environment of `gzvprintf`. -/
noncomputable def gzwaVprintfSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (gzlibLibcSpecEnv h userExt)
    (vsnprintfSpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_vsnprintf
      (fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])))
    (gz_errorCoreSpec h userExt).spec) I.spec) Zc.spec) V.spec

/-- **`gzvprintf` body spec, closed** (public-function shape). -/
noncomputable def gzwaVprintfSpecG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraVp) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  have hv : (gzwaVprintfSpecs h userExt I Zc V).toContracts "gz_vacate" = some V.spec.toCallContract := by
    have h1 : gzwaVprintfSpecs h userExt I Zc V "gz_vacate" = some V.spec := V.insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hz : (gzwaVprintfSpecs h userExt I Zc V).toContracts "gz_zero" = some Zc.spec.toCallContract := by
    have h1 : gzwaVprintfSpecs h userExt I Zc V "gz_zero" = some Zc.spec := by
      dsimp only [gzwaVprintfSpecs]
      rw [SpecEnv.insert_ne _ _ (by rw [V.sym_eq]; decide)]
      exact Zc.insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hi : (gzwaVprintfSpecs h userExt I Zc V).toContracts "gz_init" = some I.spec.toCallContract := by
    have h1 : gzwaVprintfSpecs h userExt I Zc V "gz_init" = some I.spec := by
      dsimp only [gzwaVprintfSpecs]
      rw [SpecEnv.insert_ne _ _ (by rw [V.sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [Zc.sym_eq]; decide)]
      exact I.insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have he : (gzwaVprintfSpecs h userExt I Zc V).toContracts "gz_error" =
      some (gz_errorCoreSpec h userExt).spec.toCallContract := by
    have h1 : gzwaVprintfSpecs h userExt I Zc V "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
      dsimp only [gzwaVprintfSpecs]
      rw [SpecEnv.insert_ne _ _ (by rw [V.sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [Zc.sym_eq]; decide),
        SpecEnv.insert_ne _ _ (by rw [I.sym_eq]; decide)]
      exact (gz_errorCoreSpec h userExt).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hp : (gzwaVprintfSpecs h userExt I Zc V).toContracts "vsnprintf" =
      some (vsnprintfSpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_vsnprintf
        (fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])).toCallContract := by
    have h1 : gzwaVprintfSpecs h userExt I Zc V "vsnprintf" =
        some (vsnprintfSpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_vsnprintf
          (fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])) := by
      dsimp only [gzwaVprintfSpecs]
      rw [SpecEnv.insert_ne _ _ (by rw [V.sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [Zc.sym_eq]; decide),
        SpecEnv.insert_ne _ _ (by rw [I.sym_eq]; decide),
        SpecEnv.insert_ne _ _ (by rw [(gz_errorCoreSpec h userExt).sym_eq]; decide)]
      exact SpecEnv.insert_self _ _
    simp [SpecEnv.toContracts, h1]
  gzwaSpecOfVC (gzwaVprintfSpecs h userExt I Zc V) gzwriteTU_fn_gzvprintf {} h.prog_fns_gzvprintf
    (fun q hq => by
      simp only [gzwriteTU_fn_gzvprintf, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl)
    rfl (fun file own args hslot hx => gzwa_extraVp_mono file own args hslot hx)
    (gzwa_vcFn_conseq (gzwa_vprintf_vcClosed h userExt _ he I Zc V hi hz hv hp)
      (fun _ _ _ hp => gzwa_vpPreC_of_pre hp) (fun _ _ _ _ _ _ hp hpo => gzwa_vpPost_of_postC hp hpo))

end Zlib.Proof.GzwriteApi
