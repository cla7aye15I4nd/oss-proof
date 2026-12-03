import Zlib.Proof.Gzwrite.Api.Flush2

/-! # Public write functions: `FrozenCallSpec` from a body VC (`Zlib.Proof.GzwriteApiSpec`)

`gzwaSpecOfVC`: the frame lemmas of `FrozenCallSpec.of_vcFn_local` for `GzwaPre` / `GzwaPost` (extension, stack,
drop, pre monotonicity given the `extra` monotonicity), and the spec constructor.  `gzwaFlushSpec`: the body spec of
`gzflush` (the `Bflush` argument of `frozenGzwriteSpecsB`) from segments 1-3 and the named continuation
`GzwaFlushTail3Hyp`. -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwaPost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {idx : Nat} {retOk : Val → Prop}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzwaPost prog gEnv m0 os0 idx retOk m os args rv m1 os') :
    GzwaPost prog gEnv m0 os0 idx retOk m os args rv m2 os' := by
  rcases hpo with ⟨hr, ⟨heff, hstr⟩ | ⟨gb, hgb, hall⟩⟩
  · exact ⟨hr, Or.inl ⟨heff.post_ext hle hblks, hstr⟩⟩
  · exact ⟨hr, Or.inr ⟨gb, hgb, fun gw hb hi => let ⟨gw', F, hR⟩ := hall gw hb hi;
      ⟨gw', F.post_ext hle hblks, hR.congr_block (hblks gb)⟩⟩⟩

theorem gzwaPost_spp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {idx : Nat}
    {extra : Val → BlockSet → Mem → OSState → List Val → Prop} {retOk : Val → Prop}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzwaPre prog gEnv m0 os0 idx extra m_clean os args)
    (hpo : GzwaPost prog gEnv m0 os0 idx retOk m os args rv m' os') :
    StackPostPreserved m m' (fun _ => False) := by
  obtain ⟨hlib0, file, hfile, hcase⟩ := hp
  have hlib := hslot.libGlobalsOk hlib0
  rcases hpo with ⟨_, ⟨heff, hstr⟩ | ⟨gb, hgb, hall⟩⟩
  · exact heff.to_stackPostPreserved_lib hlib hstr (fun b _ _ _ => ⟨touchesBlock_nil b, id⟩)
  · rw [hfile] at hgb; cases hgb
    rcases hcase with ⟨hnull, _⟩ | ⟨gw, hgwf, hinv, _⟩
    · cases hnull
    · simp only [Val.ptr.injEq, and_true] at hgwf; subst hgwf
      obtain ⟨gw', F, _⟩ := hall gw rfl (hslot.mono_gzStateInv hinv)
      exact F.1.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem gzwaPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {idx : Nat}
    {extra : Val → BlockSet → Mem → OSState → List Val → Prop} {retOk : Val → Prop}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzwaPre prog gEnv m0 os0 idx extra m_clean os args)
    (hpo : GzwaPost prog gEnv m0 os0 idx retOk m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  have hspp := gzwaPost_spp hslot hp hpo
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h),
    fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzwaPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {idx : Nat}
    {extra : Val → BlockSet → Mem → OSState → List Val → Prop} {retOk : Val → Prop}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzwaPre prog gEnv m0 os0 idx extra m_clean os args)
    (hpo : GzwaPost prog gEnv m0 os0 idx retOk m os args rv m_after os') :
    GzwaPost prog gEnv m0 os0 idx retOk m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (gzwaPost_stack hslot hp hpo).2.1
  have hlib0 := hp.1
  rcases hpo with ⟨hr, ⟨heff, hstr⟩ | ⟨gb, hgb, hall⟩⟩
  · exact ⟨hr, Or.inl ⟨heff.post_drop hslot (fun _ _ h => h), hstr⟩⟩
  · refine ⟨hr, Or.inr ⟨gb, hgb, fun gw hbid hinv_c => ?_⟩⟩
    obtain ⟨gw', F, hR⟩ := hall gw hbid (hslot.mono_gzStateInv hinv_c)
    have hgzn : gb ∉ bs := by
      obtain ⟨gblk, hgb', hgk, _⟩ := hinv_c.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
      rw [hbid] at hgb'; exact hslot.not_mem_of_some hgb'
    exact ⟨gw', F.drop hslot hstk hlib0, hR.congr_block (dropBlks_blocks_not_mem _ _ hgzn)⟩

theorem gzwaPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {idx : Nat}
    {extra : Val → BlockSet → Mem → OSState → List Val → Prop}
    (hextra : ∀ {m_clean m : Mem} {os : OSState} {bs : List BlockId} file own args,
      StackSlotExt bs m_clean m → extra file own m_clean os args → extra file own m os args)
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzwaPre prog gEnv m0 os0 idx extra m_clean os args) :
    GzwaPre prog gEnv m0 os0 idx extra m os args := by
  obtain ⟨hlib0, file, hfile, hcase⟩ := hp
  refine ⟨hslot.libGlobalsOk hlib0, file, hfile, ?_⟩
  rcases hcase with ⟨hn, hx⟩ | ⟨gw, hf, hinv, hfr, hsv, hms, hx, hR⟩
  · exact Or.inl ⟨hn, hextra _ _ _ hslot hx⟩
  · have hga : m.blocks gw.gzBid = m_clean.blocks gw.gzBid :=
      hslot.agree gw.gzBid (hslot.not_mem_of_some hinv.2.1.choose_spec.1)
    exact Or.inr ⟨gw, hf, hslot.mono_gzStateInv hinv, hfr, hslot.osStrerrorValid hsv, hms.congr_block hga rfl,
      hextra _ _ _ hslot hx, hR.congr_block hga⟩

/-- The body spec of a public write function from its `vcFn`. -/
noncomputable def gzwaSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {idx : Nat} {extra : Val → BlockSet → Mem → OSState → List Val → Prop} {retOk : Val → Prop}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (fn : FnDef) (cfg : AnnConfig)
    (hfn : prog.fns fn.name = some fn) (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret : fn.retTy.isVoid = false)
    (hextra : ∀ {m_clean m : Mem} {os : OSState} {bs : List BlockId} file own args,
      StackSlotExt bs m_clean m → extra file own m_clean os args → extra file own m os args)
    (hvc : vcFn prog zlibPointerConfig specs fn (annotateCStmt cfg fn.body)
      (GzwaPre prog gEnv m0 os0 idx extra) (GzwaPost prog gEnv m0 os0 idx retOk))
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (GzwaPre prog gEnv m0 os0 idx extra) (GzwaPost prog gEnv m0 os0 idx retOk) :=
  FrozenCallSpec.of_vcFn_local specs fn (annotateCStmt cfg fn.body) _ _ hfn (erase_annotateCStmt _ _) hsc
    (Or.inl hret) gzwaPost_ext (gzwaPre_mono hextra) gzwaPost_stack
    (fun hslot hp hpo => gzwaPost_drop hslot hp hpo) hvc

/-- **`gzflush` body spec** (`Bflush`) from segments 1-3 and the continuation `GzwaFlushTail3Hyp`. -/
noncomputable def gzwaFlushSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (HT3 : GzwaFlushTail3Hyp prog gEnv m0 os0 specs.toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzflush
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  gzwaSpecOfVC specs gzwriteTU_fn_gzflush {} h.prog_fns_gzflush
    (fun q hq => by simp only [gzwriteTU_fn_gzflush, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl)
    rfl (fun _ _ _ _ hx => hx)
    (gzwa_flush_vc h userExt specs (gzwa_flush_tail h userExt hlu_e (gzwa_flush_tail2 HT3)))

end Zlib.Proof.GzwriteApi
