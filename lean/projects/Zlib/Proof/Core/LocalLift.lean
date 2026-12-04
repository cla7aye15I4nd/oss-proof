import VCGen.LocalEffect
import Zlib.Proof.Core.ZlibStructs
import Zlib.Proof.Core.VCGenBridge

/-!
# Zlib Local Effect Lifting & End-to-End `ContractSafe` Bridges (`Zlib.Proof.LocalLift`)

Bridges the zlib-agnostic `C99.Proof.LocalEffect` abstractions into `Zlib.Spec.ContractSafe`
and `ZlibInv`:
1. `FuncBodySpec.to_callSpec`, `HeapBodySpec.to_callSpec`, and `StackSlotExt`-based
   `zcalloc` / `zcfree` / `zError` `CallSpec` / `CallSafeSpec` wrappers.
2. `OSLocalEffect.to_{framePreserved, noHeapLeak, libGlobalsOk}` and `LocalEffect` counterparts.
3. `LocalEffect_to_ZlibInv`, `LocalEffect_to_ZlibInv_ro`, and untouched-witness preservation
   (`LocalEffect_to_ZlibInv_untouched_stream`, `LocalEffect_to_ZlibInv_untouched_gz`,
   `LocalEffect_to_ZlibInv_untouched_others`).
4. `LocalCall_to_ContractSafe`, `LocalCall_to_ContractSafe_variadic`, and
   `LocalCallSpec_to_ContractSafe`, plus direct bridges from `VCGen.CallSafeSpec` /
   `CallSpec` (`vcCallSafeSpec_to_ContractSafe`, `vcCallSpec_to_ContractSafe`,
   `VCGen.CallSafeSpec.to_zlibCallSafeSpec`).
5. `SafeUserCallbacks` `CallSafeSpec` wrappers (`inFuncCallbackSpec`, `outFuncCallbackSpec`,
   `zcallocCallSafeSpec`, `zcfreeCallSafeSpec`).
6. End-to-end validations on `adler32_z` (`adler32_z_callSpec`, `adler32_z_localLift_safe`)
   and `zlibVersion` (`CallSpec.of_vcFn_local` + `CallSafeSpec.of_vcFnSafe_local` -> `ContractSafe`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

/-! ## 1. `FuncBodySpec` / `HeapBodySpec` -> `CallSpec` & Callee Wrappers -/

/-- Lift a `FuncBodySpec` (read-only extension) into a terminating `VCGen.CallSpec`
using bundled `StackSlotExt` framing hypotheses. -/
def FuncBodySpec.to_callSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {Pre : Mem → List Val → Prop} {Post : Mem → List Val → Val → Mem → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hnonvar : fn.variadic = false)
    (hsimp : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hvoid : fn.retTy.isVoid = true → fn.retTy = .void)
    (hret : ∀ m args ret m', Pre m args → Post m args ret m' →
      if fn.retTy.isVoid then ret = .void else Sem.castVal m' fn.retTy ret = some ret)
    (hpre_mono : ∀ {m_clean m : Mem} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean args → Pre m args)
    (hpost_drop : ∀ {m_clean m m_after : Mem} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean args → ROExt m m_after →
      Post m args rv m_after → Post m_clean args rv (dropBlks m_after bs))
    (hspec : FuncBodySpec prog cfg ext fn Pre Post)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    CallSpec prog cfg ext :=
  WPTermFnSpec.to_callSpec
    { pre := fun m _ args => Pre m args
      post := fun m os args rv m' os' => os' = os ∧ ROExt m m' ∧ Post m args rv m'
      hfn := hfn
      hnonvar := hnonvar
      hsc := fun p hp => isScalarPlaceTy_of_isSimpleParamTy (hsimp p hp)
      hvoid := hvoid
      hret := fun m _ args ret m' _ hp ⟨_, _, hpo⟩ => hret m args ret m' hp hpo
      hspec := fun args env blks m m1 os base callEnv callBlks fs ctx k Q hp hlen hpush hcont =>
        hspec args env blks m m1 os base callEnv callBlks fs ctx k Q hp hlen hpush
          (fun ret m' hro hpo => hcont ret m' os ⟨rfl, hro, hpo⟩) }
    (fun hslot hp => hpre_mono hslot hp)
    (fun _ _ ⟨_, hro, _⟩ =>
      let ⟨hle, hstk⟩ := ROExt.stack_pres hro
      ⟨hle, fun _ _ blk hb hk => hstk _ blk hb hk, fun _ blk hb hk => ⟨blk, hstk _ blk hb hk, hk⟩⟩)
    (fun hslot hp ⟨hos, hro, hpo⟩ =>
      ⟨hos, ROExt.post_stack_drop hslot hro, hpost_drop hslot hp hro hpo⟩)

/-- Lift a `HeapBodySpec` (allocating/freeing heap blocks, pure OS) into a terminating
`VCGen.CallSpec` using bundled `StackSlotExt` framing hypotheses. -/
def HeapBodySpec.to_callSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {Pre : Mem → List Val → Prop} {Post : Mem → List Val → Val → Mem → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hnonvar : fn.variadic = false)
    (hsimp : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hvoid : fn.retTy.isVoid = true → fn.retTy = .void)
    (hret : ∀ m args ret m', Pre m args → Post m args ret m' →
      if fn.retTy.isVoid then ret = .void else Sem.castVal m' fn.retTy ret = some ret)
    (hpre_mono : ∀ {m_clean m : Mem} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean args → Pre m args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean args → Post m args rv m' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean args → Post m args rv m_after →
      Post m_clean args rv (dropBlks m_after bs))
    (hspec : HeapBodySpec prog cfg ext fn Pre Post)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    CallSpec prog cfg ext :=
  WPTermFnSpec.to_callSpec
    { pre := fun m _ args => Pre m args
      post := fun m os args rv m' os' => os' = os ∧ Post m args rv m'
      hfn := hfn
      hnonvar := hnonvar
      hsc := fun p hp => isScalarPlaceTy_of_isSimpleParamTy (hsimp p hp)
      hvoid := hvoid
      hret := fun m _ args ret m' _ hp ⟨_, hpo⟩ => hret m args ret m' hp hpo
      hspec := fun args env blks m m1 os base callEnv callBlks fs ctx k Q hp hlen hpush hcont =>
        hspec args env blks m m1 os base callEnv callBlks fs ctx k Q hp hlen hpush
          (fun ret m' hpo => hcont ret m' os ⟨rfl, hpo⟩) }
    (fun hslot hp => hpre_mono hslot hp)
    (fun hslot hp ⟨_, hpo⟩ => hpost_stack hslot hp hpo)
    (fun hslot hp ⟨hos, hpo⟩ => ⟨hos, hpost_drop hslot hp hpo⟩)

/-- Terminating `CallSpec` for `zcalloc` (via `VCGenBridge.zcalloc_vcTermSpec`). -/
def zcallocCallSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    CallSpec prog zlibPointerConfig (zlibExt userExt) :=
  zcalloc_vcTermSpec hlib

/-- Conditionally terminating `CallSafeSpec` for `zcalloc`. -/
def zcallocCallSafeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    VCGen.CallSafeSpec prog zlibPointerConfig (zlibExt userExt) :=
  zcalloc_vcSpec hlib

/-- Terminating `CallSpec` for `zcfree` (via `VCGenBridge.zcfree_vcTermSpec`). -/
def zcfreeCallSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    CallSpec prog zlibPointerConfig (zlibExt userExt) :=
  zcfree_vcTermSpec hlib

/-- Conditionally terminating `CallSafeSpec` for `zcfree`. -/
def zcfreeCallSafeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    VCGen.CallSafeSpec prog zlibPointerConfig (zlibExt userExt) :=
  zcfree_vcSpec hlib

/-- Terminating `CallSpec` for `zError` (via `VCGenBridge.zError_vcTermSpec`). -/
def zErrorCallSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    CallSpec prog zlibPointerConfig ext :=
  zError_vcTermSpec hlib

/-- Conditionally terminating `CallSafeSpec` for `zError`. -/
def zErrorCallSafeSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    VCGen.CallSafeSpec prog zlibPointerConfig ext :=
  zError_vcSpec hlib

/-! ## 2. `OSLocalEffect` / `LocalEffect` -> Zlib Invariants & Framing -/

private theorem OSLocalEffect.blocks_eq_of_isSome {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    {b : BlockId} (hs : (m.blocks b).isSome = true)
    (hnt : ¬ TouchesBlock mr b) (hnm : ¬ mb b) (hnf : ¬ f b)
    (hne : b ≠ os.errnoBlk) (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) :
    m'.blocks b = m.blocks b :=
  heff.2.2.2.2.1 b hs hnt hnm hnf hne hse

/-- Discharge `Zlib.Spec.FramePreserved m m' allowed` from an `OSLocalEffect`. -/
theorem OSLocalEffect.to_framePreserved {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {allowed : BlockSet}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    (hpres : ∀ b, (m.blocks b).isSome = true → ¬ allowed b →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ f b ∧ b ≠ os.errnoBlk ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (halloc : ∀ b, m.blocks b = none → ¬ allowed b → ¬ a b) :
    FramePreserved m m' allowed := by
  refine ⟨?_, ?_⟩
  · intro b hs hna
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpres b hs hna
    exact OSLocalEffect.blocks_eq_of_isSome heff hs h1 h2 h3 h4 h5
  · intro b blk hnone hsome hna
    obtain ⟨_, _, hdisj⟩ := heff.2.2.2.2.2.2.2.2.2 b blk hnone hsome
    rcases hdisj with hro | ⟨ha, _, _⟩
    · exact hro
    · exact False.elim (halloc b hnone hna ha)

/-- Discharge `Zlib.Spec.FramePreserved m m' allowed` from a pure-OS `LocalEffect`. -/
theorem LocalEffect.to_framePreserved {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {allowed : BlockSet}
    (heff : LocalEffect m m' os os' mr mb a f)
    (hpres : ∀ b, (m.blocks b).isSome = true → ¬ allowed b →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ f b)
    (halloc : ∀ b, m.blocks b = none → ¬ allowed b → ¬ a b) :
    FramePreserved m m' allowed := by
  refine ⟨?_, ?_⟩
  · intro b hs hna
    obtain ⟨h1, h2, h3⟩ := hpres b hs hna
    exact heff.2.2.1 b hs h1 h2 h3
  · intro b blk hnone hsome hna
    obtain ⟨_, _, hdisj⟩ := heff.2.2.2.2.2 b blk hnone hsome
    rcases hdisj with hro | ⟨ha, _, _⟩
    · exact hro
    · exact False.elim (halloc b hnone hna ha)

/-- Discharge `Zlib.Spec.NoHeapLeak m m' owned'` from an `OSLocalEffect`. -/
theorem OSLocalEffect.to_noHeapLeak {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {owned' : BlockSet}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    (hown : ∀ b, a b → owned' b) :
    NoHeapLeak m m' owned' := by
  intro b blk hm' hk
  cases hm : m.blocks b with
  | some _ => exact Or.inl (by simp)
  | none =>
    obtain ⟨_, _, hdisj⟩ := heff.2.2.2.2.2.2.2.2.2 b blk hm hm'
    rcases hdisj with ⟨hgk, _⟩ | ⟨ha, _, _⟩
    · rw [hk] at hgk; cases hgk
    · exact Or.inr (hown b ha)

/-- Discharge `Zlib.Spec.NoHeapLeak m m' owned'` from a pure-OS `LocalEffect`. -/
theorem LocalEffect.to_noHeapLeak {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {owned' : BlockSet}
    (heff : LocalEffect m m' os os' mr mb a f)
    (hown : ∀ b, a b → owned' b) :
    NoHeapLeak m m' owned' :=
  OSLocalEffect.to_noHeapLeak (LocalEffect.to_osLocalEffect heff) hown

/-- Discharge `Zlib.Spec.OSStepPreserved m os os'` from an `OSLocalEffect`. -/
theorem OSLocalEffect.to_osStepPreserved {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f) :
    OSStepPreserved m os os' := by
  refine ⟨heff.2.1, heff.2.2.1, fun b hs => ?_⟩
  rcases heff.2.2.2.1 with heq | ⟨bid, _, hbid, hnone, _⟩
  · exact Or.inl (heq ▸ hs)
  · rw [hbid, Option.some.injEq] at hs; subst hs; exact Or.inr (by simp [hnone])

/-- Preserve `LibGlobalsOk` across an `OSLocalEffect` when all `m0` blocks (except `os0.errnoBlk`)
remain untouched and `os.strerrorBlk` is disjoint from `m0`. -/
theorem OSLocalEffect.to_libGlobalsOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (heff : OSLocalEffect m m' os os' mr mb a f)
    (hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ f b ∧ (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (hstr_err : os.strerrorBlk = some os.errnoBlk → os'.strerrorBlk = os.strerrorBlk) :
    LibGlobalsOk prog gEnv m0 os0 m' os' := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  have herr_eq : os'.errnoBlk = os.errnoBlk := heff.2.1
  obtain ⟨eblk, heblk, hsz, hal, hperm, hkind⟩ := hbase.errnoValid
  have hnf_err : ¬ f os.errnoBlk := by
    intro hf
    obtain ⟨blk0, hb0, hk0, _⟩ := heff.2.2.2.2.2.2.2.1 os.errnoBlk hf
    rw [heblk] at hb0; cases hb0
    rw [hkind] at hk0; cases hk0
  obtain ⟨eblk', heblk', hmeta, _⟩ := heff.2.2.2.2.2.2.1 eblk heblk hnf_err hstr_err
  refine ⟨hall, hnon, ?_, herr_eq.trans hbase.errnoBlkEq, ?_,
    fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
  · intro b hm0b hne
    have hmeq : m.blocks b = m0.blocks b := hbase.roGlobals b hm0b hne
    have hms : (m.blocks b).isSome = true := by rw [hmeq]; exact hm0b
    obtain ⟨hnt, hnm, hnf, hse⟩ := hm0 b hm0b hne
    have hne' : b ≠ os.errnoBlk := by rw [hbase.errnoBlkEq]; exact hne
    exact (OSLocalEffect.blocks_eq_of_isSome heff hms hnt hnm hnf hne' hse).trans hmeq
  · exact ⟨eblk', herr_eq ▸ heblk', hmeta.1.trans hsz, hmeta.2.1.trans hal,
      hmeta.2.2.1.trans hperm, hmeta.2.2.2.1.trans hkind⟩

/-- Preserve `LibGlobalsOk` across a pure-OS `LocalEffect`. -/
theorem LocalEffect.to_libGlobalsOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (heff : LocalEffect m m' os os' mr mb a f)
    (hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ f b) :
    LibGlobalsOk prog gEnv m0 os0 m' os' := by
  refine OSLocalEffect.to_libGlobalsOk hlib (LocalEffect.to_osLocalEffect heff) ?_
    (fun _ => heff.2.1 ▸ rfl)
  intro b hb hne
  obtain ⟨h1, h2, h3⟩ := hm0 b hb hne
  exact ⟨h1, h2, h3, fun _ => heff.2.1 ▸ rfl⟩

private theorem owned_heap_of_witnesses {tags : TypeEnv} {gEnv : Env} {m' : Mem}
    {owned' : BlockSet}
    {streamWits' : List ((BlockId × Int64) × StreamWit)} {gzWits' : List GzWitness}
    (hown_iff : ∀ b, owned' b ↔ b ∈ allOwnedList streamWits' gzWits')
    (hsw_inv : ∀ p ∈ streamWits', StreamStateInv tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned' p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned' ibw.winBid))
    (hgz_inv : ∀ gw ∈ gzWits', GzStateInv tags gEnv m' gw)
    {b : BlockId} (hb : owned' b) :
    ∃ blk, m'.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
  have hmem := (hown_iff b).mp hb
  simp only [allOwnedList, List.mem_append, List.mem_flatMap] at hmem
  rcases hmem with ⟨p, hp, hbp⟩ | ⟨gw, hgw, hbgw⟩
  · exact (hsw_inv p hp).1.owned_heap b hbp
  · exact (hgz_inv gw hgw).owned_heap b hbgw

private theorem empty_noOwned_of_witnesses {v' : ClientView} {owned' : BlockSet}
    {streamWits' : List ((BlockId × Int64) × StreamWit)} {gzWits' : List GzWitness}
    (hsw_map : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams)
    (hgz_map : gzWits'.map GzWitness.gzBid = v'.gzFiles)
    (hown_iff : ∀ b, owned' b ↔ b ∈ allOwnedList streamWits' gzWits')
    (hv : v'.isEmpty) : ∀ b, ¬ owned' b := by
  rcases hv with ⟨hvs, hvg⟩
  have hsw_nil : streamWits' = [] := by
    cases streamWits' with
    | nil => rfl
    | cons _ _ => simp [hvs] at hsw_map
  have hgz_nil : gzWits' = [] := by
    cases gzWits' with
    | nil => rfl
    | cons _ _ => simp [hvg] at hgz_map
  intro b hb
  have hmem := (hown_iff b).mp hb
  simp [allOwnedList, hsw_nil, hgz_nil] at hmem

/-- A library-owned block is not the `errno` block. -/
theorem ZlibInv.owned_ne_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) {b : BlockId} (hb : owned b) : b ≠ os.errnoBlk := by
  rw [hinv.toBaseInv.errnoBlkEq]; exact (hinv.owned_heap_not_m0 hb).2.2

/-- A block with more than 4 bytes in bounds is not the 4-byte `errno` block. -/
theorem ZlibInv.ne_errno_of_inBounds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) {b : BlockId} {blk : Block} {off : Int64} {n : Nat}
    (hb : m.blocks b = some blk) (hin : Mem.inBounds blk off n = true) (hn : 4 < n) : b ≠ os.errnoBlk := by
  intro he; subst he
  obtain ⟨eblk, heb, hesz, _⟩ := hinv.toBaseInv.errnoValid
  rw [hb] at heb; cases heb
  have := (inBounds_iff.mp hin); omega

/-- A `z_stream` cell is not the 4-byte `errno` block. -/
theorem ZlibInv.ne_errno_of_zstream {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) {b : BlockId} {off : Int64}
    (htc : TypedCell prog.tags m (.ptr b off) (.structTy "z_stream_s")) : b ≠ os.errnoBlk := by
  obtain ⟨_, _, blk, hp, hb, _, hin, _⟩ := htc
  cases hp
  have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init hinv.toAllProps).sizeEq
  rw [hsz] at hin
  exact hinv.ne_errno_of_inBounds hb hin (by decide)

/-- `ErrnoReadable` across an `OSLocalEffect` whose footprint (ranges, block-level writes, frees)
leaves the errno block out. -/
theorem ErrnoReadable.of_osLocalEffect {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb al fr : BlockId → Prop} (h : ErrnoReadable m os) (heff : OSLocalEffect m m' os os' mr mb al fr)
    (hnt : ¬ TouchesBlock mr os.errnoBlk) (hnm : ¬ mb os.errnoBlk) (hnf : ¬ fr os.errnoBlk)
    (hse : os.strerrorBlk = some os.errnoBlk → os'.strerrorBlk = os.strerrorBlk) :
    ErrnoReadable m' os' := by
  obtain ⟨eblk, heb, hc⟩ := h
  obtain ⟨eblk', heb', _, hc'⟩ := heff.2.2.2.2.2.2.1 eblk heb hnf hse
  refine ⟨eblk', ?_, hc' hc hnt hnm⟩
  rw [heff.2.1]; exact heb'

/-- `errno` outside a single-range footprint. -/
theorem errno_fp_single {e sb : BlockId} {lo hi : Nat} {mb : BlockId → Prop} (hne : sb ≠ e) (hmb : ¬ mb e) :
    ¬ TouchesBlock [(sb, lo, hi)] e ∧ ¬ mb e :=
  ⟨fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact hne hrb, hmb⟩

/-- A registered stream cell is not the 4-byte `errno` block (its `state` field is 8 bytes wide). -/
theorem ZlibInv.stream_ne_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) {key : BlockId × Int64} {k : StreamKind}
    (hbk : (key, k) ∈ v.streams) : key.1 ≠ os.errnoBlk := by
  intro he
  rcases hinv with ⟨hbase, hall, _, _, streamWits, gzWits, hms, _, _, _, _, hst, _⟩
  rw [← hms] at hbk
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hbk
  have hb : p.1 = key := congrArg Prod.fst hpe
  have hst_f := (hst p hp).1.state_eq
  rw [hb, he] at hst_f
  obtain ⟨eb0, heb0, hesz0, _⟩ := hbase.errnoValid
  unfold readField? Sem.readVal Mem.readBytes at hst_f
  rw [hall.base.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
  have hbad : Mem.inBounds eb0 (key.2 + 56) 8 = false := by
    unfold Mem.inBounds; rw [hesz0]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  cases ha : Mem.isAligned eb0 (key.2 + 56) 8 <;>
    simp [ha, CTy.unqual, heb0, hbad, guard, bind, Option.bind] at hst_f

/-- Preserve `ZlibInv` across an `OSLocalEffect` given updated stream and `gzFile` witnesses. -/
theorem OSLocalEffect_to_ZlibInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v v' : ClientView} {owned owned' : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    (hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (streamWits' : List ((BlockId × Int64) × StreamWit)) (gzWits' : List GzWitness)
    (hsw_map : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams)
    (hgz_map : gzWits'.map GzWitness.gzBid = v'.gzFiles)
    (hnd_v : StreamsDisjoint v')
    (hnd_all : (allOwnedList streamWits' gzWits').Nodup)
    (hown_iff : ∀ b, owned' b ↔ b ∈ allOwnedList streamWits' gzWits')
    (hsw_inv : ∀ p ∈ streamWits', StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned' p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned' ibw.winBid))
    (hgz_inv : ∀ gw ∈ gzWits', GzStateInv prog.tags gEnv m' gw)
    (hgz_safe : ∀ gw ∈ gzWits', GzStrmMsgSafe prog.tags m' os' gw.gzBid)
    (hgz_rest : ∀ gw ∈ gzWits', GzRest prog.tags m' gw.gzBid)
    (hstr_new : ∀ key k, (key, k) ∈ v'.streams → (key, k) ∉ v.streams →
      ∃ blk, m.blocks key.1 = some blk ∧ blk.perm = .rw)
    (herrno : (¬ TouchesBlock mr os.errnoBlk ∧ ¬ mb os.errnoBlk) ∨ ErrnoReadable m' os') :
    ZlibInv prog gEnv m0 os0 v' owned' m' os' := by
  have hstr_err : os.strerrorBlk = some os.errnoBlk → os'.strerrorBlk = os.strerrorBlk := by
    intro hs
    exact False.elim ((hinv.strerrorValid hs).2.2.1 rfl)
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os' :=
    OSLocalEffect.to_libGlobalsOk hinv.toLibGlobalsOk heff hm0 hstr_err
  have hown_active : ∀ b, owned' b → (m'.blocks b).isSome = true := by
    intro b hb
    obtain ⟨blk, hm'b, _, _⟩ := owned_heap_of_witnesses hown_iff hsw_inv hgz_inv hb
    simp [hm'b]
  have hempty : v'.isEmpty → ∀ b, ¬ owned' b :=
    empty_noOwned_of_witnesses hsw_map hgz_map hown_iff
  have hstr_active : ∀ key k, (key, k) ∈ v'.streams → (m'.blocks key.1).isSome = true := by
    intro key k hmem
    rw [← hsw_map] at hmem
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
    have hkey : p.1 = key := congrArg Prod.fst hpe
    subst hkey
    rcases hsw_inv p hp with ⟨hss, hnotown, _⟩
    have hown_st : owned' p.2.stBid := (hown_iff _).mpr (mem_allOwnedList_of_stream hp p.2.stBid_mem_ownedList)
    have hne : p.1.1 ≠ p.2.stBid := fun heq => hnotown (heq ▸ hown_st)
    rcases readField?_ptr_ne_some_blk hne hss.state_eq with ⟨blk, hblk⟩
    simp [hblk]
  have hbase' : BaseInv m0 os0 v' owned' m' os' :=
    ⟨hlib'.2.2.roGlobals, hlib'.2.2.errnoBlkEq, hlib'.2.2.errnoValid, hown_active, hempty, hstr_active⟩
  refine ⟨hbase', hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, streamWits', gzWits',
    hsw_map, hgz_map, hnd_v, hnd_all, hown_iff, hsw_inv, hgz_inv, ?_, fun gb hgb => ?_, fun gb hgb => ?_, ?_, ?_⟩
  rotate_right
  · rcases herrno with ⟨ht, hm⟩ | h
    · obtain ⟨eblk, he, hc⟩ := hinv.errnoReadable
      obtain ⟨_, heb0, _, _, _, hek⟩ := hinv.toBaseInv.errnoValid
      have hnf : ¬ freed os.errnoBlk := fun hf => by
        obtain ⟨_, hb, hk, _⟩ := heff.2.2.2.2.2.2.2.1 _ hf
        rw [heb0] at hb; cases hb; rw [hek] at hk; cases hk
      obtain ⟨e', he', _, himp⟩ := heff.2.2.2.2.2.2.1 eblk he hnf (fun hs => False.elim ((hinv.strerrorValid hs).2.2.1 rfl))
      exact ⟨e', by rw [heff.2.1]; exact he', himp hc ht hm⟩
    · exact h
  rotate_left
  · obtain ⟨gw, hg, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits'.map GzWitness.gzBid by rw [hgz_map]; exact hgb)
    exact hgz_safe gw hg
  · obtain ⟨gw, hg, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits'.map GzWitness.gzBid by rw [hgz_map]; exact hgb)
    exact hgz_rest gw hg
  · intro key k hbk hs
    by_cases hold : (key, k) ∈ v.streams
    · rcases heff.2.2.2.1 with hstr_eq | ⟨bid, _, h3s, hm_none, _⟩
      · exact hinv.strerrorApart key k hold (by rw [← hstr_eq]; exact hs)
      · rw [h3s] at hs; cases hs
        have hsome := hinv.stream_blk_some hold
        rw [hm_none] at hsome; cases hsome
    · obtain ⟨blk, hmb, hperm⟩ := hstr_new key k hbk hold
      rcases heff.2.2.2.1 with hstr_eq | ⟨bid, _, h3s, hm_none, _⟩
      · obtain ⟨_, _, _, sblk, hsb, _, hsp⟩ := hinv.strerrorValid (by rw [← hstr_eq]; exact hs)
        rw [hmb] at hsb; cases hsb; rw [hperm] at hsp; cases hsp
      · rw [h3s] at hs; cases hs; rw [hmb] at hm_none; cases hm_none
  intro b hbs'
  rcases heff.2.2.2.1 with hstr_eq | ⟨bid, blk, h3s, hm_none, hm'_some, _, _, hgk, hgp, _⟩
  · have hbs : os.strerrorBlk = some b := hstr_eq ▸ hbs'
    obtain ⟨_, hm0b_none, hne_old, blk, hm_b, hgk, hgp⟩ := hinv.strerrorValid hbs
    have hnf : ¬ freed b := by
      intro hf
      obtain ⟨blk0, hb0, hk0, _⟩ := heff.2.2.2.2.2.2.2.1 b hf
      rw [hm_b] at hb0; cases hb0
      rw [hgk] at hk0; cases hk0
    have hblk' : ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .global ∧ blk'.perm = .ro := by
      by_cases htm : TouchesBlock mr b ∨ mb b
      · obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.2.2.1 b blk hm_b hne_old htm hnf (fun _ => hstr_eq)
        exact ⟨blk', hb', hmeta.2.2.2.1.trans hgk, hmeta.2.2.1.trans hgp⟩
      · have hnot := not_or.mp htm
        have heq := OSLocalEffect.blocks_eq_of_isSome heff (by simp [hm_b]) hnot.1 hnot.2 hnf hne_old (fun _ => hstr_eq)
        exact ⟨blk, heq.trans hm_b, hgk, hgp⟩
    obtain ⟨blk', hm'b, hgk', hgp'⟩ := hblk'
    have hno' : ¬ owned' b := by
      intro hown
      obtain ⟨blk_h, hm'h, hk_h, _⟩ := owned_heap_of_witnesses hown_iff hsw_inv hgz_inv hown
      rw [hm'b] at hm'h; cases hm'h
      rw [hgk'] at hk_h; cases hk_h
    exact ⟨hno', hm0b_none, heff.2.1 ▸ hne_old, blk', hm'b, hgk', hgp'⟩
  · rw [h3s] at hbs'
    have hbid : bid = b := Option.some.inj hbs'
    subst hbid
    have hm0_none : (m0.blocks bid).isNone = true := by
      cases hm0b : m0.blocks bid with
      | none => rfl
      | some blk0 =>
        exfalso
        by_cases hne0 : bid = os0.errnoBlk
        · subst hne0
          obtain ⟨eblk, heblk, _⟩ := hinv.toBaseInv.errnoValid
          rw [hinv.toBaseInv.errnoBlkEq] at heblk
          rw [hm_none] at heblk
          cases heblk
        · have heq := hinv.toBaseInv.roGlobals bid (by simp [hm0b]) hne0
          rw [hm_none, hm0b] at heq; cases heq
    have hne_err : bid ≠ os'.errnoBlk := by
      intro heq
      obtain ⟨eblk, heblk, _⟩ := hinv.toBaseInv.errnoValid
      rw [← heff.2.1, ← heq, hm_none] at heblk
      cases heblk
    have hno' : ¬ owned' bid := by
      intro hown
      obtain ⟨blk_h, hm'h, hk_h, _⟩ := owned_heap_of_witnesses hown_iff hsw_inv hgz_inv hown
      rw [hm'_some] at hm'h; cases hm'h
      rw [hgk] at hk_h; cases hk_h
    exact ⟨hno', hm0_none, hne_err, blk, hm'_some, hgk, hgp⟩

/-- Preserve `ZlibInv` across a pure-OS `LocalEffect` given updated stream and `gzFile` witnesses. -/
theorem LocalEffect_to_ZlibInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v v' : ClientView} {owned owned' : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : LocalEffect m m' os os' mr mb alloced freed)
    (hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b)
    (streamWits' : List ((BlockId × Int64) × StreamWit)) (gzWits' : List GzWitness)
    (hsw_map : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams)
    (hgz_map : gzWits'.map GzWitness.gzBid = v'.gzFiles)
    (hnd_v : StreamsDisjoint v')
    (hnd_all : (allOwnedList streamWits' gzWits').Nodup)
    (hown_iff : ∀ b, owned' b ↔ b ∈ allOwnedList streamWits' gzWits')
    (hsw_inv : ∀ p ∈ streamWits', StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned' p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned' ibw.winBid))
    (hgz_inv : ∀ gw ∈ gzWits', GzStateInv prog.tags gEnv m' gw)
    (hgz_safe : ∀ gw ∈ gzWits', GzStrmMsgSafe prog.tags m' os' gw.gzBid)
    (hgz_rest : ∀ gw ∈ gzWits', GzRest prog.tags m' gw.gzBid)
    (hstr_new : ∀ key k, (key, k) ∈ v'.streams → (key, k) ∉ v.streams →
      ∃ blk, m.blocks key.1 = some blk ∧ blk.perm = .rw)
    (herrno : (¬ TouchesBlock mr os.errnoBlk ∧ ¬ mb os.errnoBlk) ∨ ErrnoReadable m' os') :
    ZlibInv prog gEnv m0 os0 v' owned' m' os' := by
  refine OSLocalEffect_to_ZlibInv hinv (LocalEffect.to_osLocalEffect heff) ?_ streamWits' gzWits'
    hsw_map hgz_map hnd_v hnd_all hown_iff hsw_inv hgz_inv hgz_safe hgz_rest hstr_new herrno
  intro b hb hne
  obtain ⟨h1, h2, h3⟩ := hm0 b hb hne
  exact ⟨h1, h2, h3, fun _ => heff.2.1 ▸ rfl⟩

/-- Preserve `ZlibInv` verbatim across a read-only extension `ROExt m m'`. -/
theorem LocalEffect_to_ZlibInv_ro {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hro : ROExt m m') :
    ZlibInv prog gEnv m0 os0 v owned m' os :=
  ZlibInv.roExt hinv hro

private theorem OSLocalEffect.preservesBlockMeta {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    {b : BlockId} (hnf : ¬ f b)
    (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) :
    PreservesBlockMeta m m' b := by
  intro blk hb
  by_cases hne : b = os.errnoBlk
  · subst hne
    obtain ⟨eblk', he', hmeta, _⟩ := heff.2.2.2.2.2.2.1 blk hb hnf hse
    exact ⟨eblk', he', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
  · by_cases htm : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.2.2.1 b blk hb hne htm hnf hse
      exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
    · have hnot := not_or.mp htm
      have heq := OSLocalEffect.blocks_eq_of_isSome heff (by simp [hb]) hnot.1 hnot.2 hnf hne hse
      exact ⟨blk, heq.trans hb, rfl, rfl, rfl, rfl, rfl⟩

/-- Functions permitted by `StreamCallGuard` to share a block with another registered stream. -/
def streamMultiOps : List String :=
  ["deflateInit_", "deflateInit2_", "deflateReset", "deflateResetKeep", "deflateSetDictionary",
   "deflateEnd", "deflateCopy", "deflate", "deflateParams", "inflateInit_", "inflateInit2_",
   "inflateReset", "inflateReset2", "inflateResetKeep", "inflateSetDictionary", "inflateSync",
   "inflateEnd", "inflateCopy", "inflate", "inflateBackInit_", "inflateBackEnd"]

/-- If `mr` does not overlap `[lo, hi)` on block `b`, `OSLocalEffect` preserves block metadata and
all bytes in `[lo, hi)`. -/
theorem OSLocalEffect.block_bytes_eq_on_range {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    {lo hi : Nat}
    (hdisj : ∀ r ∈ mr, r.1 = b → r.2.2 ≤ lo ∨ hi ≤ r.2.1)
    (hnm : ¬ mb b) (hnf : ¬ f b) (hne : b ≠ os.errnoBlk)
    (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
      ∀ i, lo ≤ i → i < hi → blk'.bytes i = blk.bytes i := by
  by_cases ht : TouchesBlock mr b
  · obtain ⟨blk', hb', hmeta, hbytes⟩ := heff.2.2.2.2.2.1 b blk hb hne (Or.inl ht) hnf hse
    refine ⟨blk', hb', hmeta, fun i h1 h2 => hbytes hnm i ?_⟩
    rintro ⟨r, hr, hrb, hlo, hhi⟩
    rcases hdisj r hr hrb with hle | hge <;> omega
  · exact ⟨blk, (OSLocalEffect.blocks_eq_of_isSome heff (by simp [hb]) ht hnm hnf hne hse).trans hb,
      ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩

/-- Equality of `readBytes` on `[off, off + len)` from `BlockMetaEq` and byte agreement on `[off, off + len)`. -/
theorem readBytes_eq_of_block_bytes_eq {m m' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    {blk blk' : Block} (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hmeta : BlockMetaEq blk blk') (_h0 : 0 ≤ off.toInt)
    (hbytes : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + len → blk'.bytes i = blk.bytes i) :
    m'.readBytes b off len = m.readBytes b off len := by
  unfold Mem.readBytes
  have hin : Mem.inBounds blk' off len = Mem.inBounds blk off len := by
    simp [Mem.inBounds, hmeta.1]
  simp only [hb', hb, hin, bind, Option.bind]
  cases Mem.inBounds blk off len
  · rfl
  · simp only [guard, Pure.pure]
    apply congrArg some
    apply List.map_congr_left
    intro i hi
    have hlt : i < len := List.mem_range.mp hi
    exact hbytes (off.toInt.toNat + i) (by omega) (by omega)

/-- Equality of `readVal` for a scalar/pointer field lying inside `[off, off + 112)` whenever
block metadata and bytes in `[off, off + 112)` are preserved (works even if `off + foff` wraps `Int64`). -/
theorem readVal_eq_of_cell112_bytes_eq {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {foff fsz : Nat} {fty : CTy} {blk blk' : Block}
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hmeta : BlockMetaEq blk blk') (h0 : 0 ≤ off.toInt)
    (hsz : sizeofTy tags fty = fsz) (hin112 : foff + fsz ≤ 112)
    (hbytes : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + 112 → blk'.bytes i = blk.bytes i) :
    Sem.readVal tags m' b (Int64.ofInt (off.toInt + foff)) fty =
    Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty := by
  have hrb : ∀ n, n ≤ fsz → m'.readBytes b (Int64.ofInt (off.toInt + foff)) n =
      m.readBytes b (Int64.ofInt (off.toInt + foff)) n := by
    intro n hn
    let roff := Int64.ofInt (off.toInt + foff)
    change m'.readBytes b roff n = m.readBytes b roff n
    by_cases hneg : roff.toInt < 0
    · unfold Mem.readBytes
      have h1 : Mem.inBounds blk' roff n = false := by
        unfold Mem.inBounds; simp [show ¬ (0 ≤ roff.toInt) by omega]
      have h2 : Mem.inBounds blk roff n = false := by
        unfold Mem.inBounds; simp [show ¬ (0 ≤ roff.toInt) by omega]
      simp [hb', hb, h1, h2, guard, bind, Option.bind]
      rfl
    · have hr0 : 0 ≤ roff.toInt := by omega
      have hhi : off.toInt + foff < 2 ^ 63 := by
        have hlt := off.toInt_lt
        refine Classical.byContradiction fun hge => ?_
        have hrw : roff.toInt = off.toInt + foff - 2 ^ 64 := by
          change (BitVec.ofInt 64 (off.toInt + foff)).toInt = _
          rw [BitVec.toInt_ofInt, Int.bmod_def]
          have hmod : (off.toInt + foff) % ((2 ^ 64 : Nat) : Int) = off.toInt + foff :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod]
          split <;> omega
        omega
      have hreq : roff.toInt = off.toInt + foff := C99.Proof.int64_ofInt_toInt (by omega) hhi
      exact readBytes_eq_of_block_bytes_eq hb hb' hmeta hr0 (fun i h1 h2 =>
        hbytes i (by omega) (by omega))
  have hal : Mem.isAligned blk' (Int64.ofInt (off.toInt + foff)) =
      Mem.isAligned blk (Int64.ofInt (off.toInt + foff)) := by
    funext al; simp [Mem.isAligned, hmeta.2.2.2.2]
  have hsz_unq : sizeofTy tags fty.unqual = fsz := by
    rw [sizeofTy_unqual, hsz]
  generalize Int64.ofInt (off.toInt + foff) = roff at hrb hal ⊢
  unfold Sem.readVal
  cases hut : fty.unqual with
  | array _ _ => rfl
  | «int» k =>
    have hk : k.bytes = fsz := by rw [← hsz_unq, hut]; simp [sizeofTy]
    simp [CTy.unqual, CTy.intKind?, hb', hb, hal, hrb k.bytes (by omega)]
  | enumTy nm isU =>
    have hk : (if isU then IntKind.u32 else IntKind.i32).bytes = fsz := by
      rw [← hsz_unq, hut]; cases isU <;> simp [sizeofTy] <;> rfl
    have hle : (if isU then IntKind.u32 else IntKind.i32).bytes ≤ fsz := by omega
    simp [CTy.unqual, CTy.intKind?, hb', hb, hal, hrb _ hle]
  | ptr _ =>
    have hk : (8 : Nat) = fsz := by rw [← hsz_unq, hut]; simp [sizeofTy]
    simp [hb', hb, hal, hrb 8 (by omega)]
  | fnPtr _ _ _ =>
    have hk : (8 : Nat) = fsz := by rw [← hsz_unq, hut]; simp [sizeofTy]
    simp [hb', hb, hal, hrb 8 (by omega)]
  | bitField base w sh =>
    have hk : (sh + w + 7) / 8 = fsz := by rw [← hsz_unq, hut]; simp [sizeofTy, sizeofAux]
    simp only [hrb ((sh + w + 7) / 8) (by omega)]
  | vaList =>
    have hk : (24 : Nat) = fsz := by rw [← hsz_unq, hut]; simp [sizeofTy]
    simp [sizeofTy, hrb 24 (by omega)]
  | bool =>
    have hk : (1 : Nat) = fsz := by rw [← hsz_unq, hut]; simp [sizeofTy, sizeofAux]
    simp only [hrb 1 (by omega)]
  | flt fk =>
    cases hik : Sem.fltIntKind? fk with
    | none => simp [hik]
    | some ik =>
      have hk : ik.bytes = fsz := by
        rw [← hsz_unq, hut]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> simp [sizeofTy, sizeofAux] <;> rfl
      simp [hik, hb', hb, hal, hrb ik.bytes (by omega)]
  | «void» | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
  | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl

/-- All 6 `ClientFrame`-protected `z_stream_s` fields agree when metadata and bytes in `[off, off + 112)` agree. -/
theorem readField?_zstream_protected_eq {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {blk blk' : Block} (hok : StructLayoutOK tags zStreamSchema)
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hmeta : BlockMetaEq blk blk') (h0 : 0 ≤ off.toInt)
    (hbytes : ∀ i, off.toInt.toNat ≤ i → i < off.toInt.toNat + 112 → blk'.bytes i = blk.bytes i) :
    ∀ fld ∈ ["state", "zalloc", "zfree", "opaque", "adler", "data_type"],
      readField? tags m' (.ptr b off) "z_stream_s" fld =
      readField? tags m (.ptr b off) "z_stream_s" fld := by
  have hfd : ∀ (fd : FieldDesc), fd ∈ zStreamSchema.fields → fd.off + fd.sz ≤ 112 →
      readField? tags m' (.ptr b off) "z_stream_s" fd.name =
      readField? tags m (.ptr b off) "z_stream_s" fd.name := by
    intro fd hmem hin
    have hfl : fieldLayout? tags (.structTy "z_stream_s") fd.name = some (fd.off, fd.ty) :=
      hok.fieldLayoutSome fd hmem
    have hfsz := (hok.fieldSizesAligns fd hmem).1
    unfold readField?
    simp only [hfl, bind, Option.bind]
    exact readVal_eq_of_cell112_bytes_eq hb hb' hmeta h0 hfsz hin hbytes
  intro fld hfld
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
  rcases hfld with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hfd ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩ (by simp [zStreamSchema]) (by decide)
  · exact hfd ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩ (by simp [zStreamSchema]) (by decide)
  · exact hfd ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩ (by simp [zStreamSchema]) (by decide)
  · exact hfd ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩ (by simp [zStreamSchema]) (by decide)
  · exact hfd ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩ (by simp [zStreamSchema]) (by decide)
  · exact hfd ⟨"data_type", 88, .int .i32, 4, 4⟩ (by simp [zStreamSchema]) (by decide)

/-- Non-target stream `readBytes` preservation from `OSLocalEffect` when `hmut_ok` excludes `userWrite`
and any same-block multi-stream op preserves the disjoint stream cell. -/
theorem OSLocalEffect.nonTarget_stream_readBytes_eq
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned owned' : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {c : FnContract ClientView} {args : List Val}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    (hownf : OwnedFresh m owned owned')
    (hmut_ok : ∀ b, (m.blocks b).isSome = true → (TouchesBlock mr b ∨ mb b ∨ freed b) →
      owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
      False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b)
    (hguard : StreamCallGuard prog.tags owned v m c args)
    (hmulti : ∀ key k, (key, k) ∈ v.streams → c.modSet prog.tags owned v m args key.1 →
      c.fnName ∈ streamMultiOps → args[0]? ≠ some (.ptr key.1 key.2) →
      m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
      m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) :
    ∀ key k, (key, k) ∈ v.streams →
      (args[0]? ≠ some (.ptr key.1 key.2) ∨
        (match c.paramTys[0]?.map CTy.unqual with | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
      m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
      m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
  intro key k hmem hnt
  by_cases hmod : c.modSet prog.tags owned v m args key.1
  · obtain ⟨hpty, hcase⟩ := hguard key k hmem hmod
    rcases hcase with harg0 | ⟨target, _, _, hfnIn, _⟩
    · exfalso
      rcases hnt with hne | hbad
      · exact hne harg0
      · cases h0 : c.paramTys[0]?.map CTy.unqual with
        | none => simp [h0] at hpty
        | some t =>
          cases t with
          | ptr inner => simp [h0] at hpty hbad; exact hbad hpty
          | _ => simp [h0] at hpty
    · have hne : args[0]? ≠ some (.ptr key.1 key.2) := by
        rcases hnt with hne | hbad
        · exact hne
        · exfalso
          cases h0 : c.paramTys[0]?.map CTy.unqual with
          | none => simp [h0] at hpty
          | some t =>
            cases t with
            | ptr inner => simp [h0] at hpty hbad; exact hbad hpty
            | _ => simp [h0] at hpty
      exact hmulti key k hmem hmod hfnIn hne
  · have hsome := hInv.stream_blk_some hmem
    have hnot_own : ¬ owned key.1 := by
      rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
      rw [← hms] at hmem
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
      have hkey : p.1 = key := congrArg Prod.fst hpe
      subst hkey; exact (hst p hp).2.1
    have hnot_own' : ¬ owned' key.1 := fun ho' =>
      (hownf key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
    have hne_err : key.1 ≠ os.errnoBlk := hInv.stream_ne_errno hmem
    have hne_str : os.strerrorBlk ≠ some key.1 := hInv.strerrorApart key k hmem
    have hne_str' : os'.strerrorBlk ≠ some key.1 := by
      rcases heff.2.2.2.1 with heq | ⟨bid, _, hbid, hnone, _⟩
      · rwa [heq]
      · rw [hbid]; intro heq; injection heq with hbe; subst hbe; rw [hnone] at hsome; cases hsome
    have hnot_touch : ¬ TouchesBlock mr key.1 ∧ ¬ mb key.1 ∧ ¬ freed key.1 := by
      have hbad : ¬ (TouchesBlock mr key.1 ∨ mb key.1 ∨ freed key.1) := by
        intro htm
        rcases hmut_ok key.1 hsome htm with h | h | h | h | h | h | h
        · exact hnot_own h
        · exact hnot_own' h
        · exact hmod h
        · exact h
        · exact hne_err h
        · exact hne_str h
        · exact hne_str' h
      exact ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr (Or.inl h)), fun h => hbad (Or.inr (Or.inr h))⟩
    have hbeq : m'.blocks key.1 = m.blocks key.1 :=
      OSLocalEffect.blocks_eq_of_isSome heff hsome hnot_touch.1 hnot_touch.2.1 hnot_touch.2.2 hne_err
        (fun hs => absurd hs hne_str)
    simp [Mem.readBytes, hbeq]

/-- Helper for `hmulti` when a call's `OSLocalEffect` only mutates cell `[soff, soff+112)` on `sb`
(with `args[0]? = some (.ptr sb soff)`) or blocks disjoint from all registered streams, and
`mb`/`freed` do not hit any registered stream block. -/
theorem OSLocalEffect.nonTarget_readBytes_of_cell
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {c : FnContract ClientView} {args : List Val}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    (hguard : StreamCallGuard prog.tags owned v m c args)
    {sb : BlockId} {soff : Int64} (harg0 : args[0]? = some (.ptr sb soff)) (hsoff0 : 0 ≤ soff.toInt)
    (hmr : ∀ r ∈ mr,
      (r.1 = sb ∧ r.2.1 = soff.toInt.toNat ∧ r.2.2 = soff.toInt.toNat + 112) ∨
      (∀ key k, (key, k) ∈ v.streams → r.1 ≠ key.1))
    (hmb : ∀ key k, (key, k) ∈ v.streams → ¬ mb key.1)
    (hfr : ∀ key k, (key, k) ∈ v.streams → ¬ freed key.1) :
    ∀ key k, (key, k) ∈ v.streams → c.modSet prog.tags owned v m args key.1 →
      c.fnName ∈ streamMultiOps → args[0]? ≠ some (.ptr key.1 key.2) →
      m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
      m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
  intro key k hmem hmod _ hne
  have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init hInv.toAllProps).sizeEq
  rw [hsz]
  obtain ⟨_, hcase⟩ := hguard key k hmem hmod
  rcases hcase with hbad | ⟨target, htar, hsep, _⟩
  · exact absurd hbad hne
  · rw [harg0] at htar; injection htar with htar; subst htar
    rw [hsz] at hsep
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hmem)
    have hk0 : 0 ≤ key.2.toInt := hInv.streamsDisjoint.2.1 _ hmem
    have hdisj : ∀ r ∈ mr, r.1 = key.1 → r.2.2 ≤ key.2.toInt.toNat ∨ key.2.toInt.toNat + 112 ≤ r.2.1 := by
      intro r hr hrb
      rcases hmr r hr with ⟨h1, h2, h3⟩ | hne_r
      · have hkb : key.1 = sb := hrb.symm.trans h1
        subst hkb
        simp only [SeparatedSlices, DisjointByteRanges] at hsep
        rcases hsep with h | h | h | h | h
        · omega
        · omega
        · exact absurd rfl h
        · left; omega
        · right; omega
      · exact absurd hrb (hne_r key k hmem)
    obtain ⟨blk', hb', hmeta, hbytes⟩ := OSLocalEffect.block_bytes_eq_on_range heff hblk hdisj
      (hmb key k hmem) (hfr key k hmem) (hInv.stream_ne_errno hmem)
      (fun hs => absurd hs (hInv.strerrorApart key k hmem))
    exact readBytes_eq_of_block_bytes_eq hblk hb' hmeta hk0 hbytes

/-- Helper for `hmulti` when writes inside `sb` are governed by `PreservesOutsideRange m m' sb soff 112`
and any non-`sb` registered stream block is unchanged (`m'.blocks key.1 = m.blocks key.1`). -/
theorem nonTarget_readBytes_of_por
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {c : FnContract ClientView} {args : List Val}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hguard : StreamCallGuard prog.tags owned v m c args)
    {sb : BlockId} {soff : Int64} (harg0 : args[0]? = some (.ptr sb soff)) (_hsoff0 : 0 ≤ soff.toInt)
    (hpor : PreservesOutsideRange m m' sb soff 112)
    (hother : ∀ key k, (key, k) ∈ v.streams → c.modSet prog.tags owned v m args key.1 →
      key.1 ≠ sb → m'.blocks key.1 = m.blocks key.1) :
    ∀ key k, (key, k) ∈ v.streams → c.modSet prog.tags owned v m args key.1 →
      c.fnName ∈ streamMultiOps → args[0]? ≠ some (.ptr key.1 key.2) →
      m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
      m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
  intro key k hmem hmod _ hne
  by_cases hkb : key.1 = sb
  · have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init hInv.toAllProps).sizeEq
    rw [hsz]
    obtain ⟨_, hcase⟩ := hguard key k hmem hmod
    rcases hcase with hbad | ⟨target, htar, hsep, _⟩
    · exact absurd hbad hne
    · rw [harg0] at htar; injection htar with htar; subst htar
      rw [hsz] at hsep
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hmem)
      have hk0 : 0 ≤ key.2.toInt := hInv.streamsDisjoint.2.1 _ hmem
      have hblk_sb : m.blocks sb = some blk := hkb ▸ hblk
      obtain ⟨blk', hblk', hbytes⟩ := hpor.2 blk hblk_sb
      have hmeta : BlockMetaEq blk blk' := by
        obtain ⟨blk'', hblk'', h1, h2, h3, h4, h5⟩ := hpor.1 blk hblk_sb
        rw [hblk'] at hblk''; cases hblk''; exact ⟨h1, h2, h3, h4, h5⟩
      have hbytes' : ∀ i, key.2.toInt.toNat ≤ i → i < key.2.toInt.toNat + 112 → blk'.bytes i = blk.bytes i := by
        intro i h1 h2
        apply hbytes i
        simp only [SeparatedSlices, DisjointByteRanges] at hsep
        rcases hsep with h | h | h | h | h
        · omega
        · omega
        · exact absurd hkb.symm h
        · right; omega
        · left; omega
      exact readBytes_eq_of_block_bytes_eq hblk (hkb ▸ hblk') hmeta hk0 hbytes'
  · have hbeq := hother key k hmem hmod hkb
    simp [Mem.readBytes, hbeq]

/-- Caller writes may share the stream allocation when they preserve the stream's protected fields. -/
theorem StreamStateInv.of_preserved_fields {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {p : (BlockId × Int64) × StreamWit} (hp : StreamStateInv tags gEnv m p.1 p.2.kind p.2)
    (hfields : ∀ fld ∈ ["state", "zalloc", "zfree", "opaque", "adler", "data_type"],
      readField? tags m' (.ptr p.1.1 p.1.2) "z_stream_s" fld = readField? tags m (.ptr p.1.1 p.1.2) "z_stream_s" fld)
    (hown : ∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b)
    (hwin_ib : ∀ ibw, p.2 = .inflateBack ibw →
      ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk)) :
    StreamStateInv tags gEnv m' p.1 p.2.kind p.2 := by
  have hpres_own : ∀ b ∈ p.2.ownedList, m'.blocks b = m.blocks b := by
    intro b hb
    obtain ⟨blk, hbm, _, _⟩ := hp.owned_heap b hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hown b hb
    exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
  have hsa :
      readField? tags m' (.ptr p.1.1 p.1.2) "z_stream_s" "state" =
        readField? tags m (.ptr p.1.1 p.1.2) "z_stream_s" "state" ∧
      readField? tags m' (.ptr p.1.1 p.1.2) "z_stream_s" "zalloc" =
        readField? tags m (.ptr p.1.1 p.1.2) "z_stream_s" "zalloc" ∧
      readField? tags m' (.ptr p.1.1 p.1.2) "z_stream_s" "zfree" =
        readField? tags m (.ptr p.1.1 p.1.2) "z_stream_s" "zfree" ∧
      readField? tags m' (.ptr p.1.1 p.1.2) "z_stream_s" "opaque" =
        readField? tags m (.ptr p.1.1 p.1.2) "z_stream_s" "opaque" :=
    ⟨hfields _ (by simp), hfields _ (by simp), hfields _ (by simp), hfields _ (by simp)⟩
  rcases p with ⟨key, sw⟩
  cases sw with
  | deflate dw =>
    refine ⟨DeflateStateInv.congr_blocks hpres_own
      ⟨hsa.1, hsa.2.1, hsa.2.2.1, hsa.2.2.2, hfields _ (by simp)⟩ hp.1, ?_⟩
    obtain ⟨dt, hdt⟩ := hp.2.1
    exact ⟨⟨dt, by simpa only [readIntField?, hfields "data_type" (by simp)] using hdt⟩,
      hp.2.2.congr_block (hpres_own dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList]))⟩
  | inflate iw =>
    exact InflateStateInv.congr_blocks rfl hpres_own hsa hroG hp
  | inflateBack ibw =>
    dsimp only [StreamStateInv, StreamWit.kind] at hp ⊢
    obtain ⟨hnf_w, hse_w⟩ := hwin_ib ibw rfl
    have hwin_m : Writable m (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) :=
      hp.2.2.2.2.2.1
    have hwin' : Writable m' (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) :=
      (OSLocalEffect.preservesBlockMeta heff hnf_w hse_w).writable hwin_m
    exact InflateBackInv.congr_blocks
      (hpres_own ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList]))
      hwin' hsa hp

/-- Preserve `StreamStateInv` for a sibling stream witness `p` in block `sb` using
`PreservesOutsideRange m m' sb soff 112` when `p.1` is disjoint from `(sb, soff, 112)`. -/
theorem StreamStateInv.of_por {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hok : StructLayoutOK tags zStreamSchema)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {sb : BlockId} {soff : Int64} (hpor : PreservesOutsideRange m m' sb soff 112)
    {p : (BlockId × Int64) × StreamWit} (hp : StreamStateInv tags gEnv m p.1 p.2.kind p.2)
    (hp_not_own : ¬ (p.1.1 ∈ p.2.ownedList))
    (hp0 : 0 ≤ p.1.2.toInt) (hkb : p.1.1 = sb)
    (hdisj : DisjointByteRanges sb soff 112 p.1.1 p.1.2 112)
    (hown : ∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b)
    (hwin_ib : ∀ ibw, p.2 = .inflateBack ibw →
      ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk)) :
    StreamStateInv tags gEnv m' p.1 p.2.kind p.2 := by
  have hst_blk : ∃ blk, m.blocks p.1.1 = some blk := by
    have hne : p.1.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ p.2.stBid_mem_ownedList)
    exact readField?_ptr_ne_some_blk hne hp.state_eq
  obtain ⟨blk, hblk⟩ := hst_blk
  have hblk_sb : m.blocks sb = some blk := hkb ▸ hblk
  obtain ⟨blk', hblk', hbytes⟩ := hpor.2 blk hblk_sb
  have hmeta : BlockMetaEq blk blk' := by
    obtain ⟨blk'', hblk'', h1, h2, h3, h4, h5⟩ := hpor.1 blk hblk_sb
    rw [hblk'] at hblk''; cases hblk''; exact ⟨h1, h2, h3, h4, h5⟩
  have hbytes' : ∀ i, p.1.2.toInt.toNat ≤ i → i < p.1.2.toInt.toNat + 112 → blk'.bytes i = blk.bytes i := by
    intro i h1 h2
    apply hbytes i
    simp only [DisjointByteRanges] at hdisj
    rcases hdisj with h | h | h
    · exact absurd hkb.symm h
    · right; omega
    · left; omega
  exact StreamStateInv.of_preserved_fields heff hp
    (readField?_zstream_protected_eq hok hblk (hkb ▸ hblk') hmeta hp0 hbytes') hown hroG hwin_ib

/-- Preserve `StreamStateInv` for an untouched stream witness `p` across an `OSLocalEffect`. -/
theorem LocalEffect_to_ZlibInv_untouched_stream {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {p : (BlockId × Int64) × StreamWit} (hp : StreamStateInv tags gEnv m p.1 p.2.kind p.2)
    (hp_not_own : ¬ (p.1.1 ∈ p.2.ownedList))
    (hsb : ¬ TouchesBlock mr p.1.1 ∧ ¬ mb p.1.1 ∧ ¬ freed p.1.1 ∧ p.1.1 ≠ os.errnoBlk ∧
      (os.strerrorBlk = some p.1.1 → os'.strerrorBlk = os.strerrorBlk))
    (hown : ∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b)
    (hwin_ib : ∀ ibw, p.2 = .inflateBack ibw →
      ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk)) :
    StreamStateInv tags gEnv m' p.1 p.2.kind p.2 := by
  have hst_some : (m.blocks p.1.1).isSome = true := by
    have hne : p.1.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ p.2.stBid_mem_ownedList)
    have hst_f : readField? tags m (.ptr p.1.1 p.1.2) "z_stream_s" "state" = some (.ptr p.2.stBid 0) :=
      hp.state_eq
    obtain ⟨_, live⟩ := readField?_ptr_ne_some_blk hne hst_f
    simp [live]
  have hsb_eq : m'.blocks p.1.1 = m.blocks p.1.1 :=
    OSLocalEffect.blocks_eq_of_isSome heff hst_some hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 hsb.2.2.2.2
  exact StreamStateInv.of_preserved_fields heff hp
    (fun _ _ => readField?_congr_block tags hsb_eq) hown hroG hwin_ib

/-- Preserve `StreamStateInv` for a stream witness `p` whose 112-byte cell is disjoint from `mr`
(even if another stream in the same block `p.1.1` is mutated by `mr`). -/
theorem LocalEffect_to_ZlibInv_untouched_stream_range {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hok : StructLayoutOK tags zStreamSchema)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {p : (BlockId × Int64) × StreamWit} (hp : StreamStateInv tags gEnv m p.1 p.2.kind p.2)
    (hp_not_own : ¬ (p.1.1 ∈ p.2.ownedList))
    (hp0 : 0 ≤ p.1.2.toInt)
    (hsb : (∀ r ∈ mr, r.1 = p.1.1 → r.2.2 ≤ p.1.2.toInt.toNat ∨ p.1.2.toInt.toNat + 112 ≤ r.2.1) ∧
      ¬ mb p.1.1 ∧ ¬ freed p.1.1 ∧ p.1.1 ≠ os.errnoBlk ∧
      (os.strerrorBlk = some p.1.1 → os'.strerrorBlk = os.strerrorBlk))
    (hown : ∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b)
    (hwin_ib : ∀ ibw, p.2 = .inflateBack ibw →
      ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk)) :
    StreamStateInv tags gEnv m' p.1 p.2.kind p.2 := by
  have hst_blk : ∃ blk, m.blocks p.1.1 = some blk := by
    have hne : p.1.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ p.2.stBid_mem_ownedList)
    exact readField?_ptr_ne_some_blk hne hp.state_eq
  obtain ⟨blk, hblk⟩ := hst_blk
  obtain ⟨blk', hblk', hmeta, hbytes⟩ := OSLocalEffect.block_bytes_eq_on_range heff hblk
    hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 hsb.2.2.2.2
  exact StreamStateInv.of_preserved_fields heff hp
    (readField?_zstream_protected_eq hok hblk hblk' hmeta hp0 hbytes) hown hroG hwin_ib

/-- Preserve `GzStateInv` for an untouched `gzFile` witness `gw` across an `OSLocalEffect`. -/
theorem LocalEffect_to_ZlibInv_untouched_gz {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {gw : GzWitness} (hg : GzStateInv tags gEnv m gw)
    (hown : ∀ b ∈ gw.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b) :
    GzStateInv tags gEnv m' gw := by
  refine GzStateInv.congr_blocks (fun b hb => ?_) hroG hg
  obtain ⟨blk, hbm, _, _⟩ := hg.owned_heap b hb
  obtain ⟨h1, h2, h3, h4, h5⟩ := hown b hb
  exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5

/-- `GzStrmMsgSafe` for an untouched live `gzFile` block across an `OSLocalEffect` that keeps
`os.strerrorBlk` (same untouched-block side conditions as `LocalEffect_to_ZlibInv_untouched_gz`). -/
theorem ZlibInv.gzSafe_untouched {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed) (hstr : os'.strerrorBlk = os.strerrorBlk)
    {gw : GzWitness} (hgv : gw.gzBid ∈ v.gzFiles) (hg : GzStateInv prog.tags gEnv m gw)
    (hunt : ¬ TouchesBlock mr gw.gzBid ∧ ¬ mb gw.gzBid ∧ ¬ freed gw.gzBid ∧ gw.gzBid ≠ os.errnoBlk ∧
      (os.strerrorBlk = some gw.gzBid → os'.strerrorBlk = os.strerrorBlk)) :
    GzStrmMsgSafe prog.tags m' os' gw.gzBid := by
  obtain ⟨blk, hbm, _, _⟩ := hg.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  exact (hinv.gzMsgSafe gw.gzBid hgv).congr_block
    (OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) hunt.1 hunt.2.1 hunt.2.2.1 hunt.2.2.2.1 hunt.2.2.2.2) hstr

/-- `GzStrmMsgSafe` for a `gzFile` witness whose `gz_state` block is unchanged. -/
theorem ZlibInv.gzSafe_of_blocks {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState} {gzWits : List GzWitness}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) (hmg : gzWits.map GzWitness.gzBid = v.gzFiles)
    {gw : GzWitness} (hgw : gw ∈ gzWits) (hblk : m'.blocks gw.gzBid = m.blocks gw.gzBid)
    (hstr : os'.strerrorBlk = os.strerrorBlk) :
    GzStrmMsgSafe prog.tags m' os' gw.gzBid :=
  (hinv.gzMsgSafe gw.gzBid (by rw [← hmg]; exact List.mem_map_of_mem hgw)).congr_block hblk hstr

/-- `GzWriteRest` for a `gzFile` witness whose `gz_state` block is unchanged. -/
theorem ZlibInv.gzRest_of_blocks {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState} {gzWits : List GzWitness}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) (hmg : gzWits.map GzWitness.gzBid = v.gzFiles)
    {gw : GzWitness} (hgw : gw ∈ gzWits) (hblk : m'.blocks gw.gzBid = m.blocks gw.gzBid) :
    GzRest prog.tags m' gw.gzBid :=
  (hinv.gzRest gw.gzBid (by rw [← hmg]; exact List.mem_map_of_mem hgw)).congr_block hblk

/-- `GzWriteRest` for an untouched live `gzFile` block (side conditions of `ZlibInv.gzSafe_untouched`). -/
theorem ZlibInv.gzRest_untouched {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {gw : GzWitness} (hgv : gw.gzBid ∈ v.gzFiles) (hg : GzStateInv prog.tags gEnv m gw)
    (hunt : ¬ TouchesBlock mr gw.gzBid ∧ ¬ mb gw.gzBid ∧ ¬ freed gw.gzBid ∧ gw.gzBid ≠ os.errnoBlk ∧
      (os.strerrorBlk = some gw.gzBid → os'.strerrorBlk = os.strerrorBlk)) :
    GzRest prog.tags m' gw.gzBid := by
  obtain ⟨blk, hbm, _, _⟩ := hg.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  exact (hinv.gzRest gw.gzBid hgv).congr_block
    (OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) hunt.1 hunt.2.1 hunt.2.2.1 hunt.2.2.2.1 hunt.2.2.2.2)

/-- Same as `ZlibInv.gzSafe_untouched` for a pure `LocalEffect` (`os' = os`). -/
theorem ZlibInv.gzSafe_untouched_local {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : LocalEffect m m' os os' mr mb alloced freed)
    {gw : GzWitness} (hgv : gw.gzBid ∈ v.gzFiles) (hg : GzStateInv prog.tags gEnv m gw)
    (hunt : ¬ TouchesBlock mr gw.gzBid ∧ ¬ mb gw.gzBid ∧ ¬ freed gw.gzBid) :
    GzStrmMsgSafe prog.tags m' os' gw.gzBid := by
  obtain ⟨blk, hbm, _, _⟩ := hg.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  exact (hinv.gzMsgSafe gw.gzBid hgv).congr_block
    (heff.2.2.1 gw.gzBid (by simp [hbm]) hunt.1 hunt.2.1 hunt.2.2) (by rw [heff.2.1])

/-- Batch preservation of untouched stream and `gzFile` witnesses across an `OSLocalEffect`. -/
theorem LocalEffect_to_ZlibInv_untouched_others {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {owned' : BlockSet}
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {streamWits : List ((BlockId × Int64) × StreamWit)} {gzWits : List GzWitness}
    (hsw_old : ∀ p ∈ streamWits, StreamStateInv tags gEnv m p.1 p.2.kind p.2 ∧ ¬ (p.1.1 ∈ p.2.ownedList))
    (hgz_old : ∀ gw ∈ gzWits, GzStateInv tags gEnv m gw)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b)
    (P_sw : (BlockId × Int64) × StreamWit → Prop)
    (P_gz : GzWitness → Prop)
    (hsw_unt : ∀ p ∈ streamWits, P_sw p →
      (¬ TouchesBlock mr p.1.1 ∧ ¬ mb p.1.1 ∧ ¬ freed p.1.1 ∧ p.1.1 ≠ os.errnoBlk ∧
        (os.strerrorBlk = some p.1.1 → os'.strerrorBlk = os.strerrorBlk)) ∧
      (∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)) ∧
      (∀ ibw, p.2 = .inflateBack ibw →
        ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk) ∧
        ¬ owned' ibw.winBid) ∧
      ¬ owned' p.1.1)
    (hgz_unt : ∀ gw ∈ gzWits, P_gz gw →
      ∀ b ∈ gw.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)) :
    (∀ p ∈ streamWits, P_sw p → StreamStateInv tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned' p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned' ibw.winBid)) ∧
    (∀ gw ∈ gzWits, P_gz gw → GzStateInv tags gEnv m' gw) := by
  refine ⟨fun p hp hps => ?_, fun gw hg hpg => ?_⟩
  · obtain ⟨hsb, hown, hwin, hnot⟩ := hsw_unt p hp hps
    exact ⟨LocalEffect_to_ZlibInv_untouched_stream heff (hsw_old p hp).1 (hsw_old p hp).2
      hsb hown hroG (fun ibw heq => ⟨(hwin ibw heq).1, (hwin ibw heq).2.1⟩),
      hnot, fun ibw heq => (hwin ibw heq).2.2⟩
  · exact LocalEffect_to_ZlibInv_untouched_gz heff (hgz_old gw hg) (hgz_unt gw hg hpg) hroG

/-- `LocalEffect_to_ZlibInv_untouched_others` plus block equality of untouched `gzFile` blocks
(for `GzStrmMsgSafe` re-establishment via `ZlibInv.gzSafe_of_blocks`). -/
theorem LocalEffect_to_ZlibInv_untouched_others' {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {owned' : BlockSet}
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {streamWits : List ((BlockId × Int64) × StreamWit)} {gzWits : List GzWitness}
    (hsw_old : ∀ p ∈ streamWits, StreamStateInv tags gEnv m p.1 p.2.kind p.2 ∧ ¬ (p.1.1 ∈ p.2.ownedList))
    (hgz_old : ∀ gw ∈ gzWits, GzStateInv tags gEnv m gw)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b)
    (P_sw : (BlockId × Int64) × StreamWit → Prop)
    (P_gz : GzWitness → Prop)
    (hsw_unt : ∀ p ∈ streamWits, P_sw p →
      (¬ TouchesBlock mr p.1.1 ∧ ¬ mb p.1.1 ∧ ¬ freed p.1.1 ∧ p.1.1 ≠ os.errnoBlk ∧
        (os.strerrorBlk = some p.1.1 → os'.strerrorBlk = os.strerrorBlk)) ∧
      (∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)) ∧
      (∀ ibw, p.2 = .inflateBack ibw →
        ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk) ∧
        ¬ owned' ibw.winBid) ∧
      ¬ owned' p.1.1)
    (hgz_unt : ∀ gw ∈ gzWits, P_gz gw →
      ∀ b ∈ gw.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)) :
    ((∀ p ∈ streamWits, P_sw p → StreamStateInv tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned' p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned' ibw.winBid)) ∧
    (∀ gw ∈ gzWits, P_gz gw → GzStateInv tags gEnv m' gw)) ∧
    (∀ gw ∈ gzWits, P_gz gw → ∀ b ∈ gw.ownedList, m'.blocks b = m.blocks b) := by
  refine ⟨LocalEffect_to_ZlibInv_untouched_others heff hsw_old hgz_old hroG P_sw P_gz hsw_unt hgz_unt,
    fun gw hg hpg b hb => ?_⟩
  obtain ⟨blk, hbm, _, _⟩ := (hgz_old gw hg).owned_heap b hb
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgz_unt gw hg hpg b hb
  exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5

/-- Range-disjoint version of `LocalEffect_to_ZlibInv_untouched_others'` preserving sibling streams
in the same block whose 112-byte cells do not overlap `mr`. -/
theorem LocalEffect_to_ZlibInv_untouched_others_range' {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {owned' : BlockSet}
    (hok : StructLayoutOK tags zStreamSchema)
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {streamWits : List ((BlockId × Int64) × StreamWit)} {gzWits : List GzWitness}
    (hsw_old : ∀ p ∈ streamWits, StreamStateInv tags gEnv m p.1 p.2.kind p.2 ∧ ¬ (p.1.1 ∈ p.2.ownedList))
    (hsw_off0 : ∀ p ∈ streamWits, 0 ≤ p.1.2.toInt)
    (hgz_old : ∀ gw ∈ gzWits, GzStateInv tags gEnv m gw)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b)
    (P_sw : (BlockId × Int64) × StreamWit → Prop)
    (P_gz : GzWitness → Prop)
    (hsw_unt : ∀ p ∈ streamWits, P_sw p →
      ((∀ r ∈ mr, r.1 = p.1.1 → r.2.2 ≤ p.1.2.toInt.toNat ∨ p.1.2.toInt.toNat + 112 ≤ r.2.1) ∧
        ¬ mb p.1.1 ∧ ¬ freed p.1.1 ∧ p.1.1 ≠ os.errnoBlk ∧
        (os.strerrorBlk = some p.1.1 → os'.strerrorBlk = os.strerrorBlk)) ∧
      (∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)) ∧
      (∀ ibw, p.2 = .inflateBack ibw →
        ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk) ∧
        ¬ owned' ibw.winBid) ∧
      ¬ owned' p.1.1)
    (hgz_unt : ∀ gw ∈ gzWits, P_gz gw →
      ∀ b ∈ gw.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk)) :
    ((∀ p ∈ streamWits, P_sw p → StreamStateInv tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned' p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned' ibw.winBid)) ∧
    (∀ gw ∈ gzWits, P_gz gw → GzStateInv tags gEnv m' gw)) ∧
    (∀ gw ∈ gzWits, P_gz gw → ∀ b ∈ gw.ownedList, m'.blocks b = m.blocks b) := by
  refine ⟨⟨fun p hp hps => ?_, fun gw hg hpg => LocalEffect_to_ZlibInv_untouched_gz heff (hgz_old gw hg) (hgz_unt gw hg hpg) hroG⟩,
    fun gw hg hpg b hb => ?_⟩
  · obtain ⟨hsb, hown, hwin, hnot⟩ := hsw_unt p hp hps
    exact ⟨LocalEffect_to_ZlibInv_untouched_stream_range hok heff (hsw_old p hp).1 (hsw_old p hp).2
      (hsw_off0 p hp) hsb hown hroG (fun ibw heq => ⟨(hwin ibw heq).1, (hwin ibw heq).2.1⟩),
      hnot, fun ibw heq => (hwin ibw heq).2.2⟩
  · obtain ⟨blk, hbm, _, _⟩ := (hgz_old gw hg).owned_heap b hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hgz_unt gw hg hpg b hb
    exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5

/-! ## 3. Local-Effect `ContractSafe` Bridges -/

private theorem hmut_widen {P1 P2 P3 P4 P5 P6 P7 : Prop}
    (h : P1 ∨ P2 ∨ P3 ∨ False ∨ P5 ∨ P6 ∨ P7) :
    P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · cases h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- Lift a non-variadic API body proof returning `OSLocalEffect` + updated `ZlibInv` + `c.post`
into `Zlib.Spec.ContractSafe` via `ZlibInv_to_ContractSafe`. -/
theorem LocalCall_to_ContractSafe
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    {c : FnContract Zlib.Spec.ClientView} {fn : FnDef}
    {protoRetTy : CTy} {protoParamTys : List CTy}
    (hfn : prog.fns c.fnName = some fn)
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hbody : ∀ v owned m os args base callEnv callBlks m1,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
        (prog.fnStatics fn.name ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) →
      Zlib.Proof.WPSafe prog Zlib.Spec.zlibPointerConfig ext
        (fun ret m' os' =>
          ∃ mr mb alloced freed owned' v',
            OSLocalEffect m m' os os' mr mb alloced freed ∧
            (∀ b, (m.blocks b).isSome = true →
              (TouchesBlock mr b ∨ mb b ∨ freed b) →
              owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
              False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
            (∀ b, alloced b → owned' b) ∧
            OwnedFresh m owned owned' ∧
            c.post prog.tags owned v m args ret m' v' ∧
            ZlibInv prog gEnv m0 os0 v' owned' m' os')
        (.running (.stmt fn.body) callEnv callBlks m1 os
          (.callFrame gEnv [] fn.retTy fn.body [] .returnVal (.stop protoRetTy))))
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine ZlibInv_to_ContractSafe hfn hname hnonvar hproto hptys hsimple ?_
  intro v owned m os args base callEnv callBlks m1 hInv hpre hawt hargDisj hmodStream hpush
  refine Zlib.Proof.WPSafe.mono ?_ (hbody v owned m os args base callEnv callBlks m1
    hInv hpre hawt hargDisj hmodStream hpush)
  intro ret m' os' ⟨mr, mb, alloced, freed, owned', v', heff, hmut_ok, hown_alloc, hownf, hpost, hInv'⟩
  refine ⟨owned', v', hpost,
    OSLocalEffect.nonTarget_stream_readBytes_eq hInv heff hownf hmut_ok hmodStream
      (fun _ _ _ _ hm => absurd hm hnotMulti),
    hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
    ?_, OSLocalEffect.to_noHeapLeak heff hown_alloc, hInv'.empty_owned⟩
  refine OSLocalEffect.to_framePreserved heff ?_ ?_
  · intro b hsome hna
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro htr; exact hna (hmut_widen (hmut_ok b hsome (Or.inl htr)))
    · intro hmb; exact hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inl hmb))))
    · intro hfr; exact hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inr hfr))))
    · intro herr; exact hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr)))))
    · intro hstr; exfalso; exact hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr))))))
  · intro b _ hna ha
    exact hna (Or.inr (Or.inl (hown_alloc b ha)))

/-- Variadic counterpart of `LocalCall_to_ContractSafe`, wrapping `ZlibInv_to_ContractSafe_variadic`. -/
theorem LocalCall_to_ContractSafe_variadic
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    {c : FnContract Zlib.Spec.ClientView} {fn : FnDef}
    {protoRetTy : CTy} {protoParamTys : List CTy}
    (hfn : prog.fns c.fnName = some fn)
    (hname : fn.name = c.fnName)
    (hvar : c.variadic = true ∧ fn.variadic = true)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, true))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hbody : ∀ v owned m os args base callEnv callBlks m1,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys true args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      Sem.pushCallParams prog.tags m base 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics fn.name ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) →
      Zlib.Proof.WPSafe prog Zlib.Spec.zlibPointerConfig ext
        (fun ret m' os' =>
          ∃ mr mb alloced freed owned' v',
            OSLocalEffect m m' os os' mr mb alloced freed ∧
            (∀ b, (m.blocks b).isSome = true →
              (TouchesBlock mr b ∨ mb b ∨ freed b) →
              owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
              False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
            (∀ b, alloced b → owned' b) ∧
            OwnedFresh m owned owned' ∧
            c.post prog.tags owned v m args ret m' v' ∧
            ZlibInv prog gEnv m0 os0 v' owned' m' os')
        (.running (.stmt fn.body) callEnv callBlks m1 os
          (.callFrame gEnv [] fn.retTy fn.body [] .returnVal (.stop protoRetTy))))
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine ZlibInv_to_ContractSafe_variadic hfn hname hvar hproto hptys hsimple ?_
  intro v owned m os args base callEnv callBlks m1 hInv hpre hawt hargDisj hmodStream hpush
  refine Zlib.Proof.WPSafe.mono ?_ (hbody v owned m os args base callEnv callBlks m1
    hInv hpre hawt hargDisj hmodStream hpush)
  intro ret m' os' ⟨mr, mb, alloced, freed, owned', v', heff, hmut_ok, hown_alloc, hownf, hpost, hInv'⟩
  refine ⟨owned', v', hpost,
    OSLocalEffect.nonTarget_stream_readBytes_eq hInv heff hownf hmut_ok hmodStream
      (fun _ _ _ _ hm => absurd hm hnotMulti),
    hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
    ?_, OSLocalEffect.to_noHeapLeak heff hown_alloc, hInv'.empty_owned⟩
  refine OSLocalEffect.to_framePreserved heff ?_ ?_
  · intro b hsome hna
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro htr; exact hna (hmut_widen (hmut_ok b hsome (Or.inl htr)))
    · intro hmb; exact hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inl hmb))))
    · intro hfr; exact hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inr hfr))))
    · intro herr; exact hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr)))))
    · intro hstr; exfalso; exact hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr))))))
  · intro b _ hna ha
    exact hna (Or.inr (Or.inl (hown_alloc b ha)))

/-- Lift a `Zlib.Proof.CallSafeSpec` returning `OSLocalEffect` + updated `ZlibInv` + `c.post`
into `Zlib.Spec.ContractSafe` via `CallSafeSpec.to_contractSafe`.

If starting from a `VCGen.CallSafeSpec` (`Type`, e.g. from
`CallSafeSpec.of_vcFnSafe_local` or `CallSafeSpec.of_vcFnSafeSplit_local`), use
`vcCallSafeSpec_to_ContractSafe` (or `hspec.to_contractSafe_local`) directly, or convert via
`VCGen.CallSafeSpec.to_zlibCallSafeSpec` first. -/
theorem LocalCallSpec_to_ContractSafe
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    {c : FnContract Zlib.Spec.ClientView} {fn : FnDef}
    {protoRetTy : CTy} {protoParamTys : List CTy}
    {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hfn : prog.fns c.fnName = some fn)
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hspec : Zlib.Proof.CallSafeSpec prog Zlib.Spec.zlibPointerConfig ext fn Pre Post)
    (hpreImp : ∀ v owned m os args,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      Pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      Post m os args ret m' os' →
      ∃ cv,
        (if protoRetTy.isVoid = true then cv = .void
         else Sem.castVal m' protoRetTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnedFresh m owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os')
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine CallSafeSpec.to_contractSafe hfn hname hnonvar hproto hptys hsimple hspec hpreImp ?_
  intro v owned m os args ret m' os' hInv hpre hawt hargDisj hmodStream hpost
  obtain ⟨cv, hcv, mr, mb, alloced, freed, owned', v', heff,
    hmut_ok, hown_alloc, hownf, hcp, hInv'⟩ :=
    hpostImp v owned m os args ret m' os' hInv hpre hawt hargDisj hmodStream hpost
  refine ⟨cv, hcv, owned', v', hcp,
    OSLocalEffect.nonTarget_stream_readBytes_eq hInv heff hownf hmut_ok hmodStream
      (fun _ _ _ _ hm => absurd hm hnotMulti),
    hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
    ?_, OSLocalEffect.to_noHeapLeak heff hown_alloc, hInv'.empty_owned⟩
  refine OSLocalEffect.to_framePreserved heff ?_ ?_
  · intro b hsome hna
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro htr; exact hna (hmut_widen (hmut_ok b hsome (Or.inl htr)))
    · intro hmb; exact hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inl hmb))))
    · intro hfr; exact hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inr hfr))))
    · intro herr; exact hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr)))))
    · intro hstr; exfalso; exact hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr))))))
  · intro b _ hna ha
    exact hna (Or.inr (Or.inl (hown_alloc b ha)))

/-! ## 3b. Bridging `VCGen.CallSafeSpec` / `CallSpec` <-> `Zlib.Proof.CallSafeSpec` / `ContractSafe` -/

/-- Convert `Zlib.Proof.WPSafe` into unconditional `VCGen.SafeUntil _ (fun _ => False)`. -/
theorem wpsafe_to_safeUntil {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {s : Sem.RunState}
    (hw : Zlib.Proof.WPSafe prog cfg ext Q s) :
    VCGen.SafeUntil prog cfg ext Q (fun _ => False) s := by
  refine ⟨fun u => Sem.Safe prog cfg ext u ∧
      (∀ ret m os, Sem.Star (Sem.Step prog cfg ext) u (.returned ret m os) → Q ret m os),
    ⟨hw.1, hw.2.2⟩, fun u ⟨hsafe, hpost⟩ => ?_⟩
  refine Or.inr ⟨fun ret m os heq => hpost ret m os (heq ▸ .refl _),
    hsafe u (.refl _), fun u' hst => ⟨fun s' hstar => hsafe s' (star_head hst hstar),
      fun ret m os hstar => hpost ret m os (star_head hst hstar)⟩⟩

/-- Assemble `Zlib.Proof.WPSafe` from unconditional `VCGen.SafeUntil _ (fun _ => False)`
plus bounded-budget `WPTerm`. -/
theorem safeUntil_wpTerm_to_wpsafe {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {s : Sem.RunState}
    (hs : VCGen.SafeUntil prog cfg ext Q (fun _ => False) s)
    (ht : readBudgetIsSome s → C99.Proof.WPTerm prog cfg ext Q s) :
    Zlib.Proof.WPSafe prog cfg ext Q s :=
  ⟨hs.safe, ht, fun _ _ _ hstar => hs.post hstar⟩

private theorem isSimpleParamTy_cast_ok {ty : CTy} (h : IsSimpleParamTy ty) :
    match ty.unqual with
    | .void | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ | .vaList => True
    | _ => False := by
  unfold IsSimpleParamTy at h
  cases hu : ty.unqual <;> simp [hu] at h <;> trivial

/-- Convert a non-variadic `VCGen.CallSafeSpec` (`Type`) into a
`Zlib.Proof.CallSafeSpec` (`Prop`), pairing `pre` with the argument-coercion side condition
automatically satisfied under `ArgsWellTyped` + `IsSimpleParamTy`. -/
theorem vcCallSafeSpec_to_zlibCallSafeSpec
    {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    (hspec : VCGen.CallSafeSpec prog cfg ext)
    (hfn : prog.fns hspec.sym = some fn)
    (hsym_eq : hspec.sym = fn.name)
    (hvar : hspec.variadic = false ∧ fn.variadic = false)
    (hret : hspec.retTy = fn.retTy)
    (hptys : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    (hbud_post : ∀ m os args ret m' os',
      hspec.pre m os args → hspec.post m os args ret m' os' →
      os.readBudget.isSome = true → os'.readBudget.isSome = true)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    Zlib.Proof.CallSafeSpec prog cfg ext fn
      (fun m os args => hspec.pre m os args ∧
        Sem.coerceCallArgs m (fn.params.map (·.ty)) false (args.map (·, .void)) = some args)
      hspec.post := by
  intro args env blks m m1 os base callEnv callBlks fs ctx k Q ⟨hpre, hco⟩ _ hpush hcont
  have hpush' : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
      (prog.fnStatics hspec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) := by
    rw [hsym_eq]; exact hpush
  exact safeUntil_wpTerm_to_wpsafe
    (hspec.to_safeUntil_body_of_coerce hfn hvar hret hptys hco hpush' hpre
      (fun ret m' os' hpo => wpsafe_to_safeUntil (hcont ret m' os' hpo)))
    (fun hbud => hspec.to_wpTerm_body_of_coerce hfn hvar hret hptys hbud hco hpush' hpre
      (fun ret m' os' hpo => (hcont ret m' os' hpo).2.1
        (by simpa [readBudgetIsSome] using hbud_post m os args ret m' os' hpre hpo hbud)))

/-- Dot-notation alias for `vcCallSafeSpec_to_zlibCallSafeSpec`. -/
theorem _root_.VCGen.CallSafeSpec.to_zlibCallSafeSpec
    {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hspec : VCGen.CallSafeSpec prog cfg ext) {fn : FnDef}
    (hfn : prog.fns hspec.sym = some fn)
    (hsym_eq : hspec.sym = fn.name)
    (hvar : hspec.variadic = false ∧ fn.variadic = false)
    (hret : hspec.retTy = fn.retTy)
    (hptys : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    (hbud_post : ∀ m os args ret m' os',
      hspec.pre m os args → hspec.post m os args ret m' os' →
      os.readBudget.isSome = true → os'.readBudget.isSome = true)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    Zlib.Proof.CallSafeSpec prog cfg ext fn
      (fun m os args => hspec.pre m os args ∧
        Sem.coerceCallArgs m (fn.params.map (·.ty)) false (args.map (·, .void)) = some args)
      hspec.post :=
  vcCallSafeSpec_to_zlibCallSafeSpec hspec hfn hsym_eq hvar hret hptys hbud_post

/-- Specialized `vcCallSafeSpec_to_zlibCallSafeSpec` without an extra coercion conjunct when
`hspec.pre` already entails `args.length = fn.params.length` and `ValScalarTyped`. -/
theorem _root_.VCGen.CallSafeSpec.to_zlibCallSafeSpec_of_scalar
    {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hspec : VCGen.CallSafeSpec prog cfg ext) {fn : FnDef}
    (hfn : prog.fns hspec.sym = some fn)
    (hsym_eq : hspec.sym = fn.name)
    (hvar : hspec.variadic = false ∧ fn.variadic = false)
    (hret : hspec.retTy = fn.retTy)
    (hptys : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    (hbud_post : ∀ m os args ret m' os',
      hspec.pre m os args → hspec.post m os args ret m' os' →
      os.readBudget.isSome = true → os'.readBudget.isSome = true)
    (hpre_vt : ∀ m os args, hspec.pre m os args →
      args.length = fn.params.length ∧ ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    Zlib.Proof.CallSafeSpec prog cfg ext fn hspec.pre hspec.post := by
  refine CallSafeSpec.mono (Pre1 := fun m os args => hspec.pre m os args ∧
      Sem.coerceCallArgs m (fn.params.map (·.ty)) false (args.map (·, .void)) = some args)
    (fun m os args hp => ⟨hp, coerceCallArgs_of_valScalarTyped (hpre_vt m os args hp).1 (hpre_vt m os args hp).2⟩)
    (fun _ _ _ _ _ _ _ hpo => hpo)
    (hspec.to_zlibCallSafeSpec hfn hsym_eq hvar hret hptys hbud_post)

private theorem stepDet_ret_stop_void_any_ll (prog : Prog) (cfg : PointerConfig)
    (env : Env) (v : Val) (rty rt : CTy) (m : Mem) (os : OSState) (hv : rt.isVoid = true) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval v rty) []) .returnVal []) env [] m os (.stop rt)) =
      some (.next (.returned .void m os)) := by
  unfold Sem.stepDet
  dsimp only [bind, Option.bind]
  simp only [Sem.Cont.topRetTy, hv, ↓reduceIte, Sem.unwindReturn, freeStack_nil]

private theorem stepDet_ret_stop_val_ll (prog : Prog) (cfg : PointerConfig)
    (env : Env) (rty rt : CTy) (v cv : Val) (m : Mem) (os : OSState)
    (hnot : rt.isVoid = false) (hcast : Sem.castVal m rt v = some cv) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval v rty) []) .returnVal []) env [] m os (.stop rt)) =
      some (.next (.returned cv m os)) := by
  unfold Sem.stepDet
  dsimp only [bind, Option.bind]
  simp only [Sem.Cont.topRetTy, hnot, Bool.false_eq_true, ↓reduceIte, Sem.unwindReturn,
    hcast, Option.map_some, freeStack_nil]

/-- Lift a non-variadic `VCGen.CallSafeSpec` (e.g., from
`CallSafeSpec.of_vcFnSafe_local`, `CallSafeSpec.of_vcFnSafeSplit_local`, or `CallSpec.toSafeSpec`)
directly into `Zlib.Spec.ContractSafe` with `OSLocalEffect` framing.
Note: unlike `to_zlibCallSafeSpec`, this does not require `hbud_post` because the top-level
`.stop protoRetTy` return step terminates unconditionally. -/
theorem vcCallSafeSpec_to_ContractSafe
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    {c : FnContract Zlib.Spec.ClientView} {fn : FnDef}
    {protoRetTy : CTy} {protoParamTys : List CTy}
    (hfn : prog.fns c.fnName = some fn)
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hspec : VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig ext)
    (hsym_eq : hspec.sym = fn.name)
    (hvar_eq : hspec.variadic = false)
    (hret_eq : hspec.retTy = fn.retTy)
    (hpty_eq : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    (hpreImp : ∀ v owned m os args,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      hspec.pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      hspec.post m os args ret m' os' →
      ∃ cv,
        (if protoRetTy.isVoid = true then cv = .void
         else Sem.castVal m' protoRetTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnedFresh m owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os')
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine ZlibInv_to_ContractSafe hfn hname hnonvar hproto hptys hsimple ?_
  intro v owned m os args base callEnv callBlks m1 hInv hpre hawt hargDisj hmodStream hpush
  have cert := hInv.2.1.base.internalContractOK_of_fns hfn
  have hfn_sym : prog.fns hspec.sym = some fn := by rw [hsym_eq, hname]; exact hfn
  have hpush_sym : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
      (prog.fnStatics hspec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) := by
    rw [hsym_eq]; exact hpush
  have hmapTy : (fn.params.map (·.ty)).map CTy.unqual = c.paramTys.map CTy.unqual := by
    simpa [List.map_map, Function.comp_def] using hptys
  have hawt' : Zlib.Spec.ArgsWellTyped prog c.paramTys false args := by simpa [hnonvar.1] using hawt
  have hcoerce : Sem.coerceCallArgs m (fn.params.map (·.ty)) false (args.map (·, .void)) = some args :=
    coerceCallArgs_of_argsWellTyped hmapTy (argsWellTyped_to_haveCTy hawt') (fun p hp => by
      simp only [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact isSimpleParamTy_cast_ok (hsimple q hq))
  have hpre_spec := hpreImp v owned m os args hInv hpre hawt hargDisj hmodStream
  let Q_ret : Val → Mem → OSState → Prop := fun ret m' os' =>
    ∃ owned' v',
      c.post prog.tags owned v m args ret m' v' ∧
      (∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
      ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
      OwnedFresh m owned owned' ∧
      OSStepPreserved m os os' ∧
      FramePreserved m m' (fun b =>
        owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
        userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
      NoHeapLeak m m' owned' ∧
      (v'.isEmpty → ∀ b, ¬ owned' b)
  have hstep_ret : ∀ ret m' os', hspec.post m os args ret m' os' →
      ∃ cv, Q_ret cv m' os' ∧
        Sem.stepDet prog Zlib.Spec.zlibPointerConfig
          (.running (.expr (.ret (.rval ret fn.retTy) []) .returnVal []) gEnv [] m' os' (.stop protoRetTy)) =
          some (.next (.returned cv m' os')) := by
    intro ret m' os' hpo
    obtain ⟨cv, hcv, mr, mb, alloced, freed, owned', v', heff,
      hmut_ok, hown_alloc, hownf, hcp, hInv'⟩ :=
      hpostImp v owned m os args ret m' os' hInv hpre hawt hargDisj hmodStream hpo
    have hq_ok : Q_ret cv m' os' := by
      refine ⟨owned', v', hcp,
        OSLocalEffect.nonTarget_stream_readBytes_eq hInv heff hownf hmut_ok hmodStream
          (fun _ _ _ _ hm => absurd hm hnotMulti),
        hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
        ?_, OSLocalEffect.to_noHeapLeak heff hown_alloc, hInv'.empty_owned⟩
      refine OSLocalEffect.to_framePreserved heff ?_ ?_
      · intro b hsome hna
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro htr; exact hna (hmut_widen (hmut_ok b hsome (Or.inl htr)))
        · intro hmb; exact hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inl hmb))))
        · intro hfr; exact hna (hmut_widen (hmut_ok b hsome (Or.inr (Or.inr hfr))))
        · intro herr; exact hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr)))))
        · intro hstr; exfalso; exact hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr))))))
      · intro b _ hna ha
        exact hna (Or.inr (Or.inl (hown_alloc b ha)))
    by_cases hv : protoRetTy.isVoid = true
    · simp only [hv, ↓reduceIte] at hcv
      subst hcv
      exact ⟨.void, hq_ok, stepDet_ret_stop_void_any_ll prog Zlib.Spec.zlibPointerConfig gEnv ret fn.retTy protoRetTy m' os' hv⟩
    · have hnv : protoRetTy.isVoid = false := Bool.eq_false_iff.mpr hv
      simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hcv
      exact ⟨cv, hq_ok, stepDet_ret_stop_val_ll prog Zlib.Spec.zlibPointerConfig gEnv fn.retTy protoRetTy ret cv m' os' hnv hcv⟩
  refine safeUntil_wpTerm_to_wpsafe
    (hspec.to_safeUntil_body_of_coerce hfn_sym ⟨hvar_eq, hnonvar.2⟩ hret_eq hpty_eq hcoerce hpush_sym hpre_spec ?_)
    (fun hbud => hspec.to_wpTerm_body_of_coerce hfn_sym ⟨hvar_eq, hnonvar.2⟩ hret_eq hpty_eq hbud hcoerce hpush_sym hpre_spec ?_)
  · intro ret m' os' hpo
    obtain ⟨_, hq_ok, hd⟩ := hstep_ret ret m' os' hpo
    exact SafeUntil.of_det_state hd (.returned hq_ok)
  · intro ret m' os' hpo
    obtain ⟨_, hq_ok, hd⟩ := hstep_ret ret m' os' hpo
    exact C99.Proof.WPTerm.of_det hd (.returned hq_ok)

/-- Dot-notation alias for `vcCallSafeSpec_to_ContractSafe`. -/
theorem _root_.VCGen.CallSafeSpec.to_contractSafe_local
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    (hspec : VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig ext)
    {c : FnContract Zlib.Spec.ClientView} {fn : FnDef}
    {protoRetTy : CTy} {protoParamTys : List CTy}
    (hfn : prog.fns c.fnName = some fn)
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hsym_eq : hspec.sym = fn.name)
    (hvar_eq : hspec.variadic = false)
    (hret_eq : hspec.retTy = fn.retTy)
    (hpty_eq : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    (hpreImp : ∀ v owned m os args,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      hspec.pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      hspec.post m os args ret m' os' →
      ∃ cv,
        (if protoRetTy.isVoid = true then cv = .void
         else Sem.castVal m' protoRetTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnedFresh m owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os')
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c :=
  vcCallSafeSpec_to_ContractSafe hfn hname hnonvar hproto hptys hsimple hspec hsym_eq hvar_eq
    hret_eq hpty_eq hpreImp hpostImp hnotMulti

/-- Lift a terminating non-variadic `VCGen.CallSpec` (e.g., from
`CallSpec.of_vcFn_local`) directly into `Zlib.Spec.ContractSafe` with `OSLocalEffect` framing. -/
theorem vcCallSpec_to_ContractSafe
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    {c : FnContract Zlib.Spec.ClientView} {fn : FnDef}
    {protoRetTy : CTy} {protoParamTys : List CTy}
    (hfn : prog.fns c.fnName = some fn)
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hspec : VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig ext)
    (hsym_eq : hspec.sym = fn.name)
    (hvar_eq : hspec.variadic = false)
    (hret_eq : hspec.retTy = fn.retTy)
    (hpty_eq : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    (hpreImp : ∀ v owned m os args,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      hspec.pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      hspec.post m os args ret m' os' →
      ∃ cv,
        (if protoRetTy.isVoid = true then cv = .void
         else Sem.castVal m' protoRetTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnedFresh m owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os')
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c :=
  vcCallSafeSpec_to_ContractSafe hfn hname hnonvar hproto hptys hsimple hspec.toSafeSpec
    hsym_eq hvar_eq hret_eq hpty_eq hpreImp hpostImp hnotMulti

/-- Dot-notation alias for `vcCallSpec_to_ContractSafe`. -/
theorem _root_.VCGen.CallSpec.to_contractSafe_local
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} {userWrite : BlockSet}
    (hspec : VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig ext)
    {c : FnContract Zlib.Spec.ClientView} {fn : FnDef}
    {protoRetTy : CTy} {protoParamTys : List CTy}
    (hfn : prog.fns c.fnName = some fn)
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hsym_eq : hspec.sym = fn.name)
    (hvar_eq : hspec.variadic = false)
    (hret_eq : hspec.retTy = fn.retTy)
    (hpty_eq : List.map Sem.dispatchParameter (fn.params.map (·.ty)) = List.map Sem.dispatchParameter hspec.paramTys)
    (hpreImp : ∀ v owned m os args,
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      hspec.pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      ZlibInv prog gEnv m0 os0 v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
      Zlib.Spec.StreamCallGuard prog.tags owned v m c args →
      hspec.post m os args ret m' os' →
      ∃ cv,
        (if protoRetTy.isVoid = true then cv = .void
         else Sem.castVal m' protoRetTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnedFresh m owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os')
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    Zlib.Spec.ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite c :=
  vcCallSpec_to_ContractSafe hfn hname hnonvar hproto hptys hsimple hspec hsym_eq hvar_eq
    hret_eq hpty_eq hpreImp hpostImp hnotMulti

/-! ## 4. `SafeUserCallbacks` `CallSafeSpec` Wrappers (`in_func`, `out_func`) -/

/-- `CallSafeSpec` wrapper for `inflateBack` `in_func` callbacks under `SafeUserCallbacks`. -/
def inFuncCallbackSpec
    {prog : Prog} {m0 : Mem} {v : ClientView} {owned userWrite userIn : BlockSet}
    {userExt : ExtHandler} (sym : String)
    (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : Zlib.Spec.isStdLibcSym sym = false)
    (hsafe : Zlib.Spec.SafeUserCallbacks prog.tags m0 v owned userWrite userIn userExt) :
    VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
  userCallback_inFunc_vcSpec sym hnfn hnl hnstd hsafe

/-- `CallSafeSpec` wrapper for `inflateBack` `out_func` callbacks under `SafeUserCallbacks`. -/
def outFuncCallbackSpec
    {prog : Prog} {m0 : Mem} {v : ClientView} {owned userWrite userIn : BlockSet}
    {userExt : ExtHandler} (sym : String)
    (hnfn : prog.fns sym = none) (hnl : sym ≠ "LSEEK")
    (hnstd : Zlib.Spec.isStdLibcSym sym = false)
    (hsafe : Zlib.Spec.SafeUserCallbacks prog.tags m0 v owned userWrite userIn userExt) :
    VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
  userCallback_outFunc_vcSpec sym hnfn hnl hnstd hsafe

/-! ## 5. End-to-End Validation on `adler32_z` -/

/-- Modular `CallSpec` for `adler32_z` constructed directly via `FuncBodySpec.to_callSpec`
with bundled `StackSlotExt` framing. -/
def adler32_z_callSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    CallSpec prog zlibPointerConfig ext :=
  FuncBodySpec.to_callSpec (prog_fns_adler32_z hlib) rfl
    (fun p hp => by
      simp only [Zlib.Adler32.adler32TU_fn_adler32_z, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (by intro h; simp [Zlib.Adler32.adler32TU_fn_adler32_z, CTy.isVoid, CTy.unqual] at h)
    (by
      intro m args ret m' _ hpo
      rcases hpo with ⟨bv, rfl⟩
      simpa [Zlib.Adler32.adler32TU_fn_adler32_z, CTy.isVoid, castVal_unqual, CTy.unqual] using
        C99.Proof.castVal_int_self m' .u64 bv)
    (fun hslot hp => by
      rcases hp with ⟨ad, buf, len, rfl, hptr, hr1, hrneq⟩
      refine ⟨ad, buf, len, rfl, hptr,
        fun h => readable_of_regSlotExt _ hslot.abs_clean hslot.agree (hr1 h), fun h => ?_⟩
      rcases hrneq h with rfl | h0 | hrb
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (readable_of_regSlotExt _ hslot.abs_clean hslot.agree hrb)))
    (fun _ _ _ hpo => hpo)
    (adler32_z_spec prog ext)

private theorem argsWellTyped_u64_ptr_u64 {prog : Prog} {paramTys : List CTy} {args : List Val}
    {el : CTy}
    (hp : paramTys.map CTy.unqual = [.int .u64, .ptr el, .int .u64])
    (hawt : Zlib.Spec.ArgsWellTyped prog paramTys false args) :
    ∃ (a : BitVec 64) (buf : Val) (len : BitVec 64),
      args = [.int .u64 a, buf, .int .u64 len] ∧ (buf = .null ∨ ∃ pb poff, buf = .ptr pb poff) := by
  rcases hawt with ⟨hlen, hval, _⟩
  have hlen3 : args.length = 3 := by
    have hplen : paramTys.length = 3 := by
      have := congrArg List.length hp
      simpa using this
    simpa [hplen] using hlen
  cases args with | nil => simp at hlen3 | cons x0 xs0 =>
  cases xs0 with | nil => simp at hlen3 | cons x1 xs1 =>
  cases xs1 with | nil => simp at hlen3 | cons x2 xs2 =>
  cases xs2 with
  | cons _ _ => simp at hlen3
  | nil =>
    cases paramTys with | nil => simp at hp | cons p0 ps0 =>
    cases ps0 with | nil => simp at hp | cons p1 ps1 =>
    cases ps1 with | nil => simp at hp | cons p2 ps2 =>
    cases ps2 with
    | cons _ _ => simp at hp
    | nil =>
      simp only [List.map_cons, List.cons.injEq] at hp
      have hv0 := hval 0 (by simp)
      have hv1 := hval 1 (by simp)
      have hv2 := hval 2 (by simp)
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, Zlib.Spec.ValHasCTy, hp.1, hp.2.1, hp.2.2.1] at hv0 hv1 hv2
      rcases hv0 with ⟨a, rfl⟩
      rcases hv2 with ⟨len, rfl⟩
      exact ⟨a, x1, len, rfl, hv1⟩

/-- End-to-end validation: `adler32_z` satisfies `Zlib.Spec.ContractSafe` via
`LocalCallSpec_to_ContractSafe` + `LocalEffect.of_roExt` + `LocalEffect_to_ZlibInv_ro`. -/
theorem adler32_z_localLift_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (userWrite : BlockSet)
    (hlib : InitLibzProps prog gEnv m0 os0) :
    ContractSafe prog gEnv ext (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Adler32.adler32_z_contract := by
  have hfn := prog_fns_adler32_z hlib
  have hproto : prog.fnProtos "adler32_z" = some (fnDefSig Zlib.Adler32.adler32TU_fn_adler32_z) :=
    prog_fnProtos_adler32_z hlib
  have hterm_cs : CallWPTermSpec prog zlibPointerConfig ext
      Zlib.Adler32.adler32TU_fn_adler32_z
      (fun m _ args => ∃ (adler : BitVec 64) (buf : Val) (len : BitVec 64),
        args = [.int .u64 adler, buf, .int .u64 len] ∧
        (buf = .null ∨ ∃ pb poff, buf = .ptr pb poff) ∧
        (len.toNat = 1 → Readable m buf 1) ∧
        (len.toNat ≠ 1 → buf = .null ∨ len.toNat = 0 ∨ Readable m buf len.toNat))
      (fun m os _ ret m' os' =>
        os' = os ∧ ROExt m m' ∧ ∃ bv : BitVec 64, ret = .int .u64 bv) := by
    intro args env blks m m1 os base callEnv callBlks fs ctx k Q hpre hlen hpush hcont
    exact adler32_z_spec prog ext args env blks m m1 os base callEnv callBlks fs ctx k Q
      hpre hlen hpush (fun ret m' hro hret => hcont ret m' os ⟨rfl, hro, hret⟩)
  have hspec_cs : Zlib.Proof.CallSafeSpec prog zlibPointerConfig ext
      Zlib.Adler32.adler32TU_fn_adler32_z
      (fun m _ args => ∃ (adler : BitVec 64) (buf : Val) (len : BitVec 64),
        args = [.int .u64 adler, buf, .int .u64 len] ∧
        (buf = .null ∨ ∃ pb poff, buf = .ptr pb poff) ∧
        (len.toNat = 1 → Readable m buf 1) ∧
        (len.toNat ≠ 1 → buf = .null ∨ len.toNat = 0 ∨ Readable m buf len.toNat))
      (fun m os _ ret m' os' =>
        os' = os ∧ ROExt m m' ∧ ∃ bv : BitVec 64, ret = .int .u64 bv) :=
    CallWPTermSpec.to_callSafeSpec hterm_cs
      (by intro h; simp [Zlib.Adler32.adler32TU_fn_adler32_z, CTy.isVoid, CTy.unqual] at h)
      (by
        intro m _ args ret m' _ _ ⟨_, _, bv, hb⟩
        subst hb
        simpa [Zlib.Adler32.adler32TU_fn_adler32_z, CTy.isVoid, castVal_unqual, CTy.unqual] using
          C99.Proof.castVal_int_self m' .u64 bv)
      (fun _ _ _ _ _ _ _ hbu ⟨hos, _⟩ => hos ▸ hbu)
  refine LocalCallSpec_to_ContractSafe hfn rfl ⟨rfl, rfl⟩ hproto
    (by simp [Zlib.Adler32.adler32TU_fn_adler32_z, Zlib.Adler32.adler32_z_contract, CTy.unqual])
    (fun p hp => by
      simp only [Zlib.Adler32.adler32TU_fn_adler32_z, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    hspec_cs
    (fun v owned m os args hInv hpre hawt _ _ => by
      obtain ⟨adler, buf, len, rfl, hptr⟩ :=
        argsWellTyped_u64_ptr_u64 (el := _)
          (by simp [Zlib.Adler32.adler32_z_contract, Zlib.Adler32.adler32TU_fn_adler32_z, CTy.unqual]; rfl)
          hawt
      simp only [Zlib.Adler32.adler32_z_contract] at hpre
      exact ⟨adler, buf, len, rfl, hptr, hpre.1, hpre.2⟩)
    (fun v owned m os args ret m' os' hInv _ hawt _ _ ⟨hos, hro, bv, hret⟩ => by
      subst hos; subst hret
      obtain ⟨adler, buf, len, rfl, _⟩ :=
        argsWellTyped_u64_ptr_u64 (el := _)
          (by simp [Zlib.Adler32.adler32_z_contract, Zlib.Adler32.adler32TU_fn_adler32_z, CTy.unqual]; rfl)
          hawt
      refine ⟨.int .u64 bv, ?_, [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        (LocalEffect.of_roExt hro).to_osLocalEffect,
        fun _ _ h => False.elim (by rcases h with ⟨_, hm, _⟩ | hf | hf; cases hm; cases hf; cases hf),
        fun _ hf => False.elim hf,
        fun _ h => Or.inl h,
        by simp [Zlib.Adler32.adler32_z_contract],
        LocalEffect_to_ZlibInv_ro hInv hro⟩
      simpa [Zlib.Adler32.adler32TU_fn_adler32_z, fnDefSig, CTy.isVoid, castVal_unqual, CTy.unqual] using
        C99.Proof.castVal_int_self m' .u64 bv)

section SmokeTests

private theorem roExt_of_blocks_eq {m0 m1 m2 : Mem}
    (hro : ROExt m0 m1) (hle : m1.nextBlock ≤ m2.nextBlock)
    (hblks : ∀ b, m2.blocks b = m1.blocks b) : ROExt m0 m2 := by
  refine ⟨Nat.le_trans hro.1 hle, fun b hb => ?_, fun b blk hb hs => ?_⟩
  · rw [hblks b, hro.2.1 b hb]
  · rw [hblks b] at hs; exact hro.2.2 b blk hb hs

private theorem zlibVersion_strLit_post {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} (hsz : "1.4.0.1-motley".utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m bid hle ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧
      ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧
        m'.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize := by
  intro m'
  let blk : Block := ⟨"1.4.0.1-motley".utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hblk : m'.blocks bid = some blk := allocAt_blocks_eq m bid hle _ _ _ _ _ _ _ _ _
  have hro : ROExt m m' := by
    refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
    · intro b hb
      exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle))
    · intro b blk' hge hs
      by_cases heq : b = bid
      · subst b; rw [hblk] at hs; cases hs; exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs
        cases hs
  have hstr : m'.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize := by
    let p := m.alloc ("1.4.0.1-motley".utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte (("1.4.0.1-motley".toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    have hstr0 : p.2.strlenAt p.1 0 = some "1.4.0.1-motley".utf8ByteSize :=
      strlenAt_alloc_strLit hsz rfl (by decide) (by decide)
    have hblks_eq : p.2.blocks p.1 = m'.blocks bid := by
      change p.2.blocks m.nextBlock = m'.blocks bid
      rw [alloc_blocks_eq, hblk]
    unfold Mem.strlenAt at hstr0 ⊢
    rw [← hblks_eq]
    exact hstr0
  exact ⟨hro, blk, hblk, rfl, hstr⟩

private theorem zlibVersion_drop_post {bs : List BlockId} {m_clean m m_after : Mem}
    {os os' : OSState} {rv : Val}
    (hslot : StackSlotExt bs m_clean m)
    (hp : os' = os ∧ ROExt m m_after ∧
      ∃ bid blk, rv = .ptr bid 0 ∧ m_after.blocks bid = some blk ∧ blk.kind = .global ∧
        m_after.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize) :
    os' = os ∧ ROExt m_clean (dropBlks m_after bs) ∧
      ∃ bid blk, rv = .ptr bid 0 ∧ (dropBlks m_after bs).blocks bid = some blk ∧
        blk.kind = .global ∧ (dropBlks m_after bs).strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize := by
  rcases hp with ⟨hos, hro, bid, blk, hret, hblk, hkind, hstr⟩
  have hnot : bid ∉ bs := by
    intro hmem
    obtain ⟨_, hsb, hsk⟩ := hslot.is_stack bid hmem
    have hmb := hro.2.1 bid (hslot.lt_next bid hmem)
    rw [hmb, hsb] at hblk; cases hblk; rw [hkind] at hsk; cases hsk
  refine ⟨hos, ROExt.post_stack_drop hslot hro, bid, blk, hret, ?_, hkind, ?_⟩
  · rw [dropBlks_blocks_not_mem _ _ hnot]; exact hblk
  · unfold Mem.strlenAt at hstr ⊢; rw [dropBlks_blocks_not_mem _ _ hnot]; exact hstr

private theorem smoke_zlibVersion_vcFn
    {prog : Prog} {ext : ExtHandler}
    (specs : SpecEnv prog Zlib.Spec.zlibPointerConfig ext) :
    vcFn prog Zlib.Spec.zlibPointerConfig specs Zlib.Zutil.zutilTU_fn_zlibVersion
      (AnnStmt.ofCStmt Zlib.Zutil.zutilTU_fn_zlibVersion.body)
      (fun _ _ args => args = [])
      (fun m os _ rv m' os' => os' = os ∧ ROExt m m' ∧
        ∃ bid blk, rv = .ptr bid 0 ∧ m'.blocks bid = some blk ∧ blk.kind = .global ∧
          m'.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize) := by
  intro m os args _ hlen rfl
  dsimp only [Zlib.Zutil.zutilTU_fn_zlibVersion, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, AnnStmt.ofCStmtList, fnEntryState, fnEntryPost]
  vc_unfold
  refine ⟨by decide, fun bid hle base => ?_⟩
  simp only [vcCast_ptr, vcPureCast?, CTy.unqual]
  obtain ⟨hro, blk, hblk, hkind, hstr⟩ := zlibVersion_strLit_post hle (by decide) (base := base)
  exact ⟨trivial, hro, bid, blk, rfl, hblk, hkind, hstr⟩

private theorem smoke_zlibVersion_vcFnSafe
    {prog : Prog} {ext : ExtHandler}
    (specs : SafeSpecEnv prog Zlib.Spec.zlibPointerConfig ext) :
    vcFnSafe prog Zlib.Spec.zlibPointerConfig specs Zlib.Zutil.zutilTU_fn_zlibVersion
      (AnnStmt.ofCStmt Zlib.Zutil.zutilTU_fn_zlibVersion.body)
      (fun _ _ args => args = [])
      (fun m os _ rv m' os' => os' = os ∧ ROExt m m' ∧
        ∃ bid blk, rv = .ptr bid 0 ∧ m'.blocks bid = some blk ∧ blk.kind = .global ∧
          m'.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize) := by
  intro m os args _ hlen rfl
  dsimp only [Zlib.Zutil.zutilTU_fn_zlibVersion, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, AnnStmt.ofCStmtList, fnEntryState, fnEntryPost]
  constructor
  · intro _
    vc_unfold
    refine ⟨by decide, fun bid hle base => ?_⟩
    simp only [vcCast_ptr, vcPureCast?, CTy.unqual]
    obtain ⟨hro, blk, hblk, hkind, hstr⟩ := zlibVersion_strLit_post hle (by decide) (base := base)
    exact ⟨trivial, hro, bid, blk, rfl, hblk, hkind, hstr⟩
  · intro _
    vc_unfold
    refine ⟨by decide, fun bid hle base => ?_⟩
    simp only [vcCast_ptr, vcPureCast?, CTy.unqual]
    obtain ⟨hro, blk, hblk, hkind, hstr⟩ := zlibVersion_strLit_post hle (by decide) (base := base)
    exact ⟨trivial, hro, bid, blk, rfl, hblk, hkind, hstr⟩

/-- End-to-end smoke test: `CallSpec.of_vcFn_local` -> `vcCallSpec_to_ContractSafe` ->
`Zlib.Spec.ContractSafe` on `zlibVersion`. -/
private theorem smoke_zlibVersion_callSpec_to_ContractSafe
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} {userWrite : BlockSet}
    (hlib : InitLibzProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Zutil.zlibVersion_contract := by
  let ext := Zlib.Spec.zlibExt userExt
  let specs : SpecEnv prog Zlib.Spec.zlibPointerConfig ext := fun _ => none
  let hfn := prog_fns_zlibVersion hlib
  let hproto := prog_fnProtos_zlibVersion hlib
  let cspec : VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig ext :=
    VCGen.CallSpec.of_vcFn_local specs Zlib.Zutil.zutilTU_fn_zlibVersion
      (AnnStmt.ofCStmt Zlib.Zutil.zutilTU_fn_zlibVersion.body)
      (fun _ _ args => args = [])
      (fun m os _ rv m' os' => os' = os ∧ ROExt m m' ∧
        ∃ bid blk, rv = .ptr bid 0 ∧ m'.blocks bid = some blk ∧ blk.kind = .global ∧
          m'.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize)
      hfn
      rfl
      (fun p hp => by cases hp)
      (Or.inl (by decide))
      (fun hle hblks ⟨hos, hro, bid, blk, hret, hblk, hkind, hstr⟩ =>
        ⟨hos, roExt_of_blocks_eq hro hle hblks, bid, blk, hret,
          (hblks bid).trans hblk, hkind,
          by unfold Mem.strlenAt at hstr ⊢; rw [hblks bid]; exact hstr⟩)
      (fun _ hpre => hpre)
      (fun _ _ ⟨_, hro, _⟩ =>
        let ⟨hle, hstk⟩ := ROExt.stack_pres hro
        ⟨hle, fun _ _ blk hb hk => hstk _ blk hb hk, fun _ blk hb hk => ⟨blk, hstk _ blk hb hk, hk⟩⟩)
      (fun hslot _ hp => zlibVersion_drop_post hslot hp)
      (smoke_zlibVersion_vcFn specs)
  refine cspec.to_contractSafe_local hfn rfl ⟨rfl, rfl⟩ hproto
    (by simp [Zlib.Zutil.zutilTU_fn_zlibVersion, Zlib.Zutil.zlibVersion_contract])
    (fun p hp => by cases hp) rfl rfl rfl
    rfl
    (fun _ _ _ _ _ _ _ hawt _ _ => by
      have hlen := hawt.1
      simp only [Bool.false_eq_true, ↓reduceIte, Zlib.Zutil.zlibVersion_contract] at hlen
      exact List.eq_nil_of_length_eq_zero hlen)
    (fun v owned m os args ret m' os' hInv _ hawt _ _ ⟨hos, hro, bid, blk, hret, _, _, hstr⟩ => by
      subst hos; subst hret
      have hargs : args = [] := by
        have hlen := hawt.1
        simp only [Bool.false_eq_true, ↓reduceIte, Zlib.Zutil.zlibVersion_contract] at hlen
        exact List.eq_nil_of_length_eq_zero hlen
      subst hargs
      refine ⟨.ptr bid 0, ?_, [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        (LocalEffect.of_roExt hro).to_osLocalEffect,
        fun _ _ h => False.elim (by rcases h with ⟨_, hm, _⟩ | hf | hf; cases hm; cases hf; cases hf),
        fun _ hf => False.elim hf,
        fun _ h => Or.inl h,
        ?_,
        LocalEffect_to_ZlibInv_ro hInv hro⟩
      · simp [Zlib.Zutil.zutilTU_fn_zlibVersion, CTy.isVoid, CTy.unqual,
          castVal_ptr_ptr]
      · simp [Zlib.Zutil.zlibVersion_contract]
        exact ⟨bid, 0, "1.4.0.1-motley".utf8ByteSize, rfl, hstr⟩)

/-- End-to-end smoke test: `CallSafeSpec.of_vcFnSafe_local` -> `vcCallSafeSpec_to_ContractSafe`
(and `CallSafeSpec.to_zlibCallSafeSpec` + `LocalCallSpec_to_ContractSafe`) ->
`Zlib.Spec.ContractSafe` on `zlibVersion`. -/
private theorem smoke_zlibVersion_callSafeSpec_to_ContractSafe
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} {userWrite : BlockSet}
    (hlib : InitLibzProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Zutil.zlibVersion_contract := by
  let ext := Zlib.Spec.zlibExt userExt
  let specs : SafeSpecEnv prog Zlib.Spec.zlibPointerConfig ext := fun _ => none
  let hfn := prog_fns_zlibVersion hlib
  let hproto := prog_fnProtos_zlibVersion hlib
  let cspec : VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig ext :=
    VCGen.CallSafeSpec.of_vcFnSafe_local specs Zlib.Zutil.zutilTU_fn_zlibVersion
      (AnnStmt.ofCStmt Zlib.Zutil.zutilTU_fn_zlibVersion.body)
      (fun _ _ args => args = [])
      (fun m os _ rv m' os' => os' = os ∧ ROExt m m' ∧
        ∃ bid blk, rv = .ptr bid 0 ∧ m'.blocks bid = some blk ∧ blk.kind = .global ∧
          m'.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize)
      hfn
      rfl
      (fun p hp => by cases hp)
      (Or.inl (by decide))
      (fun hle hblks ⟨hos, hro, bid, blk, hret, hblk, hkind, hstr⟩ =>
        ⟨hos, roExt_of_blocks_eq hro hle hblks, bid, blk, hret,
          (hblks bid).trans hblk, hkind,
          by unfold Mem.strlenAt at hstr ⊢; rw [hblks bid]; exact hstr⟩)
      (fun _ hpre => hpre)
      (fun _ _ ⟨_, hro, _⟩ =>
        let ⟨hle, hstk⟩ := ROExt.stack_pres hro
        ⟨hle, fun _ _ blk hb hk => hstk _ blk hb hk, fun _ blk hb hk => ⟨blk, hstk _ blk hb hk, hk⟩⟩)
      (fun hslot _ hp => zlibVersion_drop_post hslot hp)
      (smoke_zlibVersion_vcFnSafe specs)
  have hviaZlib : Zlib.Proof.CallSafeSpec prog Zlib.Spec.zlibPointerConfig ext
      Zlib.Zutil.zutilTU_fn_zlibVersion cspec.pre cspec.post :=
    cspec.to_zlibCallSafeSpec_of_scalar hfn rfl ⟨rfl, rfl⟩ rfl rfl
      (fun _ _ _ _ _ _ _ ⟨hos, _⟩ hbud => hos ▸ hbud)
      (fun _ _ args h => by subst h; exact ⟨rfl, fun _ hp => by cases hp⟩)
  refine LocalCallSpec_to_ContractSafe hfn rfl ⟨rfl, rfl⟩ hproto
    (by simp [Zlib.Zutil.zutilTU_fn_zlibVersion, Zlib.Zutil.zlibVersion_contract])
    (fun p hp => by cases hp) hviaZlib
    (fun _ _ _ _ _ _ _ hawt _ _ => by
      have hlen := hawt.1
      simp only [Bool.false_eq_true, ↓reduceIte, Zlib.Zutil.zlibVersion_contract] at hlen
      exact List.eq_nil_of_length_eq_zero hlen)
    (fun v owned m os args ret m' os' hInv _ hawt _ _ ⟨hos, hro, bid, blk, hret, _, _, hstr⟩ => by
      subst hos; subst hret
      have hargs : args = [] := by
        have hlen := hawt.1
        simp only [Bool.false_eq_true, ↓reduceIte, Zlib.Zutil.zlibVersion_contract] at hlen
        exact List.eq_nil_of_length_eq_zero hlen
      subst hargs
      refine ⟨.ptr bid 0, ?_, [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        (LocalEffect.of_roExt hro).to_osLocalEffect,
        fun _ _ h => False.elim (by rcases h with ⟨_, hm, _⟩ | hf | hf; cases hm; cases hf; cases hf),
        fun _ hf => False.elim hf,
        fun _ h => Or.inl h,
        ?_,
        LocalEffect_to_ZlibInv_ro hInv hro⟩
      · simp [Zlib.Zutil.zutilTU_fn_zlibVersion, CTy.isVoid, CTy.unqual,
          castVal_ptr_ptr]
      · simp [Zlib.Zutil.zlibVersion_contract]
        exact ⟨bid, 0, "1.4.0.1-motley".utf8ByteSize, rfl, hstr⟩)

/-- Direct `vcCallSafeSpec_to_ContractSafe` smoke test from `CallSafeSpec.of_vcFnSafe_local`
without explicitly calling `to_zlibCallSafeSpec`. -/
private theorem smoke_zlibVersion_vcCallSafeSpec_direct
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} {userWrite : BlockSet}
    (hlib : InitLibzProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Zutil.zlibVersion_contract := by
  let ext := Zlib.Spec.zlibExt userExt
  let specs : SafeSpecEnv prog Zlib.Spec.zlibPointerConfig ext := fun _ => none
  let hfn := prog_fns_zlibVersion hlib
  let hproto := prog_fnProtos_zlibVersion hlib
  let cspec : VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig ext :=
    VCGen.CallSafeSpec.of_vcFnSafe_local specs Zlib.Zutil.zutilTU_fn_zlibVersion
      (AnnStmt.ofCStmt Zlib.Zutil.zutilTU_fn_zlibVersion.body)
      (fun _ _ args => args = [])
      (fun m os _ rv m' os' => os' = os ∧ ROExt m m' ∧
        ∃ bid blk, rv = .ptr bid 0 ∧ m'.blocks bid = some blk ∧ blk.kind = .global ∧
          m'.strlenAt bid 0 = some "1.4.0.1-motley".utf8ByteSize)
      hfn
      rfl
      (fun p hp => by cases hp)
      (Or.inl (by decide))
      (fun hle hblks ⟨hos, hro, bid, blk, hret, hblk, hkind, hstr⟩ =>
        ⟨hos, roExt_of_blocks_eq hro hle hblks, bid, blk, hret,
          (hblks bid).trans hblk, hkind,
          by unfold Mem.strlenAt at hstr ⊢; rw [hblks bid]; exact hstr⟩)
      (fun _ hpre => hpre)
      (fun _ _ ⟨_, hro, _⟩ =>
        let ⟨hle, hstk⟩ := ROExt.stack_pres hro
        ⟨hle, fun _ _ blk hb hk => hstk _ blk hb hk, fun _ blk hb hk => ⟨blk, hstk _ blk hb hk, hk⟩⟩)
      (fun hslot _ hp => zlibVersion_drop_post hslot hp)
      (smoke_zlibVersion_vcFnSafe specs)
  refine cspec.to_contractSafe_local hfn rfl ⟨rfl, rfl⟩ hproto
    (by simp [Zlib.Zutil.zutilTU_fn_zlibVersion, Zlib.Zutil.zlibVersion_contract])
    (fun p hp => by cases hp) rfl rfl rfl rfl
    (fun _ _ _ _ _ _ _ hawt _ _ => by
      have hlen := hawt.1
      simp only [Bool.false_eq_true, ↓reduceIte, Zlib.Zutil.zlibVersion_contract] at hlen
      exact List.eq_nil_of_length_eq_zero hlen)
    (fun v owned m os args ret m' os' hInv _ hawt _ _ ⟨hos, hro, bid, blk, hret, _, _, hstr⟩ => by
      subst hos; subst hret
      have hargs : args = [] := by
        have hlen := hawt.1
        simp only [Bool.false_eq_true, ↓reduceIte, Zlib.Zutil.zlibVersion_contract] at hlen
        exact List.eq_nil_of_length_eq_zero hlen
      subst hargs
      refine ⟨.ptr bid 0, ?_, [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        (LocalEffect.of_roExt hro).to_osLocalEffect,
        fun _ _ h => False.elim (by rcases h with ⟨_, hm, _⟩ | hf | hf; cases hm; cases hf; cases hf),
        fun _ hf => False.elim hf,
        fun _ h => Or.inl h,
        ?_,
        LocalEffect_to_ZlibInv_ro hInv hro⟩
      · simp [Zlib.Zutil.zutilTU_fn_zlibVersion, CTy.isVoid, CTy.unqual,
          castVal_ptr_ptr]
      · simp [Zlib.Zutil.zlibVersion_contract]
        exact ⟨bid, 0, "1.4.0.1-motley".utf8ByteSize, rfl, hstr⟩)

end SmokeTests

end Zlib.Proof

