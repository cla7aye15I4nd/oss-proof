import Libpsl.Proof.Lookup
import VCGen.ParamSpillCall

/-! The linked DAFSA lookup function as a callable VCGen specification. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

private theorem lookupReadable_mono {m0 m1 : Mem} {bs : List BlockId}
    (habs : ∀ b ∈ bs, m0.blocks b = none)
    (hagree : ∀ b, b ∉ bs → m1.blocks b = m0.blocks b)
    {p : Val} {len : Nat} (h : Readable m0 p len) : Readable m1 p len := by
  obtain ⟨b, off, blk, rfl, hb, hin, hbytes⟩ := h
  have hbnot : b ∉ bs := by
    intro hmem
    rw [habs b hmem] at hb
    cases hb
  exact ⟨b, off, blk, rfl, (hagree b hbnot).trans hb, hin, hbytes⟩

private theorem lookupModSet_false (tags : TypeEnv) (m : Mem) (args : List Val) :
    LookupStringInFixedSet_contract.modSet tags (fun _ => False) () m args = fun _ => False := by
  funext b
  dsimp [LookupStringInFixedSet_contract]
  split <;> rfl

/-- Turn the actual spilled-parameter body VC into the DAFSA helper's callable VCGen spec. -/
def lookupCallSpecOfVC {prog : Prog} {bt : BlockId} {ext : ExtHandler}
    (hfnLookup : prog.fns lookupTU_fn_LookupStringInFixedSet.name =
      some lookupTU_fn_LookupStringInFixedSet)
    {specs : SpecEnv prog strictPointerConfig ext}
    (hvc : vcFnSpill prog strictPointerConfig specs lookupTU_fn_LookupStringInFixedSet "key"
      (lookupAnn bt) (lkPre prog.tags bt) (lkCallPost prog.tags)) :
    CallSpec prog strictPointerConfig ext := by
  let fn := lookupTU_fn_LookupStringInFixedSet
  have hfn : prog.fns fn.name = some fn := by simpa [fn] using hfnLookup
  have hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true := by
    intro p hp
    simp only [fn, lookupTU_fn_LookupStringInFixedSet, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  have hnames : (fn.params.map (·.name)).Nodup := by decide
  have hx : "key" ∈ fn.params.map (·.name) := by decide
  refine CallSpec.of_vcFnSpill_frame specs fn "key" (lookupAnn bt) (lkPre prog.tags bt)
    (lkCallPost prog.tags) hfn ?_ ?_ hsc hnames hx ?_ ?_ ?_ ?_ ?_
    hvc
  · rfl
  · exact rfl
  · right
    constructor
    · rfl
    · intro m0 os0 args rv m1 os1 hp
      have hpost := hp.2.1.1
      simp only [LookupStringInFixedSet_contract] at hpost
      split at hpost
      · split at hpost
        · exact ⟨_, rfl⟩
        · exact hpost.elim
      · exact hpost.elim
  · intro m0 os0 args rv m1 m2 os' hle hblocks hp
    refine ⟨hp.1, ⟨⟨hp.2.1.1, ?_⟩, Nat.le_trans hp.2.2 hle⟩⟩
    exact FramePreserved.of_blocks_eq hblocks hp.2.1.2
  · intro mClean m os args bs hle habs hagree hbelow hstack hpre
    rcases hpre with ⟨hreq, htab⟩
    have hsame : ∀ b, (mClean.blocks b).isSome = true → m.blocks b = mClean.blocks b := by
      intro b hb
      have hnot : b ∉ bs := by
        intro hmem
        rw [habs b hmem] at hb
        cases hb
      exact hagree b hnot
    have htab' : TableReady m bt := by
      obtain ⟨blk, hb, hlo, hle', hbytes⟩ := htab
      exact ⟨blk, (hsame bt (by simp [hb])).trans hb, hlo, hle', hbytes⟩
    have hreq' : vcPre prog.tags LookupStringInFixedSet_contract m os args := by
      unfold vcPre at hreq ⊢
      simp only [LookupStringInFixedSet_contract] at hreq ⊢
      split at hreq
      · rcases hreq with hg | hk | ⟨hg, hk⟩
        · exact Or.inl hg
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr ⟨lookupReadable_mono habs hagree hg,
            lookupReadable_mono habs hagree hk⟩)
      · exact False.elim hreq
    exact ⟨hreq', htab'⟩
  · intro mClean m m' os os' args rv bs hle habs hagree hbelow hstack hpre hpost
    rcases hpost with ⟨hos, ⟨⟨hpost, hframe⟩, hnext⟩⟩
    rw [lookupModSet_false] at hframe
    constructor
    · exact hnext
    · refine ⟨?_, ?_⟩
      · intro b hb blk hbm hk
        exact (hframe.1 b (by simp [hbm]) (by simp)).trans hbm
      · intro b blk hbm hk
        exact ⟨blk, (hframe.1 b (by simp [hbm]) (by simp)).trans hbm, hk⟩
  · intro mClean m mAfter os os' args rv bs hle habs hagree hbelow hstack hpre hpost
    rcases hpost with ⟨hos, ⟨⟨hpost, hframe⟩, hnext⟩⟩
    rw [lookupModSet_false] at hframe
    refine ⟨hos, ⟨⟨hpost, ?_⟩, Nat.le_trans hle hnext⟩⟩
    refine ⟨?_, ?_⟩
    · intro b hb hnot
      have hbnot : b ∉ bs := by
        intro hmem
        rw [habs b hmem] at hb
        cases hb
      rw [dropBlks_blocks_not_mem _ _ hbnot]
      have hsome : (m.blocks b).isSome = true := by
        rw [hagree b hbnot]
        exact hb
      exact (hframe.1 b hsome (by simp)).trans (hagree b hbnot)
    · intro b blk hb hnew hnot
      by_cases hbbs : b ∈ bs
      · rw [dropBlks_blocks_mem _ _ hbbs] at hnew
        cases hnew
      · have hmnone : m.blocks b = none := by rw [hagree b hbbs]; exact hb
        rw [dropBlks_blocks_not_mem _ _ hbbs] at hnew
        exact hframe.2 b blk hmnone hnew (by simp)

/-- Convenience constructor under the original single-translation-unit facts. -/
def lookupCallSpec {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig ext} (hS : LkSpecs specs bt) :
    CallSpec prog strictPointerConfig ext :=
  lookupCallSpecOfVC
    (by rw [hP.fn_of_mem (by
      change "LookupStringInFixedSet" ∈ lookupFunctionNames
      simp [lookupFunctionNames])]; rfl)
    (lookup_vcFnSpill (ext := ext) hP hS)

/-- The callable spec is available for the actual `allFiles` program initialized by the library.
This packages the same linked function projection and body VC used at `lookup_suffix`'s two
`LookupStringInFixedSet` call sites. -/
theorem lookupCallSpec_allFiles {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {ext : ExtHandler}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hi : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    ∃ bt, ∃ specs : SpecEnv prog strictPointerConfig ext,
      TableReady m0 bt ∧
      (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (bt, Libpsl.Lookup.lookupTU_global_multibyte_length_table.ty) ∧
      LkSpecs specs bt ∧
      ∃ cs : CallSpec prog strictPointerConfig ext,
        SpecIs cs lookupTU_fn_LookupStringInFixedSet
          (fun m args => vcPre prog.tags LookupStringInFixedSet_contract m os0 args ∧ TableReady m bt)
          (fun m args rv m' =>
            vcPost prog.tags LookupStringInFixedSet_contract m os0 args rv m' os0 ∧
              m.nextBlock ≤ m'.nextBlock) := by
  obtain ⟨bt, hP, hready⟩ := linkedProgFacts_of_init hi
  obtain ⟨specs, hS⟩ := lookup_callees (ext := ext) hP
  have hvc := lookup_vcFnSpill (ext := ext) hP hS
  have hname : "LookupStringInFixedSet" ∈ lookupFunctionNames := by
    change "LookupStringInFixedSet" ∈ lookupFunctionNames
    decide
  have hfn := hP.fn_of_mem hname
  have htable : (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup
      "multibyte_length_table" =
        some (bt, Libpsl.Lookup.lookupTU_global_multibyte_length_table.ty) := by
    rw [hP.statics "GetMultibyteLength"]
    exact hP.table
  let cs := lookupCallSpecOfVC hfn hvc
  refine ⟨bt, specs, hready, htable, hS, cs, ?_⟩
  simp only [SpecIs, cs, lookupCallSpecOfVC, CallSpec.of_vcFnSpill_frame]
  unfold lkPre lkCallPost
  simp only [true_and]
  constructor
  · funext m os args
    rfl
  · funext m os args rv m' os'
    rfl

end Libpsl.Proof
