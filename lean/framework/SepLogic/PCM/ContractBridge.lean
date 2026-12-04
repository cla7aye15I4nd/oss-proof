import SepLogic.PCM.AutoPCM
import SepLogic.PCM.ApiTemplate
import SepLogic.PCM.LoopFreeTerm
import C99.Proof.GlobalBindings
import C99.Proof.InitNames

/-!
# Generic `SepLogic.PCM` ↔ `C99.Spec` Contract Bridge (`SepLogic.PCM.ContractBridge`)

Zero-TCB, project-agnostic bridge connecting `PCMFnValid` (proved via `pcm_auto_leaf`,
`pcm_auto_accessor`, `pcm_auto_wrapper`, or `pcm_auto_loop`) directly to top-level
`C99.Spec.callState` safety, termination (`LoopFreeTerm`), `ValHasCTy`, `OSStepPreserved`,
and `C99.Spec.FramePreserved`:

1. **Restricted external handlers** (`emptyExt`, `memExt`, `allocExt`) and generic
   `restrictExt` lifting to `Libc.ExtStep`.
2. **Standard libc `PCMFnValid` specs** (`pcmFree_valid`, `pcmMalloc_valid`,
   `pcmMemcpyPtr_valid`, `pcmMemsetPtr_valid`) and heap-block bridges (`OptHeapBlock`).
3. **Fractional caller frame adequacy** (`frameHalfPCM`, `adequacy_frameHalf_call`) and
   aliasing-safe fractional read-only composition (`LiveBounded` at `q8` / `q16`, allowing
   up to 8 arbitrarily aliasing read-only cells with zero `PtrDisjoint` assumptions).
4. **Concrete-memory ↔ PCM builders** (`PointsTo`, `PointsToAny`, `PointsToRW`, `OptStruct`,
   `OptHeapBlock`, `CStrVal`, `PCMRetBool`, and writable-block preservation across writes).
5. **One-shot `PCMFnValid → callState` contract bridge theorems** covering pure scalar/bool/
   void/null/CStr/OptCStr leaves, read-only & mutating struct/scalar/global accessors,
   and C2 `free`/`malloc`/`memcpy`/`memset`/forwarding wrappers.
6. **Generic `initProg` & multi-TU lookup helpers** (`initProg_errnoWritable_any`,
   `lookup_fns_by_keys`, `lookup_protos_by_keys`, symbolic `fieldLayout?` builders).
-/

namespace SepLogic.PCM.ContractBridge

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open SepLogic.PCM.ApiTemplate SepLogic.PCM.LoopFreeTerm

/-! ## 0. Small Arithmetic & Type Helpers -/

theorem int64_ofNat_toInt {o : Nat} (h : o < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) := by
  have hlt : (o : Int) < 2 ^ 63 := by rw [ptrDiffLimit_val] at h; omega
  exact C99.Proof.int64_ofInt_toInt (by omega) hlt

theorem int64_ofInt_toNat_self {off : Int64} (h0 : 0 ≤ off.toInt) :
    Int64.ofInt (off.toInt.toNat : Int) = off := by
  rw [Int.toNat_of_nonneg h0]
  rcases off with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2
  exact BitVec.ofInt_toInt

def isValueTy (ty : CTy) : Bool :=
  match ty.unqual with
  | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ => true
  | _ => false

/-- Canonical `_Bool` return value (`0` or `1` as `u8`). -/
def PCMRetBool (rv : Val) : Prop :=
  rv = .int .u8 0 ∨ rv = .int .u8 1

/-- Concrete live heap-allocated base block (`malloc` result / `free` target). -/
def HeapBlock (m : Mem) (p : Val) : Prop :=
  ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap

/-- Nullable concrete heap-allocated base block (`NULL` or `HeapBlock`). -/
def OptHeapBlock (m : Mem) (p : Val) : Prop :=
  p = .null ∨ HeapBlock m p

private theorem cty_stripConst_unqual (ty : CTy) : ty.stripConst.unqual = ty.unqual := by
  match ty with
  | .const_ t => exact cty_stripConst_unqual t
  | .typedef _ t => exact cty_stripConst_unqual t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem alignofAux_stripConst (tags : TypeEnv) (k : Nat) (ty : CTy) :
    alignofAux tags k ty.stripConst = alignofAux tags k ty := by
  match ty with
  | .const_ t => simp only [CTy.stripConst, alignofAux]; exact alignofAux_stripConst tags k t
  | .typedef _ t => simp only [CTy.stripConst, alignofAux]; exact alignofAux_stripConst tags k t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem unqual_unqual_eq : ∀ ty : CTy, ty.unqual.unqual = ty.unqual
  | .const_ t => unqual_unqual_eq t
  | .typedef _ t => unqual_unqual_eq t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

/-! ## 1. Restricted External Handlers & Generic Lifting to `Libc.ExtStep` -/

/-- External handler forbidding all external calls (for pure/internal leaves & accessors). -/
def emptyExt : ExtHandler := restrictExt Libc.ExtStep []

/-- Memory-only libc symbols that never allocate fresh `.heap` blocks outside `allowed`. -/
def memExtSyms : List String :=
  ["free", "memcpy", "memmove", "memset", "memcmp", "strlen"]

/-- Restricted external handler allowing `free`, `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`. -/
def memExt : ExtHandler := restrictExt Libc.ExtStep memExtSyms

/-- Memory + `malloc` libc symbols. -/
def allocExtSyms : List String :=
  "malloc" :: memExtSyms

/-- Restricted external handler allowing `malloc` plus `memExtSyms`. -/
def allocExt : ExtHandler := restrictExt Libc.ExtStep allocExtSyms

theorem emptyExt_oob : ExtOOBPreserved emptyExt := by
  intro sym args m os ret m' os' hok
  simp [emptyExt, restrictExt] at hok

theorem emptyExt_newBlocksOk (allowed : BlockSet) : ExtNewBlocksOk emptyExt allowed :=
  extNewBlocksOk_restrict (fun _ h => by cases h)

private theorem writeBytes_newBlock_ok {m m' : Mem} {bd b : BlockId} {od : Int64}
    {bs : List MemByte} {blk : Block}
    (hwr : m.writeBytes bd od bs = some m') (hsome : m'.blocks b = some blk) :
    ∃ blk0, m.blocks b = some blk0 ∧ blk.kind = blk0.kind ∧ blk.perm = blk0.perm := by
  by_cases hbe : b = bd
  · subst hbe
    unfold Mem.writeBytes at hwr
    split at hwr
    · cases hwr
    · next blk0 hblk0 =>
      split at hwr
      · simp only [Option.some.injEq] at hwr; subst hwr
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
        exact ⟨blk0, hblk0, rfl, rfl⟩
      · cases hwr
  · rw [C99.Proof.writeBytes_blocks_ne hwr hbe] at hsome
    exact ⟨blk, hsome, rfl, rfl⟩

private theorem free_newBlock_ok {m m' : Mem} {bf b : BlockId} {blk : Block}
    (hf : m.free bf = some m') (hsome : m'.blocks b = some blk) :
    ∃ blk0, m.blocks b = some blk0 ∧ blk.kind = blk0.kind ∧ blk.perm = blk0.perm := by
  unfold Mem.free at hf
  cases hblk0 : m.blocks bf with
  | none => simp [hblk0] at hf
  | some blk0 =>
    simp only [hblk0] at hf
    by_cases hk : (blk0.kind == AllocKind.heap) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      by_cases hbe : b = bf
      · subst hbe; simp at hsome
      · simp only [beq_eq_false_iff_ne.mpr hbe, Bool.false_eq_true, ↓reduceIte] at hsome
        exact ⟨blk, hsome, rfl, rfl⟩
    · simp [hk] at hf

theorem memExt_oob : ExtOOBPreserved memExt := by
  intro fn args m os ret m' os' h
  unfold memExt restrictExt at h
  by_cases hm : fn ∈ memExtSyms
  · simp only [hm, ↓reduceIte, Libc.ExtStep] at h
    cases h with
    | free_null => exact MemOOBPreserved.refl m
    | free_ok _ _ _ _ hf => exact MemOOBPreserved.of_free hf
    | memcpy_ok _ _ _ _ _ _ _ _ _ _ _ hwr => exact MemOOBPreserved.of_writeBytes hwr
    | memmove_ok _ _ _ _ _ _ _ _ _ _ hwr => exact MemOOBPreserved.of_writeBytes hwr
    | memset_ok _ _ _ _ _ _ _ hwr => exact MemOOBPreserved.of_writeBytes hwr
    | memcmp_ok => exact MemOOBPreserved.refl m
    | strlen_ok => exact MemOOBPreserved.refl m
    | lseek_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [memExtSyms] at hm
    | printf_zero fn' hfn => rcases hfn with rfl | rfl <;> simp [memExtSyms] at hm
    | printf_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [memExtSyms] at hm
    | _ => simp [memExtSyms] at hm
  · simp [hm] at h

theorem memExt_newBlocksOk (allowed : BlockSet) : ExtNewBlocksOk memExt allowed := by
  intro fn args m os ret m' os' h b blk hsome
  unfold memExt restrictExt at h
  by_cases hm : fn ∈ memExtSyms
  · simp only [hm, ↓reduceIte, Libc.ExtStep] at h
    cases h with
    | free_null => exact Or.inl ⟨blk, hsome, rfl, rfl⟩
    | free_ok _ _ _ _ hf => exact Or.inl (free_newBlock_ok hf hsome)
    | memcpy_ok _ _ _ _ _ _ _ _ _ _ _ hwr => exact Or.inl (writeBytes_newBlock_ok hwr hsome)
    | memmove_ok _ _ _ _ _ _ _ _ _ _ hwr => exact Or.inl (writeBytes_newBlock_ok hwr hsome)
    | memset_ok _ _ _ _ _ _ _ hwr => exact Or.inl (writeBytes_newBlock_ok hwr hsome)
    | memcmp_ok => exact Or.inl ⟨blk, hsome, rfl, rfl⟩
    | strlen_ok => exact Or.inl ⟨blk, hsome, rfl, rfl⟩
    | lseek_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [memExtSyms] at hm
    | printf_zero fn' hfn => rcases hfn with rfl | rfl <;> simp [memExtSyms] at hm
    | printf_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [memExtSyms] at hm
    | _ => simp [memExtSyms] at hm
  · simp [hm] at h

theorem allocExt_oob : ExtOOBPreserved allocExt := by
  intro fn args m os ret m' os' h
  unfold allocExt restrictExt at h
  by_cases hm : fn ∈ allocExtSyms
  · simp only [hm, ↓reduceIte, Libc.ExtStep] at h
    cases h with
    | malloc_null => exact MemOOBPreserved.refl m
    | malloc_ok n hsz base hba m m' bid os halloc =>
      have hoob := MemOOBPreserved.of_alloc m n 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba
      rw [halloc] at hoob
      exact hoob
    | free_null => exact MemOOBPreserved.refl m
    | free_ok _ _ _ _ hf => exact MemOOBPreserved.of_free hf
    | memcpy_ok _ _ _ _ _ _ _ _ _ _ _ hwr => exact MemOOBPreserved.of_writeBytes hwr
    | memmove_ok _ _ _ _ _ _ _ _ _ _ hwr => exact MemOOBPreserved.of_writeBytes hwr
    | memset_ok _ _ _ _ _ _ _ hwr => exact MemOOBPreserved.of_writeBytes hwr
    | memcmp_ok => exact MemOOBPreserved.refl m
    | strlen_ok => exact MemOOBPreserved.refl m
    | lseek_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [allocExtSyms, memExtSyms] at hm
    | printf_zero fn' hfn => rcases hfn with rfl | rfl <;> simp [allocExtSyms, memExtSyms] at hm
    | printf_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [allocExtSyms, memExtSyms] at hm
    | _ => simp [allocExtSyms, memExtSyms] at hm
  · simp [hm] at h

theorem star_of_star_restrict {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {extSyms : List String} {s0 s' : RunState}
    (hsafe : Safe prog cfg (restrictExt ext extSyms) s0)
    (hstar : Star (Step prog cfg (restrictExt ext extSyms)) s0 s') :
    Star (Step prog cfg ext) s0 s' := by
  induction hstar with
  | refl => exact .refl _
  | tail hprev hstep ih =>
    cases hstep with
    | det h => exact .tail ih (.det h)
    | det_ub h => exact .tail ih (.det_ub h)
    | readUndefInt hd v => exact .tail ih (.readUndefInt hd v)
    | strLit hd hsz ha => exact .tail ih (.strLit hd hsz ha)
    | localDecl hd hsz hal hba ha hwr => exact .tail ih (.localDecl hd hsz hal hba ha hwr)
    | localDecl_ub hd hbad => exact .tail ih (.localDecl_ub hd hbad)
    | call_internal hd hfn hco hp => exact .tail ih (.call_internal hd hfn hco hp)
    | call_internal_ub hd hfn hbad => exact .tail ih (.call_internal_ub hd hfn hbad)
    | call_ext_ub hd hnfn hbad => exact .tail ih (.call_ext_ub hd hnfn hbad)
    | call_ext hd hnfn hsig hco hext =>
      rename_i sym _ _ _ _ _ coerced _ _ _ _ m_ os_ out _
      cases out with
      | ub => exact False.elim (hsafe .ub (.tail hprev (Step.call_ext hd hnfn hsig hco hext)) rfl)
      | ok ret m' os' =>
        by_cases hmem : sym ∈ extSyms
        · have hext' : ext sym coerced m_ os_ (.ok ret m' os') := by
            rwa [restrictExt_mem ext extSyms hmem] at hext
          exact .tail ih (Step.call_ext hd hnfn hsig hco hext')
        · simp [restrictExt, hmem] at hext

theorem star_restrict_of_star {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {extSyms : List String} {s0 s' : RunState}
    (hsafe : Safe prog cfg (restrictExt ext extSyms) s0)
    (hstar : Star (Step prog cfg ext) s0 s') :
    Star (Step prog cfg (restrictExt ext extSyms)) s0 s' := by
  induction hstar with
  | refl => exact .refl _
  | tail _ hstep ih =>
    cases hstep with
    | det h => exact .tail ih (.det h)
    | det_ub h => exact .tail ih (.det_ub h)
    | readUndefInt hd v => exact .tail ih (.readUndefInt hd v)
    | strLit hd hsz ha => exact .tail ih (.strLit hd hsz ha)
    | localDecl hd hsz hal hba ha hwr => exact .tail ih (.localDecl hd hsz hal hba ha hwr)
    | localDecl_ub hd hbad => exact .tail ih (.localDecl_ub hd hbad)
    | call_internal hd hfn hco hp => exact .tail ih (.call_internal hd hfn hco hp)
    | call_internal_ub hd hfn hbad => exact .tail ih (.call_internal_ub hd hfn hbad)
    | call_ext_ub hd hnfn hbad => exact .tail ih (.call_ext_ub hd hnfn hbad)
    | call_ext hd hnfn hsig hco hext =>
      rename_i sym _ _ _ _ _ coerced _ _ _ _ m_ os_ out _
      by_cases hmem : sym ∈ extSyms
      · cases out with
        | ub =>
          have hext' : restrictExt ext extSyms sym coerced m_ os_ .ub := by
            rwa [restrictExt_mem ext extSyms hmem]
          exact .tail ih (Step.call_ext hd hnfn hsig hco hext')
        | ok ret m' os' =>
          have hext' : restrictExt ext extSyms sym coerced m_ os_ (.ok ret m' os') := by
            rwa [restrictExt_mem ext extSyms hmem]
          exact .tail ih (Step.call_ext hd hnfn hsig hco hext')
      · have hub : restrictExt ext extSyms sym coerced m_ os_ .ub := by simp [restrictExt, hmem]
        exact False.elim (hsafe .ub (.tail ih (Step.call_ext hd hnfn hsig hco hub)) rfl)

theorem safe_of_safe_restrict {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {extSyms : List String} {s0 : RunState}
    (hsafe : Safe prog cfg (restrictExt ext extSyms) s0) :
    Safe prog cfg ext s0 :=
  fun s' hstar => hsafe s' (star_restrict_of_star hsafe hstar)

theorem terminatesSafely_of_restrict {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {extSyms : List String} {s0 : RunState}
    (ht : TerminatesSafely prog cfg (restrictExt ext extSyms) s0) :
    TerminatesSafely prog cfg ext s0 :=
  ⟨safe_of_safe_restrict ht.1,
   let ⟨v, m, os, hs⟩ := ht.2
   ⟨v, m, os, star_of_star_restrict ht.1 hs⟩⟩

/-- `Libc.ExtStep` is total: every call either has an `ExtOk` transition or transitions to `.ub`. -/
theorem libc_ext_total (sym : String) (args : List Val) (m : Mem) (os : OSState) :
    ∃ out, Libc.ExtStep sym args m os out := by
  by_cases h : ∃ ret m' os', Libc.ExtOk sym args m os ret m' os'
  · obtain ⟨ret, m', os', hok⟩ := h
    exact ⟨.ok ret m' os', hok⟩
  · exact ⟨.ub, h⟩

/-- Any external symbol (absent from `prog.fns`) terminates in 1 step under `Libc.ExtStep`. -/
theorem calleeTerminates_libc_ext {prog : Prog} {cfg : PointerConfig} {sym : String}
    (hnfn : prog.fns sym = none) :
    CalleeTerminates prog cfg Libc.ExtStep sym :=
  calleeTerminates_ext hnfn (libc_ext_total sym)

/-! ## 2. Standard Libc `PCMFnValid` Theorems (`free`, `malloc`, `memcpy`, `memset`) -/

private theorem extOk_free_inv {args : List Val} {m : Mem} {os : OSState}
    {rv : Val} {m' : Mem} {os' : OSState}
    (h : Libc.ExtOk "free" args m os rv m' os') :
    rv = .void ∧ os' = os ∧
    ((args = [.null] ∧ m' = m) ∨ (∃ b, args = [.ptr b 0] ∧ m.free b = some m')) := by
  have aux : ∀ {fn a m1 os1 r m2 os2}, Libc.ExtOk fn a m1 os1 r m2 os2 → fn = "free" →
      r = .void ∧ os2 = os1 ∧
      ((a = [.null] ∧ m2 = m1) ∨ (∃ b, a = [.ptr b 0] ∧ m1.free b = some m2)) := by
    intro fn a m1 os1 r m2 os2 hok
    cases hok with
    | free_null => intro _; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | free_ok b _ _ _ hf => intro _; exact ⟨rfl, rfl, Or.inr ⟨b, rfl, hf⟩⟩
    | lseek_ok fn' hfn => intro heq; subst heq; exact absurd hfn (by decide)
    | printf_zero fn' hfn => intro heq; subst heq; exact absurd hfn (by decide)
    | printf_ok fn' hfn => intro heq; subst heq; exact absurd hfn (by decide)
    | _ => intro heq; exact absurd heq (by decide)
  exact aux h rfl

/-- `free(void *p)` satisfies `pcmFreeSpec` under any external handler matching `Libc.ExtStep`
on `"free"` (including `Libc.ExtStep`, `memExt`, `allocExt`, or `restrictExt Libc.ExtStep ["free"]`). -/
theorem pcmFree_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hnfn : prog.fns "free" = none)
    (hext : ∀ args m os out, ext "free" args m os out ↔ Libc.ExtStep "free" args m os out) :
    PCMFnValid prog cfg ext n "free" pcmFreeSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre _ hk
  rcases g with ⟨pV, b, sz⟩
  dsimp only [pcmFreeSpec] at hsig hco hpre hk
  have ⟨hargs, hSt⟩ := hpre.elim_pure_left
  subst hargs
  refine WP.of_call_ext hd hnfn hsig hco (fun hbad => ?_) (fun rv m' os' hok => ?_)
  · rw [hext] at hbad
    rcases hSt.elim_or with hNull | hBlk
    · obtain ⟨rfl, _⟩ := hNull.elim_pure_only
      exact hbad ⟨.void, m, os, Libc.ExtOk.free_null m os⟩
    · obtain ⟨rfl, hHeap⟩ := hBlk.elim_pure_left
      unfold PCMHeapBlock Uninit at hHeap
      obtain ⟨bs, h1⟩ := (hHeap.conseq (psep_exists_right _ _).mp).elim_exists
      obtain ⟨hlen, h2⟩ := (h1.conseq (by pcm_cancel : _ ⊢ ⌜bs.length = sz⌝ ∗ (Dealloc b sz .heap ∗ PointsToRaw b 0 Frac.full bs ∗ pemp))).elim_pure_left
      obtain ⟨m', hf, _⟩ := PCMSt.free h2 hlen
      exact hbad ⟨.void, m', os, Libc.ExtOk.free_ok b m m' os hf⟩
  · rw [hext] at hok
    obtain ⟨hrv, hosEq, hcase⟩ := extOk_free_inv hok
    subst hrv; subst hosEq
    rcases hSt.elim_or with hNull | hBlk
    · obtain ⟨rfl, hEmp⟩ := hNull.elim_pure_only
      rcases hcase with ⟨_, hmEq⟩ | ⟨b', hEq, _⟩
      · subst hmEq
        exact hk .void m' os' (hEmp.intro_pure_only rfl) trivial
      · cases hEq
    · obtain ⟨rfl, hHeap⟩ := hBlk.elim_pure_left
      rcases hcase with ⟨hEq, _⟩ | ⟨b', hEq, hf'⟩
      · cases hEq
      · injection hEq with hPtr _; injection hPtr with hb _; subst hb
        unfold PCMHeapBlock Uninit at hHeap
        obtain ⟨bs, h1⟩ := (hHeap.conseq (psep_exists_right _ _).mp).elim_exists
        obtain ⟨hlen, h2⟩ := (h1.conseq (by pcm_cancel : _ ⊢ ⌜bs.length = sz⌝ ∗ (Dealloc b sz .heap ∗ PointsToRaw b 0 Frac.full bs ∗ pemp))).elim_pure_left
        obtain ⟨m1, hf1, hEmp⟩ := PCMSt.free h2 hlen
        rw [hf1, Option.some.injEq] at hf'; subst hf'
        exact hk .void m1 os' (hEmp.intro_pure_only rfl) trivial

private theorem extOk_malloc_inv {g : BitVec 64} {m : Mem} {os : OSState}
    {rv : Val} {m' : Mem} {os' : OSState}
    (h : Libc.ExtOk "malloc" [.int .u64 g] m os rv m' os') :
    os' = os ∧
    ((rv = .null ∧ m' = m) ∨
     (∃ (hsz : g.toNat < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0) (bid : BlockId),
       rv = .ptr bid 0 ∧
       m.alloc g.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba = (bid, m'))) := by
  have aux : ∀ {fn a m1 os1 r m2 os2}, Libc.ExtOk fn a m1 os1 r m2 os2 →
      fn = "malloc" → a = [.int .u64 g] →
      os2 = os1 ∧
      ((r = .null ∧ m2 = m1) ∨
       (∃ (hsz : g.toNat < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0) (bid : BlockId),
         r = .ptr bid 0 ∧
         m1.alloc g.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba = (bid, m2))) := by
    intro fn a m1 os1 r m2 os2 hok
    cases hok with
    | malloc_null => intro _ _; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    | malloc_ok sz hsz base hba _ m2 bid _ halloc =>
      intro _ ha
      injection ha with hv _; injection hv with _ hbv
      have hszEq : sz = g.toNat := by
        have hlt64 : sz < 2 ^ 64 := by rw [ptrDiffLimit_val] at hsz; omega
        have h1 := congrArg BitVec.toNat hbv
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using h1
      subst hszEq
      exact ⟨rfl, Or.inr ⟨hsz, base, hba, bid, rfl, halloc⟩⟩
    | lseek_ok fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | printf_zero fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | printf_ok fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | _ => intro heq _; exact absurd heq (by decide)
  exact aux h rfl rfl

/-- `malloc(size_t sz)` satisfies `pcmMallocSpec` under any external handler matching
`Libc.ExtStep` on `"malloc"`. -/
theorem pcmMalloc_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hnfn : prog.fns "malloc" = none)
    (hext : ∀ args m os out, ext "malloc" args m os out ↔ Libc.ExtStep "malloc" args m os out) :
    PCMFnValid prog cfg ext n "malloc" pcmMallocSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre _ hk
  dsimp only [pcmMallocSpec] at hsig hco hpre hk
  obtain ⟨rfl, hEmp⟩ := hpre.elim_pure_only
  refine WP.of_call_ext hd hnfn hsig hco (fun hbad => ?_) (fun rv m' os' hok => ?_)
  · rw [hext] at hbad
    have hbv : BitVec.ofNat 64 g.toNat = g := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt g.isLt])
    exact hbad ⟨.null, m, os, hbv ▸ Libc.ExtOk.malloc_null g.toNat m os⟩
  · rw [hext] at hok
    obtain ⟨hosEq, hcase⟩ := extOk_malloc_inv hok
    subst hosEq
    rcases hcase with ⟨hrv, hmEq⟩ | ⟨hsz, base, hba, bid, hrv, halloc⟩
    · subst hrv; subst hmEq
      exact hk .null m' os' ((hEmp.intro_pure_only rfl).conseq por_inl) trivial
    · subst hrv
      have hAlloc := hEmp.alloc g.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba
      dsimp only at hAlloc
      rw [halloc] at hAlloc
      have hDrop : PCMSt m' (Dealloc bid g.toNat .heap ∗ PointsToRaw bid 0 Frac.full ((List.range g.toNat).map fun _ => .undef)) F :=
        (hAlloc.conseq (by pcm_cancel : _ ⊢ (BlockInfo bid ⟨g.toNat, 16, .rw, .heap, base⟩ ∗ pemp) ∗
          (Dealloc bid g.toNat .heap ∗ PointsToRaw bid 0 Frac.full ((List.range g.toNat).map fun _ => .undef)))).drop_left
      have hBlk : PCMSt m' (PCMHeapBlock bid g.toNat) F :=
        hDrop.conseq (psep_mono_right (pexists_intro ((List.range g.toNat).map fun _ => .undef)
          (psep_pure_intro_left (by simp) (Entails.refl _))))
      have hEx : ⌜Val.ptr bid 0 = Val.ptr bid 0⌝ ∗ PCMHeapBlock bid g.toNat ⊢
          pexists fun (b : BlockId) => ⌜Val.ptr bid 0 = .ptr b 0⌝ ∗ PCMHeapBlock b g.toNat :=
        pexists_intro bid (Entails.refl _)
      have hPost : PCMSt m' (por ⌜Val.ptr bid 0 = .null⌝ (pexists fun (b : BlockId) => ⌜Val.ptr bid 0 = .ptr b 0⌝ ∗ PCMHeapBlock b g.toNat)) F :=
        (hBlk.intro_pure_left (rfl : Val.ptr bid 0 = Val.ptr bid 0)).conseq (hEx.trans por_inr)
      exact hk (.ptr bid 0) m' os' hPost trivial

/-- Non-null arbitrary-offset `memcpy` specification matching `Libc.ExtOk.memcpy_ok` directly
(valid for any `n ≥ 0` on live arbitrary-offset disjoint slices, including `n = 0` at live ptrs). -/
def pcmMemcpyPtrSpec : PCMFnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), .int .u64]
  retTy := .ptr .void
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × Frac × List UInt8 × BitVec 64
  pre := fun g args =>
    let (bd, od, bmd, bs, os_, q, bytes, n) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 n] ∧
      bytes.length = n.toNat ∧ od + n.toNat ≤ bmd.size ∧ os_ + n.toNat < ptrDiffLimit ∧
      bmd.perm = .rw ∧ (bd ≠ bs ∨ od + n.toNat ≤ os_ ∨ os_ + n.toNat ≤ od)⌝ ∗
    BlockInfo bd bmd ∗ Uninit bd od n.toNat ∗
    PointsToRaw bs os_ q (bytes.map MemByte.byte)
  post := fun g _ rv =>
    let (bd, od, bmd, bs, os_, q, bytes, _) := g
    ⌜rv = .ptr bd (Int64.ofInt (od : Int))⌝ ∗
    BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full (bytes.map MemByte.byte) ∗
    PointsToRaw bs os_ q (bytes.map MemByte.byte)

/-- Non-null arbitrary-offset `memset` specification matching `Libc.ExtOk.memset_ok` directly. -/
def pcmMemsetPtrSpec : PCMFnSpec where
  paramTys := [.ptr .void, .int .i32, .int .u64]
  retTy := .ptr .void
  ghost := BlockId × Nat × BlockMeta × BitVec 32 × BitVec 64
  pre := fun g args =>
    let (bd, od, bmd, c, n) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .int .i32 c, .int .u64 n] ∧
      od + n.toNat ≤ bmd.size ∧ bmd.perm = .rw⌝ ∗
    BlockInfo bd bmd ∗ Uninit bd od n.toNat
  post := fun g _ rv =>
    let (bd, od, bmd, c, n) := g
    ⌜rv = .ptr bd (Int64.ofInt (od : Int))⌝ ∗
    BlockInfo bd bmd ∗
    PointsToRaw bd od Frac.full (List.replicate n.toNat (.byte (UInt8.ofNat (c.toNat % 256))))

private theorem extOk_memcpy_inv {bd bs : BlockId} {od os_ : Int64} {n : BitVec 64}
    {m : Mem} {os : OSState} {rv : Val} {m' : Mem} {os' : OSState}
    (h : Libc.ExtOk "memcpy" [.ptr bd od, .ptr bs os_, .int .u64 n] m os rv m' os') :
    rv = .ptr bd od ∧ os' = os ∧
    ∃ k bytes, BitVec.ofNat 64 k = n ∧
      m.readBytes bs os_ k = some bytes ∧ m.writeBytes bd od bytes = some m' := by
  have aux : ∀ {fn a m1 os1 r m2 os2}, Libc.ExtOk fn a m1 os1 r m2 os2 →
      fn = "memcpy" → a = [.ptr bd od, .ptr bs os_, .int .u64 n] →
      r = .ptr bd od ∧ os2 = os1 ∧
      ∃ k bytes, BitVec.ofNat 64 k = n ∧
        m1.readBytes bs os_ k = some bytes ∧ m1.writeBytes bd od bytes = some m2 := by
    intro fn a m1 os1 r m2 os2 hok
    cases hok with
    | memcpy_ok bd' bs' od' os' k bytes _ m2 _ _ hrd hwr =>
      intro _ ha
      injection ha with h1 ht1; injection ht1 with h2 ht2; injection ht2 with h3 _
      injection h1 with hbd hod; injection h2 with hbs hos; injection h3 with _ hn
      subst hbd hod hbs hos
      exact ⟨rfl, rfl, k, bytes, hn, hrd, hwr⟩
    | lseek_ok fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | printf_zero fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | printf_ok fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | _ => intro heq _; exact absurd heq (by decide)
  exact aux h rfl rfl

private theorem extOk_memset_inv {bd : BlockId} {od : Int64} {c : BitVec 32} {n : BitVec 64}
    {m : Mem} {os : OSState} {rv : Val} {m' : Mem} {os' : OSState}
    (h : Libc.ExtOk "memset" [.ptr bd od, .int .i32 c, .int .u64 n] m os rv m' os') :
    rv = .ptr bd od ∧ os' = os ∧
    ∃ k, BitVec.ofNat 64 k = n ∧
      m.writeBytes bd od (List.replicate k (.byte (UInt8.ofNat (c.toNat % 256)))) = some m' := by
  have aux : ∀ {fn a m1 os1 r m2 os2}, Libc.ExtOk fn a m1 os1 r m2 os2 →
      fn = "memset" → a = [.ptr bd od, .int .i32 c, .int .u64 n] →
      r = .ptr bd od ∧ os2 = os1 ∧
      ∃ k, BitVec.ofNat 64 k = n ∧
        m1.writeBytes bd od (List.replicate k (.byte (UInt8.ofNat (c.toNat % 256)))) = some m2 := by
    intro fn a m1 os1 r m2 os2 hok
    cases hok with
    | memset_ok bd' od' c' k _ m2 _ hwr =>
      intro _ ha
      injection ha with h1 ht1; injection ht1 with h2 ht2; injection ht2 with h3 _
      injection h1 with hbd hod; injection h2 with _ hc; injection h3 with _ hn
      subst hbd hod hc
      exact ⟨rfl, rfl, k, hn, hwr⟩
    | lseek_ok fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | printf_zero fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | printf_ok fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | _ => intro heq _; exact absurd heq (by decide)
  exact aux h rfl rfl

private theorem writeBytes_len_eq {m m' : Mem} {b : BlockId} {o : Int64} {bs : List MemByte}
    (hwr : m.writeBytes b o bs = some m') :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ o.toInt ∧ o.toInt.toNat + bs.length ≤ blk.size := by
  unfold Mem.writeBytes at hwr
  split at hwr
  · cases hwr
  · next blk hb =>
    split at hwr
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      have ⟨h0, hhi⟩ := inBounds_iff.mp hcond.2
      exact ⟨blk, hb, h0, hhi⟩
    · cases hwr

/-- `memcpy` satisfies `pcmMemcpyPtrSpec` for any positive `n > 0` (also works directly inside
guarded `if (n > 0) memcpy(...)` wrappers using `OptUninitSlice`/`OptBytesSlice`). -/
theorem pcmMemcpy_pos_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "memcpy" = none)
    (hext : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out)
    {j : Nat} {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    {bd bs : BlockId} {od os_ : Nat} {bmd : BlockMeta} {q : Frac} {bytes : List UInt8}
    {lenBV : BitVec 64} {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn "memcpy" fnTy argVals fs ctx env blks m os k))
    (hsig : fnTy.unqual = .fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), .int .u64] false)
    (hco : coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false argVals =
      some [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 lenBV])
    (hpos : 0 < lenBV.toNat)
    (hlen : bytes.length = lenBV.toNat)
    (hlimD : od + lenBV.toNat ≤ bmd.size)
    (hlimS : os_ + lenBV.toNat < ptrDiffLimit)
    (hrw : bmd.perm = .rw)
    (hdisj : bd ≠ bs ∨ od + lenBV.toNat ≤ os_ ∨ os_ + lenBV.toNat ≤ od)
    (hSt : PCMSt m (BlockInfo bd bmd ∗ Uninit bd od lenBV.toNat ∗ PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ R) F)
    (hk : ∀ m', PCMSt m' (BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full (bytes.map MemByte.byte) ∗
        PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ R) F →
      WP prog cfg ext j
        (.running (.expr (.ret (.rval (.ptr bd (Int64.ofInt (od : Int))) (.ptr .void)) fs) ctx []) env blks m' os k) Φ) :
    WP prog cfg ext j s Φ := by
  have hS_pos : 0 < (bytes.map MemByte.byte).length := by simp [hlen, hpos]
  have hRdSt : PCMSt m (PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ (BlockInfo bd bmd ∗ Uninit bd od lenBV.toNat ∗ R)) F :=
    hSt.conseq (by pcm_cancel)
  have hRd := PCMSt.readBytes hRdSt hS_pos
  simp only [List.length_map, hlen] at hRd
  have hWrSt : PCMSt m (BlockInfo bd bmd ∗ Uninit bd od lenBV.toNat ∗ (PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ R)) F :=
    hSt.conseq (by pcm_cancel)
  obtain ⟨m1, hWr, hSt1⟩ := PCMSt.writeBytes_uninit hWrSt hrw (by simp [hlen]) hS_pos
  have hbv : BitVec.ofNat 64 lenBV.toNat = lenBV := BitVec.eq_of_toNat_eq (by simp)
  have hDisjBool : Libc.ptrDisjointOrEq bd (Int64.ofInt (od : Int)) bs (Int64.ofInt (os_ : Int)) lenBV.toNat = true := by
    obtain ⟨blkD, hbD, _, _⟩ := writeBytes_len_eq hWr
    have hmt : BlockMeta.ofBlock blkD = bmd := by
      have hB : PCMSt m (BlockInfo bd bmd ∗ (Uninit bd od lenBV.toNat ∗ PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ R)) F :=
        hSt.conseq (by pcm_cancel)
      obtain ⟨_, ⟨hM, hR', hcMR, rfl, rfl, _⟩, hH'⟩ := hB
      exact (hH'.drop_right hcMR).meta_eq (by simp [Heaplet.metaOnly]) hbD
    have hsz : blkD.size = bmd.size := congrArg BlockMeta.size hmt
    have hlimD' : od < ptrDiffLimit := by have := blkD.sizeLt; omega
    have hod : (Int64.ofInt (od : Int)).toInt = (od : Int) := int64_ofNat_toInt hlimD'
    have hos : (Int64.ofInt (os_ : Int)).toInt = (os_ : Int) := int64_ofNat_toInt (by omega)
    unfold Libc.ptrDisjointOrEq
    rw [hod, hos]
    rcases hdisj with hne | h1 | h2
    · simp [bne_iff_ne, hne]
    · simp [show (od : Int) + (lenBV.toNat : Int) ≤ (os_ : Int) by omega]
    · simp [show (os_ : Int) + (lenBV.toNat : Int) ≤ (od : Int) by omega]
  refine WP.of_call_ext hd hnfn hsig hco (fun hbad => ?_) (fun rv m' os' hok => ?_)
  · rw [hext] at hbad
    exact hbad ⟨.ptr bd (Int64.ofInt (od : Int)), m1, os,
      hbv ▸ Libc.ExtOk.memcpy_ok bd bs (Int64.ofInt (od : Int)) (Int64.ofInt (os_ : Int))
        lenBV.toNat (bytes.map MemByte.byte) m m1 os hDisjBool hRd hWr⟩
  · rw [hext] at hok
    obtain ⟨rfl, rfl, kLen, rawBytes, hkBv, hRd', hWr'⟩ := extOk_memcpy_inv hok
    obtain ⟨blkD, hbD, _, hhiD⟩ := writeBytes_len_eq hWr'
    have hlt64 : kLen < 2 ^ 64 := by
      have := blkD.sizeLt
      rw [ptrDiffLimit_val] at this
      have hlenRaw : rawBytes.length = kLen := by
        unfold Mem.readBytes at hRd'
        cases hbs : m.blocks bs with
        | none => simp [hbs] at hRd'
        | some blkS =>
          simp only [hbs, bind, Option.bind] at hRd'
          cases hin : Mem.inBounds blkS (Int64.ofInt (os_ : Int)) kLen with
          | false => simp [hin, guard, Alternative.failure] at hRd'
          | true =>
            simp only [hin, guard_true, pure, Pure.pure, Option.some.injEq] at hRd'
            subst hRd'; simp
      omega
    have hkEq : kLen = lenBV.toNat := by
      have h1 := congrArg BitVec.toNat hkBv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using h1
    subst hkEq
    rw [hRd, Option.some.injEq] at hRd'; subst hRd'
    rw [hWr, Option.some.injEq] at hWr'; subst hWr'
    exact hk m1 (hSt1.conseq (by pcm_cancel))

/-- `memset` satisfies `pcmMemsetPtrSpec` for any positive `n > 0`. -/
theorem pcmMemset_pos_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "memset" = none)
    (hext : ∀ args m os out, ext "memset" args m os out ↔ Libc.ExtStep "memset" args m os out)
    {j : Nat} {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    {bd : BlockId} {od : Nat} {bmd : BlockMeta} {c : BitVec 32} {lenBV : BitVec 64}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn "memset" fnTy argVals fs ctx env blks m os k))
    (hsig : fnTy.unqual = .fnPtr (.ptr .void) [.ptr .void, .int .i32, .int .u64] false)
    (hco : coerceCallArgs m [.ptr .void, .int .i32, .int .u64] false argVals =
      some [.ptr bd (Int64.ofInt (od : Int)), .int .i32 c, .int .u64 lenBV])
    (hpos : 0 < lenBV.toNat)
    (hrw : bmd.perm = .rw)
    (hSt : PCMSt m (BlockInfo bd bmd ∗ Uninit bd od lenBV.toNat ∗ R) F)
    (hk : ∀ m', PCMSt m' (BlockInfo bd bmd ∗
        PointsToRaw bd od Frac.full (List.replicate lenBV.toNat (.byte (UInt8.ofNat (c.toNat % 256)))) ∗ R) F →
      WP prog cfg ext j
        (.running (.expr (.ret (.rval (.ptr bd (Int64.ofInt (od : Int))) (.ptr .void)) fs) ctx []) env blks m' os k) Φ) :
    WP prog cfg ext j s Φ := by
  let fillBs := List.replicate lenBV.toNat (MemByte.byte (UInt8.ofNat (c.toNat % 256)))
  have hFillLen : fillBs.length = lenBV.toNat := List.length_replicate
  have hFillPos : 0 < fillBs.length := by omega
  obtain ⟨m1, hWr, hSt1⟩ := PCMSt.writeBytes_uninit hSt hrw hFillLen hFillPos
  have hbv : BitVec.ofNat 64 lenBV.toNat = lenBV := BitVec.eq_of_toNat_eq (by simp)
  refine WP.of_call_ext hd hnfn hsig hco (fun hbad => ?_) (fun rv m' os' hok => ?_)
  · rw [hext] at hbad
    exact hbad ⟨.ptr bd (Int64.ofInt (od : Int)), m1, os,
      hbv ▸ Libc.ExtOk.memset_ok bd (Int64.ofInt (od : Int)) c lenBV.toNat m m1 os hWr⟩
  · rw [hext] at hok
    obtain ⟨rfl, rfl, kLen, hkBv, hWr'⟩ := extOk_memset_inv hok
    obtain ⟨blkD, _, _, hhiD⟩ := writeBytes_len_eq hWr'
    have hlt64 : kLen < 2 ^ 64 := by
      have := blkD.sizeLt
      rw [ptrDiffLimit_val] at this
      simp only [List.length_replicate] at hhiD
      omega
    have hkEq : kLen = lenBV.toNat := by
      have h1 := congrArg BitVec.toNat hkBv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using h1
    subst hkEq
    rw [hWr, Option.some.injEq] at hWr'; subst hWr'
    exact hk m1 hSt1

/-! ## 3. Fractional Caller Frame (`frameHalfPCM`), `LiveBounded` & Adequacy -/

noncomputable def frameHalfPCM (m : Mem) (allowed : BlockSet) : Heaplet where
  bytes := fun (b, o) =>
    match C99.Logic.frameOutside m allowed b with
    | some blk => if o < blk.size then some (Frac.half, blk.bytes o) else none
    | none => none
  blockMeta := fun b => (C99.Logic.frameOutside m allowed b).map BlockMeta.ofBlock
  dealloc := fun b => (C99.Logic.frameOutside m allowed b).map fun blk => (blk.size, blk.kind)

theorem validIn_frameHalfPCM (m : Mem) (allowed : BlockSet) :
    Heaplet.ValidIn m (frameHalfPCM m allowed) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b o q v he
    simp only [frameHalfPCM] at he
    cases hf : C99.Logic.frameOutside m allowed b with
    | none => rw [hf] at he; cases he
    | some blk =>
      rw [hf] at he
      by_cases hlt : o < blk.size
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨_, rfl⟩ := he
        have hb : m.blocks b = some blk := by
          unfold C99.Logic.frameOutside at hf; split at hf <;> first | cases hf | exact hf
        exact ⟨blk, hb, hlt, rfl⟩
      · simp [hlt] at he
  · intro b bm he
    simp only [frameHalfPCM, Option.map_eq_some_iff] at he
    obtain ⟨blk, hf, rfl⟩ := he
    have hb : m.blocks b = some blk := by
      unfold C99.Logic.frameOutside at hf; split at hf <;> first | cases hf | exact hf
    exact ⟨lt_nextBlock_of_some hb, fun blk' hb' => by rw [hb, Option.some.injEq] at hb'; subst hb'; rfl⟩
  · intro b sz kd he
    simp only [frameHalfPCM, Option.map_eq_some_iff] at he
    obtain ⟨blk, hf, hsk⟩ := he
    injection hsk with h1 h2; subst h1 h2
    have hb : m.blocks b = some blk := by
      unfold C99.Logic.frameOutside at hf; split at hf <;> first | cases hf | exact hf
    exact ⟨blk, hb, rfl, rfl⟩

theorem frameHalf_bytes {m m' : Mem} {Q : PProp} {allowed : BlockSet}
    (hs : PCMSt m' Q (frameHalfPCM m allowed)) :
    ∀ b blk, m.blocks b = some blk → ¬ allowed b →
      ∃ blk', m'.blocks b = some blk' ∧
        BlockMeta.ofBlock blk' = BlockMeta.ofBlock blk ∧
        ∀ o < blk.size, blk'.bytes o = blk.bytes o := by
  intro b blk hb hna
  obtain ⟨_, _, hH⟩ := hs
  have hv := hH.valid_frame
  have hF : C99.Logic.frameOutside m allowed b = some blk := by
    rw [C99.Logic.frameOutside_of_not_allowed hna, hb]
  have hdealloc : (frameHalfPCM m allowed).dealloc b = some (blk.size, blk.kind) := by
    simp [frameHalfPCM, hF]
  have hmeta : (frameHalfPCM m allowed).blockMeta b = some (BlockMeta.ofBlock blk) := by
    simp [frameHalfPCM, hF]
  obtain ⟨blk', hblk', _, _⟩ := hv.2.2 b blk.size blk.kind hdealloc
  have hbm := (hv.2.1 b (BlockMeta.ofBlock blk) hmeta).2 blk' hblk'
  refine ⟨blk', hblk', hbm, fun o ho => ?_⟩
  have hbyte : (frameHalfPCM m allowed).bytes (b, o) = some (Frac.half, blk.bytes o) := by
    simp [frameHalfPCM, hF, ho]
  obtain ⟨blk'', hblk'', _, hbv⟩ := hv.1 b o Frac.half (blk.bytes o) hbyte
  rw [hblk', Option.some.injEq] at hblk''
  subst hblk''
  exact hbv

theorem framePreserved_half {m m' : Mem} {Q : PProp} {allowed : BlockSet}
    (hs : PCMSt m' Q (frameHalfPCM m allowed))
    (hoob : MemOOBPreserved m m')
    (hnew : ∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
      blk.kind = .global ∧ blk.perm = .ro) :
    C99.Spec.FramePreserved m m' allowed := by
  refine ⟨?_, hnew⟩
  intro b hsome hna
  cases hb : m.blocks b with
  | none => simp [hb] at hsome
  | some blk =>
    obtain ⟨blk', hblk', hbm, hin⟩ := frameHalf_bytes hs b blk hb hna
    obtain ⟨_, hout⟩ := hoob.2 b blk blk' hb hblk'
    have heq : blk' = blk := Block.eq_of_meta_bytes hbm fun o => by
      by_cases ho : o < blk.size
      · exact hin o ho
      · exact hout o (Nat.le_of_not_lt ho)
    subst heq; exact hblk'

/-- Monotonicity of `FramePreserved` in the allowed-modification block set (e.g. extending
`writes ps` to `writes ps ∨ b = os.errnoBlk`). -/
theorem framePreserved_mono {m m' : Mem} {a1 a2 : BlockSet}
    (hsub : ∀ b, a1 b → a2 b) (hf : C99.Spec.FramePreserved m m' a1) :
    C99.Spec.FramePreserved m m' a2 :=
  ⟨fun b hs hna2 => hf.1 b hs fun ha1 => hna2 (hsub b ha1),
   fun b blk h0 h1 hna2 => hf.2 b blk h0 h1 fun ha1 => hna2 (hsub b ha1)⟩

/-- Direct adequacy lifting step-indexed `WP` over `restrictExt Libc.ExtStep extSyms`
to `Safe` + `FramePreserved` under full `Libc.ExtStep`. -/
theorem adequacy_frameHalf_restrict {prog : Prog} {cfg : PointerConfig} {extSyms : List String}
    {s0 : RunState} {f : String} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m0 : Mem} {os0 : OSState} {rt : CTy}
    {allowed : BlockSet} {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop rt)))
    (hoobExt : ExtOOBPreserved (restrictExt Libc.ExtStep extSyms))
    (hnewExt : ExtNewBlocksOk (restrictExt Libc.ExtStep extSyms) allowed)
    (hwp : ∀ n, WP prog cfg (restrictExt Libc.ExtStep extSyms) n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg Libc.ExtStep s0 ∧
    ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  have hm0 : stateMem s0 = some m0 := by
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd
    rfl
  obtain ⟨hsafeR, hpostR⟩ := WP.adequacy hwp
  refine ⟨safe_of_safe_restrict hsafeR, fun rv m' os' hstar => ?_⟩
  have hstarR := star_restrict_of_star hsafeR hstar
  obtain ⟨hsPCM, hP⟩ := hpostR rv m' os' hstarR
  have hoob := star_oob_preserved hoobExt hstarR hm0 rfl
  have hnew := C99.Logic.star_new_blocks_ok hnewExt hd hstarR
  exact ⟨hsPCM, hP, framePreserved_half hsPCM hoob hnew⟩

theorem of_frameHalf_emp (m : Mem) (allowed : BlockSet) :
    PCMSt m pemp (frameHalfPCM m allowed) :=
  ⟨Heaplet.empty, rfl, Heaplet.compat_empty_left _, by
    rw [Heaplet.op_empty_left]; exact validIn_frameHalfPCM m allowed⟩

theorem add_blockInfo_frameHalf {m : Mem} {allowed : BlockSet} {b : BlockId} {blk : Block}
    {P : PProp} (hb : m.blocks b = some blk)
    (hs : PCMSt m P (frameHalfPCM m allowed)) :
    PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ P) (frameHalfPCM m allowed) := by
  obtain ⟨h, hP, hcF, hvF⟩ := hs
  have hv_all := (Heaplet.ValidIn.op_iff hcF).mp hvF
  have hc_h : Heaplet.Compat (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) h := by
    refine ⟨(fun _ _ _ _ _ e _ => by cases e), ?_, fun _ => Or.inl rfl⟩
    intro x bm1 bm2 e1 e2
    by_cases hxb : x = b
    · subst hxb; simp only [Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e1; subst e1
      exact (hv_all.1.2.1 x bm2 e2).2 blk hb
    · simp only [Heaplet.metaOnly, hxb, ↓reduceIte] at e1; cases e1
  have hc_op : Heaplet.Compat (Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) h) (frameHalfPCM m allowed) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op, Heaplet.metaOnly] at e1
      exact hcF.1 p q1 v1 q2 v2 e1 e2
    · intro x bm1 bm2 e1 e2
      by_cases hxb : x = b
      · subst hxb; simp only [Heaplet.op, Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e1; subst e1
        exact (hv_all.2.2.1 x bm2 e2).2 blk hb
      · simp only [Heaplet.op, Heaplet.metaOnly, hxb, ↓reduceIte] at e1
        exact hcF.2.1 x bm1 bm2 e1 e2
    · intro x
      rcases hcF.2.2 x with hh | hF
      · exact Or.inl (by simp [Heaplet.op, Heaplet.metaOnly, hh])
      · exact Or.inr hF
  have hv_meta : Heaplet.ValidIn m (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) := by
    refine ⟨(fun _ _ _ _ e => by cases e), ?_, (fun _ _ _ e => by cases e)⟩
    intro x bm e
    by_cases hxb : x = b
    · subst hxb; simp only [Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e; subst e
      exact ⟨lt_nextBlock_of_some hb, fun blk' hb' => by rw [hb, Option.some.injEq] at hb'; subst hb'; rfl⟩
    · simp only [Heaplet.metaOnly, hxb, ↓reduceIte] at e; cases e
  refine ⟨Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) h,
    ⟨_, h, hc_h, rfl, rfl, hP⟩, hc_op, ?_⟩
  rw [Heaplet.ValidIn.op_iff hc_op, Heaplet.ValidIn.op_iff hc_h]
  exact ⟨⟨hv_meta, hv_all.1⟩, hv_all.2⟩

/-! ### Aliasing-Safe Fractional Read-Only Composition (`LiveBounded`, `q8`, `q16`) -/

def q8 : Frac := ⟨1, 8, by decide, by decide, by decide⟩
def q16 : Frac := ⟨1, 16, by decide, by decide, by decide⟩

structure LiveBounded (m : Mem) (h : Heaplet) (num den : Nat) : Prop where
  valid : Heaplet.ValidIn m h
  bytesLe : ∀ p q v, h.bytes p = some (q, v) → q.num * den ≤ num * q.den
  metaLive : ∀ b bm, h.blockMeta b = some bm → ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm
  noDealloc : ∀ b, h.dealloc b = none

private theorem frac_compat_of_bounds {q1 q2 : Frac} {n1 n2 d : Nat}
    (hd : 0 < d) (hsum : n1 + n2 ≤ d)
    (h1 : q1.num * d ≤ n1 * q1.den) (h2 : q2.num * d ≤ n2 * q2.den) :
    Frac.Compat q1 q2 := by
  unfold Frac.Compat
  have h1' : q1.num * q2.den * d ≤ n1 * (q1.den * q2.den) := by
    calc q1.num * q2.den * d = (q1.num * d) * q2.den := by ac_rfl
      _ ≤ (n1 * q1.den) * q2.den := Nat.mul_le_mul_right _ h1
      _ = n1 * (q1.den * q2.den) := by ac_rfl
  have h2' : q2.num * q1.den * d ≤ n2 * (q1.den * q2.den) := by
    calc q2.num * q1.den * d = (q2.num * d) * q1.den := by ac_rfl
      _ ≤ (n2 * q2.den) * q1.den := Nat.mul_le_mul_right _ h2
      _ = n2 * (q1.den * q2.den) := by ac_rfl
  have h3 : (q1.num * q2.den + q2.num * q1.den) * d ≤ d * (q1.den * q2.den) := by
    calc (q1.num * q2.den + q2.num * q1.den) * d
        = q1.num * q2.den * d + q2.num * q1.den * d := Nat.add_mul _ _ _
      _ ≤ n1 * (q1.den * q2.den) + n2 * (q1.den * q2.den) := Nat.add_le_add h1' h2'
      _ = (n1 + n2) * (q1.den * q2.den) := (Nat.add_mul _ _ _).symm
      _ ≤ d * (q1.den * q2.den) := Nat.mul_le_mul_right _ hsum
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using h3) hd

private theorem frac_add_le_bound {q1 q2 : Frac} {n1 n2 d : Nat}
    (hc : Frac.Compat q1 q2)
    (h1 : q1.num * d ≤ n1 * q1.den) (h2 : q2.num * d ≤ n2 * q2.den) :
    (Frac.add q1 q2).num * d ≤ (n1 + n2) * (Frac.add q1 q2).den := by
  have haddEq : Frac.add q1 q2 =
      Frac.mkNorm (q1.num * q2.den + q2.num * q1.den) (q1.den * q2.den)
        (Nat.add_pos_left (Nat.mul_pos q1.numPos q2.denPos) _) hc := by
    have hc' : q1.num * q2.den + q2.num * q1.den ≤ q1.den * q2.den := hc
    unfold Frac.add; simp only [hc', ↓reduceDIte]
  have hcross : (Frac.add q1 q2).num * (q1.den * q2.den) =
      (q1.num * q2.den + q2.num * q1.den) * (Frac.add q1 q2).den := by
    rw [haddEq]; exact Frac.mkNorm_cross _ _ _ _
  have hd12 : 0 < q1.den * q2.den := Nat.mul_pos q1.denPos q2.denPos
  have hsum : (q1.num * q2.den + q2.num * q1.den) * d ≤ (n1 + n2) * (q1.den * q2.den) := by
    calc (q1.num * q2.den + q2.num * q1.den) * d
        = (q1.num * d) * q2.den + (q2.num * d) * q1.den := by
          rw [Nat.add_mul]; congr 1 <;> ac_rfl
      _ ≤ (n1 * q1.den) * q2.den + (n2 * q2.den) * q1.den :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
      _ = (n1 + n2) * (q1.den * q2.den) := by
          rw [Nat.add_mul]; congr 1 <;> ac_rfl
  have hmul : (q1.den * q2.den) * ((Frac.add q1 q2).num * d) ≤
      (q1.den * q2.den) * ((n1 + n2) * (Frac.add q1 q2).den) := by
    calc (q1.den * q2.den) * ((Frac.add q1 q2).num * d)
        = ((Frac.add q1 q2).num * (q1.den * q2.den)) * d := by ac_rfl
      _ = ((q1.num * q2.den + q2.num * q1.den) * (Frac.add q1 q2).den) * d := by rw [hcross]
      _ = ((q1.num * q2.den + q2.num * q1.den) * d) * (Frac.add q1 q2).den := by ac_rfl
      _ ≤ ((n1 + n2) * (q1.den * q2.den)) * (Frac.add q1 q2).den := Nat.mul_le_mul_right _ hsum
      _ = (q1.den * q2.den) * ((n1 + n2) * (Frac.add q1 q2).den) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul hd12

theorem liveBounded_op {m : Mem} {h1 h2 : Heaplet} {n1 n2 d : Nat}
    (hd : 0 < d) (hsum : n1 + n2 ≤ d)
    (hb1 : LiveBounded m h1 n1 d) (hb2 : LiveBounded m h2 n2 d) :
    Heaplet.Compat h1 h2 ∧ LiveBounded m (Heaplet.op h1 h2) (n1 + n2) d := by
  have hc : Heaplet.Compat h1 h2 := by
    refine ⟨?_, ?_, fun b => Or.inl (hb1.noDealloc b)⟩
    · intro ⟨b, i⟩ q1 v1 q2 v2 e1 e2
      obtain ⟨blk1, hlive1, _, hv1⟩ := hb1.valid.1 b i q1 v1 e1
      obtain ⟨blk2, hlive2, _, hv2⟩ := hb2.valid.1 b i q2 v2 e2
      rw [hlive1, Option.some.injEq] at hlive2; subst hlive2
      exact ⟨frac_compat_of_bounds hd hsum (hb1.bytesLe _ _ _ e1) (hb2.bytesLe _ _ _ e2), hv1.symm.trans hv2⟩
    · intro b bm1 bm2 e1 e2
      obtain ⟨blk1, hlive1, hbm1⟩ := hb1.metaLive b bm1 e1
      obtain ⟨blk2, hlive2, hbm2⟩ := hb2.metaLive b bm2 e2
      rw [hlive1, Option.some.injEq] at hlive2; subst hlive2
      exact hbm1.symm.trans hbm2
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · exact (Heaplet.ValidIn.op_iff hc).mpr ⟨hb1.valid, hb2.valid⟩
  · intro p q v he
    simp only [Heaplet.op] at he
    cases e1 : h1.bytes p with
    | none =>
      rw [e1] at he
      cases e2 : h2.bytes p with
      | none => rw [e2] at he; cases he
      | some p2 =>
        rw [e2] at he; injection he with hqv; subst hqv
        exact Nat.le_trans (hb2.bytesLe _ _ _ e2) (Nat.mul_le_mul_right _ (Nat.le_add_left n2 n1))
    | some p1 =>
      rw [e1] at he
      cases e2 : h2.bytes p with
      | none =>
        rw [e2] at he; injection he with hqv; subst hqv
        exact Nat.le_trans (hb1.bytesLe _ _ _ e1) (Nat.mul_le_mul_right _ (Nat.le_add_right n1 n2))
      | some p2 =>
        rcases p1 with ⟨q1, v1⟩; rcases p2 with ⟨q2, v2⟩
        rw [e2] at he; injection he with hqv; obtain ⟨rfl, _⟩ := Prod.mk.inj hqv
        have hcmp := (hc.1 p q1 v1 q2 v2 e1 e2).1
        exact frac_add_le_bound hcmp (hb1.bytesLe _ _ _ e1) (hb2.bytesLe _ _ _ e2)
  · intro b bm he
    simp only [Heaplet.op] at he
    cases e1 : h1.blockMeta b with
    | none => rw [e1] at he; exact hb2.metaLive b bm he
    | some bm1 => rw [e1] at he; cases he; exact hb1.metaLive b bm e1
  · intro b
    simp [Heaplet.op, hb1.noDealloc b, hb2.noDealloc b]

theorem liveBounded_to_frameHalf {m : Mem} {P : PProp} {h : Heaplet} {n d : Nat}
    {allowed : BlockSet} (hd : 0 < d) (hle : 2 * n ≤ d)
    (hP : P h) (hb : LiveBounded m h n d) :
    PCMSt m P (frameHalfPCM m allowed) := by
  have hc : Heaplet.Compat h (frameHalfPCM m allowed) := by
    refine ⟨?_, ?_, fun b => Or.inl (hb.noDealloc b)⟩
    · intro ⟨b, i⟩ q1 v1 q2 v2 e1 e2
      obtain ⟨blk1, hlive1, _, hv1⟩ := hb.valid.1 b i q1 v1 e1
      obtain ⟨blk2, hlive2, _, hv2⟩ := (validIn_frameHalfPCM m allowed).1 b i q2 v2 e2
      rw [hlive1, Option.some.injEq] at hlive2; subst hlive2
      have hq2 : q2 = Frac.half := by
        simp only [frameHalfPCM] at e2
        cases hf : C99.Logic.frameOutside m allowed b with
        | none => simp [hf] at e2
        | some blkF =>
          simp only [hf] at e2
          by_cases hi : i < blkF.size
          · simp only [hi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e2; exact e2.1.symm
          · simp [hi] at e2
      subst hq2
      have hcomp : Frac.Compat q1 Frac.half := by
        unfold Frac.Compat Frac.half; dsimp only
        have h1 := hb.bytesLe (b, i) q1 v1 e1
        have hmul : (q1.num * 2 + 1 * q1.den) * d ≤ (q1.den * 2) * d := by
          have hA : (q1.num * 2) * d ≤ q1.den * d := by
            calc (q1.num * 2) * d = 2 * (q1.num * d) := by ac_rfl
              _ ≤ 2 * (n * q1.den) := Nat.mul_le_mul_left 2 h1
              _ = (2 * n) * q1.den := by ac_rfl
              _ ≤ d * q1.den := Nat.mul_le_mul_right _ hle
              _ = q1.den * d := Nat.mul_comm _ _
          have hB : (1 * q1.den) * d = q1.den * d := by simp
          have hC : (q1.den * 2) * d = q1.den * d + q1.den * d := by
            calc (q1.den * 2) * d = (q1.den + q1.den) * d := by rw [Nat.mul_two]
              _ = q1.den * d + q1.den * d := Nat.add_mul _ _ _
          rw [Nat.add_mul, hB, hC]
          exact Nat.add_le_add_right hA _
        exact Nat.le_of_mul_le_mul_right hmul hd
      exact ⟨hcomp, hv1.symm.trans hv2⟩
    · intro b bm1 bm2 e1 e2
      obtain ⟨blk1, hlive1, hbm1⟩ := hb.metaLive b bm1 e1
      have hbm2 := ((validIn_frameHalfPCM m allowed).2.1 b bm2 e2).2 blk1 hlive1
      exact hbm1.symm.trans hbm2
  exact ⟨h, hP, hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hb.valid, validIn_frameHalfPCM m allowed⟩⟩

theorem liveBounded_sep {m : Mem} {P Q : PProp} {n1 n2 d : Nat}
    (hd : 0 < d) (hsum : n1 + n2 ≤ d)
    (h1 : ∃ h, P h ∧ LiveBounded m h n1 d)
    (h2 : ∃ h, Q h ∧ LiveBounded m h n2 d) :
    ∃ h, (P ∗ Q) h ∧ LiveBounded m h (n1 + n2) d := by
  obtain ⟨h1, hp1, hb1⟩ := h1
  obtain ⟨h2, hp2, hb2⟩ := h2
  obtain ⟨hc, hb⟩ := liveBounded_op hd hsum hb1 hb2
  exact ⟨Heaplet.op h1 h2, ⟨h1, h2, hc, rfl, hp1, hp2⟩, hb⟩

theorem blockInfo_liveBounded {m : Mem} {b : BlockId} {blk : Block} {d : Nat}
    (hb : m.blocks b = some blk) :
    ∃ h, BlockInfo b (BlockMeta.ofBlock blk) h ∧ LiveBounded m h 0 d := by
  refine ⟨Heaplet.metaOnly b (BlockMeta.ofBlock blk), rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨(fun _ _ _ _ e => by cases e), ?_, (fun _ _ _ e => by cases e)⟩
    intro x bm e
    by_cases hx : x = b
    · subst hx; simp only [Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e; subst e
      exact ⟨lt_nextBlock_of_some hb, fun blk' hb' => by rw [hb, Option.some.injEq] at hb'; subst hb'; rfl⟩
    · simp only [Heaplet.metaOnly, hx, ↓reduceIte] at e; cases e
  · intro _ _ _ e; cases e
  · intro x bm e
    by_cases hx : x = b
    · subst hx; simp only [Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e; subst e; exact ⟨blk, hb, rfl⟩
    · simp only [Heaplet.metaOnly, hx, ↓reduceIte] at e; cases e
  · intro _; rfl

/-! ## 4. Concrete-Memory → PCM Builders (`PointsTo`, `PointsToAny`, `PointsToRW`, `OptHeapBlock`) -/

private theorem decodeInt_go_inv : ∀ (bs : List MemByte) (acc n r : Nat),
    acc < 2 ^ (8 * n) →
    Mem.decodeInt.go acc (8 * n) bs = some r →
    r < 2 ^ (8 * (n + bs.length)) ∧
    (∀ j, j < 8 * n → r.testBit j = acc.testBit j) ∧
    (∀ k (hk : k < bs.length), bs[k] = .byte (UInt8.ofNat ((r >>> (8 * (n + k))) % 256)))
  | [], acc, n, r, hacc, hgo => by
    simp only [Mem.decodeInt.go, Option.some.injEq] at hgo
    subst hgo
    exact ⟨by simpa using hacc, fun _ _ => rfl, fun _ hk => by cases hk⟩
  | .byte b :: rest, acc, n, r, hacc, hgo => by
    simp only [Mem.decodeInt.go] at hgo
    have hshift : 8 * n + 8 = 8 * (n + 1) := by omega
    rw [hshift] at hgo
    have hb256 : b.toNat < 2 ^ 8 := b.toBitVec.isLt
    have hacc' : acc ||| (b.toNat <<< (8 * n)) < 2 ^ (8 * (n + 1)) := by
      have h1 : b.toNat <<< (8 * n) < 2 ^ (8 * (n + 1)) := by
        rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (8 * n)) (2 ^ 8)]
        exact Nat.mul_lt_mul_of_pos_right hb256 (Nat.two_pow_pos (8 * n))
      have h2 : acc < 2 ^ (8 * (n + 1)) :=
        Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.or_lt_two_pow h2 h1
    obtain ⟨hrlt, hbits, hrest⟩ := decodeInt_go_inv rest (acc ||| (b.toNat <<< (8 * n))) (n + 1) r hacc' hgo
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hrlt
    · intro j hj
      rw [hbits j (by omega), Nat.testBit_or, Nat.testBit_shiftLeft]
      have : ¬ 8 * n ≤ j := by omega
      simp [this]
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have hnat : b.toNat = (r >>> (8 * n)) % 256 := by
          apply Nat.eq_of_testBit_eq; intro i
          have h256 : (256 : Nat) = 2 ^ 8 := by decide
          rw [h256, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          by_cases hi : i < 8
          · simp only [hi, decide_true, Bool.true_and]
            rw [hbits (8 * n + i) (by omega), Nat.testBit_or, Nat.testBit_shiftLeft]
            have hacc0 : acc.testBit (8 * n + i) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega)))
            have hle : 8 * n ≤ 8 * n + i := by omega
            have hsub : 8 * n + i - 8 * n = i := by omega
            simp [hacc0, hle, hsub]
          · simp only [hi, decide_false, Bool.false_and]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb256 (Nat.pow_le_pow_right (by decide) (by omega)))
        congr 1
        exact (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          change ((r >>> (8 * n)) % 256) % 256 = b.toNat
          rw [← hnat]; exact Nat.mod_eq_of_lt hb256))).symm
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have heq : n + (k' + 1) = n + 1 + k' := by omega
        rw [heq]
        exact hrest k' (by simpa [List.length_cons] using hk)
  | .undef :: _, _, _, _, _, hgo => by simp [Mem.decodeInt.go] at hgo
  | .ptrFrag _ _ _ :: _, _, _, _, _, hgo => by simp [Mem.decodeInt.go] at hgo
  | .fnFrag _ _ :: _, _, _, _, _, hgo => by simp [Mem.decodeInt.go] at hgo

private theorem encodeInt_decodeInt {k : IntKind} {bs : List MemByte} {bv : BitVec k.bits}
    (hdec : Mem.decodeInt k bs = some bv) : Mem.encodeInt k bv = bs := by
  unfold Mem.decodeInt at hdec
  cases hlen : (bs.length == k.bytes) with
  | false => simp [hlen, guard, Alternative.failure] at hdec
  | true =>
    have hblen : bs.length = k.bytes := beq_iff_eq.mp hlen
    simp only [hlen, guard_true, bind, Option.bind] at hdec
    cases hgo : Mem.decodeInt.go 0 0 bs with
    | none => simp [hgo] at hdec
    | some r =>
      simp only [hgo, pure, Pure.pure, Option.some.injEq] at hdec
      subst hdec
      obtain ⟨hrlt, _, hbytes⟩ := decodeInt_go_inv bs 0 0 r (by decide) hgo
      have hkbits : 8 * k.bytes = k.bits := by cases k <;> decide
      have hrlt' : r < 2 ^ k.bits := by rw [← hkbits, ← hblen]; simpa using hrlt
      have hbvNat : (BitVec.ofNat k.bits r).toNat = r := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrlt']
      apply List.ext_getElem
      · simp [Mem.encodeInt, hblen]
      · intro i h1 h2
        simp only [Mem.encodeInt, List.getElem_map, List.getElem_range, hbvNat]
        have := hbytes i h2
        simpa using this.symm

private theorem encodePtr_decodePtr_null {bs : List MemByte}
    (hdec : Mem.decodePtr bs = some .null) : Mem.encodeNull = bs := by
  unfold Mem.decodePtr at hdec
  cases hlen : (bs.length == 8) with
  | false => simp [hlen, guard, Alternative.failure] at hdec
  | true =>
    have hblen : bs.length = 8 := beq_iff_eq.mp hlen
    simp only [hlen, guard_true, bind, Option.bind] at hdec
    cases hall : bs.all (· == MemByte.byte 0) with
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hdec
      split at hdec <;> simp [guard, Alternative.failure, pure, Pure.pure] at hdec
      · split at hdec <;> simp at hdec
      · split at hdec <;> simp at hdec
    | true =>
      have hall' : ∀ x ∈ bs, x = MemByte.byte 0 := fun x hx =>
        beq_iff_eq.mp (List.all_eq_true.mp hall x hx)
      apply List.ext_getElem
      · simp [Mem.encodeNull, hblen]
      · intro i h1 h2
        simp only [Mem.encodeNull, List.getElem_replicate]
        exact (hall' bs[i] (List.getElem_mem h2)).symm

private theorem encodePtr_decodePtr_ptr {bs : List MemByte} {b : BlockId} {o : Int64}
    (hdec : Mem.decodePtr bs = some (.ptr b o)) : Mem.encodePtr b o = bs := by
  unfold Mem.decodePtr at hdec
  cases hlen : (bs.length == 8) with
  | false => simp [hlen, guard, Alternative.failure] at hdec
  | true =>
    simp only [hlen, guard_true, bind, Option.bind] at hdec
    cases hall : bs.all (· == MemByte.byte 0) with
    | true => simp [hall, pure, Pure.pure] at hdec
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hdec
      split at hdec
      · rename_i b0 o0 _ b1 o1 _ b2 o2 _ b3 o3 _ b4 o4 _ b5 o5 _ b6 o6 _ b7 o7 _
        cases hg : (b0 == b1 && b0 == b2 && b0 == b3 && b0 == b4 && b0 == b5 && b0 == b6 && b0 == b7 &&
                    o0 == o1 && o0 == o2 && o0 == o3 && o0 == o4 && o0 == o5 && o0 == o6 && o0 == o7) with
        | false => simp [hg, guard, Alternative.failure] at hdec
        | true =>
          simp only [hg, guard_true, pure, Pure.pure, Option.some.injEq, Mem.DecodedPtr.ptr.injEq] at hdec
          obtain ⟨rfl, rfl⟩ := hdec
          simp only [Bool.and_eq_true, beq_iff_eq] at hg
          rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          rfl
      · rename_i s0 _ s1 _ s2 _ s3 _ s4 _ s5 _ s6 _ s7 _
        cases hg : (s0 == s1 && s0 == s2 && s0 == s3 && s0 == s4 && s0 == s5 && s0 == s6 && s0 == s7) <;>
          simp [hg, guard, Alternative.failure, pure, Pure.pure] at hdec
      · simp at hdec

private theorem encodePtr_decodePtr_fnPtr {bs : List MemByte} {sym : SymId}
    (hdec : Mem.decodePtr bs = some (.fnPtr sym)) : Mem.encodeFnPtr sym = bs := by
  unfold Mem.decodePtr at hdec
  cases hlen : (bs.length == 8) with
  | false => simp [hlen, guard, Alternative.failure] at hdec
  | true =>
    simp only [hlen, guard_true, bind, Option.bind] at hdec
    cases hall : bs.all (· == MemByte.byte 0) with
    | true => simp [hall, pure, Pure.pure] at hdec
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hdec
      split at hdec
      · rename_i b0 o0 _ b1 o1 _ b2 o2 _ b3 o3 _ b4 o4 _ b5 o5 _ b6 o6 _ b7 o7 _
        cases hg : (b0 == b1 && b0 == b2 && b0 == b3 && b0 == b4 && b0 == b5 && b0 == b6 && b0 == b7 &&
                    o0 == o1 && o0 == o2 && o0 == o3 && o0 == o4 && o0 == o5 && o0 == o6 && o0 == o7) <;>
          simp [hg, guard, Alternative.failure, pure, Pure.pure] at hdec
      · rename_i s0 _ s1 _ s2 _ s3 _ s4 _ s5 _ s6 _ s7 _
        cases hg : (s0 == s1 && s0 == s2 && s0 == s3 && s0 == s4 && s0 == s5 && s0 == s6 && s0 == s7) with
        | false => simp [hg, guard, Alternative.failure] at hdec
        | true =>
          simp only [hg, guard_true, pure, Pure.pure, Option.some.injEq, Mem.DecodedPtr.fnPtr.injEq] at hdec
          subst hdec
          simp only [Bool.and_eq_true, beq_iff_eq] at hg
          rcases hg with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          rfl
      · simp at hdec

/-- Invert `Sem.readVal` on any value type (`int`, `enumTy`, `ptr`, `fnPtr`) into `encodeTyped?`. -/
theorem encodeTyped?_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val}
    (hval : isValueTy ty = true)
    (hrd : Sem.readVal tags m b off ty = some v) :
    ∃ blk bs, m.blocks b = some blk ∧
      m.readBytes b off (sizeofTy tags ty) = some bs ∧
      Mem.isAligned blk off (alignofTy tags ty) = true ∧
      encodeTyped? ty v = some bs := by
  unfold Sem.readVal at hrd
  unfold isValueTy at hval
  cases hu : ty.unqual with
  | «int» k =>
    rw [hu] at hrd
    have hsz : sizeofTy tags ty = k.bytes := by rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    have hal : alignofTy tags ty = k.align := by rw [← alignofTy_unqual, hu]; simp [alignofTy, alignofAux]
    cases hblk : m.blocks b with
    | none => simp [hblk, CTy.intKind?, CTy.unqual, bind, Option.bind] at hrd
    | some blk =>
      simp only [hblk, CTy.intKind?, CTy.unqual, bind, Option.bind] at hrd
      cases ha : Mem.isAligned blk off k.align with
      | false => simp [ha, guard, Alternative.failure] at hrd
      | true =>
        simp only [ha, guard_true] at hrd
        cases hrb : m.readBytes b off k.bytes with
        | none => simp [hrb] at hrd
        | some bs =>
          simp only [hrb] at hrd
          cases hdec : Mem.decodeInt k bs with
          | none => simp [hdec] at hrd
          | some bv =>
            simp only [hdec, pure, Pure.pure, Option.some.injEq] at hrd; subst hrd
            refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
            rw [← encodeTyped?_unqual, hu, encodeTyped?_int, encodeInt_decodeInt hdec]
  | enumTy nm isU =>
    rw [hu] at hrd
    let k := if isU then IntKind.u32 else IntKind.i32
    have hsz : sizeofTy tags ty = k.bytes := by
      rw [← sizeofTy_unqual, hu]; cases isU <;> simp [k, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
    have hal : alignofTy tags ty = k.align := by
      rw [← alignofTy_unqual, hu]; cases isU <;> simp [k, alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]
    cases hblk : m.blocks b with
    | none => simp [hblk, CTy.intKind?, CTy.unqual, bind, Option.bind] at hrd
    | some blk =>
      simp only [hblk, CTy.intKind?, CTy.unqual, bind, Option.bind] at hrd
      cases ha : Mem.isAligned blk off k.align with
      | false => simp [k, ha, guard, Alternative.failure] at hrd
      | true =>
        simp only [k] at ha; simp only [ha, guard_true] at hrd
        cases hrb : m.readBytes b off k.bytes with
        | none => simp [k] at hrb; simp [hrb] at hrd
        | some bs =>
          simp only [k] at hrb; simp only [hrb] at hrd
          cases hdec : Mem.decodeInt k bs with
          | none => simp [k] at hdec; simp [hdec] at hrd
          | some bv =>
            have henc := encodeInt_decodeInt hdec
            simp only [k] at hdec; simp only [hdec, pure, Pure.pure, Option.some.injEq] at hrd; subst hrd
            refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
            rw [← encodeTyped?_unqual, hu]
            cases isU <;> simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]
            · exact henc
            · exact henc
  | ptr to =>
    rw [hu] at hrd
    have hsz : sizeofTy tags ty = 8 := by rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    have hal : alignofTy tags ty = 8 := by rw [← alignofTy_unqual, hu]; simp [alignofTy, alignofAux]
    cases hblk : m.blocks b with
    | none => simp [hblk, bind, Option.bind] at hrd
    | some blk =>
      simp only [hblk, bind, Option.bind] at hrd
      cases ha : Mem.isAligned blk off 8 with
      | false => simp [ha, guard, Alternative.failure] at hrd
      | true =>
        simp only [ha, guard_true] at hrd
        cases hrb : m.readBytes b off 8 with
        | none => simp [hrb] at hrd
        | some bs =>
          simp only [hrb] at hrd
          cases hdec : Mem.decodePtr bs with
          | none => simp [hdec] at hrd
          | some dp =>
            simp only [hdec] at hrd
            cases dp with
            | null =>
              simp only [pure, Pure.pure, Option.some.injEq] at hrd; subst hrd
              refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
              rw [← encodeTyped?_unqual, hu]
              simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, encodePtr_decodePtr_null hdec]
            | ptr pb po =>
              simp only [pure, Pure.pure, Option.some.injEq] at hrd; subst hrd
              refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
              rw [← encodeTyped?_unqual, hu]
              simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, encodePtr_decodePtr_ptr hdec]
            | fnPtr _ => simp at hrd
  | fnPtr _ _ _ =>
    rw [hu] at hrd
    have hsz : sizeofTy tags ty = 8 := by rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    have hal : alignofTy tags ty = 8 := by rw [← alignofTy_unqual, hu]; simp [alignofTy, alignofAux]
    cases hblk : m.blocks b with
    | none => simp [hblk, bind, Option.bind] at hrd
    | some blk =>
      simp only [hblk, bind, Option.bind] at hrd
      cases ha : Mem.isAligned blk off 8 with
      | false => simp [ha, guard, Alternative.failure] at hrd
      | true =>
        simp only [ha, guard_true] at hrd
        cases hrb : m.readBytes b off 8 with
        | none => simp [hrb] at hrd
        | some bs =>
          simp only [hrb] at hrd
          cases hdec : Mem.decodePtr bs with
          | none => simp [hdec] at hrd
          | some dp =>
            simp only [hdec] at hrd
            cases dp with
            | null =>
              simp only [pure, Pure.pure, Option.some.injEq] at hrd; subst hrd
              refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
              rw [← encodeTyped?_unqual, hu]
              simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, encodePtr_decodePtr_null hdec]
            | ptr _ _ => simp at hrd
            | fnPtr sym =>
              simp only [pure, Pure.pure, Option.some.injEq] at hrd; subst hrd
              refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
              rw [← encodeTyped?_unqual, hu]
              simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, encodePtr_decodePtr_fnPtr hdec]
  | _ => simp [hu] at hval

/-- Build an aliasing-safe `q16` `PointsTo` heaplet (`LiveBounded m h 1 16`) directly from
`Sem.readVal tags m b (Int64.ofInt o) ty = some v`. Up to 8 such cells compose with
`frameHalfPCM` with zero disjointness assumptions! -/
theorem pointsTo_liveBounded {tags : TypeEnv} {m : Mem} {b o : Nat} {ty : CTy} {v : Val}
    (hval : isValueTy ty = true)
    (hlim : o < ptrDiffLimit)
    (hrd : Sem.readVal tags m b (Int64.ofInt (o : Int)) ty = some v) :
    ∃ h, PointsTo tags b o q16 ty v h ∧ LiveBounded m h 1 16 := by
  obtain ⟨blk, bs, hb, hrb, hal, henc⟩ := encodeTyped?_of_readVal hval hrd
  have ho_toInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt hlim
  have hlen : bs.length = sizeofTy tags ty := (encodeTyped?_length tags henc).1
  unfold Mem.readBytes at hrb
  rw [hb] at hrb
  simp only [bind, Option.bind] at hrb
  cases hin : Mem.inBounds blk (Int64.ofInt (o : Int)) (sizeofTy tags ty) with
  | false => simp [hin, guard, Alternative.failure] at hrb
  | true =>
    simp only [hin, guard_true, pure, Pure.pure, Option.some.injEq] at hrb
    have ⟨_, hhi⟩ := inBounds_iff.mp hin
    rw [ho_toInt, Int.toNat_natCast] at hhi hrb
    have halNat : (blk.baseAddr.toNat + o) % alignofTy tags ty = 0 := by
      unfold Mem.isAligned at hal
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
      rw [ho_toInt, Int.toNat_natCast] at hal
      exact hal.2
    let hM := Heaplet.metaOnly b (BlockMeta.ofBlock blk)
    let hB := Heaplet.bytesSlice b o q16 bs
    have hc : Heaplet.Compat hM hB :=
      ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
    have hPT : PointsTo tags b o q16 ty v (Heaplet.op hM hB) :=
      ⟨BlockMeta.ofBlock blk, bs,
        ⟨Heaplet.empty, Heaplet.op hM hB, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm,
          ⟨⟨henc, halNat, by dsimp [BlockMeta.ofBlock]; omega⟩, rfl⟩,
          ⟨hM, hB, hc, rfl, rfl, rfl⟩⟩⟩
    refine ⟨Heaplet.op hM hB, hPT, ?_, ?_, ?_, ?_⟩
    · refine (Heaplet.ValidIn.op_iff hc).mpr ⟨?_, ?_⟩
      · refine ⟨(fun _ _ _ _ e => by cases e), ?_, (fun _ _ _ e => by cases e)⟩
        intro x bm e
        by_cases hx : x = b
        · subst hx; simp only [hM, Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e; subst e
          exact ⟨lt_nextBlock_of_some hb, fun blk' hb' => by rw [hb, Option.some.injEq] at hb'; subst hb'; rfl⟩
        · simp only [hM, Heaplet.metaOnly, hx, ↓reduceIte] at e; cases e
      · refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
        intro x i q w e
        simp only [hB, Heaplet.bytesSlice] at e
        split at e
        · next hcond =>
          obtain ⟨rfl, hlo, hlt⟩ := hcond
          injection e with hqv; obtain ⟨_, rfl⟩ := Prod.mk.inj hqv
          refine ⟨blk, hb, by omega, ?_⟩
          have hget : bs[i - o]'(by omega) = blk.bytes (o + (i - o)) := by
            have := congrArg (fun l => l[i - o]?) hrb
            simp only [List.getElem?_eq_getElem (by omega : i - o < bs.length),
              List.getElem?_map, List.getElem?_range (by omega : i - o < sizeofTy tags ty),
              Option.map_some, Option.some.injEq] at this
            exact this.symm
          rw [hget, Nat.add_sub_cancel' hlo]
        · cases e
    · intro ⟨x, i⟩ q w e
      simp only [Heaplet.op, hM, Heaplet.metaOnly, hB, Heaplet.bytesSlice] at e
      split at e
      · injection e with hqv; obtain ⟨rfl, _⟩ := Prod.mk.inj hqv; decide
      · cases e
    · intro x bm e
      simp only [Heaplet.op, hM, Heaplet.metaOnly, hB, Heaplet.bytesSlice] at e
      by_cases hx : x = b
      · subst hx; simp only [↓reduceIte, Option.some.injEq] at e; subst e; exact ⟨blk, hb, rfl⟩
      · simp only [hx, ↓reduceIte] at e; cases e
    · intro x; simp [Heaplet.op, hM, Heaplet.metaOnly, hB, Heaplet.bytesSlice]

/-- Build `PointsTo` (with `LiveBounded m h 1 16`) directly from `C99.Spec.readField?` at any
non-negative in-range base offset (`0 ≤ off.toInt ∧ off.toInt.toNat + foff < ptrDiffLimit`). -/
theorem pointsTo_liveBounded_of_readField? {tags : TypeEnv} {m : Mem} {p : Val}
    {st fld : String} {foff : Nat} {fty : CTy} {v : Val}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hval : isValueTy fty = true)
    (hbounds : ∀ b off, p = .ptr b off → 0 ≤ off.toInt ∧ off.toInt.toNat + foff < ptrDiffLimit)
    (hrd : C99.Spec.readField? tags m p st fld = some v) :
    ∃ (b : BlockId) (o : Nat) (h : Heaplet),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ o + foff < ptrDiffLimit ∧
      PointsTo tags b (o + foff) q16 fty v h ∧ LiveBounded m h 1 16 := by
  unfold C99.Spec.readField? at hrd
  cases p with
  | ptr b off =>
    simp only [hfl, bind, Option.bind] at hrd
    obtain ⟨h0, hlim⟩ := hbounds b off rfl
    have hcast := int64_ofInt_toNat_self h0
    have heqOff : Int64.ofInt (off.toInt + ↑foff) = Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int) := by
      congr 1; omega
    rw [heqOff] at hrd
    obtain ⟨h, hPT, hLB⟩ := pointsTo_liveBounded hval hlim hrd
    exact ⟨b, off.toInt.toNat, h, by rw [hcast], hlim, hPT, hLB⟩
  | _ => simp at hrd

/-- Build `PointsTo` (with `LiveBounded m h 1 16`) directly from a concrete field-read witness
(at arbitrary offset `off`, works for both `struct` and `union` tags!). -/
theorem pointsTo_liveBounded_of_fieldWitness {tags : TypeEnv} {m : Mem} {p : Val}
    {tagTy : CTy} {fld : String} {foff : Nat} {fty : CTy}
    (hfl : fieldLayout? tags tagTy fld = some (foff, fty))
    (hval : isValueTy fty = true)
    (hwit : ∃ b off blk foff' fty' v, p = .ptr b off ∧ m.blocks b = some blk ∧
      0 ≤ off.toInt ∧ off.toInt.toNat + foff' < ptrDiffLimit ∧
      fieldLayout? tags tagTy fld = some (foff', fty') ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + foff')) fty' = some v) :
    ∃ (b : BlockId) (o : Nat) (v : Val) (h : Heaplet),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ o + foff < ptrDiffLimit ∧
      Sem.readVal tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v ∧
      PointsTo tags b (o + foff) q16 fty v h ∧ LiveBounded m h 1 16 := by
  obtain ⟨b, off, blk, foff', fty', v, rfl, _, h0, hlim, hfl', hrd⟩ := hwit
  rw [hfl, Option.some.injEq, Prod.mk.injEq] at hfl'
  obtain ⟨rfl, rfl⟩ := hfl'
  have hcast := int64_ofInt_toNat_self h0
  have heqOff : Int64.ofInt (off.toInt + ↑foff) = Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int) := by
    congr 1; omega
  rw [heqOff] at hrd
  obtain ⟨h, hPT, hLB⟩ := pointsTo_liveBounded hval hlim hrd
  exact ⟨b, off.toInt.toNat, v, h, by rw [hcast], hlim, hrd, hPT, hLB⟩

/-- Build `PointsTo` (with `LiveBounded m h 1 16`) directly from a scalar-pointer read witness. -/
theorem pointsTo_liveBounded_of_scalarWitness {tags : TypeEnv} {m : Mem} {p : Val} {ty : CTy}
    (hval : isValueTy ty = true)
    (hwit : ∃ b off blk v, p = .ptr b off ∧ m.blocks b = some blk ∧
      0 ≤ off.toInt ∧ off.toInt.toNat < ptrDiffLimit ∧ Sem.readVal tags m b off ty = some v) :
    ∃ (b : BlockId) (o : Nat) (v : Val) (h : Heaplet),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ o < ptrDiffLimit ∧
      Sem.readVal tags m b (Int64.ofInt (o : Int)) ty = some v ∧
      PointsTo tags b o q16 ty v h ∧ LiveBounded m h 1 16 := by
  obtain ⟨b, off, _, v, rfl, _, h0, hlim, hrd⟩ := hwit
  have hcast := int64_ofInt_toNat_self h0
  rw [← hcast] at hrd
  obtain ⟨h, hPT, hLB⟩ := pointsTo_liveBounded hval hlim hrd
  exact ⟨b, off.toInt.toNat, v, h, by rw [hcast], hlim, hrd, hPT, hLB⟩

/-! ### Writable `Uninit`, `PointsToAny`, `PointsToRW`, `OptHeapBlock` Builders -/

theorem of_frameHalf_uninit {m : Mem} {allowed : BlockSet} {b : BlockId} {blk : Block}
    {o len : Nat} (hall : allowed b) (hb : m.blocks b = some blk) (hhi : o + len ≤ blk.size) :
    PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b o len) (frameHalfPCM m allowed) := by
  let bs : List MemByte := (List.range len).map fun i => blk.bytes (o + i)
  have hlen : bs.length = len := by simp [bs]
  refine add_blockInfo_frameHalf hb ?_
  let h := Heaplet.bytesSlice b o Frac.full bs
  have hc : Heaplet.Compat h (frameHalfPCM m allowed) := by
    refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [h, Heaplet.bytesSlice] at e1
    split at e1
    · next hcond => obtain ⟨rfl, _, _⟩ := hcond; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
    · cases e1
  have hv : Heaplet.ValidIn m h := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q w e
    simp only [h, Heaplet.bytesSlice, hlen] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo, hlt⟩ := hcond
      injection e with hqv; obtain ⟨_, rfl⟩ := Prod.mk.inj hqv
      refine ⟨blk, hb, by omega, ?_⟩
      simp [bs, Nat.add_sub_cancel' hlo]
    · cases e
  refine ⟨h, ⟨bs, ⟨Heaplet.empty, h, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨hlen, rfl⟩, rfl⟩⟩,
    hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩

/-- Build `PointsToAny` from `C99.Spec.TypedCell tags m p ty`. -/
theorem of_frameHalf_pointsToAny_typedCell {tags : TypeEnv} {m : Mem} {p : Val} {ty : CTy}
    {allowed : BlockSet}
    (htc : C99.Spec.TypedCell tags m p ty)
    (hall : ∀ b off, p = .ptr b off → allowed b) :
    ∃ (b : BlockId) (o : Nat) (blk : Block),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
      o < ptrDiffLimit ∧ o + sizeofTy tags ty ≤ blk.size ∧
      PCMSt m (PointsToAny tags b o ty) (frameHalfPCM m allowed) := by
  obtain ⟨b, off, blk, rfl, hb, hrw, hin, hal⟩ := htc
  have ⟨h0, hhi⟩ := inBounds_iff.mp hin
  have hlim : off.toInt.toNat < ptrDiffLimit := by have := blk.sizeLt; omega
  have hcast := int64_ofInt_toNat_self h0
  have hU := of_frameHalf_uninit (hall b off rfl) hb hhi
  have halNat : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 := by
    unfold Mem.isAligned at hal
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
    exact hal.2
  have hEnt : BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b off.toInt.toNat (sizeofTy tags ty) ⊢
      PointsToAny tags b off.toInt.toNat ty :=
    pexists_intro (BlockMeta.ofBlock blk)
      (psep_pure_intro_left ⟨hrw, halNat, hhi⟩ (Entails.refl _))
  exact ⟨b, off.toInt.toNat, blk, by rw [hcast], hb, hlim, hhi, hU.conseq hEnt⟩

/-- Build `PointsToAny` for a struct field at offset `foff` when `p` is a writable cell
whose field at `p + foff` is in-bounds and aligned. -/
theorem of_frameHalf_pointsToAny_field {tags : TypeEnv} {m : Mem} {p : Val}
    {foff : Nat} {fty : CTy} {allowed : BlockSet}
    (hfield : ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ blk.perm = .rw ∧
      0 ≤ off.toInt ∧ off.toInt.toNat + foff + sizeofTy tags fty ≤ blk.size ∧
      Mem.isAligned blk (Int64.ofInt (off.toInt + foff)) (alignofTy tags fty) = true)
    (hall : ∀ b off, p = .ptr b off → allowed b) :
    ∃ (b : BlockId) (o : Nat) (blk : Block),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
      o + foff < ptrDiffLimit ∧
      PCMSt m (PointsToAny tags b (o + foff) fty) (frameHalfPCM m allowed) := by
  obtain ⟨b, off, blk, rfl, hb, hrw, h0, hhi, hal⟩ := hfield
  have hlim : off.toInt.toNat + foff < ptrDiffLimit := by have := blk.sizeLt; omega
  have hcast := int64_ofInt_toNat_self h0
  have hU := of_frameHalf_uninit (hall b off rfl) hb hhi
  have halNat : (blk.baseAddr.toNat + (off.toInt.toNat + foff)) % alignofTy tags fty = 0 := by
    unfold Mem.isAligned at hal
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
    have htoInt : (Int64.ofInt (off.toInt + ↑foff)).toInt = ((off.toInt.toNat + foff : Nat) : Int) := by
      have : off.toInt + ↑foff = ((off.toInt.toNat + foff : Nat) : Int) := by omega
      rw [this]; exact int64_ofNat_toInt hlim
    rw [htoInt, Int.toNat_natCast] at hal
    exact hal.2
  have hEnt : BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b (off.toInt.toNat + foff) (sizeofTy tags fty) ⊢
      PointsToAny tags b (off.toInt.toNat + foff) fty :=
    pexists_intro (BlockMeta.ofBlock blk)
      (psep_pure_intro_left ⟨hrw, halNat, hhi⟩ (Entails.refl _))
  exact ⟨b, off.toInt.toNat, blk, by rw [hcast], hb, hlim, hU.conseq hEnt⟩

/-- Build `PCMOrNullHeap` from concrete `OptHeapBlock m p` (for `free` wrappers). -/
theorem of_frameHalf_optHeapBlock {m : Mem} {p : Val} {allowed : BlockSet}
    (hh : OptHeapBlock m p)
    (hall : ∀ b, p = .ptr b 0 → allowed b) :
    ∃ (b : BlockId) (sz : Nat),
      PCMSt m (PCMOrNullHeap p b sz) (frameHalfPCM m allowed) := by
  rcases hh with rfl | ⟨b, blk, rfl, hb, hkind⟩
  · exact ⟨0, 0, ((of_frameHalf_emp m allowed).intro_pure_only rfl).conseq por_inl⟩
  · have hAll := hall b rfl
    let bs : List MemByte := (List.range blk.size).map blk.bytes
    have hlen : bs.length = blk.size := by simp [bs]
    let hD := Heaplet.deallocOnly b blk.size .heap
    let hB := Heaplet.bytesSlice b 0 Frac.full bs
    have hcDB : Heaplet.Compat hD hB :=
      ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ e _ => by cases e), fun _ => Or.inr rfl⟩
    have hcF : Heaplet.Compat (Heaplet.op hD hB) (frameHalfPCM m allowed) := by
      refine ⟨?_, (fun _ _ _ e _ => by simp [Heaplet.op, hD, Heaplet.deallocOnly, hB, Heaplet.bytesSlice] at e), ?_⟩
      · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
        simp only [Heaplet.op, hD, Heaplet.deallocOnly, hB, Heaplet.bytesSlice] at e1
        split at e1
        · next hcond => obtain ⟨rfl, _, _⟩ := hcond; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hAll] at e2
        · cases e1
      · intro x
        by_cases hxb : x = b
        · subst hxb; exact Or.inr (by simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hAll])
        · exact Or.inl (by simp [Heaplet.op, hD, Heaplet.deallocOnly, hB, Heaplet.bytesSlice, hxb])
    have hvD : Heaplet.ValidIn m hD := by
      refine ⟨(fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e), ?_⟩
      intro x sz' kd e
      by_cases hxb : x = b
      · subst hxb; simp only [hD, Heaplet.deallocOnly, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e; exact ⟨blk, hb, rfl, hkind⟩
      · simp only [hD, Heaplet.deallocOnly, hxb, ↓reduceIte] at e; cases e
    have hvB : Heaplet.ValidIn m hB := by
      refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
      intro x i q w e
      simp only [hB, Heaplet.bytesSlice, hlen] at e
      split at e
      · next hcond =>
        obtain ⟨rfl, _, hlt⟩ := hcond
        injection e with hqv; obtain ⟨_, rfl⟩ := Prod.mk.inj hqv
        exact ⟨blk, hb, by omega, by simp [bs]⟩
      · cases e
    have hHeap : PCMSt m (PCMHeapBlock b blk.size) (frameHalfPCM m allowed) := by
      refine ⟨Heaplet.op hD hB, ⟨hD, hB, hcDB, rfl, rfl,
        ⟨bs, Heaplet.empty, hB, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨hlen, rfl⟩, rfl⟩⟩,
        hcF, (Heaplet.ValidIn.op_iff hcF).mpr ⟨(Heaplet.ValidIn.op_iff hcDB).mpr ⟨hvD, hvB⟩, validIn_frameHalfPCM m allowed⟩⟩
    exact ⟨b, blk.size, (hHeap.intro_pure_left rfl).conseq por_inr⟩

/-- Preserve `Writable m (.ptr b 0) n` (e.g. `ErrnoWritable`) across any `modifies nothing` call. -/
theorem writable_preserved_of_frame_empty {m m' : Mem} {b : BlockId} {n : Nat}
    (hfr : C99.Spec.FramePreserved m m' (writes []))
    (hw : C99.Spec.Writable m (.ptr b 0) n) :
    C99.Spec.Writable m' (.ptr b 0) n := by
  obtain ⟨b', off', blk, hptr, hb, hrw, hin⟩ := hw
  injection hptr with hbEq hoEq; subst hbEq hoEq
  have hsame : m'.blocks b = m.blocks b := hfr.1 b (by simp [hb]) (by simp [writes])
  exact ⟨b, 0, blk, rfl, hsame.trans hb, hrw, hin⟩

/-- Preserve `Writable m (.ptr eb 0) n` across a single-pointer mutator (`writes [p]`) whenever
the post-state retains `PointsToRW` (or `BlockInfo` + live bytes) on `p`'s block!
Works even if `p` aliases `eb` (e.g. `os.errnoBlk`) because writes preserve `BlockMeta`! -/
theorem writable_preserved_of_pointsToRW {tags : TypeEnv} {m m' : Mem} {eb bp : BlockId}
    {op n : Nat} {ty : CTy} {v : Val} {R : PProp} {F : Heaplet} {p : Val}
    (hp : ∃ off, p = .ptr bp off)
    (hfr : C99.Spec.FramePreserved m m' (writes [p]))
    (hpost : PCMSt m' (PointsToRW tags bp op ty v ∗ R) F)
    (hmetaEq : ∀ blk0 blk', m.blocks bp = some blk0 → m'.blocks bp = some blk' →
      BlockMeta.ofBlock blk' = BlockMeta.ofBlock blk0)
    (hw : C99.Spec.Writable m (.ptr eb 0) n) :
    C99.Spec.Writable m' (.ptr eb 0) n := by
  obtain ⟨b', off', eblk, hptr, hb, hrw, hin⟩ := hw
  injection hptr with hbEq hoEq; subst hbEq hoEq
  by_cases heq : eb = bp
  · subst heq
    obtain ⟨bm, hbmSt⟩ := (hpost.conseq (by unfold PointsToRW; exact (psep_exists_left _ _).mp)).elim_exists
    have hptSt : PCMSt m' (PointsTo tags eb op Frac.full ty v ∗ (⌜bm.perm = .rw⌝ ∗ BlockInfo eb bm ∗ R)) F :=
      hbmSt.conseq (by pcm_cancel)
    obtain ⟨blk', hb', _⟩ := PCMSt.pointsTo_live hptSt
    have hbm := hmetaEq eblk blk' hb hb'
    have hsz : blk'.size = eblk.size := congrArg BlockMeta.size hbm
    have hpm : blk'.perm = eblk.perm := congrArg BlockMeta.perm hbm
    refine ⟨eb, 0, blk', rfl, hb', hpm.trans hrw, ?_⟩
    have ⟨h0, hhi⟩ := inBounds_iff.mp hin
    exact inBounds_iff.mpr ⟨h0, by omega⟩
  · have hnot : ¬ writes [p] eb := by
      rintro ⟨q, hq, hqb⟩
      rw [List.mem_singleton] at hq; subst hq
      obtain ⟨off, rfl⟩ := hp
      simp [PtrBlock] at hqb
      exact heq hqb.symm
    have hsame : m'.blocks eb = m.blocks eb := hfr.1 eb (by simp [hb]) hnot
    exact ⟨eb, 0, eblk, rfl, hsame.trans hb, hrw, hin⟩

/-! ## 5. Postcondition & `callState` Bridges -/

theorem cStrVal_to_cString {m : Mem} {rv : Val} {q : Frac} {bs : List UInt8} {F : Heaplet}
    (hs : PCMSt m (CStrVal rv q bs) F) : C99.Spec.CString m rv := by
  obtain ⟨b, hs1⟩ := hs.elim_exists
  obtain ⟨o, hs2⟩ := hs1.elim_exists
  obtain ⟨rfl, hs3⟩ := hs2.elim_pure_left
  obtain ⟨⟨hnz, hlim⟩, hs4⟩ := hs3.elim_pure_left
  obtain ⟨bm, hs5⟩ := hs4.elim_exists
  obtain ⟨_, hs6⟩ := hs5.elim_pure_left
  have hraw : PCMSt m (PointsToRaw b o q (bs.map .byte ++ [.byte 0])) F := hs6.drop_left
  have h0 : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
  have htoNat : (Int64.ofInt (o : Int)).toInt.toNat = o := by
    rw [int64_ofNat_toInt (by omega)]; exact Int.toNat_natCast o
  have hcs : PCMSt m (CStrSlice (.ptr b (Int64.ofInt (o : Int))) q bs ∗ pemp) F := by
    refine hraw.conseq ?_
    intro h hr
    refine ⟨h, Heaplet.empty, Heaplet.compat_empty_right _, (Heaplet.op_empty_right _).symm, ?_, rfl⟩
    exact ⟨b, Int64.ofInt (o : Int), rfl, h0, hnz, by rwa [htoNat]⟩
  exact CStrSlice_to_CString hcs

theorem cStrVal_valHasCTy {m : Mem} {rv : Val} {q : Frac} {bs : List UInt8} {F : Heaplet}
    {el : CTy} (hs : PCMSt m (CStrVal rv q bs) F) :
    ValHasCTy (.ptr el) rv := by
  obtain ⟨b, hs1⟩ := hs.elim_exists
  obtain ⟨o, hs2⟩ := hs1.elim_exists
  obtain ⟨rfl, _⟩ := hs2.elim_pure_left
  exact Or.inr ⟨b, Int64.ofInt (o : Int), rfl⟩

theorem cStrVal_opt_to_optCString {m : Mem} {rv : Val} {q : Frac} {F : Heaplet}
    (hs : PCMSt m (por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv q bs)) F) :
    C99.Spec.OptCString m rv := by
  rcases hs.elim_or with hN | hS
  · obtain ⟨rfl, _⟩ := hN.elim_pure_only
    exact Or.inl rfl
  · obtain ⟨bs, hcs⟩ := hS.elim_exists
    exact Or.inr (cStrVal_to_cString hcs)

theorem cStrVal_opt_valHasCTy {m : Mem} {rv : Val} {q : Frac} {F : Heaplet} {el : CTy}
    (hs : PCMSt m (por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv q bs)) F) :
    ValHasCTy (.ptr el) rv := by
  rcases hs.elim_or with hN | hS
  · obtain ⟨rfl, _⟩ := hN.elim_pure_only
    exact Or.inl rfl
  · obtain ⟨bs, hcs⟩ := hS.elim_exists
    exact cStrVal_valHasCTy hcs

theorem valHasCTy_of_retCanon {ty : CTy} {rv : Val}
    (hret : ty.isVoid = true ∨ (scalarKind? ty).isSome = true) (h : RetCanon ty rv) :
    ValHasCTy ty rv := by
  unfold ValHasCTy RetCanon at *
  cases hu : ty.unqual with
  | «int» k =>
    have hnv : ty.isVoid = false := by unfold CTy.isVoid; rw [hu]
    have hsk : scalarKind? ty = some (.int k) := by rw [← scalarKind?_unqual, hu]; rfl
    simp only [hnv, Bool.false_eq_true, ↓reduceIte, hsk] at h
    cases rv with
    | «int» k' bv => simp only [Canon] at h; subst h; exact ⟨bv, rfl⟩
    | _ => simp [Canon] at h
  | enumTy _ isU =>
    have hnv : ty.isVoid = false := by unfold CTy.isVoid; rw [hu]
    have hsk : scalarKind? ty = some (.int (if isU then .u32 else .i32)) := by
      rw [← scalarKind?_unqual, hu]; cases isU <;> rfl
    simp only [hnv, Bool.false_eq_true, ↓reduceIte, hsk] at h
    cases rv with
    | «int» k' bv => simp only [Canon] at h; subst h; exact ⟨bv, rfl⟩
    | _ => simp [Canon] at h
  | ptr _ =>
    have hnv : ty.isVoid = false := by unfold CTy.isVoid; rw [hu]
    have hsk : scalarKind? ty = some .ptr := by rw [← scalarKind?_unqual, hu]; rfl
    simp only [hnv, Bool.false_eq_true, ↓reduceIte, hsk] at h
    cases rv with
    | null => exact Or.inl rfl
    | ptr b o => exact Or.inr ⟨b, o, rfl⟩
    | _ => simp [Canon] at h
  | fnPtr _ _ _ =>
    have hnv : ty.isVoid = false := by unfold CTy.isVoid; rw [hu]
    have hsk : scalarKind? ty = some .fn := by rw [← scalarKind?_unqual, hu]; rfl
    simp only [hnv, Bool.false_eq_true, ↓reduceIte, hsk] at h
    cases rv with
    | null => exact Or.inl rfl
    | fnPtr sym => exact Or.inr ⟨sym, rfl⟩
    | _ => simp [Canon] at h
  | «void» =>
    have hv : ty.isVoid = true := by unfold CTy.isVoid; rw [hu]
    simp only [hv, ↓reduceIte] at h; exact h
  | array _ _ =>
    have hnv : ty.isVoid = false := by unfold CTy.isVoid; rw [hu]
    have hsk : scalarKind? ty = none := by rw [← scalarKind?_unqual, hu]; rfl
    simp [hnv, hsk] at hret
  | vaList =>
    have hnv : ty.isVoid = false := by unfold CTy.isVoid; rw [hu]
    have hsk : scalarKind? ty = none := by rw [← scalarKind?_unqual, hu]; rfl
    simp [hnv, hsk] at hret
  | _ => trivial

theorem castVal_self_of_retBool {m : Mem} {ty : CTy} {rv : Val}
    (hb : ty.unqual = .bool) (hr : PCMRetBool rv) :
    castVal m ty rv = some rv := by
  unfold castVal CTy.isVoid CTy.intKind?
  rw [hb]
  rcases hr with rfl | rfl <;> rfl

theorem coerceArg_of_valHasCTy {m : Mem} {ty : CTy} {v : Val}
    (hval : isValueTy ty = true) (h : ValHasCTy ty v) :
    castVal m ty v = some v := by
  unfold ValHasCTy at h
  unfold castVal CTy.isVoid CTy.intKind?
  unfold isValueTy at hval
  cases hu : ty.unqual with
  | «int» k =>
    rw [hu] at h; rcases h with ⟨bv, rfl⟩
    simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte, ofIntCast, Option.some.injEq]
    congr 1; cases k.signed
    · simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
    · simp only [↓reduceIte]; exact BitVec.ofInt_toInt
  | enumTy _ isU =>
    rw [hu] at h; rcases h with ⟨bv, rfl⟩
    simp only [CTy.unqual, Bool.false_eq_true, ↓reduceIte, ofIntCast, Option.some.injEq]
    congr 1; cases isU
    · simp [IntKind.signed]
    · simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
  | ptr _ =>
    rw [hu] at h; rcases h with rfl | ⟨b, o, rfl⟩ <;> rfl
  | fnPtr _ _ _ =>
    rw [hu] at h; rcases h with rfl | ⟨s, rfl⟩ <;> rfl
  | _ => simp [hu] at hval

theorem castVal_self_of_retCanon {m : Mem} {ty : CTy} {rv : Val}
    (hscal : isValueTy ty = true) (h : RetCanon ty rv) :
    castVal m ty rv = some rv := by
  have hret : ty.isVoid = true ∨ (scalarKind? ty).isSome = true := by
    right; rw [← scalarKind?_unqual]
    unfold isValueTy at hscal
    cases hu : ty.unqual <;> simp [hu] at hscal ⊢
    · rfl
    · rfl
    · rename_i isU; cases isU <;> rfl
    · rfl
  exact coerceArg_of_valHasCTy hscal (valHasCTy_of_retCanon hret h)

theorem coerceCallArgs_of_typed {m : Mem} {tys : List CTy} {args : List Val}
    (hval : tys.all isValueTy = true)
    (hlen : args.length = tys.length)
    (hty : ∀ ty v, (ty, v) ∈ tys.zip args → ValHasCTy ty v) :
    coerceCallArgs m tys false (args.map (·, .void)) = some args := by
  unfold coerceCallArgs
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, hlen, beq_self_eq_true, guard_true,
    bind, Option.bind]
  induction tys generalizing args with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons t ts ih =>
    cases args with
    | nil => cases hlen
    | cons a as =>
      simp only [List.all_cons, Bool.and_eq_true] at hval
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, bind, Option.bind]
      rw [coerceArg_of_valHasCTy hval.1 (hty t a (List.Mem.head _))]
      have hrest := ih hval.2 (by simpa using hlen) (fun ty v hv => hty ty v (List.Mem.tail _ hv))
      rw [hrest]; rfl

theorem stepDet_callState_eq {prog : Prog} {cfg : PointerConfig} {env : Env}
    {m : Mem} {os : OSState} {fnName : String} {retTy : CTy} {paramTys : List CTy}
    {variadic : Bool} {args : List Val}
    (hp : prog.fnProtos fnName = some (retTy, paramTys, variadic)) :
    ∃ s, callState prog env m os fnName args = some s ∧
      stepDet prog cfg s = some (.callFn fnName (.fnPtr retTy paramTys variadic)
        (args.map (·, .void)) [] .returnVal env [] m os (.stop retTy)) := by
  unfold callState
  rw [hp]; simp only [bind, Option.bind]
  cases hrev : args.reverse with
  | nil =>
    have hnil : args = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil; exact ⟨_, rfl, rfl⟩
  | cons last revInit =>
    have hargs : args = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev; simpa using this
    refine ⟨_, rfl, ?_⟩
    unfold stepDet; simp only [hargs, List.map_append, List.map_cons, List.map_nil]

theorem wp_of_callState {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {env : Env} {m : Mem} {os : OSState} {rt : CTy}
    {g : S.ghost} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop rt)))
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hs : PCMSt m (S.pre g args) F)
    (hpreOS : S.preOS g args os)
    (hnv : rt.isVoid = false)
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' →
      ∃ cv, castVal m' rt rv = some cv ∧ Φ cv m' os') :
    WP prog cfg ext n s Φ := by
  refine WP.call g hd hValid hsig hco (hs.conseq (psep_emp_right _).mpr) hpreOS ?_
  intro rv m' os' hsPost hpostOS
  obtain ⟨cv, hcv, hΦ⟩ := hk rv m' os' (hsPost.conseq (psep_emp_right _).mp) hpostOS
  have hfs : m'.freeStack [] = m' := freeStack_nil m'
  refine WP.of_det (s' := .returned cv m' os') ?_ (WP.ret hΦ)
  unfold stepDet; simp [Cont.topRetTy, hnv, hcv, unwindReturn, hfs]

theorem wp_of_callState_void {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {env : Env} {m : Mem} {os : OSState} {rt : CTy}
    {g : S.ghost} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop rt)))
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hs : PCMSt m (S.pre g args) F)
    (hpreOS : S.preOS g args os)
    (hv : rt.isVoid = true)
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' → Φ .void m' os') :
    WP prog cfg ext n s Φ := by
  refine WP.call g hd hValid hsig hco (hs.conseq (psep_emp_right _).mpr) hpreOS ?_
  intro rv m' os' hsPost hpostOS
  have hΦ := hk rv m' os' (hsPost.conseq (psep_emp_right _).mp) hpostOS
  have hfs : m'.freeStack [] = m' := freeStack_nil m'
  refine WP.of_det (s' := .returned .void m' os') ?_ (WP.ret hΦ)
  unfold stepDet; simp [Cont.topRetTy, hv, unwindReturn, hfs]

theorem osStepPreserved_refl (m : Mem) (os : OSState) : C99.Spec.OSStepPreserved m os os :=
  ⟨rfl, id, fun _ h => Or.inl h⟩

/-! ## 6. One-Shot `PCMFnValid → callState` Bridge Theorems -/

/-- Master one-shot bridge for any non-void loop-free function under `restrictExt Libc.ExtStep extSyms`:
discharges `callState`, `Safe`, `TerminatesSafely`, `PCMSt` postcondition, `S.postOS`, and
`FramePreserved m m' allowed` in a single theorem application! -/
theorem bridge_call_nonvoid_bindings {prog : Prog} {cfg : PointerConfig} {extSyms : List String}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {allowed : BlockSet}
    {Post : Val → Mem → OSState → Prop}
    (ok : String → Bool)
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hnv : S.retTy.isVoid = false)
    (hoob : ExtOOBPreserved (restrictExt Libc.ExtStep extSyms))
    (hnew : ExtNewBlocksOk (restrictExt Libc.ExtStep extSyms) allowed)
    (hbodyOk : stmtOk ok fn.body = true)
    (hparamsOk : ∀ p ∈ fn.params, ok p.name = false)
    (hgenvOk : callBindingsOK ok (prog.fnStatics fnName ++ prog.globalEnv))
    (henumOk : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog cfg Libc.ExtStep sym)
    (hValid : ∀ n, PCMFnValid prog cfg (restrictExt Libc.ExtStep extSyms) n fnName S)
    (hpre : PCMSt m (S.pre g args) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hpostCast : ∀ rv m' os', PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      castVal m' S.retTy rv = some rv ∧ Post rv m' os') :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) ∧
        Post rv m' os' ∧
        C99.Spec.FramePreserved m m' allowed := by
  obtain ⟨s, hs, hd⟩ := stepDet_callState_eq (cfg := cfg) (env := env) (m := m) (os := os) (args := args) hproto
  have hwp : ∀ n, WP prog cfg (restrictExt Libc.ExtStep extSyms) n s
      (fun rv m' os' => PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) ∧ Post rv m' os') := by
    intro n
    refine wp_of_callState hd (hValid n) rfl hco hpre hpreOS hnv ?_
    intro rv m' os' hSt' hOS'
    obtain ⟨hcast, hP⟩ := hpostCast rv m' os' hSt' hOS'
    exact ⟨rv, hcast, hSt', hP⟩
  obtain ⟨hsafe, hres⟩ := adequacy_frameHalf_restrict hd hoob hnew hwp
  have hterm : TerminatesSafely prog cfg Libc.ExtStep s :=
    terminatesSafely_of_safe_call_bindings ok hd hfn hbodyOk hparamsOk hgenvOk henumOk hcallees hsafe
  exact ⟨s, hs, hsafe, hterm, hres⟩

/-- The loop-free call rule when every allowed callee is unshadowed. -/
theorem bridge_call_nonvoid {prog : Prog} {cfg : PointerConfig} {extSyms : List String}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {allowed : BlockSet}
    {Post : Val → Mem → OSState → Prop}
    (ok : String → Bool)
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hnv : S.retTy.isVoid = false)
    (hoob : ExtOOBPreserved (restrictExt Libc.ExtStep extSyms))
    (hnew : ExtNewBlocksOk (restrictExt Libc.ExtStep extSyms) allowed)
    (hbodyOk : stmtOk ok fn.body = true)
    (hparamsOk : ∀ p ∈ fn.params, ok p.name = false)
    (hgenvOk : envOk ok (prog.fnStatics fnName ++ prog.globalEnv))
    (henumOk : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog cfg Libc.ExtStep sym)
    (hValid : ∀ n, PCMFnValid prog cfg (restrictExt Libc.ExtStep extSyms) n fnName S)
    (hpre : PCMSt m (S.pre g args) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hpostCast : ∀ rv m' os', PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      castVal m' S.retTy rv = some rv ∧ Post rv m' os') :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) ∧
        Post rv m' os' ∧
        C99.Spec.FramePreserved m m' allowed :=
  bridge_call_nonvoid_bindings ok hfn hproto hco hnv hoob hnew hbodyOk hparamsOk
    (fun sym hs => Or.inl (hgenvOk sym hs)) henumOk hcallees hValid hpre hpreOS hpostCast

/-- Master one-shot bridge for any `void` loop-free function under `restrictExt Libc.ExtStep extSyms`. -/
theorem bridge_call_void_bindings {prog : Prog} {cfg : PointerConfig} {extSyms : List String}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {allowed : BlockSet}
    {Post : Val → Mem → OSState → Prop}
    (ok : String → Bool)
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hv : S.retTy.isVoid = true)
    (hoob : ExtOOBPreserved (restrictExt Libc.ExtStep extSyms))
    (hnew : ExtNewBlocksOk (restrictExt Libc.ExtStep extSyms) allowed)
    (hbodyOk : stmtOk ok fn.body = true)
    (hparamsOk : ∀ p ∈ fn.params, ok p.name = false)
    (hgenvOk : callBindingsOK ok (prog.fnStatics fnName ++ prog.globalEnv))
    (henumOk : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog cfg Libc.ExtStep sym)
    (hValid : ∀ n, PCMFnValid prog cfg (restrictExt Libc.ExtStep extSyms) n fnName S)
    (hpre : PCMSt m (S.pre g args) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hpost : ∀ rv m' os', PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      PCMSt m' (S.post g args .void) (frameHalfPCM m allowed) ∧ Post .void m' os') :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        rv = .void ∧
        PCMSt m' (S.post g args .void) (frameHalfPCM m allowed) ∧
        Post .void m' os' ∧
        C99.Spec.FramePreserved m m' allowed := by
  obtain ⟨s, hs, hd⟩ := stepDet_callState_eq (cfg := cfg) (env := env) (m := m) (os := os) (args := args) hproto
  have hwp : ∀ n, WP prog cfg (restrictExt Libc.ExtStep extSyms) n s
      (fun rv m' os' => PCMSt m' (S.post g args .void) (frameHalfPCM m allowed) ∧ (rv = .void ∧ Post .void m' os')) := by
    intro n
    refine wp_of_callState_void hd (hValid n) rfl hco hpre hpreOS hv ?_
    intro rv m' os' hSt' hOS'
    obtain ⟨hStV, hP⟩ := hpost rv m' os' hSt' hOS'
    exact ⟨hStV, rfl, hP⟩
  obtain ⟨hsafe, hres⟩ := adequacy_frameHalf_restrict hd hoob hnew hwp
  have hterm : TerminatesSafely prog cfg Libc.ExtStep s :=
    terminatesSafely_of_safe_call_bindings ok hd hfn hbodyOk hparamsOk hgenvOk henumOk hcallees hsafe
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨hStV, ⟨hEq, hP⟩, hFr⟩ := hres rv m' os' hstar
    ⟨hEq, hStV, hP, hFr⟩⟩

/-- The loop-free call rule when every allowed callee is unshadowed. -/
theorem bridge_call_void {prog : Prog} {cfg : PointerConfig} {extSyms : List String}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {allowed : BlockSet}
    {Post : Val → Mem → OSState → Prop}
    (ok : String → Bool)
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, S.variadic))
    (hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args)
    (hv : S.retTy.isVoid = true)
    (hoob : ExtOOBPreserved (restrictExt Libc.ExtStep extSyms))
    (hnew : ExtNewBlocksOk (restrictExt Libc.ExtStep extSyms) allowed)
    (hbodyOk : stmtOk ok fn.body = true)
    (hparamsOk : ∀ p ∈ fn.params, ok p.name = false)
    (hgenvOk : envOk ok (prog.fnStatics fnName ++ prog.globalEnv))
    (henumOk : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog cfg Libc.ExtStep sym)
    (hValid : ∀ n, PCMFnValid prog cfg (restrictExt Libc.ExtStep extSyms) n fnName S)
    (hpre : PCMSt m (S.pre g args) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hpost : ∀ rv m' os', PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      PCMSt m' (S.post g args .void) (frameHalfPCM m allowed) ∧ Post .void m' os') :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        rv = .void ∧
        PCMSt m' (S.post g args .void) (frameHalfPCM m allowed) ∧
        Post .void m' os' ∧
        C99.Spec.FramePreserved m m' allowed :=
  bridge_call_void_bindings ok hfn hproto hco hv hoob hnew hbodyOk hparamsOk
    (fun sym hs => Or.inl (hgenvOk sym hs)) henumOk hcallees hValid hpre hpreOS hpost

/-- One-shot bridge for pure scalar/pointer/enum leaf functions (`pre = pemp`, `post = ⌜PCMRetCanon retTy rv⌝`). -/
theorem bridge_leaf_scalar {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, false))
    (hvar : S.variadic = false)
    (hvalRet : isValueTy S.retTy = true)
    (hvalParams : S.paramTys.all isValueTy = true)
    (hlen : args.length = S.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ S.paramTys.zip args → ValHasCTy ty v)
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hpreEq : S.pre g args = pemp)
    (hpostCanon : ∀ rv m', PCMSt m' (S.post g args rv) (frameHalfPCM m (writes [])) → PCMRetCanon S.retTy rv)
    (hpostOS : S.postOS = fun _ _ os _ os' => os' = os)
    (hValid : ∀ n, PCMFnValid prog cfg emptyExt n fnName S)
    (hpreOS : S.preOS g args os) :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy S.retTy rv ∧
        os' = os ∧
        C99.Spec.FramePreserved m m' (writes []) := by
  have hnv : S.retTy.isVoid = false := by
    unfold isValueTy at hvalRet; unfold CTy.isVoid
    cases hu : S.retTy.unqual <;> simp [hu] at hvalRet ⊢
  have hretSk : S.retTy.isVoid = true ∨ (scalarKind? S.retTy).isSome = true := by
    right; rw [← scalarKind?_unqual]
    unfold isValueTy at hvalRet
    cases hu : S.retTy.unqual <;> simp [hu] at hvalRet ⊢
    · rfl
    · rfl
    · rename_i isU; cases isU <;> rfl
    · rfl
  have hco := coerceCallArgs_of_typed (m := m) hvalParams hlen hty
  have hpre : PCMSt m (S.pre g args) (frameHalfPCM m (writes [])) := by
    rw [hpreEq]; exact of_frameHalf_emp m (writes [])
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := bridge_call_nonvoid (extSyms := []) (fun _ => false)
    hfn (by rw [hvar]; exact hproto) (by rw [hvar]; exact hco) hnv
    emptyExt_oob (emptyExt_newBlocksOk _) hbodyOk
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hValid hpre hpreOS
    (Post := fun rv _ os' => ValHasCTy S.retTy rv ∧ os' = os)
    (fun rv m' os' hSt' hOS' => by
      have hrc := hpostCanon rv m' hSt'
      rw [hpostOS] at hOS'
      exact ⟨castVal_self_of_retCanon hvalRet hrc, valHasCTy_of_retCanon hretSk hrc, hOS'⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hos⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hos, hfr⟩⟩

/-- One-shot bridge for pure `void` leaf functions (`pre = pemp`, `writes []`). -/
theorem bridge_leaf_void {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, false))
    (hvar : S.variadic = false)
    (hv : S.retTy.isVoid = true)
    (hvalParams : S.paramTys.all isValueTy = true)
    (hlen : args.length = S.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ S.paramTys.zip args → ValHasCTy ty v)
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hpreEq : S.pre g args = pemp)
    (hpostOS : S.postOS = fun _ _ os _ os' => os' = os)
    (hValid : ∀ n, PCMFnValid prog cfg emptyExt n fnName S)
    (hpreOS : S.preOS g args os)
    (hpostVoid : ∀ rv m', PCMSt m' (S.post g args rv) (frameHalfPCM m (writes [])) →
      PCMSt m' (S.post g args .void) (frameHalfPCM m (writes []))) :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy S.retTy rv ∧
        os' = os ∧
        C99.Spec.FramePreserved m m' (writes []) := by
  have hco := coerceCallArgs_of_typed (m := m) hvalParams hlen hty
  have hpre : PCMSt m (S.pre g args) (frameHalfPCM m (writes [])) := by
    rw [hpreEq]; exact of_frameHalf_emp m (writes [])
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := bridge_call_void (extSyms := []) (fun _ => false)
    hfn (by rw [hvar]; exact hproto) (by rw [hvar]; exact hco) hv
    emptyExt_oob (emptyExt_newBlocksOk _) hbodyOk
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hValid hpre hpreOS
    (Post := fun _ _ os' => os' = os)
    (fun rv m' os' hSt' hOS' => by rw [hpostOS] at hOS'; exact ⟨hpostVoid rv m' hSt', hOS'⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => by
    obtain ⟨rfl, _, hos, hfr⟩ := hres rv m' os' hstar
    have hvty : ValHasCTy S.retTy .void := by
      unfold ValHasCTy; unfold CTy.isVoid at hv
      cases hu : S.retTy.unqual <;> simp [hu] at hv ⊢
    exact ⟨hvty, hos, hfr⟩⟩

/-- One-shot bridge for pure `const char *` leaf/switch functions returning a NUL-terminated string literal
(`post = fun _ _ rv => pexists fun bs => CStrVal rv Frac.full bs`). -/
theorem bridge_leaf_cstr {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {el : CTy}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, false))
    (hvar : S.variadic = false)
    (hretPtr : S.retTy.unqual = .ptr el)
    (hvalParams : S.paramTys.all isValueTy = true)
    (hlen : args.length = S.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ S.paramTys.zip args → ValHasCTy ty v)
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hpreEq : S.pre g args = pemp)
    (hpostEq : ∀ rv, S.post g args rv = pexists fun bs => CStrVal rv Frac.full bs)
    (hpostOS : S.postOS = fun _ _ os _ os' => os' = os)
    (hValid : ∀ n, PCMFnValid prog cfg emptyExt n fnName S)
    (hpreOS : S.preOS g args os) :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy S.retTy rv ∧
        C99.Spec.CString m' rv ∧
        os' = os ∧
        C99.Spec.FramePreserved m m' (writes []) := by
  have hnv : S.retTy.isVoid = false := by unfold CTy.isVoid; rw [hretPtr]
  have hvalRet : isValueTy S.retTy = true := by unfold isValueTy; rw [hretPtr]
  have hco := coerceCallArgs_of_typed (m := m) hvalParams hlen hty
  have hpre : PCMSt m (S.pre g args) (frameHalfPCM m (writes [])) := by
    rw [hpreEq]; exact of_frameHalf_emp m (writes [])
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := bridge_call_nonvoid (extSyms := []) (fun _ => false)
    hfn (by rw [hvar]; exact hproto) (by rw [hvar]; exact hco) hnv
    emptyExt_oob (emptyExt_newBlocksOk _) hbodyOk
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hValid hpre hpreOS
    (Post := fun rv m' os' => ValHasCTy S.retTy rv ∧ C99.Spec.CString m' rv ∧ os' = os)
    (fun rv m' os' hSt' hOS' => by
      rw [hpostEq] at hSt'
      rw [hpostOS] at hOS'
      obtain ⟨bs, hcs⟩ := hSt'.elim_exists
      have hvt : ValHasCTy S.retTy rv := by
        unfold ValHasCTy; rw [hretPtr]
        exact cStrVal_valHasCTy (el := el) hcs
      have hcast : castVal m' S.retTy rv = some rv := coerceArg_of_valHasCTy hvalRet hvt
      exact ⟨hcast, hvt, cStrVal_to_cString hcs, hOS'⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hcs, hos⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hcs, hos, hfr⟩⟩

/-- One-shot bridge for nullable `const char *` leaf/switch functions
(`post = fun _ _ rv => por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv Frac.full bs)`). -/
theorem bridge_leaf_opt_cstr {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {el : CTy}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, false))
    (hvar : S.variadic = false)
    (hretPtr : S.retTy.unqual = .ptr el)
    (hvalParams : S.paramTys.all isValueTy = true)
    (hlen : args.length = S.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ S.paramTys.zip args → ValHasCTy ty v)
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hpreEq : S.pre g args = pemp)
    (hpostEq : ∀ rv, S.post g args rv = por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv Frac.full bs))
    (hpostOS : S.postOS = fun _ _ os _ os' => os' = os)
    (hValid : ∀ n, PCMFnValid prog cfg emptyExt n fnName S)
    (hpreOS : S.preOS g args os) :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy S.retTy rv ∧
        C99.Spec.OptCString m' rv ∧
        os' = os ∧
        C99.Spec.FramePreserved m m' (writes []) := by
  have hnv : S.retTy.isVoid = false := by unfold CTy.isVoid; rw [hretPtr]
  have hvalRet : isValueTy S.retTy = true := by unfold isValueTy; rw [hretPtr]
  have hco := coerceCallArgs_of_typed (m := m) hvalParams hlen hty
  have hpre : PCMSt m (S.pre g args) (frameHalfPCM m (writes [])) := by
    rw [hpreEq]; exact of_frameHalf_emp m (writes [])
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := bridge_call_nonvoid (extSyms := []) (fun _ => false)
    hfn (by rw [hvar]; exact hproto) (by rw [hvar]; exact hco) hnv
    emptyExt_oob (emptyExt_newBlocksOk _) hbodyOk
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hValid hpre hpreOS
    (Post := fun rv m' os' => ValHasCTy S.retTy rv ∧ C99.Spec.OptCString m' rv ∧ os' = os)
    (fun rv m' os' hSt' hOS' => by
      rw [hpostEq] at hSt'
      rw [hpostOS] at hOS'
      have hvt : ValHasCTy S.retTy rv := by
        unfold ValHasCTy; rw [hretPtr]
        exact cStrVal_opt_valHasCTy (el := el) hSt'
      have hcast : castVal m' S.retTy rv = some rv := coerceArg_of_valHasCTy hvalRet hvt
      exact ⟨hcast, hvt, cStrVal_opt_to_optCString hSt', hOS'⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hcs, hos⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hcs, hos, hfr⟩⟩

/-- One-shot bridge for pure `NULL`-returning leaf functions (`post = fun _ _ rv => ⌜rv = .null⌝`). -/
theorem bridge_leaf_null {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost} {el : CTy}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, false))
    (hvar : S.variadic = false)
    (hretPtr : S.retTy.unqual = .ptr el)
    (hvalParams : S.paramTys.all isValueTy = true)
    (hlen : args.length = S.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ S.paramTys.zip args → ValHasCTy ty v)
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hpreEq : S.pre g args = pemp)
    (hpostEq : ∀ rv, S.post g args rv = ⌜rv = .null⌝)
    (hpostOS : S.postOS = fun _ _ os _ os' => os' = os)
    (hValid : ∀ n, PCMFnValid prog cfg emptyExt n fnName S)
    (hpreOS : S.preOS g args os) :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy S.retTy rv ∧
        rv = .null ∧
        os' = os ∧
        C99.Spec.FramePreserved m m' (writes []) := by
  have hnv : S.retTy.isVoid = false := by unfold CTy.isVoid; rw [hretPtr]
  have hvalRet : isValueTy S.retTy = true := by unfold isValueTy; rw [hretPtr]
  have hco := coerceCallArgs_of_typed (m := m) hvalParams hlen hty
  have hpre : PCMSt m (S.pre g args) (frameHalfPCM m (writes [])) := by
    rw [hpreEq]; exact of_frameHalf_emp m (writes [])
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := bridge_call_nonvoid (extSyms := []) (fun _ => false)
    hfn (by rw [hvar]; exact hproto) (by rw [hvar]; exact hco) hnv
    emptyExt_oob (emptyExt_newBlocksOk _) hbodyOk
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hValid hpre hpreOS
    (Post := fun rv _ os' => ValHasCTy S.retTy rv ∧ rv = .null ∧ os' = os)
    (fun rv m' os' hSt' hOS' => by
      rw [hpostEq] at hSt'
      rw [hpostOS] at hOS'
      obtain ⟨rfl, _⟩ := hSt'.elim_pure_only
      have hvt : ValHasCTy S.retTy .null := by unfold ValHasCTy; rw [hretPtr]; exact Or.inl rfl
      exact ⟨coerceArg_of_valHasCTy hvalRet hvt, hvt, rfl, hOS'⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hnull, hos⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hnull, hos, hfr⟩⟩

/-- One-shot bridge for pure `_Bool`-returning leaf functions (`post` implies `PCMRetBool rv`). -/
theorem bridge_leaf_bool {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, false))
    (hvar : S.variadic = false)
    (hretBool : S.retTy.unqual = .bool)
    (hvalParams : S.paramTys.all isValueTy = true)
    (hlen : args.length = S.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ S.paramTys.zip args → ValHasCTy ty v)
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hpreEq : S.pre g args = pemp)
    (hpostBool : ∀ rv m', PCMSt m' (S.post g args rv) (frameHalfPCM m (writes [])) → PCMRetBool rv)
    (hpostOS : S.postOS = fun _ _ os _ os' => os' = os)
    (hValid : ∀ n, PCMFnValid prog cfg emptyExt n fnName S)
    (hpreOS : S.preOS g args os) :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy S.retTy rv ∧
        PCMRetBool rv ∧
        os' = os ∧
        C99.Spec.FramePreserved m m' (writes []) := by
  have hnv : S.retTy.isVoid = false := by unfold CTy.isVoid; rw [hretBool]
  have hco := coerceCallArgs_of_typed (m := m) hvalParams hlen hty
  have hpre : PCMSt m (S.pre g args) (frameHalfPCM m (writes [])) := by
    rw [hpreEq]; exact of_frameHalf_emp m (writes [])
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := bridge_call_nonvoid (extSyms := []) (fun _ => false)
    hfn (by rw [hvar]; exact hproto) (by rw [hvar]; exact hco) hnv
    emptyExt_oob (emptyExt_newBlocksOk _) hbodyOk
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hValid hpre hpreOS
    (Post := fun rv _ os' => ValHasCTy S.retTy rv ∧ PCMRetBool rv ∧ os' = os)
    (fun rv m' os' hSt' hOS' => by
      have hrb := hpostBool rv m' hSt'
      rw [hpostOS] at hOS'
      have hvt : ValHasCTy S.retTy rv := by unfold ValHasCTy; rw [hretBool]; trivial
      exact ⟨castVal_self_of_retBool hretBool hrb, hvt, hrb, hOS'⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hrb, hos⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hrb, hos, hfr⟩⟩

/-- One-shot bridge for C2 `free` wrappers (`OptHeapBlock m p`, `modifies p`, `writes [p]`). -/
theorem bridge_free_wrapper {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m : Mem} {os : OSState} {fnName : String} {fn : FnDef}
    {S : PCMFnSpec} {p : Val} {g : S.ghost}
    (hfn : prog.fns fnName = some fn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, false))
    (hvar : S.variadic = false)
    (hv : S.retTy.isVoid = true)
    (hvalParams : S.paramTys.all isValueTy = true)
    (hlen : [p].length = S.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ S.paramTys.zip [p] → ValHasCTy ty v)
    (hbodyOk : stmtOk (fun s => s == "free") fn.body = true)
    (hparamsOk : ∀ pr ∈ fn.params, (pr.name == "free") = false)
    (hgenvOk : (prog.fnStatics fnName ++ prog.globalEnv).lookup "free" = none)
    (henumOk : enumConst? prog.tags "free" = none)
    (hnfnFree : prog.fns "free" = none)
    (hpostOS : S.postOS = fun _ _ os _ os' => os' = os)
    (hValid : ∀ n, PCMFnValid prog cfg memExt n fnName S)
    (hpre : PCMSt m (S.pre g [p]) (frameHalfPCM m (writes [p])))
    (hpreOS : S.preOS g [p] os)
    (hpostVoid : ∀ rv m', PCMSt m' (S.post g [p] rv) (frameHalfPCM m (writes [p])) →
      PCMSt m' (S.post g [p] .void) (frameHalfPCM m (writes [p]))) :
    ∃ s, callState prog env m os fnName [p] = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy S.retTy rv ∧
        os' = os ∧
        C99.Spec.FramePreserved m m' (writes [p]) := by
  have hco := coerceCallArgs_of_typed (m := m) hvalParams hlen hty
  have hgenv : envOk (fun s => s == "free") (prog.fnStatics fnName ++ prog.globalEnv) := by
    intro sym hs; simp only [beq_iff_eq] at hs; subst hs; exact hgenvOk
  have henum : ∀ sym, (sym == "free") = true → enumConst? prog.tags sym = none := by
    intro sym hs; simp only [beq_iff_eq] at hs; subst hs; exact henumOk
  have hcal : ∀ sym, (sym == "free") = true → CalleeTerminates prog cfg Libc.ExtStep sym := by
    intro sym hs; simp only [beq_iff_eq] at hs; subst hs; exact calleeTerminates_libc_ext hnfnFree
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := bridge_call_void (extSyms := memExtSyms) (fun s => s == "free")
    hfn (by rw [hvar]; exact hproto) (by rw [hvar]; exact hco) hv
    memExt_oob (memExt_newBlocksOk _) hbodyOk hparamsOk hgenv henum hcal
    hValid hpre hpreOS
    (Post := fun _ _ os' => os' = os)
    (fun rv m' os' hSt' hOS' => by rw [hpostOS] at hOS'; exact ⟨hpostVoid rv m' hSt', hOS'⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => by
    obtain ⟨rfl, _, hos, hfr⟩ := hres rv m' os' hstar
    have hvty : ValHasCTy S.retTy .void := by
      unfold ValHasCTy; unfold CTy.isVoid at hv
      cases hu : S.retTy.unqual <;> simp [hu] at hv ⊢
    exact ⟨hvty, hos, hfr⟩⟩

/-! ## 7. Generic `initProg` & Multi-TU Lookup Helpers -/

theorem initGlobs_preserves_block {prog : Prog} {base strBase : Nat → UInt64}
    {idx ns : Nat} {env env' : Env} {m m' : Mem} {ns' : Nat}
    {items : List (Linkage × VarDecl)} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk)
    (hinit : initProg.initGlobs base strBase prog idx ns env m items = some (env', m', ns')) :
    m'.blocks b = some blk := by
  induction items generalizing idx ns env m env' m' ns' with
  | nil =>
    simp only [initProg.initGlobs, Option.some.injEq, Prod.mk.injEq] at hinit
    obtain ⟨_, rfl, _⟩ := hinit
    exact hb
  | cons item rest ih =>
    rcases item with ⟨link, d⟩
    unfold initProg.initGlobs at hinit
    simp only [bind, Option.bind] at hinit
    split at hinit
    · exact ih hb hinit
    · split at hinit
      · cases hinit
      · next res halloc =>
        rcases res with ⟨bid, ty, m1, ns1⟩
        exact ih (allocVarInit_preserves_block hb halloc) hinit

private theorem initStatics_fold_preserves_block {prog : Prog} {gEnv : Env}
    {staticBase strBase : Nat → UInt64}
    {ds : List VarDecl} {sE sE' : Env} {m m' : Mem} {idx idx' ns ns' : Nat}
    {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk)
    (hfold : ds.foldlM (fun (acc : Env × Mem × Nat × Nat) d => do
        let (bid, ty, mB, nB) ← allocVarInit prog gEnv acc.2.1 staticBase strBase acc.2.2.1 acc.2.2.2 d
        return ((d.name, bid, ty) :: acc.1, mB, acc.2.2.1 + 1, nB)) (sE, m, idx, ns) =
        some (sE', m', idx', ns')) :
    m'.blocks b = some blk := by
  induction ds generalizing sE m idx ns with
  | nil =>
    simp only [List.foldlM_nil, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hfold
    obtain ⟨_, rfl, _, _⟩ := hfold
    exact hb
  | cons d rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hfold
    cases ha : allocVarInit prog gEnv m staticBase strBase idx ns d with
    | none => rw [ha] at hfold; cases hfold
    | some res =>
      rcases res with ⟨bid, ty, m1, ns1⟩
      rw [ha] at hfold; dsimp only at hfold
      exact ih (allocVarInit_preserves_block hb ha) hfold

theorem initStatics_preserves_block {prog : Prog} {gEnv : Env}
    {staticBase strBase : Nat → UInt64}
    {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)} {fns : List FnDef}
    {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk)
    (hinit : initProg.initStatics staticBase strBase prog gEnv idx ns m acc fns = some (acc', m')) :
    m'.blocks b = some blk := by
  induction fns generalizing idx ns m acc acc' m' with
  | nil =>
    simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
    obtain ⟨_, rfl⟩ := hinit
    exact hb
  | cons f rest ih =>
    unfold initProg.initStatics at hinit
    simp only [bind, Option.bind] at hinit
    split at hinit
    · cases hinit
    · next res hfold =>
      rcases res with ⟨sEnv, m1, idx1, ns1⟩
      exact ih (initStatics_fold_preserves_block hb hfold) hinit

/-- **Universal `errno` Writability Theorem**: for **ANY** list of translation units `files`
(with arbitrarily many globals and function-local statics), `initProg files ... = some (prog, env, m0, os0)`
always initializes `os0.errnoBlk` as a live 4-byte `.rw` block in `m0`! -/
theorem initProg_errnoWritable_any {files : List TU} {gb sb str eb prog env m0 os0}
    (hi : initProg files gb sb str eb = some (prog, env, m0, os0)) :
    C99.Spec.Writable m0 (.ptr os0.errnoBlk 0) 4 := by
  unfold initProg at hi
  simp only [bind, Option.bind] at hi
  split at hi
  · cases hi
  · next pair he =>
    rcases pair with ⟨ebid, m1⟩
    dsimp only at hi
    split at hi
    · cases hi
    · next gp hg =>
      rcases gp with ⟨gEnv, m2, ns1⟩
      dsimp only at hi
      split at hi
      · cases hi
      · next sp hs =>
        rcases sp with ⟨fnEnv, m3⟩
        simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
        have he1 : ∃ blk, m1.blocks ebid = some blk ∧ blk.perm = .rw ∧ Mem.inBounds blk 0 4 = true := by
          unfold allocChecked at he
          split at he
          · next hsz =>
            split at he
            · next hal =>
              split at he
              · next hba =>
                simp only [Option.some.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                refine ⟨⟨4, 4, .rw, .global, eb, (fun _ => .byte 0), hsz, hal, hba⟩, ?_, rfl, by simp [Mem.inBounds]⟩
                exact alloc_blocks_eq Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) hsz hal hba
              · cases he
            · cases he
          · cases he
        obtain ⟨blk, hb1, hrw, hin⟩ := he1
        have hb2 := initGlobs_preserves_block hb1 hg
        have hb3 := initStatics_preserves_block hb2 hs
        exact ⟨ebid, 0, blk, rfl, hb3, hrw, hin⟩

/-! ### Generic Multi-TU Lookup Helpers -/

def tuFnDefs (tu : TU) : List (String × FnDef) :=
  tu.items.filterMap fun | .fnDef f => some (f.name, f) | _ => none

def tuProtos (tu : TU) : List (String × FnSig) :=
  tu.items.filterMap fun
    | .fnDef f => some (f.name, (f.retTy, f.params.map (·.ty), f.variadic))
    | .fnProto _ r n ps v => some (n, (r, ps.map (·.ty), v))
    | _ => none

theorem filterMap_flatMap_tu {α : Type} (f : TopItem → Option α) (tus : List TU) :
    (tus.flatMap (·.items)).filterMap f = tus.flatMap (fun tu => tu.items.filterMap f) := by
  induction tus with
  | nil => rfl
  | cons tu rest ih => simp [List.filterMap_append, ih]

theorem flatMap_map_fst {α β γ : Type} (f : α → List (β × γ)) (xs : List α) :
    (xs.flatMap f).map Prod.fst = xs.flatMap (fun x => (f x).map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [List.map_append, ih]

theorem progOfTUs_fns_eq (tus : List TU) (name : String) :
    (progOfTUs tus).fns name = ((linkTUs tus).flatMap tuFnDefs).lookup name := by
  change (((linkTUs tus).flatMap (·.items)).filterMap _).lookup name = _
  rw [filterMap_flatMap_tu]; rfl

theorem progOfTUs_fnProtos_eq (tus : List TU) (name : String) :
    (progOfTUs tus).fnProtos name = (((linkTUs tus).flatMap tuProtos) ++ stdLibcProtos).lookup name := by
  change ((((linkTUs tus).flatMap (fun tu : TU => tu.items)).filterMap _) ++ stdLibcProtos).lookup name = _
  rw [filterMap_flatMap_tu]; rfl

theorem lookup_append_some {α β : Type} [BEq α] {l1 l2 : List (α × β)} {k : α} {v : β}
    (h : l1.lookup k = some v) : (l1 ++ l2).lookup k = some v := by
  induction l1 with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hEq : (k == a) with
    | true => simp [hEq] at h ⊢; exact h
    | false => simp [hEq] at h ⊢; exact ih h

theorem lookup_append_none {α β : Type} [BEq α] {l1 l2 : List (α × β)} {k : α}
    (h : l1.lookup k = none) : (l1 ++ l2).lookup k = l2.lookup k := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hEq : (k == a) with
    | true => simp only [hEq] at h; cases h
    | false => simp only [hEq] at h ⊢; exact ih h

theorem lookup_none_of_keys {α : Type} {l : List (String × α)} {ks : List String} {k : String}
    (hkeys : l.map Prod.fst = ks) (hnot : ks.all (· != k) = true) : l.lookup k = none := by
  induction l generalizing ks with
  | nil => rfl
  | cons hd tl ih =>
    cases ks with
    | nil => cases hkeys
    | cons kh kt =>
      simp only [List.map_cons, List.cons.injEq] at hkeys
      simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hnot
      have hne : (k == hd.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm (hkeys.1 ▸ hnot.1))
      simp only [List.lookup, hne]
      exact ih hkeys.2 hnot.2

theorem lookup_fns_by_keys {tus xs rest : List TU} {x : TU} {ks : List String} {k : String} {fn : FnDef}
    (hsplit : linkTUs tus = xs ++ x :: rest)
    (hkeys : (xs.flatMap tuFnDefs).map Prod.fst = ks)
    (hnot : ks.all (· != k) = true)
    (hsome : (tuFnDefs x).lookup k = some fn) :
    (progOfTUs tus).fns k = some fn := by
  rw [progOfTUs_fns_eq, hsplit, List.flatMap_append, List.flatMap_cons]
  rw [lookup_append_none (lookup_none_of_keys hkeys hnot)]
  exact lookup_append_some hsome

theorem lookup_protos_by_keys {tus xs rest : List TU} {x : TU} {ks : List String} {k : String} {sig : FnSig}
    (hsplit : linkTUs tus = xs ++ x :: rest)
    (hkeys : (xs.flatMap tuProtos).map Prod.fst = ks)
    (hnot : ks.all (· != k) = true)
    (hsome : (tuProtos x).lookup k = some sig) :
    (progOfTUs tus).fnProtos k = some sig := by
  rw [progOfTUs_fnProtos_eq, hsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [lookup_append_none (lookup_none_of_keys hkeys hnot)]
  exact lookup_append_some (lookup_append_some hsome)

theorem findStructField_exists_of_lookup (env : TypeEnv) (target : String) (ty : CTy)
    (flds : List (String × CTy)) (hnb : ty.bitWidth? = none)
    (hlook : flds.lookup target = some ty) :
    ∀ bo, ∃ off, findStructField env bo target flds = some (off, ty) := by
  induction flds with
  | nil => simp at hlook
  | cons hd rest ih =>
    intro bo
    rcases hd with ⟨fname, fty⟩
    simp only [List.lookup] at hlook
    by_cases h : (target == fname) = true
    · simp only [h, Option.some.injEq] at hlook
      subst hlook
      have h' : (fname == target) = true := by
        simp only [beq_iff_eq] at h ⊢; exact h.symm
      unfold findStructField
      simp only [h', ↓reduceIte]
      cases fty with
      | bitField _ _ _ => simp [CTy.bitWidth?] at hnb
      | _ => exact ⟨_, rfl⟩
    · simp only [Bool.not_eq_true] at h
      simp only [h] at hlook
      have h' : (fname == target) = false := by
        simp only [beq_eq_false_iff_ne] at h ⊢; exact Ne.symm h
      unfold findStructField
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      exact ih hlook _

theorem fieldLayout?_exists_of_structDef {env : TypeEnv} {st fld : String}
    {flds : List (String × CTy)} {a : Nat} {fty : CTy}
    (hdef : env.lookup st = some (.structDef flds a))
    (hlook : flds.lookup fld = some fty) (hnb : fty.bitWidth? = none) :
    ∃ off, fieldLayout? env (.structTy st) fld = some (off, fty) := by
  unfold fieldLayout?; simp only [CTy.unqual, hdef]
  exact findStructField_exists_of_lookup env fld fty flds hnb hlook 0

/-! ## 8. Additional Bridge Helpers (`OptStruct`, Forwarding Leaves) -/

/-- Build `PCMSt m (OptStruct p (fun b o => ⌜o + foff < ptrDiffLimit⌝ ∗ PointsTo tags b (o + foff) q16 fty v))`
against `frameHalfPCM m (writes [])` from a null-or-initialized field hypothesis (`p = .null ∨ ...`). -/
theorem of_frameHalf_optStruct_field {tags : TypeEnv} {m : Mem} {p : Val}
    {st fld : String} {foff : Nat} {fty : CTy}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hval : isValueTy fty = true)
    (hlim : ∀ b off, p = .ptr b off → 0 ≤ off.toInt ∧ off.toInt.toNat + foff < ptrDiffLimit)
    (hpre : p = .null ∨ ∃ v, C99.Spec.readField? tags m p st fld = some v) :
    ∃ v, PCMSt m (OptStruct p (fun b o => ⌜o + foff < ptrDiffLimit⌝ ∗ PointsTo tags b (o + foff) q16 fty v))
      (frameHalfPCM m (writes [])) := by
  rcases hpre with rfl | ⟨v, hrd⟩
  · exact ⟨.undef, (of_frameHalf_emp m (writes [])).conseq OptStruct.intro_null⟩
  · obtain ⟨b, o, h, hp, hlimO, hpt, hlb⟩ := pointsTo_liveBounded_of_readField? hfl hval hlim hrd
    have hsPt : PCMSt m (PointsTo tags b (o + foff) q16 fty v) (frameHalfPCM m (writes [])) :=
      liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hpt hlb
    have hsOpt : PCMSt m (OptStruct (.ptr b (Int64.ofInt (o : Int)))
        (fun b' o' => ⌜o' + foff < ptrDiffLimit⌝ ∗ PointsTo tags b' (o' + foff) q16 fty v))
        (frameHalfPCM m (writes [])) :=
      hsPt.conseq ((psep_pure_intro_left hlimO (Entails.refl _)).trans
        (OptStruct.intro_ptr
          (body := fun b' o' => ⌜o' + foff < ptrDiffLimit⌝ ∗ PointsTo tags b' (o' + foff) q16 fty v)
          (Nat.lt_of_le_of_lt (Nat.le_add_right o foff) hlimO)))
    rw [hp]
    exact ⟨v, hsOpt⟩

/-- One-shot bridge for a loop-free C2 forwarding leaf calling a single loop-free internal callee `g`
(`pre = pemp`, `post = ⌜PCMRetCanon retTy rv⌝`, `writes []`). -/
theorem bridge_forward_leaf_scalar {prog : Prog} {cfg : PointerConfig}
    {env : Env} {m : Mem} {os : OSState} {fnName calleeName : String} {fn calleeFn : FnDef}
    {S : PCMFnSpec} {args : List Val} {g : S.ghost}
    (hfn : prog.fns fnName = some fn)
    (hcalleeFn : prog.fns calleeName = some calleeFn)
    (hproto : prog.fnProtos fnName = some (S.retTy, S.paramTys, false))
    (hvar : S.variadic = false)
    (hvalRet : isValueTy S.retTy = true)
    (hvalParams : S.paramTys.all isValueTy = true)
    (hlen : args.length = S.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ S.paramTys.zip args → ValHasCTy ty v)
    (hbodyOk : stmtOk (fun s => s == calleeName) fn.body = true)
    (hcalleeOk : stmtOk (fun _ => false) calleeFn.body = true)
    (hparamsOk : ∀ p ∈ fn.params, (p.name == calleeName) = false)
    (hgenvOk : (prog.fnStatics fnName ++ prog.globalEnv).lookup calleeName = none)
    (henumOk : enumConst? prog.tags calleeName = none)
    (hpreEq : S.pre g args = pemp)
    (hpostCanon : ∀ rv m', PCMSt m' (S.post g args rv) (frameHalfPCM m (writes [])) → PCMRetCanon S.retTy rv)
    (hpostOS : S.postOS = fun _ _ os _ os' => os' = os)
    (hValid : ∀ n, PCMFnValid prog cfg emptyExt n fnName S)
    (hpreOS : S.preOS g args os) :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog cfg Libc.ExtStep s ∧
      TerminatesSafely prog cfg Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy S.retTy rv ∧
        os' = os ∧
        C99.Spec.FramePreserved m m' (writes []) := by
  have hnv : S.retTy.isVoid = false := by
    unfold isValueTy at hvalRet; unfold CTy.isVoid
    cases hu : S.retTy.unqual <;> simp [hu] at hvalRet ⊢
  have hretSk : S.retTy.isVoid = true ∨ (scalarKind? S.retTy).isSome = true := by
    right; rw [← scalarKind?_unqual]
    unfold isValueTy at hvalRet
    cases hu : S.retTy.unqual <;> simp [hu] at hvalRet ⊢
    · rfl
    · rfl
    · rename_i isU; cases isU <;> rfl
    · rfl
  have hco := coerceCallArgs_of_typed (m := m) hvalParams hlen hty
  have hpre : PCMSt m (S.pre g args) (frameHalfPCM m (writes [])) := by
    rw [hpreEq]; exact of_frameHalf_emp m (writes [])
  have hgenv : envOk (fun s => s == calleeName) (prog.fnStatics fnName ++ prog.globalEnv) := by
    intro sym hs; simp only [beq_iff_eq] at hs; subst hs; exact hgenvOk
  have henum : ∀ sym, (sym == calleeName) = true → enumConst? prog.tags sym = none := by
    intro sym hs; simp only [beq_iff_eq] at hs; subst hs; exact henumOk
  have hcal : ∀ sym, (sym == calleeName) = true → CalleeTerminates prog cfg Libc.ExtStep sym := by
    intro sym hs; simp only [beq_iff_eq] at hs; subst hs
    exact calleeTerminates_internal (fun _ => false) hcalleeFn hcalleeOk
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := bridge_call_nonvoid (extSyms := []) (fun s => s == calleeName)
    hfn (by rw [hvar]; exact hproto) (by rw [hvar]; exact hco) hnv
    emptyExt_oob (emptyExt_newBlocksOk _) hbodyOk hparamsOk hgenv henum hcal
    hValid hpre hpreOS
    (Post := fun rv _ os' => ValHasCTy S.retTy rv ∧ os' = os)
    (fun rv m' os' hSt' hOS' => by
      have hrc := hpostCanon rv m' hSt'
      rw [hpostOS] at hOS'
      exact ⟨castVal_self_of_retCanon hvalRet hrc, valHasCTy_of_retCanon hretSk hrc, hOS'⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hos⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hos, hfr⟩⟩

end SepLogic.PCM.ContractBridge

/-! ## 9. C2 Wrapper `WP` Call Combinators (Directly in `SepLogic.PCM`) -/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

theorem coerceCallArgs_nil {m : Mem} :
    coerceCallArgs m [] false [] = some [] := rfl

theorem coerceCallArgs_cons {m : Mem} {t : CTy} {ts : List CTy}
    {v v' : Val} {vty : CTy} {rest : List (Val × CTy)} {vs' : List Val}
    (hcast : castVal m t v = some v')
    (hrest : coerceCallArgs m ts false rest = some vs') :
    coerceCallArgs m (t :: ts) false ((v, vty) :: rest) = some (v' :: vs') := by
  unfold coerceCallArgs at hrest ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hrest ⊢
  cases hlen : (rest.length == ts.length) with
  | false =>
    simp only [hlen, Bool.false_eq_true, guard, ↓reduceIte] at hrest
    cases hrest
  | true =>
    simp only [hlen, guard_true] at hrest
    have hlen' : (((v, vty) :: rest).length == (t :: ts).length) = true := by
      simp only [List.length_cons, beq_iff_eq] at hlen ⊢; omega
    simp only [hlen', guard_true, List.zip_cons_cons, List.mapM_cons, hcast, bind, Option.bind]
    rw [hrest]; rfl

theorem coerceCallArgs_ex_nil {m : Mem} :
    ∃ args, coerceCallArgs m [] false [] = some args :=
  ⟨[], rfl⟩

theorem coerceCallArgs_ex_cons {m : Mem} {t : CTy} {ts : List CTy}
    {v : Val} {vty : CTy} {rest : List (Val × CTy)}
    (hcast : ∃ v', castVal m t v = some v')
    (hrest : ∃ vs', coerceCallArgs m ts false rest = some vs') :
    ∃ args, coerceCallArgs m (t :: ts) false ((v, vty) :: rest) = some args :=
  let ⟨v', hc⟩ := hcast
  let ⟨vs', hr⟩ := hrest
  ⟨v' :: vs', coerceCallArgs_cons hc hr⟩

/-- Existential-`args` variant of `WP.call_args_pcm` for `pemp`-precondition /
argument-independent callees: discharges `coerceCallArgs` locally without requiring
the caller's spatial precondition to pin `args`. -/
theorem WP.call_args_pcm_ex {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {done : List (Val × CTy)} {lastV : Val} {lastTy : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (g : S.ghost)
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : ∃ args, coerceCallArgs m S.paramTys S.variadic (done ++ [(lastV, lastTy)]) = some args)
    (hs : ∀ args, PCMSt m (S.pre g args ∗ R) F)
    (hpreOS : ∀ args, S.preOS g args os)
    (hk : ∀ args rv m' os', PCMSt m' (S.post g args rv ∗ R) F → S.postOS g args os rv os' →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval lastV lastTy) (.callArgF f fnTy done [] :: fs)) ctx mods)
        env blks m os k) Φ :=
  let ⟨args, h⟩ := hco
  WP.call_args_pcm g hValid hsig h (hs args) (hpreOS args) (hk args)

/-- Zero-length `OptUninitSlice` entails `OptBytesSliceRW` for any empty byte list. -/
theorem OptUninitSlice.to_optBytesSliceRW_zero {dstV : Val} {bs : List UInt8} {n : Nat}
    (hn0 : n = 0) (hlen : bs.length = n) :
    OptUninitSlice dstV n ⊢ OptBytesSliceRW dstV bs := by
  have hbs : bs = [] := List.eq_nil_of_length_eq_zero (hlen.trans hn0)
  subst hbs; rw [hn0]
  unfold OptUninitSlice OptBytesSliceRW
  simp only [↓reduceIte, List.isEmpty_nil]
  exact Entails.refl _

/-- Zero-length `OptUninitSlice` upgrades directly to `OptBytesSliceRW` for any empty byte list
(ISO C2y `n = 0` null-tolerant short-circuit branch for `memcpy`/`memset` wrappers). -/
theorem PCMSt.optUninitSlice_zero_to_bytesRW {m : Mem} {dstV : Val} {bs : List UInt8} {n : Nat}
    {R : PProp} {F : Heaplet}
    (hn0 : n = 0) (hlen : bs.length = n)
    (hs : PCMSt m (OptUninitSlice dstV n ∗ R) F) :
    PCMSt m (OptBytesSliceRW dstV bs ∗ R) F :=
  hs.conseq (psep_mono_left (OptUninitSlice.to_optBytesSliceRW_zero hn0 hlen))

/-- Extract `Canon .ptr rv` from an existentially quantified `CStrVal rv q bs` postcondition. -/
theorem PCMSt.cstrVal_canon {m : Mem} {rv : Val} {q : Frac} {R : PProp} {F : Heaplet}
    (hs : PCMSt m ((pexists fun bs => CStrVal rv q bs) ∗ R) F) :
    C99.Logic.Canon .ptr rv := by
  obtain ⟨bs, hs1⟩ := PCMSt.elim_exists_sep hs
  obtain ⟨_, _, _, rfl, _⟩ := PCMSt.elim_cstrVal hs1
  trivial

/-- Extract `Canon .ptr rv` from a nullable `por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv q bs)` postcondition. -/
theorem PCMSt.optCstrVal_canon {m : Mem} {rv : Val} {q : Frac} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv q bs) ∗ R) F) :
    C99.Logic.Canon .ptr rv := by
  rcases PCMSt.elim_or_sep hs with hL | hR
  · rw [hL.elim_pure_left.1]; trivial
  · exact PCMSt.cstrVal_canon hR

/-- Direct C2 `WP` call rule for `free(p)` using `pcmFreeSpec` (`PCMOrNullHeap`). -/
theorem WP.call_free_pcm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {fnTy : CTy} {v : Val} {vty : CTy}
    {b : BlockId} {sz : Nat} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hFree : PCMFnValid prog cfg ext n "free" pcmFreeSpec)
    (hsig : fnTy.unqual = .fnPtr .void [.ptr .void] false)
    (hs : PCMSt m (PCMOrNullHeap v b sz ∗ R) F)
    (hk : ∀ m' os', PCMSt m' R F →
      WP prog cfg ext n (.running (.expr (.ret (.rval .void .void) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.callArgF "free" fnTy [] [] :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hcan : C99.Logic.Canon .ptr v := PCMSt.orNullHeap_canon hs
  have hco : coerceCallArgs m pcmFreeSpec.paramTys pcmFreeSpec.variadic [(v, vty)] = some [v] :=
    coerceCallArgs_cons (C99.Logic.castVal_ptr_canon rfl hcan) coerceCallArgs_nil
  refine WP.call_args_pcm (v, b, sz) hFree hsig hco
    (hs.conseq (psep_mono_left (psep_pure_intro_left rfl (Entails.refl _)))) trivial ?_
  intro rv m' os' hPost _
  dsimp only [pcmFreeSpec] at hPost
  obtain ⟨rfl, hR⟩ := hPost.elim_pure_left
  exact hk m' os' hR

/-- Direct C2 `WP` call rule for `malloc(n)` using `pcmMallocSpec` (non-vacuous M8 `PCMHeapBlock`). -/
theorem WP.call_malloc_pcm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {fnTy : CTy} {szBV : BitVec 64} {vty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hMalloc : PCMFnValid prog cfg ext n "malloc" pcmMallocSpec)
    (hsig : fnTy.unqual = .fnPtr (.ptr .void) [.int .u64] false)
    (hs : PCMSt m R F)
    (hk : ∀ rv m' os', C99.Logic.Canon .ptr rv →
      PCMSt m' ((por ⌜rv = .null⌝ (pexists fun (b : BlockId) => ⌜rv = .ptr b 0⌝ ∗ PCMHeapBlock b szBV.toNat)) ∗ R) F →
      WP prog cfg ext n (.running (.expr (.ret (.rval rv (.ptr .void)) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 szBV) vty) (.callArgF "malloc" fnTy [] [] :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hco : coerceCallArgs m pcmMallocSpec.paramTys pcmMallocSpec.variadic [(.int .u64 szBV, vty)] =
      some [.int .u64 szBV] :=
    coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil
  refine WP.call_args_pcm szBV hMalloc hsig hco
    (hs.intro_pure_left (rfl : [Val.int .u64 szBV] = [Val.int .u64 szBV])) trivial ?_
  intro rv m' os' hPost _
  dsimp only [pcmMallocSpec] at hPost
  exact hk rv m' os' (PCMSt.elim_malloc_post_canon hPost) hPost

/-- Direct C2 `WP` call rule for `memcpy(dst, src, n)` using `pcmMemcpySpec` (ISO C2y `n = 0` null-tolerant). -/
theorem WP.call_memcpy_pcm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {fnTy : CTy}
    {dstV srcV : Val} {dstTy srcTy lenTy : CTy} {q : Frac} {bs : List UInt8} {lenBV : BitVec 64}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hMemcpy : PCMFnValid prog cfg ext n "memcpy" pcmMemcpySpec)
    (hsig : fnTy.unqual = .fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), .int .u64] false)
    (hlen : bs.length = lenBV.toNat)
    (hs : PCMSt m ((OptUninitSlice dstV lenBV.toNat ∗ OptBytesSlice srcV q bs) ∗ R) F)
    (hk : ∀ m' os', C99.Logic.Canon .ptr dstV →
      PCMSt m' ((OptBytesSliceRW dstV bs ∗ OptBytesSlice srcV q bs) ∗ R) F →
      WP prog cfg ext n (.running (.expr (.ret (.rval dstV (.ptr .void)) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 lenBV) lenTy)
        (.callArgF "memcpy" fnTy [(dstV, dstTy), (srcV, srcTy)] [] :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hsAssoc : PCMSt m (OptUninitSlice dstV lenBV.toNat ∗ OptBytesSlice srcV q bs ∗ R) F :=
    hs.conseq (psep_assoc _ _ _).mp
  have hcanDst : C99.Logic.Canon .ptr dstV := PCMSt.optUninitSlice_canon hsAssoc
  have hcanSrc : C99.Logic.Canon .ptr srcV :=
    PCMSt.optBytesSlice_canon (hsAssoc.conseq (psep_left_comm _ _ _).mp)
  have hco : coerceCallArgs m pcmMemcpySpec.paramTys pcmMemcpySpec.variadic
      ([(dstV, dstTy), (srcV, srcTy)] ++ [(.int .u64 lenBV, lenTy)]) =
      some [dstV, srcV, .int .u64 lenBV] :=
    coerceCallArgs_cons (C99.Logic.castVal_ptr_canon rfl hcanDst)
      (coerceCallArgs_cons (C99.Logic.castVal_ptr_canon rfl hcanSrc)
        (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil))
  refine WP.call_args_pcm (dstV, srcV, q, bs, lenBV) hMemcpy hsig hco
    (hs.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlen⟩ (Entails.refl _))))
    trivial ?_
  intro rv m' os' hPost _
  dsimp only [pcmMemcpySpec] at hPost
  obtain ⟨rfl, hSt'⟩ := (hPost.conseq (by pcm_cancel : _ ⊢ ⌜rv = dstV⌝ ∗ ((OptBytesSliceRW dstV bs ∗ OptBytesSlice srcV q bs) ∗ R))).elim_pure_left
  exact hk m' os' hcanDst hSt'

/-- Direct C2 `WP` call rule for `memset(dst, c, n)` using `pcmMemsetSpec` (ISO C2y `n = 0` null-tolerant). -/
theorem WP.call_memset_pcm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {fnTy : CTy}
    {dstV cV : Val} {dstTy cTy lenTy : CTy} {c32 : BitVec 32} {lenBV : BitVec 64}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hMemset : PCMFnValid prog cfg ext n "memset" pcmMemsetSpec)
    (hsig : fnTy.unqual = .fnPtr (.ptr .void) [.ptr .void, .int .i32, .int .u64] false)
    (hc : castVal m (.int .i32) cV = some (.int .i32 c32))
    (hs : PCMSt m (OptUninitSlice dstV lenBV.toNat ∗ R) F)
    (hk : ∀ m' os', C99.Logic.Canon .ptr dstV →
      PCMSt m' (OptBytesSliceRW dstV (List.replicate lenBV.toNat (UInt8.ofNat c32.toNat)) ∗ R) F →
      WP prog cfg ext n (.running (.expr (.ret (.rval dstV (.ptr .void)) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 lenBV) lenTy)
        (.callArgF "memset" fnTy [(dstV, dstTy), (cV, cTy)] [] :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hcanDst : C99.Logic.Canon .ptr dstV := PCMSt.optUninitSlice_canon hs
  have hco : coerceCallArgs m pcmMemsetSpec.paramTys pcmMemsetSpec.variadic
      ([(dstV, dstTy), (cV, cTy)] ++ [(.int .u64 lenBV, lenTy)]) =
      some [dstV, .int .i32 c32, .int .u64 lenBV] :=
    coerceCallArgs_cons (C99.Logic.castVal_ptr_canon rfl hcanDst)
      (coerceCallArgs_cons hc
        (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil))
  refine WP.call_args_pcm (dstV, c32, lenBV) hMemset hsig hco
    (hs.conseq (psep_mono_left (psep_pure_intro_left rfl (Entails.refl _))))
    trivial ?_
  intro rv m' os' hPost _
  dsimp only [pcmMemsetSpec] at hPost
  obtain ⟨rfl, hSt'⟩ := (hPost.conseq (by pcm_cancel : _ ⊢ ⌜rv = dstV⌝ ∗ (OptBytesSliceRW dstV (List.replicate lenBV.toNat (UInt8.ofNat c32.toNat)) ∗ R))).elim_pure_left
  exact hk m' os' hcanDst hSt'

end SepLogic.PCM
