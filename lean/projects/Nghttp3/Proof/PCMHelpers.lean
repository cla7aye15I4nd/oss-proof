import Nghttp3.Proof.Init
import SepLogic.PCM
import VCGen.Call
import VCGen.LibcSpecs

/-!
# Reusable `SepLogic.PCM` Infrastructure for `Nghttp3` (`Nghttp3.Proof.PCMHelpers`)

Provides:
1. Restricted libc handlers (`ngExtNoAlloc`, `ngExt`) with `ExtOOBPreserved`, `ExtNewBlocksOk`,
   and full bidirectional trace/safety/termination lifting to `Libc.ExtStep`.
2. Fractional frame adequacy (`frameHalfPCM`, `framePreserved_half`,
   `adequacy_frameHalf_call`) allowing simultaneous `Frac.half` read-only slices on
   unmodifiable blocks and `Frac.full` writable/deallocatable ownership on `allowed` blocks.
3. Verified `SepLogic.PCM` libc specs (`ngMemcpySpec`, `ngMemsetSpec`, `ngFreeSpec`,
   `ngMallocSpec`) usable directly with `WP.call` / `WP.call_args_pcm`.
4. `incDec_ptr_stackSlot` for pointer `++`/`--` on `StackSlot` (e.g. `*p++`).
5. Compositional `Safe → TerminatesSafely` for acyclic DAGs of loop-free functions
   (`loopFree_terminates`).
-/

namespace Nghttp3.Proof.PCM

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM

/-! ## 1. Libc `ExtOk` Inversion & Restricted Libc Handlers -/

theorem extOk_memcpy_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "memcpy" args m os ret m' os') :
    ∃ bd bs od os_ n bytes,
      args = [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 n)] ∧
      ret = .ptr bd od ∧ os' = os ∧
      Libc.ptrDisjointOrEq bd od bs os_ n = true ∧
      m.readBytes bs os_ n = some bytes ∧
      m.writeBytes bd od bytes = some m' := by
  generalize hfn : "memcpy" = fn at h
  cases h with
  | memcpy_ok bd bs od os_ n bytes _ _ _ hdis hrd hwr =>
    exact ⟨bd, bs, od, os_, n, bytes, rfl, rfl, rfl, hdis, hrd, hwr⟩
  | printf_zero _ hp | printf_ok _ hp =>
    subst hfn; simp at hp
  | lseek_ok _ hl =>
    subst hfn; simp at hl
  | _ => simp at hfn

theorem extOk_memset_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "memset" args m os ret m' os') :
    ∃ bd od c n,
      args = [.ptr bd od, .int .i32 c, .int .u64 (BitVec.ofNat 64 n)] ∧
      ret = .ptr bd od ∧ os' = os ∧
      m.writeBytes bd od (List.replicate n (.byte (UInt8.ofNat (c.toNat % 256)))) = some m' := by
  generalize hfn : "memset" = fn at h
  cases h with
  | memset_ok bd od c n _ _ _ hwr =>
    exact ⟨bd, od, c, n, rfl, rfl, rfl, hwr⟩
  | printf_zero _ hp | printf_ok _ hp =>
    subst hfn; simp at hp
  | lseek_ok _ hl =>
    subst hfn; simp at hl
  | _ => simp at hfn

theorem extOk_free_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "free" args m os ret m' os') :
    ret = .void ∧ os' = os ∧
      ((args = [.null] ∧ m' = m) ∨ ∃ b, args = [.ptr b 0] ∧ m.free b = some m') := by
  generalize hfn : "free" = fn at h
  cases h with
  | free_null => exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | free_ok b _ _ _ hf => exact ⟨rfl, rfl, Or.inr ⟨b, rfl, hf⟩⟩
  | printf_zero _ hp | printf_ok _ hp =>
    subst hfn; simp at hp
  | lseek_ok _ hl =>
    subst hfn; simp at hl
  | _ => simp at hfn

theorem extOk_malloc_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "malloc" args m os ret m' os') :
    os' = os ∧
      ((∃ n, args = [.int .u64 (BitVec.ofNat 64 n)] ∧ ret = .null ∧ m' = m) ∨
       (∃ n hsz base hba bid,
         args = [.int .u64 (BitVec.ofNat 64 n)] ∧ ret = .ptr bid 0 ∧
         m.alloc n 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba = (bid, m'))) := by
  generalize hfn : "malloc" = fn at h
  cases h with
  | malloc_null n => exact ⟨rfl, Or.inl ⟨n, rfl, rfl, rfl⟩⟩
  | malloc_ok n hsz base hba _ _ bid _ halloc =>
    exact ⟨rfl, Or.inr ⟨n, hsz, base, hba, bid, rfl, rfl, halloc⟩⟩
  | printf_zero _ hp | printf_ok _ hp =>
    subst hfn; simp at hp
  | lseek_ok _ hl =>
    subst hfn; simp at hl
  | _ => simp at hfn

def ngExtNoAlloc : ExtHandler :=
  restrictExt Libc.ExtStep ["memcpy", "memset", "free"]

def ngExt : ExtHandler :=
  restrictExt Libc.ExtStep ["memcpy", "memset", "free", "malloc"]

theorem extStep_total (ext : ExtHandler)
    (htot : ∀ sym args m os, ∃ out, ext sym args m os out)
    (syms : List String) :
    ∀ sym args m os, ∃ out, restrictExt ext syms sym args m os out := by
  intro sym args m os
  by_cases hmem : sym ∈ syms
  · rw [restrictExt_mem ext syms hmem]; exact htot sym args m os
  · exact ⟨.ub, by simp [restrictExt, hmem]⟩

theorem libcExtStep_total : ∀ sym args m os, ∃ out, Libc.ExtStep sym args m os out := by
  intro sym args m os
  by_cases h : ∃ ret m' os', Libc.ExtOk sym args m os ret m' os'
  · obtain ⟨ret, m', os', hok⟩ := h
    exact ⟨.ok ret m' os', hok⟩
  · exact ⟨.ub, h⟩

theorem ngExtNoAlloc_oob : ExtOOBPreserved ngExtNoAlloc := by
  intro sym args m os ret m' os' hok
  by_cases hmem : sym ∈ (["memcpy", "memset", "free"] : List String)
  · rw [ngExtNoAlloc, restrictExt_mem Libc.ExtStep _ hmem] at hok
    change Libc.ExtOk sym args m os ret m' os' at hok
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hwr⟩ := extOk_memcpy_inv hok
      exact MemOOBPreserved.of_writeBytes hwr
    · obtain ⟨_, _, _, _, _, _, _, hwr⟩ := extOk_memset_inv hok
      exact MemOOBPreserved.of_writeBytes hwr
    · obtain ⟨_, _, hfree⟩ := extOk_free_inv hok
      rcases hfree with ⟨_, rfl⟩ | ⟨_, _, hf⟩
      · exact MemOOBPreserved.refl _
      · exact MemOOBPreserved.of_free hf
  · simp [ngExtNoAlloc, restrictExt, hmem] at hok

theorem ngExt_oob : ExtOOBPreserved ngExt := by
  intro sym args m os ret m' os' hok
  by_cases hmem : sym ∈ (["memcpy", "memset", "free", "malloc"] : List String)
  · rw [ngExt, restrictExt_mem Libc.ExtStep _ hmem] at hok
    change Libc.ExtOk sym args m os ret m' os' at hok
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hwr⟩ := extOk_memcpy_inv hok
      exact MemOOBPreserved.of_writeBytes hwr
    · obtain ⟨_, _, _, _, _, _, _, hwr⟩ := extOk_memset_inv hok
      exact MemOOBPreserved.of_writeBytes hwr
    · obtain ⟨_, _, hfree⟩ := extOk_free_inv hok
      rcases hfree with ⟨_, rfl⟩ | ⟨_, _, hf⟩
      · exact MemOOBPreserved.refl _
      · exact MemOOBPreserved.of_free hf
    · obtain ⟨_, hmal⟩ := extOk_malloc_inv hok
      rcases hmal with ⟨_, _, _, rfl⟩ | ⟨n, hsz, base, hba, _, _, _, halloc⟩
      · exact MemOOBPreserved.refl _
      · have h := MemOOBPreserved.of_alloc m n 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba
        rw [halloc] at h; exact h
  · simp [ngExt, restrictExt, hmem] at hok

theorem ngExtNoAlloc_newBlocksOk (allowed : BlockSet) : ExtNewBlocksOk ngExtNoAlloc allowed := by
  refine extNewBlocksOk_restrict ?_
  intro sym hmem args m os rv m' os' hok b blk' hb'
  change Libc.ExtOk sym args m os rv m' os' at hok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · obtain ⟨bd, _, _, _, _, _, _, _, _, _, _, hwr⟩ := extOk_memcpy_inv hok
    by_cases hbd : b = bd
    · subst hbd
      have hwr0 := hwr
      unfold Mem.writeBytes at hwr0
      split at hwr0
      · cases hwr0
      · next blk0 hb0 =>
        have hb1 := writeBytes_blocks_eq hb0 hwr
        rw [hb1, Option.some.injEq] at hb'; subst hb'
        exact Or.inl ⟨blk0, hb0, rfl, rfl⟩
    · rw [writeBytes_blocks_ne hwr hbd] at hb'
      exact Or.inl ⟨blk', hb', rfl, rfl⟩
  · obtain ⟨bd, _, _, _, _, _, _, hwr⟩ := extOk_memset_inv hok
    by_cases hbd : b = bd
    · subst hbd
      have hwr0 := hwr
      unfold Mem.writeBytes at hwr0
      split at hwr0
      · cases hwr0
      · next blk0 hb0 =>
        have hb1 := writeBytes_blocks_eq hb0 hwr
        rw [hb1, Option.some.injEq] at hb'; subst hb'
        exact Or.inl ⟨blk0, hb0, rfl, rfl⟩
    · rw [writeBytes_blocks_ne hwr hbd] at hb'
      exact Or.inl ⟨blk', hb', rfl, rfl⟩
  · obtain ⟨_, _, hfree⟩ := extOk_free_inv hok
    rcases hfree with ⟨_, rfl⟩ | ⟨bf, _, hf⟩
    · exact Or.inl ⟨blk', hb', rfl, rfl⟩
    · unfold Mem.free at hf
      split at hf
      · split at hf
        · cases hf
          by_cases hbf : b = bf
          · subst hbf; simp at hb'
          · simp only [beq_false_of_ne hbf, Bool.false_eq_true, ↓reduceIte] at hb'
            exact Or.inl ⟨blk', hb', rfl, rfl⟩
        · cases hf
      · cases hf

/-- Lift any safe trace under `restrictExt ext syms` to a trace under `ext`. -/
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

/-- Conversely, when `s0` is safe under `restrictExt ext extSyms`, every trace under `ext`
is also a trace under `restrictExt ext extSyms`. -/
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

/-! ## 2. Fractional Frame Adequacy (`frameHalfPCM`) & Concrete-Memory Bridges -/

/-- Fractional caller frame holding `Dealloc`, `BlockInfo`, and `Frac.half` of every in-bounds
byte on every pre-existing block outside `allowed`. Compatible with arbitrary `Frac.half`
read-only slices on unmodifiable blocks AND `Frac.full` ownership on `allowed` blocks. -/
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
          unfold C99.Logic.frameOutside at hf
          split at hf
          · cases hf
          · exact hf
        exact ⟨blk, hb, hlt, rfl⟩
      · simp [hlt] at he
  · intro b bm he
    simp only [frameHalfPCM, Option.map_eq_some_iff] at he
    obtain ⟨blk, hf, rfl⟩ := he
    have hb : m.blocks b = some blk := by
      unfold C99.Logic.frameOutside at hf
      split at hf
      · cases hf
      · exact hf
    exact ⟨lt_nextBlock_of_some hb, fun blk' hb' => by rw [hb, Option.some.injEq] at hb'; subst hb'; rfl⟩
  · intro b sz kd he
    simp only [frameHalfPCM, Option.map_eq_some_iff] at he
    obtain ⟨blk, hf, hsk⟩ := he
    injection hsk with h1 h2; subst h1 h2
    have hb : m.blocks b = some blk := by
      unfold C99.Logic.frameOutside at hf
      split at hf
      · cases hf
      · exact hf
    exact ⟨blk, hb, rfl, rfl⟩

theorem frameHalf_bytes {m m' : Mem} {Q : PProp} {allowed : BlockSet}
    (hs : PCMSt m' Q (frameHalfPCM m allowed)) :
    ∀ b blk, m.blocks b = some blk → ¬ allowed b →
      ∃ blk', m'.blocks b = some blk' ∧
        BlockMeta.ofBlock blk' = BlockMeta.ofBlock blk ∧
        ∀ o < blk.size, blk'.bytes o = blk.bytes o := by
  intro b blk hb hna
  obtain ⟨h, _, hH⟩ := hs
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
    subst heq
    exact hblk'

theorem adequacy_frameHalf_call {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 : RunState} {f : String} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m0 : Mem} {os0 : OSState} {rt : CTy}
    {allowed : BlockSet} {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop rt)))
    (hoobExt : ExtOOBPreserved ext)
    (hnewExt : C99.Logic.ExtNewBlocksOk ext allowed)
    (hwp : ∀ n, WP prog cfg ext n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg ext s0 ∧
    ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  have hm0 : stateMem s0 = some m0 := by
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd
    rfl
  obtain ⟨hsafe, hpost⟩ := WP.adequacy hwp
  refine ⟨hsafe, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsPCM, hP⟩ := hpost rv m' os' hstar
  have hoob := star_oob_preserved hoobExt hstar hm0 rfl
  have hnew := C99.Logic.star_new_blocks_ok hnewExt hd hstar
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
    · subst hxb
      simp only [Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e1
      subst e1
      exact (hv_all.1.2.1 x bm2 e2).2 blk hb
    · simp only [Heaplet.metaOnly, hxb, ↓reduceIte] at e1; cases e1
  have hc_op : Heaplet.Compat (Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) h) (frameHalfPCM m allowed) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op, Heaplet.metaOnly] at e1
      exact hcF.1 p q1 v1 q2 v2 e1 e2
    · intro x bm1 bm2 e1 e2
      by_cases hxb : x = b
      · subst hxb
        simp only [Heaplet.op, Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e1
        subst e1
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
    · subst hxb
      simp only [Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e
      subst e
      exact ⟨lt_nextBlock_of_some hb, fun blk' hb' => by rw [hb, Option.some.injEq] at hb'; subst hb'; rfl⟩
    · simp only [Heaplet.metaOnly, hxb, ↓reduceIte] at e; cases e
  refine ⟨Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) h,
    ⟨_, h, hc_h, rfl, rfl, hP⟩, hc_op, ?_⟩
  rw [Heaplet.ValidIn.op_iff hc_op, Heaplet.ValidIn.op_iff hc_h]
  exact ⟨⟨hv_meta, hv_all.1⟩, hv_all.2⟩

/-- Add a `Frac.half` raw byte slice on ANY block `b` (even when `¬ allowed b`) onto `pemp`. -/
theorem of_frameHalf_readBytes {m : Mem} {allowed : BlockSet} {b : BlockId} {off : Int64}
    {n : Nat} {bs : List MemByte}
    (hr : m.readBytes b off n = some bs) :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat + n ≤ blk.size ∧
      bs.length = n ∧
      PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b off.toInt.toNat Frac.half bs)
        (frameHalfPCM m allowed) := by
  rcases Option.eq_none_or_eq_some (m.blocks b) with hb | ⟨blk, hb⟩
  · unfold Mem.readBytes at hr; rw [hb] at hr; cases hr
  · unfold Mem.readBytes at hr
    rw [hb] at hr
    by_cases hin : Mem.inBounds blk off n = true
    · simp only [hin, guard, ↓reduceIte, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at hr
      subst hr
      obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
      have hlen : (List.map (fun i => blk.bytes (off.toInt.toNat + i)) (List.range n)).length = n := by simp
      refine ⟨blk, hb, hlo, hhi, hlen, ?_⟩
      refine add_blockInfo_frameHalf hb ?_
      let h := Heaplet.bytesSlice b off.toInt.toNat Frac.half
        ((List.range n).map fun i => blk.bytes (off.toInt.toNat + i))
      have hc : Heaplet.Compat h (frameHalfPCM m allowed) := by
        refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
        intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
        simp only [h, Heaplet.bytesSlice, List.length_map, List.length_range] at e1
        split at e1
        · next hcond =>
          obtain ⟨rfl, hlo', hhi'⟩ := hcond
          injection e1 with hqv1
          simp only [Prod.mk.injEq] at hqv1
          obtain ⟨rfl, hv1⟩ := hqv1
          simp only [frameHalfPCM] at e2
          cases hf : C99.Logic.frameOutside m allowed x with
          | none => rw [hf] at e2; cases e2
          | some blk' =>
            rw [hf] at e2
            by_cases hlt : i < blk'.size
            · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e2
              obtain ⟨rfl, hv2⟩ := e2
              have hbx : m.blocks x = some blk' := by
                by_cases ha : allowed x
                · rw [C99.Logic.frameOutside_of_allowed ha] at hf; cases hf
                · rw [C99.Logic.frameOutside_of_not_allowed ha] at hf; exact hf
              rw [hb, Option.some.injEq] at hbx; subst hbx
              refine ⟨by decide, ?_⟩
              rw [← hv1, ← hv2]
              simp only [List.getElem_map, List.getElem_range]
              congr 1; omega
            · simp [hlt] at e2
        · cases e1
      have hv : Heaplet.ValidIn m h := by
        refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
        intro x i q v e
        simp only [h, Heaplet.bytesSlice, List.length_map, List.length_range] at e
        split at e
        · next hcond =>
          obtain ⟨rfl, hlo', hhi'⟩ := hcond
          injection e with hqv
          simp only [Prod.mk.injEq] at hqv
          obtain ⟨_, hv'⟩ := hqv
          refine ⟨blk, hb, by omega, ?_⟩
          rw [← hv']
          simp only [List.getElem_map, List.getElem_range]
          congr 1; omega
        · cases e
      exact ⟨h, rfl, hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩
    · simp only [hin, Bool.false_eq_true, guard, ↓reduceIte, bind, Option.bind] at hr
      cases hr

/-- Add a `Frac.full` raw byte slice on an `allowed` block `b` onto `pemp`. -/
theorem of_frameHalf_fullSlice {m : Mem} {allowed : BlockSet} {b : BlockId} {blk : Block}
    {o n : Nat} (hall : allowed b) (hb : m.blocks b = some blk) (hhi : o + n ≤ blk.size) :
    PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b o n) (frameHalfPCM m allowed) := by
  refine add_blockInfo_frameHalf hb ?_
  let bs := (List.range n).map fun i => blk.bytes (o + i)
  have hlen : bs.length = n := by simp [bs]
  let h := Heaplet.bytesSlice b o Frac.full bs
  have hc : Heaplet.Compat h (frameHalfPCM m allowed) := by
    refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [h, Heaplet.bytesSlice] at e1
    split at e1
    · next hcond =>
      obtain ⟨rfl, _, _⟩ := hcond
      simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
    · cases e1
  have hv : Heaplet.ValidIn m h := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v e
    simp only [h, Heaplet.bytesSlice, hlen] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo', hhi'⟩ := hcond
      injection e with hqv
      simp only [Prod.mk.injEq] at hqv
      obtain ⟨_, hv'⟩ := hqv
      refine ⟨blk, hb, by omega, ?_⟩
      rw [← hv']
      simp only [bs, List.getElem_map, List.getElem_range]
      congr 1; omega
    · cases e
  refine ⟨h, ⟨bs, ⟨Heaplet.empty, h, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨hlen, rfl⟩, rfl⟩⟩,
    hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩

/-- Combine a `Frac.full` slice on an `allowed` block `b1` with a `Frac.half` slice on a
distinct block `b2 ≠ b1` under `frameHalfPCM m allowed`. -/
theorem of_frameHalf_full_and_half {m : Mem} {allowed : BlockSet}
    {b1 b2 : BlockId} {blk1 : Block} {o1 n1 : Nat} {off2 : Int64} {n2 : Nat} {bs2 : List MemByte}
    (hne : b1 ≠ b2) (hall1 : allowed b1) (hb1 : m.blocks b1 = some blk1) (hhi1 : o1 + n1 ≤ blk1.size)
    (hr2 : m.readBytes b2 off2 n2 = some bs2) :
    ∃ blk2, m.blocks b2 = some blk2 ∧ 0 ≤ off2.toInt ∧ off2.toInt.toNat + n2 ≤ blk2.size ∧
      bs2.length = n2 ∧
      PCMSt m (BlockInfo b1 (BlockMeta.ofBlock blk1) ∗ Uninit b1 o1 n1 ∗
               BlockInfo b2 (BlockMeta.ofBlock blk2) ∗ PointsToRaw b2 off2.toInt.toNat Frac.half bs2)
        (frameHalfPCM m allowed) := by
  obtain ⟨blk2, hb2, hlo2, hhi2, hlen2, hs2⟩ := of_frameHalf_readBytes (allowed := allowed) hr2
  refine ⟨blk2, hb2, hlo2, hhi2, hlen2, ?_⟩
  obtain ⟨h2, hP2, hc2F, hv2F⟩ := hs2
  let bs1 := (List.range n1).map fun i => blk1.bytes (o1 + i)
  have hlen1 : bs1.length = n1 := by simp [bs1]
  let h1 := Heaplet.bytesSlice b1 o1 Frac.full bs1
  have h2_eq : h2 = Heaplet.op (Heaplet.metaOnly b2 (BlockMeta.ofBlock blk2))
      (Heaplet.bytesSlice b2 off2.toInt.toNat Frac.half bs2) := by
    obtain ⟨ha, hb_, _, rfl, rfl, rfl⟩ := hP2; rfl
  have hc12 : Heaplet.Compat h1 h2 := by
    rw [h2_eq]
    refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [h1, Heaplet.bytesSlice] at e1
    split at e1
    · next hcond =>
      obtain ⟨rfl, _, _⟩ := hcond
      simp only [Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e2
      split at e2
      · next hc2 => exact absurd hc2.1 hne
      · cases e2
    · cases e1
  have hc_op : Heaplet.Compat (Heaplet.op h1 h2) (frameHalfPCM m allowed) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op] at e1
      cases eh1 : h1.bytes (x, i) with
      | none =>
        rw [eh1] at e1
        exact hc2F.1 (x, i) q1 v1 q2 v2 e1 e2
      | some pv1 =>
        simp only [h1, Heaplet.bytesSlice] at eh1
        split at eh1
        · next hcond =>
          obtain ⟨rfl, _, _⟩ := hcond
          simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall1] at e2
        · cases eh1
    · intro x bm1 bm2 e1 e2
      simp only [Heaplet.op, h1, Heaplet.bytesSlice] at e1
      exact hc2F.2.1 x bm1 bm2 e1 e2
    · intro x
      rcases hc2F.2.2 x with hh2 | hF
      · exact Or.inl (by simp [Heaplet.op, h1, Heaplet.bytesSlice, hh2])
      · exact Or.inr hF
  have hv1 : Heaplet.ValidIn m h1 := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v e
    simp only [h1, Heaplet.bytesSlice, hlen1] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo', hhi'⟩ := hcond
      injection e with hqv; simp only [Prod.mk.injEq] at hqv
      obtain ⟨_, hv'⟩ := hqv
      refine ⟨blk1, hb1, by omega, ?_⟩
      rw [← hv']; simp only [bs1, List.getElem_map, List.getElem_range]; congr 1; omega
    · cases e
  have hs_u : PCMSt m (Uninit b1 o1 n1 ∗ (BlockInfo b2 (BlockMeta.ofBlock blk2) ∗
      PointsToRaw b2 off2.toInt.toNat Frac.half bs2)) (frameHalfPCM m allowed) := by
    refine ⟨Heaplet.op h1 h2, ⟨h1, h2, hc12, rfl,
      ⟨bs1, ⟨Heaplet.empty, h1, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨hlen1, rfl⟩, rfl⟩⟩, hP2⟩,
      hc_op, ?_⟩
    rw [Heaplet.ValidIn.op_iff hc_op, Heaplet.ValidIn.op_iff hc12]
    exact ⟨⟨hv1, ((Heaplet.ValidIn.op_iff hc2F).mp hv2F).1⟩, ((Heaplet.ValidIn.op_iff hc2F).mp hv2F).2⟩
  exact (add_blockInfo_frameHalf hb1 hs_u).conseq (by pcm_cancel)

/-- Build `PointsToAny` from `TypedCell` on an `allowed` block under `frameHalfPCM`. -/
theorem of_frameHalf_typedCell_any {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {off : Int64} {ty : CTy}
    (hall : allowed b) (htc : TypedCell tags m (.ptr b off) ty) :
    0 ≤ off.toInt ∧ off.toInt.toNat + sizeofTy tags ty < ptrDiffLimit ∧
      PCMSt m (PointsToAny tags b off.toInt.toNat ty) (frameHalfPCM m allowed) := by
  obtain ⟨b', off', blk, heq, hb, hperm, hin, hal⟩ := htc
  injection heq with h1 h2; subst h1 h2
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hlim : off.toInt.toNat + sizeofTy tags ty < ptrDiffLimit :=
    Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 := by
    unfold Mem.isAligned at hal
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
    exact hal.2
  have hs := of_frameHalf_fullSlice (allowed := allowed) hall hb hhi
  refine ⟨hlo, hlim, hs.conseq ?_⟩
  unfold PointsToAny
  refine pexists_intro (BlockMeta.ofBlock blk) ?_
  exact psep_pure_intro_left ⟨hperm, hal', hhi⟩ (Entails.refl _)

/-! ## 3. Verified `SepLogic.PCM` Libc Specs (`memcpy`, `memset`, `free`, `malloc`) -/

/-- Exact byte-granular arbitrary-offset non-empty `memcpy` spec (`0 < bytes.length`). -/
def ngMemcpySpec (szTy : CTy := .typedef "size_t" (.int .u64)) : PCMFnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), szTy]
  retTy := .ptr .void
  ghost := BlockId × Nat × BlockId × Nat × Frac × List MemByte
  pre := fun g args =>
    let (bd, od, bs, os_, q, bytes) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)),
             .int .u64 (BitVec.ofNat 64 bytes.length)] ∧
      0 < bytes.length ∧
      od + bytes.length < ptrDiffLimit ∧ os_ + bytes.length < ptrDiffLimit⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ od + bytes.length ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜os_ + bytes.length ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    Uninit bd od bytes.length ∗
    PointsToRaw bs os_ q bytes
  post := fun g _ rv =>
    let (bd, od, bs, os_, q, bytes) := g
    ⌜rv = .ptr bd (Int64.ofInt (od : Int))⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ od + bytes.length ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    (pexists fun bmS => ⌜os_ + bytes.length ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
    PointsToRaw bd od Frac.full bytes ∗
    PointsToRaw bs os_ q bytes

theorem int64_ofNat_toInt {o : Nat} (h : o < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) := by
  have hlt : (o : Int) < 2 ^ 63 := by rw [ptrDiffLimit_val] at h; omega
  exact C99.Proof.int64_ofInt_toInt (by omega) hlt

private theorem ptrDisjoint_of_raw_compat {bd bs od os_ : Nat} {q : Frac} {oldBytes srcBytes : List MemByte}
    (hlen : oldBytes.length = srcBytes.length)
    (hloD : od + srcBytes.length < ptrDiffLimit) (hloS : os_ + srcBytes.length < ptrDiffLimit)
    (hc : Heaplet.Compat (Heaplet.bytesSlice bd od Frac.full oldBytes)
                         (Heaplet.bytesSlice bs os_ q srcBytes)) :
    Libc.ptrDisjointOrEq bd (Int64.ofInt (od : Int)) bs (Int64.ofInt (os_ : Int)) srcBytes.length = true := by
  unfold Libc.ptrDisjointOrEq
  by_cases hbe : bd = bs
  · subst hbe
    have hD : (Int64.ofInt (od : Int)).toInt = (od : Int) := int64_ofNat_toInt (by omega)
    have hS : (Int64.ofInt (os_ : Int)).toInt = (os_ : Int) := int64_ofNat_toInt (by omega)
    rw [hD, hS]
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
    exact Classical.byContradiction fun hnot => by
      have h1 : ¬ ((od : Int) + (srcBytes.length : Int) ≤ (os_ : Int)) := fun h => hnot (Or.inl h)
      have h2 : ¬ ((os_ : Int) + (srcBytes.length : Int) ≤ (od : Int)) := fun h => hnot (Or.inr h)
      let k := max od os_
      have h1a : od ≤ k := Nat.le_max_left _ _
      have h1b : k < od + oldBytes.length := by omega
      have h2a : os_ ≤ k := Nat.le_max_right _ _
      have h2b : k < os_ + srcBytes.length := by omega
      have e1 : (Heaplet.bytesSlice bd od Frac.full oldBytes).bytes (bd, k) =
          some (Frac.full, oldBytes[k - od]'(by omega)) := by
        simp [Heaplet.bytesSlice, h1a, h1b]
      have e2 : (Heaplet.bytesSlice bd os_ q srcBytes).bytes (bd, k) =
          some (q, srcBytes[k - os_]'(by omega)) := by
        simp [Heaplet.bytesSlice, h2a, h2b]
      have hfc : Frac.Compat Frac.full q := (hc.1 (bd, k) Frac.full _ q _ e1 e2).1
      unfold Frac.Compat Frac.full at hfc
      simp only [Nat.one_mul, Nat.mul_one] at hfc
      have hqp := q.numPos
      omega
  · simp [hbe]

theorem ngMemcpy_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {szTy : CTy}
    (hnfn : prog.fns "memcpy" = none)
    (hext : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out)
    (n : Nat) :
    PCMFnValid prog cfg ext n "memcpy" (ngMemcpySpec szTy) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre _ hk
  rcases g with ⟨bd, od, bs, os_, q, bytes⟩
  obtain ⟨⟨hargs, hpos, hlimD, hlimS⟩, hs1⟩ := hpre.elim_pure_left
  subst hargs
  obtain ⟨bmD, hs2⟩ := PCMSt.elim_exists_sep hs1
  obtain ⟨⟨hrwD, hszD⟩, hs3⟩ := (hs2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs3' : PCMSt m ((pexists fun bmS => ⌜os_ + bytes.length ≤ bmS.size⌝ ∗ BlockInfo bs bmS) ∗
      (BlockInfo bd bmD ∗ Uninit bd od bytes.length ∗ PointsToRaw bs os_ q bytes)) F :=
    hs3.conseq (by pcm_cancel)
  obtain ⟨bmS, hs4⟩ := PCMSt.elim_exists_sep hs3'
  obtain ⟨hszS, hs5⟩ := (hs4.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs5' : PCMSt m (Uninit bd od bytes.length ∗
      (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ PointsToRaw bs os_ q bytes)) F :=
    hs5.conseq (by pcm_cancel)
  obtain ⟨oldBytes, hs6⟩ := PCMSt.elim_exists_sep hs5'
  obtain ⟨hlenOld, hs7⟩ := (hs6.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hdisj : Libc.ptrDisjointOrEq bd (Int64.ofInt (od : Int)) bs (Int64.ofInt (os_ : Int)) bytes.length = true := by
    have hs_pair : PCMSt m (PointsToRaw bd od Frac.full oldBytes ∗ PointsToRaw bs os_ q bytes) F :=
      (hs7.conseq (show PointsToRaw bd od Frac.full oldBytes ∗
        (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ PointsToRaw bs os_ q bytes) ⊢
        (PointsToRaw bd od Frac.full oldBytes ∗ PointsToRaw bs os_ q bytes) ∗
        (BlockInfo bd bmD ∗ BlockInfo bs bmS) by pcm_cancel)).drop_right
    obtain ⟨_, ⟨_, _, hc, rfl, rfl, rfl⟩, _⟩ := hs_pair
    exact ptrDisjoint_of_raw_compat hlenOld hlimD hlimS hc
  have hrd : m.readBytes bs (Int64.ofInt (os_ : Int)) bytes.length = some bytes := by
    have hs_src : PCMSt m (PointsToRaw bs os_ q bytes ∗
        (BlockInfo bd bmD ∗ BlockInfo bs bmS ∗ PointsToRaw bd od Frac.full oldBytes)) F :=
      hs7.conseq (by pcm_cancel)
    exact PCMSt.readBytes hs_src hpos
  have hs_dst : PCMSt m (BlockInfo bd bmD ∗ PointsToRaw bd od Frac.full oldBytes ∗
      (BlockInfo bs bmS ∗ PointsToRaw bs os_ q bytes)) F := hs7.conseq (by pcm_cancel)
  obtain ⟨m1, hwr, hs_post⟩ := PCMSt.writeBytes hs_dst hrwD hlenOld.symm hpos
  have hok_wit : Libc.ExtOk "memcpy"
      [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)),
       .int .u64 (BitVec.ofNat 64 bytes.length)] m os
      (.ptr bd (Int64.ofInt (od : Int))) m1 os :=
    Libc.ExtOk.memcpy_ok bd bs (Int64.ofInt (od : Int)) (Int64.ofInt (os_ : Int))
      bytes.length bytes m m1 os hdisj hrd hwr
  refine WP.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub; rw [hext] at hub; exact hub ⟨_, _, _, hok_wit⟩
  · intro rv m' os' he
    rw [hext] at he
    obtain ⟨bd', bs', od', os', n', bs_read, hargs', rfl, rfl, _, hrd', hwr'⟩ := extOk_memcpy_inv he
    injection hargs' with ha1 ha23
    injection ha1 with hbd' hod'
    injection ha23 with ha2 ha34
    injection ha2 with hbs' hos'
    injection ha34 with ha3
    injection ha3 with _ hn_bv
    subst hbd' hod' hbs' hos'
    have hlen_lt : bytes.length < 2 ^ 64 := by
      have hpdl := ptrDiffLimit_val
      omega
    have hn' : n' = bytes.length := by
      have h1 : (BitVec.ofNat 64 n').toNat = (BitVec.ofNat 64 bytes.length).toNat :=
        congrArg BitVec.toNat hn_bv.symm
      simp only [BitVec.toNat_ofNat] at h1
      have hlt_n' : n' < 2 ^ 64 := by
        unfold Mem.readBytes at hrd'
        cases hmb : m.blocks bs with
        | none => rw [hmb] at hrd'; cases hrd'
        | some blk' =>
          rw [hmb] at hrd'
          by_cases hin' : Mem.inBounds blk' (Int64.ofInt (os_ : Int)) n' = true
          · have hsz' := (inBounds_iff.mp hin').2
            have := blk'.sizeLt; rw [ptrDiffLimit_val] at this; omega
          · simp only [hin', Bool.false_eq_true, guard, ↓reduceIte, bind, Option.bind] at hrd'; cases hrd'
      rw [Nat.mod_eq_of_lt hlt_n', Nat.mod_eq_of_lt hlen_lt] at h1
      exact h1
    subst hn'
    rw [hrd] at hrd'; injection hrd' with hbs_eq; subst hbs_eq
    rw [hwr] at hwr'; injection hwr' with hm_eq; subst hm_eq
    refine hk (.ptr bd (Int64.ofInt (od : Int))) m1 _ ?_ trivial
    refine hs_post.conseq ?_
    have hD : BlockInfo bd bmD ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ od + bytes.length ≤ bm.size⌝ ∗ BlockInfo bd bm :=
      pexists_intro bmD (psep_pure_intro_left ⟨hrwD, hszD⟩ (Entails.refl _))
    have hS : BlockInfo bs bmS ⊢ pexists fun bm => ⌜os_ + bytes.length ≤ bm.size⌝ ∗ BlockInfo bs bm :=
      pexists_intro bmS (psep_pure_intro_left hszS (Entails.refl _))
    refine psep_pure_intro_left rfl ?_
    have hreorder : BlockInfo bd bmD ∗ PointsToRaw bd od Frac.full bytes ∗
        (BlockInfo bs bmS ∗ PointsToRaw bs os_ q bytes) ⊢
        BlockInfo bd bmD ∗ (BlockInfo bs bmS ∗ (PointsToRaw bd od Frac.full bytes ∗ PointsToRaw bs os_ q bytes)) := by
      pcm_cancel
    exact hreorder.trans (psep_mono hD (psep_mono_left hS))

/-- Exact byte-granular arbitrary-offset non-empty `memset` spec (`0 < len`). -/
def ngMemsetSpec (szTy : CTy := .typedef "size_t" (.int .u64)) : PCMFnSpec where
  paramTys := [.ptr .void, .int .i32, szTy]
  retTy := .ptr .void
  ghost := BlockId × Nat × BitVec 32 × Nat
  pre := fun g args =>
    let (bd, od, c, len) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .int .i32 c, .int .u64 (BitVec.ofNat 64 len)] ∧
      0 < len ∧ od + len < ptrDiffLimit⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ od + len ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    Uninit bd od len
  post := fun g _ rv =>
    let (bd, od, c, len) := g
    ⌜rv = .ptr bd (Int64.ofInt (od : Int))⌝ ∗
    (pexists fun bmD => ⌜bmD.perm = .rw ∧ od + len ≤ bmD.size⌝ ∗ BlockInfo bd bmD) ∗
    PointsToRaw bd od Frac.full (List.replicate len (.byte (UInt8.ofNat (c.toNat % 256))))

theorem ngMemset_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {szTy : CTy}
    (hnfn : prog.fns "memset" = none)
    (hext : ∀ args m os out, ext "memset" args m os out ↔ Libc.ExtStep "memset" args m os out)
    (n : Nat) :
    PCMFnValid prog cfg ext n "memset" (ngMemsetSpec szTy) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre _ hk
  rcases g with ⟨bd, od, c, len⟩
  obtain ⟨⟨hargs, hpos, hlim⟩, hs1⟩ := hpre.elim_pure_left
  subst hargs
  obtain ⟨bmD, hs2⟩ := PCMSt.elim_exists_sep hs1
  obtain ⟨⟨hrwD, hszD⟩, hs3⟩ := (hs2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  let fillBytes := List.replicate len (MemByte.byte (UInt8.ofNat (c.toNat % 256)))
  have hlenFill : fillBytes.length = len := by simp [fillBytes]
  have hs_dst : PCMSt m (BlockInfo bd bmD ∗ Uninit bd od len ∗ pemp) F :=
    hs3.conseq (by pcm_cancel)
  obtain ⟨m1, hwr, hs_post⟩ := PCMSt.writeBytes_uninit hs_dst hrwD hlenFill (by rw [hlenFill]; exact hpos)
  have hok_wit : Libc.ExtOk "memset"
      [.ptr bd (Int64.ofInt (od : Int)), .int .i32 c, .int .u64 (BitVec.ofNat 64 len)] m os
      (.ptr bd (Int64.ofInt (od : Int))) m1 os :=
    Libc.ExtOk.memset_ok bd (Int64.ofInt (od : Int)) c len m m1 os hwr
  refine WP.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub; rw [hext] at hub; exact hub ⟨_, _, _, hok_wit⟩
  · intro rv m' os' he
    rw [hext] at he
    obtain ⟨bd', od', c', n', hargs', rfl, rfl, hwr'⟩ := extOk_memset_inv he
    injection hargs' with ha1 ha23
    injection ha1 with hbd' hod'
    injection ha23 with ha2 ha34
    injection ha2 with _ hc'
    injection ha34 with ha3
    injection ha3 with _ hn_bv
    subst hbd' hod' hc'
    have hlen_lt : len < 2 ^ 64 := by
      have hpdl := ptrDiffLimit_val
      omega
    have hlt_n' : n' < 2 ^ 64 := by
      unfold Mem.writeBytes at hwr'
      split at hwr'
      · cases hwr'
      · next blk' _ =>
        split at hwr'
        · next hc2 =>
          simp only [Bool.and_eq_true] at hc2
          have hsz' := (inBounds_iff.mp hc2.2).2
          simp only [List.length_replicate] at hsz'
          have := blk'.sizeLt; rw [ptrDiffLimit_val] at this; omega
        · cases hwr'
    have hn' : n' = len := by
      have h1 : (BitVec.ofNat 64 n').toNat = (BitVec.ofNat 64 len).toNat :=
        congrArg BitVec.toNat hn_bv.symm
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_n', Nat.mod_eq_of_lt hlen_lt] at h1
      exact h1
    subst hn'
    change m.writeBytes bd (Int64.ofInt (od : Int)) fillBytes = some m' at hwr'
    rw [hwr] at hwr'; injection hwr' with hm_eq; subst hm_eq
    refine hk (.ptr bd (Int64.ofInt (od : Int))) m1 _ ?_ trivial
    refine hs_post.conseq ?_
    have hD : BlockInfo bd bmD ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ od + n' ≤ bm.size⌝ ∗ BlockInfo bd bm :=
      pexists_intro bmD (psep_pure_intro_left ⟨hrwD, hszD⟩ (Entails.refl _))
    have hclean : BlockInfo bd bmD ∗ PointsToRaw bd od Frac.full fillBytes ∗ pemp ⊢
        BlockInfo bd bmD ∗ PointsToRaw bd od Frac.full fillBytes := by pcm_cancel
    exact psep_pure_intro_left rfl (hclean.trans (psep_mono_left hD))

/-- Verified `PCMFnValid` for libc `free` against `pcmFreeSpec`. -/
theorem ngFree_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "free" = none)
    (hext : ∀ args m os out, ext "free" args m os out ↔ Libc.ExtStep "free" args m os out)
    (n : Nat) :
    PCMFnValid prog cfg ext n "free" pcmFreeSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre _ hk
  rcases g with ⟨p, b, sz⟩
  obtain ⟨hargs, hs1⟩ := hpre.elim_pure_left
  subst hargs
  rcases PCMSt.elim_or hs1 with hnull | hptr
  · obtain ⟨hp_eq, hsEmp⟩ := hnull.elim_pure_only
    change p = .null at hp_eq; subst hp_eq
    refine WP.of_call_ext hd hnfn hsig hco ?_ ?_
    · intro hub; rw [hext] at hub; exact hub ⟨_, _, _, Libc.ExtOk.free_null m os⟩
    · intro rv m' os' he
      rw [hext] at he
      obtain ⟨rfl, rfl, hfr⟩ := extOk_free_inv he
      rcases hfr with ⟨_, rfl⟩ | ⟨_, hbad, _⟩
      · exact hk .void _ _ (hsEmp.intro_pure_only rfl) trivial
      · cases hbad
  · obtain ⟨hp_eq, hsBlk⟩ := hptr.elim_pure_left
    change p = .ptr b 0 at hp_eq; subst hp_eq
    unfold PCMHeapBlock at hsBlk
    obtain ⟨bs, hs2⟩ := PCMSt.elim_exists_sep (hsBlk.conseq (psep_comm _ _).mp)
    obtain ⟨hlen, hs3⟩ := (hs2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have hs3' : PCMSt m (Dealloc b sz .heap ∗ PointsToRaw b 0 Frac.full bs ∗ pemp) F :=
      hs3.conseq (by pcm_cancel)
    obtain ⟨m1, hf, hsEmp⟩ := PCMSt.free hs3' hlen
    refine WP.of_call_ext hd hnfn hsig hco ?_ ?_
    · intro hub; rw [hext] at hub; exact hub ⟨_, _, _, Libc.ExtOk.free_ok b m m1 os hf⟩
    · intro rv m' os' he
      rw [hext] at he
      obtain ⟨rfl, rfl, hfr⟩ := extOk_free_inv he
      rcases hfr with ⟨hbad, _⟩ | ⟨b', hbeq, hf'⟩
      · cases hbad
      · injection hbeq with hb1; injection hb1 with hbb; subst hbb
        rw [hf] at hf'; injection hf' with hm_eq; subst hm_eq
        exact hk .void m1 _ (hsEmp.intro_pure_only rfl) trivial

/-- Verified `PCMFnValid` for libc `malloc` against `pcmMallocSpec`. -/
theorem ngMalloc_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "malloc" = none)
    (hext : ∀ args m os out, ext "malloc" args m os out ↔ Libc.ExtStep "malloc" args m os out)
    (n : Nat) :
    PCMFnValid prog cfg ext n "malloc" pcmMallocSpec := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre _ hk
  let szBV : BitVec 64 := g
  obtain ⟨hargs, hsEmp⟩ := hpre.elim_pure_only
  subst hargs
  have hok_null : Libc.ExtOk "malloc" [.int .u64 szBV] m os .null m os := by
    have heq : BitVec.ofNat 64 szBV.toNat = szBV := by simp
    simpa [heq] using Libc.ExtOk.malloc_null szBV.toNat m os
  refine WP.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub; rw [hext] at hub; exact hub ⟨_, _, _, hok_null⟩
  · intro rv m' os' he
    rw [hext] at he
    obtain ⟨rfl, hmal⟩ := extOk_malloc_inv he
    rcases hmal with ⟨_, _, rfl, rfl⟩ | ⟨sz, hsz, base, hba, bid, ha_eq, rfl, halloc⟩
    · exact hk .null _ _ ((hsEmp.intro_pure_only rfl).conseq por_inl) trivial
    · injection ha_eq with ha1; injection ha1 with _ hn_bv
      have hsz_eq : sz = szBV.toNat := by
        have h1 : (BitVec.ofNat 64 sz).toNat = szBV.toNat := congrArg BitVec.toNat hn_bv.symm
        have hlt : sz < 2 ^ 64 := Nat.lt_trans hsz (by rw [ptrDiffLimit_val]; decide)
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h1
      subst hsz_eq
      have halloc_pcm := PCMSt.alloc hsEmp szBV.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba
      dsimp only at halloc_pcm
      rw [halloc] at halloc_pcm
      have halloc_drop : PCMSt m' (Dealloc bid szBV.toNat .heap ∗
          PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef)) F :=
        (halloc_pcm.conseq (by
          show Dealloc bid szBV.toNat .heap ∗
              BlockInfo bid ⟨szBV.toNat, 16, .rw, .heap, base⟩ ∗
              PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef) ∗ pemp ⊢
              (Dealloc bid szBV.toNat .heap ∗
               PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef)) ∗
              BlockInfo bid ⟨szBV.toNat, 16, .rw, .heap, base⟩
          pcm_cancel)).drop_right
      have hPost : PCMSt m' (por ⌜Val.ptr bid 0 = .null⌝
          (pexists fun b => ⌜Val.ptr bid 0 = .ptr b 0⌝ ∗ PCMHeapBlock b szBV.toNat)) F := by
        refine halloc_drop.conseq ?_
        have hU : PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef) ⊢ Uninit bid 0 szBV.toNat :=
          pexists_intro _ (psep_pure_intro_left (by simp) (Entails.refl _))
        have hBlk : Dealloc bid szBV.toNat .heap ∗
            PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef) ⊢
            PCMHeapBlock bid szBV.toNat :=
          psep_mono_right hU
        refine hBlk.trans ?_
        refine (psep_pure_intro_left (rfl : Val.ptr bid 0 = .ptr bid 0) (Entails.refl _)).trans ?_
        exact (pexists_intro (Q := fun b : BlockId => ⌜Val.ptr bid 0 = .ptr b 0⌝ ∗ PCMHeapBlock b szBV.toNat)
          bid (Entails.refl _)).trans por_inr
      exact hk (.ptr bid 0) m' _ hPost trivial

/-! ## 4. Pointer `++` Rule on `StackSlot` (`incDec_ptr_stackSlot`) -/

/-- Pointer post/pre increment (`p++` / `++p`) on a `StackSlot` holding `.ptr bp (Int64.ofInt op)`
when `el` has `sizeofTy tags el = elSz`, `bp` is live with metadata `bmP`, and `op + elSz ≤ bmP.size`. -/
theorem incDec_ptr_stackSlot {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {op : IncDecOp} {b bp : BlockId} {oP elSz : Nat} {bmP : BlockMeta}
    {el lty : CTy} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : op = .preInc ∨ op = .postInc)
    (hunq : lty.unqual = .ptr el)
    (hnc : lty.isConst = false)
    (hszEl : sizeofTy prog.tags el = elSz)
    (hposEl : 0 < elSz)
    (hbound : oP + elSz ≤ bmP.size)
    (hlim : oP + elSz < ptrDiffLimit)
    (hnomod : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hlive : ∃ blkP, m.blocks bp = some blkP ∧ BlockMeta.ofBlock blkP = bmP)
    (hs : PCMSt m (StackSlot prog.tags b lty (.ptr bp (Int64.ofInt (oP : Int))) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b lty (.ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (match op with
          | .preInc | .preDec => .ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int))
          | _ => .ptr bp (Int64.ofInt (oP : Int))) lty) fs)
          ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os k) Φ := by
  have hread := PCMSt.read_stackSlot rfl hs
  obtain ⟨blkP, hbp, hbmP⟩ := hlive
  have hsz_eq : blkP.size = bmP.size := by rw [← hbmP]; rfl
  have hadd : evalPtrAdd cfg prog.tags m (.ptr bp (Int64.ofInt (oP : Int))) el 1 =
      some (.ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int))) := by
    unfold evalPtrAdd
    simp only [hbp, hszEl, show ((1 : Int) == 0) = false from rfl, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    rw [int64_ofNat_toInt (by omega)]
    have hmax : (1 : Int) * max 1 (elSz : Int) = (elSz : Int) := by omega
    have hcast : (oP : Int) + (elSz : Int) = ((oP + elSz : Nat) : Int) := by omega
    have hlo' : (0 : Int) ≤ ((oP + elSz : Nat) : Int) := by omega
    have hhi' : ((oP + elSz : Nat) : Int) ≤ (blkP.size : Int) := by omega
    simp only [hmax, hcast, hlo', hhi', decide_true, Bool.and_self, guard_true, pure, Pure.pure]
  have hbin : applyBinary cfg prog.tags m .add (.ptr bp (Int64.ofInt (oP : Int))) lty
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
      some (.ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int)), lty.unqual) := by
    unfold applyBinary
    have hisptr : lty.isPtr = true := by simp [CTy.isPtr, hunq]
    have hval : valAsInt? (.int .i32 (BitVec.ofInt 32 1)) = some (.i32, 1) := rfl
    simp only [hisptr, Bool.true_or, ↓reduceIte, hunq, hval, hadd, Option.map]
  have henc' : encodeTyped? lty.stripConst (.ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int))) =
      some (Mem.encodePtr bp (Int64.ofInt ((oP + elSz : Nat) : Int))) := by
    rw [← encodeTyped?_unqual, stripConst_unqual, hunq]; rfl
  obtain ⟨m', hwr, hs'⟩ := PCMSt.write_stackSlot hs rfl hnc henc'
  rcases hop with rfl | rfl
  · refine WP.of_exprPure ?_ (hk m' hs')
    unfold stepExprPure
    simp only [bind, Option.bind, pure, Pure.pure, hnomod, Bool.not_false, guard_true, hread, hbin, hwr]
  · refine WP.of_exprPure ?_ (hk m' hs')
    unfold stepExprPure
    simp only [bind, Option.bind, pure, Pure.pure, hnomod, Bool.not_false, guard_true, hread, hbin, hwr]

/-! ## 5. Zero-Length-Capable `memcpy`, Metadata-Preserving `malloc`, and `nghttp3_mem` Wrappers -/

/-- Zero-length `memcpy(dst, src, 0)` spec for live heap/stack blocks (via `Dealloc` + `BlockInfo`). -/
def ngMemcpyZeroSpec (szTy : CTy := .typedef "size_t" (.int .u64)) : PCMFnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), szTy]
  retTy := .ptr .void
  ghost := BlockId × Nat × Nat × AllocKind × BlockMeta × BlockId × Nat × Nat × AllocKind × BlockMeta
  pre := fun g args =>
    let (bd, od, szD, kD, bmD, bs, os_, szS, kS, bmS) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 0#64] ∧
      bmD.perm = .rw ∧ od ≤ bmD.size ∧ od < ptrDiffLimit ∧
      os_ ≤ bmS.size ∧ os_ < ptrDiffLimit⌝ ∗
    Dealloc bd szD kD ∗ BlockInfo bd bmD ∗ Dealloc bs szS kS ∗ BlockInfo bs bmS
  post := fun g _ rv =>
    let (bd, od, szD, kD, bmD, bs, _, szS, kS, bmS) := g
    ⌜rv = .ptr bd (Int64.ofInt (od : Int))⌝ ∗
    Dealloc bd szD kD ∗ BlockInfo bd bmD ∗ Dealloc bs szS kS ∗ BlockInfo bs bmS

theorem ngMemcpyZero_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {szTy : CTy}
    (hnfn : prog.fns "memcpy" = none)
    (hext : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out)
    (n : Nat) :
    PCMFnValid prog cfg ext n "memcpy" (ngMemcpyZeroSpec szTy) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre _ hk
  rcases g with ⟨bd, od, szD, kD, bmD, bs, os_, szS, kS, bmS⟩
  obtain ⟨⟨hargs, hrwD, hszD, hlimD, hszS, hlimS⟩, hs1⟩ := hpre.elim_pure_left
  subst hargs
  have hdisj : Libc.ptrDisjointOrEq bd (Int64.ofInt (od : Int)) bs (Int64.ofInt (os_ : Int)) 0 = true := by
    simp only [Libc.ptrDisjointOrEq, Bool.or_eq_true, decide_eq_true_eq]; omega
  have hblkD : ∃ blkD, m.blocks bd = some blkD ∧ BlockMeta.ofBlock blkD = bmD := by
    obtain ⟨h, ⟨h1, h2, hc1, rfl, rfl, h2_1, h2_2, hc2, rfl, rfl, _⟩, hcF, hv⟩ := hs1
    have hsub := ((Heaplet.ValidIn.op_iff hcF).mp hv).1
    obtain ⟨hv1, hv2⟩ := (Heaplet.ValidIn.op_iff hc1).mp hsub
    obtain ⟨blkD, hbD, _, _⟩ := hv1.2.2 bd szD kD (by simp [Heaplet.deallocOnly])
    have hv21 := ((Heaplet.ValidIn.op_iff hc2).mp hv2).1
    have hmetaD := (hv21.2.1 bd bmD (by simp [Heaplet.metaOnly])).2 blkD hbD
    exact ⟨blkD, hbD, hmetaD⟩
  have hblkS : ∃ blkS, m.blocks bs = some blkS ∧ BlockMeta.ofBlock blkS = bmS := by
    have hs1' : PCMSt m (Dealloc bs szS kS ∗ BlockInfo bs bmS ∗ (Dealloc bd szD kD ∗ BlockInfo bd bmD)) F :=
      hs1.conseq (by pcm_cancel)
    obtain ⟨h, ⟨h1, h2, hc1, rfl, rfl, h2_1, h2_2, hc2, rfl, rfl, _⟩, hcF, hv⟩ := hs1'
    have hsub := ((Heaplet.ValidIn.op_iff hcF).mp hv).1
    obtain ⟨hv1, hv2⟩ := (Heaplet.ValidIn.op_iff hc1).mp hsub
    obtain ⟨blkS, hbS, _, _⟩ := hv1.2.2 bs szS kS (by simp [Heaplet.deallocOnly])
    have hv21 := ((Heaplet.ValidIn.op_iff hc2).mp hv2).1
    have hmetaS := (hv21.2.1 bs bmS (by simp [Heaplet.metaOnly])).2 blkS hbS
    exact ⟨blkS, hbS, hmetaS⟩
  obtain ⟨blkD, hbD, hmetaD⟩ := hblkD
  obtain ⟨blkS, hbS, hmetaS⟩ := hblkS
  have hszS_eq : blkS.size = bmS.size := by rw [← hmetaS]; rfl
  have hszD_eq : blkD.size = bmD.size := by rw [← hmetaD]; rfl
  have hrwD_eq : blkD.perm = .rw := by rw [← hrwD, ← hmetaD]; rfl
  have hrd : m.readBytes bs (Int64.ofInt (os_ : Int)) 0 = some [] := by
    unfold Mem.readBytes
    have hinS : Mem.inBounds blkS (Int64.ofInt (os_ : Int)) 0 = true := by
      rw [inBounds_iff, int64_ofNat_toInt (by omega)]
      exact ⟨by omega, by simp [hszS_eq]; omega⟩
    simp [hbS, hinS]
  have hwr : m.writeBytes bd (Int64.ofInt (od : Int)) [] = some m := by
    unfold Mem.writeBytes
    have hinD : Mem.inBounds blkD (Int64.ofInt (od : Int)) 0 = true := by
      rw [inBounds_iff, int64_ofNat_toInt (by omega)]
      exact ⟨by omega, by simp [hszD_eq]; omega⟩
    have hperm : (blkD.perm == .rw) = true := by rw [hrwD_eq]; rfl
    split
    · next hnone => rw [hbD] at hnone; cases hnone
    · next blk hsome =>
      rw [hbD] at hsome; injection hsome with hblk; subst hblk
      simp only [hperm, List.length_nil, hinD, Bool.and_self, ↓reduceIte]
      congr 1
      cases m with
      | mk blocks nextBlock fresh =>
        congr 1
        funext x
        by_cases hxb : x = bd
        · subst hxb
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only at hbD
          rw [hbD]
          congr 1
          cases blkD; congr 1; funext i
          have hfalse : ¬((Int64.ofInt (od : Int)).toInt.toNat ≤ i ∧ i < (Int64.ofInt (od : Int)).toInt.toNat + 0) := by omega
          simp only [hfalse, ↓reduceIte]
        · simp [beq_false_of_ne hxb]
  have hok_wit : Libc.ExtOk "memcpy"
      [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 0#64] m os
      (.ptr bd (Int64.ofInt (od : Int))) m os :=
    Libc.ExtOk.memcpy_ok bd bs (Int64.ofInt (od : Int)) (Int64.ofInt (os_ : Int)) 0 [] m m os hdisj hrd hwr
  refine WP.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub; rw [hext] at hub; exact hub ⟨_, _, _, hok_wit⟩
  · intro rv m' os' he
    rw [hext] at he
    obtain ⟨bd', bs', od', os', n', bs_read, hargs', rfl, rfl, _, hrd', hwr'⟩ := extOk_memcpy_inv he
    injection hargs' with ha1 ha23; injection ha1 with hbd' hod'
    injection ha23 with ha2 ha34; injection ha2 with hbs' hos'
    injection ha34 with ha3; injection ha3 with _ hn_bv
    subst hbd' hod' hbs' hos'
    have hlt_n' : n' < 2 ^ 64 := by
      unfold Mem.readBytes at hrd'
      cases hmb : m.blocks bs with
      | none => rw [hmb] at hrd'; cases hrd'
      | some blk' =>
        rw [hmb] at hrd'
        by_cases hin' : Mem.inBounds blk' (Int64.ofInt (os_ : Int)) n' = true
        · have hsz' := (inBounds_iff.mp hin').2
          have := blk'.sizeLt; rw [ptrDiffLimit_val] at this; omega
        · simp only [hin', Bool.false_eq_true, guard, ↓reduceIte, bind, Option.bind] at hrd'; cases hrd'
    have hn0 : n' = 0 := by
      have h1 : (BitVec.ofNat 64 n').toNat = (BitVec.ofNat 64 0).toNat := congrArg BitVec.toNat hn_bv.symm
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_n'] using h1
    subst hn0
    rw [hrd] at hrd'; injection hrd' with hbs_eq; subst hbs_eq
    rw [hwr] at hwr'; injection hwr' with hm_eq; subst hm_eq
    exact hk (.ptr bd (Int64.ofInt (od : Int))) m _ (hs1.intro_pure_left rfl) trivial

/-- Metadata-preserving `malloc` spec returning `Dealloc b sz .heap ∗ BlockInfo b bm ∗ Uninit b 0 sz`. -/
def ngMallocMetaSpec (szTy : CTy := .typedef "size_t" (.int .u64)) : PCMFnSpec where
  paramTys := [szTy]
  retTy := .ptr .void
  ghost := BitVec 64
  pre := fun szBV args => ⌜args = [.int .u64 szBV]⌝
  post := fun szBV _ rv =>
    por ⌜rv = .null⌝
      (pexists fun b => pexists fun bm =>
        ⌜rv = .ptr b 0 ∧ bm.perm = .rw ∧ bm.size = szBV.toNat ∧ bm.kind = .heap ∧
          bm.baseAddr.toNat % 16 = 0 ∧ szBV.toNat < ptrDiffLimit⌝ ∗
        Dealloc b szBV.toNat .heap ∗ BlockInfo b bm ∗ Uninit b 0 szBV.toNat)

theorem ngMallocMeta_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {szTy : CTy}
    (hnfn : prog.fns "malloc" = none)
    (hext : ∀ args m os out, ext "malloc" args m os out ↔ Libc.ExtStep "malloc" args m os out)
    (n : Nat) :
    PCMFnValid prog cfg ext n "malloc" (ngMallocMetaSpec szTy) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre _ hk
  let szBV : BitVec 64 := g
  obtain ⟨hargs, hsEmp⟩ := hpre.elim_pure_only
  subst hargs
  have hok_null : Libc.ExtOk "malloc" [.int .u64 szBV] m os .null m os := by
    have heq : BitVec.ofNat 64 szBV.toNat = szBV := by simp
    simpa [heq] using Libc.ExtOk.malloc_null szBV.toNat m os
  refine WP.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hub; rw [hext] at hub; exact hub ⟨_, _, _, hok_null⟩
  · intro rv m' os' he
    rw [hext] at he
    obtain ⟨rfl, hmal⟩ := extOk_malloc_inv he
    rcases hmal with ⟨_, _, rfl, rfl⟩ | ⟨sz, hsz, base, hba, bid, ha_eq, rfl, halloc⟩
    · exact hk .null _ _ ((hsEmp.intro_pure_only rfl).conseq por_inl) trivial
    · injection ha_eq with ha1; injection ha1 with _ hn_bv
      have hsz_eq : sz = szBV.toNat := by
        have h1 : (BitVec.ofNat 64 sz).toNat = szBV.toNat := congrArg BitVec.toNat hn_bv.symm
        have hlt : sz < 2 ^ 64 := Nat.lt_trans hsz (by rw [ptrDiffLimit_val]; decide)
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h1
      subst hsz_eq
      have halloc_pcm := PCMSt.alloc hsEmp szBV.toNat 16 .rw .heap base (fun _ => .undef) hsz (by decide) hba
      dsimp only at halloc_pcm
      rw [halloc] at halloc_pcm
      let bm : BlockMeta := ⟨szBV.toNat, 16, .rw, .heap, base⟩
      refine hk (.ptr bid 0) m' _ (halloc_pcm.conseq ?_) trivial
      have hU : PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef) ⊢ Uninit bid 0 szBV.toNat :=
        pexists_intro _ (psep_pure_intro_left (by simp) (Entails.refl _))
      have hBody : Dealloc bid szBV.toNat .heap ∗ BlockInfo bid bm ∗
          PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef) ∗ pemp ⊢
          Dealloc bid szBV.toNat .heap ∗ BlockInfo bid bm ∗ Uninit bid 0 szBV.toNat :=
        (by pcm_cancel : Dealloc bid szBV.toNat .heap ∗ BlockInfo bid bm ∗
            PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef) ∗ pemp ⊢
          Dealloc bid szBV.toNat .heap ∗ BlockInfo bid bm ∗
            PointsToRaw bid 0 Frac.full ((List.range szBV.toNat).map fun _ => .undef)).trans
          (psep_mono_right (psep_mono_right hU))
      have hp : Val.ptr bid 0 = .ptr bid 0 ∧ bm.perm = .rw ∧ bm.size = szBV.toNat ∧ bm.kind = .heap ∧
          bm.baseAddr.toNat % 16 = 0 ∧ szBV.toNat < ptrDiffLimit := ⟨rfl, rfl, rfl, rfl, hba, hsz⟩
      refine (hBody.trans (psep_pure_intro_left hp (Entails.refl _))).trans ?_
      refine Entails.trans ?_ por_inr
      refine pexists_intro bid ?_
      exact pexists_intro bm (Entails.refl _)

/-- Type of `struct nghttp3_mem` typedef. -/
abbrev ngMemTy : CTy := .typedef "nghttp3_mem" (.structTy "nghttp3_mem")

/-- Compositional PCM spec for `nghttp3_mem_malloc(mem, size)` parameterized by a read-only allocator predicate. -/
def ngMemMallocSpec (memPred : BlockId → Nat → PProp)
    (szTy : CTy := .typedef "size_t" (.int .u64)) : PCMFnSpec where
  paramTys := [.ptr (.const_ ngMemTy), szTy]
  retTy := .ptr .void
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (mb, mo, szBV) := g
    ⌜args = [.ptr mb (Int64.ofInt (mo : Int)), .int .u64 szBV]⌝ ∗ memPred mb mo
  post := fun g _ rv =>
    let (mb, mo, szBV) := g
    memPred mb mo ∗
    (por ⌜rv = .null⌝
      (pexists fun b => pexists fun bm =>
        ⌜rv = .ptr b 0 ∧ bm.perm = .rw ∧ bm.size = szBV.toNat ∧ bm.kind = .heap ∧
          bm.baseAddr.toNat % 16 = 0 ∧ szBV.toNat < ptrDiffLimit⌝ ∗
        Dealloc b szBV.toNat .heap ∗ BlockInfo b bm ∗ Uninit b 0 szBV.toNat))

/-- Compositional PCM spec for `nghttp3_mem_free(mem, ptr)` parameterized by a read-only allocator predicate. -/
def ngMemFreeSpec (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr (.const_ ngMemTy), .ptr .void]
  retTy := .void
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    let (mb, mo, p, bufB, sz) := g
    ⌜args = [.ptr mb (Int64.ofInt (mo : Int)), p]⌝ ∗ memPred mb mo ∗
    (por ⌜p = .null⌝ (⌜p = .ptr bufB 0⌝ ∗ Dealloc bufB sz .heap ∗ Uninit bufB 0 sz))
  post := fun g _ rv =>
    let (mb, mo, _, _, _) := g
    ⌜rv = .void⌝ ∗ memPred mb mo

/-! ## 6. Shared `Goal.safety` Bridge Lemmas (Wave 7) -/

theorem int64_ofInt_toInt_toNat {x : Int64} (h : 0 ≤ x.toInt) :
    Int64.ofInt (x.toInt.toNat : Int) = x := by
  rw [Int.toNat_of_nonneg h]
  rcases x with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2; exact BitVec.ofInt_toInt

theorem wp_of_callState_void {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {env : Env} {m : Mem} {os : OSState}
    {g : S.ghost} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop .void)))
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hs : PCMSt m (S.pre g args) F)
    (hpreOS : S.preOS g args os)
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' → Φ .void m' os') :
    WP prog cfg ext n s Φ := by
  refine WP.call g hd hValid hsig hco (hs.conseq (psep_emp_right _).mpr) hpreOS ?_
  intro rv m' os' hsPost hpostOS
  have hΦ := hk rv m' os' (hsPost.conseq (psep_emp_right _).mp) hpostOS
  have hfs : m'.freeStack [] = m' := freeStack_nil m'
  refine WP.of_det (s' := .returned .void m' os') ?_ (WP.ret hΦ)
  unfold stepDet; simp [Cont.topRetTy, CTy.isVoid, CTy.unqual, unwindReturn, hfs]

theorem wp_of_callState_ret {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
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

/-- Byte-granular separation version of `of_frameHalf_full_and_half`: works even when `b1 = b2`
at non-overlapping offsets (`SeparatedSlices (.ptr b1 off1) n1 (.ptr b2 off2) n2`). -/
theorem of_frameHalf_sep_full_and_half {m : Mem} {allowed : BlockSet}
    {b1 b2 : BlockId} {blk1 : Block} {off1 : Int64} {n1 : Nat} {off2 : Int64} {n2 : Nat} {bs2 : List MemByte}
    (hsep : Nghttp3.Spec.SeparatedSlices (.ptr b1 off1) n1 (.ptr b2 off2) n2)
    (hall1 : allowed b1) (hb1 : m.blocks b1 = some blk1)
    (hlo1 : 0 ≤ off1.toInt) (hhi1 : off1.toInt.toNat + n1 ≤ blk1.size)
    (hr2 : m.readBytes b2 off2 n2 = some bs2) :
    ∃ blk2, m.blocks b2 = some blk2 ∧ 0 ≤ off2.toInt ∧ off2.toInt.toNat + n2 ≤ blk2.size ∧
      bs2.length = n2 ∧
      PCMSt m (BlockInfo b1 (BlockMeta.ofBlock blk1) ∗ Uninit b1 off1.toInt.toNat n1 ∗
               BlockInfo b2 (BlockMeta.ofBlock blk2) ∗ PointsToRaw b2 off2.toInt.toNat Frac.half bs2)
        (frameHalfPCM m allowed) := by
  obtain ⟨blk2, hb2, hlo2, hhi2, hlen2, hs2⟩ := of_frameHalf_readBytes (allowed := allowed) hr2
  refine ⟨blk2, hb2, hlo2, hhi2, hlen2, ?_⟩
  obtain ⟨h2, hP2, hc2F, hv2F⟩ := hs2
  let o1 := off1.toInt.toNat
  let o2 := off2.toInt.toNat
  let bs1 := (List.range n1).map fun i => blk1.bytes (o1 + i)
  have hlen1 : bs1.length = n1 := by simp [bs1]
  let h1 := Heaplet.bytesSlice b1 o1 Frac.full bs1
  have h2_eq : h2 = Heaplet.op (Heaplet.metaOnly b2 (BlockMeta.ofBlock blk2))
      (Heaplet.bytesSlice b2 o2 Frac.half bs2) := by
    obtain ⟨ha, hb_, _, rfl, rfl, rfl⟩ := hP2; rfl
  have hc12 : Heaplet.Compat h1 h2 := by
    rw [h2_eq]
    refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [h1, Heaplet.bytesSlice, hlen1] at e1
    split at e1
    · next hc1 =>
      obtain ⟨rfl, hlo1', hhi1'⟩ := hc1
      simp only [Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice, hlen2] at e2
      split at e2
      · next hc2 =>
        obtain ⟨hbeq, hlo2', hhi2'⟩ := hc2
        subst hbeq
        dsimp only [Nghttp3.Spec.SeparatedSlices] at hsep
        rcases hsep with h0 | h0 | hne | hle1 | hle2
        · omega
        · omega
        · exact absurd rfl hne
        · omega
        · omega
      · cases e2
    · cases e1
  have hc_op : Heaplet.Compat (Heaplet.op h1 h2) (frameHalfPCM m allowed) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op] at e1
      cases eh1 : h1.bytes (x, i) with
      | none =>
        rw [eh1] at e1
        exact hc2F.1 (x, i) q1 v1 q2 v2 e1 e2
      | some pv1 =>
        simp only [h1, Heaplet.bytesSlice] at eh1
        split at eh1
        · next hcond =>
          obtain ⟨rfl, _, _⟩ := hcond
          simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall1] at e2
        · cases eh1
    · intro x bm1 bm2 e1 e2
      simp only [Heaplet.op, h1, Heaplet.bytesSlice] at e1
      exact hc2F.2.1 x bm1 bm2 e1 e2
    · intro x
      rcases hc2F.2.2 x with hh2 | hF
      · exact Or.inl (by simp [Heaplet.op, h1, Heaplet.bytesSlice, hh2])
      · exact Or.inr hF
  have hv1 : Heaplet.ValidIn m h1 := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v e
    simp only [h1, Heaplet.bytesSlice, hlen1] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo', hhi'⟩ := hcond
      injection e with hqv; simp only [Prod.mk.injEq] at hqv
      obtain ⟨_, hv'⟩ := hqv
      refine ⟨blk1, hb1, by omega, ?_⟩
      rw [← hv']; simp only [bs1, List.getElem_map, List.getElem_range]; congr 1; omega
    · cases e
  have hs_u : PCMSt m (Uninit b1 o1 n1 ∗ (BlockInfo b2 (BlockMeta.ofBlock blk2) ∗
      PointsToRaw b2 o2 Frac.half bs2)) (frameHalfPCM m allowed) := by
    refine ⟨Heaplet.op h1 h2, ⟨h1, h2, hc12, rfl,
      ⟨bs1, ⟨Heaplet.empty, h1, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨hlen1, rfl⟩, rfl⟩⟩, hP2⟩,
      hc_op, ?_⟩
    rw [Heaplet.ValidIn.op_iff hc_op, Heaplet.ValidIn.op_iff hc12]
    exact ⟨⟨hv1, ((Heaplet.ValidIn.op_iff hc2F).mp hv2F).1⟩, ((Heaplet.ValidIn.op_iff hc2F).mp hv2F).2⟩
  exact (add_blockInfo_frameHalf hb1 hs_u).conseq (by pcm_cancel)

/-- Adequacy for allocating calls whose `allowed` block set permits fresh blocks `(m0.blocks b).isNone`. -/
theorem adequacy_frameHalf_alloc_call {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 : RunState} {f : String} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m0 : Mem} {os0 : OSState} {rt : CTy}
    {allowed : BlockSet} {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop rt)))
    (hoobExt : ExtOOBPreserved ext)
    (hfresh : ∀ b, m0.blocks b = none → allowed b)
    (hwp : ∀ n, WP prog cfg ext n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg ext s0 ∧
    ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  have hm0 : stateMem s0 = some m0 := by
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd
    rfl
  obtain ⟨hsafe, hpost⟩ := WP.adequacy hwp
  refine ⟨hsafe, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsPCM, hP⟩ := hpost rv m' os' hstar
  have hoob := star_oob_preserved hoobExt hstar hm0 rfl
  have hnew : ∀ b blk, m0.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
      blk.kind = .global ∧ blk.perm = .ro := fun b _ hnone _ hna =>
    False.elim (hna (hfresh b hnone))
  exact ⟨hsPCM, hP, framePreserved_half hsPCM hoob hnew⟩

/-- Add a full owned block (`Dealloc b blk.size blk.kind ∗ BlockInfo b bm ∗ PointsToRaw b 0 full bs`)
on an `allowed` block `b` disjoint from all bytes/dealloc already held in `P`. -/
theorem add_dealloc_fullBlock_frameHalf {m : Mem} {allowed : BlockSet} {b : BlockId} {blk : Block}
    {P : PProp} (hall : allowed b) (hb : m.blocks b = some blk)
    (hs : PCMSt m P (frameHalfPCM m allowed))
    (hdisj : ∀ h, P h → (∀ o, h.bytes (b, o) = none) ∧ h.dealloc b = none) :
    let bs := (List.range blk.size).map fun i => blk.bytes i
    bs.length = blk.size ∧
    PCMSt m (Dealloc b blk.size blk.kind ∗ BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b 0 Frac.full bs ∗ P) (frameHalfPCM m allowed) := by
  let bs := (List.range blk.size).map fun i => blk.bytes i
  have hlen : bs.length = blk.size := by simp [bs]
  refine ⟨hlen, ?_⟩
  obtain ⟨h, hP, hcF, hvF⟩ := hs
  have hv_all := (Heaplet.ValidIn.op_iff hcF).mp hvF
  have ⟨hnoB, hnoD⟩ := hdisj h hP
  let hd := Heaplet.deallocOnly b blk.size blk.kind
  let hbS := Heaplet.bytesSlice b 0 Frac.full bs
  have hcd : Heaplet.Compat hd hbS := by
    refine ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ e _ => by cases e), fun _ => Or.inr rfl⟩
  have hcdb : Heaplet.Compat (Heaplet.op hd hbS) h := by
    refine ⟨?_, (fun _ _ _ e _ => by cases e), ?_⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op, hd, Heaplet.deallocOnly, hbS, Heaplet.bytesSlice, hlen] at e1
      split at e1
      · next hc1 => obtain ⟨rfl, _, _⟩ := hc1; rw [hnoB i] at e2; cases e2
      · cases e1
    · intro x
      by_cases hx : x = b
      · subst hx; exact Or.inr hnoD
      · exact Or.inl (by simp [Heaplet.op, hd, Heaplet.deallocOnly, hbS, Heaplet.bytesSlice, hx])
  have hc_op : Heaplet.Compat (Heaplet.op (Heaplet.op hd hbS) h) (frameHalfPCM m allowed) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op, hd, Heaplet.deallocOnly] at e1
      cases ebs : hbS.bytes (x, i) with
      | none => rw [ebs] at e1; exact hcF.1 (x, i) q1 v1 q2 v2 e1 e2
      | some pv1 =>
        simp only [hbS, Heaplet.bytesSlice] at ebs
        split at ebs
        · next hc1 => obtain ⟨rfl, _, _⟩ := hc1; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
        · cases ebs
    · intro x bm1 bm2 e1 e2
      simp only [Heaplet.op, hd, Heaplet.deallocOnly, hbS, Heaplet.bytesSlice] at e1
      exact hcF.2.1 x bm1 bm2 e1 e2
    · intro x
      by_cases hx : x = b
      · subst hx; exact Or.inr (by simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall])
      · rcases hcF.2.2 x with hh | hF
        · exact Or.inl (by simp [Heaplet.op, hd, Heaplet.deallocOnly, hbS, Heaplet.bytesSlice, hx, hh])
        · exact Or.inr hF
  have hvd : Heaplet.ValidIn m hd := by
    refine ⟨(fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e), ?_⟩
    intro x sz k e
    simp only [hd, Heaplet.deallocOnly] at e
    split at e
    · next hxb => subst hxb; injection e with hsk; simp only [Prod.mk.injEq] at hsk; obtain ⟨rfl, rfl⟩ := hsk; exact ⟨blk, hb, rfl, rfl⟩
    · cases e
  have hvbs : Heaplet.ValidIn m hbS := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v e
    simp only [hbS, Heaplet.bytesSlice, hlen] at e
    split at e
    · next hc1 =>
      obtain ⟨rfl, _, hhi⟩ := hc1
      injection e with hqv; simp only [Prod.mk.injEq] at hqv; obtain ⟨_, hv'⟩ := hqv
      refine ⟨blk, hb, by omega, ?_⟩
      rw [← hv']; simp only [bs, List.getElem_map, List.getElem_range, Nat.sub_zero]
    · cases e
  have hs1 : PCMSt m ((Dealloc b blk.size blk.kind ∗ PointsToRaw b 0 Frac.full bs) ∗ P) (frameHalfPCM m allowed) := by
    refine ⟨Heaplet.op (Heaplet.op hd hbS) h, ⟨Heaplet.op hd hbS, h, hcdb, rfl, ⟨hd, hbS, hcd, rfl, rfl, rfl⟩, hP⟩, hc_op, ?_⟩
    rw [Heaplet.ValidIn.op_iff hc_op, Heaplet.ValidIn.op_iff hcdb, Heaplet.ValidIn.op_iff hcd]
    exact ⟨⟨⟨hvd, hvbs⟩, hv_all.1⟩, hv_all.2⟩
  exact (add_blockInfo_frameHalf hb hs1).conseq (by pcm_cancel)

/-- Build `BlockInfo b bm ∗ PointsToRaw b o Frac.full slice` on an `allowed` block `b`. -/
theorem of_frameHalf_fullBytes {m : Mem} {allowed : BlockSet} {b : BlockId} {blk : Block}
    {o n : Nat} (hall : allowed b) (hb : m.blocks b = some blk) (hhi : o + n ≤ blk.size) :
    PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b o Frac.full ((List.range n).map fun i => blk.bytes (o + i)))
      (frameHalfPCM m allowed) := by
  refine add_blockInfo_frameHalf hb ?_
  let bs := (List.range n).map fun i => blk.bytes (o + i)
  have hlen : bs.length = n := by simp [bs]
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
    intro x i q v e
    simp only [h, Heaplet.bytesSlice, hlen] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo', hhi'⟩ := hcond
      injection e with hqv; obtain ⟨_, hv'⟩ := Prod.mk.inj hqv
      refine ⟨blk, hb, by omega, ?_⟩
      rw [← hv']; simp only [bs, List.getElem_map, List.getElem_range]; congr 1; omega
    · cases e
  exact ⟨h, rfl, hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩

/-- Split a concrete byte slice `((List.range (a + b)).map f)` at `a` into `PointsToRaw ... a ∗ PointsToRaw ... b`. -/
theorem pointsToRaw_split_range (blk : Block) (bid : BlockId) (o a b : Nat) (q : Frac) :
    PointsToRaw bid o q ((List.range (a + b)).map fun i => blk.bytes (o + i)) ⊢
    PointsToRaw bid o q ((List.range a).map fun i => blk.bytes (o + i)) ∗
    PointsToRaw bid (o + a) q ((List.range b).map fun i => blk.bytes (o + a + i)) := by
  have heq : (List.range (a + b)).map (fun i => blk.bytes (o + i)) =
      ((List.range a).map fun i => blk.bytes (o + i)) ++
      ((List.range b).map fun i => blk.bytes (o + a + i)) := by
    rw [List.range_add, List.map_append, List.map_map]
    congr 1; apply List.map_congr_left; intro i _; dsimp; congr 1; omega
  rw [heq]
  have h := (PointsToRaw_append bid o q ((List.range a).map fun i => blk.bytes (o + i))
    ((List.range b).map fun i => blk.bytes (o + a + i))).mp
  simpa using h

/-- Upgrade concrete `BlockInfo b bm ∗ PointsToRaw b o full slice` into `PointsToRW` via `Sem.readVal`. -/
theorem pointsToRW_of_concrete_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} {ty : CTy} {v : Val}
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hval : SepLogic.PCM.ContractBridge.isValueTy ty = true)
    (hlim : o < ptrDiffLimit)
    (hrd : Sem.readVal tags m b (Int64.ofInt (o : Int)) ty = some v) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗
      PointsToRaw b o Frac.full ((List.range (sizeofTy tags ty)).map fun i => blk.bytes (o + i)) ⊢
    PointsToRW tags b o ty v := by
  obtain ⟨blk', bs, hb', hrb, hal, henc⟩ := SepLogic.PCM.ContractBridge.encodeTyped?_of_readVal hval hrd
  rw [hb, Option.some.injEq] at hb'; subst hb'
  have hoInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt hlim
  have hlen : bs.length = sizeofTy tags ty := (encodeTyped?_length tags henc).1
  unfold Mem.readBytes at hrb
  rw [hb] at hrb; simp only [bind, Option.bind] at hrb
  cases hin : Mem.inBounds blk (Int64.ofInt (o : Int)) (sizeofTy tags ty) with
  | false => simp [hin, guard, Alternative.failure] at hrb
  | true =>
    simp only [hin, guard_true, pure, Pure.pure, Option.some.injEq] at hrb
    have ⟨_, hhi⟩ := inBounds_iff.mp hin
    rw [hoInt, Int.toNat_natCast] at hhi hrb
    have halNat : (blk.baseAddr.toNat + o) % alignofTy tags ty = 0 := by
      unfold Mem.isAligned at hal
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
      rw [hoInt, Int.toNat_natCast] at hal; exact hal.2
    rw [hrb]
    unfold PointsToRW PointsTo
    refine pexists_intro (BlockMeta.ofBlock blk) ?_
    refine psep_pure_intro_left hrw ?_
    refine (psep_mono_left (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk)))).trans ?_
    refine (psep_assoc _ _ _).mp.trans (psep_mono_right ?_)
    refine pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs ?_)
    exact psep_pure_intro_left ⟨henc, halNat, by dsimp [BlockMeta.ofBlock]; omega⟩ (Entails.refl _)

/-- Build `PointsToAny tags b o ty` from `BlockInfo b bm ∗ Uninit b o (sizeofTy tags ty)`. -/
theorem pointsToAny_of_blockInfo_uninit {tags : TypeEnv} {b : BlockId} {bm : BlockMeta}
    {o : Nat} {ty : CTy}
    (hrw : bm.perm = .rw) (hal : (bm.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hhi : o + sizeofTy tags ty ≤ bm.size) :
    BlockInfo b bm ∗ Uninit b o (sizeofTy tags ty) ⊢ PointsToAny tags b o ty :=
  pexists_intro bm (psep_pure_intro_left ⟨hrw, hal, hhi⟩ (Entails.refl _))

/-- Upgrade `PointsToRW` into `readField?` equality in `m'`. -/
theorem readField_of_pointsToRW {tags : TypeEnv} {m' : Mem} {b : BlockId} {o foff : Nat}
    {st fld : String} {fty : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hlim : o + foff < ptrDiffLimit)
    (hs : PCMSt m' (PointsToRW tags b (o + foff) fty v ∗ R) F) :
    readField? tags m' (.ptr b (Int64.ofInt (o : Int))) st fld = some v := by
  have hrd : readVal tags m' b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readPointsToRW rfl hs
  unfold readField?
  simp only [hfl, bind, Option.bind]
  rw [int64_ofNat_toInt (by omega), ← Int.natCast_add]
  exact hrd

end Nghttp3.Proof.PCM
