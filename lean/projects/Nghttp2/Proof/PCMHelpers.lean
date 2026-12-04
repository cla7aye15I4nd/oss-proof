import Nghttp2.Proof.Init
import SepLogic.PCM
import VCGen.Call

/-!
# Reusable `SepLogic.PCM` Infrastructure for `Nghttp2` (`Nghttp2.Proof.PCMHelpers`)

Provides:
1. Restricted libc handlers (`ng2ExtNoAlloc`, `ng2Ext`) with `ExtOOBPreserved`,
   `ExtNewBlocksOk`, and bidirectional trace/safety/termination lifting to `Libc.ExtStep`.
2. Fractional frame adequacy (`frameHalfPCM`, `framePreserved_half`,
   `framePreserved_half_allocWrites`, `adequacy_frameHalf_call`,
   `adequacy_frameHalf_call_allocWrites`) + `GlobalsKept` bridges + `wp_of_callState_{void,val}`.
3. Exact `Sem.readVal` ↔ `encodeTyped?` roundtrip (`readVal_to_raw`) and multi-slice
   disjoint field extraction (`of_frameHalf_disjoint_slices`, `of_frameHalf_field_{any,rw,half}`,
   `of_frameHalf_fields2_rw_any`, `of_frameHalf_fields3_rw_any_any`, `of_frameHalf_fields2_half`,
   `of_frameHalf_fields4_rw`).
4. Verified `PCMFnValid` for libc `free` (`ng2Free_valid`) and `calloc` (`extOk_calloc_inv`).
-/

namespace Nghttp2.Proof.PCM

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM Nghttp2.Spec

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
  | printf_zero _ hp | printf_ok _ hp => subst hfn; simp at hp
  | lseek_ok _ hl => subst hfn; simp at hl
  | _ => simp at hfn

theorem extOk_memset_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "memset" args m os ret m' os') :
    ∃ bd od c n,
      args = [.ptr bd od, .int .i32 c, .int .u64 (BitVec.ofNat 64 n)] ∧
      ret = .ptr bd od ∧ os' = os ∧
      m.writeBytes bd od (List.replicate n (.byte (UInt8.ofNat (c.toNat % 256)))) = some m' := by
  generalize hfn : "memset" = fn at h
  cases h with
  | memset_ok bd od c n _ _ _ hwr => exact ⟨bd, od, c, n, rfl, rfl, rfl, hwr⟩
  | printf_zero _ hp | printf_ok _ hp => subst hfn; simp at hp
  | lseek_ok _ hl => subst hfn; simp at hl
  | _ => simp at hfn

theorem extOk_free_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "free" args m os ret m' os') :
    ret = .void ∧ os' = os ∧
      ((args = [.null] ∧ m' = m) ∨ ∃ b, args = [.ptr b 0] ∧ m.free b = some m') := by
  generalize hfn : "free" = fn at h
  cases h with
  | free_null => exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | free_ok b _ _ _ hf => exact ⟨rfl, rfl, Or.inr ⟨b, rfl, hf⟩⟩
  | printf_zero _ hp | printf_ok _ hp => subst hfn; simp at hp
  | lseek_ok _ hl => subst hfn; simp at hl
  | _ => simp at hfn

theorem extOk_calloc_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "calloc" args m os ret m' os') :
    os' = os ∧
      ((∃ k n, args = [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] ∧
          ret = .null ∧ m' = m) ∨
       (∃ k n hsz base hba bid,
          args = [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] ∧
          ret = .ptr bid 0 ∧
          m.alloc (k * n) 16 .rw .heap base (fun _ => .byte 0) hsz (by decide) hba = (bid, m'))) := by
  generalize hfn : "calloc" = fn at h
  cases h with
  | calloc_null k n => exact ⟨rfl, Or.inl ⟨k, n, rfl, rfl, rfl⟩⟩
  | calloc_ok k n hsz base hba _ _ bid _ halloc =>
    exact ⟨rfl, Or.inr ⟨k, n, hsz, base, hba, bid, rfl, rfl, halloc⟩⟩
  | printf_zero _ hp | printf_ok _ hp => subst hfn; simp at hp
  | lseek_ok _ hl => subst hfn; simp at hl
  | _ => simp at hfn

theorem extOk_memcmp_inv {args : List Val} {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "memcmp" args m os ret m' os') :
    ∃ b1 b2 o1 o2 n raw1 raw2 bs1 bs2,
      args = [.ptr b1 o1, .ptr b2 o2, .int .u64 (BitVec.ofNat 64 n)] ∧
      ret = .int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt) ∧
      m' = m ∧ os' = os ∧
      m.readBytes b1 o1 n = some raw1 ∧ Libc.allConcreteBytes raw1 = some bs1 ∧
      m.readBytes b2 o2 n = some raw2 ∧ Libc.allConcreteBytes raw2 = some bs2 := by
  generalize hfn : "memcmp" = fn at h
  cases h with
  | memcmp_ok b1 b2 o1 o2 n raw1 raw2 bs1 bs2 _ _ hr1 hc1 hr2 hc2 =>
    exact ⟨b1, b2, o1, o2, n, raw1, raw2, bs1, bs2, rfl, rfl, rfl, rfl, hr1, hc1, hr2, hc2⟩
  | printf_zero _ hp | printf_ok _ hp => subst hfn; simp at hp
  | lseek_ok _ hl => subst hfn; simp at hl
  | _ => simp at hfn

def ng2ExtNoAlloc : ExtHandler :=
  restrictExt Libc.ExtStep ["memcpy", "memset", "memcmp", "free"]

def ng2Ext : ExtHandler :=
  restrictExt Libc.ExtStep ["memcpy", "memset", "memcmp", "free", "calloc"]

theorem libcExtStep_total : ∀ sym args m os, ∃ out, Libc.ExtStep sym args m os out := by
  intro sym args m os
  by_cases h : ∃ ret m' os', Libc.ExtOk sym args m os ret m' os'
  · obtain ⟨ret, m', os', hok⟩ := h
    exact ⟨.ok ret m' os', hok⟩
  · exact ⟨.ub, h⟩

theorem ng2ExtNoAlloc_oob : ExtOOBPreserved ng2ExtNoAlloc := by
  intro sym args m os ret m' os' hok
  by_cases hmem : sym ∈ (["memcpy", "memset", "memcmp", "free"] : List String)
  · rw [ng2ExtNoAlloc, restrictExt_mem Libc.ExtStep _ hmem] at hok
    change Libc.ExtOk sym args m os ret m' os' at hok
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hwr⟩ := extOk_memcpy_inv hok
      exact MemOOBPreserved.of_writeBytes hwr
    · obtain ⟨_, _, _, _, _, _, _, hwr⟩ := extOk_memset_inv hok
      exact MemOOBPreserved.of_writeBytes hwr
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _⟩ := extOk_memcmp_inv hok
      exact MemOOBPreserved.refl _
    · obtain ⟨_, _, hfree⟩ := extOk_free_inv hok
      rcases hfree with ⟨_, rfl⟩ | ⟨_, _, hf⟩
      · exact MemOOBPreserved.refl _
      · exact MemOOBPreserved.of_free hf
  · simp [ng2ExtNoAlloc, restrictExt, hmem] at hok

theorem ng2Ext_oob : ExtOOBPreserved ng2Ext := by
  intro sym args m os ret m' os' hok
  by_cases hmem : sym ∈ (["memcpy", "memset", "memcmp", "free", "calloc"] : List String)
  · rw [ng2Ext, restrictExt_mem Libc.ExtStep _ hmem] at hok
    change Libc.ExtOk sym args m os ret m' os' at hok
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hwr⟩ := extOk_memcpy_inv hok
      exact MemOOBPreserved.of_writeBytes hwr
    · obtain ⟨_, _, _, _, _, _, _, hwr⟩ := extOk_memset_inv hok
      exact MemOOBPreserved.of_writeBytes hwr
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _⟩ := extOk_memcmp_inv hok
      exact MemOOBPreserved.refl _
    · obtain ⟨_, _, hfree⟩ := extOk_free_inv hok
      rcases hfree with ⟨_, rfl⟩ | ⟨_, _, hf⟩
      · exact MemOOBPreserved.refl _
      · exact MemOOBPreserved.of_free hf
    · obtain ⟨_, hcal⟩ := extOk_calloc_inv hok
      rcases hcal with ⟨_, _, _, _, rfl⟩ | ⟨k, n, hsz, base, hba, _, _, _, halloc⟩
      · exact MemOOBPreserved.refl _
      · have h := MemOOBPreserved.of_alloc m (k * n) 16 .rw .heap base (fun _ => .byte 0) hsz (by decide) hba
        rw [halloc] at h; exact h
  · simp [ng2Ext, restrictExt, hmem] at hok

theorem ng2ExtNoAlloc_newBlocksOk (allowed : BlockSet) : ExtNewBlocksOk ng2ExtNoAlloc allowed := by
  refine extNewBlocksOk_restrict ?_
  intro sym hmem args m os rv m' os' hok b blk' hb'
  change Libc.ExtOk sym args m os rv m' os' at hok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · obtain ⟨bd, _, _, _, _, _, _, _, _, _, _, hwr⟩ := extOk_memcpy_inv hok
    by_cases hbd : b = bd
    · subst hbd
      have hwr0 := hwr; unfold Mem.writeBytes at hwr0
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
      have hwr0 := hwr; unfold Mem.writeBytes at hwr0
      split at hwr0
      · cases hwr0
      · next blk0 hb0 =>
        have hb1 := writeBytes_blocks_eq hb0 hwr
        rw [hb1, Option.some.injEq] at hb'; subst hb'
        exact Or.inl ⟨blk0, hb0, rfl, rfl⟩
    · rw [writeBytes_blocks_ne hwr hbd] at hb'
      exact Or.inl ⟨blk', hb', rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _⟩ := extOk_memcmp_inv hok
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

/-! ## 2. Fractional Frame Adequacy (`frameHalfPCM`), `GlobalsKept` & `WP` Wrappers -/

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
  rw [hblk', Option.some.injEq] at hblk''; subst hblk''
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

theorem framePreserved_half_allocWrites {m m' : Mem} {Q : PProp} {p : Val}
    (hs : PCMSt m' Q (frameHalfPCM m (allocWrites m p)))
    (hoob : MemOOBPreserved m m') :
    C99.Spec.FramePreserved m m' (allocWrites m p) :=
  framePreserved_half hs hoob fun _ _ hnone _ hna => False.elim (hna (Or.inr hnone))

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
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd; rfl
  obtain ⟨hsafe, hpost⟩ := WP.adequacy hwp
  refine ⟨hsafe, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsPCM, hP⟩ := hpost rv m' os' hstar
  have hoob := star_oob_preserved hoobExt hstar hm0 rfl
  have hnew := C99.Logic.star_new_blocks_ok hnewExt hd hstar
  exact ⟨hsPCM, hP, framePreserved_half hsPCM hoob hnew⟩

theorem adequacy_frameHalf_call_allocWrites {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 : RunState} {f : String} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m0 : Mem} {os0 : OSState} {rt : CTy}
    {p : Val} {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop rt)))
    (hoobExt : ExtOOBPreserved ext)
    (hwp : ∀ n, WP prog cfg ext n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameHalfPCM m0 (allocWrites m0 p)) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg ext s0 ∧
    ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameHalfPCM m0 (allocWrites m0 p)) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' (allocWrites m0 p) := by
  have hm0 : stateMem s0 = some m0 := by
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd; rfl
  obtain ⟨hsafe, hpost⟩ := WP.adequacy hwp
  refine ⟨hsafe, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsPCM, hP⟩ := hpost rv m' os' hstar
  have hoob := star_oob_preserved hoobExt hstar hm0 rfl
  exact ⟨hsPCM, hP, framePreserved_half_allocWrites hsPCM hoob⟩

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
  cases rv <;> (unfold stepDet; simp [Cont.topRetTy, hv, unwindReturn, hfs])

theorem wp_of_callState_val {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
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
  cases rv <;> (unfold stepDet; simp [Cont.topRetTy, hnv, hcv, unwindReturn, hfs])

theorem int64_ofNat_toInt {o : Nat} (h : o < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) := by
  have hlt : (o : Int) < 2 ^ 63 := by rw [ptrDiffLimit_val] at h; omega
  exact C99.Proof.int64_ofInt_toInt (by omega) hlt

theorem int64_ofInt_toInt_toNat {x : Int64} (h : 0 ≤ x.toInt) :
    Int64.ofInt (x.toInt.toNat : Int) = x := by
  rw [Int.toNat_of_nonneg h]
  rcases x with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2; exact BitVec.ofInt_toInt

theorem int64_add_nat_eq {off : Int64} {foff : Nat}
    (hlo : 0 ≤ off.toInt) :
    Int64.ofInt (off.toInt + (foff : Int)) = Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int) := by
  congr 1; omega

theorem castVal_int_self (m : Mem) (ty : CTy) (k : IntKind) (hu : ty.unqual = .int k)
    (v : BitVec k.bits) :
    castVal m ty (.int k v) = some (.int k v) := by
  unfold castVal; rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, ofIntCast, Bool.false_eq_true,
    ↓reduceIte, Option.some.injEq]
  congr 1
  cases hk : k.signed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hlt : v.toNat < 2 ^ k.bits := v.isLt
    simp only [BitVec.toNat_ofInt]
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
  · simp only [↓reduceIte]; exact BitVec.ofInt_toInt

theorem castVal_ptr_null (m : Mem) (ty el : CTy) (hu : ty.unqual = .ptr el) :
    castVal m ty .null = some .null := by
  unfold castVal; rw [hu]; rfl

theorem globalsKept_of_framePreserved_writes {errno : BlockId} {m0 m m' : Mem} {p : Val}
    (kept : GlobalsKept errno m0 m)
    (hdisj : DisjointFrom p (LibGlobals errno m0))
    (hfr : FramePreserved m m' (writes [p])) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hgk
  have hnot : ¬ writes [p] b := by
    rintro ⟨q, hq, hpb⟩
    rw [List.mem_singleton] at hq; subst hq
    exact hdisj b hpb ⟨blk, hb0, hne, hgk⟩
  have hpres := kept b blk hb0 hne hgk
  exact (hfr.1 b (by simp [hpres]) hnot).trans hpres

theorem globalsKept_of_framePreserved_empty {errno : BlockId} {m0 m m' : Mem}
    (kept : GlobalsKept errno m0 m)
    (hfr : FramePreserved m m' (writes [])) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hgk
  have hpres := kept b blk hb0 hne hgk
  exact (hfr.1 b (by simp [hpres]) (by simp [writes])).trans hpres

theorem globalsKept_of_framePreserved_allocWrites {errno : BlockId} {m0 m m' : Mem} {p : Val}
    (kept : GlobalsKept errno m0 m)
    (hdisj : DisjointFrom p (LibGlobals errno m0))
    (hfr : FramePreserved m m' (allocWrites m p)) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hgk
  have hpres := kept b blk hb0 hne hgk
  have hnot : ¬ allocWrites m p b := by
    rintro (hw | hnone)
    · rcases hw with ⟨q, hq, hpb⟩
      rw [List.mem_singleton] at hq; subst hq
      exact hdisj b hpb ⟨blk, hb0, hne, hgk⟩
    · rw [hpres] at hnone; cases hnone
  exact (hfr.1 b (by simp [hpres]) hnot).trans hpres

/-! ## 3. Exact `Sem.readVal` ↔ `encodeTyped?` Roundtrip & Disjoint Multi-Slice Extraction -/

private theorem decodeInt_go_inv :
    ∀ (bs : List MemByte) (acc shift res : Nat),
      acc < 2 ^ shift →
      Mem.decodeInt.go acc shift bs = some res →
      res < 2 ^ (shift + 8 * bs.length) ∧
      (∀ i (hi : i < bs.length),
        bs[i] = .byte (UInt8.ofNat ((res >>> (shift + 8 * i)) % 256))) ∧
      res % 2 ^ shift = acc
  | [], acc, shift, res, hacc, h => by
    simp only [Mem.decodeInt.go, Option.some.injEq] at h; subst h
    exact ⟨by simpa using hacc, (fun i hi => by cases hi), Nat.mod_eq_of_lt hacc⟩
  | b0 :: rest, acc, shift, res, hacc, h => by
    cases b0 with
    | byte u =>
      simp only [Mem.decodeInt.go] at h
      have hu : u.toNat < 256 := u.toBitVec.isLt
      have hdisj : acc ||| (u.toNat <<< shift) = acc + u.toNat * 2 ^ shift := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hk : k < shift
        · have hge : ¬ (shift ≤ k) := by omega
          simp only [hge, decide_false, Bool.false_and, Bool.or_false]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ shift = 2 ^ k * 2 ^ (shift - k) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
          have hdiv : (acc + u.toNat * 2 ^ shift) / 2 ^ k = acc / 2 ^ k + u.toNat * 2 ^ (shift - k) := by
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm u.toNat (2 ^ k), Nat.mul_assoc,
                Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
          rw [hdiv]
          have hsk : shift - k = (shift - k - 1) + 1 := by omega
          have heven : 2 ^ (shift - k) = 2 * 2 ^ (shift - k - 1) := by
            conv => lhs; rw [hsk, Nat.pow_succ, Nat.mul_comm]
          rw [heven, ← Nat.mul_assoc, Nat.mul_comm u.toNat 2, Nat.mul_assoc]
          simp [Nat.add_mul_mod_self_left]
        · have hle : shift ≤ k := by omega
          have hacc0 : acc.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) hle))
          simp only [hle, decide_true, Bool.true_and, hacc0, Bool.false_or]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k = 2 ^ shift * 2 ^ (k - shift) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
          rw [hpow, ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos shift),
              Nat.div_eq_of_lt hacc, Nat.zero_add]
      have hacc' : acc ||| (u.toNat <<< shift) < 2 ^ (shift + 8) := by
        rw [hdisj, Nat.pow_add, show (2 ^ 8 : Nat) = 256 from by decide]
        have h1 : u.toNat * 2 ^ shift + 2 ^ shift = (u.toNat + 1) * 2 ^ shift := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 : (u.toNat + 1) * 2 ^ shift ≤ 256 * 2 ^ shift :=
          Nat.mul_le_mul_right (2 ^ shift) (by omega)
        rw [Nat.mul_comm (2 ^ shift) 256]
        omega
      obtain ⟨hres_lt, hrest, hmod⟩ := decodeInt_go_inv rest (acc ||| (u.toNat <<< shift)) (shift + 8) res hacc' h
      rw [hdisj] at hmod
      refine ⟨by simp only [List.length_cons]; rw [show shift + 8 * (rest.length + 1) = shift + 8 + 8 * rest.length by omega]; exact hres_lt,
        ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
          have hdiv : (res >>> shift) % 256 = u.toNat := by
            rw [Nat.shiftRight_eq_div_pow]
            have h1 : (res % 2 ^ (shift + 8)) / 2 ^ shift = (res / 2 ^ shift) % 256 := by
              rw [Nat.pow_add, show (2 ^ 8 : Nat) = 256 from by decide, Nat.mod_mul_right_div_self]
            rw [← h1, hmod, Nat.add_mul_div_right _ _ (Nat.two_pow_pos shift),
                Nat.div_eq_of_lt hacc, Nat.zero_add]
          rw [hdiv, UInt8.ofNat_toNat]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj : j < rest.length := by simp only [List.length_cons] at hi; omega
          have he := hrest j hj
          rw [show shift + 8 * (j + 1) = shift + 8 + 8 * j by omega]
          exact he
      · have hdvd : 2 ^ shift ∣ 2 ^ (shift + 8) := Nat.pow_dvd_pow 2 (by omega)
        have hm1 : res % 2 ^ shift = (res % 2 ^ (shift + 8)) % 2 ^ shift := (Nat.mod_mod_of_dvd res hdvd).symm
        rw [hm1, hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hacc]
    | undef | ptrFrag _ _ _ | fnFrag _ _ => simp [Mem.decodeInt.go] at h

theorem encodeInt_of_decodeInt {k : IntKind} {bs : List MemByte} {v : BitVec k.bits}
    (h : Mem.decodeInt k bs = some v) :
    Mem.encodeInt k v = bs := by
  unfold Mem.decodeInt at h
  simp only [bind, Option.bind, guard, pure, Pure.pure] at h
  by_cases hlen : (bs.length == k.bytes) = true
  · simp only [hlen, ↓reduceIte] at h
    have hlenEq : bs.length = k.bytes := beq_iff_eq.mp hlen
    cases hgo : Mem.decodeInt.go 0 0 bs with
    | none => rw [hgo] at h; cases h
    | some res =>
      rw [hgo, Option.some.injEq] at h; subst h
      obtain ⟨hres_lt, hbytes, _⟩ := decodeInt_go_inv bs 0 0 res (by decide) hgo
      have hbits : 8 * k.bytes = k.bits := by cases k <;> rfl
      have hres_lt' : res < 2 ^ k.bits := by rw [← hbits, ← hlenEq]; simpa using hres_lt
      apply List.ext_getElem
      · simp [Mem.encodeInt, hlenEq]
      · intro i hi1 hi2
        simp only [Mem.encodeInt, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hres_lt']
        have := hbytes i hi2
        simpa using this.symm
  · simp [hlen] at h

theorem encodePtr_of_decodePtr {bs : List MemByte} {dp : Mem.DecodedPtr}
    (h : Mem.decodePtr bs = some dp) :
    (dp = .null → bs = Mem.encodeNull) ∧
    (∀ b o, dp = .ptr b o → bs = Mem.encodePtr b o) ∧
    (∀ s, dp = .fnPtr s → bs = Mem.encodeFnPtr s) := by
  unfold Mem.decodePtr at h
  by_cases hlen : (bs.length == 8) = true
  · simp only [hlen, guard_true, bind, Option.bind_some] at h
    have hlenEq : bs.length = 8 := beq_iff_eq.mp hlen
    by_cases hall : bs.all (· == MemByte.byte 0) = true
    · simp only [hall, ↓reduceIte, pure, Pure.pure, Option.some.injEq] at h; subst h
      refine ⟨fun _ => ?_, (fun _ _ hc => by cases hc), (fun _ hc => by cases hc)⟩
      apply List.ext_getElem
      · simp [Mem.encodeNull, hlenEq]
      · intro i hi1 _
        have hmem : bs[i] ∈ bs := List.getElem_mem hi1
        have hzero : bs[i] = .byte 0 := beq_iff_eq.mp (List.all_eq_true.mp hall _ hmem)
        simp only [Mem.encodeNull, List.getElem_replicate, hzero]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
      rcases bs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try simp at hlenEq
      split at h
      · simp only [guard, pure, Pure.pure, failure, Alternative.failure] at h
        split at h
        · next hcond =>
          simp only [Option.bind_some, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          exact ⟨(fun hc => by cases hc), (fun _ _ heq => by injection heq with h1 h2; subst h1 h2; assumption), (fun _ hc => by cases hc)⟩
        · simp at h
      · simp only [guard, pure, Pure.pure, failure, Alternative.failure] at h
        split at h
        · next hcond =>
          simp only [Option.bind_some, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          exact ⟨(fun hc => by cases hc), (fun _ _ hc => by cases hc), (fun _ heq => by injection heq with h1; subst h1; assumption)⟩
        · simp at h
      · cases h
  · simp [hlen, guard, bind, Option.bind, failure, Alternative.failure] at h

theorem readVal_to_raw {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    {sk : ScalarKind} (hsk : scalarKind? ty = some sk)
    (hr : Sem.readVal tags m b off ty = some v) :
    ∃ blk bs, m.blocks b = some blk ∧
      0 ≤ off.toInt ∧ off.toInt.toNat + bs.length ≤ blk.size ∧
      (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 ∧
      m.readBytes b off bs.length = some bs ∧
      encodeTyped? ty v = some bs := by
  have halEq : alignofTy tags ty = alignofTy tags ty.unqual := by
    rw [alignofTy_unqual]
  unfold Sem.readVal at hr; dsimp only at hr
  unfold scalarKind? at hsk
  cases hu : ty.unqual with
  | «int» k =>
    rw [hu] at hsk hr; injection hsk with hsk; subst hsk
    simp only [CTy.intKind?, CTy.unqual, bind, Option.bind_some] at hr
    cases hb : m.blocks b with
    | none => rw [hb] at hr; cases hr
    | some blk =>
      rw [hb] at hr; simp only [Option.bind_some] at hr
      by_cases hal : Mem.isAligned blk off k.align = true
      · simp only [hal, guard_true, Option.bind_some] at hr
        cases hrb : m.readBytes b off k.bytes with
        | none => rw [hrb] at hr; cases hr
        | some bs =>
          rw [hrb] at hr; simp only [Option.bind_some] at hr
          cases hdec : Mem.decodeInt k bs with
          | none => rw [hdec] at hr; cases hr
          | some bv =>
            rw [hdec] at hr; simp only [Option.bind_some, pure, Pure.pure, Option.some.injEq] at hr; subst hr
            have henc := encodeInt_of_decodeInt hdec
            have hlen : bs.length = k.bytes := by rw [← henc, encodeInt_length]
            have hrb' := hrb; unfold Mem.readBytes at hrb'; rw [hb] at hrb'
            by_cases hin : Mem.inBounds blk off k.bytes = true
            · obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
              have halN : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 := by
                rw [halEq, hu]
                unfold alignofTy alignofAux; simp only [IntKind.align]
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
                exact hal.2
              refine ⟨blk, bs, rfl, hlo, by omega, halN, by rwa [hlen], ?_⟩
              rw [← encodeTyped?_unqual, hu, encodeTyped?_int, henc]
            · simp [hin, guard, failure, Alternative.failure] at hrb'
      · simp [hal, guard, failure, Alternative.failure] at hr
  | enumTy nm isU =>
    rw [hu] at hsk hr; injection hsk with hsk; subst hsk
    simp only [CTy.intKind?, CTy.unqual, bind, Option.bind_some] at hr
    cases hb : m.blocks b with
    | none => rw [hb] at hr; cases hr
    | some blk =>
      rw [hb] at hr; simp only [Option.bind_some] at hr
      by_cases hal : Mem.isAligned blk off (if isU = true then IntKind.u32 else IntKind.i32).align = true
      · simp only [hal, guard_true, Option.bind_some] at hr
        cases hrb : m.readBytes b off (if isU = true then IntKind.u32 else IntKind.i32).bytes with
        | none => rw [hrb] at hr; cases hr
        | some bs =>
          rw [hrb] at hr; simp only [Option.bind_some] at hr
          cases hdec : Mem.decodeInt (if isU = true then IntKind.u32 else IntKind.i32) bs with
          | none => rw [hdec] at hr; cases hr
          | some bv =>
            rw [hdec] at hr; simp only [Option.bind_some, pure, Pure.pure, Option.some.injEq] at hr; subst hr
            have henc := encodeInt_of_decodeInt hdec
            have hlen : bs.length = (if isU = true then IntKind.u32 else IntKind.i32).bytes := by
              rw [← henc, encodeInt_length]
            have hrb' := hrb; unfold Mem.readBytes at hrb'; rw [hb] at hrb'
            by_cases hin : Mem.inBounds blk off (if isU = true then IntKind.u32 else IntKind.i32).bytes = true
            · obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
              have halN : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 := by
                rw [halEq, hu]
                have hka : (if isU = true then IntKind.u32 else IntKind.i32).align = 4 := by cases isU <;> rfl
                unfold alignofTy alignofAux
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
                rw [← hka]; exact hal.2
              refine ⟨blk, bs, rfl, hlo, by omega, halN, by rwa [hlen], ?_⟩
              rw [← encodeTyped?_unqual, hu]
              simp only [encodeTyped?, scalarKind?, CTy.unqual, Option.bind_some, encodeScalar?, dite_true]
              rw [henc]
            · simp [hin, guard, failure, Alternative.failure] at hrb'
      · simp [hal, guard, failure, Alternative.failure] at hr
  | ptr el =>
    rw [hu] at hsk hr; injection hsk with hsk; subst hsk
    simp only [bind] at hr
    cases hb : m.blocks b with
    | none => rw [hb] at hr; cases hr
    | some blk =>
      rw [hb] at hr; simp only [Option.bind_some] at hr
      by_cases hal : Mem.isAligned blk off 8 = true
      · simp only [hal, guard_true, Option.bind_some] at hr
        cases hrb : m.readBytes b off 8 with
        | none => rw [hrb] at hr; cases hr
        | some bs =>
          rw [hrb] at hr; simp only [Option.bind_some] at hr
          cases hdec : Mem.decodePtr bs with
          | none => rw [hdec] at hr; cases hr
          | some dp =>
            rw [hdec] at hr; simp only [Option.bind_some, pure, Pure.pure] at hr
            have hdp := encodePtr_of_decodePtr hdec
            have hrb' := hrb; unfold Mem.readBytes at hrb'; rw [hb] at hrb'
            by_cases hin : Mem.inBounds blk off 8 = true
            · obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
              have halN : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 := by
                rw [halEq, hu]; unfold alignofTy alignofAux
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
                exact hal.2
              cases dp with
              | null =>
                injection hr with hv; subst hv
                have hbs : bs = Mem.encodeNull := hdp.1 rfl
                have hlen : bs.length = 8 := by rw [hbs]; rfl
                refine ⟨blk, bs, rfl, hlo, by omega, halN, by rwa [hlen], ?_⟩
                rw [← encodeTyped?_unqual, hu]; simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, hbs]
              | ptr pb po =>
                injection hr with hv; subst hv
                have hbs : bs = Mem.encodePtr pb po := hdp.2.1 pb po rfl
                have hlen : bs.length = 8 := by rw [hbs]; rfl
                refine ⟨blk, bs, rfl, hlo, by omega, halN, by rwa [hlen], ?_⟩
                rw [← encodeTyped?_unqual, hu]; simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, hbs]
              | fnPtr _ => cases hr
            · simp [hin, guard, failure, Alternative.failure] at hrb'
      · simp [hal, guard, failure, Alternative.failure] at hr
  | fnPtr rt ps va =>
    rw [hu] at hsk hr; injection hsk with hsk; subst hsk
    simp only [bind] at hr
    cases hb : m.blocks b with
    | none => rw [hb] at hr; cases hr
    | some blk =>
      rw [hb] at hr; simp only [Option.bind_some] at hr
      by_cases hal : Mem.isAligned blk off 8 = true
      · simp only [hal, guard_true, Option.bind_some] at hr
        cases hrb : m.readBytes b off 8 with
        | none => rw [hrb] at hr; cases hr
        | some bs =>
          rw [hrb] at hr; simp only [Option.bind_some] at hr
          cases hdec : Mem.decodePtr bs with
          | none => rw [hdec] at hr; cases hr
          | some dp =>
            rw [hdec] at hr; simp only [Option.bind_some, pure, Pure.pure] at hr
            have hdp := encodePtr_of_decodePtr hdec
            have hrb' := hrb; unfold Mem.readBytes at hrb'; rw [hb] at hrb'
            by_cases hin : Mem.inBounds blk off 8 = true
            · obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
              have halN : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 := by
                rw [halEq, hu]; unfold alignofTy alignofAux
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
                exact hal.2
              cases dp with
              | null =>
                injection hr with hv; subst hv
                have hbs : bs = Mem.encodeNull := hdp.1 rfl
                have hlen : bs.length = 8 := by rw [hbs]; rfl
                refine ⟨blk, bs, rfl, hlo, by omega, halN, by rwa [hlen], ?_⟩
                rw [← encodeTyped?_unqual, hu]; simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, hbs]
              | fnPtr sym =>
                injection hr with hv; subst hv
                have hbs : bs = Mem.encodeFnPtr sym := hdp.2.2 sym rfl
                have hlen : bs.length = 8 := by rw [hbs]; rfl
                refine ⟨blk, bs, rfl, hlo, by omega, halN, by rwa [hlen], ?_⟩
                rw [← encodeTyped?_unqual, hu]; simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, hbs]
              | ptr _ _ => cases hr
            · simp [hin, guard, failure, Alternative.failure] at hrb'
      · simp [hal, guard, failure, Alternative.failure] at hr
  | _ => rw [hu] at hsk; cases hsk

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
      simp only [Heaplet.op, Heaplet.metaOnly] at e1; exact hcF.1 p q1 v1 q2 v2 e1 e2
    · intro x bm1 bm2 e1 e2
      by_cases hxb : x = b
      · subst hxb; simp only [Heaplet.op, Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e1; subst e1
        exact (hv_all.2.2.1 x bm2 e2).2 blk hb
      · simp only [Heaplet.op, Heaplet.metaOnly, hxb, ↓reduceIte] at e1; exact hcF.2.1 x bm1 bm2 e1 e2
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

/-- Raw byte slice of `blk` at `[o, o + n)`. -/
def blkSlice (blk : Block) (o n : Nat) : List MemByte :=
  (List.range n).map fun i => blk.bytes (o + i)

theorem blkSlice_length (blk : Block) (o n : Nat) : (blkSlice blk o n).length = n := by
  simp [blkSlice]

theorem blkSlice_eq_of_readBytes {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    {n : Nat} {bs : List MemByte}
    (hb : m.blocks b = some blk) (hr : m.readBytes b off n = some bs) :
    bs = blkSlice blk off.toInt.toNat n := by
  unfold Mem.readBytes at hr; rw [hb] at hr
  by_cases hin : Mem.inBounds blk off n = true
  · simp only [hin, guard, ↓reduceIte, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at hr
    exact hr.symm
  · simp [hin, guard, failure, Alternative.failure] at hr

/-- Separating conjunction of raw byte slices for a list of `(offset, length)` pairs on block `b`. -/
def slicesProp (b : BlockId) (q : Frac) (blk : Block) : List (Nat × Nat) → PProp
  | [] => pemp
  | (o, n) :: rest => PointsToRaw b o q (blkSlice blk o n) ∗ slicesProp b q blk rest

/-- Pairwise disjointness of byte ranges `(o, n)` on a single block. -/
def rangeDisjoint (a b : Nat × Nat) : Prop :=
  a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

def rangesPairwiseDisjoint : List (Nat × Nat) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, rangeDisjoint x y) ∧ rangesPairwiseDisjoint xs

private def slicesHeaplet (b : BlockId) (q : Frac) (blk : Block) : List (Nat × Nat) → Heaplet
  | [] => Heaplet.empty
  | (o, n) :: rest => Heaplet.op (Heaplet.bytesSlice b o q (blkSlice blk o n)) (slicesHeaplet b q blk rest)

private theorem slicesHeaplet_bytes_mem {b : BlockId} {q : Frac} {blk : Block} :
    ∀ (xs : List (Nat × Nat)) (x : BlockId) (i : Nat) (q' : Frac) (v : MemByte),
      (slicesHeaplet b q blk xs).bytes (x, i) = some (q', v) →
      x = b ∧ ∃ p ∈ xs, p.1 ≤ i ∧ i < p.1 + p.2 ∧ v = blk.bytes i
  | [], _, _, _, _, he => by cases he
  | (o, n) :: rest, x, i, q', v, he => by
    simp only [slicesHeaplet, Heaplet.op] at he
    cases h1 : (Heaplet.bytesSlice b o q (blkSlice blk o n)).bytes (x, i) with
    | some pv1 =>
      rw [h1] at he
      simp only [Heaplet.bytesSlice, blkSlice_length] at h1
      split at h1
      · next hc =>
        obtain ⟨hxb, hlo, hhi⟩ := hc; subst hxb
        injection h1 with hpv1
        have hv1 : pv1.2 = blk.bytes i := by
          rw [← hpv1]; simp only [blkSlice, List.getElem_map, List.getElem_range]; congr 1; omega
        cases h2 : (slicesHeaplet x q blk rest).bytes (x, i) with
        | none =>
          rw [h2] at he; injection he with heq; rw [heq] at hv1
          exact ⟨rfl, (o, n), List.Mem.head _, hlo, hhi, hv1⟩
        | some pv2 =>
          rw [h2] at he; injection he with heq
          have hv2 : v = pv1.2 := by cases heq; rfl
          exact ⟨rfl, (o, n), List.Mem.head _, hlo, hhi, hv2.trans hv1⟩
      · cases h1
    | none =>
      rw [h1] at he
      obtain ⟨rfl, p, hp, hlo, hhi, hv⟩ := slicesHeaplet_bytes_mem rest x i q' v he
      exact ⟨rfl, p, List.Mem.tail _ hp, hlo, hhi, hv⟩

private theorem slicesHeaplet_meta_none {b : BlockId} {q : Frac} {blk : Block} :
    ∀ (xs : List (Nat × Nat)) (x : BlockId), (slicesHeaplet b q blk xs).blockMeta x = none
  | [], _ => rfl
  | (_, _) :: rest, x => by simp [slicesHeaplet, Heaplet.op, Heaplet.bytesSlice, slicesHeaplet_meta_none rest x]

private theorem slicesHeaplet_dealloc_none {b : BlockId} {q : Frac} {blk : Block} :
    ∀ (xs : List (Nat × Nat)) (x : BlockId), (slicesHeaplet b q blk xs).dealloc x = none
  | [], _ => rfl
  | (_, _) :: rest, x => by simp [slicesHeaplet, Heaplet.op, Heaplet.bytesSlice, slicesHeaplet_dealloc_none rest x]

private theorem slicesHeaplet_build {m : Mem} {allowed : BlockSet} {b : BlockId} {q : Frac} {blk : Block}
    (hb : m.blocks b = some blk)
    (hq : q = Frac.half ∨ allowed b) :
    ∀ (xs : List (Nat × Nat)),
      rangesPairwiseDisjoint xs →
      (∀ p ∈ xs, p.1 + p.2 ≤ blk.size) →
      slicesProp b q blk xs (slicesHeaplet b q blk xs) ∧
      Heaplet.Compat (slicesHeaplet b q blk xs) (frameHalfPCM m allowed) ∧
      Heaplet.ValidIn m (slicesHeaplet b q blk xs)
  | [], _, _ =>
    ⟨rfl, Heaplet.compat_empty_left _,
     ⟨(fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩⟩
  | (o, n) :: rest, ⟨hdisj, hpd⟩, hbounds => by
    obtain ⟨hP_r, hcF_r, hv_r⟩ := slicesHeaplet_build hb hq rest hpd (fun p hp => hbounds p (List.Mem.tail _ hp))
    have hbn : o + n ≤ blk.size := hbounds (o, n) (List.Mem.head _)
    let h1 := Heaplet.bytesSlice b o q (blkSlice blk o n)
    have hc1r : Heaplet.Compat h1 (slicesHeaplet b q blk rest) := by
      refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
      intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [h1, Heaplet.bytesSlice, blkSlice_length] at e1
      split at e1
      · next hc =>
        obtain ⟨hxb, hlo, hhi⟩ := hc; subst hxb
        obtain ⟨_, p, hp, hlo2, hhi2, _⟩ := slicesHeaplet_bytes_mem rest x i q2 v2 e2
        rcases hdisj p hp with hle | hle <;> omega
      · cases e1
    have hc1F : Heaplet.Compat h1 (frameHalfPCM m allowed) := by
      refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
      intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [h1, Heaplet.bytesSlice, blkSlice_length] at e1
      split at e1
      · next hc =>
        obtain ⟨hxb, hlo, hhi⟩ := hc; subst hxb
        injection e1 with hpv1; simp only [Prod.mk.injEq] at hpv1; obtain ⟨rfl, hv1⟩ := hpv1
        rcases hq with rfl | hall
        · simp only [frameHalfPCM] at e2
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
              rw [← hv1, ← hv2]; simp only [blkSlice, List.getElem_map, List.getElem_range]; congr 1; omega
            · simp [hlt] at e2
        · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · cases e1
    have hv1 : Heaplet.ValidIn m h1 := by
      refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
      intro x i q1 v1 e1
      simp only [h1, Heaplet.bytesSlice, blkSlice_length] at e1
      split at e1
      · next hc =>
        obtain ⟨hxb, hlo, hhi⟩ := hc; subst hxb
        injection e1 with hpv1; simp only [Prod.mk.injEq] at hpv1; obtain ⟨_, hv1⟩ := hpv1
        refine ⟨blk, hb, by omega, ?_⟩
        rw [← hv1]; simp only [blkSlice, List.getElem_map, List.getElem_range]; congr 1; omega
      · cases e1
    have hcOpF : Heaplet.Compat (Heaplet.op h1 (slicesHeaplet b q blk rest)) (frameHalfPCM m allowed) := by
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
        simp only [Heaplet.op] at e1
        cases eh1 : h1.bytes (x, i) with
        | none => rw [eh1] at e1; exact hcF_r.1 (x, i) q1 v1 q2 v2 e1 e2
        | some pv1 =>
          rw [eh1] at e1
          cases ehr : (slicesHeaplet b q blk rest).bytes (x, i) with
          | none =>
            rw [ehr] at e1; injection e1 with heq; subst heq
            exact hc1F.1 (x, i) q1 v1 q2 v2 eh1 e2
          | some pv2 =>
            exact False.elim (by
              simp only [h1, Heaplet.bytesSlice, blkSlice_length] at eh1
              split at eh1
              · next hc =>
                obtain ⟨hxb, hlo, hhi⟩ := hc; subst hxb
                obtain ⟨_, p, hp, hlo2, hhi2, _⟩ := slicesHeaplet_bytes_mem rest x i pv2.1 pv2.2 ehr
                rcases hdisj p hp with hle | hle <;> omega
              · cases eh1)
      · intro x bm1 bm2 e1 _
        simp only [Heaplet.op, h1, Heaplet.bytesSlice, slicesHeaplet_meta_none] at e1; cases e1
      · intro x
        left; simp [Heaplet.op, h1, Heaplet.bytesSlice, slicesHeaplet_dealloc_none]
    refine ⟨⟨h1, slicesHeaplet b q blk rest, hc1r, rfl, rfl, hP_r⟩, hcOpF,
      (Heaplet.ValidIn.op_iff hc1r).mpr ⟨hv1, hv_r⟩⟩

/-- Build arbitrarily many pairwise-disjoint `PointsToRaw` slices on a single block `b`
under `frameHalfPCM m allowed`, using `Frac.half` (for any block) or `Frac.full` (when `allowed b`). -/
theorem of_frameHalf_disjoint_slices {m : Mem} {allowed : BlockSet} {b : BlockId} {q : Frac} {blk : Block}
    (hb : m.blocks b = some blk)
    (hq : q = Frac.half ∨ allowed b)
    (xs : List (Nat × Nat))
    (hpd : rangesPairwiseDisjoint xs)
    (hbounds : ∀ p ∈ xs, p.1 + p.2 ≤ blk.size) :
    PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ slicesProp b q blk xs) (frameHalfPCM m allowed) := by
  obtain ⟨hP, hcF, hv⟩ := slicesHeaplet_build hb hq xs hpd hbounds
  exact add_blockInfo_frameHalf hb ⟨slicesHeaplet b q blk xs, hP, hcF,
    (Heaplet.ValidIn.op_iff hcF).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩

theorem pointsToAny_of_raw_slice {tags : TypeEnv} {b o : Nat} {blk : Block} {ty : CTy}
    (hrw : blk.perm = .rw)
    (hal : (blk.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hhi : o + sizeofTy tags ty ≤ blk.size) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o (sizeofTy tags ty)) ⊢
      PointsToAny tags b o ty := by
  unfold PointsToAny
  refine pexists_intro (BlockMeta.ofBlock blk) (psep_pure_intro_left ⟨hrw, hal, hhi⟩ ?_)
  exact psep_mono_right (pexists_intro _ (psep_pure_intro_left (blkSlice_length blk o _) (Entails.refl _)))

theorem pointsToRW_of_raw_slice {tags : TypeEnv} {b o : Nat} {blk : Block} {ty : CTy} {v : Val} {bs : List MemByte}
    (hrw : blk.perm = .rw)
    (hal : (blk.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hhi : o + bs.length ≤ blk.size)
    (henc : encodeTyped? ty v = some bs) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full bs ⊢
      PointsToRW tags b o ty v := by
  unfold PointsToRW
  refine pexists_intro (BlockMeta.ofBlock blk) (psep_pure_intro_left hrw ?_)
  refine (psep_mono_left (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk)))).trans ?_
  refine (psep_assoc _ _ _).mp.trans ?_
  exact psep_mono_right (PointsTo_of_raw henc hal hhi)

/-- Extract a single writable `PointsToAny` from a `TypedCell` on an `allowed` block. -/
theorem of_frameHalf_typedCell_any {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {off : Int64} {ty : CTy}
    (hall : allowed b) (htc : TypedCell tags m (.ptr b off) ty) :
    0 ≤ off.toInt ∧ off.toInt.toNat + sizeofTy tags ty < ptrDiffLimit ∧
      PCMSt m (PointsToAny tags b off.toInt.toNat ty) (frameHalfPCM m allowed) := by
  obtain ⟨b', off', blk, heq, hb, hrw, hin, hal⟩ := htc
  injection heq with h1 h2; subst h1 h2
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hlim : off.toInt.toNat + sizeofTy tags ty < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 := by
    unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
  have hs := of_frameHalf_disjoint_slices (q := Frac.full) hb (Or.inr hall)
    [(off.toInt.toNat, sizeofTy tags ty)] ⟨(fun _ h => by cases h), trivial⟩
    (fun p hp => by simp at hp; subst hp; exact hhi)
  refine ⟨hlo, hlim, hs.conseq ?_⟩
  unfold slicesProp
  exact (psep_mono_right (psep_emp_right _).mp).trans (pointsToAny_of_raw_slice hrw hal' hhi)

/-- Helper: derive field alignment & bounds from a struct `TypedCell`. -/
theorem field_align_bounds_of_structCell {tags : TypeEnv} {off : Int64}
    {tag fld : String} {foff : Nat} {fty : CTy} {blk : Block}
    (hin : Mem.inBounds blk off (sizeofTy tags (.structTy tag)) = true)
    (hal : Mem.isAligned blk off (alignofTy tags (.structTy tag)) = true)
    (hfl : fieldLayout? tags (.structTy tag) fld = some (foff, fty))
    (hfit : foff + sizeofTy tags fty ≤ sizeofTy tags (.structTy tag))
    (hdvdA : alignofTy tags fty ∣ alignofTy tags (.structTy tag))
    (hdvdO : alignofTy tags fty ∣ foff) :
    0 ≤ off.toInt ∧
    off.toInt.toNat + foff + sizeofTy tags fty ≤ blk.size ∧
    off.toInt.toNat + foff + sizeofTy tags fty < ptrDiffLimit ∧
    (blk.baseAddr.toNat + (off.toInt.toNat + foff)) % alignofTy tags fty = 0 := by
  have _ := hfl
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hhi' : off.toInt.toNat + foff + sizeofTy tags fty ≤ blk.size := by omega
  have hlim : off.toInt.toNat + foff + sizeofTy tags fty < ptrDiffLimit := Nat.lt_of_le_of_lt hhi' blk.sizeLt
  have halS : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags (.structTy tag) = 0 := by
    unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
  have hdvd1 : alignofTy tags fty ∣ blk.baseAddr.toNat + off.toInt.toNat :=
    Nat.dvd_trans hdvdA (Nat.dvd_of_mod_eq_zero halS)
  have hdvd2 : alignofTy tags fty ∣ blk.baseAddr.toNat + (off.toInt.toNat + foff) := by
    rw [← Nat.add_assoc]; exact Nat.dvd_add hdvd1 hdvdO
  exact ⟨hlo, hhi', hlim, Nat.mod_eq_zero_of_dvd hdvd2⟩

/-- Read back `readField?` from a `PointsToRW` post-state. -/
theorem readField_of_pointsToRW {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {tag fld : String} {foff : Nat} {fty : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hfl : fieldLayout? tags (.structTy tag) fld = some (foff, fty))
    (hlo : 0 ≤ off.toInt)
    (hs : PCMSt m (PointsToRW tags b (off.toInt.toNat + foff) fty v ∗ R) F) :
    readField? tags m (.ptr b off) tag fld = some v := by
  have hrd := PCMSt.readPointsToRW rfl hs
  simp only [readField?, hfl, bind, Option.bind]
  rwa [int64_add_nat_eq hlo]

/-- Read back `readField?` from a `PointsTo` post-state (any fraction `q`). -/
theorem readField_of_pointsTo {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {tag fld : String} {foff : Nat} {q : Frac} {fty : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hfl : fieldLayout? tags (.structTy tag) fld = some (foff, fty))
    (hlo : 0 ≤ off.toInt)
    (hs : PCMSt m (PointsTo tags b (off.toInt.toNat + foff) q fty v ∗ R) F) :
    readField? tags m (.ptr b off) tag fld = some v := by
  have hrd := PCMSt.readVal hs
  simp only [readField?, hfl, bind, Option.bind]
  rwa [int64_add_nat_eq hlo]

/-! ## 4. Verified `PCMFnValid` for Libc `free` & `calloc` Helpers -/

theorem ng2Free_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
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

/-- Build `PCMHeapBlock b blk.size` under `frameHalfPCM m (writes [.ptr b 0])` for any heap block `b`. -/
theorem of_frameHalf_heapBlock {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hkind : blk.kind = .heap) :
    PCMSt m (PCMHeapBlock b blk.size) (frameHalfPCM m (writes [.ptr b 0])) := by
  have hall : writes [.ptr b 0] b := ⟨.ptr b 0, List.Mem.head _, rfl⟩
  let bs := blkSlice blk 0 blk.size
  have hlen : bs.length = blk.size := blkSlice_length blk 0 blk.size
  let hD := Heaplet.deallocOnly b blk.size .heap
  let hB := Heaplet.bytesSlice b 0 Frac.full bs
  have hcDB : Heaplet.Compat hD hB :=
    ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ e _ => by cases e), fun _ => Or.inr rfl⟩
  have hcF : Heaplet.Compat (Heaplet.op hD hB) (frameHalfPCM m (writes [.ptr b 0])) := by
    refine ⟨?_, (fun _ _ _ e _ => by simp [Heaplet.op, hD, hB, Heaplet.deallocOnly, Heaplet.bytesSlice] at e), ?_⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op, hD, hB, Heaplet.deallocOnly, Heaplet.bytesSlice, hlen] at e1
      split at e1
      · next hc => obtain ⟨hxb, _, _⟩ := hc; subst hxb; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · cases e1
    · intro x
      by_cases hxb : x = b
      · subst hxb; right; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall]
      · left; simp [Heaplet.op, hD, hB, Heaplet.deallocOnly, Heaplet.bytesSlice, hxb]
  have hvD : Heaplet.ValidIn m hD := by
    refine ⟨(fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e), ?_⟩
    intro x sz kd e
    by_cases hxb : x = b
    · subst hxb; simp only [hD, Heaplet.deallocOnly, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e; exact ⟨blk, hb, rfl, hkind⟩
    · simp [hD, Heaplet.deallocOnly, hxb] at e
  have hvB : Heaplet.ValidIn m hB := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v e
    simp only [hB, Heaplet.bytesSlice, hlen] at e
    split at e
    · next hc =>
      obtain ⟨hxb, _, hhi⟩ := hc; subst hxb
      injection e with hpv; simp only [Prod.mk.injEq] at hpv; obtain ⟨_, hv⟩ := hpv
      refine ⟨blk, hb, by omega, ?_⟩
      rw [← hv]; simp [bs, blkSlice]
    · cases e
  refine ⟨Heaplet.op hD hB, ⟨hD, hB, hcDB, rfl, rfl, ⟨bs, ⟨Heaplet.empty, hB, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨hlen, rfl⟩, rfl⟩⟩⟩,
    hcF, (Heaplet.ValidIn.op_iff hcF).mpr ⟨(Heaplet.ValidIn.op_iff hcDB).mpr ⟨hvD, hvB⟩, validIn_frameHalfPCM m _⟩⟩

theorem ng2ExtNoAlloc_mem_free :
    ∀ args m os out, ng2ExtNoAlloc "free" args m os out ↔ Libc.ExtStep "free" args m os out := by
  intro args m os out
  have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "memcmp", "free"] (f := "free") (by decide)
  change restrictExt Libc.ExtStep ["memcpy", "memset", "memcmp", "free"] "free" args m os out ↔ _
  rw [h]

theorem ng2ExtNoAlloc_mem_memcpy :
    ∀ args m os out, ng2ExtNoAlloc "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
  intro args m os out
  have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "memcmp", "free"] (f := "memcpy") (by decide)
  change restrictExt Libc.ExtStep ["memcpy", "memset", "memcmp", "free"] "memcpy" args m os out ↔ _
  rw [h]

theorem ng2ExtNoAlloc_mem_memset :
    ∀ args m os out, ng2ExtNoAlloc "memset" args m os out ↔ Libc.ExtStep "memset" args m os out := by
  intro args m os out
  have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "memcmp", "free"] (f := "memset") (by decide)
  change restrictExt Libc.ExtStep ["memcpy", "memset", "memcmp", "free"] "memset" args m os out ↔ _
  rw [h]

theorem ng2ExtNoAlloc_mem_memcmp :
    ∀ args m os out, ng2ExtNoAlloc "memcmp" args m os out ↔ Libc.ExtStep "memcmp" args m os out := by
  intro args m os out
  have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "memcmp", "free"] (f := "memcmp") (by decide)
  change restrictExt Libc.ExtStep ["memcpy", "memset", "memcmp", "free"] "memcmp" args m os out ↔ _
  rw [h]

theorem ng2Ext_mem_calloc :
    ∀ args m os out, ng2Ext "calloc" args m os out ↔ Libc.ExtStep "calloc" args m os out := by
  intro args m os out
  have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "memcmp", "free", "calloc"] (f := "calloc") (by decide)
  change restrictExt Libc.ExtStep ["memcpy", "memset", "memcmp", "free", "calloc"] "calloc" args m os out ↔ _
  rw [h]

/-! ## 5. Structurally-Recursive `enumConst?` Mirror & Direct Internal-Call `WP` Rule -/

def scanEnumAux (nextVal : Int) : List (String × Option Int) → String → Option Int
  | [], _ => none
  | (k, v?) :: tl, name =>
    let v := v?.getD nextVal
    if k == name then some v else scanEnumAux (v + 1) tl name

def enumConstAux : TypeEnv → String → Option Int
  | [], _ => none
  | (_, .enumDef items _) :: rest, name =>
    match scanEnumAux 0 items name with
    | some v => some v
    | none => enumConstAux rest name
  | _ :: rest, name => enumConstAux rest name

private theorem enumConst_scan_eq (rest : TypeEnv) (name : String) :
    ∀ (nextVal : Int) (items : List (String × Option Int)),
      enumConst?.scan rest name nextVal items =
        match scanEnumAux nextVal items name with
        | some v => some v
        | none => enumConst? rest name
  | _, [] => by unfold enumConst?.scan scanEnumAux; rfl
  | nextVal, (k, v?) :: tl => by
    unfold enumConst?.scan scanEnumAux
    dsimp only
    by_cases hkn : (k == name) = true
    · simp [hkn]
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte]
      exact enumConst_scan_eq rest name (v?.getD nextVal + 1) tl

theorem enumConst_eq_aux : ∀ (tags : TypeEnv) (name : String),
    enumConst? tags name = enumConstAux tags name
  | [], _ => by unfold enumConst? enumConstAux; rfl
  | (_, .structDef _ _) :: rest, name => by
    unfold enumConst? enumConstAux; exact enumConst_eq_aux rest name
  | (_, .unionDef _ _) :: rest, name => by
    unfold enumConst? enumConstAux; exact enumConst_eq_aux rest name
  | (_, .enumDef items _) :: rest, name => by
    unfold enumConst? enumConstAux
    rw [enumConst_scan_eq rest name 0 items, enumConst_eq_aux rest name]

theorem wp_of_call_internal {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {f : String} {fn : FnDef} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hfn : prog.fns f = some fn)
    (hsig : internalCallCompatible fnTy fn = true)
    (hco : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some args)
    (hwit : ∃ callEnv callBlks m',
      pushCallParams prog.tags m (fun _ => 0) 0 (fn.params.zip (args.take fn.params.length))
        ((prog.fnStatics f) ++ prog.globalEnv) [] = some (callEnv, callBlks, m'))
    (hbody : ∀ base callEnv callBlks m',
      pushCallParams prog.tags m base 0 (fn.params.zip (args.take fn.params.length))
        ((prog.fnStatics f) ++ prog.globalEnv) [] = some (callEnv, callBlks, m') →
      WP prog cfg ext n
        (.running (.stmt fn.body) callEnv callBlks m' os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ) :
    WP prog cfg ext n s Φ := by
  have hnotUB : ¬ s.isUB = true := by cases s <;> first | exact (by cases hd) | simp [RunState.isUB]
  have hnotRet : ∀ v m' os', s ≠ .returned v m' os' := by intro v m' os' h; subst h; cases hd
  cases n with
  | zero => exact ⟨hnotUB, fun v m' os' heq => False.elim (hnotRet v m' os' heq)⟩
  | succ i =>
    refine ⟨hnotUB, fun v m' os' heq => False.elim (hnotRet v m' os' heq), ?_⟩
    intro s' hstep
    obtain ⟨base, callEnv, callBlks, m', hpush, rfl⟩ :=
      step_call_internal_inv hd hfn hsig hco hwit hstep
    exact (hbody base callEnv callBlks m' hpush).pred

end Nghttp2.Proof.PCM
