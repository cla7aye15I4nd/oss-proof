import Libssh2.Safety
import SepLogic.PCM
import VCGen.Call

/-!
# Reusable `SepLogic.PCM` Adequacy & Concrete-Memory Bridges for `Libssh2`
-/

namespace Libssh2.Proof.PCM

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM Libssh2.Spec

/-! ## 1. Empty External Handler (`emptyExt`) & Lifting to `Libc.ExtStep` -/

def emptyExt : ExtHandler := restrictExt Libc.ExtStep []

theorem emptyExt_oob : ExtOOBPreserved emptyExt := by
  intro sym args m os ret m' os' hok
  simp [emptyExt, restrictExt] at hok

theorem emptyExt_newBlocksOk (allowed : BlockSet) : ExtNewBlocksOk emptyExt allowed := by
  refine extNewBlocksOk_restrict (fun _ h => by cases h)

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

/-! ## 2. Fractional Caller Frame (`frameHalfPCM`) & Adequacy -/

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

/-! ## 3. Concrete-Memory → `PCMSt` Builders -/

theorem int64_ofInt_toInt_toNat {x : Int64} (h : 0 ≤ x.toInt) :
    Int64.ofInt (x.toInt.toNat : Int) = x := by
  rw [Int.toNat_of_nonneg h]
  rcases x with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2; exact BitVec.ofInt_toInt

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

theorem of_frameHalf_readBytes {m : Mem} {allowed : BlockSet} {b : BlockId} {off : Int64}
    {n : Nat} {bs : List MemByte}
    (hr : m.readBytes b off n = some bs) :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat + n ≤ blk.size ∧
      bs.length = n ∧
      PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b off.toInt.toNat Frac.half bs)
        (frameHalfPCM m allowed) := by
  rcases Option.eq_none_or_eq_some (m.blocks b) with hb | ⟨blk, hb⟩
  · unfold Mem.readBytes at hr; rw [hb] at hr; cases hr
  · unfold Mem.readBytes at hr; rw [hb] at hr
    by_cases hin : Mem.inBounds blk off n = true
    · simp only [hin, guard, ↓reduceIte, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at hr
      subst hr
      obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
      have hlen : (List.map (fun i => blk.bytes (off.toInt.toNat + i)) (List.range n)).length = n := by simp
      refine ⟨blk, hb, hlo, hhi, hlen, add_blockInfo_frameHalf hb ?_⟩
      let h := Heaplet.bytesSlice b off.toInt.toNat Frac.half
        ((List.range n).map fun i => blk.bytes (off.toInt.toNat + i))
      have hc : Heaplet.Compat h (frameHalfPCM m allowed) := by
        refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
        intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
        simp only [h, Heaplet.bytesSlice, List.length_map, List.length_range] at e1
        split at e1
        · next hcond =>
          obtain ⟨rfl, hlo', hhi'⟩ := hcond
          injection e1 with hqv1; simp only [Prod.mk.injEq] at hqv1; obtain ⟨rfl, hv1⟩ := hqv1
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
              rw [← hv1, ← hv2]; simp only [List.getElem_map, List.getElem_range]; congr 1; omega
            · simp [hlt] at e2
        · cases e1
      have hv : Heaplet.ValidIn m h := by
        refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
        intro x i q v e
        simp only [h, Heaplet.bytesSlice, List.length_map, List.length_range] at e
        split at e
        · next hcond =>
          obtain ⟨rfl, hlo', hhi'⟩ := hcond
          injection e with hqv; simp only [Prod.mk.injEq] at hqv; obtain ⟨_, hv'⟩ := hqv
          refine ⟨blk, hb, by omega, ?_⟩
          rw [← hv']; simp only [List.getElem_map, List.getElem_range]; congr 1; omega
        · cases e
      exact ⟨h, rfl, hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩
    · simp only [hin, Bool.false_eq_true, guard, ↓reduceIte, bind, Option.bind] at hr; cases hr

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
    · next hcond => obtain ⟨rfl, _, _⟩ := hcond; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
    · cases e1
  have hv : Heaplet.ValidIn m h := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v e
    simp only [h, Heaplet.bytesSlice, hlen] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo', hhi'⟩ := hcond
      injection e with hqv; simp only [Prod.mk.injEq] at hqv; obtain ⟨_, hv'⟩ := hqv
      refine ⟨blk, hb, by omega, ?_⟩
      rw [← hv']; simp only [bs, List.getElem_map, List.getElem_range]; congr 1; omega
    · cases e
  refine ⟨h, ⟨bs, ⟨Heaplet.empty, h, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨hlen, rfl⟩, rfl⟩⟩,
    hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩

private theorem cty_stripConst_unqual (ty : CTy) : ty.stripConst.unqual = ty.unqual := by
  match ty with
  | .const_ t => exact cty_stripConst_unqual t
  | .typedef _ t => exact cty_stripConst_unqual t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

private theorem sizeofAux_stripConst (tags : TypeEnv) (k : Nat) (ty : CTy) :
    sizeofAux tags k ty.stripConst = sizeofAux tags k ty := by
  match ty with
  | .const_ t => simp only [CTy.stripConst, sizeofAux]; exact sizeofAux_stripConst tags k t
  | .typedef _ t => simp only [CTy.stripConst, sizeofAux]; exact sizeofAux_stripConst tags k t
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

private theorem cty_unqual_not_const (ty : CTy) (t : CTy) : ty.unqual ≠ .const_ t := by
  match ty with
  | .const_ u => exact cty_unqual_not_const u t
  | .typedef _ u => exact cty_unqual_not_const u t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ =>
    intro h; cases h

private theorem cty_unqual_not_typedef (ty : CTy) (n : String) (t : CTy) : ty.unqual ≠ .typedef n t := by
  match ty with
  | .const_ u => exact cty_unqual_not_typedef u n t
  | .typedef _ u => exact cty_unqual_not_typedef u n t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ =>
    intro h; cases h

private theorem decodeInt_go_range : ∀ (bs : List MemByte) (acc n r : Nat),
    acc < 2 ^ (8 * n) →
    Mem.decodeInt.go acc (8 * n) bs = some r →
    r < 2 ^ (8 * (n + bs.length)) ∧
    ∀ (i : Nat) (hi : i < bs.length), bs[i]'hi = .byte (UInt8.ofNat (r >>> (8 * (n + i))))
  | [], acc, n, r, hacc, h => by
    simp only [Mem.decodeInt.go, Option.some.injEq] at h; subst h
    exact ⟨by simpa using hacc, fun i hi => by simp at hi⟩
  | .byte u :: rest, acc, n, r, hacc, h => by
    simp only [Mem.decodeInt.go] at h
    have hu : u.toNat < 2 ^ 8 := u.toBitVec.isLt
    have hacc' : acc ||| (u.toNat <<< (8 * n)) < 2 ^ (8 * (n + 1)) := by
      have h1 : u.toNat <<< (8 * n) < 2 ^ (8 * (n + 1)) := by
        rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (8 * n)) (2 ^ 8)]
        exact Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos (8 * n))
      have h2 : acc < 2 ^ (8 * (n + 1)) := Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.or_lt_two_pow h2 h1
    have hshift : 8 * n + 8 = 8 * (n + 1) := by omega
    rw [hshift] at h
    obtain ⟨hr, hrec⟩ := decodeInt_go_range rest (acc ||| (u.toNat <<< (8 * n))) (n + 1) r hacc' h
    have hgo_low : ∀ (bs' : List MemByte) (a m res : Nat),
        Mem.decodeInt.go a (8 * m) bs' = some res → res % 2 ^ (8 * m) = a % 2 ^ (8 * m) := by
      intro bs'
      induction bs' with
      | nil => intro a m res h0; simp only [Mem.decodeInt.go, Option.some.injEq] at h0; subst h0; rfl
      | cons b0 tl ih =>
        intro a m res h0
        cases b0 with
        | byte w =>
          simp only [Mem.decodeInt.go] at h0
          have hm : 8 * m + 8 = 8 * (m + 1) := by omega
          rw [hm] at h0
          have h1 := ih _ (m + 1) res h0
          have hpow : 2 ^ (8 * m) ∣ 2 ^ (8 * (m + 1)) := Nat.pow_dvd_pow 2 (by omega)
          have h2 : res % 2 ^ (8 * m) = (a ||| (w.toNat <<< (8 * m))) % 2 ^ (8 * m) := by
            have := congrArg (· % 2 ^ (8 * m)) h1
            rwa [Nat.mod_mod_of_dvd _ hpow, Nat.mod_mod_of_dvd _ hpow] at this
          rw [h2]
          apply Nat.eq_of_testBit_eq; intro j
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hj : j < 8 * m
          · have hge : ¬ (8 * m ≤ j) := by omega
            simp [hj, hge]
          · simp [hj]
        | _ => simp [Mem.decodeInt.go] at h0
    refine ⟨by have hlen_eq : n + (rest.length + 1) = n + 1 + rest.length := by omega
               simp only [List.length_cons, hlen_eq]; exact hr, fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero, MemByte.byte.injEq]
      have hmod := hgo_low rest (acc ||| (u.toNat <<< (8 * n))) (n + 1) r h
      have hlo : (r >>> (8 * n)) % 256 = u.toNat := by
        apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < 8
        · have hj1 : 8 * n + j < 8 * (n + 1) := by omega
          have hrbit : r.testBit (8 * n + j) = (acc ||| (u.toNat <<< (8 * n))).testBit (8 * n + j) := by
            have htb := congrArg (fun x => x.testBit (8 * n + j)) hmod
            simp only [Nat.testBit_mod_two_pow, hj1, decide_true, Bool.true_and] at htb
            exact htb
          have hacc0 : acc.testBit (8 * n + j) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega)))
          have hmod256 : ((r >>> (8 * n)) % 256).testBit j = r.testBit (8 * n + j) := by
            rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]
          rw [hmod256, hrbit, Nat.testBit_or, hacc0, Bool.false_or, Nat.testBit_shiftLeft]
          simp [show 8 * n ≤ 8 * n + j by omega, show 8 * n + j - 8 * n = j by omega]
        · have hmod256 : ((r >>> (8 * n)) % 256).testBit j = false := by
            rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_false hj, Bool.false_and]
          have hu0 : u.toNat.testBit j = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [hmod256, hu0]
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change u.toNat = (r >>> (8 * n)) % 256; exact hlo.symm
    | succ j =>
      simp only [List.getElem_cons_succ]
      have h1 := hrec j (by simp at hi; omega)
      have hidx : n + 1 + j = n + (j + 1) := by omega
      rwa [hidx] at h1
  | .undef :: _, _, _, _, _, h | .ptrFrag _ _ _ :: _, _, _, _, _, h | .fnFrag _ _ :: _, _, _, _, _, h => by
    simp [Mem.decodeInt.go] at h

private theorem encodeInt_of_decodeInt {k : IntKind} {bs : List MemByte} {bv : BitVec k.bits}
    (hd : Mem.decodeInt k bs = some bv) : Mem.encodeInt k bv = bs := by
  unfold Mem.decodeInt at hd
  simp only [bind, Option.bind, pure, Pure.pure] at hd
  cases hlen : (bs.length == k.bytes) with
  | false => simp [hlen, guard] at hd
  | true =>
    simp only [hlen, guard_true] at hd
    have hlen' : bs.length = k.bytes := beq_iff_eq.mp hlen
    cases hgo : Mem.decodeInt.go 0 0 bs with
    | none => simp [hgo] at hd
    | some r =>
      simp only [hgo, Option.some.injEq] at hd; subst hd
      obtain ⟨hr, hbytes⟩ := decodeInt_go_range bs 0 0 r (by decide) (by simpa using hgo)
      have hbits : 8 * k.bytes = k.bits := by cases k <;> rfl
      have hlt : r < 2 ^ k.bits := by simpa [hlen', hbits] using hr
      have hbv : (BitVec.ofNat k.bits r).toNat = r := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold Mem.encodeInt
      apply List.ext_getElem
      · simp [hlen']
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, hbv]
        have hb := hbytes i h2
        rw [Nat.zero_add] at hb
        rw [hb]; congr 1
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp

private theorem encodePtr_of_decodePtr_null {bs : List MemByte}
    (hd : Mem.decodePtr bs = some .null) : Mem.encodeNull = bs := by
  unfold Mem.decodePtr at hd
  simp only [bind, Option.bind, pure, Pure.pure] at hd
  cases hlen : (bs.length == 8) with
  | false => simp [hlen, guard] at hd
  | true =>
    simp only [hlen, guard_true] at hd
    have hlen' : bs.length = 8 := beq_iff_eq.mp hlen
    cases hall : bs.all (· == MemByte.byte 0) with
    | true =>
      have hmem := List.all_eq_true.mp hall
      apply List.ext_getElem
      · simp [Mem.encodeNull, hlen']
      · intro i h1 h2
        simp only [Mem.encodeNull, List.getElem_replicate]
        exact (beq_iff_eq.mp (hmem (bs[i]'h2) (List.getElem_mem h2))).symm
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hd
      split at hd
      · simp only [guard, pure, Pure.pure, failure] at hd; split at hd <;> simp at hd
      · simp only [guard, pure, Pure.pure, failure] at hd; split at hd <;> simp at hd
      · cases hd

private theorem encodePtr_of_decodePtr_ptr {bs : List MemByte} {b : BlockId} {off : Int64}
    (hd : Mem.decodePtr bs = some (.ptr b off)) : Mem.encodePtr b off = bs := by
  unfold Mem.decodePtr at hd
  simp only [bind, Option.bind, pure, Pure.pure] at hd
  cases hlen : (bs.length == 8) with
  | false => simp [hlen, guard] at hd
  | true =>
    simp only [hlen, guard_true] at hd
    cases hall : bs.all (· == MemByte.byte 0) with
    | true => simp [hall] at hd
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hd
      split at hd
      · simp only [guard, pure, Pure.pure, failure, Bool.and_eq_true, beq_iff_eq] at hd
        split at hd
        · simp at hd
        · next heq =>
          split at heq
          · next h =>
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
            simp only [Option.some.injEq, Mem.DecodedPtr.ptr.injEq] at hd
            obtain ⟨rfl, rfl⟩ := hd; rfl
          · cases heq
      · simp only [guard, pure, Pure.pure, failure] at hd; split at hd <;> simp at hd
      · cases hd

private theorem encodePtr_of_decodePtr_fnPtr {bs : List MemByte} {sym : SymId}
    (hd : Mem.decodePtr bs = some (.fnPtr sym)) : Mem.encodeFnPtr sym = bs := by
  unfold Mem.decodePtr at hd
  simp only [bind, Option.bind, pure, Pure.pure] at hd
  cases hlen : (bs.length == 8) with
  | false => simp [hlen, guard] at hd
  | true =>
    simp only [hlen, guard_true] at hd
    cases hall : bs.all (· == MemByte.byte 0) with
    | true => simp [hall] at hd
    | false =>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hd
      split at hd
      · simp only [guard, pure, Pure.pure, failure] at hd; split at hd <;> simp at hd
      · simp only [guard, pure, Pure.pure, failure, Bool.and_eq_true, beq_iff_eq] at hd
        split at hd
        · simp at hd
        · next heq =>
          split at heq
          · next h =>
            obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
            simp only [Option.some.injEq, Mem.DecodedPtr.fnPtr.injEq] at hd
            subst hd; rfl
          · cases heq
      · cases hd

/-- Build a `Frac.half` `PointsTo` atom directly from `Sem.readVal tags m b off ty = some v`! -/
theorem of_frameHalf_readVal {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hval : isValueTy ty = true)
    (hr : Sem.readVal tags m b off ty = some v) :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧
      off.toInt.toNat + sizeofTy tags ty ≤ blk.size ∧
      (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags ty = 0 ∧
      PCMSt m (PointsTo tags b off.toInt.toNat Frac.half ty.stripConst v) (frameHalfPCM m allowed) := by
  have hstrip_unq : ty.stripConst.unqual = ty.unqual := cty_stripConst_unqual ty
  have hal_eq : alignofTy tags ty.stripConst = alignofTy tags ty := alignofAux_stripConst tags _ ty
  unfold Sem.readVal at hr
  cases hu : ty.unqual with
  | «int» k =>
    rw [hu] at hr
    simp only [CTy.intKind?, CTy.unqual, bind, Option.bind] at hr
    cases hmb : m.blocks b with
    | none => simp [hmb] at hr
    | some blk =>
      simp only [hmb] at hr
      cases hal : Mem.isAligned blk off k.align with
      | false => simp [hal, guard] at hr
      | true =>
        simp only [hal, guard_true] at hr
        cases hrb : m.readBytes b off k.bytes with
        | none => simp [hrb] at hr
        | some bs =>
          simp only [hrb] at hr
          cases hd : Mem.decodeInt k bs with
          | none => simp [hd] at hr
          | some bv =>
            simp only [hd, pure, Pure.pure, Option.some.injEq] at hr; subst hr
            obtain ⟨blk', hmb', hlo, hhi, hlen, hs⟩ := of_frameHalf_readBytes (allowed := allowed) hrb
            rw [hmb, Option.some.injEq] at hmb'; subst hmb'
            have hszk : sizeofTy tags ty = k.bytes := sizeofTy_scalar tags (by unfold scalarKind?; rw [hu])
            have halk : alignofTy tags ty = k.align := alignofTy_scalar tags (by unfold scalarKind?; rw [hu])
            have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % k.align = 0 := by
              unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
            have henc : encodeTyped? ty.stripConst (.int k bv) = some bs := by
              unfold encodeTyped? scalarKind?; rw [hstrip_unq, hu]; dsimp only [Option.bind, encodeScalar?]
              simp only [↓reduceDIte]; exact congrArg some (encodeInt_of_decodeInt hd)
            refine ⟨blk, rfl, hlo, by rw [hszk]; exact hhi, by rw [halk]; exact hal', hs.conseq ?_⟩
            unfold PointsTo
            exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs
              (psep_pure_intro_left ⟨henc, by rw [hal_eq, halk]; exact hal', by rw [hlen]; exact hhi⟩
                (by pcm_cancel)))
  | enumTy _ isU =>
    rw [hu] at hr
    cases isU with
    | false =>
      simp only [CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hr
      cases hmb : m.blocks b with
      | none => simp [hmb] at hr
      | some blk =>
        simp only [hmb] at hr
        cases hal : Mem.isAligned blk off IntKind.i32.align with
        | false => simp [hal, guard] at hr
        | true =>
          simp only [hal, guard_true] at hr
          cases hrb : m.readBytes b off IntKind.i32.bytes with
          | none => simp [hrb] at hr
          | some bs =>
            simp only [hrb] at hr
            cases hd : Mem.decodeInt .i32 bs with
            | none => simp [hd] at hr
            | some bv =>
              simp only [hd, pure, Pure.pure, Option.some.injEq] at hr; subst hr
              obtain ⟨blk', hmb', hlo, hhi, hlen, hs⟩ := of_frameHalf_readBytes (allowed := allowed) hrb
              rw [hmb, Option.some.injEq] at hmb'; subst hmb'
              have hszk : sizeofTy tags ty = 4 := sizeofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have halk : alignofTy tags ty = 4 := alignofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % 4 = 0 := by
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
              have henc : encodeTyped? ty.stripConst (.int .i32 bv) = some bs := by
                unfold encodeTyped? scalarKind?; rw [hstrip_unq, hu]
                simp only [Bool.false_eq_true, ↓reduceIte, Option.bind, encodeScalar?, ↓reduceDIte]
                exact congrArg some (encodeInt_of_decodeInt hd)
              refine ⟨blk, rfl, hlo, by rw [hszk]; exact hhi, by rw [halk]; exact hal', hs.conseq ?_⟩
              unfold PointsTo
              exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs
                (psep_pure_intro_left ⟨henc, by rw [hal_eq, halk]; exact hal', by rw [hlen]; exact hhi⟩
                  (by pcm_cancel)))
    | true =>
      simp only [CTy.intKind?, CTy.unqual, ↓reduceIte, bind, Option.bind] at hr
      cases hmb : m.blocks b with
      | none => simp [hmb] at hr
      | some blk =>
        simp only [hmb] at hr
        cases hal : Mem.isAligned blk off IntKind.u32.align with
        | false => simp [hal, guard] at hr
        | true =>
          simp only [hal, guard_true] at hr
          cases hrb : m.readBytes b off IntKind.u32.bytes with
          | none => simp [hrb] at hr
          | some bs =>
            simp only [hrb] at hr
            cases hd : Mem.decodeInt .u32 bs with
            | none => simp [hd] at hr
            | some bv =>
              simp only [hd, pure, Pure.pure, Option.some.injEq] at hr; subst hr
              obtain ⟨blk', hmb', hlo, hhi, hlen, hs⟩ := of_frameHalf_readBytes (allowed := allowed) hrb
              rw [hmb, Option.some.injEq] at hmb'; subst hmb'
              have hszk : sizeofTy tags ty = 4 := sizeofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have halk : alignofTy tags ty = 4 := alignofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % 4 = 0 := by
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
              have henc : encodeTyped? ty.stripConst (.int .u32 bv) = some bs := by
                unfold encodeTyped? scalarKind?; rw [hstrip_unq, hu]
                simp only [↓reduceIte, Option.bind, encodeScalar?, ↓reduceDIte]
                exact congrArg some (encodeInt_of_decodeInt hd)
              refine ⟨blk, rfl, hlo, by rw [hszk]; exact hhi, by rw [halk]; exact hal', hs.conseq ?_⟩
              unfold PointsTo
              exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs
                (psep_pure_intro_left ⟨henc, by rw [hal_eq, halk]; exact hal', by rw [hlen]; exact hhi⟩
                  (by pcm_cancel)))
  | ptr el =>
    rw [hu] at hr
    simp only [bind, Option.bind] at hr
    cases hmb : m.blocks b with
    | none => simp [hmb] at hr
    | some blk =>
      simp only [hmb] at hr
      cases hal : Mem.isAligned blk off 8 with
      | false => simp [hal, guard] at hr
      | true =>
        simp only [hal, guard_true] at hr
        cases hrb : m.readBytes b off 8 with
        | none => simp [hrb] at hr
        | some bs =>
          simp only [hrb] at hr
          cases hd : Mem.decodePtr bs with
          | none => simp [hd] at hr
          | some pv =>
            simp only [hd] at hr
            cases pv with
            | null =>
              simp only [pure, Pure.pure, Option.some.injEq] at hr; subst hr
              obtain ⟨blk', hmb', hlo, hhi, hlen, hs⟩ := of_frameHalf_readBytes (allowed := allowed) hrb
              rw [hmb, Option.some.injEq] at hmb'; subst hmb'
              have hszp : sizeofTy tags ty = 8 := sizeofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have halp : alignofTy tags ty = 8 := alignofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
              have henc : encodeTyped? ty.stripConst .null = some bs := by
                unfold encodeTyped? scalarKind?; rw [hstrip_unq, hu]; dsimp only [Option.bind, encodeScalar?]
                exact congrArg some (encodePtr_of_decodePtr_null hd)
              refine ⟨blk, rfl, hlo, by rw [hszp]; exact hhi, by rw [halp]; exact hal', hs.conseq ?_⟩
              unfold PointsTo
              exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs
                (psep_pure_intro_left ⟨henc, by rw [hal_eq, halp]; exact hal', by rw [hlen]; exact hhi⟩
                  (by pcm_cancel)))
            | ptr pb po =>
              simp only [pure, Pure.pure, Option.some.injEq] at hr; subst hr
              obtain ⟨blk', hmb', hlo, hhi, hlen, hs⟩ := of_frameHalf_readBytes (allowed := allowed) hrb
              rw [hmb, Option.some.injEq] at hmb'; subst hmb'
              have hszp : sizeofTy tags ty = 8 := sizeofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have halp : alignofTy tags ty = 8 := alignofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
              have henc : encodeTyped? ty.stripConst (.ptr pb po) = some bs := by
                unfold encodeTyped? scalarKind?; rw [hstrip_unq, hu]; dsimp only [Option.bind, encodeScalar?]
                exact congrArg some (encodePtr_of_decodePtr_ptr hd)
              refine ⟨blk, rfl, hlo, by rw [hszp]; exact hhi, by rw [halp]; exact hal', hs.conseq ?_⟩
              unfold PointsTo
              exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs
                (psep_pure_intro_left ⟨henc, by rw [hal_eq, halp]; exact hal', by rw [hlen]; exact hhi⟩
                  (by pcm_cancel)))
            | fnPtr _ => cases hr
  | fnPtr r ps va =>
    rw [hu] at hr
    simp only [bind, Option.bind] at hr
    cases hmb : m.blocks b with
    | none => simp [hmb] at hr
    | some blk =>
      simp only [hmb] at hr
      cases hal : Mem.isAligned blk off 8 with
      | false => simp [hal, guard] at hr
      | true =>
        simp only [hal, guard_true] at hr
        cases hrb : m.readBytes b off 8 with
        | none => simp [hrb] at hr
        | some bs =>
          simp only [hrb] at hr
          cases hd : Mem.decodePtr bs with
          | none => simp [hd] at hr
          | some pv =>
            simp only [hd] at hr
            cases pv with
            | null =>
              simp only [pure, Pure.pure, Option.some.injEq] at hr; subst hr
              obtain ⟨blk', hmb', hlo, hhi, hlen, hs⟩ := of_frameHalf_readBytes (allowed := allowed) hrb
              rw [hmb, Option.some.injEq] at hmb'; subst hmb'
              have hszp : sizeofTy tags ty = 8 := sizeofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have halp : alignofTy tags ty = 8 := alignofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
              have henc : encodeTyped? ty.stripConst .null = some bs := by
                unfold encodeTyped? scalarKind?; rw [hstrip_unq, hu]; dsimp only [Option.bind, encodeScalar?]
                exact congrArg some (encodePtr_of_decodePtr_null hd)
              refine ⟨blk, rfl, hlo, by rw [hszp]; exact hhi, by rw [halp]; exact hal', hs.conseq ?_⟩
              unfold PointsTo
              exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs
                (psep_pure_intro_left ⟨henc, by rw [hal_eq, halp]; exact hal', by rw [hlen]; exact hhi⟩
                  (by pcm_cancel)))
            | fnPtr sym =>
              simp only [pure, Pure.pure, Option.some.injEq] at hr; subst hr
              obtain ⟨blk', hmb', hlo, hhi, hlen, hs⟩ := of_frameHalf_readBytes (allowed := allowed) hrb
              rw [hmb, Option.some.injEq] at hmb'; subst hmb'
              have hszp : sizeofTy tags ty = 8 := sizeofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have halp : alignofTy tags ty = 8 := alignofTy_scalar tags (by unfold scalarKind?; rw [hu])
              have hal' : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
                unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
              have henc : encodeTyped? ty.stripConst (.fnPtr sym) = some bs := by
                unfold encodeTyped? scalarKind?; rw [hstrip_unq, hu]; dsimp only [Option.bind, encodeScalar?]
                exact congrArg some (encodePtr_of_decodePtr_fnPtr hd)
              refine ⟨blk, rfl, hlo, by rw [hszp]; exact hhi, by rw [halp]; exact hal', hs.conseq ?_⟩
              unfold PointsTo
              exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs
                (psep_pure_intro_left ⟨henc, by rw [hal_eq, halp]; exact hal', by rw [hlen]; exact hhi⟩
                  (by pcm_cancel)))
            | ptr _ _ => cases hr
  | const_ t => exact absurd hu (cty_unqual_not_const ty t)
  | typedef n t => exact absurd hu (cty_unqual_not_typedef ty n t)
  | _ => simp [isValueTy, hu] at hval

/-- Build `PointsToAny` (writable field ownership) on a field inside a `TypedCell` struct! -/
theorem of_frameHalf_fieldAny {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {off : Int64} {st : String} {foff : Nat} {fty : CTy}
    (hall : allowed b)
    (htc : TypedCell tags m (.ptr b off) (.structTy st))
    (hfit : foff + sizeofTy tags fty ≤ sizeofTy tags (.structTy st))
    (hal_dvd : alignofTy tags fty ∣ alignofTy tags (.structTy st))
    (hfoff_dvd : alignofTy tags fty ∣ foff) :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧
      off.toInt.toNat + foff + sizeofTy tags fty ≤ blk.size ∧
      off.toInt.toNat + foff < ptrDiffLimit ∧
      PCMSt m (PointsToAny tags b (off.toInt.toNat + foff) fty) (frameHalfPCM m allowed) := by
  obtain ⟨b', off', blk, heq, hmb, hrw, hin, hal⟩ := htc
  injection heq with hb ho; subst hb ho
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hal_st : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags (.structTy st) = 0 := by
    unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
  have hal_f : (blk.baseAddr.toNat + (off.toInt.toNat + foff)) % alignofTy tags fty = 0 := by
    have h1 : alignofTy tags fty ∣ blk.baseAddr.toNat + off.toInt.toNat :=
      Nat.dvd_trans hal_dvd (Nat.dvd_of_mod_eq_zero hal_st)
    have h2 : alignofTy tags fty ∣ (blk.baseAddr.toNat + off.toInt.toNat) + foff :=
      Nat.dvd_add h1 hfoff_dvd
    rw [Nat.add_assoc] at h2
    exact Nat.mod_eq_zero_of_dvd h2
  have hhi_f : off.toInt.toNat + foff + sizeofTy tags fty ≤ blk.size := by omega
  have hlim_f : off.toInt.toNat + foff < ptrDiffLimit := by
    have := blk.sizeLt; omega
  have hs := of_frameHalf_fullSlice hall hmb hhi_f
  refine ⟨blk, hmb, hlo, hhi_f, hlim_f, hs.conseq ?_⟩
  unfold PointsToAny
  exact pexists_intro (BlockMeta.ofBlock blk) (psep_pure_intro_left ⟨hrw, hal_f, hhi_f⟩ (Entails.refl _))

/-- Build TWO disjoint `PointsToAny` atoms inside the SAME `TypedCell` struct! -/
theorem of_frameHalf_twoFieldsAny {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {off : Int64} {st : String} {foff1 foff2 : Nat} {fty1 fty2 : CTy}
    (hall : allowed b)
    (htc : TypedCell tags m (.ptr b off) (.structTy st))
    (hfit1 : foff1 + sizeofTy tags fty1 ≤ sizeofTy tags (.structTy st))
    (hfit2 : foff2 + sizeofTy tags fty2 ≤ sizeofTy tags (.structTy st))
    (hdisj : foff1 + sizeofTy tags fty1 ≤ foff2 ∨ foff2 + sizeofTy tags fty2 ≤ foff1)
    (hdvd1 : alignofTy tags fty1 ∣ alignofTy tags (.structTy st))
    (hfoff1 : alignofTy tags fty1 ∣ foff1)
    (hdvd2 : alignofTy tags fty2 ∣ alignofTy tags (.structTy st))
    (hfoff2 : alignofTy tags fty2 ∣ foff2) :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧
      off.toInt.toNat + foff1 < ptrDiffLimit ∧ off.toInt.toNat + foff2 < ptrDiffLimit ∧
      PCMSt m (PointsToAny tags b (off.toInt.toNat + foff1) fty1 ∗
               PointsToAny tags b (off.toInt.toNat + foff2) fty2) (frameHalfPCM m allowed) := by
  obtain ⟨b', off', blk, heq, hmb, hrw, hin, hal⟩ := htc
  injection heq with hb ho; subst hb ho
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hal_st : (blk.baseAddr.toNat + off.toInt.toNat) % alignofTy tags (.structTy st) = 0 := by
    unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
  have mkAl : ∀ foff fty, alignofTy tags fty ∣ alignofTy tags (.structTy st) → alignofTy tags fty ∣ foff →
      (blk.baseAddr.toNat + (off.toInt.toNat + foff)) % alignofTy tags fty = 0 := fun foff fty hd hf => by
    have h1 := Nat.dvd_add (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hal_st)) hf
    rw [Nat.add_assoc] at h1; exact Nat.mod_eq_zero_of_dvd h1
  have hal1 := mkAl foff1 fty1 hdvd1 hfoff1
  have hal2 := mkAl foff2 fty2 hdvd2 hfoff2
  have hhi1 : off.toInt.toNat + foff1 + sizeofTy tags fty1 ≤ blk.size := by omega
  have hhi2 : off.toInt.toNat + foff2 + sizeofTy tags fty2 ≤ blk.size := by omega
  have hlim1 : off.toInt.toNat + foff1 < ptrDiffLimit := by have := blk.sizeLt; omega
  have hlim2 : off.toInt.toNat + foff2 < ptrDiffLimit := by have := blk.sizeLt; omega
  let o1 := off.toInt.toNat + foff1
  let o2 := off.toInt.toNat + foff2
  let n1 := sizeofTy tags fty1
  let n2 := sizeofTy tags fty2
  let bs1 := (List.range n1).map fun i => blk.bytes (o1 + i)
  let bs2 := (List.range n2).map fun i => blk.bytes (o2 + i)
  let h1 := Heaplet.bytesSlice b o1 Frac.full bs1
  let h2 := Heaplet.bytesSlice b o2 Frac.full bs2
  have hc12 : Heaplet.Compat h1 h2 := by
    refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [h1, h2, Heaplet.bytesSlice, bs1, bs2, List.length_map, List.length_range] at e1 e2
    split at e1
    · split at e2
      · next hc1 hc2 => omega
      · cases e2
    · cases e1
  have hcF : Heaplet.Compat (Heaplet.op h1 h2) (frameHalfPCM m allowed) := by
    refine ⟨?_, (fun _ _ _ e _ => by simp [Heaplet.op, h1, h2, Heaplet.bytesSlice] at e), fun _ => Or.inl (by simp [Heaplet.op, h1, h2, Heaplet.bytesSlice])⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [Heaplet.op] at e1
    cases eh1 : h1.bytes (x, i) with
    | some _ =>
      simp only [h1, Heaplet.bytesSlice] at eh1
      split at eh1
      · next hc => obtain ⟨rfl, _, _⟩ := hc; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · cases eh1
    | none =>
      rw [eh1] at e1
      simp only [h2, Heaplet.bytesSlice] at e1
      split at e1
      · next hc => obtain ⟨rfl, _, _⟩ := hc; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · cases e1
  have mkValid : ∀ o n (hh : o + n ≤ blk.size),
      Heaplet.ValidIn m (Heaplet.bytesSlice b o Frac.full ((List.range n).map fun i => blk.bytes (o + i))) := by
    intro o n hh
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v e
    simp only [Heaplet.bytesSlice, List.length_map, List.length_range] at e
    split at e
    · next hc =>
      obtain ⟨rfl, h1', h2'⟩ := hc
      injection e with hqv; simp only [Prod.mk.injEq] at hqv; obtain ⟨_, hv'⟩ := hqv
      refine ⟨blk, hmb, by omega, ?_⟩
      rw [← hv']; simp only [List.getElem_map, List.getElem_range]; congr 1; omega
    · cases e
  have hv12 : Heaplet.ValidIn m (Heaplet.op h1 h2) :=
    (Heaplet.ValidIn.op_iff hc12).mpr ⟨mkValid o1 n1 hhi1, mkValid o2 n2 hhi2⟩
  have hsRaw : PCMSt m (Uninit b o1 n1 ∗ Uninit b o2 n2) (frameHalfPCM m allowed) := by
    refine ⟨Heaplet.op h1 h2, ⟨h1, h2, hc12, rfl, ?_, ?_⟩, hcF,
      (Heaplet.ValidIn.op_iff hcF).mpr ⟨hv12, validIn_frameHalfPCM m allowed⟩⟩
    · exact ⟨bs1, ⟨Heaplet.empty, h1, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨by simp [bs1], rfl⟩, rfl⟩⟩
    · exact ⟨bs2, ⟨Heaplet.empty, h2, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨by simp [bs2], rfl⟩, rfl⟩⟩
  have hsBI := add_blockInfo_frameHalf hmb hsRaw
  refine ⟨blk, hmb, hlo, hlim1, hlim2, hsBI.conseq ?_⟩
  have hdup : BlockInfo b (BlockMeta.ofBlock blk) ∗ (Uninit b o1 n1 ∗ Uninit b o2 n2) ⊢
      (BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b o1 n1) ∗
      (BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b o2 n2) := by pcm_cancel
  refine hdup.trans (psep_mono ?_ ?_)
  · unfold PointsToAny; exact pexists_intro (BlockMeta.ofBlock blk) (psep_pure_intro_left ⟨hrw, hal1, hhi1⟩ (Entails.refl _))
  · unfold PointsToAny; exact pexists_intro (BlockMeta.ofBlock blk) (psep_pure_intro_left ⟨hrw, hal2, hhi2⟩ (Entails.refl _))

/-! ## 4. Top-Level `WP` Call Wrappers & `GlobalsKept` Helpers -/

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
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' →
      Φ .void m' os') :
    WP prog cfg ext n s Φ := by
  refine WP.call g hd hValid hsig hco (hs.conseq (psep_emp_right _).mpr) hpreOS ?_
  intro rv m' os' hsPost hpostOS
  have hΦ := hk rv m' os' (hsPost.conseq (psep_emp_right _).mp) hpostOS
  have hfs : m'.freeStack [] = m' := freeStack_nil m'
  refine WP.of_det (s' := .returned .void m' os') ?_ (WP.ret hΦ)
  unfold stepDet; simp [Cont.topRetTy, hv, unwindReturn, hfs]

theorem globalsKept_of_frame_empty {errno : BlockId} {m0 m m' : Mem}
    (kept : GlobalsKept errno m0 m) (hfr : FramePreserved m m' (fun _ => False)) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hgk
  have hm := kept b blk hb0 hne hgk
  exact (hfr.1 b (by simp [hm]) (fun h => h)).trans hm

theorem globalsKept_of_frame_disjoint {errno : BlockId} {m0 m m' : Mem} {p : Val}
    (kept : GlobalsKept errno m0 m)
    (hdisj : DisjointFrom p (LibGlobals errno m0))
    (hfr : FramePreserved m m' (writes [p])) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hgk
  have hnot : ¬ writes [p] b := by
    rintro ⟨q, hq, hpb⟩
    rw [List.mem_singleton] at hq; subst hq
    exact hdisj b hpb ⟨blk, hb0, hne, hgk⟩
  have hm := kept b blk hb0 hne hgk
  exact (hfr.1 b (by simp [hm]) hnot).trans hm

end Libssh2.Proof.PCM
