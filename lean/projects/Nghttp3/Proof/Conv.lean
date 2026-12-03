import Nghttp3.Proof.ConvPut
import Nghttp3.Proof.ConvGet

namespace Nghttp3.Proof.Conv

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Spec Nghttp3.Conv Nghttp3.Str Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.LoopFreeTerm

/-! ## 4. Full `Goal.safety` Bridge (`conv_calls`) for All 5 Public APIs -/

private theorem readU64_of_pointsToRW {tags : TypeEnv} {m : Mem} {b o : Nat} {v : BitVec 64}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsToRW tags b o (.int .u64) (.int .u64 v) ∗ R) F) :
    readU64? m (.ptr b (Int64.ofInt (o : Int))) = some v.toNat := by
  have hrd := PCMSt.readPointsToRW (tags := tags) rfl hs
  have hrd0 : Sem.readVal [] m b (Int64.ofInt (o : Int)) (.int .u64) = some (.int .u64 v) := by
    unfold Sem.readVal at hrd ⊢; simp only [CTy.unqual] at hrd ⊢; exact hrd
  simp [readU64?, hrd0]; rfl

private theorem readI64_of_pointsToRW {tags : TypeEnv} {m : Mem} {b o : Nat} {v : BitVec 64}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (PointsToRW tags b o (.int .i64) (.int .i64 v) ∗ R) F) :
    Sem.readVal [] m b (Int64.ofInt (o : Int)) (.int .i64) = some (.int .i64 v) := by
  have hrd := PCMSt.readPointsToRW (tags := tags) rfl hs
  unfold Sem.readVal at hrd ⊢; simp only [CTy.unqual] at hrd ⊢; exact hrd

/-- Same-block slicing bridge: given full ownership of block `b`, `VarintAt m (.ptr b oP) bs`,
and `TypedCell tags m (.ptr b oD) ty`, build `(Rdest, Rafter)` with exact entailment
`BlockInfo b bm ∗ BytesAt b oP Frac.full bs ∗ Rdest ⊢ PointsToAny tags b oD ty ∗ Rafter`
and valid initial `PCMSt` under `frameHalfPCM m allowed`. -/
private theorem sameBlock_varint_bridge {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {blk : Block} {oD oP : Nat} {ty : CTy} {bs : List UInt8}
    (hall : allowed b) (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hal : (blk.baseAddr.toNat + oD) % alignofTy tags ty = 0)
    (hhiD : oD + sizeofTy tags ty ≤ blk.size)
    (hhiP : oP + bs.length ≤ blk.size)
    (hread : m.readBytes b (Int64.ofInt (oP : Int)) bs.length = some (bs.map MemByte.byte))
    (hlimP : oP + bs.length < ptrDiffLimit) :
    ∃ Rdest Rafter,
      (BlockInfo b (BlockMeta.ofBlock blk) ∗ BytesAt b oP Frac.full bs ∗ Rdest ⊢
        PointsToAny tags b oD ty ∗ Rafter) ∧
      PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ BytesAt b oP Frac.full bs ∗ Rdest)
        (frameHalfPCM m allowed) := by
  let fullBytes : List MemByte := (List.range blk.size).map blk.bytes
  have hfullLen : fullBytes.length = blk.size := by simp [fullBytes]
  let preP := fullBytes.take oP
  let sufP := fullBytes.drop (oP + bs.length)
  have hsliceP : (fullBytes.drop oP).take bs.length = bs.map MemByte.byte := by
    unfold Mem.readBytes at hread
    rw [hb] at hread
    have hin : Mem.inBounds blk (Int64.ofInt (oP : Int)) bs.length = true := by
      rw [inBounds_iff, int64_ofNat_toInt (by omega)]; exact ⟨by omega, by simpa using hhiP⟩
    simp only [hin, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at hread
    rw [int64_ofNat_toInt (by omega), Int.toNat_natCast] at hread
    rw [← hread]
    apply List.ext_getElem
    · simp [fullBytes]; omega
    · intro i h1 h2
      simp only [fullBytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  have hdecompP : fullBytes = preP ++ bs.map MemByte.byte ++ sufP := by
    have h1 := List.take_append_drop oP fullBytes
    have h2 := List.take_append_drop bs.length (fullBytes.drop oP)
    rw [hsliceP, List.drop_drop] at h2
    rw [← h2, ← List.append_assoc] at h1
    exact h1.symm
  have hprePLen : preP.length = oP := by simp [preP, hfullLen]; omega
  let Rdest : PProp := PointsToRaw b 0 Frac.full preP ∗ PointsToRaw b (oP + bs.length) Frac.full sufP
  let Rafter : PProp := PointsToRaw b 0 Frac.full (fullBytes.take oD) ∗
    PointsToRaw b (oD + sizeofTy tags ty) Frac.full (fullBytes.drop (oD + sizeofTy tags ty))
  have htrans : BlockInfo b (BlockMeta.ofBlock blk) ∗ BytesAt b oP Frac.full bs ∗ Rdest ⊢
      PointsToAny tags b oD ty ∗ Rafter := by
    have hglue : BytesAt b oP Frac.full bs ∗ Rdest ⊢ PointsToRaw b 0 Frac.full fullBytes := by
      unfold BytesAt Rdest
      have h1 : PointsToRaw b 0 Frac.full preP ∗ PointsToRaw b oP Frac.full (bs.map MemByte.byte) ⊢
          PointsToRaw b 0 Frac.full (preP ++ bs.map MemByte.byte) := by
        simpa [hprePLen] using (PointsToRaw_append b 0 Frac.full preP (bs.map MemByte.byte)).mpr
      have h2 : PointsToRaw b 0 Frac.full (preP ++ bs.map MemByte.byte) ∗ PointsToRaw b (oP + bs.length) Frac.full sufP ⊢
          PointsToRaw b 0 Frac.full ((preP ++ bs.map MemByte.byte) ++ sufP) := by
        have hlen12 : (preP ++ bs.map MemByte.byte).length = oP + bs.length := by simp [hprePLen]
        simpa [hlen12] using (PointsToRaw_append b 0 Frac.full (preP ++ bs.map MemByte.byte) sufP).mpr
      rw [hdecompP]
      calc PointsToRaw b oP Frac.full (bs.map MemByte.byte) ∗
            (PointsToRaw b 0 Frac.full preP ∗ PointsToRaw b (oP + bs.length) Frac.full sufP)
          ⊢ (PointsToRaw b 0 Frac.full preP ∗ PointsToRaw b oP Frac.full (bs.map MemByte.byte)) ∗
            PointsToRaw b (oP + bs.length) Frac.full sufP := by pcm_cancel
        _ ⊢ PointsToRaw b 0 Frac.full (preP ++ bs.map MemByte.byte) ∗ PointsToRaw b (oP + bs.length) Frac.full sufP :=
            psep_mono_left h1
        _ ⊢ PointsToRaw b 0 Frac.full ((preP ++ bs.map MemByte.byte) ++ sufP) := h2
    have hsplitD : PointsToRaw b 0 Frac.full fullBytes ⊢ Uninit b oD (sizeofTy tags ty) ∗ Rafter := by
      let midD := (fullBytes.drop oD).take (sizeofTy tags ty)
      have hmidLen : midD.length = sizeofTy tags ty := by simp [midD, hfullLen]; omega
      have htakeLen : (fullBytes.take oD).length = oD := by simp [hfullLen]; omega
      have hdecompD : fullBytes = (fullBytes.take oD ++ midD) ++ fullBytes.drop (oD + sizeofTy tags ty) := by
        have h1 := List.take_append_drop oD fullBytes
        have h2 := List.take_append_drop (sizeofTy tags ty) (fullBytes.drop oD)
        rw [List.drop_drop] at h2
        rw [← h2, ← List.append_assoc] at h1
        exact h1.symm
      have hlen12 : (fullBytes.take oD ++ midD).length = oD + sizeofTy tags ty := by simp [htakeLen, hmidLen]
      rw [hdecompD]
      have s1 := (PointsToRaw_append b 0 Frac.full (fullBytes.take oD ++ midD) (fullBytes.drop (oD + sizeofTy tags ty))).mp
      rw [Nat.zero_add, hlen12] at s1
      have s2 := (PointsToRaw_append b 0 Frac.full (fullBytes.take oD) midD).mp
      rw [Nat.zero_add, htakeLen] at s2
      have hU : PointsToRaw b oD Frac.full midD ⊢ Uninit b oD (sizeofTy tags ty) :=
        pexists_intro midD (psep_pure_intro_left hmidLen (Entails.refl _))
      exact s1.trans ((psep_mono_left (s2.trans (psep_mono_right hU))).trans (by unfold Rafter; pcm_cancel))
    have hAny : BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b oD (sizeofTy tags ty) ⊢ PointsToAny tags b oD ty := by
      unfold PointsToAny
      exact pexists_intro (BlockMeta.ofBlock blk) (psep_pure_intro_left ⟨hrw, hal, hhiD⟩ (Entails.refl _))
    calc BlockInfo b (BlockMeta.ofBlock blk) ∗ BytesAt b oP Frac.full bs ∗ Rdest
        ⊢ BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b 0 Frac.full fullBytes := psep_mono_right hglue
      _ ⊢ BlockInfo b (BlockMeta.ofBlock blk) ∗ (Uninit b oD (sizeofTy tags ty) ∗ Rafter) :=
          psep_mono_right hsplitD
      _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b oD (sizeofTy tags ty)) ∗ Rafter := by pcm_cancel
      _ ⊢ PointsToAny tags b oD ty ∗ Rafter := psep_mono_left hAny
  have hsFull : PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b 0 Frac.full fullBytes)
      (frameHalfPCM m allowed) := by
    refine add_blockInfo_frameHalf hb ?_
    let h := Heaplet.bytesSlice b 0 Frac.full fullBytes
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
      simp only [h, Heaplet.bytesSlice, hfullLen] at e
      split at e
      · next hcond =>
        obtain ⟨rfl, _, hhi'⟩ := hcond
        injection e with hqv; simp only [Prod.mk.injEq] at hqv; obtain ⟨_, hv'⟩ := hqv
        refine ⟨blk, hb, by omega, ?_⟩
        rw [← hv']; simp [fullBytes]
      · cases e
    exact ⟨h, rfl, hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩
  refine ⟨Rdest, Rafter, htrans, hsFull.conseq ?_⟩
  rw [hdecompP]
  have s1 := (PointsToRaw_append b 0 Frac.full (preP ++ bs.map MemByte.byte) sufP).mp
  have hlen12 : (preP ++ bs.map MemByte.byte).length = oP + bs.length := by simp [hprePLen]
  rw [Nat.zero_add, hlen12] at s1
  have s2 := (PointsToRaw_append b 0 Frac.full preP (bs.map MemByte.byte)).mp
  rw [Nat.zero_add, hprePLen] at s2
  exact (psep_mono_right (s1.trans (psep_mono_left s2))).trans (by unfold BytesAt Rdest; pcm_cancel)

/-- Top-level `WP` wrapper from a single `PCMFnValid` call at `callState` (`returnVal` into `.stop rt`). -/
private theorem wp_of_callState {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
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

private theorem int64_ofInt_toInt_toNat {x : Int64} (h : 0 ≤ x.toInt) :
    Int64.ofInt (x.toInt.toNat : Int) = x := by
  rw [Int.toNat_of_nonneg h]
  rcases x with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2; exact BitVec.ofInt_toInt

private theorem castVal_u64_self (m : Mem) (ty : CTy) (hu : ty.unqual = .int .u64)
    (v : BitVec IntKind.u64.bits) :
    castVal m ty (.int .u64 v) = some (.int .u64 v) := by
  unfold castVal; rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, IntKind.signed, ofIntCast, Bool.false_eq_true,
    ↓reduceIte, Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 2 ^ 64 := v.isLt
  simp only [BitVec.toNat_ofInt, IntKind.bits]; omega

private theorem readable_of_readBytes_bytes {m : Mem} {b : BlockId} {off : Int64} {bs : List UInt8}
    (hr : m.readBytes b off bs.length = some (bs.map MemByte.byte)) :
    Readable m (.ptr b off) bs.length := by
  unfold Mem.readBytes at hr
  cases hb : m.blocks b with
  | none => rw [hb] at hr; cases hr
  | some blk =>
    rw [hb] at hr
    by_cases hin : Mem.inBounds blk off bs.length = true
    · simp only [bind, Option.bind, hin, guard_true, pure, Pure.pure, Option.some.injEq] at hr
      refine ⟨b, off, blk, rfl, hb, hin, fun i hi => ⟨bs[i]'hi, ?_⟩⟩
      have hget := congrArg (fun l => l[i]?) hr
      simp [hi] at hget
      exact hget
    · simp only [bind, Option.bind, hin, guard, Bool.false_eq_true, ↓reduceIte] at hr; cases hr

set_option maxRecDepth 20000 in
/-- Top-level `Goal.safety` proof for all 9 public contracts in `Nghttp3.Conv.convTUContracts`! -/
theorem conv_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Nghttp3.Conv.convTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨hfGU, hpGU, hfGUL, hpGUL, hfGV, hpGV, hfPU, hpPU, hfPUL, hpPUL⟩,
    ⟨hfP64, hpP64, hfP32, hpP32, hfP16, hpP16, hfOrd, hfCpy, hpCpy, hfMemcpy, hpMemcpy⟩,
    ⟨hstat, hgenv, henum, hszU8, hszCU8⟩⟩ := conv_link hi
  obtain ⟨_, ⟨_, _, _, _, _, _, hpOrd, _, _, _, _⟩, _⟩ := wave6_protos hi
  have hextMemcpy : ∀ args m os out, ngExtNoAlloc "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
    intro args m os out
    have h := restrictExt_mem Libc.ExtStep ["memcpy", "memset", "free"] (f := "memcpy") (by decide)
    change restrictExt Libc.ExtStep ["memcpy", "memset", "free"] "memcpy" args m os out ↔ _
    rw [h]
  have hfUnreach : prog.fns "nghttp3_unreachable_fail" = none := by rw [(error_link hi).1]; rfl
  have hfAssert : prog.fns "__assert_fail" = none := by rw [(error_link hi).1]; rfl
  have hkept_frame : ∀ {m' : Mem} {p : Val},
      DisjointFrom p (LibGlobals os0.errnoBlk m0) →
      FramePreserved m m' (writes [p]) → GlobalsKept os0.errnoBlk m0 m' := by
    intro m' p hdisj hfr b blk hb0 hne hgk
    have hnot : ¬ writes [p] b := by
      rintro ⟨q, hq, hpb⟩
      rw [List.mem_singleton] at hq; subst hq
      exact hdisj b hpb ⟨blk, hb0, hne, hgk⟩
    have hpres := kept b blk hb0 hne hgk
    exact (hfr.1 b (by simp [hpres]) hnot).trans hpres
  have hkept_empty : ∀ {m' : Mem},
      FramePreserved m m' (writes []) → GlobalsKept os0.errnoBlk m0 m' := by
    intro m' hfr b blk hb0 hne hgk
    have hpres := kept b blk hb0 hne hgk
    exact (hfr.1 b (by simp [hpres]) (by simp [writes])).trans hpres
  -- Bottom-up `CalleeTerminates` chain on `(prog, strict, Libc.ExtStep)`
  have hctMemcpy : CalleeTerminates prog strict Libc.ExtStep "memcpy" :=
    calleeTerminates_ext hfMemcpy (libcExtStep_total "memcpy")
  have hctUnreach : CalleeTerminates prog strict Libc.ExtStep "nghttp3_unreachable_fail" :=
    calleeTerminates_ext hfUnreach (libcExtStep_total "nghttp3_unreachable_fail")
  have hctAssert : CalleeTerminates prog strict Libc.ExtStep "__assert_fail" :=
    calleeTerminates_ext hfAssert (libcExtStep_total "__assert_fail")
  have hctCpy : CalleeTerminates prog strict Libc.ExtStep "nghttp3_cpymem" := by
    refine calleeTerminates_internal (fun s => s == "memcpy") hfCpy (by decide)
      (by intro p hp; simp [strTU_fn_nghttp3_cpymem] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctMemcpy)
  have hctP16 : CalleeTerminates prog strict Libc.ExtStep "nghttp3_put_uint16be" := by
    refine calleeTerminates_internal (fun s => s == "nghttp3_cpymem") hfP16 (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_put_uint16be] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctCpy)
  have hctP32 : CalleeTerminates prog strict Libc.ExtStep "nghttp3_put_uint32be" := by
    refine calleeTerminates_internal (fun s => s == "nghttp3_cpymem") hfP32 (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_put_uint32be] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctCpy)
  have hctP64 : CalleeTerminates prog strict Libc.ExtStep "nghttp3_put_uint64be" := by
    refine calleeTerminates_internal (fun s => s == "nghttp3_cpymem") hfP64 (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_put_uint64be] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctCpy)
  have hctGU : CalleeTerminates prog strict Libc.ExtStep "nghttp3_get_uvarint" := by
    refine calleeTerminates_internal (fun s => s == "memcpy" || s == "nghttp3_unreachable_fail") hfGU (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_get_uvarint] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with rfl | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with rfl | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hctMemcpy; exact hctUnreach)
  -- Bottom-up `PCMFnValid` chain on `(prog, strict, ngExtNoAlloc)`
  have hCpyValid : ∀ n, PCMFnValid prog strict ngExtNoAlloc n "nghttp3_cpymem" cpymemSpec :=
    fun n => PCMBodyValid.to_fnValid hfCpy ⟨rfl, rfl, rfl⟩
      (fun i => cpymem_body (n := i) hfMemcpy hpMemcpy (by rw [hstat, hgenv]; rfl) (henum "memcpy" (by decide)) hextMemcpy) n
  have hP16Valid : ∀ n, PCMFnValid prog strict ngExtNoAlloc n "nghttp3_put_uint16be" putUint16beSpec :=
    fun n => PCMBodyValid.to_fnValid hfP16 ⟨rfl, rfl, rfl⟩
      (fun i => put_uint16be_body (n := i) (hCpyValid i) hpCpy (by rw [hstat, hgenv]; rfl) (henum "nghttp3_cpymem" (by decide))) n
  have hP32Valid : ∀ n, PCMFnValid prog strict ngExtNoAlloc n "nghttp3_put_uint32be" putUint32beSpec :=
    fun n => PCMBodyValid.to_fnValid hfP32 ⟨rfl, rfl, rfl⟩
      (fun i => put_uint32be_body (n := i) (hCpyValid i) hpCpy (by rw [hstat, hgenv]; rfl) (henum "nghttp3_cpymem" (by decide))) n
  have hP64Valid : ∀ n, PCMFnValid prog strict ngExtNoAlloc n "nghttp3_put_uint64be" putUint64beSpec :=
    fun n => PCMBodyValid.to_fnValid hfP64 ⟨rfl, rfl, rfl⟩
      (fun i => put_uint64be_body (n := i) (hCpyValid i) hpCpy (by rw [hstat, hgenv]; rfl) (henum "nghttp3_cpymem" (by decide))) n
  have hGUValid : ∀ n, PCMFnValid prog strict ngExtNoAlloc n "nghttp3_get_uvarint" (getUvarintSpec prog.tags) :=
    fun n => PCMBodyValid.to_fnValid hfGU ⟨rfl, rfl, rfl⟩
      (fun i => get_uvarint_body (n := i) hfMemcpy hpMemcpy (by rw [hstat, hgenv]; rfl) (henum "memcpy" (by decide)) hextMemcpy) n
  -- Split into the 9 public contracts in `convTUContracts`
  change c ∈ [nghttp3_get_uvarint_contract, nghttp3_get_uvarintlen_contract,
    nghttp3_get_varint_contract, nghttp3_put_uint64be_contract, nghttp3_put_uint32be_contract,
    nghttp3_put_uint16be_contract, nghttp3_put_uvarint_contract, nghttp3_put_uvarintlen_contract,
    nghttp3_ord_stream_id_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. nghttp3_get_uvarint
    rcases args with _ | ⟨dest, _ | ⟨p, _ | _⟩⟩ <;> try cases hlen
    have hcall : ∃ s, callState prog env m os "nghttp3_get_uvarint" [dest, p] = some s := by
      unfold callState; rw [hpGU]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨htc, hdisj, bs0, hvar0⟩ := hpre
    obtain ⟨bd, offD, blkD, rfl, hbd, hrwD, hinD, halD⟩ := htc
    obtain ⟨bp, offP, b0, rfl, hhead0, hlen0, hread0⟩ := hvar0
    obtain ⟨hloD, hhiD⟩ := inBounds_iff.mp hinD
    have hsz8 : sizeofTy prog.tags (.int .u64) = 8 :=
      sizeofTy_scalar prog.tags (rfl : scalarKind? (.int .u64) = some (.int .u64))
    have hal8 : alignofTy prog.tags (.int .u64) = 8 :=
      alignofTy_scalar prog.tags (rfl : scalarKind? (.int .u64) = some (.int .u64))
    rw [hsz8] at hhiD
    have halD' : (blkD.baseAddr.toNat + offD.toInt.toNat) % 8 = 0 := by
      unfold Mem.isAligned at halD; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hal8] at halD; exact halD.2
    have hlimD : offD.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiD blkD.sizeLt
    have hoffD_eq : Int64.ofInt (offD.toInt.toNat : Int) = offD := int64_ofInt_toInt_toNat hloD
    have hallowD : writes [.ptr bd offD] bd := ⟨.ptr bd offD, List.Mem.head _, rfl⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_get_uvarint"
        (.fnPtr (.ptr (.const_ u8Ty)) [.ptr u64Ty, .ptr (.const_ u8Ty)] false)
        [(.ptr bd offD, .void), (.ptr bp offP, .void)]
        [] .returnVal env [] m os (.stop (.ptr (.const_ u8Ty)))) := by
      unfold callState at hcall; rw [hpGU] at hcall; injection hcall with hs; subst hs; rfl
    obtain ⟨blkP, hbp, hloP, hhiP, _, _⟩ := of_frameHalf_readBytes (allowed := writes [.ptr bd offD]) hread0
    have hlimP : offP.toInt.toNat + bs0.length < ptrDiffLimit := Nat.lt_of_le_of_lt hhiP blkP.sizeLt
    have hoffP_eq : Int64.ofInt (offP.toInt.toNat : Int) = offP := int64_ofInt_toInt_toNat hloP
    have hco : coerceCallArgs m [.ptr u64Ty, .ptr (.const_ u8Ty)] false
        [(.ptr bd offD, .void), (.ptr bp offP, .void)] =
        some [.ptr bd (Int64.ofInt (offD.toInt.toNat : Int)), .ptr bp (Int64.ofInt (offP.toInt.toNat : Int))] := by
      rw [hoffD_eq, hoffP_eq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, u64Ty, u8Ty]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (PointsToRW prog.tags bd offD.toInt.toNat (.int .u64) (.int .u64 (uvarintVal bs0).toBitVec))
            (frameHalfPCM m (writes [.ptr bd offD])) ∧
          rv = .ptr bp (Int64.ofInt ((offP.toInt.toNat + bs0.length : Nat) : Int))) := by
      intro n
      by_cases hbe : bd = bp
      · subst hbe
        rw [hbd, Option.some.injEq] at hbp; subst hbp
        obtain ⟨Rdest, Rafter, htrans, hsInit⟩ := sameBlock_varint_bridge (tags := prog.tags)
          (ty := .int .u64) hallowD hbd hrwD (by rw [hal8]; exact halD') (by rw [hsz8]; exact hhiD) hhiP (by rwa [hoffP_eq]) hlimP
        refine wp_of_callState hd (hGUValid n) rfl hco
          (g := (bd, offD.toInt.toNat, bd, offP.toInt.toNat, BlockMeta.ofBlock blkD, Frac.full, bs0, Rdest, Rafter))
          (hsInit.intro_pure_left ⟨rfl, ⟨b0, hhead0, hlen0⟩, hlimD, hhiP, hlimP, htrans, Or.inl rfl⟩)
          trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
        exact ⟨_, rfl, hsPost'.drop_right, rfl⟩
      · obtain ⟨blkP', hbp', _, hhiP', _, hsInit⟩ := of_frameHalf_full_and_half hbe hallowD hbd hhiD hread0
        rw [hbp, Option.some.injEq] at hbp'; subst hbp'
        have hAnyD : BlockInfo bd (BlockMeta.ofBlock blkD) ∗ Uninit bd offD.toInt.toNat 8 ⊢
            PointsToAny prog.tags bd offD.toInt.toNat (.int .u64) :=
          pexists_intro (BlockMeta.ofBlock blkD) (psep_pure_intro_left ⟨hrwD, by rw [hal8]; exact halD', by rw [hsz8]; exact hhiD⟩ (by rw [hsz8]; exact Entails.refl _))
        have hsInit' : PCMSt m (BlockInfo bp (BlockMeta.ofBlock blkP) ∗ BytesAt bp offP.toInt.toNat Frac.half bs0 ∗
            PointsToAny prog.tags bd offD.toInt.toNat (.int .u64)) (frameHalfPCM m (writes [.ptr bd offD])) := by
          refine hsInit.conseq ?_
          unfold BytesAt
          exact (by pcm_cancel : _ ⊢ BlockInfo bp (BlockMeta.ofBlock blkP) ∗ PointsToRaw bp offP.toInt.toNat Frac.half (bs0.map MemByte.byte) ∗
            (BlockInfo bd (BlockMeta.ofBlock blkD) ∗ Uninit bd offD.toInt.toNat 8)).trans
            (psep_mono_right (psep_mono_right hAnyD))
        have htrans : BlockInfo bp (BlockMeta.ofBlock blkP) ∗ BytesAt bp offP.toInt.toNat Frac.half bs0 ∗
            PointsToAny prog.tags bd offD.toInt.toNat (.int .u64) ⊢
            PointsToAny prog.tags bd offD.toInt.toNat (.int .u64) ∗
            (BytesAt bp offP.toInt.toNat Frac.half bs0 ∗ BlockInfo bp (BlockMeta.ofBlock blkP)) := by pcm_cancel
        refine wp_of_callState hd (hGUValid n) rfl hco
          (g := (bd, offD.toInt.toNat, bp, offP.toInt.toNat, BlockMeta.ofBlock blkP, Frac.half, bs0,
            PointsToAny prog.tags bd offD.toInt.toNat (.int .u64),
            BytesAt bp offP.toInt.toNat Frac.half bs0 ∗ BlockInfo bp (BlockMeta.ofBlock blkP)))
          (hsInit'.intro_pure_left ⟨rfl, ⟨b0, hhead0, hlen0⟩, hlimD, hhiP, hlimP, htrans, Or.inr ⟨_, rfl⟩⟩)
          trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
        exact ⟨_, rfl, hsPost'.drop_right, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "memcpy" || s == "nghttp3_unreachable_fail")
      hd hfGU (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_get_uvarint] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with rfl | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with rfl | rfl <;> rfl))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hctMemcpy; exact hctUnreach)
      hsafe
    refine ⟨hsafe, hterm, ?_⟩
    intro rv m' os' hstar
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hreadU64 : readU64? m' (.ptr bd offD) = some (uvarintVal bs0).toNat := by
      rw [← hoffD_eq]; exact readU64_of_pointsToRW (hsPCM.conseq (psep_emp_right _).mpr)
    have hdistinct : nghttp3_get_uvarint_contract.fnName ≠ "nghttp3_version" := by decide
    refine ⟨fun h => (hdistinct h).elim, Or.inr ⟨_, _, rfl⟩, ?_, hfr, hkept_frame hdisj hfr⟩
    intro bs1 hvar1
    have hbsEq : bs1 = bs0 := VarintAt_unique hvar1 ⟨bp, offP, b0, rfl, hhead0, hlen0, hread0⟩
    subst hbsEq
    refine ⟨⟨bp, offP, rfl, ?_⟩, hreadU64⟩
    congr 2; omega
  · -- 2. nghttp3_get_uvarintlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have hcall : ∃ s, callState prog env m os "nghttp3_get_uvarintlen" [p] = some s := by
      unfold callState; rw [hpGUL]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨bp, offP, b0, rfl, hread0⟩ := hpre
    obtain ⟨blkP, hbp, hloP, hhiP, _, hsInit⟩ := of_frameHalf_readBytes (allowed := writes []) hread0
    have hlimP : offP.toInt.toNat + 1 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiP blkP.sizeLt
    have hoffP_eq : Int64.ofInt (offP.toInt.toNat : Int) = offP := int64_ofInt_toInt_toNat hloP
    have hd : stepDet prog strict s = some (.callFn "nghttp3_get_uvarintlen"
        (.fnPtr (.typedef "size_t" (.int .u64)) [.ptr (.const_ u8Ty)] false)
        [(.ptr bp offP, .void)]
        [] .returnVal env [] m os (.stop (.typedef "size_t" (.int .u64)))) := by
      unfold callState at hcall; rw [hpGUL] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr (.const_ u8Ty)] false [(.ptr bp offP, .void)] =
        some [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int))] := by
      rw [hoffP_eq]; simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, u8Ty]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' pemp (frameHalfPCM m (writes [])) ∧
          rv = .int .u64 (BitVec.ofNat 64 (uvarintLen b0))) := by
      intro n
      have hGULValid := PCMBodyValid.to_fnValid hfGUL ⟨rfl, rfl, rfl⟩
        (fun i => get_uvarintlen_body (prog := prog) (cfg := strict) (ext := ngExtNoAlloc) (n := i)) n
      refine wp_of_callState hd hGULValid rfl hco
        (g := (bp, offP.toInt.toNat, BlockMeta.ofBlock blkP, Frac.half, b0))
        (hsInit.intro_pure_left ⟨rfl, hhiP, hlimP⟩) trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
      exact ⟨_, castVal_u64_self m' (.typedef "size_t" (.int .u64)) rfl _, hsPost'.pemp_of_any, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun _ => false) hd hfGUL (by decide)
      (by intro p hp; rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, ?_⟩
    intro rv m' os' hstar
    obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hdistinct : nghttp3_get_uvarintlen_contract.fnName ≠ "nghttp3_version" := by decide
    have hfr0 : FramePreserved m m' (nghttp3_get_uvarintlen_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr bp offP]) :=
      ⟨fun b hb _ => hfr.1 b hb (by simp [writes]), fun b blk h1 h2 _ => hfr.2 b blk h1 h2 (by simp [writes])⟩
    refine ⟨fun h => (hdistinct h).elim, ⟨_, rfl⟩, ?_, hfr0, hkept_empty hfr⟩
    intro b' off' b0' hpEq hread'
    injection hpEq with h1 h2; subst h1 h2
    rw [hread0, Option.some.injEq, List.cons.injEq] at hread'
    have hb0eq : b0 = b0' := by injection hread'.1
    subst hb0eq
    have hle : uvarintLen b0 ≤ 8 := by rcases uvarintLen_cases b0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    simp [UInt64.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : uvarintLen b0 < 2 ^ 64)]
  · -- 3. nghttp3_get_varint
    rcases args with _ | ⟨dest, _ | ⟨p, _ | _⟩⟩ <;> try cases hlen
    have hcall : ∃ s, callState prog env m os "nghttp3_get_varint" [dest, p] = some s := by
      unfold callState; rw [hpGV]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨htc, hdisj, bs0, hvar0⟩ := hpre
    obtain ⟨bd, offD, blkD, rfl, hbd, hrwD, hinD, halD⟩ := htc
    obtain ⟨bp, offP, b0, rfl, hhead0, hlen0, hread0⟩ := hvar0
    obtain ⟨hloD, hhiD⟩ := inBounds_iff.mp hinD
    have hsz8 : sizeofTy prog.tags (.int .i64) = 8 :=
      sizeofTy_scalar prog.tags (rfl : scalarKind? (.int .i64) = some (.int .i64))
    have hal8 : alignofTy prog.tags (.int .i64) = 8 :=
      alignofTy_scalar prog.tags (rfl : scalarKind? (.int .i64) = some (.int .i64))
    rw [hsz8] at hhiD
    have halD' : (blkD.baseAddr.toNat + offD.toInt.toNat) % 8 = 0 := by
      unfold Mem.isAligned at halD; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hal8] at halD; exact halD.2
    have hlimD : offD.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiD blkD.sizeLt
    have hoffD_eq : Int64.ofInt (offD.toInt.toNat : Int) = offD := int64_ofInt_toInt_toNat hloD
    have hallowD : writes [.ptr bd offD] bd := ⟨.ptr bd offD, List.Mem.head _, rfl⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_get_varint"
        (.fnPtr (.ptr (.const_ u8Ty)) [.ptr (.typedef "int64_t" (.int .i64)), .ptr (.const_ u8Ty)] false)
        [(.ptr bd offD, .void), (.ptr bp offP, .void)]
        [] .returnVal env [] m os (.stop (.ptr (.const_ u8Ty)))) := by
      unfold callState at hcall; rw [hpGV] at hcall; injection hcall with hs; subst hs; rfl
    obtain ⟨blkP, hbp, hloP, hhiP, _, _⟩ := of_frameHalf_readBytes (allowed := writes [.ptr bd offD]) hread0
    have hlimP : offP.toInt.toNat + bs0.length < ptrDiffLimit := Nat.lt_of_le_of_lt hhiP blkP.sizeLt
    have hoffP_eq : Int64.ofInt (offP.toInt.toNat : Int) = offP := int64_ofInt_toInt_toNat hloP
    have hco : coerceCallArgs m [.ptr (.typedef "int64_t" (.int .i64)), .ptr (.const_ u8Ty)] false
        [(.ptr bd offD, .void), (.ptr bp offP, .void)] =
        some [.ptr bd (Int64.ofInt (offD.toInt.toNat : Int)), .ptr bp (Int64.ofInt (offP.toInt.toNat : Int))] := by
      rw [hoffD_eq, hoffP_eq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, u8Ty]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (PointsToRW prog.tags bd offD.toInt.toNat (.int .i64) (.int .i64 (uvarintVal bs0).toBitVec))
            (frameHalfPCM m (writes [.ptr bd offD])) ∧
          rv = .ptr bp (Int64.ofInt ((offP.toInt.toNat + bs0.length : Nat) : Int))) := by
      intro n
      have hGVValid := PCMBodyValid.to_fnValid hfGV ⟨rfl, rfl, rfl⟩
        (fun i => get_varint_body (n := i) (hGUValid i) hpGU (by rw [hstat, hgenv]; rfl) (henum "nghttp3_get_uvarint" (by decide))) n
      by_cases hbe : bd = bp
      · subst hbe
        rw [hbd, Option.some.injEq] at hbp; subst hbp
        obtain ⟨Rdest, Rafter, htrans, hsInit⟩ := sameBlock_varint_bridge (tags := prog.tags)
          (ty := .int .i64) hallowD hbd hrwD (by rw [hal8]; exact halD') (by rw [hsz8]; exact hhiD) hhiP (by rwa [hoffP_eq]) hlimP
        refine wp_of_callState hd hGVValid rfl hco
          (g := (bd, offD.toInt.toNat, bd, offP.toInt.toNat, BlockMeta.ofBlock blkD, Frac.full, bs0, Rdest, Rafter))
          (hsInit.intro_pure_left ⟨rfl, ⟨b0, hhead0, hlen0⟩, hlimD, hhiP, hlimP, htrans⟩)
          trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
        exact ⟨_, rfl, hsPost'.drop_right, rfl⟩
      · obtain ⟨blkP', hbp', _, hhiP', _, hsInit⟩ := of_frameHalf_full_and_half hbe hallowD hbd hhiD hread0
        rw [hbp, Option.some.injEq] at hbp'; subst hbp'
        have hAnyD : BlockInfo bd (BlockMeta.ofBlock blkD) ∗ Uninit bd offD.toInt.toNat 8 ⊢
            PointsToAny prog.tags bd offD.toInt.toNat (.int .i64) :=
          pexists_intro (BlockMeta.ofBlock blkD) (psep_pure_intro_left ⟨hrwD, by rw [hal8]; exact halD', by rw [hsz8]; exact hhiD⟩ (by rw [hsz8]; exact Entails.refl _))
        have hsInit' : PCMSt m (BlockInfo bp (BlockMeta.ofBlock blkP) ∗ BytesAt bp offP.toInt.toNat Frac.half bs0 ∗
            PointsToAny prog.tags bd offD.toInt.toNat (.int .i64)) (frameHalfPCM m (writes [.ptr bd offD])) := by
          refine hsInit.conseq ?_
          unfold BytesAt
          exact (by pcm_cancel : _ ⊢ BlockInfo bp (BlockMeta.ofBlock blkP) ∗ PointsToRaw bp offP.toInt.toNat Frac.half (bs0.map MemByte.byte) ∗
            (BlockInfo bd (BlockMeta.ofBlock blkD) ∗ Uninit bd offD.toInt.toNat 8)).trans
            (psep_mono_right (psep_mono_right hAnyD))
        have htrans : BlockInfo bp (BlockMeta.ofBlock blkP) ∗ BytesAt bp offP.toInt.toNat Frac.half bs0 ∗
            PointsToAny prog.tags bd offD.toInt.toNat (.int .i64) ⊢
            PointsToAny prog.tags bd offD.toInt.toNat (.int .i64) ∗
            (BytesAt bp offP.toInt.toNat Frac.half bs0 ∗ BlockInfo bp (BlockMeta.ofBlock blkP)) := by pcm_cancel
        refine wp_of_callState hd hGVValid rfl hco
          (g := (bd, offD.toInt.toNat, bp, offP.toInt.toNat, BlockMeta.ofBlock blkP, Frac.half, bs0,
            PointsToAny prog.tags bd offD.toInt.toNat (.int .i64),
            BytesAt bp offP.toInt.toNat Frac.half bs0 ∗ BlockInfo bp (BlockMeta.ofBlock blkP)))
          (hsInit'.intro_pure_left ⟨rfl, ⟨b0, hhead0, hlen0⟩, hlimD, hhiP, hlimP, htrans⟩)
          trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
        exact ⟨_, rfl, hsPost'.drop_right, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "nghttp3_get_uvarint") hd hfGV (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_get_varint] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctGU) hsafe
    refine ⟨hsafe, hterm, ?_⟩
    intro rv m' os' hstar
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hreadI64 : Sem.readVal [] m' bd offD (.int .i64) = some (.int .i64 (uvarintVal bs0).toBitVec) := by
      rw [← hoffD_eq]; exact readI64_of_pointsToRW (hsPCM.conseq (psep_emp_right _).mpr)
    have hdistinct : nghttp3_get_varint_contract.fnName ≠ "nghttp3_version" := by decide
    refine ⟨fun h => (hdistinct h).elim, Or.inr ⟨_, _, rfl⟩, ?_, hfr, hkept_frame hdisj hfr⟩
    intro bs1 hvar1
    have hbsEq : bs1 = bs0 := VarintAt_unique hvar1 ⟨bp, offP, b0, rfl, hhead0, hlen0, hread0⟩
    subst hbsEq
    refine ⟨⟨bp, offP, rfl, by congr 2; omega⟩, bd, offD, rfl, hreadI64⟩
  · -- 4. nghttp3_put_uint64be
    rcases args with _ | ⟨p, _ | ⟨nArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨v, rfl⟩ := hty u64Ty nArg (List.Mem.tail _ (List.Mem.head _))
    have hcall : ∃ s, callState prog env m os "nghttp3_put_uint64be" [p, .int .u64 v] = some s := by
      unfold callState; rw [hpP64]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨⟨bp, offP, blkP, rfl, hbp, hrwP, hinP⟩, hdisj⟩ := hpre
    obtain ⟨hloP, hhiP⟩ := inBounds_iff.mp hinP
    have hlimP : offP.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiP blkP.sizeLt
    have hoffP_eq : Int64.ofInt (offP.toInt.toNat : Int) = offP := int64_ofInt_toInt_toNat hloP
    have hallowP : writes [.ptr bp offP] bp := ⟨.ptr bp offP, List.Mem.head _, rfl⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_put_uint64be"
        (.fnPtr (.ptr u8Ty) [.ptr u8Ty, u64Ty] false)
        [(.ptr bp offP, .void), (.int .u64 v, .void)]
        [] .returnVal env [] m os (.stop (.ptr u8Ty))) := by
      unfold callState at hcall; rw [hpP64] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr u8Ty, u64Ty] false
        [(.ptr bp offP, .void), (.int .u64 v, .void)] =
        some [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int)), .int .u64 v] := by
      rw [hoffP_eq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, u8Ty, IntKind.signed, ofIntCast]
    have hsInit := of_frameHalf_fullSlice (allowed := writes [.ptr bp offP]) hallowP hbp hhiP
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (PointsToRaw bp offP.toInt.toNat Frac.full ((be64Bytes v).map MemByte.byte))
            (frameHalfPCM m (writes [.ptr bp offP])) ∧
          rv = .ptr bp (Int64.ofInt ((offP.toInt.toNat + 8 : Nat) : Int))) := by
      intro n
      have hsInit' : PCMSt m (putUint64beSpec.pre (bp, offP.toInt.toNat, v)
          [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int)), .int .u64 v])
          (frameHalfPCM m (writes [.ptr bp offP])) :=
        (hsInit.conseq (psep_mono_left (pexists_intro (BlockMeta.ofBlock blkP)
          (psep_pure_intro_left ⟨hrwP, hhiP⟩ (Entails.refl _))))).intro_pure_left ⟨rfl, hlimP⟩
      refine wp_of_callState hd (hP64Valid n) rfl hco hsInit' trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
      exact ⟨_, rfl, hsPost'.drop_left, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "nghttp3_cpymem") hd hfP64 (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_put_uint64be] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctCpy) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hrb := PCMSt.readBytes (hs := hsPCM.conseq (psep_emp_right _).mpr) (by simp [be64Bytes])
    rw [hoffP_eq, List.length_map] at hrb
    have hlen8 : (be64Bytes v).length = 8 := by simp [be64Bytes]
    refine ⟨fun h => absurd h (by decide), Or.inr ⟨_, _, rfl⟩,
      ⟨⟨bp, offP, rfl, by congr 2; omega⟩, hlen8 ▸ readable_of_readBytes_bytes hrb⟩,
      hfr, hkept_frame hdisj hfr⟩
  · -- 5. nghttp3_put_uint32be
    rcases args with _ | ⟨p, _ | ⟨nArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨v, rfl⟩ := hty (.typedef "uint32_t" (.int .u32)) nArg (List.Mem.tail _ (List.Mem.head _))
    have hcall : ∃ s, callState prog env m os "nghttp3_put_uint32be" [p, .int .u32 v] = some s := by
      unfold callState; rw [hpP32]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨⟨bp, offP, blkP, rfl, hbp, hrwP, hinP⟩, hdisj⟩ := hpre
    obtain ⟨hloP, hhiP⟩ := inBounds_iff.mp hinP
    have hlimP : offP.toInt.toNat + 4 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiP blkP.sizeLt
    have hoffP_eq : Int64.ofInt (offP.toInt.toNat : Int) = offP := int64_ofInt_toInt_toNat hloP
    have hallowP : writes [.ptr bp offP] bp := ⟨.ptr bp offP, List.Mem.head _, rfl⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_put_uint32be"
        (.fnPtr (.ptr u8Ty) [.ptr u8Ty, .typedef "uint32_t" (.int .u32)] false)
        [(.ptr bp offP, .void), (.int .u32 v, .void)]
        [] .returnVal env [] m os (.stop (.ptr u8Ty))) := by
      unfold callState at hcall; rw [hpP32] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr u8Ty, .typedef "uint32_t" (.int .u32)] false
        [(.ptr bp offP, .void), (.int .u32 v, .void)] =
        some [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int)), .int .u32 v] := by
      rw [hoffP_eq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, u8Ty, IntKind.signed, ofIntCast]
    have hsInit := of_frameHalf_fullSlice (allowed := writes [.ptr bp offP]) hallowP hbp hhiP
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (PointsToRaw bp offP.toInt.toNat Frac.full ((be32Bytes v).map MemByte.byte))
            (frameHalfPCM m (writes [.ptr bp offP])) ∧
          rv = .ptr bp (Int64.ofInt ((offP.toInt.toNat + 4 : Nat) : Int))) := by
      intro n
      have hsInit' : PCMSt m (putUint32beSpec.pre (bp, offP.toInt.toNat, v)
          [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int)), .int .u32 v])
          (frameHalfPCM m (writes [.ptr bp offP])) :=
        (hsInit.conseq (psep_mono_left (pexists_intro (BlockMeta.ofBlock blkP)
          (psep_pure_intro_left ⟨hrwP, hhiP⟩ (Entails.refl _))))).intro_pure_left ⟨rfl, hlimP⟩
      refine wp_of_callState hd (hP32Valid n) rfl hco hsInit' trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
      exact ⟨_, rfl, hsPost'.drop_left, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "nghttp3_cpymem") hd hfP32 (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_put_uint32be] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctCpy) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hrb := PCMSt.readBytes (hs := hsPCM.conseq (psep_emp_right _).mpr) (by simp [be32Bytes])
    rw [hoffP_eq, List.length_map] at hrb
    have hlen4 : (be32Bytes v).length = 4 := by simp [be32Bytes]
    refine ⟨fun h => absurd h (by decide), Or.inr ⟨_, _, rfl⟩,
      ⟨⟨bp, offP, rfl, by congr 2; omega⟩, hlen4 ▸ readable_of_readBytes_bytes hrb⟩,
      hfr, hkept_frame hdisj hfr⟩
  · -- 6. nghttp3_put_uint16be
    rcases args with _ | ⟨p, _ | ⟨nArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨v, rfl⟩ := hty (.typedef "uint16_t" (.int .u16)) nArg (List.Mem.tail _ (List.Mem.head _))
    have hcall : ∃ s, callState prog env m os "nghttp3_put_uint16be" [p, .int .u16 v] = some s := by
      unfold callState; rw [hpP16]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨⟨bp, offP, blkP, rfl, hbp, hrwP, hinP⟩, hdisj⟩ := hpre
    obtain ⟨hloP, hhiP⟩ := inBounds_iff.mp hinP
    have hlimP : offP.toInt.toNat + 2 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiP blkP.sizeLt
    have hoffP_eq : Int64.ofInt (offP.toInt.toNat : Int) = offP := int64_ofInt_toInt_toNat hloP
    have hallowP : writes [.ptr bp offP] bp := ⟨.ptr bp offP, List.Mem.head _, rfl⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_put_uint16be"
        (.fnPtr (.ptr u8Ty) [.ptr u8Ty, .typedef "uint16_t" (.int .u16)] false)
        [(.ptr bp offP, .void), (.int .u16 v, .void)]
        [] .returnVal env [] m os (.stop (.ptr u8Ty))) := by
      unfold callState at hcall; rw [hpP16] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr u8Ty, .typedef "uint16_t" (.int .u16)] false
        [(.ptr bp offP, .void), (.int .u16 v, .void)] =
        some [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int)), .int .u16 v] := by
      rw [hoffP_eq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, u8Ty, IntKind.signed, ofIntCast]
    have hsInit := of_frameHalf_fullSlice (allowed := writes [.ptr bp offP]) hallowP hbp hhiP
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (PointsToRaw bp offP.toInt.toNat Frac.full ((be16Bytes v).map MemByte.byte))
            (frameHalfPCM m (writes [.ptr bp offP])) ∧
          rv = .ptr bp (Int64.ofInt ((offP.toInt.toNat + 2 : Nat) : Int))) := by
      intro n
      have hsInit' : PCMSt m (putUint16beSpec.pre (bp, offP.toInt.toNat, v)
          [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int)), .int .u16 v])
          (frameHalfPCM m (writes [.ptr bp offP])) :=
        (hsInit.conseq (psep_mono_left (pexists_intro (BlockMeta.ofBlock blkP)
          (psep_pure_intro_left ⟨hrwP, hhiP⟩ (Entails.refl _))))).intro_pure_left ⟨rfl, hlimP⟩
      refine wp_of_callState hd (hP16Valid n) rfl hco hsInit' trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
      exact ⟨_, rfl, hsPost'.drop_left, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "nghttp3_cpymem") hd hfP16 (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_put_uint16be] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctCpy) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hrb := PCMSt.readBytes (hs := hsPCM.conseq (psep_emp_right _).mpr) (by simp [be16Bytes])
    rw [hoffP_eq, List.length_map] at hrb
    have hlen2 : (be16Bytes v).length = 2 := by simp [be16Bytes]
    refine ⟨fun h => absurd h (by decide), Or.inr ⟨_, _, rfl⟩,
      ⟨⟨bp, offP, rfl, by congr 2; omega⟩, hlen2 ▸ readable_of_readBytes_bytes hrb⟩,
      hfr, hkept_frame hdisj hfr⟩
  · -- 7. nghttp3_put_uvarint
    rcases args with _ | ⟨p, _ | ⟨nArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨v, rfl⟩ := hty u64Ty nArg (List.Mem.tail _ (List.Mem.head _))
    have hcall : ∃ s, callState prog env m os "nghttp3_put_uvarint" [p, .int .u64 v] = some s := by
      unfold callState; rw [hpPU]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    obtain ⟨hlt62, ⟨bp, offP, blkP, rfl, hbp, hrwP, hinP⟩, hdisj⟩ := hpre
    obtain ⟨hloP, hhiP⟩ := inBounds_iff.mp hinP
    let nU : UInt64 := UInt64.ofBitVec v
    have hvn : nU.toNat = v.toNat := rfl
    have hlimP : offP.toInt.toNat + putUvarintLen nU < ptrDiffLimit := Nat.lt_of_le_of_lt hhiP blkP.sizeLt
    have hoffP_eq : Int64.ofInt (offP.toInt.toNat : Int) = offP := int64_ofInt_toInt_toNat hloP
    have hallowP : writes [.ptr bp offP] bp := ⟨.ptr bp offP, List.Mem.head _, rfl⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_put_uvarint"
        (.fnPtr (.ptr u8Ty) [.ptr u8Ty, u64Ty] false)
        [(.ptr bp offP, .void), (.int .u64 v, .void)]
        [] .returnVal env [] m os (.stop (.ptr u8Ty))) := by
      unfold callState at hcall; rw [hpPU] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr u8Ty, u64Ty] false
        [(.ptr bp offP, .void), (.int .u64 v, .void)] =
        some [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int)), .int .u64 v] := by
      rw [hoffP_eq]
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, u8Ty, IntKind.signed, ofIntCast]
    have hsInit := of_frameHalf_fullSlice (allowed := writes [.ptr bp offP]) hallowP hbp hhiP
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (PointsToRaw bp offP.toInt.toNat Frac.full ((putUvarintEncoded nU).map MemByte.byte))
            (frameHalfPCM m (writes [.ptr bp offP])) ∧
          rv = .ptr bp (Int64.ofInt ((offP.toInt.toNat + putUvarintLen nU : Nat) : Int))) := by
      intro n
      have hPUValid := PCMBodyValid.to_fnValid hfPU ⟨rfl, rfl, rfl⟩
        (fun i => put_uvarint_body (n := i) (hP16Valid i) (hP32Valid i) (hP64Valid i)
          hpP16 hpP32 hpP64
          (by rw [hstat, hgenv]; rfl) (by rw [hstat, hgenv]; rfl) (by rw [hstat, hgenv]; rfl)
          (henum _ (by decide)) (henum _ (by decide)) (henum _ (by decide))) n
      have hsInit' : PCMSt m (putUvarintSpec.pre (bp, offP.toInt.toNat, v)
          [.ptr bp (Int64.ofInt (offP.toInt.toNat : Int)), .int .u64 v])
          (frameHalfPCM m (writes [.ptr bp offP])) := by
        refine (hsInit.conseq ?_).intro_pure_left ⟨rfl, hlt62, hlimP⟩
        exact psep_mono_left (pexists_intro (BlockMeta.ofBlock blkP)
          (psep_pure_intro_left ⟨hrwP, hhiP⟩ (Entails.refl _)))
      refine wp_of_callState hd hPUValid rfl hco hsInit' trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_left; subst hrv
      exact ⟨_, rfl, hsPost'.drop_left, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call
      (fun s => s == "nghttp3_put_uint16be" || s == "nghttp3_put_uint32be" ||
                s == "nghttp3_put_uint64be" || s == "__assert_fail")
      hd hfPU (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_put_uvarint] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; rcases hsym with ((rfl | rfl) | rfl) | rfl <;> rfl)
      (fun g hg => henum g (by simp at hg; rcases hg with ((rfl | rfl) | rfl) | rfl <;> rfl))
      (fun g hg => by
        simp at hg
        rcases hg with ((rfl | rfl) | rfl) | rfl
        · exact hctP16
        · exact hctP32
        · exact hctP64
        · exact hctAssert)
      hsafe
    refine ⟨hsafe, hterm, ?_⟩
    intro rv m' os' hstar
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    obtain ⟨b0, hhead, hlenPut, hlenVar, hvalEq⟩ := putUvarintEncoded_props nU hlt62
    have hpos : 0 < ((putUvarintEncoded nU).map MemByte.byte).length := by
      rw [List.length_map, hlenPut]; unfold putUvarintLen; split <;> (try split) <;> (try split) <;> omega
    have hrb := PCMSt.readBytes (hs := hsPCM.conseq (psep_emp_right _).mpr) hpos
    rw [hoffP_eq, List.length_map] at hrb
    have hdistinct : nghttp3_put_uvarint_contract.fnName ≠ "nghttp3_version" := by decide
    refine ⟨fun h => (hdistinct h).elim, Or.inr ⟨_, _, rfl⟩, ?_, hfr, hkept_frame hdisj hfr⟩
    refine ⟨⟨bp, offP, rfl, by congr 2; dsimp only [nU]; omega⟩, putUvarintEncoded nU,
      ⟨bp, offP, b0, rfl, hhead, hlenVar, hrb⟩, hlenPut, hvalEq⟩
  · -- 5. nghttp3_put_uvarintlen
    obtain ⟨nArg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨v, rfl⟩ := hty u64Ty nArg (List.Mem.head _)
    have hcall : ∃ s, callState prog env m os "nghttp3_put_uvarintlen" [.int .u64 v] = some s := by
      unfold callState; rw [hpPUL]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hlt62 : v.toNat < 2 ^ 62 := hpre
    have hd : stepDet prog strict s = some (.callFn "nghttp3_put_uvarintlen"
        (.fnPtr (.typedef "size_t" (.int .u64)) [u64Ty] false)
        [(.int .u64 v, .void)]
        [] .returnVal env [] m os (.stop (.typedef "size_t" (.int .u64)))) := by
      unfold callState at hcall; rw [hpPUL] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [u64Ty] false [(.int .u64 v, .void)] = some [.int .u64 v] := by
      simp [coerceCallArgs, castVal_u64_self m u64Ty rfl v]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' pemp (frameHalfPCM m (writes [])) ∧
          rv = .int .u64 (BitVec.ofNat 64 (putUvarintLen (UInt64.ofBitVec v)))) := by
      intro n
      have hPULValid := PCMBodyValid.to_fnValid hfPUL ⟨rfl, rfl, rfl⟩
        (fun i => put_uvarintlen_body (prog := prog) (cfg := strict) (ext := ngExtNoAlloc) (n := i)) n
      refine wp_of_callState hd hPULValid rfl hco
        (g := (v : BitVec 64)) ((of_frameHalf_emp m (writes [])).intro_pure_only ⟨rfl, hlt62⟩) trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsPost'⟩ := hsPost.elim_pure_only; subst hrv
      exact ⟨_, castVal_u64_self m' (.typedef "size_t" (.int .u64)) rfl _, hsPost', rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "__assert_fail") hd hfPUL (by decide)
      (by intro p hp; simp [convTU_fn_nghttp3_put_uvarintlen] at hp; subst hp; rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl)) (fun g hg => by simp at hg; subst hg; exact hctAssert) hsafe
    refine ⟨hsafe, hterm, ?_⟩
    intro rv m' os' hstar
    obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hdistinct : nghttp3_put_uvarintlen_contract.fnName ≠ "nghttp3_version" := by decide
    have hfr0 : FramePreserved m m' (nghttp3_put_uvarintlen_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.int .u64 v]) :=
      ⟨fun b hb _ => hfr.1 b hb (by simp [writes]), fun b blk h1 h2 _ => hfr.2 b blk h1 h2 (by simp [writes])⟩
    refine ⟨fun h => (hdistinct h).elim, ⟨_, rfl⟩, ?_, hfr0, hkept_empty hfr⟩
    have hle : putUvarintLen (UInt64.ofBitVec v) ≤ 8 := by
      unfold putUvarintLen; split <;> (try split) <;> (try split) <;> omega
    show (UInt64.ofBitVec (BitVec.ofNat 64 (putUvarintLen (UInt64.ofBitVec v)))).toNat =
      putUvarintLen (UInt64.ofBitVec v)
    simp [UInt64.toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : putUvarintLen (UInt64.ofBitVec v) < 2 ^ 64)]
  · -- 9. nghttp3_ord_stream_id
    obtain ⟨sidArg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨v, rfl⟩ := hty (.typedef "int64_t" (.int .i64)) sidArg (List.Mem.head _)
    have hcall : ∃ s, callState prog env m os "nghttp3_ord_stream_id" [.int .i64 v] = some s := by
      unfold callState; rw [hpOrd]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_ord_stream_id"
        (.fnPtr u64Ty [.typedef "int64_t" (.int .i64)] false)
        [(.int .i64 v, .void)]
        [] .returnVal env [] m os (.stop u64Ty)) := by
      unfold callState at hcall; rw [hpOrd] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.typedef "int64_t" (.int .i64)] false [(.int .i64 v, .void)] =
        some [.int .i64 v] := by
      simp [coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, ofIntCast]
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ ∃ w : BitVec 64, rv = .int .u64 w) := by
      intro n
      have hOrdValid := PCMBodyValid.to_fnValid hfOrd ⟨rfl, rfl, rfl⟩
        (fun i => ord_stream_id_body (prog := prog) (cfg := strict) (ext := ngExtNoAlloc) (n := i)) n
      refine wp_of_callState hd hOrdValid rfl hco
        (g := (v : BitVec 64)) ((of_frameHalf_emp m (writes [])).intro_pure_only rfl) trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨⟨w, hrv⟩, hsPost'⟩ := hsPost.elim_pure_only; subst hrv
      exact ⟨_, castVal_u64_self m' u64Ty rfl w, hsPost', w, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun _ => false) hd hfOrd (by decide)
      (by intro p hp; rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, ⟨w, rfl⟩, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hfr0 : FramePreserved m m' (nghttp3_ord_stream_id_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [.int .i64 v]) :=
      ⟨fun b hb _ => hfr.1 b hb (by simp [writes]), fun b blk h1 h2 _ => hfr.2 b blk h1 h2 (by simp [writes])⟩
    exact ⟨fun h => absurd h (by decide), ⟨w, rfl⟩, trivial, hfr0, hkept_empty hfr⟩

end Nghttp3.Proof.Conv
