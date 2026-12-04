import Libunistring.Proof.Init
import Libunistring.Proof.LoopFreeTerm
import C99.Proof.CString
import SepLogic.PCM
import SepLogic.PCM.ApiTemplate

set_option maxRecDepth 16384
set_option maxHeartbeats 400000

/-!
# Reusable `SepLogic.PCM` Infrastructure for `Libunistring` (`Libunistring.Proof.PCMHelpers`)

Provides:
1. Restricted memory-libc handler `memLibcExt` (`memcpy`, `memmove`, `memcmp`, `strlen`) with
   `ExtOOBPreserved`, `ExtNewBlocksOk`, bidirectional `Safe`/`Star` lifting to `Libc.ExtStep`,
   `CalleeTerminates` for all 4 libc calls, and `PCMFnValid` specs.
2. Fractional frame adequacy (`frameHalfPCM`, `adequacy_frameHalf_call`) and aliasing-safe
   fractional read-only `LiveBounded` composition.
3. Builders translating `Libunistring.Spec` slice/cell/string preconditions into arbitrary-offset
   `SepLogic.PCM` assertions (`BytesAt`, `Uninit`, `PointsToAny`, `BlockInfo`).
4. Direct `WP` rules for arbitrary-offset scalar slice reads (`*s`, `s[idx]` including negative
   indices `s[-1]..s[-4]`), slice writes (`*s = v`, `s[idx] = v`), pointer arithmetic/comparison,
   and 2D global string-table indexing.
5. Top-level `StatelessCall` runners (`run_stateless_empty`, `run_stateless_writes1`).
-/

namespace Libunistring.Proof.PCM

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM SepLogic.PCM.ApiTemplate
open Libunistring.Spec Libunistring.Proof Libunistring.Proof.LoopFreeTerm

theorem int64_ofNat_toInt {o : Nat} (h : o < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) := by
  have hlt : (o : Int) < 2 ^ 63 := by rw [ptrDiffLimit_val] at h; omega
  exact C99.Proof.int64_ofInt_toInt (by omega) hlt

private theorem intKind_bytes_pos (k : IntKind) : 0 < k.bytes := by cases k <;> decide
private theorem intKind_align_pos (k : IntKind) : 0 < k.align := by cases k <;> decide

/-! ## 1. Memory-Libc Handler (`memLibcExt`) & Lifting to `Libc.ExtStep` -/

def isMemLibc (fn : String) : Bool :=
  fn == "memcpy" || fn == "memmove" || fn == "memcmp" || fn == "strlen"

def memLibcExt : ExtHandler := fun fn args m os out =>
  if isMemLibc fn then Libc.ExtStep fn args m os out else out = .ub

theorem memLibcExt_oob : ExtOOBPreserved memLibcExt := by
  intro fn args m os ret m' os' h
  unfold memLibcExt at h
  cases hm : isMemLibc fn with
  | false => simp [hm] at h
  | true =>
    simp only [hm, ↓reduceIte, Libc.ExtStep] at h
    cases h with
    | memcpy_ok _ _ _ _ _ _ _ _ _ _ _ hwr => exact MemOOBPreserved.of_writeBytes hwr
    | memmove_ok _ _ _ _ _ _ _ _ _ _ hwr => exact MemOOBPreserved.of_writeBytes hwr
    | memcmp_ok => exact MemOOBPreserved.refl m
    | strlen_ok => exact MemOOBPreserved.refl m
    | lseek_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [isMemLibc] at hm
    | printf_zero fn' hfn => rcases hfn with rfl | rfl <;> simp [isMemLibc] at hm
    | printf_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [isMemLibc] at hm
    | _ => simp [isMemLibc] at hm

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

theorem memLibcExt_newBlocksOk (allowed : BlockSet) : ExtNewBlocksOk memLibcExt allowed := by
  intro fn args m os ret m' os' h b blk hsome
  unfold memLibcExt at h
  cases hm : isMemLibc fn with
  | false => simp [hm] at h
  | true =>
    simp only [hm, ↓reduceIte, Libc.ExtStep] at h
    cases h with
    | memcpy_ok _ _ _ _ _ _ _ _ _ _ _ hwr => exact Or.inl (writeBytes_newBlock_ok hwr hsome)
    | memmove_ok _ _ _ _ _ _ _ _ _ _ hwr => exact Or.inl (writeBytes_newBlock_ok hwr hsome)
    | memcmp_ok => exact Or.inl ⟨blk, hsome, rfl, rfl⟩
    | strlen_ok => exact Or.inl ⟨blk, hsome, rfl, rfl⟩
    | lseek_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [isMemLibc] at hm
    | printf_zero fn' hfn => rcases hfn with rfl | rfl <;> simp [isMemLibc] at hm
    | printf_ok fn' hfn => rcases hfn with rfl | rfl <;> simp [isMemLibc] at hm
    | _ => simp [isMemLibc] at hm

theorem star_memLibcExt_of_star {prog : Prog} {cfg : PointerConfig}
    {s0 s' : RunState} (hsafe : Safe prog cfg memLibcExt s0)
    (hstar : Star (Step prog cfg Libc.ExtStep) s0 s') :
    Star (Step prog cfg memLibcExt) s0 s' := by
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
    | @call_ext _ sym _ _ _ _ _ _ _ _ _ _ _ _ out _ hd hnfn hsig hco hext =>
      cases hm : isMemLibc sym with
      | true =>
        cases out with
        | ok ret m' os' =>
          exact .tail ih (Step.call_ext (ext := memLibcExt) (out := .ok ret m' os') hd hnfn hsig hco
            (show memLibcExt sym _ _ _ (.ok ret m' os') by unfold memLibcExt; simp [hm, hext]))
        | ub =>
          exact .tail ih (Step.call_ext (ext := memLibcExt) (out := .ub) hd hnfn hsig hco
            (show memLibcExt sym _ _ _ .ub by unfold memLibcExt; simp [hm, hext]))
      | false =>
        exact False.elim (hsafe .ub (.tail ih
          (Step.call_ext (ext := memLibcExt) (out := .ub) hd hnfn hsig hco
            (show memLibcExt sym _ _ _ .ub by unfold memLibcExt; simp [hm]))) rfl)

theorem safe_of_safe_memLibcExt {prog : Prog} {cfg : PointerConfig} {s0 : RunState}
    (hsafe : Safe prog cfg memLibcExt s0) :
    Safe prog cfg Libc.ExtStep s0 :=
  fun s' hstar => hsafe s' (star_memLibcExt_of_star hsafe hstar)

/-- Any external symbol (not defined in `prog.fns`) terminates in 1 step under `Libc.ExtStep`
whenever `Safe` holds! -/
theorem calleeTerminates_ext {prog : Prog} {cfg : PointerConfig} {sym : String}
    (hnfn : prog.fns sym = none) :
    CalleeTerminates prog cfg Libc.ExtStep sym := by
  intro s fnTy argVals fs ctx env blks m os k hd hsafe
  have hsig : ∃ rt ps va coerced,
      fnTy.unqual = .fnPtr rt ps va ∧ coerceCallArgs m ps va argVals = some coerced :=
    Classical.byContradiction fun hno =>
      hsafe .ub (.tail (.refl _) (Step.call_ext_ub hd hnfn hno)) rfl
  obtain ⟨rt, ps, va, coerced, hfnTy, hco⟩ := hsig
  have hok : ∃ rv m' os', Libc.ExtOk sym coerced m os rv m' os' :=
    Classical.byContradiction fun hno =>
      hsafe .ub (.tail (.refl _) (Step.call_ext (ext := Libc.ExtStep) (out := .ub)
        hd hnfn hfnTy hco hno)) rfl
  obtain ⟨rv, m', os', hext⟩ := hok
  have hstep : Step prog cfg Libc.ExtStep s
      (.running (.expr (.ret (.rval rv rt) fs) ctx []) env blks m' os' k) :=
    Step.call_ext (out := .ok rv m' os') hd hnfn hfnTy hco hext
  exact ⟨.rval rv rt, m', os', .tail (.refl _) hstep⟩

/-! ## 2. Fractional Frame Adequacy (`frameHalfPCM`) -/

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
          unfold C99.Logic.frameOutside at hf; split at hf
          · cases hf
          · exact hf
        exact ⟨blk, hb, hlt, rfl⟩
      · simp [hlt] at he
  · intro b bm he
    simp only [frameHalfPCM, Option.map_eq_some_iff] at he
    obtain ⟨blk, hf, rfl⟩ := he
    have hb : m.blocks b = some blk := by
      unfold C99.Logic.frameOutside at hf; split at hf
      · cases hf
      · exact hf
    exact ⟨lt_nextBlock_of_some hb, fun blk' hb' => by rw [hb, Option.some.injEq] at hb'; subst hb'; rfl⟩
  · intro b sz kd he
    simp only [frameHalfPCM, Option.map_eq_some_iff] at he
    obtain ⟨blk, hf, hsk⟩ := he
    injection hsk with h1 h2; subst h1 h2
    have hb : m.blocks b = some blk := by
      unfold C99.Logic.frameOutside at hf; split at hf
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
    subst heq; exact hblk'

theorem adequacy_frameHalf_call {prog : Prog} {cfg : PointerConfig}
    {s0 : RunState} {f : String} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m0 : Mem} {os0 : OSState} {rt : CTy}
    {allowed : BlockSet} {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop rt)))
    (hwp : ∀ n, WP prog cfg memLibcExt n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg Libc.ExtStep s0 ∧
    ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  have hm0 : stateMem s0 = some m0 := by
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd; rfl
  obtain ⟨hsafeM, hpostM⟩ := WP.adequacy hwp
  refine ⟨safe_of_safe_memLibcExt hsafeM, fun rv m' os' hstar => ?_⟩
  have hstarM := star_memLibcExt_of_star hsafeM hstar
  obtain ⟨hsPCM, hP⟩ := hpostM rv m' os' hstarM
  have hoob := star_oob_preserved memLibcExt_oob hstarM hm0 rfl
  have hnew := C99.Logic.star_new_blocks_ok (memLibcExt_newBlocksOk allowed) hd hstarM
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

/-! ## 3. Aliasing-Safe Fractional Read-Only Composition (`LiveBounded`) -/

def q4 : Frac := ⟨1, 4, by decide, by decide, by decide⟩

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
        rw [e2] at he; injection he with hqv
        obtain ⟨rfl, _⟩ := Prod.mk.inj hqv
        exact frac_add_le_bound (hc.1 p p1.1 p1.2 p2.1 p2.2 e1 e2).1
          (hb1.bytesLe _ _ _ e1) (hb2.bytesLe _ _ _ e2)
  · intro b bm he
    simp only [Heaplet.op] at he
    cases e1 : h1.blockMeta b with
    | none => rw [e1] at he; exact hb2.metaLive b bm he
    | some bm1 => rw [e1] at he; injection he with h; subst h; exact hb1.metaLive b bm1 e1
  · intro b; simp [Heaplet.op, hb1.noDealloc b, hb2.noDealloc b]

theorem liveBounded_compat_frameHalf {m : Mem} {h : Heaplet} {num den : Nat}
    {allowed : BlockSet} (hd : 0 < den) (hle : 2 * num ≤ den)
    (hb : LiveBounded m h num den) :
    Heaplet.Compat h (frameHalfPCM m allowed) := by
  refine ⟨?_, ?_, fun b => Or.inl (hb.noDealloc b)⟩
  · intro ⟨b, i⟩ q1 v1 q2 v2 e1 e2
    obtain ⟨blk1, hlive1, _, hv1⟩ := hb.valid.1 b i q1 v1 e1
    obtain ⟨blk2, hlive2, _, hv2⟩ := (validIn_frameHalfPCM m allowed).1 b i q2 v2 e2
    rw [hlive1, Option.some.injEq] at hlive2; subst hlive2
    have hq2 : q2 = Frac.half := by
      simp only [frameHalfPCM] at e2
      cases hf : C99.Logic.frameOutside m allowed b with
      | none => rw [hf] at e2; cases e2
      | some blk =>
        rw [hf] at e2
        by_cases hlt : i < blk.size
        · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e2; exact e2.1.symm
        · simp [hlt] at e2
    subst hq2
    refine ⟨?_, hv1.symm.trans hv2⟩
    unfold Frac.Compat Frac.half
    dsimp only
    have hq1 := hb.bytesLe (b, i) q1 v1 e1
    have hmul : q1.num * (2 * den) ≤ q1.den * den := by
      calc q1.num * (2 * den) = 2 * (q1.num * den) := by ac_rfl
        _ ≤ 2 * (num * q1.den) := Nat.mul_le_mul_left 2 hq1
        _ = (2 * num) * q1.den := by ac_rfl
        _ ≤ den * q1.den := Nat.mul_le_mul_right _ hle
        _ = q1.den * den := Nat.mul_comm _ _
    have h2 : q1.num * 2 ≤ q1.den := Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc] using hmul) hd
    omega
  · intro b bm1 bm2 e1 e2
    obtain ⟨blk1, hlive1, hbm1⟩ := hb.metaLive b bm1 e1
    have hbm2 := ((validIn_frameHalfPCM m allowed).2.1 b bm2 e2).2 blk1 hlive1
    exact hbm1.symm.trans hbm2

theorem liveBounded_to_PCMSt {m : Mem} {P : PProp} {h : Heaplet} {num den : Nat}
    {allowed : BlockSet} (hd : 0 < den) (hle : 2 * num ≤ den)
    (hP : P h) (hb : LiveBounded m h num den) :
    PCMSt m P (frameHalfPCM m allowed) := by
  have hc := liveBounded_compat_frameHalf (allowed := allowed) hd hle hb
  exact ⟨h, hP, hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hb.valid, validIn_frameHalfPCM m allowed⟩⟩

/-! ## 4. Builders from `Libunistring.Spec` Slices & Cells to `SepLogic.PCM` -/

theorem bytesSlice_liveBounded {m : Mem} {b o : Nat} {blk : Block} {q : Frac} {bs : List MemByte}
    {num den : Nat}
    (hb : m.blocks b = some blk)
    (hbound : o + bs.length ≤ blk.size)
    (hbytes : ∀ i (hi : i < bs.length), blk.bytes (o + i) = bs[i])
    (hq : q.num * den ≤ num * q.den) :
    LiveBounded m (Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) (Heaplet.bytesSlice b o q bs))
      num den := by
  have hc : Heaplet.Compat (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) (Heaplet.bytesSlice b o q bs) :=
    ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
  have hvMeta : Heaplet.ValidIn m (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) := by
    refine ⟨(fun _ _ _ _ e => by cases e), ?_, (fun _ _ _ e => by cases e)⟩
    intro x bm e
    by_cases hxb : x = b
    · subst hxb; simp only [Heaplet.metaOnly, ↓reduceIte, Option.some.injEq] at e; subst e
      exact ⟨lt_nextBlock_of_some hb, fun blk' hb' => by rw [hb, Option.some.injEq] at hb'; subst hb'; rfl⟩
    · simp only [Heaplet.metaOnly, hxb, ↓reduceIte] at e; cases e
  have hvSlice : Heaplet.ValidIn m (Heaplet.bytesSlice b o q bs) := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q' v e
    simp only [Heaplet.bytesSlice] at e
    split at e
    · next h =>
      obtain ⟨rfl, hlo, hhi⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨blk, hb, by omega, ?_⟩
      have hi : i - o < bs.length := by omega
      have hadd : o + (i - o) = i := by omega
      simpa [hadd] using hbytes (i - o) hi
    · cases e
  refine ⟨(Heaplet.ValidIn.op_iff hc).mpr ⟨hvMeta, hvSlice⟩, ?_, ?_, fun _ => rfl⟩
  · intro ⟨x, i⟩ q' v e
    simp only [Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, _⟩ := e; exact hq
    · cases e
  · intro x bm e
    simp only [Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e
    by_cases hxb : x = b
    · subst hxb; simp only [↓reduceIte, Option.some.injEq] at e; subst e; exact ⟨blk, hb, rfl⟩
    · simp only [hxb, ↓reduceIte] at e; cases e

/-- Extract concrete `List UInt8` from a `ReadableSlice`. -/
theorem readableSlice_bytes {m : Mem} {s : Val} {esize n : Nat}
    (h : ReadableSlice m s esize n) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (bs : List UInt8),
      s = .ptr b (Int64.ofInt (o : Int)) ∧
      m.blocks b = some blk ∧
      o + esize * n ≤ blk.size ∧
      o + esize * n < ptrDiffLimit ∧
      (n = 0 ∨ Mem.isAligned blk (Int64.ofInt (o : Int)) esize = true) ∧
      bs.length = esize * n ∧
      ∀ i (hi : i < bs.length), blk.bytes (o + i) = .byte (bs[i]'hi) := by
  obtain ⟨b, off, blk, rfl, hblk, hin, hal, hconcr⟩ := h
  have hin' := inBounds_iff.mp hin
  have hlim := blk.sizeLt
  have ho_eq : Int64.ofInt (off.toInt.toNat : Int) = off := by
    have hnn : 0 ≤ off.toInt := hin'.1
    have hcast : ((off.toInt.toNat : Nat) : Int) = off.toInt := Int.toNat_of_nonneg hnn
    rw [hcast]
    cases off with | ofUInt64 u => cases u with | ofBitVec bv =>
      change Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofInt 64 bv.toInt)) = _
      rw [BitVec.ofInt_toInt]
  let o := off.toInt.toNat
  let bs : List UInt8 := (List.range (esize * n)).map fun i =>
    match blk.bytes (o + i) with | .byte u => u | _ => 0
  refine ⟨b, o, blk, bs, by rw [ho_eq], hblk, hin'.2, Nat.lt_of_le_of_lt hin'.2 hlim, by rwa [ho_eq], by simp [bs], ?_⟩
  intro i hi
  have hi' : i < esize * n := by simp [bs] at hi; exact hi
  have hget : bs[i]'hi = match blk.bytes (o + i) with | .byte u => u | _ => 0 := by
    simp [bs]
  rw [hget]
  obtain ⟨u, hu⟩ := hconcr i hi'
  rw [hu]

theorem readableSlice_to_liveBounded {m : Mem} {s : Val} {esize n : Nat}
    {q : Frac} {num den : Nat}
    (hq : q.num * den ≤ num * q.den)
    (h : ReadableSlice m s esize n) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (bs : List UInt8) (hh : Heaplet),
      s = .ptr b (Int64.ofInt (o : Int)) ∧
      m.blocks b = some blk ∧
      o + esize * n ≤ blk.size ∧
      o + esize * n < ptrDiffLimit ∧
      (n = 0 ∨ Mem.isAligned blk (Int64.ofInt (o : Int)) esize = true) ∧
      bs.length = esize * n ∧
      (∀ i (hi : i < bs.length), blk.bytes (o + i) = .byte (bs[i]'hi)) ∧
      (BlockInfo b (BlockMeta.ofBlock blk) ∗ BytesAt b o q bs) hh ∧
      LiveBounded m hh num den := by
  obtain ⟨b, o, blk, bs, hs, hblk, hbound, hlim, hal, hlen, hbytes⟩ := readableSlice_bytes h
  have hc : Heaplet.Compat (Heaplet.metaOnly b (BlockMeta.ofBlock blk))
      (Heaplet.bytesSlice b o q (bs.map .byte)) :=
    ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
  have hP : (BlockInfo b (BlockMeta.ofBlock blk) ∗ BytesAt b o q bs)
      (Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) (Heaplet.bytesSlice b o q (bs.map .byte))) :=
    ⟨_, _, hc, rfl, rfl, rfl⟩
  have hlb := bytesSlice_liveBounded (q := q) (bs := bs.map .byte) hblk (by simpa [hlen] using hbound)
    (fun i hi => by simp only [List.length_map] at hi; rw [List.getElem_map]; exact hbytes i hi) hq
  exact ⟨b, o, blk, bs, _, hs, hblk, hbound, hlim, hal, hlen, hbytes, hP, hlb⟩

theorem readableSlice_to_PCM {m : Mem} {s : Val} {esize n : Nat}
    (h : ReadableSlice m s esize n) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (bs : List UInt8),
      s = .ptr b (Int64.ofInt (o : Int)) ∧
      m.blocks b = some blk ∧
      o + esize * n ≤ blk.size ∧
      o + esize * n < ptrDiffLimit ∧
      (n = 0 ∨ Mem.isAligned blk (Int64.ofInt (o : Int)) esize = true) ∧
      bs.length = esize * n ∧
      (∀ i (hi : i < bs.length), blk.bytes (o + i) = .byte (bs[i]'hi)) ∧
      PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ BytesAt b o Frac.half bs)
        (frameHalfPCM m (writes [])) := by
  obtain ⟨b, o, blk, bs, hh, hs, hblk, hbound, hlim, hal, hlen, hbytes, hP, hlb⟩ :=
    readableSlice_to_liveBounded (q := Frac.half) (num := 1) (den := 2) (by decide) h
  exact ⟨b, o, blk, bs, hs, hblk, hbound, hlim, hal, hlen, hbytes,
    liveBounded_to_PCMSt (by decide) (by decide) hP hlb⟩

theorem twoReadableSlices_to_PCM {m : Mem} {s1 s2 : Val} {e1 n1 e2 n2 : Nat}
    (h1 : ReadableSlice m s1 e1 n1) (h2 : ReadableSlice m s2 e2 n2) :
    ∃ (b1 : BlockId) (o1 : Nat) (blk1 : Block) (bs1 : List UInt8)
      (b2 : BlockId) (o2 : Nat) (blk2 : Block) (bs2 : List UInt8),
      s1 = .ptr b1 (Int64.ofInt (o1 : Int)) ∧ m.blocks b1 = some blk1 ∧
      o1 + e1 * n1 ≤ blk1.size ∧ o1 + e1 * n1 < ptrDiffLimit ∧ bs1.length = e1 * n1 ∧
      s2 = .ptr b2 (Int64.ofInt (o2 : Int)) ∧ m.blocks b2 = some blk2 ∧
      o2 + e2 * n2 ≤ blk2.size ∧ o2 + e2 * n2 < ptrDiffLimit ∧ bs2.length = e2 * n2 ∧
      PCMSt m ((BlockInfo b1 (BlockMeta.ofBlock blk1) ∗ BytesAt b1 o1 q4 bs1) ∗
               (BlockInfo b2 (BlockMeta.ofBlock blk2) ∗ BytesAt b2 o2 q4 bs2))
        (frameHalfPCM m (writes [])) := by
  obtain ⟨b1, o1, blk1, bs1, hh1, hs1, hblk1, hbd1, hlm1, _, hlen1, _, hP1, hlb1⟩ :=
    readableSlice_to_liveBounded (q := q4) (num := 1) (den := 4) (by decide) h1
  obtain ⟨b2, o2, blk2, bs2, hh2, hs2, hblk2, hbd2, hlm2, _, hlen2, _, hP2, hlb2⟩ :=
    readableSlice_to_liveBounded (q := q4) (num := 1) (den := 4) (by decide) h2
  obtain ⟨hc12, hlb12⟩ := liveBounded_op (by decide) (by decide) hlb1 hlb2
  have hP12 : ((BlockInfo b1 (BlockMeta.ofBlock blk1) ∗ BytesAt b1 o1 q4 bs1) ∗
               (BlockInfo b2 (BlockMeta.ofBlock blk2) ∗ BytesAt b2 o2 q4 bs2))
      (Heaplet.op hh1 hh2) := ⟨hh1, hh2, hc12, rfl, hP1, hP2⟩
  exact ⟨b1, o1, blk1, bs1, b2, o2, blk2, bs2, hs1, hblk1, hbd1, hlm1, hlen1,
    hs2, hblk2, hbd2, hlm2, hlen2, liveBounded_to_PCMSt (by decide) (by decide) hP12 hlb12⟩

/-- Build `PCMSt` for a writable slice `WritableSlice m s esize n` (full frac `1` on `[o, o + esize * n)`),
compatible with `frameHalfPCM m (writes [s])`. -/
theorem writableSlice_to_PCM {m : Mem} {s : Val} {esize n : Nat}
    (h : WritableSlice m s esize n) :
    ∃ (b : BlockId) (o : Nat) (blk : Block),
      s = .ptr b (Int64.ofInt (o : Int)) ∧
      m.blocks b = some blk ∧
      blk.perm = .rw ∧
      o + esize * n ≤ blk.size ∧
      o + esize * n < ptrDiffLimit ∧
      (n = 0 ∨ Mem.isAligned blk (Int64.ofInt (o : Int)) esize = true) ∧
      PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b o (esize * n))
        (frameHalfPCM m (writes [s])) := by
  obtain ⟨b, off, blk, rfl, hblk, hperm, hin, hal⟩ := h
  have hin' := inBounds_iff.mp hin
  have hlim := blk.sizeLt
  have ho_eq : Int64.ofInt (off.toInt.toNat : Int) = off := by
    have hcast : ((off.toInt.toNat : Nat) : Int) = off.toInt := Int.toNat_of_nonneg hin'.1
    rw [hcast]
    cases off with | ofUInt64 u => cases u with | ofBitVec bv =>
      change Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofInt 64 bv.toInt)) = _
      rw [BitVec.ofInt_toInt]
  let o := off.toInt.toNat
  let raw : List MemByte := (List.range (esize * n)).map fun i => blk.bytes (o + i)
  have hrawLen : raw.length = esize * n := by simp [raw]
  have hcMeta : Heaplet.Compat (Heaplet.metaOnly b (BlockMeta.ofBlock blk))
      (Heaplet.bytesSlice b o Frac.full raw) :=
    ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
  let hh := Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk))
      (Heaplet.bytesSlice b o Frac.full raw)
  have hlb := bytesSlice_liveBounded (q := Frac.full) (bs := raw) (num := 1) (den := 1)
    hblk (by rw [hrawLen]; exact hin'.2) (fun i hi => by simp only [raw, List.getElem_map, List.getElem_range]; rfl) (by decide)
  have hallB : writes [.ptr b off] b := ⟨.ptr b off, .head _, rfl⟩
  have hFnone : C99.Logic.frameOutside m (writes [.ptr b off]) b = none :=
    C99.Logic.frameOutside_of_allowed hallB
  have hcF : Heaplet.Compat hh (frameHalfPCM m (writes [.ptr b off])) := by
    refine ⟨?_, ?_, fun _ => Or.inl rfl⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [hh, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1
      split at e1
      · next h1 =>
        obtain ⟨rfl, _, _⟩ := h1
        simp only [frameHalfPCM, hFnone] at e2; cases e2
      · cases e1
    · intro x bm1 bm2 e1 e2
      simp only [hh, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1
      by_cases hxb : x = b
      · subst hxb; simp only [frameHalfPCM, hFnone] at e2; cases e2
      · simp only [hxb, ↓reduceIte] at e1; cases e1
  have hP : (BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b o (esize * n)) hh :=
    ⟨_, _, hcMeta, rfl, rfl, ⟨raw, Heaplet.empty, _, Heaplet.compat_empty_left _,
      (Heaplet.op_empty_left _).symm, ⟨hrawLen, rfl⟩, rfl⟩⟩
  refine ⟨b, o, blk, by rw [ho_eq], hblk, hperm, hin'.2, Nat.lt_of_le_of_lt hin'.2 hlim, by rwa [ho_eq],
    ⟨hh, hP, hcF, (Heaplet.ValidIn.op_iff hcF).mpr ⟨hlb.valid, validIn_frameHalfPCM m _⟩⟩⟩

/-- Build `PCMSt` for a writable slice `dest` AND a byte-disjoint readable slice `src`,
working EVEN WHEN `dest` and `src` lie inside the SAME block at disjoint byte offsets! -/
theorem writableSlice_readableSlice_disj_to_PCM {m : Mem} {dest src : Val}
    {ed nd es ns : Nat}
    (hw : WritableSlice m dest ed nd)
    (hr : ReadableSlice m src es ns)
    (hdisj : DisjointSlice dest (ed * nd) src (es * ns)) :
    ∃ (bd : BlockId) (od : Nat) (blkd : Block)
      (bs : BlockId) (os : Nat) (blks : Block) (raw : List UInt8),
      dest = .ptr bd (Int64.ofInt (od : Int)) ∧ m.blocks bd = some blkd ∧ blkd.perm = .rw ∧
      od + ed * nd ≤ blkd.size ∧ od + ed * nd < ptrDiffLimit ∧
      (nd = 0 ∨ Mem.isAligned blkd (Int64.ofInt (od : Int)) ed = true) ∧
      src = .ptr bs (Int64.ofInt (os : Int)) ∧ m.blocks bs = some blks ∧
      os + es * ns ≤ blks.size ∧ os + es * ns < ptrDiffLimit ∧
      (ns = 0 ∨ Mem.isAligned blks (Int64.ofInt (os : Int)) es = true) ∧
      raw.length = es * ns ∧
      (∀ i (hi : i < raw.length), blks.bytes (os + i) = .byte (raw[i]'hi)) ∧
      PCMSt m ((BlockInfo bd (BlockMeta.ofBlock blkd) ∗ Uninit bd od (ed * nd)) ∗
               (BlockInfo bs (BlockMeta.ofBlock blks) ∗ BytesAt bs os Frac.half raw))
        (frameHalfPCM m (writes [dest])) := by
  obtain ⟨bd, od, blkd, hdest, hblkd, hperm, hbdd, hlimd, hald, hsW⟩ := writableSlice_to_PCM hw
  obtain ⟨bs, os, blks, raw, hhR, hsrc, hblks, hbds, hlims, hals, hlen, hbytes, hPR, hlbR⟩ :=
    readableSlice_to_liveBounded (q := Frac.half) (num := 1) (den := 2) (by decide) hr
  obtain ⟨hhW, hPW, hcWF, hvWF⟩ := hsW
  have hvW := ((Heaplet.ValidIn.op_iff hcWF).mp hvWF).1
  have hdisj' := hdisj bd (Int64.ofInt (od : Int)) bs (Int64.ofInt (os : Int)) hdest hsrc
  rw [int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)] at hdisj'
  -- Show `hhW` and `hhR` are compatible (even if `bd = bs`!)
  obtain ⟨hW1, hW2, hcW12, rfl, rfl, hU⟩ := hPW
  obtain ⟨rawW, hU1, hU2, hcU, hUeq, ⟨hrawWLen, rfl⟩, hU2eq⟩ := hU
  subst hU2eq
  have hW2eq : hW2 = Heaplet.bytesSlice bd od Frac.full rawW := by
    rw [hUeq, Heaplet.op_empty_left]
  subst hW2eq
  have hcWR : Heaplet.Compat (Heaplet.op (Heaplet.metaOnly bd (BlockMeta.ofBlock blkd))
      (Heaplet.bytesSlice bd od Frac.full rawW)) hhR := by
    refine ⟨?_, ?_, fun _ => Or.inl rfl⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1
      split at e1
      · next h1 =>
        obtain ⟨rfl, hlo1, hhi1⟩ := h1
        obtain ⟨hR1, hR2, _, rfl, rfl, rfl⟩ := hPR
        simp only [Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e2
        split at e2
        · next h2 =>
          obtain ⟨rfl, hlo2, hhi2⟩ := h2
          simp only [List.length_map] at hhi2
          rcases hdisj' with hne | hle | hge
          · exact absurd rfl hne
          · omega
          · omega
        · cases e2
      · cases e1
    · intro x bm1 bm2 e1 e2
      simp only [Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1
      by_cases hxb : x = bd
      · subst hxb; simp only [↓reduceIte, Option.some.injEq] at e1; subst e1
        obtain ⟨blk2, hlive2, hbm2⟩ := hlbR.metaLive x bm2 e2
        rw [hblkd, Option.some.injEq] at hlive2; subst hlive2; exact hbm2
      · simp only [hxb, ↓reduceIte] at e1; cases e1
  have hcRF : Heaplet.Compat hhR (frameHalfPCM m (writes [dest])) :=
    liveBounded_compat_frameHalf (by decide) (by decide) hlbR
  let hW := Heaplet.op (Heaplet.metaOnly bd (BlockMeta.ofBlock blkd)) (Heaplet.bytesSlice bd od Frac.full rawW)
  have hcAll : Heaplet.Compat (Heaplet.op hW hhR) (frameHalfPCM m (writes [dest])) := by
    refine ⟨?_, ?_, fun x => Or.inl (by simp [hW, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice, hlbR.noDealloc x])⟩
    · intro p q1 v1 q2 v2 e1 e2
      simp only [Heaplet.op] at e1
      cases ew : hW.bytes p with
      | none => rw [ew] at e1; exact hcRF.1 p q1 v1 q2 v2 e1 e2
      | some pW =>
        rw [ew] at e1
        cases er : hhR.bytes p with
        | none => rw [er] at e1; injection e1 with h; subst h; exact hcWF.1 p q1 v1 q2 v2 ew e2
        | some pR =>
          have hpbd : p.1 = bd := by
            rcases p with ⟨x, i⟩
            simp only [hW, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at ew
            split at ew
            · next h1 => exact h1.1
            · cases ew
          have hFnone : C99.Logic.frameOutside m (writes [dest]) bd = none :=
            C99.Logic.frameOutside_of_allowed ⟨dest, .head _, by rw [hdest]; rfl⟩
          rcases p with ⟨x, i⟩; dsimp only at hpbd; subst hpbd
          simp only [frameHalfPCM, hFnone] at e2; cases e2
    · intro x bm1 bm2 e1 e2
      simp only [Heaplet.op] at e1
      cases ew : hW.blockMeta x with
      | none => rw [ew] at e1; exact hcRF.2.1 x bm1 bm2 e1 e2
      | some bW => rw [ew] at e1; injection e1 with h; subst h; exact hcWF.2.1 x bW bm2 ew e2
  have hvAll : Heaplet.ValidIn m (Heaplet.op (Heaplet.op (Heaplet.op (Heaplet.metaOnly bd (BlockMeta.ofBlock blkd))
      (Heaplet.bytesSlice bd od Frac.full rawW)) hhR) (frameHalfPCM m (writes [dest]))) := by
    rw [Heaplet.ValidIn.op_iff hcAll, Heaplet.ValidIn.op_iff hcWR]
    exact ⟨⟨hvW, hlbR.valid⟩, validIn_frameHalfPCM m _⟩
  refine ⟨bd, od, blkd, bs, os, blks, raw, hdest, hblkd, hperm, hbdd, hlimd, hald,
    hsrc, hblks, hbds, hlims, hals, hlen, fun i hi => hbytes i (by omega), ?_⟩
  refine ⟨_, ⟨_, hhR, hcWR, rfl, ?_, hPR⟩, hcAll, hvAll⟩
  exact ⟨_, _, hcW12, rfl, rfl, ⟨rawW, Heaplet.empty, _, Heaplet.compat_empty_left _,
    (Heaplet.op_empty_left _).symm, ⟨hrawWLen, rfl⟩, rfl⟩⟩

/-- Convert `BlockInfo bp bm ∗ Uninit bp op 4` (with 4-byte alignment & rw perm) into `PointsToAny`. -/
theorem uninit4_to_pointsToAny {tags : TypeEnv} {bp op : Nat} {blk : Block} {ty : CTy}
    (hperm : blk.perm = .rw)
    (hsz : sizeofTy tags ty = 4)
    (hal : Mem.isAligned blk (Int64.ofInt (op : Int)) (alignofTy tags ty) = true)
    (hbound : op + 4 ≤ blk.size) :
    BlockInfo bp (BlockMeta.ofBlock blk) ∗ Uninit bp op 4 ⊢
      PointsToAny tags bp op ty := by
  intro h ⟨h1, h2, hc, heq, hB, hU⟩
  subst hB heq
  obtain ⟨raw, hU1, hU2, _, hUeq, ⟨hrawLen, rfl⟩, hU2eq⟩ := hU
  subst hU2eq
  have h2eq : h2 = Heaplet.bytesSlice bp op Frac.full raw := by
    rw [hUeq, Heaplet.op_empty_left]
  subst h2eq
  have hlim := blk.sizeLt
  have hop_toInt : (Int64.ofInt (op : Int)).toInt = (op : Int) := int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlim)
  have halMod : (blk.baseAddr.toNat + op) % alignofTy tags ty = 0 := by
    unfold Mem.isAligned at hal
    simp only [hop_toInt, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
    exact hal.2
  unfold PointsToAny
  refine ⟨BlockMeta.ofBlock blk, Heaplet.empty, _, Heaplet.compat_empty_left _,
    (Heaplet.op_empty_left _).symm, ⟨⟨hperm, halMod, by simp [BlockMeta.ofBlock, hsz]; exact hbound⟩, rfl⟩, ?_⟩
  exact ⟨Heaplet.metaOnly bp (BlockMeta.ofBlock blk), Heaplet.bytesSlice bp op Frac.full raw, hc, rfl, rfl,
    ⟨raw, Heaplet.empty, _, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm,
      ⟨by omega, rfl⟩, rfl⟩⟩

/-- Extract `ReadableU32Cell m' puc` from `PCMSt m' (PointsToRW tags bp op (.int .u32) v ∗ R) F`. -/
theorem pointsToRW_to_readableU32Cell {tags : TypeEnv} {m' : Mem} {bp op : Nat}
    {v : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m' (PointsToRW tags bp op (.int .u32) v ∗ R) F) :
    ReadableU32Cell m' (.ptr bp (Int64.ofInt (op : Int))) := by
  have hs' : PCMSt m' (PointsTo tags bp op Frac.full (.int .u32) v ∗ R) F := by
    unfold PointsToRW at hs
    obtain ⟨bm, hs1⟩ := PCMSt.elim_exists_sep hs
    obtain ⟨_, hs2⟩ := (hs1.conseq (psep_assoc _ _ _).mp).elim_pure_left
    exact (hs2.conseq (psep_assoc _ _ _).mp).drop_left
  obtain ⟨blk, hblk, hbound⟩ := PCMSt.pointsTo_live hs'
  have hrd : Sem.readVal tags m' bp (Int64.ofInt (op : Int)) (.int .u32) = some v :=
    PCMSt.readVal_unqual rfl hs'
  have hlim := blk.sizeLt
  have hsz4 : sizeofTy tags (.int .u32) = 4 := by simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  have hop : (Int64.ofInt (op : Int)).toInt = (op : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlim)
  unfold Sem.readVal at hrd
  simp only [CTy.unqual, CTy.intKind?, hblk, bind, Option.bind, IntKind.align, IntKind.bytes, IntKind.bits] at hrd
  cases hal : Mem.isAligned blk (Int64.ofInt (op : Int)) 4 with
  | false => simp [hal, guard] at hrd
  | true =>
    simp only [hal, guard_true] at hrd
    cases hrb : m'.readBytes bp (Int64.ofInt (op : Int)) 4 with
    | none => simp [hrb] at hrd
    | some bs =>
      simp only [hrb] at hrd
      have hconcr : ∀ i < 4, ∃ byte, blk.bytes (op + i) = .byte byte := by
        unfold Mem.readBytes at hrb
        simp only [hblk, hop, Int.toNat_natCast, bind, Option.bind] at hrb
        cases hinb : Mem.inBounds blk (Int64.ofInt (op : Int)) 4 with
        | false => simp [hinb, guard] at hrb
        | true =>
          simp only [hinb, guard_true, pure, Pure.pure, Option.some.injEq] at hrb; subst hrb
          intro i hi
          have hdec : Mem.decodeInt .u32 ((List.range 4).map fun j => blk.bytes (op + j)) ≠ none := by
            intro hnone; rw [hnone] at hrd; cases hrd
          unfold Mem.decodeInt at hdec
          have hmem : blk.bytes (op + i) ∈ (List.range 4).map (fun j => blk.bytes (op + j)) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
          cases hbv : blk.bytes (op + i) with
          | byte u => exact ⟨u, rfl⟩
          | undef | ptrFrag _ _ _ | fnFrag _ _ =>
            exfalso; apply hdec
            have hgoNone : ∀ l : List MemByte, ∀ mb ∈ l, (∀ u, mb ≠ .byte u) →
                ∀ acc shift, Mem.decodeInt.go acc shift l = none := by
              intro l mb hml hnb
              induction l with
              | nil => cases hml
              | cons hd tl ih =>
                intro acc shift
                simp only [List.mem_cons] at hml
                rcases hml with rfl | htl
                · cases mb with
                  | byte u => exact False.elim (hnb u rfl)
                  | undef | ptrFrag _ _ _ | fnFrag _ _ => rfl
                · unfold Mem.decodeInt.go
                  cases hd with
                  | byte u => exact ih htl _ _
                  | undef | ptrFrag _ _ _ | fnFrag _ _ => rfl
            have hbad := hgoNone _ _ (hbv ▸ hmem) (fun u h => by cases h) 0 0
            simp [hbad]
      refine ⟨bp, Int64.ofInt (op : Int), blk, rfl, hblk, ?_, Or.inr hal, ?_⟩
      · rw [inBounds_iff, hop, Int.toNat_natCast]
        exact ⟨Int.natCast_nonneg _, by omega⟩
      · intro i hi
        rw [hop, Int.toNat_natCast]
        exact hconcr i (by omega)

/-! ## 5. Direct `WP` Rules for Byte-Slice Reads, Writes, Pointer Ops, & Libc Calls -/

/-- Read any unsigned/signed scalar `el` at byte offset `pos` directly from
`BlockInfo b bm ∗ BytesAt b o q bs` without splitting `BytesAt`! -/
theorem readVal_of_bytesAt {tags : TypeEnv} {m : Mem} {b o pos : Nat} {bm : BlockMeta}
    {q : Frac} {bs : List UInt8} {el : CTy} {ik : IntKind} {R : PProp} {F : Heaplet}
    (hsk : scalarKind? el = some (.int ik))
    (hlo : o ≤ pos)
    (hhi : pos + ik.bytes ≤ o + bs.length)
    (hal : (bm.baseAddr.toNat + pos) % ik.align = 0)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F) :
    ∃ bv : BitVec ik.bits,
      Sem.readVal tags m b (Int64.ofInt (pos : Int)) el = some (.int ik bv) ∧
      ((h8 : ik = .u8) → bv = h8 ▸ BitVec.ofNat 8 (bs[pos - o]'(by subst h8; simp [IntKind.bytes, IntKind.bits] at hhi; omega)).toNat) := by
  have hne : 0 < bs.length := by have := intKind_bytes_pos ik; omega
  obtain ⟨blk, hblk, hbm⟩ := PCMSt.bytesAt_live hne hs
  have hbound : o + bs.length ≤ blk.size := by
    obtain ⟨h, ⟨h1, h2, hc12, rfl, rfl, ⟨h2a, h2b, hc2, rfl, h2aP, _⟩⟩, hcF, hvF⟩ := hs
    subst h2aP
    have hv := (((Heaplet.ValidIn.op_iff hcF).mp hvF).1 |> (Heaplet.ValidIn.op_iff hc12).mp).2 |> (Heaplet.ValidIn.op_iff hc2).mp
    have hlast : (Heaplet.bytesSlice b o q (bs.map MemByte.byte)).bytes (b, o + (bs.length - 1)) =
        some (q, (bs.map MemByte.byte)[bs.length - 1]'(by simp; omega)) := by
      unfold Heaplet.bytesSlice; dsimp only
      have hc : b = b ∧ o ≤ o + (bs.length - 1) ∧ o + (bs.length - 1) < o + (bs.map MemByte.byte).length := by
        simp; omega
      simp only [hc, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
    obtain ⟨blk', hblk', hlt, _⟩ := hv.1.1 b (o + (bs.length - 1)) q _ hlast
    rw [hblk, Option.some.injEq] at hblk'; subst hblk'; omega
  have hlim := blk.sizeLt
  have hpos_toInt : (Int64.ofInt (pos : Int)).toInt = (pos : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlim)
  have hbytes : ∀ i (hi : i < ik.bytes),
      blk.bytes (pos + i) = .byte (bs[pos - o + i]'(by omega)) := by
    intro i hi
    obtain ⟨h, ⟨h1, h2, hc12, rfl, rfl, ⟨h2a, h2b, hc2, rfl, h2aP, _⟩⟩, hcF, hvF⟩ := hs
    subst h2aP
    have hv := (((Heaplet.ValidIn.op_iff hcF).mp hvF).1 |> (Heaplet.ValidIn.op_iff hc12).mp).2 |> (Heaplet.ValidIn.op_iff hc2).mp
    have hget : (Heaplet.bytesSlice b o q (bs.map MemByte.byte)).bytes (b, pos + i) =
        some (q, .byte (bs[pos - o + i]'(by omega))) := by
      unfold Heaplet.bytesSlice; dsimp only
      have hc : b = b ∧ o ≤ pos + i ∧ pos + i < o + (bs.map MemByte.byte).length := by simp; omega
      simp only [hc, and_self, ↓reduceDIte]
      have heq : pos + i - o = pos - o + i := by omega
      simp [heq]
    obtain ⟨blk', hblk', _, hbv⟩ := hv.1.1 b (pos + i) q _ hget
    rw [hblk, Option.some.injEq] at hblk'; subst hblk'; exact hbv
  have halBlk : Mem.isAligned blk (Int64.ofInt (pos : Int)) ik.align = true := by
    unfold Mem.isAligned
    rw [hpos_toInt, Int.toNat_natCast]
    have hba : blk.baseAddr = bm.baseAddr := by rw [← hbm]; rfl
    rw [hba]
    simp [Int.natCast_nonneg, intKind_align_pos ik, hal]
  have hinBlk : Mem.inBounds blk (Int64.ofInt (pos : Int)) ik.bytes = true := by
    rw [inBounds_iff, hpos_toInt, Int.toNat_natCast]
    exact ⟨Int.natCast_nonneg _, by omega⟩
  have hconcr : ∀ i < ik.bytes, ∃ u : UInt8, blk.bytes ((Int64.ofInt (pos : Int)).toInt.toNat + i) = .byte u := by
    intro i hi; rw [hpos_toInt, Int.toNat_natCast]; exact ⟨_, hbytes i hi⟩
  obtain ⟨bv, hrv⟩ := readVal_int_of_bytes tags hblk halBlk hinBlk hconcr
  have hrv_el : Sem.readVal tags m b (Int64.ofInt (pos : Int)) el = some (.int ik bv) := by
    have hu : el.unqual = .int ik ∨ ∃ tag isU, el.unqual = .enumTy tag isU ∧ (if isU then .u32 else .i32) = ik := by
      unfold scalarKind? at hsk
      cases hu' : el.unqual <;> simp [hu'] at hsk
      · subst hsk; exact .inl rfl
      · rename_i tag isU; exact .inr ⟨tag, isU, rfl, hsk⟩
    unfold Sem.readVal at hrv ⊢
    rcases hu with heq | ⟨tag, isU, heq, hik⟩
    · rw [heq]; exact hrv
    · rw [heq]; cases isU
      · simp only [Bool.false_eq_true, ↓reduceIte] at hik; subst hik
        simp only [CTy.unqual, CTy.intKind?] at hrv ⊢; exact hrv
      · simp only [↓reduceIte] at hik; subst hik
        simp only [CTy.unqual, CTy.intKind?] at hrv ⊢; exact hrv
  refine ⟨bv, hrv_el, fun hik => ?_⟩
  subst hik
  have h1 : blk.bytes pos = .byte (bs[pos - o]'(by simp [IntKind.bytes, IntKind.bits] at hhi; omega)) := by
    simpa using hbytes 0 (by decide)
  unfold Sem.readVal Mem.readBytes at hrv
  simp only [CTy.unqual, CTy.intKind?, hblk, halBlk, hinBlk, guard_true, hpos_toInt, Int.toNat_natCast,
    bind, Option.bind, pure, Pure.pure] at hrv
  simp [IntKind.bytes, IntKind.bits, List.range_succ, h1, Mem.decodeInt, Mem.decodeInt.go, guard] at hrv
  cases hrv
  apply BitVec.eq_of_toNat_eq; simp

private theorem evalPtrAdd_ok {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b base pos : Nat} {el : CTy} {idx : Int} {blk : Block}
    (hblk : m.blocks b = some blk)
    (hpos : (pos : Int) = (base : Int) + idx * (max 1 (sizeofTy tags el) : Int))
    (hbase_le : base ≤ blk.size) (hpos_le : pos ≤ blk.size) :
    evalPtrAdd cfg tags m (.ptr b (Int64.ofInt (base : Int))) el idx =
      some (.ptr b (Int64.ofInt (pos : Int))) := by
  have hlim := blk.sizeLt
  have hbase_toInt : (Int64.ofInt (base : Int)).toInt = (base : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt hbase_le hlim)
  unfold evalPtrAdd
  by_cases h0 : idx = 0
  · subst h0
    have hpeq : pos = base := by simp at hpos; omega
    subst hpeq
    by_cases ha : cfg.allowAddZeroAny = true
    · simp [ha]
    · simp only [beq_self_eq_true, ha, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        hblk, hbase_toInt, Int.zero_mul, Int.add_zero, bind, Option.bind, pure, Pure.pure]
      have hle : (pos : Int) ≤ (blk.size : Int) := by omega
      simp [guard, Int.natCast_nonneg, hle]
  · have hif : (idx == 0 && cfg.allowAddZeroAny) = false := by simp [h0]
    simp only [hif, Bool.false_eq_true, ↓reduceIte, hblk, hbase_toInt, ← hpos,
      bind, Option.bind, pure, Pure.pure]
    have hle : (pos : Int) ≤ (blk.size : Int) := by omega
    simp [guard, Int.natCast_nonneg, hle]

/-- Direct `*s` read from `BlockInfo b bm ∗ BytesAt b o q bs`! -/
theorem WP.deref_read_bytesAt {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b o pos : Nat} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {pty el : CTy} {ik : IntKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hsk : scalarKind? el = some (.int ik))
    (hlo : o ≤ pos) (hhi : pos + ik.bytes ≤ o + bs.length)
    (hal : (bm.baseAddr.toNat + pos) % ik.align = 0)
    (hmods : mods.conflicts b (Int64.ofInt (pos : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F)
    (hk : ∀ bv : BitVec ik.bits,
      ((h8 : ik = .u8) → bv = h8 ▸ BitVec.ofNat 8 (bs[pos - o]'(by subst h8; simp [IntKind.bytes, IntKind.bits] at hhi; omega)).toNat) →
      WP prog cfg ext n (.running (.expr (.ret (.rval (.int ik bv) el.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (pos : Int))) pty) (.derefF .rval :: fs))
        ctx mods) env blks m os k) Φ := by
  obtain ⟨bv, hrd, hu8⟩ := readVal_of_bytesAt (tags := prog.tags) hsk hlo hhi hal hs
  refine WP.of_exprPure ?_ (hk bv hu8)
  unfold stepExprPure
  simp [hpty, readPlace_scalar hsk hmods hrd]

/-- Direct `s[idx]` read (supports BOTH positive `0, 1, 2, 3` AND negative `-1, -2, -3, -4` indices!)
from `BlockInfo b bm ∗ BytesAt b o q bs`! -/
theorem WP.index_read_bytesAt {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b o base pos : Nat} {idx : Int} {bm : BlockMeta} {q : Frac} {bs : List UInt8}
    {pty el ity : CTy} {ik idxK : IntKind} {idxBv : BitVec idxK.bits}
    {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hsk : scalarKind? el = some (.int ik))
    (hidx : (if idxK.signed then idxBv.toInt else (idxBv.toNat : Int)) = idx)
    (hpos : (pos : Int) = (base : Int) + idx * (ik.bytes : Int))
    (hbase_le : base ≤ bm.size)
    (hlo : o ≤ pos) (hhi : pos + ik.bytes ≤ o + bs.length)
    (hal : (bm.baseAddr.toNat + pos) % ik.align = 0)
    (hmods : mods.conflicts b (Int64.ofInt (pos : Int)) (sizeofTy prog.tags el) = false)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q bs ∗ R) F)
    (hk : ∀ bv : BitVec ik.bits,
      ((h8 : ik = .u8) → bv = h8 ▸ BitVec.ofNat 8 (bs[pos - o]'(by subst h8; simp [IntKind.bytes, IntKind.bits] at hhi; omega)).toNat) →
      WP prog cfg ext n (.running (.expr (.ret (.rval (.int ik bv) el.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int idxK idxBv) ity)
        (.indexIdxF .rval (.ptr b (Int64.ofInt (base : Int))) pty :: fs))
        ctx mods) env blks m os k) Φ := by
  have hne : 0 < bs.length := by have := intKind_bytes_pos ik; omega
  obtain ⟨blk, hblk, hbm⟩ := PCMSt.bytesAt_live hne hs
  have hszEl : sizeofTy prog.tags el = ik.bytes := sizeofTy_scalar prog.tags hsk
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (ik.bytes : Int) := by
    rw [hszEl]; have := intKind_bytes_pos ik; omega
  have hblkSz : blk.size = bm.size := by rw [← hbm]; rfl
  have hlim := blk.sizeLt
  have hbase_toInt : (Int64.ofInt (base : Int)).toInt = (base : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlim)
  have hpos_le : pos ≤ blk.size := by
    obtain ⟨h, ⟨h1, h2, hc12, rfl, rfl, ⟨h2a, h2b, hc2, rfl, h2aP, _⟩⟩, hcF, hvF⟩ := hs
    subst h2aP
    have hv := (((Heaplet.ValidIn.op_iff hcF).mp hvF).1 |> (Heaplet.ValidIn.op_iff hc12).mp).2 |> (Heaplet.ValidIn.op_iff hc2).mp
    have hlast : (Heaplet.bytesSlice b o q (bs.map MemByte.byte)).bytes (b, pos) =
        some (q, (bs.map MemByte.byte)[pos - o]'(by simp; have := intKind_bytes_pos ik; omega)) := by
      unfold Heaplet.bytesSlice; dsimp only
      have hc : b = b ∧ o ≤ pos ∧ pos < o + (bs.map MemByte.byte).length := by simp; have := intKind_bytes_pos ik; omega
      simp only [hc, and_self, ↓reduceDIte]
    obtain ⟨blk', hblk', hlt, _⟩ := hv.1.1 b pos q _ hlast
    rw [hblk, Option.some.injEq] at hblk'; subst hblk'; omega
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (base : Int))) el idx =
      some (.ptr b (Int64.ofInt (pos : Int))) :=
    evalPtrAdd_ok hblk (by rw [hmaxSz]; exact hpos) (by omega) hpos_le
  obtain ⟨bv, hrd, hu8⟩ := readVal_of_bytesAt (tags := prog.tags) hsk hlo hhi hal hs
  refine WP.of_exprPure ?_ (hk bv hu8)
  unfold stepExprPure
  have hval : valAsInt? (.int idxK idxBv) = some (idxK, idx) := by simp [valAsInt?, hidx]
  simp [hpty, hval, hadd, readPlace_scalar hsk hmods hrd]

/-- Direct `s[idx]` lvalue computation from `BlockInfo b bm ∗ Uninit b o len`! -/
theorem WP.index_lval_uninit {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b o base pos len : Nat} {idx : Int} {bm : BlockMeta}
    {pty el ity : CTy} {ik idxK : IntKind} {idxBv : BitVec idxK.bits}
    {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hsk : scalarKind? el = some (.int ik))
    (hidx : (if idxK.signed then idxBv.toInt else (idxBv.toNat : Int)) = idx)
    (hpos : (pos : Int) = (base : Int) + idx * (ik.bytes : Int))
    (hlen : 0 < len)
    (hbase_le : base ≤ bm.size)
    (hpos_le : pos ≤ bm.size)
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b o len ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (pos : Int)) el) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int idxK idxBv) ity)
        (.indexIdxF .lval (.ptr b (Int64.ofInt (base : Int))) pty :: fs))
        ctx mods) env blks m os k) Φ := by
  obtain ⟨blk, hblk, hbm⟩ := PCMSt.uninit_live hlen hs
  have hszEl : sizeofTy prog.tags el = ik.bytes := sizeofTy_scalar prog.tags hsk
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (ik.bytes : Int) := by
    rw [hszEl]; have := intKind_bytes_pos ik; omega
  have hblkSz : blk.size = bm.size := by rw [← hbm]; rfl
  have hlim := blk.sizeLt
  have hbase_toInt : (Int64.ofInt (base : Int)).toInt = (base : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlim)
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (base : Int))) el idx =
      some (.ptr b (Int64.ofInt (pos : Int))) :=
    evalPtrAdd_ok hblk (by rw [hmaxSz]; exact hpos) (by omega) (by omega)
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  have hval : valAsInt? (.int idxK idxBv) = some (idxK, idx) := by simp [valAsInt?, hidx]
  simp [hpty, hval, hadd, readPlace]

/-- Direct scalar write `*p = v` or `s[idx] = v` into `BlockInfo b bm ∗ Uninit b o len`,
preserving `BlockInfo b bm ∗ Uninit b o len` cleanly without splitting `Uninit`! -/
theorem WP.assign_uninit {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b o pos len : Nat} {bm : BlockMeta} {lty vty : CTy}
    {v cv : Val} {ik : IntKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hnc : lty.isConst = false)
    (hsk : scalarKind? lty = some (.int ik))
    (hperm : bm.perm = .rw)
    (hlo : o ≤ pos) (hhi : pos + ik.bytes ≤ o + len)
    (hal : (bm.baseAddr.toNat + pos) % ik.align = 0)
    (hmods : mods.conflicts b (Int64.ofInt (pos : Int)) (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b o len ∗ R) F)
    (hk : ∀ m', PCMSt m' (BlockInfo b bm ∗ Uninit b o len ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval cv lty) fs) ctx
          (⟨b, Int64.ofInt (pos : Int), sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b (Int64.ofInt (pos : Int)) lty :: fs))
        ctx mods) env blks m os k) Φ := by
  have hlenPos : 0 < len := by have := intKind_bytes_pos ik; omega
  obtain ⟨blk, hblk, hbm⟩ := PCMSt.uninit_live hlenPos hs
  have hcan : Canon (.int ik) cv := castVal_canon hsk hcast
  obtain ⟨bv, rfl⟩ := hcan.int_cases
  have hraw : ∃ raw : List MemByte, raw.length = len ∧
      PCMSt m (BlockInfo b bm ∗ PointsToRaw b o Frac.full raw ∗ R) F := by
    have hs1 : PCMSt m (Uninit b o len ∗ (BlockInfo b bm ∗ R)) F := hs.conseq (by pcm_cancel)
    obtain ⟨raw, hs2⟩ := PCMSt.elim_exists_sep hs1
    obtain ⟨hlenEq, hs3⟩ := (hs2.conseq (psep_assoc _ _ _).mp).elim_pure_left
    exact ⟨raw, hlenEq, hs3.conseq (by pcm_cancel)⟩
  obtain ⟨raw, hrawLen, hsRaw⟩ := hraw
  let pre := raw.take (pos - o)
  let mid := (raw.drop (pos - o)).take ik.bytes
  let suf := raw.drop (pos - o + ik.bytes)
  have hsplit : raw = pre ++ (mid ++ suf) := by
    have h1 : raw = raw.take (pos - o) ++ raw.drop (pos - o) := (List.take_append_drop _ _).symm
    have h2 : raw.drop (pos - o) = (raw.drop (pos - o)).take ik.bytes ++ (raw.drop (pos - o)).drop ik.bytes :=
      (List.take_append_drop _ _).symm
    rw [List.drop_drop] at h2
    simpa [pre, mid, suf] using h1.trans (congrArg (raw.take (pos - o) ++ ·) h2)
  have hpreLen : pre.length = pos - o := by simp [pre]; omega
  have hmidLen : mid.length = ik.bytes := by simp [mid]; omega
  have hsMid : PCMSt m (BlockInfo b bm ∗ PointsToRaw b pos Frac.full mid ∗
      (PointsToRaw b o Frac.full pre ∗ PointsToRaw b (pos + ik.bytes) Frac.full suf ∗ R)) F := by
    refine hsRaw.conseq ?_
    have h1 : o + pre.length = pos := by omega
    have h2 : pos + mid.length = pos + ik.bytes := by omega
    calc BlockInfo b bm ∗ PointsToRaw b o Frac.full raw ∗ R
        ⊢ BlockInfo b bm ∗ PointsToRaw b o Frac.full (pre ++ (mid ++ suf)) ∗ R := by rw [← hsplit]; exact Entails.refl _
      _ ⊢ BlockInfo b bm ∗ (PointsToRaw b o Frac.full pre ∗
            (PointsToRaw b (o + pre.length) Frac.full mid ∗
             PointsToRaw b (o + pre.length + mid.length) Frac.full suf)) ∗ R := by
            apply psep_mono_right; apply psep_mono_left
            exact (PointsToRaw_append b o Frac.full pre (mid ++ suf)).mp.trans
              (psep_mono_right (PointsToRaw_append b (o + pre.length) Frac.full mid suf).mp)
      _ ⊢ BlockInfo b bm ∗ PointsToRaw b pos Frac.full mid ∗
            (PointsToRaw b o Frac.full pre ∗ PointsToRaw b (pos + ik.bytes) Frac.full suf ∗ R) := by
            rw [h1, h2]; pcm_cancel
  let enc := Mem.encodeInt ik bv
  have hEncLen : enc.length = ik.bytes := C99.Proof.encodeInt_length ik bv
  have hEncPos : 0 < enc.length := by rw [hEncLen]; exact intKind_bytes_pos ik
  obtain ⟨m', hwrBytes, hsAfterMid⟩ := PCMSt.writeBytes hsMid hperm (by omega) hEncPos
  have hboundPos : pos + ik.bytes ≤ blk.size := by
    obtain ⟨h, ⟨h1, h2, hc12, rfl, rfl, ⟨h2a, h2b, hc2, rfl, h2aP, _⟩⟩, hcF, hvF⟩ := hsMid
    subst h2aP
    have hv := (((Heaplet.ValidIn.op_iff hcF).mp hvF).1 |> (Heaplet.ValidIn.op_iff hc12).mp).2 |> (Heaplet.ValidIn.op_iff hc2).mp
    have hlast : (Heaplet.bytesSlice b pos Frac.full mid).bytes (b, pos + (ik.bytes - 1)) =
        some (Frac.full, mid[ik.bytes - 1]'(by have := intKind_bytes_pos ik; omega)) := by
      unfold Heaplet.bytesSlice; dsimp only
      have hc : b = b ∧ pos ≤ pos + (ik.bytes - 1) ∧ pos + (ik.bytes - 1) < pos + mid.length := by
        have := intKind_bytes_pos ik; omega
      simp only [hc, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
    obtain ⟨blk', hblk', hlt, _⟩ := hv.1.1 b (pos + (ik.bytes - 1)) Frac.full _ hlast
    rw [hblk, Option.some.injEq] at hblk'; subst hblk'; have := intKind_bytes_pos ik; omega
  have hlim := blk.sizeLt
  have hpos_toInt : (Int64.ofInt (pos : Int)).toInt = (pos : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlim)
  have halBlk : Mem.isAligned blk (Int64.ofInt (pos : Int)) ik.align = true := by
    unfold Mem.isAligned
    rw [hpos_toInt, Int.toNat_natCast]
    have hba : blk.baseAddr = bm.baseAddr := by rw [← hbm]; rfl
    rw [hba]
    simp [Int.natCast_nonneg, intKind_align_pos ik, hal]
  have hwrVal : Sem.writeVal m b (Int64.ofInt (pos : Int)) lty (.int ik bv) = some m' := by
    unfold Sem.writeVal
    have hnc' : lty.isConst = false := hnc
    simp only [hnc', Bool.not_false, guard_true, hblk, bind, Option.bind]
    have hu : lty.unqual = .int ik ∨ ∃ tag isU, lty.unqual = .enumTy tag isU ∧ (if isU then .u32 else .i32) = ik := by
      unfold scalarKind? at hsk
      cases hu' : lty.unqual <;> simp [hu'] at hsk
      · subst hsk; exact .inl rfl
      · rename_i tag isU; exact .inr ⟨tag, isU, rfl, hsk⟩
    have hbv_eq : BitVec.ofInt ik.bits (if ik.signed then bv.toInt else (bv.toNat : Int)) = bv := by
      cases hsgn : ik.signed
      · simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
      · simp only [↓reduceIte]; exact BitVec.ofInt_toInt
    rcases hu with heq | ⟨tag, isU, heq, hik⟩
    · simp only [heq, CTy.intKind?, CTy.unqual, halBlk, guard_true, valAsInt?, hbv_eq]; exact hwrBytes
    · rw [heq]; cases isU
      · simp only [Bool.false_eq_true, ↓reduceIte] at hik; subst hik
        simp only [CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, halBlk, guard_true, valAsInt?, hbv_eq]; exact hwrBytes
      · simp only [↓reduceIte] at hik; subst hik
        simp only [CTy.intKind?, CTy.unqual, ↓reduceIte, halBlk, guard_true, valAsInt?, hbv_eq]; exact hwrBytes
  have hsAfter : PCMSt m' (BlockInfo b bm ∗ Uninit b o len ∗ R) F := by
    refine hsAfterMid.conseq ?_
    have hnewLen : (pre ++ (enc ++ suf)).length = len := by
      simp only [List.length_append, hpreLen, hEncLen, suf, List.length_drop, hrawLen]; omega
    have h1 : o + pre.length = pos := by omega
    calc BlockInfo b bm ∗ PointsToRaw b pos Frac.full enc ∗
            (PointsToRaw b o Frac.full pre ∗ PointsToRaw b (pos + ik.bytes) Frac.full suf ∗ R)
        ⊢ BlockInfo b bm ∗
            (PointsToRaw b o Frac.full pre ∗ (PointsToRaw b (o + pre.length) Frac.full enc ∗
              PointsToRaw b (o + pre.length + enc.length) Frac.full suf)) ∗ R := by
            rw [h1, hEncLen]; pcm_cancel
      _ ⊢ BlockInfo b bm ∗ PointsToRaw b o Frac.full (pre ++ (enc ++ suf)) ∗ R := by
            apply psep_mono_right; apply psep_mono_left
            exact (psep_mono_right (PointsToRaw_append b (o + pre.length) Frac.full enc suf).mpr).trans
              (PointsToRaw_append b o Frac.full pre (enc ++ suf)).mpr
      _ ⊢ BlockInfo b bm ∗ Uninit b o len ∗ R := by
            apply psep_mono_right; apply psep_mono_left
            exact pexists_intro (pre ++ (enc ++ suf)) (psep_pure_intro_left hnewLen (Entails.refl _))
  refine WP.of_exprPure ?_ (hk m' hsAfter)
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hsk hcast hwrVal]

/-- Pointer addition `p + d` (with signed/unsigned integer `d`) using `BlockInfo b bm`. -/
theorem WP.ptr_add_int {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b base pos : Nat} {d : Int} {bm : BlockMeta} {pty el ity : CTy}
    {ik idxK : IntKind} {bv : BitVec idxK.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hsk : scalarKind? el = some (.int ik))
    (hd : (if idxK.signed then bv.toInt else (bv.toNat : Int)) = d)
    (hpos : (pos : Int) = (base : Int) + d * (ik.bytes : Int))
    (hbase_le : base ≤ bm.size) (hpos_le : pos ≤ bm.size)
    (hlive : ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (pos : Int))) pty.unqual) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int idxK bv) ity)
        (.binRhsF .add (.ptr b (Int64.ofInt (base : Int))) pty :: fs))
        ctx mods) env blks m os k) Φ := by
  obtain ⟨blk, hblk, hbm⟩ := hlive
  have hblkSz : blk.size = bm.size := by rw [← hbm]; rfl
  have hlim := blk.sizeLt
  have hszEl : sizeofTy prog.tags el = ik.bytes := sizeofTy_scalar prog.tags hsk
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (ik.bytes : Int) := by
    rw [hszEl]; have := intKind_bytes_pos ik; omega
  have hbase_toInt : (Int64.ofInt (base : Int)).toInt = (base : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlim)
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (base : Int))) el d =
      some (.ptr b (Int64.ofInt (pos : Int))) :=
    evalPtrAdd_ok hblk (by rw [hmaxSz]; exact hpos) (by omega) (by omega)
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure applyBinary
  have hpIs : pty.isPtr = true := by unfold CTy.isPtr; rw [hpty]
  have hval : valAsInt? (.int idxK bv) = some (idxK, d) := by simp [valAsInt?, hd]
  simp [hpIs, hpty, hval, hadd]

/-- Pointer subtraction `p - d` (integer `d`) using a live block. -/
theorem WP.ptr_sub_int {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b base pos : Nat} {d : Int} {bm : BlockMeta} {pty el ity : CTy}
    {ik idxK : IntKind} {bv : BitVec idxK.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hity : ity.isPtr = false)
    (hsk : scalarKind? el = some (.int ik))
    (hd : (if idxK.signed then bv.toInt else (bv.toNat : Int)) = d)
    (hpos : (pos : Int) = (base : Int) + (-d) * (ik.bytes : Int))
    (hbase_le : base ≤ bm.size) (hpos_le : pos ≤ bm.size)
    (hlive : ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (pos : Int))) pty.unqual) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int idxK bv) ity)
        (.binRhsF .sub (.ptr b (Int64.ofInt (base : Int))) pty :: fs))
        ctx mods) env blks m os k) Φ := by
  obtain ⟨blk, hblk, hbm⟩ := hlive
  have hblkSz : blk.size = bm.size := by rw [← hbm]; rfl
  have hszEl : sizeofTy prog.tags el = ik.bytes := sizeofTy_scalar prog.tags hsk
  have hmaxSz : (max 1 (sizeofTy prog.tags el) : Int) = (ik.bytes : Int) := by
    rw [hszEl]; have := intKind_bytes_pos ik; omega
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (base : Int))) el (-d) =
      some (.ptr b (Int64.ofInt (pos : Int))) :=
    evalPtrAdd_ok hblk (by rw [hmaxSz]; exact hpos) (by omega) (by omega)
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure applyBinary
  have hpIs : pty.isPtr = true := by unfold CTy.isPtr; rw [hpty]
  have hval : valAsInt? (.int idxK bv) = some (idxK, d) := by simp [valAsInt?, hd]
  simp [hpIs, hity, hpty, hval, hadd]

/-! ## 5b. 2D Global `const char[N][M]` String-Table `WP` Rules -/

/-- `sizeof((tbl))` for a 2D global `const char tbl[N][M]` in `env`. -/
theorem WP.sizeOfExpr_2d_array {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n N M : Nat} {tbl : String} {bid : BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlookup : env.lookup tbl = some (bid, .array (.array (.const_ (.int .i8)) (some M)) (some N)))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 (N * M))) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.sizeOfExpr (.paren (.var tbl))) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  simp [stepExprPure, exprType?, hlookup, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]

/-- `sizeof((tbl[0]))` for a 2D global `const char tbl[N][M]` in `env`. -/
theorem WP.sizeOfExpr_2d_row {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n N M : Nat} {tbl : String} {bid : BlockId} {idxE : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlookup : env.lookup tbl = some (bid, .array (.array (.const_ (.int .i8)) (some M)) (some N)))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 M)) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.sizeOfExpr (.paren (.index (.var tbl) idxE))) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  simp [stepExprPure, exprType?, hlookup, CTy.decay, CTy.unqual, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]

/-- `tbl[idx]` indexing into a 2D global `const char tbl[N][M]` returning `.ptr bid (idx * M)`. -/
theorem WP.index_2d_str_array {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n N M idx : Nat} {bid : BlockId} {blk : Block} {ity : CTy} {idxK : IntKind} {bv : BitVec idxK.bits}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hblk : m.blocks bid = some blk)
    (hsz : blk.size = N * M)
    (hidx : (if idxK.signed then bv.toInt else (bv.toNat : Int)) = (idx : Int))
    (hlt : idx < N) (hM : 0 < M)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr bid (Int64.ofInt ((idx * M : Nat) : Int))) (.ptr (.const_ (.int .i8)))) fs)
        ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int idxK bv) ity)
        (.indexIdxF .rval (.ptr bid 0) (.ptr (.array (.const_ (.int .i8)) (some M))) :: fs))
        ctx mods) env blks m os k) Φ := by
  have hle : idx * M ≤ blk.size := by
    have : (idx + 1) * M ≤ N * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hszEl : sizeofTy prog.tags (.array (.const_ (.int .i8)) (some M)) = M := by
    simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  have hmaxSz : (max 1 (sizeofTy prog.tags (.array (.const_ (.int .i8)) (some M))) : Int) = (M : Int) := by
    rw [hszEl]; omega
  have hadd : evalPtrAdd cfg prog.tags m (.ptr bid 0) (.array (.const_ (.int .i8)) (some M)) (idx : Int) =
      some (.ptr bid (Int64.ofInt ((idx * M : Nat) : Int))) := by
    have h0eq : (0 : Int64) = Int64.ofInt ((0 : Nat) : Int) := rfl
    rw [h0eq]
    exact evalPtrAdd_ok hblk (by rw [hmaxSz]; simp) (Nat.zero_le _) hle
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  have hval : valAsInt? (.int idxK bv) = some (idxK, (idx : Int)) := by simp [valAsInt?, hidx]
  simp [CTy.unqual, hval, hadd, readPlace, CTy.decay]

/-! ## 5c. `CString` → `CStrVal` PCM Builders (Supporting Aliasing via Quarter Fractions) -/

theorem cString_to_liveBounded {m : Mem} {p : Val} {q : Frac} {num den : Nat}
    (hq : q.num * den ≤ num * q.den) (hcs : C99.Spec.CString m p) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (bs : List UInt8) (hh : Heaplet),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
      o + bs.length + 1 ≤ blk.size ∧ o + bs.length + 1 < ptrDiffLimit ∧
      (∀ c ∈ bs, c ≠ 0) ∧
      CStrVal p q bs hh ∧ LiveBounded m hh num den := by
  obtain ⟨b, off, len, rfl, hlen⟩ := hcs
  obtain ⟨bs, hbsLen, hnz, hrd⟩ := C99.Proof.strlenAt_bytes hlen
  unfold Mem.readBytes at hrd
  cases hblk : m.blocks b with
  | none => simp [hblk] at hrd
  | some blk =>
    simp only [hblk, bind, Option.bind] at hrd
    cases hin : Mem.inBounds blk off (len + 1) with
    | false => simp [hin, guard] at hrd
    | true =>
      simp only [hin, guard_true, pure, Pure.pure, Option.some.injEq] at hrd
      have hin' := inBounds_iff.mp hin
      have hlim := blk.sizeLt
      have ho_eq : Int64.ofInt (off.toInt.toNat : Int) = off := by
        have hcast : ((off.toInt.toNat : Nat) : Int) = off.toInt := Int.toNat_of_nonneg hin'.1
        rw [hcast]
        cases off with | ofUInt64 u => cases u with | ofBitVec bv =>
          change Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofInt 64 bv.toInt)) = _
          rw [BitVec.ofInt_toInt]
      let o := off.toInt.toNat
      have hbytes : ∀ i (hi : i < (bs.map MemByte.byte ++ [MemByte.byte 0]).length),
          blk.bytes (o + i) = (bs.map MemByte.byte ++ [MemByte.byte 0])[i]'hi := by
        intro i hi
        have hi' : i < len + 1 := by simp at hi; omega
        have hrd' : (List.range (len + 1)).map (fun i => blk.bytes (o + i)) = bs.map MemByte.byte ++ [MemByte.byte 0] := by
          simpa [o] using hrd
        have hget := congrArg (fun l => l[i]?) hrd'
        simp only [List.getElem?_map, List.getElem?_range hi', Option.map_some, List.getElem?_eq_getElem hi,
          Option.some.injEq] at hget
        exact hget
      have hc : Heaplet.Compat (Heaplet.metaOnly b (BlockMeta.ofBlock blk))
          (Heaplet.bytesSlice b o q (bs.map MemByte.byte ++ [MemByte.byte 0])) :=
        ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
      let hh := Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk))
        (Heaplet.bytesSlice b o q (bs.map MemByte.byte ++ [MemByte.byte 0]))
      have hlb := bytesSlice_liveBounded (q := q) (bs := bs.map MemByte.byte ++ [MemByte.byte 0]) hblk
        (by simp; omega) hbytes hq
      have hbd1 : o + bs.length + 1 ≤ blk.size := by omega
      have hlm1 : o + bs.length + 1 < ptrDiffLimit := Nat.lt_of_le_of_lt hbd1 hlim
      have hP : CStrVal (.ptr b off) q bs hh := by
        unfold CStrVal CStrAt
        refine ⟨b, o, Heaplet.empty, hh, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm,
          ⟨by rw [ho_eq], rfl⟩, Heaplet.empty, hh, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm,
          ⟨⟨hnz, hlm1⟩, rfl⟩, BlockMeta.ofBlock blk, Heaplet.empty, hh, Heaplet.compat_empty_left _,
          (Heaplet.op_empty_left _).symm, ⟨hbd1, rfl⟩, _, _, hc, rfl, rfl, rfl⟩
      exact ⟨b, o, blk, bs, hh, by rw [ho_eq], hblk, hbd1, hlm1, hnz, hP, hlb⟩

theorem cString_to_PCM {m : Mem} {p : Val} (hcs : C99.Spec.CString m p) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (bs : List UInt8),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
      o + bs.length + 1 ≤ blk.size ∧ o + bs.length + 1 < ptrDiffLimit ∧
      (∀ c ∈ bs, c ≠ 0) ∧
      PCMSt m (CStrVal p Frac.half bs) (frameHalfPCM m (writes [])) := by
  obtain ⟨b, o, blk, bs, hh, hp, hblk, hbd, hlm, hnz, hP, hlb⟩ :=
    cString_to_liveBounded (q := Frac.half) (num := 1) (den := 2) (by decide) hcs
  exact ⟨b, o, blk, bs, hp, hblk, hbd, hlm, hnz, liveBounded_to_PCMSt (by decide) (by decide) hP hlb⟩

theorem twoCStrings_to_PCM {m : Mem} {p1 p2 : Val}
    (h1 : C99.Spec.CString m p1) (h2 : C99.Spec.CString m p2) :
    ∃ (b1 o1 : Nat) (blk1 : Block) (bs1 : List UInt8)
      (b2 o2 : Nat) (blk2 : Block) (bs2 : List UInt8),
      p1 = .ptr b1 (Int64.ofInt (o1 : Int)) ∧ m.blocks b1 = some blk1 ∧
      o1 + bs1.length + 1 ≤ blk1.size ∧ o1 + bs1.length + 1 < ptrDiffLimit ∧ (∀ c ∈ bs1, c ≠ 0) ∧
      p2 = .ptr b2 (Int64.ofInt (o2 : Int)) ∧ m.blocks b2 = some blk2 ∧
      o2 + bs2.length + 1 ≤ blk2.size ∧ o2 + bs2.length + 1 < ptrDiffLimit ∧ (∀ c ∈ bs2, c ≠ 0) ∧
      PCMSt m (CStrVal p1 q4 bs1 ∗ CStrVal p2 q4 bs2) (frameHalfPCM m (writes [])) := by
  obtain ⟨b1, o1, blk1, bs1, hh1, hp1, hblk1, hbd1, hlm1, hnz1, hP1, hlb1⟩ :=
    cString_to_liveBounded (q := q4) (num := 1) (den := 4) (by decide) h1
  obtain ⟨b2, o2, blk2, bs2, hh2, hp2, hblk2, hbd2, hlm2, hnz2, hP2, hlb2⟩ :=
    cString_to_liveBounded (q := q4) (num := 1) (den := 4) (by decide) h2
  obtain ⟨hc12, hlb12⟩ := liveBounded_op (by decide) (by decide) hlb1 hlb2
  have hP12 : (CStrVal p1 q4 bs1 ∗ CStrVal p2 q4 bs2) (Heaplet.op hh1 hh2) :=
    ⟨hh1, hh2, hc12, rfl, hP1, hP2⟩
  exact ⟨b1, o1, blk1, bs1, b2, o2, blk2, bs2, hp1, hblk1, hbd1, hlm1, hnz1,
    hp2, hblk2, hbd2, hlm2, hnz2, liveBounded_to_PCMSt (by decide) (by decide) hP12 hlb12⟩

/-! ## 5d. `PCMFnValid` Specs under `memLibcExt` for `memcpy`, `memcmp`, `strlen`, and Direct `memmove` -/

/-- `memcpy(void *dest, const void *src, size_t n)` for `0 < n` on arbitrary-offset disjoint slices. -/
def libcMemcpySpec : PCMFnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), .int .u64]
  retTy := .ptr .void
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × BlockMeta × Frac × List UInt8 × BitVec 64
  pre := fun g args =>
    let (bd, od, bmd, bs, os, bms, q, raw, n) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os : Int)), .int .u64 n] ∧
      0 < n.toNat ∧ raw.length = n.toNat ∧ bmd.perm = .rw ∧
      od + n.toNat ≤ bmd.size ∧ os + n.toNat ≤ bms.size ∧
      (bd ≠ bs ∨ od + n.toNat ≤ os ∨ os + n.toNat ≤ od)⌝ ∗
    (BlockInfo bd bmd ∗ Uninit bd od n.toNat) ∗
    (BlockInfo bs bms ∗ BytesAt bs os q raw)
  post := fun g _ rv =>
    let (bd, od, bmd, bs, os, bms, q, raw, n) := g
    ⌜rv = .ptr bd (Int64.ofInt (od : Int))⌝ ∗
    (BlockInfo bd bmd ∗ Uninit bd od n.toNat) ∗
    (BlockInfo bs bms ∗ BytesAt bs os q raw)

private theorem readBytes_of_bytesAt {m : Mem} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {raw : List UInt8} {R : PProp} {F : Heaplet}
    (hbd : o + raw.length ≤ bm.size)
    (hlive : ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm)
    (hs : PCMSt m (BlockInfo b bm ∗ BytesAt b o q raw ∗ R) F) :
    m.readBytes b (Int64.ofInt (o : Int)) raw.length = some (raw.map MemByte.byte) := by
  obtain ⟨blk, hblk, hbm⟩ := hlive
  have hsz : blk.size = bm.size := by rw [← hbm]; rfl
  have hlim := blk.sizeLt
  have ho : (Int64.ofInt (o : Int)).toInt = (o : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlim)
  have hin : Mem.inBounds blk (Int64.ofInt (o : Int)) raw.length = true := by
    rw [inBounds_iff, ho, Int.toNat_natCast]; exact ⟨Int.natCast_nonneg _, by omega⟩
  unfold Mem.readBytes
  simp only [hblk, hin, guard_true, ho, Int.toNat_natCast, bind, Option.bind, pure, Pure.pure,
    Option.some.injEq]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  obtain ⟨h, ⟨h1, h2, hc12, rfl, rfl, ⟨h2a, h2b, hc2, rfl, h2aP, _⟩⟩, hcF, hvF⟩ := hs
  subst h2aP
  have hv := (((Heaplet.ValidIn.op_iff hcF).mp hvF).1 |> (Heaplet.ValidIn.op_iff hc12).mp).2 |> (Heaplet.ValidIn.op_iff hc2).mp
  have hget : (Heaplet.bytesSlice b o q (raw.map MemByte.byte)).bytes (b, o + i) = some (q, .byte (raw[i]'(by simp at hi2; exact hi2))) := by
    unfold Heaplet.bytesSlice; dsimp only
    have hc : b = b ∧ o ≤ o + i ∧ o + i < o + (raw.map MemByte.byte).length := by simp at hi2 ⊢; omega
    simp only [hc, and_self, ↓reduceDIte, Nat.add_sub_cancel_left, List.getElem_map]
  obtain ⟨blk', hblk', _, hbv⟩ := hv.1.1 b (o + i) q _ hget
  rw [hblk, Option.some.injEq] at hblk'; subst hblk'; exact hbv

private theorem allConcreteBytes_map (bs : List UInt8) :
    Libc.allConcreteBytes (bs.map MemByte.byte) = some bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [Libc.allConcreteBytes, ih]

private theorem extOk_ne_of_or {s a b : String} (h : s = a ∨ s = b) (ha : s ≠ a) (hb : s ≠ b) : False := by
  rcases h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

private theorem extOk_memcpy_elim {bd bs : BlockId} {od os_ : Int64} {n : BitVec 64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "memcpy" [.ptr bd od, .ptr bs os_, .int .u64 n] m os ret m' os') :
    ∃ bytes, m.readBytes bs os_ n.toNat = some bytes ∧ m.writeBytes bd od bytes = some m' ∧
      ret = .ptr bd od ∧ os' = os := by
  generalize hfn : ("memcpy" : String) = fn at h
  generalize hargs : ([Val.ptr bd od, Val.ptr bs os_, Val.int .u64 n] : List Val) = args at h
  cases h with
  | memcpy_ok bd' bs' od' os_' n_nat bytes _ _ _ _ hrd hwr =>
    rcases List.cons.inj hargs with ⟨hp1, hrest1⟩
    rcases List.cons.inj hrest1 with ⟨hp2, hrest2⟩
    injection hp1 with hbd hod; subst hbd hod
    injection hp2 with hbs hos; subst hbs hos
    have hbv : BitVec.ofNat 64 n_nat = n := by
      have h3 := (List.cons.inj hrest2).1
      injection h3 with _ hv; exact hv.symm
    have hn : n_nat = n.toNat := by
      unfold Mem.readBytes at hrd
      cases hblk : m.blocks bs with
      | none => simp [hblk] at hrd
      | some blk =>
        simp only [hblk, bind, Option.bind] at hrd
        cases hin : Mem.inBounds blk os_ n_nat with
        | false => simp [hin, guard] at hrd
        | true =>
          have hin' := inBounds_iff.mp hin
          have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
          have hlt64 : n_nat < 2 ^ 64 := by omega
          have := congrArg BitVec.toNat hbv
          simpa [Nat.mod_eq_of_lt hlt64] using this
    subst hn; exact ⟨bytes, hrd, hwr, rfl, rfl⟩
  | lseek_ok _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | printf_zero _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | printf_ok _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | _ => exact absurd hfn (by decide)

private theorem extOk_memcmp_elim {b1 b2 : BlockId} {o1 o2 : Int64} {n : BitVec 64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "memcmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os ret m' os') :
    ∃ bs1 bs2, ret = .int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt) ∧ m' = m ∧ os' = os := by
  generalize hfn : ("memcmp" : String) = fn at h
  cases h with
  | memcmp_ok _ _ _ _ _ _ _ bs1 bs2 _ _ _ _ _ _ => exact ⟨bs1, bs2, rfl, rfl, rfl⟩
  | _ => exact absurd hfn (by decide)

private theorem extOk_strlen_elim {b : BlockId} {off : Int64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "strlen" [.ptr b off] m os ret m' os') :
    ∃ len, m.strlenAt b off = some len ∧ ret = .int .u64 (BitVec.ofNat 64 len) ∧ m' = m ∧ os' = os := by
  generalize hfn : ("strlen" : String) = fn at h
  generalize hargs : ([Val.ptr b off] : List Val) = args at h
  cases h with
  | strlen_ok _ _ len _ _ hlen =>
    have hp := (List.cons.inj hargs).1
    injection hp with hb hoff; subst hb hoff
    exact ⟨len, hlen, rfl, rfl, rfl⟩
  | lseek_ok _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | printf_zero _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | printf_ok _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | _ => exact absurd hfn (by decide)

private theorem extOk_memmove_elim {bd bs : BlockId} {od os_ : Int64} {n : BitVec 64}
    {m m' : Mem} {os os' : OSState} {ret : Val}
    (h : Libc.ExtOk "memmove" [.ptr bd od, .ptr bs os_, .int .u64 n] m os ret m' os') :
    ∃ bytes, m.writeBytes bd od bytes = some m' ∧ ret = .ptr bd od ∧ os' = os := by
  generalize hfn : ("memmove" : String) = fn at h
  generalize hargs : ([Val.ptr bd od, Val.ptr bs os_, Val.int .u64 n] : List Val) = args at h
  cases h with
  | memmove_ok _ _ _ _ _ bytes _ _ _ _ hwr =>
    rcases List.cons.inj hargs with ⟨hp1, _⟩
    injection hp1 with hbd hod; subst hbd hod
    exact ⟨bytes, hwr, rfl, rfl⟩
  | lseek_ok _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | printf_zero _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | printf_ok _ hfn' => exact (extOk_ne_of_or (hfn ▸ hfn') (by decide) (by decide)).elim
  | _ => exact absurd hfn (by decide)

theorem libcMemcpy_valid {prog : Prog} (hnfn : prog.fns "memcpy" = none) :
    ∀ k, PCMFnValid prog strict memLibcExt k "memcpy" libcMemcpySpec := by
  refine SepLogic.PCM.pcm_fnValid_of_ext hnfn ?_
  intro args g F m os out hpre _ hext
  rcases g with ⟨bd, od, bmd, bs, os_, bms, q, raw, n⟩
  dsimp only [libcMemcpySpec] at hpre ⊢
  obtain ⟨⟨rfl, hpos, hlen, hperm, hbdd, hbds, hdisj⟩, hs⟩ := hpre.elim_pure_left
  have hsD : PCMSt m (BlockInfo bd bmd ∗ Uninit bd od n.toNat ∗ (BlockInfo bs bms ∗ BytesAt bs os_ q raw)) F :=
    hs.conseq (by pcm_cancel)
  have hsS : PCMSt m (BlockInfo bs bms ∗ BytesAt bs os_ q raw ∗ (BlockInfo bd bmd ∗ Uninit bd od n.toNat)) F :=
    hs.conseq (by pcm_cancel)
  obtain ⟨blkd, hblkd, hbmd⟩ := PCMSt.uninit_live hpos hsD
  obtain ⟨blks, hblks, hbms⟩ := PCMSt.bytesAt_live (by omega) hsS
  have hszd : blkd.size = bmd.size := by rw [← hbmd]; rfl
  have hszs : blks.size = bms.size := by rw [← hbms]; rfl
  have hlimd := blkd.sizeLt
  have hlims := blks.sizeLt
  have hod : (Int64.ofInt (od : Int)).toInt = (od : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlimd)
  have hos : (Int64.ofInt (os_ : Int)).toInt = (os_ : Int) :=
    int64_ofNat_toInt (Nat.lt_of_le_of_lt (by omega) hlims)
  have hdisjB : Libc.ptrDisjointOrEq bd (Int64.ofInt (od : Int)) bs (Int64.ofInt (os_ : Int)) n.toNat = true := by
    simp only [Libc.ptrDisjointOrEq, hod, hos, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
    rcases hdisj with hne | hle | hge
    · exact Or.inl (Or.inl hne)
    · exact Or.inl (Or.inr (by omega))
    · exact Or.inr (by omega)
  have hrd : m.readBytes bs (Int64.ofInt (os_ : Int)) n.toNat = some (raw.map MemByte.byte) := by
    simpa [hlen] using readBytes_of_bytesAt (by omega) ⟨blks, hblks, hbms⟩ hsS
  obtain ⟨m', hwr, hsAfter⟩ := PCMSt.writeBytes_uninit (bs' := raw.map MemByte.byte) hsD hperm (by simp [hlen]) (by simp [hlen]; exact hpos)
  have hnEq : BitVec.ofNat 64 n.toNat = n := by apply BitVec.eq_of_toNat_eq; simp
  have hok : Libc.ExtOk "memcpy"
      [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 n]
      m os (.ptr bd (Int64.ofInt (od : Int))) m' os := by
    rw [← hnEq]
    exact Libc.ExtOk.memcpy_ok bd bs (Int64.ofInt (od : Int)) (Int64.ofInt (os_ : Int))
      n.toNat (raw.map MemByte.byte) m m' os hdisjB hrd hwr
  unfold memLibcExt at hext
  simp only [show isMemLibc "memcpy" = true by decide, ↓reduceIte] at hext
  cases out with
  | ub => exact False.elim (hext ⟨_, m', os, hok⟩)
  | ok rv mOut osOut =>
    dsimp only [Libc.ExtStep] at hext
    obtain ⟨bytes', hrd', hwr', rfl, rfl⟩ := extOk_memcpy_elim hext
    rw [hrd, Option.some.injEq] at hrd'; subst hrd'
    rw [hwr, Option.some.injEq] at hwr'; subst hwr'
    refine ⟨.ptr bd (Int64.ofInt (od : Int)), m', osOut, rfl, ?_, trivial⟩
    refine hsAfter.conseq ?_
    refine psep_pure_intro_left rfl ?_
    have hnewLen : (raw.map MemByte.byte).length = n.toNat := by simp [hlen]
    calc BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full (raw.map MemByte.byte) ∗
          (BlockInfo bs bms ∗ BytesAt bs os_ q raw)
        ⊢ (BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full (raw.map MemByte.byte)) ∗
          (BlockInfo bs bms ∗ BytesAt bs os_ q raw) := by pcm_cancel
      _ ⊢ (BlockInfo bd bmd ∗ Uninit bd od n.toNat) ∗
          (BlockInfo bs bms ∗ BytesAt bs os_ q raw) := by
        apply psep_mono_left; apply psep_mono_right
        exact pexists_intro (raw.map MemByte.byte) (psep_pure_intro_left hnewLen (Entails.refl _))

/-- `memcmp(const void *s1, const void *s2, size_t n)` for `0 < n` on arbitrary-offset readable slices. -/
def libcMemcmpSpec : PCMFnSpec where
  paramTys := [.ptr (.const_ .void), .ptr (.const_ .void), .int .u64]
  retTy := .int .i32
  ghost := BlockId × Nat × BlockMeta × Frac × List UInt8 ×
           BlockId × Nat × BlockMeta × Frac × List UInt8 × BitVec 64
  pre := fun g args =>
    let (b1, o1, bm1, q1, bs1, b2, o2, bm2, q2, bs2, n) := g
    ⌜args = [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int)), .int .u64 n] ∧
      0 < n.toNat ∧ bs1.length = n.toNat ∧ bs2.length = n.toNat ∧
      o1 + n.toNat ≤ bm1.size ∧ o2 + n.toNat ≤ bm2.size⌝ ∗
    (BlockInfo b1 bm1 ∗ BytesAt b1 o1 q1 bs1) ∗
    (BlockInfo b2 bm2 ∗ BytesAt b2 o2 q2 bs2)
  post := fun g _ rv =>
    let (b1, o1, bm1, q1, bs1, b2, o2, bm2, q2, bs2, _) := g
    ⌜∃ bv : BitVec 32, rv = .int .i32 bv⌝ ∗
    (BlockInfo b1 bm1 ∗ BytesAt b1 o1 q1 bs1) ∗
    (BlockInfo b2 bm2 ∗ BytesAt b2 o2 q2 bs2)

theorem libcMemcmp_valid {prog : Prog} (hnfn : prog.fns "memcmp" = none) :
    ∀ n, PCMFnValid prog strict memLibcExt n "memcmp" libcMemcmpSpec := by
  refine SepLogic.PCM.pcm_fnValid_of_ext hnfn ?_
  intro args g F m os out hpre _ hext
  rcases g with ⟨b1, o1, bm1, q1, bs1, b2, o2, bm2, q2, bs2, n⟩
  dsimp only [libcMemcmpSpec] at hpre ⊢
  obtain ⟨⟨rfl, hpos, hlen1, hlen2, hbd1, hbd2⟩, hs⟩ := hpre.elim_pure_left
  have hs1 : PCMSt m (BlockInfo b1 bm1 ∗ BytesAt b1 o1 q1 bs1 ∗ (BlockInfo b2 bm2 ∗ BytesAt b2 o2 q2 bs2)) F :=
    hs.conseq (by pcm_cancel)
  have hs2 : PCMSt m (BlockInfo b2 bm2 ∗ BytesAt b2 o2 q2 bs2 ∗ (BlockInfo b1 bm1 ∗ BytesAt b1 o1 q1 bs1)) F :=
    hs.conseq (by pcm_cancel)
  obtain ⟨blk1, hblk1, hbm1⟩ := PCMSt.bytesAt_live (by omega) hs1
  obtain ⟨blk2, hblk2, hbm2⟩ := PCMSt.bytesAt_live (by omega) hs2
  have hr1 : m.readBytes b1 (Int64.ofInt (o1 : Int)) n.toNat = some (bs1.map MemByte.byte) := by
    simpa [hlen1] using readBytes_of_bytesAt (by omega) ⟨blk1, hblk1, hbm1⟩ hs1
  have hr2 : m.readBytes b2 (Int64.ofInt (o2 : Int)) n.toNat = some (bs2.map MemByte.byte) := by
    simpa [hlen2] using readBytes_of_bytesAt (by omega) ⟨blk2, hblk2, hbm2⟩ hs2
  have hnEq : BitVec.ofNat 64 n.toNat = n := by apply BitVec.eq_of_toNat_eq; simp
  have hok : Libc.ExtOk "memcmp"
      [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int)), .int .u64 n]
      m os (.int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt)) m os := by
    rw [← hnEq]
    exact Libc.ExtOk.memcmp_ok b1 b2 (Int64.ofInt (o1 : Int)) (Int64.ofInt (o2 : Int))
      n.toNat (bs1.map MemByte.byte) (bs2.map MemByte.byte) bs1 bs2 m os
      hr1 (allConcreteBytes_map bs1) hr2 (allConcreteBytes_map bs2)
  unfold memLibcExt at hext
  simp only [show isMemLibc "memcmp" = true by decide, ↓reduceIte] at hext
  cases out with
  | ub => exact False.elim (hext ⟨_, m, os, hok⟩)
  | ok rv mOut osOut =>
    dsimp only [Libc.ExtStep] at hext
    obtain ⟨bs1', bs2', rfl, rfl, rfl⟩ := extOk_memcmp_elim hext
    refine ⟨.int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1' bs2').toInt), mOut, osOut, rfl, ?_, trivial⟩
    exact hs.conseq (psep_pure_intro_left ⟨_, rfl⟩ (Entails.refl _))

/-- Direct `WP` rule for calling `memcmp(p1, p2, 0)` when both blocks are live and offsets are in `[0, size]`. -/
theorem WP.call_memcmp_zero {prog : Prog} {n : Nat} {b1 b2 : BlockId} {o1 o2 : Nat}
    {blk1 blk2 : Block} {fnTy : CTy} {argVals : List (Val × CTy)}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog strict s = some (.callFn "memcmp" fnTy argVals fs ctx env blks m os k))
    (hnfn : prog.fns "memcmp" = none)
    (hsig : fnTy.unqual = .fnPtr (.int .i32) [.ptr (.const_ .void), .ptr (.const_ .void), .int .u64] false)
    (hco : coerceCallArgs m [.ptr (.const_ .void), .ptr (.const_ .void), .int .u64] false argVals =
      some [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int)), .int .u64 0])
    (hblk1 : m.blocks b1 = some blk1) (ho1 : o1 ≤ blk1.size)
    (hblk2 : m.blocks b2 = some blk2) (ho2 : o2 ≤ blk2.size)
    (hk : ∀ bv : BitVec 32,
      WP prog strict memLibcExt n (.running (.expr (.ret (.rval (.int .i32 bv) (.int .i32)) fs) ctx []) env blks m os k) Φ) :
    WP prog strict memLibcExt n s Φ := by
  have hnub : ¬ s.isUB := by cases s with | ub => cases hd | returned _ _ _ => cases hd | running _ _ _ _ _ _ => exact Bool.false_ne_true
  have hnret : ∀ v m' os', s ≠ .returned v m' os' := by intro _ _ _ h; subst h; cases hd
  have hlim1 := blk1.sizeLt
  have hlim2 := blk2.sizeLt
  have hr1 : m.readBytes b1 (Int64.ofInt (o1 : Int)) 0 = some [] := by
    unfold Mem.readBytes
    have hin : Mem.inBounds blk1 (Int64.ofInt (o1 : Int)) 0 = true := by
      rw [inBounds_iff, int64_ofNat_toInt (Nat.lt_of_le_of_lt ho1 hlim1), Int.toNat_natCast]; exact ⟨Int.natCast_nonneg _, by omega⟩
    simp [hblk1, hin]
  have hr2 : m.readBytes b2 (Int64.ofInt (o2 : Int)) 0 = some [] := by
    unfold Mem.readBytes
    have hin : Mem.inBounds blk2 (Int64.ofInt (o2 : Int)) 0 = true := by
      rw [inBounds_iff, int64_ofNat_toInt (Nat.lt_of_le_of_lt ho2 hlim2), Int.toNat_natCast]; exact ⟨Int.natCast_nonneg _, by omega⟩
    simp [hblk2, hin]
  have hok : Libc.ExtOk "memcmp"
      [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int)), .int .u64 0]
      m os (.int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes [] []).toInt)) m os :=
    Libc.ExtOk.memcmp_ok b1 b2 (Int64.ofInt (o1 : Int)) (Int64.ofInt (o2 : Int)) 0 [] [] [] [] m os
      hr1 rfl hr2 rfl
  refine WP.of_step hnub (fun v m' os' h => False.elim (hnret v m' os' h)) ?_
  intro s' hstep
  cases hstep with
  | @call_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ out _ hd' _ hsig' hco' hout =>
    rw [hd] at hd'; cases hd'; rw [hsig] at hsig'; cases hsig'; rw [hco] at hco'; cases hco'
    unfold memLibcExt at hout
    simp only [show isMemLibc "memcmp" = true by decide, ↓reduceIte] at hout
    cases out with
    | ub => exact False.elim (hout ⟨_, m, os, hok⟩)
    | ok rv mOut osOut =>
      dsimp only [Libc.ExtStep] at hout
      obtain ⟨bs1', bs2', rfl, rfl, rfl⟩ := extOk_memcmp_elim hout
      exact hk (BitVec.ofInt 32 (Libc.memcmpBytes bs1' bs2').toInt)
  | call_ext_ub hd' _ hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad ⟨.int .i32, [.ptr (.const_ .void), .ptr (.const_ .void), .int .u64], false, _, hsig, hco⟩)
  | call_internal hd' hfn | call_internal_ub hd' hfn =>
    rw [hd] at hd'; cases hd'; rw [hnfn] at hfn; cases hfn
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

/-- `strlen(const char *s)` on `CStrVal p q bs`, returning exact `BitVec.ofNat 64 bs.length`. -/
def libcStrlenSpec : PCMFnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .u64
  ghost := Val × Frac × List UInt8
  pre := fun g args => ⌜args = [g.1]⌝ ∗ CStrVal g.1 g.2.1 g.2.2
  post := fun g _ rv => ⌜rv = .int .u64 (BitVec.ofNat 64 g.2.2.length)⌝ ∗ CStrVal g.1 g.2.1 g.2.2

theorem libcStrlen_valid {prog : Prog} (hnfn : prog.fns "strlen" = none) :
    ∀ k, PCMFnValid prog strict memLibcExt k "strlen" libcStrlenSpec := by
  refine SepLogic.PCM.pcm_fnValid_of_ext hnfn ?_
  intro args g F m os out hpre _ hext
  rcases g with ⟨p, q, bs⟩
  dsimp only [libcStrlenSpec] at hpre ⊢
  obtain ⟨rfl, hs⟩ := hpre.elim_pure_left
  have hs' : PCMSt m (CStrVal p q bs ∗ pemp) F := hs.conseq (psep_emp_right _).mpr
  obtain ⟨b, o, bm, hp, hnz, hlim, hbd, _⟩ := PCMSt.elim_cstrVal hs'
  have hstrlen : m.strlenAt b (Int64.ofInt (o : Int)) = some bs.length := by
    obtain ⟨b', off', _, hp', hlen', _⟩ := CStrSlice_strlenAt (p := p) (q := q) (bs := bs) (R := pemp) (F := F) (by
      have hs0 : PCMSt m (CStrVal p q bs) F := hs
      obtain ⟨b0, hs1⟩ := hs0.elim_exists
      obtain ⟨o0, hs2⟩ := hs1.elim_exists
      obtain ⟨hp0, hs3⟩ := hs2.elim_pure_left
      obtain ⟨⟨hnz0, hlim0⟩, hs4⟩ := hs3.elim_pure_left
      obtain ⟨bm0, hs5⟩ := hs4.elim_exists
      obtain ⟨_, hs6⟩ := hs5.elim_pure_left
      have hraw : PCMSt m (PointsToRaw b0 o0 q (bs.map MemByte.byte ++ [.byte 0])) F := hs6.drop_left
      have h0 : 0 ≤ (Int64.ofInt (o0 : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
      have htoNat : (Int64.ofInt (o0 : Int)).toInt.toNat = o0 := by
        rw [int64_ofNat_toInt (by omega)]; exact Int.toNat_natCast o0
      refine hraw.conseq ?_
      intro h hr
      exact ⟨h, Heaplet.empty, Heaplet.compat_empty_right _, (Heaplet.op_empty_right _).symm,
        ⟨b0, Int64.ofInt (o0 : Int), none, hp0, rfl, h0, hnz0, by rwa [htoNat]⟩, rfl⟩)
    rw [hp] at hp'; cases hp'
    exact hlen'
  subst hp
  have hok : Libc.ExtOk "strlen" [.ptr b (Int64.ofInt (o : Int))] m os
      (.int .u64 (BitVec.ofNat 64 bs.length)) m os :=
    Libc.ExtOk.strlen_ok b (Int64.ofInt (o : Int)) bs.length m os hstrlen
  unfold memLibcExt at hext
  simp only [show isMemLibc "strlen" = true by decide, ↓reduceIte] at hext
  cases out with
  | ub => exact False.elim (hext ⟨_, m, os, hok⟩)
  | ok rv mOut osOut =>
    dsimp only [Libc.ExtStep] at hext
    obtain ⟨len', hlen', rfl, rfl, rfl⟩ := extOk_strlen_elim hext
    rw [hstrlen, Option.some.injEq] at hlen'; subst hlen'
    exact ⟨.int .u64 (BitVec.ofNat 64 bs.length), mOut, osOut, rfl,
      hs.conseq (psep_pure_intro_left rfl (Entails.refl _)), trivial⟩

/-- Writing to block `bd` preserves `PCMSt m P (frameHalfPCM m0 (writes [dest]))` whenever `dest = .ptr bd od`
and every block owned by `h` (satisfying `P`) is strictly greater than `bd` (e.g. stack blocks `≥ m0.nextBlock`)! -/
theorem writeBytes_preserves_frameHalf_and_fresh {m0 m m' : Mem} {bd : BlockId} {od : Int64}
    {bytes : List MemByte} {P : PProp}
    (hblkd0 : (m0.blocks bd).isSome = true)
    (hwr : m.writeBytes bd od bytes = some m')
    (hfresh : ∀ h, P h →
      (∀ b o q v, h.bytes (b, o) = some (q, v) → m0.nextBlock ≤ b) ∧
      (∀ b bm, h.blockMeta b = some bm → m0.nextBlock ≤ b) ∧
      (∀ b sz kd, h.dealloc b = some (sz, kd) → m0.nextBlock ≤ b))
    (hs : PCMSt m P (frameHalfPCM m0 (writes [.ptr bd od]))) :
    PCMSt m' P (frameHalfPCM m0 (writes [.ptr bd od])) := by
  have hbdLt : bd < m0.nextBlock := by
    cases h : m0.blocks bd with
    | none => simp [h] at hblkd0
    | some blk => exact lt_nextBlock_of_some h
  have hblocks_ne : ∀ b, b ≠ bd → m'.blocks b = m.blocks b := fun b hne =>
    C99.Proof.writeBytes_blocks_ne hwr hne
  have hnextEq : m'.nextBlock = m.nextBlock := C99.Proof.writeBytes_nextBlock hwr
  obtain ⟨h, hP, hcF, hvF⟩ := hs
  obtain ⟨hFb, hFm, hFd⟩ := hfresh h hP
  have hvSplit := (Heaplet.ValidIn.op_iff hcF).mp hvF
  have hvH' : Heaplet.ValidIn m' h := by
    refine ⟨?_, ?_, ?_⟩
    · intro b o q v e
      have hne : b ≠ bd := Nat.ne_of_gt (Nat.lt_of_lt_of_le hbdLt (hFb b o q v e))
      rw [hblocks_ne b hne]; exact hvSplit.1.1 b o q v e
    · intro b bm e
      have hne : b ≠ bd := Nat.ne_of_gt (Nat.lt_of_lt_of_le hbdLt (hFm b bm e))
      have ⟨hlt, hfn⟩ := hvSplit.1.2.1 b bm e
      exact ⟨hnextEq ▸ hlt, fun blk' hblk' => hfn blk' (by rwa [hblocks_ne b hne] at hblk')⟩
    · intro b sz kd e
      have hne : b ≠ bd := Nat.ne_of_gt (Nat.lt_of_lt_of_le hbdLt (hFd b sz kd e))
      rw [hblocks_ne b hne]; exact hvSplit.1.2.2 b sz kd e
  have hFnone : C99.Logic.frameOutside m0 (writes [.ptr bd od]) bd = none :=
    C99.Logic.frameOutside_of_allowed ⟨.ptr bd od, .head _, rfl⟩
  have hvF' : Heaplet.ValidIn m' (frameHalfPCM m0 (writes [.ptr bd od])) := by
    refine ⟨?_, ?_, ?_⟩
    · intro b o q v e
      have hne : b ≠ bd := by
        intro heq; subst heq; simp [frameHalfPCM, hFnone] at e
      rw [hblocks_ne b hne]; exact hvSplit.2.1 b o q v e
    · intro b bm e
      have hne : b ≠ bd := by
        intro heq; subst heq; simp [frameHalfPCM, hFnone] at e
      have ⟨hlt, hfn⟩ := hvSplit.2.2.1 b bm e
      exact ⟨hnextEq ▸ hlt, fun blk' hblk' => hfn blk' (by rwa [hblocks_ne b hne] at hblk')⟩
    · intro b sz kd e
      have hne : b ≠ bd := by
        intro heq; subst heq; simp [frameHalfPCM, hFnone] at e
      rw [hblocks_ne b hne]; exact hvSplit.2.2.2 b sz kd e
  exact ⟨h, hP, hcF, (Heaplet.ValidIn.op_iff hcF).mpr ⟨hvH', hvF'⟩⟩

/-- Direct `WP` rule for calling `memmove(dest, src, len)` (overlapping-safe!) preserving
fresh stack-slot heaplets and `frameHalfPCM m0 (writes [dest])`. -/
theorem WP.call_memmove_direct {prog : Prog} {n : Nat} {bd bs : BlockId} {od os_ : Int64}
    {len : BitVec 64} {blkd blks : Block} {fnTy : CTy} {argVals : List (Val × CTy)}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blksL : List BlockId}
    {m0 m : Mem} {os : OSState} {k : Cont} {P : PProp} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog strict s = some (.callFn "memmove" fnTy argVals fs ctx env blksL m os k))
    (hnfn : prog.fns "memmove" = none)
    (hsig : fnTy.unqual = .fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), .int .u64] false)
    (hco : coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false argVals =
      some [.ptr bd od, .ptr bs os_, .int .u64 len])
    (hblkd0 : (m0.blocks bd).isSome = true)
    (hblkd : m.blocks bd = some blkd) (hperm : blkd.perm = .rw) (hind : Mem.inBounds blkd od len.toNat = true)
    (hblks : m.blocks bs = some blks) (hins : Mem.inBounds blks os_ len.toNat = true)
    (hfresh : ∀ h, P h →
      (∀ b o q v, h.bytes (b, o) = some (q, v) → m0.nextBlock ≤ b) ∧
      (∀ b bm, h.blockMeta b = some bm → m0.nextBlock ≤ b) ∧
      (∀ b sz kd, h.dealloc b = some (sz, kd) → m0.nextBlock ≤ b))
    (hs : PCMSt m P (frameHalfPCM m0 (writes [.ptr bd od])))
    (hk : ∀ m', PCMSt m' P (frameHalfPCM m0 (writes [.ptr bd od])) →
      WP prog strict memLibcExt n (.running (.expr (.ret (.rval (.ptr bd od) (.ptr .void)) fs) ctx []) env blksL m' os k) Φ) :
    WP prog strict memLibcExt n s Φ := by
  have hnub : ¬ s.isUB := by cases s with | ub => cases hd | returned _ _ _ => cases hd | running _ _ _ _ _ _ => exact Bool.false_ne_true
  have hnret : ∀ v m' os', s ≠ .returned v m' os' := by intro _ _ _ h; subst h; cases hd
  let bytes : List MemByte := (List.range len.toNat).map fun i => blks.bytes (os_.toInt.toNat + i)
  have hrd : m.readBytes bs os_ len.toNat = some bytes := by
    unfold Mem.readBytes; simp [hblks, hins, bytes]
  have hwr_some : ∃ m', m.writeBytes bd od bytes = some m' := by
    unfold Mem.writeBytes
    split
    · next hnone => rw [hblkd] at hnone; cases hnone
    · next blk0 hblk0 =>
      rw [hblkd, Option.some.injEq] at hblk0; subst hblk0
      have hc : ((blkd.perm == .rw) && Mem.inBounds blkd od bytes.length) = true := by
        simp [bytes, hperm, hind]
      simp only [hc, ↓reduceIte]
      exact ⟨_, rfl⟩
  obtain ⟨m1, hwr1⟩ := hwr_some
  have hnEq : BitVec.ofNat 64 len.toNat = len := by apply BitVec.eq_of_toNat_eq; simp
  have hok : Libc.ExtOk "memmove" [.ptr bd od, .ptr bs os_, .int .u64 len] m os (.ptr bd od) m1 os := by
    rw [← hnEq]
    exact Libc.ExtOk.memmove_ok bd bs od os_ len.toNat bytes m m1 os hrd hwr1
  refine WP.of_step hnub (fun v m' os' h => False.elim (hnret v m' os' h)) ?_
  intro s' hstep
  cases hstep with
  | @call_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ out _ hd' _ hsig' hco' hout =>
    rw [hd] at hd'; cases hd'; rw [hsig] at hsig'; cases hsig'; rw [hco] at hco'; cases hco'
    unfold memLibcExt at hout
    simp only [show isMemLibc "memmove" = true by decide, ↓reduceIte] at hout
    cases out with
    | ub => exact False.elim (hout ⟨_, m1, os, hok⟩)
    | ok rv mOut osOut =>
      dsimp only [Libc.ExtStep] at hout
      obtain ⟨_, hwr', rfl, rfl⟩ := extOk_memmove_elim hout
      exact hk mOut (writeBytes_preserves_frameHalf_and_fresh hblkd0 hwr' hfresh hs)
  | call_ext_ub hd' _ hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad ⟨.ptr .void, [.ptr .void, .ptr (.const_ .void), .int .u64], false, _, hsig, hco⟩)
  | call_internal hd' hfn | call_internal_ub hd' hfn =>
    rw [hd] at hd'; cases hd'; rw [hnfn] at hfn; cases hfn
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

/-! ## 6. RetCanon, ValHasCTy, CallState, and `StatelessCall` Runners -/

theorem cstrVal_to_CString {m : Mem} {p : Val} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (CStrVal p q bs ∗ R) F) :
    C99.Spec.CString m p := by
  have hs0 : PCMSt m (CStrVal p q bs) F := hs.drop_right
  obtain ⟨b, hs1⟩ := hs0.elim_exists
  obtain ⟨o, hs2⟩ := hs1.elim_exists
  obtain ⟨rfl, hs3⟩ := hs2.elim_pure_left
  obtain ⟨⟨hnz, hlim⟩, hs4⟩ := hs3.elim_pure_left
  obtain ⟨bm, hs5⟩ := hs4.elim_exists
  obtain ⟨_, hs6⟩ := hs5.elim_pure_left
  have hraw : PCMSt m (PointsToRaw b o q (bs.map .byte ++ [.byte 0])) F := hs6.drop_left
  have h0 : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
  have htoNat : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; exact Int.toNat_natCast o
  have hcs : PCMSt m (CStrSlice (.ptr b (Int64.ofInt (o : Int))) q bs ∗ pemp) F := by
    refine hraw.conseq ?_
    intro h hr
    refine ⟨h, Heaplet.empty, Heaplet.compat_empty_right _, (Heaplet.op_empty_right _).symm, ?_, rfl⟩
    exact ⟨b, Int64.ofInt (o : Int), rfl, h0, hnz, by rwa [htoNat]⟩
  exact CStrSlice_to_CString hcs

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

theorem castVal_self_of_retCanon {m : Mem} {ty : CTy} {rv : Val}
    (hscal : ty.isIntLike = true ∨ ty.isPtr = true ∨ (∃ r ps vr, ty.unqual = .fnPtr r ps vr))
    (h : RetCanon ty rv) :
    castVal m ty rv = some rv := by
  have hret : ty.isVoid = true ∨ (scalarKind? ty).isSome = true := by
    right; rw [← scalarKind?_unqual]
    rcases hscal with hint | hptr | ⟨r, ps, vr, hfn⟩
    · unfold CTy.isIntLike at hint
      cases hu : ty.unqual <;> simp [hu] at hint ⊢
      · rfl
      · rename_i isU; cases isU <;> rfl
    · unfold CTy.isPtr at hptr
      cases hu : ty.unqual <;> simp [hu] at hptr ⊢; rfl
    · rw [hfn]; rfl
  have hty : ValHasCTy ty rv := valHasCTy_of_retCanon hret h
  unfold ValHasCTy at hty
  unfold castVal
  rcases hscal with hint | hptr | ⟨r, ps, vr, hfn⟩
  · unfold CTy.isIntLike at hint
    cases hu : ty.unqual with
    | «int» k =>
      rw [hu] at hty; rcases hty with ⟨bv, rfl⟩
      simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        ofIntCast, Option.some.injEq]
      congr 1; cases k.signed
      · simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
      · simp only [↓reduceIte]; exact BitVec.ofInt_toInt
    | enumTy _ isU =>
      rw [hu] at hty; rcases hty with ⟨bv, rfl⟩
      simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        ofIntCast, Option.some.injEq]
      congr 1; cases isU
      · simp [IntKind.signed]
      · simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
    | _ => simp [hu] at hint
  · unfold CTy.isPtr at hptr
    cases hu : ty.unqual with
    | ptr _ =>
      rw [hu] at hty; rcases hty with rfl | ⟨b, o, rfl⟩ <;> simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
    | _ => simp [hu] at hptr
  · rw [hfn] at hty
    rcases hty with rfl | ⟨s, rfl⟩ <;> simp [hfn, CTy.isVoid, CTy.intKind?, CTy.unqual]

theorem coerceArg_of_valHasCTy {m : Mem} {ty : CTy} {v : Val}
    (hscal : ty.isIntLike = true ∨ ty.isPtr = true ∨ (∃ r ps vr, ty.unqual = .fnPtr r ps vr))
    (h : ValHasCTy ty v) :
    castVal m ty v = some v := by
  unfold ValHasCTy at h
  unfold castVal
  rcases hscal with hint | hptr | ⟨r, ps, vr, hfn⟩
  · unfold CTy.isIntLike at hint
    cases hu : ty.unqual with
    | «int» k =>
      rw [hu] at h; rcases h with ⟨bv, rfl⟩
      simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        ofIntCast, Option.some.injEq]
      congr 1; cases k.signed
      · simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
      · simp only [↓reduceIte]; exact BitVec.ofInt_toInt
    | enumTy _ isU =>
      rw [hu] at h; rcases h with ⟨bv, rfl⟩
      simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        ofIntCast, Option.some.injEq]
      congr 1; cases isU
      · simp [IntKind.signed]
      · simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
    | _ => simp [hu] at hint
  · unfold CTy.isPtr at hptr
    cases hu : ty.unqual with
    | ptr _ =>
      rw [hu] at h; rcases h with rfl | ⟨b, o, rfl⟩ <;> simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
    | _ => simp [hu] at hptr
  · rw [hfn] at h
    rcases h with rfl | ⟨s, rfl⟩ <;> simp [hfn, CTy.isVoid, CTy.intKind?, CTy.unqual]

theorem coerceCallArgs_of_typed {m : Mem} {tys : List CTy} {args : List Val}
    (hscal : ∀ t ∈ tys, t.isIntLike = true ∨ t.isPtr = true ∨ (∃ r ps vr, t.unqual = .fnPtr r ps vr))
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
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, bind, Option.bind]
      rw [coerceArg_of_valHasCTy (hscal t (List.Mem.head _)) (hty t a (List.Mem.head _))]
      have hrest := ih (fun t' ht' => hscal t' (List.Mem.tail _ ht'))
        (by simpa using hlen) (fun ty v hv => hty ty v (List.Mem.tail _ hv))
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
    subst hnil
    exact ⟨_, rfl, rfl⟩
  | cons last revInit =>
    have hargs : args = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    refine ⟨_, rfl, ?_⟩
    unfold stepDet; simp only [hargs, List.map_append, List.map_cons, List.map_nil]

theorem framePreserved_mono {m m' : Mem} {S T : BlockSet}
    (hsub : ∀ b, S b → T b) (hfr : FramePreserved m m' S) :
    FramePreserved m m' T :=
  ⟨fun b hb hnt => hfr.1 b hb (fun hs => hnt (hsub b hs)),
   fun b blk ha hp hnt => hfr.2 b blk ha hp (fun hs => hnt (hsub b hs))⟩

/-- Generic `StatelessCall` runner for any loop-free non-void function (empty or single-pointer `modSet`,
allowing arbitrary internal + `memLibcExt` callees!). -/
theorem run_stateless_nonvoid {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {c : FnContract Unit} {fn : FnDef} {args : List Val} {allowed : BlockSet}
    {S : PCMFnSpec} {g : S.ghost} {R : PProp} (ok : String → Bool)
    (hname : c.fnName = fn.name)
    (hretEq : c.retTy = fn.retTy) (hnv : fn.retTy.isVoid = false)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true ∨ (∃ r ps vr, fn.retTy.unqual = .fnPtr r ps vr))
    (hmod : ∀ b, allowed b → c.modSet prog.tags (fun _ => False) () m args b)
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, S.paramTys, false))
    (hSret : S.retTy = fn.retTy) (hSvar : S.variadic = false)
    (hco : coerceCallArgs m S.paramTys false (args.map (·, .void)) = some args)
    (hlf : stmtOk ok fn.body = true)
    (hparams : ∀ p ∈ fn.params, ok p.name = false)
    (hgenv : envOk ok (prog.fnStatics fn.name ++ prog.globalEnv))
    (henum : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog strict Libc.ExtStep sym)
    (hValid : ∀ n, PCMFnValid prog strict memLibcExt n fn.name S)
    (hsInit : PCMSt m (S.pre g args ∗ R) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hPost : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      RetCanon fn.retTy rv ∧
      (FramePreserved m m' allowed → c.post prog.tags (fun _ => False) () m args rv m' ())) :
    ∃ s, callState prog env m os c.fnName args = some s ∧ Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧ c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b ∨
          (false = true ∧ m.blocks b = none ∧ rv = .ptr b 0)) := by
  obtain ⟨s, hcall, hd⟩ := stepDet_callState_eq (prog := prog) (cfg := strict) (env := env)
    (m := m) (os := os) (args := args) hp
  rw [hname]
  refine ⟨s, hcall, ?_⟩
  have hwp_all : ∀ n, WP prog strict memLibcExt n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m allowed) ∧
        ValHasCTy fn.retTy rv ∧
        (FramePreserved m m' allowed → c.post prog.tags (fun _ => False) () m args rv m' ())) := by
    intro n
    have hsig : (CTy.fnPtr fn.retTy S.paramTys false).unqual = .fnPtr S.retTy S.paramTys S.variadic := by
      simp [CTy.unqual, hSret, hSvar]
    refine WP.call g hd (hValid n) hsig (hSvar ▸ hco) hsInit hpreOS ?_
    intro rv m' os' hsPost hpostOS
    obtain ⟨hrc, hcp⟩ := hPost rv m' os' hsPost hpostOS
    have hcv := castVal_self_of_retCanon (m := m') hretScal hrc
    have hretOk : fn.retTy.isVoid = true ∨ (scalarKind? fn.retTy).isSome = true := by
      right; rw [← scalarKind?_unqual]
      rcases hretScal with hint | hptr | ⟨r, ps, vr, hfn⟩
      · unfold CTy.isIntLike at hint; cases hu : fn.retTy.unqual <;> simp [hu] at hint ⊢
        · rfl
        · rename_i isU; cases isU <;> rfl
      · unfold CTy.isPtr at hptr; cases hu : fn.retTy.unqual <;> simp [hu] at hptr ⊢; rfl
      · rw [hfn]; rfl
    have hfs : m'.freeStack [] = m' := freeStack_nil m'
    refine WP.of_det (s' := .returned rv m' os') ?_ (WP.ret ⟨hsPost.pemp_of_any, valHasCTy_of_retCanon hretOk hrc, hcp⟩)
    unfold stepDet; simp [Cont.topRetTy, hnv, hcv, unwindReturn, hfs]
  obtain ⟨hsafe, hpost⟩ := adequacy_frameHalf_call hd hwp_all
  have hterm := terminatesSafely_of_safe_call ok hd hf hlf hparams hgenv henum hcallees hsafe
  refine ⟨hsafe, hterm, ?_⟩
  intro rv m' os' hstar
  obtain ⟨_, ⟨hty, hcp⟩, hfr⟩ := hpost rv m' os' hstar
  exact ⟨hretEq ▸ hty, hcp hfr, framePreserved_mono (fun b hb => Or.inl (hmod b hb)) hfr⟩

/-- Helper discharging `envOk ok (prog.fnStatics fn ++ prog.globalEnv)` from `InitTables.envNames`. -/
theorem envOk_init {prog : Prog} {env : Env} {m0 : Mem} {fn : String} {ok : String → Bool}
    (hstat : prog.fnStatics fn = []) (hgenv : prog.globalEnv = env)
    (htab : InitTables env m0)
    (hnot : (["u_joining_type_long_name", "u_joining_type_name", "u_indic_conjunct_break_name",
      "u_bidi_class_long_name", "u_bidi_class_name", "errno"].all (fun s => !ok s)) = true) :
    envOk ok (prog.fnStatics fn ++ prog.globalEnv) := by
  rw [hstat, List.nil_append, hgenv]
  intro sym hok
  have hnames := htab.envNames
  rw [← hnames] at hnot
  clear hstat hgenv htab hnames
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnot
    have hne : (sym == k) = false := by
      cases h : (sym == k)
      · rfl
      · have heq : sym = k := beq_iff_eq.mp h
        subst heq; rw [hok] at hnot; cases hnot.1
    simp only [List.lookup, hne]
    exact ih hnot.2

/-- Generic `StatelessCall` runner for loop-free `_Bool`-returning functions. -/
theorem run_stateless_bool {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {c : FnContract Unit} {fn : FnDef} {args : List Val} {allowed : BlockSet}
    {S : PCMFnSpec} {g : S.ghost} {R : PProp} (ok : String → Bool)
    (hname : c.fnName = fn.name)
    (hretEq : c.retTy = fn.retTy) (hbool : fn.retTy.unqual = .bool)
    (hmod : ∀ b, allowed b → c.modSet prog.tags (fun _ => False) () m args b)
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, S.paramTys, false))
    (hSret : S.retTy = fn.retTy) (hSvar : S.variadic = false)
    (hco : coerceCallArgs m S.paramTys false (args.map (·, .void)) = some args)
    (hlf : stmtOk ok fn.body = true)
    (hparams : ∀ p ∈ fn.params, ok p.name = false)
    (hgenv : envOk ok (prog.fnStatics fn.name ++ prog.globalEnv))
    (henum : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog strict Libc.ExtStep sym)
    (hValid : ∀ n, PCMFnValid prog strict memLibcExt n fn.name S)
    (hsInit : PCMSt m (S.pre g args ∗ R) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hPost : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      (rv = .int .u8 0 ∨ rv = .int .u8 1) ∧
      (FramePreserved m m' allowed → c.post prog.tags (fun _ => False) () m args rv m' ())) :
    ∃ s, callState prog env m os c.fnName args = some s ∧ Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧ c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b ∨
          (false = true ∧ m.blocks b = none ∧ rv = .ptr b 0)) := by
  obtain ⟨s, hcall, hd⟩ := stepDet_callState_eq (prog := prog) (cfg := strict) (env := env)
    (m := m) (os := os) (args := args) hp
  rw [hname]
  refine ⟨s, hcall, ?_⟩
  have hnv : fn.retTy.isVoid = false := by unfold CTy.isVoid; rw [hbool]
  have hwp_all : ∀ n, WP prog strict memLibcExt n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m allowed) ∧
        ValHasCTy fn.retTy rv ∧
        (FramePreserved m m' allowed → c.post prog.tags (fun _ => False) () m args rv m' ())) := by
    intro n
    have hsig : (CTy.fnPtr fn.retTy S.paramTys false).unqual = .fnPtr S.retTy S.paramTys S.variadic := by
      simp [CTy.unqual, hSret, hSvar]
    refine WP.call g hd (hValid n) hsig (hSvar ▸ hco) hsInit hpreOS ?_
    intro rv m' os' hsPost hpostOS
    obtain ⟨h01, hcp⟩ := hPost rv m' os' hsPost hpostOS
    have hcv : castVal m' fn.retTy rv = some rv := by
      unfold castVal; rw [hbool]
      rcases h01 with rfl | rfl <;> rfl
    have hty : ValHasCTy fn.retTy rv := by unfold ValHasCTy; rw [hbool]; trivial
    have hfs : m'.freeStack [] = m' := freeStack_nil m'
    refine WP.of_det (s' := .returned rv m' os') ?_ (WP.ret ⟨hsPost.pemp_of_any, hty, hcp⟩)
    unfold stepDet; simp [Cont.topRetTy, hnv, hcv, unwindReturn, hfs]
  obtain ⟨hsafe, hpost⟩ := adequacy_frameHalf_call hd hwp_all
  have hterm := terminatesSafely_of_safe_call ok hd hf hlf hparams hgenv henum hcallees hsafe
  refine ⟨hsafe, hterm, ?_⟩
  intro rv m' os' hstar
  obtain ⟨_, ⟨hty, hcp⟩, hfr⟩ := hpost rv m' os' hstar
  exact ⟨hretEq ▸ hty, hcp hfr, framePreserved_mono (fun b hb => Or.inl (hmod b hb)) hfr⟩

end Libunistring.Proof.PCM
