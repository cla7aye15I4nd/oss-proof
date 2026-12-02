import Ngtcp2.Safety
import Ngtcp2.Proof.LoopFreeTerm
import SepLogic.PCM
import SepLogic.PCM.ApiTemplate

/-!
# Reusable `SepLogic.PCM` Infrastructure for `Ngtcp2` (`Ngtcp2.Proof.PCMHelpers`)

Provides:
1. External-call-free handler `noExt` with trivial `ExtOOBPreserved`, `ExtNewBlocksOk`, and
   bidirectional `Safe`/`Star` lifting to `Libc.ExtStep`.
2. Fractional frame adequacy (`frameHalfPCM`, `adequacy_frameHalf_call`) and overlapping-safe
   fractional read-only `PointsTo` composition (`q8 = 1/8` up to 4 arbitrary possibly-aliasing reads).
3. Writable `PointsToAny` / `PointsToRW` builders from `StructWritable`, `StructMutValid`, and
   `OptWritable`.
4. Symbolic `findStructField_exists_of_lookup`, `structPath?` constructors, and `StructValid_substruct`
   (zero `sizeofTy` reduction on large structs such as `ngtcp2_conn`).
5. `CStrVal → C99.Spec.CString`, `RetCanon → ValHasCTy`, and top-level `callState` adequacy wrappers.
-/

namespace Ngtcp2.Proof.PCM

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM SepLogic.PCM.ApiTemplate
open Ngtcp2.Spec Ngtcp2.Proof.LoopFreeTerm

theorem int64_ofNat_toInt {o : Nat} (h : o < ptrDiffLimit) :
    (Int64.ofInt (o : Int)).toInt = (o : Int) := by
  have hlt : (o : Int) < 2 ^ 63 := by rw [ptrDiffLimit_val] at h; omega
  exact C99.Proof.int64_ofInt_toInt (by omega) hlt

private theorem unqual_unqual_eq : ∀ ty : CTy, ty.unqual.unqual = ty.unqual
  | .const_ t => unqual_unqual_eq t
  | .typedef _ t => unqual_unqual_eq t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList
  | .bitField _ _ _ | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

/-! ## 1. External-Call-Free Handler (`noExt`) & Lifting to `Libc.ExtStep` -/

def noExt : ExtHandler := fun _ _ _ _ out => out = .ub

theorem noExt_oob : ExtOOBPreserved noExt := by
  intro _ _ _ _ _ _ _ h; cases h

theorem noExt_newBlocksOk (allowed : BlockSet) : ExtNewBlocksOk noExt allowed := by
  intro _ _ _ _ _ _ _ h; cases h

theorem star_noExt_of_star {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 s' : RunState} (hsafe : Safe prog cfg noExt s0)
    (hstar : Star (Step prog cfg ext) s0 s') :
    Star (Step prog cfg noExt) s0 s' := by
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
    | call_ext hd hnfn hsig hco _ =>
      exact False.elim (hsafe .ub (.tail ih (Step.call_ext (ext := noExt) (out := .ub) hd hnfn hsig hco rfl)) rfl)

theorem safe_of_safe_noExt {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 : RunState} (hsafe : Safe prog cfg noExt s0) :
    Safe prog cfg ext s0 := fun s' hstar => hsafe s' (star_noExt_of_star hsafe hstar)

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
    (hwp : ∀ n, WP prog cfg noExt n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg Libc.ExtStep s0 ∧
    ∀ rv m' os', Star (Step prog cfg Libc.ExtStep) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameHalfPCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  have hm0 : stateMem s0 = some m0 := by
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd; rfl
  obtain ⟨hsafeNo, hpostNo⟩ := WP.adequacy hwp
  refine ⟨safe_of_safe_noExt hsafeNo, fun rv m' os' hstar => ?_⟩
  have hstarNo := star_noExt_of_star hsafeNo hstar
  obtain ⟨hsPCM, hP⟩ := hpostNo rv m' os' hstarNo
  have hoob := star_oob_preserved noExt_oob hstarNo hm0 rfl
  have hnew := C99.Logic.star_new_blocks_ok (noExt_newBlocksOk allowed) hd hstarNo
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

def q8 : Frac := ⟨1, 8, by decide, by decide, by decide⟩

/-- A read-only heaplet valid in `m` with live metadata, no `dealloc`, and every byte fraction `≤ num / den`. -/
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

theorem blockInfo_liveBounded {m : Mem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) :
    ∃ h, BlockInfo b (BlockMeta.ofBlock blk) h ∧ LiveBounded m h 0 8 := by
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

/-! ## 4. `readVal` → `PointsTo` (`q8`) & `StructValid` Extraction -/

private theorem int64_ofInt_toNat_self {off : Int64} (h0 : 0 ≤ off.toInt) :
    Int64.ofInt (off.toInt.toNat : Int) = off := by
  rw [Int.toNat_of_nonneg h0]
  rcases off with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2; exact BitVec.ofInt_toInt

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

theorem encodeTyped?_of_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val}
    (hscal : (ty.isIntLike || ty.isPtr) = true)
    (hrd : Sem.readVal tags m b off ty = some v) :
    ∃ blk bs, m.blocks b = some blk ∧
      m.readBytes b off (sizeofTy tags ty) = some bs ∧
      Mem.isAligned blk off (alignofTy tags ty) = true ∧
      encodeTyped? ty v = some bs := by
  unfold Sem.readVal at hrd
  rcases Bool.or_eq_true _ _ |>.mp hscal with hint | hptr
  · unfold CTy.isIntLike at hint
    cases hu : ty.unqual with
    | «int» k =>
      rw [hu] at hrd
      have hsz : sizeofTy tags ty = k.bytes := by
        rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
      have hal : alignofTy tags ty = k.align := by
        rw [← alignofTy_unqual, hu]; simp [alignofTy, alignofAux]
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
              have henc := encodeInt_decodeInt hdec
              refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
              rw [← encodeTyped?_unqual, hu, encodeTyped?_int, henc]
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
          simp only [k] at ha
          simp only [ha, guard_true] at hrd
          cases hrb : m.readBytes b off k.bytes with
          | none => simp [k] at hrb; simp [hrb] at hrd
          | some bs =>
            simp only [k] at hrb; simp only [hrb] at hrd
            cases hdec : Mem.decodeInt k bs with
            | none => simp [k] at hdec; simp [hdec] at hrd
            | some bv =>
              simp only [k] at hdec; simp only [hdec, pure, Pure.pure, Option.some.injEq] at hrd; subst hrd
              have henc := encodeInt_decodeInt hdec
              refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
              rw [← encodeTyped?_unqual, hu]
              cases isU
              · simp [k, encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]
                exact henc
              · simp [k, encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]
                exact henc
    | _ => simp [hu] at hint
  · unfold CTy.isPtr at hptr
    cases hu : ty.unqual with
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
                have henc := encodePtr_decodePtr_null hdec
                refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
                rw [← encodeTyped?_unqual, hu]
                simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, henc]
              | ptr pb po =>
                simp only [pure, Pure.pure, Option.some.injEq] at hrd; subst hrd
                have henc := encodePtr_decodePtr_ptr hdec
                refine ⟨blk, bs, rfl, by rwa [hsz], by rwa [hal], ?_⟩
                rw [← encodeTyped?_unqual, hu]
                simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?, henc]
              | fnPtr _ => simp at hrd
    | _ => simp [hu] at hptr

theorem pointsTo_liveBounded {tags : TypeEnv} {m : Mem} {b o : Nat} {ty : CTy} {v : Val}
    (hscal : (ty.isIntLike || ty.isPtr) = true)
    (hlim : o < ptrDiffLimit)
    (hrd : Sem.readVal tags m b (Int64.ofInt (o : Int)) ty = some v) :
    ∃ h, PointsTo tags b o q8 ty v h ∧ LiveBounded m h 1 8 := by
  obtain ⟨blk, bs, hb, hrb, hal, henc⟩ := encodeTyped?_of_readVal hscal hrd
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
    let hB := Heaplet.bytesSlice b o q8 bs
    have hc : Heaplet.Compat hM hB :=
      ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
    have hPT : PointsTo tags b o q8 ty v (Heaplet.op hM hB) :=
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

theorem structValid_field_pointsTo {tags : TypeEnv} {m : Mem} {p : Val} {st : String}
    {path : List String} {foff : Nat} {fty : CTy}
    (hv : StructValid tags m p st)
    (hpath : structPath? tags (.structTy st) path = some (foff, fty))
    (hscal : (fty.isIntLike || fty.isPtr) = true) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (v : Val) (h : Heaplet),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
      o + foff < ptrDiffLimit ∧
      Sem.readVal tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v ∧
      PointsTo tags b (o + foff) q8 fty v h ∧ LiveBounded m h 1 8 := by
  obtain ⟨⟨b, off, blk, rfl, hb, hin, _, hsub⟩, hrdAll⟩ := hv
  have h0 : 0 ≤ off.toInt := (inBounds_iff.mp hin).1
  have ⟨hhi, _⟩ := hsub path foff fty hpath
  have hlim : off.toInt.toNat + foff < ptrDiffLimit := by have := blk.sizeLt; omega
  have hsome := hrdAll b off rfl path foff fty hpath hscal
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  have hcast : Int64.ofInt (off.toInt + ↑foff) = Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int) := by
    congr 1; omega
  rw [hcast] at hv
  obtain ⟨h, hPT, hLB⟩ := pointsTo_liveBounded hscal hlim hv
  exact ⟨b, off.toInt.toNat, blk, v, h, by rw [int64_ofInt_toNat_self h0], hb, hlim, hv, hPT, hLB⟩

theorem pointsTo_of_readable_u8 {tags : TypeEnv} {m : Mem} {p : Val}
    (hr : C99.Spec.Readable m p 1) :
    ∃ (b : BlockId) (o : Nat) (v : BitVec 8) (h : Heaplet),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ o < ptrDiffLimit ∧
      PointsTo tags b o q8 (.int .u8) (.int .u8 v) h ∧ LiveBounded m h 1 8 := by
  obtain ⟨b, off, blk, rfl, hb, hin, hbytes⟩ := hr
  have ⟨h0, hhi⟩ := inBounds_iff.mp hin
  have hlim : off.toInt.toNat < ptrDiffLimit := by have := blk.sizeLt; omega
  obtain ⟨byte, hbyte⟩ := hbytes 0 (by decide)
  have hcast := int64_ofInt_toNat_self h0
  have hrd : Sem.readVal tags m b (Int64.ofInt (off.toInt.toNat : Int)) (.int .u8) = some (.int .u8 byte.toBitVec) := by
    rw [hcast]
    unfold Sem.readVal
    simp only [hb, CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits, bind, Option.bind]
    have hal : Mem.isAligned blk off 1 = true := by
      unfold Mem.isAligned; simp [h0, Nat.mod_one]
    have hrb : m.readBytes b off 1 = some [.byte byte] := by
      unfold Mem.readBytes; rw [hb]
      simp only [hin, guard_true, bind, Option.bind, List.range_one, List.map_cons, List.map_nil,
        pure, Pure.pure, Option.some.injEq, List.cons.injEq, and_true]
      exact hbyte
    have hdec : Mem.decodeInt .u8 [.byte byte] = some byte.toBitVec :=
      C99.Proof.decodeInt_u8_byte byte
    simp only [show (8 : Nat) / 8 = 1 from rfl, hal, guard_true, hrb, hdec, pure, Pure.pure]
  obtain ⟨h, hPT, hLB⟩ := pointsTo_liveBounded (by decide) hlim hrd
  exact ⟨b, off.toInt.toNat, byte.toBitVec, h, by rw [hcast], hlim, hPT, hLB⟩

/-! ## 5. Writable Slice & `PointsToAny` / `PointsToRW` Builders -/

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

theorem of_frameHalf_pointsToAny_structWritable {tags : TypeEnv} {owned : BlockSet} {m : Mem}
    {p : Val} {st : String} {path : List String} {foff : Nat} {fty : CTy}
    (hw : StructWritable tags owned m p st)
    (hpath : structPath? tags (.structTy st) path = some (foff, fty)) :
    ∃ (b : BlockId) (o : Nat) (blk : Block),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
      o + foff < ptrDiffLimit ∧
      PCMSt m (PointsToAny tags b (o + foff) fty) (frameHalfPCM m (writes [p])) := by
  obtain ⟨⟨b, off, blk, rfl, hb, hin, _, hsub⟩, ⟨b', off', blk', heq, hb', hrw, _, _⟩, _⟩ := hw
  injection heq with hb_eq hoff_eq; subst hb_eq; subst hoff_eq
  rw [hb, Option.some.injEq] at hb'; subst hb'
  have h0 : 0 ≤ off.toInt := (inBounds_iff.mp hin).1
  have ⟨hhi, hal⟩ := hsub path foff fty hpath
  have hlim : off.toInt.toNat + foff < ptrDiffLimit := by have := blk.sizeLt; omega
  have hcast := int64_ofInt_toNat_self h0
  have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
  have hU := of_frameHalf_uninit hall hb hhi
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

theorem of_frameHalf_pointsToAny_optWritable_u8 {tags : TypeEnv} {m : Mem} {out : Val} {n : Nat}
    (hw : C99.Spec.OptWritable m out n) (hpos : 0 < n) :
    ∃ (b : BlockId) (o : Nat) (blk : Block),
      out = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
      o < ptrDiffLimit ∧ o + 1 ≤ blk.size ∧
      PCMSt m (PointsToAny tags b o (.int .u8)) (frameHalfPCM m (writes [out])) := by
  rcases hw with ⟨_, hn0⟩ | ⟨b, off, blk, rfl, hb, hrw, hin⟩
  · omega
  · have ⟨h0, hhi⟩ := inBounds_iff.mp hin
    have hlim : off.toInt.toNat < ptrDiffLimit := by have := blk.sizeLt; omega
    have hcast := int64_ofInt_toNat_self h0
    have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    have hU := of_frameHalf_uninit hall hb (by omega : off.toInt.toNat + 1 ≤ blk.size)
    have hsz1 : sizeofTy tags (.int .u8) = 1 := by simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
    have hEnt : BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b off.toInt.toNat 1 ⊢
        PointsToAny tags b off.toInt.toNat (.int .u8) := by
      unfold PointsToAny
      rw [hsz1]
      refine pexists_intro (BlockMeta.ofBlock blk) (psep_pure_intro_left ?_ (Entails.refl _))
      exact ⟨hrw, by simp [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits, Nat.mod_one],
        by dsimp [BlockMeta.ofBlock]; omega⟩
    exact ⟨b, off.toInt.toNat, blk, by rw [hcast], hb, hlim, by omega, hU.conseq hEnt⟩

/-- Split full ownership of block `b` into disjoint writable/readable slices for multi-field mutators. -/
theorem of_frameHalf_fullBlock {m : Mem} {allowed : BlockSet} {b : BlockId} {blk : Block}
    (hall : allowed b) (hb : m.blocks b = some blk) :
    PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b 0 Frac.full ((List.range blk.size).map blk.bytes))
      (frameHalfPCM m allowed) := by
  refine add_blockInfo_frameHalf hb ?_
  let bs := (List.range blk.size).map blk.bytes
  have hlen : bs.length = blk.size := by simp [bs]
  let h := Heaplet.bytesSlice b 0 Frac.full bs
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
      obtain ⟨rfl, _, hlt⟩ := hcond
      injection e with hqv; obtain ⟨_, rfl⟩ := Prod.mk.inj hqv
      refine ⟨blk, hb, by omega, ?_⟩
      simp [bs]
    · cases e
  exact ⟨h, rfl, hc, (Heaplet.ValidIn.op_iff hc).mpr ⟨hv, validIn_frameHalfPCM m allowed⟩⟩

private theorem list_three_split {α : Type} (xs : List α) (a b : Nat) :
    xs = (xs.take a ++ (xs.drop a).take b) ++ xs.drop (a + b) := by
  have h1 := List.take_append_drop a xs
  have h2 := List.take_append_drop b (xs.drop a)
  rw [List.drop_drop] at h2; rw [← h2, ← List.append_assoc] at h1; exact h1.symm

theorem raw_extract_slice {b o n : Nat} {bs : List MemByte} (hhi : o + n ≤ bs.length) :
    PointsToRaw b 0 Frac.full bs ⊢
      PointsToRaw b o Frac.full ((bs.drop o).take n) ∗
      (PointsToRaw b 0 Frac.full (bs.take o) ∗ PointsToRaw b (o + n) Frac.full (bs.drop (o + n))) := by
  have hdecomp := list_three_split bs o n
  have ht1 : (bs.take o).length = o := by simp; omega
  have ht2 : ((bs.drop o).take n).length = n := by simp; omega
  have ht12 : (bs.take o ++ (bs.drop o).take n).length = o + n := by simp [ht1, ht2]
  have s1 := (PointsToRaw_append b 0 Frac.full (bs.take o ++ (bs.drop o).take n) (bs.drop (o + n))).mp
  rw [← hdecomp, Nat.zero_add, ht12] at s1
  have s2 := (PointsToRaw_append b 0 Frac.full (bs.take o) ((bs.drop o).take n)).mp
  rw [Nat.zero_add, ht1] at s2
  exact s1.trans ((psep_mono_left s2).trans (by pcm_cancel))

private theorem raw_extract_from {b base o n : Nat} {bs : List MemByte}
    (hord : base ≤ o) (hhi : o + n ≤ bs.length) :
    PointsToRaw b base Frac.full (bs.drop base) ⊢
      PointsToRaw b o Frac.full ((bs.drop o).take n) ∗
      (PointsToRaw b base Frac.full ((bs.drop base).take (o - base)) ∗
       PointsToRaw b (o + n) Frac.full (bs.drop (o + n))) := by
  have hdecomp := list_three_split (bs.drop base) (o - base) n
  have hl1 : ((bs.drop base).take (o - base)).length = o - base := by simp; omega
  have hl2 : (((bs.drop base).drop (o - base)).take n).length = n := by simp; omega
  have hd1 : (bs.drop base).drop (o - base) = bs.drop o := by
    rw [List.drop_drop, show base + (o - base) = o by omega]
  have hd2 : (bs.drop base).drop ((o - base) + n) = bs.drop (o + n) := by
    rw [List.drop_drop, show base + ((o - base) + n) = o + n by omega]
  have s1 := (PointsToRaw_append b base Frac.full
    ((bs.drop base).take (o - base) ++ ((bs.drop base).drop (o - base)).take n)
    ((bs.drop base).drop ((o - base) + n))).mp
  have hlen12 : ((bs.drop base).take (o - base) ++ ((bs.drop base).drop (o - base)).take n).length = (o - base) + n := by
    rw [List.length_append, hl1, hl2]
  rw [← hdecomp, hlen12, show base + ((o - base) + n) = o + n by omega, hd1, hd2] at s1
  have s2 := (PointsToRaw_append b base Frac.full
    ((bs.drop base).take (o - base)) (((bs.drop base).drop (o - base)).take n)).mp
  rw [hl1, show base + (o - base) = o by omega, hd1] at s2
  exact s1.trans ((psep_mono_left s2).trans (by pcm_cancel))

theorem raw_extract_two_slices {b o1 n1 o2 n2 : Nat} {bs : List MemByte}
    (hord : o1 + n1 ≤ o2) (hhi : o2 + n2 ≤ bs.length) :
    PointsToRaw b 0 Frac.full bs ⊢
      PointsToRaw b o1 Frac.full ((bs.drop o1).take n1) ∗
      PointsToRaw b o2 Frac.full ((bs.drop o2).take n2) ∗
      (PointsToRaw b 0 Frac.full (bs.take o1) ∗
       PointsToRaw b (o1 + n1) Frac.full ((bs.drop (o1 + n1)).take (o2 - (o1 + n1))) ∗
       PointsToRaw b (o2 + n2) Frac.full (bs.drop (o2 + n2))) := by
  have h1 := raw_extract_slice (b := b) (o := o1) (n := n1) (bs := bs) (by omega)
  have h2 := raw_extract_from (b := b) (base := o1 + n1) (o := o2) (n := n2) (bs := bs) hord hhi
  exact h1.trans ((psep_mono_right (psep_mono_right h2)).trans (by pcm_cancel))

theorem raw_extract_three_slices {b o1 n1 o2 n2 o3 n3 : Nat} {bs : List MemByte}
    (h12 : o1 + n1 ≤ o2) (h23 : o2 + n2 ≤ o3) (hhi : o3 + n3 ≤ bs.length) :
    PointsToRaw b 0 Frac.full bs ⊢
      PointsToRaw b o1 Frac.full ((bs.drop o1).take n1) ∗
      PointsToRaw b o2 Frac.full ((bs.drop o2).take n2) ∗
      PointsToRaw b o3 Frac.full ((bs.drop o3).take n3) ∗
      (PointsToRaw b 0 Frac.full (bs.take o1) ∗
       PointsToRaw b (o1 + n1) Frac.full ((bs.drop (o1 + n1)).take (o2 - (o1 + n1))) ∗
       PointsToRaw b (o2 + n2) Frac.full ((bs.drop (o2 + n2)).take (o3 - (o2 + n2))) ∗
       PointsToRaw b (o3 + n3) Frac.full (bs.drop (o3 + n3))) := by
  have hA := raw_extract_two_slices (b := b) h12 (by omega : o2 + n2 ≤ bs.length)
  have h3 := raw_extract_from (b := b) (base := o2 + n2) (o := o3) (n := n3) (bs := bs) h23 hhi
  exact hA.trans ((psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right h3)))).trans (by pcm_cancel))

theorem readBytes_slice_eq {m : Mem} {b : BlockId} {blk : Block} {o n : Nat} {bs : List MemByte}
    (hb : m.blocks b = some blk) (hlim : o < ptrDiffLimit)
    (hrb : m.readBytes b (Int64.ofInt (o : Int)) n = some bs) :
    (((List.range blk.size).map blk.bytes).drop o).take n = bs := by
  unfold Mem.readBytes at hrb; rw [hb] at hrb; simp only [bind, Option.bind] at hrb
  cases hin : Mem.inBounds blk (Int64.ofInt (o : Int)) n with
  | false => simp [hin, guard, Alternative.failure] at hrb
  | true =>
    simp only [hin, guard_true, pure, Pure.pure, Option.some.injEq] at hrb
    have ⟨_, hhi⟩ := inBounds_iff.mp hin
    rw [int64_ofNat_toInt hlim, Int.toNat_natCast] at hhi hrb
    rw [← hrb]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2; simp

/-! ## 6. Symbolic Struct-Field Lookup & Sub-Struct Closure -/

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

theorem fieldLayout?_exists_of_anonStruct {env : TypeEnv} {fld : String}
    {flds : List (String × CTy)} {fty : CTy}
    (hlook : flds.lookup fld = some fty) (hnb : fty.bitWidth? = none) :
    ∃ off, fieldLayout? env (.anonStruct flds) fld = some (off, fty) := by
  unfold fieldLayout?; simp only [CTy.unqual]
  exact findStructField_exists_of_lookup env fld fty flds hnb hlook 0

theorem structPath?_singleton {tags : TypeEnv} {ty fty : CTy} {f : String} {off : Nat}
    (hkind : (∃ st, ty.unqual = .structTy st) ∨ (∃ fs, ty.unqual = .anonStruct fs))
    (hfl : fieldLayout? tags ty f = some (off, fty)) :
    structPath? tags ty [f] = some (off, fty) := by
  unfold structPath?
  rcases hkind with ⟨st, hu⟩ | ⟨fs, hu⟩ <;> simp [hu, hfl, structPath?]

theorem structPath?_cons {tags : TypeEnv} {ty t fty : CTy} {f : String} {rest : List String} {o o' : Nat}
    (hkind : (∃ st, ty.unqual = .structTy st) ∨ (∃ fs, ty.unqual = .anonStruct fs))
    (hfl : fieldLayout? tags ty f = some (o, t))
    (hrest : structPath? tags t rest = some (o', fty)) :
    structPath? tags ty (f :: rest) = some (o + o', fty) := by
  unfold structPath?
  rcases hkind with ⟨st, hu⟩ | ⟨fs, hu⟩ <;> simp [hu, hfl, hrest]

theorem structPath?_append {tags : TypeEnv} :
    ∀ {p1 p2 : List String} {ty t1 t2 : CTy} {o1 o2 : Nat},
      structPath? tags ty p1 = some (o1, t1) →
      structPath? tags t1 p2 = some (o2, t2) →
      structPath? tags ty (p1 ++ p2) = some (o1 + o2, t2)
  | [], p2, ty, t1, t2, o1, o2, h1, h2 => by
    simp [structPath?] at h1; rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | f :: rest, p2, ty, t1, t2, o1, o2, h1, h2 => by
    unfold structPath? at h1
    cases hu : ty.unqual <;> simp [hu, bind, Option.bind] at h1
    · cases hfl : fieldLayout? tags ty f with
      | none => simp [hfl] at h1
      | some p =>
        rcases p with ⟨o, t⟩
        simp only [hfl] at h1
        cases hr : structPath? tags t rest with
        | none => simp [hr] at h1
        | some p' =>
          rcases p' with ⟨o', t'⟩
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have hrec := structPath?_append hr h2
          simp only [List.cons_append, structPath?, hu, hfl, hrec, bind, Option.bind, pure, Pure.pure,
            Option.some.injEq, Prod.mk.injEq]
          exact ⟨by omega, trivial⟩
    · cases hfl : fieldLayout? tags ty f with
      | none => simp [hfl] at h1
      | some p =>
        rcases p with ⟨o, t⟩
        simp only [hfl] at h1
        cases hr : structPath? tags t rest with
        | none => simp [hr] at h1
        | some p' =>
          rcases p' with ⟨o', t'⟩
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have hrec := structPath?_append hr h2
          simp only [List.cons_append, structPath?, hu, hfl, hrec, bind, Option.bind, pure, Pure.pure,
            Option.some.injEq, Prod.mk.injEq]
          exact ⟨by omega, trivial⟩

theorem structPath?_unqual_cons {tags : TypeEnv} {ty : CTy} {f : String} {rest : List String} :
    structPath? tags ty (f :: rest) = structPath? tags ty.unqual (f :: rest) := by
  unfold structPath?
  have hu := unqual_unqual_eq ty
  have hfl : fieldLayout? tags ty f = fieldLayout? tags ty.unqual f := by
    unfold fieldLayout?; rw [hu]
  rw [hu, hfl]

/-- Sub-struct closure: projecting a nested struct member from a `StructValid` parent yields a `StructValid` child! -/
theorem StructValid_substruct {tags : TypeEnv} {m : Mem} {p : Val} {st subSt : String}
    {path : List String} {foff : Nat} {subTy : CTy}
    (hv : StructValid tags m p st)
    (hpath : structPath? tags (.structTy st) path = some (foff, subTy))
    (hu : subTy.unqual = .structTy subSt) :
    ∃ (b : BlockId) (o : Nat), p = .ptr b (Int64.ofInt (o : Int)) ∧ o + foff < ptrDiffLimit ∧
      StructValid tags m (.ptr b (Int64.ofInt ((o + foff : Nat) : Int))) subSt := by
  obtain ⟨⟨b, off, blk, rfl, hb, hin, _, hsub⟩, hrdAll⟩ := hv
  have h0 : 0 ≤ off.toInt := (inBounds_iff.mp hin).1
  have hcast := int64_ofInt_toNat_self h0
  have ⟨hhiSub, halSub⟩ := hsub path foff subTy hpath
  have hszEq : sizeofTy tags subTy = sizeofTy tags (.structTy subSt) := by
    rw [← sizeofTy_unqual, hu]
  have halEq : alignofTy tags subTy = alignofTy tags (.structTy subSt) := by
    rw [← alignofTy_unqual, hu]
  have hlim : off.toInt.toNat + foff < ptrDiffLimit := by have := blk.sizeLt; omega
  have hoffEq : Int64.ofInt (off.toInt + ↑foff) = Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int) := by
    congr 1; omega
  have htoInt : (Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int)).toInt = ((off.toInt.toNat + foff : Nat) : Int) :=
    int64_ofNat_toInt hlim
  refine ⟨b, off.toInt.toNat, by rw [hcast], hlim, ?_, ?_⟩
  · refine ⟨b, Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int), blk, rfl, hb, ?_, ?_, ?_⟩
    · apply inBounds_iff.mpr; rw [htoInt, Int.toNat_natCast]; exact ⟨by omega, by omega⟩
    · rw [← hoffEq, ← halEq]; exact halSub
    · intro p2 o2 ty2 hp2
      cases p2 with
      | nil =>
        simp [structPath?] at hp2; obtain ⟨rfl, rfl⟩ := hp2
        rw [htoInt, Int.toNat_natCast, Nat.add_zero, ← hszEq, ← halEq]
        refine ⟨hhiSub, ?_⟩
        have hzero : ((off.toInt.toNat + foff : Nat) : Int) + ((0 : Nat) : Int) =
            off.toInt + (foff : Int) := by omega
        rw [hzero]; exact halSub
      | cons f2 r2 =>
        have hp2' : structPath? tags subTy (f2 :: r2) = some (o2, ty2) := by
          rw [structPath?_unqual_cons, hu]; exact hp2
        have happ := structPath?_append hpath hp2'
        have ⟨hhi2, hal2⟩ := hsub (path ++ (f2 :: r2)) (foff + o2) ty2 happ
        rw [htoInt, Int.toNat_natCast]
        have hadd : off.toInt + ↑(foff + o2) = ↑(off.toInt.toNat + foff) + ↑o2 := by omega
        exact ⟨by omega, by rwa [← hadd]⟩
  · intro b' off' heq p2 o2 ty2 hp2 hscal
    injection heq with hb' hoff'; subst hb'; subst hoff'
    cases p2 with
    | nil =>
      simp [structPath?] at hp2; obtain ⟨rfl, rfl⟩ := hp2
      simp [CTy.isIntLike, CTy.isPtr, CTy.unqual] at hscal
    | cons f2 r2 =>
      have hp2' : structPath? tags subTy (f2 :: r2) = some (o2, ty2) := by
        rw [structPath?_unqual_cons, hu]; exact hp2
      have happ := structPath?_append hpath hp2'
      have hsome := hrdAll b off rfl (path ++ (f2 :: r2)) (foff + o2) ty2 happ hscal
      rw [htoInt]
      have hadd : (↑(off.toInt.toNat + foff) : Int) + ↑o2 = off.toInt + ↑(foff + o2) := by omega
      rwa [hadd]

/-! ## 7. Postcondition & `callState` Bridges -/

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

theorem kept_of_empty {errno : BlockId} {m0 m m' : Mem}
    (kept : GlobalsKept errno m0 m) (hfr : FramePreserved m m' (writes [])) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hgk
  have hpres := kept b blk hb0 hne hgk
  exact (hfr.1 b (by simp [hpres]) (by simp [writes])).trans hpres

theorem kept_of_frame {errno : BlockId} {m0 m m' : Mem} {p : Val}
    (kept : GlobalsKept errno m0 m) (hdisj : DisjointFrom p (LibGlobals errno m0))
    (hfr : FramePreserved m m' (writes [p])) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hgk
  have hnot : ¬ writes [p] b := by
    rintro ⟨q, hq, hpb⟩
    rw [List.mem_singleton] at hq; subst hq
    exact hdisj b hpb ⟨blk, hb0, hne, hgk⟩
  have hpres := kept b blk hb0 hne hgk
  exact (hfr.1 b (by simp [hpres]) hnot).trans hpres

end Ngtcp2.Proof.PCM
