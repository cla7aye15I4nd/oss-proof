import Nghttp2.Proof.OutboundItem

/-!
# Verified Safety & Termination Proofs for `lib/nghttp2_frame.c` (`Nghttp2.Proof.Frame`)

Proves all 13 contracted exported APIs in `lib/nghttp2_frame.c` on the real linked program
(`Nghttp2.Proof.linked`) using `SepLogic.PCM` + `LoopFreeTerm` + `StepGoal`:
1–6. `nghttp2_frame_{priority,rst_stream,ping,window_update,data,extension}_free`
7. `nghttp2_frame_trail_padlen`
8. `nghttp2_frame_priority_len`
9. `nghttp2_frame_headers_payload_nv_offset`
10. `nghttp2_frame_unpack_settings_payload`
11. `nghttp2_frame_unpack_ping_payload`
12. `nghttp2_nv_compare_name` (plus static helper `bytes_compar`)
13. `nghttp2_iv_check` (deterministic `for` loop with 8-case `switch`)
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Frame

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Nghttp2.Spec Nghttp2.Proof Nghttp2.Proof.PCM Nghttp2.Proof.Callbacks
open Nghttp2.Proof.Simple Nghttp2.Proof.LoopFreeTerm Nghttp2.Proof.DataStructs
open Nghttp2.Proof.OutboundItem Nghttp2.Lib.Frame

/-! ## 0. Reusable `StepGoal`, Overlapping RO Slice List, `memcpy`/`memcmp` Rules & Slice Readers -/

/-- Polymorphic deterministic-step interpreter: proves BOTH `WP` (safety + postcondition + frame)
AND `∃ rv m' os', Star ... (.returned rv m' os')` (termination) in a single pass! -/
structure StepGoal (prog : Prog) (cfg : PointerConfig) (Goal : RunState → Prop) : Prop where
  of_det : ∀ {s s'}, stepDet prog cfg s = some (.next s') → Goal s' → Goal s
  of_exprPure : ∀ {es es' ctx mods mods' env blks m m' os k},
    stepExprPure prog cfg env m mods es = some (es', m', mods') →
    Goal (.running (.expr es' ctx mods') env blks m' os k) →
    Goal (.running (.expr es ctx mods) env blks m os k)

theorem stepGoal_wp {prog cfg ext n Φ} : StepGoal prog cfg (fun s => WP prog cfg ext n s Φ) :=
  ⟨fun hd hk => WP.of_det hd hk, fun h hk => WP.of_exprPure h hk⟩

theorem stepGoal_reaches {prog cfg ext} :
    StepGoal prog cfg (fun s => ∃ rv m' os', Star (Step prog cfg ext) s (.returned rv m' os')) :=
  ⟨fun hd ⟨rv, m', os', hst⟩ => ⟨rv, m', os', star_trans (.tail (.refl _) (.det hd)) hst⟩,
   fun h ⟨rv, m', os', hst⟩ =>
     ⟨rv, m', os', star_trans (.tail (.refl _) (.det (stepDet_exprPure h))) hst⟩⟩

/-- `1/16` fraction: up to 8 arbitrary (even overlapping!) RO slices sum to `≤ 1/2`,
always compatible with `frameHalfPCM m allowed` with zero disjointness proof! -/
def frac16 : Frac := Frac.halfOf frac8

/-- Upper bound `q ≤ k / d` expressed without division. -/
def fracLeRatio (q : Frac) (k d : Nat) : Prop := q.num * d ≤ k * q.den

theorem frac16_leRatio : fracLeRatio frac16 1 16 := by
  unfold fracLeRatio; decide

theorem frac_compat_add_leRatio {q1 q2 : Frac} {k1 k2 d : Nat}
    (h1 : fracLeRatio q1 k1 d) (h2 : fracLeRatio q2 k2 d) (hsum : k1 + k2 ≤ d) (hd : 0 < d) :
    Frac.Compat q1 q2 ∧ fracLeRatio (Frac.add q1 q2) (k1 + k2) d := by
  unfold fracLeRatio at h1 h2
  have hcompat : Frac.Compat q1 q2 := by
    unfold Frac.Compat
    have hmul : (q1.num * q2.den + q2.num * q1.den) * d ≤ (q1.den * q2.den) * d := by
      have ha : q1.num * q2.den * d ≤ k1 * q1.den * q2.den := by
        calc q1.num * q2.den * d = (q1.num * d) * q2.den := by ac_rfl
          _ ≤ (k1 * q1.den) * q2.den := Nat.mul_le_mul_right q2.den h1
      have hb : q2.num * q1.den * d ≤ k2 * q1.den * q2.den := by
        calc q2.num * q1.den * d = (q2.num * d) * q1.den := by ac_rfl
          _ ≤ (k2 * q2.den) * q1.den := Nat.mul_le_mul_right q1.den h2
          _ = k2 * q1.den * q2.den := by ac_rfl
      calc (q1.num * q2.den + q2.num * q1.den) * d
          = q1.num * q2.den * d + q2.num * q1.den * d := Nat.add_mul ..
        _ ≤ k1 * q1.den * q2.den + k2 * q1.den * q2.den := Nat.add_le_add ha hb
        _ = (k1 + k2) * (q1.den * q2.den) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        _ ≤ d * (q1.den * q2.den) := Nat.mul_le_mul_right _ hsum
        _ = (q1.den * q2.den) * d := Nat.mul_comm ..
    exact Nat.le_of_mul_le_mul_right hmul hd
  refine ⟨hcompat, ?_⟩
  unfold fracLeRatio
  have hcr := Frac.add_cross hcompat
  have hdenPos : 0 < q1.den * q2.den := Nat.mul_pos q1.denPos q2.denPos
  have hmul : (Frac.add q1 q2).num * d * (q1.den * q2.den) ≤
      (k1 + k2) * (Frac.add q1 q2).den * (q1.den * q2.den) := by
    have h1' : q1.num * q2.den * d ≤ k1 * (q1.den * q2.den) := by
      calc q1.num * q2.den * d = (q1.num * d) * q2.den := by ac_rfl
        _ ≤ (k1 * q1.den) * q2.den := Nat.mul_le_mul_right q2.den h1
        _ = k1 * (q1.den * q2.den) := Nat.mul_assoc ..
    have h2' : q2.num * q1.den * d ≤ k2 * (q1.den * q2.den) := by
      calc q2.num * q1.den * d = (q2.num * d) * q1.den := by ac_rfl
        _ ≤ (k2 * q2.den) * q1.den := Nat.mul_le_mul_right q1.den h2
        _ = k2 * (q1.den * q2.den) := by ac_rfl
    calc (Frac.add q1 q2).num * d * (q1.den * q2.den)
        = ((Frac.add q1 q2).num * (q1.den * q2.den)) * d := by ac_rfl
      _ = ((q1.num * q2.den + q2.num * q1.den) * (Frac.add q1 q2).den) * d := by rw [hcr]
      _ = ((q1.num * q2.den * d) + (q2.num * q1.den * d)) * (Frac.add q1 q2).den := by
          rw [Nat.mul_right_comm, Nat.add_mul]
      _ ≤ (k1 * (q1.den * q2.den) + k2 * (q1.den * q2.den)) * (Frac.add q1 q2).den :=
          Nat.mul_le_mul_right _ (Nat.add_le_add h1' h2')
      _ = (k1 + k2) * (Frac.add q1 q2).den * (q1.den * q2.den) := by
          rw [← Nat.add_mul]; ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul hdenPos

theorem frac_compat_half_of_leRatio {q : Frac} {k : Nat}
    (h : fracLeRatio q k 16) (hk : k ≤ 8) : Frac.Compat q Frac.half := by
  unfold Frac.Compat Frac.half
  unfold fracLeRatio at h
  dsimp only
  have hmul : k * q.den ≤ 8 * q.den := Nat.mul_le_mul_right q.den hk
  omega

/-- An arbitrary (possibly overlapping) read-only slice `(b, blk, off, len)`. -/
abbrev RoSliceEntry := BlockId × Block × Nat × Nat

def roSliceProp (q : Frac) : List RoSliceEntry → PProp
  | [] => pemp
  | (b, blk, o, l) :: rest =>
    (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o q (blkSlice blk o l)) ∗
    roSliceProp q rest

private def roSliceHeap (q : Frac) : List RoSliceEntry → Heaplet
  | [] => Heaplet.empty
  | (b, blk, o, l) :: rest => Heaplet.op (sliceHeaplet b blk o q l) (roSliceHeap q rest)

private theorem roSliceHeap_dealloc_none (q : Frac) (xs : List RoSliceEntry) (b : BlockId) :
    (roSliceHeap q xs).dealloc b = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b1, blk1, o1, l1⟩
    simp [roSliceHeap, sliceHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice, ih]

private theorem roSliceHeap_meta_mem {m : Mem} {q : Frac} {xs : List RoSliceEntry}
    (hblks : ∀ e ∈ xs, m.blocks e.1 = some e.2.1) {x : BlockId} {bm : BlockMeta}
    (he : (roSliceHeap q xs).blockMeta x = some bm) :
    ∃ blk, m.blocks x = some blk ∧ bm = BlockMeta.ofBlock blk := by
  induction xs with
  | nil => cases he
  | cons hd tl ih =>
    rcases hd with ⟨b1, blk1, o1, l1⟩
    simp only [roSliceHeap, Heaplet.op] at he
    cases hm1 : (sliceHeaplet b1 blk1 o1 q l1).blockMeta x with
    | some bm1 =>
      rw [hm1, Option.some.injEq] at he; subst he
      obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq hm1
      exact ⟨blk1, hblks _ (List.Mem.head _), rfl⟩
    | none =>
      rw [hm1] at he
      exact ih (fun e he' => hblks e (List.Mem.tail _ he')) he

private theorem roSliceHeap_bytes_inv {m : Mem} {xs : List RoSliceEntry}
    (hlen : xs.length ≤ 8)
    (hblks : ∀ e ∈ xs, m.blocks e.1 = some e.2.1 ∧ e.2.2.1 + e.2.2.2 ≤ e.2.1.size)
    {p : BlockId × Nat} {q : Frac} {v : MemByte}
    (he : (roSliceHeap frac16 xs).bytes p = some (q, v)) :
    ∃ blk, m.blocks p.1 = some blk ∧ p.2 < blk.size ∧ v = blk.bytes p.2 ∧
      fracLeRatio q xs.length 16 := by
  induction xs generalizing q v with
  | nil => cases he
  | cons hd tl ih =>
    rcases hd with ⟨b1, blk1, o1, l1⟩
    simp only [List.length_cons] at hlen ⊢
    simp only [roSliceHeap, Heaplet.op] at he
    cases c1 : (sliceHeaplet b1 blk1 o1 frac16 l1).bytes p with
    | none =>
      rw [c1] at he
      obtain ⟨blk, hb, hlt, hv, hlr⟩ := ih (by omega) (fun e h => hblks e (List.Mem.tail _ h)) he
      exact ⟨blk, hb, hlt, hv, by
        unfold fracLeRatio at hlr ⊢
        have hmul : tl.length * q.den ≤ (tl.length + 1) * q.den :=
          Nat.mul_le_mul_right q.den (Nat.le_succ _)
        omega⟩
    | some pv1 =>
      obtain ⟨q1, v1⟩ := pv1
      obtain ⟨hpb, hlo, hhi, rfl, rfl⟩ := sliceHeaplet_bytes_eq c1
      have ⟨hb1, hhi1⟩ := hblks _ (List.Mem.head _)
      dsimp only at hb1 hhi1
      cases c2 : (roSliceHeap frac16 tl).bytes p with
      | none =>
        rw [c1, c2, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨blk1, hpb ▸ hb1, by omega, rfl, by
          have h1 := frac16_leRatio; unfold fracLeRatio at h1 ⊢
          have hmul : 1 * frac16.den ≤ (tl.length + 1) * frac16.den :=
            Nat.mul_le_mul_right _ (by omega)
          omega⟩
      | some pv2 =>
        obtain ⟨q2, v2⟩ := pv2
        rw [c1, c2, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨blk2, hb2, hlt2, hv2, hlr2⟩ := ih (by omega) (fun e h => hblks e (List.Mem.tail _ h)) c2
        have hEq : blk1 = blk2 := by
          have h := (hpb ▸ hb1).symm.trans hb2; injection h
        subst hEq
        have h16pos : (0 : Nat) < 16 := by decide
        have hadd := (frac_compat_add_leRatio frac16_leRatio hlr2 (by omega) h16pos).2
        rw [Nat.add_comm] at hadd
        exact ⟨blk1, hpb ▸ hb1, by omega, rfl, hadd⟩

/-- Combine up to 8 arbitrary (possibly overlapping!) RO slices at `frac16 = 1/16`
under `frameHalfPCM m allowed` with ZERO disjointness proof! -/
theorem of_frameHalf_ro_list {m : Mem} {allowed : BlockSet} (xs : List RoSliceEntry)
    (hlen : xs.length ≤ 8)
    (hblks : ∀ e ∈ xs, m.blocks e.1 = some e.2.1 ∧ e.2.2.1 + e.2.2.2 ≤ e.2.1.size) :
    PCMSt m (roSliceProp frac16 xs) (frameHalfPCM m allowed) := by
  have h16pos : (0 : Nat) < 16 := by decide
  have hsat_valid :
      (roSliceProp frac16 xs) (roSliceHeap frac16 xs) ∧ Heaplet.ValidIn m (roSliceHeap frac16 xs) := by
    induction xs with
    | nil =>
      refine ⟨rfl, ⟨(fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩⟩
    | cons hd tl ih =>
      rcases hd with ⟨b1, blk1, o1, l1⟩
      simp only [List.length_cons] at hlen
      have ⟨hb1, hhi1⟩ := hblks _ (List.Mem.head _)
      have htlBlks : ∀ e ∈ tl, m.blocks e.1 = some e.2.1 ∧ e.2.2.1 + e.2.2.2 ≤ e.2.1.size :=
        fun e h => hblks e (List.Mem.tail _ h)
      obtain ⟨hsatTl, hvalTl⟩ := ih (by omega) htlBlks
      have hc : Heaplet.Compat (sliceHeaplet b1 blk1 o1 frac16 l1) (roSliceHeap frac16 tl) := by
        refine ⟨?_, ?_, fun _ => Or.inr (roSliceHeap_dealloc_none frac16 tl _)⟩
        · intro p q1 v1 q2 v2 e1 e2
          obtain ⟨hpb, _, _, rfl, rfl⟩ := sliceHeaplet_bytes_eq e1
          obtain ⟨blk2, hb2, _, hv2, hlr2⟩ := roSliceHeap_bytes_inv (by omega) htlBlks e2
          have hEq : blk1 = blk2 := by have h := (hpb ▸ hb1).symm.trans hb2; injection h
          subst hEq
          exact ⟨(frac_compat_add_leRatio frac16_leRatio hlr2 (by omega) h16pos).1, hv2.symm⟩
        · intro x m1 m2 e1 e2
          obtain ⟨rfl, rfl⟩ := sliceHeaplet_meta_eq e1
          obtain ⟨blk2, hb2, rfl⟩ := roSliceHeap_meta_mem (fun e h => (htlBlks e h).1) e2
          rw [hb1, Option.some.injEq] at hb2; subst hb2; rfl
      refine ⟨⟨sliceHeaplet b1 blk1 o1 frac16 l1, roSliceHeap frac16 tl, hc, rfl,
        sliceHeaplet_sat b1 blk1 o1 frac16 l1, hsatTl⟩,
        (Heaplet.ValidIn.op_iff hc).mpr ⟨sliceHeaplet_validIn hb1 hhi1, hvalTl⟩⟩
  have hcF : Heaplet.Compat (roSliceHeap frac16 xs) (frameHalfPCM m allowed) := by
    refine ⟨?_, ?_, fun b => Or.inl (roSliceHeap_dealloc_none frac16 xs b)⟩
    · intro p q1 v1 q2 v2 e1 e2
      obtain ⟨blk, hb, hlt2, hv, hlr⟩ := roSliceHeap_bytes_inv hlen hblks e1
      by_cases hall : allowed p.1
      · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · have hfo : C99.Logic.frameOutside m allowed p.1 = some blk := by
          rw [C99.Logic.frameOutside_of_not_allowed hall, hb]
        simp only [frameHalfPCM, hfo, hlt2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        exact ⟨frac_compat_half_of_leRatio hlr hlen, hv⟩
    · intro x m1 m2 e1 e2
      obtain ⟨blk, hbx, rfl⟩ := roSliceHeap_meta_mem (fun e h => (hblks e h).1) e1
      by_cases hall : allowed x
      · simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
      · simp only [frameHalfPCM, C99.Logic.frameOutside_of_not_allowed hall, hbx,
          Option.map_some, Option.some.injEq] at e2
        exact e2
  exact ⟨roSliceHeap frac16 xs, hsat_valid.1, hcF,
    (Heaplet.ValidIn.op_iff hcF).mpr ⟨hsat_valid.2, validIn_frameHalfPCM m allowed⟩⟩

theorem allConcreteBytes_blkSlice (blk : Block) :
    ∀ (o len : Nat), (∀ i < len, ∃ byte, blk.bytes (o + i) = .byte byte) →
      ∃ bs : List UInt8, Libc.allConcreteBytes (blkSlice blk o len) = some bs := by
  intro o len
  induction len generalizing o with
  | zero =>
    intro _; exact ⟨[], rfl⟩
  | succ len ih =>
    intro h
    obtain ⟨b0, hb0⟩ := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at hb0
    obtain ⟨rest, hrest⟩ := ih (o + 1) (fun i hi => by
      have ⟨bi, hbi⟩ := h (i + 1) (by omega)
      exact ⟨bi, by rwa [show o + (i + 1) = o + 1 + i by omega] at hbi⟩)
    refine ⟨b0 :: rest, ?_⟩
    have hcons : blkSlice blk o (len + 1) = blk.bytes o :: blkSlice blk (o + 1) len := by
      unfold blkSlice
      rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
      congr 1; apply List.map_congr_left
      intro i _; simp only [Function.comp_apply]; congr 1; omega
    rw [hcons, hb0]
    simp [Libc.allConcreteBytes, hrest, bind, pure]

theorem memcmpBytes_range : ∀ (bs1 bs2 : List UInt8),
    (Libc.memcmpBytes bs1 bs2).toInt = -1 ∨
    (Libc.memcmpBytes bs1 bs2).toInt = 0 ∨
    (Libc.memcmpBytes bs1 bs2).toInt = 1
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inr (Or.inl rfl)
  | _ :: _, [] => Or.inr (Or.inl rfl)
  | x :: xs, y :: ys => by
    unfold Libc.memcmpBytes
    by_cases heq : (x == y) = true
    · simp only [heq, ↓reduceIte]; exact memcmpBytes_range xs ys
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte]; exact Or.inl rfl
      · simp only [hlt, ↓reduceIte]; exact Or.inr (Or.inr rfl)

theorem readVal_u8_exists {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (hr : readVal tags m b off (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) = some v) :
    ∃ bv : BitVec 8, v = .int .u8 bv := by
  obtain ⟨_, _, _, _, _, _, _, henc⟩ :=
    readVal_to_raw (rfl : scalarKind? (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) = some (.int .u8)) hr
  unfold encodeTyped? at henc
  rw [show scalarKind? (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) = some (.int .u8) from rfl] at henc
  rcases v with _ | _ | ⟨ik, bv⟩ | _ | _ | _ | _
  · cases henc
  · cases henc
  · cases ik <;> try cases henc
    exact ⟨bv, rfl⟩
  · cases henc
  · cases henc
  · cases henc
  · cases henc

theorem readVal_i32_exists {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (hr : readVal tags m b off (.int .i32) = some v) :
    ∃ bv : BitVec 32, v = .int .i32 bv := by
  obtain ⟨_, _, _, _, _, _, _, henc⟩ :=
    readVal_to_raw (rfl : scalarKind? (.int .i32) = some (.int .i32)) hr
  unfold encodeTyped? at henc
  rw [show scalarKind? (.int .i32) = some (.int .i32) from rfl] at henc
  rcases v with _ | _ | ⟨ik, bv⟩ | _ | _ | _ | _
  · cases henc
  · cases henc
  · cases ik <;> try cases henc
    exact ⟨bv, rfl⟩
  · cases henc
  · cases henc
  · cases henc
  · cases henc

theorem readVal_u32_exists {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (hr : readVal tags m b off (.int .u32) = some v) :
    ∃ bv : BitVec 32, v = .int .u32 bv := by
  obtain ⟨_, _, _, _, _, _, _, henc⟩ :=
    readVal_to_raw (rfl : scalarKind? (.int .u32) = some (.int .u32)) hr
  unfold encodeTyped? at henc
  rw [show scalarKind? (.int .u32) = some (.int .u32) from rfl] at henc
  rcases v with _ | _ | ⟨ik, bv⟩ | _ | _ | _ | _
  · cases henc
  · cases henc
  · cases ik <;> try cases henc
    exact ⟨bv, rfl⟩
  · cases henc
  · cases henc
  · cases henc
  · cases henc

theorem PCMSt.blockInfo_meta {m : Mem} {b : BlockId} {bm : BlockMeta} {R : PProp} {F : Heaplet}
    (hSt : PCMSt m (BlockInfo b bm ∗ R) F) :
    b < m.nextBlock ∧ ∀ blk, m.blocks b = some blk → BlockMeta.ofBlock blk = bm := by
  obtain ⟨_, ⟨_, _, hc, rfl, rfl, _⟩, hcF, hval⟩ := hSt
  have hval1 : Heaplet.ValidIn m (Heaplet.metaOnly b bm) :=
    ((Heaplet.ValidIn.op_iff hc).mp ((Heaplet.ValidIn.op_iff hcF).mp hval).1).1
  exact hval1.2.1 b bm (by simp [Heaplet.metaOnly])

theorem PCMSt.lookup_block_pos {m : Mem} {b o : Nat} {bm : BlockMeta} {q : Frac} {bs : List MemByte}
    {R : PProp} {F : Heaplet}
    (hSt : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o q bs ∗ R) F) (hpos : 0 < bs.length) :
    ∃ blk, m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm := by
  have hmeta := PCMSt.blockInfo_meta hSt
  obtain ⟨_, ⟨_, _, hc1, rfl, rfl, _, _, hc2, rfl, rfl, _⟩, hcF, hval⟩ := hSt
  have hval2 : Heaplet.ValidIn m (Heaplet.bytesSlice b o q bs) :=
    ((Heaplet.ValidIn.op_iff hc2).mp ((Heaplet.ValidIn.op_iff hc1).mp ((Heaplet.ValidIn.op_iff hcF).mp hval).1).2).1
  have hget : (Heaplet.bytesSlice b o q bs).bytes (b, o) = some (q, bs[0]'hpos) := by
    simp [Heaplet.bytesSlice, hpos]
  obtain ⟨blk, hb, _, _⟩ := hval2.1 b o q (bs[0]'hpos) hget
  exact ⟨blk, hb, hmeta.2 blk hb⟩

theorem alloc_preserves_live {m m' : Mem} {sz al : Nat} {perm : Machine.Perm} {kd : AllocKind}
    {ba : UInt64} {init : Nat → MemByte} {hsz hal hba bid}
    (ha : m.alloc sz al perm kd ba init hsz hal hba = (bid, m'))
    {x : BlockId} (hx : (m.blocks x).isSome) : (m'.blocks x).isSome := by
  obtain ⟨blk, hbx⟩ := Option.isSome_iff_exists.mp hx
  have hlt : x < m.nextBlock := lt_nextBlock_of_some hbx
  have hbid : bid = m.nextBlock := by injection ha with h1 _; exact h1.symm
  have hne : x ≠ m.nextBlock := Nat.ne_of_lt hlt
  have hm' : m' = (m.alloc sz al perm kd ba init hsz hal hba).2 := by rw [ha]
  rw [hm', alloc_blocks_ne m sz al perm kd ba init hsz hal hba hne, hbx]; rfl

theorem writeBytes_preserves_live {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') {x : BlockId} (hx : (m.blocks x).isSome) :
    (m'.blocks x).isSome := by
  unfold Mem.writeBytes at hw
  split at hw
  · cases hw
  · split at hw
    · injection hw with hm'; subst hm'
      by_cases hxb : x = b
      · subst hxb; simp
      · simp [beq_false_of_ne hxb, hx]
    · cases hw

theorem pushCallParams_preserves_live {tags : TypeEnv} {base : Nat → UInt64} :
    ∀ {idx : Nat} {pvs : List (Param × Val)} {env0 : Env} {blks0 : List BlockId}
      {m m1 : Mem} {cEnv : Env} {cBlks : List BlockId},
      pushCallParams tags m base idx pvs env0 blks0 = some (cEnv, cBlks, m1) →
      ∀ x, (m.blocks x).isSome → (m1.blocks x).isSome
  | _, [], _, _, _, _, _, _, hpush, x, hx => by
    simp only [pushCallParams, Option.some.injEq, Prod.mk.injEq] at hpush
    obtain ⟨_, _, rfl⟩ := hpush; exact hx
  | idx, (p, v) :: rest, env0, blks0, m, m1, cEnv, cBlks, hpush, x, hx => by
    unfold pushCallParams at hpush
    dsimp only at hpush
    split at hpush
    · next hsz =>
      split at hpush
      · next hal =>
        split at hpush
        · next hba =>
          cases hwr : writeVal (m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
              .rw .stack (base idx) (fun _ => .undef) hsz hal hba).2
              (m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
              .rw .stack (base idx) (fun _ => .undef) hsz hal hba).1 0 p.ty.stripConst v with
          | none => rw [hwr] at hpush; simp at hpush
          | some m2 =>
            rw [hwr] at hpush; simp only [Option.bind_some] at hpush
            have hx1 : ((m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
                .rw .stack (base idx) (fun _ => .undef) hsz hal hba).2.blocks x).isSome :=
              alloc_preserves_live (m' := (m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
                .rw .stack (base idx) (fun _ => .undef) hsz hal hba).2)
                (bid := (m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
                .rw .stack (base idx) (fun _ => .undef) hsz hal hba).1) rfl hx
            obtain ⟨_, hwb⟩ := writeVal_writeBytes hwr
            have hx2 := writeBytes_preserves_live hwb hx1
            exact pushCallParams_preserves_live hpush x hx2
        · cases hpush
      · cases hpush
    · cases hpush

theorem localDecl_none_pcm_live {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {d : VarDecl} {rest : List VarDecl}
    {sk : ScalarKind} {P : PProp} {F : Heaplet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hns : d.isStatic = false)
    (hsk : scalarKind? d.ty = some sk)
    (hinit : d.init? = none)
    (hs : PCMSt m P F)
    (hk : ∀ bid m1, (∀ x, (m.blocks x).isSome → (m1.blocks x).isSome) →
      PCMSt m1 (StackSlotUninit prog.tags bid d.ty ∗ P) F →
      WP prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m1 os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.decls (d :: rest))) env blks m os k) Φ := by
  have hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    have hs1 := sizeofTy_scalar prog.tags hsk
    have hle : sk.bytes ≤ 8 := by cases sk <;> first | (rename_i kk; cases kk <;> decide) | decide
    have hp : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
    omega
  have hal : 0 < max 1 (alignofTy prog.tags d.ty) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have halPos : 0 < alignofTy prog.tags d.ty := by
    rw [alignofTy_scalar prog.tags hsk]; exact ScalarKind.bytes_pos sk
  refine WP.of_localDecl_none (d := d) (rest := rest)
    (env := env) (blks := blks) (m := m) (os := os) (k := k) ?_ hsz hal ?_
  · unfold stepDet; simp [hns, hinit]
  · intro base bid m1 hba halloc
    have hsU := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := d.ty) hs hsz hal hba halPos
    rw [halloc] at hsU
    exact hk bid m1 (fun _ hx => alloc_preserves_live halloc hx) hsU

theorem wp_call_internal_pcm_live {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {sym : String} {fnTy : CTy} {fn : FnDef}
    {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {P : PProp} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hfn : prog.fns sym = some fn)
    (hvar : fn.variadic = false)
    (hscalar : ∀ p ∈ fn.params, ∃ sk, scalarKind? p.ty = some sk)
    (hco : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced)
    (hs : PCMSt m P F)
    (hk : ∀ newBlks m1,
      (∀ x, (m.blocks x).isSome → (m1.blocks x).isSome) →
      PCMSt m1 (ParamSlots prog.tags (fn.params.zip coerced) newBlks ∗ P) F →
      WP prog cfg ext n
        (.running (.stmt fn.body)
          (((fn.params.zip coerced).zip newBlks).reverse.map (fun ((p, _), b) => (p.name, b, p.ty)) ++
            (prog.fnStatics sym ++ prog.globalEnv))
          newBlks.reverse m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ) :
    WP prog cfg ext n s Φ := by
  have hco' : coerceCallArgs m (fn.params.map (·.ty)) false argVals = some coerced := hvar ▸ hco
  obtain ⟨hlen, hcan⟩ := coerceCallArgs_paramsCanon hscalar hco'
  have htake : coerced.take fn.params.length = coerced := List.take_of_length_le (Nat.le_of_eq hlen)
  obtain ⟨⟨cEnv0, cBlks0, m0', hpush0⟩, hpushAll⟩ :=
    pushCallParams_pcm (tags := prog.tags) (idx := 0)
      (env0 := prog.fnStatics sym ++ prog.globalEnv) (blks0 := []) hcan hs
  refine WP.of_step
    (fun h => by cases s with | ub => exact nomatch hd | running => cases h | returned => cases h)
    (fun v m' os' heq => by subst heq; exact nomatch hd) ?_
  intro s' hstep
  cases hstep with
  | call_internal hd' hfn' hco2 hpush =>
    rw [hd] at hd'; cases hd'
    rw [hfn] at hfn'; cases hfn'
    rw [hco] at hco2; cases hco2
    rw [htake] at hpush
    obtain ⟨newBlks, rfl, rfl, hs1⟩ := hpushAll _ _ _ _ hpush
    simp only [List.append_nil]
    exact hk newBlks _ (pushCallParams_preserves_live hpush) hs1
  | call_internal_ub hd' hfn' hbad =>
    rw [hd] at hd'; cases hd'
    rw [hfn] at hfn'; cases hfn'
    exact False.elim (hbad coerced (fun _ => 0) cEnv0 cBlks0 m0' hco (htake.symm ▸ hpush0))
  | call_ext hd' hnfn' | call_ext_ub hd' hnfn' =>
    rw [hd] at hd'; cases hd'; rw [hfn] at hnfn'; cases hnfn'
  | readUndefInt hd' | det hd' | det_ub hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

/-- Libc `memcpy(dst, src, n)` direct `WP` rule on disjoint raw slices (for `n > 0`). -/
theorem wp_ext_memcpy_raw {prog : Prog} {cfg : PointerConfig} {n : Nat}
    {bd bs : BlockId} {od os_ : Nat} {bmd bms : BlockMeta} {oldBs srcBs : List MemByte}
    {qs : Frac} {len : BitVec 64} {dstTy srcTy : CTy}
    {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hSt : PCMSt m (BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full oldBs ∗
        BlockInfo bs bms ∗ PointsToRaw bs os_ qs srcBs ∗ R) F)
    (hrw : bmd.perm = .rw)
    (hlenD : oldBs.length = len.toNat)
    (hlenS : srcBs.length = len.toNat)
    (hpos : 0 < len.toNat)
    (hdisj : Libc.ptrDisjointOrEq bd (Int64.ofInt (od : Int)) bs (Int64.ofInt (os_ : Int)) len.toNat = true)
    (hfn : prog.fns "memcpy" = none)
    (hd : stepDet prog cfg (.running (.expr (.ret (.rval (.int .u64 len) (.int .u64))
        (.callArgF "memcpy" (.fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false)
          [(.ptr bd (Int64.ofInt (od : Int)), dstTy), (.ptr bs (Int64.ofInt (os_ : Int)), srcTy)] [] :: fs)) ctx [])
        env blks m os k) =
      some (.callFn "memcpy" (.fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false)
        [(.ptr bd (Int64.ofInt (od : Int)), dstTy), (.ptr bs (Int64.ofInt (os_ : Int)), srcTy), (.int .u64 len, .int .u64)]
        fs ctx env blks m os k))
    (hcont : ∀ m',
      PCMSt m' (BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full srcBs ∗
        BlockInfo bs bms ∗ PointsToRaw bs os_ qs srcBs ∗ R) F →
      m.readBytes bs (Int64.ofInt (os_ : Int)) len.toNat = some srcBs →
      m.writeBytes bd (Int64.ofInt (od : Int)) srcBs = some m' →
      WP prog cfg ng2ExtNoAlloc n
        (.running (.expr (.ret (.rval (.ptr bd (Int64.ofInt (od : Int))) (.ptr .void)) fs) ctx [])
          env blks m' os k) Φ) :
    WP prog cfg ng2ExtNoAlloc n
      (.running (.expr (.ret (.rval (.int .u64 len) (.int .u64))
        (.callArgF "memcpy" (.fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false)
          [(.ptr bd (Int64.ofInt (od : Int)), dstTy), (.ptr bs (Int64.ofInt (os_ : Int)), srcTy)] [] :: fs)) ctx [])
        env blks m os k) Φ := by
  have hco : coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false
      [(.ptr bd (Int64.ofInt (od : Int)), dstTy), (.ptr bs (Int64.ofInt (os_ : Int)), srcTy),
       (.int .u64 len, .int .u64)] =
      some [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 len] := by
    have hc1 : castVal m (.ptr .void) (.ptr bd (Int64.ofInt (od : Int))) = some (.ptr bd (Int64.ofInt (od : Int))) := rfl
    have hc2 : castVal m (.ptr (.const_ .void)) (.ptr bs (Int64.ofInt (os_ : Int))) = some (.ptr bs (Int64.ofInt (os_ : Int))) := rfl
    have hc3 := castVal_int_self m (.typedef "size_t" (.int .u64)) .u64 rfl len
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, hc1, hc2, hc3]
  have hStSrc : PCMSt m (BlockInfo bs bms ∗ PointsToRaw bs os_ qs srcBs ∗
      (BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full oldBs ∗ R)) F := hSt.conseq (by pcm_cancel)
  have hRd := PCMSt.readBytes hStSrc.drop_left (by omega : 0 < srcBs.length)
  rw [hlenS] at hRd
  obtain ⟨m', hwr, hSt'⟩ := PCMSt.writeBytes hSt hrw (by omega : srcBs.length = oldBs.length) (by omega)
  have hlenEq : BitVec.ofNat 64 len.toNat = len := by rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
  have hok : Libc.ExtOk "memcpy"
      [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 len]
      m os (.ptr bd (Int64.ofInt (od : Int))) m' os := by
    rw [← hlenEq]; exact Libc.ExtOk.memcpy_ok bd bs _ _ len.toNat srcBs m m' os hdisj hRd hwr
  have hnoub : ¬ ng2ExtNoAlloc "memcpy"
      [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 len] m os .ub := by
    rw [ng2ExtNoAlloc_mem_memcpy]; exact fun h => h ⟨_, _, _, hok⟩
  refine WP.of_call_ext hd hfn rfl hco hnoub ?_
  intro ret m2 os2 hext
  rw [ng2ExtNoAlloc_mem_memcpy] at hext
  obtain ⟨bd', bs', od', os_', n', bytes', hargs, rfl, rfl, _, hrd', hwr'⟩ := extOk_memcpy_inv hext
  injection hargs with ha1 ha2; injection ha2 with ha2 ha3; injection ha3 with ha3 _
  injection ha1 with hbd hod; subst hbd hod
  injection ha2 with hbs hos; subst hbs hos
  injection ha3 with _ hn
  have hnNat : n' = len.toNat := by
    have h1 := congrArg BitVec.toNat hn
    simp only [BitVec.toNat_ofNat] at h1
    have hlt : n' < 2 ^ 64 := by
      have hm0 := hrd'; unfold Mem.readBytes at hm0
      cases hmb : m.blocks bs with
      | none => simp [hmb] at hm0
      | some blk0 =>
        simp only [hmb, bind, Option.bind_some, guard, pure, Pure.pure] at hm0
        split at hm0
        · next hcond =>
          unfold Mem.inBounds at hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hltSz := blk0.sizeLt; unfold ptrDiffLimit at hltSz; omega
        · cases hm0
    omega
  subst hnNat
  rw [hRd, Option.some.injEq] at hrd'; subst hrd'
  rw [hwr, Option.some.injEq] at hwr'; subst hwr'
  exact hcont m' hSt' hRd hwr

/-- Libc `memcmp(s1, s2, n)` direct `WP` rule on raw slices (handles BOTH `n = 0` and `n > 0`!). -/
theorem wp_ext_memcmp_raw {prog : Prog} {cfg : PointerConfig} {n : Nat}
    {b1 b2 : BlockId} {o1 o2 : Nat} {bm1 bm2 : BlockMeta} {raw1 raw2 : List MemByte}
    {bs1 bs2 : List UInt8} {q1 q2 : Frac} {len : BitVec 64} {ty1 ty2 : CTy}
    {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hSt : PCMSt m (BlockInfo b1 bm1 ∗ PointsToRaw b1 o1 q1 raw1 ∗
        BlockInfo b2 bm2 ∗ PointsToRaw b2 o2 q2 raw2 ∗ R) F)
    (hlen1 : raw1.length = len.toNat)
    (hlen2 : raw2.length = len.toNat)
    (hcon1 : Libc.allConcreteBytes raw1 = some bs1)
    (hcon2 : Libc.allConcreteBytes raw2 = some bs2)
    (hlo1 : o1 ≤ bm1.size) (hlo2 : o2 ≤ bm2.size)
    (hlive1 : (m.blocks b1).isSome) (hlive2 : (m.blocks b2).isSome)
    (hfn : prog.fns "memcmp" = none)
    (hd : stepDet prog cfg (.running (.expr (.ret (.rval (.int .u64 len) (.int .u64))
        (.callArgF "memcmp" (.fnPtr (.int .i32) [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false)
          [(.ptr b1 (Int64.ofInt (o1 : Int)), ty1), (.ptr b2 (Int64.ofInt (o2 : Int)), ty2)] [] :: fs)) ctx [])
        env blks m os k) =
      some (.callFn "memcmp" (.fnPtr (.int .i32) [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false)
        [(.ptr b1 (Int64.ofInt (o1 : Int)), ty1), (.ptr b2 (Int64.ofInt (o2 : Int)), ty2), (.int .u64 len, .int .u64)]
        fs ctx env blks m os k))
    (hcont :
      WP prog cfg ng2ExtNoAlloc n
        (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt)) (.int .i32)) fs) ctx [])
          env blks m os k) Φ) :
    WP prog cfg ng2ExtNoAlloc n
      (.running (.expr (.ret (.rval (.int .u64 len) (.int .u64))
        (.callArgF "memcmp" (.fnPtr (.int .i32) [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false)
          [(.ptr b1 (Int64.ofInt (o1 : Int)), ty1), (.ptr b2 (Int64.ofInt (o2 : Int)), ty2)] [] :: fs)) ctx [])
        env blks m os k) Φ := by
  have hco : coerceCallArgs m [.ptr (.const_ .void), .ptr (.const_ .void), .typedef "size_t" (.int .u64)] false
      [(.ptr b1 (Int64.ofInt (o1 : Int)), ty1), (.ptr b2 (Int64.ofInt (o2 : Int)), ty2),
       (.int .u64 len, .int .u64)] =
      some [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int)), .int .u64 len] := by
    have hc1 : castVal m (.ptr (.const_ .void)) (.ptr b1 (Int64.ofInt (o1 : Int))) = some (.ptr b1 (Int64.ofInt (o1 : Int))) := rfl
    have hc2 : castVal m (.ptr (.const_ .void)) (.ptr b2 (Int64.ofInt (o2 : Int))) = some (.ptr b2 (Int64.ofInt (o2 : Int))) := rfl
    have hc3 := castVal_int_self m (.typedef "size_t" (.int .u64)) .u64 rfl len
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, hc1, hc2, hc3]
  have hRd1 : m.readBytes b1 (Int64.ofInt (o1 : Int)) len.toNat = some raw1 := by
    by_cases hpos : 0 < len.toNat
    · have h := PCMSt.readBytes hSt.drop_left (by omega : 0 < raw1.length); rwa [hlen1] at h
    · have h0 : len.toNat = 0 := by omega
      have hraw0 : raw1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hraw0; rw [h0]
      obtain ⟨blk1, hb1⟩ := Option.isSome_iff_exists.mp hlive1
      have hbm1 := (PCMSt.blockInfo_meta hSt).2 blk1 hb1
      have hszEq1 : blk1.size = bm1.size := congrArg BlockMeta.size hbm1
      have hsz1 : o1 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk1.sizeLt
      have ho1Int : (Int64.ofInt (o1 : Int)).toInt = (o1 : Int) := by
        have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
      unfold Mem.readBytes; rw [hb1]
      have hin : Mem.inBounds blk1 (Int64.ofInt (o1 : Int)) 0 = true := by
        unfold Mem.inBounds; simp only [Bool.and_eq_true, decide_eq_true_eq, ho1Int]; omega
      simp [hin]
  have hRd2 : m.readBytes b2 (Int64.ofInt (o2 : Int)) len.toNat = some raw2 := by
    have hSt2 : PCMSt m (BlockInfo b2 bm2 ∗ PointsToRaw b2 o2 q2 raw2 ∗
        (BlockInfo b1 bm1 ∗ PointsToRaw b1 o1 q1 raw1 ∗ R)) F := hSt.conseq (by pcm_cancel)
    by_cases hpos : 0 < len.toNat
    · have h := PCMSt.readBytes hSt2.drop_left (by omega : 0 < raw2.length); rwa [hlen2] at h
    · have h0 : len.toNat = 0 := by omega
      have hraw0 : raw2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hraw0; rw [h0]
      obtain ⟨blk2, hb2⟩ := Option.isSome_iff_exists.mp hlive2
      have hbm2 := (PCMSt.blockInfo_meta hSt2).2 blk2 hb2
      have hszEq2 : blk2.size = bm2.size := congrArg BlockMeta.size hbm2
      have hsz2 : o2 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk2.sizeLt
      have ho2Int : (Int64.ofInt (o2 : Int)).toInt = (o2 : Int) := by
        have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
      unfold Mem.readBytes; rw [hb2]
      have hin : Mem.inBounds blk2 (Int64.ofInt (o2 : Int)) 0 = true := by
        unfold Mem.inBounds; simp only [Bool.and_eq_true, decide_eq_true_eq, ho2Int]; omega
      simp [hin]
  have hlenEq : BitVec.ofNat 64 len.toNat = len := by rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
  have hok : Libc.ExtOk "memcmp"
      [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int)), .int .u64 len]
      m os (.int .i32 (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt)) m os := by
    rw [← hlenEq]
    exact Libc.ExtOk.memcmp_ok b1 b2 _ _ len.toNat raw1 raw2 bs1 bs2 m os hRd1 hcon1 hRd2 hcon2
  have hnoub : ¬ ng2ExtNoAlloc "memcmp"
      [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int)), .int .u64 len] m os .ub := by
    rw [ng2ExtNoAlloc_mem_memcmp]; exact fun h => h ⟨_, _, _, hok⟩
  refine WP.of_call_ext hd hfn rfl hco hnoub ?_
  intro ret m2 os2 hext
  rw [ng2ExtNoAlloc_mem_memcmp] at hext
  obtain ⟨b1', b2', o1', o2', n', raw1', raw2', bs1', bs2', hargs, rfl, rfl, rfl, hr1', hc1', hr2', hc2'⟩ :=
    extOk_memcmp_inv hext
  injection hargs with ha1 ha2; injection ha2 with ha2 ha3; injection ha3 with ha3 _
  injection ha1 with hb1 ho1; subst hb1 ho1
  injection ha2 with hb2 ho2; subst hb2 ho2
  injection ha3 with _ hn
  have hnNat : n' = len.toNat := by
    have h1 := congrArg BitVec.toNat hn
    simp only [BitVec.toNat_ofNat] at h1
    have hlt : n' < 2 ^ 64 := by
      have hm0 := hr1'; unfold Mem.readBytes at hm0
      cases hmb : m2.blocks b1 with
      | none => simp [hmb] at hm0
      | some blk0 =>
        simp only [hmb, bind, Option.bind_some, guard, pure, Pure.pure] at hm0
        split at hm0
        · next hcond =>
          unfold Mem.inBounds at hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hltSz := blk0.sizeLt; unfold ptrDiffLimit at hltSz; omega
        · cases hm0
    omega
  subst hnNat
  rw [hRd1, Option.some.injEq] at hr1'; subst hr1'
  rw [hcon1, Option.some.injEq] at hc1'; subst hc1'
  rw [hRd2, Option.some.injEq] at hr2'; subst hr2'
  rw [hcon2, Option.some.injEq] at hc2'; subst hc2'
  exact hcont

/-- If a raw slice `blkSlice blk o len` is owned at any fraction `q` in `m'`, then any `readVal`
of a scalar inside `[o, o + len)` produces the exact same result in `m'` as in `m`. -/
theorem readVal_of_pointsToRaw_slice {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk : Block}
    {o len o' : Nat} {q : Frac} {ty : CTy} {k : IntKind} {v : Val} {R : PProp} {F : Heaplet}
    (hb : m.blocks b = some blk)
    (hSt : PCMSt m' (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o q (blkSlice blk o len) ∗ R) F)
    (hik : ty.unqual = .int k)
    (hlo : o ≤ o') (hhi : o' + k.bytes ≤ o + len) (hblkHi : o + len ≤ blk.size)
    (hr : readVal tags m b (Int64.ofInt (o' : Int)) ty = some v) :
    readVal tags m' b (Int64.ofInt (o' : Int)) ty = some v := by
  have hpos : 0 < len := by
    have hk : 0 < k.bytes := by cases k <;> decide
    omega
  obtain ⟨blk', hb', hbm'⟩ := PCMSt.lookup_block_pos hSt (by rw [blkSlice_length]; exact hpos)
  have hbaseEq : blk'.baseAddr = blk.baseAddr := congrArg BlockMeta.baseAddr hbm'
  have hszEq : blk'.size = blk.size := congrArg BlockMeta.size hbm'
  have hRdSlice : m'.readBytes b (Int64.ofInt (o : Int)) len = some (blkSlice blk o len) := by
    have h := PCMSt.readBytes hSt.drop_left (by rw [blkSlice_length]; exact hpos)
    rwa [blkSlice_length] at h
  have hbytesEq : ∀ i < len, blk'.bytes (o + i) = blk.bytes (o + i) := by
    intro i hi
    unfold Mem.readBytes at hRdSlice
    simp only [hb', bind, Option.bind_some, guard, pure, Pure.pure] at hRdSlice
    split at hRdSlice
    · injection hRdSlice with hlist
      have hoInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
        have hlt : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
        have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
      have hget := congrArg (fun l => l[i]?) hlist
      simp only [blkSlice, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.some.injEq, hoInt, Int.toNat_natCast] at hget
      exact hget
    · cases hRdSlice
  have hrbEq : m'.readBytes b (Int64.ofInt (o' : Int)) k.bytes =
      m.readBytes b (Int64.ofInt (o' : Int)) k.bytes := by
    unfold Mem.readBytes
    have ho'Int : (Int64.ofInt (o' : Int)).toInt = (o' : Int) := by
      have hlt : o' < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hin : Mem.inBounds blk (Int64.ofInt (o' : Int)) k.bytes = true := by
      unfold Mem.inBounds; simp only [Bool.and_eq_true, decide_eq_true_eq, ho'Int]
      exact ⟨by omega, by omega⟩
    have hin' : Mem.inBounds blk' (Int64.ofInt (o' : Int)) k.bytes = true := by
      unfold Mem.inBounds; simp only [Bool.and_eq_true, decide_eq_true_eq, ho'Int, hszEq]
      exact ⟨by omega, by omega⟩
    simp only [hb, hb', bind, Option.bind_some, guard, pure, Pure.pure, hin, hin', ↓reduceIte,
      Option.some.injEq, ho'Int, Int.toNat_natCast]
    apply List.map_congr_left
    intro j hj
    have hjlt : j < k.bytes := List.mem_range.mp hj
    have hidx : o' + j = o + (o' - o + j) := by omega
    rw [hidx]; exact hbytesEq (o' - o + j) (by omega)
  have halEq : Mem.isAligned blk' (Int64.ofInt (o' : Int)) k.align =
      Mem.isAligned blk (Int64.ofInt (o' : Int)) k.align := by
    unfold Mem.isAligned; rw [hbaseEq]
  unfold readVal at hr ⊢
  rw [hik] at hr ⊢
  simp only [CTy.intKind?, CTy.unqual, hb, hb', bind, Option.bind_some, halEq, hrbEq] at hr ⊢
  exact hr

private theorem findSwitchStmt_if_ret0 (scrut : Int) (wd : Bool) (c : CExpr) :
    findSwitchStmt scrut wd (.ifStmt c (.block [.returnStmt (some (.lit 0))]) none) = none := rfl

private theorem evalIntBinary_u32_gt_u32 (a b : BitVec 32) :
    evalIntBinary .gt (.int .u32 a) (.int .u32 b) =
      some (.int .i32 (if b.toNat < a.toNat then 1#32 else 0#32), .int .i32) := by
  change some (Val.int .i32 (if cmpOrd .gt ((BitVec.ofInt 32 (a.toNat : Int)).toNat : Int)
    ((BitVec.ofInt 32 (b.toNat : Int)).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
  have ha : BitVec.ofInt 32 (a.toNat : Int) = a := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
  have hb : BitVec.ofInt 32 (b.toNat : Int) = b := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
  rw [ha, hb]; simp only [cmpOrd]; congr 2
  by_cases h : b.toNat < a.toNat
  · have h' : (a.toNat : Int) > (b.toNat : Int) := by omega
    simp [h, h']
  · have h' : ¬((a.toNat : Int) > (b.toNat : Int)) := by omega
    simp [h, h']

private theorem evalIntBinary_u32_lt_i32 (a b : BitVec 32) (hb0 : 0 ≤ b.toInt) :
    evalIntBinary .lt (.int .u32 a) (.int .i32 b) =
      some (.int .i32 (if a.toNat < b.toNat then 1#32 else 0#32), .int .i32) := by
  change some (Val.int .i32 (if cmpOrd .lt ((BitVec.ofInt 32 (a.toNat : Int)).toNat : Int)
    ((BitVec.ofInt 32 b.toInt).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
  have ha : BitVec.ofInt 32 (a.toNat : Int) = a := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
  have hb : BitVec.ofInt 32 b.toInt = b := BitVec.ofInt_toInt
  have _ := hb0
  rw [ha, hb]; simp only [cmpOrd]; congr 2
  by_cases h : a.toNat < b.toNat
  · have h' : (a.toNat : Int) < (b.toNat : Int) := by omega
    simp [h, h']
  · have h' : ¬((a.toNat : Int) < (b.toNat : Int)) := by omega
    simp [h, h']

private theorem evalIntBinary_u32_gt_i32 (a b : BitVec 32) (hb0 : 0 ≤ b.toInt) :
    evalIntBinary .gt (.int .u32 a) (.int .i32 b) =
      some (.int .i32 (if b.toNat < a.toNat then 1#32 else 0#32), .int .i32) := by
  change some (Val.int .i32 (if cmpOrd .gt ((BitVec.ofInt 32 (a.toNat : Int)).toNat : Int)
    ((BitVec.ofInt 32 b.toInt).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
  have ha : BitVec.ofInt 32 (a.toNat : Int) = a := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
  have hb : BitVec.ofInt 32 b.toInt = b := BitVec.ofInt_toInt
  have _ := hb0
  rw [ha, hb]; simp only [cmpOrd]; congr 2
  by_cases h : b.toNat < a.toNat
  · have h' : (a.toNat : Int) > (b.toNat : Int) := by omega
    simp [h, h']
  · have h' : ¬((a.toNat : Int) > (b.toNat : Int)) := by omega
    simp [h, h']

/-! ## 1. Typedefs, Struct/Union Layouts & Enum Constants -/

private abbrev u8Td : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev i32Td : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev u32Td : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev sizeTd : CTy := .typedef "size_t" (.int .u64)

private abbrev frameHdTy : CTy := match frameTU_fn_nghttp2_frame_hd_init.params with
  | ⟨_, .ptr t⟩ :: _ => t | _ => .void
private abbrev framePriorityTy : CTy := match frameTU_fn_nghttp2_frame_priority_free.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev frameRstStreamTy : CTy := match frameTU_fn_nghttp2_frame_rst_stream_free.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev framePingTy : CTy := match frameTU_fn_nghttp2_frame_ping_free.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev frameWindowUpdateTy : CTy := match frameTU_fn_nghttp2_frame_window_update_free.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev frameDataTy : CTy := match frameTU_fn_nghttp2_frame_data_free.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev frameExtensionTy : CTy := match frameTU_fn_nghttp2_frame_extension_free.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev frameUnionTy : CTy := match frameTU_fn_nghttp2_frame_trail_padlen.params with
  | ⟨_, .ptr t⟩ :: _ => t | _ => .void
private abbrev frameHeadersTy : CTy := match frameTU_fn_nghttp2_frame_headers_payload_nv_offset.params with
  | [⟨_, .ptr t⟩] => t | _ => .void
private abbrev frameSettingsTy : CTy := match frameTU_fn_nghttp2_frame_unpack_settings_payload.params with
  | ⟨_, .ptr t⟩ :: _ => t | _ => .void
private abbrev settingsEntryTy : CTy := match frameTU_fn_nghttp2_frame_unpack_settings_payload.params with
  | [_, ⟨_, .ptr t⟩, _] => t | _ => .void
private abbrev nvTy : CTy := match frameTU_fn_nghttp2_nv_compare_name.params with
  | [⟨_, .ptr (.const_ t)⟩, _] => t | _ => .void

private abbrev frameHdFields : List (String × CTy) :=
  match frameHdTy with | .typedef _ (.anonStruct fs) => fs | _ => []
private abbrev frameSettingsFields : List (String × CTy) :=
  match frameSettingsTy with | .typedef _ (.anonStruct fs) => fs | _ => []
private abbrev framePingFields : List (String × CTy) :=
  match framePingTy with | .typedef _ (.anonStruct fs) => fs | _ => []
private abbrev nvFields : List (String × CTy) :=
  match nvTy with | .typedef _ (.anonStruct fs) => fs | _ => []
private abbrev settingsEntryFields : List (String × CTy) :=
  match settingsEntryTy with | .typedef _ (.anonStruct fs) => fs | _ => []

private abbrev frameSmallEnv : TypeEnv :=
  [("nghttp2_frame_hd", .structDef frameHdFields 1),
   ("nghttp2_settings", .structDef frameSettingsFields 1),
   ("nghttp2_ping", .structDef framePingFields 1),
   ("nghttp2_nv", .structDef nvFields 1),
   ("nghttp2_settings_entry", .structDef settingsEntryFields 1)]

private theorem frameSmallEnv_sub :
    ∀ tag defn, frameSmallEnv.lookup tag = some defn → linked.tags.lookup tag = some defn := by
  intro tag defn h
  unfold frameSmallEnv at h
  simp only [List.lookup] at h
  split at h
  · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
  · split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
    · split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
      · split at h
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
        · split at h
          · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection h with hd; subst hd; rfl
          · cases h

private theorem frameHd_field_flags :
    fieldLayout? linked.tags (.structTy "nghttp2_frame_hd") "flags" = some (13, u8Td) :=
  (fieldLayout_struct_eq_fast_small frameSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem frameHd_ty_field_flags :
    fieldLayout? linked.tags frameHdTy "flags" = some (13, u8Td) := by
  have h := frameHd_field_flags
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_frame_hd" = some (.structDef frameHdFields 1) from rfl] at h
  exact h

private theorem frameUnion_field_hd :
    fieldLayout? linked.tags frameUnionTy "hd" = some (0, frameHdTy) := rfl

private abbrev frameHeadersFields : List (String × CTy) :=
  match frameHeadersTy with | .typedef _ (.anonStruct fs) => fs | _ => []

private theorem frameHeaders_field_hd :
    fieldLayout? linked.tags frameHeadersTy "hd" = some (0, frameHdTy) := by
  have h : findStructField linked.tags 0 "hd" frameHeadersFields =
      fastFindStructField frameSmallEnv 0 0 "hd" frameHeadersFields :=
    findStructField_eq_fast_small frameSmallEnv_sub (by rw [baseProg_tags_len]; omega) (by decide +kernel)
  unfold fieldLayout?; dsimp only [CTy.unqual]; exact h.trans rfl

private theorem frameSettings_size :
    sizeofTy linked.tags (.structTy "nghttp2_settings") = 32 :=
  (sizeofTy_eq_fast frameSmallEnv_sub (d := 1) (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans (by decide +kernel)

private theorem frameSettings_align :
    alignofTy linked.tags (.structTy "nghttp2_settings") = 8 :=
  (alignofTy_eq_fast frameSmallEnv_sub (d := 1) (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans (by decide +kernel)

private theorem frameSettings_field_niv :
    fieldLayout? linked.tags (.structTy "nghttp2_settings") "niv" = some (16, sizeTd) :=
  (fieldLayout_struct_eq_fast_small frameSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem frameSettings_field_iv :
    fieldLayout? linked.tags (.structTy "nghttp2_settings") "iv" = some (24, .ptr settingsEntryTy) :=
  (fieldLayout_struct_eq_fast_small frameSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem frameSettings_ty_field_niv :
    fieldLayout? linked.tags frameSettingsTy "niv" = some (16, sizeTd) := by
  have h := frameSettings_field_niv
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_settings" = some (.structDef frameSettingsFields 1) from rfl] at h
  exact h

private theorem frameSettings_ty_field_iv :
    fieldLayout? linked.tags frameSettingsTy "iv" = some (24, .ptr settingsEntryTy) := by
  have h := frameSettings_field_iv
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_settings" = some (.structDef frameSettingsFields 1) from rfl] at h
  exact h

private theorem framePing_size :
    sizeofTy linked.tags (.structTy "nghttp2_ping") = 24 :=
  (sizeofTy_eq_fast frameSmallEnv_sub (d := 1) (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans (by decide +kernel)

private theorem framePing_field_opaque_data :
    fieldLayout? linked.tags (.structTy "nghttp2_ping") "opaque_data" = some (16, .array u8Td (some 8)) :=
  (fieldLayout_struct_eq_fast_small frameSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem framePing_ty_field_opaque_data :
    fieldLayout? linked.tags framePingTy "opaque_data" = some (16, .array u8Td (some 8)) := by
  have h := framePing_field_opaque_data
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_ping" = some (.structDef framePingFields 1) from rfl] at h
  exact h

private theorem nv_field_name :
    fieldLayout? linked.tags (.structTy "nghttp2_nv") "name" = some (0, .ptr u8Td) :=
  (fieldLayout_struct_eq_fast_small frameSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem nv_field_namelen :
    fieldLayout? linked.tags (.structTy "nghttp2_nv") "namelen" = some (16, sizeTd) :=
  (fieldLayout_struct_eq_fast_small frameSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans rfl

private theorem nv_ty_field_name :
    fieldLayout? linked.tags nvTy "name" = some (0, .ptr u8Td) := by
  have h := nv_field_name
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_nv" = some (.structDef nvFields 1) from rfl] at h
  exact h

private theorem nv_ty_field_namelen :
    fieldLayout? linked.tags nvTy "namelen" = some (16, sizeTd) := by
  have h := nv_field_namelen
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_nv" = some (.structDef nvFields 1) from rfl] at h
  exact h

private theorem settingsEntry_ty_size :
    sizeofTy linked.tags (.const_ settingsEntryTy) = 8 :=
  (sizeofTy_eq_fast frameSmallEnv_sub (d := 0) (by rw [baseProg_tags_len]; omega)
    (by decide +kernel)).trans (by decide +kernel)

private theorem settingsEntry_ty_field_id :
    fieldLayout? linked.tags (.const_ settingsEntryTy) "settings_id" = some (0, i32Td) := by
  have h : fieldLayout? linked.tags (.structTy "nghttp2_settings_entry") "settings_id" = some (0, i32Td) :=
    (fieldLayout_struct_eq_fast_small frameSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
      (by decide +kernel)).trans rfl
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_settings_entry" = some (.structDef settingsEntryFields 1) from rfl] at h
  exact h

private theorem settingsEntry_ty_field_value :
    fieldLayout? linked.tags (.const_ settingsEntryTy) "value" = some (4, u32Td) := by
  have h : fieldLayout? linked.tags (.structTy "nghttp2_settings_entry") "value" = some (4, u32Td) :=
    (fieldLayout_struct_eq_fast_small frameSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega)
      (by decide +kernel)).trans rfl
  unfold fieldLayout? at h ⊢; dsimp only [CTy.unqual] at h ⊢
  rw [show linked.tags.lookup "nghttp2_settings_entry" = some (.structDef settingsEntryFields 1) from rfl] at h
  exact h

private theorem linked_enum_flag_padded : enumConst? linked.tags "NGHTTP2_FLAG_PADDED" = some 8 := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem linked_enum_flag_priority : enumConst? linked.tags "NGHTTP2_FLAG_PRIORITY" = some 32 := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem linked_enum_priority_len : enumConst? linked.tags "nghttp2_frame_priority_len" = none := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem linked_enum_memcpy : enumConst? linked.tags "memcpy" = none := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem linked_enum_memcmp : enumConst? linked.tags "memcmp" = none := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem linked_enum_bytes_compar : enumConst? linked.tags "bytes_compar" = none := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem linked_fn_bytes_compar :
    linked.fns "bytes_compar" = some frameTU_fn_bytes_compar := rfl

private theorem linked_proto_bytes_compar :
    linked.fnProtos "bytes_compar" = some (.int .i32, [.ptr (.const_ u8Td), sizeTd, .ptr (.const_ u8Td), sizeTd], false) := rfl

/-! ## 2. Generic No-Op `(void)frame;` Free Functions (6 APIs) -/

private def noopPtrSpec (ty : CTy) : PCMFnSpec where
  paramTys := [.ptr ty]
  retTy := .void
  ghost := Val
  pre g args := ⌜args = [g] ∧ ValHasCTy (.ptr ty) g⌝ ∗ pemp
  post _ _ rv := ⌜rv = .void⌝ ∗ pemp

private theorem noop_ptr_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    {fname : String} {fn : FnDef} {ty : CTy}
    (hparams : fn.params = [{ name := "frame", ty := .ptr ty }])
    (hret : fn.retTy = .void)
    (hbody : fn.body = .block [.expr (.cast .void (.var "frame"))]) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n fname fn (noopPtrSpec ty) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "frame", ty := .ptr ty }] .void
    (.block [.expr (.cast .void (.var "frame"))])
    (noopPtrSpec ty).pre (noopPtrSpec ty).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    hparams hret hbody rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, noopPtrSpec] at hSt ⊢
  obtain ⟨⟨hargs, _⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 (.ptr ty) g ∗ pemp) F :=
    hSt.conseq (by pcm_cancel)
  have hParam : (("frame", b1, .ptr ty) :: (prog.fnStatics fname ++ prog.globalEnv)).lookup "frame" =
      some (b1, .ptr ty) := rfl
  have hRd : readVal prog.tags m0 b1 0 (.ptr ty) = some g :=
    PCMSt.read_stackSlot (ty := .ptr ty) (lty := .ptr ty) rfl hSt0
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRd, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m0]
  exact hk .void (m0.freeStack [b1]) os
    (PCMSt.freeStack_step_slot (hSt0.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
      PCMSt.freeStack_empty) trivial

private theorem frame_noop_free_call_ok {m0 m : Mem} {os : OSState} {args : List Val}
    {fname : String} {fn : FnDef} {ty : CTy}
    (kept : GlobalsKept 0 m0 m)
    (hfn : linked.fns fname = some fn)
    (hproto : linked.fnProtos fname = some (.void, [.ptr ty], false))
    (hparams : fn.params = [{ name := "frame", ty := .ptr ty }])
    (hret : fn.retTy = .void)
    (hvar : fn.variadic = false)
    (hbody : fn.body = .block [.expr (.cast .void (.var "frame"))])
    (hlen : args.length = 1)
    (hty : ∀ t a, (t, a) ∈ ([CTy.ptr ty]).zip args → ValHasCTy t a)
    (hne : fname ≠ "nghttp2_version") :
    ∃ s, callState linked versionEnv m os fname args = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        (fname = "nghttp2_version" → rv = .null ∨ ∃ b t,
          (linked.fnStatics fname ++ linked.globalEnv).lookup "version" = some (b, t) ∧ rv = .ptr b 0) ∧
        ValHasCTy .void rv ∧
        True ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept 0 m0 m' := by
  rcases args with _ | ⟨frame, _ | _⟩ <;> try cases hlen
  have hTy : ValHasCTy (.ptr ty) frame := hty (.ptr ty) frame (by simp)
  have hcall : ∃ s, callState linked versionEnv m os fname [frame] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fname (.fnPtr .void [.ptr ty] false)
      [(frame, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs
    exact stepDet_callArg_done
  have hco : coerceCallArgs m [.ptr ty] false [(frame, .void)] = some [frame] := by
    have hc := castVal_ptr_of_valHasCTy m hTy
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, hc]
  have hpreSt : PCMSt m ((noopPtrSpec ty).pre frame [frame]) (frameHalfPCM m (writes [])) :=
    (of_frameHalf_emp (allowed := writes []) m).intro_pure_left ⟨rfl, hTy⟩
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fname (noopPtrSpec ty) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨hparams ▸ rfl, hvar, hret⟩
      (fun i => noop_ptr_body hparams hret hbody (n := i)) n
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
    exact ⟨hsQ, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn (hbody ▸ rfl)
      (fun _ _ => rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hfrN : FramePreserved m m' (fun _ => False) :=
    ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
     fun k blk' hnone hsome _ => hfr.2 k blk' hnone hsome (by simp [writes])⟩
  exact ⟨fun h => absurd h hne, rfl, trivial, hfrN, globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 3. `nghttp2_frame_priority_len` & `nghttp2_frame_headers_payload_nv_offset` -/

private abbrev priorityLenSpec : PCMFnSpec where
  paramTys := [u8Td]
  retTy := sizeTd
  ghost := BitVec 8
  pre g args := ⌜args = [.int .u8 g]⌝ ∗ pemp
  post g _ rv := ⌜rv = .int .u64 (if (g.toNat &&& 32) ≠ 0 then 5#64 else 0#64)⌝ ∗ pemp

private theorem priority_len_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hFlagEnv : (prog.fnStatics "nghttp2_frame_priority_len" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_PRIORITY" = none)
    (hFlagEnum : enumConst? prog.tags "NGHTTP2_FLAG_PRIORITY" = some 32) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_frame_priority_len"
      frameTU_fn_nghttp2_frame_priority_len priorityLenSpec := by
  refine PCMBodyValid.enter_explicit
    [{ name := "flags", ty := u8Td }] sizeTd
    frameTU_fn_nghttp2_frame_priority_len.body
    priorityLenSpec.pre priorityLenSpec.post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 u8Td (.int .u8 g) ∗ pemp) F :=
    hSt.conseq (by pcm_cancel)
  have hParam : (("flags", b1, u8Td) ::
      (prog.fnStatics "nghttp2_frame_priority_len" ++ prog.globalEnv)).lookup "flags" = some (b1, u8Td) := rfl
  have hFlagLookup : (("flags", b1, u8Td) ::
      (prog.fnStatics "nghttp2_frame_priority_len" ++ prog.globalEnv)).lookup "NGHTTP2_FLAG_PRIORITY" = none := by
    simp [List.lookup, hFlagEnv]
  have hRd : readVal prog.tags m0 b1 0 u8Td = some (.int .u8 g) :=
    PCMSt.read_stackSlot (ty := u8Td) (lty := u8Td) rfl hSt0
  have hBitAnd : evalIntBinary .bitAnd (.int .u8 g) (ofIntCast .i32 32) =
      some (.int .i32 (BitVec.ofInt 32 (g.toNat : Int) &&& BitVec.ofInt 32 32), .int .i32) := rfl
  have hAndVal : (BitVec.ofInt 32 (g.toNat : Int) &&& BitVec.ofInt 32 32).toNat = g.toNat &&& 32 := by
    have hlt : g.toNat < 256 := g.isLt
    simp only [BitVec.toNat_and, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    rw [show (BitVec.ofInt 32 32).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  dsimp only [frameTU_fn_nghttp2_frame_priority_len]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRd, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hFlagLookup, hFlagEnum]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hBitAnd]; rfl) ?_
  by_cases hnz : (g.toNat &&& 32) ≠ 0
  · have htr : isTruthy (.int .i32 (BitVec.ofInt 32 (g.toNat : Int) &&& BitVec.ofInt 32 32)) = some true := by
      change some ((BitVec.ofInt 32 (g.toNat : Int) &&& BitVec.ofInt 32 32).toNat != 0) = some true
      rw [hAndVal]; simp [hnz]
    refine WP.of_det (by unfold stepDet; simp only [Option.bind_some]; rw [htr]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det (by
      unfold stepDet
      simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte, Cont.topRetTy, CTy.isVoid,
        unwindReturn, freeStack_nil]; rfl) ?_
    exact hk (.int .u64 5#64) (m0.freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (hSt0.conseq (psep_mono_right (psep_pure_intro_left (by simp [hnz]) (Entails.refl _))))
        PCMSt.freeStack_empty) trivial
  · have hz : (g.toNat &&& 32) = 0 := Classical.not_not.mp hnz
    have htr : isTruthy (.int .i32 (BitVec.ofInt 32 (g.toNat : Int) &&& BitVec.ofInt 32 32)) = some false := by
      change some ((BitVec.ofInt 32 (g.toNat : Int) &&& BitVec.ofInt 32 32).toNat != 0) = some false
      rw [hAndVal]; simp [hz]
    refine WP.of_det (by unfold stepDet; simp only [Option.bind_some]; rw [htr]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det (by
      unfold stepDet
      simp only [Cont.topRetTy, CTy.isVoid, unwindReturn, freeStack_nil]; rfl) ?_
    exact hk (.int .u64 0#64) (m0.freeStack [b1]) os
      (PCMSt.freeStack_step_slot
        (hSt0.conseq (psep_mono_right (psep_pure_intro_left (by simp [hz]) (Entails.refl _))))
        PCMSt.freeStack_empty) trivial

private abbrev headersNvOffsetSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr frameHeadersTy]
  retTy := sizeTd
  ghost := BlockId × Int64 × Nat × BitVec 8
  pre g args :=
    let (b, off, oFl, fl) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt ((Int64.ofInt (off.toInt + (0 : Nat))).toInt + (13 : Nat)) = Int64.ofInt (oFl : Int)⌝ ∗
    PointsTo tags b oFl Frac.half u8Td (.int .u8 fl)
  post g _ rv :=
    let (b, _, oFl, fl) := g
    ⌜rv = .int .u64 (if (fl.toNat &&& 32) ≠ 0 then 5#64 else 0#64)⌝ ∗
    PointsTo tags b oFl Frac.half u8Td (.int .u8 fl)

private theorem headers_nv_offset_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflHd : fieldLayout? prog.tags frameHeadersTy "hd" = some (0, frameHdTy))
    (hflFlags : fieldLayout? prog.tags frameHdTy "flags" = some (13, u8Td))
    (hPLValid : ∀ i ≤ n, PCMFnValid prog cfg ng2ExtNoAlloc i "nghttp2_frame_priority_len" priorityLenSpec)
    (hPLEnv : (prog.fnStatics "nghttp2_frame_headers_payload_nv_offset" ++ prog.globalEnv).lookup "nghttp2_frame_priority_len" = none)
    (hPLEnum : enumConst? prog.tags "nghttp2_frame_priority_len" = none)
    (hPLProto : prog.fnProtos "nghttp2_frame_priority_len" = some (sizeTd, [u8Td], false)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_frame_headers_payload_nv_offset"
      frameTU_fn_nghttp2_frame_headers_payload_nv_offset (headersNvOffsetSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "frame", ty := .ptr frameHeadersTy }] sizeTd
    frameTU_fn_nghttp2_frame_headers_payload_nv_offset.body
    (headersNvOffsetSpec prog.tags).pre (headersNvOffsetSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oFl, fl⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots] at hSt ⊢
  obtain ⟨⟨hargs, hadd13⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hSt0 : PCMSt m0 (StackSlot prog.tags b1 (.ptr frameHeadersTy) (.ptr b off) ∗
      PointsTo prog.tags b oFl Frac.half u8Td (.int .u8 fl)) F :=
    hSt.conseq (psep_mono_left (psep_emp_right _).mp)
  have hParam : (("frame", b1, .ptr frameHeadersTy) ::
      (prog.fnStatics "nghttp2_frame_headers_payload_nv_offset" ++ prog.globalEnv)).lookup "frame" =
      some (b1, .ptr frameHeadersTy) := rfl
  have hPLLookup : (("frame", b1, .ptr frameHeadersTy) ::
      (prog.fnStatics "nghttp2_frame_headers_payload_nv_offset" ++ prog.globalEnv)).lookup "nghttp2_frame_priority_len" = none := by
    simp [List.lookup, hPLEnv]
  have hRdParam : readVal prog.tags m0 b1 0 (.ptr frameHeadersTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr frameHeadersTy) (lty := .ptr frameHeadersTy) rfl hSt0
  have hRdFl : readVal prog.tags m0 b (Int64.ofInt (oFl : Int)) u8Td = some (.int .u8 fl) :=
    PCMSt.readVal (hSt0.drop_left.conseq (psep_emp_right _).mpr)
  dsimp only [frameTU_fn_nghttp2_frame_headers_payload_nv_offset]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hPLLookup, hPLEnum, hPLProto]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdParam, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflHd, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hflFlags, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
      hadd13, hRdFl, bind, Option.bind_some]; rfl) ?_
  have hcoPL : coerceCallArgs m0 [u8Td] false [(.int .u8 fl, u8Td.decay)] = some [.int .u8 fl] := by
    have hc : castVal m0 u8Td (.int .u8 fl) = some (.int .u8 fl) := castVal_int_self m0 u8Td .u8 rfl fl
    simp [coerceCallArgs, hc]
  have hStPre : PCMSt m0 (priorityLenSpec.pre fl [.int .u8 fl] ∗
      (StackSlot prog.tags b1 (.ptr frameHeadersTy) (.ptr b off) ∗
       PointsTo prog.tags b oFl Frac.half u8Td (.int .u8 fl))) F :=
    (hSt0.conseq (psep_emp_left _).mpr).conseq (psep_mono_left (psep_pure_intro_left rfl (Entails.refl _)))
  refine WP.call fl (hd := rfl) (hPLValid n (Nat.le_refl n)) rfl hcoPL hStPre trivial ?_
  intro rv m1 os1 hs1 _
  have hs1a : PCMSt m1 (⌜rv = .int .u64 (if (fl.toNat &&& 32) ≠ 0 then 5#64 else 0#64)⌝ ∗
      (pemp ∗ (StackSlot prog.tags b1 (.ptr frameHeadersTy) (.ptr b off) ∗
        PointsTo prog.tags b oFl Frac.half u8Td (.int .u8 fl)))) F := hs1.conseq (psep_assoc _ _ _).mp
  obtain ⟨hrv, hs1'⟩ := hs1a.elim_pure_left
  have hs1'' := hs1'.conseq (psep_emp_left _).mp
  subst hrv
  refine WP.of_det (by
    unfold stepDet
    simp only [List.isEmpty, ↓reduceIte, Cont.topRetTy, CTy.isVoid, Option.bind_some, Option.map_some,
      castVal_int_self m1 sizeTd .u64 rfl, unwindReturn]; rfl) ?_
  rw [freeStack_nil]
  exact hk _ (m1.freeStack [b1]) os1
    (PCMSt.freeStack_step_slot
      (hs1''.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
      PCMSt.freeStack_empty) trivial

/-! ## 4. `nghttp2_frame_trail_padlen` -/

private def trailPadlenZeroSpec : PCMFnSpec where
  paramTys := [.ptr frameUnionTy, sizeTd]
  retTy := sizeTd
  ghost := Val
  pre g args := ⌜args = [g, .int .u64 0#64] ∧ ValHasCTy (.ptr frameUnionTy) g⌝ ∗ pemp
  post _ _ rv := ⌜rv = .int .u64 0#64⌝ ∗ pemp

private theorem trail_padlen_zero_body {prog : Prog} {cfg : PointerConfig} {n : Nat} :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_frame_trail_padlen"
      frameTU_fn_nghttp2_frame_trail_padlen trailPadlenZeroSpec := by
  refine PCMBodyValid.enter_explicit
    [{ name := "frame", ty := .ptr frameUnionTy }, { name := "padlen", ty := sizeTd }] sizeTd
    frameTU_fn_nghttp2_frame_trail_padlen.body
    trailPadlenZeroSpec.pre trailPadlenZeroSpec.post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, trailPadlenZeroSpec] at hSt ⊢
  obtain ⟨⟨hargs, _⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 hrest; injection hrest with ha2; subst a1 a2
  have hSt0 : PCMSt m0 (StackSlot prog.tags b2 sizeTd (.int .u64 0#64) ∗
      StackSlot prog.tags b1 (.ptr frameUnionTy) g ∗ pemp) F := hSt.conseq (by pcm_cancel)
  have hPP : (("padlen", b2, sizeTd) :: ("frame", b1, .ptr frameUnionTy) ::
      (prog.fnStatics "nghttp2_frame_trail_padlen" ++ prog.globalEnv)).lookup "padlen" = some (b2, sizeTd) := rfl
  have hRdP : readVal prog.tags m0 b2 0 sizeTd = some (.int .u64 0#64) :=
    PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt0
  dsimp only [frameTU_fn_nghttp2_frame_trail_padlen]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPP, hRdP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det (by
    unfold stepDet
    simp only [List.isEmpty, ↓reduceIte, Cont.topRetTy, CTy.isVoid, Option.bind_some,
      unwindReturn, freeStack_nil]; rfl) ?_
  exact hk (.int .u64 0#64) (m0.freeStack [b2, b1]) os
    (PCMSt.freeStack_step_slot hSt0 fun hs1 =>
      PCMSt.freeStack_step_slot
        (hs1.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial

private def trailPadlenPosSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr frameUnionTy, sizeTd]
  retTy := sizeTd
  ghost := BlockId × Int64 × Nat × BitVec 8 × BitVec 64
  pre g args :=
    let (b, off, oFl, fl, padlen) := g
    ⌜args = [.ptr b off, .int .u64 padlen] ∧ padlen.toNat ≠ 0 ∧
     Int64.ofInt ((Int64.ofInt (off.toInt + (0 : Nat))).toInt + (13 : Nat)) = Int64.ofInt (oFl : Int)⌝ ∗
    PointsTo tags b oFl Frac.half u8Td (.int .u8 fl)
  post g _ rv :=
    let (b, _, oFl, fl, padlen) := g
    ⌜∃ r : BitVec 64, rv = .int .u64 r ∧ r.toNat ≤ padlen.toNat⌝ ∗
    PointsTo tags b oFl Frac.half u8Td (.int .u8 fl)

private theorem trail_padlen_pos_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflHd : fieldLayout? prog.tags frameUnionTy "hd" = some (0, frameHdTy))
    (hflFlags : fieldLayout? prog.tags frameHdTy "flags" = some (13, u8Td))
    (hPadEnv : (prog.fnStatics "nghttp2_frame_trail_padlen" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_PADDED" = none)
    (hPadEnum : enumConst? prog.tags "NGHTTP2_FLAG_PADDED" = some 8) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_frame_trail_padlen"
      frameTU_fn_nghttp2_frame_trail_padlen (trailPadlenPosSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "frame", ty := .ptr frameUnionTy }, { name := "padlen", ty := sizeTd }] sizeTd
    frameTU_fn_nghttp2_frame_trail_padlen.body
    (trailPadlenPosSpec prog.tags).pre (trailPadlenPosSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨b, off, oFl, fl, padlen⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, trailPadlenPosSpec] at hSt ⊢
  obtain ⟨⟨hargs, hnz, hadd13⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 hrest; injection hrest with ha2; subst a1 a2
  have hSt0 : PCMSt m0 (StackSlot prog.tags b2 sizeTd (.int .u64 padlen) ∗
      StackSlot prog.tags b1 (.ptr frameUnionTy) (.ptr b off) ∗
      PointsTo prog.tags b oFl Frac.half u8Td (.int .u8 fl)) F := hSt.conseq (by pcm_cancel)
  have hPP : (("padlen", b2, sizeTd) :: ("frame", b1, .ptr frameUnionTy) ::
      (prog.fnStatics "nghttp2_frame_trail_padlen" ++ prog.globalEnv)).lookup "padlen" = some (b2, sizeTd) := rfl
  have hPF : (("padlen", b2, sizeTd) :: ("frame", b1, .ptr frameUnionTy) ::
      (prog.fnStatics "nghttp2_frame_trail_padlen" ++ prog.globalEnv)).lookup "frame" = some (b1, .ptr frameUnionTy) := rfl
  have hPadLookup : (("padlen", b2, sizeTd) :: ("frame", b1, .ptr frameUnionTy) ::
      (prog.fnStatics "nghttp2_frame_trail_padlen" ++ prog.globalEnv)).lookup "NGHTTP2_FLAG_PADDED" = none := by
    simp [List.lookup, hPadEnv]
  have hRdP : readVal prog.tags m0 b2 0 sizeTd = some (.int .u64 padlen) :=
    PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt0
  have hRdF : readVal prog.tags m0 b1 0 (.ptr frameUnionTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr frameUnionTy) (lty := .ptr frameUnionTy) rfl hSt0.drop_left
  have hRdFl : readVal prog.tags m0 b (Int64.ofInt (oFl : Int)) u8Td = some (.int .u8 fl) :=
    PCMSt.readVal (hSt0.drop_left.drop_left.conseq (psep_emp_right _).mpr)
  have hEq0 : evalIntBinary .eq (.int .u64 padlen) (ofIntCast .i32 0) = some (.int .i32 0#32, .int .i32) := by
    rw [evalIntBinary_eq_u64_zero padlen]; simp [hnz]
  dsimp only [frameTU_fn_nghttp2_frame_trail_padlen]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPP, hRdP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hEq0]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPP, hRdP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPF, hRdF, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflHd, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hflFlags, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
      hadd13, hRdFl, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hPadLookup, hPadEnum]; rfl) ?_
  have hAnd : evalIntBinary .bitAnd (.int .u8 fl) (ofIntCast .i32 8) =
      some (.int .i32 (BitVec.ofInt 32 (fl.toNat : Int) &&& BitVec.ofInt 32 8), .int .i32) := rfl
  refine WP.of_exprPure (by
    unfold stepExprPure applyBinary
    simp only [CTy.isPtr, CTy.unqual, hAnd]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hAndVal : (BitVec.ofInt 32 (fl.toNat : Int) &&& BitVec.ofInt 32 8).toInt = (fl.toNat &&& 8 : Nat) := by
    have hlt : fl.toNat < 256 := fl.isLt
    have hnat : (BitVec.ofInt 32 (fl.toNat : Int) &&& BitVec.ofInt 32 8).toNat = fl.toNat &&& 8 := by
      simp only [BitVec.toNat_and, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      rw [show (BitVec.ofInt 32 8).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hle : fl.toNat &&& 8 ≤ 8 := Nat.and_le_right
    rw [BitVec.toInt_eq_toNat_cond, hnat]
    have hlt2 : 2 * (fl.toNat &&& 8) < 2 ^ 32 := by omega
    simp [hlt2]
  by_cases hgt : 0 < fl.toNat &&& 8
  · have hGt : evalIntBinary .gt (.int .i32 (BitVec.ofInt 32 (fl.toNat : Int) &&& BitVec.ofInt 32 8))
        (ofIntCast .i32 0) = some (.int .i32 1#32, .int .i32) := by
      change some (Val.int .i32 (if cmpOrd .gt (BitVec.ofInt 32 (BitVec.ofInt 32 (fl.toNat : Int) &&& BitVec.ofInt 32 8).toInt).toInt
        (BitVec.ofInt 32 0).toInt then 1#32 else 0#32), CTy.int .i32) = _
      rw [bv32_ofInt_toInt, hAndVal, show (BitVec.ofInt 32 0).toInt = 0 from rfl]
      simp [cmpOrd, hgt]
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hGt]; rfl) ?_
    have hSub : evalIntBinary .sub (.int .u64 padlen) (.int .i32 1#32) =
        some (.int .u64 (BitVec.ofInt 64 ((padlen.toNat : Int) - 1)), .int .u64) := by
      change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (padlen.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 64 (1#32 : BitVec 32).toInt).toNat : Int))), CTy.int .u64) = _
      rw [bv64_ofInt_toNat, show ((BitVec.ofInt 64 (1#32 : BitVec 32).toInt).toNat : Int) = 1 from rfl]
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hSub]; rfl) ?_
    refine WP.of_det (by
      unfold stepDet
      simp only [Cont.topRetTy, CTy.isVoid, Option.bind_some, Option.map_some,
        castVal_int_self m0 sizeTd .u64 rfl (BitVec.ofInt 64 ((padlen.toNat : Int) - 1)),
        unwindReturn, freeStack_nil]; rfl) ?_
    have hle : (BitVec.ofInt 64 ((padlen.toNat : Int) - 1)).toNat ≤ padlen.toNat := by
      have h1 : (padlen.toNat : Int) - 1 = ((padlen.toNat - 1 : Nat) : Int) := by omega
      rw [h1, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      have := padlen.isLt
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact hk _ (m0.freeStack [b2, b1]) os
      (PCMSt.freeStack_step_slot hSt0 fun hs1 =>
        PCMSt.freeStack_step_slot
          (hs1.conseq (psep_mono_right (psep_pure_intro_left ⟨_, rfl, hle⟩ (Entails.refl _))))
          PCMSt.freeStack_empty) trivial
  · have hGt : evalIntBinary .gt (.int .i32 (BitVec.ofInt 32 (fl.toNat : Int) &&& BitVec.ofInt 32 8))
        (ofIntCast .i32 0) = some (.int .i32 0#32, .int .i32) := by
      change some (Val.int .i32 (if cmpOrd .gt (BitVec.ofInt 32 (BitVec.ofInt 32 (fl.toNat : Int) &&& BitVec.ofInt 32 8).toInt).toInt
        (BitVec.ofInt 32 0).toInt then 1#32 else 0#32), CTy.int .i32) = _
      rw [bv32_ofInt_toInt, hAndVal, show (BitVec.ofInt 32 0).toInt = 0 from rfl]
      simp [cmpOrd, hgt]
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hGt]; rfl) ?_
    have hSub : evalIntBinary .sub (.int .u64 padlen) (.int .i32 0#32) =
        some (.int .u64 padlen, .int .u64) := by
      change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (padlen.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 64 (0#32 : BitVec 32).toInt).toNat : Int))), CTy.int .u64) = _
      rw [bv64_ofInt_toNat, show ((BitVec.ofInt 64 (0#32 : BitVec 32).toInt).toNat : Int) = 0 from rfl,
        Int.sub_zero, bv64_ofInt_toNat]
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hSub]; rfl) ?_
    refine WP.of_det (by
      unfold stepDet
      simp only [Cont.topRetTy, CTy.isVoid, Option.bind_some, Option.map_some,
        castVal_int_self m0 sizeTd .u64 rfl padlen, unwindReturn, freeStack_nil]; rfl) ?_
    exact hk _ (m0.freeStack [b2, b1]) os
      (PCMSt.freeStack_step_slot hSt0 fun hs1 =>
        PCMSt.freeStack_step_slot
          (hs1.conseq (psep_mono_right (psep_pure_intro_left ⟨padlen, rfl, Nat.le_refl _⟩ (Entails.refl _))))
          PCMSt.freeStack_empty) trivial

/-! ## 5. `nghttp2_frame_unpack_settings_payload` -/

private def unpackSettingsSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr frameSettingsTy, .ptr settingsEntryTy, sizeTd]
  retTy := .void
  ghost := BlockId × Nat × Val × BitVec 64
  pre g args :=
    let (b, o, iv, niv) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), iv, .int .u64 niv] ∧
     ValHasCTy (.ptr settingsEntryTy) iv ∧ o + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags b (o + 16) sizeTd ∗
    PointsToAny tags b (o + 24) (.ptr settingsEntryTy)
  post g _ rv :=
    let (b, o, iv, niv) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b (o + 16) sizeTd (.int .u64 niv) ∗
    PointsToRW tags b (o + 24) (.ptr settingsEntryTy) iv

private theorem unpack_settings_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflNiv : fieldLayout? prog.tags frameSettingsTy "niv" = some (16, sizeTd))
    (hflIv : fieldLayout? prog.tags frameSettingsTy "iv" = some (24, .ptr settingsEntryTy)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_frame_unpack_settings_payload"
      frameTU_fn_nghttp2_frame_unpack_settings_payload (unpackSettingsSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "frame", ty := .ptr frameSettingsTy },
     { name := "iv", ty := .ptr settingsEntryTy },
     { name := "niv", ty := sizeTd }] .void
    frameTU_fn_nghttp2_frame_unpack_settings_payload.body
    (unpackSettingsSpec prog.tags).pre (unpackSettingsSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, iv, niv⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, unpackSettingsSpec] at hSt ⊢
  obtain ⟨⟨hargs, hIvTy, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 hr1; injection hr1 with ha2 hr2; injection hr2 with ha3; subst a1 a2 a3
  have hSt0 : PCMSt m0 (StackSlot prog.tags b3 sizeTd (.int .u64 niv) ∗
      StackSlot prog.tags b2 (.ptr settingsEntryTy) iv ∗
      StackSlot prog.tags b1 (.ptr frameSettingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToAny prog.tags b (o + 16) sizeTd ∗
      PointsToAny prog.tags b (o + 24) (.ptr settingsEntryTy)) F := hSt.conseq (by pcm_cancel)
  have hPF : (("niv", b3, sizeTd) :: ("iv", b2, .ptr settingsEntryTy) :: ("frame", b1, .ptr frameSettingsTy) ::
      (prog.fnStatics "nghttp2_frame_unpack_settings_payload" ++ prog.globalEnv)).lookup "frame" =
      some (b1, .ptr frameSettingsTy) := rfl
  have hPIv : (("niv", b3, sizeTd) :: ("iv", b2, .ptr settingsEntryTy) :: ("frame", b1, .ptr frameSettingsTy) ::
      (prog.fnStatics "nghttp2_frame_unpack_settings_payload" ++ prog.globalEnv)).lookup "iv" =
      some (b2, .ptr settingsEntryTy) := rfl
  have hPNiv : (("niv", b3, sizeTd) :: ("iv", b2, .ptr settingsEntryTy) :: ("frame", b1, .ptr frameSettingsTy) ::
      (prog.fnStatics "nghttp2_frame_unpack_settings_payload" ++ prog.globalEnv)).lookup "niv" =
      some (b3, sizeTd) := rfl
  have hoInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
    have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
  have hadd16 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (16 : Nat)) = Int64.ofInt ((o + 16 : Nat) : Int) := by
    rw [hoInt]; push_cast; rfl
  have hadd24 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (24 : Nat)) = Int64.ofInt ((o + 24 : Nat) : Int) := by
    rw [hoInt]; push_cast; rfl
  obtain ⟨_, hIvEnc⟩ := encodeTyped?_ptr_exists hIvTy
  have hIvCast : ∀ m, castVal m (.ptr settingsEntryTy) iv = some iv := fun m => castVal_ptr_of_valHasCTy m hIvTy
  have hRdF0 : readVal prog.tags m0 b1 0 (.ptr frameSettingsTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr frameSettingsTy) (lty := .ptr frameSettingsTy) rfl hSt0.drop_left.drop_left
  have hRdIv0 : readVal prog.tags m0 b2 0 (.ptr settingsEntryTy) = some iv :=
    PCMSt.read_stackSlot (ty := .ptr settingsEntryTy) (lty := .ptr settingsEntryTy) rfl hSt0.drop_left
  dsimp only [frameTU_fn_nghttp2_frame_unpack_settings_payload]
  -- Stmt 1: frame->iv = iv;
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPF, hRdF0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflIv, hadd24, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPIv, hRdIv0, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have hSt0Iv : PCMSt m0 (PointsToAny prog.tags b (o + 24) (.ptr settingsEntryTy) ∗
      (StackSlot prog.tags b3 sizeTd (.int .u64 niv) ∗
       StackSlot prog.tags b2 (.ptr settingsEntryTy) iv ∗
       StackSlot prog.tags b1 (.ptr frameSettingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToAny prog.tags b (o + 16) sizeTd)) F := hSt0.conseq (by pcm_cancel)
  obtain ⟨m1, hwr1, hSt1'⟩ := PCMSt.writePointsToAny hSt0Iv
    (lty := .ptr settingsEntryTy) (v' := iv) rfl rfl hIvEnc
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? (.ptr settingsEntryTy) = some .ptr) (hIvCast m0) hwr1]; rfl) ?_
  refine WP.of_det stepDet_discard_rval ?_
  refine WP.of_det rfl ?_
  -- Stmt 2: frame->niv = niv;
  have hRdF1 : readVal prog.tags m1 b1 0 (.ptr frameSettingsTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr frameSettingsTy) (lty := .ptr frameSettingsTy) rfl hSt1'.drop_left.drop_left.drop_left
  have hRdNiv1 : readVal prog.tags m1 b3 0 sizeTd = some (.int .u64 niv) :=
    PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt1'.drop_left
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPF, hRdF1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflNiv, hadd16, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPNiv, hRdNiv1, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have hSt1Niv : PCMSt m1 (PointsToAny prog.tags b (o + 16) sizeTd ∗
      (StackSlot prog.tags b3 sizeTd (.int .u64 niv) ∗
       StackSlot prog.tags b2 (.ptr settingsEntryTy) iv ∗
       StackSlot prog.tags b1 (.ptr frameSettingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToRW prog.tags b (o + 24) (.ptr settingsEntryTy) iv)) F := hSt1'.conseq (by pcm_cancel)
  obtain ⟨m2, hwr2, hSt2'⟩ := PCMSt.writePointsToAny hSt1Niv
    (lty := sizeTd) (v' := .int .u64 niv) rfl rfl (by rfl)
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? sizeTd = some (.int .u64))
        (castVal_int_self m1 sizeTd .u64 rfl niv) hwr2]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m2]
  have hStEnd : PCMSt m2 (StackSlot prog.tags b3 sizeTd (.int .u64 niv) ∗
      StackSlot prog.tags b2 (.ptr settingsEntryTy) iv ∗
      StackSlot prog.tags b1 (.ptr frameSettingsTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (PointsToRW prog.tags b (o + 16) sizeTd (.int .u64 niv) ∗
       PointsToRW prog.tags b (o + 24) (.ptr settingsEntryTy) iv)) F := hSt2'.conseq (by pcm_cancel)
  exact hk .void (m2.freeStack [b3, b2, b1]) os
    (PCMSt.freeStack_step_slot hStEnd fun hs1 =>
      PCMSt.freeStack_step_slot hs1 fun hs2 =>
        PCMSt.freeStack_step_slot
          (hs2.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
          PCMSt.freeStack_empty) trivial

/-! ## 6. `nghttp2_frame_unpack_ping_payload` -/

private def unpackPingSpec : PCMFnSpec where
  paramTys := [.ptr framePingTy, .ptr (.const_ u8Td)]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × List MemByte × BlockId × Nat × BlockMeta × List MemByte
  pre g args :=
    let (bf, of_, bmf, oldBs, bp, op, bmp, srcBs) := g
    ⌜args = [.ptr bf (Int64.ofInt (of_ : Int)), .ptr bp (Int64.ofInt (op : Int))] ∧
     bmf.perm = .rw ∧ oldBs.length = 8 ∧ srcBs.length = 8 ∧
     of_ + 24 < ptrDiffLimit ∧ op + 8 < ptrDiffLimit ∧
     Libc.ptrDisjointOrEq bf (Int64.ofInt ((of_ + 16 : Nat) : Int)) bp (Int64.ofInt (op : Int)) 8 = true⌝ ∗
    BlockInfo bf bmf ∗ PointsToRaw bf (of_ + 16) Frac.full oldBs ∗
    BlockInfo bp bmp ∗ PointsToRaw bp op Frac.half srcBs
  post g _ rv :=
    let (bf, of_, bmf, _, bp, op, bmp, srcBs) := g
    ⌜rv = .void⌝ ∗
    BlockInfo bf bmf ∗ PointsToRaw bf (of_ + 16) Frac.full srcBs ∗
    BlockInfo bp bmp ∗ PointsToRaw bp op Frac.half srcBs

private theorem unpack_ping_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hflOpq : fieldLayout? prog.tags framePingTy "opaque_data" = some (16, .array u8Td (some 8)))
    (hMc : prog.fns "memcpy" = none)
    (hMcEnum : enumConst? prog.tags "memcpy" = none)
    (hMcEnv : (prog.fnStatics "nghttp2_frame_unpack_ping_payload" ++ prog.globalEnv).lookup "memcpy" = none)
    (hMcProto : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTd], false)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_frame_unpack_ping_payload"
      frameTU_fn_nghttp2_frame_unpack_ping_payload unpackPingSpec := by
  refine PCMBodyValid.enter_explicit
    [{ name := "frame", ty := .ptr framePingTy }, { name := "payload", ty := .ptr (.const_ u8Td) }] .void
    frameTU_fn_nghttp2_frame_unpack_ping_payload.body
    unpackPingSpec.pre unpackPingSpec.post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨bf, of_, bmf, oldBs, bp, op, bmp, srcBs⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, unpackPingSpec] at hSt ⊢
  obtain ⟨⟨hargs, hrw, hlenD, hlenS, hlimF, hlimP, hdisj⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 hr1; injection hr1 with ha2; subst a1 a2
  have hSt0 : PCMSt m0 (StackSlot prog.tags b2 (.ptr (.const_ u8Td)) (.ptr bp (Int64.ofInt (op : Int))) ∗
      StackSlot prog.tags b1 (.ptr framePingTy) (.ptr bf (Int64.ofInt (of_ : Int))) ∗
      BlockInfo bf bmf ∗ PointsToRaw bf (of_ + 16) Frac.full oldBs ∗
      BlockInfo bp bmp ∗ PointsToRaw bp op Frac.half srcBs) F := hSt.conseq (by pcm_cancel)
  have hPF : (("payload", b2, .ptr (.const_ u8Td)) :: ("frame", b1, .ptr framePingTy) ::
      (prog.fnStatics "nghttp2_frame_unpack_ping_payload" ++ prog.globalEnv)).lookup "frame" =
      some (b1, .ptr framePingTy) := rfl
  have hPP : (("payload", b2, .ptr (.const_ u8Td)) :: ("frame", b1, .ptr framePingTy) ::
      (prog.fnStatics "nghttp2_frame_unpack_ping_payload" ++ prog.globalEnv)).lookup "payload" =
      some (b2, .ptr (.const_ u8Td)) := rfl
  have hMcLookup : (("payload", b2, .ptr (.const_ u8Td)) :: ("frame", b1, .ptr framePingTy) ::
      (prog.fnStatics "nghttp2_frame_unpack_ping_payload" ++ prog.globalEnv)).lookup "memcpy" = none := by
    simp [List.lookup, hMcEnv]
  have hRdF : readVal prog.tags m0 b1 0 (.ptr framePingTy) = some (.ptr bf (Int64.ofInt (of_ : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr framePingTy) (lty := .ptr framePingTy) rfl hSt0.drop_left
  have hRdP : readVal prog.tags m0 b2 0 (.ptr (.const_ u8Td)) = some (.ptr bp (Int64.ofInt (op : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ u8Td)) (lty := .ptr (.const_ u8Td)) rfl hSt0
  have hofInt : (Int64.ofInt (of_ : Int)).toInt = (of_ : Int) := by
    have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
  have hadd16 : Int64.ofInt ((Int64.ofInt (of_ : Int)).toInt + (16 : Nat)) = Int64.ofInt ((of_ + 16 : Nat) : Int) := by
    rw [hofInt]; push_cast; rfl
  have hExprTy : exprType? prog.tags (("payload", b2, .ptr (.const_ u8Td)) :: ("frame", b1, .ptr framePingTy) ::
      (prog.fnStatics "nghttp2_frame_unpack_ping_payload" ++ prog.globalEnv)) prog.fnProtos
      (.paren (.arrow (.var "frame") "opaque_data")) = some (.array u8Td (some 8)) := by
    simp only [exprType?, hPF, CTy.decay, CTy.unqual, hflOpq, bind, Option.bind_some, pure, Pure.pure]
  have hSzArr : sizeofTy prog.tags (.array u8Td (some 8)) = 8 := by
    have hu8 : sizeofTy prog.tags u8Td = 1 :=
      sizeofTy_scalar prog.tags (rfl : scalarKind? u8Td = some (.int .u8))
    unfold sizeofTy at hu8 ⊢
    unfold sizeofAux; simp only [hu8]
  dsimp only [frameTU_fn_nghttp2_frame_unpack_ping_payload]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hMcLookup, hMcEnum, hMcProto]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPF, hRdF, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace; simp only [CTy.unqual, hflOpq, hadd16, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPP, hRdP, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  have hStepSz : ∀ {fs' : List ExprFrame},
      stepExprPure prog cfg
        (("payload", b2, .ptr (.const_ u8Td)) :: ("frame", b1, .ptr framePingTy) ::
          (prog.fnStatics "nghttp2_frame_unpack_ping_payload" ++ prog.globalEnv)) m0 []
        (.eval .rval (.sizeOfExpr (.paren (.arrow (.var "frame") "opaque_data"))) fs') =
        some (.ret (.rval (.int .u64 8#64) (.int .u64)) fs', m0, []) := by
    intro fs'; unfold stepExprPure; dsimp only; rw [hExprTy]; simp only [Option.map_some, hSzArr]
  refine WP.of_exprPure hStepSz ?_
  have hStMc : PCMSt m0 (BlockInfo bf bmf ∗ PointsToRaw bf (of_ + 16) Frac.full oldBs ∗
      BlockInfo bp bmp ∗ PointsToRaw bp op Frac.half srcBs ∗
      (StackSlot prog.tags b2 (.ptr (.const_ u8Td)) (.ptr bp (Int64.ofInt (op : Int))) ∗
       StackSlot prog.tags b1 (.ptr framePingTy) (.ptr bf (Int64.ofInt (of_ : Int))))) F :=
    hSt0.conseq (by pcm_cancel)
  have hpos8 : 0 < (8#64 : BitVec 64).toNat := by decide
  refine wp_ext_memcpy_raw hStMc hrw hlenD hlenS hpos8 hdisj hMc rfl ?_
  intro m1 hSt1 _ _
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [freeStack_nil m1]
  have hStEnd : PCMSt m1 (StackSlot prog.tags b2 (.ptr (.const_ u8Td)) (.ptr bp (Int64.ofInt (op : Int))) ∗
      StackSlot prog.tags b1 (.ptr framePingTy) (.ptr bf (Int64.ofInt (of_ : Int))) ∗
      (BlockInfo bf bmf ∗ PointsToRaw bf (of_ + 16) Frac.full srcBs ∗
       BlockInfo bp bmp ∗ PointsToRaw bp op Frac.half srcBs)) F := hSt1.conseq (by pcm_cancel)
  exact hk .void (m1.freeStack [b2, b1]) os
    (PCMSt.freeStack_step_slot hStEnd fun hs1 =>
      PCMSt.freeStack_step_slot
        (hs1.conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
        PCMSt.freeStack_empty) trivial

/-! ## 7. `bytes_compar` (static) & `nghttp2_nv_compare_name` -/

private theorem bytes_compar_exec {prog : Prog} {cfg : PointerConfig} {n : Nat}
    {ba bb : BlockId} {oa ob : Nat} {bma bmb : BlockMeta}
    {raw1 raw2 : List MemByte} {bs1 bs2 : List UInt8} {l1 l2 : BitVec 64}
    {b1 b2 b3 b4 : BlockId} {m0 : Mem} {os : OSState}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hMc : prog.fns "memcmp" = none)
    (hMcEnum : enumConst? prog.tags "memcmp" = none)
    (hMcEnv : (prog.fnStatics "bytes_compar" ++ prog.globalEnv).lookup "memcmp" = none)
    (hMcProto : prog.fnProtos "memcmp" = some (.int .i32, [.ptr (.const_ .void), .ptr (.const_ .void), sizeTd], false))
    (hlen1 : raw1.length = min l1.toNat l2.toNat) (hlen2 : raw2.length = min l1.toNat l2.toNat)
    (hcon1 : Libc.allConcreteBytes raw1 = some bs1) (hcon2 : Libc.allConcreteBytes raw2 = some bs2)
    (hlo1 : oa ≤ bma.size) (hlo2 : ob ≤ bmb.size)
    (hliveA0 : (m0.blocks ba).isSome) (hliveB0 : (m0.blocks bb).isSome)
    (hSt0 : PCMSt m0 (StackSlot prog.tags b4 sizeTd (.int .u64 l2) ∗
      StackSlot prog.tags b3 (.ptr (.const_ u8Td)) (.ptr bb (Int64.ofInt (ob : Int))) ∗
      StackSlot prog.tags b2 sizeTd (.int .u64 l1) ∗
      StackSlot prog.tags b1 (.ptr (.const_ u8Td)) (.ptr ba (Int64.ofInt (oa : Int))) ∗
      BlockInfo ba bma ∗ PointsToRaw ba oa frac16 raw1 ∗
      BlockInfo bb bmb ∗ PointsToRaw bb ob frac16 raw2 ∗ R) F)
    (hk : ∀ (rv : Val) (m' : Mem),
      (rv = .int .i32 (-1#32) ∨ rv = .int .i32 0#32 ∨ rv = .int .i32 1#32) →
      PCMSt m' (BlockInfo ba bma ∗ PointsToRaw ba oa frac16 raw1 ∗
        BlockInfo bb bmb ∗ PointsToRaw bb ob frac16 raw2 ∗ R) F →
      WP prog cfg ng2ExtNoAlloc n
        (.running (.expr (.ret (.rval rv (.int .i32)) fs) ctx []) env blks m' os k) Φ) :
    WP prog cfg ng2ExtNoAlloc n
      (.running (.stmt frameTU_fn_bytes_compar.body)
        (("blen", b4, sizeTd) :: ("b", b3, .ptr (.const_ u8Td)) ::
         ("alen", b2, sizeTd) :: ("a", b1, .ptr (.const_ u8Td)) ::
          (prog.fnStatics "bytes_compar" ++ prog.globalEnv))
        [b4, b3, b2, b1] m0 os
        (.callFrame env blks (.int .i32) frameTU_fn_bytes_compar.body fs ctx k)) Φ := by
  dsimp only [frameTU_fn_bytes_compar]
  -- Stmt 1: int rv;
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine localDecl_none_pcm_live rfl (rfl : scalarKind? (.int .i32) = some (.int .i32)) rfl hSt0 ?_
  intro bRv m1 hLive1 hSt1
  have hliveA : (m1.blocks ba).isSome := hLive1 ba hliveA0
  have hliveB : (m1.blocks bb).isSome := hLive1 bb hliveB0
  have hPRv : (("rv", bRv, .int .i32) :: ("blen", b4, sizeTd) :: ("b", b3, .ptr (.const_ u8Td)) ::
      ("alen", b2, sizeTd) :: ("a", b1, .ptr (.const_ u8Td)) ::
      (prog.fnStatics "bytes_compar" ++ prog.globalEnv)).lookup "rv" = some (bRv, .int .i32) := rfl
  have hPA : (("rv", bRv, .int .i32) :: ("blen", b4, sizeTd) :: ("b", b3, .ptr (.const_ u8Td)) ::
      ("alen", b2, sizeTd) :: ("a", b1, .ptr (.const_ u8Td)) ::
      (prog.fnStatics "bytes_compar" ++ prog.globalEnv)).lookup "a" = some (b1, .ptr (.const_ u8Td)) := rfl
  have hPAl : (("rv", bRv, .int .i32) :: ("blen", b4, sizeTd) :: ("b", b3, .ptr (.const_ u8Td)) ::
      ("alen", b2, sizeTd) :: ("a", b1, .ptr (.const_ u8Td)) ::
      (prog.fnStatics "bytes_compar" ++ prog.globalEnv)).lookup "alen" = some (b2, sizeTd) := rfl
  have hPB : (("rv", bRv, .int .i32) :: ("blen", b4, sizeTd) :: ("b", b3, .ptr (.const_ u8Td)) ::
      ("alen", b2, sizeTd) :: ("a", b1, .ptr (.const_ u8Td)) ::
      (prog.fnStatics "bytes_compar" ++ prog.globalEnv)).lookup "b" = some (b3, .ptr (.const_ u8Td)) := rfl
  have hPBl : (("rv", bRv, .int .i32) :: ("blen", b4, sizeTd) :: ("b", b3, .ptr (.const_ u8Td)) ::
      ("alen", b2, sizeTd) :: ("a", b1, .ptr (.const_ u8Td)) ::
      (prog.fnStatics "bytes_compar" ++ prog.globalEnv)).lookup "blen" = some (b4, sizeTd) := rfl
  have hMcLookup : (("rv", bRv, .int .i32) :: ("blen", b4, sizeTd) :: ("b", b3, .ptr (.const_ u8Td)) ::
      ("alen", b2, sizeTd) :: ("a", b1, .ptr (.const_ u8Td)) ::
      (prog.fnStatics "bytes_compar" ++ prog.globalEnv)).lookup "memcmp" = none := by
    simp [List.lookup, hMcEnv]
  have hRdBl : readVal prog.tags m1 b4 0 sizeTd = some (.int .u64 l2) :=
    PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt1.drop_left
  have hRdB : readVal prog.tags m1 b3 0 (.ptr (.const_ u8Td)) = some (.ptr bb (Int64.ofInt (ob : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ u8Td)) (lty := .ptr (.const_ u8Td)) rfl hSt1.drop_left.drop_left
  have hRdAl : readVal prog.tags m1 b2 0 sizeTd = some (.int .u64 l1) :=
    PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt1.drop_left.drop_left.drop_left
  have hRdA : readVal prog.tags m1 b1 0 (.ptr (.const_ u8Td)) = some (.ptr ba (Int64.ofInt (oa : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ u8Td)) (lty := .ptr (.const_ u8Td)) rfl hSt1.drop_left.drop_left.drop_left.drop_left
  let mcVal : BitVec 32 := BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt
  have hmcCases : mcVal = -1#32 ∨ mcVal = 0#32 ∨ mcVal = 1#32 := by
    rcases memcmpBytes_range bs1 bs2 with h | h | h
    · exact Or.inl (by dsimp only [mcVal]; rw [h]; rfl)
    · exact Or.inr (Or.inl (by dsimp only [mcVal]; rw [h]; rfl))
    · exact Or.inr (Or.inr (by dsimp only [mcVal]; rw [h]; rfl))
  have hEqCmp : evalIntBinary .eq (.int .u64 l1) (.int .u64 l2) =
      some (.int .i32 (if l1.toNat == l2.toNat then 1#32 else 0#32), .int .i32) := by
    change some (Val.int .i32 (if cmpOrd .eq ((BitVec.ofInt 64 (l1.toNat : Int)).toNat : Int)
      ((BitVec.ofInt 64 (l2.toNat : Int)).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
    rw [bv64_ofInt_toNat, bv64_ofInt_toNat]; simp only [cmpOrd]
    by_cases h : l1.toNat = l2.toNat <;> simp [h, Int.ofNat_inj]
  have hLtCmp : evalIntBinary .lt (.int .u64 l1) (.int .u64 l2) =
      some (.int .i32 (if l1.toNat < l2.toNat then 1#32 else 0#32), .int .i32) := by
    change some (Val.int .i32 (if cmpOrd .lt ((BitVec.ofInt 64 (l1.toNat : Int)).toNat : Int)
      ((BitVec.ofInt 64 (l2.toNat : Int)).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
    rw [bv64_ofInt_toNat, bv64_ofInt_toNat]; simp only [cmpOrd]
    by_cases h : l1.toNat < l2.toNat <;> simp [h]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  -- Stmt 2: if (alen == blen) { return memcmp(a, b, alen); }
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPAl, hRdAl, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPBl, hRdBl, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hEqCmp]; rfl) ?_
  have hStMc : PCMSt m1 (BlockInfo ba bma ∗ PointsToRaw ba oa frac16 raw1 ∗
      BlockInfo bb bmb ∗ PointsToRaw bb ob frac16 raw2 ∗
      (StackSlotUninit prog.tags bRv (.int .i32) ∗
       StackSlot prog.tags b4 sizeTd (.int .u64 l2) ∗
       StackSlot prog.tags b3 (.ptr (.const_ u8Td)) (.ptr bb (Int64.ofInt (ob : Int))) ∗
       StackSlot prog.tags b2 sizeTd (.int .u64 l1) ∗
       StackSlot prog.tags b1 (.ptr (.const_ u8Td)) (.ptr ba (Int64.ofInt (oa : Int))) ∗ R)) F :=
    hSt1.conseq (by pcm_cancel)
  by_cases hEq : l1.toNat = l2.toNat
  · simp only [hEq, beq_self_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hMcLookup, hMcEnum, hMcProto]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPA, hRdA, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPB, hRdB, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPAl, hRdAl, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine wp_ext_memcmp_raw hStMc (by omega) (by omega) hcon1 hcon2 hlo1 hlo2 hliveA hliveB hMc rfl ?_
    refine WP.of_det (by
      unfold stepDet
      simp only [List.isEmpty, ↓reduceIte, Cont.topRetTy, CTy.isVoid, Option.bind_some, Option.map_some,
        castVal_int_self m1 (.int .i32) .i32 rfl (BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt),
        unwindReturn, freeStack_nil]; rfl) ?_
    have hPost : Val.int .i32 mcVal = .int .i32 (-1#32) ∨ Val.int .i32 mcVal = .int .i32 0#32 ∨
        Val.int .i32 mcVal = .int .i32 1#32 := by
      rcases hmcCases with h | h | h <;> simp [h]
    have hs1 := PCMSt.freeStack_step_uninit hSt1 PCMSt.freeStack_empty
    exact hk (.int .i32 mcVal) ((m1.freeStack [bRv]).freeStack [b4, b3, b2, b1]) hPost
      (PCMSt.freeStack_step_slot hs1 fun hs2 =>
        PCMSt.freeStack_step_slot hs2 fun hs3 =>
          PCMSt.freeStack_step_slot hs3 fun hs4 =>
            PCMSt.freeStack_step_slot hs4 PCMSt.freeStack_empty)
  · have hEqF : (l1.toNat == l2.toNat) = false := beq_false_of_ne hEq
    simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    -- Stmt 3: if (alen < blen) { ... }
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPAl, hRdAl, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPBl, hRdBl, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hLtCmp]; rfl) ?_
    by_cases hLt : l1.toNat < l2.toNat
    · simp only [hLt, ↓reduceIte]
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by unfold stepExprPure readPlace; simp only [hPRv]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by unfold stepExprPure; simp only [hMcLookup, hMcEnum, hMcProto]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPA, hRdA, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPB, hRdB, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPAl, hRdAl, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine wp_ext_memcmp_raw hStMc (by omega) (by omega) hcon1 hcon2 hlo1 hlo2 hliveA hliveB hMc rfl ?_
      obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.write_stackSlotUninit hSt1
        (lty := .int .i32) (v' := .int .i32 mcVal) rfl rfl (by rfl)
      have hwpRv : writePlace prog.tags m1 bRv 0 (.int .i32) (.rval (.int .i32 mcVal) (.int .i32)) =
          some (.rval (.int .i32 mcVal) (.int .i32), m2) :=
        writePlace_scalar (rfl : scalarKind? (.int .i32) = some (.int .i32))
          (castVal_int_self m1 (.int .i32) .i32 rfl mcVal) hwr2
      refine WP.of_exprPure (by
        unfold stepExprPure
        simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
          assignOpToBin?]; rw [show BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt = mcVal from rfl, hwpRv]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      have hRdRv : readVal prog.tags m2 bRv 0 (.int .i32) = some (.int .i32 mcVal) :=
        PCMSt.read_stackSlot (ty := .int .i32) (lty := .int .i32) rfl hSt2
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPRv, hRdRv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      rcases hmcCases with hmc | hmc | hmc <;> rw [hmc] at hRdRv hSt2 ⊢
      · refine WP.of_exprPure rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hPRv, hRdRv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_det rfl ?_
        rw [freeStack_nil]
        have hs1 := PCMSt.freeStack_step_slot hSt2 PCMSt.freeStack_empty
        exact hk (.int .i32 (-1#32)) ((m2.freeStack [bRv]).freeStack [b4, b3, b2, b1]) (Or.inl rfl)
          (PCMSt.freeStack_step_slot hs1 fun hs2 =>
            PCMSt.freeStack_step_slot hs2 fun hs3 =>
              PCMSt.freeStack_step_slot hs3 fun hs4 =>
                PCMSt.freeStack_step_slot hs4 PCMSt.freeStack_empty)
      · refine WP.of_exprPure rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_exprPure rfl ?_
        refine WP.of_det (by
          unfold stepDet
          simp only [List.isEmpty, ↓reduceIte, Cont.topRetTy, CTy.isVoid, Option.bind_some,
            unwindReturn, freeStack_nil]; rfl) ?_
        have hs1 := PCMSt.freeStack_step_slot hSt2 PCMSt.freeStack_empty
        exact hk (.int .i32 (-1#32)) ((m2.freeStack [bRv]).freeStack [b4, b3, b2, b1]) (Or.inl rfl)
          (PCMSt.freeStack_step_slot hs1 fun hs2 =>
            PCMSt.freeStack_step_slot hs2 fun hs3 =>
              PCMSt.freeStack_step_slot hs3 fun hs4 =>
                PCMSt.freeStack_step_slot hs4 PCMSt.freeStack_empty)
      · refine WP.of_exprPure rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hPRv, hRdRv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_det rfl ?_
        rw [freeStack_nil]
        have hs1 := PCMSt.freeStack_step_slot hSt2 PCMSt.freeStack_empty
        exact hk (.int .i32 1#32) ((m2.freeStack [bRv]).freeStack [b4, b3, b2, b1]) (Or.inr (Or.inr rfl))
          (PCMSt.freeStack_step_slot hs1 fun hs2 =>
            PCMSt.freeStack_step_slot hs2 fun hs3 =>
              PCMSt.freeStack_step_slot hs3 fun hs4 =>
                PCMSt.freeStack_step_slot hs4 PCMSt.freeStack_empty)
    · simp only [hLt, ↓reduceIte]
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      -- Stmt 4: rv = memcmp(a, b, blen);
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by unfold stepExprPure readPlace; simp only [hPRv]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by unfold stepExprPure; simp only [hMcLookup, hMcEnum, hMcProto]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPA, hRdA, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPB, hRdB, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPBl, hRdBl, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine wp_ext_memcmp_raw hStMc (by omega) (by omega) hcon1 hcon2 hlo1 hlo2 hliveA hliveB hMc rfl ?_
      obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.write_stackSlotUninit hSt1
        (lty := .int .i32) (v' := .int .i32 mcVal) rfl rfl (by rfl)
      have hwpRv : writePlace prog.tags m1 bRv 0 (.int .i32) (.rval (.int .i32 mcVal) (.int .i32)) =
          some (.rval (.int .i32 mcVal) (.int .i32), m2) :=
        writePlace_scalar (rfl : scalarKind? (.int .i32) = some (.int .i32))
          (castVal_int_self m1 (.int .i32) .i32 rfl mcVal) hwr2
      refine WP.of_exprPure (by
        unfold stepExprPure
        simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
          assignOpToBin?]; rw [show BitVec.ofInt 32 (Libc.memcmpBytes bs1 bs2).toInt = mcVal from rfl, hwpRv]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      have hRdRv : readVal prog.tags m2 bRv 0 (.int .i32) = some (.int .i32 mcVal) :=
        PCMSt.read_stackSlot (ty := .int .i32) (lty := .int .i32) rfl hSt2
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPRv, hRdRv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      rcases hmcCases with hmc | hmc | hmc <;> rw [hmc] at hRdRv hSt2 ⊢
      · refine WP.of_exprPure rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hPRv, hRdRv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_det rfl ?_
        have hs1 := PCMSt.freeStack_step_slot hSt2 PCMSt.freeStack_empty
        exact hk (.int .i32 (-1#32)) ((m2.freeStack [bRv]).freeStack [b4, b3, b2, b1]) (Or.inl rfl)
          (PCMSt.freeStack_step_slot hs1 fun hs2 =>
            PCMSt.freeStack_step_slot hs2 fun hs3 =>
              PCMSt.freeStack_step_slot hs3 fun hs4 =>
                PCMSt.freeStack_step_slot hs4 PCMSt.freeStack_empty)
      · refine WP.of_exprPure rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        rw [freeStack_nil]
        have hs1 := PCMSt.freeStack_step_slot hSt2 PCMSt.freeStack_empty
        exact hk (.int .i32 1#32) ((m2.freeStack [bRv]).freeStack [b4, b3, b2, b1]) (Or.inr (Or.inr rfl))
          (PCMSt.freeStack_step_slot hs1 fun hs2 =>
            PCMSt.freeStack_step_slot hs2 fun hs3 =>
              PCMSt.freeStack_step_slot hs3 fun hs4 =>
                PCMSt.freeStack_step_slot hs4 PCMSt.freeStack_empty)
      · refine WP.of_exprPure rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_det rfl ?_
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hPRv, hRdRv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_det rfl ?_
        have hs1 := PCMSt.freeStack_step_slot hSt2 PCMSt.freeStack_empty
        exact hk (.int .i32 1#32) ((m2.freeStack [bRv]).freeStack [b4, b3, b2, b1]) (Or.inr (Or.inr rfl))
          (PCMSt.freeStack_step_slot hs1 fun hs2 =>
            PCMSt.freeStack_step_slot hs2 fun hs3 =>
              PCMSt.freeStack_step_slot hs3 fun hs4 =>
                PCMSt.freeStack_step_slot hs4 PCMSt.freeStack_empty)

private theorem nv_compare_exec {prog : Prog} {cfg : PointerConfig} {n : Nat}
    {bl br ba bb : BlockId} {offL offR : Int64} {oLn oLlen oRn oRlen oa ob : Nat}
    {bma bmb : BlockMeta} {raw1 raw2 : List MemByte} {bs1 bs2 : List UInt8} {l1 l2 : BitVec 64}
    {b1 b2 : BlockId} {m0 : Mem} {os : OSState}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hflName : fieldLayout? prog.tags nvTy "name" = some (0, .ptr u8Td))
    (hflNlen : fieldLayout? prog.tags nvTy "namelen" = some (16, sizeTd))
    (hBCFn : prog.fns "bytes_compar" = some frameTU_fn_bytes_compar)
    (hBCEnv : (prog.fnStatics "nghttp2_nv_compare_name" ++ prog.globalEnv).lookup "bytes_compar" = none)
    (hBCEnum : enumConst? prog.tags "bytes_compar" = none)
    (hBCProto : prog.fnProtos "bytes_compar" = some (.int .i32, [.ptr (.const_ u8Td), sizeTd, .ptr (.const_ u8Td), sizeTd], false))
    (hMc : prog.fns "memcmp" = none)
    (hMcEnum : enumConst? prog.tags "memcmp" = none)
    (hMcEnv : (prog.fnStatics "bytes_compar" ++ prog.globalEnv).lookup "memcmp" = none)
    (hMcProto : prog.fnProtos "memcmp" = some (.int .i32, [.ptr (.const_ .void), .ptr (.const_ .void), sizeTd], false))
    (haddL0 : Int64.ofInt (offL.toInt + (0 : Nat)) = Int64.ofInt (oLn : Int))
    (haddL16 : Int64.ofInt (offL.toInt + (16 : Nat)) = Int64.ofInt (oLlen : Int))
    (haddR0 : Int64.ofInt (offR.toInt + (0 : Nat)) = Int64.ofInt (oRn : Int))
    (haddR16 : Int64.ofInt (offR.toInt + (16 : Nat)) = Int64.ofInt (oRlen : Int))
    (hlen1 : raw1.length = min l1.toNat l2.toNat) (hlen2 : raw2.length = min l1.toNat l2.toNat)
    (hcon1 : Libc.allConcreteBytes raw1 = some bs1) (hcon2 : Libc.allConcreteBytes raw2 = some bs2)
    (hlo1 : oa ≤ bma.size) (hlo2 : ob ≤ bmb.size)
    (hliveA0 : (m0.blocks ba).isSome) (hliveB0 : (m0.blocks bb).isSome)
    (hSt0 : PCMSt m0 (StackSlot prog.tags b2 (.ptr (.const_ nvTy)) (.ptr br offR) ∗
      StackSlot prog.tags b1 (.ptr (.const_ nvTy)) (.ptr bl offL) ∗
      PointsTo prog.tags bl oLn frac16 (.ptr u8Td) (.ptr ba (Int64.ofInt (oa : Int))) ∗
      PointsTo prog.tags bl oLlen frac16 sizeTd (.int .u64 l1) ∗
      PointsTo prog.tags br oRn frac16 (.ptr u8Td) (.ptr bb (Int64.ofInt (ob : Int))) ∗
      PointsTo prog.tags br oRlen frac16 sizeTd (.int .u64 l2) ∗
      BlockInfo ba bma ∗ PointsToRaw ba oa frac16 raw1 ∗
      BlockInfo bb bmb ∗ PointsToRaw bb ob frac16 raw2) F)
    (hk : ∀ (rv : Val) (m' : Mem),
      (rv = .int .i32 (-1#32) ∨ rv = .int .i32 0#32 ∨ rv = .int .i32 1#32) →
      PCMSt m' (PointsTo prog.tags bl oLn frac16 (.ptr u8Td) (.ptr ba (Int64.ofInt (oa : Int))) ∗
        PointsTo prog.tags bl oLlen frac16 sizeTd (.int .u64 l1) ∗
        PointsTo prog.tags br oRn frac16 (.ptr u8Td) (.ptr bb (Int64.ofInt (ob : Int))) ∗
        PointsTo prog.tags br oRlen frac16 sizeTd (.int .u64 l2) ∗
        BlockInfo ba bma ∗ PointsToRaw ba oa frac16 raw1 ∗
        BlockInfo bb bmb ∗ PointsToRaw bb ob frac16 raw2) F →
      WP prog cfg ng2ExtNoAlloc n
        (.running (.expr (.ret (.rval rv (.int .i32)) fs) ctx []) env blks m' os k) Φ) :
    WP prog cfg ng2ExtNoAlloc n
      (.running (.stmt frameTU_fn_nghttp2_nv_compare_name.body)
        (("rhs", b2, .ptr (.const_ nvTy)) :: ("lhs", b1, .ptr (.const_ nvTy)) ::
          (prog.fnStatics "nghttp2_nv_compare_name" ++ prog.globalEnv))
        [b2, b1] m0 os
        (.callFrame env blks (.int .i32) frameTU_fn_nghttp2_nv_compare_name.body fs ctx k)) Φ := by
  have hPL : (("rhs", b2, .ptr (.const_ nvTy)) :: ("lhs", b1, .ptr (.const_ nvTy)) ::
      (prog.fnStatics "nghttp2_nv_compare_name" ++ prog.globalEnv)).lookup "lhs" = some (b1, .ptr (.const_ nvTy)) := rfl
  have hPR : (("rhs", b2, .ptr (.const_ nvTy)) :: ("lhs", b1, .ptr (.const_ nvTy)) ::
      (prog.fnStatics "nghttp2_nv_compare_name" ++ prog.globalEnv)).lookup "rhs" = some (b2, .ptr (.const_ nvTy)) := rfl
  have hBCLookup : (("rhs", b2, .ptr (.const_ nvTy)) :: ("lhs", b1, .ptr (.const_ nvTy)) ::
      (prog.fnStatics "nghttp2_nv_compare_name" ++ prog.globalEnv)).lookup "bytes_compar" = none := by
    simp [List.lookup, hBCEnv]
  have hflName' : fieldLayout? prog.tags (.const_ nvTy) "name" = some (0, .ptr u8Td) := by
    unfold fieldLayout? at hflName ⊢; exact hflName
  have hflNlen' : fieldLayout? prog.tags (.const_ nvTy) "namelen" = some (16, sizeTd) := by
    unfold fieldLayout? at hflNlen ⊢; exact hflNlen
  have hRdR : readVal prog.tags m0 b2 0 (.ptr (.const_ nvTy)) = some (.ptr br offR) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ nvTy)) (lty := .ptr (.const_ nvTy)) rfl hSt0
  have hRdL : readVal prog.tags m0 b1 0 (.ptr (.const_ nvTy)) = some (.ptr bl offL) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ nvTy)) (lty := .ptr (.const_ nvTy)) rfl hSt0.drop_left
  have hRdLn : readVal prog.tags m0 bl (Int64.ofInt (oLn : Int)) (.ptr u8Td) = some (.ptr ba (Int64.ofInt (oa : Int))) :=
    PCMSt.readVal hSt0.drop_left.drop_left
  have hRdLlen : readVal prog.tags m0 bl (Int64.ofInt (oLlen : Int)) sizeTd = some (.int .u64 l1) :=
    PCMSt.readVal hSt0.drop_left.drop_left.drop_left
  have hRdRn : readVal prog.tags m0 br (Int64.ofInt (oRn : Int)) (.ptr u8Td) = some (.ptr bb (Int64.ofInt (ob : Int))) :=
    PCMSt.readVal hSt0.drop_left.drop_left.drop_left.drop_left
  have hRdRlen : readVal prog.tags m0 br (Int64.ofInt (oRlen : Int)) sizeTd = some (.int .u64 l2) :=
    PCMSt.readVal hSt0.drop_left.drop_left.drop_left.drop_left.drop_left
  dsimp only [frameTU_fn_nghttp2_nv_compare_name]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hBCLookup, hBCEnum, hBCProto]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPL, hRdL, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflName', ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddL0, hRdLn, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPL, hRdL, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflNlen', ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddL16, hRdLlen, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPR, hRdR, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflName', ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddR0, hRdRn, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPR, hRdR, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [CTy.unqual, hflNlen', ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, haddR16, hRdRlen, bind, Option.bind_some]; rfl) ?_
  have hcoBC : coerceCallArgs m0 (frameTU_fn_bytes_compar.params.map (·.ty)) frameTU_fn_bytes_compar.variadic
      [(.ptr ba (Int64.ofInt (oa : Int)), (CTy.ptr u8Td).decay), (.int .u64 l1, sizeTd.decay),
       (.ptr bb (Int64.ofInt (ob : Int)), (CTy.ptr u8Td).decay), (.int .u64 l2, sizeTd.decay)] =
      some [.ptr ba (Int64.ofInt (oa : Int)), .int .u64 l1,
            .ptr bb (Int64.ofInt (ob : Int)), .int .u64 l2] := by
    have hc1 : castVal m0 (.ptr (.const_ u8Td)) (.ptr ba (Int64.ofInt (oa : Int))) =
        some (.ptr ba (Int64.ofInt (oa : Int))) := rfl
    have hc2 : castVal m0 (.ptr (.const_ u8Td)) (.ptr bb (Int64.ofInt (ob : Int))) =
        some (.ptr bb (Int64.ofInt (ob : Int))) := rfl
    have h1 := castVal_int_self m0 sizeTd .u64 rfl l1
    have h2 := castVal_int_self m0 sizeTd .u64 rfl l2
    simp only [frameTU_fn_bytes_compar, coerceCallArgs, List.map, List.length_cons, List.length_nil,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, guard_true, List.zip, List.zipWith,
      List.mapM, List.mapM.loop, List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure,
      hc1, hc2, h1, h2]
  refine wp_call_internal_pcm_live rfl hBCFn rfl
    (fun p hp => by simp [frameTU_fn_bytes_compar] at hp; rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩)
    hcoBC hSt0 ?_
  intro newBlks m1 hLive1 hSt1
  have hblen := PCMSt.paramSlots_length hSt1
  simp only [frameTU_fn_bytes_compar, List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩ <;> try cases hblen
  simp only [frameTU_fn_bytes_compar, List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots] at hSt1 ⊢
  have hStBC : PCMSt m1 (StackSlot prog.tags c4 sizeTd (.int .u64 l2) ∗
      StackSlot prog.tags c3 (.ptr (.const_ u8Td)) (.ptr bb (Int64.ofInt (ob : Int))) ∗
      StackSlot prog.tags c2 sizeTd (.int .u64 l1) ∗
      StackSlot prog.tags c1 (.ptr (.const_ u8Td)) (.ptr ba (Int64.ofInt (oa : Int))) ∗
      BlockInfo ba bma ∗ PointsToRaw ba oa frac16 raw1 ∗
      BlockInfo bb bmb ∗ PointsToRaw bb ob frac16 raw2 ∗
      (StackSlot prog.tags b2 (.ptr (.const_ nvTy)) (.ptr br offR) ∗
       StackSlot prog.tags b1 (.ptr (.const_ nvTy)) (.ptr bl offL) ∗
       PointsTo prog.tags bl oLn frac16 (.ptr u8Td) (.ptr ba (Int64.ofInt (oa : Int))) ∗
       PointsTo prog.tags bl oLlen frac16 sizeTd (.int .u64 l1) ∗
       PointsTo prog.tags br oRn frac16 (.ptr u8Td) (.ptr bb (Int64.ofInt (ob : Int))) ∗
       PointsTo prog.tags br oRlen frac16 sizeTd (.int .u64 l2))) F := hSt1.conseq (by pcm_cancel)
  refine bytes_compar_exec hMc hMcEnum hMcEnv hMcProto hlen1 hlen2 hcon1 hcon2 hlo1 hlo2
    (hLive1 ba hliveA0) (hLive1 bb hliveB0) hStBC ?_
  intro rv m2 hrv hs2
  have hCastRv : castVal m2 (.int .i32) rv = some rv := by
    rcases hrv with rfl | rfl | rfl <;> rfl
  refine WP.of_det (by
    unfold stepDet
    simp only [List.isEmpty, ↓reduceIte, Cont.topRetTy, CTy.isVoid, Option.bind_some, Option.map_some,
      hCastRv, unwindReturn, freeStack_nil]; rfl) ?_
  have hStEnd : PCMSt m2 (StackSlot prog.tags b2 (.ptr (.const_ nvTy)) (.ptr br offR) ∗
      StackSlot prog.tags b1 (.ptr (.const_ nvTy)) (.ptr bl offL) ∗
      (PointsTo prog.tags bl oLn frac16 (.ptr u8Td) (.ptr ba (Int64.ofInt (oa : Int))) ∗
       PointsTo prog.tags bl oLlen frac16 sizeTd (.int .u64 l1) ∗
       PointsTo prog.tags br oRn frac16 (.ptr u8Td) (.ptr bb (Int64.ofInt (ob : Int))) ∗
       PointsTo prog.tags br oRlen frac16 sizeTd (.int .u64 l2) ∗
       BlockInfo ba bma ∗ PointsToRaw ba oa frac16 raw1 ∗
       BlockInfo bb bmb ∗ PointsToRaw bb ob frac16 raw2)) F := hs2.conseq (by pcm_cancel)
  exact hk rv (m2.freeStack [b2, b1]) hrv
    (PCMSt.freeStack_step_slot hStEnd fun hs3 =>
      PCMSt.freeStack_step_slot hs3 PCMSt.freeStack_empty)

/-! ## 8. `nghttp2_iv_check` (`StepGoal`-Polymorphic Loop Proof: Safety + Termination in One Pass!) -/

private abbrev ivCheckForStmt : CStmt :=
  match frameTU_fn_nghttp2_iv_check.body with
  | .block [_, s, _] => s | _ => .nop

private abbrev ivCheckCond : CExpr :=
  match ivCheckForStmt with | .forStmt _ (some c) _ _ => c | _ => .lit 0

private abbrev ivCheckStep : CExpr :=
  match ivCheckForStmt with | .forStmt _ _ (some stp) _ => stp | _ => .lit 0

private abbrev ivCheckBody : CStmt :=
  match ivCheckForStmt with | .forStmt _ _ _ b => b | _ => .nop

private abbrev ivCheckSwitchBody : CStmt :=
  match ivCheckBody with | .block [.switchStmt _ sb] => sb | _ => .nop

private theorem iv_check_loop_exec {prog : Prog} {cfg : PointerConfig}
    {Goal : RunState → Prop} (sg : StepGoal prog cfg Goal)
    {b1 b2 bLoc : BlockId} {iv : Val} {niv : BitVec 64}
    {env : Env} {blks : List BlockId} {os : OSState} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    {R : PProp} {F : Heaplet}
    (hszEntry : sizeofTy prog.tags (.const_ settingsEntryTy) = 8)
    (hflId : fieldLayout? prog.tags (.const_ settingsEntryTy) "settings_id" = some (0, i32Td))
    (hflVal : fieldLayout? prog.tags (.const_ settingsEntryTy) "value" = some (4, u32Td))
    (hArr : niv.toNat = 0 ∨ ∃ (b : BlockId) (o : Nat), iv = .ptr b (Int64.ofInt (o : Int)) ∧
      (∀ (m' : Mem) (i : Nat), i < niv.toNat →
        PCMSt m' (StackSlot prog.tags bLoc sizeTd (.int .u64 (BitVec.ofNat 64 i)) ∗
          StackSlot prog.tags b2 sizeTd (.int .u64 niv) ∗
          StackSlot prog.tags b1 (.ptr (.const_ settingsEntryTy)) iv ∗ R) F →
        (∃ blk, m'.blocks b = some blk ∧ o + 8 * niv.toNat ≤ blk.size) ∧
        (∃ sid : BitVec 32, readVal prog.tags m' b (Int64.ofInt ((o + 8 * i : Nat) : Int)) i32Td = some (.int .i32 sid)) ∧
        (∃ sval : BitVec 32, readVal prog.tags m' b (Int64.ofInt ((o + 8 * i + 4 : Nat) : Int)) u32Td = some (.int .u32 sval))))
    (hk : ∀ (rv : BitVec 32) (mEnd : Mem), (rv = 0#32 ∨ rv = 1#32) →
      PCMSt mEnd R F →
      Goal (.running (.expr (.ret (.rval (.int .i32 rv) (.int .i32)) fs) ctx []) env blks mEnd os k)) :
    ∀ (rem : Nat) (i : BitVec 64) (m : Mem),
      i.toNat ≤ niv.toNat → niv.toNat - i.toNat = rem →
      PCMSt m (StackSlot prog.tags bLoc sizeTd (.int .u64 i) ∗
        StackSlot prog.tags b2 sizeTd (.int .u64 niv) ∗
        StackSlot prog.tags b1 (.ptr (.const_ settingsEntryTy)) iv ∗ R) F →
      Goal (.running (.expr (.eval .rval ivCheckCond []) (.forCond ivCheckCond (some ivCheckStep) ivCheckBody) [])
        (("i", bLoc, sizeTd) :: ("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [bLoc] m os
        (.stmts [.returnStmt (some (.lit 1))]
          (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
            (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
            (.callFrame env blks (.int .i32) frameTU_fn_nghttp2_iv_check.body fs ctx k)))) := by
  let envL := ("i", bLoc, sizeTd) :: ("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
    (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)
  let kLoop := Cont.stmts [.returnStmt (some (.lit 1))]
    (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
      (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
      (.callFrame env blks (.int .i32) frameTU_fn_nghttp2_iv_check.body fs ctx k))
  have hPI : envL.lookup "i" = some (bLoc, sizeTd) := rfl
  have hPNiv : envL.lookup "niv" = some (b2, sizeTd) := rfl
  have hPIv : envL.lookup "iv" = some (b1, .ptr (.const_ settingsEntryTy)) := rfl
  change ∀ rem i m, _ → _ → _ →
    Goal (.running (.expr (.eval .rval ivCheckCond []) (.forCond ivCheckCond (some ivCheckStep) ivCheckBody) [])
      envL [bLoc] m os kLoop)
  intro rem
  induction rem with
  | zero =>
    intro i m hle hrem hSt
    have hEq : i.toNat = niv.toNat := by omega
    have hRdI : readVal prog.tags m bLoc 0 sizeTd = some (.int .u64 i) :=
      PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt
    have hRdNiv : readVal prog.tags m b2 0 sizeTd = some (.int .u64 niv) :=
      PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt.drop_left
    have hLtFalse : evalIntBinary .lt (.int .u64 i) (.int .u64 niv) = some (.int .i32 0#32, .int .i32) := by
      change some (Val.int .i32 (if cmpOrd .lt ((BitVec.ofInt 64 (i.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 64 (niv.toNat : Int)).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
      rw [bv64_ofInt_toNat, bv64_ofInt_toNat, hEq]; simp [cmpOrd]
    refine sg.of_det rfl ?_
    refine sg.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPI, hRdI, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine sg.of_det rfl ?_
    refine sg.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPNiv, hRdNiv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine sg.of_exprPure (by
      unfold stepExprPure applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hLtFalse]; rfl) ?_
    refine sg.of_det rfl ?_
    refine sg.of_det rfl ?_
    refine sg.of_det rfl ?_
    refine sg.of_det rfl ?_
    refine sg.of_det rfl ?_
    have hs1 := PCMSt.freeStack_step_slot hSt PCMSt.freeStack_empty
    have hsEnd := PCMSt.freeStack_step_slot hs1 fun hs2 => PCMSt.freeStack_step_slot hs2 PCMSt.freeStack_empty
    exact hk 1#32 ((m.freeStack [bLoc]).freeStack [b2, b1]) (Or.inr rfl) hsEnd
  | succ rem ih =>
    intro i m hle hrem hSt
    have hlt : i.toNat < niv.toNat := by omega
    have hArrPos : ∃ (b : BlockId) (o : Nat) (blk : Block), iv = .ptr b (Int64.ofInt (o : Int)) ∧
        o + 8 * niv.toNat ≤ blk.size ∧
        m.blocks b = some blk ∧
        (∃ sid : BitVec 32, readVal prog.tags m b (Int64.ofInt ((o + 8 * i.toNat : Nat) : Int)) i32Td = some (.int .i32 sid)) ∧
        (∃ sval : BitVec 32, readVal prog.tags m b (Int64.ofInt ((o + 8 * i.toNat + 4 : Nat) : Int)) u32Td = some (.int .u32 sval)) := by
      rcases hArr with h0 | ⟨b, o, rfl, hreads⟩
      · omega
      · have hiEq : BitVec.ofNat 64 i.toNat = i := by rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
        rw [← hiEq] at hSt
        obtain ⟨⟨blk, hmb, hhi⟩, hsid, hsval⟩ := hreads m i.toNat hlt hSt
        exact ⟨b, o, blk, rfl, hhi, hmb, hsid, hsval⟩
    obtain ⟨b, o, blk, rfl, hhiBlk, hmb, ⟨sid, hRdSid⟩, ⟨sval, hRdSval⟩⟩ := hArrPos
    have hRdI : readVal prog.tags m bLoc 0 sizeTd = some (.int .u64 i) :=
      PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt
    have hRdNiv : readVal prog.tags m b2 0 sizeTd = some (.int .u64 niv) :=
      PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl hSt.drop_left
    have hRdIv : readVal prog.tags m b1 0 (.ptr (.const_ settingsEntryTy)) = some (.ptr b (Int64.ofInt (o : Int))) :=
      PCMSt.read_stackSlot (ty := .ptr (.const_ settingsEntryTy)) (lty := .ptr (.const_ settingsEntryTy)) rfl hSt.drop_left.drop_left
    have hLtTrue : evalIntBinary .lt (.int .u64 i) (.int .u64 niv) = some (.int .i32 1#32, .int .i32) := by
      change some (Val.int .i32 (if cmpOrd .lt ((BitVec.ofInt 64 (i.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 64 (niv.toNat : Int)).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
      rw [bv64_ofInt_toNat, bv64_ofInt_toNat]; simp [cmpOrd, hlt]
    have hoInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
      have hlim : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hIdxAdd : evalPtrAdd cfg prog.tags m (.ptr b (Int64.ofInt (o : Int))) (.const_ settingsEntryTy) (i.toNat : Int) =
        some (.ptr b (Int64.ofInt ((o + 8 * i.toNat : Nat) : Int))) := by
      unfold evalPtrAdd
      by_cases hi0 : i.toNat = 0
      · simp only [hi0, Int.ofNat_zero, beq_self_eq_true, Bool.true_and, Nat.mul_zero, Nat.add_zero]
        by_cases hall : cfg.allowAddZeroAny = true
        · simp only [hall, ↓reduceIte]
        · simp only [hall, hmb, hoInt, Int.zero_mul, Int.add_zero,
            bind, Option.bind_some, guard, pure, Pure.pure]
          have hleBlk : o ≤ blk.size := by omega
          simp [hleBlk]
      · have hne0 : ((i.toNat : Int) == 0) = false := beq_false_of_ne (by omega)
        simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmb, hszEntry, hoInt]
        have hNew : (o : Int) + (i.toNat : Int) * max 1 ((8 : Nat) : Int) = ((o + 8 * i.toNat : Nat) : Int) := by
          rw [show max (1 : Int) ((8 : Nat) : Int) = 8 from rfl]; push_cast; omega
        rw [hNew]; simp only [guard, bind, Option.bind_some, pure, Pure.pure]
        have hok : (0 ≤ ((o + 8 * i.toNat : Nat) : Int) && ((o + 8 * i.toNat : Nat) : Int) ≤ (blk.size : Int)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hok, ↓reduceIte, Option.bind_some]
    have hAddId : Int64.ofInt ((Int64.ofInt ((o + 8 * i.toNat : Nat) : Int)).toInt + (0 : Nat)) =
        Int64.ofInt ((o + 8 * i.toNat : Nat) : Int) := by
      have hlim : o + 8 * i.toNat < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
      have hp := ptrDiffLimit_val
      rw [int64_toInt_ofInt (by omega) (by omega), Int.ofNat_zero, Int.add_zero]
    have hAddVal : Int64.ofInt ((Int64.ofInt ((o + 8 * i.toNat : Nat) : Int)).toInt + (4 : Nat)) =
        Int64.ofInt ((o + 8 * i.toNat + 4 : Nat) : Int) := by
      have hlim : o + 8 * i.toNat < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
      have hp := ptrDiffLimit_val
      rw [int64_toInt_ofInt (by omega) (by omega)]; push_cast; rfl
    -- Helper: step `++i` and invoke `ih` from `.stmt .nop` at `.loop`!
    have hDoStep : Goal (.running (.stmt .nop) envL [bLoc] m os
        (.loop (some ivCheckCond) (some ivCheckStep) ivCheckBody false kLoop)) := by
      let iNext : BitVec 64 := BitVec.ofInt 64 ((i.toNat : Int) + 1)
      have hiNextNat : iNext.toNat = i.toNat + 1 := by
        have h1 : (i.toNat : Int) + 1 = ((i.toNat + 1 : Nat) : Int) := by omega
        have hlt64 : i.toNat + 1 < 2 ^ 64 := by have := niv.isLt; omega
        simp only [iNext, h1, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      have hAddI : evalIntBinary .add (.int .u64 i) (.int .i32 (BitVec.ofInt 32 1)) =
          some (.int .u64 iNext, .int .u64) := by
        have h := evalIntBinary_add_u64_i32 i (BitVec.ofInt 32 1)
        rw [show ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int) = 1 from rfl] at h
        exact h
      obtain ⟨m1, hwr1, hSt1⟩ := PCMSt.write_stackSlot hSt
        (lty := sizeTd) (v' := .int .u64 iNext) rfl rfl (by rfl)
      refine sg.of_det rfl ?_
      refine sg.of_det rfl ?_
      refine sg.of_exprPure (by unfold stepExprPure readPlace; simp only [hPI]; rfl) ?_
      refine sg.of_exprPure (by
        unfold stepExprPure
        simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, hRdI, applyBinary,
          CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hAddI, hwr1,
          bind, Option.bind_some]; rfl) ?_
      refine sg.of_det rfl ?_
      exact ih iNext m1 (by omega) (by omega) hSt1
    -- Helper: step from `.stmt .breakStmt` inside switch block to `hDoStep`!
    have hBreakStep : ∀ (tailStmts : List CStmt),
        Goal (.running (.stmt .breakStmt) envL [] m os
          (.stmts tailStmts (.blockEnd envL [] (.switchCont (.blockEnd envL [bLoc]
            (.loop (some ivCheckCond) (some ivCheckStep) ivCheckBody false kLoop)))))) := by
      intro tailStmts
      refine sg.of_det rfl ?_
      rw [freeStack_nil m]
      refine sg.of_det rfl ?_
      rw [freeStack_nil m]
      exact hDoStep
    -- Helper: step `return 0;` inside an `if` block inside switch!
    have hRetZero : ∀ (kRet : Cont),
        unwindReturn m [] kRet = some (env, blks, .int .i32, (m.freeStack [bLoc]).freeStack [b2, b1], fs, ctx, k) →
        kRet.topRetTy = .int .i32 →
        Goal (.running (.stmt (.block [.returnStmt (some (.lit 0))])) envL [] m os kRet) := by
      intro kRet hu htop
      refine sg.of_det rfl ?_
      simp only [List.isEmpty, ↓reduceIte]
      refine sg.of_det rfl ?_
      refine sg.of_det rfl ?_
      refine sg.of_det (by
        unfold stepDet
        simp only [Cont.topRetTy, htop, CTy.isVoid,
          unwindReturn, freeStack_nil, hu]; rfl) ?_
      have hs1 := PCMSt.freeStack_step_slot hSt PCMSt.freeStack_empty
      have hsEnd := PCMSt.freeStack_step_slot hs1 fun hs2 => PCMSt.freeStack_step_slot hs2 PCMSt.freeStack_empty
      exact hk 0#32 ((m.freeStack [bLoc]).freeStack [b2, b1]) (Or.inl rfl) hsEnd
    -- Shared helper for `if (iv[i].value != 0 && iv[i].value != 1) { return 0; }` followed by `break;`!
    have hCheckBool : ∀ (kAfter : Cont) (hNext : Goal (.running (.stmt .nop) envL [] m os kAfter))
        (hu : unwindReturn m [] kAfter = some (env, blks, .int .i32, (m.freeStack [bLoc]).freeStack [b2, b1], fs, ctx, k))
        (htop : kAfter.topRetTy = .int .i32),
        Goal (.running (.stmt (.ifStmt (.logAnd
            (.binary .ne (.member (.index (.var "iv") (.var "i")) "value") (.lit 0))
            (.binary .ne (.member (.index (.var "iv") (.var "i")) "value") (.lit 1)))
          (.block [.returnStmt (some (.lit 0))]) none)) envL [] m os kAfter) := by
      intro kAfter hNext hu htop
      refine sg.of_det rfl ?_
      refine sg.of_det rfl ?_
      refine sg.of_det rfl ?_
      refine sg.of_det rfl ?_
      refine sg.of_det rfl ?_
      refine sg.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPIv, hRdIv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine sg.of_det rfl ?_
      refine sg.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hPI, hRdI, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine sg.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [CTy.unqual, show valAsInt? (.int .u64 i) = some (.u64, (i.toNat : Int)) from rfl,
          hIdxAdd, bind, Option.bind_some]; rfl) ?_
      refine sg.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hflVal, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
          hAddVal, hRdSval, bind, Option.bind_some]; rfl) ?_
      refine sg.of_det rfl ?_
      refine sg.of_det rfl ?_
      have hNe0 : evalIntBinary .ne (.int .u32 sval) (ofIntCast .i32 0) =
          some (.int .i32 (if sval.toNat == 0 then 0#32 else 1#32), .int .i32) := by
        change some (Val.int .i32 (if cmpOrd .ne ((BitVec.ofInt 32 (sval.toNat : Int)).toNat : Int)
          ((BitVec.ofInt 32 0).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
        have hs32 : BitVec.ofInt 32 (sval.toNat : Int) = sval := by
          rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
        rw [hs32, show (BitVec.ofInt 32 0).toNat = 0 from rfl]; simp only [cmpOrd]
        by_cases h : sval.toNat = 0 <;> simp [h]
      refine sg.of_exprPure (by
        unfold stepExprPure applyBinary
        simp only [CTy.isPtr, CTy.unqual, hNe0]; rfl) ?_
      by_cases hs0 : sval.toNat = 0
      · simp only [hs0, beq_self_eq_true, ↓reduceIte]
        refine sg.of_exprPure rfl ?_
        refine sg.of_det rfl ?_
        exact hNext
      · have hs0f : (sval.toNat == 0) = false := beq_false_of_ne hs0
        simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
        refine sg.of_exprPure rfl ?_
        refine sg.of_det rfl ?_
        refine sg.of_det rfl ?_
        refine sg.of_det rfl ?_
        refine sg.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hPIv, hRdIv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        refine sg.of_det rfl ?_
        refine sg.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hPI, hRdI, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        refine sg.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [CTy.unqual, show valAsInt? (.int .u64 i) = some (.u64, (i.toNat : Int)) from rfl,
            hIdxAdd, bind, Option.bind_some]; rfl) ?_
        refine sg.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hflVal, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
            hAddVal, hRdSval, bind, Option.bind_some]; rfl) ?_
        refine sg.of_det rfl ?_
        refine sg.of_det rfl ?_
        have hNe1 : evalIntBinary .ne (.int .u32 sval) (ofIntCast .i32 1) =
            some (.int .i32 (if sval.toNat == 1 then 0#32 else 1#32), .int .i32) := by
          change some (Val.int .i32 (if cmpOrd .ne ((BitVec.ofInt 32 (sval.toNat : Int)).toNat : Int)
            ((BitVec.ofInt 32 1).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
          have hs32 : BitVec.ofInt 32 (sval.toNat : Int) = sval := by
            rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
          rw [hs32, show (BitVec.ofInt 32 1).toNat = 1 from rfl]; simp only [cmpOrd]
          have hI : ((sval.toNat : Int) = 1) ↔ sval.toNat = 1 := by omega
          by_cases h : sval.toNat = 1 <;> simp [hI, h]
        refine sg.of_exprPure (by
          unfold stepExprPure applyBinary
          simp only [CTy.isPtr, CTy.unqual, hNe1]; rfl) ?_
        by_cases hs1 : sval.toNat = 1
        · simp only [hs1, beq_self_eq_true, ↓reduceIte]
          refine sg.of_exprPure rfl ?_
          refine sg.of_det rfl ?_
          exact hNext
        · have hs1f : (sval.toNat == 1) = false := beq_false_of_ne hs1
          simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
          refine sg.of_exprPure rfl ?_
          refine sg.of_det rfl ?_
          exact hRetZero kAfter hu htop
    -- Step loop condition `i < niv` (true) and evaluate `iv[i].settings_id`:
    refine sg.of_det rfl ?_
    refine sg.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPI, hRdI, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine sg.of_det rfl ?_
    refine sg.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPNiv, hRdNiv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine sg.of_exprPure (by
      unfold stepExprPure applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hLtTrue]; rfl) ?_
    refine sg.of_det rfl ?_
    refine sg.of_det rfl ?_
    simp only [List.isEmpty, ↓reduceIte]
    refine sg.of_det rfl ?_
    refine sg.of_det rfl ?_
    refine sg.of_det rfl ?_
    refine sg.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPIv, hRdIv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine sg.of_det rfl ?_
    refine sg.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPI, hRdI, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine sg.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [CTy.unqual, show valAsInt? (.int .u64 i) = some (.u64, (i.toNat : Int)) from rfl,
        hIdxAdd, bind, Option.bind_some]; rfl) ?_
    refine sg.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hflId, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
        hAddId, hRdSid, bind, Option.bind_some]; rfl) ?_
    -- Now switch on `sid.toInt` ∈ {1, 2, 3, 4, 5, 6, 8, 9} or other:
    by_cases h1 : sid.toInt = 1
    · refine sg.of_det (by
        unfold stepDet; simp only [Option.bind_some]
        rw [show valAsInt? (.int .i32 sid) = some (.i32, 1) from by change some (IntKind.i32, sid.toInt) = _; rw [h1]]
        rfl) ?_
      refine sg.of_det rfl ?_
      refine sg.of_det rfl ?_
      exact hBreakStep _
    · by_cases h3 : sid.toInt = 3
      · refine sg.of_det (by
          unfold stepDet; simp only [Option.bind_some]
          rw [show valAsInt? (.int .i32 sid) = some (.i32, 3) from by change some (IntKind.i32, sid.toInt) = _; rw [h3]]
          rfl) ?_
        refine sg.of_det rfl ?_
        refine sg.of_det rfl ?_
        exact hBreakStep _
      · by_cases h2 : sid.toInt = 2
        · refine sg.of_det (by
            unfold stepDet; simp only [Option.bind_some]
            rw [show valAsInt? (.int .i32 sid) = some (.i32, 2) from by change some (IntKind.i32, sid.toInt) = _; rw [h2]]
            rfl) ?_
          refine sg.of_det rfl ?_
          refine sg.of_det rfl ?_
          refine hCheckBool _ ?_ (by simp [kLoop, unwindReturn]) rfl
          refine sg.of_det rfl ?_
          exact hBreakStep _
        · by_cases h4 : sid.toInt = 4
          · refine sg.of_det (by
              unfold stepDet; simp only [Option.bind_some]
              rw [show valAsInt? (.int .i32 sid) = some (.i32, 4) from by change some (IntKind.i32, sid.toInt) = _; rw [h4]]
              rfl) ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            -- if (iv[i].value > (uint32_t)((int32_t)((1U << 31) - 1))) return 0;
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_exprPure (by
              unfold stepExprPure readPlace
              simp only [hPIv, hRdIv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
                Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
            refine sg.of_det rfl ?_
            refine sg.of_exprPure (by
              unfold stepExprPure readPlace
              simp only [hPI, hRdI, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
                Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
            refine sg.of_exprPure (by
              unfold stepExprPure readPlace
              simp only [CTy.unqual, show valAsInt? (.int .u64 i) = some (.u64, (i.toNat : Int)) from rfl,
                hIdxAdd, bind, Option.bind_some]; rfl) ?_
            refine sg.of_exprPure (by
              unfold stepExprPure readPlace
              simp only [hflVal, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
                hAddVal, hRdSval, bind, Option.bind_some]; rfl) ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_exprPure (es' := .ret (.rval (.int .u32 2147483648#32) (.int .u32)) _) rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_det rfl ?_
            refine sg.of_exprPure (es' := .ret (.rval (.int .u32 2147483647#32) (.int .u32)) _) rfl ?_
            refine sg.of_exprPure (es' := .ret (.rval (.int .i32 2147483647#32) i32Td) _) rfl ?_
            refine sg.of_exprPure (es' := .ret (.rval (.int .u32 2147483647#32) u32Td) _) rfl ?_
            have hGt : evalIntBinary .gt (.int .u32 sval) (.int .u32 2147483647#32) =
                some (.int .i32 (if 2147483647 < sval.toNat then 1#32 else 0#32), .int .i32) :=
              evalIntBinary_u32_gt_u32 sval 2147483647#32
            refine sg.of_exprPure (by
              unfold stepExprPure applyBinary
              simp only [CTy.isPtr, CTy.unqual, hGt]; rfl) ?_
            by_cases hbig : 2147483647 < sval.toNat
            · simp only [hbig, ↓reduceIte]
              refine sg.of_det rfl ?_
              exact hRetZero _ (by simp [kLoop, unwindReturn]) rfl
            · simp only [hbig, ↓reduceIte]
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              exact hBreakStep _
          · by_cases h5 : sid.toInt = 5
            · refine sg.of_det (by
                unfold stepDet; simp only [Option.bind_some]
                rw [show valAsInt? (.int .i32 sid) = some (.i32, 5) from by change some (IntKind.i32, sid.toInt) = _; rw [h5]]
                rfl) ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              -- if (iv[i].value < (1 << 14) || iv[i].value > ((1 << 24) - 1)) return 0;
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_exprPure (by
                unfold stepExprPure readPlace
                simp only [hPIv, hRdIv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
                  Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
              refine sg.of_det rfl ?_
              refine sg.of_exprPure (by
                unfold stepExprPure readPlace
                simp only [hPI, hRdI, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
                  Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
              refine sg.of_exprPure (by
                unfold stepExprPure readPlace
                simp only [CTy.unqual, show valAsInt? (.int .u64 i) = some (.u64, (i.toNat : Int)) from rfl,
                  hIdxAdd, bind, Option.bind_some]; rfl) ?_
              refine sg.of_exprPure (by
                unfold stepExprPure readPlace
                simp only [hflVal, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
                  hAddVal, hRdSval, bind, Option.bind_some]; rfl) ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_det rfl ?_
              refine sg.of_exprPure (es' := .ret (.rval (.int .i32 16384#32) (.int .i32)) _) rfl ?_
              have hLt16k : evalIntBinary .lt (.int .u32 sval) (.int .i32 16384#32) =
                  some (.int .i32 (if sval.toNat < 16384 then 1#32 else 0#32), .int .i32) :=
                evalIntBinary_u32_lt_i32 sval 16384#32 (by decide)
              refine sg.of_exprPure (by
                unfold stepExprPure applyBinary
                simp only [CTy.isPtr, CTy.unqual, hLt16k]; rfl) ?_
              by_cases hsm : sval.toNat < 16384
              · simp only [hsm, ↓reduceIte]
                refine sg.of_exprPure rfl ?_
                refine sg.of_det rfl ?_
                exact hRetZero _ (by simp [kLoop, unwindReturn]) rfl
              · simp only [hsm, ↓reduceIte]
                refine sg.of_exprPure rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_exprPure (by
                  unfold stepExprPure readPlace
                  simp only [hPIv, hRdIv, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
                    Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
                refine sg.of_det rfl ?_
                refine sg.of_exprPure (by
                  unfold stepExprPure readPlace
                  simp only [hPI, hRdI, CTy.unqual, CTy.decay, ModSet.conflicts, List.any_nil,
                    Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
                refine sg.of_exprPure (by
                  unfold stepExprPure readPlace
                  simp only [CTy.unqual, show valAsInt? (.int .u64 i) = some (.u64, (i.toNat : Int)) from rfl,
                    hIdxAdd, bind, Option.bind_some]; rfl) ?_
                refine sg.of_exprPure (by
                  unfold stepExprPure readPlace
                  simp only [hflVal, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
                    hAddVal, hRdSval, bind, Option.bind_some]; rfl) ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_exprPure (es' := .ret (.rval (.int .i32 16777216#32) (.int .i32)) _) rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                refine sg.of_exprPure (es' := .ret (.rval (.int .i32 16777215#32) (.int .i32)) _) rfl ?_
                have hGt16m : evalIntBinary .gt (.int .u32 sval) (.int .i32 16777215#32) =
                    some (.int .i32 (if 16777215 < sval.toNat then 1#32 else 0#32), .int .i32) :=
                  evalIntBinary_u32_gt_i32 sval 16777215#32 (by decide)
                refine sg.of_exprPure (by
                  unfold stepExprPure applyBinary
                  simp only [CTy.isPtr, CTy.unqual, hGt16m]; rfl) ?_
                by_cases hlg : 16777215 < sval.toNat
                · simp only [hlg, ↓reduceIte]
                  refine sg.of_exprPure rfl ?_
                  refine sg.of_det rfl ?_
                  exact hRetZero _ (by simp [kLoop, unwindReturn]) rfl
                · simp only [hlg, ↓reduceIte]
                  refine sg.of_exprPure rfl ?_
                  refine sg.of_det rfl ?_
                  refine sg.of_det rfl ?_
                  exact hBreakStep _
            · by_cases h6 : sid.toInt = 6
              · refine sg.of_det (by
                  unfold stepDet; simp only [Option.bind_some]
                  rw [show valAsInt? (.int .i32 sid) = some (.i32, 6) from by change some (IntKind.i32, sid.toInt) = _; rw [h6]]
                  rfl) ?_
                refine sg.of_det rfl ?_
                refine sg.of_det rfl ?_
                exact hBreakStep _
              · by_cases h8 : sid.toInt = 8
                · refine sg.of_det (by
                    unfold stepDet; simp only [Option.bind_some]
                    rw [show valAsInt? (.int .i32 sid) = some (.i32, 8) from by change some (IntKind.i32, sid.toInt) = _; rw [h8]]
                    rfl) ?_
                  refine sg.of_det rfl ?_
                  refine sg.of_det rfl ?_
                  refine hCheckBool _ ?_ (by simp [kLoop, unwindReturn]) rfl
                  refine sg.of_det rfl ?_
                  exact hBreakStep _
                · by_cases h9 : sid.toInt = 9
                  · refine sg.of_det (by
                      unfold stepDet; simp only [Option.bind_some]
                      rw [show valAsInt? (.int .i32 sid) = some (.i32, 9) from by change some (IntKind.i32, sid.toInt) = _; rw [h9]]
                      rfl) ?_
                    refine sg.of_det rfl ?_
                    refine sg.of_det rfl ?_
                    refine hCheckBool _ ?_ (by simp [kLoop, unwindReturn]) rfl
                    refine sg.of_det rfl ?_
                    exact hBreakStep []
                  · have hne1 : ((1 : Int) == sid.toInt) = false := beq_false_of_ne (fun h => h1 h.symm)
                    have hne2 : ((2 : Int) == sid.toInt) = false := beq_false_of_ne (fun h => h2 h.symm)
                    have hne3 : ((3 : Int) == sid.toInt) = false := beq_false_of_ne (fun h => h3 h.symm)
                    have hne4 : ((4 : Int) == sid.toInt) = false := beq_false_of_ne (fun h => h4 h.symm)
                    have hne5 : ((5 : Int) == sid.toInt) = false := beq_false_of_ne (fun h => h5 h.symm)
                    have hne6 : ((6 : Int) == sid.toInt) = false := beq_false_of_ne (fun h => h6 h.symm)
                    have hne8 : ((8 : Int) == sid.toInt) = false := beq_false_of_ne (fun h => h8 h.symm)
                    have hne9 : ((9 : Int) == sid.toInt) = false := beq_false_of_ne (fun h => h9 h.symm)
                    have hswNone : findSwitchTarget sid.toInt ivCheckSwitchBody = none := by
                      unfold findSwitchTarget
                      have hfa : ∀ wd : Bool, findSwitchStmt sid.toInt wd ivCheckSwitchBody = none := by
                        intro wd
                        cases wd <;>
                          simp only [ivCheckSwitchBody, ivCheckBody, ivCheckForStmt, frameTU_fn_nghttp2_iv_check,
                            findSwitchStmt_block, findSwitchList_cons, findSwitchList_nil,
                            findSwitchStmt_case, findSwitchStmt_nop,
                            findSwitchStmt_break, findSwitchStmt_if_ret0,
                            Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
                            hne1, hne2, hne3, hne4, hne5, hne6, hne8, hne9,
                            Bool.false_eq_true, ↓reduceIte, Option.map]
                      rw [hfa false, hfa true]; rfl
                    dsimp only [ivCheckSwitchBody, ivCheckBody, ivCheckForStmt, frameTU_fn_nghttp2_iv_check] at hswNone
                    refine sg.of_det (by
                      unfold stepDet
                      simp only [Option.bind_some, show valAsInt? (.int .i32 sid) = some (.i32, sid.toInt) from rfl,
                        Option.map_some, hswNone]; rfl) ?_
                    refine sg.of_det rfl ?_
                    rw [freeStack_nil m]
                    exact hDoStep

private def ivCheckSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.const_ settingsEntryTy), sizeTd]
  retTy := .int .i32
  ghost := Val × BitVec 64 × BlockId × Nat × Block × Mem
  pre g args :=
    let (iv, niv, b, o, blk, mInit) := g
    ⌜args = [iv, .int .u64 niv] ∧ ValHasCTy (.ptr (.const_ settingsEntryTy)) iv ∧
     (niv.toNat = 0 ∨ (iv = .ptr b (Int64.ofInt (o : Int)) ∧
       mInit.blocks b = some blk ∧ o + 8 * niv.toNat ≤ blk.size ∧
       ∀ i < niv.toNat,
         (readVal tags mInit b (Int64.ofInt ((o + 8 * i : Nat) : Int)) (.int .i32)).isSome ∧
         (readVal tags mInit b (Int64.ofInt ((o + 8 * i + 4 : Nat) : Int)) (.int .u32)).isSome))⌝ ∗
    (if niv.toNat = 0 then pemp
     else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))
  post g _ rv :=
    let (_, niv, b, o, blk, _) := g
    ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 1#32⌝ ∗
    (if niv.toNat = 0 then pemp
     else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))

private theorem iv_check_after_alloc {prog : Prog} {cfg : PointerConfig}
    {Goal : RunState → Prop} (sg : StepGoal prog cfg Goal)
    {b1 b2 bLoc : BlockId} {iv : Val} {niv : BitVec 64} {b : BlockId} {o : Nat} {blk : Block} {mInit m1 : Mem}
    {env : Env} {blks : List BlockId} {os : OSState} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {F : Heaplet}
    (hszEntry : sizeofTy prog.tags (.const_ settingsEntryTy) = 8)
    (hflId : fieldLayout? prog.tags (.const_ settingsEntryTy) "settings_id" = some (0, i32Td))
    (hflVal : fieldLayout? prog.tags (.const_ settingsEntryTy) "value" = some (4, u32Td))
    (hArrPre : niv.toNat = 0 ∨ (iv = .ptr b (Int64.ofInt (o : Int)) ∧
      mInit.blocks b = some blk ∧ o + 8 * niv.toNat ≤ blk.size ∧
      ∀ i < niv.toNat,
        (readVal prog.tags mInit b (Int64.ofInt ((o + 8 * i : Nat) : Int)) (.int .i32)).isSome ∧
        (readVal prog.tags mInit b (Int64.ofInt ((o + 8 * i + 4 : Nat) : Int)) (.int .u32)).isSome))
    (hSt1 : PCMSt m1 (StackSlotUninit prog.tags bLoc sizeTd ∗
      StackSlot prog.tags b2 sizeTd (.int .u64 niv) ∗
      StackSlot prog.tags b1 (.ptr (.const_ settingsEntryTy)) iv ∗
      (if niv.toNat = 0 then pemp
       else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))) F)
    (hk : ∀ (rv : BitVec 32) (mEnd : Mem), (rv = 0#32 ∨ rv = 1#32) →
      PCMSt mEnd (if niv.toNat = 0 then pemp
        else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat))) F →
      Goal (.running (.expr (.ret (.rval (.int .i32 rv) (.int .i32)) fs) ctx []) env blks mEnd os k)) :
    Goal (.running (.stmt (.decls []))
      (("i", bLoc, sizeTd) :: ("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
        (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [bLoc] m1 os
      (.stmts [ivCheckForStmt, .returnStmt (some (.lit 1))]
        (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
          (.callFrame env blks (.int .i32) frameTU_fn_nghttp2_iv_check.body fs ctx k)))) := by
  have hPI : (("i", bLoc, sizeTd) :: ("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
      (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)).lookup "i" = some (bLoc, sizeTd) := rfl
  obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.write_stackSlotUninit hSt1
    (lty := sizeTd) (v' := .int .u64 0#64) rfl rfl (by rfl)
  refine sg.of_det rfl ?_
  refine sg.of_det rfl ?_
  refine sg.of_det rfl ?_
  refine sg.of_det rfl ?_
  refine sg.of_exprPure (by unfold stepExprPure readPlace; simp only [hPI]; rfl) ?_
  refine sg.of_det rfl ?_
  refine sg.of_det rfl ?_
  refine sg.of_exprPure (by
    unfold stepExprPure
    simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, bind, Option.bind_some,
      assignOpToBin?, writePlace_scalar (rfl : scalarKind? sizeTd = some (.int .u64))
        (show castVal m1 sizeTd (ofIntCast .i32 0) = some (.int .u64 0#64) from rfl) hwr2]; rfl) ?_
  refine sg.of_det rfl ?_
  have hArrLoop : niv.toNat = 0 ∨ ∃ (b' : BlockId) (o' : Nat), iv = .ptr b' (Int64.ofInt (o' : Int)) ∧
      (∀ (m' : Mem) (i : Nat), i < niv.toNat →
        PCMSt m' (StackSlot prog.tags bLoc sizeTd (.int .u64 (BitVec.ofNat 64 i)) ∗
          StackSlot prog.tags b2 sizeTd (.int .u64 niv) ∗
          StackSlot prog.tags b1 (.ptr (.const_ settingsEntryTy)) iv ∗
          (if niv.toNat = 0 then pemp
           else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))) F →
        (∃ blk', m'.blocks b' = some blk' ∧ o' + 8 * niv.toNat ≤ blk'.size) ∧
        (∃ sid : BitVec 32, readVal prog.tags m' b' (Int64.ofInt ((o' + 8 * i : Nat) : Int)) i32Td = some (.int .i32 sid)) ∧
        (∃ sval : BitVec 32, readVal prog.tags m' b' (Int64.ofInt ((o' + 8 * i + 4 : Nat) : Int)) u32Td = some (.int .u32 sval))) := by
    rcases hArrPre with h0 | ⟨rfl, hbInit, hhi, hreads⟩
    · exact Or.inl h0
    · by_cases h0 : niv.toNat = 0
      · exact Or.inl h0
      · right
        refine ⟨b, o, rfl, fun m' i hi hStM => ?_⟩
        have hStSl : PCMSt m' (BlockInfo b (BlockMeta.ofBlock blk) ∗
            PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)) ∗
            (StackSlot prog.tags bLoc sizeTd (.int .u64 (BitVec.ofNat 64 i)) ∗
             StackSlot prog.tags b2 sizeTd (.int .u64 niv) ∗
             StackSlot prog.tags b1 (.ptr (.const_ settingsEntryTy)) (.ptr b (Int64.ofInt (o : Int))))) F := by
          simp only [h0, ↓reduceIte] at hStM; exact hStM.conseq (by pcm_cancel)
        obtain ⟨blk', hb', hbm'⟩ := PCMSt.lookup_block_pos hStSl (by rw [blkSlice_length]; omega)
        obtain ⟨hsidSome, hsvalSome⟩ := hreads i hi
        obtain ⟨vId, hvId⟩ := Option.isSome_iff_exists.mp hsidSome
        obtain ⟨sid, rfl⟩ := readVal_i32_exists hvId
        obtain ⟨vVal, hvVal⟩ := Option.isSome_iff_exists.mp hsvalSome
        obtain ⟨sval, rfl⟩ := readVal_u32_exists hvVal
        have hvId' : readVal prog.tags mInit b (Int64.ofInt ((o + 8 * i : Nat) : Int)) i32Td = some (.int .i32 sid) := hvId
        have hvVal' : readVal prog.tags mInit b (Int64.ofInt ((o + 8 * i + 4 : Nat) : Int)) u32Td = some (.int .u32 sval) := hvVal
        have hkb1 : IntKind.i32.bytes = 4 := rfl
        have hkb2 : IntKind.u32.bytes = 4 := rfl
        have hRdSid' := readVal_of_pointsToRaw_slice hbInit hStSl (k := .i32) rfl (by omega) (by omega) hhi hvId'
        have hRdSval' := readVal_of_pointsToRaw_slice hbInit hStSl (k := .u32) rfl (by omega) (by omega) hhi hvVal'
        have hSzEq : blk'.size = blk.size := congrArg BlockMeta.size hbm'
        exact ⟨⟨blk', hb', hSzEq ▸ hhi⟩, ⟨sid, hRdSid'⟩, ⟨sval, hRdSval'⟩⟩
  exact iv_check_loop_exec sg hszEntry hflId hflVal hArrLoop hk niv.toNat 0#64 m2 (Nat.zero_le _) (by simp) hSt2

private theorem iv_check_body {prog : Prog} {cfg : PointerConfig} {n : Nat}
    (hszEntry : sizeofTy prog.tags (.const_ settingsEntryTy) = 8)
    (hflId : fieldLayout? prog.tags (.const_ settingsEntryTy) "settings_id" = some (0, i32Td))
    (hflVal : fieldLayout? prog.tags (.const_ settingsEntryTy) "value" = some (4, u32Td)) :
    PCMBodyValid prog cfg ng2ExtNoAlloc n "nghttp2_iv_check"
      frameTU_fn_nghttp2_iv_check (ivCheckSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "iv", ty := .ptr (.const_ settingsEntryTy) }, { name := "niv", ty := sizeTd }] (.int .i32)
    frameTU_fn_nghttp2_iv_check.body
    (ivCheckSpec prog.tags).pre (ivCheckSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨iv, niv, b, o, blk, mInit⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, ivCheckSpec] at hSt ⊢
  obtain ⟨⟨hargs, _, hArrPre⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 hr1; injection hr1 with ha2; subst a1 a2
  have hSt0 : PCMSt m0 (StackSlot prog.tags b2 sizeTd (.int .u64 niv) ∗
      StackSlot prog.tags b1 (.ptr (.const_ settingsEntryTy)) iv ∗
      (if niv.toNat = 0 then pemp
       else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))) F :=
    hSt.conseq (by pcm_cancel)
  dsimp only [frameTU_fn_nghttp2_iv_check]
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.localDecl_none_pcm rfl (rfl : scalarKind? sizeTd = some (.int .u64)) rfl hSt0 ?_
  intro bLoc m1 hSt1
  exact iv_check_after_alloc stepGoal_wp hszEntry hflId hflVal hArrPre hSt1 fun rv mEnd hrv hsEnd =>
    hk (.int .i32 rv) mEnd os
      (hsEnd.intro_pure_left (by rcases hrv with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)) trivial

private theorem iv_check_reaches {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s : RunState} {iv : Val} {niv : BitVec 64} {b : BlockId} {o : Nat} {blk : Block}
    {env : Env} {m : Mem} {os : OSState} {F : Heaplet}
    (hszEntry : sizeofTy prog.tags (.const_ settingsEntryTy) = 8)
    (hflId : fieldLayout? prog.tags (.const_ settingsEntryTy) "settings_id" = some (0, i32Td))
    (hflVal : fieldLayout? prog.tags (.const_ settingsEntryTy) "value" = some (4, u32Td))
    (hfn : prog.fns "nghttp2_iv_check" = some frameTU_fn_nghttp2_iv_check)
    (hd : stepDet prog cfg s = some (.callFn "nghttp2_iv_check"
      (.fnPtr (.int .i32) [.ptr (.const_ settingsEntryTy), sizeTd] false)
      [(iv, .void), (.int .u64 niv, .void)] [] .returnVal env [] m os (.stop (.int .i32))))
    (hco : coerceCallArgs m [.ptr (.const_ settingsEntryTy), sizeTd] false
      [(iv, .void), (.int .u64 niv, .void)] = some [iv, .int .u64 niv])
    (hArrPre : niv.toNat = 0 ∨ (iv = .ptr b (Int64.ofInt (o : Int)) ∧
      m.blocks b = some blk ∧ o + 8 * niv.toNat ≤ blk.size ∧
      ∀ i < niv.toNat,
        (readVal prog.tags m b (Int64.ofInt ((o + 8 * i : Nat) : Int)) (.int .i32)).isSome ∧
        (readVal prog.tags m b (Int64.ofInt ((o + 8 * i + 4 : Nat) : Int)) (.int .u32)).isSome))
    (hStPre : PCMSt m (if niv.toNat = 0 then pemp
      else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat))) F) :
    ∃ rv m' os', Star (Step prog cfg ext) s (.returned rv m' os') := by
  have hco' : coerceCallArgs m (frameTU_fn_nghttp2_iv_check.params.map (·.ty)) false
      [(iv, .void), (.int .u64 niv, .void)] = some [iv, .int .u64 niv] := hco
  obtain ⟨_, hcan⟩ := coerceCallArgs_paramsCanon
    (fun p hp => by simp [frameTU_fn_nghttp2_iv_check] at hp; rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩) hco'
  obtain ⟨⟨cEnv, cBlks, mB, hpush⟩, hpushAll⟩ :=
    pushCallParams_pcm (tags := prog.tags) (idx := 0)
      (env0 := prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv) (blks0 := []) hcan hStPre
  obtain ⟨newBlks, rfl, rfl, hStB0⟩ := hpushAll _ _ _ _ hpush
  have hblen := PCMSt.paramSlots_length hStB0
  simp only [frameTU_fn_nghttp2_iv_check, List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  simp only [frameTU_fn_nghttp2_iv_check, List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_nil, List.map_cons, List.map_nil, ParamSlots] at hpush hStB0 ⊢
  have hStB : PCMSt mB (StackSlot prog.tags b2 sizeTd (.int .u64 niv) ∗
      StackSlot prog.tags b1 (.ptr (.const_ settingsEntryTy)) iv ∗
      (if niv.toNat = 0 then pemp
       else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))) F :=
    hStB0.conseq (by pcm_cancel)
  have hStepCall : Step prog cfg ext s
      (.running (.stmt frameTU_fn_nghttp2_iv_check.body)
        (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv))
        [b2, b1] mB os (.callFrame env [] (.int .i32) frameTU_fn_nghttp2_iv_check.body [] .returnVal (.stop (.int .i32)))) :=
    Step.call_internal hd hfn hco hpush
  -- Allocate local `size_t i;` at base 0
  have hszL : max 1 (sizeofTy prog.tags sizeTd) < ptrDiffLimit := by
    rw [sizeofTy_scalar prog.tags (rfl : scalarKind? sizeTd = some (.int .u64)), ptrDiffLimit_val]; decide
  have halL : 0 < max 1 (alignofTy prog.tags sizeTd) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have halPosL : 0 < alignofTy prog.tags sizeTd := by
    rw [alignofTy_scalar prog.tags (rfl : scalarKind? sizeTd = some (.int .u64))]; decide
  have hbaL : (0 : UInt64).toNat % max 1 (alignofTy prog.tags sizeTd) = 0 := Nat.zero_mod _
  let allocRes := mB.alloc (max 1 (sizeofTy prog.tags sizeTd)) (max 1 (alignofTy prog.tags sizeTd))
    .rw .stack 0 (fun _ => .undef) hszL halL hbaL
  have hStC : PCMSt allocRes.2 (StackSlotUninit prog.tags allocRes.1 sizeTd ∗
      StackSlot prog.tags b2 sizeTd (.int .u64 niv) ∗
      StackSlot prog.tags b1 (.ptr (.const_ settingsEntryTy)) iv ∗
      (if niv.toNat = 0 then pemp
       else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))) F :=
    PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := sizeTd) hStB hszL halL hbaL halPosL
  have hStep1 : Step prog cfg ext
      (.running (.stmt frameTU_fn_nghttp2_iv_check.body)
        (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1] mB os
        (.callFrame env [] (.int .i32) frameTU_fn_nghttp2_iv_check.body [] .returnVal (.stop (.int .i32))))
      (.running (.stmt (.decl { name := "i", ty := sizeTd }))
        (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [] mB os
        (.stmts [ivCheckForStmt, .returnStmt (some (.lit 1))]
          (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
            (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
            (.callFrame env [] (.int .i32) frameTU_fn_nghttp2_iv_check.body [] .returnVal (.stop (.int .i32)))))) :=
    Step.det rfl
  have hStep2 : Step prog cfg ext
      (.running (.stmt (.decl { name := "i", ty := sizeTd }))
        (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [] mB os
        (.stmts [ivCheckForStmt, .returnStmt (some (.lit 1))]
          (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
            (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
            (.callFrame env [] (.int .i32) frameTU_fn_nghttp2_iv_check.body [] .returnVal (.stop (.int .i32))))))
      (.running (.stmt (.decls [{ name := "i", ty := sizeTd }]))
        (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [] mB os
        (.stmts [ivCheckForStmt, .returnStmt (some (.lit 1))]
          (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
            (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
            (.callFrame env [] (.int .i32) frameTU_fn_nghttp2_iv_check.body [] .returnVal (.stop (.int .i32)))))) :=
    Step.det rfl
  have hStep3 : Step prog cfg ext
      (.running (.stmt (.decls [{ name := "i", ty := sizeTd }]))
        (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [] mB os
        (.stmts [ivCheckForStmt, .returnStmt (some (.lit 1))]
          (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
            (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
            (.callFrame env [] (.int .i32) frameTU_fn_nghttp2_iv_check.body [] .returnVal (.stop (.int .i32))))))
      (.running (.stmt (.decls []))
        (("i", allocRes.1, sizeTd) :: ("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv))
        [allocRes.1] allocRes.2 os
        (.stmts [ivCheckForStmt, .returnStmt (some (.lit 1))]
          (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
            (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
            (.callFrame env [] (.int .i32) frameTU_fn_nghttp2_iv_check.body [] .returnVal (.stop (.int .i32)))))) :=
    Step.localDecl (d := { name := "i", ty := sizeTd }) (init? := none) rfl hszL halL hbaL rfl rfl
  have hReachAfter : ∃ rv m' os', Star (Step prog cfg ext)
      (.running (.stmt (.decls []))
        (("i", allocRes.1, sizeTd) :: ("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
          (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv))
        [allocRes.1] allocRes.2 os
        (.stmts [ivCheckForStmt, .returnStmt (some (.lit 1))]
          (.blockEnd (("niv", b2, sizeTd) :: ("iv", b1, .ptr (.const_ settingsEntryTy)) ::
            (prog.fnStatics "nghttp2_iv_check" ++ prog.globalEnv)) [b2, b1]
            (.callFrame env [] (.int .i32) frameTU_fn_nghttp2_iv_check.body [] .returnVal (.stop (.int .i32))))))
      (.returned rv m' os') := by
    refine iv_check_after_alloc stepGoal_reaches hszEntry hflId hflVal hArrPre hStC ?_
    intro rv mEnd _ _
    refine ⟨.int .i32 rv, mEnd.freeStack [], os, .tail (.refl _) (.det ?_)⟩
    unfold stepDet
    simp only [Cont.topRetTy, CTy.isVoid, Option.bind_some, Option.map_some,
      castVal_int_self mEnd (.int .i32) .i32 rfl rv, unwindReturn]; rfl
  obtain ⟨rv, m', os', hstRest⟩ := hReachAfter
  exact ⟨rv, m', os',
    star_trans (.tail (.tail (.tail (.tail (.refl _) hStepCall) hStep1) hStep2) hStep3) hstRest⟩

/-! ## 9. Top-Level TU Dispatch (`frame_calls`) -/

theorem frame_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ frameTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [frameTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. nghttp2_frame_priority_free
    dsimp only [nghttp2_frame_priority_free_contract, frameTU_fn_nghttp2_frame_priority_free] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcall, hsafe, hterm, hfin⟩ := frame_noop_free_call_ok (fname := "nghttp2_frame_priority_free") (ty := framePriorityTy) kept
      rfl rfl rfl rfl rfl rfl rfl hty (by decide)
    exact ⟨s, hcall, hsafe, hterm, fun rv m' os' hst => by
      obtain ⟨h1, h2, _, h4, h5⟩ := hfin rv m' os' hst; cases h2
      exact ⟨h1, rfl, trivial,
        ⟨fun k hk _ => h4.1 k hk (by simp), fun k blk' hn hs _ => h4.2 k blk' hn hs (by simp)⟩, h5⟩⟩
  · -- 2. nghttp2_frame_rst_stream_free
    dsimp only [nghttp2_frame_rst_stream_free_contract, frameTU_fn_nghttp2_frame_rst_stream_free] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcall, hsafe, hterm, hfin⟩ := frame_noop_free_call_ok (fname := "nghttp2_frame_rst_stream_free") (ty := frameRstStreamTy) kept
      rfl rfl rfl rfl rfl rfl rfl hty (by decide)
    exact ⟨s, hcall, hsafe, hterm, fun rv m' os' hst => by
      obtain ⟨h1, h2, _, h4, h5⟩ := hfin rv m' os' hst; cases h2
      exact ⟨h1, rfl, trivial,
        ⟨fun k hk _ => h4.1 k hk (by simp), fun k blk' hn hs _ => h4.2 k blk' hn hs (by simp)⟩, h5⟩⟩
  · -- 3. nghttp2_frame_ping_free
    dsimp only [nghttp2_frame_ping_free_contract, frameTU_fn_nghttp2_frame_ping_free] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcall, hsafe, hterm, hfin⟩ := frame_noop_free_call_ok (fname := "nghttp2_frame_ping_free") (ty := framePingTy) kept
      rfl rfl rfl rfl rfl rfl rfl hty (by decide)
    exact ⟨s, hcall, hsafe, hterm, fun rv m' os' hst => by
      obtain ⟨h1, h2, _, h4, h5⟩ := hfin rv m' os' hst; cases h2
      exact ⟨h1, rfl, trivial,
        ⟨fun k hk _ => h4.1 k hk (by simp), fun k blk' hn hs _ => h4.2 k blk' hn hs (by simp)⟩, h5⟩⟩
  · -- 4. nghttp2_frame_window_update_free
    dsimp only [nghttp2_frame_window_update_free_contract, frameTU_fn_nghttp2_frame_window_update_free] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcall, hsafe, hterm, hfin⟩ := frame_noop_free_call_ok (fname := "nghttp2_frame_window_update_free") (ty := frameWindowUpdateTy) kept
      rfl rfl rfl rfl rfl rfl rfl hty (by decide)
    exact ⟨s, hcall, hsafe, hterm, fun rv m' os' hst => by
      obtain ⟨h1, h2, _, h4, h5⟩ := hfin rv m' os' hst; cases h2
      exact ⟨h1, rfl, trivial,
        ⟨fun k hk _ => h4.1 k hk (by simp), fun k blk' hn hs _ => h4.2 k blk' hn hs (by simp)⟩, h5⟩⟩
  · -- 5. nghttp2_frame_trail_padlen
    dsimp only [nghttp2_frame_trail_padlen_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | ⟨padV, _ | _⟩⟩ <;> try cases hlen
    have hFrameTy : ValHasCTy (.ptr frameUnionTy) frame := hty (.ptr frameUnionTy) frame (by
      change (CTy.ptr frameUnionTy, frame) ∈ [(CTy.ptr frameUnionTy, frame), (sizeTd, padV)]; simp)
    have hPadTy : ValHasCTy sizeTd padV := hty sizeTd padV (by
      change (sizeTd, padV) ∈ [(CTy.ptr frameUnionTy, frame), (sizeTd, padV)]; simp)
    obtain ⟨padlen, rfl⟩ := hPadTy
    have hfn : linked.fns "nghttp2_frame_trail_padlen" = some frameTU_fn_nghttp2_frame_trail_padlen := rfl
    have hproto : linked.fnProtos "nghttp2_frame_trail_padlen" = some (sizeTd, [.ptr frameUnionTy, sizeTd], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_frame_trail_padlen" [frame, .int .u64 padlen] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_frame_trail_padlen"
        (.fnPtr sizeTd [.ptr frameUnionTy, sizeTd] false)
        [(frame, .void), (.int .u64 padlen, .void)] [] .returnVal versionEnv [] m os (.stop sizeTd)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr frameUnionTy, sizeTd] false [(frame, .void), (.int .u64 padlen, .void)] =
        some [frame, .int .u64 padlen] := by
      have h1 := castVal_ptr_of_valHasCTy m hFrameTy
      have h2 := castVal_int_self m sizeTd .u64 rfl padlen
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, h1, h2]
    by_cases h0 : padlen.toNat = 0
    · have hpad0 : padlen = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
      subst hpad0
      have hpreSt : PCMSt m (trailPadlenZeroSpec.pre frame [frame, .int .u64 0#64]) (frameHalfPCM m (writes [])) :=
        (of_frameHalf_emp (allowed := writes []) m).intro_pure_left ⟨rfl, hFrameTy⟩
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_frame_trail_padlen" trailPadlenZeroSpec :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun i => trail_padlen_zero_body (n := i)) n
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ rv = .int .u64 0#64) := by
        intro n
        refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨.int .u64 0#64, castVal_int_self m' sizeTd .u64 rfl 0#64, hsQ, rfl⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun p hp => by simp [frameTU_fn_nghttp2_frame_trail_padlen] at hp; rcases hp with rfl | rfl <;> rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hfrN : FramePreserved m m' (fun _ => False) :=
        ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
         fun k blk' hn hs _ => hfr.2 k blk' hn hs (by simp [writes])⟩
      exact ⟨fun h => absurd h (by decide), ⟨_, rfl⟩, Nat.le_refl _, hfrN,
        globalsKept_of_framePreserved_empty kept hfr⟩
    · have hfi : FieldInit linked.tags m frame "nghttp2_frame_hd" "flags" := by
        rcases hpre with hp0 | hfi
        · exact False.elim (h0 hp0)
        · exact hfi
      obtain ⟨flV, hrfFl⟩ := Option.isSome_iff_exists.mp hfi
      obtain ⟨b, off, rfl⟩ := ptr_of_readField_eq_some hrfFl
      have hrfFl' : readVal linked.tags m b (Int64.ofInt (off.toInt + (13 : Nat))) u8Td = some flV := by
        unfold readField? at hrfFl; rw [frameHd_field_flags] at hrfFl
        simpa [bind, Option.bind] using hrfFl
      obtain ⟨fl, rfl⟩ := readVal_u8_exists hrfFl'
      obtain ⟨oFl, hadd13a, _, hStFl⟩ :=
        of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? u8Td = some (.int .u8)) hrfFl'
      have hadd13 : Int64.ofInt ((Int64.ofInt (off.toInt + (0 : Nat))).toInt + (13 : Nat)) = Int64.ofInt (oFl : Int) := by
        have h0' : Int64.ofInt (off.toInt + (0 : Nat)) = off := by
          simp only [Int.ofNat_zero, Int.add_zero]
          cases off with | ofUInt64 u =>
            cases u with | ofBitVec bv =>
              change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
              congr 2; exact BitVec.ofInt_toInt
        rw [h0', hadd13a]
      have hpreSt : PCMSt m ((trailPadlenPosSpec linked.tags).pre (b, off, oFl, fl, padlen)
          [.ptr b off, .int .u64 padlen]) (frameHalfPCM m (writes [])) :=
        hStFl.intro_pure_left ⟨rfl, h0, hadd13⟩
      have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_frame_trail_padlen"
          (trailPadlenPosSpec linked.tags) :=
        fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
          (fun i => trail_padlen_pos_body frameUnion_field_hd frameHd_ty_field_flags rfl
            linked_enum_flag_padded (n := i)) n
      have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
          PCMSt m' (PointsTo linked.tags b oFl Frac.half u8Td (.int .u8 fl)) (frameHalfPCM m (writes [])) ∧
          ∃ r : BitVec 64, rv = .int .u64 r ∧ r.toNat ≤ padlen.toNat) := by
        intro n
        refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
        intro rv m' os' hsPost _
        obtain ⟨⟨r, rfl, hle⟩, hsQ⟩ := hsPost.elim_pure_left
        exact ⟨.int .u64 r, castVal_int_self m' sizeTd .u64 rfl r, hsQ, ⟨r, rfl, hle⟩⟩
      obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
      have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
      have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
        terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
          (fun p hp => by simp [frameTU_fn_nghttp2_frame_trail_padlen] at hp; rcases hp with rfl | rfl <;> rfl)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
      refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
      obtain ⟨_, ⟨r, rfl, hle⟩, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
      have hfrN : FramePreserved m m' (fun _ => False) :=
        ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
         fun k blk' hn hs _ => hfr.2 k blk' hn hs (by simp [writes])⟩
      exact ⟨fun h => absurd h (by decide), ⟨_, rfl⟩, hle, hfrN,
        globalsKept_of_framePreserved_empty kept hfr⟩
  · -- 6. nghttp2_frame_data_free
    dsimp only [nghttp2_frame_data_free_contract, frameTU_fn_nghttp2_frame_data_free] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcall, hsafe, hterm, hfin⟩ := frame_noop_free_call_ok (fname := "nghttp2_frame_data_free") (ty := frameDataTy) kept
      rfl rfl rfl rfl rfl rfl rfl hty (by decide)
    exact ⟨s, hcall, hsafe, hterm, fun rv m' os' hst => by
      obtain ⟨h1, h2, _, h4, h5⟩ := hfin rv m' os' hst; cases h2
      exact ⟨h1, rfl, trivial,
        ⟨fun k hk _ => h4.1 k hk (by simp), fun k blk' hn hs _ => h4.2 k blk' hn hs (by simp)⟩, h5⟩⟩
  · -- 7. nghttp2_frame_extension_free
    dsimp only [nghttp2_frame_extension_free_contract, frameTU_fn_nghttp2_frame_extension_free] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcall, hsafe, hterm, hfin⟩ := frame_noop_free_call_ok (fname := "nghttp2_frame_extension_free") (ty := frameExtensionTy) kept
      rfl rfl rfl rfl rfl rfl rfl hty (by decide)
    exact ⟨s, hcall, hsafe, hterm, fun rv m' os' hst => by
      obtain ⟨h1, h2, _, h4, h5⟩ := hfin rv m' os' hst; cases h2
      exact ⟨h1, rfl, trivial,
        ⟨fun k hk _ => h4.1 k hk (by simp), fun k blk' hn hs _ => h4.2 k blk' hn hs (by simp)⟩, h5⟩⟩
  · -- 8. nghttp2_frame_priority_len
    dsimp only [nghttp2_frame_priority_len_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨flV, _ | _⟩ <;> try cases hlen
    obtain ⟨fl, rfl⟩ := hty u8Td flV (by change (u8Td, flV) ∈ [(u8Td, flV)]; simp)
    have hfn : linked.fns "nghttp2_frame_priority_len" = some frameTU_fn_nghttp2_frame_priority_len := rfl
    have hproto : linked.fnProtos "nghttp2_frame_priority_len" = some (sizeTd, [u8Td], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_frame_priority_len" [.int .u8 fl] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_frame_priority_len"
        (.fnPtr sizeTd [u8Td] false) [(.int .u8 fl, .void)] [] .returnVal versionEnv [] m os (.stop sizeTd)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [u8Td] false [(.int .u8 fl, .void)] = some [.int .u8 fl] := by
      have hc := castVal_int_self m u8Td .u8 rfl fl; simp [coerceCallArgs, hc]
    have hpreSt : PCMSt m (priorityLenSpec.pre fl [.int .u8 fl]) (frameHalfPCM m (writes [])) :=
      (of_frameHalf_emp (allowed := writes []) m).intro_pure_left rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_frame_priority_len" priorityLenSpec :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => priority_len_body rfl linked_enum_flag_priority (n := i)) n
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' pemp (frameHalfPCM m (writes [])) ∧
        (rv = .int .u64 0#64 ∨ rv = .int .u64 5#64)) := by
      intro n
      refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      refine ⟨.int .u64 (if (fl.toNat &&& 32) ≠ 0 then 5#64 else 0#64),
        castVal_int_self m' sizeTd .u64 rfl _, hsQ, ?_⟩
      by_cases hnz : (fl.toNat &&& 32) ≠ 0
      · right; simp [hnz]
      · left; simp [hnz]
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun p hp => by simp [frameTU_fn_nghttp2_frame_priority_len] at hp; subst hp; rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have htyRet : ValHasCTy sizeTd rv := by rcases hrv with rfl | rfl <;> exact ⟨_, rfl⟩
    have hfrN : FramePreserved m m' (fun _ => False) :=
      ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
       fun k blk' hn hs _ => hfr.2 k blk' hn hs (by simp [writes])⟩
    exact ⟨fun h => absurd h (by decide), htyRet,
      by dsimp only; rcases hrv with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl, hfrN,
      globalsKept_of_framePreserved_empty kept hfr⟩
  · -- 9. nghttp2_frame_headers_payload_nv_offset
    dsimp only [nghttp2_frame_headers_payload_nv_offset_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | _⟩ <;> try cases hlen
    obtain ⟨flV, hrfFl⟩ := Option.isSome_iff_exists.mp hpre
    obtain ⟨b, off, rfl⟩ := ptr_of_readField_eq_some hrfFl
    have hrfFl' : readVal linked.tags m b (Int64.ofInt (off.toInt + (13 : Nat))) u8Td = some flV := by
      unfold readField? at hrfFl; rw [frameHd_field_flags] at hrfFl
      simpa [bind, Option.bind] using hrfFl
    obtain ⟨fl, rfl⟩ := readVal_u8_exists hrfFl'
    obtain ⟨oFl, hadd13a, _, hStFl⟩ :=
      of_frameHalf_readVal_half (allowed := writes []) (rfl : scalarKind? u8Td = some (.int .u8)) hrfFl'
    have hadd13 : Int64.ofInt ((Int64.ofInt (off.toInt + (0 : Nat))).toInt + (13 : Nat)) = Int64.ofInt (oFl : Int) := by
      have h0' : Int64.ofInt (off.toInt + (0 : Nat)) = off := by
        simp only [Int.ofNat_zero, Int.add_zero]
        cases off with | ofUInt64 u =>
          cases u with | ofBitVec bv =>
            change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
            congr 2; exact BitVec.ofInt_toInt
      rw [h0', hadd13a]
    have hfn : linked.fns "nghttp2_frame_headers_payload_nv_offset" = some frameTU_fn_nghttp2_frame_headers_payload_nv_offset := rfl
    have hproto : linked.fnProtos "nghttp2_frame_headers_payload_nv_offset" = some (sizeTd, [.ptr frameHeadersTy], false) := rfl
    have hfnPL : linked.fns "nghttp2_frame_priority_len" = some frameTU_fn_nghttp2_frame_priority_len := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_frame_headers_payload_nv_offset" [.ptr b off] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_frame_headers_payload_nv_offset"
        (.fnPtr sizeTd [.ptr frameHeadersTy] false) [(.ptr b off, .void)] [] .returnVal versionEnv [] m os (.stop sizeTd)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr frameHeadersTy] false [(.ptr b off, .void)] = some [.ptr b off] := rfl
    have hpreSt : PCMSt m ((headersNvOffsetSpec linked.tags).pre (b, off, oFl, fl) [.ptr b off])
        (frameHalfPCM m (writes [])) := hStFl.intro_pure_left ⟨rfl, hadd13⟩
    have hPLValid : ∀ i, PCMFnValid linked strict ng2ExtNoAlloc i "nghttp2_frame_priority_len" priorityLenSpec :=
      fun i => PCMBodyValid.to_fnValid hfnPL ⟨rfl, rfl, rfl⟩
        (fun j => priority_len_body rfl linked_enum_flag_priority (n := j)) i
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_frame_headers_payload_nv_offset"
        (headersNvOffsetSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => headers_nv_offset_body frameHeaders_field_hd frameHd_ty_field_flags
          (fun j _ => hPLValid j) rfl linked_enum_priority_len rfl (n := i)) n
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsTo linked.tags b oFl Frac.half u8Td (.int .u8 fl)) (frameHalfPCM m (writes [])) ∧
        (rv = .int .u64 0#64 ∨ rv = .int .u64 5#64)) := by
      intro n
      refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      refine ⟨.int .u64 (if (fl.toNat &&& 32) ≠ 0 then 5#64 else 0#64),
        castVal_int_self m' sizeTd .u64 rfl _, hsQ, ?_⟩
      by_cases hnz : (fl.toNat &&& 32) ≠ 0
      · right; simp [hnz]
      · left; simp [hnz]
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hctPL : CalleeTerminates linked strict Libc.ExtStep "nghttp2_frame_priority_len" :=
      calleeTerminates_internal (fun _ => false) hfnPL rfl
        (fun p hp => by simp [frameTU_fn_nghttp2_frame_priority_len] at hp; subst hp; rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun g => g == "nghttp2_frame_priority_len") hd hfn rfl
        (fun p hp => by simp [frameTU_fn_nghttp2_frame_headers_payload_nv_offset] at hp; subst hp; rfl)
        (fun sym hsym => by simp at hsym; subst hsym; rfl)
        (fun g hg => by simp at hg; subst hg; exact linked_enum_priority_len)
        (fun g hg => by simp at hg; subst hg; exact hctPL) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have htyRet : ValHasCTy sizeTd rv := by rcases hrv with rfl | rfl <;> exact ⟨_, rfl⟩
    have hfrN : FramePreserved m m' (fun _ => False) :=
      ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
       fun k blk' hn hs _ => hfr.2 k blk' hn hs (by simp [writes])⟩
    exact ⟨fun h => absurd h (by decide), htyRet,
      by dsimp only; rcases hrv with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl, hfrN,
      globalsKept_of_framePreserved_empty kept hfr⟩
  · -- 10. nghttp2_frame_unpack_settings_payload
    dsimp only [nghttp2_frame_unpack_settings_payload_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | ⟨iv, _ | ⟨nivV, _ | _⟩⟩⟩ <;> try cases hlen
    have hIvTy : ValHasCTy (.ptr settingsEntryTy) iv := hty (.ptr settingsEntryTy) iv (by
      change (CTy.ptr settingsEntryTy, iv) ∈ [(CTy.ptr frameSettingsTy, frame), (CTy.ptr settingsEntryTy, iv), (sizeTd, nivV)]; simp)
    have hNivTy : ValHasCTy sizeTd nivV := hty sizeTd nivV (by
      change (sizeTd, nivV) ∈ [(CTy.ptr frameSettingsTy, frame), (CTy.ptr settingsEntryTy, iv), (sizeTd, nivV)]; simp)
    obtain ⟨niv, rfl⟩ := hNivTy
    obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩ := hpre
    rw [frameSettings_size] at hin; rw [frameSettings_align] at hal
    unfold Mem.inBounds at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨hlo, hhi⟩ := hin
    have hhiNat : off.toInt.toNat + 32 ≤ blk.size := by omega
    have hoffEq : off = Int64.ofInt (off.toInt.toNat : Int) := int64_eq_ofNat hlo
    generalize ho : off.toInt.toNat = o at hhiNat hoffEq ⊢
    have hlim : o + 32 < ptrDiffLimit := by have := blk.sizeLt; omega
    subst hoffEq
    have hoInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hbaNat : (blk.baseAddr.toNat + o) % 8 = 0 := by
      unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
      rw [hoInt] at hal; omega
    let entries : List MultiSliceEntry := [(b, blk, o + 16, Frac.full, 8), (b, blk, o + 24, Frac.full, 8)]
    have hmulti : PCMSt m (multiSliceProp entries) (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      apply of_frameHalf_multi_raw
      · intro e he
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact ⟨hb, by dsimp only; omega, Or.inr ⟨_, List.Mem.head _, rfl⟩⟩
      · simp only [entries, multiSliceDisjoint, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨?_, fun _ h => False.elim h, trivial⟩
        intro e he _; rcases he with rfl; left; dsimp only; omega
    have h16 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ⊢
        PointsToAny linked.tags b (o + 16) sizeTd :=
      raw_pointsToAny_len (sizeofTy_scalar linked.tags (rfl : scalarKind? sizeTd = some (.int .u64))) hrw
        (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? sizeTd = some (.int .u64))]; change (blk.baseAddr.toNat + (o + 16)) % 8 = 0; omega)
        (by omega)
    have h24 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ⊢
        PointsToAny linked.tags b (o + 24) (.ptr settingsEntryTy) :=
      raw_pointsToAny_len (sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr settingsEntryTy) = some .ptr)) hrw
        (by rw [alignofTy_scalar linked.tags (rfl : scalarKind? (.ptr settingsEntryTy) = some .ptr)]; change (blk.baseAddr.toNat + (o + 24)) % 8 = 0; omega)
        (by omega)
    have hpreSt : PCMSt m ((unpackSettingsSpec linked.tags).pre (b, o, iv, niv)
        [.ptr b (Int64.ofInt (o : Int)), iv, .int .u64 niv])
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
      (hmulti.conseq (by
        dsimp only [entries, multiSliceProp]
        calc _ ⊢ PointsToAny linked.tags b (o + 16) sizeTd ∗ PointsToAny linked.tags b (o + 24) (.ptr settingsEntryTy) ∗ pemp :=
              psep_mono h16 (psep_mono_left h24)
          _ ⊢ _ := by pcm_cancel)).intro_pure_left ⟨rfl, hIvTy, hlim⟩
    have hfn : linked.fns "nghttp2_frame_unpack_settings_payload" = some frameTU_fn_nghttp2_frame_unpack_settings_payload := rfl
    have hproto : linked.fnProtos "nghttp2_frame_unpack_settings_payload" =
        some (.void, [.ptr frameSettingsTy, .ptr settingsEntryTy, sizeTd], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_frame_unpack_settings_payload"
        [.ptr b (Int64.ofInt (o : Int)), iv, .int .u64 niv] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_frame_unpack_settings_payload"
        (.fnPtr .void [.ptr frameSettingsTy, .ptr settingsEntryTy, sizeTd] false)
        [(.ptr b (Int64.ofInt (o : Int)), .void), (iv, .void), (.int .u64 niv, .void)] []
        .returnVal versionEnv [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr frameSettingsTy, .ptr settingsEntryTy, sizeTd] false
        [(.ptr b (Int64.ofInt (o : Int)), .void), (iv, .void), (.int .u64 niv, .void)] =
        some [.ptr b (Int64.ofInt (o : Int)), iv, .int .u64 niv] := by
      have h1 : castVal m (.ptr frameSettingsTy) (.ptr b (Int64.ofInt (o : Int))) = some (.ptr b (Int64.ofInt (o : Int))) := rfl
      have h2 := castVal_ptr_of_valHasCTy m hIvTy
      have h3 := castVal_int_self m sizeTd .u64 rfl niv
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, h1, h2, h3]
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_frame_unpack_settings_payload"
        (unpackSettingsSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => unpack_settings_body frameSettings_ty_field_niv frameSettings_ty_field_iv (n := i)) n
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsToRW linked.tags b (o + 16) sizeTd (.int .u64 niv) ∗
          PointsToRW linked.tags b (o + 24) (.ptr settingsEntryTy) iv)
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧ rv = .void) := by
      intro n
      refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      exact ⟨hsQ, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun p hp => by simp [frameTU_fn_nghttp2_frame_unpack_settings_payload] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hfeIv : FieldEq linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_settings" "iv" iv := by
      unfold FieldEq readField?; rw [frameSettings_field_iv]; simp only [bind, Option.bind, hoInt]
      have h : Int64.ofInt ((o : Int) + (24 : Nat)) = Int64.ofInt ((o + 24 : Nat) : Int) := by push_cast; rfl
      rw [h]; exact PCMSt.readVal_rw (hsQ.drop_left.conseq (psep_emp_right _).mpr)
    have hfeNiv : FieldEq linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_settings" "niv" (.int .u64 niv) := by
      unfold FieldEq readField?; rw [frameSettings_field_niv]; simp only [bind, Option.bind, hoInt]
      have h : Int64.ofInt ((o : Int) + (16 : Nat)) = Int64.ofInt ((o + 16 : Nat) : Int) := by push_cast; rfl
      rw [h]; exact PCMSt.readVal_rw hsQ
    refine ⟨fun h => absurd h (by decide), rfl, ⟨hfeIv, hfeNiv⟩, hfr, ?_⟩
    exact globalsKept_of_framePreserved_allowed kept (fun x hx => by
      simp only [writes, PtrBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨_, rfl, hEq⟩ := hx; injection hEq with hEq; subst hEq; exact hdisj b rfl) hfr
  · -- 11. nghttp2_frame_unpack_ping_payload
    dsimp only [nghttp2_frame_unpack_ping_payload_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨frame, _ | ⟨payload, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨⟨⟨bf, offF, blkf, rfl, hbf, hrwf, hinf, _⟩, hdisjF⟩,
      ⟨bp, offP, blkp, rfl, hbp, hinp, _⟩,
      ⟨bf', offF', bp', offP', foff, fty, heqF, heqP, hflO, hdisjFP⟩⟩ := hpre
    injection heqF with h1 h2; injection heqP with h3 h4; subst h1 h2 h3 h4
    rw [framePing_field_opaque_data, Option.some.injEq, Prod.mk.injEq] at hflO
    obtain ⟨rfl, rfl⟩ := hflO
    rw [framePing_size] at hinf
    unfold Mem.inBounds at hinf hinp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinf hinp
    obtain ⟨hlof, hhif⟩ := hinf; obtain ⟨hlop, hhip⟩ := hinp
    have hhifNat : offF.toInt.toNat + 24 ≤ blkf.size := by omega
    have hhipNat : offP.toInt.toNat + 8 ≤ blkp.size := by omega
    have hofEq : offF = Int64.ofInt (offF.toInt.toNat : Int) := int64_eq_ofNat hlof
    have hopEq : offP = Int64.ofInt (offP.toInt.toNat : Int) := int64_eq_ofNat hlop
    generalize hof : offF.toInt.toNat = of_ at hhifNat hofEq ⊢
    generalize hop : offP.toInt.toNat = op at hhipNat hopEq ⊢
    have hlimF : of_ + 24 < ptrDiffLimit := by have := blkf.sizeLt; omega
    have hlimP : op + 8 < ptrDiffLimit := by have := blkp.sizeLt; omega
    subst hofEq hopEq
    have hofInt : (Int64.ofInt (of_ : Int)).toInt = (of_ : Int) := by
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hopInt : (Int64.ofInt (op : Int)).toInt = (op : Int) := by
      have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
    have hadd16 : Int64.ofInt ((Int64.ofInt (of_ : Int)).toInt + (16 : Nat)) = Int64.ofInt ((of_ + 16 : Nat) : Int) := by
      rw [hofInt]; push_cast; rfl
    rw [hadd16] at hdisjFP
    have hdisjNat : bf = bp → (of_ + 16) + 8 ≤ op ∨ op + 8 ≤ of_ + 16 := by
      intro hEq; subst hEq
      unfold Libc.ptrDisjointOrEq at hdisjFP
      have hof16 : (Int64.ofInt ((of_ + 16 : Nat) : Int)).toInt = (of_ + 16 : Nat) := by
        have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
      simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, hof16, hopInt] at hdisjFP
      omega
    let entries : List MultiSliceEntry :=
      [(bf, blkf, of_ + 16, Frac.full, 8), (bp, blkp, op, Frac.half, 8)]
    have hmulti : PCMSt m (multiSliceProp entries) (frameHalfPCM m (writes [.ptr bf (Int64.ofInt (of_ : Int))])) := by
      apply of_frameHalf_multi_raw
      · intro e he
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hbf, by dsimp only; omega, Or.inr ⟨_, List.Mem.head _, rfl⟩⟩
        · exact ⟨hbp, by dsimp only; omega, Or.inl rfl⟩
      · simp only [entries, multiSliceDisjoint, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨?_, fun _ h => False.elim h, trivial⟩
        intro e he hbe; rcases he with rfl; have := hdisjNat hbe; dsimp only; omega
    have hpreSt : PCMSt m (unpackPingSpec.pre
        (bf, of_, BlockMeta.ofBlock blkf, blkSlice blkf (of_ + 16) 8,
         bp, op, BlockMeta.ofBlock blkp, blkSlice blkp op 8)
        [.ptr bf (Int64.ofInt (of_ : Int)), .ptr bp (Int64.ofInt (op : Int))])
        (frameHalfPCM m (writes [.ptr bf (Int64.ofInt (of_ : Int))])) :=
      (hmulti.conseq (by dsimp only [entries, multiSliceProp]; pcm_cancel)).intro_pure_left
        ⟨rfl, hrwf, blkSlice_length .., blkSlice_length .., hlimF, hlimP, hdisjFP⟩
    have hfn : linked.fns "nghttp2_frame_unpack_ping_payload" = some frameTU_fn_nghttp2_frame_unpack_ping_payload := rfl
    have hproto : linked.fnProtos "nghttp2_frame_unpack_ping_payload" =
        some (.void, [.ptr framePingTy, .ptr (.const_ u8Td)], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_frame_unpack_ping_payload"
        [.ptr bf (Int64.ofInt (of_ : Int)), .ptr bp (Int64.ofInt (op : Int))] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_frame_unpack_ping_payload"
        (.fnPtr .void [.ptr framePingTy, .ptr (.const_ u8Td)] false)
        [(.ptr bf (Int64.ofInt (of_ : Int)), .void), (.ptr bp (Int64.ofInt (op : Int)), .void)] []
        .returnVal versionEnv [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr framePingTy, .ptr (.const_ u8Td)] false
        [(.ptr bf (Int64.ofInt (of_ : Int)), .void), (.ptr bp (Int64.ofInt (op : Int)), .void)] =
        some [.ptr bf (Int64.ofInt (of_ : Int)), .ptr bp (Int64.ofInt (op : Int))] := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_frame_unpack_ping_payload"
        unpackPingSpec :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => unpack_ping_body framePing_ty_field_opaque_data linked_fns_memcpy linked_enum_memcpy rfl rfl (n := i)) n
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (BlockInfo bf (BlockMeta.ofBlock blkf) ∗ PointsToRaw bf (of_ + 16) Frac.full (blkSlice blkp op 8) ∗
          BlockInfo bp (BlockMeta.ofBlock blkp) ∗ PointsToRaw bp op Frac.half (blkSlice blkp op 8))
          (frameHalfPCM m (writes [.ptr bf (Int64.ofInt (of_ : Int))])) ∧ rv = .void) := by
      intro n
      refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      exact ⟨hsQ, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hctMc : CalleeTerminates linked strict Libc.ExtStep "memcpy" :=
      calleeTerminates_ext linked_fns_memcpy (libcExtStep_total "memcpy")
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun g => g == "memcpy") hd hfn rfl
        (fun p hp => by simp [frameTU_fn_nghttp2_frame_unpack_ping_payload] at hp; rcases hp with rfl | rfl <;> rfl)
        (fun sym hsym => by simp at hsym; subst hsym; rfl)
        (fun g hg => by simp at hg; subst hg; exact linked_enum_memcpy)
        (fun g hg => by simp at hg; subst hg; exact hctMc) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hRdOrig : m.readBytes bp (Int64.ofInt (op : Int)) 8 = some (blkSlice blkp op 8) := by
      unfold Mem.readBytes; rw [hbp]
      have hin : Mem.inBounds blkp (Int64.ofInt (op : Int)) 8 = true := by
        unfold Mem.inBounds; simp only [Bool.and_eq_true, decide_eq_true_eq, hopInt]; exact ⟨by omega, by omega⟩
      simp [hin, blkSlice, hopInt]
    have hRdNew : m'.readBytes bf (Int64.ofInt ((of_ + 16 : Nat) : Int)) 8 = some (blkSlice blkp op 8) := by
      have h := PCMSt.readBytes hsQ.drop_left (by rw [blkSlice_length]; decide)
      rwa [blkSlice_length] at h
    refine ⟨fun h => absurd h (by decide), rfl,
      ⟨bf, Int64.ofInt (of_ : Int), bp, Int64.ofInt (op : Int), 16, .array u8Td (some 8),
       blkSlice blkp op 8, rfl, rfl, framePing_field_opaque_data, hRdOrig, hadd16 ▸ hRdNew⟩, hfr, ?_⟩
    exact globalsKept_of_framePreserved_allowed kept (fun x hx => by
      simp only [writes, PtrBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨_, rfl, hEq⟩ := hx; injection hEq with hEq; subst hEq; exact hdisjF bf rfl) hfr
  · -- 12. nghttp2_nv_compare_name
    dsimp only [nghttp2_nv_compare_name_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨lhs, _ | ⟨rhs, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨l1, l2, lp, rp, hrfLn, hrfLlen, hrfRn, hrfRlen, hRdLp, hRdRp⟩ := hpre
    obtain ⟨bl, offL, rfl⟩ := ptr_of_readField_eq_some hrfLn
    obtain ⟨br, offR, rfl⟩ := ptr_of_readField_eq_some hrfRn
    obtain ⟨ba, offA, blka, rfl, hba, hinA, hconA⟩ := hRdLp
    obtain ⟨bb, offB, blkb, rfl, hbb, hinB, hconB⟩ := hRdRp
    unfold Mem.inBounds at hinA hinB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hinA hinB
    obtain ⟨hloA, hhiA⟩ := hinA; obtain ⟨hloB, hhiB⟩ := hinB
    have hhiANat : offA.toInt.toNat + min l1.toNat l2.toNat ≤ blka.size := by omega
    have hhiBNat : offB.toInt.toNat + min l1.toNat l2.toNat ≤ blkb.size := by omega
    have hoaEq : offA = Int64.ofInt (offA.toInt.toNat : Int) := int64_eq_ofNat hloA
    have hobEq : offB = Int64.ofInt (offB.toInt.toNat : Int) := int64_eq_ofNat hloB
    generalize hoa : offA.toInt.toNat = oa at hhiANat hoaEq hconA ⊢
    generalize hob : offB.toInt.toNat = ob at hhiBNat hobEq hconB ⊢
    subst hoaEq hobEq
    obtain ⟨bs1, hAllBs1⟩ := allConcreteBytes_blkSlice blka oa (min l1.toNat l2.toNat) hconA
    obtain ⟨bs2, hAllBs2⟩ := allConcreteBytes_blkSlice blkb ob (min l1.toNat l2.toNat) hconB
    have hrfLn' : readVal linked.tags m bl (Int64.ofInt (offL.toInt + (0 : Nat))) (.ptr u8Td) =
        some (.ptr ba (Int64.ofInt (oa : Int))) := by
      unfold readField? at hrfLn; rw [nv_field_name] at hrfLn; simpa [bind, Option.bind] using hrfLn
    have hrfLlen' : readVal linked.tags m bl (Int64.ofInt (offL.toInt + (16 : Nat))) sizeTd = some (.int .u64 l1) := by
      unfold readField? at hrfLlen; rw [nv_field_namelen] at hrfLlen; simpa [bind, Option.bind] using hrfLlen
    have hrfRn' : readVal linked.tags m br (Int64.ofInt (offR.toInt + (0 : Nat))) (.ptr u8Td) =
        some (.ptr bb (Int64.ofInt (ob : Int))) := by
      unfold readField? at hrfRn; rw [nv_field_name] at hrfRn; simpa [bind, Option.bind] using hrfRn
    have hrfRlen' : readVal linked.tags m br (Int64.ofInt (offR.toInt + (16 : Nat))) sizeTd = some (.int .u64 l2) := by
      unfold readField? at hrfRlen; rw [nv_field_namelen] at hrfRlen; simpa [bind, Option.bind] using hrfRlen
    obtain ⟨blkL1, bsL1, hbL1, hloL1, hhiL1, _, _, hencL1⟩ := readVal_to_raw (rfl : scalarKind? (.ptr u8Td) = some .ptr) hrfLn'
    obtain ⟨blkL2, bsL2, hbL2, hloL2, hhiL2, _, _, hencL2⟩ := readVal_to_raw (rfl : scalarKind? sizeTd = some (.int .u64)) hrfLlen'
    obtain ⟨blkR1, bsR1, hbR1, hloR1, hhiR1, _, _, hencR1⟩ := readVal_to_raw (rfl : scalarKind? (.ptr u8Td) = some .ptr) hrfRn'
    obtain ⟨blkR2, bsR2, hbR2, hloR2, hhiR2, _, _, hencR2⟩ := readVal_to_raw (rfl : scalarKind? sizeTd = some (.int .u64)) hrfRlen'
    have hszPtr : sizeofTy linked.tags (.ptr u8Td) = 8 := sizeofTy_scalar linked.tags (rfl : scalarKind? (.ptr u8Td) = some .ptr)
    have hszSz : sizeofTy linked.tags sizeTd = 8 := sizeofTy_scalar linked.tags (rfl : scalarKind? sizeTd = some (.int .u64))
    have hlenL1 : bsL1.length = 8 := (encodeTyped?_length linked.tags hencL1).1.trans hszPtr
    have hlenL2 : bsL2.length = 8 := (encodeTyped?_length linked.tags hencL2).1.trans hszSz
    have hlenR1 : bsR1.length = 8 := (encodeTyped?_length linked.tags hencR1).1.trans hszPtr
    have hlenR2 : bsR2.length = 8 := (encodeTyped?_length linked.tags hencR2).1.trans hszSz
    let oLn := (Int64.ofInt (offL.toInt + (0 : Nat))).toInt.toNat
    let oLlen := (Int64.ofInt (offL.toInt + (16 : Nat))).toInt.toNat
    let oRn := (Int64.ofInt (offR.toInt + (0 : Nat))).toInt.toNat
    let oRlen := (Int64.ofInt (offR.toInt + (16 : Nat))).toInt.toNat
    have haddL0 : Int64.ofInt (offL.toInt + (0 : Nat)) = Int64.ofInt (oLn : Int) := int64_eq_ofNat hloL1
    have haddL16 : Int64.ofInt (offL.toInt + (16 : Nat)) = Int64.ofInt (oLlen : Int) := int64_eq_ofNat hloL2
    have haddR0 : Int64.ofInt (offR.toInt + (0 : Nat)) = Int64.ofInt (oRn : Int) := int64_eq_ofNat hloR1
    have haddR16 : Int64.ofInt (offR.toInt + (16 : Nat)) = Int64.ofInt (oRlen : Int) := int64_eq_ofNat hloR2
    have hlimL1 : oLn + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkL1.sizeLt
    have hlimL2 : oLlen + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkL2.sizeLt
    have hlimR1 : oRn + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkR1.sizeLt
    have hlimR2 : oRlen + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blkR2.sizeLt
    let roEntries : List RoSliceEntry :=
      [(bl, blkL1, oLn, 8), (bl, blkL2, oLlen, 8), (br, blkR1, oRn, 8), (br, blkR2, oRlen, 8),
       (ba, blka, oa, min l1.toNat l2.toNat), (bb, blkb, ob, min l1.toNat l2.toNat)]
    have hro : PCMSt m (roSliceProp frac16 roEntries) (frameHalfPCM m (writes [])) := by
      apply of_frameHalf_ro_list _ (by simp [roEntries])
      intro e he
      simp only [roEntries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hbL1, by dsimp only; omega⟩
      · exact ⟨hbL2, by dsimp only; omega⟩
      · exact ⟨hbR1, by dsimp only; omega⟩
      · exact ⟨hbR2, by dsimp only; omega⟩
      · exact ⟨hba, by dsimp only; omega⟩
      · exact ⟨hbb, by dsimp only; omega⟩
    have hptL1 := raw_pointsTo_len (q := frac16) (rfl : scalarKind? (.ptr u8Td) = some .ptr) hszPtr hbL1 hlimL1 (haddL0 ▸ hrfLn')
    have hptL2 := raw_pointsTo_len (q := frac16) (rfl : scalarKind? sizeTd = some (.int .u64)) hszSz hbL2 hlimL2 (haddL16 ▸ hrfLlen')
    have hptR1 := raw_pointsTo_len (q := frac16) (rfl : scalarKind? (.ptr u8Td) = some .ptr) hszPtr hbR1 hlimR1 (haddR0 ▸ hrfRn')
    have hptR2 := raw_pointsTo_len (q := frac16) (rfl : scalarKind? sizeTd = some (.int .u64)) hszSz hbR2 hlimR2 (haddR16 ▸ hrfRlen')
    have hpreSt : PCMSt m (PointsTo linked.tags bl oLn frac16 (.ptr u8Td) (.ptr ba (Int64.ofInt (oa : Int))) ∗
        PointsTo linked.tags bl oLlen frac16 sizeTd (.int .u64 l1) ∗
        PointsTo linked.tags br oRn frac16 (.ptr u8Td) (.ptr bb (Int64.ofInt (ob : Int))) ∗
        PointsTo linked.tags br oRlen frac16 sizeTd (.int .u64 l2) ∗
        BlockInfo ba (BlockMeta.ofBlock blka) ∗ PointsToRaw ba oa frac16 (blkSlice blka oa (min l1.toNat l2.toNat)) ∗
        BlockInfo bb (BlockMeta.ofBlock blkb) ∗ PointsToRaw bb ob frac16 (blkSlice blkb ob (min l1.toNat l2.toNat)))
        (frameHalfPCM m (writes [])) :=
      hro.conseq (by
        dsimp only [roEntries, roSliceProp]
        calc _ ⊢ PointsTo linked.tags bl oLn frac16 (.ptr u8Td) (.ptr ba (Int64.ofInt (oa : Int))) ∗
                  PointsTo linked.tags bl oLlen frac16 sizeTd (.int .u64 l1) ∗
                  PointsTo linked.tags br oRn frac16 (.ptr u8Td) (.ptr bb (Int64.ofInt (ob : Int))) ∗
                  PointsTo linked.tags br oRlen frac16 sizeTd (.int .u64 l2) ∗
                  (BlockInfo ba (BlockMeta.ofBlock blka) ∗ PointsToRaw ba oa frac16 (blkSlice blka oa (min l1.toNat l2.toNat))) ∗
                  (BlockInfo bb (BlockMeta.ofBlock blkb) ∗ PointsToRaw bb ob frac16 (blkSlice blkb ob (min l1.toNat l2.toNat))) ∗ pemp :=
              psep_mono hptL1 (psep_mono hptL2 (psep_mono hptR1 (psep_mono_left hptR2)))
          _ ⊢ _ := by pcm_cancel)
    have hfn : linked.fns "nghttp2_nv_compare_name" = some frameTU_fn_nghttp2_nv_compare_name := rfl
    have hproto : linked.fnProtos "nghttp2_nv_compare_name" =
        some (.int .i32, [.ptr (.const_ nvTy), .ptr (.const_ nvTy)], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_nv_compare_name" [.ptr bl offL, .ptr br offR] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_nv_compare_name"
        (.fnPtr (.int .i32) [.ptr (.const_ nvTy), .ptr (.const_ nvTy)] false)
        [(.ptr bl offL, .void), (.ptr br offR, .void)] [] .returnVal versionEnv [] m os (.stop (.int .i32))) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m (frameTU_fn_nghttp2_nv_compare_name.params.map (·.ty))
        frameTU_fn_nghttp2_nv_compare_name.variadic
        [(.ptr bl offL, .void), (.ptr br offR, .void)] = some [.ptr bl offL, .ptr br offR] := rfl
    have hliveA0 : (m.blocks ba).isSome := by rw [hba]; rfl
    have hliveB0 : (m.blocks bb).isSome := by rw [hbb]; rfl
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (PointsTo linked.tags bl oLn frac16 (.ptr u8Td) (.ptr ba (Int64.ofInt (oa : Int))) ∗
          PointsTo linked.tags bl oLlen frac16 sizeTd (.int .u64 l1) ∗
          PointsTo linked.tags br oRn frac16 (.ptr u8Td) (.ptr bb (Int64.ofInt (ob : Int))) ∗
          PointsTo linked.tags br oRlen frac16 sizeTd (.int .u64 l2) ∗
          BlockInfo ba (BlockMeta.ofBlock blka) ∗ PointsToRaw ba oa frac16 (blkSlice blka oa (min l1.toNat l2.toNat)) ∗
          BlockInfo bb (BlockMeta.ofBlock blkb) ∗ PointsToRaw bb ob frac16 (blkSlice blkb ob (min l1.toNat l2.toNat)))
          (frameHalfPCM m (writes [])) ∧
        (rv = .int .i32 (-1#32) ∨ rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
      intro n
      refine wp_call_internal_pcm_live hd hfn rfl
        (fun p hp => by simp [frameTU_fn_nghttp2_nv_compare_name] at hp; rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩)
        hco hpreSt ?_
      intro newBlks m1 hLive1 hSt1
      have hblen := PCMSt.paramSlots_length hSt1
      simp only [frameTU_fn_nghttp2_nv_compare_name, List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
      rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
      simp only [frameTU_fn_nghttp2_nv_compare_name, List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots] at hSt1 ⊢
      have hStNv : PCMSt m1 (StackSlot linked.tags b2 (.ptr (.const_ nvTy)) (.ptr br offR) ∗
          StackSlot linked.tags b1 (.ptr (.const_ nvTy)) (.ptr bl offL) ∗
          PointsTo linked.tags bl oLn frac16 (.ptr u8Td) (.ptr ba (Int64.ofInt (oa : Int))) ∗
          PointsTo linked.tags bl oLlen frac16 sizeTd (.int .u64 l1) ∗
          PointsTo linked.tags br oRn frac16 (.ptr u8Td) (.ptr bb (Int64.ofInt (ob : Int))) ∗
          PointsTo linked.tags br oRlen frac16 sizeTd (.int .u64 l2) ∗
          BlockInfo ba (BlockMeta.ofBlock blka) ∗ PointsToRaw ba oa frac16 (blkSlice blka oa (min l1.toNat l2.toNat)) ∗
          BlockInfo bb (BlockMeta.ofBlock blkb) ∗ PointsToRaw bb ob frac16 (blkSlice blkb ob (min l1.toNat l2.toNat)))
          (frameHalfPCM m (writes [])) := hSt1.conseq (by pcm_cancel)
      refine nv_compare_exec nv_ty_field_name nv_ty_field_namelen
        linked_fn_bytes_compar rfl linked_enum_bytes_compar linked_proto_bytes_compar
        linked_fns_memcmp linked_enum_memcmp rfl rfl
        haddL0 haddL16 haddR0 haddR16 (blkSlice_length ..) (blkSlice_length ..)
        hAllBs1 hAllBs2 (by show oa ≤ blka.size; omega) (by show ob ≤ blkb.size; omega)
        (hLive1 ba hliveA0) (hLive1 bb hliveB0) hStNv ?_
      intro rv m' hrv hsQ
      have hCast : castVal m' (.int .i32) rv = some rv := by rcases hrv with rfl | rfl | rfl <;> rfl
      refine WP.of_det (by
        unfold stepDet
        simp only [Cont.topRetTy, CTy.isVoid, Option.bind_some, Option.map_some, hCast, unwindReturn]; rfl) ?_
      rw [freeStack_nil]
      exact WP.ret ⟨hsQ, hrv⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hctMemcmp : CalleeTerminates linked strict Libc.ExtStep "memcmp" :=
      calleeTerminates_ext linked_fns_memcmp (libcExtStep_total "memcmp")
    have hctBC : CalleeTerminates linked strict Libc.ExtStep "bytes_compar" :=
      calleeTerminates_internal (fun g => g == "memcmp") linked_fn_bytes_compar rfl
        (fun p hp => by simp [frameTU_fn_bytes_compar] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
        (fun sym hsym => by simp at hsym; subst hsym; rfl)
        (fun g hg => by simp at hg; subst hg; exact linked_enum_memcmp)
        (fun g hg => by simp at hg; subst hg; exact hctMemcmp)
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun g => g == "bytes_compar") hd hfn rfl
        (fun p hp => by simp [frameTU_fn_nghttp2_nv_compare_name] at hp; rcases hp with rfl | rfl <;> rfl)
        (fun sym hsym => by simp at hsym; subst hsym; rfl)
        (fun g hg => by simp at hg; subst hg; exact linked_enum_bytes_compar)
        (fun g hg => by simp at hg; subst hg; exact hctBC) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have htyRet : ValHasCTy (.int .i32) rv := by rcases hrv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hfrN : FramePreserved m m' (fun _ => False) :=
      ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
       fun k blk' hn hs _ => hfr.2 k blk' hn hs (by simp [writes])⟩
    exact ⟨fun h => absurd h (by decide), htyRet,
      by dsimp only; rcases hrv with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl),
      hfrN, globalsKept_of_framePreserved_empty kept hfr⟩
  · -- 13. nghttp2_iv_check
    dsimp only [nghttp2_iv_check_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨iv, _ | ⟨nivV, _ | _⟩⟩ <;> try cases hlen
    have hIvTy : ValHasCTy (.ptr (.const_ settingsEntryTy)) iv := hty (.ptr (.const_ settingsEntryTy)) iv (by
      change (CTy.ptr (.const_ settingsEntryTy), iv) ∈ [(CTy.ptr (.const_ settingsEntryTy), iv), (sizeTd, nivV)]; simp)
    have hNivTy : ValHasCTy sizeTd nivV := hty sizeTd nivV (by
      change (sizeTd, nivV) ∈ [(CTy.ptr (.const_ settingsEntryTy), iv), (sizeTd, nivV)]; simp)
    obtain ⟨niv, rfl⟩ := hNivTy
    have hfn : linked.fns "nghttp2_iv_check" = some frameTU_fn_nghttp2_iv_check := rfl
    have hproto : linked.fnProtos "nghttp2_iv_check" =
        some (.int .i32, [.ptr (.const_ settingsEntryTy), sizeTd], false) := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_iv_check" [iv, .int .u64 niv] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_iv_check"
        (.fnPtr (.int .i32) [.ptr (.const_ settingsEntryTy), sizeTd] false)
        [(iv, .void), (.int .u64 niv, .void)] [] .returnVal versionEnv [] m os (.stop (.int .i32))) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr (.const_ settingsEntryTy), sizeTd] false
        [(iv, .void), (.int .u64 niv, .void)] = some [iv, .int .u64 niv] := by
      have h1 := castVal_ptr_of_valHasCTy m hIvTy
      have h2 := castVal_int_self m sizeTd .u64 rfl niv
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        List.reverse, List.reverseAux, bind, Option.bind_some, pure, Pure.pure, h1, h2]
    have hWitness : ∃ (b : BlockId) (o : Nat) (blk : Block),
        (niv.toNat = 0 ∨ (iv = .ptr b (Int64.ofInt (o : Int)) ∧ m.blocks b = some blk ∧
          o + 8 * niv.toNat ≤ blk.size ∧
          ∀ i < niv.toNat,
            (readVal linked.tags m b (Int64.ofInt ((o + 8 * i : Nat) : Int)) (.int .i32)).isSome ∧
            (readVal linked.tags m b (Int64.ofInt ((o + 8 * i + 4 : Nat) : Int)) (.int .u32)).isSome)) ∧
        PCMSt m (if niv.toNat = 0 then pemp
          else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))
          (frameHalfPCM m (writes [])) := by
      by_cases h0 : niv.toNat = 0
      · let dummyBlk : Block :=
          { size := 0, align := 1, perm := .ro, kind := .global, baseAddr := 0,
            bytes := fun _ => .undef, sizeLt := by decide, alignPos := by decide, baseAligned := by decide }
        refine ⟨0, 0, dummyBlk, Or.inl h0, ?_⟩
        simp only [h0, ↓reduceIte]; exact of_frameHalf_emp (allowed := writes []) m
      · rcases hpre with hEq0 | ⟨b, off, blk, rfl, hb, hin, _, hreads⟩
        · exact False.elim (h0 hEq0)
        · unfold Mem.inBounds at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
          obtain ⟨hlo, hhi⟩ := hin
          have hhiNat : off.toInt.toNat + 8 * niv.toNat ≤ blk.size := hhi
          have hoffEq : off = Int64.ofInt (off.toInt.toNat : Int) := int64_eq_ofNat hlo
          generalize ho : off.toInt.toNat = o at hhiNat hoffEq ⊢
          subst hoffEq
          have hoInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
            have hlim : o < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
            have hp := ptrDiffLimit_val; exact int64_toInt_ofInt (by omega) (by omega)
          have hreads' : ∀ i < niv.toNat,
              (readVal linked.tags m b (Int64.ofInt ((o + 8 * i : Nat) : Int)) (.int .i32)).isSome ∧
              (readVal linked.tags m b (Int64.ofInt ((o + 8 * i + 4 : Nat) : Int)) (.int .u32)).isSome := by
            intro i hi
            have hr := hreads i hi
            have heq1 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + 8 * (i : Int)) =
                Int64.ofInt ((o + 8 * i : Nat) : Int) := by rw [hoInt]; push_cast; rfl
            have heq2 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + 8 * (i : Int) + 4) =
                Int64.ofInt ((o + 8 * i + 4 : Nat) : Int) := by rw [hoInt]; push_cast; rfl
            rw [heq1, heq2] at hr; exact hr
          refine ⟨b, o, blk, Or.inr ⟨rfl, hb, hhiNat, hreads'⟩, ?_⟩
          simp only [h0, ↓reduceIte]
          have hmulti := of_frameHalf_multi_raw (allowed := writes []) [(b, blk, o, Frac.half, 8 * niv.toNat)]
            (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨hb, hhiNat, Or.inl rfl⟩)
            (by simp [multiSliceDisjoint])
          exact hmulti.conseq (by dsimp only [multiSliceProp]; pcm_cancel)
    obtain ⟨b, o, blk, hArrPre, hStRaw⟩ := hWitness
    have hpreSt : PCMSt m ((ivCheckSpec linked.tags).pre (iv, niv, b, o, blk, m) [iv, .int .u64 niv])
        (frameHalfPCM m (writes [])) := hStRaw.intro_pure_left ⟨rfl, hIvTy, hArrPre⟩
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_iv_check" (ivCheckSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => iv_check_body settingsEntry_ty_size settingsEntry_ty_field_id settingsEntry_ty_field_value (n := i)) n
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' (if niv.toNat = 0 then pemp
          else BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o (8 * niv.toNat)))
          (frameHalfPCM m (writes [])) ∧
        (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
      intro n
      refine wp_of_callState_val hd (hvalid n) rfl hco hpreSt trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨hrv, hsQ⟩ := hsPost.elim_pure_left
      rcases hrv with rfl | rfl
      · exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ, Or.inl rfl⟩
      · exact ⟨.int .i32 1#32, castVal_int_self m' (.int .i32) .i32 rfl 1#32, hsQ, Or.inr rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      ⟨hsafe, iv_check_reaches settingsEntry_ty_size settingsEntry_ty_field_id settingsEntry_ty_field_value
        hfn hd hco hArrPre hStRaw⟩
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have htyRet : ValHasCTy (.int .i32) rv := by rcases hrv with rfl | rfl <;> exact ⟨_, rfl⟩
    have hfrN : FramePreserved m m' (fun _ => False) :=
      ⟨fun k hk _ => hfr.1 k hk (by simp [writes]),
       fun k blk' hn hs _ => hfr.2 k blk' hn hs (by simp [writes])⟩
    exact ⟨fun h => absurd h (by decide), htyRet,
      by dsimp only; rcases hrv with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl, hfrN,
      globalsKept_of_framePreserved_empty kept hfr⟩

end Nghttp2.Proof.Frame
