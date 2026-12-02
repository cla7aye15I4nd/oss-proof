import Nghttp3.Proof.Pq

/-!
# Compositional `SepLogic.PCM` Proofs for Mutating Priority Queue Operations (`lib/nghttp3_pq.c`)

Proves the three mutating public operations of `lib/nghttp3_pq.c` directly over `PqInv`:
- `nghttp3_pq_push` (`pqPushSpec`, `pq_push_body`) — dynamic doubling via `nghttp3_mem_realloc`,
  OOM (`-901`) rollback preserving `PqInv` and `item->index`, and `bubble_up`.
- `nghttp3_pq_pop` (`pqPopSpec`, `pq_pop_body`) — pops root entry `xs[0]` (returning its
  `PointsToRW` index cell separated from the shortened `PqInv`), moves tail to root, and calls
  `bubble_down`.
- `nghttp3_pq_remove` (`pqRemoveSpec`, `pq_remove_body`) — removes entry at arbitrary index
  `k < xs.length` (delegating `k = 0` to `nghttp3_pq_pop`, shrinking on `k = len - 1`, or
  moving tail into slot `k` and calling `bubble_down` / `bubble_up` based on `pq->less`).
-/

namespace Nghttp3.Proof.PqOps

open Machine C99 C99.Sem C99.Logic SepLogic.PCM
open Nghttp3.Lib.Pq
open Nghttp3.Proof.PCM
open Nghttp3.Proof.Ringbuf
open Nghttp3.Proof.Pq

/-! ## 1. Low-Level Heap, Arithmetic, Coercion & List Helpers -/

private theorem ptrDiffLimit_val : ptrDiffLimit = 2 ^ 63 := rfl

private theorem pull_pure_mid_pair {A P R : PProp} {Q : Prop} :
    A ∗ (⌜Q⌝ ∗ P) ∗ R ⊢ ⌜Q⌝ ∗ (A ∗ P ∗ R) := by pcm_cancel

/-- Step `pq->q[0]` (with C literal `0` of type `i32`) as lvalue. -/
private theorem wp_index_pq_q_lval_0 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {qB : BlockId} {bmQ : BlockMeta} {o0 : Nat} {e0 : Val} {tIdx : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hs : PCMSt m (BlockInfo qB bmQ ∗ PointsToRW prog.tags qB o0 (.ptr pqEntryTy) e0 ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval qB 0 (.ptr pqEntryTy)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0#32) tIdx)
        (.indexIdxF .lval (.ptr qB 0) (.ptr (.ptr pqEntryTy)) :: fs)) ctx mods) env blks m os k) Φ := by
  obtain ⟨blk, hb, _⟩ := pointsToRW_ptr_live_size hs
  have h0i : Int64.ofInt 0 = 0 := rfl
  have hpa : evalPtrAdd cfg prog.tags m (.ptr qB 0) (.ptr pqEntryTy) 0 = some (.ptr qB 0) := by
    have h := evalPtrAdd_pq_q (cfg := cfg) (tags := prog.tags) (idx := 0) hb (Nat.zero_le _)
    simpa only [Nat.zero_mul, Int.ofNat_zero, h0i] using h
  refine WP.of_exprPure ?_ hk
  simp only [stepExprPure, CTy.unqual, valAsInt?, IntKind.signed, ↓reduceIte,
    readPlace, bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.bits]
  have h0bv : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [h0bv, hpa]

private theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

private theorem bv64_mul_ofNat {a b : Nat} (hmul : a * b < 2 ^ 64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, bv64_ofNat_toNat ha, bv64_ofNat_toNat hb, bv64_ofNat_toNat hmul]
  exact Nat.mod_eq_of_lt hmul

private theorem pointsToRW_to_uninit_ptr {tags : TypeEnv} {qB : BlockId} {bmQ : BlockMeta} {o : Nat} {v : Val} :
    BlockInfo qB bmQ ∗ PointsToRW tags qB o (.ptr pqEntryTy) v ⊢
      BlockInfo qB bmQ ∗ Uninit qB o 8 := by
  have hsz : sizeofTy tags (.ptr pqEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
  refine (psep_mono_right PointsToRW.to_pointsToAny).trans ?_
  unfold PointsToAny
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
  refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
  refine (psep_assoc _ _ _).mpr.trans ?_
  refine (psep_mono_left (BlockInfo_agree qB bmQ bm')).trans ?_
  refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
  rw [hsz]; exact Entails.refl _

private theorem uninit_to_pointsToAny_ptr {tags : TypeEnv} {qB : BlockId} {bmQ : BlockMeta} {idx : Nat}
    (hrw : bmQ.perm = .rw)
    (hal : bmQ.baseAddr.toNat % 8 = 0)
    (hle : idx * 8 + 8 ≤ bmQ.size) :
    BlockInfo qB bmQ ∗ Uninit qB (idx * 8) 8 ⊢
      BlockInfo qB bmQ ∗ PointsToAny tags qB (idx * 8) (.ptr pqEntryTy) := by
  have hsz : sizeofTy tags (.ptr pqEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
  have halTy : alignofTy tags (.ptr pqEntryTy) = 8 := by unfold alignofTy alignofAux; rfl
  have hMod : (bmQ.baseAddr.toNat + idx * 8) % 8 = 0 := by omega
  refine (psep_mono_left (BlockInfo_dup_equiv qB bmQ).mpr).trans ?_
  refine (psep_assoc _ _ _).mp.trans (psep_mono_right ?_)
  unfold PointsToAny
  refine pexists_intro bmQ ?_
  refine psep_pure_intro_left ⟨hrw, by rw [halTy]; exact hMod, by rw [hsz]; exact hle⟩ ?_
  rw [hsz]; exact Entails.refl _

private theorem uninit_live_size {m : Mem} {qB : BlockId} {bmQ : BlockMeta} {o : Nat}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo qB bmQ ∗ Uninit qB o 8 ∗ R) F) :
    ∃ blk, m.blocks qB = some blk ∧ blk.size = bmQ.size := by
  obtain ⟨h, ⟨h1, h2, hc1, rfl, rfl, h2p⟩, hcF, hv⟩ := hs
  have hsub := ((Heaplet.ValidIn.op_iff hcF).mp hv).1
  have hv1 := ((Heaplet.ValidIn.op_iff hc1).mp hsub).1
  have hv2 := ((Heaplet.ValidIn.op_iff hc1).mp hsub).2
  have hmeta := hv1.2.1 qB bmQ (by simp [Heaplet.metaOnly])
  obtain ⟨hU, hR, hcU, rfl, ⟨bs, hP1, hP2, hcP, rfl, ⟨hlen, rfl⟩, rfl⟩, _⟩ := h2p
  have hvU := ((Heaplet.ValidIn.op_iff hcU).mp hv2).1
  have hvP2 := ((Heaplet.ValidIn.op_iff hcP).mp hvU).2
  cases bs with
  | nil => simp at hlen
  | cons b0 rest =>
    have hbyte : (Heaplet.bytesSlice qB o Frac.full (b0 :: rest)).bytes (qB, o) = some (Frac.full, b0) := by
      simp [Heaplet.bytesSlice]
    obtain ⟨blk, hb, _, _⟩ := hvP2.1 qB o Frac.full b0 hbyte
    have hbm := hmeta.2 blk hb
    exact ⟨blk, hb, by cases hbm; rfl⟩

/-- Step `pq->q[idx]` as lvalue when `BlockInfo qB bmQ` and `Uninit qB (idx * 8) 8` are held. -/
private theorem wp_index_pq_q_lval_uninit {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {qB : BlockId} {bmQ : BlockMeta} {idx : Nat} {tIdx : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hidx64 : idx < 2 ^ 64)
    (hle : idx * 8 ≤ bmQ.size)
    (hs : PCMSt m (BlockInfo qB bmQ ∗ Uninit qB (idx * 8) 8 ∗ R) F)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval qB (Int64.ofInt ((idx * 8 : Nat) : Int)) (.ptr pqEntryTy)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 idx)) tIdx)
        (.indexIdxF .lval (.ptr qB 0) (.ptr (.ptr pqEntryTy)) :: fs)) ctx mods) env blks m os k) Φ := by
  obtain ⟨blk, hb, hszEq⟩ := uninit_live_size hs
  have hpa := evalPtrAdd_pq_q (cfg := cfg) (tags := prog.tags) (idx := idx) hb (by omega)
  have hbv : (BitVec.ofNat 64 idx).toNat = idx := bv64_ofNat_toNat hidx64
  refine WP.of_exprPure ?_ hk
  simp only [stepExprPure, CTy.unqual, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    readPlace, bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.bits]
  rw [hbv, hpa]

private theorem coerce_i32_4_u64 {m : Mem} {t1 t2 : CTy} {v : BitVec 64} :
    coerceCallArgs m [.int .u64, .int .u64] false
      [(.int .i32 (BitVec.ofInt 32 4), t1), (.int .u64 v, t2)] =
      some [.int .u64 4#64, .int .u64 v] := by
  have hc1 : castVal m (.int .u64) (.int .i32 (BitVec.ofInt 32 4)) = some (.int .u64 4#64) := rfl
  have hc2 : castVal m (.int .u64) (.int .u64 v) = some (.int .u64 v) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (v.toNat : Int))) = some (.int .u64 v)
    apply Option.some_inj.mpr; apply congrArg (Val.int .u64)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := v.isLt; omega
  change (do let v1 ← castVal m (.int .u64) (.int .i32 (BitVec.ofInt 32 4))
             let v2 ← castVal m (.int .u64) (.int .u64 v)
             pure [v1, v2]) = some [.int .u64 4#64, .int .u64 v]
  rw [hc1, hc2]; rfl

private theorem coerce_ptr_ptr_u64 {m : Mem} {el1 el2 : CTy} {p1 p2 : Val} {t1 t2 t3 : CTy} {v : BitVec 64}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o)
    (h2 : p2 = .null ∨ ∃ b o, p2 = .ptr b o) :
    coerceCallArgs m [.ptr el1, .ptr el2, sizeTy] false [(p1, t1), (p2, t2), (.int .u64 v, t3)] =
      some [p1, p2, .int .u64 v] := by
  have hc1 : castVal m (.ptr el1) p1 = some p1 := by rcases h1 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc2 : castVal m (.ptr el2) p2 = some p2 := by rcases h2 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc3 : castVal m sizeTy (.int .u64 v) = some (.int .u64 v) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (v.toNat : Int))) = some (.int .u64 v)
    apply Option.some_inj.mpr; apply congrArg (Val.int .u64)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := v.isLt; omega
  change (do let v1 ← castVal m (.ptr el1) p1
             let v2 ← castVal m (.ptr el2) p2
             let v3 ← castVal m sizeTy (.int .u64 v)
             pure [v1, v2, v3]) = some [p1, p2, .int .u64 v]
  rw [hc1, hc2, hc3]; rfl

private theorem coerce_ptr_u64 {m : Mem} {el1 : CTy} {p1 : Val} {t1 t2 : CTy} {v : BitVec 64}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o) :
    coerceCallArgs m [.ptr el1, sizeTy] false [(p1, t1), (.int .u64 v, t2)] =
      some [p1, .int .u64 v] := by
  have hc1 : castVal m (.ptr el1) p1 = some p1 := by rcases h1 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc2 : castVal m sizeTy (.int .u64 v) = some (.int .u64 v) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (v.toNat : Int))) = some (.int .u64 v)
    apply Option.some_inj.mpr; apply congrArg (Val.int .u64)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := v.isLt; omega
  change (do let v1 ← castVal m (.ptr el1) p1
             let v2 ← castVal m sizeTy (.int .u64 v)
             pure [v1, v2]) = some [p1, .int .u64 v]
  rw [hc1, hc2]; rfl

private theorem coerce_ptr_i32_0 {m : Mem} {el1 : CTy} {p1 : Val} {t1 t2 : CTy}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o) :
    coerceCallArgs m [.ptr el1, sizeTy] false [(p1, t1), (.int .i32 (BitVec.ofInt 32 0), t2)] =
      some [p1, .int .u64 0#64] := by
  have hc1 : castVal m (.ptr el1) p1 = some p1 := by rcases h1 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc2 : castVal m sizeTy (.int .i32 (BitVec.ofInt 32 0)) = some (.int .u64 0#64) := rfl
  change (do let v1 ← castVal m (.ptr el1) p1
             let v2 ← castVal m sizeTy (.int .i32 (BitVec.ofInt 32 0))
             pure [v1, v2]) = some [p1, .int .u64 0#64]
  rw [hc1, hc2]; rfl

private theorem coerce_ptr1 {m : Mem} {el1 : CTy} {p1 : Val} {t1 : CTy}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o) :
    coerceCallArgs m [.ptr el1] false [(p1, t1)] = some [p1] := by
  have hc1 : castVal m (.ptr el1) p1 = some p1 := by rcases h1 with rfl | ⟨b, o, rfl⟩ <;> rfl
  change (do let v1 ← castVal m (.ptr el1) p1; pure [v1]) = some [p1]
  rw [hc1]; rfl

private theorem coerce_ptr_ptr_any {m : Mem} {el1 el2 : CTy} {p1 p2 : Val} {t1 t2 : CTy}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o)
    (h2 : p2 = .null ∨ ∃ b o, p2 = .ptr b o) :
    coerceCallArgs m [.ptr el1, .ptr el2] false [(p1, t1), (p2, t2)] = some [p1, p2] := by
  have hc1 : castVal m (.ptr el1) p1 = some p1 := by rcases h1 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc2 : castVal m (.ptr el2) p2 = some p2 := by rcases h2 with rfl | ⟨b, o, rfl⟩ <;> rfl
  change (do let v1 ← castVal m (.ptr el1) p1
             let v2 ← castVal m (.ptr el2) p2
             pure [v1, v2]) = some [p1, p2]
  rw [hc1, hc2]; rfl

private theorem u64_preInc_eq {x : Nat} (hx : x + 1 < 2 ^ 64) :
    Val.int (IntKind.u64.usualArith IntKind.i32)
      (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
        ((if (IntKind.u64.usualArith IntKind.i32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toNat) +
         (if (IntKind.u64.usualArith IntKind.i32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              (if IntKind.i32.signed = true then (BitVec.ofInt 32 (match IncDecOp.preInc with
                | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toInt
               else ↑(BitVec.ofInt 32 (match IncDecOp.preInc with
                | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
            (if IntKind.i32.signed = true then (BitVec.ofInt 32 (match IncDecOp.preInc with
              | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toInt
             else ↑(BitVec.ofInt 32 (match IncDecOp.preInc with
              | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toNat)).toNat))) =
    Val.int .u64 (BitVec.ofNat 64 (x + 1)) := by
  have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
  rw [hua]; apply congrArg (Val.int .u64); apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := rfl
  have h1n : (BitVec.ofInt 64 1).toNat = 1 := rfl
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, h1, h1n,
    bv64_ofNat_toNat (show x < 2 ^ 64 by omega), bv64_ofNat_toNat hx, BitVec.toNat_ofInt]
  have hx1 : ((x : Int) % ((2 ^ 64 : Nat) : Int)).toNat = x := by omega
  rw [hx1]; omega

private theorem u64_preDec_eq {x : Nat} (hpos : 0 < x) (hx : x < 2 ^ 64) :
    Val.int (IntKind.u64.usualArith IntKind.i32)
      (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
        ((if (IntKind.u64.usualArith IntKind.i32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toNat) +
         (if (IntKind.u64.usualArith IntKind.i32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              (if IntKind.i32.signed = true then (BitVec.ofInt 32 (match IncDecOp.preDec with
                | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toInt
               else ↑(BitVec.ofInt 32 (match IncDecOp.preDec with
                | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
            (if IntKind.i32.signed = true then (BitVec.ofInt 32 (match IncDecOp.preDec with
              | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toInt
             else ↑(BitVec.ofInt 32 (match IncDecOp.preDec with
              | .preInc => 1 | .postInc => 1 | .preDec => -1 | .postDec => -1)).toNat)).toNat))) =
    Val.int .u64 (BitVec.ofNat 64 (x - 1)) := by
  have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
  rw [hua]; apply congrArg (Val.int .u64); apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := rfl
  have hm1n : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := rfl
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, hm1, hm1n,
    bv64_ofNat_toNat hx, bv64_ofNat_toNat (show x - 1 < 2 ^ 64 by omega), BitVec.toNat_ofInt]
  have hx1 : ((x : Int) % ((2 ^ 64 : Nat) : Int)).toNat = x := by omega
  rw [hx1]; omega

/-- Step `++(p->f)` on a `size_t` (`u64`) field stored in `PointsToRW` at arbitrary offset `o`. -/
private theorem wp_preInc_size_pts {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {o a : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (ha : a + 1 < 2 ^ 64)
    (hnomod : mods.conflicts b (Int64.ofInt (o : Int)) 8 = false)
    (hs : PCMSt m (PointsToRW prog.tags b o sizeTy (.int .u64 (BitVec.ofNat 64 a)) ∗ R) F)
    (hk : ∀ m', PCMSt m' (PointsToRW prog.tags b o sizeTy (.int .u64 (BitVec.ofNat 64 (a + 1))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 (a + 1))) sizeTy) fs) ctx
          ({ bid := b, off := Int64.ofInt (o : Int), len := 8 } :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sizeTy) (.incDecF .preInc :: fs)) ctx mods) env blks m os k) Φ := by
  have hsz : sizeofTy prog.tags sizeTy = 8 := by unfold sizeofTy sizeofAux; simp only [sizeofAux]; rfl
  have hread : readVal prog.tags m b (Int64.ofInt (o : Int)) sizeTy = some (.int .u64 (BitVec.ofNat 64 a)) :=
    PCMSt.readPointsToRW rfl hs
  obtain ⟨bs', henc⟩ := encodeTyped?_of_canon (ty := sizeTy) (sk := .int .u64)
    (v := .int .u64 (BitVec.ofNat 64 (a + 1))) rfl rfl
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs rfl rfl henc
  have hbin : applyBinary cfg prog.tags m .add (.int .u64 (BitVec.ofNat 64 a)) sizeTy
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
      some (.int .u64 (BitVec.ofNat 64 (a + 1)), .int .u64) := by
    have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
    have h1 : (BitVec.ofInt 32 1).toInt = 1 := rfl
    unfold applyBinary evalIntBinary valAsInt? ofIntExact
    simp only [CTy.unqual, CTy.isPtr, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      bind, Option.bind, pure, Pure.pure]
    rw [hua]
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, h1,
      bv64_ofNat_toNat (show a < 2 ^ 64 by omega), BitVec.toNat_ofInt]
    have ha1 : ((a : Int) % ((2 ^ 64 : Nat) : Int)).toNat = a := by omega
    rw [ha1]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨congrArg (Val.int .u64) ?_, rfl⟩)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, bv64_ofNat_toNat ha]; omega
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp only [hsz, hnomod, Bool.not_false, guard, ite_true, hread, hbin, hwr, bind, Option.bind, pure, Pure.pure]

/-- Step `--(p->f)` on a `size_t` (`u64`) field stored in `PointsToRW` at arbitrary offset `o`. -/
private theorem wp_preDec_size_pts {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {o a : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hpos : 0 < a) (ha : a < 2 ^ 64)
    (hnomod : mods.conflicts b (Int64.ofInt (o : Int)) 8 = false)
    (hs : PCMSt m (PointsToRW prog.tags b o sizeTy (.int .u64 (BitVec.ofNat 64 a)) ∗ R) F)
    (hk : ∀ m', PCMSt m' (PointsToRW prog.tags b o sizeTy (.int .u64 (BitVec.ofNat 64 (a - 1))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 (a - 1))) sizeTy) fs) ctx
          ({ bid := b, off := Int64.ofInt (o : Int), len := 8 } :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sizeTy) (.incDecF .preDec :: fs)) ctx mods) env blks m os k) Φ := by
  have hsz : sizeofTy prog.tags sizeTy = 8 := by unfold sizeofTy sizeofAux; simp only [sizeofAux]; rfl
  have hread : readVal prog.tags m b (Int64.ofInt (o : Int)) sizeTy = some (.int .u64 (BitVec.ofNat 64 a)) :=
    PCMSt.readPointsToRW rfl hs
  obtain ⟨bs', henc⟩ := encodeTyped?_of_canon (ty := sizeTy) (sk := .int .u64)
    (v := .int .u64 (BitVec.ofNat 64 (a - 1))) rfl rfl
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs rfl rfl henc
  have hbin : applyBinary cfg prog.tags m .add (.int .u64 (BitVec.ofNat 64 a)) sizeTy
      (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32) =
      some (.int .u64 (BitVec.ofNat 64 (a - 1)), .int .u64) := by
    have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
    have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := rfl
    unfold applyBinary evalIntBinary valAsInt? ofIntExact
    simp only [CTy.unqual, CTy.isPtr, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      bind, Option.bind, pure, Pure.pure]
    rw [hua]
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, hm1,
      bv64_ofNat_toNat ha, BitVec.toNat_ofInt]
    have ha1 : ((a : Int) % ((2 ^ 64 : Nat) : Int)).toNat = a := by omega
    rw [ha1]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨congrArg (Val.int .u64) ?_, rfl⟩)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, bv64_ofNat_toNat (show a - 1 < 2 ^ 64 by omega)]; omega
  refine WP.of_exprPure ?_ (hk m' hs')
  unfold stepExprPure
  simp only [hsz, hnomod, Bool.not_false, guard, ite_true, hread, hbin, hwr, bind, Option.bind, pure, Pure.pure]

/-- Step `a - 1` on `u64` / `i32` (`1`) with `0 < a < 2^64`. -/
private theorem wp_u64_sub_1 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {t1 t2 : CTy} {a : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpos : 0 < a) (ha : a < 2 ^ 64)
    (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .i32)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 (a - 1))) (.int .u64)) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) t2)
        (.binRhsF .sub (.int .u64 (BitVec.ofNat 64 a)) t1 :: fs)) ctx mods) env blks m os k) Φ := by
  have hp1 : t1.isPtr = false := by unfold CTy.isPtr; rw [ht1]
  have hp2 : t2.isPtr = false := by unfold CTy.isPtr; rw [ht2]
  have hbin : applyBinary cfg prog.tags m .sub (.int .u64 (BitVec.ofNat 64 a)) t1
      (.int .i32 (BitVec.ofInt 32 1)) t2 =
      some (.int .u64 (BitVec.ofNat 64 (a - 1)), .int .u64) := by
    have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
    have h1 : (BitVec.ofInt 32 1).toInt = 1 := rfl
    unfold applyBinary evalIntBinary valAsInt? ofIntExact
    simp only [hp1, hp2, ht1, ht2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      bind, Option.bind, pure, Pure.pure]
    rw [hua]
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, h1,
      bv64_ofNat_toNat ha, BitVec.toNat_ofInt]
    have ha1 : ((a : Int) % ((2 ^ 64 : Nat) : Int)).toNat = a := by omega
    rw [ha1]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨congrArg (Val.int .u64) ?_, rfl⟩)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, bv64_ofNat_toNat (show a - 1 < 2 ^ 64 by omega)]; omega
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure, IntKind.bits]; rw [hbin]; rfl

private theorem u64_mul_2_eq {x : Nat} (hx : x * 2 < 2 ^ 64) :
    Val.int (IntKind.u64.usualArith IntKind.i32)
      (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
        ((if (IntKind.u64.usualArith IntKind.i32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toNat) *
         (if (IntKind.u64.usualArith IntKind.i32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt
               else ↑(BitVec.ofInt IntKind.i32.bits 2).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt
             else ↑(BitVec.ofInt IntKind.i32.bits 2).toNat)).toNat))) =
    Val.int .u64 (BitVec.ofNat 64 (x * 2)) := by
  have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
  rw [hua]; apply congrArg (Val.int .u64); apply BitVec.eq_of_toNat_eq
  have h2 : (BitVec.ofInt 32 2).toInt = 2 := rfl
  have h2n : (BitVec.ofInt 64 2).toNat = 2 := rfl
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, h2, h2n,
    bv64_ofNat_toNat (show x < 2 ^ 64 by omega), bv64_ofNat_toNat hx, BitVec.toNat_ofInt]
  have hx1 : ((x : Int) % ((2 ^ 64 : Nat) : Int)).toNat = x := by omega
  rw [hx1]
  have hmul : (((x : Int) * 2) % ((2 ^ 64 : Nat) : Int)).toNat = x * 2 := by omega
  exact hmul

private theorem u64_mul_8_eq {x : Nat} (hx : x * 8 < 2 ^ 64) :
    Val.int (IntKind.u64.usualArith IntKind.u64)
      (BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
        ((if (IntKind.u64.usualArith IntKind.u64).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
              (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toNat) *
         (if (IntKind.u64.usualArith IntKind.u64).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
              (if IntKind.u64.signed = true then (BitVec.ofNat 64 8).toInt else ↑(BitVec.ofNat 64 8).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.u64).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 8).toInt else ↑(BitVec.ofNat 64 8).toNat)).toNat))) =
    Val.int .u64 (BitVec.ofNat 64 (x * 8)) := by
  have hua : IntKind.u64.usualArith IntKind.u64 = IntKind.u64 := rfl
  rw [hua]; apply congrArg (Val.int .u64); apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, h8,
    bv64_ofNat_toNat (show x < 2 ^ 64 by omega), bv64_ofNat_toNat hx, BitVec.toNat_ofInt]
  have hx1 : ((x : Int) % ((2 ^ 64 : Nat) : Int)).toNat = x := by omega
  rw [hx1]
  have hmul : (((x : Int) * 8) % ((2 ^ 64 : Nat) : Int)).toNat = x * 8 := by omega
  exact hmul

private theorem u64_sub1_eq {x : Nat} (hpos : 0 < x) (hx : x < 2 ^ 64) :
    Val.int (IntKind.u64.usualArith IntKind.i32)
      (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
        ((if (IntKind.u64.usualArith IntKind.i32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
            (if IntKind.u64.signed = true then (BitVec.ofNat 64 x).toInt else ↑(BitVec.ofNat 64 x).toNat)).toNat) -
         (if (IntKind.u64.usualArith IntKind.i32).signed = true then
            (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
              (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else ↑(BitVec.ofInt 32 1).toNat)).toInt
          else ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
            (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else ↑(BitVec.ofInt 32 1).toNat)).toNat))) =
    Val.int .u64 (BitVec.ofNat 64 (x - 1)) := by
  have hua : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
  rw [hua]; apply congrArg (Val.int .u64); apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := rfl
  have h1n : (BitVec.ofInt 64 1).toNat = 1 := rfl
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, h1, h1n,
    bv64_ofNat_toNat hx, bv64_ofNat_toNat (show x - 1 < 2 ^ 64 by omega), BitVec.toNat_ofInt]
  have hx1 : ((x : Int) % ((2 ^ 64 : Nat) : Int)).toNat = x := by omega
  rw [hx1]; omega

private theorem wp_u64_mul_u64 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {t1 t2 : CTy} {a b : BitVec 64}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .u64)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (a * b)) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 b) t2)
        (.binRhsF .mul (.int .u64 a) t1 :: fs)) ctx mods) env blks m os k) Φ := by
  have hp1 : t1.isPtr = false := by unfold CTy.isPtr; rw [ht1]
  have hp2 : t2.isPtr = false := by unfold CTy.isPtr; rw [ht2]
  have hbin : applyBinary cfg prog.tags m .mul (.int .u64 a) t1 (.int .u64 b) t2 =
      some (.int .u64 (a * b), .int .u64) := by
    unfold applyBinary
    simp only [hp1, hp2, ht1, ht2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have ha : (BitVec.ofInt 64 (a.toNat : Int)).toNat = a.toNat := by
      simp only [BitVec.toNat_ofInt]; have := a.isLt; omega
    have hb : (BitVec.ofInt 64 (b.toNat : Int)).toNat = b.toNat := by
      simp only [BitVec.toNat_ofInt]; have := b.isLt; omega
    change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) *
      ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int))), CTy.int .u64) = _
    rw [ha, hb]
    refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨congrArg (Val.int .u64) ?_, rfl⟩)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_mul]; omega
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

private theorem PqPtrArray_snoc {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)}
    {e : BlockId × Nat} :
    PqPtrArray tags qB 0 xs ∗ PointsToRW tags qB (xs.length * 8) (.ptr pqEntryTy) (entryPtr e) ⊢
      PqPtrArray tags qB 0 (xs ++ [e]) := by
  intro h hx
  have ha := PqPtrArray_append (tags := tags) (qB := qB) (base := 0) xs [e] h
  rw [Nat.zero_add] at ha
  refine ha.mpr ?_
  dsimp only [PqPtrArray]
  exact (show _ ⊢ PqPtrArray tags qB 0 xs ∗ (PointsToRW tags qB (xs.length * 8) (.ptr pqEntryTy) (entryPtr e) ∗ pemp) by pcm_cancel) h hx

private theorem PqEntries_snoc {tags : TypeEnv} {xs : List (BlockId × Nat)}
    {e : BlockId × Nat} :
    PqEntries tags 0 xs ∗
      ⌜e.2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags e.1 e.2 sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ⊢
      PqEntries tags 0 (xs ++ [e]) := by
  intro h hx
  have ha := PqEntries_append (tags := tags) (base := 0) xs [e] h
  rw [Nat.zero_add] at ha
  refine ha.mpr ?_
  dsimp only [PqEntries]
  exact (show _ ⊢ PqEntries tags 0 xs ∗
    (⌜e.2 + 8 < ptrDiffLimit⌝ ∗ PointsToRW tags e.1 e.2 sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗ pemp) by pcm_cancel) h hx

private theorem PqPtrArray_pop_last {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)}
    (hne : 0 < xs.length) :
    PqPtrArray tags qB 0 xs ⊢
      PqPtrArray tags qB 0 (xs.take (xs.length - 1)) ∗
      PointsToRW tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) := by
  have hi : xs.length - 1 < xs.length := by omega
  intro h hx
  have hE := (PqPtrArray_extract (tags := tags) (qB := qB) hi h).mp hx
  unfold PqPtrArrayHole at hE
  have hdrop : xs.drop (xs.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
  rw [hdrop] at hE; dsimp only [PqPtrArray] at hE
  exact (show _ ⊢ _ by pcm_cancel) h hE

private theorem PqEntries_pop_last {tags : TypeEnv} {xs : List (BlockId × Nat)}
    (hne : 0 < xs.length) :
    PqEntries tags 0 xs ⊢
      ⌜(xs.getD (xs.length - 1) (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
      PointsToRW tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2
        sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
      PqEntries tags 0 (xs.take (xs.length - 1)) := by
  have hi : xs.length - 1 < xs.length := by omega
  intro h hx
  have hE := (PqEntries_extract (tags := tags) hi h).mp hx
  unfold PqEntriesHole at hE
  have hdrop : xs.drop (xs.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
  rw [hdrop] at hE; dsimp only [PqEntries] at hE
  exact (show _ ⊢ _ by pcm_cancel) h hE

/-- Replace index `k < xs.length - 1` by the last element and drop the last element. -/
private def listReplaceWithLast (xs : List (BlockId × Nat)) (k : Nat) : List (BlockId × Nat) :=
  xs.take k ++ [xs.getD (xs.length - 1) (0, 0)] ++ (xs.drop (k + 1)).take (xs.length - 1 - (k + 1))

private theorem listReplaceWithLast_length (xs : List (BlockId × Nat)) {k : Nat}
    (hk : k < xs.length - 1) :
    (listReplaceWithLast xs k).length = xs.length - 1 := by
  unfold listReplaceWithLast
  simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]
  omega

private theorem PqPtrArray_replace_last {tags : TypeEnv} {qB : BlockId} {xs : List (BlockId × Nat)} {k : Nat}
    (hk : k < xs.length - 1) :
    PointsToRW tags qB (k * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
    PqPtrArrayHole2 tags qB xs k (xs.length - 1) ⊢
      PqPtrArray tags qB 0 (listReplaceWithLast xs k) := by
  unfold listReplaceWithLast PqPtrArrayHole2
  have hdrop : xs.drop (xs.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
  have hlen1 : (xs.take k).length = k := List.length_take_of_le (by omega)
  intro h hx
  rw [hdrop] at hx; dsimp only [PqPtrArray] at hx
  have ha1 := PqPtrArray_append (tags := tags) (qB := qB) (base := 0)
    (xs.take k) ([xs.getD (xs.length - 1) (0, 0)] ++ (xs.drop (k + 1)).take (xs.length - 1 - (k + 1))) h
  have ha2 := PqPtrArray_append (tags := tags) (qB := qB) (base := k)
    [xs.getD (xs.length - 1) (0, 0)] ((xs.drop (k + 1)).take (xs.length - 1 - (k + 1))) h
  rw [Nat.zero_add, hlen1] at ha1
  rw [List.length_singleton] at ha2
  rw [List.append_assoc]
  refine ha1.mpr ?_
  have hx1 : (PqPtrArray tags qB 0 (xs.take k) ∗
      (PqPtrArray tags qB k [xs.getD (xs.length - 1) (0, 0)] ∗
        PqPtrArray tags qB (k + 1) ((xs.drop (k + 1)).take (xs.length - 1 - (k + 1))))) h := by
    dsimp only [PqPtrArray]
    exact (show _ ⊢ _ by pcm_cancel) h hx
  exact psep_mono_right (fun _ hy => (PqPtrArray_append (tags := tags) (qB := qB) (base := k)
    [xs.getD (xs.length - 1) (0, 0)] ((xs.drop (k + 1)).take (xs.length - 1 - (k + 1))) _).mpr
    (by simpa [List.length_singleton] using hy)) h hx1

private theorem PqEntries_replace_last {tags : TypeEnv} {xs : List (BlockId × Nat)} {k : Nat}
    (hk : k < xs.length - 1) :
    ⌜(xs.getD (xs.length - 1) (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2
      sizeTy (.int .u64 (BitVec.ofNat 64 k)) ∗
    PqEntriesHole2 tags xs k (xs.length - 1) ⊢
      PqEntries tags 0 (listReplaceWithLast xs k) := by
  unfold listReplaceWithLast PqEntriesHole2
  have hdrop : xs.drop (xs.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
  have hlen1 : (xs.take k).length = k := List.length_take_of_le (by omega)
  intro h hx
  rw [hdrop] at hx; dsimp only [PqEntries] at hx
  have ha1 := PqEntries_append (tags := tags) (base := 0)
    (xs.take k) ([xs.getD (xs.length - 1) (0, 0)] ++ (xs.drop (k + 1)).take (xs.length - 1 - (k + 1))) h
  rw [Nat.zero_add, hlen1] at ha1
  rw [List.append_assoc]
  refine ha1.mpr ?_
  have hx1 : (PqEntries tags 0 (xs.take k) ∗
      (PqEntries tags k [xs.getD (xs.length - 1) (0, 0)] ∗
        PqEntries tags (k + 1) ((xs.drop (k + 1)).take (xs.length - 1 - (k + 1))))) h := by
    dsimp only [PqEntries]
    exact (show _ ⊢ _ by pcm_cancel) h hx
  exact psep_mono_right (fun _ hy => (PqEntries_append (tags := tags) (base := k)
    [xs.getD (xs.length - 1) (0, 0)] ((xs.drop (k + 1)).take (xs.length - 1 - (k + 1))) _).mpr
    (by simpa [List.length_singleton] using hy)) h hx1

/-! ## 2. `nghttp3_pq_push` -/

def pqPushSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp)
    (lessSym : String) (lessInv : PProp) : PCMFnSpec where
  paramTys := [.ptr pqTy, .ptr pqEntryTy]
  retTy := .int .i32
  ghost := BlockId × Nat × BlockId × Nat × Option (BlockId × BlockMeta) × Nat ×
    List (BlockId × Nat) × BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (pqB, pqO, memB, memO, qB?, cap, xs, itemB, itemO, oldIdx) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int)), .ptr itemB (Int64.ofInt (itemO : Int))] ∧
     itemO + 8 < ptrDiffLimit ∧ max 4 (cap * 2) * 8 < ptrDiffLimit⌝ ∗
    PqInv tags memPred pqB pqO memB memO qB? cap lessSym xs ∗
    PointsToRW tags itemB itemO sizeTy (.int .u64 oldIdx) ∗
    lessInv
  post := fun g _ rv =>
    let (pqB, pqO, memB, memO, qB?, cap, xs, itemB, itemO, oldIdx) := g
    lessInv ∗
    por
      (⌜rv = .int .i32 (BitVec.ofInt 32 (-901))⌝ ∗
       PqInv tags memPred pqB pqO memB memO qB? cap lessSym xs ∗
       PointsToRW tags itemB itemO sizeTy (.int .u64 oldIdx))
      (pexists fun qB'? => pexists fun cap' => pexists fun xs' =>
       ⌜rv = .int .i32 0#32 ∧ xs'.length = xs.length + 1⌝ ∗
       PqInv tags memPred pqB pqO memB memO qB'? cap' lessSym xs')

set_option maxHeartbeats 800000 in
private theorem pq_push_exec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (lessSym : String) (lessInv : PProp)
    (hMaxValid : PCMFnValid prog cfg ext n "nghttp3_max_unsigned_long_int" maxUlongSpec)
    (hReallocValid : PCMFnValid prog cfg ext n "nghttp3_mem_realloc" (ngMemReallocSpec memPred))
    (hBubbleUpValid : PCMFnValid prog cfg ext n "bubble_up" (pqBubbleUpSpec prog.tags lessSym lessInv))
    (hprotoMax : prog.fnProtos "nghttp3_max_unsigned_long_int" = some (.int .u64, [.int .u64, .int .u64], false))
    (hlookMax : (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv).lookup "nghttp3_max_unsigned_long_int" = none)
    (henumMax : enumConst? prog.tags "nghttp3_max_unsigned_long_int" = none)
    (hprotoRealloc : prog.fnProtos "nghttp3_mem_realloc" = some (.ptr .void, [.ptr (.const_ ngMemTy), .ptr .void, sizeTy], false))
    (hlookRealloc : (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv).lookup "nghttp3_mem_realloc" = none)
    (henumRealloc : enumConst? prog.tags "nghttp3_mem_realloc" = none)
    (hprotoBU : prog.fnProtos "bubble_up" = some (.void, [.ptr pqTy, sizeTy], false))
    (hlookBU : (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv).lookup "bubble_up" = none)
    (henumBU : enumConst? prog.tags "bubble_up" = none)
    {bPq bItem pqB memB itemB : BlockId} {pqO memO cap itemO : Nat}
    {qB? : Option (BlockId × BlockMeta)} {xs : List (BlockId × Nat)} {oldIdx : BitVec 64}
    {_env : Env} {_blks : List BlockId} {_m : Mem} {_os : OSState}
    {_fs : List ExprFrame} {_ctx : ExprCtx} {_k : Cont} {_F : Heaplet}
    {_Φ : Val → Mem → OSState → Prop}
    (hitemLim : itemO + 8 < ptrDiffLimit)
    (hcapGrowLim : max 4 (cap * 2) * 8 < ptrDiffLimit)
    (_hSt : PCMSt _m
      (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
       PqInv prog.tags memPred pqB pqO memB memO qB? cap lessSym xs ∗
       PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) _F)
    (hk : ∀ rv m' os',
      PCMSt m'
        (lessInv ∗
         por
           (⌜rv = .int .i32 (BitVec.ofInt 32 (-901))⌝ ∗
            PqInv prog.tags memPred pqB pqO memB memO qB? cap lessSym xs ∗
            PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx))
           (pexists fun qB'? => pexists fun cap' => pexists fun xs' =>
            ⌜rv = .int .i32 0#32 ∧ xs'.length = xs.length + 1⌝ ∗
            PqInv prog.tags memPred pqB pqO memB memO qB'? cap' lessSym xs')) _F →
      True →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv (.int .i32)) _fs) _ctx []) _env _blks m' os' _k) _Φ) :
    WP prog cfg ext n
      (.running (.stmt pqTU_fn_nghttp3_pq_push.body)
        (("item", bItem, .ptr pqEntryTy) :: ("pq", bPq, .ptr pqTy) ::
          (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv))
        [bItem, bPq] _m _os
        (.callFrame _env _blks (.int .i32) pqTU_fn_nghttp3_pq_push.body _fs _ctx _k)) _Φ := by
  unfold PqInv at _hSt
  obtain ⟨hlim, hSt1⟩ := (_hSt.conseq (show _ ⊢ ⌜pqO + 40 < ptrDiffLimit⌝ ∗
    (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
     StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
     memPred memB memO ∗
     PqFields prog.tags pqB pqO (pqQVal qB?) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
     PqArrayBuf prog.tags qB? cap xs ∗
     PqEntries prog.tags 0 xs ∗
     PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) by pcm_cancel)).elim_pure_left
  clear _hSt; have _hSt := hSt1
  have h64 : ptrDiffLimit < 2 ^ 64 := by rw [ptrDiffLimit_val]; decide
  have hflQ := L.qTy; have hflM := L.memTy; have hflL := L.lengthTy
  have hflC := L.capacityTy; have hflLess := L.lessTy; have hflIdx := L.indexTy
  -- Shared suffix once we have `cap' > xs.length` and a backing buffer `(qB', bmQ')`
  have doInsert : ∀ (qB' : BlockId) (bmQ' : BlockMeta) (cap' : Nat) (mI : Mem) (osI : OSState),
      bmQ'.perm = .rw → bmQ'.size = cap' * 8 → bmQ'.kind = .heap → bmQ'.baseAddr.toNat % 8 = 0 →
      xs.length < cap' → cap' * 8 < ptrDiffLimit →
      PCMSt mI
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         memPred memB memO ∗
         PqFields prog.tags pqB pqO (.ptr qB' 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap' (.fnPtr lessSym) ∗
         Dealloc qB' (cap' * 8) .heap ∗
         BlockInfo qB' bmQ' ∗
         PqPtrArray prog.tags qB' 0 xs ∗
         Uninit qB' (xs.length * 8) ((cap' - xs.length) * 8) ∗
         PqEntries prog.tags 0 xs ∗
         PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) _F →
      WP prog cfg ext n
        (.running
          (.expr
            (.ret (.rval (.int .u64 (BitVec.ofNat 64 xs.length)) sizeTy.decay)
              [.indexIdxF .lval (.ptr qB' 0) (CTy.ptr (.ptr pqEntryTy)).decay,
               .assignLhsF .eq (.var "item")])
            .discard [])
          (("item", bItem, .ptr pqEntryTy) :: ("pq", bPq, .ptr pqTy) :: (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv))
          [] mI osI
          (.stmts
            [.expr (.assign .eq (.arrow (.var "item") "index") (.arrow (.var "pq") "length")),
             .expr (.incDec .preInc (.arrow (.var "pq") "length")),
             .expr (.call (.var "bubble_up") [.var "pq", .arrow (.var "item") "index"]),
             .returnStmt (some (.lit 0))]
            (.blockEnd
              (("item", bItem, .ptr pqEntryTy) :: ("pq", bPq, .ptr pqTy) :: (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv))
              [bItem, bPq]
              (.callFrame _env _blks (.int .i32) pqTU_fn_nghttp3_pq_push.body _fs _ctx _k)))) _Φ := by
    intro qB' bmQ' cap' mI osI hrw' hsz' hk' hal' hltCap hcapLim' hStI
    have hlen64' : xs.length < 2 ^ 64 := by omega
    have hlen1_64 : xs.length + 1 < 2 ^ 64 := by omega
    -- Split `Uninit qB' (xs.length * 8) ((cap' - xs.length) * 8)` into 8 + remaining
    have hSplitU : Uninit qB' (xs.length * 8) ((cap' - xs.length) * 8) ⊢
        Uninit qB' (xs.length * 8) 8 ∗ Uninit qB' ((xs.length + 1) * 8) ((cap' - (xs.length + 1)) * 8) := by
      have heq : (cap' - xs.length) * 8 = 8 + (cap' - (xs.length + 1)) * 8 := by omega
      have hoff : xs.length * 8 + 8 = (xs.length + 1) * 8 := by omega
      rw [heq, ← hoff]
      exact (Uninit_add qB' (xs.length * 8) 8 ((cap' - (xs.length + 1)) * 8)).mp
    unfold PqFields at hStI
    have hStI1 := hStI.conseq ((show _ ⊢
      Uninit qB' (xs.length * 8) ((cap' - xs.length) * 8) ∗
      (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
       memPred memB memO ∗
       PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB' 0) ∗
       PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
       PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
       PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap')) ∗
       PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
       Dealloc qB' (cap' * 8) .heap ∗ BlockInfo qB' bmQ' ∗ PqPtrArray prog.tags qB' 0 xs ∗
       PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) by pcm_cancel).trans
      (psep_mono_left hSplitU))
    clear hStI; have _hSt := hStI1
    refine wp_index_pq_q_lval_uninit hlen64' (by omega)
      (_hSt.conseq (show _ ⊢ BlockInfo qB' bmQ' ∗ Uninit qB' (xs.length * 8) 8 ∗
        (Uninit qB' ((xs.length + 1) * 8) ((cap' - (xs.length + 1)) * 8) ∗
         StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         memPred memB memO ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB' 0) ∗
         PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
         PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap')) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         Dealloc qB' (cap' * 8) .heap ∗ PqPtrArray prog.tags qB' 0 xs ∗
         PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) by pcm_cancel)) ?_
    have hStAny := _hSt.conseq ((show _ ⊢ (BlockInfo qB' bmQ' ∗ Uninit qB' (xs.length * 8) 8) ∗
      (Uninit qB' ((xs.length + 1) * 8) ((cap' - (xs.length + 1)) * 8) ∗
       StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
       memPred memB memO ∗
       PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB' 0) ∗
       PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
       PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
       PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap')) ∗
       PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
       Dealloc qB' (cap' * 8) .heap ∗ PqPtrArray prog.tags qB' 0 xs ∗
       PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) by pcm_cancel).trans
      (psep_mono_left (uninit_to_pointsToAny_ptr (tags := prog.tags) hrw' hal' (by omega))))
    clear _hSt; have _hSt := hStAny
    pcm_steps
    rw [Nat.add_zero itemO] at _hSt
    refine wp_preInc_size_pts hlen1_64 rfl
      (_hSt.conseq (show _ ⊢ PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
        (PointsToRW prog.tags itemB itemO sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
         PointsToRW prog.tags qB' (xs.length * 8) (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         BlockInfo qB' bmQ' ∗ Uninit qB' ((xs.length + 1) * 8) ((cap' - (xs.length + 1)) * 8) ∗
         StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         memPred memB memO ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB' 0) ∗
         PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap')) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         Dealloc qB' (cap' * 8) .heap ∗ PqPtrArray prog.tags qB' 0 xs ∗
         PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel)) ?_
    intro _mInc _hSt
    pcm_steps
    -- Reassemble `PqPtrArray (xs ++ [(itemB, itemO)])` and `PqEntries (xs ++ [(itemB, itemO)])`
    have hStBU : PCMSt _
        ((PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB' 0) ∗
          PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
          BlockInfo qB' bmQ' ∗
          PqPtrArray prog.tags qB' 0 (xs ++ [(itemB, itemO)]) ∗
          PqEntries prog.tags 0 (xs ++ [(itemB, itemO)]) ∗ lessInv) ∗
         (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
          StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
          memPred memB memO ∗
          PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
          PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length + 1))) ∗
          PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap')) ∗
          Dealloc qB' (cap' * 8) .heap ∗
          Uninit qB' ((xs.length + 1) * 8) ((cap' - (xs.length + 1)) * 8))) _F :=
      _hSt.conseq (by
        refine (show _ ⊢
          (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB' 0) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           BlockInfo qB' bmQ' ∗
           (PqPtrArray prog.tags qB' 0 xs ∗
            PointsToRW prog.tags qB' (xs.length * 8) (.ptr pqEntryTy) (entryPtr (itemB, itemO))) ∗
           (PqEntries prog.tags 0 xs ∗
            PointsToRW prog.tags itemB itemO sizeTy (.int .u64 (BitVec.ofNat 64 xs.length))) ∗ lessInv) ∗
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length + 1))) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap')) ∗
           Dealloc qB' (cap' * 8) .heap ∗
           Uninit qB' ((xs.length + 1) * 8) ((cap' - (xs.length + 1)) * 8)) by pcm_cancel).trans ?_
        refine psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_right ?_)))
        refine psep_mono PqPtrArray_snoc (psep_mono_left ?_)
        exact (show _ ⊢ PqEntries prog.tags 0 xs ∗ ⌜itemO + 8 < ptrDiffLimit⌝ ∗
          PointsToRW prog.tags itemB itemO sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) by
          refine psep_mono_right (psep_pure_intro_left hitemLim (Entails.refl _))).trans
          (PqEntries_snoc (e := (itemB, itemO))))
    refine WP.call_args_pcm (S := pqBubbleUpSpec prog.tags lessSym lessInv)
      (pqB, pqO, qB', bmQ', xs ++ [(itemB, itemO)], xs.length)
      hBubbleUpValid rfl ?_
      (hStBU.conseq (by
        dsimp only [pqBubbleUpSpec]
        exact psep_mono_left (psep_pure_intro_left
          ⟨rfl, hlim, by simp, by simp; omega, by simp; omega⟩ (Entails.refl _))))
      trivial ?_
    · exact coerce_ptr_u64 (Or.inr ⟨_, _, rfl⟩)
    intro rvBU mBU osBU hStBU' _
    dsimp only [pqBubbleUpSpec] at hStBU'
    obtain ⟨hrvBU, hStBU1⟩ := (hStBU'.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hStBU'; subst hrvBU
    obtain ⟨xs', hStBU2⟩ := elim_exists_right (hStBU1.conseq (show _ ⊢
      (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB' 0) ∗
       PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
       BlockInfo qB' bmQ' ∗ lessInv ∗
       StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
       memPred memB memO ∗
       PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
       PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length + 1))) ∗
       PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap')) ∗
       Dealloc qB' (cap' * 8) .heap ∗
       Uninit qB' ((xs.length + 1) * 8) ((cap' - (xs.length + 1)) * 8)) ∗
      (pexists fun xs' => ⌜xs'.length = (xs ++ [(itemB, itemO)]).length⌝ ∗
        PqPtrArray prog.tags qB' 0 xs' ∗ PqEntries prog.tags 0 xs') by pcm_cancel))
    obtain ⟨hlenEq, _hSt⟩ := hStBU2.elim_pure_sep_right
    clear hStBU1 hStBU2
    have hlenXs' : xs'.length = xs.length + 1 := by simpa using hlenEq
    pcm_steps
    refine Entails.trans ?_ (psep_mono_right por_inr)
    refine (show _ ⊢ lessInv ∗
      (memPred memB memO ∗
       PqFields prog.tags pqB pqO (.ptr qB' 0) (.ptr memB (Int64.ofInt (memO : Int))) xs'.length cap' (.fnPtr lessSym) ∗
       Dealloc qB' (cap' * 8) .heap ∗ BlockInfo qB' bmQ' ∗ PqPtrArray prog.tags qB' 0 xs' ∗
       Uninit qB' (xs'.length * 8) ((cap' - xs'.length) * 8) ∗ PqEntries prog.tags 0 xs') by
      rw [hlenXs']; unfold PqFields; pcm_cancel).trans ?_
    refine psep_mono_right (pexists_intro (some (qB', bmQ')) (pexists_intro cap' (pexists_intro xs' ?_)))
    refine psep_pure_intro_left ⟨rfl, hlenXs'⟩ ?_
    unfold PqInv PqArrayBuf pqQVal
    refine psep_pure_intro_left hlim ?_
    refine (show _ ⊢ memPred memB memO ∗
      PqFields prog.tags pqB pqO (.ptr qB' 0) (.ptr memB (Int64.ofInt (memO : Int))) xs'.length cap' (.fnPtr lessSym) ∗
      (Dealloc qB' (cap' * 8) .heap ∗ BlockInfo qB' bmQ' ∗ PqPtrArray prog.tags qB' 0 xs' ∗
       Uninit qB' (xs'.length * 8) ((cap' - xs'.length) * 8)) ∗
      PqEntries prog.tags 0 xs' by pcm_cancel).trans ?_
    exact psep_mono_right (psep_mono_right (psep_mono_left
      (psep_pure_intro_left ⟨hrw', hsz', hk', hal', by omega, hcapLim'⟩ (Entails.refl _))))
  -- Shared growth branch (`pq->capacity <= pq->length`)
  have doGrow : ∀ (mG : Mem) (osG : OSState),
      cap ≤ xs.length →
      PCMSt mG
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         memPred memB memO ∗
         PqFields prog.tags pqB pqO (pqQVal qB?) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
         PqArrayBuf prog.tags qB? cap xs ∗
         PqEntries prog.tags 0 xs ∗
         PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) _F →
      WP prog cfg ext n
        (.running (.stmt (.block [
            .decl { name := "nq", ty := .ptr .void },
            .decl { name := "ncapacity", ty := sizeTy },
            .expr (.assign .eq (.var "ncapacity")
              (.call (.var "nghttp3_max_unsigned_long_int")
                [.paren (.lit 4), .paren (.binary .mul (.arrow (.var "pq") "capacity") (.lit 2))])),
            .expr (.assign .eq (.var "nq")
              (.call (.var "nghttp3_mem_realloc")
                [.arrow (.var "pq") "mem", .arrow (.var "pq") "q",
                 .binary .mul (.var "ncapacity") (.paren (.sizeOfTy (.ptr pqEntryTy)))])),
            .ifStmt (.binary .eq (.var "nq") (.paren (.cast (.ptr .void) (.lit 0))))
              (.block [.returnStmt (some (.unary .neg (.lit 901)))]) none,
            .expr (.assign .eq (.arrow (.var "pq") "capacity") (.var "ncapacity")),
            .expr (.assign .eq (.arrow (.var "pq") "q") (.var "nq"))]))
          (("item", bItem, .ptr pqEntryTy) :: ("pq", bPq, .ptr pqTy) :: (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv))
          [] mG osG
          (.stmts
            [.expr (.assign .eq (.index (.arrow (.var "pq") "q") (.arrow (.var "pq") "length")) (.var "item")),
             .expr (.assign .eq (.arrow (.var "item") "index") (.arrow (.var "pq") "length")),
             .expr (.incDec .preInc (.arrow (.var "pq") "length")),
             .expr (.call (.var "bubble_up") [.var "pq", .arrow (.var "item") "index"]),
             .returnStmt (some (.lit 0))]
            (.blockEnd
              (("item", bItem, .ptr pqEntryTy) :: ("pq", bPq, .ptr pqTy) :: (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv))
              [bItem, bPq]
              (.callFrame _env _blks (.int .i32) pqTU_fn_nghttp3_pq_push.body _fs _ctx _k)))) _Φ := by
    intro mG osG hcapLe hStG
    have hcap64 : cap < 2 ^ 64 := by omega
    have hcap2_64 : cap * 2 < 2 ^ 64 := by omega
    let ncap : Nat := max 4 (cap * 2)
    have hncap64 : ncap < 2 ^ 64 := by omega
    have hncap8 : ncap * 8 < ptrDiffLimit := hcapGrowLim
    have hncap8_64 : ncap * 8 < 2 ^ 64 := by omega
    have hmul2 : BitVec.ofNat 64 cap * 2#64 = BitVec.ofNat 64 (cap * 2) :=
      bv64_mul_ofNat hcap2_64 hcap64 (by decide)
    have hmul8 : BitVec.ofNat 64 ncap * 8#64 = BitVec.ofNat 64 (ncap * 8) :=
      bv64_mul_ofNat hncap8_64 hncap64 (by decide)
    have hMaxEq : (if (4#64 : BitVec 64).toNat < (BitVec.ofNat 64 (cap * 2)).toNat
        then BitVec.ofNat 64 (cap * 2) else 4#64) = BitVec.ofNat 64 ncap := by
      have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
      rw [h4, bv64_ofNat_toNat hcap2_64]
      by_cases hlt : 4 < cap * 2
      · simp [hlt, ncap, Nat.max_eq_right (by omega : 4 ≤ cap * 2)]
      · simp [hlt, ncap, Nat.max_eq_left (by omega : cap * 2 ≤ 4)]
    have hStG1 : PCMSt mG _ _F := hStG
    unfold PqFields at hStG1
    have _hSt := hStG1
    -- Step through `void *nq; size_t ncapacity; ncapacity = nghttp3_max_unsigned_long_int((4), (pq->capacity * 2));`
    pcm_steps
    have hmul2Eq := u64_mul_2_eq hcap2_64
    dsimp only [IntKind.bits] at hmul2Eq ⊢
    rw [hmul2Eq]
    refine WP.call_args_pcm (S := maxUlongSpec) (4#64, BitVec.ofNat 64 (cap * 2))
      hMaxValid rfl ?_
      (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _))) trivial ?_
    · exact coerce_i32_4_u64
    intro rvM m1 os1 hStM _
    dsimp only [maxUlongSpec] at hStM
    obtain ⟨hrvM, hStM1⟩ := hStM.elim_pure_left
    clear hStM
    have hrvM' : rvM = Val.int .u64 (BitVec.ofNat 64 ncap) := hrvM.trans (congrArg (Val.int .u64) hMaxEq)
    subst hrvM'
    have _hSt := hStM1
    -- Step to `nghttp3_mem_realloc(pq->mem, pq->q, ncapacity * (sizeof(nghttp3_pq_entry *)))`
    pcm_steps
    have hmul8Eq := u64_mul_8_eq hncap8_64
    dsimp only [IntKind.bits] at hmul8Eq ⊢
    rw [hmul8Eq]
    -- Case split on `qB?` to pack `ngMemReallocSpec` precondition
    cases qB? with
    | none =>
      unfold PqArrayBuf pqQVal at _hSt
      obtain ⟨⟨hcap0, hxs0⟩, hStN⟩ := (_hSt.conseq (by
        have hP : ∀ S1 S2 : PProp,
          S1 ∗ S2 ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
          StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
          memPred memB memO ∗
          PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) .null ∗
          PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
          PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
          PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
          PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
          ⌜cap = 0 ∧ xs = []⌝ ∗ PqEntries prog.tags 0 xs ∗
          PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv ⊢
          ⌜cap = 0 ∧ xs = []⌝ ∗
          (memPred memB memO ∗
           (S1 ∗ S2 ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
            StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
            PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) .null ∗
            PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
            PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
            PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
            PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
            PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv)) :=
          fun _ _ => by pcm_cancel
        exact hP _ _)).elim_pure_left
      clear _hSt
      refine WP.call_args_pcm (S := ngMemReallocSpec memPred)
        (memB, memO, .null, none, [], ncap * 8)
        hReallocValid rfl ?_
        (hStN.conseq (by
          dsimp only [ngMemReallocSpec]
          exact psep_mono_left (psep_pure_intro_left ⟨rfl, Nat.zero_le _, hncap8, by omega⟩
            ((psep_emp_right _).mpr.trans (psep_mono_right (ppure_intro ⟨rfl, rfl⟩))))))
        trivial ?_
      · exact coerce_ptr_ptr_u64 (Or.inr ⟨_, _, rfl⟩) (Or.inl rfl)
      intro rvR m2 os2 hStR _
      dsimp only [ngMemReallocSpec] at hStR
      rcases elim_or_right (hStR.conseq (by
        have hP : ∀ A B C : PProp, (A ∗ B) ∗ C ⊢ (A ∗ C) ∗ B := fun _ _ _ => by pcm_cancel
        exact hP _ _ _)) with hFail | hSucc
      · -- OOM (`rvR = .null`): `return -901;`
        obtain ⟨hrvN, hFail1⟩ := (hFail.conseq (by
          have hP : ∀ A B C : PProp, A ∗ (B ∗ C) ⊢ B ∗ (A ∗ C) := fun _ _ _ => by pcm_cancel
          exact hP _ _ _)).elim_pure_left
        obtain ⟨_, _hSt⟩ := (hFail1.conseq (by
          have hP : ∀ A B : PProp, A ∗ B ⊢ B ∗ A := fun _ _ => by pcm_cancel
          exact hP _ _)).elim_pure_left
        clear hStR hFail hFail1; subst hrvN
        pcm_steps
        · refine Entails.trans ?_ (psep_mono_right por_inl)
          refine (show _ ⊢ lessInv ∗
            (memPred memB memO ∗
             PqFields prog.tags pqB pqO .null (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
             PqEntries prog.tags 0 xs ∗
             PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx)) by unfold PqFields; pcm_cancel).trans ?_
          refine psep_mono_right (psep_pure_intro_left rfl ?_)
          unfold PqInv PqArrayBuf pqQVal
          refine (show _ ⊢ (memPred memB memO ∗
              PqFields prog.tags pqB pqO .null (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
              PqEntries prog.tags 0 xs) ∗
            PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) by pcm_cancel).trans ?_
          refine psep_mono_left (psep_pure_intro_left hlim (psep_mono_right (psep_mono_right ?_)))
          exact psep_pure_intro_left ⟨hcap0, hxs0⟩ (Entails.refl _)
        · contradiction
      · -- Growth succeeded: `rvR = .ptr newB 0`
        obtain ⟨newB, hS1⟩ := elim_exists_right hSucc
        obtain ⟨bmNew, hS2⟩ := elim_exists_right hS1
        obtain ⟨⟨hrvP, hrwN, hszN, hkN, halN, hlimN⟩, _hSt⟩ := hS2.elim_pure_sep_right
        clear hStR hSucc hS1 hS2; subst hrvP
        pcm_steps
        · contradiction
        subst hxs0
        exact doInsert newB bmNew ncap _ os2 hrwN hszN hkN halN (by simp only [List.length_nil, ncap]; omega) hncap8 (_hSt.conseq (by
          refine (show _ ⊢
            (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
             memPred memB memO ∗
             PqFields prog.tags pqB pqO (.ptr newB 0) (.ptr memB (Int64.ofInt (memO : Int))) 0 ncap (.fnPtr lessSym) ∗
             Dealloc newB (ncap * 8) .heap ∗ BlockInfo newB bmNew ∗
             PqPtrArray prog.tags newB 0 [] ∗
             Uninit newB (0 * 8) ((ncap - 0) * 8) ∗
             PqEntries prog.tags 0 [] ∗
             PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) ∗
            PointsToRaw newB 0 Frac.full [] by
            unfold PqFields PqPtrArray
            simp only [Nat.zero_mul, Nat.sub_zero, List.length_nil]
            pcm_cancel).trans ?_
          exact (psep_mono_right (PointsToRaw_nil newB 0 Frac.full).mp).trans (psep_emp_right _).mp))
    | some pQ =>
      rcases pQ with ⟨qB, bmQ⟩
      unfold PqArrayBuf pqQVal at _hSt
      obtain ⟨⟨hrw, hszQ, hkQ, halQ, hlenLe, hcapLim⟩, hStS⟩ := (_hSt.conseq (by
        have hP : ∀ S1 S2 : PProp,
          S1 ∗ S2 ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
          StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
          memPred memB memO ∗
          PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
          PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
          PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
          PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
          PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
          (⌜bmQ.perm = .rw ∧ bmQ.size = cap * 8 ∧ bmQ.kind = .heap ∧
            bmQ.baseAddr.toNat % 8 = 0 ∧ xs.length ≤ cap ∧ cap * 8 < ptrDiffLimit⌝ ∗
           Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗
           Uninit qB (xs.length * 8) ((cap - xs.length) * 8)) ∗
          PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv ⊢
          ⌜bmQ.perm = .rw ∧ bmQ.size = cap * 8 ∧ bmQ.kind = .heap ∧
            bmQ.baseAddr.toNat % 8 = 0 ∧ xs.length ≤ cap ∧ cap * 8 < ptrDiffLimit⌝ ∗
          ((BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs) ∗
           (memPred memB memO ∗ Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
            S1 ∗ S2 ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
            StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
            PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
            PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
            PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
            PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
            PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
            PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv)) :=
          fun _ _ => by pcm_cancel
        exact hP _ _)).elim_pure_left
      clear _hSt
      have hRawLen : (pqPtrBytes xs).length = xs.length * 8 := pqPtrBytes_length xs
      have hStRaw := hStS.conseq (psep_mono_left (by
        simpa [Nat.zero_mul] using PqPtrArray_to_raw (tags := prog.tags) (qB := qB) (bmQ := bmQ) 0 xs))
      clear hStS
      refine WP.call_args_pcm (S := ngMemReallocSpec memPred)
        (memB, memO, .ptr qB 0, some (qB, cap * 8), pqPtrBytes xs, ncap * 8)
        hReallocValid rfl ?_
        (hStRaw.conseq (by
          dsimp only [ngMemReallocSpec]
          have hP : ∀ S1 S2 : PProp,
            (BlockInfo qB bmQ ∗ PointsToRaw qB 0 Frac.full (pqPtrBytes xs)) ∗
            (memPred memB memO ∗ Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
             S1 ∗ S2 ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) ⊢
            (memPred memB memO ∗ Dealloc qB (cap * 8) .heap ∗ PointsToRaw qB 0 Frac.full (pqPtrBytes xs) ∗
             Uninit qB (pqPtrBytes xs).length (cap * 8 - (pqPtrBytes xs).length)) ∗
            (BlockInfo qB bmQ ∗ S1 ∗ S2 ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) := by
            intro _ _
            rw [hRawLen, show cap * 8 - xs.length * 8 = (cap - xs.length) * 8 by omega]
            pcm_cancel
          refine (hP _ _).trans ?_
          refine psep_mono_left (psep_pure_intro_left ⟨rfl, by omega, hncap8, by omega⟩ (psep_mono_right ?_))
          exact psep_pure_intro_left ⟨rfl, by omega, hcapLim⟩ (Entails.refl _)))
        trivial ?_
      · exact coerce_ptr_ptr_u64 (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
      intro rvR m2 os2 hStR _
      dsimp only [ngMemReallocSpec] at hStR
      rcases elim_or_right (hStR.conseq (by
        have hP : ∀ A B C : PProp, (A ∗ B) ∗ C ⊢ (A ∗ C) ∗ B := fun _ _ _ => by pcm_cancel
        exact hP _ _ _)) with hFail | hSucc
      · -- OOM (`rvR = .null`): restore `PqPtrArray` from `PointsToRaw` + `BlockInfo qB bmQ`, return `-901`
        obtain ⟨hrvN, hFail1⟩ := (hFail.conseq (by
          have hP : ∀ A B C : PProp, A ∗ (B ∗ C) ⊢ B ∗ (A ∗ C) := fun _ _ _ => by pcm_cancel
          exact hP _ _ _)).elim_pure_left
        obtain ⟨_, hFail2⟩ := (hFail1.conseq (by
          have hP : ∀ A B C : PProp, A ∗ (B ∗ C) ⊢ B ∗ (A ∗ C) := fun _ _ _ => by pcm_cancel
          exact hP _ _ _)).elim_pure_left
        clear hStR hFail hFail1; subst hrvN
        have hP : ∀ S1 S2 : PProp,
          (memPred memB memO ∗ BlockInfo qB bmQ ∗ S1 ∗ S2 ∗
           StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) ∗
          (Dealloc qB (cap * 8) .heap ∗ PointsToRaw qB 0 Frac.full (pqPtrBytes xs) ∗
           Uninit qB (pqPtrBytes xs).length (cap * 8 - (pqPtrBytes xs).length)) ⊢
          (BlockInfo qB bmQ ∗ PointsToRaw qB 0 Frac.full (pqPtrBytes xs)) ∗
          (S1 ∗ S2 ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
           memPred memB memO ∗ Dealloc qB (cap * 8) .heap ∗
           Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) := by
          intro _ _
          rw [hRawLen, show cap * 8 - xs.length * 8 = (cap - xs.length) * 8 by omega]
          pcm_cancel
        have hOfRawQ : BlockInfo qB bmQ ∗ PointsToRaw qB 0 Frac.full (pqPtrBytes xs) ⊢
            BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs := by
          simpa [Nat.zero_mul] using
            PqPtrArray_of_raw (tags := prog.tags) (qB := qB) (bmQ := bmQ) hrw halQ 0 xs (by omega)
        have _hSt := hFail2.conseq ((hP _ _).trans (psep_mono_left hOfRawQ))
        clear hFail2
        pcm_steps
        · refine Entails.trans ?_ (psep_mono_right por_inl)
          refine (show _ ⊢ lessInv ∗
            (memPred memB memO ∗
             PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
             (Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗
              Uninit qB (xs.length * 8) ((cap - xs.length) * 8)) ∗
             PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx)) by
            unfold PqFields; pcm_cancel).trans ?_
          refine psep_mono_right (psep_pure_intro_left rfl ?_)
          unfold PqInv PqArrayBuf pqQVal; dsimp only
          refine (show _ ⊢ (memPred memB memO ∗
              PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
              (Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗
               Uninit qB (xs.length * 8) ((cap - xs.length) * 8)) ∗
              PqEntries prog.tags 0 xs) ∗
            PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) by pcm_cancel).trans ?_
          refine psep_mono_left (psep_pure_intro_left hlim (psep_mono_right (psep_mono_right (psep_mono_left ?_))))
          exact psep_pure_intro_left ⟨hrw, hszQ, hkQ, halQ, hlenLe, hcapLim⟩ (Entails.refl _)
        · contradiction
      · -- Growth succeeded: `rvR = .ptr newB 0`, drop stale `BlockInfo qB bmQ`, rebuild `PqPtrArray` on `newB`
        obtain ⟨newB, hS1⟩ := elim_exists_right hSucc
        obtain ⟨bmNew, hS2⟩ := elim_exists_right hS1
        obtain ⟨⟨hrvP, hrwN, hszN, hkN, halN, hlimN⟩, hS3⟩ := hS2.elim_pure_sep_right
        clear hStR hSucc hS1 hS2; subst hrvP
        have hP : ∀ S1 S2 : PProp,
          (memPred memB memO ∗ BlockInfo qB bmQ ∗ S1 ∗ S2 ∗
           StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) ∗
          (Dealloc newB (ncap * 8) .heap ∗ BlockInfo newB bmNew ∗
           PointsToRaw newB 0 Frac.full (pqPtrBytes xs) ∗
           Uninit newB (pqPtrBytes xs).length (ncap * 8 - (pqPtrBytes xs).length)) ⊢
          ((BlockInfo newB bmNew ∗ PointsToRaw newB 0 Frac.full (pqPtrBytes xs)) ∗
           (S1 ∗ S2 ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
            StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
            memPred memB memO ∗ Dealloc newB (ncap * 8) .heap ∗
            Uninit newB (xs.length * 8) ((ncap - xs.length) * 8) ∗
            PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
            PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
            PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
            PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
            PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
            PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv)) ∗
          BlockInfo qB bmQ := by
          intro _ _
          rw [hRawLen, show ncap * 8 - xs.length * 8 = (ncap - xs.length) * 8 by omega]
          pcm_cancel
        have hOfRawNew : BlockInfo newB bmNew ∗ PointsToRaw newB 0 Frac.full (pqPtrBytes xs) ⊢
            BlockInfo newB bmNew ∗ PqPtrArray prog.tags newB 0 xs := by
          simpa [Nat.zero_mul] using
            PqPtrArray_of_raw (tags := prog.tags) (qB := newB) (bmQ := bmNew) hrwN halN 0 xs (by omega)
        have _hSt := (hS3.conseq ((hP _ _).trans (psep_mono_left (psep_mono_left hOfRawNew)))).drop_right
        clear hS3
        pcm_steps
        · contradiction
        exact doInsert newB bmNew ncap _ os2 hrwN hszN hkN halN (by omega) hncap8
          (_hSt.conseq (by unfold PqFields; pcm_cancel))
  -- Dispatch on `pq->capacity <= pq->length`
  have hlenLeCap : xs.length ≤ cap := by
    cases qB? with
    | none =>
      unfold PqArrayBuf at _hSt
      obtain ⟨⟨hcap0, hxs0⟩, _⟩ := (_hSt.conseq (show _ ⊢ ⌜cap = 0 ∧ xs = []⌝ ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         memPred memB memO ∗
         PqFields prog.tags pqB pqO (pqQVal none) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
         PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) by pcm_cancel)).elim_pure_left
      subst hcap0 hxs0; exact Nat.zero_le _
    | some pQ =>
      rcases pQ with ⟨qB, bmQ⟩
      unfold PqArrayBuf at _hSt; dsimp only at _hSt
      obtain ⟨⟨_, _, _, _, hle, _⟩, _⟩ := (_hSt.conseq (show _ ⊢
        ⌜bmQ.perm = .rw ∧ bmQ.size = cap * 8 ∧ bmQ.kind = .heap ∧
         bmQ.baseAddr.toNat % 8 = 0 ∧ xs.length ≤ cap ∧ cap * 8 < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         memPred memB memO ∗
         PqFields prog.tags pqB pqO (pqQVal (some (qB, bmQ))) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
         Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗
         Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
         PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) by pcm_cancel)).elim_pure_left
      exact hle
  have hcap64 : cap < 2 ^ 64 := by omega
  have hlen64 : xs.length < 2 ^ 64 := by omega
  have hua : IntKind.u64.usualArith IntKind.u64 = IntKind.u64 := rfl
  have hc1 : ((cap : Int) % ((2 ^ 64 : Nat) : Int)).toNat = cap := by omega
  have hl1 : ((xs.length : Int) % ((2 ^ 64 : Nat) : Int)).toNat = xs.length := by omega
  unfold PqFields at _hSt
  iterate 12 pcm_step
  · -- True branch (`cap ≤ xs.length`): grow then insert
    have hcapLe : cap ≤ xs.length := by
      by_cases h : cap ≤ xs.length
      · exact h
      · exfalso
        simp only [hua, IntKind.signed, IntKind.bits, cmpOrd, bv64_ofNat_toNat hcap64, bv64_ofNat_toNat hlen64,
          Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt, hc1, hl1] at _hbr
        have hf : ¬(cap ≤ xs.length) := h
        simp [hf] at _hbr
        exact _hbr rfl
    exact doGrow _m _os hcapLe (_hSt.conseq (by unfold PqFields; pcm_cancel))
  · -- False branch (`xs.length < cap`): insert directly
    have hltCap : xs.length < cap := by
      by_cases h : xs.length < cap
      · exact h
      · exfalso
        simp only [hua, IntKind.signed, IntKind.bits, cmpOrd, bv64_ofNat_toNat hcap64, bv64_ofNat_toNat hlen64,
          Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt, hc1, hl1] at _hbr
        have ht : cap ≤ xs.length := by omega
        simp [ht] at _hbr
        exact (by decide : (1#32 : BitVec 32) ≠ 0#32) _hbr
    cases qB? with
    | none =>
      unfold PqArrayBuf at _hSt; dsimp only at _hSt
      obtain ⟨⟨hcap0, _⟩, _⟩ := (_hSt.conseq (show _ ⊢ ⌜cap = 0 ∧ xs = []⌝ ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         memPred memB memO ∗
         PqFields prog.tags pqB pqO (pqQVal none) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
         PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) by
        unfold PqFields; pcm_cancel)).elim_pure_left
      omega
    | some pQ =>
      rcases pQ with ⟨qB, bmQ⟩
      unfold PqArrayBuf pqQVal at _hSt; dsimp only at _hSt
      obtain ⟨⟨hrw, hszQ, hkQ, halQ, _, hcapLim⟩, hStS⟩ := (_hSt.conseq (show _ ⊢
        ⌜bmQ.perm = .rw ∧ bmQ.size = cap * 8 ∧ bmQ.kind = .heap ∧
         bmQ.baseAddr.toNat % 8 = 0 ∧ xs.length ≤ cap ∧ cap * 8 < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         StackSlot prog.tags bItem (.ptr pqEntryTy) (.ptr itemB (Int64.ofInt (itemO : Int))) ∗
         memPred memB memO ∗
         PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
         Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗
         Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
         PqEntries prog.tags 0 xs ∗ PointsToRW prog.tags itemB itemO sizeTy (.int .u64 oldIdx) ∗ lessInv) by
        unfold PqFields; pcm_cancel)).elim_pure_left
      clear _hSt; have _hSt := hStS
      unfold PqFields at _hSt
      pcm_steps
      exact doInsert qB bmQ cap _m _os hrw hszQ hkQ halQ hltCap hcapLim (_hSt.conseq (by unfold PqFields; pcm_cancel))


theorem pq_push_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (lessSym : String) (lessInv : PProp)
    (hMaxValid : PCMFnValid prog cfg ext n "nghttp3_max_unsigned_long_int" maxUlongSpec)
    (hReallocValid : PCMFnValid prog cfg ext n "nghttp3_mem_realloc" (ngMemReallocSpec memPred))
    (hBubbleUpValid : PCMFnValid prog cfg ext n "bubble_up" (pqBubbleUpSpec prog.tags lessSym lessInv))
    (hprotoMax : prog.fnProtos "nghttp3_max_unsigned_long_int" = some (.int .u64, [.int .u64, .int .u64], false))
    (hlookMax : (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv).lookup "nghttp3_max_unsigned_long_int" = none)
    (henumMax : enumConst? prog.tags "nghttp3_max_unsigned_long_int" = none)
    (hprotoRealloc : prog.fnProtos "nghttp3_mem_realloc" = some (.ptr .void, [.ptr (.const_ ngMemTy), .ptr .void, sizeTy], false))
    (hlookRealloc : (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv).lookup "nghttp3_mem_realloc" = none)
    (henumRealloc : enumConst? prog.tags "nghttp3_mem_realloc" = none)
    (hprotoBU : prog.fnProtos "bubble_up" = some (.void, [.ptr pqTy, sizeTy], false))
    (hlookBU : (prog.fnStatics "nghttp3_pq_push" ++ prog.globalEnv).lookup "bubble_up" = none)
    (henumBU : enumConst? prog.tags "bubble_up" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_push"
      pqTU_fn_nghttp3_pq_push (pqPushSpec prog.tags memPred lessSym lessInv) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, memB, memO, qB?, cap, xs, itemB, itemO, oldIdx⟩
  dsimp only [pqPushSpec] at _hSt hk
  obtain ⟨⟨hargs, hitemLim, hcapGrowLim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  subst ha1 ha2
  refine pq_push_exec L memPred lessSym lessInv hMaxValid hReallocValid hBubbleUpValid
    hprotoMax hlookMax henumMax hprotoRealloc hlookRealloc henumRealloc
    hprotoBU hlookBU henumBU hitemLim hcapGrowLim ?_ hk
  exact _hSt.conseq (by pcm_cancel)

/-! ## 3. `nghttp3_pq_pop` -/

def pqPopSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp)
    (lessSym : String) (lessInv : PProp) : PCMFnSpec where
  paramTys := [.ptr pqTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × BlockId × BlockMeta × Nat × List (BlockId × Nat)
  pre := fun g args =>
    let (pqB, pqO, memB, memO, qB, bmQ, cap, xs) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int))] ∧ 0 < xs.length⌝ ∗
    PqInv tags memPred pqB pqO memB memO (some (qB, bmQ)) cap lessSym xs ∗
    lessInv
  post := fun g _ rv =>
    let (pqB, pqO, memB, memO, qB, bmQ, cap, xs) := g
    ⌜rv = .void ∧ (xs.getD 0 (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗
    (pexists fun xs' => ⌜xs'.length = xs.length - 1⌝ ∗
      PqInv tags memPred pqB pqO memB memO (some (qB, bmQ)) cap lessSym xs') ∗
    lessInv

theorem pq_pop_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (lessSym : String) (lessInv : PProp)
    (hBubbleDownValid : PCMFnValid prog cfg ext n "bubble_down" (pqBubbleDownSpec prog.tags lessSym lessInv))
    (hprotoBD : prog.fnProtos "bubble_down" = some (.void, [.ptr pqTy, sizeTy], false))
    (hlookBD : (prog.fnStatics "nghttp3_pq_pop" ++ prog.globalEnv).lookup "bubble_down" = none)
    (henumBD : enumConst? prog.tags "bubble_down" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_pop"
      pqTU_fn_nghttp3_pq_pop (pqPopSpec prog.tags memPred lessSym lessInv) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, memB, memO, qB, bmQ, cap, xs⟩
  dsimp only [pqPopSpec] at _hSt hk
  obtain ⟨⟨hargs, hpos⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  unfold PqInv PqArrayBuf pqQVal at _hSt; dsimp only at _hSt
  obtain ⟨hlim, hSt1⟩ := (_hSt.conseq (show _ ⊢ ⌜pqO + 40 < ptrDiffLimit⌝ ∗
    (⌜bmQ.perm = .rw ∧ bmQ.size = cap * 8 ∧ bmQ.kind = .heap ∧
      bmQ.baseAddr.toNat % 8 = 0 ∧ xs.length ≤ cap ∧ cap * 8 < ptrDiffLimit⌝ ∗
     StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
     memPred memB memO ∗
     PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
     Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗
     Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
     PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel)).elim_pure_left
  obtain ⟨⟨hrw, hszQ, hkQ, halQ, hlenLe, hcapLim⟩, hSt2⟩ := hSt1.elim_pure_left
  clear _hSt hSt0 hSt1; have _hSt := hSt2
  have h64 : ptrDiffLimit < 2 ^ 64 := by rw [ptrDiffLimit_val]; decide
  have hlen64 : xs.length < 2 ^ 64 := by omega
  have hlenM1_64 : xs.length - 1 < 2 ^ 64 := by omega
  have hflQ := L.qTy; have hflL := L.lengthTy; have hflIdx := L.indexTy
  -- Shared suffix once `pq->length` is decremented to `xs.length - 1`, `ys` has length `xs.length - 1`,
  -- and `e0` (`xs.getD 0 (0,0)`) has been split off with `index = 0#64`
  have doBubbleDown : ∀ (ys : List (BlockId × Nat)) (mD : Mem) (osD : OSState),
      ys.length = xs.length - 1 →
      (xs.getD 0 (0, 0)).2 + 8 < ptrDiffLimit →
      PCMSt mD
        (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
         memPred memB memO ∗
         PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
         PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
         PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
         PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
         Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 ys ∗
         Uninit qB (ys.length * 8) ((cap - ys.length) * 8) ∗
         PqEntries prog.tags 0 ys ∗
         PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗
         lessInv) _F →
      WP prog cfg ext n
        (.running (.stmt (.expr (.call (.var "bubble_down") [.var "pq", .lit 0])))
          (("pq", _b, .ptr pqTy) :: (prog.fnStatics "nghttp3_pq_pop" ++ prog.globalEnv))
          [] mD osD
          (.stmts []
            (.blockEnd
              (("pq", _b, .ptr pqTy) :: (prog.fnStatics "nghttp3_pq_pop" ++ prog.globalEnv))
              [_b]
              (.callFrame _env _blks .void pqTU_fn_nghttp3_pq_pop.body _fs _ctx _k)))) _Φ := by
    intro ys mD osD hysLen he0Lim _hSt
    pcm_steps
    have hidxCond : 0 < ys.length ∨ (ys = [] ∧ 0 = 0) := by
      cases ys with
      | nil => exact Or.inr ⟨rfl, rfl⟩
      | cons _ _ => exact Or.inl (Nat.zero_lt_succ _)
    refine WP.call_args_pcm (S := pqBubbleDownSpec prog.tags lessSym lessInv)
      (pqB, pqO, qB, bmQ, ys, 0)
      hBubbleDownValid rfl ?_
      (_hSt.conseq (by
        dsimp only [pqBubbleDownSpec]
        refine (show _ ⊢
          (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 ys ∗ PqEntries prog.tags 0 ys ∗ lessInv) ∗
          (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           Dealloc qB (cap * 8) .heap ∗ Uninit qB (ys.length * 8) ((cap - ys.length) * 8) ∗
           PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64)) by pcm_cancel).trans ?_
        exact psep_mono_left (psep_pure_intro_left ⟨rfl, hlim, hidxCond, by omega, by omega⟩ (Entails.refl _))))
      trivial ?_
    · exact coerce_ptr_i32_0 (Or.inr ⟨_, _, rfl⟩)
    intro rvBD mBD osBD hStBD _
    dsimp only [pqBubbleDownSpec] at hStBD
    obtain ⟨hrvBD, hStBD1⟩ := (hStBD.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hStBD; subst hrvBD
    obtain ⟨xs', hStBD2⟩ := elim_exists_right (hStBD1.conseq (show _ ⊢
      (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
       PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
       PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
       BlockInfo qB bmQ ∗ lessInv ∗
       StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       memPred memB memO ∗
       PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
       PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
       Dealloc qB (cap * 8) .heap ∗ Uninit qB (ys.length * 8) ((cap - ys.length) * 8) ∗
       PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64)) ∗
      (pexists fun xs' => ⌜xs'.length = ys.length⌝ ∗ PqPtrArray prog.tags qB 0 xs' ∗ PqEntries prog.tags 0 xs') by pcm_cancel))
    obtain ⟨hlenEq, _hSt⟩ := hStBD2.elim_pure_sep_right
    clear hStBD1 hStBD2
    have hlenXs' : xs'.length = xs.length - 1 := by omega
    pcm_steps
    refine (show _ ⊢ PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗
      (memPred memB memO ∗
       PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs'.length cap (.fnPtr lessSym) ∗
       Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs' ∗
       Uninit qB (xs'.length * 8) ((cap - xs'.length) * 8) ∗ PqEntries prog.tags 0 xs') ∗
      lessInv by rw [hlenEq]; unfold PqFields; pcm_cancel).trans ?_
    refine psep_mono_right (psep_mono_left (pexists_intro xs' (psep_pure_intro_left hlenXs' ?_)))
    unfold PqInv PqArrayBuf pqQVal; dsimp only
    refine psep_pure_intro_left hlim ?_
    refine (show _ ⊢ memPred memB memO ∗
      PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs'.length cap (.fnPtr lessSym) ∗
      (Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs' ∗
       Uninit qB (xs'.length * 8) ((cap - xs'.length) * 8)) ∗
      PqEntries prog.tags 0 xs' by pcm_cancel).trans ?_
    exact psep_mono_right (psep_mono_right (psep_mono_left
      (psep_pure_intro_left ⟨hrw, hszQ, hkQ, halQ, by omega, hcapLim⟩ (Entails.refl _))))
  -- Case split on `xs.length = 1` vs `xs.length ≥ 2`
  have hne0 : BitVec.ofNat 64 xs.length ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [bv64_ofNat_toNat hlen64] at this
    simp only [BitVec.toNat_ofNat] at this; omega
  unfold PqFields at _hSt
  by_cases hlen1 : xs.length = 1
  · -- Single element: `xs = [e0]`
    cases xs with
    | nil => simp at hlen1
    | cons e0 rest =>
      cases rest with
      | cons _ _ => simp at hlen1
      | nil =>
        simp only [List.length_singleton, PqPtrArray, PqEntries, Nat.zero_mul] at _hSt ⊢
        obtain ⟨he0Lim, hSt3⟩ := (_hSt.conseq (show _ ⊢ ⌜e0.2 + 8 < ptrDiffLimit⌝ ∗
          (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 1#64) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
           PointsToRW prog.tags qB 0 (.ptr pqEntryTy) (entryPtr e0) ∗
           Uninit qB 8 ((cap - 1) * 8) ∗
           PointsToRW prog.tags e0.1 e0.2 sizeTy (.int .u64 0#64) ∗ lessInv) by pcm_cancel)).elim_pure_left
        clear _hSt hSt2; have _hSt := hSt3
        pcm_steps
        · -- Assert `pq->length` is true; step `pq->q[0] = pq->q[0]; pq->q[0]->index = 0; --pq->length;`
          refine wp_index_pq_q_lval_0 (bmQ := bmQ) (o0 := 0) (e0 := entryPtr e0)
            (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB 0 (.ptr pqEntryTy) (entryPtr e0) ∗
              (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               memPred memB memO ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 1#64) ∗
               PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               Dealloc qB (cap * 8) .heap ∗ Uninit qB 8 ((cap - 1) * 8) ∗
               PointsToRW prog.tags e0.1 e0.2 sizeTy (.int .u64 0#64) ∗ lessInv) by pcm_cancel)) ?_
          iterate 12 pcm_step
          refine wp_u64_sub_1 (a := 1) (by decide) (by decide) rfl rfl ?_
          refine wp_index_pq_q_rval (bmQ := bmQ) (idx := 0) (eV := entryPtr e0) (by decide) (by omega) rfl
            (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB 0 (.ptr pqEntryTy) (entryPtr e0) ∗
              (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               memPred memB memO ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 1#64) ∗
               PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               Dealloc qB (cap * 8) .heap ∗ Uninit qB 8 ((cap - 1) * 8) ∗
               PointsToRW prog.tags e0.1 e0.2 sizeTy (.int .u64 0#64) ∗ lessInv) by pcm_cancel)) ?_
          pcm_steps
          rw [Nat.add_zero e0.snd] at _hSt
          refine wp_preDec_size_pts (a := 1) (by decide) (by decide) rfl
            (_hSt.conseq (show _ ⊢ PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 1)) ∗
              (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               memPred memB memO ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
               PointsToRW prog.tags qB 0 (.ptr pqEntryTy) (entryPtr e0) ∗
               Uninit qB 8 ((cap - 1) * 8) ∗
               PointsToRW prog.tags e0.1 e0.2 sizeTy (.int .u64 0#64) ∗ lessInv) by pcm_cancel)) ?_
          intro _mDec _hSt
          iterate 2 pcm_step
          refine doBubbleDown [] _ _os rfl he0Lim (_hSt.conseq (by
            refine (show _ ⊢ (BlockInfo qB bmQ ∗ PointsToRW prog.tags qB 0 (.ptr pqEntryTy) (entryPtr e0)) ∗
              (Uninit qB 8 ((cap - 1) * 8) ∗
               StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               memPred memB memO ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 0#64) ∗
               PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               Dealloc qB (cap * 8) .heap ∗
               PointsToRW prog.tags e0.1 e0.2 sizeTy (.int .u64 0#64) ∗ lessInv) by pcm_cancel).trans ?_
            refine (psep_mono_left pointsToRW_to_uninit_ptr).trans ?_
            refine (show _ ⊢ (Uninit qB 0 8 ∗ Uninit qB 8 ((cap - 1) * 8)) ∗
              (BlockInfo qB bmQ ∗ StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               memPred memB memO ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 0#64) ∗
               PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               Dealloc qB (cap * 8) .heap ∗
               PointsToRW prog.tags e0.1 e0.2 sizeTy (.int .u64 0#64) ∗ lessInv) by pcm_cancel).trans ?_
            refine (psep_mono_left ((Uninit_add qB 0 8 ((cap - 1) * 8)).mpr)).trans ?_
            rw [show 8 + (cap - 1) * 8 = cap * 8 by omega]
            unfold PqPtrArray PqEntries; pcm_cancel))
        · exact False.elim (hne0 _hbr)
  · -- At least 2 elements (`0 < xs.length - 1`)
    have hgt1 : 0 < xs.length - 1 := by omega
    have hlastLt : xs.length - 1 < xs.length := by omega
    have hStE := _hSt.conseq (((show _ ⊢ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗
      (StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       memPred memB memO ∗
       PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
       PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
       PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
       PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
       PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
       Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
       Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel).trans
      (psep_mono (PqPtrArray_extract2_lt_mp hgt1 hlastLt)
        (psep_mono_left (fun _ hx => (PqEntries_extract2_lt (tags := prog.tags) hgt1 hlastLt _).mp hx)))).trans
      pull_pure_mid_pair)
    obtain ⟨⟨he0Lim, hlastLim⟩, hSt3⟩ := hStE.elim_pure_left
    clear _hSt hSt2 hStE; have _hSt := hSt3
    pcm_steps
    · refine wp_index_pq_q_lval_0 (bmQ := bmQ) (o0 := 0) (e0 := entryPtr (xs.getD 0 (0, 0)))
        (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB 0 (.ptr pqEntryTy) (entryPtr (xs.getD 0 (0, 0))) ∗
          (PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
           PqPtrArrayHole2 prog.tags qB xs 0 (xs.length - 1) ∗
           PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗
           PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
           PqEntriesHole2 prog.tags xs 0 (xs.length - 1) ∗
           StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by
          simp only [Nat.zero_mul]; pcm_cancel)) ?_
      iterate 12 pcm_step
      refine wp_u64_sub_1 hpos hlen64 rfl rfl ?_
      refine wp_index_pq_q_rval (bmQ := bmQ) (idx := xs.length - 1) (eV := entryPtr (xs.getD (xs.length - 1) (0, 0)))
        hlenM1_64 (by omega) rfl
        (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
          (PointsToRW prog.tags qB 0 (.ptr pqEntryTy) (entryPtr (xs.getD 0 (0, 0))) ∗
           PqPtrArrayHole2 prog.tags qB xs 0 (xs.length - 1) ∗
           PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗
           PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
           PqEntriesHole2 prog.tags xs 0 (xs.length - 1) ∗
           StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by
          simp only [Nat.zero_mul]; pcm_cancel)) ?_
      pcm_steps
      rw [Nat.add_zero (xs.getD (xs.length - 1) (0, 0)).snd] at _hSt
      refine wp_preDec_size_pts hpos hlen64 rfl
        (_hSt.conseq (show _ ⊢ PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
          (PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 0#64) ∗
           PointsToRW prog.tags qB 0 (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
           PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
           PqPtrArrayHole2 prog.tags qB xs 0 (xs.length - 1) ∗
           PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗
           PqEntriesHole2 prog.tags xs 0 (xs.length - 1) ∗
           StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
           Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel)) ?_
      intro _mDec _hSt
      iterate 2 pcm_step
      let ys := listReplaceWithLast xs 0
      have hysLen : ys.length = xs.length - 1 := listReplaceWithLast_length xs hgt1
      refine doBubbleDown ys _ _os hysLen he0Lim (_hSt.conseq (by
        refine (show _ ⊢
          (BlockInfo qB bmQ ∗ PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy)
            (entryPtr (xs.getD (xs.length - 1) (0, 0)))) ∗
          (PointsToRW prog.tags qB (0 * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
           PqPtrArrayHole2 prog.tags qB xs 0 (xs.length - 1)) ∗
          (PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2
            sizeTy (.int .u64 (BitVec.ofNat 64 0)) ∗
           PqEntriesHole2 prog.tags xs 0 (xs.length - 1)) ∗
          (Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
           StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           Dealloc qB (cap * 8) .heap ∗
           PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗ lessInv) by
          simp only [Nat.zero_mul]; pcm_cancel).trans ?_
        refine (psep_mono pointsToRW_to_uninit_ptr (psep_mono (PqPtrArray_replace_last hgt1)
          (psep_mono_left ((psep_pure_intro_left hlastLim (Entails.refl _)).trans (PqEntries_replace_last hgt1))))).trans ?_
        refine (show _ ⊢
          (Uninit qB ((xs.length - 1) * 8) 8 ∗ Uninit qB ((xs.length - 1) * 8 + 8) ((cap - xs.length) * 8)) ∗
          (BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 ys ∗ PqEntries prog.tags 0 ys ∗
           StackSlot prog.tags _b (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           Dealloc qB (cap * 8) .heap ∗
           PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗ lessInv) by
          rw [hysLen, show (xs.length - 1) * 8 + 8 = xs.length * 8 by omega]; pcm_cancel).trans ?_
        refine (psep_mono_left (Uninit_add qB ((xs.length - 1) * 8) 8 ((cap - xs.length) * 8)).mpr).trans ?_
        rw [← hysLen, show 8 + (cap - xs.length) * 8 = (cap - ys.length) * 8 by omega]
        pcm_cancel))
    · exact False.elim (hne0 _hbr)

/-! ## 4. `nghttp3_pq_remove` -/

def pqRemoveSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp)
    (lessSym : String) (lessInv : PProp) : PCMFnSpec where
  paramTys := [.ptr pqTy, .ptr pqEntryTy]
  retTy := .void
  ghost := BlockId × Nat × BlockId × Nat × BlockId × BlockMeta × Nat × List (BlockId × Nat) × Nat
  pre := fun g args =>
    let (pqB, pqO, memB, memO, qB, bmQ, cap, xs, k) := g
    ⌜args = [.ptr pqB (Int64.ofInt (pqO : Int)), entryPtr (xs.getD k (0, 0))] ∧ k < xs.length⌝ ∗
    PqInv tags memPred pqB pqO memB memO (some (qB, bmQ)) cap lessSym xs ∗
    lessInv
  post := fun g _ rv =>
    let (pqB, pqO, memB, memO, qB, bmQ, cap, xs, k) := g
    ⌜rv = .void ∧ (xs.getD k (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags (xs.getD k (0, 0)).1 (xs.getD k (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 k)) ∗
    (pexists fun xs' => ⌜xs'.length = xs.length - 1⌝ ∗
      PqInv tags memPred pqB pqO memB memO (some (qB, bmQ)) cap lessSym xs') ∗
    lessInv

set_option maxHeartbeats 800000 in
private theorem pq_remove_exec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (lessSym : String) (lessInv : PProp)
    (hPopValid : PCMFnValid prog cfg ext n "nghttp3_pq_pop" (pqPopSpec prog.tags memPred lessSym lessInv))
    (hLessValid : PCMFnValid prog cfg ext n lessSym (pqLessSpec lessInv))
    (hBubbleDownValid : PCMFnValid prog cfg ext n "bubble_down" (pqBubbleDownSpec prog.tags lessSym lessInv))
    (hBubbleUpValid : PCMFnValid prog cfg ext n "bubble_up" (pqBubbleUpSpec prog.tags lessSym lessInv))
    (hprotoPop : prog.fnProtos "nghttp3_pq_pop" = some (.void, [.ptr pqTy], false))
    (hlookPop : (prog.fnStatics "nghttp3_pq_remove" ++ prog.globalEnv).lookup "nghttp3_pq_pop" = none)
    (henumPop : enumConst? prog.tags "nghttp3_pq_pop" = none)
    (hprotoBD : prog.fnProtos "bubble_down" = some (.void, [.ptr pqTy, sizeTy], false))
    (hlookBD : (prog.fnStatics "nghttp3_pq_remove" ++ prog.globalEnv).lookup "bubble_down" = none)
    (henumBD : enumConst? prog.tags "bubble_down" = none)
    (hprotoBU : prog.fnProtos "bubble_up" = some (.void, [.ptr pqTy, sizeTy], false))
    (hlookBU : (prog.fnStatics "nghttp3_pq_remove" ++ prog.globalEnv).lookup "bubble_up" = none)
    (henumBU : enumConst? prog.tags "bubble_up" = none)
    {bPq bItem pqB memB qB : BlockId} {pqO memO cap idx : Nat} {bmQ : BlockMeta}
    {xs : List (BlockId × Nat)}
    {_env : Env} {_blks : List BlockId} {_m : Mem} {_os : OSState}
    {_fs : List ExprFrame} {_ctx : ExprCtx} {_k : Cont} {_F : Heaplet}
    {_Φ : Val → Mem → OSState → Prop}
    (hidx : idx < xs.length)
    (_hSt : PCMSt _m
      (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
       PqInv prog.tags memPred pqB pqO memB memO (some (qB, bmQ)) cap lessSym xs ∗ lessInv) _F)
    (hk : ∀ rv m' os',
      PCMSt m'
        (⌜rv = .void ∧ (xs.getD idx (0, 0)).2 + 8 < ptrDiffLimit⌝ ∗
         PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
         (pexists fun xs' => ⌜xs'.length = xs.length - 1⌝ ∗
           PqInv prog.tags memPred pqB pqO memB memO (some (qB, bmQ)) cap lessSym xs') ∗
         lessInv) _F →
      True →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv .void) _fs) _ctx []) _env _blks m' os' _k) _Φ) :
    WP prog cfg ext n
      (.running (.stmt pqTU_fn_nghttp3_pq_remove.body)
        (("item", bItem, .ptr pqEntryTy) :: ("pq", bPq, .ptr pqTy) ::
          (prog.fnStatics "nghttp3_pq_remove" ++ prog.globalEnv))
        [bItem, bPq] _m _os
        (.callFrame _env _blks .void pqTU_fn_nghttp3_pq_remove.body _fs _ctx _k)) _Φ := by
  unfold PqInv PqArrayBuf pqQVal at _hSt; dsimp only at _hSt
  obtain ⟨hlim, hSt1⟩ := (_hSt.conseq (show _ ⊢ ⌜pqO + 40 < ptrDiffLimit⌝ ∗
    (⌜bmQ.perm = .rw ∧ bmQ.size = cap * 8 ∧ bmQ.kind = .heap ∧
      bmQ.baseAddr.toNat % 8 = 0 ∧ xs.length ≤ cap ∧ cap * 8 < ptrDiffLimit⌝ ∗
     StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
     StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
     memPred memB memO ∗
     PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
     Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs ∗
     Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
     PqEntries prog.tags 0 xs ∗ lessInv) by pcm_cancel)).elim_pure_left
  obtain ⟨⟨hrw, hszQ, hkQ, halQ, hlenLe, hcapLim⟩, hSt2⟩ := hSt1.elim_pure_left
  clear _hSt hSt1
  have h64 : ptrDiffLimit < 2 ^ 64 := by rw [ptrDiffLimit_val]; decide
  have hlen64 : xs.length < 2 ^ 64 := by omega
  have hidx64 : idx < 2 ^ 64 := by omega
  have hlenM1_64 : xs.length - 1 < 2 ^ 64 := by omega
  have hflQ := L.qTy; have hflL := L.lengthTy; have hflLess := L.lessTy; have hflIdx := L.indexTy
  -- Extract slot `idx` and entry `idx` to pass the assert `pq->q[item->index] == item`
  unfold PqFields at hSt2
  have hStE := hSt2.conseq (((show _ ⊢ PqPtrArray prog.tags qB 0 xs ∗ PqEntries prog.tags 0 xs ∗
    (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
     StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
     memPred memB memO ∗
     PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
     PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
     PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
     PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
     PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
     Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
     Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel).trans
    (psep_mono (PqPtrArray_extract (tags := prog.tags) (qB := qB) hidx).mp
      (psep_mono_left (PqEntries_extract (tags := prog.tags) hidx).mp))).trans
    pull_pure_mid_pair)
  obtain ⟨hitemLim, _hSt⟩ := hStE.elim_pure_left
  clear hSt2 hStE
  -- Evaluate `pq->q[item->index] == item` (always `1#32`)
  pcm_steps
  refine wp_index_pq_q_rval (bmQ := bmQ) (idx := idx) (eV := entryPtr (xs.getD idx (0, 0))) hidx64 (by omega) rfl
    (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
      (PqPtrArrayHole prog.tags qB xs idx ∗
       PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
       PqEntriesHole prog.tags xs idx ∗
       StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
       StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
       memPred memB memO ∗
       PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
       PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
       PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
       PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
       PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
       Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel)) ?_
  iterate 4 pcm_step
  · -- Assert passed! Now branch on `idx = 0` vs `idx = xs.length - 1` vs `0 < idx < xs.length - 1`
    have hua32 : IntKind.u64.usualArith IntKind.i32 = IntKind.u64 := rfl
    have hua64 : IntKind.u64.usualArith IntKind.u64 = IntKind.u64 := rfl
    by_cases h0 : idx = 0
    · -- Case 1: `idx = 0` → `nghttp3_pq_pop(pq); return;`
      subst h0
      pcm_steps
      · -- Reassemble `PqInv` and call `nghttp3_pq_pop(pq)`
        have hStPop : PCMSt _m
            ((PqInv prog.tags memPred pqB pqO memB memO (some (qB, bmQ)) cap lessSym xs ∗ lessInv) ∗
             (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
              StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD 0 (0, 0))))) _F :=
          _hSt.conseq (by
            unfold PqInv PqArrayBuf pqQVal; dsimp only
            refine (show _ ⊢
              ((memPred memB memO ∗
                PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs.length cap (.fnPtr lessSym) ∗
                (Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
                 (PointsToRW prog.tags qB (0 * 8) (.ptr pqEntryTy) (entryPtr (xs.getD 0 (0, 0))) ∗
                  PqPtrArrayHole prog.tags qB xs 0) ∗
                 Uninit qB (xs.length * 8) ((cap - xs.length) * 8)) ∗
                (PointsToRW prog.tags (xs.getD 0 (0, 0)).1 (xs.getD 0 (0, 0)).2 sizeTy (.int .u64 0#64) ∗
                 PqEntriesHole prog.tags xs 0)) ∗ lessInv) ∗
              (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD 0 (0, 0)))) by
              unfold PqFields; simp only [Nat.zero_mul]; pcm_cancel).trans ?_
            refine psep_mono_left (psep_mono_left (psep_pure_intro_left hlim (psep_mono_right (psep_mono_right ?_))))
            refine psep_mono
              (psep_pure_intro_left ⟨hrw, hszQ, hkQ, halQ, hlenLe, hcapLim⟩
                (psep_mono_right (psep_mono_right (psep_mono_left
                  (PqPtrArray_extract (tags := prog.tags) (qB := qB) hidx).mpr))))
              ((psep_pure_intro_left hitemLim (Entails.refl _)).trans
                (PqEntries_extract (tags := prog.tags) hidx).mpr))
        refine WP.call_args_pcm (S := pqPopSpec prog.tags memPred lessSym lessInv)
          (pqB, pqO, memB, memO, qB, bmQ, cap, xs)
          hPopValid rfl ?_
          (hStPop.conseq (by
            dsimp only [pqPopSpec]
            exact psep_mono_left (psep_pure_intro_left ⟨rfl, by omega⟩ (Entails.refl _))))
          trivial ?_
        · exact coerce_ptr1 (Or.inr ⟨_, _, rfl⟩)
        intro rvP mP osP hStP _
        dsimp only [pqPopSpec] at hStP
        obtain ⟨⟨hrvP, he0Lim⟩, _hSt⟩ := (hStP.conseq (psep_assoc _ _ _).mp).elim_pure_left
        clear hStP; subst hrvP
        pcm_steps
    · -- `idx > 0`: `item->index == 0` is false
      iterate 11 pcm_step
      · exfalso
        rw [hua32] at _hbr
        simp only [IntKind.signed, IntKind.bits, cmpOrd, bv64_ofNat_toNat hidx64, Bool.false_eq_true, ↓reduceIte] at _hbr
        have hne0 : ¬((idx : Int) % 18446744073709551616 = 0) := by omega
        simp [hne0] at _hbr
        exact _hbr rfl
      -- Step `if (item->index == pq->length - 1)`
      by_cases hlast : idx = xs.length - 1
      · -- Case 2: `idx = xs.length - 1` → `--pq->length; return;`
        subst hlast
        iterate 13 pcm_step
        refine wp_u64_sub_1 (by omega) hlen64 rfl rfl ?_
        pcm_steps
        · -- True branch (`idx = xs.length - 1`): `--pq->length; return;`
          refine wp_preDec_size_pts (by omega) hlen64 rfl
            (_hSt.conseq (show _ ⊢ PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
              (PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
               PqPtrArrayHole prog.tags qB xs (xs.length - 1) ∗
               PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
               PqEntriesHole prog.tags xs (xs.length - 1) ∗
               StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
               memPred memB memO ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
               Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel)) ?_
          intro _mDec _hSt
          pcm_steps
          have hdrop : xs.drop (xs.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
          have htakeLen : (xs.take (xs.length - 1)).length = xs.length - 1 := List.length_take_of_le (by omega)
          refine (show _ ⊢
            PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2
              sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
            ((BlockInfo qB bmQ ∗ PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy)
                (entryPtr (xs.getD (xs.length - 1) (0, 0)))) ∗
             Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗
             memPred memB memO ∗
             PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) (xs.length - 1) cap (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗
             PqPtrArrayHole prog.tags qB xs (xs.length - 1) ∗
             PqEntriesHole prog.tags xs (xs.length - 1)) ∗
            lessInv by unfold PqFields; pcm_cancel).trans ?_
          refine psep_mono_right (psep_mono_left (pexists_intro (xs.take (xs.length - 1))
            (psep_pure_intro_left htakeLen ?_)))
          unfold PqInv PqArrayBuf pqQVal PqPtrArrayHole PqEntriesHole; dsimp only
          rw [hdrop]; dsimp only [PqPtrArray, PqEntries]
          refine (psep_mono_left pointsToRW_to_uninit_ptr).trans ?_
          refine (show _ ⊢
            (Uninit qB ((xs.length - 1) * 8) 8 ∗ Uninit qB ((xs.length - 1) * 8 + 8) ((cap - xs.length) * 8)) ∗
            (memPred memB memO ∗
             PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) (xs.take (xs.length - 1)).length cap (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
             PqPtrArray prog.tags qB 0 (xs.take (xs.length - 1)) ∗
             PqEntries prog.tags 0 (xs.take (xs.length - 1))) by
            rw [htakeLen, show (xs.length - 1) * 8 + 8 = xs.length * 8 by omega]; pcm_cancel).trans ?_
          refine (psep_mono_left (Uninit_add qB ((xs.length - 1) * 8) 8 ((cap - xs.length) * 8)).mpr).trans ?_
          have hUoff : (xs.length - 1) * 8 = (xs.take (xs.length - 1)).length * 8 := by omega
          have hUlen : 8 + (cap - xs.length) * 8 = (cap - (xs.take (xs.length - 1)).length) * 8 := by omega
          rw [hUoff, hUlen]
          refine psep_pure_intro_left hlim ?_
          refine (show _ ⊢ memPred memB memO ∗
            PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) (xs.take (xs.length - 1)).length cap (.fnPtr lessSym) ∗
            (Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
             PqPtrArray prog.tags qB 0 (xs.take (xs.length - 1)) ∗
             Uninit qB ((xs.take (xs.length - 1)).length * 8) ((cap - (xs.take (xs.length - 1)).length) * 8)) ∗
            PqEntries prog.tags 0 (xs.take (xs.length - 1)) by pcm_cancel).trans ?_
          exact psep_mono_right (psep_mono_right (psep_mono_left
            (psep_pure_intro_left ⟨hrw, hszQ, hkQ, halQ, by omega, hcapLim⟩ (Entails.refl _))))
        · exfalso
          rw [hua64] at _hbr
          simp only [IntKind.signed, IntKind.bits, cmpOrd, bv64_ofNat_toNat hlenM1_64,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at _hbr
          exact (by decide : (1#32 : BitVec 32) ≠ 0#32) _hbr
      · -- Case 3: `0 < idx < xs.length - 1` → replace `idx` with `xs[len-1]`, `--pq->length`, `bubble_down` or `bubble_up`
        have hidxLtLast : idx < xs.length - 1 := by omega
        have hlastLt : xs.length - 1 < xs.length := by omega
        -- Reassemble then split at `(idx, xs.length - 1)`
        have hSt2 := _hSt.conseq ((((show _ ⊢
          (PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
           PqPtrArrayHole prog.tags qB xs idx) ∗
          (PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
           PqEntriesHole prog.tags xs idx) ∗
          (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
           StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
           memPred memB memO ∗
           PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
           PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
           PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
           PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
           PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
           Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
           Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel).trans
          (psep_mono
            (PqPtrArray_extract (tags := prog.tags) (qB := qB) hidx).mpr
            (psep_mono_left ((psep_pure_intro_left hitemLim (Entails.refl _)).trans
              (PqEntries_extract (tags := prog.tags) hidx).mpr)))).trans
          (psep_mono (PqPtrArray_extract2_lt_mp hidxLtLast hlastLt)
            (psep_mono_left (PqEntries_extract2_lt (tags := prog.tags) hidxLtLast hlastLt).mp))).trans
          pull_pure_mid_pair)
        obtain ⟨⟨_, hlastLim⟩, hSt3⟩ := hSt2.elim_pure_left
        clear _hSt hSt2; have _hSt := hSt3
        iterate 13 pcm_step
        refine wp_u64_sub_1 (by omega) hlen64 rfl rfl ?_
        pcm_steps
        · exfalso
          rw [hua64] at _hbr
          simp only [IntKind.signed, IntKind.bits, cmpOrd, bv64_ofNat_toNat hidx64, bv64_ofNat_toNat hlenM1_64,
            Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt] at _hbr
          have hi : ((idx : Int) % ((2 ^ 64 : Nat) : Int)).toNat = idx := by omega
          have hlm : (((xs.length - 1 : Nat) : Int) % ((2 ^ 64 : Nat) : Int)).toNat = xs.length - 1 := by omega
          rw [hi, hlm] at _hbr
          have hne : ((idx : Int) == ((xs.length - 1 : Nat) : Int)) = false := beq_false_of_ne (by omega)
          simp [hne] at _hbr
          exact _hbr rfl
        -- Execute `pq->q[item->index] = pq->q[pq->length - 1]; pq->q[item->index]->index = item->index; --pq->length;`
        refine wp_index_pq_q_lval (bmQ := bmQ) (idx := idx) (o0 := idx * 8) (e0 := entryPtr (xs.getD idx (0, 0)))
          hidx64 (by omega)
          (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
            (PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
             PqPtrArrayHole2 prog.tags qB xs idx (xs.length - 1) ∗
             PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
             PqEntriesHole2 prog.tags xs idx (xs.length - 1) ∗
             StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             memPred memB memO ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel)) ?_
        iterate 12 pcm_step
        refine wp_u64_sub_1 (by omega) hlen64 rfl rfl ?_
        refine wp_index_pq_q_rval (bmQ := bmQ) (idx := xs.length - 1) (eV := entryPtr (xs.getD (xs.length - 1) (0, 0)))
          hlenM1_64 (by omega) rfl
          (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
            (PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             PqPtrArrayHole2 prog.tags qB xs idx (xs.length - 1) ∗
             PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
             PqEntriesHole2 prog.tags xs idx (xs.length - 1) ∗
             StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             memPred memB memO ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel)) ?_
        pcm_steps
        refine wp_index_pq_q_rval (bmQ := bmQ) (idx := idx) (eV := entryPtr (xs.getD (xs.length - 1) (0, 0)))
          hidx64 (by omega) rfl
          (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
            (PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
             PqPtrArrayHole2 prog.tags qB xs idx (xs.length - 1) ∗
             PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
             PqEntriesHole2 prog.tags xs idx (xs.length - 1) ∗
             StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             memPred memB memO ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel)) ?_
        pcm_steps
        rw [Nat.add_zero (xs.getD (xs.length - 1) (0, 0)).snd] at _hSt
        refine wp_preDec_size_pts (by omega) hlen64 rfl
          (_hSt.conseq (show _ ⊢ PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 xs.length)) ∗
            (PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
             PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
             PqPtrArrayHole2 prog.tags qB xs idx (xs.length - 1) ∗
             PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             PqEntriesHole2 prog.tags xs idx (xs.length - 1) ∗
             StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             memPred memB memO ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
             Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel)) ?_
        intro _mDec _hSt
        pcm_steps
        -- Evaluate `pq->less(item, pq->q[item->index])`
        refine wp_index_pq_q_rval (bmQ := bmQ) (idx := idx) (eV := entryPtr (xs.getD (xs.length - 1) (0, 0)))
          hidx64 (by omega) rfl
          (_hSt.conseq (show _ ⊢ BlockInfo qB bmQ ∗ PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
            (PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
             PqPtrArrayHole2 prog.tags qB xs idx (xs.length - 1) ∗
             PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
             PqEntriesHole2 prog.tags xs idx (xs.length - 1) ∗
             StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             memPred memB memO ∗
             PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗ Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv) by pcm_cancel)) ?_
        -- Reassemble `ys = listReplaceWithLast xs idx` before calling `pq->less`
        let ys := listReplaceWithLast xs idx
        have hysLen : ys.length = xs.length - 1 := listReplaceWithLast_length xs hidxLtLast
        have hStL0 : PCMSt _
            (lessInv ∗
             (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
              StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
              memPred memB memO ∗
              PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
              PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
              PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
              PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
              PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
              Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
              PqPtrArray prog.tags qB 0 ys ∗
              Uninit qB (ys.length * 8) ((cap - ys.length) * 8) ∗
              PqEntries prog.tags 0 ys ∗
              PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)))) _F :=
          _hSt.conseq (by
            refine (show _ ⊢
              (BlockInfo qB bmQ ∗ PointsToRW prog.tags qB ((xs.length - 1) * 8) (.ptr pqEntryTy)
                (entryPtr (xs.getD (xs.length - 1) (0, 0)))) ∗
              (PointsToRW prog.tags qB (idx * 8) (.ptr pqEntryTy) (entryPtr (xs.getD (xs.length - 1) (0, 0))) ∗
               PqPtrArrayHole2 prog.tags qB xs idx (xs.length - 1)) ∗
              (PointsToRW prog.tags (xs.getD (xs.length - 1) (0, 0)).1 (xs.getD (xs.length - 1) (0, 0)).2
                sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
               PqEntriesHole2 prog.tags xs idx (xs.length - 1)) ∗
              (Uninit qB (xs.length * 8) ((cap - xs.length) * 8) ∗ lessInv ∗
               StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
               memPred memB memO ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 (xs.length - 1))) ∗
               PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               Dealloc qB (cap * 8) .heap ∗
               PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx))) by
              pcm_cancel).trans ?_
            refine (psep_mono pointsToRW_to_uninit_ptr (psep_mono (PqPtrArray_replace_last hidxLtLast)
              (psep_mono_left ((psep_pure_intro_left hlastLim (Entails.refl _)).trans
                (PqEntries_replace_last hidxLtLast))))).trans ?_
            refine (show _ ⊢
              (Uninit qB ((xs.length - 1) * 8) 8 ∗ Uninit qB ((xs.length - 1) * 8 + 8) ((cap - xs.length) * 8)) ∗
              (lessInv ∗ StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
               StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
               memPred memB memO ∗
               PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
               PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
               PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
               PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
               PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
               Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗
               PqPtrArray prog.tags qB 0 ys ∗ PqEntries prog.tags 0 ys ∗
               PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx))) by
              rw [hysLen, show (xs.length - 1) * 8 + 8 = xs.length * 8 by omega]; pcm_cancel).trans ?_
            refine (psep_mono_left (Uninit_add qB ((xs.length - 1) * 8) 8 ((cap - xs.length) * 8)).mpr).trans ?_
            rw [← hysLen, show 8 + (cap - xs.length) * 8 = (cap - ys.length) * 8 by omega]
            pcm_cancel)
        refine WP.call_args_pcm (S := pqLessSpec lessInv)
          (entryPtr (xs.getD idx (0, 0)), entryPtr (xs.getD (xs.length - 1) (0, 0)))
          hLessValid rfl ?_
          (hStL0.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, Or.inr ⟨_, _, rfl⟩, Or.inr ⟨_, _, rfl⟩⟩ (Entails.refl _))))
          trivial ?_
        · exact coerce_ptr_ptr_any (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
        intro rvL m1 os1 hStL _
        dsimp only [pqLessSpec] at hStL
        obtain ⟨⟨vL, rfl⟩, _hSt⟩ := (hStL.conseq (psep_assoc _ _ _).mp).elim_pure_left
        clear hStL
        pcm_steps
        · -- `vL ≠ 0`: `bubble_down(pq, item->index)`
          refine WP.call_args_pcm (S := pqBubbleDownSpec prog.tags lessSym lessInv)
            (pqB, pqO, qB, bmQ, ys, idx)
            hBubbleDownValid rfl ?_
            (_hSt.conseq (by
              dsimp only [pqBubbleDownSpec]
              refine (show _ ⊢
                (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
                 PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
                 PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
                 BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 ys ∗ PqEntries prog.tags 0 ys ∗ lessInv) ∗
                (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
                 StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
                 memPred memB memO ∗
                 PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
                 PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
                 Dealloc qB (cap * 8) .heap ∗ Uninit qB (ys.length * 8) ((cap - ys.length) * 8) ∗
                 PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx))) by pcm_cancel).trans ?_
              exact psep_mono_left (psep_pure_intro_left ⟨rfl, hlim, Or.inl (by omega), by omega, by omega⟩ (Entails.refl _))))
            trivial ?_
          · exact coerce_ptr_u64 (Or.inr ⟨_, _, rfl⟩)
          intro rvBD mBD osBD hStBD _
          dsimp only [pqBubbleDownSpec] at hStBD
          obtain ⟨hrvBD, hStBD1⟩ := (hStBD.conseq (psep_assoc _ _ _).mp).elim_pure_left
          clear hStBD; subst hrvBD
          obtain ⟨xs', hStBD2⟩ := elim_exists_right (hStBD1.conseq (show _ ⊢
            (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             BlockInfo qB bmQ ∗ lessInv ∗
             StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             memPred memB memO ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             Dealloc qB (cap * 8) .heap ∗ Uninit qB (ys.length * 8) ((cap - ys.length) * 8) ∗
             PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx))) ∗
            (pexists fun xs' => ⌜xs'.length = ys.length⌝ ∗ PqPtrArray prog.tags qB 0 xs' ∗ PqEntries prog.tags 0 xs') by pcm_cancel))
          obtain ⟨hlenEq, _hSt⟩ := hStBD2.elim_pure_sep_right
          clear hStBD1 hStBD2
          have hlenXs' : xs'.length = xs.length - 1 := by omega
          pcm_steps
          refine (show _ ⊢ PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
            (memPred memB memO ∗
             PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs'.length cap (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs' ∗
             Uninit qB (xs'.length * 8) ((cap - xs'.length) * 8) ∗ PqEntries prog.tags 0 xs') ∗
            lessInv by rw [hlenEq]; unfold PqFields; pcm_cancel).trans ?_
          refine psep_mono_right (psep_mono_left (pexists_intro xs' (psep_pure_intro_left hlenXs' ?_)))
          unfold PqInv PqArrayBuf pqQVal; dsimp only
          refine psep_pure_intro_left hlim ?_
          refine (show _ ⊢ memPred memB memO ∗
            PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs'.length cap (.fnPtr lessSym) ∗
            (Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs' ∗
             Uninit qB (xs'.length * 8) ((cap - xs'.length) * 8)) ∗
            PqEntries prog.tags 0 xs' by pcm_cancel).trans ?_
          exact psep_mono_right (psep_mono_right (psep_mono_left
            (psep_pure_intro_left ⟨hrw, hszQ, hkQ, halQ, by omega, hcapLim⟩ (Entails.refl _))))
        · -- `vL = 0`: `bubble_up(pq, item->index)`
          refine WP.call_args_pcm (S := pqBubbleUpSpec prog.tags lessSym lessInv)
            (pqB, pqO, qB, bmQ, ys, idx)
            hBubbleUpValid rfl ?_
            (_hSt.conseq (by
              dsimp only [pqBubbleUpSpec]
              refine (show _ ⊢
                (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
                 PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
                 BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 ys ∗ PqEntries prog.tags 0 ys ∗ lessInv) ∗
                (StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
                 StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
                 memPred memB memO ∗
                 PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
                 PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
                 PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
                 Dealloc qB (cap * 8) .heap ∗ Uninit qB (ys.length * 8) ((cap - ys.length) * 8) ∗
                 PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx))) by pcm_cancel).trans ?_
              exact psep_mono_left (psep_pure_intro_left ⟨rfl, hlim, by omega, by omega, by omega⟩ (Entails.refl _))))
            trivial ?_
          · exact coerce_ptr_u64 (Or.inr ⟨_, _, rfl⟩)
          intro rvBU mBU osBU hStBU _
          dsimp only [pqBubbleUpSpec] at hStBU
          obtain ⟨hrvBU, hStBU1⟩ := (hStBU.conseq (psep_assoc _ _ _).mp).elim_pure_left
          clear hStBU; subst hrvBU
          obtain ⟨xs', hStBU2⟩ := elim_exists_right (hStBU1.conseq (show _ ⊢
            (PointsToRW prog.tags pqB (pqO + 0) (.ptr (.ptr pqEntryTy)) (.ptr qB 0) ∗
             PointsToRW prog.tags pqB (pqO + 32) pqLessFnTy (.fnPtr lessSym) ∗
             BlockInfo qB bmQ ∗ lessInv ∗
             StackSlot prog.tags bPq (.ptr pqTy) (.ptr pqB (Int64.ofInt (pqO : Int))) ∗
             StackSlot prog.tags bItem (.ptr pqEntryTy) (entryPtr (xs.getD idx (0, 0))) ∗
             memPred memB memO ∗
             PointsToRW prog.tags pqB (pqO + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
             PointsToRW prog.tags pqB (pqO + 16) sizeTy (.int .u64 (BitVec.ofNat 64 ys.length)) ∗
             PointsToRW prog.tags pqB (pqO + 24) sizeTy (.int .u64 (BitVec.ofNat 64 cap)) ∗
             Dealloc qB (cap * 8) .heap ∗ Uninit qB (ys.length * 8) ((cap - ys.length) * 8) ∗
             PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx))) ∗
            (pexists fun xs' => ⌜xs'.length = ys.length⌝ ∗ PqPtrArray prog.tags qB 0 xs' ∗ PqEntries prog.tags 0 xs') by pcm_cancel))
          obtain ⟨hlenEq, _hSt⟩ := hStBU2.elim_pure_sep_right
          clear hStBU1 hStBU2
          have hlenXs' : xs'.length = xs.length - 1 := by omega
          pcm_steps
          refine (show _ ⊢ PointsToRW prog.tags (xs.getD idx (0, 0)).1 (xs.getD idx (0, 0)).2 sizeTy (.int .u64 (BitVec.ofNat 64 idx)) ∗
            (memPred memB memO ∗
             PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs'.length cap (.fnPtr lessSym) ∗
             Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs' ∗
             Uninit qB (xs'.length * 8) ((cap - xs'.length) * 8) ∗ PqEntries prog.tags 0 xs') ∗
            lessInv by rw [hlenEq]; unfold PqFields; pcm_cancel).trans ?_
          refine psep_mono_right (psep_mono_left (pexists_intro xs' (psep_pure_intro_left hlenXs' ?_)))
          unfold PqInv PqArrayBuf pqQVal; dsimp only
          refine psep_pure_intro_left hlim ?_
          refine (show _ ⊢ memPred memB memO ∗
            PqFields prog.tags pqB pqO (.ptr qB 0) (.ptr memB (Int64.ofInt (memO : Int))) xs'.length cap (.fnPtr lessSym) ∗
            (Dealloc qB (cap * 8) .heap ∗ BlockInfo qB bmQ ∗ PqPtrArray prog.tags qB 0 xs' ∗
             Uninit qB (xs'.length * 8) ((cap - xs'.length) * 8)) ∗
            PqEntries prog.tags 0 xs' by pcm_cancel).trans ?_
          exact psep_mono_right (psep_mono_right (psep_mono_left
            (psep_pure_intro_left ⟨hrw, hszQ, hkQ, halQ, by omega, hcapLim⟩ (Entails.refl _))))
  · -- Assert false branch (impossible: `entryPtr e == entryPtr e` is `1#32`)
    exfalso
    have hbe : (BinOp.eq == BinOp.eq) = true := rfl
    simp only [hbe, beq_self_eq_true, Bool.and_self, ↓reduceIte] at _hbr
    exact (by decide : (1#32 : BitVec 32) ≠ 0#32) _hbr


theorem pq_remove_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : PqLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (lessSym : String) (lessInv : PProp)
    (hPopValid : PCMFnValid prog cfg ext n "nghttp3_pq_pop" (pqPopSpec prog.tags memPred lessSym lessInv))
    (hLessValid : PCMFnValid prog cfg ext n lessSym (pqLessSpec lessInv))
    (hBubbleDownValid : PCMFnValid prog cfg ext n "bubble_down" (pqBubbleDownSpec prog.tags lessSym lessInv))
    (hBubbleUpValid : PCMFnValid prog cfg ext n "bubble_up" (pqBubbleUpSpec prog.tags lessSym lessInv))
    (hprotoPop : prog.fnProtos "nghttp3_pq_pop" = some (.void, [.ptr pqTy], false))
    (hlookPop : (prog.fnStatics "nghttp3_pq_remove" ++ prog.globalEnv).lookup "nghttp3_pq_pop" = none)
    (henumPop : enumConst? prog.tags "nghttp3_pq_pop" = none)
    (hprotoBD : prog.fnProtos "bubble_down" = some (.void, [.ptr pqTy, sizeTy], false))
    (hlookBD : (prog.fnStatics "nghttp3_pq_remove" ++ prog.globalEnv).lookup "bubble_down" = none)
    (henumBD : enumConst? prog.tags "bubble_down" = none)
    (hprotoBU : prog.fnProtos "bubble_up" = some (.void, [.ptr pqTy, sizeTy], false))
    (hlookBU : (prog.fnStatics "nghttp3_pq_remove" ++ prog.globalEnv).lookup "bubble_up" = none)
    (henumBU : enumConst? prog.tags "bubble_up" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_pq_remove"
      pqTU_fn_nghttp3_pq_remove (pqRemoveSpec prog.tags memPred lessSym lessInv) := by
  pcm_enter
  rcases _g with ⟨pqB, pqO, memB, memO, qB, bmQ, cap, xs, idx⟩
  dsimp only [pqRemoveSpec] at _hSt hk
  obtain ⟨⟨hargs, hidx⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1 ha2; injection ha2 with ha2
  subst ha1 ha2
  refine pq_remove_exec L memPred lessSym lessInv hPopValid hLessValid hBubbleDownValid hBubbleUpValid
    hprotoPop hlookPop henumPop hprotoBD hlookBD henumBD hprotoBU hlookBU henumBU hidx ?_ hk
  exact _hSt.conseq (by pcm_cancel)

end Nghttp3.Proof.PqOps
