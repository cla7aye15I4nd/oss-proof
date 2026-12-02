import Nghttp3.Proof.Ringbuf
import Nghttp3.Code.lib.«nghttp3_mem.c»

/-!
# `SepLogic.PCM` Proof of `nghttp3_ringbuf_{free,init,reserve}` + `nghttp3_mem` Allocator Bridge

Completes all remaining functions of `lib/nghttp3_ringbuf.c`:
1. `nghttp3_ringbuf_free`: null-safe deallocation via `nghttp3_mem_free`.
2. `nghttp3_ringbuf_init`: power-of-2 assertion, allocation, OOM `-901` rollback, full 6-field
   initialization from `RingbufFieldsAny` into `RingbufInv`.
3. `nghttp3_ringbuf_reserve`: power-of-2 growth with OOM `-901` preservation, initial allocation
   from `buf == NULL`, 1-piece contiguous `memcpy` (incl. 0-length via `ngMemcpyZeroSpec`),
   2-piece wrap-around `memcpy`, old buffer deallocation, AND exact preservation of the
   logical circular-buffer byte sequence `ringbufLogical`!
4. Concrete `lib/nghttp3_mem.c` allocator bridge (`default_malloc`, `default_free`,
   `nghttp3_mem_malloc`, `nghttp3_mem_free`) instantiating `ngMemMallocSpec` / `ngMemFreeSpec`
   on `defaultMemPCM` down to libc `malloc` / `free`.
-/

namespace Nghttp3.Proof.Ringbuf

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Ringbuf Nghttp3.Mem Nghttp3.Proof Nghttp3.Proof.PCM

/-! ## 1. Pointer Arithmetic, Buffer Slicing, and `ringbufLogical` Lemmas -/

/-- Step `p + off` on `uint8_t *` pointer `.ptr bufB 0` with `u64` offset `byteOff ≤ blk.size`. -/
private theorem wp_ptr_add_u8_zero {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bufB : BlockId} {blk : Block} {t1 t2 : CTy} {bv : BitVec 64} {byteOff : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .ptr u8rTy)
    (hb : m.blocks bufB = some blk)
    (hval : bv.toNat = byteOff)
    (hle : byteOff ≤ blk.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr bufB (Int64.ofInt (byteOff : Int))) (.ptr u8rTy)) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 bv) t2) (.binRhsF .add (.ptr bufB 0) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hp1 : t1.isPtr = true := by unfold CTy.isPtr; rw [ht1]
  have hva : valAsInt? (.int .u64 bv) = some (IntKind.u64, (byteOff : Int)) := by
    change some (IntKind.u64, (bv.toNat : Int)) = some (IntKind.u64, (byteOff : Int))
    rw [hval]
  have hpa := evalPtrAdd_u8_zero (cfg := cfg) (tags := prog.tags) hb hle
  have hbin : applyBinary cfg prog.tags m .add (.ptr bufB 0) t1 (.int .u64 bv) t2 =
      some (.ptr bufB (Int64.ofInt (byteOff : Int)), .ptr u8rTy) := by
    unfold applyBinary
    simp only [hp1, Bool.true_or, ↓reduceIte, ht1, hva, hpa, Option.map]
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

/-- Compact stepping macro for `free`/`init`/`reserve` (intercepts `u64` `+`, `-`, `*`, `± 1`). -/
local macro "rba_step" : tactic => `(tactic| first
  | refine wp_u64_i32_1 rfl rfl (Or.inl ⟨rfl, rfl⟩) ?_
  | refine wp_u64_i32_1 rfl rfl (Or.inr ⟨rfl, rfl⟩) ?_
  | refine wp_u64_binop rfl rfl (Or.inl ⟨rfl, rfl⟩) ?_
  | refine wp_u64_binop rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
  | refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
  | pcm_step)

local macro "rba_steps" : tactic => `(tactic| repeat rba_step)

/-- Pure `ringbufLogical` preservation when copying 1 contiguous slice `bs[a .. a+c)` into prefix `0..c` of `newBuf`. -/
private theorem ringbufLogical_contiguous
    {oldBuf tail : List MemByte} {nmemb newNmemb elemSize first len : Nat}
    (h1 : first + len ≤ nmemb) (h2 : len ≤ newNmemb)
    (hlenOld : oldBuf.length = nmemb * elemSize)
    (hlenTail : tail.length = newNmemb * elemSize - len * elemSize) :
    let copied := (oldBuf.drop (first * elemSize)).take (len * elemSize)
    let newBuf := copied ++ tail
    newBuf.length = newNmemb * elemSize ∧
    ringbufLogical newBuf newNmemb elemSize 0 len = ringbufLogical oldBuf nmemb elemSize first len := by
  have hmulLe1 : first * elemSize + len * elemSize ≤ nmemb * elemSize := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right elemSize h1
  have hmulLe2 : len * elemSize ≤ newNmemb * elemSize := Nat.mul_le_mul_right elemSize h2
  have hcopLen : ((oldBuf.drop (first * elemSize)).take (len * elemSize)).length = len * elemSize := by
    rw [List.length_take, List.length_drop, hlenOld]; omega
  refine ⟨by rw [List.length_append, hcopLen, hlenTail]; omega, ?_⟩
  unfold ringbufLogical
  have h0le : 0 + len ≤ newNmemb := by omega
  simp only [h1, h0le, ↓reduceIte, Nat.zero_mul, List.drop_zero]
  rw [List.take_append, hcopLen, Nat.sub_self, List.take_zero, List.append_nil,
      List.take_of_length_le (by rw [hcopLen]; exact Nat.le_refl _)]

/-- Pure `ringbufLogical` preservation when copying 2 wrap-around slices (`p1 = bs.drop (first*s)` and
`p2 = bs.take ((len - (nmemb - first))*s)`) into prefix `0..len*s` of `newBuf`. -/
private theorem ringbufLogical_wraparound
    {oldBuf tail : List MemByte} {nmemb newNmemb elemSize first len : Nat}
    (hgt : ¬ first + len ≤ nmemb) (hfirstLt : first < nmemb) (hlenLe : len ≤ nmemb) (h2 : len ≤ newNmemb)
    (hlenOld : oldBuf.length = nmemb * elemSize)
    (hlenTail : tail.length = newNmemb * elemSize - len * elemSize) :
    let n1 := (nmemb - first) * elemSize
    let n2 := (len - (nmemb - first)) * elemSize
    let p1 := oldBuf.drop (first * elemSize)
    let p2 := oldBuf.take n2
    let newBuf := p1 ++ p2 ++ tail
    p1.length = n1 ∧ p2.length = n2 ∧ n1 + n2 = len * elemSize ∧
    newBuf.length = newNmemb * elemSize ∧
    ringbufLogical newBuf newNmemb elemSize 0 len = ringbufLogical oldBuf nmemb elemSize first len := by
  have hmulLe2 : len * elemSize ≤ newNmemb * elemSize := Nat.mul_le_mul_right elemSize h2
  have hsum : (nmemb - first) * elemSize + (len - (nmemb - first)) * elemSize = len * elemSize := by
    rw [← Nat.add_mul]; congr 1; omega
  have hp1Len : (oldBuf.drop (first * elemSize)).length = (nmemb - first) * elemSize := by
    rw [List.length_drop, hlenOld, Nat.sub_mul]
  have hn2Le : (len - (nmemb - first)) * elemSize ≤ nmemb * elemSize :=
    Nat.mul_le_mul_right elemSize (by omega)
  have hp2Len : (oldBuf.take ((len - (nmemb - first)) * elemSize)).length = (len - (nmemb - first)) * elemSize := by
    rw [List.length_take, hlenOld]; omega
  have hnewLen : ((oldBuf.drop (first * elemSize) ++ oldBuf.take ((len - (nmemb - first)) * elemSize)) ++ tail).length =
      newNmemb * elemSize := by
    rw [List.length_append, List.length_append, hp1Len, hp2Len, hlenTail]; omega
  refine ⟨hp1Len, hp2Len, hsum, hnewLen, ?_⟩
  unfold ringbufLogical
  have h0le : 0 + len ≤ newNmemb := by omega
  simp only [hgt, h0le, ↓reduceIte, Nat.zero_mul, List.drop_zero]
  have h12Len : (oldBuf.drop (first * elemSize) ++ oldBuf.take ((len - (nmemb - first)) * elemSize)).length =
      len * elemSize := by
    rw [List.length_append, hp1Len, hp2Len]; exact hsum
  rw [List.take_append, h12Len, Nat.sub_self, List.take_zero, List.append_nil,
      List.take_of_length_le (by rw [h12Len]; exact Nat.le_refl _)]

private theorem bi_trans {P Q R : PProp} (h1 : P ⊣⊢ Q) (h2 : Q ⊣⊢ R) : P ⊣⊢ R :=
  fun h => (h1 h).trans (h2 h)

private theorem bi_mp {P Q : PProp} (h : P ⊣⊢ Q) : P ⊢ Q := fun _ hx => (h _).mp hx
private theorem bi_mpr {P Q : PProp} (h : P ⊣⊢ Q) : Q ⊢ P := fun _ hx => (h _).mpr hx

private theorem bi_sep_left {P Q R : PProp} (h : P ⊣⊢ Q) : P ∗ R ⊣⊢ Q ∗ R :=
  fun x => ⟨psep_mono_left (bi_mp h) x, psep_mono_left (bi_mpr h) x⟩

private theorem bi_sep_right {P Q R : PProp} (h : Q ⊣⊢ R) : P ∗ Q ⊣⊢ P ∗ R :=
  fun x => ⟨psep_mono_right (bi_mp h) x, psep_mono_right (bi_mpr h) x⟩

private theorem elim_pure_right {m : Mem} {R : PProp} {P : Prop} {F : Heaplet}
    (hs : PCMSt m (R ∗ ⌜P⌝) F) : P ∧ PCMSt m R F :=
  (hs.conseq (psep_comm _ _).mp).elim_pure_left

private theorem pull_sep_mid {A B C : PProp} : (A ∗ B) ∗ C ⊢ (A ∗ C) ∗ B := by pcm_cancel

private theorem pull_uninit_right {A B C D : PProp} : A ∗ (B ∗ C ∗ D) ⊢ (A ∗ B ∗ C) ∗ D := by pcm_cancel

private theorem elim_or_right {m : Mem} {R P Q : PProp} {F : Heaplet}
    (hs : PCMSt m (R ∗ por P Q) F) : PCMSt m (R ∗ P) F ∨ PCMSt m (R ∗ Q) F := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, hR, hPQ⟩, hcF, hv⟩ := hs
  rcases hPQ with hP | hQ
  · exact Or.inl ⟨_, ⟨h1, h2, hc, rfl, hR, hP⟩, hcF, hv⟩
  · exact Or.inr ⟨_, ⟨h1, h2, hc, rfl, hR, hQ⟩, hcF, hv⟩

private theorem elim_exists_right {α : Type} {m : Mem} {R : PProp} {P : α → PProp} {F : Heaplet}
    (hs : PCMSt m (R ∗ pexists P) F) : ∃ x, PCMSt m (R ∗ P x) F := by
  obtain ⟨h, ⟨h1, h2, hc, rfl, hR, x, hPx⟩, hcF, hv⟩ := hs
  exact ⟨x, _, ⟨h1, h2, hc, rfl, hR, hPx⟩, hcF, hv⟩

private theorem pcm_conseq_sub {m : Mem} {P A B R : PProp} {F : Heaplet}
    (h : PCMSt m P F) (hAB : A ⊢ B) (hSplit : P ⊢ A ∗ R) :
    PCMSt m (B ∗ R) F :=
  h.conseq (hSplit.trans (psep_mono_left hAB))

private theorem pcm_pull_uninit {m : Mem} {P R : PProp} {F : Heaplet}
    (b o len : Nat) (h : PCMSt m P F) (hSplit : P ⊢ Uninit b o len ∗ R) :
    ∃ bs : List MemByte, bs.length = len ∧ PCMSt m (R ∗ PointsToRaw b o Frac.full bs) F := by
  obtain ⟨bs, h1⟩ := elim_exists_right (h.conseq (hSplit.trans (psep_comm _ _).mp))
  obtain ⟨hlen, h2⟩ := h1.elim_pure_sep_right
  exact ⟨bs, hlen, h2⟩

private theorem pcm_drop_atom {m : Mem} {P R : PProp} {F : Heaplet}
    (A : PProp) (h : PCMSt m P F) (hSplit : P ⊢ A ∗ R) :
    PCMSt m R F :=
  (h.conseq hSplit).drop_left

private theorem psep_assoc6 {A B C D E F R : PProp} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F) ∗ R ⊢ A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ R := by pcm_cancel

/-- Split `PointsToRaw b 0 Frac.full bs` at `[0..a)`, `[a..a+c)`, `[a+c..bs.length)`. -/
private theorem pointsToRaw_split3 (b a c : Nat) (bs : List MemByte) (hle : a + c ≤ bs.length) :
    PointsToRaw b 0 Frac.full bs ⊣⊢
    PointsToRaw b 0 Frac.full (bs.take a) ∗
    PointsToRaw b a Frac.full ((bs.drop a).take c) ∗
    PointsToRaw b (a + c) Frac.full (bs.drop (a + c)) := by
  have h1 : bs = bs.take a ++ bs.drop a := (List.take_append_drop a bs).symm
  have h2 : bs.drop a = (bs.drop a).take c ++ (bs.drop a).drop c := (List.take_append_drop c _).symm
  have hdrop : (bs.drop a).drop c = bs.drop (a + c) := by rw [List.drop_drop, Nat.add_comm]
  have haLen : (bs.take a).length = a := by rw [List.length_take]; omega
  have hcLen : ((bs.drop a).take c).length = c := by rw [List.length_take, List.length_drop]; omega
  have s1 : PointsToRaw b 0 Frac.full bs ⊣⊢
      PointsToRaw b 0 Frac.full (bs.take a) ∗ PointsToRaw b a Frac.full (bs.drop a) := by
    have h := PointsToRaw_append b 0 Frac.full (bs.take a) (bs.drop a)
    rw [← h1, Nat.zero_add, haLen] at h; exact h
  have s2 : PointsToRaw b a Frac.full (bs.drop a) ⊣⊢
      PointsToRaw b a Frac.full ((bs.drop a).take c) ∗ PointsToRaw b (a + c) Frac.full (bs.drop (a + c)) := by
    have h := PointsToRaw_append b a Frac.full ((bs.drop a).take c) ((bs.drop a).drop c)
    rw [← h2, hcLen, hdrop] at h; exact h
  exact bi_trans s1 (bi_sep_right s2)

/-- Split `PointsToRaw b 0 Frac.full bs` at `[0..n2)`, `[n2..a)`, `[a..bs.length)` when `n2 ≤ a ≤ bs.length`. -/
private theorem pointsToRaw_split_wrap (b n2 a : Nat) (bs : List MemByte) (h1 : n2 ≤ a) (h2 : a ≤ bs.length) :
    PointsToRaw b 0 Frac.full bs ⊣⊢
    PointsToRaw b 0 Frac.full (bs.take n2) ∗
    PointsToRaw b n2 Frac.full ((bs.drop n2).take (a - n2)) ∗
    PointsToRaw b a Frac.full (bs.drop a) := by
  have heq : n2 + (a - n2) = a := by omega
  have h := pointsToRaw_split3 b n2 (a - n2) bs (by omega)
  rwa [heq] at h

/-- Split `Uninit b 0 total` into `Uninit b 0 k ∗ Uninit b k (total - k)` for `k ≤ total`. -/
private theorem uninit_split2 (b k total : Nat) (hle : k ≤ total) :
    Uninit b 0 total ⊣⊢ Uninit b 0 k ∗ Uninit b k (total - k) := by
  have hsum : k + (total - k) = total := by omega
  have h := Uninit_add b 0 k (total - k)
  rw [hsum, Nat.zero_add] at h; exact h

/-- Split `Uninit b 0 total` into 3 segments `[0..n1)`, `[n1..n1+n2)`, `[n1+n2..total)`. -/
private theorem uninit_split3 (b n1 n2 total : Nat) (hle : n1 + n2 ≤ total) :
    Uninit b 0 total ⊣⊢ Uninit b 0 n1 ∗ Uninit b n1 n2 ∗ Uninit b (n1 + n2) (total - (n1 + n2)) := by
  have h1 := uninit_split2 b (n1 + n2) total hle
  have h2 := Uninit_add b 0 n1 n2
  rw [Nat.zero_add] at h2
  exact bi_trans h1 (bi_trans (bi_sep_left h2) (fun x => ⟨(psep_assoc _ _ _).mp x, (psep_assoc _ _ _).mpr x⟩))

/-- Helper to coerce `[ptr, u64]` call args for `ngMemMallocSpec` / `nghttp3_mem_malloc`. -/
private theorem coerce_ptr_u64 {m : Mem} {p : Val} {pt t2 : CTy} {sz : BitVec 64}
    (hvalP : p = .null ∨ ∃ b o, p = .ptr b o) :
    coerceCallArgs m [.ptr (.const_ ngMemTy), sizeTy] false [(p, pt), (.int .u64 sz, t2)] =
      some [p, .int .u64 sz] := by
  have hcp : castVal m (.ptr (.const_ ngMemTy)) p = some p := by
    rcases hvalP with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hcu : castVal m sizeTy (.int .u64 sz) = some (.int .u64 sz) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (sz.toNat : Int))) = some (Val.int .u64 sz)
    apply Option.some_inj.mpr; apply val_u64_congr
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := sz.isLt; omega
  change (do let v1 ← castVal m (.ptr (.const_ ngMemTy)) p
             let v2 ← castVal m sizeTy (.int .u64 sz)
             pure [v1, v2]) = some [p, .int .u64 sz]
  rw [hcp, hcu]; rfl

/-- Helper to coerce `[ptr, ptr]` call args for `ngMemFreeSpec` / `nghttp3_mem_free`. -/
private theorem coerce_ptr_ptr {m : Mem} {p1 p2 : Val} {pt1 pt2 : CTy}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o)
    (h2 : p2 = .null ∨ ∃ b o, p2 = .ptr b o) :
    coerceCallArgs m [.ptr (.const_ ngMemTy), .ptr .void] false [(p1, pt1), (p2, pt2)] =
      some [p1, p2] := by
  have hc1 : castVal m (.ptr (.const_ ngMemTy)) p1 = some p1 := by
    rcases h1 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc2 : castVal m (.ptr .void) p2 = some p2 := by
    rcases h2 with rfl | ⟨b, o, rfl⟩ <;> rfl
  change (do let v1 ← castVal m (.ptr (.const_ ngMemTy)) p1
             let v2 ← castVal m (.ptr .void) p2
             pure [v1, v2]) = some [p1, p2]
  rw [hc1, hc2]; rfl

/-- Helper to coerce `[ptr, ptr, u64]` call args for `memcpy`. -/
private theorem coerce_memcpy {m : Mem} {p1 p2 : Val} {pt1 pt2 t3 : CTy} {sz : BitVec 64}
    (h1 : p1 = .null ∨ ∃ b o, p1 = .ptr b o)
    (h2 : p2 = .null ∨ ∃ b o, p2 = .ptr b o) :
    coerceCallArgs m [.ptr .void, .ptr (.const_ .void), sizeTy] false
        [(p1, pt1), (p2, pt2), (.int .u64 sz, t3)] =
      some [p1, p2, .int .u64 sz] := by
  have hc1 : castVal m (.ptr .void) p1 = some p1 := by
    rcases h1 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc2 : castVal m (.ptr (.const_ .void)) p2 = some p2 := by
    rcases h2 with rfl | ⟨b, o, rfl⟩ <;> rfl
  have hc3 : castVal m sizeTy (.int .u64 sz) = some (.int .u64 sz) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (sz.toNat : Int))) = some (Val.int .u64 sz)
    apply Option.some_inj.mpr; apply val_u64_congr
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := sz.isLt; omega
  change (do let v1 ← castVal m (.ptr .void) p1
             let v2 ← castVal m (.ptr (.const_ .void)) p2
             let v3 ← castVal m sizeTy (.int .u64 sz)
             pure [v1, v2, v3]) = some [p1, p2, .int .u64 sz]
  rw [hc1, hc2, hc3]; rfl

/-- Helper to coerce `[u64]` call args for `ispow2` / `malloc`. -/
private theorem coerce_u64 {m : Mem} {sz : BitVec 64} {t1 : CTy} :
    coerceCallArgs m [sizeTy] false [(.int .u64 sz, t1)] = some [.int .u64 sz] := by
  have hc : castVal m sizeTy (.int .u64 sz) = some (.int .u64 sz) := by
    change some (Val.int .u64 (BitVec.ofInt 64 (sz.toNat : Int))) = some (Val.int .u64 sz)
    apply Option.some_inj.mpr; apply val_u64_congr
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := sz.isLt; omega
  change (do let v1 ← castVal m sizeTy (.int .u64 sz); pure [v1]) = some [.int .u64 sz]
  rw [hc]; rfl

/-! ## 2. `nghttp3_ringbuf_free` -/

def ringbufFreeSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy]
  retTy := .void
  ghost := Val × BlockId × Nat × BlockMeta × BlockId × Nat × Option (BlockId × BlockMeta) ×
    Nat × Nat × Nat × Nat × List MemByte
  pre := fun g args =>
    let (rbV, rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, bufBytes) := g
    ⌜args = [rbV]⌝ ∗
    (por ⌜rbV = .null⌝
      (⌜rbV = .ptr rbB (Int64.ofInt (rbO : Int))⌝ ∗
       RingbufInv tags memPred rbB rbO bmR memB memO bufB? nmemb elemSize first len bufBytes))
  post := fun g _ rv =>
    let (rbV, rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, _) := g
    ⌜rv = .void⌝ ∗
    (por ⌜rbV = .null⌝
      (⌜rbV = .ptr rbB (Int64.ofInt (rbO : Int))⌝ ∗
       BlockInfo rbB bmR ∗ memPred memB memO ∗
       RingbufFields tags rbB rbO (rbBufVal bufB?) memB memO nmemb elemSize first len))

theorem ringbuf_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (hFreeValid : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hprotoFree : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hlookFree : (prog.fnStatics "nghttp3_ringbuf_free" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (henumFree : enumConst? prog.tags "nghttp3_mem_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_free"
      ringbufTU_fn_nghttp3_ringbuf_free (ringbufFreeSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbV, rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, bufBytes⟩
  dsimp only [ringbufFreeSpec] at _hSt hk
  have ⟨hargs, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  rcases elim_or_right _hSt with hNull | hNonNull
  · -- `rb == NULL`
    obtain ⟨hEqN, hSt0⟩ := elim_pure_right hNull
    clear _hSt hNull; subst hEqN
    have _hSt := hSt0
    pcm_steps
    contradiction
  · -- `rb != NULL`
    obtain ⟨hEqP, hSt0⟩ := hNonNull.elim_pure_sep_right
    clear _hSt hNonNull; subst hEqP
    have _hSt := hSt0
    unfold RingbufInv RingbufFields RingbufBuf rbBufVal at _hSt
    have ⟨hwf, _hSt⟩ := _hSt.elim_pure_sep_right
    rcases hwf with ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hbufWF⟩
    have hflB := L.bufTy; have hflM := L.memTy
    -- Step `if (rb == NULL)` (false) and evaluate args to `nghttp3_mem_free(rb->mem, rb->buf)`
    cases bufB? with
    | none =>
      dsimp only at _hSt hk
      pcm_steps
      · contradiction
      refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (memB, memO, .null, 0, 0)
        hFreeValid rfl ?_
        (_hSt.conseq (by
          dsimp only [ngMemFreeSpec]
          refine (show _ ⊢ memPred memB memO ∗
              (StackSlot prog.tags _b (.ptr rbTy) (.ptr rbB (Int64.ofInt (rbO : Int))) ∗
               BlockInfo rbB bmR ∗
               RingbufFields prog.tags rbB rbO .null memB memO nmemb elemSize first len) by
            unfold RingbufFields; pcm_cancel).trans ?_
          refine psep_mono_left ?_
          refine psep_pure_intro_left rfl ?_
          refine (psep_emp_right _).mpr.trans (psep_mono_right ?_)
          exact (ppure_intro (rfl : Val.null = .null)).trans por_inl))
        trivial ?_
      · exact coerce_ptr_ptr (Or.inr ⟨_, _, rfl⟩) (Or.inl rfl)
      intro rvF m1 os1 hSt1Raw _
      dsimp only [ngMemFreeSpec] at hSt1Raw
      obtain ⟨hrvF, _hSt⟩ := (hSt1Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
      clear hSt1Raw; subst hrvF
      pcm_steps
      refine Entails.trans ?_ por_inr
      refine psep_pure_intro_left trivial ?_
      unfold RingbufFields; pcm_cancel
    | some pBuf =>
      rcases pBuf with ⟨bufB, bmBuf⟩
      dsimp only at _hSt hk
      pcm_steps
      · contradiction
      refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (memB, memO, .ptr bufB 0, bufB, nmemb * elemSize)
        hFreeValid rfl ?_
        (_hSt.conseq (by
          dsimp only [ngMemFreeSpec]
          refine (show _ ⊢ (memPred memB memO ∗ (Dealloc bufB (nmemb * elemSize) .heap ∗ PointsToRaw bufB 0 Frac.full bufBytes)) ∗
              (StackSlot prog.tags _b (.ptr rbTy) (.ptr rbB (Int64.ofInt (rbO : Int))) ∗
               BlockInfo rbB bmR ∗
               RingbufFields prog.tags rbB rbO (.ptr bufB 0) memB memO nmemb elemSize first len ∗
               BlockInfo bufB bmBuf) by
            unfold RingbufFields; pcm_cancel).trans ?_
          refine psep_mono_left ?_
          refine psep_pure_intro_left rfl ?_
          refine psep_mono_right ?_
          refine Entails.trans ?_ por_inr
          refine psep_pure_intro_left rfl ?_
          have hU : PointsToRaw bufB 0 Frac.full bufBytes ⊢ Uninit bufB 0 (nmemb * elemSize) := by
            rw [← hblen]; exact PointsToRaw_to_Uninit bufB 0 bufBytes
          exact psep_mono_right hU))
        trivial ?_
      · exact coerce_ptr_ptr (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩)
      intro rvF m1 os1 hSt1Raw _
      dsimp only [ngMemFreeSpec] at hSt1Raw
      obtain ⟨hrvF, _hSt⟩ := (hSt1Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
      clear hSt1Raw; subst hrvF
      -- Drop `BlockInfo bufB bmBuf` (no longer needed after free)
      have _hSt : PCMSt m1
          (StackSlot prog.tags _b (.ptr rbTy) (.ptr rbB (Int64.ofInt (rbO : Int))) ∗
           BlockInfo rbB bmR ∗ memPred memB memO ∗
           RingbufFields prog.tags rbB rbO (.ptr bufB 0) memB memO nmemb elemSize first len) _F :=
        (_hSt.conseq (by
          show memPred memB memO ∗ (StackSlot prog.tags _b (.ptr rbTy) (.ptr rbB (Int64.ofInt (rbO : Int))) ∗
              BlockInfo rbB bmR ∗ RingbufFields prog.tags rbB rbO (.ptr bufB 0) memB memO nmemb elemSize first len ∗
              BlockInfo bufB bmBuf) ⊢
            (StackSlot prog.tags _b (.ptr rbTy) (.ptr rbB (Int64.ofInt (rbO : Int))) ∗
             BlockInfo rbB bmR ∗ memPred memB memO ∗
             RingbufFields prog.tags rbB rbO (.ptr bufB 0) memB memO nmemb elemSize first len) ∗
            BlockInfo bufB bmBuf
          pcm_cancel)).drop_right
      pcm_steps
      refine Entails.trans ?_ por_inr
      refine psep_pure_intro_left trivial ?_
      pcm_cancel

/-! ## 3. `nghttp3_ringbuf_init` -/

def ringbufInitSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy, sizeTy, sizeTy, .ptr (.const_ ngMemTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × Nat × Nat
  pre := fun g args =>
    let (rbB, rbO, bmR, memB, memO, nmemb, elemSize) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int)), .int .u64 (BitVec.ofNat 64 nmemb),
             .int .u64 (BitVec.ofNat 64 elemSize), .ptr memB (Int64.ofInt (memO : Int))] ∧
      bmR.perm = .rw ∧ (bmR.baseAddr.toNat + rbO) % 8 = 0 ∧
      rbO + 48 ≤ bmR.size ∧ rbO + 48 < ptrDiffLimit ∧
      (nmemb = 0 ∨ IsPow2 nmemb) ∧
      nmemb * elemSize < ptrDiffLimit ∧ elemSize < ptrDiffLimit ∧ nmemb < ptrDiffLimit⌝ ∗
    BlockInfo rbB bmR ∗ memPred memB memO ∗ RingbufFieldsAny tags rbB rbO
  post := fun g _ rv =>
    let (rbB, rbO, bmR, memB, memO, nmemb, elemSize) := g
    por (⌜rv = .int .i32 (BitVec.ofInt 32 (-901))⌝ ∗
         BlockInfo rbB bmR ∗ memPred memB memO ∗ RingbufFieldsAny tags rbB rbO)
        (pexists fun bufB? => pexists fun bufBytes =>
         ⌜rv = .int .i32 0#32⌝ ∗
         RingbufInv tags memPred rbB rbO bmR memB memO bufB? nmemb elemSize 0 0 bufBytes)

set_option maxHeartbeats 400000 in
theorem ringbuf_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (hPowValid : PCMFnValid prog cfg ext n "ispow2" ispow2Spec)
    (hprotoPow : prog.fnProtos "ispow2" = some (.int .i32, [sizeTy], false))
    (hlookPow : (prog.fnStatics "nghttp3_ringbuf_init" ++ prog.globalEnv).lookup "ispow2" = none)
    (henumPow : enumConst? prog.tags "ispow2" = none)
    (hMalValid : PCMFnValid prog cfg ext n "nghttp3_mem_malloc" (ngMemMallocSpec memPred))
    (hprotoMal : prog.fnProtos "nghttp3_mem_malloc" = some (.ptr .void, [.ptr (.const_ ngMemTy), sizeTy], false))
    (hlookMal : (prog.fnStatics "nghttp3_ringbuf_init" ++ prog.globalEnv).lookup "nghttp3_mem_malloc" = none)
    (henumMal : enumConst? prog.tags "nghttp3_mem_malloc" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_init"
      ringbufTU_fn_nghttp3_ringbuf_init (ringbufInitSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, bmR, memB, memO, nmemb, elemSize⟩
  dsimp only [ringbufInitSpec] at _hSt hk
  have ⟨⟨hargs, hrw, hal, hsz, hlim, hpow0, hmulLim, hesLim, hnmLim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha234; injection ha234 with ha2 ha34; injection ha34 with ha3 ha45; injection ha45 with ha4
  injection ha2 with _ ha2'; injection ha3 with _ ha3'
  subst ha1 ha4; rw [ha2', ha3'] at _hSt
  unfold RingbufFieldsAny at _hSt
  have h64n : nmemb < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64s : elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64ns : nmemb * elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hflB := L.bufTy; have hflM := L.memTy; have hflN := L.nmembTy
  have hflS := L.sizeTy_fl; have hflF := L.firstTy; have hflL := L.lenTy
  -- Step `if (nmemb)`
  rba_steps
  · -- Branch `nmemb != 0`: `IsPow2 nmemb` holds!
    have hnz : nmemb ≠ 0 := fun h0 => by subst h0; exact _hbr rfl
    have hpow : IsPow2 nmemb := hpow0.resolve_left hnz
    have hpowBV : BitVec.ofNat 64 nmemb ≠ 0#64 ∧
        (BitVec.ofNat 64 nmemb &&& (BitVec.ofNat 64 nmemb - 1#64)) = 0#64 := by
      rw [ispow2_bv_iff, bv64_ofNat_toNat h64n]; exact hpow
    -- Call `ispow2(nmemb)`
    refine WP.call_args_pcm (S := ispow2Spec) (BitVec.ofNat 64 nmemb, ())
      hPowValid rfl coerce_u64 (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _))) trivial ?_
    intro rvPow m1 os1 hSt1Raw _
    dsimp only [ispow2Spec] at hSt1Raw
    obtain ⟨hrvPow, _hSt⟩ := hSt1Raw.elim_pure_left
    clear hSt1Raw; subst hrvPow
    have hrvPow1 : Val.int .i32 (if BitVec.ofNat 64 nmemb ≠ 0#64 ∧
        (BitVec.ofNat 64 nmemb &&& (BitVec.ofNat 64 nmemb - 1#64)) = 0#64 then 1#32 else 0#32) =
        Val.int .i32 1#32 := congrArg (Val.int .i32) (ite_eq_left_of_eq_true _ _ (eq_true hpowBV))
    rw [hrvPow1]
    -- Step `if (1) {} else { __assert_fail(...) }` and evaluate `nghttp3_mem_malloc(mem, nmemb * size)`
    refine WP.branch_int (fun _ => ?_) (fun h => absurd (congrArg BitVec.toNat h) (by decide))
    rba_steps
    have hmulVal : Val.int .u64 (BitVec.ofNat 64 nmemb * BitVec.ofNat 64 elemSize) =
        Val.int .u64 (BitVec.ofNat 64 (nmemb * elemSize)) :=
      val_u64_congr (bv64_mul_ofNat h64ns h64n h64s)
    rw [hmulVal]
    -- Call `nghttp3_mem_malloc(mem, nmemb * size)`
    refine WP.call_args_pcm (S := ngMemMallocSpec memPred) (memB, memO, BitVec.ofNat 64 (nmemb * elemSize))
      hMalValid rfl ?_
      (_hSt.conseq (by
        dsimp only [ngMemMallocSpec]
        refine (show _ ⊢ memPred memB memO ∗ _ by pcm_cancel; exact Entails.refl _).trans ?_
        exact psep_mono_left (psep_pure_intro_left rfl (Entails.refl _))))
      trivial ?_
    · exact coerce_ptr_u64 (Or.inr ⟨_, _, rfl⟩)
    intro rvM m2 os2 hSt2Raw _
    dsimp only [ngMemMallocSpec] at hSt2Raw
    -- Split OOM (`rvM = .null`) vs Success (`rvM = .ptr bufB 0`)
    have hSt2Split := hSt2Raw.conseq pull_sep_mid
    clear hSt2Raw
    rcases elim_or_right hSt2Split with hOOM | hOk
    · -- OOM branch: `rb->buf = NULL; if (rb->buf == NULL) return -901;`
      obtain ⟨hrvNull, hSt3⟩ := elim_pure_right hOOM
      clear _hSt hSt2Split hOOM; subst hrvNull
      have _hSt := hSt3; clear hSt3
      rba_steps
      · refine Entails.trans ?_ por_inl
        refine psep_pure_intro_left rfl ?_
        unfold RingbufFieldsAny
        have hbufAny : PointsToRW prog.tags rbB (rbO + 0) (.ptr u8rTy) .null ⊢
            PointsToAny prog.tags rbB (rbO + 0) (.ptr u8rTy) := PointsToRW.to_pointsToAny
        refine (show _ ⊢ PointsToRW prog.tags rbB (rbO + 0) (.ptr u8rTy) .null ∗
            (BlockInfo rbB bmR ∗ memPred memB memO ∗
             PointsToAny prog.tags rbB (rbO + 8) (.ptr (.const_ ngMemTy)) ∗
             PointsToAny prog.tags rbB (rbO + 16) sizeTy ∗
             PointsToAny prog.tags rbB (rbO + 24) sizeTy ∗
             PointsToAny prog.tags rbB (rbO + 32) sizeTy ∗
             PointsToAny prog.tags rbB (rbO + 40) sizeTy) by pcm_cancel).trans ?_
        refine (psep_mono_left hbufAny).trans ?_
        pcm_cancel
      · contradiction
    · -- Allocation succeeded: unpack `bufB`, `bmBuf`, `bufBytes`
      obtain ⟨bufB, hOk1⟩ := elim_exists_right hOk
      obtain ⟨bmBuf, hOk2⟩ := elim_exists_right hOk1
      obtain ⟨⟨hrvPtr, hbrw, hbsz, hbk, _, _⟩, hOk3⟩ := hOk2.elim_pure_sep_right
      clear _hSt hSt2Split hOk hOk1 hOk2; subst hrvPtr
      rw [bv64_ofNat_toNat h64ns] at hbsz hOk3
      have hOk4 := hOk3.conseq pull_uninit_right; clear hOk3
      obtain ⟨bufBytes, hOk5⟩ := elim_exists_right hOk4; clear hOk4
      obtain ⟨hblen, _hSt⟩ := hOk5.elim_pure_sep_right; clear hOk5
      have hwf' : RingbufWF rbO bmR (some (bufB, bmBuf)) nmemb elemSize 0 0 bufBytes :=
        ⟨hrw, hal, hsz, hlim, Nat.zero_le _, hmulLim, hesLim, hnmLim, hblen, hpow, hpow.1, hbrw, hbsz, hbk⟩
      -- Step `rb->buf = buf; if (rb->buf == NULL) ...; rb->mem = mem; ...; return 0;`
      rba_steps
      · contradiction
      rba_steps
      refine Entails.trans ?_ por_inr
      refine pexists_intro (some (bufB, bmBuf)) (pexists_intro bufBytes ?_)
      refine psep_pure_intro_left rfl ?_
      unfold RingbufInv RingbufFields RingbufBuf rbBufVal; dsimp only
      refine psep_pure_intro_left hwf' ?_
      pcm_cancel
  · -- Branch `nmemb == 0`: `rb->buf = NULL; rb->mem = mem; ...; return 0;`
    have h0 : nmemb = 0 := by
      have := congrArg BitVec.toNat _hbr
      rw [bv64_ofNat_toNat h64n] at this; exact this
    subst h0
    have hwf' : RingbufWF rbO bmR none 0 elemSize 0 0 [] :=
      ⟨hrw, hal, hsz, hlim, Nat.le_refl _, hmulLim, hesLim, hnmLim, by simp, rfl, rfl, rfl⟩
    rba_steps
    refine Entails.trans ?_ por_inr
    refine pexists_intro none (pexists_intro [] ?_)
    refine psep_pure_intro_left rfl ?_
    unfold RingbufInv RingbufFields RingbufBuf rbBufVal; dsimp only
    refine psep_pure_intro_left hwf' ?_
    pcm_cancel

/-! ## 4. `nghttp3_ringbuf_reserve` (Full Contiguous + Wrap-Around Growth & Logical Preservation!) -/

def ringbufReserveSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy, sizeTy]
  retTy := .int .i32
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × Option (BlockId × BlockMeta) ×
    Nat × Nat × Nat × Nat × Nat × List MemByte
  pre := fun g args =>
    let (rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, newNmemb, bufBytes) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int)), .int .u64 (BitVec.ofNat 64 newNmemb)] ∧
      (newNmemb = 0 ∨ IsPow2 newNmemb) ∧
      newNmemb * elemSize < ptrDiffLimit ∧ newNmemb < ptrDiffLimit⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO bufB? nmemb elemSize first len bufBytes
  post := fun g _ rv =>
    let (rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, newNmemb, bufBytes) := g
    por (⌜rv = .int .i32 (BitVec.ofInt 32 (-901))⌝ ∗
         RingbufInv tags memPred rbB rbO bmR memB memO bufB? nmemb elemSize first len bufBytes)
        (pexists fun bufB'? => pexists fun nmemb' => pexists fun first' => pexists fun bufBytes' =>
         ⌜rv = .int .i32 0#32 ∧ newNmemb ≤ nmemb' ∧
          ringbufLogical bufBytes' nmemb' elemSize first' len =
            ringbufLogical bufBytes nmemb elemSize first len⌝ ∗
         RingbufInv tags memPred rbB rbO bmR memB memO bufB'? nmemb' elemSize first' len bufBytes')

/-- Wrapper for `memcpy(dst, src, len)` that handles BOTH `len = 0` (`ngMemcpyZeroSpec`) and
`0 < len` (`ngMemcpySpec`) uniformly on live heap blocks `dstB` and `srcB`! -/
private theorem wp_call_memcpy_any {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {dstB srcB : BlockId} {dstOff srcOff dstSz srcSz : Nat} {bmD bmS : BlockMeta}
    {srcBytes : List MemByte} {pt1 pt2 t3 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hMcValid : PCMFnValid prog cfg ext n "memcpy" (ngMemcpySpec sizeTy))
    (hMcZValid : PCMFnValid prog cfg ext n "memcpy" (ngMemcpyZeroSpec sizeTy))
    (hrwD : bmD.perm = .rw)
    (hszD : dstOff + srcBytes.length ≤ bmD.size)
    (hlimD : dstOff + srcBytes.length < ptrDiffLimit)
    (hszS : srcOff + srcBytes.length ≤ bmS.size)
    (hlimS : srcOff + srcBytes.length < ptrDiffLimit)
    (hs : PCMSt m
      (Dealloc dstB dstSz .heap ∗ BlockInfo dstB bmD ∗ Uninit dstB dstOff srcBytes.length ∗
       Dealloc srcB srcSz .heap ∗ BlockInfo srcB bmS ∗ PointsToRaw srcB srcOff Frac.full srcBytes ∗ R) F)
    (hk : ∀ m' os',
      PCMSt m'
        (Dealloc dstB dstSz .heap ∗ BlockInfo dstB bmD ∗ PointsToRaw dstB dstOff Frac.full srcBytes ∗
         Dealloc srcB srcSz .heap ∗ BlockInfo srcB bmS ∗ PointsToRaw srcB srcOff Frac.full srcBytes ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr dstB (Int64.ofInt (dstOff : Int))) (.ptr .void)) fs) ctx [])
          env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 srcBytes.length)) t3)
        (.callArgF "memcpy" (.fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), sizeTy] false)
          [(.ptr dstB (Int64.ofInt (dstOff : Int)), pt1),
           (.ptr srcB (Int64.ofInt (srcOff : Int)), pt2)] [] :: fs)) ctx mods)
        env blks m os k) Φ := by
  by_cases h0 : srcBytes.length = 0
  · -- Zero-length `memcpy` via `ngMemcpyZeroSpec`
    have hnil : srcBytes = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    dsimp only [List.length_nil] at hszD hlimD hszS hlimS hs hk ⊢
    refine WP.call_args_pcm (S := ngMemcpyZeroSpec sizeTy)
      (dstB, dstOff, dstSz, .heap, bmD, srcB, srcOff, srcSz, .heap, bmS)
      hMcZValid rfl (coerce_memcpy (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩))
      (hs.conseq (by
        dsimp only [ngMemcpyZeroSpec]
        refine (show _ ⊢ (Dealloc dstB dstSz .heap ∗ BlockInfo dstB bmD ∗
            Dealloc srcB srcSz .heap ∗ BlockInfo srcB bmS) ∗
            (Uninit dstB dstOff 0 ∗ PointsToRaw srcB srcOff Frac.full [] ∗ R) by pcm_cancel).trans ?_
        exact psep_mono_left (psep_pure_intro_left ⟨rfl, hrwD, by omega, by omega, by omega, by omega⟩ (Entails.refl _))))
      trivial ?_
    intro rv m1 os1 hSt1Raw _
    dsimp only [ngMemcpyZeroSpec] at hSt1Raw
    obtain ⟨hrv, hSt1⟩ := (hSt1Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt1Raw; subst hrv
    refine hk m1 os1 (hSt1.conseq ?_)
    have hU0 : Uninit dstB dstOff 0 ⊢ PointsToRaw dstB dstOff Frac.full [] :=
      (Uninit_zero dstB dstOff).mp.trans (PointsToRaw_nil dstB dstOff Frac.full).mpr
    refine (show _ ⊢ Uninit dstB dstOff 0 ∗
        (Dealloc dstB dstSz .heap ∗ BlockInfo dstB bmD ∗
         Dealloc srcB srcSz .heap ∗ BlockInfo srcB bmS ∗ PointsToRaw srcB srcOff Frac.full [] ∗ R) by pcm_cancel).trans ?_
    exact (psep_mono_left hU0).trans (by pcm_cancel)
  · -- Non-empty `memcpy` via `ngMemcpySpec`
    have hpos : 0 < srcBytes.length := Nat.pos_of_ne_zero h0
    refine WP.call_args_pcm (S := ngMemcpySpec sizeTy)
      (dstB, dstOff, srcB, srcOff, Frac.full, srcBytes)
      hMcValid rfl (coerce_memcpy (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩))
      (hs.conseq (by
        dsimp only [ngMemcpySpec]
        have hD : BlockInfo dstB bmD ⊢ pexists fun bm => ⌜bm.perm = .rw ∧ dstOff + srcBytes.length ≤ bm.size⌝ ∗ BlockInfo dstB bm :=
          pexists_intro bmD (psep_pure_intro_left ⟨hrwD, hszD⟩ (Entails.refl _))
        have hS : BlockInfo srcB bmS ⊢ pexists fun bm => ⌜srcOff + srcBytes.length ≤ bm.size⌝ ∗ BlockInfo srcB bm :=
          pexists_intro bmS (psep_pure_intro_left hszS (Entails.refl _))
        refine (show _ ⊢ (BlockInfo dstB bmD ∗ BlockInfo srcB bmS ∗
            Uninit dstB dstOff srcBytes.length ∗ PointsToRaw srcB srcOff Frac.full srcBytes) ∗
            (Dealloc dstB dstSz .heap ∗ BlockInfo dstB bmD ∗ Dealloc srcB srcSz .heap ∗ BlockInfo srcB bmS ∗ R) by
          have hdupD : BlockInfo dstB bmD ⊢ BlockInfo dstB bmD ∗ BlockInfo dstB bmD := Duplicable.dup
          have hdupS : BlockInfo srcB bmS ⊢ BlockInfo srcB bmS ∗ BlockInfo srcB bmS := Duplicable.dup
          refine (show _ ⊢ BlockInfo dstB bmD ∗ BlockInfo srcB bmS ∗
              (Dealloc dstB dstSz .heap ∗ Uninit dstB dstOff srcBytes.length ∗
               Dealloc srcB srcSz .heap ∗ PointsToRaw srcB srcOff Frac.full srcBytes ∗ R) by pcm_cancel).trans ?_
          refine (psep_mono hdupD (psep_mono_left hdupS)).trans ?_
          pcm_cancel).trans ?_
        refine psep_mono_left ?_
        refine psep_pure_intro_left ⟨rfl, hpos, hlimD, hlimS⟩ ?_
        exact psep_mono hD (psep_mono_left hS)))
      trivial ?_
    intro rv m1 os1 hSt1Raw _
    dsimp only [ngMemcpySpec] at hSt1Raw
    obtain ⟨hrv, hSt1⟩ := (hSt1Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
    clear hSt1Raw; subst hrv
    -- Drop the existential `BlockInfo` copies (we kept the exact `bmD`, `bmS` copies in the frame!)
    refine hk m1 os1 ?_
    exact (hSt1.conseq (by
      show ((pexists fun bm => ⌜bm.perm = .rw ∧ dstOff + srcBytes.length ≤ bm.size⌝ ∗ BlockInfo dstB bm) ∗
            (pexists fun bm => ⌜srcOff + srcBytes.length ≤ bm.size⌝ ∗ BlockInfo srcB bm) ∗
            PointsToRaw dstB dstOff Frac.full srcBytes ∗ PointsToRaw srcB srcOff Frac.full srcBytes) ∗
           (Dealloc dstB dstSz .heap ∗ BlockInfo dstB bmD ∗ Dealloc srcB srcSz .heap ∗ BlockInfo srcB bmS ∗ R) ⊢
          (Dealloc dstB dstSz .heap ∗ BlockInfo dstB bmD ∗ PointsToRaw dstB dstOff Frac.full srcBytes ∗
           Dealloc srcB srcSz .heap ∗ BlockInfo srcB bmS ∗ PointsToRaw srcB srcOff Frac.full srcBytes ∗ R) ∗
          ((pexists fun bm => ⌜bm.perm = .rw ∧ dstOff + srcBytes.length ≤ bm.size⌝ ∗ BlockInfo dstB bm) ∗
           (pexists fun bm => ⌜srcOff + srcBytes.length ≤ bm.size⌝ ∗ BlockInfo srcB bm))
      pcm_cancel)).drop_right

set_option maxHeartbeats 2400000 in
theorem ringbuf_reserve_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (hPowValid : PCMFnValid prog cfg ext n "ispow2" ispow2Spec)
    (hprotoPow : prog.fnProtos "ispow2" = some (.int .i32, [sizeTy], false))
    (hlookPow : (prog.fnStatics "nghttp3_ringbuf_reserve" ++ prog.globalEnv).lookup "ispow2" = none)
    (henumPow : enumConst? prog.tags "ispow2" = none)
    (hMalValid : PCMFnValid prog cfg ext n "nghttp3_mem_malloc" (ngMemMallocSpec memPred))
    (hprotoMal : prog.fnProtos "nghttp3_mem_malloc" = some (.ptr .void, [.ptr (.const_ ngMemTy), sizeTy], false))
    (hlookMal : (prog.fnStatics "nghttp3_ringbuf_reserve" ++ prog.globalEnv).lookup "nghttp3_mem_malloc" = none)
    (henumMal : enumConst? prog.tags "nghttp3_mem_malloc" = none)
    (hFreeValid : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hprotoFree : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hlookFree : (prog.fnStatics "nghttp3_ringbuf_reserve" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (henumFree : enumConst? prog.tags "nghttp3_mem_free" = none)
    (hMcValid : PCMFnValid prog cfg ext n "memcpy" (ngMemcpySpec sizeTy))
    (hMcZValid : PCMFnValid prog cfg ext n "memcpy" (ngMemcpyZeroSpec sizeTy))
    (hprotoMc : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false))
    (hlookMc : (prog.fnStatics "nghttp3_ringbuf_reserve" ++ prog.globalEnv).lookup "memcpy" = none)
    (henumMc : enumConst? prog.tags "memcpy" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_reserve"
      ringbufTU_fn_nghttp3_ringbuf_reserve (ringbufReserveSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, newNmemb, bufBytes⟩
  dsimp only [ringbufReserveSpec] at _hSt hk
  have ⟨⟨hargs, hnewPow0, hnewMulLim, hnewLim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2; injection ha2 with _ ha2'
  subst ha1; rw [ha2'] at _hSt
  unfold RingbufInv RingbufFields at _hSt
  have ⟨hwf, _hSt⟩ := _hSt.elim_pure_sep_right
  have hwfSave := hwf
  rcases hwf with ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hbufWF⟩
  have h64n : nmemb < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64new : newNmemb < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64s : elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64newMul : newNmemb * elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64oldMul : nmemb * elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hflB := L.bufTy; have hflM := L.memTy; have hflN := L.nmembTy
  have hflS := L.sizeTy_fl; have hflF := L.firstTy; have hflL := L.lenTy
  -- Step `uint8_t *buf; if (rb->nmemb >= nmemb)`
  rba_steps
  · -- Branch 1: `rb->nmemb >= newNmemb` → returns `0` unchanged!
    have hge : newNmemb ≤ nmemb := by
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
        bv64_ofNat_toNat h64n, bv64_ofNat_toNat h64new] at _hbr
      omega
    rba_steps
    refine Entails.trans ?_ por_inr
    refine pexists_intro bufB? (pexists_intro nmemb (pexists_intro first (pexists_intro bufBytes ?_)))
    refine psep_pure_intro_left ⟨rfl, hge, rfl⟩ ?_
    unfold RingbufInv RingbufFields
    refine psep_pure_intro_left hwfSave ?_
    pcm_cancel
  · -- Branch 2: `rb->nmemb < newNmemb`
    have hlt : nmemb < newNmemb := by
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
        bv64_ofNat_toNat h64n, bv64_ofNat_toNat h64new] at _hbr
      omega
    have hnewPow : IsPow2 newNmemb := hnewPow0.resolve_left (by omega)
    have hnewPowBV : BitVec.ofNat 64 newNmemb ≠ 0#64 ∧
        (BitVec.ofNat 64 newNmemb &&& (BitVec.ofNat 64 newNmemb - 1#64)) = 0#64 := by
      rw [ispow2_bv_iff, bv64_ofNat_toNat h64new]; exact hnewPow
    -- Step to `ispow2(nmemb)` call
    rba_steps
    refine WP.call_args_pcm (S := ispow2Spec) (BitVec.ofNat 64 newNmemb, ())
      hPowValid rfl coerce_u64 (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _))) trivial ?_
    intro rvPow m1 os1 hSt1Raw _
    dsimp only [ispow2Spec] at hSt1Raw
    obtain ⟨hrvPow, _hSt⟩ := hSt1Raw.elim_pure_left
    clear hSt1Raw; subst hrvPow
    have hrvPow1 : Val.int .i32 (if BitVec.ofNat 64 newNmemb ≠ 0#64 ∧
        (BitVec.ofNat 64 newNmemb &&& (BitVec.ofNat 64 newNmemb - 1#64)) = 0#64 then 1#32 else 0#32) =
        Val.int .i32 1#32 := congrArg (Val.int .i32) (ite_eq_left_of_eq_true _ _ (eq_true hnewPowBV))
    rw [hrvPow1]
    -- Step assert (passes) and evaluate args to `nghttp3_mem_malloc(rb->mem, nmemb * rb->size)`
    refine WP.branch_int (fun _ => ?_) (fun h => absurd (congrArg BitVec.toNat h) (by decide))
    rba_steps
    have hmulVal : Val.int .u64 (BitVec.ofNat 64 newNmemb * BitVec.ofNat 64 elemSize) =
        Val.int .u64 (BitVec.ofNat 64 (newNmemb * elemSize)) :=
      val_u64_congr (bv64_mul_ofNat h64newMul h64new h64s)
    rw [hmulVal]
    -- Call `nghttp3_mem_malloc(rb->mem, newNmemb * elemSize)`
    refine WP.call_args_pcm (S := ngMemMallocSpec memPred) (memB, memO, BitVec.ofNat 64 (newNmemb * elemSize))
      hMalValid rfl ?_
      (_hSt.conseq (by
        dsimp only [ngMemMallocSpec]
        refine (show _ ⊢ memPred memB memO ∗ _ by pcm_cancel; exact Entails.refl _).trans ?_
        exact psep_mono_left (psep_pure_intro_left rfl (Entails.refl _))))
      trivial ?_
    · exact coerce_ptr_u64 (Or.inr ⟨_, _, rfl⟩)
    intro rvM m2 os2 hSt2Raw _
    dsimp only [ngMemMallocSpec] at hSt2Raw
    have hSt2Split := hSt2Raw.conseq pull_sep_mid
    clear hSt2Raw
    rcases elim_or_right hSt2Split with hOOM | hOk
    · -- Branch 2a: OOM (`buf == NULL`) → returns `-901` leaving `RingbufInv` unchanged!
      obtain ⟨hrvNull, hSt3⟩ := elim_pure_right hOOM
      clear _hSt hSt2Split hOOM; subst hrvNull
      have _hSt := hSt3; clear hSt3
      rba_steps
      · refine Entails.trans ?_ por_inl
        refine psep_pure_intro_left rfl ?_
        unfold RingbufInv RingbufFields
        refine psep_pure_intro_left hwfSave ?_
        pcm_cancel
      · contradiction
    · -- Branch 2b: Allocation succeeded (`buf = .ptr newBufB 0`)
      obtain ⟨newBufB, hOk1⟩ := elim_exists_right hOk
      obtain ⟨bmNew, hOk2⟩ := elim_exists_right hOk1
      obtain ⟨⟨hrvPtr, hNewRW, hNewSz, hNewKind, _, _⟩, hOk3⟩ := hOk2.elim_pure_sep_right
      clear _hSt hSt2Split hOk hOk1 hOk2; subst hrvPtr
      have _hSt := hOk3; clear hOk3
      rw [bv64_ofNat_toNat h64newMul] at hNewSz _hSt
      -- Split on `bufB?` (`rb->buf == NULL` vs `rb->buf != NULL`)
      cases bufB? with
      | none =>
        -- Branch 2b-i: `rb->buf == NULL` (`nmemb = 0, first = 0, len = 0`)
        obtain ⟨rfl, rfl, rfl⟩ := hbufWF
        unfold RingbufBuf rbBufVal at _hSt
        dsimp only at _hSt
        have hStU := _hSt.conseq pull_uninit_right; clear _hSt
        obtain ⟨newBytes, hStU1⟩ := elim_exists_right hStU; clear hStU
        obtain ⟨hnewLen, _hSt⟩ := hStU1.elim_pure_sep_right; clear hStU1
        have hwf' : RingbufWF rbO bmR (some (newBufB, bmNew)) newNmemb elemSize 0 0 newBytes :=
          ⟨hrw, hal, hsz, hlim, Nat.zero_le _, hnewMulLim, hesLim, hnewLim, hnewLen,
           hnewPow, hnewPow.1, hNewRW, hNewSz, hNewKind⟩
        have hlog0 : ringbufLogical newBytes newNmemb elemSize 0 0 = ringbufLogical bufBytes 0 elemSize 0 0 := by
          unfold ringbufLogical; simp
        -- Step `buf = ...; if (buf == NULL) ...; if (rb->buf != NULL) ...; rb->buf = buf; rb->nmemb = nmemb; return 0;`
        rba_steps
        · contradiction
        rba_steps
        · refine Entails.trans ?_ por_inr
          refine pexists_intro (some (newBufB, bmNew)) (pexists_intro newNmemb (pexists_intro 0 (pexists_intro newBytes ?_)))
          refine psep_pure_intro_left ⟨rfl, Nat.le_refl _, hlog0⟩ ?_
          unfold RingbufInv RingbufFields RingbufBuf rbBufVal; dsimp only
          refine psep_pure_intro_left hwf' ?_
          pcm_cancel
        · contradiction
      | some pBuf =>
        -- Branch 2b-ii: `rb->buf != NULL` (`bufB`, `bmBuf`)
        rcases pBuf with ⟨bufB, bmBuf⟩
        rcases hbufWF with ⟨hpowOld, hfirstLt, hOldRW, hOldSz, hOldKind⟩
        unfold RingbufBuf rbBufVal at _hSt
        dsimp only at _hSt
        have h64fl : first + len < 2 ^ 64 := by have := ptrDiffLimit_val; omega
        have h64f : first < 2 ^ 64 := by omega
        have h64l : len < 2 ^ 64 := by omega
        -- Step `buf = ...; if (buf == NULL) ...; if (rb->buf != NULL) { if (rb->first + rb->len <= rb->nmemb) ... }`
        rba_steps
        · contradiction
        rba_steps
        · contradiction
        rba_steps
        · -- Sub-branch 1: Contiguous (`rb->first + rb->len <= rb->nmemb`)
          have h1 : first + len ≤ nmemb := by
            have hadd := bv64_add_ofNat h64fl
            rw [hadd] at _hbr
            simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
              bv64_ofNat_toNat h64fl, bv64_ofNat_toNat h64n] at _hbr
            omega
          have hmulLe1 : first * elemSize + len * elemSize ≤ nmemb * elemSize := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right elemSize h1
          have hmulLe2 : len * elemSize ≤ newNmemb * elemSize :=
            Nat.mul_le_mul_right elemSize (by omega)
          have h64fs : first * elemSize < 2 ^ 64 := by
            have : first * elemSize ≤ nmemb * elemSize := Nat.mul_le_mul_right _ (by omega)
            have := ptrDiffLimit_val; omega
          have h64ls : len * elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
          -- Step to `rb->buf + rb->first * rb->size`
          rba_steps
          obtain ⟨blkOld, hbOld, hszOld, _⟩ :=
            live_of_dealloc (b := bufB) (sz := nmemb * elemSize) (k := .heap) (by pcm_get_st)
          have hfsToNat : (BitVec.ofNat 64 first * BitVec.ofNat 64 elemSize).toNat = first * elemSize := by
            rw [bv64_mul_ofNat h64fs h64f h64s, bv64_ofNat_toNat h64fs]
          refine wp_ptr_add_u8_zero rfl hbOld hfsToNat (by omega) ?_
          -- Step to `memcpy(buf, rb->buf + first*size, len*size)`
          rba_steps
          let copied := (bufBytes.drop (first * elemSize)).take (len * elemSize)
          have hcopLen : copied.length = len * elemSize := by
            dsimp only [copied]; rw [List.length_take, List.length_drop, hblen]; omega
          have hlsVal : Val.int .u64 (BitVec.ofNat 64 len * BitVec.ofNat 64 elemSize) =
              Val.int .u64 (BitVec.ofNat 64 copied.length) := by
            rw [hcopLen]; exact val_u64_congr (bv64_mul_ofNat h64ls h64l h64s)
          rw [hlsVal]
          -- Split `Uninit newBufB 0 (newNmemb * elemSize)` and `PointsToRaw bufB 0 Frac.full bufBytes`
          have hSplitPre :
              (Dealloc newBufB (newNmemb * elemSize) .heap ∗ BlockInfo newBufB bmNew ∗
               Uninit newBufB 0 (newNmemb * elemSize)) ∗
              (Dealloc bufB (nmemb * elemSize) .heap ∗ BlockInfo bufB bmBuf ∗
               PointsToRaw bufB 0 Frac.full bufBytes) ⊢
              (Dealloc newBufB (newNmemb * elemSize) .heap ∗ BlockInfo newBufB bmNew ∗
               Uninit newBufB 0 copied.length ∗
               Dealloc bufB (nmemb * elemSize) .heap ∗ BlockInfo bufB bmBuf ∗
               PointsToRaw bufB (first * elemSize) Frac.full copied) ∗
              (Uninit newBufB (len * elemSize) (newNmemb * elemSize - len * elemSize) ∗
               PointsToRaw bufB 0 Frac.full (bufBytes.take (first * elemSize)) ∗
               PointsToRaw bufB (first * elemSize + len * elemSize) Frac.full (bufBytes.drop (first * elemSize + len * elemSize))) := by
            have hU := bi_mp (uninit_split2 newBufB (len * elemSize) (newNmemb * elemSize) hmulLe2)
            have hP := bi_mp (pointsToRaw_split3 bufB (first * elemSize) (len * elemSize) bufBytes (by omega))
            refine (psep_mono (psep_mono_right (psep_mono_right hU)) (psep_mono_right (psep_mono_right hP))).trans ?_
            rw [hcopLen]
            pcm_cancel
          have hStMc := ((pcm_conseq_sub _hSt hSplitPre (by pcm_cancel; exact Entails.refl _)).conseq (psep_assoc _ _ _).mp).conseq psep_assoc6
          refine wp_call_memcpy_any (dstB := newBufB) (srcB := bufB) (dstOff := 0) (srcOff := first * elemSize)
            (dstSz := newNmemb * elemSize) (srcSz := nmemb * elemSize) (bmD := bmNew) (bmS := bmBuf)
            (srcBytes := copied) hMcValid hMcZValid hNewRW (by omega) (by omega) (by omega) (by omega)
            hStMc ?_
          intro m3 _os3 hSt3
          -- Extract `tail` bytes from `Uninit newBufB (len * elemSize) ...` and re-merge BOTH buffers!
          obtain ⟨tail, htailLen, hSt3B⟩ := pcm_pull_uninit newBufB (len * elemSize)
            (newNmemb * elemSize - len * elemSize) hSt3 (by pcm_cancel; exact Entails.refl _)
          have hMerge :
              (PointsToRaw newBufB 0 Frac.full copied ∗ PointsToRaw newBufB (len * elemSize) Frac.full tail) ∗
              (PointsToRaw bufB 0 Frac.full (bufBytes.take (first * elemSize)) ∗
               PointsToRaw bufB (first * elemSize) Frac.full copied ∗
               PointsToRaw bufB (first * elemSize + len * elemSize) Frac.full (bufBytes.drop (first * elemSize + len * elemSize))) ⊢
              PointsToRaw newBufB 0 Frac.full (copied ++ tail) ∗ PointsToRaw bufB 0 Frac.full bufBytes := by
            have hMNew : PointsToRaw newBufB 0 Frac.full copied ∗ PointsToRaw newBufB (len * elemSize) Frac.full tail ⊢
                PointsToRaw newBufB 0 Frac.full (copied ++ tail) := by
              have h := (PointsToRaw_append newBufB 0 Frac.full copied tail).mpr
              rwa [Nat.zero_add, hcopLen] at h
            have hMOld := bi_mpr (pointsToRaw_split3 bufB (first * elemSize) (len * elemSize) bufBytes (by omega))
            exact psep_mono hMNew hMOld
          have _hSt := pcm_conseq_sub hSt3B hMerge (by pcm_cancel; exact Entails.refl _)
          -- Step `rb->first = 0;` and evaluate args to `nghttp3_mem_free(rb->mem, rb->buf)`
          rba_steps
          have hFreePre : memPred memB memO ∗ Dealloc bufB (nmemb * elemSize) .heap ∗
              PointsToRaw bufB 0 Frac.full bufBytes ⊢
              (ngMemFreeSpec memPred).pre (memB, memO, .ptr bufB 0, bufB, nmemb * elemSize)
                [.ptr memB (Int64.ofInt (memO : Int)), .ptr bufB 0] := by
            dsimp only [ngMemFreeSpec]
            refine psep_pure_intro_left rfl (psep_mono_right ?_)
            refine Entails.trans ?_ por_inr
            refine psep_pure_intro_left rfl ?_
            have hU : PointsToRaw bufB 0 Frac.full bufBytes ⊢ Uninit bufB 0 (nmemb * elemSize) := by
              rw [← hblen]; exact PointsToRaw_to_Uninit bufB 0 bufBytes
            exact psep_mono_right hU
          refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (memB, memO, .ptr bufB 0, bufB, nmemb * elemSize)
            hFreeValid rfl (coerce_ptr_ptr (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩))
            (pcm_conseq_sub _hSt hFreePre (by pcm_cancel; exact Entails.refl _))
            trivial ?_
          intro rvF m4 os4 hSt4Raw _
          dsimp only [ngMemFreeSpec] at hSt4Raw
          obtain ⟨hrvF, _hSt⟩ := (hSt4Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
          clear hSt4Raw; subst hrvF
          -- Drop `BlockInfo bufB bmBuf` and step `rb->buf = buf; rb->nmemb = nmemb; return 0;`
          have _hSt := pcm_drop_atom (BlockInfo bufB bmBuf) _hSt (by pcm_cancel; exact Entails.refl _)
          obtain ⟨hnewLen, hlogEq⟩ := ringbufLogical_contiguous h1 (by omega) hblen htailLen
          have hwf' : RingbufWF rbO bmR (some (newBufB, bmNew)) newNmemb elemSize 0 len (copied ++ tail) :=
            ⟨hrw, hal, hsz, hlim, by omega, hnewMulLim, hesLim, hnewLim, hnewLen,
             hnewPow, hnewPow.1, hNewRW, hNewSz, hNewKind⟩
          rba_steps
          refine Entails.trans ?_ por_inr
          refine pexists_intro (some (newBufB, bmNew))
            (pexists_intro newNmemb (pexists_intro 0 (pexists_intro (copied ++ tail) ?_)))
          refine psep_pure_intro_left ⟨rfl, Nat.le_refl _, hlogEq⟩ ?_
          unfold RingbufInv RingbufFields RingbufBuf rbBufVal; dsimp only
          refine psep_pure_intro_left hwf' ?_
          pcm_cancel
        · -- Sub-branch 2: Wrap-around (`rb->first + rb->len > rb->nmemb`) — TWO `memcpy` calls!
          have hgt : ¬ first + len ≤ nmemb := by
            have hadd := bv64_add_ofNat h64fl
            rw [hadd] at _hbr
            simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
              bv64_ofNat_toNat h64fl, bv64_ofNat_toNat h64n] at _hbr
            omega
          have h64fs : first * elemSize < 2 ^ 64 := by
            have : first * elemSize ≤ nmemb * elemSize := Nat.mul_le_mul_right _ (by omega)
            have := ptrDiffLimit_val; omega
          have h64n1 : (nmemb - first) * elemSize < 2 ^ 64 := by
            have : (nmemb - first) * elemSize ≤ nmemb * elemSize := Nat.mul_le_mul_right _ (by omega)
            omega
          have h64n2 : (len - (nmemb - first)) * elemSize < 2 ^ 64 := by
            have : (len - (nmemb - first)) * elemSize ≤ nmemb * elemSize := Nat.mul_le_mul_right _ (by omega)
            omega
          let n1 := (nmemb - first) * elemSize
          let n2 := (len - (nmemb - first)) * elemSize
          let p1 := bufBytes.drop (first * elemSize)
          let p2 := bufBytes.take n2
          have hsum : n1 + n2 = len * elemSize := by
            dsimp only [n1, n2]; rw [← Nat.add_mul]; congr 1; omega
          have hmulLe2 : len * elemSize ≤ newNmemb * elemSize :=
            Nat.mul_le_mul_right elemSize (by omega)
          have hp1Len : p1.length = n1 := by dsimp only [p1, n1]; rw [List.length_drop, hblen, Nat.sub_mul]
          have hp2Len : p2.length = n2 := by
            dsimp only [p2, n2]
            have : (len - (nmemb - first)) * elemSize ≤ nmemb * elemSize := Nat.mul_le_mul_right _ (by omega)
            rw [List.length_take, hblen]; omega
          have hn2LeFirst : n2 ≤ first * elemSize := Nat.mul_le_mul_right elemSize (by omega)
          have hfirstLeOld : first * elemSize ≤ nmemb * elemSize := Nat.mul_le_mul_right elemSize (by omega)
          -- 1. First `memcpy(buf, rb->buf + first * size, (nmemb - first) * size)`
          rba_steps
          obtain ⟨blkOld, hbOld, hszOld, _⟩ :=
            live_of_dealloc (b := bufB) (sz := nmemb * elemSize) (k := .heap) (by pcm_get_st)
          have hfsToNat : (BitVec.ofNat 64 first * BitVec.ofNat 64 elemSize).toNat = first * elemSize := by
            rw [bv64_mul_ofNat h64fs h64f h64s, bv64_ofNat_toNat h64fs]
          refine wp_ptr_add_u8_zero rfl hbOld hfsToNat (by omega) ?_
          rba_steps
          have hn1Val : Val.int .u64 ((BitVec.ofNat 64 nmemb - BitVec.ofNat 64 first) * BitVec.ofNat 64 elemSize) =
              Val.int .u64 (BitVec.ofNat 64 p1.length) := by
            rw [hp1Len]; apply val_u64_congr
            rw [bv64_sub_ofNat (by omega) h64n, bv64_mul_ofNat h64n1 (by omega) h64s]
          rw [hn1Val]
          -- Split `Uninit newBufB` into 3 pieces `[0..n1)`, `[n1..n1+n2)`, `[n1+n2..newNmemb*s)`
          -- and `PointsToRaw bufB` into 3 pieces `[0..n2)`, `[n2..first*s)`, `[first*s..nmemb*s)`
          have hSplitW :
              (Dealloc newBufB (newNmemb * elemSize) .heap ∗ BlockInfo newBufB bmNew ∗
               Uninit newBufB 0 (newNmemb * elemSize)) ∗
              (Dealloc bufB (nmemb * elemSize) .heap ∗ BlockInfo bufB bmBuf ∗
               PointsToRaw bufB 0 Frac.full bufBytes) ⊢
              (Dealloc newBufB (newNmemb * elemSize) .heap ∗ BlockInfo newBufB bmNew ∗
               Uninit newBufB 0 p1.length ∗
               Dealloc bufB (nmemb * elemSize) .heap ∗ BlockInfo bufB bmBuf ∗
               PointsToRaw bufB (first * elemSize) Frac.full p1) ∗
              (Uninit newBufB n1 p2.length ∗
               Uninit newBufB (len * elemSize) (newNmemb * elemSize - len * elemSize) ∗
               PointsToRaw bufB 0 Frac.full p2 ∗
               PointsToRaw bufB n2 Frac.full ((bufBytes.drop n2).take (first * elemSize - n2))) := by
            have hU := bi_mp (uninit_split3 newBufB n1 n2 (newNmemb * elemSize) (by omega))
            have hP := bi_mp (pointsToRaw_split_wrap bufB n2 (first * elemSize) bufBytes hn2LeFirst (by omega))
            rw [hsum] at hU
            refine (psep_mono (psep_mono_right (psep_mono_right hU)) (psep_mono_right (psep_mono_right hP))).trans ?_
            rw [hp1Len, hp2Len]
            pcm_cancel
          have hfsN1 : first * elemSize + p1.length = nmemb * elemSize := by
            rw [hp1Len]; dsimp only [n1]; rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
          have hStW1 := ((pcm_conseq_sub _hSt hSplitW (by pcm_cancel; exact Entails.refl _)).conseq (psep_assoc _ _ _).mp).conseq psep_assoc6
          refine wp_call_memcpy_any (dstB := newBufB) (srcB := bufB) (dstOff := 0) (srcOff := first * elemSize)
            (dstSz := newNmemb * elemSize) (srcSz := nmemb * elemSize) (bmD := bmNew) (bmS := bmBuf)
            (srcBytes := p1) hMcValid hMcZValid hNewRW (by omega) (by omega) (by omega) (by omega)
            hStW1 ?_
          intro m3 _os3 hSt3
          have _hSt := hSt3
          -- 2. Second `memcpy(buf + (nmemb - first) * size, rb->buf, (len - (nmemb - first)) * size)`
          rba_steps
          obtain ⟨blkNew, hbNew, hszNew, _⟩ :=
            live_of_dealloc (b := newBufB) (sz := newNmemb * elemSize) (k := .heap) (by pcm_get_st)
          have hn1ToNat : ((BitVec.ofNat 64 nmemb - BitVec.ofNat 64 first) * BitVec.ofNat 64 elemSize).toNat = n1 := by
            rw [bv64_sub_ofNat (by omega) h64n, bv64_mul_ofNat h64n1 (by omega) h64s, bv64_ofNat_toNat h64n1]
          refine wp_ptr_add_u8_zero rfl hbNew hn1ToNat (by omega) ?_
          rba_steps
          have hn2Val : Val.int .u64 ((BitVec.ofNat 64 len - (BitVec.ofNat 64 nmemb - BitVec.ofNat 64 first)) *
              BitVec.ofNat 64 elemSize) = Val.int .u64 (BitVec.ofNat 64 p2.length) := by
            rw [hp2Len]; apply val_u64_congr
            rw [bv64_sub_ofNat (by omega) h64n, bv64_sub_ofNat (by omega) h64l, bv64_mul_ofNat h64n2 (by omega) h64s]
          rw [hn2Val]
          refine wp_call_memcpy_any (dstB := newBufB) (srcB := bufB) (dstOff := n1) (srcOff := 0)
            (dstSz := newNmemb * elemSize) (srcSz := nmemb * elemSize) (bmD := bmNew) (bmS := bmBuf)
            (srcBytes := p2) hMcValid hMcZValid hNewRW (by omega) (by omega) (by omega) (by omega)
            (_hSt.conseq (by pcm_cancel; exact Entails.refl _)) ?_
          intro m4 _os4 hSt4
          -- Extract `tail` bytes from `Uninit newBufB (len * elemSize) ...` and re-merge BOTH buffers!
          obtain ⟨tail, htailLen, hSt4B⟩ := pcm_pull_uninit newBufB (len * elemSize)
            (newNmemb * elemSize - len * elemSize) hSt4 (by pcm_cancel; exact Entails.refl _)
          have hMergeW :
              (PointsToRaw newBufB 0 Frac.full p1 ∗ PointsToRaw newBufB n1 Frac.full p2 ∗
               PointsToRaw newBufB (len * elemSize) Frac.full tail) ∗
              (PointsToRaw bufB 0 Frac.full p2 ∗
               PointsToRaw bufB n2 Frac.full ((bufBytes.drop n2).take (first * elemSize - n2)) ∗
               PointsToRaw bufB (first * elemSize) Frac.full p1) ⊢
              PointsToRaw newBufB 0 Frac.full (p1 ++ p2 ++ tail) ∗ PointsToRaw bufB 0 Frac.full bufBytes := by
            have hM12 : PointsToRaw newBufB 0 Frac.full p1 ∗ PointsToRaw newBufB n1 Frac.full p2 ⊢
                PointsToRaw newBufB 0 Frac.full (p1 ++ p2) := by
              have h := (PointsToRaw_append newBufB 0 Frac.full p1 p2).mpr
              rwa [Nat.zero_add, hp1Len] at h
            have hM123 : PointsToRaw newBufB 0 Frac.full (p1 ++ p2) ∗ PointsToRaw newBufB (len * elemSize) Frac.full tail ⊢
                PointsToRaw newBufB 0 Frac.full (p1 ++ p2 ++ tail) := by
              have h := (PointsToRaw_append newBufB 0 Frac.full (p1 ++ p2) tail).mpr
              rw [Nat.zero_add, List.length_append, hp1Len, hp2Len, hsum] at h
              exact h
            have hMNew : PointsToRaw newBufB 0 Frac.full p1 ∗ PointsToRaw newBufB n1 Frac.full p2 ∗
                PointsToRaw newBufB (len * elemSize) Frac.full tail ⊢
                PointsToRaw newBufB 0 Frac.full (p1 ++ p2 ++ tail) :=
              (psep_assoc _ _ _).mpr.trans ((psep_mono_left hM12).trans hM123)
            have hMOld := bi_mpr (pointsToRaw_split_wrap bufB n2 (first * elemSize) bufBytes hn2LeFirst (by omega))
            exact psep_mono hMNew hMOld
          have _hSt := pcm_conseq_sub hSt4B hMergeW (by pcm_cancel; exact Entails.refl _)
          -- Step `rb->first = 0;` and `nghttp3_mem_free(rb->mem, rb->buf)`
          rba_steps
          have hFreePreW : memPred memB memO ∗ Dealloc bufB (nmemb * elemSize) .heap ∗
              PointsToRaw bufB 0 Frac.full bufBytes ⊢
              (ngMemFreeSpec memPred).pre (memB, memO, .ptr bufB 0, bufB, nmemb * elemSize)
                [.ptr memB (Int64.ofInt (memO : Int)), .ptr bufB 0] := by
            dsimp only [ngMemFreeSpec]
            refine psep_pure_intro_left rfl (psep_mono_right ?_)
            refine Entails.trans ?_ por_inr
            refine psep_pure_intro_left rfl ?_
            have hU : PointsToRaw bufB 0 Frac.full bufBytes ⊢ Uninit bufB 0 (nmemb * elemSize) := by
              rw [← hblen]; exact PointsToRaw_to_Uninit bufB 0 bufBytes
            exact psep_mono_right hU
          refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (memB, memO, .ptr bufB 0, bufB, nmemb * elemSize)
            hFreeValid rfl (coerce_ptr_ptr (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩))
            (pcm_conseq_sub _hSt hFreePreW (by pcm_cancel; exact Entails.refl _))
            trivial ?_
          intro rvF m5 os5 hSt5Raw _
          dsimp only [ngMemFreeSpec] at hSt5Raw
          obtain ⟨hrvF, _hSt⟩ := (hSt5Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
          clear hSt5Raw; subst hrvF
          have _hSt := pcm_drop_atom (BlockInfo bufB bmBuf) _hSt (by pcm_cancel; exact Entails.refl _)
          obtain ⟨_, _, _, hnewLen, hlogEq⟩ := ringbufLogical_wraparound hgt hfirstLt hlenLe (by omega) hblen htailLen
          have hwf' : RingbufWF rbO bmR (some (newBufB, bmNew)) newNmemb elemSize 0 len (p1 ++ p2 ++ tail) :=
            ⟨hrw, hal, hsz, hlim, by omega, hnewMulLim, hesLim, hnewLim, hnewLen,
             hnewPow, hnewPow.1, hNewRW, hNewSz, hNewKind⟩
          rba_steps
          refine Entails.trans ?_ por_inr
          refine pexists_intro (some (newBufB, bmNew))
            (pexists_intro newNmemb (pexists_intro 0 (pexists_intro (p1 ++ p2 ++ tail) ?_)))
          refine psep_pure_intro_left ⟨rfl, Nat.le_refl _, hlogEq⟩ ?_
          unfold RingbufInv RingbufFields RingbufBuf rbBufVal; dsimp only
          refine psep_pure_intro_left hwf' ?_
          pcm_cancel

/-! ## 5. Concrete `nghttp3_mem.c` Allocator Bridge (`defaultMemPCM`) -/

abbrev ngMallocFnTy : CTy := .typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)
abbrev ngFreeFnTy : CTy := .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)

/-- Field layout witnesses for `struct nghttp3_mem`. -/
structure MemLayout (tags : TypeEnv) : Prop where
  hUserData : fieldLayout? tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void)
  hMalloc   : fieldLayout? tags (.structTy "nghttp3_mem") "malloc" = some (8, ngMallocFnTy)
  hFree     : fieldLayout? tags (.structTy "nghttp3_mem") "free" = some (16, ngFreeFnTy)

theorem MemLayout.userDataTy {tags : TypeEnv} (M : MemLayout tags) :
    fieldLayout? tags ngMemTy "user_data" = some (0, .ptr .void) := by
  simpa [fieldLayout?, CTy.unqual, ngMemTy] using M.hUserData

theorem MemLayout.mallocTy {tags : TypeEnv} (M : MemLayout tags) :
    fieldLayout? tags ngMemTy "malloc" = some (8, ngMallocFnTy) := by
  simpa [fieldLayout?, CTy.unqual, ngMemTy] using M.hMalloc

theorem MemLayout.freeTy {tags : TypeEnv} (M : MemLayout tags) :
    fieldLayout? tags ngMemTy "free" = some (16, ngFreeFnTy) := by
  simpa [fieldLayout?, CTy.unqual, ngMemTy] using M.hFree

/-- Spec for `default_malloc(size, user_data)` matching `nghttp3_malloc` signature. -/
def defaultMallocSpec : PCMFnSpec where
  paramTys := [sizeTy, .ptr .void]
  retTy := .ptr .void
  ghost := BitVec 64 × Val
  pre := fun g args =>
    let (szBV, ud) := g
    ⌜args = [.int .u64 szBV, ud] ∧ (ud = .null ∨ ∃ b o, ud = .ptr b o)⌝
  post := fun g _ rv =>
    let (szBV, _) := g
    por ⌜rv = .null⌝
      (pexists fun b => pexists fun bm =>
        ⌜rv = .ptr b 0 ∧ bm.perm = .rw ∧ bm.size = szBV.toNat ∧ bm.kind = .heap ∧
          bm.baseAddr.toNat % 16 = 0 ∧ szBV.toNat < ptrDiffLimit⌝ ∗
        Dealloc b szBV.toNat .heap ∗ BlockInfo b bm ∗ Uninit b 0 szBV.toNat)

/-- Spec for `default_free(ptr, user_data)` matching `nghttp3_free` signature. -/
def defaultFreeSpec : PCMFnSpec where
  paramTys := [.ptr .void, .ptr .void]
  retTy := .void
  ghost := Val × Val × BlockId × Nat
  pre := fun g args =>
    let (p, ud, bufB, sz) := g
    ⌜args = [p, ud] ∧ (ud = .null ∨ ∃ b o, ud = .ptr b o)⌝ ∗
    (por ⌜p = .null⌝ (⌜p = .ptr bufB 0⌝ ∗ Dealloc bufB sz .heap ∗ Uninit bufB 0 sz))
  post := fun _ _ rv => ⌜rv = .void⌝

/-- Concrete read-only `nghttp3_mem` predicate holding `user_data = NULL` and `default_malloc` / `default_free`. -/
def defaultMemPCM (tags : TypeEnv) (q : Frac) (memB : BlockId) (memO : Nat) : PProp :=
  ⌜memO + 40 < ptrDiffLimit⌝ ∗
  PointsTo tags memB (memO + 0) q (.ptr .void) .null ∗
  PointsTo tags memB (memO + 8) q ngMallocFnTy (.fnPtr "default_malloc") ∗
  PointsTo tags memB (memO + 16) q ngFreeFnTy (.fnPtr "default_free")

theorem default_malloc_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hMalValid : PCMFnValid prog cfg ext n "malloc" (ngMallocMetaSpec sizeTy))
    (hprotoMal : prog.fnProtos "malloc" = some (.ptr .void, [sizeTy], false))
    (hlookMal : (prog.fnStatics "default_malloc" ++ prog.globalEnv).lookup "malloc" = none)
    (henumMal : enumConst? prog.tags "malloc" = none) :
    PCMBodyValid prog cfg ext n "default_malloc"
      memTU_fn_default_malloc defaultMallocSpec := by
  pcm_enter
  rcases _g with ⟨szBV, ud⟩
  dsimp only [defaultMallocSpec] at _hSt hk
  obtain ⟨⟨hargs, _⟩, hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1 ha23; injection ha1 with _ ha1'; injection ha23 with ha2
  clear _hSt; subst ha2; rw [ha1'] at hSt0
  have _hSt := hSt0
  -- Step `(void)user_data;` and evaluate args to `malloc(size)`
  pcm_steps
  refine WP.call_args_pcm (S := ngMallocMetaSpec sizeTy) szBV
    hMalValid rfl ?_ (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _))) trivial ?_
  · exact coerce_u64
  intro rvM m1 os1 hSt1 _
  dsimp only [ngMallocMetaSpec] at hSt1
  rcases elim_or_right (hSt1.conseq (psep_comm _ _).mp) with hN | hP
  · obtain ⟨hrvN, hSt2⟩ := elim_pure_right hN
    clear hSt1 hN; subst hrvN
    have _hSt := hSt2
    pcm_steps
  · obtain ⟨bufB, hP1⟩ := elim_exists_right hP
    obtain ⟨bmBuf, hP2⟩ := elim_exists_right hP1
    obtain ⟨⟨hrvP, hbrw, hbsz, hbk, hba, hszL⟩, hSt2⟩ := hP2.elim_pure_sep_right
    clear hSt1 hP hP1 hP2; subst hrvP
    have _hSt := hSt2
    pcm_steps
    refine Entails.trans ?_ por_inr
    refine pexists_intro bufB (pexists_intro bmBuf ?_)
    exact psep_pure_intro_left ⟨rfl, hbrw, hbsz, hbk, hba, hszL⟩ (Entails.refl _)

theorem default_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hFreeValid : PCMFnValid prog cfg ext n "free" pcmFreeSpec)
    (hprotoFree : prog.fnProtos "free" = some (.void, [.ptr .void], false))
    (hlookFree : (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none)
    (henumFree : enumConst? prog.tags "free" = none) :
    PCMBodyValid prog cfg ext n "default_free"
      memTU_fn_default_free defaultFreeSpec := by
  pcm_enter
  rcases _g with ⟨p, ud, bufB, sz⟩
  dsimp only [defaultFreeSpec] at _hSt hk
  obtain ⟨⟨hargs, _⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  clear _hSt; subst ha1 ha2
  have _hSt := hSt0
  -- Step `(void)user_data;` and evaluate args to `free(ptr)`
  pcm_steps
  rcases elim_or_right _hSt with hNull | hBlk
  · obtain ⟨hpNull, hSt1⟩ := elim_pure_right hNull
    clear _hSt hNull; subst hpNull
    have _hSt := hSt1
    refine WP.call_args_pcm (S := pcmFreeSpec) (Val.null, bufB, sz)
      hFreeValid rfl (by unfold coerceCallArgs; rfl)
      (_hSt.conseq (by
        dsimp only [pcmFreeSpec]
        refine (psep_emp_left _).mpr.trans (psep_mono_left ?_)
        refine psep_pure_intro_left rfl ?_
        exact (ppure_intro rfl).trans por_inl))
      trivial ?_
    intro rvF m1 os1 hSt1Raw _
    dsimp only [pcmFreeSpec] at hSt1Raw
    obtain ⟨hrvF, _hSt⟩ := hSt1Raw.elim_pure_left
    clear hSt1Raw; subst hrvF
    pcm_steps
  · obtain ⟨hpPtr, hSt1⟩ := hBlk.elim_pure_sep_right
    clear _hSt hBlk; subst hpPtr
    have _hSt := hSt1
    refine WP.call_args_pcm (S := pcmFreeSpec) (Val.ptr bufB 0, bufB, sz)
      hFreeValid rfl ?_
      (_hSt.conseq (by
        dsimp only [pcmFreeSpec, PCMHeapBlock]
        refine (psep_comm _ _).mp.trans (psep_mono_left ?_)
        refine psep_pure_intro_left rfl ?_
        exact (psep_pure_intro_left rfl (Entails.refl _)).trans por_inr))
      trivial ?_
    · unfold coerceCallArgs; rfl
    intro rvF m1 os1 hSt1Raw _
    dsimp only [pcmFreeSpec] at hSt1Raw
    obtain ⟨hrvF, _hSt⟩ := hSt1Raw.elim_pure_left
    clear hSt1Raw; subst hrvF
    pcm_steps

/-- `nghttp3_mem_malloc` instantiates `ngMemMallocSpec (defaultMemPCM prog.tags q)` via indirect call to `default_malloc`. -/
theorem nghttp3_mem_malloc_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (M : MemLayout prog.tags) (q : Frac)
    (hDefMal : PCMFnValid prog cfg ext n "default_malloc" defaultMallocSpec) :
    PCMBodyValid prog cfg ext n "nghttp3_mem_malloc"
      memTU_fn_nghttp3_mem_malloc (ngMemMallocSpec (defaultMemPCM prog.tags q)) := by
  pcm_enter
  rcases _g with ⟨memB, memO, szBV⟩
  dsimp only [ngMemMallocSpec, defaultMemPCM] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2; injection ha2 with _ ha2'
  clear _hSt; subst ha1; rw [ha2'] at hSt0
  obtain ⟨hlim, _hSt⟩ := hSt0.elim_pure_sep_right
  have hflM := M.mallocTy; have hflU := M.userDataTy
  -- Step `mem->malloc(size, mem->user_data)` to indirect call frame
  pcm_steps
  refine WP.call_args_pcm (S := defaultMallocSpec) (szBV, .null)
    hDefMal rfl ?_
    (_hSt.conseq (psep_pure_intro_left ⟨rfl, Or.inl rfl⟩ (Entails.refl _))) trivial ?_
  · have hcu : castVal _m sizeTy (.int .u64 szBV) = some (.int .u64 szBV) := by
      change some (Val.int .u64 (BitVec.ofInt 64 (szBV.toNat : Int))) = some (Val.int .u64 szBV)
      apply Option.some_inj.mpr; apply val_u64_congr
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := szBV.isLt; omega
    change (do let v1 ← castVal _m sizeTy (.int .u64 szBV)
               let v2 ← castVal _m (.ptr .void) .null
               pure [v1, v2]) = some [.int .u64 szBV, .null]
    rw [hcu]; rfl
  intro rvM m1 os1 hSt1 _
  dsimp only [defaultMallocSpec] at hSt1
  rcases elim_or_right (hSt1.conseq (psep_comm _ _).mp) with hN | hP
  · obtain ⟨hrvN, hSt2⟩ := elim_pure_right hN
    clear hSt1 hN; subst hrvN
    have _hSt := hSt2
    pcm_steps
    refine (show _ ⊢ (PointsTo prog.tags memB (memO + 0) q (.ptr .void) .null ∗
        PointsTo prog.tags memB (memO + 8) q ngMallocFnTy (.fnPtr "default_malloc") ∗
        PointsTo prog.tags memB (memO + 16) q ngFreeFnTy (.fnPtr "default_free")) ∗ pemp by pcm_cancel).trans ?_
    exact psep_mono (psep_pure_intro_left hlim (Entails.refl _)) ((ppure_intro trivial).trans por_inl)
  · obtain ⟨bufB, hP1⟩ := elim_exists_right hP
    obtain ⟨bmBuf, hP2⟩ := elim_exists_right hP1
    obtain ⟨⟨hrvP, hbrw, hbsz, hbk, hba, hszL⟩, hSt2⟩ := hP2.elim_pure_sep_right
    clear hSt1 hP hP1 hP2; subst hrvP
    have _hSt := hSt2
    pcm_steps
    refine (show _ ⊢ (PointsTo prog.tags memB (memO + 0) q (.ptr .void) .null ∗
        PointsTo prog.tags memB (memO + 8) q ngMallocFnTy (.fnPtr "default_malloc") ∗
        PointsTo prog.tags memB (memO + 16) q ngFreeFnTy (.fnPtr "default_free")) ∗
        (Dealloc bufB szBV.toNat .heap ∗ BlockInfo bufB bmBuf ∗ Uninit bufB 0 szBV.toNat) by pcm_cancel).trans ?_
    refine psep_mono (psep_pure_intro_left hlim (Entails.refl _)) ?_
    refine Entails.trans ?_ por_inr
    refine pexists_intro bufB (pexists_intro bmBuf ?_)
    exact psep_pure_intro_left ⟨rfl, hbrw, hbsz, hbk, hba, hszL⟩ (Entails.refl _)

/-- `nghttp3_mem_free` instantiates `ngMemFreeSpec (defaultMemPCM prog.tags q)` via indirect call to `default_free`. -/
theorem nghttp3_mem_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (M : MemLayout prog.tags) (q : Frac)
    (hDefFree : PCMFnValid prog cfg ext n "default_free" defaultFreeSpec) :
    PCMBodyValid prog cfg ext n "nghttp3_mem_free"
      memTU_fn_nghttp3_mem_free (ngMemFreeSpec (defaultMemPCM prog.tags q)) := by
  pcm_enter
  rcases _g with ⟨memB, memO, p, bufB, sz⟩
  dsimp only [ngMemFreeSpec, defaultMemPCM] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2
  clear _hSt; subst ha1 ha2
  obtain ⟨hlim, _hSt⟩ := (hSt0.conseq (psep_mono_right (psep_assoc _ _ _).mp)).elim_pure_sep_right
  have hflF := M.freeTy; have hflU := M.userDataTy
  -- Step `mem->free(ptr, mem->user_data)` to indirect call frame
  pcm_steps
  rcases elim_or_right (_hSt.conseq (psep_assoc _ _ _).mpr) with hNull | hBlk
  · obtain ⟨hpNull, hSt1⟩ := elim_pure_right hNull
    clear _hSt hNull; subst hpNull
    have _hSt := hSt1
    refine WP.call_args_pcm (S := defaultFreeSpec) (.null, .null, bufB, sz)
      hDefFree rfl (by unfold coerceCallArgs; rfl)
      (_hSt.conseq (by
        dsimp only [defaultFreeSpec]
        refine (psep_emp_left _).mpr.trans (psep_mono_left ?_)
        refine psep_pure_intro_left ⟨rfl, Or.inl rfl⟩ ?_
        exact (ppure_intro rfl).trans por_inl))
      trivial ?_
    intro rvF m1 os1 hSt1Raw _
    dsimp only [defaultFreeSpec] at hSt1Raw
    obtain ⟨hrvF, _hSt⟩ := hSt1Raw.elim_pure_left
    clear hSt1Raw; subst hrvF
    pcm_steps
  · obtain ⟨hpPtr, hSt1⟩ := hBlk.elim_pure_sep_right
    clear _hSt hBlk; subst hpPtr
    have _hSt := hSt1
    refine WP.call_args_pcm (S := defaultFreeSpec) (.ptr bufB 0, .null, bufB, sz)
      hDefFree rfl ?_
      (_hSt.conseq (by
        dsimp only [defaultFreeSpec]
        refine (psep_comm _ _).mp.trans (psep_mono_left ?_)
        refine psep_pure_intro_left ⟨rfl, Or.inl rfl⟩ ?_
        exact (psep_pure_intro_left rfl (Entails.refl _)).trans por_inr))
      trivial ?_
    · unfold coerceCallArgs; rfl
    intro rvF m1 os1 hSt1Raw _
    dsimp only [defaultFreeSpec] at hSt1Raw
    obtain ⟨hrvF, _hSt⟩ := hSt1Raw.elim_pure_left
    clear hSt1Raw; subst hrvF
    pcm_steps

end Nghttp3.Proof.Ringbuf
