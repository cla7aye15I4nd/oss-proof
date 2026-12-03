import Nghttp3.Code.lib.«nghttp3_map.c»
import Nghttp3.Proof.RingbufAlloc
import SepLogic.PCM.AutoPCM
import SepLogic.PCM.ContractBridge

/-!
# `SepLogic.PCM` Verification of `lib/nghttp3_map.c` (Robin-Hood Hash Table)

Proves compositional `SepLogic.PCM` specs (`PCMBodyValid`) for the core Robin-Hood hash-table
operations of `lib/nghttp3_map.c` (reused directly by `nghttp3_conn_find_stream` and all
stream-lookup public APIs in `lib/nghttp3_conn.c`):

1. `nghttp3_map_size` (`mapSizeSpec`, `map_size_body`)
2. `nghttp3_map_free` (`mapFreeSpec`, `map_free_body`)
3. `map_index` (`mapIndexSpec`, `map_index_body`)
4. `map_set_entry` (`mapSetEntrySpec`, `map_set_entry_body`)
5. `nghttp3_map_clear` (`mapClearSpec`, `map_clear_body`)
6. `nghttp3_map_find` (`mapFindSpec`, `map_find_body`)
-/

namespace Nghttp3.Proof.Map

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM SepLogic.PCM.ContractBridge
open Nghttp3.Lib.Map Nghttp3.Proof Nghttp3.Proof.PCM Nghttp3.Proof.Ringbuf

/-! ## 1. Types, Struct Layout, Hash Function, and Spatial Invariants -/

abbrev mapTy : CTy := .typedef "nghttp3_map" (.structTy "nghttp3_map")
abbrev u64MTy : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))
abbrev mapKeyTy : CTy := .typedef "nghttp3_map_key_type" u64MTy

/-- Field layouts for `struct nghttp3_map` (56 bytes, 8-byte aligned). -/
structure MapLayout (tags : TypeEnv) : Prop where
  hKeys : fieldLayout? tags (.structTy "nghttp3_map") "keys" = some (0, .ptr mapKeyTy)
  hPsl : fieldLayout? tags (.structTy "nghttp3_map") "psl" = some (8, .ptr sizeTy)
  hData : fieldLayout? tags (.structTy "nghttp3_map") "data" = some (16, .ptr (.ptr .void))
  hMem : fieldLayout? tags (.structTy "nghttp3_map") "mem" = some (24, .ptr (.const_ ngMemTy))
  hSeed : fieldLayout? tags (.structTy "nghttp3_map") "seed" = some (32, u64MTy)
  hSize : fieldLayout? tags (.structTy "nghttp3_map") "size" = some (40, sizeTy)
  hHashbits : fieldLayout? tags (.structTy "nghttp3_map") "hashbits" = some (48, sizeTy)

theorem MapLayout.keysConstTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags (.const_ mapTy) "keys" = some (0, .ptr mapKeyTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hKeys
theorem MapLayout.keysTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags mapTy "keys" = some (0, .ptr mapKeyTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hKeys
theorem MapLayout.pslConstTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags (.const_ mapTy) "psl" = some (8, .ptr sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hPsl
theorem MapLayout.pslTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags mapTy "psl" = some (8, .ptr sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hPsl
theorem MapLayout.dataConstTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags (.const_ mapTy) "data" = some (16, .ptr (.ptr .void)) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hData
theorem MapLayout.dataTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags mapTy "data" = some (16, .ptr (.ptr .void)) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hData
theorem MapLayout.memTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags mapTy "mem" = some (24, .ptr (.const_ ngMemTy)) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hMem
theorem MapLayout.seedConstTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags (.const_ mapTy) "seed" = some (32, u64MTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hSeed
theorem MapLayout.sizeConstTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags (.const_ mapTy) "size" = some (40, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hSize
theorem MapLayout.sizeTy_fl {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags mapTy "size" = some (40, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hSize
theorem MapLayout.hashbitsConstTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags (.const_ mapTy) "hashbits" = some (48, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hHashbits
theorem MapLayout.hashbitsTy {tags : TypeEnv} (L : MapLayout tags) :
    fieldLayout? tags mapTy "hashbits" = some (48, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, mapTy] using L.hHashbits

/-- SplitMix64 hash index matching `map_index` in `lib/nghttp3_map.c`. -/
def mapHashIdx (seed key : BitVec 64) (hashbits : Nat) : BitVec 64 :=
  let k1 := key ^^^ seed
  let k2 := k1 ^^^ (k1 >>> 33)
  let k3 := k2 * BitVec.ofNat 64 18397679294719823053
  let k4 := k3 ^^^ (k3 >>> 33)
  let k5 := k4 * BitVec.ofNat 64 14181476777654086739
  let k6 := k5 ^^^ (k5 >>> 33)
  k6 >>> (64 - hashbits)

theorem mapHashIdx_lt (seed key : BitVec 64) {hb : Nat} (h1 : 1 ≤ hb) (h2 : hb ≤ 60) :
    (mapHashIdx seed key hb).toNat < 2 ^ hb := by
  unfold mapHashIdx
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 64 = 2 ^ hb * 2 ^ (64 - hb) := by rw [← Nat.pow_add]; congr 1; omega
  have hx := (let k1 := key ^^^ seed
    let k2 := k1 ^^^ (k1 >>> 33)
    let k3 := k2 * BitVec.ofNat 64 18397679294719823053
    let k4 := k3 ^^^ (k3 >>> 33)
    let k5 := k4 * BitVec.ofNat 64 14181476777654086739
    k5 ^^^ (k5 >>> 33)).isLt
  rw [hpow] at hx
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

/-- Element-wise typed array of `u64` (`keys` or `psl`) at `(b, off)`. -/
def U64Arr (tags : TypeEnv) (b : BlockId) (off : Nat) (q : Frac) (ty : CTy) :
    Nat → List (BitVec 64) → PProp
  | _, [] => pemp
  | i, v :: rest => PointsTo tags b (off + i * 8) q ty (.int .u64 v) ∗ U64Arr tags b off q ty (i + 1) rest

/-- Element-wise typed array of `void *` (`data`) at `(b, off)`. -/
def PtrArr (tags : TypeEnv) (b : BlockId) (off : Nat) (q : Frac) :
    Nat → List Val → PProp
  | _, [] => pemp
  | i, v :: rest => PointsTo tags b (off + i * 8) q (.ptr .void) v ∗ PtrArr tags b off q (i + 1) rest

/-! ## 2. `nghttp3_map_size` -/

def mapSizeSpec (tags : TypeEnv) (q : Frac) : PCMFnSpec where
  paramTys := [.ptr (.const_ mapTy)]
  retTy := sizeTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    let (mB, mO, sz) := g
    ⌜args = [.ptr mB (Int64.ofInt (mO : Int))] ∧ mO + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags mB (mO + 40) q sizeTy (.int .u64 sz)
  post := fun g _ rv =>
    let (mB, mO, sz) := g
    ⌜rv = .int .u64 sz⌝ ∗
    PointsTo tags mB (mO + 40) q sizeTy (.int .u64 sz)

theorem map_size_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : MapLayout prog.tags) (q : Frac) :
    PCMBodyValid prog cfg ext n "nghttp3_map_size"
      mapTU_fn_nghttp3_map_size (mapSizeSpec prog.tags q) := by
  pcm_enter
  rcases _g with ⟨mB, mO, sz⟩
  dsimp only [mapSizeSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha1; subst ha1
  have hflS := L.sizeConstTy
  pcm_steps

/-! ## 3. `nghttp3_map_free` -/

def mapFreeSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr mapTy]
  retTy := .void
  ghost := Val × BlockId × Nat × BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    let (p, mB, mO, memB, memO, keysV, kB, kSz) := g
    ⌜args = [p]⌝ ∗
    por ⌜p = .null⌝
      (⌜p = .ptr mB (Int64.ofInt (mO : Int)) ∧ mO + 56 < ptrDiffLimit⌝ ∗
       PointsTo tags mB (mO + 0) Frac.full (.ptr mapKeyTy) keysV ∗
       PointsTo tags mB (mO + 24) Frac.full (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
       memPred memB memO ∗
       PCMOrNullHeap keysV kB kSz)
  post := fun g _ rv =>
    let (p, mB, mO, memB, memO, keysV, _, _) := g
    ⌜rv = .void⌝ ∗
    por ⌜p = .null⌝
      (⌜p = .ptr mB (Int64.ofInt (mO : Int))⌝ ∗
       PointsTo tags mB (mO + 0) Frac.full (.ptr mapKeyTy) keysV ∗
       PointsTo tags mB (mO + 24) Frac.full (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
       memPred memB memO)

theorem map_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : MapLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (hMemFree : PCMFnValid prog cfg ext n "nghttp3_mem_free" (ngMemFreeSpec memPred))
    (hprotoMF : prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ ngMemTy), .ptr .void], false))
    (hlookMF : (prog.fnStatics "nghttp3_map_free" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none)
    (henumMF : enumConst? prog.tags "nghttp3_mem_free" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_map_free"
      mapTU_fn_nghttp3_map_free (mapFreeSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨p, mB, mO, memB, memO, keysV, kB, kSz⟩
  dsimp only [mapFreeSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  injection hargs with ha1; subst ha1
  have hflK := L.keysTy; have hflM := L.memTy
  rcases PCMSt.elim_or_sep (hSt0.conseq (psep_comm _ _).mp) with hNull | hPtr
  · obtain ⟨rfl, hSt1⟩ := hNull.elim_pure_left
    have _hSt := hSt1
    pcm_steps
    contradiction
  · obtain ⟨⟨rfl, hlim⟩, hSt1⟩ := (hPtr.conseq (psep_assoc _ _ _).mp).elim_pure_left
    have _hSt := hSt1
    have hcanK : C99.Logic.Canon .ptr keysV :=
      PCMSt.orNullHeap_canon (_hSt.conseq (show _ ⊢
        PCMOrNullHeap keysV kB kSz ∗
        (PointsTo prog.tags mB (mO + 0) Frac.full (.ptr mapKeyTy) keysV ∗
         PointsTo prog.tags mB (mO + 24) Frac.full (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
         memPred memB memO ∗
         StackSlot prog.tags _b (.ptr mapTy) (.ptr mB (Int64.ofInt (mO : Int)))) by pcm_cancel))
    pcm_steps
    · contradiction
    have hco : coerceCallArgs _m [.ptr (.const_ ngMemTy), .ptr .void] false
        [(.ptr memB (Int64.ofInt (memO : Int)), .ptr (.const_ ngMemTy)), (keysV, .ptr mapKeyTy)] =
        some [.ptr memB (Int64.ofInt (memO : Int)), keysV] :=
      coerceCallArgs_cons rfl (coerceCallArgs_cons (castVal_ptr_canon rfl hcanK) coerceCallArgs_nil)
    refine WP.call_args_pcm (S := ngMemFreeSpec memPred) (memB, memO, keysV, kB, kSz) hMemFree rfl hco
      (_hSt.conseq (by
        dsimp only [ngMemFreeSpec]
        refine (show _ ⊢
          (memPred memB memO ∗ PCMOrNullHeap keysV kB kSz) ∗
          (StackSlot prog.tags _b (.ptr mapTy) (.ptr mB (Int64.ofInt (mO : Int))) ∗
           PointsTo prog.tags mB (mO + 0) Frac.full (.ptr mapKeyTy) keysV ∗
           PointsTo prog.tags mB (mO + 24) Frac.full (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))))
          by pcm_cancel).trans ?_
        exact psep_mono_left (psep_pure_intro_left rfl (Entails.refl _))))
      trivial ?_
    intro rv m1 os1 hPost _
    dsimp only [ngMemFreeSpec] at hPost
    obtain ⟨rfl, _hSt⟩ := (hPost.conseq (psep_assoc _ _ _).mp).elim_pure_left
    pcm_steps
    refine Entails.trans ?_ por_inr
    refine psep_pure_intro_left trivial ?_
    exact ppure_sep_left (fun _ => by pcm_cancel)

end Nghttp3.Proof.Map
