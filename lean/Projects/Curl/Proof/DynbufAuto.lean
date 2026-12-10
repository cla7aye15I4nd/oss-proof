import Logic.Interface
import Curl.Code.CurlxDynbuf
import Curl.Math.Dynbuf

/-!
# Automated Opaque-Barrier Proof of `curl/lib/curlx/dynbuf.c` (`Curl.Proof.DynbufAuto`)

Pilot validation of the Phase 4a heap-aware MetaM proof automation engine (`Logic.Interface.Auto`:
`wp_auto` + `sep_cancel` + framed WP rules) on real unmodified upstream `curl/lib/curlx/dynbuf.c`
(`Curl.Code.CurlxDynbuf.tu`).

- 0 TCB, NEVER imports `Semantics`, `Libc`, `Spec`, or `Logic.Soundness` (`check-arch` audited).
- Proves memory safety AND functional refinement against `Curl.Math.Dynbuf.DynbufModel`.
-/

namespace Curl.Proof.DynbufAuto

open Core Logic.Interface Logic.Interface.VCGen Logic.Interface.Libc
open Curl.Code.CurlxDynbuf Curl.Math.Dynbuf

/-! ## 1. Separation-Logic Representation of `struct dynbuf` & Allocator Globals -/

abbrev cfreeTy : CTy := .fnPtr .void [.ptr .void] false
abbrev creallocTy : CTy := .fnPtr (.ptr .void) [.ptr .void, .int .u64] false

/-- Layout witness for `struct dynbuf` (4 LP64 fields at offsets `0, 8, 16, 24`). -/
structure DynbufTagOk (tags : TypeEnv) : Prop where
  hBufr : fieldLayout? tags "dynbuf" "bufr" = some ⟨"bufr", 0, .ptr (.int .i8), none⟩
  hLeng : fieldLayout? tags "dynbuf" "leng" = some ⟨"leng", 8, .int .u64, none⟩
  hAllc : fieldLayout? tags "dynbuf" "allc" = some ⟨"allc", 16, .int .u64, none⟩
  hToobig : fieldLayout? tags "dynbuf" "toobig" = some ⟨"toobig", 24, .int .u64, none⟩

/-- The 4 typed fields of `struct dynbuf` at `(b, off)` alongside `ValidPtr (.ptr b off lo hi)`. -/
def DynbufFields (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat)
    (bufr? leng? allc? toobig? : Option AbsVal) : IProp L.Heap :=
  letI : SepAlg L.Heap := L.sepAlg
  L.ValidPtr (.ptr b off lo hi) ∗
  L.PointsTo tags b off (.ptr (.int .i8)) bufr? ∗
  L.PointsTo tags b (off + 8) (.int .u64) leng? ∗
  L.PointsTo tags b (off + 16) (.int .u64) allc? ∗
  L.PointsTo tags b (off + 24) (.int .u64) toobig?

/-- Heap buffer backing a `struct dynbuf` (`NULL` when `allc = 0`, exclusively owned
`.libcHeap` block with NUL-terminated payload + spare tail bytes when `allc > 0`). -/
def DynbufBuf (L : CProgramLogic) (bufr : AbsVal) (m : DynbufModel) : IProp L.Heap :=
  letI : SepAlg L.Heap := L.sepAlg
  if m.allc = 0 then
    ⌜bufr = .null⌝
  else
    fun h => ∃ (bBuf : Nat) (tail : List (Option UInt8)),
      bufr = .ptr bBuf 0 0 m.allc ∧
      tail.length = m.allc - m.data.length - 1 ∧
      (L.BlockOwned bBuf .libcHeap m.allc ∗
        L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ tail)) h

/-- Complete separation-logic invariant linking `struct dynbuf` at `(b, off)` to `m : DynbufModel`. -/
def DynbufInv (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : IProp L.Heap :=
  letI : SepAlg L.Heap := L.sepAlg
  fun h => ∃ bufr,
    m.wf ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + 32 ≤ hi ∧
    (DynbufFields L tags b off lo hi
      (some bufr) (some (.int .u64 m.data.length))
      (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
      DynbufBuf L bufr m) h

/-- Global function-pointer slots `Curl_cfree = free` and `Curl_crealloc = realloc`. -/
def CurlFreeGlobal (L : CProgramLogic) (tags : TypeEnv) : IProp L.Heap :=
  L.GlobalPointsTo tags ⟨none, "Curl_cfree"⟩ cfreeTy (some (.fnPtr ⟨none, "free"⟩ cfreeTy))

def CurlReallocGlobal (L : CProgramLogic) (tags : TypeEnv) : IProp L.Heap :=
  L.GlobalPointsTo tags ⟨none, "Curl_crealloc"⟩ creallocTy (some (.fnPtr ⟨none, "realloc"⟩ creallocTy))

/-! ## 2. Function Summaries & Automated Proofs -/

/-- Summary for `void curlx_dyn_init(struct dynbuf *s, size_t toobig)`. -/
def dynInitSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf"), .int .u64]
  retTy := .void
  variadic := false
  pre args h :=
    ∃ toobig : Nat,
      args = [.ptr b off lo hi, .int .u64 toobig] ∧
      toobig < 2 ^ 62 ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + 32 ≤ hi ∧
      DynbufFields L tags b off lo hi none none none none h
  post args rv h :=
    match args with
    | [_, .int .u64 toobig] => rv = .void ∧ DynbufInv L tags b off lo hi (init toobig.toNat) h
    | _ => False

/-- Automated proof of `curlx_dyn_init` (`tu.fns[0]!`) — ~10 lines via `wp_auto` + `sep_cancel`! -/
theorem curlx_dyn_init_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_init"⟩ = some tu.fns[0]!)
    (hTag : DynbufTagOk prog.tags) :
    L.FnValid prog ⟨none, "curlx_dyn_init"⟩ (dynInitSummary L prog.tags b off lo hi) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hLeng := hTag.hLeng; have hAllc := hTag.hAllc; have hToobig := hTag.hToobig
  apply L.fnValid_of_wp_void_clean prog tu.fns[0]! _ ["s", "toobig"] hFind rfl rfl (by decide) rfl rfl rfl
  intro args h
  rintro ⟨toobig, rfl, htb, hoff, hlo, hhi, hF⟩
  unfold DynbufFields at hF
  wp_auto
  refine ⟨rfl, .null, init_wf htb, hoff, hlo, hhi, ?_⟩
  have hEmp : (DynbufFields L prog.tags b off lo hi (some .null) (some (.int .u64 0))
      (some (.int .u64 0)) (some (.int .u64 toobig)) ∗ IProp.emp) h' := by
    unfold DynbufFields; sep_cancel
  refine IProp.sep_mono (IProp.entails_refl _) (fun h0 (h0e : IProp.emp h0) => ?_) h' ?_
  · unfold DynbufBuf; simp [init]; exact ⟨trivial, h0e⟩
  · simpa [init] using hEmp

/-- Summary for `char *curlx_dyn_ptr(const struct dynbuf *s)`. -/
def dynPtrSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : FnSummary L.Heap where
  paramTys := [.ptr (.const_ (.structTy "dynbuf"))]
  retTy := .ptr (.int .i8)
  variadic := false
  pre args h :=
    args = [.ptr b off lo hi] ∧ DynbufInv L tags b off lo hi m h
  post _args rv h :=
    (m.allc = 0 → rv = .null) ∧
    (0 < m.allc → ∃ bBuf, rv = .ptr bBuf 0 0 m.allc) ∧
    DynbufInv L tags b off lo hi m h

/-- Automated proof of `curlx_dyn_ptr` (`tu.fns[9]!`)! -/
theorem curlx_dyn_ptr_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_ptr"⟩ = some tu.fns[9]!)
    (hTag : DynbufTagOk prog.tags) :
    L.FnValid prog ⟨none, "curlx_dyn_ptr"⟩ (dynPtrSummary L prog.tags b off lo hi m) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr
  apply L.fnValid_of_wp_clean prog tu.fns[9]! _ ["s"] hFind rfl (by decide) rfl rfl rfl
  intro args h
  rintro ⟨rfl, bufr, hwf, hoff, hlo, hhi, hF⟩
  have hBufrCast : PureEval.evalCast (.ptr (.int .i8)) bufr = some bufr := by
    rcases hF with ⟨_, hB, _, _, _, hBuf⟩
    unfold DynbufBuf at hBuf
    split at hBuf
    · rcases hBuf with ⟨rfl, _⟩; rfl
    · rcases hBuf with ⟨_, _, rfl, _, _⟩; rfl
  have hBufrEq : (m.allc = 0 → bufr = .null) ∧ (0 < m.allc → ∃ bBuf, bufr = .ptr bBuf 0 0 m.allc) := by
    rcases hF with ⟨_, hB, _, _, _, hBuf⟩
    unfold DynbufBuf at hBuf
    split at hBuf
    · next h0 => exact ⟨fun _ => hBuf.1, fun hp => by omega⟩
    · next hne => rcases hBuf with ⟨bBuf, _, rfl, _, _⟩; exact ⟨fun h0 => absurd h0 hne, fun _ => ⟨bBuf, rfl⟩⟩
  have hF0 := hF
  unfold DynbufFields at hF
  wp_auto
  exact ⟨hBufrEq.1, hBufrEq.2, bufr, hwf, hoff, hlo, hhi, hF0⟩

/-- Summary for `unsigned char *curlx_dyn_uptr(const struct dynbuf *s)`. -/
def dynUptrSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : FnSummary L.Heap where
  paramTys := [.ptr (.const_ (.structTy "dynbuf"))]
  retTy := .ptr (.int .u8)
  variadic := false
  pre args h :=
    args = [.ptr b off lo hi] ∧ DynbufInv L tags b off lo hi m h
  post _args rv h :=
    (m.allc = 0 → rv = .null) ∧
    (0 < m.allc → ∃ bBuf, rv = .ptr bBuf 0 0 m.allc) ∧
    DynbufInv L tags b off lo hi m h

/-- Automated proof of `curlx_dyn_uptr` (`tu.fns[11]!`)! -/
theorem curlx_dyn_uptr_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_uptr"⟩ = some tu.fns[11]!)
    (hTag : DynbufTagOk prog.tags) :
    L.FnValid prog ⟨none, "curlx_dyn_uptr"⟩ (dynUptrSummary L prog.tags b off lo hi m) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr
  apply L.fnValid_of_wp_clean prog tu.fns[11]! _ ["s"] hFind rfl (by decide) rfl rfl rfl
  intro args h
  rintro ⟨rfl, bufr, hwf, hoff, hlo, hhi, hF⟩
  have hBufrCast : PureEval.evalCast (.ptr (.int .u8)) bufr = some bufr := by
    rcases hF with ⟨_, hB, _, _, _, hBuf⟩
    unfold DynbufBuf at hBuf
    split at hBuf
    · rcases hBuf with ⟨rfl, _⟩; rfl
    · rcases hBuf with ⟨_, _, rfl, _, _⟩; rfl
  have hBufrCastI8 : PureEval.evalCast (.ptr (.int .i8)) bufr = some bufr := by
    rcases hF with ⟨_, hB, _, _, _, hBuf⟩
    unfold DynbufBuf at hBuf
    split at hBuf
    · rcases hBuf with ⟨rfl, _⟩; rfl
    · rcases hBuf with ⟨_, _, rfl, _, _⟩; rfl
  have hBufrEq : (m.allc = 0 → bufr = .null) ∧ (0 < m.allc → ∃ bBuf, bufr = .ptr bBuf 0 0 m.allc) := by
    rcases hF with ⟨_, hB, _, _, _, hBuf⟩
    unfold DynbufBuf at hBuf
    split at hBuf
    · next h0 => exact ⟨fun _ => hBuf.1, fun hp => by omega⟩
    · next hne => rcases hBuf with ⟨bBuf, _, rfl, _, _⟩; exact ⟨fun h0 => absurd h0 hne, fun _ => ⟨bBuf, rfl⟩⟩
  have hF0 := hF
  unfold DynbufFields at hF
  wp_auto
  exact ⟨hBufrEq.1, hBufrEq.2, bufr, hwf, hoff, hlo, hhi, hF0⟩

/-- Summary for `size_t curlx_dyn_len(const struct dynbuf *s)`. -/
def dynLenSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : FnSummary L.Heap where
  paramTys := [.ptr (.const_ (.structTy "dynbuf"))]
  retTy := .int .u64
  variadic := false
  pre args h :=
    args = [.ptr b off lo hi] ∧ DynbufInv L tags b off lo hi m h
  post _args rv h :=
    rv = .int .u64 m.data.length ∧ DynbufInv L tags b off lo hi m h

/-- Automated proof of `curlx_dyn_len` (`tu.fns[12]!`)! -/
theorem curlx_dyn_len_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_len"⟩ = some tu.fns[12]!)
    (hTag : DynbufTagOk prog.tags) :
    L.FnValid prog ⟨none, "curlx_dyn_len"⟩ (dynLenSummary L prog.tags b off lo hi m) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hLeng := hTag.hLeng
  apply L.fnValid_of_wp_clean prog tu.fns[12]! _ ["s"] hFind rfl (by decide) rfl rfl rfl
  intro args h
  rintro ⟨rfl, bufr, hwf, hoff, hlo, hhi, hF⟩
  have hLenLt : (m.data.length : Int) < 2 ^ 64 := by have := m.len_le_toobig hwf; have := hwf.1; omega
  have hF0 := hF
  unfold DynbufFields at hF
  wp_auto
  exact ⟨rfl, bufr, hwf, hoff, hlo, hhi, hF0⟩

/-- Helper: `DynbufBuf` guarantees `bufr` is either `.null` or `.ptr bBuf 0 0 m.allc`,
so casting `bufr` to any pointer type is the identity. -/
private theorem dynbufBuf_cast_ptr (L : CProgramLogic) (bufr : AbsVal) (m : DynbufModel)
    (P : IProp L.Heap) (h : L.Heap) (ty : CTy)
    (hH : (@IProp.sep L.Heap L.sepAlg P (DynbufBuf L bufr m)) h) :
    PureEval.evalCast (.ptr ty) bufr = some bufr := by
  rcases hH with ⟨_, hB, _, _, _, hBuf⟩
  unfold DynbufBuf at hBuf
  split at hBuf
  · rcases hBuf with ⟨rfl, _⟩; rfl
  · rcases hBuf with ⟨_, _, rfl, _, _⟩; rfl

/-- Helper: unpack `DynbufBuf` when `0 < m.allc` into explicit `bBuf, tail` and flattened sep. -/
private theorem dynbufBuf_unpack_pos (L : CProgramLogic) (bufr : AbsVal) (m : DynbufModel)
    (P : IProp L.Heap) (h : L.Heap) (hpos : 0 < m.allc)
    (hH : (@IProp.sep L.Heap L.sepAlg P (DynbufBuf L bufr m)) h) :
    letI : SepAlg L.Heap := L.sepAlg
    ∃ (bBuf : Nat) (tail : List (Option UInt8)),
      bufr = .ptr bBuf 0 0 m.allc ∧
      tail.length = m.allc - m.data.length - 1 ∧
      (P ∗ (L.BlockOwned bBuf .libcHeap m.allc ∗
        L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ tail))) h := by
  letI : SepAlg L.Heap := L.sepAlg
  rcases hH with ⟨h1, h2, hc, rfl, hP, hBuf⟩
  unfold DynbufBuf at hBuf
  have hne : m.allc ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hBuf
  rcases hBuf with ⟨bBuf, tail, hEq, hLen, hOwned⟩
  exact ⟨bBuf, tail, hEq, hLen, h1, h2, hc, rfl, hP, hOwned⟩

/-- Helper: pack `DynbufBuf L .null m` when `m.allc = 0` from `P h`. -/
private theorem dynbufBuf_pack_zero (L : CProgramLogic) (m : DynbufModel) (P : IProp L.Heap)
    (h : L.Heap) (ha0 : m.allc = 0) (hP : P h) :
    (@IProp.sep L.Heap L.sepAlg P (DynbufBuf L .null m)) h := by
  letI : SepAlg L.Heap := L.sepAlg
  have hEmp : (P ∗ IProp.emp) h := IProp.sep_emp_right_inv P h hP
  refine IProp.sep_mono (IProp.entails_refl _) (fun h0 (h0e : IProp.emp h0) => ?_) h hEmp
  unfold DynbufBuf; simp [ha0]; exact ⟨trivial, h0e⟩

/-- Helper: pack `DynbufBuf L (.ptr bBuf 0 0 m.allc) m` when `0 < m.allc`. -/
private theorem dynbufBuf_pack_pos (L : CProgramLogic) (bBuf : Nat) (m : DynbufModel)
    (tail : List (Option UInt8)) (P : IProp L.Heap) (h : L.Heap)
    (hpos : 0 < m.allc) (htail : tail.length = m.allc - m.data.length - 1)
    (hH : (@IProp.sep L.Heap L.sepAlg P
      (@IProp.sep L.Heap L.sepAlg (L.BlockOwned bBuf .libcHeap m.allc)
        (L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ tail)))) h) :
    (@IProp.sep L.Heap L.sepAlg P (DynbufBuf L (.ptr bBuf 0 0 m.allc) m)) h := by
  letI : SepAlg L.Heap := L.sepAlg
  refine IProp.sep_mono (IProp.entails_refl _) (fun hb hOwned => ?_) h hH
  unfold DynbufBuf
  have hne : m.allc ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact ⟨bBuf, tail, rfl, htail, hOwned⟩

/-- Summary for `void curlx_dyn_free(struct dynbuf *s)`. -/
def dynFreeSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf")]
  retTy := .void
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg (args = [.ptr b off lo hi]) ∗
    (DynbufInv L tags b off lo hi m ∗ CurlFreeGlobal L tags)
  post _args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg (rv = .void) ∗
    (DynbufInv L tags b off lo hi (free m) ∗ CurlFreeGlobal L tags)

/-- Automated proof of `curlx_dyn_free` (`tu.fns[1]!`)! -/
theorem curlx_dyn_free_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_free"⟩ = some tu.fns[1]!)
    (hFreeNotFn : prog.findFn? ⟨none, "free"⟩ = none)
    (hTag : DynbufTagOk prog.tags) (hAlloc : AllocAxioms L) :
    L.FnValid prog ⟨none, "curlx_dyn_free"⟩ (dynFreeSummary L prog.tags b off lo hi m) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hLeng := hTag.hLeng; have hAllc := hTag.hAllc
  apply L.fnValid_of_wp_void_clean prog tu.fns[1]! _ ["s"] hFind rfl rfl (by decide) rfl rfl rfl
  intro args h hPre
  rcases hPre with ⟨h0, h12, hc0, rfl, ⟨rfl, rfl⟩, h1, h2, hc12, rfl, ⟨bufr, hwf, hoff, hlo, hhi, hF⟩, hG⟩
  rw [L.sepAlg.op_emp_left]
  have hComb : (DynbufFields L prog.tags b off lo hi (some bufr)
      (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
      DynbufBuf L bufr m ∗ CurlFreeGlobal L prog.tags) (L.sepAlg.op h1 h2) :=
    IProp.sep_assoc_l _ _ _ _ ⟨h1, h2, hc12, rfl, hF, hG⟩
  by_cases ha0 : m.allc = 0
  · have hEqNull : bufr = .null := by
      rcases hF with ⟨_, _, _, _, _, hBuf⟩; unfold DynbufBuf at hBuf; simp [ha0] at hBuf; exact hBuf.1
    subst hEqNull
    have hH0 : (DynbufFields L prog.tags b off lo hi (some .null)
        (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
        CurlFreeGlobal L prog.tags) (L.sepAlg.op h1 h2) := by
      rcases hComb with ⟨ha, hb, hca, heq, hFd, hb1, hb2, hcb, rfl, hBuf, hGl⟩
      unfold DynbufBuf at hBuf; simp only [ha0, ↓reduceIte] at hBuf
      rcases hBuf with ⟨_, rfl⟩
      rw [L.sepAlg.op_emp_left] at hca heq
      rw [heq]; exact ⟨ha, hb2, hca, rfl, hFd, hGl⟩
    unfold DynbufFields CurlFreeGlobal at hH0
    wp_auto
    apply L.wp_call_ext_framed prog tu.fns[1]! none _ ⟨none, "free"⟩ .void [.ptr .void] false _ []
      [.null] [] [] (freeSummary L 0 [])
      (L.ValidPtr (.ptr b off lo hi) ∗ L.PointsTo prog.tags b off (.ptr (.int .i8)) (some .null) ∗
       L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
       L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
       L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
       L.GlobalPointsTo prog.tags ⟨none, "Curl_cfree"⟩ cfreeTy (some (.fnPtr ⟨none, "free"⟩ cfreeTy)))
      _ _ _ _ hFreeNotFn (hAlloc.hFree 0 []) rfl rfl rfl (by wp_eval)
      (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr, AbsEnv.update, c_vc])
      rfl (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; rfl) (by intro _ h; cases h)
      (by intro _ hm; cases hm) (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
      (by
        have hFlat : (L.ValidPtr (.ptr b off lo hi) ∗
            L.PointsTo prog.tags b off (.ptr (.int .i8)) (some .null) ∗
            L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
            L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
            L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
            L.GlobalPointsTo prog.tags ⟨none, "Curl_cfree"⟩ cfreeTy
              (some (.fnPtr ⟨none, "free"⟩ cfreeTy))) (L.sepAlg.op h1 h2) := by
          sep_cancel
        have hEmp : (IProp.emp ∗ _) (L.sepAlg.op h1 h2) := IProp.sep_emp_left_inv _ _ hFlat
        exact IProp.sep_mono (fun _ he => Or.inl ⟨rfl, he⟩) (IProp.entails_refl _) _ hEmp)
    intro rv h0' hPost
    rcases hPost with ⟨hp, hr, hcp, rfl, ⟨_, rfl⟩, hRest⟩
    rw [L.sepAlg.op_emp_left]
    wp_auto
    have hPack : (DynbufFields L prog.tags b off lo hi (some .null) (some (.int .u64 0))
        (some (.int .u64 0)) (some (.int .u64 m.toobig)) ∗ CurlFreeGlobal L prog.tags) h' := by
      unfold DynbufFields CurlFreeGlobal; sep_cancel
    have hDyn : (DynbufInv L prog.tags b off lo hi (free m) ∗ CurlFreeGlobal L prog.tags) h' := by
      rcases hPack with ⟨hf, hg, hcfg, rfl, hFd, hGl⟩
      exact ⟨hf, hg, hcfg, rfl, ⟨.null, free_wf hwf, hoff, hlo, hhi, dynbufBuf_pack_zero L (free m) _ hf rfl hFd⟩, hGl⟩
    exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) h'
      (IProp.sep_emp_left_inv _ h' hDyn)
  · have hpos : 0 < m.allc := Nat.pos_of_ne_zero ha0
    obtain ⟨bBuf, tail, rfl, htail, hUnp⟩ := dynbufBuf_unpack_pos L bufr m _ h1 hpos hF
    have hFullLen : (m.data.map some ++ [some 0] ++ tail).length = m.allc := by
      have := hwf.2.2.2 hpos; simp [htail]; omega
    have hH0 : (DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 m.allc))
        (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
        L.BlockOwned bBuf .libcHeap m.allc ∗
        L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ tail) ∗
        CurlFreeGlobal L prog.tags) (L.sepAlg.op h1 h2) := by
      have hTmp : (DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 m.allc))
          (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
          ((L.BlockOwned bBuf .libcHeap m.allc ∗
            L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ tail)) ∗
           CurlFreeGlobal L prog.tags)) (L.sepAlg.op h1 h2) :=
        IProp.sep_assoc_l _ _ _ _ ⟨h1, h2, hc12, rfl, hUnp, hG⟩
      exact IProp.sep_mono (IProp.entails_refl _) (IProp.sep_assoc_l _ _ _) _ hTmp
    unfold DynbufFields CurlFreeGlobal at hH0
    wp_auto
    apply L.wp_call_ext_framed prog tu.fns[1]! none _ ⟨none, "free"⟩ .void [.ptr .void] false _ []
      [.ptr bBuf 0 0 m.allc] [] [] (freeSummary L m.allc (m.data.map some ++ [some 0] ++ tail))
      (L.ValidPtr (.ptr b off lo hi) ∗ L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
       L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
       L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
       L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
       L.GlobalPointsTo prog.tags ⟨none, "Curl_cfree"⟩ cfreeTy (some (.fnPtr ⟨none, "free"⟩ cfreeTy)))
      _ _ _ _ hFreeNotFn (hAlloc.hFree m.allc _) rfl rfl rfl (by wp_eval)
      (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr, AbsEnv.update, c_vc])
      rfl (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; rfl) (by intro _ h; cases h)
      (by intro _ hm; cases hm) (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
      (by
        have hSplit : ((L.BlockOwned bBuf .libcHeap m.allc ∗
            L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ tail)) ∗
            (L.ValidPtr (.ptr b off lo hi) ∗
             L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
             L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
             L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
             L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
             L.GlobalPointsTo prog.tags ⟨none, "Curl_cfree"⟩ cfreeTy
               (some (.fnPtr ⟨none, "free"⟩ cfreeTy)))) (L.sepAlg.op h1 h2) := by
          sep_cancel
        exact IProp.sep_mono (fun _ hblk => Or.inr ⟨bBuf, 0, m.allc, rfl, hFullLen, hblk⟩)
          (IProp.entails_refl _) _ hSplit)
    intro rv h0' hPost
    rcases hPost with ⟨hp, hr, hcp, rfl, ⟨_, rfl⟩, hRest⟩
    rw [L.sepAlg.op_emp_left]
    wp_auto
    have hPack : (DynbufFields L prog.tags b off lo hi (some .null) (some (.int .u64 0))
        (some (.int .u64 0)) (some (.int .u64 m.toobig)) ∗ CurlFreeGlobal L prog.tags) h' := by
      unfold DynbufFields CurlFreeGlobal; sep_cancel
    have hDyn : (DynbufInv L prog.tags b off lo hi (free m) ∗ CurlFreeGlobal L prog.tags) h' := by
      rcases hPack with ⟨hf, hg, hcfg, rfl, hFd, hGl⟩
      exact ⟨hf, hg, hcfg, rfl, ⟨.null, free_wf hwf, hoff, hlo, hhi, dynbufBuf_pack_zero L (free m) _ hf rfl hFd⟩, hGl⟩
    exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) h'
      (IProp.sep_emp_left_inv _ h' hDyn)

/-- Summary for `void curlx_dyn_reset(struct dynbuf *s)`. -/
def dynResetSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf")]
  retTy := .void
  variadic := false
  pre args h := args = [.ptr b off lo hi] ∧ DynbufInv L tags b off lo hi m h
  post _args rv h := rv = .void ∧ DynbufInv L tags b off lo hi (reset m) h

/-- Automated proof of `curlx_dyn_reset` (`tu.fns[3]!`)! -/
theorem curlx_dyn_reset_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_reset"⟩ = some tu.fns[3]!)
    (hTag : DynbufTagOk prog.tags) :
    L.FnValid prog ⟨none, "curlx_dyn_reset"⟩ (dynResetSummary L prog.tags b off lo hi m) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hLeng := hTag.hLeng
  apply L.fnValid_of_wp_void_clean prog tu.fns[3]! _ ["s"] hFind rfl rfl (by decide) rfl rfl rfl
  intro args h
  rintro ⟨rfl, bufr, hwf, hoff, hlo, hhi, hF⟩
  have hLenLt : (m.data.length : Int) < 2 ^ 64 := by have := m.len_le_toobig hwf; have := hwf.1; omega
  by_cases hlen0 : m.data.length = 0
  · have hEmpty : m.data = [] := List.eq_nil_of_length_eq_zero hlen0
    have hResetEq : reset m = m := by cases m; simp [reset] at hEmpty ⊢; exact hEmpty
    unfold DynbufFields at hF
    wp_auto
    refine ⟨rfl, bufr, reset_wf hwf, hoff, hlo, hhi, ?_⟩
    rw [hResetEq]
    unfold DynbufFields
    simpa [hlen0] using (by sep_cancel :
      ((L.ValidPtr (.ptr b off lo hi) ∗ L.PointsTo prog.tags b off (.ptr (.int .i8)) (some bufr) ∗
        L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 0)) ∗
        L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
        L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig))) ∗
       DynbufBuf L bufr m) h')
  · have ⟨hpos, hlenAllc⟩ := m.len_lt_allc_of_pos hwf (Nat.pos_of_ne_zero hlen0)
    obtain ⟨bBuf, tail, rfl, htail, hUnp⟩ := dynbufBuf_unpack_pos L bufr m _ h hpos hF
    have hFullLen : (m.data.map some ++ [some 0] ++ tail).length = m.allc := by simp [htail]; omega
    have hAllc63 : (m.allc : Int) < 2 ^ 63 := by have := hwf.1; have := hwf.2.1; omega
    unfold DynbufFields at hUnp
    wp_auto
    apply L.wp_store_byte_in_slice prog tu.fns[3]! _ .i8 _ bBuf .libcHeap 0 m.allc
      (m.data.map some ++ [some 0] ++ tail) (.int .i8 0) 0
      (L.ValidPtr (.ptr b off lo hi) ∗
       L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
       L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
       L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
       L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)))
      _ _ _ h (Or.inl rfl)
      (by simpa [Int.zero_add] using evalRichExpr_ptrAdd_byte prog.tags _ _ _ bBuf 0 m.allc 0 0 .i32
            rfl rfl (by omega) (by omega) (by omega) (by omega))
      rfl rfl (by omega) hFullLen (by sep_cancel)
    intro h1 hPost1
    wp_auto
    rename_i hFinH
    refine ⟨rfl, .ptr bBuf 0 0 m.allc, reset_wf hwf, hoff, hlo, hhi, ?_⟩
    let newTail := (m.data.map some ++ [some 0] ++ tail).drop 1
    have hNewTailLen : newTail.length = (reset m).allc - (reset m).data.length - 1 := by
      simp [newTail, reset, htail]; omega
    have hBsEq : (m.data.map some ++ [some 0] ++ tail).take 0 ++ [some (UInt8.ofNat (BitVec.ofInt 8 0).toNat)] ++
        (m.data.map some ++ [some 0] ++ tail).drop 1 =
        (reset m).data.map some ++ [some 0] ++ newTail := by
      simp [newTail, reset]
    rw [hBsEq] at hFinH
    refine dynbufBuf_pack_pos L bBuf (reset m) newTail _ h' hpos hNewTailLen ?_
    unfold DynbufFields; simp [reset]; sep_cancel

/-- Summary for `char *curlx_dyn_take(struct dynbuf *s, size_t *plen)`. -/
def dynTakeSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bP : Nat) (offP : Int) (loP hiP : Nat) (oldLen? : Option AbsVal) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf"), .ptr (.int .u64)]
  retTy := .ptr (.int .i8)
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (args = [.ptr b off lo hi, .ptr bP offP loP hiP] ∧
       0 ≤ offP ∧ loP ≤ offP.toNat ∧ offP.toNat + 8 ≤ hiP) ∗
    (DynbufInv L tags b off lo hi m ∗
      (L.ValidPtr (.ptr bP offP loP hiP) ∗ L.PointsTo tags bP offP (.int .u64) oldLen?))
  post _args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    DynbufInv L tags b off lo hi (free m) ∗
    (L.ValidPtr (.ptr bP offP loP hiP) ∗
     L.PointsTo tags bP offP (.int .u64) (some (.int .u64 m.data.length)) ∗
     DynbufBuf L rv m)

/-- Automated proof of `curlx_dyn_take` (`tu.fns[10]!`) — entire body crushed by one `wp_auto`! -/
theorem curlx_dyn_take_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bP : Nat) (offP : Int) (loP hiP : Nat) (oldLen? : Option AbsVal)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_take"⟩ = some tu.fns[10]!)
    (hTag : DynbufTagOk prog.tags) :
    L.FnValid prog ⟨none, "curlx_dyn_take"⟩
      (dynTakeSummary L prog.tags b off lo hi m bP offP loP hiP oldLen?) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hLeng := hTag.hLeng; have hAllc := hTag.hAllc
  apply L.fnValid_of_wp_clean prog tu.fns[10]! _ ["s", "plen"] hFind rfl (by decide) rfl rfl rfl
  intro args h hPre
  rcases hPre with ⟨h0, h12, hc0, rfl, ⟨⟨rfl, hoffP, hloP, hhiP⟩, rfl⟩, h1, h2, hc12, rfl,
    ⟨bufr, hwf, hoff, hlo, hhi, hF⟩, hPlen⟩
  rw [L.sepAlg.op_emp_left]
  have hBufrCast : PureEval.evalCast (.ptr (.int .i8)) bufr = some bufr :=
    dynbufBuf_cast_ptr L bufr m _ h1 (.int .i8) hF
  have hLenLt : (m.data.length : Int) < 2 ^ 64 := by have := m.len_le_toobig hwf; have := hwf.1; omega
  have hH0 : (DynbufFields L prog.tags b off lo hi (some bufr)
      (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
      DynbufBuf L bufr m ∗
      L.ValidPtr (.ptr bP offP loP hiP) ∗
      L.PointsTo prog.tags bP offP (.int .u64) oldLen?) (L.sepAlg.op h1 h2) :=
    IProp.sep_assoc_l _ _ _ _ ⟨h1, h2, hc12, rfl, hF, hPlen⟩
  unfold DynbufFields at hH0
  wp_auto
  have hSplit : (DynbufFields L prog.tags b off lo hi (some .null) (some (.int .u64 0))
      (some (.int .u64 0)) (some (.int .u64 m.toobig)) ∗
      (L.ValidPtr (.ptr bP offP loP hiP) ∗
       L.PointsTo prog.tags bP offP (.int .u64) (some (.int .u64 m.data.length)) ∗
       DynbufBuf L bufr m)) h' := by
    unfold DynbufFields; sep_cancel
  rcases hSplit with ⟨hf, hr, hcr, rfl, hFd, hRest⟩
  exact ⟨hf, hr, hcr, rfl, ⟨.null, free_wf hwf, hoff, hlo, hhi, dynbufBuf_pack_zero L (free m) _ hf rfl hFd⟩, hRest⟩

/-- Summary for `CURLcode curlx_dyn_setlen(struct dynbuf *s, size_t set)`.
Note the exact memory-safety precondition: `0 < m.allc ∨ m.data.length < set`
(matching upstream `curlx/dynbuf.c`: when `s->bufr == NULL` and `set == 0`, `s->bufr[0] = 0` would deref NULL). -/
def dynSetlenSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf"), .int .u64]
  retTy := .int .u32
  variadic := false
  pre args h :=
    ∃ set : Nat,
      args = [.ptr b off lo hi, .int .u64 set] ∧
      set < 2 ^ 64 ∧ (0 < m.allc ∨ m.data.length < set) ∧
      DynbufInv L tags b off lo hi m h
  post args rv h :=
    match args with
    | [_, .int .u64 set] =>
      if set.toNat > m.data.length then
        rv = .int .u32 curleBadFunctionArgument ∧ DynbufInv L tags b off lo hi m h
      else
        rv = .int .u32 curleOk ∧ DynbufInv L tags b off lo hi (setlen m set.toNat) h
    | _ => False

/-- Automated proof of `curlx_dyn_setlen` (`tu.fns[13]!`)! -/
theorem curlx_dyn_setlen_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_setlen"⟩ = some tu.fns[13]!)
    (hTag : DynbufTagOk prog.tags) :
    L.FnValid prog ⟨none, "curlx_dyn_setlen"⟩ (dynSetlenSummary L prog.tags b off lo hi m) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hLeng := hTag.hLeng
  apply L.fnValid_of_wp_clean prog tu.fns[13]! _ ["s", "set"] hFind rfl (by decide) rfl rfl rfl
  intro args h
  rintro ⟨set, rfl, hset64, hSafe, bufr, hwf, hoff, hlo, hhi, hF⟩
  have hLenLt : (m.data.length : Int) < 2 ^ 64 := by have := m.len_le_toobig hwf; have := hwf.1; omega
  have hSetLt : (set : Int) < 2 ^ 64 := by omega
  have hF0 := hF
  unfold DynbufFields at hF
  wp_auto
  by_cases hgt : (set : Int) > (m.data.length : Int)
  · wp_auto
    have hgtN : set > m.data.length := by omega
    simp only [dynSetlenSummary, Int.toNat_natCast, hgtN, ↓reduceIte]
    exact ⟨rfl, bufr, hwf, hoff, hlo, hhi, hF0⟩
  · have hle : set ≤ m.data.length := by omega
    have hpos : 0 < m.allc := by rcases hSafe with hp | hlt; exact hp; omega
    have hlenAllc := hwf.2.2.2 hpos
    obtain ⟨bBuf, tail, rfl, htail, hUnp⟩ := dynbufBuf_unpack_pos L bufr m _ h hpos hF0
    have hFullLen : (m.data.map some ++ [some 0] ++ tail).length = m.allc := by simp [htail]; omega
    have hAllc63 : (m.allc : Int) < 2 ^ 63 := by have := hwf.1; have := hwf.2.1; omega
    unfold DynbufFields at hUnp
    clear hF
    wp_auto
    apply L.wp_store_byte_in_slice prog tu.fns[13]! _ .i8 _ bBuf .libcHeap set m.allc
      (m.data.map some ++ [some 0] ++ tail) (.int .i8 0) 0
      (L.ValidPtr (.ptr b off lo hi) ∗
       L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
       L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 set)) ∗
       L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
       L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)))
      _ _ _ h' (Or.inl rfl)
      (by simpa [Int.zero_add] using evalRichExpr_ptrAdd_byte prog.tags _ _ _ bBuf 0 m.allc 0 set .u64
            rfl rfl (by omega) (by omega) (by omega) (by omega))
      rfl rfl (by omega) hFullLen (by sep_cancel)
    intro h2 hPost2
    wp_auto
    have hnotGt : ¬ (set > m.data.length) := by omega
    simp only [dynSetlenSummary, Int.toNat_natCast, hnotGt, ↓reduceIte]
    refine ⟨rfl, .ptr bBuf 0 0 m.allc, setlen_wf hwf hle, hoff, hlo, hhi, ?_⟩
    let newTail := (m.data.map some ++ [some 0] ++ tail).drop (set + 1)
    have hNewTailLen : newTail.length = (setlen m set).allc - (setlen m set).data.length - 1 := by
      simp [newTail, setlen, htail, Nat.min_eq_left hle]; omega
    have hTakeEq : (m.data.map some ++ [some 0] ++ tail).take set = (m.data.take set).map some := by
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.map_take]
    have hBsEq : (m.data.map some ++ [some 0] ++ tail).take set ++
        [some (UInt8.ofNat (BitVec.ofInt 8 0).toNat)] ++
        (m.data.map some ++ [some 0] ++ tail).drop (set + 1) =
        (setlen m set).data.map some ++ [some 0] ++ newTail := by
      rw [hTakeEq]; rfl
    rw [hBsEq] at hPost2
    refine dynbufBuf_pack_pos L bBuf (setlen m set) newTail _ h2 hpos hNewTailLen ?_
    have hLenSet : (setlen m set).data.length = set := by simp [setlen, Nat.min_eq_left hle]
    rw [hLenSet]
    unfold DynbufFields; dsimp only [setlen] at *; sep_cancel

/-- Summary for `CURLcode curlx_dyn_tail(struct dynbuf *s, size_t trail)`. -/
def dynTailSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf"), .int .u64]
  retTy := .int .u32
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg (∃ trail : Nat, args = [.ptr b off lo hi, .int .u64 trail] ∧ trail < 2 ^ 64) ∗
    (L.StackFuel 1 ∗ DynbufInv L tags b off lo hi m)
  post args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    match args with
    | [_, .int .u64 trail] =>
      if trail.toNat > m.data.length then
        @IProp.pure L.Heap L.sepAlg (rv = .int .u32 curleBadFunctionArgument) ∗
        (L.StackFuel 1 ∗ DynbufInv L tags b off lo hi m)
      else
        @IProp.pure L.Heap L.sepAlg (rv = .int .u32 curleOk) ∗
        (L.StackFuel 1 ∗ DynbufInv L tags b off lo hi (tail m trail.toNat))
    | _ => fun _ => False

/-- Automated proof of `curlx_dyn_tail` (`tu.fns[4]!`)! -/
theorem curlx_dyn_tail_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_tail"⟩ = some tu.fns[4]!)
    (hReset : L.FnValid prog ⟨none, "curlx_dyn_reset"⟩ (dynResetSummary L prog.tags b off lo hi m))
    (hMemmoveNotFn : prog.findFn? ⟨none, "memmove"⟩ = none)
    (hTag : DynbufTagOk prog.tags) (hMem : MemStrAxioms L) :
    L.FnValid prog ⟨none, "curlx_dyn_tail"⟩ (dynTailSummary L prog.tags b off lo hi m) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hLeng := hTag.hLeng
  apply L.fnValid_of_wp_clean prog tu.fns[4]! _ ["s", "trail"] hFind rfl (by decide) rfl rfl rfl
  intro args h hPre
  rcases hPre with ⟨h0, h12, hc0, rfl, ⟨⟨trail, rfl, htrail64⟩, rfl⟩, hSf, hDyn, hcSD, rfl, hFuel,
    ⟨bufr, hwf, hoff, hlo, hhi, hF⟩⟩
  rw [L.sepAlg.op_emp_left]
  have hLenLt : (m.data.length : Int) < 2 ^ 64 := by have := m.len_le_toobig hwf; have := hwf.1; omega
  have hTrailLt : (trail : Int) < 2 ^ 64 := by omega
  have hSD : (L.StackFuel 1 ∗
      (DynbufFields L prog.tags b off lo hi (some bufr)
        (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
       DynbufBuf L bufr m)) (L.sepAlg.op hSf hDyn) := ⟨hSf, hDyn, hcSD, rfl, hFuel, hF⟩
  have hSD0 := hSD
  unfold DynbufFields at hSD
  wp_auto
  -- Branch 1: trail > s->leng -> return CURLE_BAD_FUNCTION_ARGUMENT
  by_cases hgt : (trail : Int) > (m.data.length : Int)
  · wp_auto
    have hgtN : trail > m.data.length := by omega
    simp only [dynTailSummary, Int.toNat_natCast, hgtN, ↓reduceIte]
    have hRes : (L.StackFuel 1 ∗ DynbufInv L prog.tags b off lo hi m) (L.sepAlg.op hSf hDyn) :=
      ⟨hSf, hDyn, hcSD, rfl, hFuel, ⟨bufr, hwf, hoff, hlo, hhi, hF⟩⟩
    exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) _
      (IProp.sep_emp_left_inv _ _ hRes)
  -- Branch 2: trail == s->leng -> return CURLE_OK
  · wp_auto
    by_cases heq : trail = m.data.length
    · wp_auto
      have hnotGt : ¬ (trail > m.data.length) := by omega
      have hTailEq : tail m trail = m := by cases m; simp [tail] at heq ⊢; simp [heq]
      simp only [dynTailSummary, Int.toNat_natCast, hnotGt, ↓reduceIte, hTailEq]
      have hRes : (L.StackFuel 1 ∗ DynbufInv L prog.tags b off lo hi m) (L.sepAlg.op hSf hDyn) :=
        ⟨hSf, hDyn, hcSD, rfl, hFuel, ⟨bufr, hwf, hoff, hlo, hhi, hF⟩⟩
      exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) _
        (IProp.sep_emp_left_inv _ _ hRes)
    -- Branch 3: !trail -> curlx_dyn_reset(s); return CURLE_OK
    · wp_auto
      by_cases htr0 : trail = 0
      · subst htr0
        wp_auto
        apply L.wp_call_internal_framed prog tu.fns[4]! none _ ⟨none, "curlx_dyn_reset"⟩
          .void [.ptr (.structTy "dynbuf")] false _ [] [.ptr b off lo hi] [] []
          (dynResetSummary L prog.tags b off lo hi m) IProp.emp
          _ _ _ _ hReset rfl rfl rfl rfl
          (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
                AbsEnv.ofParams, AbsEnv.update, String.reduceEq, beq_iff_eq])
          rfl (fun _ => rfl)
          (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; rfl)
          (by intro _ h; cases h) (by intro _ hm; cases hm) (by intro _ _ hm; cases hm)
          (by intro _ _ hm; cases hm)
          (by
            have h1 : (L.StackFuel 1 ∗ (dynResetSummary L prog.tags b off lo hi m).pre [.ptr b off lo hi])
                (L.sepAlg.op hSf hDyn) :=
              ⟨hSf, hDyn, hcSD, rfl, hFuel, ⟨rfl, bufr, hwf, hoff, hlo, hhi, hF⟩⟩
            exact IProp.sep_mono (IProp.entails_refl _) (IProp.sep_emp_right_inv _) _ h1)
        intro rv h1 hPost1
        wp_auto
        have hnotGt : ¬ (0 > m.data.length) := by omega
        have hTail0 : tail m 0 = reset m := by cases m; simp [tail, reset]
        simp only [dynTailSummary, Int.toNat_natCast, hnotGt, ↓reduceIte, hTail0]
        have hRes : (L.StackFuel 1 ∗ DynbufInv L prog.tags b off lo hi (reset m)) h1 := by
          rcases hPost1 with ⟨hs, hr, hcsr, rfl, hFl, hp, he, hcpe, rfl, ⟨_, hInv⟩, hEmp⟩
          have hEmpEq : he = L.sepAlg.emp := hEmp
          rw [hEmpEq, L.sepAlg.op_emp_right] at hcsr ⊢
          exact ⟨hs, hp, hcsr, rfl, hFl, hInv⟩
        exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) h1
          (IProp.sep_emp_left_inv _ h1 hRes)
      -- Branch 4: 0 < trail < m.data.length -> memmove + s->leng = trail + s->bufr[trail] = 0
      · have hlt : trail < m.data.length := by omega
        have htrPos : 0 < trail := Nat.pos_of_ne_zero htr0
        have ⟨hpos, hlenAllc⟩ := m.len_lt_allc_of_pos hwf (by omega)
        obtain ⟨bBuf, bTail, rfl, htailLen, hUnp⟩ := dynbufBuf_unpack_pos L bufr m _ hDyn hpos hF
        have hFullLen : (m.data.map some ++ [some 0] ++ bTail).length = m.allc := by simp [htailLen]; omega
        have hAllc63 : (m.allc : Int) < 2 ^ 63 := by have := hwf.1; have := hwf.2.1; omega
        have hSD4 : (L.StackFuel 1 ∗
            (DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 m.allc))
              (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
             L.BlockOwned bBuf .libcHeap m.allc ∗
             L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ bTail))) (L.sepAlg.op hSf hDyn) :=
          ⟨hSf, hDyn, hcSD, rfl, hFuel, hUnp⟩
        unfold DynbufFields at hSD4
        clear hSD hSD0
        wp_auto
        -- Call external `memmove(s->bufr + 0, s->bufr + (leng - trail), trail)`
        let fullBs := m.data.map some ++ [some 0] ++ bTail
        let mmSum := memmoveSummary L bBuf m.allc 0 fullBs (L.BlockOwned bBuf .libcHeap m.allc)
          0 ((m.data.length : Int) - (trail : Int)) trail
        have hMmValid : L.ExtValid "memmove" mmSum :=
          hMem.hMemmove bBuf m.allc 0 fullBs (L.BlockOwned bBuf .libcHeap m.allc)
            0 ((m.data.length : Int) - (trail : Int)) trail
            (fun hM hOwn => L.blockOwned_writable bBuf .libcHeap m.allc hM hOwn)
        have hLiveBuf : L.LivePtr (.ptr bBuf 0 0 m.allc) (L.sepAlg.op hSf hDyn) := by
          have hOwnSep : (L.BlockOwned bBuf .libcHeap m.allc ∗ fun _ => True) (L.sepAlg.op hSf hDyn) := by
            sep_cancel
          rcases hOwnSep with ⟨hb, hr, hc, heqH, hOwn, _⟩
          rw [heqH]
          exact L.readable_livePtr bBuf m.allc 0 0 m.allc (by omega) (by omega) (by omega) (by omega) _
            (L.writable_readable bBuf m.allc _ (L.writable_mono_left bBuf m.allc hb hr hc
              (L.blockOwned_writable bBuf .libcHeap m.allc hb hOwn)))
        have hPtr0 : PureEval.evalPtrAdd prog.tags (.ptr bBuf 0 0 m.allc) (.int .i8) 0 =
            some (.ptr bBuf 0 0 m.allc) := by
          simpa [Int.zero_add] using
            evalPtrAdd_byte prog.tags (b := bBuf) (lo := 0) (hi := m.allc) (off := 0) (idx := 0)
              (by omega) (by omega) (by omega) (by omega)
        have hPtrSub : PureEval.evalPtrAdd prog.tags (.ptr bBuf 0 0 m.allc) (.int .i8)
            ((m.data.length : Int) - (trail : Int)) =
            some (.ptr bBuf ((m.data.length : Int) - (trail : Int)) 0 m.allc) := by
          simpa [Int.zero_add] using
            evalPtrAdd_byte prog.tags (b := bBuf) (lo := 0) (hi := m.allc) (off := 0)
              (idx := (m.data.length : Int) - (trail : Int))
              (by omega) (by omega) (by omega) (by omega)
        have hSubBin : PureEval.evalIntBin .sub (.int .u64 m.data.length) (.int .u64 trail) =
            some (.int .u64 ((m.data.length : Int) - (trail : Int))) :=
          evalIntBin_u64_sub (by omega) (by omega) (by omega) (by omega) (by omega)
        apply L.wp_call_ext_framed prog tu.fns[4]! (some "__t5") _ ⟨none, "memmove"⟩
          (.ptr .void) [.ptr .void, .ptr (.const_ .void), .int .u64] false _ []
          [.ptr bBuf 0 0 m.allc, .ptr bBuf ((m.data.length : Int) - (trail : Int)) 0 m.allc, .int .u64 trail]
          [.ptr bBuf 0 0 m.allc, .ptr bBuf 0 0 m.allc] [] mmSum
          (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
           L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
           L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
           L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
           L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)))
          _ _ _ _ hMemmoveNotFn hMmValid rfl rfl rfl rfl
          (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
                AbsEnv.ofParams, AbsEnv.update, String.reduceEq, beq_iff_eq,
                PureEval.asInt?, hSubBin, hPtr0, hPtrSub, c_vc])
          rfl
          (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · rfl
              · exact evalCast_u64_of_bounds (by omega) (by omega))
          (by intro d hd rv h' hP; cases hd
              rcases hP with ⟨_, _, _, _, ⟨hHd, _⟩, _⟩
              simp at hHd; subst hHd; rfl)
          (by intro p hp; simp at hp; subst hp; exact hLiveBuf)
          (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
          (by
            have hSub : ((L.BlockOwned bBuf .libcHeap m.allc ∗ L.ByteSlice bBuf 0 fullBs) ∗
                (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
                 L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
                 L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
                 L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
                 L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig))))
                (L.sepAlg.op hSf hDyn) := by
              sep_cancel
            refine IProp.sep_mono (fun hB hBB => ?_) (IProp.entails_refl _) _ hSub
            refine IProp.sep_mono (fun _ (he : IProp.emp _) => ?_) (IProp.entails_refl _) hB
              (IProp.sep_emp_left_inv _ hB hBB)
            exact ⟨⟨0, m.allc, 0, m.allc, rfl, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega,
              by simp [fullBs, htailLen]; omega,
              by simp [fullBs, htailLen]; omega⟩, he⟩)
        intro rv h1 hPost1
        rcases hPost1 with ⟨hp, hr, hcp, rfl, ⟨_, _, _, hEqP, ⟨_, rfl⟩, hMoved⟩, hRest⟩
        rw [L.sepAlg.op_emp_left] at hEqP; subst hEqP
        have hState1 : ((L.BlockOwned bBuf .libcHeap m.allc ∗
            L.ByteSlice bBuf 0
              (spliceOptBytes fullBs ((0 : Int) - 0).toNat
                ((fullBs.drop (((m.data.length : Int) - (trail : Int)) - 0).toNat).take trail))) ∗
            (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
             L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
             L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
             L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
             L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig))))
            (L.sepAlg.op hp hr) := ⟨hp, hr, hcp, rfl, hMoved, hRest⟩
        wp_auto
        let movedBs := spliceOptBytes fullBs ((0 : Int) - 0).toNat
          ((fullBs.drop (((m.data.length : Int) - (trail : Int)) - 0).toNat).take trail)
        have hMovedLen : movedBs.length = m.allc := by
          simp [movedBs, spliceOptBytes, fullBs, htailLen]; omega
        apply L.wp_store_byte_in_slice prog tu.fns[4]! _ .i8 _ bBuf .libcHeap trail m.allc
          movedBs (.int .i8 0) 0
          (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
           L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
           L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 trail)) ∗
           L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
           L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)))
          _ _ _ h' (Or.inl rfl)
          (by simpa [Int.zero_add] using evalRichExpr_ptrAdd_byte prog.tags _ _ _ bBuf 0 m.allc 0 trail .u64
                rfl rfl (by omega) (by omega) (by omega) (by omega))
          rfl rfl (by omega) hMovedLen (by sep_cancel)
        intro h2 hPost2
        wp_auto
        have hnotGt : ¬ (trail > m.data.length) := by omega
        simp only [dynTailSummary, Int.toNat_natCast, hnotGt, ↓reduceIte]
        have hDropEq : (fullBs.drop (((m.data.length : Int) - (trail : Int)) - 0).toNat).take trail =
            (m.data.drop (m.data.length - trail)).map some := by
          have hIdxEq : (((m.data.length : Int) - (trail : Int)) - 0).toNat = m.data.length - trail := by omega
          rw [hIdxEq]
          simp only [fullBs, List.append_assoc]
          rw [List.drop_append_of_le_length (by simp),
              List.take_append_of_le_length (by simp; omega),
              List.map_drop, List.take_of_length_le (by simp; omega)]
        have hTakeMoved : movedBs.take trail = (m.data.drop (m.data.length - trail)).map some := by
          simp only [movedBs, spliceOptBytes, Int.sub_self, Int.toNat_zero, List.take_zero, List.nil_append]
          rw [hDropEq, List.take_append_of_le_length (by simp; omega)]
          exact List.take_of_length_le (by simp; omega)
        let newTail := movedBs.drop (trail + 1)
        have hNewTailLen : newTail.length = (tail m trail).allc - (tail m trail).data.length - 1 := by
          simp [newTail, tail, hMovedLen]; omega
        have hBsEq : movedBs.take trail ++ [some (UInt8.ofNat (BitVec.ofInt 8 0).toNat)] ++
            movedBs.drop (trail + 1) = (tail m trail).data.map some ++ [some 0] ++ newTail := by
          rw [hTakeMoved]; rfl
        rw [hBsEq] at hPost2
        have hSplitFin : (L.StackFuel 1 ∗
            (DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 m.allc))
              (some (.int .u64 (tail m trail).data.length))
              (some (.int .u64 (tail m trail).allc))
              (some (.int .u64 (tail m trail).toobig)) ∗
             (L.BlockOwned bBuf .libcHeap (tail m trail).allc ∗
              L.ByteSlice bBuf 0 ((tail m trail).data.map some ++ [some 0] ++ newTail)))) h2 := by
          have hLenT : (tail m trail).data.length = trail := by simp [tail]; omega
          rw [hLenT]
          unfold DynbufFields; dsimp only [tail] at *; sep_cancel
        have hRes : (L.StackFuel 1 ∗ DynbufInv L prog.tags b off lo hi (tail m trail)) h2 := by
          refine IProp.sep_mono (IProp.entails_refl _) (fun hD hDD => ?_) h2 hSplitFin
          exact ⟨.ptr bBuf 0 0 m.allc, tail_wf hwf (by omega), hoff, hlo, hhi,
            dynbufBuf_pack_pos L bBuf (tail m trail) newTail _ hD hpos hNewTailLen hDD⟩
        exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) h2
          (IProp.sep_emp_left_inv _ h2 hRes)

/-! ### `dyn_nappend`, `curlx_dyn_addn`, `curlx_dyn_add` -/

/-- Shared post-`dyn_nappend` / `curlx_dyn_addn` resource assertion (preserving `Curl_cfree`,
`Curl_crealloc`, and caller source slice). -/
def DynAppendPost (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (add : List UInt8)
    (fuel : Nat) (rv : AbsVal) : IProp L.Heap :=
  letI : SepAlg L.Heap := L.sepAlg
  let common : IProp L.Heap :=
    L.StackFuel fuel ∗ CurlFreeGlobal L tags ∗ CurlReallocGlobal L tags ∗
    (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))
  if m.data.length + add.length + 1 > m.toobig then
    @IProp.pure L.Heap L.sepAlg (rv = .int .u32 curleTooLarge) ∗
      (DynbufInv L tags b off lo hi (free m) ∗ common)
  else
    fun h =>
      (@IProp.pure L.Heap L.sepAlg (rv = .int .u32 curleOutOfMemory) ∗
        (DynbufInv L tags b off lo hi (free m) ∗ common)) h ∨
      (@IProp.pure L.Heap L.sepAlg (rv = .int .u32 curleOk) ∗
        (DynbufInv L tags b off lo hi (appendOk m add) ∗ common)) h

/-- Summary for `static CURLcode dyn_nappend(struct dynbuf *s, const unsigned char *mem, size_t len)`. -/
def dynNappendSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf"), .ptr (.const_ (.int .u8)), .int .u64]
  retTy := .int .u32
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (args = [.ptr b off lo hi, .ptr bSrc offSrc loSrc hiSrc, .int .u64 add.length] ∧
       add.length < 2 ^ 62 ∧
       0 ≤ offSrc ∧ loSrc ≤ offSrc.toNat ∧ offSrc.toNat + add.length ≤ hiSrc ∧ hiSrc ≤ szSrc) ∗
    (L.StackFuel 1 ∗ DynbufInv L tags b off lo hi m ∗ CurlFreeGlobal L tags ∗
     CurlReallocGlobal L tags ∗
     (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))
  post _args rv :=
    DynAppendPost L tags b off lo hi m bSrc szSrc wSrc offSrc add 1 rv

private abbrev dynNappendMemcpyStmt : Stmt :=
  .ifElse (.var "len" (.int .u64))
    (.seq
      (.load "__t18" (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "bufr") (.ptr (.int .i8)))
      (.call (some "__t19")
        (.addrOfFn ⟨none, "memcpy"⟩ (.ptr .void) [.ptr .void, .ptr (.const_ .void), .int .u64] false)
        [.cast (.ptr .void) (.ptrAdd (.var "__t18" (.ptr (.int .i8))) (.int .i8) (.var "idx" (.int .u64))),
         .cast (.ptr (.const_ .void)) (.var "mem" (.ptr (.const_ (.int .u8)))),
         .var "len" (.int .u64)]))
    .skip

private abbrev dynNappendZeroStmt : Stmt :=
  .seq
    (.seq
      (.setLocal "__t20" (.binary .add (.var "idx" (.int .u64)) (.var "len" (.int .u64)) (.int .u64)))
      (.store (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "leng") (.int .u64) (.var "__t20" (.int .u64))))
    (.seq
      (.seq
        (.load "__t21" (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "bufr") (.ptr (.int .i8)))
        (.seq
          (.load "__t22" (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "leng") (.int .u64))
          (.seq
            (.setLocal "__t23" (.cast (.int .i8) (.intLit .i32 0)))
            (.store (.ptrAdd (.var "__t21" (.ptr (.int .i8))) (.int .i8) (.var "__t22" (.int .u64)))
              (.int .i8) (.var "__t23" (.int .i8))))))
      (.returnStmt (some (.cast (.int .u32) (.intLit .i32 0)))))

private abbrev dynNappendFinishStmt : Stmt :=
  .seq dynNappendMemcpyStmt dynNappendZeroStmt

private abbrev dynNappendReallocIfStmt : Stmt :=
  .ifElse (.binary .ne (.var "a" (.int .u64)) (.var "__t12" (.int .u64)) (.int .i32))
    (.scope [⟨"p", .ptr .void, false⟩]
      (.seq
        (.seq
          (.load "__t13" (.addrOfGlobal ⟨none, "Curl_crealloc"⟩ creallocTy) creallocTy)
          (.seq
            (.load "__t14" (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "bufr") (.ptr (.int .i8)))
            (.seq
              (.call (some "__t15") (.var "__t13" creallocTy)
                [.cast (.ptr .void) (.var "__t14" (.ptr (.int .i8))), .var "a" (.int .u64)])
              (.setLocal "p" (.var "__t15" (.ptr .void))))))
        (.seq
          (.ifElse (.unary .logNot (.var "p" (.ptr .void)) (.int .i32))
            (.seq
              (.call none (.addrOfFn ⟨none, "curlx_dyn_free"⟩ .void [.ptr (.structTy "dynbuf")] false)
                [.var "s" (.ptr (.structTy "dynbuf"))])
              (.returnStmt (some (.cast (.int .u32) (.intLit .i32 27)))))
            .skip)
          (.seq
            (.seq
              (.setLocal "__t16" (.cast (.ptr (.int .i8)) (.var "p" (.ptr .void))))
              (.store (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "bufr") (.ptr (.int .i8))
                (.var "__t16" (.ptr (.int .i8)))))
            (.seq
              (.setLocal "__t17" (.var "a" (.int .u64)))
              (.store (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "allc") (.int .u64)
                (.var "__t17" (.int .u64))))))))
    .skip

/-- Shared finish lemma for `dyn_nappend`: after buffer capacity `cap = nextCap ...` is ready
in block `bBuf` with prefix `m.data.map some`, copies `add` (if nonempty), updates `s->leng`,
writes trailing NUL `s->bufr[s->leng] = 0`, and returns `CURLE_OK`. -/
private theorem dyn_nappend_finish_wp (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8) (bBuf cap : Nat) (restBs : List (Option UInt8))
    (env : AbsEnv) (h : L.Heap)
    (hCapEq : cap = nextCap m.allc (m.data.length + add.length + 1) m.toobig)
    (hMemcpyNotFn : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hTag : DynbufTagOk prog.tags) (hMem : MemStrAxioms L)
    (hwf : m.wf) (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + 32 ≤ hi)
    (hfitLe : m.data.length + add.length + 1 ≤ m.toobig)
    (hOffSrc : 0 ≤ offSrc) (hLoSrc : loSrc ≤ offSrc.toNat)
    (hHiSrc : offSrc.toNat + add.length ≤ hiSrc) (hSzSrc : hiSrc ≤ szSrc)
    (hS : env "s" = some (.ptr b off lo hi))
    (hMemE : env "mem" = some (.ptr bSrc offSrc loSrc hiSrc))
    (hLenE : env "len" = some (.int .u64 add.length))
    (hIdxE : env "idx" = some (.int .u64 m.data.length))
    (hRestLen : restBs.length = cap - m.data.length)
    (hH : letI : SepAlg L.Heap := L.sepAlg
          (L.StackFuel 1 ∗
           DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 cap))
             (some (.int .u64 m.data.length))
             (some (.int .u64 cap))
             (some (.int .u64 m.toobig)) ∗
           L.BlockOwned bBuf .libcHeap cap ∗
           L.ByteSlice bBuf 0 (m.data.map some ++ restBs) ∗
           CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
           L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) h) :
    L.wp prog tu.fns[2]! dynNappendMemcpyStmt
      (L.wp prog tu.fns[2]! dynNappendZeroStmt (fun _ _ => False)
        (DynAppendPost L prog.tags b off lo hi m bSrc szSrc wSrc offSrc add 1))
      (DynAppendPost L prog.tags b off lo hi m bSrc szSrc wSrc offSrc add 1) env h := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hLeng := hTag.hLeng
  have hnc : m.data.length + add.length + 1 ≤ cap ∧ cap ≤ m.toobig ∧ 0 < cap := by
    rw [hCapEq]
    exact nextCap_bounds (allc := m.allc) (by omega : 0 < m.data.length + add.length + 1) hfitLe
  have hCapPos : 0 < cap := hnc.2.2
  have hCapLe : cap ≤ m.toobig := hnc.2.1
  have hFitCap : m.data.length + add.length + 1 ≤ cap := hnc.1
  have hCap63 : (cap : Int) < 2 ^ 63 := by have := hwf.1; omega
  have hLenLt : (m.data.length : Int) < 2 ^ 64 := by have := hwf.1; omega
  have hAddLt : (add.length : Int) < 2 ^ 64 := by have := hwf.1; omega
  have hSumLt : (m.data.length : Int) + (add.length : Int) < 2 ^ 64 := by have := hwf.1; omega
  -- Helper closing `s->leng = idx + len; s->bufr[s->leng] = 0; return 0;` once `ByteSlice` starts with `(m.data ++ add).map some`
  have hCloseTail : ∀ (env1 : AbsEnv) (h1 : L.Heap) (tailBs : List (Option UInt8)),
      env1 "s" = some (.ptr b off lo hi) →
      env1 "idx" = some (.int .u64 m.data.length) →
      env1 "len" = some (.int .u64 add.length) →
      tailBs.length = cap - (m.data.length + add.length) →
      (L.StackFuel 1 ∗
       DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 cap))
         (some (.int .u64 m.data.length)) (some (.int .u64 cap)) (some (.int .u64 m.toobig)) ∗
       L.BlockOwned bBuf .libcHeap cap ∗
       L.ByteSlice bBuf 0 ((m.data ++ add).map some ++ tailBs) ∗
       CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
       L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) h1 →
      L.wp prog tu.fns[2]!
        (.seq
          (.seq
            (.setLocal "__t20" (.binary .add (.var "idx" (.int .u64)) (.var "len" (.int .u64)) (.int .u64)))
            (.store (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "leng") (.int .u64) (.var "__t20" (.int .u64))))
          (.seq
            (.seq
              (.load "__t21" (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "bufr") (.ptr (.int .i8)))
              (.seq
                (.load "__t22" (.fieldAddr (.var "s" (.ptr (.structTy "dynbuf"))) "dynbuf" "leng") (.int .u64))
                (.seq
                  (.setLocal "__t23" (.cast (.int .i8) (.intLit .i32 0)))
                  (.store (.ptrAdd (.var "__t21" (.ptr (.int .i8))) (.int .i8) (.var "__t22" (.int .u64)))
                    (.int .i8) (.var "__t23" (.int .i8))))))
            (.returnStmt (some (.cast (.int .u32) (.intLit .i32 0))))))
        (fun _ _ => False) (DynAppendPost L prog.tags b off lo hi m bSrc szSrc wSrc offSrc add 1) env1 h1 := by
    intro env1 h1 tailBs hS1 hIdx1 hLen1 hTailBsLen hH1
    have hFullLen1 : ((m.data ++ add).map some ++ tailBs).length = cap := by simp [hTailBsLen]; omega
    unfold DynbufFields at hH1
    wp_auto
    apply L.wp_store_byte_in_slice prog tu.fns[2]! _ .i8 _ bBuf .libcHeap
      (m.data.length + add.length) cap ((m.data ++ add).map some ++ tailBs) (.int .i8 0) 0
      (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
       L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
       L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 ((m.data.length : Int) + (add.length : Int)))) ∗
       L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
       L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
       CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
       L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))
      _ _ _ h' (Or.inl rfl)
      (by
        have hIdxCast : ((m.data.length + add.length : Nat) : Int) = (m.data.length : Int) + (add.length : Int) := by omega
        simpa [Int.zero_add, hIdxCast] using
          evalRichExpr_ptrAdd_byte prog.tags _ _ _ bBuf 0 cap 0
            ((m.data.length : Int) + (add.length : Int)) .u64
            rfl rfl (by omega) (by omega) (by omega) (by omega))
      rfl rfl (by omega) hFullLen1 (by sep_cancel)
    intro h2 hPost2
    wp_auto
    unfold DynAppendPost
    have hNotTooBig : ¬ (m.data.length + add.length + 1 > m.toobig) := by omega
    simp only [hNotTooBig, ↓reduceIte]
    right
    let finalTail := ((m.data ++ add).map some ++ tailBs).drop (m.data.length + add.length + 1)
    have hAllcEq : (appendOk m add).allc = cap := by simp [appendOk, hCapEq]
    have hFinalTailLen : finalTail.length = (appendOk m add).allc - (appendOk m add).data.length - 1 := by
      rw [hAllcEq]; simp [finalTail, appendOk, hTailBsLen]; omega
    have hTakeEq : ((m.data ++ add).map some ++ tailBs).take (m.data.length + add.length) =
        (m.data ++ add).map some := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hBsEq : ((m.data ++ add).map some ++ tailBs).take (m.data.length + add.length) ++
        [some (UInt8.ofNat (BitVec.ofInt 8 0).toNat)] ++
        ((m.data ++ add).map some ++ tailBs).drop (m.data.length + add.length + 1) =
        (appendOk m add).data.map some ++ [some 0] ++ finalTail := by
      rw [hTakeEq]; rfl
    rw [hBsEq] at hPost2
    have hSplitFin :
        ((DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 (appendOk m add).allc))
            (some (.int .u64 (appendOk m add).data.length))
            (some (.int .u64 (appendOk m add).allc))
            (some (.int .u64 (appendOk m add).toobig)) ∗
          (L.BlockOwned bBuf .libcHeap (appendOk m add).allc ∗
           L.ByteSlice bBuf 0 ((appendOk m add).data.map some ++ [some 0] ++ finalTail))) ∗
         (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
          (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))) h2 := by
      have hLenCast : ((appendOk m add).data.length : Int) = (m.data.length : Int) + (add.length : Int) := by
        simp [appendOk]
      rw [hLenCast, hAllcEq]
      unfold DynbufFields; dsimp only [appendOk]; sep_cancel
    have hRes : (DynbufInv L prog.tags b off lo hi (appendOk m add) ∗
        (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
         (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))) h2 := by
      refine IProp.sep_mono (fun hD hDD => ?_) (IProp.entails_refl _) h2 hSplitFin
      exact ⟨.ptr bBuf 0 0 (appendOk m add).allc, appendOk_wf hwf hfitLe, hoff, hlo, hhi,
        dynbufBuf_pack_pos L bBuf (appendOk m add) finalTail _ hD (by rw [hAllcEq]; exact hCapPos) hFinalTailLen hDD⟩
    exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) h2
      (IProp.sep_emp_left_inv _ h2 hRes)
  -- Now dispatch `if (len) memcpy(s->bufr + idx, mem, len)`
  by_cases hAdd0 : add.length = 0
  · have hAddNil : add = [] := List.eq_nil_of_length_eq_zero hAdd0
    subst hAddNil
    wp_step
    wp_step
    exact hCloseTail env h restBs hS hIdxE hLenE (by simpa using hRestLen) (by simpa using hH)
  · have hAddPos : 0 < add.length := Nat.pos_of_ne_zero hAdd0
    unfold DynbufFields at hH
    wp_auto
    -- Split `ByteSlice bBuf 0 (m.data.map some ++ restBs)` at `[m.data.length, m.data.length + add.length)`
    let dstOld := restBs.take add.length
    let dstAfter := restBs.drop add.length
    have hRestSplit : restBs = dstOld ++ dstAfter := (List.take_append_drop add.length restBs).symm
    have hDstOldLen : dstOld.length = add.length := by simp [dstOld, hRestLen]; omega
    have hDstAfterLen : dstAfter.length = cap - (m.data.length + add.length) := by simp [dstAfter, hRestLen]; omega
    let M : IProp L.Heap := L.BlockOwned bBuf .libcHeap cap ∗ L.SharedBlock bSrc szSrc wSrc
    let mcSum := memcpySummary L bBuf bSrc cap szSrc m.data.length offSrc dstOld (add.map some) M
    have hMcValid : L.ExtValid "memcpy" mcSum :=
      hMem.hMemcpy bBuf bSrc cap szSrc m.data.length offSrc dstOld (add.map some) M (by
        intro hM hIn
        rcases hIn with ⟨h1, h2, hc, rfl, hOwn, hSh⟩
        exact ⟨L.writable_mono_left bBuf cap h1 h2 hc (L.blockOwned_writable bBuf .libcHeap cap h1 hOwn),
          L.readable_mono_right bSrc szSrc h1 h2 hc (L.sharedBlock_readable bSrc szSrc wSrc h2 hSh)⟩)
    have hLiveBuf : L.LivePtr (.ptr bBuf 0 0 cap) h := by
      have hOwnSep : (L.BlockOwned bBuf .libcHeap cap ∗ fun _ => True) h := by sep_cancel
      rcases hOwnSep with ⟨hb, hr, hc, heqH, hOwn, _⟩
      rw [heqH]
      exact L.readable_livePtr bBuf cap 0 0 cap (by omega) (by omega) (by omega) (by omega) _
        (L.writable_readable bBuf cap _ (L.writable_mono_left bBuf cap hb hr hc
          (L.blockOwned_writable bBuf .libcHeap cap hb hOwn)))
    have hArg0 : PureEval.evalRichExpr prog.tags (env.update "__t18" (.ptr bBuf 0 0 cap)) []
        (.ptrAdd (.var "__t18" (.ptr (.int .i8))) (.int .i8) (.var "idx" (.int .u64))) =
        some (.ptr bBuf m.data.length 0 cap, [.ptr bBuf 0 0 cap], []) := by
      simpa [Int.zero_add] using
        evalRichExpr_ptrAdd_byte prog.tags (env.update "__t18" (.ptr bBuf 0 0 cap))
          (.var "__t18" (.ptr (.int .i8))) (.var "idx" (.int .u64)) bBuf 0 cap 0 m.data.length .u64
          rfl (by simp [PureEval.evalExpr, AbsEnv.update, hIdxE])
          (by omega) (by omega) (by omega) (by omega)
    have hSliceSplit :
        IProp.entails (L.ByteSlice bBuf 0 (m.data.map some ++ restBs))
          (L.ByteSlice bBuf 0 (m.data.map some) ∗
           (L.ByteSlice bBuf m.data.length dstOld ∗
            L.ByteSlice bBuf ((m.data.length : Int) + (add.length : Int)) dstAfter)) := by
      intro hS hBs
      rw [hRestSplit] at hBs
      have h1 := L.byteSlice_split bBuf 0 (m.data.map some) (dstOld ++ dstAfter) hS hBs
      simp only [List.length_map, Int.zero_add] at h1
      have h2 := IProp.sep_mono (IProp.entails_refl _)
        (L.byteSlice_split bBuf m.data.length dstOld dstAfter) hS h1
      simpa [hDstOldLen] using h2
    have hSplitAll :
        ((L.ByteSlice bBuf 0 (m.data.map some) ∗
          (L.ByteSlice bBuf m.data.length dstOld ∗
           L.ByteSlice bBuf ((m.data.length : Int) + (add.length : Int)) dstAfter)) ∗
         (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
          L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
          L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
          L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
          L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
          L.BlockOwned bBuf .libcHeap cap ∗
          CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
          L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))) h := by
      have hStep0 : (L.ByteSlice bBuf 0 (m.data.map some ++ restBs) ∗
          (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
           L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
           L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
           L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
           L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
           L.BlockOwned bBuf .libcHeap cap ∗
           CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
           L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))) h := by
        sep_cancel
      exact IProp.sep_mono hSliceSplit (IProp.entails_refl _) h hStep0
    apply L.wp_call_ext_framed prog tu.fns[2]! (some "__t19") _ ⟨none, "memcpy"⟩
      (.ptr .void) [.ptr .void, .ptr (.const_ .void), .int .u64] false _ []
      [.ptr bBuf m.data.length 0 cap, .ptr bSrc offSrc loSrc hiSrc, .int .u64 (add.map some).length]
      [.ptr bBuf 0 0 cap] [] mcSum
      (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
       L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
       L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
       L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
       L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
       L.ByteSlice bBuf 0 (m.data.map some) ∗
       L.ByteSlice bBuf ((m.data.length : Int) + (add.length : Int)) dstAfter ∗
       CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags)
      _ _ _ h hMemcpyNotFn hMcValid rfl rfl rfl rfl
      (by rw [PureEval.evalRichExprList, PureEval.evalRichExpr, hArg0]
          simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
            AbsEnv.update, String.reduceEq, beq_iff_eq, hMemE, hLenE, c_vc])
      rfl
      (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · rfl
          · exact evalCast_u64_of_bounds (by omega) (by omega))
      (by intro d hd rv h' hP; cases hd
          rcases hP with ⟨_, _, _, _, ⟨hHd, _⟩, _⟩
          simp at hHd; subst hHd; rfl)
      (by intro p hp; simp at hp; subst hp; exact hLiveBuf)
      (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
      (by
        have hPreMc : ((M ∗ (L.ByteSlice bBuf m.data.length dstOld ∗ L.ByteSlice bSrc offSrc (add.map some))) ∗
            (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
             L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
             L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
             L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
             L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
             L.ByteSlice bBuf 0 (m.data.map some) ∗
             L.ByteSlice bBuf ((m.data.length : Int) + (add.length : Int)) dstAfter ∗
             CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags)) h := by
          dsimp only [M]; sep_cancel
        refine IProp.sep_mono (fun hB hBB => ?_) (IProp.entails_refl _) h hPreMc
        refine IProp.sep_mono (fun _ (he : IProp.emp _) => ?_) (IProp.entails_refl _) hB
          (IProp.sep_emp_left_inv _ hB hBB)
        exact ⟨⟨0, cap, loSrc, hiSrc, rfl, by simp [hDstOldLen], by have := hwf.1; simp; omega,
          by omega, by omega, by simp; omega, by omega,
          hOffSrc, hLoSrc, by simp; omega, hSzSrc⟩, he⟩)
    intro rv h1 hPost1
    rcases hPost1 with ⟨hp, hr, hcp, rfl, ⟨_, _, _, hEqP, ⟨_, rfl⟩, hMc⟩, hRest⟩
    rw [L.sepAlg.op_emp_left] at hEqP; subst hEqP
    have hPostComb :
        (((L.ByteSlice bBuf 0 (m.data.map some) ∗ L.ByteSlice bBuf m.data.length (add.map some)) ∗
          L.ByteSlice bBuf ((m.data.length : Int) + (add.length : Int)) dstAfter) ∗
         (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
          L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
          L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
          L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
          L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
          L.BlockOwned bBuf .libcHeap cap ∗
          CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
          L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))) (L.sepAlg.op hp hr) := by
      have hRaw : ((M ∗ (L.ByteSlice bBuf m.data.length (add.map some) ∗ L.ByteSlice bSrc offSrc (add.map some))) ∗
          (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
           L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
           L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
           L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
           L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
           L.ByteSlice bBuf 0 (m.data.map some) ∗
           L.ByteSlice bBuf ((m.data.length : Int) + (add.length : Int)) dstAfter ∗
           CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags)) (L.sepAlg.op hp hr) :=
        ⟨hp, hr, hcp, rfl, hMc, hRest⟩
      dsimp only [M] at hRaw; sep_cancel
    have hMerged :
        (L.ByteSlice bBuf 0 ((m.data ++ add).map some ++ dstAfter) ∗
         (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
          L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
          L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
          L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
          L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
          L.BlockOwned bBuf .libcHeap cap ∗
          CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
          L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))) (L.sepAlg.op hp hr) := by
      refine IProp.sep_mono (fun hB hBB => ?_) (IProp.entails_refl _) _ hPostComb
      have hM1 := IProp.sep_mono (L.byteSlice_merge bBuf 0 (m.data.map some) (add.map some))
        (IProp.entails_refl _) hB (by simpa [List.length_map, Int.zero_add] using hBB)
      have hM2 := L.byteSlice_merge bBuf 0 (m.data.map some ++ add.map some) dstAfter hB
        (by simpa [List.length_append, List.length_map, Int.zero_add] using hM1)
      simpa [List.map_append] using hM2
    apply hCloseTail _ (L.sepAlg.op hp hr) dstAfter
      (by simp [AbsEnv.update, hS]) (by simp [AbsEnv.update, hIdxE])
      (by simp [AbsEnv.update, hLenE]) hDstAfterLen
    unfold DynbufFields; sep_cancel

/-- Shared tail lemma for `dyn_nappend`: given `a = nextCap m.allc (m.data.length + add.length + 1) m.toobig`,
performs optional `Curl_crealloc` (handling OOM via `curlx_dyn_free` + `CURLE_OUT_OF_MEMORY`)
and delegates to `dyn_nappend_finish_wp`. -/
private theorem dyn_nappend_tail_wp (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8) (bufr : AbsVal) (cap : Nat) (env : AbsEnv) (h : L.Heap)
    (hCapEq : cap = nextCap m.allc (m.data.length + add.length + 1) m.toobig)
    (hFreeValid : L.FnValid prog ⟨none, "curlx_dyn_free"⟩ (dynFreeSummary L prog.tags b off lo hi m))
    (hReallocNotFn : prog.findFn? ⟨none, "realloc"⟩ = none)
    (hMemcpyNotFn : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hTag : DynbufTagOk prog.tags) (hAlloc : AllocAxioms L) (hMem : MemStrAxioms L)
    (hwf : m.wf) (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + 32 ≤ hi)
    (hfitLe : m.data.length + add.length + 1 ≤ m.toobig)
    (hOffSrc : 0 ≤ offSrc) (hLoSrc : loSrc ≤ offSrc.toNat)
    (hHiSrc : offSrc.toNat + add.length ≤ hiSrc) (hSzSrc : hiSrc ≤ szSrc)
    (hS : env "s" = some (.ptr b off lo hi))
    (hMemE : env "mem" = some (.ptr bSrc offSrc loSrc hiSrc))
    (hLenE : env "len" = some (.int .u64 add.length))
    (hIdxE : env "idx" = some (.int .u64 m.data.length))
    (hAE : env "a" = some (.int .u64 cap))
    (hT12E : env "__t12" = some (.int .u64 m.allc))
    (hH : letI : SepAlg L.Heap := L.sepAlg
          (L.StackFuel 1 ∗
           (DynbufFields L prog.tags b off lo hi (some bufr)
              (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
            DynbufBuf L bufr m) ∗
           CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
           L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) h) :
    L.wp prog tu.fns[2]! dynNappendReallocIfStmt
      (L.wp prog tu.fns[2]! dynNappendFinishStmt (fun _ _ => False)
        (DynAppendPost L prog.tags b off lo hi m bSrc szSrc wSrc offSrc add 1))
      (DynAppendPost L prog.tags b off lo hi m bSrc szSrc wSrc offSrc add 1) env h := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hAllc := hTag.hAllc
  have hnc : m.data.length + add.length + 1 ≤ cap ∧ cap ≤ m.toobig ∧ 0 < cap := by
    rw [hCapEq]
    exact nextCap_bounds (allc := m.allc) (by omega : 0 < m.data.length + add.length + 1) hfitLe
  have hCapPos : 0 < cap := hnc.2.2
  have hCapLe : cap ≤ m.toobig := hnc.2.1
  have hFitCap : m.data.length + add.length + 1 ≤ cap := hnc.1
  have hAllcLt : (m.allc : Int) < 2 ^ 64 := by have := hwf.1; have := hwf.2.1; omega
  have hCapLt : (cap : Int) < 2 ^ 64 := by have := hwf.1; omega
  have hCap63 : cap < 2 ^ 63 := by have := hwf.1; omega
  have hH0 := hH
  unfold DynbufFields at hH
  by_cases hSameCap : cap = m.allc
  · -- Capacity unchanged (`a == s->allc`): skip `realloc`! Note `m.allc = cap > 0`.
    have hAllcPos : 0 < m.allc := by omega
    wp_auto
    have hUnpAll : ∃ (bBuf : Nat) (bTail : List (Option UInt8)),
        bufr = .ptr bBuf 0 0 m.allc ∧ bTail.length = m.allc - m.data.length - 1 ∧
        (L.StackFuel 1 ∗
         DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 m.allc))
           (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
         L.BlockOwned bBuf .libcHeap m.allc ∗
         L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ bTail) ∗
         CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
         L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) h := by
      rcases hH0 with ⟨h1, h2, hc1, rfl, hSf, h3, h4, hc2, rfl, hD, hRest⟩
      obtain ⟨bBuf, bTail, rfl, htl, hUnp⟩ := dynbufBuf_unpack_pos L bufr m _ h3 hAllcPos hD
      refine ⟨bBuf, bTail, rfl, htl, ?_⟩
      have hRaw : (L.StackFuel 1 ∗
          ((DynbufFields L prog.tags b off lo hi (some (.ptr bBuf 0 0 m.allc))
              (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
            (L.BlockOwned bBuf .libcHeap m.allc ∗
             L.ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ bTail))) ∗
           (CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
            L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))
          (L.sepAlg.op h1 (L.sepAlg.op h3 h4)) :=
        ⟨h1, L.sepAlg.op h3 h4, hc1, rfl, hSf, ⟨h3, h4, hc2, rfl, hUnp, hRest⟩⟩
      sep_cancel
    rcases hUnpAll with ⟨bBuf, bTail, rfl, htl, hState⟩
    have hRestLen : ([some (0 : UInt8)] ++ bTail).length = cap - m.data.length := by
      have := hwf.2.2.2 hAllcPos; simp [htl]; omega
    apply dyn_nappend_finish_wp L prog b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add bBuf cap
      ([some 0] ++ bTail) env h hCapEq hMemcpyNotFn hTag hMem hwf hoff hlo hhi hfitLe
      hOffSrc hLoSrc hHiSrc hSzSrc hS hMemE hLenE hIdxE hRestLen
    simpa [hSameCap, List.append_assoc] using hState
  · -- Capacity changes (`a != s->allc`): call `p = Curl_crealloc(s->bufr, a)`
    -- Helper for handling the `p = NULL` OOM branch inside the `scope`
    have hOomCall : ∀ (Q : Assert L.Heap) (envP : AbsEnv) (hO : L.Heap),
        envP "s" = some (.ptr b off lo hi) →
        (L.StackFuel 1 ∗ DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags ∗
         CurlReallocGlobal L prog.tags ∗
         L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) hO →
        L.wp prog (fnScope tu.fns[2]! [⟨"p", .ptr .void, false⟩])
          (.call none (.addrOfFn ⟨none, "curlx_dyn_free"⟩ .void [.ptr (.structTy "dynbuf")] false)
            [.var "s" (.ptr (.structTy "dynbuf"))])
          (L.wp prog (fnScope tu.fns[2]! [⟨"p", .ptr .void, false⟩])
            (.returnStmt (some (.cast (.int .u32) (.intLit .i32 27))))
            Q (DynAppendPost L prog.tags b off lo hi m bSrc szSrc wSrc offSrc add 1))
          (DynAppendPost L prog.tags b off lo hi m bSrc szSrc wSrc offSrc add 1) envP hO := by
      intro Q envP hO hSP hHO
      apply L.wp_call_internal_framed prog _ none _ ⟨none, "curlx_dyn_free"⟩
        .void [.ptr (.structTy "dynbuf")] false _ [] [.ptr b off lo hi] [] []
        (dynFreeSummary L prog.tags b off lo hi m)
        (CurlReallocGlobal L prog.tags ∗ L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))
        _ _ _ hO hFreeValid rfl rfl rfl rfl
        (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr, hSP])
        rfl (fun _ => rfl)
        (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; rfl)
        (by intro _ h; cases h) (by intro _ hm; cases hm) (by intro _ _ hm; cases hm)
        (by intro _ _ hm; cases hm)
        (by
          have hSplitO : (L.StackFuel 1 ∗
              ((DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags) ∗
               (CurlReallocGlobal L prog.tags ∗ L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))) hO := by
            sep_cancel
          refine IProp.sep_mono (IProp.entails_refl _)
            (IProp.sep_mono (fun hf hff =>
              IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) hf
                (IProp.sep_emp_left_inv _ hf hff)) (IProp.entails_refl _)) hO hSplitO)
      intro rv hF1 hPostF
      wp_auto
      unfold DynAppendPost
      have hNotTooBig : ¬ (m.data.length + add.length + 1 > m.toobig) := by omega
      simp only [hNotTooBig, ↓reduceIte]
      left
      rcases hPostF with ⟨hSf1, hR1, hc1, rfl, hFuel1, hPostFreed, hRest1, hc2, rfl,
        ⟨_, _, _, hEqE, ⟨_, rfl⟩, hFreedG⟩, hRestG⟩
      rw [L.sepAlg.op_emp_left] at hEqE; subst hEqE
      have hComb : (DynbufInv L prog.tags b off lo hi (free m) ∗
          (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
           (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))
          (L.sepAlg.op hSf1 (L.sepAlg.op hPostFreed hRest1)) := by
        have hRaw : (L.StackFuel 1 ∗
            ((DynbufInv L prog.tags b off lo hi (free m) ∗ CurlFreeGlobal L prog.tags) ∗
             (CurlReallocGlobal L prog.tags ∗ L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))
            (L.sepAlg.op hSf1 (L.sepAlg.op hPostFreed hRest1)) :=
          ⟨hSf1, L.sepAlg.op hPostFreed hRest1, hc1, rfl, hFuel1, ⟨hPostFreed, hRest1, hc2, rfl, hFreedG, hRestG⟩⟩
        sep_cancel
      exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) _
        (IProp.sep_emp_left_inv _ _ hComb)
    -- Now split on `m.allc = 0` (`bufr = NULL`) vs `0 < m.allc` (`bufr = .ptr bOld 0 0 m.allc`)
    by_cases ha0 : m.allc = 0
    · have hDataNil : m.data = [] := hwf.2.2.1 ha0
      have hBufrNull : bufr = .null := by
        rcases hH0 with ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, hBuf⟩, _⟩
        unfold DynbufBuf at hBuf; simp [ha0] at hBuf; exact hBuf.1
      subst hBufrNull
      have hNoBuf : (L.StackFuel 1 ∗
          DynbufFields L prog.tags b off lo hi (some .null)
            (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
          CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
          L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) h := by
        rcases hH0 with ⟨h1, h2, hc1, rfl, hSf, h3, h4, hc2, rfl, ⟨hf, hb, hcf, rfl, hFd, hBuf⟩, hRest⟩
        unfold DynbufBuf at hBuf; simp only [ha0, ↓reduceIte] at hBuf
        rcases hBuf with ⟨_, rfl⟩
        rw [L.sepAlg.op_emp_right] at hc1 hc2 ⊢
        exact ⟨h1, L.sepAlg.op hf h4, hc1, rfl, hSf, ⟨hf, h4, hc2, rfl, hFd, hRest⟩⟩
      unfold DynbufFields CurlReallocGlobal at hNoBuf
      clear hH
      wp_auto
      apply L.wp_call_ext_framed prog _ (some "__t15") _ ⟨none, "realloc"⟩
        (.ptr .void) [.ptr .void, .int .u64] false _ []
        [.null, .int .u64 cap] [] [] (reallocSummary L 0 [])
        (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
         L.PointsTo prog.tags b off (.ptr (.int .i8)) (some .null) ∗
         L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
         L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
         L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
         CurlFreeGlobal L prog.tags ∗
         L.GlobalPointsTo prog.tags ⟨none, "Curl_crealloc"⟩ creallocTy
           (some (.fnPtr ⟨none, "realloc"⟩ creallocTy)) ∗
         L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))
        _ _ _ h hReallocNotFn (hAlloc.hRealloc 0 []) rfl rfl rfl rfl
        (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
              AbsEnv.update, AbsEnv.clearVals, String.reduceEq, beq_iff_eq, hAE, c_vc])
        rfl
        (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact evalCast_u64_of_bounds (by omega) (by omega))
        (by intro d hd rv h' hP; cases hd
            rcases hP with ⟨rfl, _⟩ | ⟨bNew, rfl, _⟩ <;> rfl)
        (by intro _ hm; cases hm) (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
        (by
          have hFlat : (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
              L.PointsTo prog.tags b off (.ptr (.int .i8)) (some .null) ∗
              L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
              L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
              L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
              CurlFreeGlobal L prog.tags ∗
              L.GlobalPointsTo prog.tags ⟨none, "Curl_crealloc"⟩ creallocTy
                (some (.fnPtr ⟨none, "realloc"⟩ creallocTy)) ∗
              L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) h := by
            sep_cancel
          exact IProp.sep_mono (fun _ (he : IProp.emp _) => Or.inl ⟨cap, rfl, hCap63, he⟩)
            (IProp.entails_refl _) h (IProp.sep_emp_left_inv _ h hFlat))
      intro rv h1 hPost1
      rcases hPost1 with ⟨hp, hr, hcp, rfl, hRePost, hRest⟩
      rcases hRePost with ⟨rfl, rfl⟩ | ⟨bNew, rfl, hNewBlk⟩
      · -- OOM (`p = NULL`)
        rw [L.sepAlg.op_emp_left]
        wp_auto
        apply hOomCall _ _ hr (by simp [AbsEnv.update, AbsEnv.clearVals, hS])
        have hSplit : (DynbufFields L prog.tags b off lo hi (some .null)
            (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
            (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
             L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))) hr := by
          unfold DynbufFields CurlReallocGlobal; sep_cancel
        have hInvSep : (DynbufInv L prog.tags b off lo hi m ∗
            (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
             L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))) hr := by
          refine IProp.sep_mono (fun hf hff => ?_) (IProp.entails_refl _) hr hSplit
          exact ⟨.null, hwf, hoff, hlo, hhi, dynbufBuf_pack_zero L m _ hf ha0 hff⟩
        sep_cancel
      · -- Realloc succeeded (`p = .ptr bNew 0 0 cap`)
        have hState1 : ((L.BlockOwned bNew .libcHeap cap ∗ L.ByteSlice bNew 0 (List.replicate cap none)) ∗
            (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
             L.PointsTo prog.tags b off (.ptr (.int .i8)) (some .null) ∗
             L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
             L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
             L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
             CurlFreeGlobal L prog.tags ∗
             L.GlobalPointsTo prog.tags ⟨none, "Curl_crealloc"⟩ creallocTy
               (some (.fnPtr ⟨none, "realloc"⟩ creallocTy)) ∗
             L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))
            (L.sepAlg.op hp hr) := ⟨hp, hr, hcp, rfl, by simpa using hNewBlk, hRest⟩
        wp_auto
        apply dyn_nappend_finish_wp L prog b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add bNew cap
          (List.replicate cap none) _ h' hCapEq hMemcpyNotFn hTag hMem hwf hoff hlo hhi hfitLe
          hOffSrc hLoSrc hHiSrc hSzSrc
          (by simp [AbsEnv.restoreScope, AbsEnv.update, AbsEnv.clearVals, hS])
          (by simp [AbsEnv.restoreScope, AbsEnv.update, AbsEnv.clearVals, hMemE])
          (by simp [AbsEnv.restoreScope, AbsEnv.update, AbsEnv.clearVals, hLenE])
          (by simp [AbsEnv.restoreScope, AbsEnv.update, AbsEnv.clearVals, hIdxE])
          (by simp [hDataNil])
        unfold DynbufFields CurlReallocGlobal
        simpa [hDataNil] using (by sep_cancel :
          (L.StackFuel 1 ∗
           (L.ValidPtr (.ptr b off lo hi) ∗
            L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bNew 0 0 cap)) ∗
            L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
            L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 cap)) ∗
            L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig))) ∗
           L.BlockOwned bNew .libcHeap cap ∗
           L.ByteSlice bNew 0 (List.replicate cap none) ∗
           CurlFreeGlobal L prog.tags ∗
           L.GlobalPointsTo prog.tags ⟨none, "Curl_crealloc"⟩ creallocTy
             (some (.fnPtr ⟨none, "realloc"⟩ creallocTy)) ∗
           L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) h')
    · -- `0 < m.allc`: `bufr = .ptr bOld 0 0 m.allc`
      have hAllcPos : 0 < m.allc := Nat.pos_of_ne_zero ha0
      have hUnpAll : ∃ (bOld : Nat) (bTail : List (Option UInt8)),
          bufr = .ptr bOld 0 0 m.allc ∧ bTail.length = m.allc - m.data.length - 1 ∧
          (L.StackFuel 1 ∗
           DynbufFields L prog.tags b off lo hi (some (.ptr bOld 0 0 m.allc))
             (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
           L.BlockOwned bOld .libcHeap m.allc ∗
           L.ByteSlice bOld 0 (m.data.map some ++ [some 0] ++ bTail) ∗
           CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
           L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)) h := by
        rcases hH0 with ⟨h1, h2, hc1, rfl, hSf, h3, h4, hc2, rfl, hD, hRest⟩
        obtain ⟨bOld, bTail, rfl, htl, hUnp⟩ := dynbufBuf_unpack_pos L bufr m _ h3 hAllcPos hD
        refine ⟨bOld, bTail, rfl, htl, ?_⟩
        have hRaw : (L.StackFuel 1 ∗
            ((DynbufFields L prog.tags b off lo hi (some (.ptr bOld 0 0 m.allc))
                (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
              (L.BlockOwned bOld .libcHeap m.allc ∗
               L.ByteSlice bOld 0 (m.data.map some ++ [some 0] ++ bTail))) ∗
             (CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
              L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))
            (L.sepAlg.op h1 (L.sepAlg.op h3 h4)) :=
          ⟨h1, L.sepAlg.op h3 h4, hc1, rfl, hSf, ⟨h3, h4, hc2, rfl, hUnp, hRest⟩⟩
        sep_cancel
      rcases hUnpAll with ⟨bOld, bTail, rfl, htl, hState0⟩
      let oldBs := m.data.map some ++ [some 0] ++ bTail
      have hOldLen : oldBs.length = m.allc := by have := hwf.2.2.2 hAllcPos; simp [oldBs, htl]; omega
      unfold DynbufFields CurlReallocGlobal at hState0
      clear hH
      wp_auto
      apply L.wp_call_ext_framed prog _ (some "__t15") _ ⟨none, "realloc"⟩
        (.ptr .void) [.ptr .void, .int .u64] false _ []
        [.ptr bOld 0 0 m.allc, .int .u64 cap] [] [] (reallocSummary L m.allc oldBs)
        (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
         L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bOld 0 0 m.allc)) ∗
         L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
         L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
         L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
         CurlFreeGlobal L prog.tags ∗
         L.GlobalPointsTo prog.tags ⟨none, "Curl_crealloc"⟩ creallocTy
           (some (.fnPtr ⟨none, "realloc"⟩ creallocTy)) ∗
         L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))
        _ _ _ h hReallocNotFn (hAlloc.hRealloc m.allc oldBs) rfl rfl rfl rfl
        (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
              AbsEnv.update, AbsEnv.clearVals, String.reduceEq, beq_iff_eq, hAE, c_vc])
        rfl
        (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact evalCast_u64_of_bounds (by omega) (by omega))
        (by intro d hd rv h' hP; cases hd
            rcases hP with ⟨rfl, _⟩ | ⟨bNew, rfl, _⟩ <;> rfl)
        (by intro _ hm; cases hm) (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
        (by
          have hSplitR : ((L.BlockOwned bOld .libcHeap m.allc ∗ L.ByteSlice bOld 0 oldBs) ∗
              (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
               L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bOld 0 0 m.allc)) ∗
               L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
               L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
               L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
               CurlFreeGlobal L prog.tags ∗
               L.GlobalPointsTo prog.tags ⟨none, "Curl_crealloc"⟩ creallocTy
                 (some (.fnPtr ⟨none, "realloc"⟩ creallocTy)) ∗
               L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))) h := by
            sep_cancel
          exact IProp.sep_mono
            (fun _ hblk => Or.inr ⟨bOld, 0, m.allc, cap, rfl, hCapPos, hCap63, hOldLen, hblk⟩)
            (IProp.entails_refl _) h hSplitR)
      intro rv h1 hPost1
      rcases hPost1 with ⟨hp, hr, hcp, rfl, hRePost, hRest⟩
      rcases hRePost with ⟨rfl, hOldBlk⟩ | ⟨bNew, rfl, hNewBlk⟩
      · -- OOM (`p = NULL`): old block is preserved untouched; call `curlx_dyn_free`!
        wp_auto
        apply hOomCall _ _ (L.sepAlg.op hp hr) (by simp [AbsEnv.update, AbsEnv.clearVals, hS])
        have hSplit : ((DynbufFields L prog.tags b off lo hi (some (.ptr bOld 0 0 m.allc))
              (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
            (L.BlockOwned bOld .libcHeap m.allc ∗ L.ByteSlice bOld 0 oldBs)) ∗
            (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
             L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))
            (L.sepAlg.op hp hr) := by
          have hRaw : ((L.BlockOwned bOld .libcHeap m.allc ∗ L.ByteSlice bOld 0 oldBs) ∗
              (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
               L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bOld 0 0 m.allc)) ∗
               L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
               L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
               L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
               CurlFreeGlobal L prog.tags ∗
               L.GlobalPointsTo prog.tags ⟨none, "Curl_crealloc"⟩ creallocTy
                 (some (.fnPtr ⟨none, "realloc"⟩ creallocTy)) ∗
               L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))
              (L.sepAlg.op hp hr) := ⟨hp, hr, hcp, rfl, hOldBlk, hRest⟩
          unfold DynbufFields CurlReallocGlobal; sep_cancel
        have hInvSep : (DynbufInv L prog.tags b off lo hi m ∗
            (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
             L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))
            (L.sepAlg.op hp hr) := by
          refine IProp.sep_mono (fun hf hff => ?_) (IProp.entails_refl _) _ hSplit
          exact ⟨.ptr bOld 0 0 m.allc, hwf, hoff, hlo, hhi,
            dynbufBuf_pack_pos L bOld m bTail _ hf hAllcPos htl hff⟩
        sep_cancel
      · -- Realloc succeeded (`p = .ptr bNew 0 0 cap`): preserves `m.data.map some` prefix!
        have hNewBsEq : oldBs.take cap ++ List.replicate (cap - m.allc) none =
            m.data.map some ++ (([some 0] ++ bTail).take (cap - m.data.length) ++ List.replicate (cap - m.allc) none) := by
          have hDataLeCap : m.data.length ≤ cap := by omega
          simp only [oldBs, List.append_assoc]
          rw [List.take_append, List.take_of_length_le (by simp; omega)]
          simp [List.append_assoc]
        let newRest := ([some (0 : UInt8)] ++ bTail).take (cap - m.data.length) ++ List.replicate (cap - m.allc) none
        have hNewRestLen : newRest.length = cap - m.data.length := by
          have := hwf.2.2.2 hAllcPos; simp [newRest, htl]; omega
        have hState1 : ((L.BlockOwned bNew .libcHeap cap ∗ L.ByteSlice bNew 0 (m.data.map some ++ newRest)) ∗
            (L.StackFuel 1 ∗ L.ValidPtr (.ptr b off lo hi) ∗
             L.PointsTo prog.tags b off (.ptr (.int .i8)) (some (.ptr bOld 0 0 m.allc)) ∗
             L.PointsTo prog.tags b (off + 8) (.int .u64) (some (.int .u64 m.data.length)) ∗
             L.PointsTo prog.tags b (off + 16) (.int .u64) (some (.int .u64 m.allc)) ∗
             L.PointsTo prog.tags b (off + 24) (.int .u64) (some (.int .u64 m.toobig)) ∗
             CurlFreeGlobal L prog.tags ∗
             L.GlobalPointsTo prog.tags ⟨none, "Curl_crealloc"⟩ creallocTy
               (some (.fnPtr ⟨none, "realloc"⟩ creallocTy)) ∗
             L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))
            (L.sepAlg.op hp hr) := by
          refine ⟨hp, hr, hcp, rfl, ?_, hRest⟩
          simpa [newRest, hNewBsEq] using hNewBlk
        wp_auto
        apply dyn_nappend_finish_wp L prog b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add bNew cap
          newRest _ h' hCapEq hMemcpyNotFn hTag hMem hwf hoff hlo hhi hfitLe
          hOffSrc hLoSrc hHiSrc hSzSrc
          (by simp [AbsEnv.restoreScope, AbsEnv.update, AbsEnv.clearVals, hS])
          (by simp [AbsEnv.restoreScope, AbsEnv.update, AbsEnv.clearVals, hMemE])
          (by simp [AbsEnv.restoreScope, AbsEnv.update, AbsEnv.clearVals, hLenE])
          (by simp [AbsEnv.restoreScope, AbsEnv.update, AbsEnv.clearVals, hIdxE])
          hNewRestLen
        unfold DynbufFields CurlReallocGlobal; sep_cancel

/-- Automated proof of `static CURLcode dyn_nappend` (`tu.fns[2]!`)! -/
theorem dyn_nappend_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8)
    (hFind : prog.findFn? ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩ = some tu.fns[2]!)
    (hFreeValid : L.FnValid prog ⟨none, "curlx_dyn_free"⟩ (dynFreeSummary L prog.tags b off lo hi m))
    (hReallocNotFn : prog.findFn? ⟨none, "realloc"⟩ = none)
    (hMemcpyNotFn : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hTag : DynbufTagOk prog.tags) (hAlloc : AllocAxioms L) (hMem : MemStrAxioms L) :
    L.FnValid prog ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩
      (dynNappendSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hBufr := hTag.hBufr; have hLeng := hTag.hLeng; have hAllc := hTag.hAllc; have hToobig := hTag.hToobig
  apply L.fnValid_of_wp_clean prog tu.fns[2]! _ ["s", "mem", "len"] hFind rfl (by decide) rfl rfl rfl
  intro args h hPre
  rcases hPre with ⟨h0, h1, hc0, rfl, ⟨⟨rfl, hAdd62, hOffSrc, hLoSrc, hHiSrc, hSzSrc⟩, rfl⟩,
    hSf, hRest0, hc1, rfl, hFuel, hDyn, hRest1, hc2, rfl, ⟨bufr, hwf, hoff, hlo, hhi, hF⟩, hGlobSrc⟩
  rw [L.sepAlg.op_emp_left]
  let fit := m.data.length + add.length + 1
  have hLenLt : (m.data.length : Int) < 2 ^ 64 := by have := m.len_le_toobig hwf; have := hwf.1; omega
  have hAllcLt : (m.allc : Int) < 2 ^ 64 := by have := hwf.1; have := hwf.2.1; omega
  have hToobigLt : (m.toobig : Int) < 2 ^ 64 := by have := hwf.1; omega
  have hAddLt : (add.length : Int) < 2 ^ 64 := by omega
  have hSumLt : (add.length : Int) + (m.data.length : Int) < 2 ^ 64 := by
    have := m.len_le_toobig hwf; have := hwf.1; omega
  have hFitLt : (add.length : Int) + (m.data.length : Int) + 1 < 2 ^ 64 := by
    have := m.len_le_toobig hwf; have := hwf.1; omega
  have hHAll : (L.StackFuel 1 ∗
      (DynbufFields L prog.tags b off lo hi (some bufr)
         (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
       DynbufBuf L bufr m) ∗
      CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
      L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))
      (L.sepAlg.op hSf (L.sepAlg.op hDyn hRest1)) := by
    have hRaw : (L.StackFuel 1 ∗
        ((DynbufFields L prog.tags b off lo hi (some bufr)
            (some (.int .u64 m.data.length)) (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
          DynbufBuf L bufr m) ∗
         (CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
          (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))))
        (L.sepAlg.op hSf (L.sepAlg.op hDyn hRest1)) :=
      ⟨hSf, L.sepAlg.op hDyn hRest1, hc1, rfl, hFuel, ⟨hDyn, hRest1, hc2, rfl, hF, hGlobSrc⟩⟩
    sep_cancel
  have hHAll0 := hHAll
  unfold DynbufFields at hHAll
  wp_auto
  -- Branch 1: `fit > s->toobig` -> `curlx_dyn_free(s); return CURLE_TOO_LARGE;`
  by_cases hTooBig : (add.length : Int) + (m.data.length : Int) + 1 > (m.toobig : Int)
  · wp_auto
    apply L.wp_call_internal_framed prog tu.fns[2]! none _ ⟨none, "curlx_dyn_free"⟩
      .void [.ptr (.structTy "dynbuf")] false _ [] [.ptr b off lo hi] [] []
      (dynFreeSummary L prog.tags b off lo hi m)
      (CurlReallocGlobal L prog.tags ∗ L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))
      _ _ _ _ hFreeValid rfl rfl rfl rfl
      (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
            AbsEnv.ofParams, AbsEnv.update, String.reduceEq, beq_iff_eq])
      rfl (fun _ => rfl)
      (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; rfl)
      (by intro _ h; cases h) (by intro _ hm; cases hm) (by intro _ _ hm; cases hm)
      (by intro _ _ hm; cases hm)
      (by
        have hInv : (L.StackFuel 1 ∗
            ((DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags) ∗
             (CurlReallocGlobal L prog.tags ∗ L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))
            (L.sepAlg.op hSf (L.sepAlg.op hDyn hRest1)) := by
          have hRaw : (L.StackFuel 1 ∗
              (DynbufInv L prog.tags b off lo hi m ∗
               (CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
                (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))))
              (L.sepAlg.op hSf (L.sepAlg.op hDyn hRest1)) :=
            ⟨hSf, L.sepAlg.op hDyn hRest1, hc1, rfl, hFuel,
              ⟨hDyn, hRest1, hc2, rfl, ⟨bufr, hwf, hoff, hlo, hhi, hF⟩, hGlobSrc⟩⟩
          sep_cancel
        refine IProp.sep_mono (IProp.entails_refl _)
          (IProp.sep_mono (fun hf hff =>
            IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) hf
              (IProp.sep_emp_left_inv _ hf hff)) (IProp.entails_refl _)) _ hInv)
    intro rv h1 hPost1
    wp_auto
    unfold dynNappendSummary DynAppendPost
    have hTooBigN : m.data.length + add.length + 1 > m.toobig := by omega
    simp only [hTooBigN, ↓reduceIte]
    rcases hPost1 with ⟨hSf1, hR1, hc1', rfl, hFuel1, hPF, hRG, hc2', rfl,
      ⟨_, _, _, hEqE, ⟨_, rfl⟩, hFG⟩, hRS⟩
    rw [L.sepAlg.op_emp_left] at hEqE; subst hEqE
    have hComb : (DynbufInv L prog.tags b off lo hi (free m) ∗
        (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
         (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))
        (L.sepAlg.op hSf1 (L.sepAlg.op hPF hRG)) := by
      have hRaw : (L.StackFuel 1 ∗
          ((DynbufInv L prog.tags b off lo hi (free m) ∗ CurlFreeGlobal L prog.tags) ∗
           (CurlReallocGlobal L prog.tags ∗ L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))
          (L.sepAlg.op hSf1 (L.sepAlg.op hPF hRG)) :=
        ⟨hSf1, L.sepAlg.op hPF hRG, hc1', rfl, hFuel1, ⟨hPF, hRG, hc2', rfl, hFG, hRS⟩⟩
      sep_cancel
    exact IProp.sep_mono (fun _ (he : IProp.emp _) => ⟨rfl, he⟩) (IProp.entails_refl _) _
      (IProp.sep_emp_left_inv _ _ hComb)
  -- Branch 2: `fit ≤ s->toobig`
  · have hfitLe : m.data.length + add.length + 1 ≤ m.toobig := by omega
    have hFitComm : (add.length : Int) + (m.data.length : Int) + 1 = (fit : Int) := by omega
    wp_auto
    by_cases ha0 : m.allc = 0
    · -- Sub-branch 2a: `!a` (`m.allc = 0`)
      wp_auto
      by_cases h32 : (32 : Int) > (m.toobig : Int)
      · have hHa0 : Unit → m.allc = 0 := fun _ => ha0; clear ha0
        wp_auto
        have ha0 := hHa0 ()
        have hCapEq : m.toobig = nextCap m.allc fit m.toobig := by
          unfold nextCap dynInit; simp [ha0, show 32 > m.toobig by omega]
        refine dyn_nappend_tail_wp L prog b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add bufr m.toobig _ _
          hCapEq hFreeValid hReallocNotFn hMemcpyNotFn hTag hAlloc hMem hwf hoff hlo hhi hfitLe
          hOffSrc hLoSrc hHiSrc hSzSrc ?_ ?_ ?_ ?_ ?_ ?_ hHAll0 <;> rfl
      · wp_auto
        by_cases hFit32 : (add.length : Int) + (m.data.length : Int) + 1 < 32
        · have hHa0 : Unit → m.allc = 0 := fun _ => ha0; clear ha0
          wp_auto
          have ha0 := hHa0 ()
          have hCapEq : 32 = nextCap m.allc fit m.toobig := by
            unfold nextCap dynInit
            have h1 : ¬ (32 > m.toobig) := by omega
            have h2 : fit < 32 := by omega
            simp [ha0, h1, h2]
          refine dyn_nappend_tail_wp L prog b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add bufr 32 _ _
            hCapEq hFreeValid hReallocNotFn hMemcpyNotFn hTag hAlloc hMem hwf hoff hlo hhi hfitLe
            hOffSrc hLoSrc hHiSrc hSzSrc ?_ ?_ ?_ ?_ ?_ ?_ hHAll0 <;> rfl
        · have hHa0 : Unit → m.allc = 0 := fun _ => ha0; clear ha0
          wp_auto
          have ha0 := hHa0 ()
          have hCapEq : fit = nextCap m.allc fit m.toobig := by
            unfold nextCap dynInit
            have h1 : ¬ (32 > m.toobig) := by omega
            have h2 : ¬ (fit < 32) := by omega
            simp [ha0, h1, h2]
          refine dyn_nappend_tail_wp L prog b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add bufr fit _ _
            hCapEq hFreeValid hReallocNotFn hMemcpyNotFn hTag hAlloc hMem hwf hoff hlo hhi hfitLe
            hOffSrc hLoSrc hHiSrc hSzSrc ?_ ?_ ?_ ?_ ?_ ?_ hHAll0 <;>
            first | rfl | simp [AbsEnv.update, hFitComm]
    · -- Sub-branch 2b: `0 < m.allc` (`while (a < fit) a *= 2; if (a > toobig) a = toobig;`)
      have hAllcPos : 0 < m.allc := Nat.pos_of_ne_zero ha0
      wp_auto
      let hCur := L.sepAlg.op hSf (L.sepAlg.op hDyn hRest1)
      let Inv : Assert L.Heap := fun env' h' =>
        h' = hCur ∧
        ∃ aCur : Nat,
          0 < aCur ∧ aCur < max (m.allc + 1) (2 * fit) ∧
          doubleToFit aCur fit = doubleToFit m.allc fit ∧
          env' "s" = some (.ptr b off lo hi) ∧
          env' "mem" = some (.ptr bSrc offSrc loSrc hiSrc) ∧
          env' "len" = some (.int .u64 add.length) ∧
          env' "idx" = some (.int .u64 m.data.length) ∧
          env' "fit" = some (.int .u64 ((add.length : Int) + (m.data.length : Int) + 1)) ∧
          env' "a" = some (.int .u64 aCur)
      apply L.wp_while prog tu.fns[2]! _ _ Inv _ _ _ _ hCur
      · exact ⟨rfl, m.allc, hAllcPos, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · intro env' h' hInv
        rcases hInv with ⟨rfl, aCur, haPos, haBound, hDblEq, hS', hM', hL', hI', hFit', hA'⟩
        have hACurLt : (aCur : Int) < 2 ^ 64 := by have := hwf.1; have := hwf.2.1; omega
        refine ⟨.int .i32 (if (aCur : Int) < ((add.length : Int) + (m.data.length : Int) + 1) then 1 else 0),
          decide ((aCur : Int) < ((add.length : Int) + (m.data.length : Int) + 1)), ?_, ?_, ?_⟩
        · simp [PureEval.evalExpr, hA', hFit', evalIntBin_u64_lt (by omega) hACurLt (by omega) hFitLt]
        · exact isTruthy_ite_i32 _
        · by_cases hLt : aCur < fit
          · have hLtI : (aCur : Int) < (add.length : Int) + (m.data.length : Int) + 1 := by omega
            simp only [hLtI, decide_true, ↓reduceIte]
            have hMulLt : (aCur : Int) * 2 < 2 ^ 64 := by have := hwf.1; omega
            wp_auto
            refine ⟨rfl, 2 * aCur, by omega, by omega, ?_,
              by simp [AbsEnv.update, hS'], by simp [AbsEnv.update, hM'],
              by simp [AbsEnv.update, hL'], by simp [AbsEnv.update, hI'],
              by simp [AbsEnv.update, hFit'], ?_⟩
            · rw [← hDblEq]; conv => rhs; rw [doubleToFit]
              simp [haPos, hLt]
            · simp [AbsEnv.update]; omega
          · have hNotLtI : ¬ ((aCur : Int) < (add.length : Int) + (m.data.length : Int) + 1) := by omega
            simp only [hNotLtI, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hEqDbl : aCur = doubleToFit m.allc fit := by
              rw [← hDblEq]; rw [doubleToFit]; simp [hLt]
            wp_auto
            by_cases hOver : (aCur : Int) > (m.toobig : Int)
            · wp_auto
              have hCapEq : m.toobig = nextCap m.allc fit m.toobig := by
                unfold nextCap; rw [← hEqDbl]; simp [ha0, show aCur > m.toobig by omega]
              refine dyn_nappend_tail_wp L prog b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add bufr m.toobig _ _
                hCapEq hFreeValid hReallocNotFn hMemcpyNotFn hTag hAlloc hMem hwf hoff hlo hhi hfitLe
                hOffSrc hLoSrc hHiSrc hSzSrc ?_ ?_ ?_ ?_ ?_ ?_ hHAll0 <;>
                first | rfl | simp [AbsEnv.update, hS', hM', hL', hI']
            · wp_auto
              have hCapEq : aCur = nextCap m.allc fit m.toobig := by
                unfold nextCap; rw [← hEqDbl]; simp [ha0, show ¬ (aCur > m.toobig) by omega]
              refine dyn_nappend_tail_wp L prog b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add bufr aCur _ _
                hCapEq hFreeValid hReallocNotFn hMemcpyNotFn hTag hAlloc hMem hwf hoff hlo hhi hfitLe
                hOffSrc hLoSrc hHiSrc hSzSrc ?_ ?_ ?_ ?_ ?_ ?_ hHAll0 <;>
                first | rfl | simp [AbsEnv.update, hS', hM', hL', hI', hA']

/-- Summary for `CURLcode curlx_dyn_addn(struct dynbuf *s, const void *mem, size_t len)`. -/
def dynAddnSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf"), .ptr (.const_ .void), .int .u64]
  retTy := .int .u32
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (args = [.ptr b off lo hi, .ptr bSrc offSrc loSrc hiSrc, .int .u64 add.length] ∧
       add.length < 2 ^ 62 ∧
       0 ≤ offSrc ∧ loSrc ≤ offSrc.toNat ∧ offSrc.toNat + add.length ≤ hiSrc ∧ hiSrc ≤ szSrc) ∗
    (L.StackFuel 2 ∗ DynbufInv L tags b off lo hi m ∗ CurlFreeGlobal L tags ∗
     CurlReallocGlobal L tags ∗
     (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))
  post _args rv :=
    DynAppendPost L tags b off lo hi m bSrc szSrc wSrc offSrc add 2 rv

/-- Automated proof of `curlx_dyn_addn` (`tu.fns[5]!`) — ~25 lines via `wp_auto` + `wp_call_internal_framed`! -/
theorem curlx_dyn_addn_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_addn"⟩ = some tu.fns[5]!)
    (hNappend : L.FnValid prog ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩
      (dynNappendSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add)) :
    L.FnValid prog ⟨none, "curlx_dyn_addn"⟩
      (dynAddnSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.fnValid_of_wp_clean prog tu.fns[5]! _ ["s", "mem", "len"] hFind rfl (by decide) rfl rfl rfl
  intro args h hPre
  rcases hPre with ⟨h0, h1, hc0, rfl, ⟨⟨rfl, hAdd62, hOffSrc, hLoSrc, hHiSrc, hSzSrc⟩, rfl⟩, hBody⟩
  rw [L.sepAlg.op_emp_left]
  have hFuelSplit : (L.StackFuel 1 ∗
      (L.StackFuel 1 ∗ DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags ∗
       CurlReallocGlobal L prog.tags ∗
       (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))) h1 :=
    sep_split_fuel L 1 1 _ hBody
  wp_auto
  apply L.wp_call_internal_framed prog tu.fns[5]! (some "__t0") _
    ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩ (.int .u32)
    [.ptr (.structTy "dynbuf"), .ptr (.const_ (.int .u8)), .int .u64] false _ []
    [.ptr b off lo hi, .ptr bSrc offSrc loSrc hiSrc, .int .u64 add.length] [] []
    (dynNappendSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) IProp.emp
    _ _ _ h1 hNappend rfl rfl rfl rfl
    (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
          AbsEnv.ofParams, AbsEnv.update, String.reduceEq, beq_iff_eq, c_vc])
    rfl (by decide)
    (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rfl
        · exact evalCast_u64_of_bounds (by omega) (by omega))
    (by intro d hd rv h' hP; cases hd
        unfold dynNappendSummary DynAppendPost at hP
        split at hP
        · rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩; rfl
        · rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ | ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ <;> rfl)
    (by intro _ hm; cases hm) (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
    (by
      refine IProp.sep_mono (IProp.entails_refl _) (fun hk hkk => ?_) h1 hFuelSplit
      refine IProp.sep_emp_right_inv _ hk ?_
      refine IProp.sep_mono (fun _ (he : IProp.emp _) => ?_) (IProp.entails_refl _) hk
        (IProp.sep_emp_left_inv _ hk hkk)
      exact ⟨⟨rfl, hAdd62, hOffSrc, hLoSrc, hHiSrc, hSzSrc⟩, he⟩)
  intro rv h2 hPost2
  have hRvCast : PureEval.evalCast (.int .u32) rv = some rv := by
    rcases hPost2 with ⟨_, _, _, _, _, _, _, _, _, hP, _⟩
    unfold dynNappendSummary DynAppendPost at hP
    split at hP
    · rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩; rfl
    · rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ | ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ <;> rfl
  wp_auto
  -- Merge `StackFuel 1` back into `DynAppendPost ... 2 rv`
  have hMergePost : ∀ {m' : DynbufModel} {c : Int} {hX : L.Heap},
      (L.StackFuel 1 ∗
       ((@IProp.pure L.Heap L.sepAlg (rv = .int .u32 c) ∗
         (DynbufInv L prog.tags b off lo hi m' ∗
          (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
           (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))) ∗
        IProp.emp)) hX →
      (@IProp.pure L.Heap L.sepAlg (rv = .int .u32 c) ∗
       (DynbufInv L prog.tags b off lo hi m' ∗
        (L.StackFuel 2 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
         (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some))))) hX := by
    intro m' c hX hIn
    have hReord : ((L.StackFuel 1 ∗ L.StackFuel 1) ∗
        (@IProp.pure L.Heap L.sepAlg (rv = .int .u32 c) ∗
         DynbufInv L prog.tags b off lo hi m' ∗
         CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
         (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (add.map some)))) hX := by
      sep_cancel
    have hMerged := IProp.sep_mono (L.stackFuel_merge 1 1) (IProp.entails_refl _) hX hReord
    sep_cancel
  unfold dynNappendSummary DynAppendPost at hPost2
  unfold dynAddnSummary DynAppendPost
  by_cases hFit : m.data.length + add.length + 1 > m.toobig <;> simp only [hFit, ↓reduceIte] at hPost2 ⊢
  · exact hMergePost hPost2
  · rcases hPost2 with ⟨hSf, hR, hc1, rfl, hFl, hP, hE, hc2, rfl, hL | hR', hEmp⟩
    · left; exact hMergePost ⟨hSf, L.sepAlg.op hP hE, hc1, rfl, hFl, ⟨hP, hE, hc2, rfl, hL, hEmp⟩⟩
    · right; exact hMergePost ⟨hSf, L.sepAlg.op hP hE, hc1, rfl, hFl, ⟨hP, hE, hc2, rfl, hR', hEmp⟩⟩

/-- Summary for `CURLcode curlx_dyn_add(struct dynbuf *s, const char *str)`. -/
def dynAddSummary (L : CProgramLogic) (tags : TypeEnv)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (str : List UInt8) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "dynbuf"), .ptr (.const_ (.int .i8))]
  retTy := .int .u32
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (args = [.ptr b off lo hi, .ptr bSrc offSrc loSrc hiSrc] ∧
       str.all (· != 0) = true ∧ str.length < 2 ^ 62 ∧
       0 ≤ offSrc ∧ loSrc ≤ offSrc.toNat ∧ offSrc.toNat + str.length + 1 ≤ hiSrc ∧ hiSrc ≤ szSrc) ∗
    (L.StackFuel 2 ∗ DynbufInv L tags b off lo hi m ∗ CurlFreeGlobal L tags ∗
     CurlReallocGlobal L tags ∗
     (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (str.map some ++ [some 0])))
  post _args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    DynAppendPost L tags b off lo hi m bSrc szSrc wSrc offSrc str 2 rv ∗
    L.ByteSlice bSrc (offSrc + str.length) [some 0]

/-- Automated proof of `curlx_dyn_add` (`tu.fns[6]!`) — `strlen` + `dyn_nappend`! -/
theorem curlx_dyn_add_valid (L : CProgramLogic) (prog : Program)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (str : List UInt8)
    (hFind : prog.findFn? ⟨none, "curlx_dyn_add"⟩ = some tu.fns[6]!)
    (hStrlenNotFn : prog.findFn? ⟨none, "strlen"⟩ = none)
    (hNappend : L.FnValid prog ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩
      (dynNappendSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str))
    (hMem : MemStrAxioms L) :
    L.FnValid prog ⟨none, "curlx_dyn_add"⟩
      (dynAddSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str) := by
  letI : SepAlg L.Heap := L.sepAlg
  apply L.fnValid_of_wp_clean prog tu.fns[6]! _ ["s", "str"] hFind rfl (by decide) rfl rfl rfl
  intro args h hPre
  rcases hPre with ⟨h0, h1, hc0, rfl, ⟨⟨rfl, hNoNul, hStr62, hOffSrc, hLoSrc, hHiSrc, hSzSrc⟩, rfl⟩, hBody⟩
  rw [L.sepAlg.op_emp_left]
  have hStrLt64 : (str.length : Int) < 2 ^ 64 := by omega
  wp_auto
  -- 1. External `strlen(str)` -> returns `str.length`
  let Pstr : IProp L.Heap := L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (str.map some ++ [some 0])
  let slSum := strlenSummary L bSrc szSrc offSrc str Pstr
  have hSlValid : L.ExtValid "strlen" slSum :=
    hMem.hStrlen bSrc szSrc offSrc str Pstr (by
      intro hP hIn
      rcases hIn with ⟨hA, hB, hc, rfl, hSh, hBs⟩
      exact ⟨L.readable_mono_left bSrc szSrc hA hB hc (L.sharedBlock_readable bSrc szSrc wSrc hA hSh),
        ⟨hB, hA, L.sepAlg.compat_symm hA hB hc, L.sepAlg.op_comm hA hB hc, hBs, trivial⟩⟩)
  apply L.wp_call_ext_framed prog tu.fns[6]! (some "__t0") _ ⟨none, "strlen"⟩
    (.int .u64) [.ptr (.const_ (.int .i8))] false _ []
    [.ptr bSrc offSrc loSrc hiSrc] [] [] slSum
    (L.StackFuel 2 ∗ DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags)
    _ _ _ h1 hStrlenNotFn hSlValid rfl rfl rfl rfl
    (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
          AbsEnv.ofParams, AbsEnv.update, String.reduceEq, beq_iff_eq])
    rfl (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; rfl)
    (by intro d hd rv h' hP; cases hd; rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩
        exact evalCast_u64_of_bounds (by omega) (by omega))
    (by intro _ hm; cases hm) (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
    (by
      have hSplitS : (Pstr ∗
          (L.StackFuel 2 ∗ DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags ∗
           CurlReallocGlobal L prog.tags)) h1 := by
        dsimp only [Pstr]; sep_cancel
      refine IProp.sep_mono (fun hP hPP => ?_) (IProp.entails_refl _) h1 hSplitS
      refine IProp.sep_mono (fun _ (he : IProp.emp _) => ?_) (IProp.entails_refl _) hP
        (IProp.sep_emp_left_inv _ hP hPP)
      exact ⟨⟨loSrc, hiSrc, rfl, hNoNul, by omega, hOffSrc, hLoSrc, hHiSrc, hSzSrc⟩, he⟩)
  intro rv1 h2 hPostSl
  rcases hPostSl with ⟨hp, hr, hcp, rfl, ⟨_, _, _, hEqP, ⟨rfl, rfl⟩, hPstr⟩, hRestSl⟩
  rw [L.sepAlg.op_emp_left] at hEqP; subst hEqP
  -- Split `ByteSlice bSrc offSrc (str.map some ++ [some 0])` into payload + trailing NUL frame
  have hState2 : (L.StackFuel 1 ∗
      (L.StackFuel 1 ∗ DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags ∗
       CurlReallocGlobal L prog.tags ∗
       (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (str.map some))) ∗
      L.ByteSlice bSrc (offSrc + str.length) [some 0]) (L.sepAlg.op hp hr) := by
    have hRaw : (Pstr ∗
        (L.StackFuel 2 ∗ DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags ∗
         CurlReallocGlobal L prog.tags)) (L.sepAlg.op hp hr) := ⟨hp, hr, hcp, rfl, hPstr, hRestSl⟩
    have hSplit1 : ((L.SharedBlock bSrc szSrc wSrc ∗
        (L.ByteSlice bSrc offSrc (str.map some) ∗ L.ByteSlice bSrc (offSrc + str.length) [some 0])) ∗
        (L.StackFuel 2 ∗ DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags ∗
         CurlReallocGlobal L prog.tags)) (L.sepAlg.op hp hr) := by
      refine IProp.sep_mono (IProp.sep_mono (IProp.entails_refl _) ?_) (IProp.entails_refl _) _ hRaw
      intro hb hbs
      simpa [List.length_map] using L.byteSlice_split bSrc offSrc (str.map some) [some 0] hb hbs
    have hSplit2 : (L.StackFuel 2 ∗
        (DynbufInv L prog.tags b off lo hi m ∗ CurlFreeGlobal L prog.tags ∗
         CurlReallocGlobal L prog.tags ∗
         L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (str.map some) ∗
         L.ByteSlice bSrc (offSrc + str.length) [some 0])) (L.sepAlg.op hp hr) := by
      sep_cancel
    have hSp := sep_split_fuel L 1 1 _ hSplit2
    sep_cancel
  wp_auto
  -- 2. Internal `dyn_nappend(s, (const unsigned char *)str, n)`
  apply L.wp_call_internal_framed prog tu.fns[6]! (some "__t2") _
    ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩ (.int .u32)
    [.ptr (.structTy "dynbuf"), .ptr (.const_ (.int .u8)), .int .u64] false _ []
    [.ptr b off lo hi, .ptr bSrc offSrc loSrc hiSrc, .int .u64 str.length] [] []
    (dynNappendSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str)
    (L.ByteSlice bSrc (offSrc + str.length) [some 0])
    _ _ _ _ hNappend rfl rfl rfl rfl
    (by simp [PureEval.evalRichExprList, PureEval.evalRichExpr, PureEval.evalExpr,
          AbsEnv.ofParams, AbsEnv.update, String.reduceEq, beq_iff_eq, c_vc])
    rfl (by decide)
    (by intro t v hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rfl
        · exact evalCast_u64_of_bounds (by omega) (by omega))
    (by intro d hd rv h' hP; cases hd
        unfold dynNappendSummary DynAppendPost at hP
        split at hP
        · rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩; rfl
        · rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ | ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ <;> rfl)
    (by intro _ hm; cases hm) (by intro _ _ hm; cases hm) (by intro _ _ hm; cases hm)
    (by
      refine IProp.sep_mono (IProp.entails_refl _)
        (IProp.sep_mono (fun hk hkk => ?_) (IProp.entails_refl _)) _ hState2
      refine IProp.sep_mono (fun _ (he : IProp.emp _) => ?_) (IProp.entails_refl _) hk
        (IProp.sep_emp_left_inv _ hk hkk)
      exact ⟨⟨rfl, hStr62, hOffSrc, hLoSrc, by omega, hSzSrc⟩, he⟩)
  intro rv2 h3 hPost3
  have hRvCast : PureEval.evalCast (.int .u32) rv2 = some rv2 := by
    rcases hPost3 with ⟨_, _, _, _, _, _, _, _, _, hP, _⟩
    unfold dynNappendSummary DynAppendPost at hP
    split at hP
    · rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩; rfl
    · rcases hP with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ | ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ <;> rfl
  wp_auto
  -- Merge `StackFuel 1` into `DynAppendPost ... 2 rv2 ∗ ByteSlice ... [some 0]`
  have hMergePost : ∀ {m' : DynbufModel} {c : Int} {hX : L.Heap},
      (L.StackFuel 1 ∗
       ((@IProp.pure L.Heap L.sepAlg (rv2 = .int .u32 c) ∗
         (DynbufInv L prog.tags b off lo hi m' ∗
          (L.StackFuel 1 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
           (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (str.map some))))) ∗
        L.ByteSlice bSrc (offSrc + str.length) [some 0])) hX →
      ((@IProp.pure L.Heap L.sepAlg (rv2 = .int .u32 c) ∗
        (DynbufInv L prog.tags b off lo hi m' ∗
         (L.StackFuel 2 ∗ CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
          (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (str.map some))))) ∗
       L.ByteSlice bSrc (offSrc + str.length) [some 0]) hX := by
    intro m' c hX hIn
    have hReord : ((L.StackFuel 1 ∗ L.StackFuel 1) ∗
        (@IProp.pure L.Heap L.sepAlg (rv2 = .int .u32 c) ∗
         DynbufInv L prog.tags b off lo hi m' ∗
         CurlFreeGlobal L prog.tags ∗ CurlReallocGlobal L prog.tags ∗
         (L.SharedBlock bSrc szSrc wSrc ∗ L.ByteSlice bSrc offSrc (str.map some)) ∗
         L.ByteSlice bSrc (offSrc + str.length) [some 0])) hX := by
      sep_cancel
    have hMerged := IProp.sep_mono (L.stackFuel_merge 1 1) (IProp.entails_refl _) hX hReord
    sep_cancel
  rcases hPost3 with ⟨hSf, hR, hc1, rfl, hFl, hP, hNul, hc2, rfl, hPostDyn, hBsNul⟩
  unfold dynNappendSummary DynAppendPost at hPostDyn
  unfold dynAddSummary DynAppendPost
  by_cases hFit : m.data.length + str.length + 1 > m.toobig <;> simp only [hFit, ↓reduceIte] at hPostDyn ⊢
  · exact hMergePost ⟨hSf, L.sepAlg.op hP hNul, hc1, rfl, hFl, ⟨hP, hNul, hc2, rfl, hPostDyn, hBsNul⟩⟩
  · rcases hPostDyn with hOom | hOk
    · have hM := hMergePost ⟨hSf, L.sepAlg.op hP hNul, hc1, rfl, hFl, ⟨hP, hNul, hc2, rfl, hOom, hBsNul⟩⟩
      exact IProp.sep_mono (fun _ h => Or.inl h) (IProp.entails_refl _) _ hM
    · have hM := hMergePost ⟨hSf, L.sepAlg.op hP hNul, hc1, rfl, hFl, ⟨hP, hNul, hc2, rfl, hOk, hBsNul⟩⟩
      exact IProp.sep_mono (fun _ h => Or.inr h) (IProp.entails_refl _) _ hM

end Curl.Proof.DynbufAuto
