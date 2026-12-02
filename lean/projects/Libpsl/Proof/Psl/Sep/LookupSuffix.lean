import Libpsl
import Libpsl.Proof.Psl.Sep.Specs
import Libpsl.Proof.Psl.Sep.CallMacros
import Libpsl.Proof.Psl.Sep.LookupOwnership

/-!
# `lookup_suffix` and Vector/DAFSA Lookup Helpers (`Libpsl.Proof.Psl.Sep.LookupSuffix`)

Closes the remaining internal query path of `src/psl.c` in `SepLogic`:
- `suffix_compare`
- `suffix_compare_array`
- `vector_get`
- `vector_find` (for `0 ≤ v->cur ≤ 2^30`, avoiding the C99 `(l + r) / 2` signed-overflow UB)
- `lookup_suffix` (both the built-in / loaded DAFSA path via `LookupStringInFixedSet`
  and the empty / vector-backed loaded path via `vector_get` / `vector_find`)

Defines `queryCtxInv`, the concrete `CtxInv` covering:
1. `&builtin_psl` (the compiled-in DAFSA `kDafsa[56267]`),
2. loaded DAFSA contexts (`dafsa != NULL`, `dafsa_size` readable bytes),
3. loaded empty contexts (`dafsa == NULL`, `suffixes == NULL`), and
4. loaded vector contexts (`dafsa == NULL`, `suffixes != NULL`, `0 ≤ cur ≤ 2^30`).
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-! ## 1. Struct Layouts & Concrete Context Invariant -/

/-- The scalar members of `psl_entry_t` after `label_buf[128]`. -/
def entryL : SLayout where
  size := 144
  align := 8
  cells := [("label", 128, strP), ("length", 136, .int .u16),
    ("nlabels", 138, .int .u8), ("flags", 139, .int .u8)]

/-- All scalar members of `psl_vector_t`. -/
def vecL : SLayout where
  size := 24
  align := 8
  cells := [("cmp", 0, cmpT), ("entry", 8, .ptr (.ptr entryT)),
    ("max", 16, .int .i32), ("cur", 20, .int .i32)]

theorem hasLayout_entryL (tags : TypeEnv) : HasLayout tags entryT entryL := by
  have hs0 : sizeofTy tags (.array (.int .i8) (some 128)) = 128 := by
    rw [sizeofTy_array, sizeofTy_scalar tags (sk := .int .i8) rfl]; rfl
  have ha0 : alignofTy tags (.array (.int .i8) (some 128)) = 1 := by
    rw [alignofTy_array, alignofTy_scalar tags (sk := .int .i8) rfl]; rfl
  have hs1 : sizeofTy tags strP = 8 := sizeofTy_scalar tags (sk := .ptr) rfl
  have ha1 : alignofTy tags strP = 8 := alignofTy_scalar tags (sk := .ptr) rfl
  have hs2 : sizeofTy tags (.int .u16) = 2 := sizeofTy_scalar tags (sk := .int .u16) rfl
  have ha2 : alignofTy tags (.int .u16) = 2 := alignofTy_scalar tags (sk := .int .u16) rfl
  have hs3 : sizeofTy tags (.int .u8) = 1 := sizeofTy_scalar tags (sk := .int .u8) rfl
  have ha3 : alignofTy tags (.int .u8) = 1 := alignofTy_scalar tags (sk := .int .u8) rfl
  refine ⟨fun f o ty hf => ?_⟩
  simp only [SLayout.find, entryL, List.lookup] at hf
  split at hf
  · cases hf; rename_i heq; have : f = "label" := by simpa using heq
    subst this
    simp [fieldLayout?, CTy.unqual, findStructField, hs0, ha0, ha1, memberBit, alignUp, CTy.bitWidth?]
  · split at hf
    · cases hf; rename_i heq; have : f = "length" := by simpa using heq
      subst this
      simp [fieldLayout?, CTy.unqual, findStructField, hs0, ha0, hs1, ha1, ha2, memberBit, alignUp, CTy.bitWidth?]
    · split at hf
      · cases hf; rename_i heq; have : f = "nlabels" := by simpa using heq
        subst this
        simp [fieldLayout?, CTy.unqual, findStructField, hs0, ha0, hs1, ha1, hs2, ha2, ha3, memberBit, alignUp, CTy.bitWidth?]
      · split at hf
        · cases hf; rename_i heq; have : f = "flags" := by simpa using heq
          subst this
          simp [fieldLayout?, CTy.unqual, findStructField, hs0, ha0, hs1, ha1, hs2, ha2, hs3, ha3, memberBit, alignUp, CTy.bitWidth?]
        · cases hf

theorem hasSize_entryL (tags : TypeEnv) : HasSize tags entryT entryL :=
  hasSize_of_tags 4 (by rfl) (by cases tags <;> simp [Nat.ble]) rfl rfl

theorem hasLayout_vecL (tags : TypeEnv) : HasLayout tags vectorT vecL := by
  have hs0 : sizeofTy tags cmpT = 8 := sizeofTy_fnPtr tags _ _ _
  have ha0 : alignofTy tags cmpT = 8 := alignofTy_fnPtr tags _ _ _
  have hs1 : sizeofTy tags (.ptr (.ptr entryT)) = 8 := sizeofTy_scalar tags (sk := .ptr) rfl
  have ha1 : alignofTy tags (.ptr (.ptr entryT)) = 8 := alignofTy_scalar tags (sk := .ptr) rfl
  have hs2 : sizeofTy tags (.int .i32) = 4 := sizeofTy_scalar tags (sk := .int .i32) rfl
  have ha2 : alignofTy tags (.int .i32) = 4 := alignofTy_scalar tags (sk := .int .i32) rfl
  refine ⟨fun f o ty hf => ?_⟩
  simp only [SLayout.find, vecL, List.lookup] at hf
  split at hf
  · cases hf; rename_i heq; have : f = "cmp" := by simpa using heq
    subst this
    simp [fieldLayout?, CTy.unqual, findStructField, ha0, memberBit, alignUp, CTy.bitWidth?]
  · split at hf
    · cases hf; rename_i heq; have : f = "entry" := by simpa using heq
      subst this
      simp [fieldLayout?, CTy.unqual, findStructField, hs0, ha0, ha1, memberBit, alignUp, CTy.bitWidth?]
    · split at hf
      · cases hf; rename_i heq; have : f = "max" := by simpa using heq
        subst this
        simp [fieldLayout?, CTy.unqual, findStructField, hs0, ha0, hs1, ha1, ha2, memberBit, alignUp, CTy.bitWidth?]
      · split at hf
        · cases hf; rename_i heq; have : f = "cur" := by simpa using heq
          subst this
          simp [fieldLayout?, CTy.unqual, findStructField, hs0, ha0, hs1, ha1, hs2, ha2, memberBit, alignUp, CTy.bitWidth?]
        · cases hf

/-- `n` concrete readable bytes starting at `(b, o)` in `F` (no requirement on bytes `< o`). -/
def FBytes (F : PMem) (b : BlockId) (o : Int) (n : Nat) : Prop :=
  0 ≤ o ∧ ∃ blk, F b = some blk ∧ o.toNat + n ≤ blk.size ∧
    ∀ j, j < n → ∃ u : UInt8, blk.bytes (o.toNat + j) = .byte u

theorem FBytes.mono {F F' : PMem} {b : BlockId} {o : Int} {n : Nat}
    (h : FBytes F b o n) (hsub : PMem.Sub F F') : FBytes F' b o n := by
  obtain ⟨ho, blk, hF, hsz, hby⟩ := h
  exact ⟨ho, blk, hsub b blk hF, hsz, hby⟩

theorem FBytes.of_farr {tags : TypeEnv} {F : PMem} {b : BlockId} {o : Int} {len n : Nat}
    (harr : FArr tags F b (.int .i8) len) (ho : 0 ≤ o) (hhi : o + n ≤ len) :
    FBytes F b o n := by
  obtain ⟨blk, hF, hsz, hrd⟩ := harr
  rw [ByteTy.sizeof tags ⟨rfl, rfl⟩, Nat.mul_one] at hsz
  refine ⟨ho, blk, hF, by omega, fun j hj => ?_⟩
  have hlt : o.toNat + j < len := by omega
  obtain ⟨v, hv⟩ := hrd (o.toNat + j) hlt (memOfBlock b blk) b (memOfBlock_blocks b blk)
  rw [ByteTy.sizeof tags ⟨rfl, rfl⟩] at hv
  simp only [Int.ofNat_one, Int.mul_one] at hv
  obtain ⟨u, hu⟩ := byte_of_readVal (o := ((o.toNat + j : Nat) : Int))
    (memOfBlock_blocks b blk) (k := .i8) ⟨rfl, rfl⟩ (by omega) (by omega) hv
  have hidx : (max o 0 + (j : Int)).toNat = o.toNat + j := by omega
  exact ⟨u, by simpa [hidx] using hu⟩

/-- A read-only `psl_entry_t` key at `(eb, 0)` in `F` whose `label`, `length`, and `nlabels`
are initialized and whose `label` points to `length` bytes (`flags` need not be initialized,
as in `lookup_suffix`'s stack-allocated search key `suffix`). -/
def EntryKeyRO (tags : TypeEnv) (F : PMem) (eb : BlockId) : Prop :=
  ∃ (evals : String → Option Val) (lb : BlockId) (lo : Int) (elen : BitVec 16) (nl : BitVec 8),
    FObj tags F eb entryL evals ∧
    evals "label" = some (.ptr lb (Int64.ofInt lo)) ∧
    evals "length" = some (.int .u16 elen) ∧
    evals "nlabels" = some (.int .u8 nl) ∧
    FBytes F lb lo elen.toNat

theorem EntryKeyRO.mono {tags : TypeEnv} {F F' : PMem} {eb : BlockId}
    (h : EntryKeyRO tags F eb) (hsub : PMem.Sub F F') : EntryKeyRO tags F' eb := by
  obtain ⟨evals, lb, lo, elen, nl, hobj, hl, hlen, hnl, hby⟩ := h
  exact ⟨evals, lb, lo, elen, nl, hobj.mono hsub, hl, hlen, hnl, hby.mono hsub⟩

/-- A read-only `psl_entry_t` rule at `(eb, 0)` in `F` (key fields plus initialized `flags`). -/
def EntryRO (tags : TypeEnv) (F : PMem) (eb : BlockId) : Prop :=
  ∃ (evals : String → Option Val) (lb : BlockId) (lo : Int) (elen : BitVec 16) (nl fl : BitVec 8),
    FObj tags F eb entryL evals ∧
    evals "label" = some (.ptr lb (Int64.ofInt lo)) ∧
    evals "length" = some (.int .u16 elen) ∧
    evals "nlabels" = some (.int .u8 nl) ∧
    evals "flags" = some (.int .u8 fl) ∧
    FBytes F lb lo elen.toNat

theorem EntryRO.toKey {tags : TypeEnv} {F : PMem} {eb : BlockId}
    (h : EntryRO tags F eb) : EntryKeyRO tags F eb := by
  obtain ⟨evals, lb, lo, elen, nl, _, hobj, hl, hlen, hnl, _, hby⟩ := h
  exact ⟨evals, lb, lo, elen, nl, hobj, hl, hlen, hnl, hby⟩

theorem EntryRO.mono {tags : TypeEnv} {F F' : PMem} {eb : BlockId}
    (h : EntryRO tags F eb) (hsub : PMem.Sub F F') : EntryRO tags F' eb := by
  obtain ⟨evals, lb, lo, elen, nl, fl, hobj, hl, hlen, hnl, hfl, hby⟩ := h
  exact ⟨evals, lb, lo, elen, nl, fl, hobj.mono hsub, hl, hlen, hnl, hfl, hby.mono hsub⟩

/-- A read-only `psl_entry_t *` cell at `(b, o)` in `F` pointing to an `EntryKeyRO` block. -/
def FPtrToEntry (tags : TypeEnv) (F : PMem) (b : BlockId) (o : Int) : Prop :=
  ∃ blk eb, F b = some blk ∧ 0 ≤ o ∧ o + 8 ≤ blk.size ∧
    (∀ m : Mem, m.blocks b = some blk →
      readVal tags m b (Int64.ofInt o) (.ptr entryT) = some (.ptr eb 0)) ∧
    EntryKeyRO tags F eb

theorem FPtrToEntry.mono {tags : TypeEnv} {F F' : PMem} {b : BlockId} {o : Int}
    (h : FPtrToEntry tags F b o) (hsub : PMem.Sub F F') : FPtrToEntry tags F' b o := by
  obtain ⟨blk, eb, hF, ho, hsz, hrd, hent⟩ := h
  exact ⟨blk, eb, hsub b blk hF, ho, hsz, hrd, hent.mono hsub⟩

/-- A read-only `psl_vector_t` at `(vb, 0)` in `F` with `cmp = suffix_compare_array`,
`0 ≤ cur ≤ 2^30`, and `cur` valid `EntryRO` elements. -/
def VectorRO (tags : TypeEnv) (F : PMem) (vb : BlockId) : Prop :=
  ∃ (vvals : String → Option Val) (ab : BlockId) (maxv curv : BitVec 32) (entPtrs : Nat → BlockId),
    FObj tags F vb vecL vvals ∧
    vvals "cmp" = some (.fnPtr "suffix_compare_array") ∧
    vvals "entry" = some (.ptr ab 0) ∧
    vvals "max" = some (.int .i32 maxv) ∧
    vvals "cur" = some (.int .i32 curv) ∧
    0 ≤ curv.toInt ∧
    ∃ ablk, F ab = some ablk ∧
      curv.toInt.toNat * 8 ≤ ablk.size ∧
      Mem.isAligned ablk 0 8 = true ∧
      ∀ i, i < curv.toInt.toNat →
        (∀ (m : Mem) (b' : BlockId), m.blocks b' = some ablk →
          readVal tags m b' (Int64.ofInt ((i : Int) * 8)) (.ptr entryT) =
            some (.ptr (entPtrs i) 0)) ∧
        EntryRO tags F (entPtrs i)

theorem VectorRO.mono {tags : TypeEnv} {F F' : PMem} {vb : BlockId}
    (h : VectorRO tags F vb) (hsub : PMem.Sub F F') : VectorRO tags F' vb := by
  obtain ⟨vvals, ab, maxv, curv, entPtrs, hobj, hcmp, hent, hmax, hcur, hc0,
    ablk, hFa, hsz, hal, hitems⟩ := h
  exact ⟨vvals, ab, maxv, curv, entPtrs, hobj.mono hsub, hcmp, hent, hmax, hcur, hc0,
    ablk, hsub ab ablk hFa, hsz, hal, fun i hi =>
      let ⟨hrd, he⟩ := hitems i hi; ⟨hrd, he.mono hsub⟩⟩

/-- Concrete read-only invariant for any queryable `psl_ctx_t` (`&builtin_psl`, DAFSA,
empty, or vector with `cur ≤ 2^30`). -/
def QueryCtxOk (tags : TypeEnv) (bBuiltin : BlockId) (pb : BlockId) (po : Int64) (F : PMem) : Prop :=
  po = 0 ∧
  (pb = bBuiltin ∨
    ∃ vals : String → Option Val, FObj tags F pb ctxL vals ∧
      (∃ x : BitVec 32, vals "nsuffixes" = some (.int .i32 x)) ∧
      (∃ x : BitVec 32, vals "nexceptions" = some (.int .i32 x)) ∧
      (∃ x : BitVec 32, vals "nwildcards" = some (.int .i32 x)) ∧
      ((∃ (db : BlockId) (dsz : BitVec 64),
          vals "dafsa" = some (.ptr db 0) ∧
          vals "dafsa_size" = some (.int .u64 dsz) ∧
          FArr tags F db (.int .u8) dsz.toNat) ∨
       (vals "dafsa" = some .null ∧ vals "suffixes" = some .null) ∨
       (vals "dafsa" = some .null ∧ ∃ vb : BlockId,
          vals "suffixes" = some (.ptr vb 0) ∧ VectorRO tags F vb)))

def queryCtxInv (tags : TypeEnv) (bBuiltin : BlockId) : CtxInv where
  ok := QueryCtxOk tags bBuiltin
  mono := by
    intro b o F F' h hsub
    obtain ⟨rfl, rfl | ⟨vals, hobj, hns, hne, hnw, hkind⟩⟩ := h
    · exact ⟨rfl, .inl rfl⟩
    · refine ⟨rfl, .inr ⟨vals, hobj.mono hsub, hns, hne, hnw, ?_⟩⟩
      rcases hkind with ⟨db, dsz, hd, hsz, harr⟩ | ⟨hd, hs⟩ | ⟨hd, vb, hs, hvec⟩
      · exact .inl ⟨db, dsz, hd, hsz, harr.mono hsub⟩
      · exact .inr (.inl ⟨hd, hs⟩)
      · exact .inr (.inr ⟨hd, vb, hs, hvec.mono hsub⟩)
  builtin := bBuiltin

theorem queryCtxReads (tags : TypeEnv) (bBuiltin : BlockId) :
    CtxReads (queryCtxInv tags bBuiltin) tags where
  read := by
    intro pb po F h
    obtain ⟨rfl, rfl | ⟨vals, hobj, hns, hne, hnw, hkind⟩⟩ := h
    · exact ⟨rfl, .inl rfl⟩
    · refine ⟨rfl, .inr ⟨vals, hobj, ?_, hns, hne, hnw⟩⟩
      rcases hkind with ⟨db, _, hd, _, _⟩ | ⟨hd, _⟩ | ⟨hd, _, _, _⟩
      · exact ⟨.ptr db 0, hd, trivial⟩
      · exact ⟨.null, hd, trivial⟩
      · exact ⟨.null, hd, trivial⟩

/-! ## 2. Internal Function Specs for the `lookup_suffix` Subsystem -/

structure StrncmpG where
  b1 : BlockId
  o1 : Int
  b2 : BlockId
  o2 : Int
  n : BitVec 64

/-- `strncmp(s1, s2, n)`: reads at most `n` concrete bytes from each buffer. -/
def strncmpSpec : FnSpec where
  paramTys := [strP, strP, sizeT]
  retTy := .int .i32
  ghost := StrncmpG
  pre := fun g args h =>
    args = [.ptr g.b1 (Int64.ofInt g.o1), .ptr g.b2 (Int64.ofInt g.o2), .int .u64 g.n] ∧
    sepList [] h
  ro := fun g _ F => FBytes F g.b1 g.o1 g.n.toNat ∧ FBytes F g.b2 g.o2 g.n.toNat
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- `suffix_compare(s1, s2)`: both point to `EntryKeyRO` structs in `F`. -/
def suffixCompareSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ entryT), .ptr (.const_ entryT)]
  retTy := .int .i32
  ghost := BlockId × BlockId
  pre := fun g args h => args = [.ptr g.1 0, .ptr g.2 0] ∧ sepList [] h
  ro := fun g _ F => EntryKeyRO tags F g.1 ∧ EntryKeyRO tags F g.2
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

structure CmpArrG where
  b1 : BlockId
  o1 : Int
  b2 : BlockId
  o2 : Int

/-- `suffix_compare_array(s1, s2)`: each points to a `psl_entry_t *` cell in `F`. -/
def suffixCompareArraySpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ .void), .ptr (.const_ .void)]
  retTy := .int .i32
  ghost := CmpArrG
  pre := fun g args h =>
    args = [.ptr g.b1 (Int64.ofInt g.o1), .ptr g.b2 (Int64.ofInt g.o2)] ∧ sepList [] h
  ro := fun g _ F => FPtrToEntry tags F g.b1 g.o1 ∧ FPtrToEntry tags F g.b2 g.o2
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- `vector_get(v, pos)`: returns `NULL` or a pointer to an `EntryRO` block in `F`.
We carry the target `eb` in the postcondition via `EntryRO` existence directly?
Since `FnSpec.post` does not receive `F`, we record `v = .null ∨ ∃ eb, rv = .ptr eb 0 ∧ ...`
via the ghost `entPtrs` and `cur` of `v`! -/
structure VecGetG where
  vb : BlockId
  cur : Nat
  entPtrs : Nat → BlockId

def vectorGetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ vectorT), .int .i32]
  retTy := .ptr entryT
  ghost := VecGetG
  pre := fun g args h =>
    (∃ (vv : Val) (pos : BitVec 32), args = [vv, .int .i32 pos] ∧
      (vv = .null ∨ vv = .ptr g.vb 0)) ∧ sepList [] h
  ro := fun g args F => args.head? ≠ some .null →
    ∃ (vvals : String → Option Val) (ab : BlockId) (maxv curv : BitVec 32),
      FObj tags F g.vb vecL vvals ∧
      vvals "cmp" = some (.fnPtr "suffix_compare_array") ∧
      vvals "entry" = some (.ptr ab 0) ∧
      vvals "max" = some (.int .i32 maxv) ∧
      vvals "cur" = some (.int .i32 curv) ∧
      0 ≤ curv.toInt ∧ curv.toInt.toNat = g.cur ∧
      ∃ ablk, F ab = some ablk ∧ g.cur * 8 ≤ ablk.size ∧ Mem.isAligned ablk 0 8 = true ∧
        ∀ i, i < g.cur →
          (∀ (m : Mem) (b' : BlockId), m.blocks b' = some ablk →
            readVal tags m b' (Int64.ofInt ((i : Int) * 8)) (.ptr entryT) =
              some (.ptr (g.entPtrs i) 0)) ∧
          EntryRO tags F (g.entPtrs i)
  post := fun g _ rv h =>
    (rv = .null ∨ ∃ i, i < g.cur ∧ rv = .ptr (g.entPtrs i) 0) ∧ sepList [] h

/-- `vector_find(v, elem)`: `v` is null or `VectorRO`, `elem` is `EntryKeyRO`. -/
def vectorFindSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ vectorT), .ptr entryT]
  retTy := .int .i32
  ghost := BlockId × BlockId
  pre := fun g args h =>
    (∃ vv : Val, args = [vv, .ptr g.2 0] ∧ (vv = .null ∨ vv = .ptr g.1 0)) ∧ sepList [] h
  ro := fun g args F => (args.head? ≠ some .null → VectorRO tags F g.1) ∧ EntryKeyRO tags F g.2
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- Spec table for `lookup_suffix` and its callees. -/
def lsSpecs (tags : TypeEnv) (bBuiltin : BlockId) : List (String × FnSpec) := [
  ("LookupStringInFixedSet", Libpsl.LookupSafety.lookupSpec tags),
  ("memchr", memchrSpec tags),
  ("strncmp", strncmpSpec),
  ("suffix_compare", suffixCompareSpec tags),
  ("suffix_compare_array", suffixCompareArraySpec tags),
  ("vector_get", vectorGetSpec tags),
  ("vector_find", vectorFindSpec tags),
  ("lookup_suffix", lookupSuffixSpec (queryCtxInv tags bBuiltin) tags)
]

def lsΓ (tags : TypeEnv) (bBuiltin : BlockId) : SpecTable :=
  SpecTable.ofList (lsSpecs tags bBuiltin)

/-! ## 3. Linking Facts & Globals for `lookup_suffix` -/

def lsCallers : List String :=
  ["suffix_compare", "suffix_compare_array", "vector_find", "lookup_suffix"]

def lsCallees : List String :=
  ["strncmp", "suffix_compare", "suffix_compare_array", "vector_get", "vector_find",
   "LookupStringInFixedSet", "memchr"]

structure LSLinked (prog : Prog) : Prop where
  suffix_compare : prog.fns "suffix_compare" = some pslTU_fn_suffix_compare
  suffix_compare_array : prog.fns "suffix_compare_array" = some pslTU_fn_suffix_compare_array
  vector_get : prog.fns "vector_get" = some pslTU_fn_vector_get
  vector_find : prog.fns "vector_find" = some pslTU_fn_vector_find
  lookup_suffix : prog.fns "lookup_suffix" = some pslTU_fn_lookup_suffix
  proto_strncmp : prog.fnProtos "strncmp" = some (.int .i32, [strP, strP, sizeT], false)
  proto_suffix_compare : prog.fnProtos "suffix_compare" =
    some (.int .i32, [.ptr (.const_ entryT), .ptr (.const_ entryT)], false)
  proto_vector_get : prog.fnProtos "vector_get" =
    some (.ptr entryT, [.ptr (.const_ vectorT), .int .i32], false)
  proto_vector_find : prog.fnProtos "vector_find" =
    some (.int .i32, [.ptr (.const_ vectorT), .ptr entryT], false)
  proto_LookupStringInFixedSet : prog.fnProtos "LookupStringInFixedSet" =
    some (.int .i32, [Libpsl.LookupSafety.u8p, sizeT, strP, sizeT], false)
  proto_memchr : prog.fnProtos "memchr" =
    some (.ptr .void, [.ptr (.const_ .void), .int .i32, sizeT], false)
  ctx_layout : HasLayout prog.tags (.structTy "psl_ctx_st") ctxL
  no_enum : ∀ x, x ∈ lsCallees → enumConst? prog.tags x = none
  unbound : ∀ f x, f ∈ lsCallers → x ∈ lsCallees →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none

/-- Persistent globals read by `lookup_suffix`: `builtin_psl` and `kDafsa[56267]`. -/
structure LSGlobals (prog : Prog) (G : PMem) (bBuiltin : BlockId) : Prop where
  builtin : (prog.fnStatics "lookup_suffix" ++ prog.globalEnv).lookup "builtin_psl" =
    some (bBuiltin, builtinTy)
  kDafsa : ∃ bk,
    (prog.fnStatics "lookup_suffix" ++ prog.globalEnv).lookup "kDafsa" =
      some (bk, .array (.const_ (.int .u8)) (some 56267)) ∧
    FArr prog.tags G bk (.int .u8) 56267

/-! ## 4. Low-Level Step Helpers for `FObj` / Pointer Arrays / Casts -/

private theorem readVal_ptr_cast {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64} {eb : BlockId}
    (hrd : readVal tags m b o (.ptr entryT) = some (.ptr eb 0)) :
    readVal tags m b o (.const_ (.ptr entryT)) = some (.ptr eb 0) := by
  simpa [readVal, CTy.unqual] using hrd

/-- Dereference a read-only `psl_entry_t *const *` pointing into `F`. -/
private theorem SafeN.deref_ptr_entry_frame {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b eb : BlockId} {o : Int} {blk : Block} {pty : CTy}
    {atoms : List HProp} {F : PMem} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hF : F b = some blk)
    (hpty : pty.unqual = .ptr (.const_ (.ptr entryT)))
    (hrd : ∀ m' : Mem, m'.blocks b = some blk →
      readVal prog.tags m' b (Int64.ofInt o) (.ptr entryT) = some (.ptr eb 0))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr eb 0) (CTy.const_ (.ptr entryT)).decay) fs) ctx [])
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt o)) pty) (.derefF .rval :: fs)) ctx [])
        env blks m os k) := by
  have hbm : m.blocks b = some blk := hS.frame_block hF
  have hrd' : readVal prog.tags m b (Int64.ofInt o) (.const_ (.ptr entryT)) = some (.ptr eb 0) :=
    readVal_ptr_cast (hrd m hbm)
  have hstep : stepExprPure prog cfg env m []
      (.ret (.rval (.ptr b (Int64.ofInt o)) pty) (.derefF .rval :: fs)) =
      some (.ret (.rval (.ptr eb 0) (CTy.const_ (.ptr entryT)).decay) fs, m, []) := by
    simp [stepExprPure, hpty, readPlace, CTy.unqual, ModSet.conflicts, hrd', CTy.decay]
  exact SafeN.of_exprPure hstep hk

/-- Compute `&v->entry[m]` (lvalue address) on a `psl_entry_t **` in `F`. -/
private theorem SafeN.index_ptr_lval_frame {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {blk : Block} {iv : BitVec 32} {pty : CTy}
    {atoms : List HProp} {F : PMem} {fs : List ExprFrame} {ctx : ExprCtx}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hF : F b = some blk)
    (hpty : pty.unqual = .ptr (.ptr entryT))
    (h0 : 0 ≤ iv.toInt) (hhi : iv.toInt * 8 ≤ blk.size)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (iv.toInt * 8)) (.ptr entryT)) fs) ctx [])
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 iv) (.int .i32))
        (.indexIdxF .lval (.ptr b 0) pty :: fs)) ctx []) env blks m os k) := by
  have hbm : m.blocks b = some blk := hS.frame_block hF
  have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b 0) (.ptr entryT) iv.toInt =
      some (.ptr b (Int64.ofInt (iv.toInt * 8))) := by
    have hmax : (max 1 (sizeofTy prog.tags (.ptr entryT)) : Int) = 8 := by rw [hsz8]; decide
    have h := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := .ptr entryT) (idx := iv.toInt)
      hbm (by rw [hmax]; omega) (by rw [hmax]; omega)
    rwa [hmax] at h
  have hadd' : evalPtrAdd cfg prog.tags m (.ptr b 0) (.ptr entryT)
      (@BitVec.toInt IntKind.i32.bits iv) = some (.ptr b (Int64.ofInt (iv.toInt * 8))) := hadd
  have hstep : stepExprPure prog cfg env m []
      (.ret (.rval (.int .i32 iv) (.int .i32)) (.indexIdxF .lval (.ptr b 0) pty :: fs)) =
      some (.ret (.lval b (Int64.ofInt (iv.toInt * 8)) (.ptr entryT)) fs, m, []) := by
    dsimp only [stepExprPure, valAsInt?, IntKind.signed]
    simp only [hpty, ↓reduceIte, readPlace, bind, Option.bind]
    rw [hadd']
    rfl
  exact SafeN.of_exprPure hstep hk

/-- Compute `(r - l) / 2` and `l + (r - l) / 2` in signed 32-bit `int` for any `0 ≤ l ≤ r`. -/
private theorem div2_i32_mid (l r : BitVec 32) (hl0 : 0 ≤ l.toInt) (hlr : l.toInt ≤ r.toInt) :
    evalIntBinary .div (.int .i32 (BitVec.ofInt 32 (r.toInt - l.toInt))) (.int .i32 (BitVec.ofInt 32 2)) =
      some (.int .i32 (BitVec.ofInt 32 ((r.toInt - l.toInt).tdiv 2)), .int .i32) ∧
    (BitVec.ofInt 32 ((r.toInt - l.toInt).tdiv 2)).toInt = (r.toInt - l.toInt) / 2 ∧
    l.toInt ≤ (BitVec.ofInt 32 (l.toInt + (BitVec.ofInt 32 ((r.toInt - l.toInt).tdiv 2)).toInt)).toInt ∧
    (BitVec.ofInt 32 (l.toInt + (BitVec.ofInt 32 ((r.toInt - l.toInt).tdiv 2)).toInt)).toInt ≤ r.toInt := by
  have hrlt : r.toInt < 2147483648 := r.toInt_lt
  have hdiff : (BitVec.ofInt 32 (r.toInt - l.toInt)).toInt = r.toInt - l.toInt :=
    ofInt32_toInt_of_range (by omega)
  have hbmod : (r.toInt - l.toInt).bmod 4294967296 = r.toInt - l.toInt := by
    simpa [BitVec.toInt_ofInt] using hdiff
  have hdiv : (r.toInt - l.toInt).tdiv 2 = (r.toInt - l.toInt) / 2 :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hq : (BitVec.ofInt 32 ((r.toInt - l.toInt).tdiv 2)).toInt = (r.toInt - l.toInt) / 2 := by
    rw [hdiv]; exact ofInt32_toInt_of_range (by omega)
  have hsum : (BitVec.ofInt 32 (l.toInt + (BitVec.ofInt 32 ((r.toInt - l.toInt).tdiv 2)).toInt)).toInt =
      l.toInt + (r.toInt - l.toInt) / 2 := by
    rw [hq]; exact ofInt32_toInt_of_range (by omega)
  refine ⟨?_, hq, by omega, by omega⟩
  have hrng : IntKind.i32.inRange ((r.toInt - l.toInt).tdiv 2) = true := by
    rw [hdiv]
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  simp [evalIntBinary, valAsInt?, IntKind.usualArith, IntKind.promote, IntKind.rank,
    IntKind.signed, IntKind.bits, hdiff, hbmod, ofIntExact, hrng]

/-- `u16` decrement-assign `suffix.length -= d` where `d ≤ len.toNat`. -/
private theorem u16_sub_step (len : BitVec 16) (d : Int) (hd0 : 0 ≤ d) (hd1 : d ≤ len.toNat) :
    (BitVec.ofInt 16 ((len.toNat : Int) - d)).toNat = len.toNat - d.toNat := by
  have hl := len.isLt
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

/-- Cast a `size_t` value to `unsigned short`: the result is `≤ n.toNat`. -/
private theorem u16_of_u64_le (n : BitVec 64) :
    (BitVec.ofInt 16 (n.toNat : Int)).toNat ≤ n.toNat := by
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  exact Nat.mod_le _ _

/-- `u8` increment `nl + 1` stays in range when `nl.toNat < 255`. -/
private theorem u8_inc_toNat (nl : BitVec 8) (h : nl.toNat < 255) :
    (BitVec.ofInt 8 ((nl.toNat : Int) + 1)).toNat = nl.toNat + 1 := by
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reducePow]
  omega

/-- Build `FPtrToEntry` from an owned stack slot holding `.ptr eb 0` lent into `PMem.union h2 F`. -/
private theorem fptrToEntry_of_slot {tags : TypeEnv} {atoms : List HProp} {h2 F : PMem}
    {i : Nat} {kd : AllocKind} {b eb : BlockId}
    (hl : sepList atoms h2)
    (hi : nth? atoms i = some (slot tags kd b (.ptr entryT) (some (.ptr eb 0))))
    (hent : EntryKeyRO tags F eb) (hsub : PMem.Sub F (PMem.union h2 F)) :
    FPtrToEntry tags (PMem.union h2 F) b 0 := by
  obtain ⟨h1, hrest, _, rfl, hs, _⟩ := (sepList_nth hi).mp hl
  simp only [slot] at hs
  obtain ⟨blk, rfl, hsz, _, _, _, hrd⟩ := hs
  have hsz8 : sizeofTy tags (.ptr entryT) = 8 := by simp [sizeofTy, sizeofAux]
  rw [hsz8] at hsz
  have hFb : (PMem.union (PMem.union (PMem.single b blk) hrest) F) b = some blk :=
    PMem.union_some.mpr (.inl (PMem.union_some.mpr (.inl (PMem.single_self b blk))))
  refine ⟨blk, eb, hFb, Int.le_refl 0, by omega, ?_, hent.mono hsub⟩
  intro m hm
  exact hrd (.ptr eb 0) rfl m hm

/-- Build `EntryKeyRO` from an owned `sobj` `suffix` lent into `PMem.union h2 F`. -/
private theorem entryKeyRO_of_sobj {tags : TypeEnv} {atoms : List HProp} {h2 F : PMem}
    {i : Nat} {kd : AllocKind} {sb lb : BlockId} {lo : Int} {elen : BitVec 16} {nl : BitVec 8}
    {vals : String → Option Val}
    (hl : sepList atoms h2)
    (hi : nth? atoms i = some (sobj tags kd sb entryL vals))
    (hlab : vals "label" = some (.ptr lb (Int64.ofInt lo)))
    (hlen : vals "length" = some (.int .u16 elen))
    (hnl : vals "nlabels" = some (.int .u8 nl))
    (hby : FBytes F lb lo elen.toNat)
    (hsub : PMem.Sub F (PMem.union h2 F)) :
    EntryKeyRO tags (PMem.union h2 F) sb := by
  have hobj : FObj tags (PMem.union h2 F) sb entryL vals :=
    FObj.of_owned hl hi F
  exact ⟨vals, lb, lo, elen, nl, hobj, hlab, hlen, hnl, hby.mono hsub⟩

/-! ## 5. Function Body Proofs -/

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {bBuiltin : BlockId}

set_option maxHeartbeats 1000000 in
theorem suffix_compare_body (hL : LSLinked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (lsΓ prog.tags bBuiltin) n) :
    BodyValid prog strictC17 ext G n "suffix_compare" pslTU_fn_suffix_compare
      (suffixCompareSpec prog.tags) := by
  have hfl := hasLayout_entryL prog.tags
  have hp1 := hL.proto_strncmp
  have he1 := hL.no_enum "strncmp" (by simp [lsCallees])
  have hu1 := hL.unbound "suffix_compare" "strncmp" (by simp [lsCallers]) (by simp [lsCallees])
  c_intro
  obtain ⟨eb1, eb2⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨⟨ev1, lb1, lo1, len1, nl1, hobj1, hlab1, hlen1, hnl1, hby1⟩,
          ⟨ev2, lb2, lo2, len2, nl2, hobj2, hlab2, hlen2, hnl2, hby2⟩⟩ := hro
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  · -- `s2->nlabels != s1->nlabels`
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  c_steps
  · -- `s1->length != s2->length`
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  -- `s1->length == s2->length`: call `strncmp(s1->label, s2->label, s1->length)`
  have hlenEq : len1.toNat = len2.toNat := by
    have h1 := len1.isLt; have h2 := len2.isLt
    simp only [bmod_4294967296] at hc
    omega
  c_steps
  c_fn_name []
  c_steps
  c_call [] (⟨lb1, lo1, lb2, lo2, BitVec.ofInt 64 (len1.toNat : Int)⟩ : StrncmpG)
    (fun _ hl => ⟨by
      dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
      simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append], hl⟩)
    (fun _ hs => by
      dsimp only [strncmpSpec]
      have hlen64 : (BitVec.ofInt 64 (len1.toNat : Int)).toNat = len1.toNat := by
        have := len1.isLt; rw [BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega
      rw [hlen64]
      exact ⟨hby1.mono hs, hlenEq ▸ hby2.mono hs⟩)
  c_open ⟨⟨r, rfl⟩, hl⟩
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

set_option maxHeartbeats 1000000 in
theorem suffix_compare_array_body (hL : LSLinked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (lsΓ prog.tags bBuiltin) n) :
    BodyValid prog strictC17 ext G n "suffix_compare_array" pslTU_fn_suffix_compare_array
      (suffixCompareArraySpec prog.tags) := by
  have hp1 := hL.proto_suffix_compare
  have he1 := hL.no_enum "suffix_compare" (by simp [lsCallees])
  have hu1 := hL.unbound "suffix_compare_array" "suffix_compare"
    (by simp [lsCallers]) (by simp [lsCallees])
  c_intro
  obtain ⟨b1, o1, b2, o2⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨⟨blk1, eb1, hF1, ho1, hsz1, hrd1, hent1⟩,
          ⟨blk2, eb2, hF2, ho2, hsz2, hrd2, hent2⟩⟩ := hro
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  refine SafeN.deref_ptr_entry_frame hS hF1 rfl hrd1 ?_
  c_steps
  refine SafeN.deref_ptr_entry_frame hS hF2 rfl hrd2 ?_
  c_steps
  c_call [] (eb1, eb2) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => ⟨hent1.mono hs, hent2.mono hs⟩)
  c_open ⟨⟨r, rfl⟩, hl⟩
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

set_option maxHeartbeats 1000000 in
theorem vector_get_body (n : Nat) :
    BodyValid prog strictC17 ext G n "vector_get" pslTU_fn_vector_get
      (vectorGetSpec prog.tags) := by
  have hfl := hasLayout_vecL prog.tags
  c_intro
  obtain ⟨vb, cur, entPtrs⟩ := g
  obtain ⟨⟨vv, pos, rfl, hvv⟩, hl⟩ := hpre
  rcases hvv with rfl | rfl
  · -- `v == NULL`
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    · c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
  · -- `v = .ptr vb 0`
    obtain ⟨vvals, ab, maxv, curv, hobj, hcmp, hent, hmax, hcur, hc0, hcurEq,
      ablk, hFa, hsz, hal, hitems⟩ := hro (by simp)
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    · -- `pos < 0`
      c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
    · -- `pos >= 0`
      c_steps
      · -- `pos >= v->cur`
        c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
      · -- `0 ≤ pos < v->cur`: read `v->entry[pos]`
        dsimp only at hcurEq hsz hitems
        have hpos0 : 0 ≤ pos.toInt := by omega
        have hposLt : pos.toInt < curv.toInt := by omega
        have hi : pos.toInt.toNat < cur := by omega
        have hsz8 : sizeofTy prog.tags (.ptr entryT) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
        have harr : ArrBlk prog.tags (.ptr entryT) cur ablk := by
          refine ⟨by rw [hsz8]; exact hsz, fun i hi' m' b' hbm' => ?_⟩
          rw [hsz8]
          exact ⟨.ptr (entPtrs i) 0, (hitems i hi').1 m' b' hbm'⟩
        c_steps
        refine SafeN.index_frame_value (hS := hS) (hF := hFa) (harr := harr) (idx := pos.toInt)
          rfl rfl rfl rfl (by omega) (by omega) ?_
        intro v _ hv
        have hbm : m1.blocks ab = some ablk := hS.frame_block hFa
        rw [hsz8] at hv
        have hidx : (pos.toInt.toNat : Int) = pos.toInt := Int.toNat_of_nonneg hpos0
        have heq := (hitems pos.toInt.toNat hi).1 m1 ab hbm
        rw [hidx] at heq
        change readVal prog.tags m1 ab (Int64.ofInt (pos.toInt * 8)) entryT.ptr = some v at hv
        rw [heq] at hv
        cases hv
        c_steps
        c_exit (fun _ hl => ⟨.inr ⟨pos.toInt.toNat, hi, rfl⟩, hl⟩)

/-- Loop invariant for `vector_find`: `0 ≤ l`, `r < cur`, `l ≤ cur`, `-1 ≤ r`. -/
structure VfLoop (cur : Int) where
  lv : BitVec 32
  rv : BitVec 32
  mv : Option Val
  resv : Option Val
  hl0 : 0 ≤ lv.toInt
  hl1 : lv.toInt ≤ cur
  hr0 : -1 ≤ rv.toInt
  hr1 : rv.toInt < cur

set_option maxHeartbeats 1000000 in
theorem vector_find_body (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (lsΓ prog.tags bBuiltin) n) :
    BodyValid prog strictC17 ext G n "vector_find" pslTU_fn_vector_find
      (vectorFindSpec prog.tags) := by
  have hfl := hasLayout_vecL prog.tags
  c_intro
  obtain ⟨vb, eb⟩ := g
  obtain ⟨⟨vv, rfl, hvv⟩, hl⟩ := hpre
  obtain ⟨hvec?, hent⟩ := hro
  dsimp only at hvec? hent
  rcases hvv with rfl | rfl
  · -- `v == NULL`
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · -- `v = .ptr vb 0`
    obtain ⟨vvals, ab, maxv, curv, entPtrs, hobj, hcmp, hentry, hmax, hcur, hc0,
      ablk, hFa, hsz, hal, hitems⟩ := hvec? (by simp)
    have hcurLt : curv.toInt < 2147483648 := curv.toInt_lt
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    have h0_32 : (BitVec.ofInt 32 0).toInt = 0 := ofInt32_toInt_of_range (by omega)
    have h1_32 : (BitVec.ofInt 32 1).toInt = 1 := ofInt32_toInt_of_range (by omega)
    c_to_loop
    c_steps
    · dsimp only
      simp only [BitVec.ofInt_toInt, h0_32, h1_32] at hS
      c_loop (fun (a : VfLoop curv.toInt) =>
        [slot _ _ _ _ a.resv, slot _ _ _ _ a.mv, slot _ _ _ _ (some (.int .i32 a.rv)),
         slot _ _ _ _ (some (.int .i32 a.lv)), _, _])
        ⟨BitVec.ofInt 32 0, BitVec.ofInt 32 (curv.toInt - 1), none, none,
          by omega, by omega,
          by rw [ofInt32_toInt_of_range (by omega)]; omega,
          by rw [ofInt32_toInt_of_range (by omega)]; omega⟩
      obtain ⟨lv, rv, mv, resv, hl0, hl1, hr0, hr1⟩ := a
      dsimp only at hS
      c_step_core
      c_steps
      · -- `l ≤ r`
        have hmid := div2_i32_mid lv rv hl0 (by omega)
        let qv : BitVec 32 := BitVec.ofInt 32 ((rv.toInt - lv.toInt).tdiv 2)
        have hqv : qv.toInt = (rv.toInt - lv.toInt) / 2 := hmid.2.1
        let mid : BitVec 32 := BitVec.ofInt 32 (lv.toInt + qv.toInt)
        have hmid1 : lv.toInt ≤ mid.toInt := hmid.2.2.1
        have hmid2 : mid.toInt ≤ rv.toInt := hmid.2.2.2
        have hm0 : 0 ≤ mid.toInt := by omega
        have hm1 : mid.toInt < curv.toInt := by omega
        have hmNat : mid.toInt.toNat < curv.toInt.toNat := by omega
        c_steps
        -- Step `(r - l) / 2` explicitly via `SafeN.binop` using `div2_i32_mid`
        refine SafeN.binop (by simp only [applyBinary, CTy.isPtr, CTy.unqual, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hmid.1]; rfl) ?_
        c_steps
        · simp only [BitVec.ofInt_toInt] at hS ⊢
          -- Compute `&v->entry[m]` via `SafeN.index_ptr_lval_frame`
          refine SafeN.index_ptr_lval_frame hS hFa rfl hm0 (by omega) ?_
          c_steps
          -- Indirect call `v->cmp(&elem, &v->entry[m])` = `suffix_compare_array`
          c_call_lend [] (⟨m.nextBlock + 1, 0, ab, mid.toInt * 8⟩ : CmpArrG)
            (fun _ hl => ⟨rfl, hl⟩)
            (fun _ hl2 hs => by
              refine ⟨fptrToEntry_of_slot hl2 (i := 4) rfl hent hs, ?_⟩
              have hidx : (mid.toInt.toNat : Int) = mid.toInt := Int.toNat_of_nonneg hm0
              obtain ⟨hrd, he⟩ := hitems mid.toInt.toNat hmNat
              refine ⟨ablk, entPtrs mid.toInt.toNat, hs ab ablk hFa,
                by dsimp only; omega, by dsimp only; omega, ?_, he.toKey.mono hs⟩
              intro m' hm'
              simpa [hidx] using hrd m' ab hm')
          c_open ⟨⟨res, rfl⟩, hl⟩
          c_run
          · -- `res > 0`: `l = m + 1`
            simp only [BitVec.ofInt_toInt] at hS
            c_continue ⟨BitVec.ofInt 32 (mid.toInt + 1), rv, some (.int .i32 mid),
              some (.int .i32 res),
              by rw [ofInt32_toInt_of_range (by omega)]; omega,
              by rw [ofInt32_toInt_of_range (by omega)]; omega, hr0, hr1⟩
          · -- `res > 0`: `m + 1` signed 32-bit range
            omega
          · -- `res < 0`: `r = m - 1`
            simp only [BitVec.ofInt_toInt] at hS
            c_continue ⟨lv, BitVec.ofInt 32 (mid.toInt - 1), some (.int .i32 mid),
              some (.int .i32 res), hl0, hl1,
              by rw [ofInt32_toInt_of_range (by omega)]; omega,
              by rw [ofInt32_toInt_of_range (by omega)]; omega⟩
          · -- `res < 0`: `m - 1` signed 32-bit range
            omega
          · -- `res == 0`: `return m`
            c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        · -- `l + (r - l) / 2` signed 32-bit range
          omega
      · -- `r - l` signed 32-bit range
        omega
      · -- `l > r`: exit loop and `return -1`
        rw [show ([CStmt.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))] : List CStmt).isEmpty = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        c_steps
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · omega

/-- Loop invariant for the dot-counting loop in `lookup_suffix`:
`p = label + q`, `0 ≤ q ≤ n`, `1 ≤ suffix.nlabels ≤ 255`. -/
structure LsDotV (o : Int) (n : Nat) where
  q : Int
  nl : BitVec 8
  hq0 : o ≤ q
  hq1 : q ≤ o + n
  hnl1 : 1 ≤ nl.toNat

private theorem u64_of_u16_toNat (x : BitVec 16) :
    (BitVec.ofInt 64 (x.toNat : Int)).toNat = x.toNat := by
  have hx := x.isLt
  rw [BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega

private theorem applyBinary_u16_sub_i64 (tags : TypeEnv) (m : Mem) (slen0 : BitVec 16)
    (o : Int) (j : Nat) (hj : j < slen0.toNat) :
    applyBinary strictC17 tags m .sub (.int .u16 slen0) (.int .u16)
      (.int .i64 (BitVec.ofInt 64 (o + (j : Int) + 1 - o))) (.int .i64) =
    some (.int .i64 (BitVec.ofInt 64 ((slen0.toNat : Int) - ((j : Int) + 1))), .int .i64) := by
  have h16 := slen0.isLt
  have hua : IntKind.usualArith .u16 .i64 = .i64 := by decide
  have hdiff : (BitVec.ofInt 64 (o + (j : Int) + 1 - o)).toInt = (j : Int) + 1 := by
    rw [show o + (j : Int) + 1 - o = (j : Int) + 1 by omega]
    rw [BitVec.toInt_ofInt]; simp only [Nat.reducePow, bmod_18446744073709551616]; omega
  have h64a : (BitVec.ofInt 64 (slen0.toNat : Int)).toInt = slen0.toNat := by
    rw [BitVec.toInt_ofInt]; simp only [Nat.reducePow, bmod_18446744073709551616]; omega
  have h64b : (BitVec.ofInt 64 ((j : Int) + 1)).toInt = (j : Int) + 1 := by
    rw [BitVec.toInt_ofInt]; simp only [Nat.reducePow, bmod_18446744073709551616]; omega
  have hrng : IntKind.i64.inRange ((slen0.toNat : Int) - ((j : Int) + 1)) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
      IntKind.bits, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  dsimp only [applyBinary, CTy.isPtr, CTy.unqual, evalIntBinary, valAsInt?]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
  rw [hua]
  dsimp only [IntKind.signed, IntKind.bits, ofIntExact]
  simp only [Bool.false_eq_true, ↓reduceIte, hdiff, h64a, h64b, hrng]

private theorem castVal_i64_to_u16 (m : Mem) (slen0 : BitVec 16) (j : Nat) (hj : j < slen0.toNat) :
    castVal m (.int .u16) (.int .i64 (BitVec.ofInt 64 ((slen0.toNat : Int) - ((j : Int) + 1)))) =
    some (.int .u16 (BitVec.ofInt 16 ((slen0.toNat : Int) - ((j : Int) + 1)))) := by
  have h16 := slen0.isLt
  have h64 : (BitVec.ofInt 64 ((slen0.toNat : Int) - ((j : Int) + 1))).toInt =
      (slen0.toNat : Int) - ((j : Int) + 1) := by
    rw [BitVec.toInt_ofInt]; simp only [Nat.reducePow, bmod_18446744073709551616]; omega
  dsimp only [castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, ofIntCast,
    IntKind.signed, IntKind.bits]
  simp only [Bool.false_eq_true, ↓reduceIte, h64]

private theorem applyBinary_u8_inc (tags : TypeEnv) (m : Mem) (nl : BitVec 8) :
    applyBinary strictC17 tags m .add (.int .u8 nl) (.int .u8)
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 ((nl.toNat : Int) + 1)), .int .i32) := by
  have hlt := nl.isLt
  have hua : IntKind.usualArith .u8 .i32 = .i32 := by decide
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := ofInt32_toInt_of_range (by omega)
  have hbm : (BitVec.ofInt 32 (nl.toNat : Int)).toInt = nl.toNat :=
    ofInt32_toInt_of_range (by omega)
  have hrng : IntKind.i32.inRange ((nl.toNat : Int) + 1) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
      IntKind.bits, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  dsimp only [applyBinary, CTy.isPtr, CTy.unqual, evalIntBinary, valAsInt?]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
  rw [hua]
  dsimp only [IntKind.signed, IntKind.bits, ofIntExact]
  simp only [Bool.false_eq_true, ↓reduceIte, h1, hbm, hrng]

private theorem applyBinary_u8_dec (tags : TypeEnv) (m : Mem) (nl : BitVec 8) :
    applyBinary strictC17 tags m .add (.int .u8 nl) (.int .u8)
      (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 ((nl.toNat : Int) + -1)), .int .i32) := by
  have hlt := nl.isLt
  have hua : IntKind.usualArith .u8 .i32 = .i32 := by decide
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := ofInt32_toInt_of_range (by omega)
  have hbm : (BitVec.ofInt 32 (nl.toNat : Int)).toInt = nl.toNat :=
    ofInt32_toInt_of_range (by omega)
  have hrng : IntKind.i32.inRange ((nl.toNat : Int) + -1) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
      IntKind.bits, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  dsimp only [applyBinary, CTy.isPtr, CTy.unqual, evalIntBinary, valAsInt?]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
  rw [hua]
  dsimp only [IntKind.signed, IntKind.bits, ofIntExact]
  simp only [Bool.false_eq_true, ↓reduceIte, hm1, hbm, hrng]

private theorem canonVal_u8_of_i32 (x : Int) (hx : -2147483648 ≤ x ∧ x ≤ 2147483647) :
    canonVal (.int .u8) (.int .i32 (BitVec.ofInt 32 x)) = .int .u8 (BitVec.ofInt 8 x) := by
  dsimp only [canonVal, IntKind.signed, IntKind.bits]
  simp only [↓reduceIte, ofInt32_toInt_of_range hx]

private theorem applyBinary_i32_bitAnd (tags : TypeEnv) (m : Mem) (a b : BitVec 32) :
    applyBinary strictC17 tags m .bitAnd (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 a.toInt &&& BitVec.ofInt 32 b.toInt), .int .i32) := by
  have hua : IntKind.usualArith .i32 .i32 = .i32 := by decide
  dsimp only [applyBinary, CTy.isPtr, CTy.unqual, evalIntBinary, valAsInt?]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
  rw [hua]
  dsimp only [IntKind.signed, IntKind.bits]
  simp only [↓reduceIte]
  rfl

private theorem applyBinary_u8_i32_bitAnd (tags : TypeEnv) (m : Mem) (a : BitVec 8) (b : BitVec 32) :
    applyBinary strictC17 tags m .bitAnd (.int .u8 a) (.int .u8) (.int .i32 b) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 (a.toNat : Int) &&& BitVec.ofInt 32 b.toInt), .int .i32) := by
  have hua : IntKind.usualArith .u8 .i32 = .i32 := by decide
  dsimp only [applyBinary, CTy.isPtr, CTy.unqual, evalIntBinary, valAsInt?]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
  rw [hua]
  dsimp only [IntKind.signed, IntKind.bits]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem SafeN.binop_i32_bitAnd {n : Nat} {a b : BitVec 32} {fs : List ExprFrame}
    {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hk : ∀ r : BitVec 32,
      SafeN prog strictC17 ext n
        (.running (.expr (.ret (.rval (.int .i32 r) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog strictC17 ext n
      (.running (.expr (.ret (.rval (.int .i32 b) (.int .i32))
        (.binRhsF .bitAnd (.int .i32 a) (.int .i32) :: fs)) ctx mods) env blks m os k) :=
  SafeN.binop (applyBinary_i32_bitAnd prog.tags m a b) (hk _)

private theorem SafeN.binop_u8_i32_bitAnd {n : Nat} {a : BitVec 8} {b : BitVec 32} {fs : List ExprFrame}
    {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hk : ∀ r : BitVec 32,
      SafeN prog strictC17 ext n
        (.running (.expr (.ret (.rval (.int .i32 r) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog strictC17 ext n
      (.running (.expr (.ret (.rval (.int .i32 b) (.int .i32))
        (.binRhsF .bitAnd (.int .u8 a) (.int .u8) :: fs)) ctx mods) env blks m os k) :=
  SafeN.binop (applyBinary_u8_i32_bitAnd prog.tags m a b) (hk _)

private theorem SafeN.unop_logNot_i32 {n : Nat} {a : BitVec 32} {fs : List ExprFrame}
    {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hk : ∀ r : BitVec 32,
      SafeN prog strictC17 ext n
        (.running (.expr (.ret (.rval (.int .i32 r) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog strictC17 ext n
      (.running (.expr (.ret (.rval (.int .i32 a) (.int .i32)) (.unaryF .logNot :: fs)) ctx mods)
        env blks m os k) :=
  SafeN.unop rfl (hk (if a.toNat != 0 then 0 else 1))

private theorem applyBinary_shl_i32_one (tags : TypeEnv) (m : Mem) (k : Int)
    (hk0 : 0 ≤ k) (hk1 : k < 31) :
    applyBinary strictC17 tags m .shl (.int .i32 (BitVec.ofInt 32 1)) (.int .i32)
      (.int .i32 (BitVec.ofInt 32 k)) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 (1 * (2 ^ k.toNat : Int))), .int .i32) := by
  have hpro : IntKind.i32.promote = .i32 := by decide
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := ofInt32_toInt_of_range (by omega)
  have hk : (BitVec.ofInt 32 k).toInt = k := ofInt32_toInt_of_range (by omega)
  have hpow : (2 ^ k.toNat : Nat) < 2 ^ 31 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpowEq : ((2 ^ k.toNat : Nat) : Int) = (2 : Int) ^ k.toNat := Int.natCast_pow 2 k.toNat
  have hpowI : (2 : Int) ^ k.toNat < 2147483648 := by
    simp only [Nat.reducePow] at hpow
    have hlt : ((2 ^ k.toNat : Nat) : Int) < (2147483648 : Int) := Int.ofNat_lt.mpr hpow
    rwa [hpowEq] at hlt
  have hpow0 : (0 : Int) ≤ (2 : Int) ^ k.toNat := by
    rw [← hpowEq]; exact Int.natCast_nonneg _
  have hrng : IntKind.i32.inRange (1 * ((2 : Int) ^ k.toNat)) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
      IntKind.bits, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  have hg1 : (decide (0 ≤ k) && decide (k < ((32 : Nat) : Int))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hge0 : (0 : Int) ≤ 1 := by omega
  dsimp only [applyBinary, CTy.isPtr, CTy.unqual, evalIntBinary, valAsInt?]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, IntKind.signed, bind, Option.bind, pure]
  rw [hpro]
  simp only [IntKind.bits, IntKind.signed, ofIntExact, ↓reduceIte, beq_self_eq_true]
  simp only [h1, hk, hg1, hge0, hrng, guard_true, ↓reduceIte]

private theorem SafeN.binop_shl_i32_one {n : Nat} {k : Int} (hk0 : 0 ≤ k) (hk1 : k < 31)
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {cont : Cont}
    (hcont : ∀ r : BitVec 32,
      SafeN prog strictC17 ext n
        (.running (.expr (.ret (.rval (.int .i32 r) (.int .i32)) fs) ctx mods) env blks m os cont)) :
    SafeN prog strictC17 ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 k)) (.int .i32))
        (.binRhsF .shl (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) :: fs)) ctx mods)
        env blks m os cont) :=
  SafeN.binop (applyBinary_shl_i32_one prog.tags m k hk0 hk1) (hcont _)

private theorem applyBinary_u8_sub_1 (tags : TypeEnv) (m : Mem) (nl : BitVec 8) :
    applyBinary strictC17 tags m .sub (.int .u8 nl) (.int .u8)
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 ((nl.toNat : Int) - 1)), .int .i32) := by
  have hlt := nl.isLt
  have hua : IntKind.usualArith .u8 .i32 = .i32 := by decide
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := ofInt32_toInt_of_range (by omega)
  have hbm : (BitVec.ofInt 32 (nl.toNat : Int)).toInt = nl.toNat :=
    ofInt32_toInt_of_range (by omega)
  have hrng : IntKind.i32.inRange ((nl.toNat : Int) - 1) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed,
      IntKind.bits, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
    omega
  dsimp only [applyBinary, CTy.isPtr, CTy.unqual, evalIntBinary, valAsInt?]
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
  rw [hua]
  dsimp only [IntKind.signed, IntKind.bits, ofIntExact]
  simp only [Bool.false_eq_true, ↓reduceIte, h1, hbm, hrng]

private theorem SafeN.binop_u8_sub_1 {n : Nat} {nl : BitVec 8} {fs : List ExprFrame}
    {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {cont : Cont}
    (hcont : ∀ r : BitVec 32,
      SafeN prog strictC17 ext n
        (.running (.expr (.ret (.rval (.int .i32 r) (.int .i32)) fs) ctx mods) env blks m os cont)) :
    SafeN prog strictC17 ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 1)) (.int .i32))
        (.binRhsF .sub (.int .u8 nl) (.int .u8) :: fs)) ctx mods) env blks m os cont) :=
  SafeN.binop (applyBinary_u8_sub_1 prog.tags m nl) (hcont _)

local macro_rules
  | `(tactic| c_step_ext) => `(tactic| (c_top_frame unaryF binRhsF; first
      | (apply SafeN.binop_shl_i32_one; omega; omega; intro _)
      | (apply SafeN.binop_u8_sub_1; intro _)
      | (apply SafeN.binop_i32_bitAnd; intro _)
      | (apply SafeN.binop_u8_i32_bitAnd; intro _)
      | (apply SafeN.unop_logNot_i32; intro _)))

open Lean Elab Tactic Meta in
elab "c_fail_at_cell_op" : tactic => withMainContext do
  let g := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := g.getAppArgs
  if g.isAppOf ``C99.Logic.SafeN && args.size == 5 then
    let s ← whnf args[4]!
    if s.isAppOf ``C99.Sem.RunState.running then
      let ctrl ← whnf s.getAppArgs[0]!
      if ctrl.isAppOf ``C99.Sem.Control.expr then
        let es ← whnf ctrl.getAppArgs[0]!
        if es.isAppOf ``C99.Sem.ExprState.ret then
          let fs ← whnf es.getAppArgs[1]!
          if fs.isAppOf ``List.cons then
            let f ← whnf fs.getAppArgs[1]!
            if f.isAppOf ``C99.Sem.ExprFrame.incDecF then
              throwError "c_steps_safe: stopping at incDecF"
            if f.isAppOf ``C99.Sem.ExprFrame.assignRhsF then
              let op ← whnf f.getAppArgs[0]!
              if op.isAppOf ``C99.AssignOp.subEq then
                throwError "c_steps_safe: stopping at assignRhsF.subEq"

/-- Step forward with `c_step`, stopping immediately before `.incDecF` or `.assignRhsF .subEq`
so `c_step` never attempts `rfl`-reduction of `applyBinary` on symbolic `u8`/`u16` struct fields. -/
macro "c_steps_safe" : tactic => `(tactic| repeat (c_fail_at_cell_op; c_step))

set_option maxHeartbeats 5000000 in
theorem lookup_suffix_body (hL : LSLinked prog) (hGl : LSGlobals prog G bBuiltin) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (lsΓ prog.tags bBuiltin) n) :
    BodyValid prog strictC17 ext G n "lookup_suffix" pslTU_fn_lookup_suffix
      (lookupSuffixSpec (queryCtxInv prog.tags bBuiltin) prog.tags) := by
 c_quiet {
  have hflCtx := hL.ctx_layout
  have hflEnt := hasLayout_entryL prog.tags
  have hszEnt := hasSize_entryL prog.tags
  have hflVec := hasLayout_vecL prog.tags
  have hlookB := hGl.builtin
  obtain ⟨bkDafsa, hlookK, hkDafsaG⟩ := hGl.kDafsa
  have hp1 := hL.proto_LookupStringInFixedSet
  have hp2 := hL.proto_memchr
  have hp3 := hL.proto_vector_get
  have hp4 := hL.proto_vector_find
  have he1 := hL.no_enum "LookupStringInFixedSet" (by simp [lsCallees])
  have he2 := hL.no_enum "memchr" (by simp [lsCallees])
  have he3 := hL.no_enum "vector_get" (by simp [lsCallees])
  have he4 := hL.no_enum "vector_find" (by simp [lsCallees])
  have hu1 := hL.unbound "lookup_suffix" "LookupStringInFixedSet"
    (by simp [lsCallers]) (by simp [lsCallees])
  have hu2 := hL.unbound "lookup_suffix" "memchr" (by simp [lsCallers]) (by simp [lsCallees])
  have hu3 := hL.unbound "lookup_suffix" "vector_get" (by simp [lsCallers]) (by simp [lsCallees])
  have hu4 := hL.unbound "lookup_suffix" "vector_find" (by simp [lsCallers]) (by simp [lsCallees])
  c_intro
  obtain ⟨pb, po, b, o, len⟩ := g
  obtain ⟨⟨nlen, ty, rfl, ho, hhi⟩, hl⟩ := hpre
  obtain ⟨hctx, harr⟩ : QueryCtxOk prog.tags bBuiltin pb po F ∧ FArr prog.tags F b (.int .i8) len := hro
  dsimp only at ho hhi hctx harr
  obtain ⟨rfl, hctxCase⟩ := hctx
  have hlenB : len < 9223372036854775808 := by
    obtain ⟨blkB, _, hsB, _⟩ := harr
    have h2 := blkB.sizeLt
    rw [ptrDiffLimit_val] at h2
    rw [ByteTy.sizeof prog.tags ⟨rfl, rfl⟩] at hsB
    omega
  refine body_enter (atoms0 := []) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  have hpb0 : paramBlks m.nextBlock
      (pslTU_fn_lookup_suffix.params.zip
        [Val.ptr pb 0, Val.ptr b (Int64.ofInt o), Val.int IntKind.u64 nlen, Val.int IntKind.i32 ty]) [] =
      [m.nextBlock + 1 + 1 + 1, m.nextBlock + 1 + 1, m.nextBlock + 1, m.nextBlock] := rfl
  have hpe0 : paramEnv m.nextBlock
      (pslTU_fn_lookup_suffix.params.zip
        [Val.ptr pb 0, Val.ptr b (Int64.ofInt o), Val.int IntKind.u64 nlen, Val.int IntKind.i32 ty])
      (prog.fnStatics "lookup_suffix" ++ prog.globalEnv) =
      ("type", m.nextBlock + 1 + 1 + 1, .int .i32) ::
      ("length", m.nextBlock + 1 + 1, sizeT) ::
      ("label", m.nextBlock + 1, strP) ::
      ("psl", m.nextBlock, pslP) ::
      (prog.fnStatics "lookup_suffix" ++ prog.globalEnv) := rfl
  rw [hpb0, hpe0]
  -- Declare `psl_entry_t suffix; const char * p;`, initialize `suffix.label/length/nlabels`
  c_to_loop
  let slen0 : BitVec 16 := BitVec.ofInt 16 (nlen.toNat : Int)
  have hslen0Le : slen0.toNat ≤ nlen.toNat := u16_of_u64_le nlen
  have hlen64 : (BitVec.ofInt 64 (slen0.toNat : Int)).toNat = slen0.toNat := u64_of_u16_toNat slen0
  -- Normalize `suffix` sobj fields and run dot-counting loop
  c_steps
  c_loop (fun (a : LsDotV o nlen.toNat) =>
    [slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q))),
     sobj _ _ _ entryL (setFld (setFld (setFld (fun _ => none)
       "label" (some (.ptr b (Int64.ofInt o))))
       "length" (some (.int .u16 slen0)))
       "nlabels" (some (.int .u8 a.nl))),
     _, _, _, _])
    ⟨o, BitVec.ofInt 8 1, Int.le_refl _, by omega, by rw [BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega⟩
  obtain ⟨q, nl, hq0, hq1, hnl1⟩ := a
  dsimp only at hS
  c_step_core
  c_exec_step; c_exec_step; c_exec_step; c_exec_step; c_exec_step
  c_exec_step; c_exec_step; c_exec_step
  · -- `p < label + length`: read `*p` and branch on `*p == '.'`
    c_exec_step; c_exec_step; c_exec_step; c_exec_step; c_exec_step
    c_exec_step; c_exec_step; c_exec_step; c_exec_step; c_exec_step
    c_exec_step
    · -- `*p == '.'`: evaluate `suffix.nlabels == 255` and branch
      c_exec_step; c_exec_step; c_exec_step; c_exec_step; c_exec_step
      c_exec_step; c_exec_step; c_exec_step; c_exec_step
      · -- `suffix.nlabels == 255`: `return 0`
        simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
        c_exec_step; c_exec_step
        apply SafeN.return_val (hS := hS)
        · simp [retInfo]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp [Cont.topRetTy, CTy.isVoid, CTy.unqual, pslTU_fn_lookup_suffix]
        · simp [Cont.topRetTy, pslTU_fn_lookup_suffix, castVal, CTy.isVoid, CTy.unqual,
            CTy.intKind?, ofIntCast]; rfl
        · exact PopSlots.cons (i := 0) rfl (PopSlots.cons_sobj (i := 0) rfl
            (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl
              (PopSlots.cons (i := 0) rfl (PopSlots.cons (i := 0) rfl PopSlots.nil)))))
        clear hS; intro _ hS
        simp only [Cont.topRetTy, pslTU_fn_lookup_suffix]
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · -- `suffix.nlabels < 255`: `suffix.nlabels++`
        have hnlLt : nl.toNat < 255 := by
          have := nl.isLt
          simp only [bmod_4294967296] at hc
          omega
        -- Step `suffix.nlabels++` (`u8` promoted to `i32` then stored back to `u8`)
        c_steps_safe
        apply SafeN.cell_inc_dec_converted (hS := hS) (i := 1)
        · with_reducible rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · c_fld
        · c_nomods_obj
        · exact applyBinary_u8_inc prog.tags _ nl
        · trivial
        · exact .inr ⟨rfl, rfl⟩
        clear hS; intro _ hS
        rw [canonVal_u8_of_i32 _ (by omega)] at hS
        -- Simplify `setFld (setFld ... "nlabels" _) "nlabels" _`
        have hsf : setFld (setFld (setFld (setFld (fun _ => none)
            "label" (some (.ptr b (Int64.ofInt o))))
            "length" (some (.int .u16 slen0)))
            "nlabels" (some (.int .u8 nl))) "nlabels"
            (some (.int .u8 (BitVec.ofInt 8 ((nl.toNat : Int) + 1)))) =
            setFld (setFld (setFld (fun _ => none)
              "label" (some (.ptr b (Int64.ofInt o))))
              "length" (some (.int .u16 slen0)))
              "nlabels" (some (.int .u8 (BitVec.ofInt 8 ((nl.toNat : Int) + 1)))) := by
          funext f; by_cases hf : f = "nlabels" <;> simp [setFld, hf]
        rw [hsf] at hS
        c_steps
        c_continue ⟨q + 1, BitVec.ofInt 8 ((nl.toNat : Int) + 1), by omega, by omega,
          by rw [u8_inc_toNat nl hnlLt]; omega⟩
    · -- `*p != '.'`
      c_steps
      c_continue ⟨q + 1, nl, by omega, by omega, hnl1⟩
  · -- Loop finished: `if (psl == &builtin_psl || psl->dafsa)`
    c_steps
    c_global_lval
    by_cases hpb : pb = bBuiltin
    · -- Case 1: `psl == &builtin_psl` → built-in DAFSA `kDafsa[56267]`
      subst hpb
      have hkDafsaF : FArr prog.tags F bkDafsa (.int .u8) 56267 := hkDafsaG.mono hG
      have hszK : sizeofTy prog.tags ((CTy.int IntKind.u8).const_.array (some 56267)) = 56267 := by
        rw [sizeofTy_array, ByteTy.sizeof prog.tags ⟨rfl, rfl⟩]
      c_steps
      c_global_lval
      c_steps
      refine SafeN.sizeof_expr (ty := (CTy.int IntKind.u8).const_.array (some 56267)) (size := 56267)
        (by dsimp only [exprType?, List.lookup]; simp only [hlookK]; rfl)
        hszK ?_
      c_steps
      c_global_lval
      c_steps
      c_fn_name []
      c_steps
      c_call [] (⟨bkDafsa, 56267, 0, b, len, o⟩ : Libpsl.LookupSafety.LookupG)
        (fun _ hl => ⟨⟨_, _, _, _, rfl,
          .inr ⟨rfl, Int.le_refl 0, by
            dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
            simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.reducePow]; omega⟩,
          .inr ⟨rfl, ho, by
            dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hlen64]; omega⟩⟩, hl⟩)
        (fun _ hs _ _ => ⟨hkDafsaF.mono hs, harr.mono hs⟩)
      c_open ⟨⟨rc1, rfl⟩, hl⟩
      c_run
      all_goals try c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      -- Only remaining path: `rc == -1`, calling `memchr`
      c_fn_name []
      c_steps
      c_call [] (⟨b, o, len, BitVec.ofInt 64 (slen0.toNat : Int)⟩ : MemchrG)
        (fun _ hl => ⟨⟨_, by
          dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rfl, ho, by dsimp only; rw [hlen64]; omega⟩, hl⟩)
        (fun _ hs => harr.mono hs)
      c_open ⟨hrv, hl⟩
      rw [hlen64] at hrv
      rcases hrv with rfl | ⟨j, rfl, hj⟩
      · -- `memchr` returned NULL: `return 0`
        c_steps
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · -- `memchr` found dot at `o + j` (`j < slen0.toNat`)
        c_steps_safe
        have h1_32 : (BitVec.ofInt 32 1).toInt = 1 := ofInt32_toInt_of_range (by omega)
        simp only [h1_32] at hS ⊢
        apply SafeN.cell_assign_op (hS := hS) (i := 4)
        · with_reducible rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · c_fld
        · c_nomods_obj
        · exact applyBinary_u16_sub_i64 prog.tags _ slen0 o j hj
        · exact castVal_i64_to_u16 _ slen0 j hj
        clear hS; intro _ hS
        c_steps_safe
        simp only [h1_32] at hS ⊢
        apply SafeN.cell_inc_dec_converted (hS := hS) (i := 4)
        · with_reducible rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · c_fld
        · c_nomods_obj
        · exact applyBinary_u8_dec prog.tags _ nl
        · trivial
        · exact .inr ⟨rfl, rfl⟩
        clear hS; intro _ hS
        c_steps
        c_fn_name []
        c_steps
        have hsubLen := u16_sub_step slen0 ((j : Int) + 1) (by omega) (by omega)
        c_call [] (⟨bkDafsa, 56267, 0, b, len, o + j + 1⟩ : Libpsl.LookupSafety.LookupG)
          (fun _ hl => ⟨⟨_, _, _, _, rfl,
            .inr ⟨rfl, Int.le_refl 0, by
              dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
              simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.reducePow]; omega⟩,
            .inr ⟨rfl, by dsimp only; omega, by
              dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [u64_of_u16_toNat, hsubLen]; omega⟩⟩, hl⟩)
          (fun _ hs _ _ => ⟨hkDafsaF.mono hs, harr.mono hs⟩)
        c_open ⟨⟨rc2, rfl⟩, hl⟩
        c_run
        all_goals c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · -- `pb ≠ bBuiltin`: must be a loaded context (DAFSA, empty, or vector)
      rcases hctxCase with rfl | ⟨cvals, hcobj, _, _, _, hkind⟩
      · exact absurd rfl hpb
      · rcases hkind with ⟨db, dsz, hdafsa, hdsz, hdarr⟩ | ⟨hdafsa, hsuf⟩ | ⟨hdafsa, vb, hsuf, hvec⟩
        · -- Case 2: Loaded DAFSA context (`psl->dafsa = .ptr db 0`)
          c_steps
          · contradiction
          · c_steps
            c_global_lval
            c_steps
            · contradiction
            · c_steps
              c_global_lval
              c_steps
              · contradiction
              · c_steps
                c_fn_name []
                c_steps
                c_call [] (⟨db, dsz.toNat, 0, b, len, o⟩ : Libpsl.LookupSafety.LookupG)
                  (fun _ hl => ⟨⟨_, _, _, _, rfl,
                    .inr ⟨rfl, Int.le_refl 0, by c_arg_norm; omega⟩,
                    .inr ⟨rfl, ho, by
                      dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hlen64]; omega⟩⟩, hl⟩)
                  (fun _ hs _ _ => ⟨hdarr.mono hs, harr.mono hs⟩)
                c_open ⟨⟨rc1, rfl⟩, hl⟩
                c_run
                all_goals try c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
                -- Only remaining path: `rc == -1`, calling `memchr`
                c_fn_name []
                c_steps
                c_call [] (⟨b, o, len, BitVec.ofInt 64 (slen0.toNat : Int)⟩ : MemchrG)
                  (fun _ hl => ⟨⟨_, by
                    dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rfl, ho, by dsimp only; rw [hlen64]; omega⟩, hl⟩)
                  (fun _ hs => harr.mono hs)
                c_open ⟨hrv, hl⟩
                rw [hlen64] at hrv
                rcases hrv with rfl | ⟨j, rfl, hj⟩
                · c_steps; c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
                · c_steps_safe
                  have h1_32 : (BitVec.ofInt 32 1).toInt = 1 := ofInt32_toInt_of_range (by omega)
                  simp only [h1_32] at hS ⊢
                  apply SafeN.cell_assign_op (hS := hS) (i := 4)
                  · with_reducible rfl
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  · c_fld
                  · c_nomods_obj
                  · exact applyBinary_u16_sub_i64 prog.tags _ slen0 o j hj
                  · exact castVal_i64_to_u16 _ slen0 j hj
                  clear hS; intro _ hS
                  c_steps_safe
                  simp only [h1_32] at hS ⊢
                  apply SafeN.cell_inc_dec_converted (hS := hS) (i := 4)
                  · with_reducible rfl
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  · rfl
                  · c_fld
                  · c_nomods_obj
                  · exact applyBinary_u8_dec prog.tags _ nl
                  · trivial
                  · exact .inr ⟨rfl, rfl⟩
                  clear hS; intro _ hS
                  c_steps
                  c_fn_name []
                  c_steps
                  have hsubLen := u16_sub_step slen0 ((j : Int) + 1) (by omega) (by omega)
                  c_call [] (⟨db, dsz.toNat, 0, b, len, o + j + 1⟩ : Libpsl.LookupSafety.LookupG)
                    (fun _ hl => ⟨⟨_, _, _, _, rfl,
                      .inr ⟨rfl, Int.le_refl 0, by c_arg_norm; omega⟩,
                      .inr ⟨rfl, by dsimp only; omega, by
                        dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [u64_of_u16_toNat, hsubLen]; omega⟩⟩, hl⟩)
                    (fun _ hs _ _ => ⟨hdarr.mono hs, harr.mono hs⟩)
                  c_open ⟨⟨rc2, rfl⟩, hl⟩
                  c_run
                  all_goals c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        · -- Case 3: Loaded empty context (`psl->dafsa == NULL`, `psl->suffixes == NULL`)
          c_steps
          · contradiction
          · c_steps
            c_fn_name []
            c_steps
            c_call [] (⟨0, 0, fun _ => 0⟩ : VecGetG)
              (fun _ hl => ⟨⟨.null, _, rfl, .inl rfl⟩, hl⟩)
              (fun _ _ hne => absurd rfl hne)
            c_open ⟨hrv, hl⟩
            rcases hrv with rfl | ⟨i, hi, _⟩
            · c_steps
              c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            · exact absurd hi (Nat.not_lt_zero i)
        · -- Case 4: Loaded vector context (`psl->dafsa == NULL`, `psl->suffixes = .ptr vb 0`)
          obtain ⟨vvals, ab, maxv, curv, entPtrs, hvobj, hcmp, hent, hmax, hcur, hc0,
            ablk, hFa, hsz, hal, hitems⟩ := hvec
          have hvecRO : VectorRO prog.tags F vb :=
            ⟨vvals, ab, maxv, curv, entPtrs, hvobj, hcmp, hent, hmax, hcur, hc0,
              ablk, hFa, hsz, hal, hitems⟩
          have hgetRO : ∀ (F' : PMem), PMem.Sub F F' →
              ∀ args, (vectorGetSpec prog.tags).ro ⟨vb, curv.toInt.toNat, entPtrs⟩ args F' := by
            intro F' hs _ _
            exact ⟨vvals, ab, maxv, curv, hvobj.mono hs, hcmp, hent, hmax, hcur, hc0, rfl,
              ablk, hs ab ablk hFa, hsz, hal, fun i hi =>
                let ⟨hrd, he⟩ := hitems i hi; ⟨hrd, he.mono hs⟩⟩
          c_steps
          · contradiction
          · c_steps
            c_fn_name []
            c_steps
            c_call [] (⟨vb, curv.toInt.toNat, entPtrs⟩ : VecGetG)
              (fun _ hl => ⟨⟨.ptr vb 0, _, rfl, .inr rfl⟩, hl⟩)
              (fun F' hs hne => hgetRO F' hs _ hne)
            c_open ⟨hrv0, hl⟩
            rcases hrv0 with rfl | ⟨i0, hi0, rfl⟩
            · -- `vector_get(psl->suffixes, 0) == NULL`: `return 0`
              c_steps
              c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            · -- `rule != NULL`: check `rule->nlabels < suffix.nlabels - 1`
              obtain ⟨ev0, _, _, _, rnl0, _, hrobj0, _, _, hrnl0, _, _⟩ := (hitems i0 hi0).2
              c_steps
              · -- `rule->nlabels < suffix.nlabels - 1`: `return 0`
                c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
              · -- First `vector_find(psl->suffixes, &suffix)`
                c_steps
                c_fn_name []
                c_steps
                c_fn_name []
                c_steps
                c_call_lend [] (vb, m1.nextBlock)
                  (fun _ hl => ⟨⟨.ptr vb 0, rfl, .inr rfl⟩, hl⟩)
                  (fun _ hl2 hs => by
                    refine ⟨fun _ => hvecRO.mono hs, ?_⟩
                    exact entryKeyRO_of_sobj hl2 (i := 2) (elen := slen0) (nl := nl) rfl
                      (by simp [setFld]) (by simp [setFld]) (by simp [setFld])
                      (FBytes.of_farr harr ho (by omega)) hs)
                c_open ⟨⟨idx1, rfl⟩, hl⟩
                c_steps
                c_call [] (⟨vb, curv.toInt.toNat, entPtrs⟩ : VecGetG)
                  (fun _ hl => ⟨⟨.ptr vb 0, _, rfl, .inr rfl⟩, hl⟩)
                  (fun F' hs hne => hgetRO F' hs _ hne)
                c_open ⟨hrv1, hl⟩
                rcases hrv1 with rfl | ⟨i1, hi1, rfl⟩
                · -- `rule == NULL`: try wildcard via `memchr`
                  c_steps
                  c_fn_name []
                  c_steps
                  c_call [] (⟨b, o, len, BitVec.ofInt 64 (slen0.toNat : Int)⟩ : MemchrG)
                    (fun _ hl => ⟨⟨_, by
                      dsimp only [IntKind.signed, IntKind.bits, ofIntCast]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rfl, ho, by dsimp only; rw [hlen64]; omega⟩, hl⟩)
                    (fun _ hs => harr.mono hs)
                  c_open ⟨hrvm, hl⟩
                  rw [hlen64] at hrvm
                  rcases hrvm with rfl | ⟨j, rfl, hj⟩
                  · c_steps; c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
                  · c_steps_safe
                    have h1_32 : (BitVec.ofInt 32 1).toInt = 1 := ofInt32_toInt_of_range (by omega)
                    simp only [h1_32] at hS ⊢
                    apply SafeN.cell_assign_op (hS := hS) (i := 2)
                    · with_reducible rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · c_fld
                    · c_nomods_obj
                    · exact applyBinary_u16_sub_i64 prog.tags _ slen0 o j hj
                    · exact castVal_i64_to_u16 _ slen0 j hj
                    clear hS; intro _ hS
                    c_steps_safe
                    simp only [h1_32] at hS ⊢
                    apply SafeN.cell_inc_dec_converted (hS := hS) (i := 2)
                    · with_reducible rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · rfl
                    · c_fld
                    · c_nomods_obj
                    · exact applyBinary_u8_dec prog.tags _ nl
                    · trivial
                    · exact .inr ⟨rfl, rfl⟩
                    clear hS; intro _ hS
                    rw [canonVal_u8_of_i32 _ (by have := nl.isLt; omega)] at hS
                    c_steps
                    c_fn_name []
                    c_steps
                    c_fn_name []
                    c_steps
                    have hsubLen := u16_sub_step slen0 ((j : Int) + 1) (by omega) (by omega)
                    c_call_lend [] (vb, m1.nextBlock)
                      (fun _ hl => ⟨⟨.ptr vb 0, rfl, .inr rfl⟩, hl⟩)
                      (fun _ hl2 hs => by
                        refine ⟨fun _ => hvecRO.mono hs, ?_⟩
                        exact entryKeyRO_of_sobj hl2 (i := 2) (lo := o + j + 1)
                          (elen := BitVec.ofInt 16 ((slen0.toNat : Int) - ((j : Int) + 1)))
                          (nl := BitVec.ofInt 8 ((nl.toNat : Int) + -1)) rfl
                          (by simp only [setFld]; rfl) (by simp only [setFld]; rfl)
                          (by simp only [setFld]; rfl)
                          (FBytes.of_farr harr (by omega) (by rw [hsubLen]; omega)) hs)
                    c_open ⟨⟨idx2, rfl⟩, hl⟩
                    c_steps
                    c_call [] (⟨vb, curv.toInt.toNat, entPtrs⟩ : VecGetG)
                      (fun _ hl => ⟨⟨.ptr vb 0, _, rfl, .inr rfl⟩, hl⟩)
                      (fun F' hs hne => hgetRO F' hs _ hne)
                    c_open ⟨hrv2, hl⟩
                    rcases hrv2 with rfl | ⟨i2, hi2, rfl⟩
                    · c_steps; c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
                    · obtain ⟨ev2, _, _, _, _, rfl2, hrobj2, _, _, _, hrfl2, _⟩ := (hitems i2 hi2).2
                      c_run
                      all_goals c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
                · -- `rule != NULL` after first `vector_find`: check `rule->flags`
                  obtain ⟨ev1, _, _, _, _, rfl1, hrobj1, _, _, _, hrfl1, _⟩ := (hitems i1 hi1).2
                  c_run
                  all_goals c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
 }

/-! ## 6. Combined `lookup_suffix` Validity Theorem -/

theorem lookup_suffix_tableValid (hL : LSLinked prog) (hGl : LSGlobals prog G bBuiltin)
    (hlookup : ∀ n, FnValid prog strictC17 ext G n "LookupStringInFixedSet"
      (Libpsl.LookupSafety.lookupSpec prog.tags))
    (hmemchr : ∀ n, FnValid prog strictC17 ext G n "memchr" (memchrSpec prog.tags))
    (hstrncmp : ∀ n, FnValid prog strictC17 ext G n "strncmp" strncmpSpec) :
    ∀ n, TableValid prog strictC17 ext G (lsΓ prog.tags bBuiltin) n :=
  table_valid_ofList (lsSpecs prog.tags bBuiltin)
    ⟨.valid hlookup,
     .valid hmemchr,
     .valid hstrncmp,
     .body _ hL.suffix_compare ⟨rfl, rfl, rfl⟩ (fun n hΓ => suffix_compare_body hL n hΓ),
     .body _ hL.suffix_compare_array ⟨rfl, rfl, rfl⟩ (fun n hΓ => suffix_compare_array_body hL n hΓ),
     .body _ hL.vector_get ⟨rfl, rfl, rfl⟩ (fun n _ => vector_get_body n),
     .body _ hL.vector_find ⟨rfl, rfl, rfl⟩ (fun n hΓ => vector_find_body n hΓ),
     .body _ hL.lookup_suffix ⟨rfl, rfl, rfl⟩ (fun n hΓ => lookup_suffix_body hL hGl n hΓ),
     trivial⟩

theorem lookup_suffix_valid (hL : LSLinked prog) (hGl : LSGlobals prog G bBuiltin)
    (hlookup : ∀ n, FnValid prog strictC17 ext G n "LookupStringInFixedSet"
      (Libpsl.LookupSafety.lookupSpec prog.tags))
    (hmemchr : ∀ n, FnValid prog strictC17 ext G n "memchr" (memchrSpec prog.tags))
    (hstrncmp : ∀ n, FnValid prog strictC17 ext G n "strncmp" strncmpSpec)
    (n : Nat) :
    FnValid prog strictC17 ext G n "lookup_suffix"
      (lookupSuffixSpec (queryCtxInv prog.tags bBuiltin) prog.tags) :=
  lookup_suffix_tableValid hL hGl hlookup hmemchr hstrncmp n "lookup_suffix" _ rfl

end

end Libpsl.PslSafety
