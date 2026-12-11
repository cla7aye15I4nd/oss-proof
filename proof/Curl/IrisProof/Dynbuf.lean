import Logic.Auto
import Curl.Code.All.Lib__curlx__dynbuf
import Curl.Math.Dynbuf

/-!
# `curl/lib/curlx/dynbuf.c` on the Iris-based logic (`Curl.IrisProof.Dynbuf`)

Function specifications (`Logic.fnHolds`) of all twelve non-variadic functions of
`curl/lib/curlx/dynbuf.c` against the compiled kernel definitions
(`Curl.Code.All.Lib__curlx__dynbuf.tu`) and mathematical model (`Curl.Math.Dynbuf.DynbufModel`).

Each theorem holds for every program and every external model satisfying `AllocAxioms` /
`MemStrAxioms`:
`curlx_dyn_init`, `curlx_dyn_len`, `curlx_dyn_ptr`, `curlx_dyn_uptr`, `curlx_dyn_take`,
`curlx_dyn_reset`, `curlx_dyn_setlen`, `curlx_dyn_free`, `curlx_dyn_tail`, `dyn_nappend`,
`curlx_dyn_addn`, and `curlx_dyn_add`.
-/

namespace Curl.IrisProof.Dynbuf

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)
open Logic.Interface.Libc (AllocAxioms MemStrAxioms)
open Curl.Code.All.Lib__curlx__dynbuf Curl.Math.Dynbuf

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-! ## Shared representation and pack/unpack lemmas -/

/-- The four fields of `struct dynbuf` at `(b, off)` and the pointer to it. -/
def dynFields (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat)
    (bufr? leng? allc? toobig? : Option AbsVal) : IProp GF :=
  iprop(lift (c99LivePtr (.ptr b off lo hi)) ∗
    fieldPt tags b off lo hi "dynbuf" "bufr" (.ptr (.int .i8)) bufr? ∗
    fieldPt tags b off lo hi "dynbuf" "leng" (.int .u64) leng? ∗
    fieldPt tags b off lo hi "dynbuf" "allc" (.int .u64) allc? ∗
    fieldPt tags b off lo hi "dynbuf" "toobig" (.int .u64) toobig?)

/-- The buffer of a `struct dynbuf`: `NULL` when nothing is allocated, else an owned heap block
with the data, its terminating zero and the spare bytes. -/
def dynBuf (bufr : AbsVal) (m : DynbufModel) : IProp GF :=
  if m.allc = 0 then iprop(⌜bufr = .null⌝)
  else iprop(∃ (bBuf : Nat) (tail : List (Option UInt8)),
    ⌜bufr = .ptr bBuf 0 0 m.allc ∧ tail.length = m.allc - m.data.length - 1⌝ ∗
    lift (c99BlockOwned bBuf .libcHeap m.allc) ∗
    lift (c99ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ tail)))

/-- The `struct dynbuf` at `(b, off)` represents the model `m`. -/
def dynInv (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) : IProp GF :=
  iprop(∃ bufr : AbsVal, ⌜m.wf⌝ ∗
    dynFields tags b off lo hi (some bufr) (some (.int .u64 m.data.length))
      (some (.int .u64 m.allc)) (some (.int .u64 m.toobig)) ∗
    dynBuf bufr m)

abbrev cfreeTy : CTy := .fnPtr .void [.ptr .void] false
abbrev creallocTy : CTy := .fnPtr (.ptr .void) [.ptr .void, .int .u64] false

/-- The global allocator function pointers `Curl_cfree = free` and `Curl_crealloc = realloc`. -/
def curlFreeGlobal (tags : TypeEnv) : IProp GF :=
  iprop(lift (c99GlobalPointsTo tags ⟨none, "Curl_cfree"⟩ cfreeTy
    (some (.fnPtr ⟨none, "free"⟩ cfreeTy))))

def curlReallocGlobal (tags : TypeEnv) : IProp GF :=
  iprop(lift (c99GlobalPointsTo tags ⟨none, "Curl_crealloc"⟩ creallocTy
    (some (.fnPtr ⟨none, "realloc"⟩ creallocTy))))

private theorem dynBuf_shape {bufr : AbsVal} {m : DynbufModel} :
    dynBuf (GF := GF) bufr m ⊢
      iprop(⌜isPtrOrNull bufr ∧ (m.allc = 0 → bufr = .null) ∧
        (0 < m.allc → ∃ bBuf, bufr = .ptr bBuf 0 0 m.allc)⌝ ∗ dynBuf bufr m) := by
  unfold dynBuf; by_cases h0 : m.allc = 0 <;> simp only [h0, ↓reduceIte]
  · iintro %hb; subst hb
    isplitr; · ipureintro; exact ⟨trivial, fun _ => rfl, fun h => by omega⟩
    ipureintro; rfl
  · iintro ⟨%bBuf, %t0, %hb, Hown, Hbs⟩; obtain ⟨rfl, ht0⟩ := hb
    isplitr; · ipureintro; exact ⟨trivial, fun h => False.elim h, fun _ => ⟨bBuf, rfl⟩⟩
    iexists bBuf, t0; wp_post

private theorem dynInv_elim {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat} {m : DynbufModel} :
    dynInv (GF := GF) tags b off lo hi m ⊢
      iprop(∃ bufr : AbsVal,
        ⌜m.wf ∧ isPtrOrNull bufr ∧ (m.allc = 0 → bufr = .null) ∧
          (0 < m.allc → ∃ bBuf, bufr = .ptr bBuf 0 0 m.allc) ∧
          m.data.length ≤ m.toobig ∧ m.allc ≤ m.toobig ∧ m.toobig < 2 ^ 62⌝ ∗
        (lift (c99LivePtr (.ptr b off lo hi)) ∗
          fieldPt tags b off lo hi "dynbuf" "bufr" (.ptr (.int .i8)) (some bufr) ∗
          fieldPt tags b off lo hi "dynbuf" "leng" (.int .u64) (some (.int .u64 m.data.length)) ∗
          fieldPt tags b off lo hi "dynbuf" "allc" (.int .u64) (some (.int .u64 m.allc)) ∗
          fieldPt tags b off lo hi "dynbuf" "toobig" (.int .u64) (some (.int .u64 m.toobig))) ∗
        dynBuf bufr m) := by
  unfold dynInv dynFields
  iintro ⟨%bufr, %hwf, Hfs, Hbuf⟩
  icases dynBuf_shape $$ Hbuf with ⟨⟨%hp, %h0, %hpos⟩, Hbuf⟩
  iexists bufr; isplitr
  · ipureintro; exact ⟨hwf, hp, h0, hpos, m.len_le_toobig hwf, hwf.2.1, hwf.1⟩
  · iframe

private theorem dynInv_pack {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat} {m : DynbufModel}
    {bufr : AbsVal} (hwf : m.wf) :
    iprop(lift (c99LivePtr (.ptr b off lo hi)) ∗
      fieldPt tags b off lo hi "dynbuf" "bufr" (.ptr (.int .i8)) (some bufr) ∗
      fieldPt tags b off lo hi "dynbuf" "leng" (.int .u64) (some (.int .u64 m.data.length)) ∗
      fieldPt tags b off lo hi "dynbuf" "allc" (.int .u64) (some (.int .u64 m.allc)) ∗
      fieldPt tags b off lo hi "dynbuf" "toobig" (.int .u64) (some (.int .u64 m.toobig)) ∗
      dynBuf bufr m) ⊢ dynInv tags b off lo hi m := by
  unfold dynInv dynFields; iintro ⟨Hl, Hb, Hle, Ha, Ht, Hbuf⟩; iexists bufr; wp_post

private theorem dynInv_pack_zero {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat} {m : DynbufModel}
    (hwf : m.wf) (h0 : m.allc = 0) :
    iprop(lift (c99LivePtr (.ptr b off lo hi)) ∗
      fieldPt tags b off lo hi "dynbuf" "bufr" (.ptr (.int .i8)) (some .null) ∗
      fieldPt tags b off lo hi "dynbuf" "leng" (.int .u64) (some (.int .u64 m.data.length)) ∗
      fieldPt tags b off lo hi "dynbuf" "allc" (.int .u64) (some (.int .u64 0)) ∗
      fieldPt tags b off lo hi "dynbuf" "toobig" (.int .u64) (some (.int .u64 m.toobig)))
    ⊢ dynInv tags b off lo hi m := by
  unfold dynInv dynFields dynBuf; simp only [h0, ↓reduceIte]
  iintro ⟨Hl, Hb, Hle, Ha, Ht⟩; iexists .null; wp_post

private theorem dynInv_pack_pos {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat} {m : DynbufModel}
    {bBuf : Nat} {tail : List (Option UInt8)} (hwf : m.wf) (hpos : 0 < m.allc)
    (htail : tail.length = m.allc - m.data.length - 1) :
    iprop(lift (c99LivePtr (.ptr b off lo hi)) ∗
      fieldPt tags b off lo hi "dynbuf" "bufr" (.ptr (.int .i8)) (some (.ptr bBuf 0 0 m.allc)) ∗
      fieldPt tags b off lo hi "dynbuf" "leng" (.int .u64) (some (.int .u64 m.data.length)) ∗
      fieldPt tags b off lo hi "dynbuf" "allc" (.int .u64) (some (.int .u64 m.allc)) ∗
      fieldPt tags b off lo hi "dynbuf" "toobig" (.int .u64) (some (.int .u64 m.toobig)) ∗
      lift (c99BlockOwned bBuf .libcHeap m.allc) ∗
      lift (c99ByteSlice bBuf 0 (m.data.map some ++ [some 0] ++ tail)))
    ⊢ dynInv tags b off lo hi m := by
  unfold dynInv dynFields dynBuf; simp only [Nat.ne_of_gt hpos, ↓reduceIte]
  iintro ⟨Hl, Hb, Hle, Ha, Ht, Hown, Hbs⟩
  iexists (.ptr bBuf 0 0 m.allc); isplitr; · ipureintro; exact hwf
  isplitl [Hl Hb Hle Ha Ht]; · iframe
  iexists bBuf, tail; wp_post

/-! ## `curlx_dyn_init`, `curlx_dyn_len`, `curlx_dyn_ptr`, `curlx_dyn_uptr`, `curlx_dyn_take` -/

/-- `void curlx_dyn_init(struct dynbuf *s, size_t toobig)`. -/
def dynInitSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) : FnSpec GF where
  pre args := iprop(∃ toobig : Nat,
    ⌜args = [.ptr b off lo hi, .int .u64 toobig] ∧ toobig < 2 ^ 62⌝ ∗
    dynFields tags b off lo hi none none none none)
  post args rv := iprop(match args with
    | [_, .int .u64 toobig] => ⌜rv = .void⌝ ∗ dynInv tags b off lo hi (init toobig.toNat)
    | _ => False)

theorem dyn_init_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (dynInitSpec prog.tags b off lo hi) := by
  wp_start; unfold dynFields
  iintro ⟨%toobig, ⟨%ha, %htb⟩, Hl, Hbufr, Hleng, Hallc, Htoobig⟩; subst ha
  wp_run; wp_post
  iapply dynInv_pack_zero (init_wf (by simpa using htb)) rfl
  simp only [init, List.length_nil, Int.natCast_zero, Int.toNat_natCast]; iframe

/-- `size_t curlx_dyn_len(const struct dynbuf *s)`. -/
def dynLenSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi]⌝ ∗ dynInv tags b off lo hi m)
  post _ rv := iprop(⌜rv = .int .u64 m.data.length⌝ ∗ dynInv tags b off lo hi m)

theorem dyn_len_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[12]! (dynLenSpec prog.tags b off lo hi m) := by
  wp_start
  iintro ⟨%ha, Hdyn⟩; subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, %hp, -, -, %hlen, -, %htb⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  wp_run; wp_post
  iapply dynInv_pack hwf; iframe

/-- `char *curlx_dyn_ptr(const struct dynbuf *s)`. -/
def dynPtrSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi]⌝ ∗ dynInv tags b off lo hi m)
  post _ rv := iprop(⌜(m.allc = 0 → rv = .null) ∧
    (0 < m.allc → ∃ bBuf, rv = .ptr bBuf 0 0 m.allc)⌝ ∗ dynInv tags b off lo hi m)

theorem dyn_ptr_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[9]! (dynPtrSpec prog.tags b off lo hi m) := by
  wp_start
  iintro ⟨%ha, Hdyn⟩; subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, %hp, %h0, %hpos, -, -, -⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  wp_run; wp_post
  iapply dynInv_pack hwf; iframe

/-- `unsigned char *curlx_dyn_uptr(const struct dynbuf *s)`. -/
def dynUptrSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi]⌝ ∗ dynInv tags b off lo hi m)
  post _ rv := iprop(⌜(m.allc = 0 → rv = .null) ∧
    (0 < m.allc → ∃ bBuf, rv = .ptr bBuf 0 0 m.allc)⌝ ∗ dynInv tags b off lo hi m)

theorem dyn_uptr_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[11]! (dynUptrSpec prog.tags b off lo hi m) := by
  wp_start
  iintro ⟨%ha, Hdyn⟩; subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, %hp, %h0, %hpos, -, -, -⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  wp_run; wp_post
  iapply dynInv_pack hwf; iframe

/-- `char *curlx_dyn_take(struct dynbuf *s, size_t *plen)`. -/
def dynTakeSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bLen : Nat) (offLen : Int) (loLen hiLen : Nat) (oldLen? : Option AbsVal) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi, .ptr bLen offLen loLen hiLen] ∧
      0 ≤ offLen ∧ loLen ≤ offLen.toNat ∧ offLen.toNat + 8 ≤ hiLen⌝ ∗
    dynInv tags b off lo hi m ∗
    lift (c99LivePtr (.ptr bLen offLen loLen hiLen)) ∗
    lift (c99PointsTo tags bLen offLen (.int .u64) oldLen?))
  post _ rv := iprop(dynInv tags b off lo hi (free m) ∗
    lift (c99LivePtr (.ptr bLen offLen loLen hiLen)) ∗
    lift (c99PointsTo tags bLen offLen (.int .u64) (some (.int .u64 m.data.length))) ∗
    dynBuf rv m)

theorem dyn_take_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (bLen : Nat) (offLen : Int) (loLen hiLen : Nat)
    (oldLen? : Option AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[10]!
        (dynTakeSpec prog.tags b off lo hi m bLen offLen loLen hiLen oldLen?) := by
  wp_start
  iintro ⟨⟨%ha, %hOffLen, %hLoLen, %hHiLen⟩, Hdyn, HliveLen, HptLen⟩; subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, %hp, -, -, %hlen, -, %htb⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  wp_run; wp_post
  iapply dynInv_pack_zero (free_wf hwf) rfl
  simp only [free, List.length_nil, Int.natCast_zero]; iframe

/-! ## `curlx_dyn_reset`, `curlx_dyn_setlen`, `curlx_dyn_free`, `curlx_dyn_tail` -/

/-- `void curlx_dyn_reset(struct dynbuf *s)`. -/
def dynResetSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi]⌝ ∗ dynInv tags b off lo hi m)
  post _ rv := iprop(⌜rv = .void⌝ ∗ dynInv tags b off lo hi (reset m))

theorem dyn_reset_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (dynResetSpec prog.tags b off lo hi m) := by
  wp_start
  iintro ⟨%ha, Hdyn⟩; subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, -, -, -, %hlen, %hallc, %htb⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  by_cases hlen0 : m.data.length = 0
  · have hrm : reset m = m := by
      cases m; simp only [reset] at *; exact congrArg (DynbufModel.mk · _ _) (List.eq_nil_of_length_eq_zero hlen0).symm
    wp_run; wp_post
    rw [hrm]; iapply dynInv_pack hwf; simp only [hlen0, Int.natCast_zero]; iframe
  · have ⟨hpos, _⟩ := m.len_lt_allc_of_pos hwf (Nat.pos_of_ne_zero hlen0)
    unfold dynBuf; simp only [Nat.ne_of_gt hpos, ↓reduceIte]
    icases Hbuf with ⟨%bBuf, %t0, ⟨%hb, %ht0⟩, Hown, Hbs⟩; subst hb
    wp_run; wp_post
    iapply dynInv_pack_pos (reset_wf hwf) hpos
      (tail := (m.data.map some ++ [some 0] ++ t0).drop 1) (by simp [reset, ht0]; omega)
    have h0 : ([] : List UInt8).map some ++ [some 0] ++ (m.data.map some ++ [some 0] ++ t0).drop 1 =
        (m.data.map some ++ [some 0] ++ t0).set 0 (some 0) := by
      rw [Logic.list_set_eq_take_drop (by simp [ht0]; omega)]; simp
    simp only [reset, List.length_nil, Int.natCast_zero, h0]; iframe

/-- `CURLcode curlx_dyn_setlen(struct dynbuf *s, size_t set)`. -/
def dynSetlenSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(∃ set : Nat, ⌜args = [.ptr b off lo hi, .int .u64 set] ∧ set < 2 ^ 64⌝ ∗
    dynInv tags b off lo hi m)
  post args rv := iprop(match args with
    | [_, .int .u64 set] =>
      if set.toNat > m.data.length then
        ⌜rv = .int .u32 curleBadFunctionArgument⌝ ∗ dynInv tags b off lo hi m
      else
        ⌜rv = .int .u32 curleOk⌝ ∗ dynInv tags b off lo hi (setlen m set.toNat)
    | _ => False)

theorem dyn_setlen_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (hPos : 0 < m.allc) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[13]! (dynSetlenSpec prog.tags b off lo hi m) := by
  wp_start
  iintro ⟨%set, ⟨%ha, %hs64⟩, Hdyn⟩; subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, -, -, -, %hlen, %hallc, %htb⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  by_cases hgt : set > m.data.length
  · wp_run; simp only [Int.toNat_natCast, hgt, ↓reduceIte]; wp_post
    iapply dynInv_pack hwf; iframe
  · have := hwf.2.2.2 hPos
    unfold dynBuf; simp only [Nat.ne_of_gt hPos, ↓reduceIte]
    icases Hbuf with ⟨%bBuf, %t0, ⟨%hb, %ht0⟩, Hown, Hbs⟩; subst hb
    wp_run; simp only [Int.toNat_natCast, hgt, ↓reduceIte]; wp_post
    have htk : (m.data.map some ++ [some 0] ++ t0).take set = (m.data.take set).map some := by
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.map_take]
    iapply dynInv_pack_pos (setlen_wf hwf (by omega)) hPos
      (tail := (m.data.map some ++ [some 0] ++ t0).drop (set + 1)) (by simp [setlen, ht0]; omega)
    simp only [setlen, List.length_take, show min set m.data.length = set by omega, ← htk]
    rw [← Logic.list_set_eq_take_drop (xs := m.data.map some ++ [some 0] ++ t0) (i := set) (v := some 0)
      (by simp [ht0]; omega)]; iframe

/-- `void curlx_dyn_free(struct dynbuf *s)`. -/
def dynFreeSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi]⌝ ∗ dynInv tags b off lo hi m ∗ curlFreeGlobal tags)
  post _ rv := iprop(⌜rv = .void⌝ ∗ dynInv tags b off lo hi (free m) ∗ curlFreeGlobal tags)

theorem dyn_free_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (hFreeNotFn : prog.findFn? ⟨none, "free"⟩ = none)
    (hAlloc : AllocAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (dynFreeSpec prog.tags b off lo hi m) := by
  wp_start; unfold curlFreeGlobal
  iintro ⟨%ha, Hdyn, Hgf⟩; subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, -, -, -, -, -, -⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  by_cases h0 : m.allc = 0 <;> unfold dynBuf <;> simp only [h0, ↓reduceIte]
  · icases Hbuf with %hb; subst hb
    wp_run; wp_free hAlloc; wp_run; wp_post
    iapply dynInv_pack_zero (free_wf hwf) rfl; simp only [free, List.length_nil, Int.natCast_zero]; iframe
  · have := hwf.2.2.2 (Nat.pos_of_ne_zero h0)
    icases Hbuf with ⟨%bBuf, %t0, ⟨%hb, %ht0⟩, Hown, Hbs⟩; subst hb
    wp_run; wp_free hAlloc; wp_run; wp_post
    iapply dynInv_pack_zero (free_wf hwf) rfl; simp only [free, List.length_nil, Int.natCast_zero]; iframe

/-- `CURLcode curlx_dyn_tail(struct dynbuf *s, size_t trail)`. -/
def dynTailSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(∃ trail : Nat, ⌜args = [.ptr b off lo hi, .int .u64 trail] ∧ trail < 2 ^ 64⌝ ∗
    stackFuel 1 ∗ dynInv tags b off lo hi m)
  post args rv := iprop(match args with
    | [_, .int .u64 trail] =>
      if trail.toNat > m.data.length then
        ⌜rv = .int .u32 curleBadFunctionArgument⌝ ∗ stackFuel 1 ∗ dynInv tags b off lo hi m
      else
        ⌜rv = .int .u32 curleOk⌝ ∗ stackFuel 1 ∗ dynInv tags b off lo hi (tail m trail.toNat)
    | _ => False)

private theorem splice_tail_take {data : List UInt8} {t : List (Option UInt8)} {trail : Nat}
    (hlt : trail < data.length) :
    (Logic.Interface.Libc.spliceOptBytes (data.map some ++ [some 0] ++ t) 0
      (((data.map some ++ [some 0] ++ t).drop (data.length - trail)).take trail)).take trail =
    (data.drop (data.length - trail)).map some := by
  have h1 : ((data.map some ++ [some 0] ++ t).drop (data.length - trail)).take trail =
      (data.drop (data.length - trail)).map some := by
    rw [List.append_assoc, List.drop_append_of_le_length (by simp),
      List.take_append_of_le_length (by simp; omega), List.map_drop, List.take_of_length_le (by simp; omega)]
  simp only [Logic.Interface.Libc.spliceOptBytes, List.take_zero, List.nil_append, h1]
  rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]

theorem dyn_tail_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel)
    (hFindReset : prog.findFn? ⟨none, "curlx_dyn_reset"⟩ = some tu.fns[3]!)
    (hMemmoveNotFn : prog.findFn? ⟨none, "memmove"⟩ = none)
    (hMem : MemStrAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (dynTailSpec prog.tags b off lo hi m) := by
  wp_start
  iintro ⟨%trail, ⟨%ha, %ht64⟩, Hf, Hdyn⟩; subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, -, -, -, %hlen, %hallc, %htb⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  by_cases hgt : trail > m.data.length
  · wp_run; simp only [Int.toNat_natCast, hgt, ↓reduceIte]; wp_post
    iapply dynInv_pack hwf; iframe
  · by_cases heq : trail = m.data.length
    · have htm : tail m trail = m := by cases m; simp [tail, heq]
      wp_run; simp only [Int.toNat_natCast, hgt, ↓reduceIte, htm]; wp_post
      iapply dynInv_pack hwf; iframe
    · by_cases ht0 : trail = 0
      · have htm : tail m 0 = reset m := by cases m; simp [tail, reset]
        subst ht0; wp_run
        ihave Hdyn : dynInv prog.tags b off lo hi m $$ [Hl Hbufr Hleng Hallc Htoobig Hbuf]
        · iapply dynInv_pack hwf; iframe
        wp_call tu.fns[3]! (dyn_reset_holds prog ext b off lo hi m)
        iintro %rv ⟨%hrv, Hdyn'⟩; wp_bind; iintro Hf; wp_run
        simp only [Int.toNat_natCast, hgt, ↓reduceIte, htm]; wp_post
      · have ⟨hpos, _⟩ := m.len_lt_allc_of_pos hwf (by omega)
        unfold dynBuf; simp only [Nat.ne_of_gt hpos, ↓reduceIte]
        icases Hbuf with ⟨%bBuf, %t0, ⟨%hb, %ht0Len⟩, Hown, Hbs⟩; subst hb
        have hsub : (m.data.length : Int) - (trail : Int) = ((m.data.length - trail : Nat) : Int) := by omega
        wp_run; wp_memmove hMem; wp_run
        simp only [Int.toNat_natCast, hgt, ↓reduceIte]; wp_post
        let moved := Logic.Interface.Libc.spliceOptBytes (m.data.map some ++ [some 0] ++ t0) 0
          (((m.data.map some ++ [some 0] ++ t0).drop (m.data.length - trail)).take trail)
        have hlt : trail < m.data.length := by omega
        iapply dynInv_pack_pos (tail_wf hwf (by omega)) hpos (tail := moved.drop (trail + 1))
          (by simp [tail, moved, Logic.Interface.Libc.spliceOptBytes, ht0Len]; omega)
        simp only [tail, List.length_drop, show m.data.length - (m.data.length - trail) = trail by omega,
          ← splice_tail_take (t := t0) hlt]
        rw [← Logic.list_set_eq_take_drop (xs := moved) (i := trail) (v := some 0)
          (by simp [moved, Logic.Interface.Libc.spliceOptBytes, ht0Len]; omega)]; iframe

/-! ## `dyn_nappend`, `curlx_dyn_addn`, `curlx_dyn_add` -/

/-- Shared postcondition of `dyn_nappend`, `curlx_dyn_addn`, and `curlx_dyn_add`. -/
def dynAppendPost (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (add : List UInt8) (rv : AbsVal) : IProp GF :=
  iprop(curlFreeGlobal tags ∗ curlReallocGlobal tags ∗
    lift (c99SharedBlock bSrc szSrc wSrc) ∗ lift (c99ByteSlice bSrc offSrc (add.map some)) ∗
    if m.data.length + add.length + 1 > m.toobig then
      ⌜rv = .int .u32 curleTooLarge⌝ ∗ dynInv tags b off lo hi (free m)
    else
      (⌜rv = .int .u32 curleOutOfMemory⌝ ∗ dynInv tags b off lo hi (free m)) ∨
      (⌜rv = .int .u32 curleOk⌝ ∗ dynInv tags b off lo hi (appendOk m add)))

private theorem dynAppendPost_rv_u32 {tags : TypeEnv} {b : Nat} {off : Int} {lo hi : Nat}
    {m : DynbufModel} {bSrc szSrc : Nat} {wSrc : Bool} {offSrc : Int} {add : List UInt8}
    {rv : AbsVal} :
    dynAppendPost (GF := GF) tags b off lo hi m bSrc szSrc wSrc offSrc add rv ⊢
      iprop(⌜∃ c : Int, rv = .int .u32 c ∧ 0 ≤ c ∧ c ≤ 100⌝ ∗
        dynAppendPost tags b off lo hi m bSrc szSrc wSrc offSrc add rv) := by
  unfold dynAppendPost
  iintro ⟨Hgf, Hgr, Hsh, Hsrc, Hrest⟩
  split
  · icases Hrest with ⟨%hrv, Hinv⟩
    isplitr; · ipureintro; exact ⟨curleTooLarge, hrv, by decide, by decide⟩
    wp_post
  · icases Hrest with ⟨Hoom | Hok⟩
    · icases Hoom with ⟨%hrv, Hinv⟩
      isplitr; · ipureintro; exact ⟨curleOutOfMemory, hrv, by decide, by decide⟩
      iframe; ileft; wp_post
    · icases Hok with ⟨%hrv, Hinv⟩
      isplitr; · ipureintro; exact ⟨curleOk, hrv, by decide, by decide⟩
      iframe; iright; wp_post

/-- `static CURLcode dyn_nappend(struct dynbuf *s, const unsigned char *mem, size_t len)`. -/
def dynNappendSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi, .ptr bSrc offSrc loSrc hiSrc, .int .u64 add.length] ∧
      add.length < 2 ^ 62 ∧
      0 ≤ offSrc ∧ loSrc ≤ offSrc.toNat ∧ offSrc.toNat + add.length ≤ hiSrc ∧ hiSrc ≤ szSrc⌝ ∗
    stackFuel 1 ∗ dynInv tags b off lo hi m ∗ curlFreeGlobal tags ∗ curlReallocGlobal tags ∗
    lift (c99SharedBlock bSrc szSrc wSrc) ∗ lift (c99ByteSlice bSrc offSrc (add.map some)))
  post _ rv := iprop(stackFuel 1 ∗ dynAppendPost tags b off lo hi m bSrc szSrc wSrc offSrc add rv)

theorem dyn_nappend_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8)
    (hFindFree : prog.findFn? ⟨none, "curlx_dyn_free"⟩ = some tu.fns[1]!)
    (hFreeNotFn : prog.findFn? ⟨none, "free"⟩ = none)
    (hReallocNotFn : prog.findFn? ⟨none, "realloc"⟩ = none)
    (hMemcpyNotFn : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hMem : MemStrAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]!
        (dynNappendSpec prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) := by
  wp_start
  iintro ⟨⟨%ha, %hAdd62, %hOffSrc, %hLoSrc, %hHiSrc, %hSzSrc⟩, Hf, Hdyn, Hgf, Hgr, Hsh, Hsrc⟩
  subst ha
  icases dynInv_elim $$ Hdyn with ⟨%bufr, ⟨%hwf, -, -, -, %hlen, %hallc, %htb⟩, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  let fit : Nat := m.data.length + add.length + 1
  by_cases hBig : fit > m.toobig
  · wp_run
    ihave Hdyn : dynInv prog.tags b off lo hi m $$ [Hl Hbufr Hleng Hallc Htoobig Hbuf]
    · iapply dynInv_pack hwf; iframe
    wp_call tu.fns[1]! (dyn_free_holds prog ext b off lo hi m hFreeNotFn hAlloc)
    iintro %rv ⟨%hrv, Hdyn', Hgf⟩; wp_bind; iintro Hf; wp_run
    unfold dynAppendPost; dsimp only [fit] at hBig; simp only [hBig, ↓reduceIte]; wp_post
  · have hFitLe : fit ≤ m.toobig := by omega
    let cap : Nat := nextCap m.allc fit m.toobig
    have ⟨hFitLeCap, hCapLeTb, hCapPos⟩ := nextCap_bounds (allc := m.allc) (by omega) hFitLe
    -- Segment 1: compute target capacity `a = cap` (`a == 0` init, or `while (a < fit) a *= 2` + clamp)
    wp_straight
    wp_cut (fun e => iprop(⌜e.vals "a" = some (.int .u64 cap)⌝ ∗
        lift (c99LivePtr (.ptr b off lo hi)) ∗
        fieldPt prog.tags b off lo hi "dynbuf" "toobig" (.int .u64) (some (.int .u64 m.toobig))))
      keep [Hl Htoobig]
    · by_cases hA0 : m.allc = 0
      · wp_run
        all_goals
          iframe; ipureintro; simp [cap, nextCap, dynInit, hA0, fit, c_vc] at *
          by_cases h1 : m.toobig < 32 <;> by_cases h2 : m.data.length + add.length + 1 < 32 <;>
            simp [h1, h2] <;> omega
      · let doubled : Nat := doubleToFit m.allc fit
        wp_straight
        wp_while
          (fun e => iprop(⌜∃ cur : Nat, e.vals "a" = some (.int .u64 cur) ∧ 0 < cur ∧ cur < 2 ^ 63 ∧
            doubleToFit cur fit = doubled⌝))
          (fun e => iprop(⌜e.vals "a" = some (.int .u64 doubled) ∧ doubled < 2 ^ 63⌝))
          keep []
        · ipureintro; exact ⟨m.allc, by simp [c_vc], Nat.pos_of_ne_zero hA0, by omega, rfl⟩
        · iintro ⟨%cur, %hae, %hcp, %hc63, %hdbl⟩ IH
          by_cases hlt : cur < fit
          · wp_run; wp_next IH; ipureintro
            exact ⟨2 * cur, by simp [c_vc, *]; omega, by omega, by omega,
              by rw [← hdbl]; conv => rhs; unfold doubleToFit; simp [hcp, hlt]⟩
          · wp_run; ipureintro
            have hcurEq : cur = doubled := by rw [← hdbl]; unfold doubleToFit; simp [hlt]
            exact ⟨by simpa [hcurEq] using hae, by omega⟩
        · iintro ⟨%hae, %hd63⟩; wp_run
          all_goals (iframe; ipureintro; simp [cap, nextCap, doubled, c_vc, *] at *; try omega)
    -- Segment 2: reallocate if `a != s->allc` (`Hsh`, `Hsrc` framed across cut and early OOM return)
    iintro ⟨%ha1, Hl, Htoobig⟩; wp_straight
    wp_cut (fun _ => iprop(∃ (bBuf : Nat) (restBs : List (Option UInt8)),
        ⌜restBs.length = cap - m.data.length⌝ ∗
        stackFuel 1 ∗ curlFreeGlobal prog.tags ∗ curlReallocGlobal prog.tags ∗
        lift (c99LivePtr (.ptr b off lo hi)) ∗
        fieldPt prog.tags b off lo hi "dynbuf" "bufr" (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
        fieldPt prog.tags b off lo hi "dynbuf" "leng" (.int .u64) (some (.int .u64 m.data.length)) ∗
        fieldPt prog.tags b off lo hi "dynbuf" "allc" (.int .u64) (some (.int .u64 cap)) ∗
        fieldPt prog.tags b off lo hi "dynbuf" "toobig" (.int .u64) (some (.int .u64 m.toobig)) ∗
        lift (c99BlockOwned bBuf .libcHeap cap) ∗
        lift (c99ByteSlice bBuf 0 (m.data.map some ++ restBs))))
      keep [Hf Hgf Hgr Hl Hbufr Hleng Hallc Htoobig Hbuf]
    · by_cases hSame : cap = m.allc
      · have := hwf.2.2.2 (by omega)
        unfold dynBuf; simp only [show m.allc ≠ 0 by omega, ↓reduceIte]
        icases Hbuf with ⟨%bBuf, %t0, ⟨%hb, %ht0⟩, Hown, Hbs⟩; subst hb
        wp_run; iexists bBuf, ([some 0] ++ t0); rw [hSame, List.append_assoc]; wp_post
      · unfold curlReallocGlobal
        by_cases hA0 : m.allc = 0
        · have hnil : m.data = [] := hwf.2.2.1 hA0
          unfold dynBuf; simp only [hA0, ↓reduceIte]; icases Hbuf with %hb; subst hb
          wp_run; wp_realloc hAlloc
          · wp_run
            ihave Hdyn : dynInv prog.tags b off lo hi m $$ [Hl Hbufr Hleng Hallc Htoobig]
            · iapply dynInv_pack_zero hwf hA0; simp only [Int.natCast_zero]; iframe
            wp_call tu.fns[1]! (dyn_free_holds prog ext b off lo hi m hFreeNotFn hAlloc)
            iintro %rvf ⟨%hrvf, Hdyn', Hgf⟩; wp_bind; iintro Hf; wp_run
            unfold dynAppendPost curlReallocGlobal; dsimp only [fit] at hBig; simp only [hBig, ↓reduceIte]
            iframe; ileft; wp_post
          · iintro %bNew Hown Hbs; wp_run
            iexists bNew, (List.replicate cap none)
            simp only [hnil, List.map_nil, List.nil_append]; wp_post
        · have := hwf.2.2.2 (Nat.pos_of_ne_zero hA0)
          unfold dynBuf; simp only [hA0, ↓reduceIte]
          icases Hbuf with ⟨%bOld, %t0, ⟨%hb, %ht0⟩, Hown, Hbs⟩; subst hb
          wp_run; wp_realloc hAlloc
          · iintro Hown Hbs; wp_run
            ihave Hdyn : dynInv prog.tags b off lo hi m $$ [Hl Hbufr Hleng Hallc Htoobig Hown Hbs]
            · iapply dynInv_pack_pos hwf (Nat.pos_of_ne_zero hA0) ht0; iframe
            wp_call tu.fns[1]! (dyn_free_holds prog ext b off lo hi m hFreeNotFn hAlloc)
            iintro %rvf ⟨%hrvf, Hdyn', Hgf⟩; wp_bind; iintro Hf; wp_run
            unfold dynAppendPost curlReallocGlobal; dsimp only [fit] at hBig; simp only [hBig, ↓reduceIte]
            iframe; ileft; wp_post
          · iintro %bNew Hown Hbs; wp_run
            let restBs := ([some 0] ++ t0).take (cap - m.data.length) ++ List.replicate (cap - m.allc) none
            have hBsEq : (m.data.map some ++ [some 0] ++ t0).take cap ++ List.replicate (cap - m.allc) none =
                m.data.map some ++ restBs := by
              simp only [restBs]; rw [List.append_assoc, List.take_append,
                List.take_of_length_le (by simp; omega), List.length_map, List.append_assoc]
            iexists bNew, restBs; rw [← hBsEq]; iframe; ipureintro; simp [restBs, ht0]; omega
    -- Segment 3: `if (len) memcpy(s->bufr + idx, mem, len)` then store `leng` + NUL + return 0
    iintro ⟨%bBuf, %restBs, %hrestLen, Hf, Hgf, Hgr, Hl, Hbufr, Hleng, Hallc, Htoobig, Hown, Hbs⟩
    wp_straight
    wp_cut (fun _ => iprop(∃ tailBs : List (Option UInt8),
        ⌜tailBs.length = cap - (m.data.length + add.length)⌝ ∗
        lift (c99LivePtr (.ptr b off lo hi)) ∗
        fieldPt prog.tags b off lo hi "dynbuf" "bufr" (.ptr (.int .i8)) (some (.ptr bBuf 0 0 cap)) ∗
        lift (c99BlockOwned bBuf .libcHeap cap) ∗
        lift (c99ByteSlice bBuf 0 ((m.data ++ add).map some ++ tailBs)) ∗
        lift (c99SharedBlock bSrc szSrc wSrc) ∗ lift (c99ByteSlice bSrc offSrc (add.map some))))
      keep [Hl Hbufr Hown Hbs Hsh Hsrc]
    · by_cases hAdd0 : add.length = 0
      · have hAddNil := List.eq_nil_of_length_eq_zero hAdd0; subst hAddNil; wp_run
        iexists restBs; simp only [List.append_nil]; wp_post
      · wp_run; wp_memcpy hMem; wp_run
        iexists (restBs.drop add.length); rw [List.map_append]; wp_post
    · iintro ⟨%tailBs, %htailLen, Hl, Hbufr, Hown, Hbs, Hsh, Hsrc⟩
      have hFullLen : ((m.data ++ add).map some ++ tailBs).length = cap := by simp [htailLen]; omega
      wp_run
      unfold dynAppendPost; dsimp only [fit] at hBig; simp only [hBig, ↓reduceIte]
      iframe; iright; wp_post
      have htk : ((m.data ++ add).map some ++ tailBs).take (m.data.length + add.length) =
          (m.data ++ add).map some := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hset : (m.data ++ add).map some ++ [some 0] ++
          ((m.data ++ add).map some ++ tailBs).drop (m.data.length + add.length + 1) =
          ((m.data ++ add).map some ++ tailBs).set (m.data.length + add.length) (some 0) := by
        rw [Logic.list_set_eq_take_drop (by simp [htailLen]; omega), htk]
      iapply dynInv_pack_pos (appendOk_wf hwf hFitLe) hCapPos
        (tail := ((m.data ++ add).map some ++ tailBs).drop (m.data.length + add.length + 1))
        (by simp [appendOk, htailLen, cap, fit]; omega)
      simp only [appendOk, List.length_append, Int.natCast_add, hset]; iframe

/-- `CURLcode curlx_dyn_addn(struct dynbuf *s, const void *mem, size_t len)`. -/
def dynAddnSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi, .ptr bSrc offSrc loSrc hiSrc, .int .u64 add.length] ∧
      add.length < 2 ^ 62 ∧
      0 ≤ offSrc ∧ loSrc ≤ offSrc.toNat ∧ offSrc.toNat + add.length ≤ hiSrc ∧ hiSrc ≤ szSrc⌝ ∗
    stackFuel 2 ∗ dynInv tags b off lo hi m ∗ curlFreeGlobal tags ∗ curlReallocGlobal tags ∗
    lift (c99SharedBlock bSrc szSrc wSrc) ∗ lift (c99ByteSlice bSrc offSrc (add.map some)))
  post _ rv := iprop(stackFuel 2 ∗ dynAppendPost tags b off lo hi m bSrc szSrc wSrc offSrc add rv)

theorem dyn_addn_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (add : List UInt8)
    (hFindNappend : prog.findFn? ⟨some "dynbuf.c", "dyn_nappend"⟩ = some tu.fns[2]!)
    (hFindFree : prog.findFn? ⟨none, "curlx_dyn_free"⟩ = some tu.fns[1]!)
    (hFreeNotFn : prog.findFn? ⟨none, "free"⟩ = none)
    (hReallocNotFn : prog.findFn? ⟨none, "realloc"⟩ = none)
    (hMemcpyNotFn : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hMem : MemStrAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[5]!
        (dynAddnSpec prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) := by
  wp_start
  iintro ⟨⟨%ha, %hAdd62, %hOffSrc, %hLoSrc, %hHiSrc, %hSzSrc⟩, Hf, Hdyn, Hgf, Hgr, Hsh, Hsrc⟩
  subst ha; wp_run
  wp_call tu.fns[2]! (dyn_nappend_holds prog ext b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add
    hFindFree hFreeNotFn hReallocNotFn hMemcpyNotFn hAlloc hMem)
  iintro %rv ⟨Hf2, Hpost⟩
  icases dynAppendPost_rv_u32 $$ Hpost with ⟨⟨%rc, %hrv, %hrc0, %hrc100⟩, Hpost⟩; subst hrv
  wp_bind; iintro Hf1; wp_run
  iframe; iapply (stackFuel_split 1 1).mpr; iframe

/-- `CURLcode curlx_dyn_add(struct dynbuf *s, const char *str)`. -/
def dynAddSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (str : List UInt8) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi, .ptr bSrc offSrc loSrc hiSrc] ∧
      str.all (· != 0) = true ∧ str.length < 2 ^ 62 ∧
      0 ≤ offSrc ∧ loSrc ≤ offSrc.toNat ∧ offSrc.toNat + str.length + 1 ≤ hiSrc ∧ hiSrc ≤ szSrc⌝ ∗
    stackFuel 2 ∗ dynInv tags b off lo hi m ∗ curlFreeGlobal tags ∗ curlReallocGlobal tags ∗
    lift (c99SharedBlock bSrc szSrc wSrc) ∗
    lift (c99ByteSlice bSrc offSrc (str.map some ++ [some 0])))
  post _ rv := iprop(stackFuel 2 ∗
    dynAppendPost tags b off lo hi m bSrc szSrc wSrc offSrc str rv ∗
    lift (c99ByteSlice bSrc (offSrc + str.length) [some 0]))

theorem dyn_add_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat)
    (str : List UInt8)
    (hFindNappend : prog.findFn? ⟨some "dynbuf.c", "dyn_nappend"⟩ = some tu.fns[2]!)
    (hFindFree : prog.findFn? ⟨none, "curlx_dyn_free"⟩ = some tu.fns[1]!)
    (hFreeNotFn : prog.findFn? ⟨none, "free"⟩ = none)
    (hReallocNotFn : prog.findFn? ⟨none, "realloc"⟩ = none)
    (hMemcpyNotFn : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hStrlenNotFn : prog.findFn? ⟨none, "strlen"⟩ = none)
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hMem : MemStrAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[6]!
        (dynAddSpec prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str) := by
  wp_start
  iintro ⟨⟨%ha, %hNoNul, %hStr62, %hOffSrc, %hLoSrc, %hHiSrc, %hSzSrc⟩, Hf, Hdyn, Hgf, Hgr, Hsh, Hsrc⟩
  subst ha; wp_run; wp_strlen hMem
  have hSplitSrc : lift (GF := GF) (c99ByteSlice bSrc offSrc (str.map some ++ [some 0])) ⊢
      iprop(lift (c99ByteSlice bSrc offSrc (str.map some)) ∗
        lift (c99ByteSlice bSrc (offSrc + str.length) [some 0])) := by
    simpa [List.length_map] using (lift_byteSlice_split (GF := GF) bSrc offSrc (str.map some) [some 0]).mp
  icases hSplitSrc $$ Hsrc with ⟨HsrcData, HsrcNul⟩
  wp_run
  wp_call tu.fns[2]! (dyn_nappend_holds prog ext b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str
    hFindFree hFreeNotFn hReallocNotFn hMemcpyNotFn hAlloc hMem)
  iintro %rv2 ⟨Hf2, Hpost⟩
  icases dynAppendPost_rv_u32 $$ Hpost with ⟨⟨%rc, %hrv2, %hrc0, %hrc100⟩, Hpost⟩; subst hrv2
  wp_bind; iintro Hf1; wp_run
  iframe; iapply (stackFuel_split 1 1).mpr; iframe

end

end Curl.IrisProof.Dynbuf
