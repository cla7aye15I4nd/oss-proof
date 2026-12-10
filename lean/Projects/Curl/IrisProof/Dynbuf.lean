import Logic.Auto
import Curl.Code.CurlxDynbuf
import Curl.Math.Dynbuf

/-!
# `curl/lib/curlx/dynbuf.c` on the Iris-based logic (`Curl.IrisProof.Dynbuf`)

Function specifications (`Logic.fnHolds`) of `curlx_dyn_*` against the same compiled definitions
as `Curl.Proof.DynbufAuto` (`Curl.Code.CurlxDynbuf.tu`) and the same model
(`Curl.Math.Dynbuf.DynbufModel`). Each theorem holds for every program and every external model:
the layout of `struct dynbuf` is part of the field assertions (`Logic.fieldPt`), and a caller
supplies `prog.findFn?` at the call.

Proved here: `curlx_dyn_init`, `curlx_dyn_len`, `curlx_dyn_ptr`, `curlx_dyn_uptr`. The other
eight functions of the file are proved on the first-order logic only (`Curl.Proof.DynbufAuto`).
-/

namespace Curl.IrisProof.Dynbuf

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)
open Curl.Code.CurlxDynbuf Curl.Math.Dynbuf

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- The four fields of the `struct dynbuf` at `(b, off)` and the pointer to it. -/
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

/-- `void curlx_dyn_init(struct dynbuf *s, size_t toobig)`. -/
def dynInitSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) : FnSpec GF where
  pre args := iprop(∃ toobig : Nat, ⌜args = [.ptr b off lo hi, .int .u64 toobig] ∧
    toobig < 2 ^ 62⌝ ∗ dynFields tags b off lo hi none none none none)
  post args rv := iprop(∃ toobig : Nat, ⌜args = [.ptr b off lo hi, .int .u64 toobig] ∧
    rv = .void⌝ ∗ dynInv tags b off lo hi (init toobig))

theorem dyn_init_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (dynInitSpec prog.tags b off lo hi) := by
  wp_start
  unfold dynInv dynFields
  iintro ⟨%toobig, %ha, Hl, Hbufr, Hleng, Hallc, Htoobig⟩
  obtain ⟨rfl, htb⟩ := ha
  wp_run
  isplitr
  · iapply stackRes_nil
  iexists toobig
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iexists AbsVal.null
  unfold dynBuf
  simp only [init, List.length_nil, Int.natCast_zero, ↓reduceIte]
  iframe
  ipureintro; exact init_wf htb

/-- `size_t curlx_dyn_len(const struct dynbuf *s)`. -/
def dynLenSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi]⌝ ∗ dynInv tags b off lo hi m)
  post _ rv := iprop(⌜rv = .int .u64 m.data.length⌝ ∗ dynInv tags b off lo hi m)

theorem dyn_len_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[12]! (dynLenSpec prog.tags b off lo hi m) := by
  wp_start
  unfold dynInv dynFields
  iintro ⟨%ha, %bufr, %hwf, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  subst ha
  have hlen : (m.data.length : Int) < 2 ^ 64 := by
    have := m.len_le_toobig hwf; have := hwf.1; omega
  wp_run
  isplitr
  · iapply stackRes_nil
  iframe
  ipureintro; exact ⟨rfl, hwf⟩

/-- `char *curlx_dyn_ptr(const struct dynbuf *s)` and
`unsigned char *curlx_dyn_uptr(const struct dynbuf *s)`: the buffer pointer. -/
def dynPtrSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel) :
    FnSpec GF where
  pre args := iprop(⌜args = [.ptr b off lo hi]⌝ ∗ dynInv tags b off lo hi m)
  post _ rv := iprop(⌜(m.allc = 0 → rv = .null) ∧
    (0 < m.allc → ∃ bBuf, rv = .ptr bBuf 0 0 m.allc)⌝ ∗ dynInv tags b off lo hi m)

set_option hygiene false in
/-- The proof of `dynPtrSpec` for a body that loads `s->bufr` and returns it (the names of the
theorem statement, `m` among them, are used as they are). -/
local macro "dyn_ptr_proof" : tactic => `(tactic| (
  wp_start
  unfold dynInv dynFields dynBuf
  iintro ⟨%ha, %bufr, %hwf, ⟨Hl, Hbufr, Hleng, Hallc, Htoobig⟩, Hbuf⟩
  subst ha
  by_cases h0 : m.allc = 0
  · simp only [h0, ↓reduceIte]
    icases Hbuf with %hb
    subst hb
    wp_run
    isplitr
    · iapply stackRes_nil
    iframe
    ipureintro; exact ⟨⟨fun _ => rfl, fun h => absurd h (by omega)⟩, hwf, rfl⟩
  · simp only [h0, ↓reduceIte]
    icases Hbuf with ⟨%bBuf, %tail, %hb, Hown, Hbytes⟩
    obtain ⟨rfl, htail⟩ := hb
    wp_run
    isplitr
    · iapply stackRes_nil
    iframe
    ipureintro; exact ⟨⟨fun h => h.elim, fun _ => ⟨bBuf, rfl⟩⟩, hwf, rfl, htail⟩))

theorem dyn_ptr_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[9]! (dynPtrSpec prog.tags b off lo hi m) := by
  dyn_ptr_proof

theorem dyn_uptr_holds (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[11]! (dynPtrSpec prog.tags b off lo hi m) := by
  dyn_ptr_proof

end

end Curl.IrisProof.Dynbuf
