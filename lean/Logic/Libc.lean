import Logic.WP.Ext
import Logic.Contract
import Logic.Soundness.LibcSound

/-!
# The external model `Libc.call` in the logic (`Logic.Libc`)

`wpA_call_ext` takes the description of an external function as a `c99ExtValid` fact. This file
lists the facts `Logic.Soundness.LibcSound` proves about the executable model `Libc.call`, in the
form the rule takes them. Nothing is proved here per function: a function added to `LibcSound`
is one more line.

This is the only module of the logic that imports `Libc`.
-/

namespace Logic

open Core Logic.Soundness Logic.Interface Logic.Interface.Libc

/-- The assertions the libc summaries are stated in. -/
abbrev libcL : CProgramLogic := c99Logic (extRel Libc.call)

theorem ext_malloc : c99ExtValid (extRel Libc.call) "malloc" (mallocSummary libcL) :=
  c99AllocAxioms.hMalloc

theorem ext_calloc : c99ExtValid (extRel Libc.call) "calloc" (callocSummary libcL) :=
  c99AllocAxioms.hCalloc

theorem ext_free (sz : Nat) (bs : List (Option UInt8)) :
    c99ExtValid (extRel Libc.call) "free" (freeSummary libcL sz bs) :=
  c99AllocAxioms.hFree sz bs

theorem ext_realloc (oldSz : Nat) (oldBs : List (Option UInt8)) :
    c99ExtValid (extRel Libc.call) "realloc" (reallocSummary libcL oldSz oldBs) :=
  c99AllocAxioms.hRealloc oldSz oldBs

theorem ext_memcpy (bd bs dsz ssz : Nat) (doff soff : Int) (dstOld srcBs : List (Option UInt8))
    (M : IProp Heaplet)
    (hM : ∀ h, M h → libcL.WritableBlock bd dsz h ∧ libcL.ReadableBlock bs ssz h) :
    c99ExtValid (extRel Libc.call) "memcpy"
      (memcpySummary libcL bd bs dsz ssz doff soff dstOld srcBs M) :=
  c99MemStrAxioms.hMemcpy bd bs dsz ssz doff soff dstOld srcBs M hM

theorem ext_memset (bd dsz : Nat) (doff : Int) (dstOld : List (Option UInt8)) (M : IProp Heaplet)
    (hM : ∀ h, M h → libcL.WritableBlock bd dsz h) :
    c99ExtValid (extRel Libc.call) "memset" (memsetSummary libcL bd dsz doff dstOld M) :=
  c99MemStrAxioms.hMemset bd dsz doff dstOld M hM

theorem ext_strlen (b sz : Nat) (off : Int) (str : List UInt8) (P : IProp Heaplet)
    (hP : ∀ h, P h → libcL.ReadableBlock b sz h ∧
      (@IProp.sep Heaplet _ (libcL.ByteSlice b off (str.map some ++ [some 0])) (fun _ => True)) h) :
    c99ExtValid (extRel Libc.call) "strlen" (strlenSummary libcL b sz off str P) :=
  c99MemStrAxioms.hStrlen b sz off str P hP

end Logic
