import Logic.Auto
import Curl.Code.All.Lib__curlx__strcopy

/-!
# `curl/lib/curlx/strcopy.c` on the Iris-based logic (`Curl.IrisProof.Strcopy`)

Verifies `void curlx_strcopy(char *dest, size_t dsize, const char *src, size_t slen)` from
`Curl.Code.All.Lib__curlx__strcopy.tu` across all three paths (`slen < dsize`, `0 < dsize ≤ slen`, `dsize = 0`).
-/

namespace Curl.IrisProof.Strcopy

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Logic.Interface.Libc (MemStrAxioms)
open Curl.Code.All.Lib__curlx__strcopy

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- Pure expected post-call destination buffer contents for `curlx_strcopy`. -/
def strcopyResult (dstOld srcBs : List (Option UInt8)) : List (Option UInt8) :=
  if srcBs.length < dstOld.length then
    srcBs ++ [some 0] ++ dstOld.drop (srcBs.length + 1)
  else if 0 < dstOld.length then
    [some 0] ++ dstOld.drop 1
  else
    dstOld

/-- Specification of `void curlx_strcopy(char *dest, size_t dsize, const char *src, size_t slen)`. -/
def strcopySpec (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : Heaplet → Prop) : FnSpec GF where
  pre args := iprop(
    ⌜∃ dlo dhi slo shi,
      args = [.ptr bd doff dlo dhi, .int .u64 dstOld.length,
              .ptr bs soff slo shi, .int .u64 srcBs.length] ∧
      dstOld.length < 2 ^ 63 ∧ srcBs.length < 2 ^ 63 ∧ dsz < 2 ^ 63 ∧ ssz < 2 ^ 63 ∧
      0 ≤ doff ∧ dlo ≤ doff.toNat ∧ doff.toNat + dstOld.length ≤ dhi ∧ dhi ≤ dsz ∧
      0 ≤ soff ∧ slo ≤ soff.toNat ∧ soff.toNat + srcBs.length ≤ shi ∧ shi ≤ ssz⌝ ∗
    lift M ∗ lift (c99ByteSlice bd doff dstOld) ∗ lift (c99ByteSlice bs soff srcBs))
  post _ rv := iprop(⌜rv = .void⌝ ∗
    lift M ∗ lift (c99ByteSlice bd doff (strcopyResult dstOld srcBs)) ∗
    lift (c99ByteSlice bs soff srcBs))

private theorem strcopy_slice_lt {dstOld srcBs : List (Option UInt8)}
    (hlt : srcBs.length < dstOld.length) :
    (srcBs ++ dstOld.drop srcBs.length).take srcBs.length ++ [some 0] ++
        (srcBs ++ dstOld.drop srcBs.length).drop (srcBs.length + 1) =
      strcopyResult dstOld srcBs := by
  simp only [strcopyResult, hlt, ↓reduceIte, List.take_left, List.drop_append]
  have h1 : srcBs.length + 1 - srcBs.length = 1 := by omega
  simp [h1, List.drop_drop]

private theorem strcopy_slice_trunc {dstOld srcBs : List (Option UInt8)}
    (hge : ¬ srcBs.length < dstOld.length) (hpos : 0 < dstOld.length) :
    dstOld.take 0 ++ [some 0] ++ dstOld.drop 1 = strcopyResult dstOld srcBs := by
  simp [strcopyResult, hge, hpos]

/-- `lib/curlx/strcopy.c:curlx_strcopy`. -/
theorem curlx_strcopy_holds (prog : Program) (ext : ExtFn)
    (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : Heaplet → Prop)
    (hExtMemcpy : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99WritableBlock bd dsz h ∧ c99ReadableBlock bs ssz h) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]!
        (strcopySpec bd bs dsz ssz doff soff dstOld srcBs M) := by
  wp_start
  iintro ⟨%hp, HM, Hdst, Hsrc⟩
  obtain ⟨dlo, dhi, slo, shi, rfl, hdLt, hsLt, hdszLt, hsszLt,
    hdoff, hdlo, hdhi, hdsz, hsoff, hslo, hshi, hssz⟩ := hp
  wp_straight
  by_cases hlt : srcBs.length < dstOld.length
  · wp_straight
    wp_memcpy hMem
    wp_run
    rw [strcopy_slice_lt hlt]; wp_post
  · wp_straight
    by_cases hpos : 0 < dstOld.length
    · wp_run
      rw [strcopy_slice_trunc hlt hpos]; wp_post
    · have hzero : dstOld.length = 0 := by omega
      wp_run
      rw [show strcopyResult dstOld srcBs = dstOld by simp [strcopyResult, hzero]]; wp_post

end

end Curl.IrisProof.Strcopy
