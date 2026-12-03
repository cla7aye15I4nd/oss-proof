import Nghttp2.Code.lib.«nghttp2_http.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp2_http.c`: `lws`

`lws(s, n)` returns 1 when the `n` bytes at `s` are all `' '` or `'\t'` and 0 at the first other
byte. `lws_body` proves the body in `SepLogic.PCM`: `s` points at offset `o` of block `b` and
owns, with any fraction `q`, the bytes `bs` (arbitrary contents; `n` may be zero) and `n` is
their length; the footprint is handed back and the result is canonical.

The loop is `WP.forCond_inv_exit` (the loop rule `WP.forCond_framed` with the whole footprint in the
invariant, so that the `return 0` inside the body can use the function's postcontinuation, which
is stated for the caller's frame). The invariant is the counter `i = k` with `k ≤ n` and the
buffer unchanged.

This theorem is a statement about the body in the PCM logic and is not a conjunct of the
project's `Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Nghttp2.Proof.Lws

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Nghttp2.Lib.Http

def lwsSpec : PCMFnSpec where
  paramTys := httpTU_fn_lws.params.map (·.ty)
  retTy := httpTU_fn_lws.retTy
  ghost := BlockId × Nat × BlockMeta × Frac × List UInt8 × BitVec IntKind.u64.bits
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.2.2.2]∧
      g.2.2.2.2.2.toNat = g.2.2.2.2.1.length ∧ g.2.1 + g.2.2.2.2.1.length ≤ g.2.2.1.size⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗ BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.1
  post := fun g _ rv =>
    ⌜PCMRetCanon httpTU_fn_lws.retTy rv⌝ ∗
    BlockInfo g.1 g.2.2.1 ∗ BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.1

theorem lws_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "lws" httpTU_fn_lws lwsSpec := by
  pcm_enter
  rename_i bS _
  rcases _g with ⟨b, o, bm, q, bs, nbv0⟩
  have hS := _hSt.elim_pure_sep_right
  clear _hSt
  obtain ⟨⟨heq, hnl, hbd⟩, _hSt⟩ := hS
  dsimp only at heq hnl hbd _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ hbv
  subst hbv
  have hlen64 : bs.length < 2 ^ 64 := hnl ▸ _bv.isLt
  pcm_run
  let I : Nat → PProp := fun k =>
    ⌜k ≤ bs.length⌝ ∗
    StackSlot prog.tags _bid (CTy.typedef "size_t" (CTy.int IntKind.u64))
      (Val.int IntKind.u64 (BitVec.ofNat 64 k)) ∗
    StackSlot prog.tags bS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
      (Val.ptr b (Int64.ofInt ↑o)) ∗
    StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64))
      (Val.int IntKind.u64 _bv) ∗
    BlockInfo b bm ∗ BytesAt b o q bs
  let Q : Unit → PProp := fun _ =>
    StackSlot prog.tags _bid (CTy.typedef "size_t" (CTy.int IntKind.u64))
      (Val.int IntKind.u64 _bv) ∗
    StackSlot prog.tags bS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
      (Val.ptr b (Int64.ofInt ↑o)) ∗
    StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64))
      (Val.int IntKind.u64 _bv) ∗
    BlockInfo b bm ∗ BytesAt b o q bs
  refine WP.forCond_inv_exit I Q (a0 := 0) (F := _F) ?_ ?_ ?_ ?_
  · refine _hSt.conseq ?_
    dsimp only [I]
    refine psep_pure_intro_left (Nat.zero_le _) ?_
    pcm_cancel
  · intro a m os hIa
    exact ⟨_, rfl⟩
  · intro j hj hIH hExit k mL osL hIa s1 hd
    obtain ⟨hkLe, hIa⟩ := hIa.elim_pure_left
    dsimp only [stepDet, stepExprPure] at hd
    injection hd with hEq; injection hEq with hEq; subst hEq
    dsimp only
    pcm_run
    rotate_left
    · refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
      refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
      pcm_close_post
    all_goals try
      (refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) (fun _hPost => ?_)
       refine (hk _ _ _ ?_ (by first | rfl | trivial | assumption)).le hj
       pcm_close_post)
    all_goals simp only [loopNext]
    all_goals pcm_run
    all_goals (
      have hk64 : k < 2 ^ 64 := by omega
      have hlt : k < bs.length := by
        have h := _hib
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at h
      have hI : ∀ v : Val, v = Val.int .u64 (BitVec.ofNat 64 (k + 1)) → ∀ m,
          PCMSt m (StackSlot prog.tags _bid (CTy.typedef "size_t" (CTy.int IntKind.u64)) v ∗
            StackSlot prog.tags bS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
              (Val.ptr b (Int64.ofInt ↑o)) ∗
            StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64)) (Val.int IntKind.u64 _bv) ∗
            BlockInfo b bm ∗ BytesAt b o q bs) _F → PCMSt m (I (k + 1)) _F := by
        intro v hv m hm
        subst hv
        refine hm.conseq ?_
        dsimp only [I]
        refine psep_pure_intro_left (by omega) ?_
        pcm_cancel
      refine hIH (k + 1) _ _ (hI _ ?_ _ _hSt)
      refine congrArg (Val.int IntKind.u64) ?_
      apply BitVec.eq_of_toNat_eq
      have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
      simp only [hua]
      simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt hk64]
      have h1 : ((k : Int) + 1) % 2 ^ 64 = (k : Int) + 1 := Int.emod_eq_of_lt (by omega) (by omega)
      change (((k : Int) + 1) % 2 ^ 64).toNat = (BitVec.ofNat 64 (k + 1)).toNat
      rw [BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega)]
      omega)
  · intro b' m os hSt
    have _hSt2 : PCMSt m
        (StackSlot prog.tags _bid (CTy.typedef "size_t" (CTy.int IntKind.u64))
          (Val.int IntKind.u64 _bv) ∗
        StackSlot prog.tags bS (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).const_.ptr
          (Val.ptr b (Int64.ofInt ↑o)) ∗
        StackSlot prog.tags _b (CTy.typedef "size_t" (CTy.int IntKind.u64))
          (Val.int IntKind.u64 _bv) ∗
        BlockInfo b bm ∗ BytesAt b o q bs) _F := hSt.conseq (by dsimp only [Q]; pcm_cancel)
    clear hSt
    pcm_run

/-- info: 'Nghttp2.Proof.Lws.lws_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lws_body

end Nghttp2.Proof.Lws
