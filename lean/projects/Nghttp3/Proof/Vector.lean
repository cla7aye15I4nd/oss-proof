import Nghttp3.Safety
import Nghttp3.Code.lib.«nghttp3_vec.c»
import VCGen.Call
import VCGen.AutoCore

namespace Nghttp3.Proof.Vector

open C99 C99.Sem C99.Spec C99.Proof Machine VCGen VCGen.Call Nghttp3.Spec Nghttp3.Vec

private abbrev vecTy := CTy.typedef "nghttp3_vec" (.structTy "nghttp3_vec")
private abbrev sizeTy := CTy.typedef "size_t" (.int .u64)
private abbrev resultTy := CTy.typedef "uint64_t" (.int .u64)
private abbrev params (p : Val) (n : BitVec 64) : RegEnv :=
  [("n", .int .u64 n, sizeTy), ("vec", p, .ptr (.const_ vecTy))]

private def measure (s : SymState) : Nat :=
  match s.regs.lookup "n", s.regs.lookup "i" with
  | some (.int .u64 n, _), some (.int .u64 i, _) => n.toNat - i.toNat
  | _, _ => 0

private def invariant (m : Mem) (os : OSState) (p : Val) (n : BitVec 64)
    (_ : SymState) (remaining : Nat) (s : SymState) : Prop :=
  ∃ i ≤ n.toNat, remaining = n.toNat - i ∧ s = {
    mem := m, os := os, regs := [
      ("res", .int .u64 (vecSum m p i), resultTy),
      ("i", .int .u64 (BitVec.ofNat 64 i), sizeTy)] ++ params p n }

private def config (m : Mem) (os : OSState) (p : Val) (n : BitVec 64) : AnnConfig where
  loops := fun _ => some ⟨invariant m os p n, measure⟩

theorem body (prog : Prog) (p : Val) (n : BitVec 64) (mem : Mem) (os0 : OSState)
    (valid : ValidVec mem p (UInt64.ofBitVec n))
    (size : sizeofTy prog.tags (.const_ vecTy) = 16)
    (layout : fieldLayout? prog.tags (.const_ vecTy) "len" = some (8, sizeTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) vecTU_fn_nghttp3_vec_len
      (annotateCStmt (config mem os0 p n) vecTU_fn_nghttp3_vec_len.body)
      (fun m os args => m = mem ∧ os = os0 ∧ args = [p, .int .u64 n])
      (fun _ _ _ rv m' _ => rv = .int .u64 (vecSum mem p n.toNat) ∧ ∀ b, m'.blocks b = mem.blocks b) := by
  rintro m os args _ _ ⟨rfl, rfl, rfl⟩
  dsimp only [vecTU_fn_nghttp3_vec_len, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, config,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  iterate 8 vc_unfold
  refine ⟨by change 8 < 2 ^ 63; decide, by change 0 < 8; decide,
    by change 8 < 2 ^ 63; decide, by change 0 < 8; decide, ⟨_, rfl⟩, ?_⟩
  rintro _ rfl
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rintro _ rfl
    exact ⟨0, Nat.zero_le _, rfl, rfl⟩
  · rintro _ _ ⟨i, hi, rfl, rfl⟩
    simp only [params]
    iterate 7 vc_unfold
    have hi64 : i < 2^64 := Nat.lt_of_le_of_lt hi n.isLt
    have ui : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt hi64
    trace_state

end Nghttp3.Proof.Vector
