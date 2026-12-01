import Libpsl.Proof.Spec

/-!
# `GetUtfMode` (`Libpsl.Proof.GetUtfMode`)

`return length > 0 && graph[length - 1] < 0x80;`: the read is in bounds because `length > 0`
excludes the null graph that `opt_readable` allows.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem getUtfMode_vcFn (prog : Prog) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetUtfMode
      (annotateCStmt {} lookupTU_fn_GetUtfMode.body)
      (vcPre prog.tags GetUtfMode_contract) (vcPost prog.tags GetUtfMode_contract) := by
  intro m os args hvt hlen hpre
  simp only [lookupTU_fn_GetUtfMode] at hlen hvt
  match args, hlen with
  | [g, n], _ =>
  have hn := hvt (⟨"length", .typedef "size_t" (.int .u64)⟩, n) (by simp)
  simp only [ValScalarTyped, CTy.unqual] at hn
  obtain ⟨N, rfl⟩ := hn
  have hr : OptReadable m g N.toNat := hpre
  dsimp only [lookupTU_fn_GetUtfMode, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  have hpost : ∀ r, vcPost prog.tags GetUtfMode_contract m os [g, .int .u64 N] (.int .i32 r) m os := by
    intro r
    exact ⟨rfl, FramePreserved.refl _ _⟩
  refine ⟨fun hpos => ?_, fun _ => hpost 0⟩
  have hN : 0 < N.toNat := by
    by_cases h : 0 < N.toNat
    · exact h
    · exfalso; apply hpos; simp [h]
  rcases hr with ⟨_, h0⟩ | ⟨b, off, blk, rfl, hb, hin, hbytes⟩
  · omega
  rw [inBounds_iff] at hin
  have hsub : (N - BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat =
      N.toNat - 1 := by
    have h1 : (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := by
      rfl
    have hlt := N.isLt
    have h64 : (2 : Nat) ^ IntKind.u64.bits = 18446744073709551616 := rfl
    rw [BitVec.toNat_sub, h1, h64]
    rw [h64] at hlt
    omega
  rw [hsub]
  refine ⟨by simp, ?_⟩
  rw [evalPtrAdd_byte (sizeofTy_const_byte _ _ rfl) hb (by omega) (by omega)]
  obtain ⟨u, hu⟩ := hbytes (N.toNat - 1) (by omega)
  have hoff : (Int64.ofInt (off.toInt + ((N.toNat - 1 : Nat) : Int))).toInt = off.toInt + (N.toNat - 1 : Nat) :=
    int64_ofInt_toInt (by have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega)
      (by have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega)
  obtain ⟨bv, hbv⟩ := readVal_byte (tags := prog.tags) (el := (CTy.int IntKind.u8).const_)
    (k := .u8) rfl rfl rfl hb (by rw [hoff]; omega) (by rw [hoff]; omega)
    ⟨u, by rw [hoff]; rw [← hu]; congr 1; omega⟩
  refine ⟨⟨blk, hb⟩, ?_⟩
  rw [hbv]
  vc_unfold
  refine ⟨fun _ => hpost 1, fun _ => hpost 0⟩

theorem getUtfMode_safe {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    ContractSafe prog gEnv m0 GetUtfMode_contract := by
  refine contractSafe_of_vcFn (fn := lookupTU_fn_GetUtfMode) rfl
    (by rw [libpsl_fns h]; rfl) (by rw [libpsl_fnProtos h]; rfl) rfl rfl
    (erase_annotateCStmt {} _)
    (fun p hp => by simp only [lookupTU_fn_GetUtfMode, List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun m args rv m' hp => ?_⟩) (fun _ _ _ _ _ _ hp => hp) (getUtfMode_vcFn prog)
  simp only [GetUtfMode_contract] at hp
  split at hp
  · split at hp
    · exact ⟨_, rfl⟩
    · exact hp.elim
  · exact hp.elim

end Libpsl.Proof
