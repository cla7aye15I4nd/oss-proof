import Zlib.Proof.Gzread.Look.InitC
import Zlib.Proof.Gzread.Look.VC.VC16

/-! # `gz_look`, allocation failure branch: the `free` premises derived (`Zlib.Proof.GzreadLookAllocFailC`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzL_freshHeap_shape {m m' : Mem} {rv : Val} {n : Nat} (h : GzFreshHeap m m' rv n) :
    rv = .null ∨ ∃ b, rv = .ptr b 0 := by
  rcases h with h | ⟨b, _, h, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, h⟩

/-- The `gz_error(state, Z_MEM_ERROR, "out of memory"); return -1;` obligation after both `free`s. -/
def GzLookOomObl (c2 : CallContract) (K : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ (hsz : gzLookOomStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64),
    c2.pre (allocAt m sb hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
      [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
    ∀ rv m'' os'', c2.post (allocAt m sb hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m'' os'' →
      K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m'' os''

theorem gzL_freePost_keep {m m' : Mem} {os os' : OSState} {v rv : Val} {x : BlockId}
    (hpo : FreePost m os [v] rv m' os') (hv : v = .null ∨ ∃ b, v = .ptr b 0 ∧ b ≠ x) :
    m'.blocks x = m.blocks x := by
  rcases hv with rfl | ⟨b, rfl, hb⟩
  · exact hpo.2.2.2.1 rfl x
  · exact (hpo.2.2.2.2 b rfl).2 x (Ne.symm hb)

theorem gzLook_allocFail_C {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cf c2 : CallContract} {K : ContPost}
    {m : Mem} {os : OSState} {gz : BlockId} {vals : FieldVals} {w : BitVec 32} {rv1 rv2 : Val} {m4 : Mem} {os4 : OSState}
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false)
    (hpref : ∀ m' os' args, os' = os → C99.Proof.VCGen.FreePre m' os' args → cf.pre m' os' args) (hpostf : cf.post = FreePost)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hgz : (m.blocks gz).isSome = true)
    (hA : GzLookAfterAlloc prog.tags m os gz vals w rv1 rv2 m4 os4)
    (HE : ∀ rv1' m1 os1 rv2' m2 os2, FreePost m4 os4 [rv2] rv1' m1 os1 → FreePost m1 os1 [rv1] rv2' m2 os2 →
      GzLookOomObl c2 (gzLookBlkK K) m2 os2 gz) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m4, os := os4 } gzLookAllocFail := by
  obtain ⟨hos4, _, hs4, _, hf1, hf2, hdist, _⟩ := hA
  have hne_gz : ∀ {rv : Val} {n : Nat}, GzFreshHeap m m4 rv n → rv = .null ∨ ∃ b, rv = .ptr b 0 ∧ b ≠ gz := by
    intro rv n hf
    rcases hf with h0 | ⟨b, _, hr, hn, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, hr, fun he => by subst he; rw [hn] at hgz; cases hgz⟩
  have hfreePre : ∀ {rv : Val} {n : Nat}, GzFreshHeap m m4 rv n → C99.Proof.VCGen.FreePre m4 os4 [rv] := by
    intro rv n hf
    rcases hf with rfl | ⟨b, blk, rfl, _, hb, hk, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl, blk, hb, hk⟩
  refine gzLook_allocFail_block rfl rfl ?_
  refine gzLook_allocFail_frees h hcf hsymf hretf hptf hvaf hpostf hs4 (by simp [FieldVals.set])
    (gzL_freshHeap_shape hf1) (gzL_freshHeap_shape hf2) (hpref _ _ _ hos4 (hfreePre hf2)) ?_ ?_
  · intro rv m1 os1 hpo
    refine ⟨_, hs4.of_blocks_eq (gzL_freePost_keep hpo (hne_gz hf2)), by simp [FieldVals.set], ?_⟩
    refine hpref _ _ _ (hpo.2.1.trans hos4) ?_
    rcases hf1 with rfl | ⟨b1, blk1, rfl, _, hb1, hk1, _⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨b1, rfl, blk1, ?_, hk1⟩
      rw [gzL_freePost_keep hpo (x := b1) ?_]
      · exact hb1
      · rcases hf2 with rfl | ⟨b2, _, rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b2, rfl, fun he => hdist b1 b2 rfl rfl he.symm⟩
  · intro rv1' m1 os1 rv2' m2 os2 hpo1 hpo2
    exact gzLook_allocFail_err h hc2 hsym2 hret2 hpt2 hva2 (HE rv1' m1 os1 rv2' m2 os2 hpo1 hpo2)

end Zlib.Proof
