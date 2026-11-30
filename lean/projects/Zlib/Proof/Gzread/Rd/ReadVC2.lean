import Zlib.Proof.Gzread.Rd.ReadVC1
import Zlib.Proof.Gzread.Look.VC.VC7

/-! # `gz_read`: `if (len == 0) return 0;` (`Zlib.Proof.GzreadRdReadVC2`)

Remaining obligation after this segment: `GzrdReadAfterLenVC` (from `if (state->skip && gz_skip(state) == -1)
return 0;` on), at the explicit state `{ regs := gzrdReadRegs gz bufPtr len .undef .undef, stack := [("n", bid, u32)],
mem := allocAt m bid …, os }` with `len ≠ 0`.

## Hand-off (layer above `gz_fetch`)
Done (0 hypotheses beyond the coherent `gz_fetch` spec): `gz_skip_have` coherent (`gzrdSkipHaveSpecCoh`),
`gz_skip` (`gzrdSkipSpecFull h userExt F`, frozen form `gzrdSkipSpecFrozen`).
`gz_read`: packaging done (`gzrdReadSpecCohOfVC`, `gzrdReadSpecFrozen`); VC segments: declarations
(`gzrd_read_decls` → `GzrdReadRestVC`), `len == 0` (`gzrd_read_lenCheck` → `GzrdReadAfterLenVC`).
Next steps for `gz_read`: (1) `state->skip && gz_skip(state) == -1` (reuse `gzrdSkipSpecFull`; the `return 0` after a
failed skip needs `FrozenGzReadPostCoh` from the skip's step post: extra-set monotonicity as in
`gzrd_frozenStepPost_reflX`, the buffer is untouched since it is disjoint from the owned blocks, and the slot `n`
is dropped with `gzAv_freeStack_single`); (2) `got = 0; err = 0;`; (3) the loop with invariant: step pre at the
current witness, `FrozenGzReadStepPost` from entry with extra `PtrBlock buf`, `got + len = len0`,
`buf = buf0 + got`, `Readable buf0 got`, `PreservesOutsideRange` outside `[buf0, buf0+len0)`, `Writable buf len`;
NOT the tight `GzStateInv` (R6 in `GzreadRdSkip`); measure `rb * 2^70 + 4 * len + phase` (phase: `have > 0` or
`eof ∧ avail_in = 0` ↦ 0, `LOOK`/`COPY` ↦ 1, `GZIP` ↦ 2); (4) the tail `if (len && eof) past = 1; return got;`.
Public functions and `gzclose_r` are named hypotheses of `Zlib.Proof.GzreadApi.frozenGzreadSpecs`. -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The empty `GZ_READ` step for an arbitrary extra modified set. -/
theorem gzrd_frozenStepPost_reflX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {X : BlockSet} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw) :
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw X m os gw := by
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, hms⟩ := hstep
  refine ⟨⟨hlib, rfl, rfl, rfl, hinv, hmode, hfresh, fun b hb hn => absurd hb hn, hsv, fun b hb => Or.inl hb,
    ⟨fun _ _ _ => rfl, fun b blk h1 h2 _ => by rw [h1] at h2; cases h2⟩, StackPostPreserved.refl m _,
    fun b blk hb _ => Or.inl (by rw [hb]; rfl), hms⟩, [], fun _ => False, ?_, fun b hb => ?_⟩
  · exact gzAv_osEff_congr (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩)
      (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩) (OSLocalEffect.refl m os)
  · rcases hb with ⟨r, hr, _⟩ | hb
    · cases hr
    · exact hb.elim

/-- `gz_read` returning `0` without any effect. -/
theorem gzrd_readPostCoh_zero {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} :
    FrozenGzReadPostCoh prog gEnv m0 os0 m os args (.int .u64 0) m os := by
  intro gw bufPtr len _ hst
  exact ⟨0, gw, rfl, Nat.zero_le _, id, Or.inl rfl, fun bb boff _ => PreservesOutsideRange.refl m bb boff _,
    fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, gzrd_frozenStepPost_reflX hst⟩

theorem gzrd_freeStack_alloc_blocks {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {sz al : Nat} {base : UInt64} {init : Nat → MemByte}
    (hsz : sz < ptrDiffLimit) (hal : 0 < al) (hba : base.toNat % al = 0) (b : BlockId) :
    ((allocAt m bid hle sz al .rw .stack base init hsz hal hba).freeStack [bid]).blocks b = m.blocks b := by
  by_cases hb : b = bid
  · subst hb
    rw [freeStack_blocks_mem_stack _ _ (List.mem_singleton.mpr rfl) (allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _) rfl,
      m.fresh b hle]
  · rw [freeStack_blocks_not_mem _ _ (fun h => hb (List.mem_singleton.mp h)),
      allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hb]

theorem gzrd_vcBinary_u64_eq0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {t1 : CTy}
    (ht1 : t1.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .eq (a.toNat : Int) ((0 : Nat) : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u64 a) t1 (Sem.ofIntCast .i32 ((0 : Nat) : Int)) (.int .i32) K := by
  have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

/-- The VC of `gz_read` from `if (state->skip && gz_skip(state) == -1) return 0;` on (`len ≠ 0`). -/
def GzrdReadAfterLenVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) (bufPtr : Val) (len : BitVec 64) : Prop :=
  len ≠ 0 →
  ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
    (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32))),
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy (gzrdKBlk5 k)
      { regs := gzrdReadRegs gz bufPtr len .undef .undef,
        stack := [("n", bid, .int .u32)],
        mem := allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
          .rw .stack base (fun _ => .undef) hsz hal hba,
        os := os }
      ((gzrdReadBodyList inv meas).drop 4)

theorem gzrd_read_lenCheck {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {m : Mem} {os : OSState} {gz : BlockId} {bufPtr : Val} {len : BitVec 64}
    (H : GzrdReadAfterLenVC prog strict contracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os [.ptr gz 0, bufPtr, .int .u64 len])
      m os gz bufPtr len) :
    GzrdReadRestVC prog strict contracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os [.ptr gz 0, bufPtr, .int .u64 len])
      m os gz bufPtr len := by
  intro bid hle base hba hsz hal
  have H' := fun hne => H hne bid hle base hba hsz hal
  clear H
  unfold gzrdReadBodyList at H' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrdReadCfg, gzreadTU_fn_gz_read] at H' ⊢
  simp only [↓reduceIte, List.drop] at H' ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine gzrd_vcBinary_u64_eq0 rfl ?_
  by_cases h0 : len = 0
  · subst h0
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int rfl ?_
    dsimp only [SymState.exitFn, List.map]
    exact gzrd_readPostSH_ext (Nat.le_succ_of_le hle) (gzrd_freeStack_alloc_blocks hle hsz hal hba)
      ⟨gzrd_readPostCoh_zero, fun _ _ _ _ h => h⟩
  · have hcmp : Sem.cmpOrd .eq ((len.toNat : Nat) : Int) ((0 : Nat) : Int) = false := by
      have : len.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      simp [Sem.cmpOrd, this]
    rw [hcmp]
    refine vcBranch_int_eq_zero rfl ?_
    exact H' h0

end Zlib.Proof.GzreadRd
