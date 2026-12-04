import Example.Proof.Basic

/-!
# `fill` (`Example.Proof.Fill`)

A `for` loop storing a byte through a pointer. The loop is annotated (`fillCfg`) with the
invariant `fillInv` and the measure `fillMeas` (`n - i`); the VC of one iteration is the
store `dst[i] = v` (`evalPtrAdd_u8`, `writeVal_u8`) and `i++`.
-/

namespace Example.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Example.Spec Example.Bytes

/-- Loop measure of `for (i = 0; i < n; i++)`: `n - i`. -/
def fillMeas (s : SymState) : Nat :=
  match s.regs.lookup "i", s.regs.lookup "n" with
  | some (.int _ i, _), some (.int _ n, _) => n.toNat - i.toNat
  | _, _ => 0

/-- Memory after `k` iterations, relative to the memory `m` at the call: only the block of `d` has
changed, its metadata is unchanged, and its bytes `[0, k)` (from `d`) hold `V`. -/
def FillState (m m1 : Mem) (d : Val) (k : Nat) (V : BitVec IntKind.u8.bits) : Prop :=
  (∀ b, PtrBlock d ≠ some b → m1.blocks b = m.blocks b) ∧
  ∀ b off origin blk0, d = .ptr b off origin → m.blocks b = some blk0 →
    ∃ blk1, m1.blocks b = some blk1 ∧ BlockMetaEq blk0 blk1 ∧
      ∀ i < k, blk1.bytes (off.toInt.toNat + i) = .byte (UInt8.ofBitVec V)

/-- The parameter registers of `fill`. -/
def fillRegs (d : Val) (N : BitVec IntKind.u64.bits) (V : BitVec IntKind.u8.bits) : RegEnv :=
  [("v", .int .u8 V, .int .u8), ("n", .int .u64 N, .int .u64), ("dst", d, .ptr (.int .u8))]

/-- Loop invariant (`s0`: state before `i = 0`, `s1`: state at the test `i < n`). -/
def fillInv (s0 : SymState) (c : Nat) (s1 : SymState) : Prop :=
  c = fillMeas s1 ∧ s1.stack = [] ∧ s1.os = s0.os ∧
  ∃ (d : Val) (N : BitVec IntKind.u64.bits) (V : BitVec IntKind.u8.bits) (k : Nat),
    s0.regs = ("i", .undef, .int .u64) :: fillRegs d N V ∧
    s1.regs = ("i", .int .u64 (BitVec.ofNat IntKind.u64.bits k), .int .u64) :: fillRegs d N V ∧
    k ≤ N.toNat ∧ (N.toNat = 0 ∨ Writable s0.mem d N.toNat) ∧
    FillState s0.mem s1.mem d k V

/-- Annotation of the body: the one loop gets `fillInv` / `fillMeas`. -/
def fillCfg : AnnConfig where
  loops := fun _ => some ⟨fillInv, fillMeas⟩

theorem fill_vcFn (prog : Prog) :
    vcFn prog strictPointerConfig (noSpecs prog) bytesTU_fn_fill
      (annotateCStmt fillCfg bytesTU_fn_fill.body)
      (vcPre prog.tags fill_contract) (vcPost prog.tags fill_contract) := by
  intro m os args hvt hlen hpre
  simp only [bytesTU_fn_fill] at hlen hvt
  match args, hlen with
  | [d, n, v], _ =>
  have hn := hvt (⟨"n", .int .u64⟩, n) (by simp)
  have hv := hvt (⟨"v", .int .u8⟩, v) (by simp)
  simp only [ValScalarTyped, CTy.unqual] at hn hv
  obtain ⟨N, rfl⟩ := hn
  obtain ⟨V, rfl⟩ := hv
  have hw : N.toNat = 0 ∨ Writable m d N.toNat := hpre
  dsimp only [bytesTU_fn_fill, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fillCfg,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨by rw [sizeofTy_int, ptrDiffLimit_val]; decide, by rw [alignofTy_int]; decide,
    ⟨by simp [ValScalarTyped, CTy.unqual], fun bv' hbv' => ?_⟩, fun nn s1 hinv => ?_⟩
  · -- `i = 0` establishes the invariant
    subst hbv'
    exact ⟨rfl, rfl, rfl, d, N, V, 0, rfl, rfl, Nat.zero_le _, hw, fun _ _ => rfl,
      fun _ _ _ blk0 _ hb => ⟨blk0, hb, BlockMetaEq.refl _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  -- one test of `i < n`
  obtain ⟨hn, hstk, hos, d', N', V', k, hs0, hs1, hk, hw', hfs⟩ := hinv
  simp only [List.cons.injEq, Prod.mk.injEq, fillRegs, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hs0
  obtain ⟨rfl, rfl, rfl⟩ := hs0
  rcases s1 with ⟨r1, st1, m1, os1⟩
  dsimp only at hs1 hstk hos hfs hn hw'
  subst hs1 hstk hos hn
  simp only [fillRegs]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  have hkN' : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk N.isLt
  have hkk : (BitVec.ofNat IntKind.u64.bits k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hkN'
  rw [hkk]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · -- `i < n`: the store `dst[i] = v` and `i++`
    have hkN : k < N.toNat := by
      by_cases hc : k < N.toNat
      · exact hc
      · exfalso; apply hlt; simp only [decide_eq_true_eq]; rw [ite_eq_right (by omega)]
    rcases hw with h0 | ⟨b, off, blk, origin, rfl, hblk, hperm, hin, hbound⟩
    · omega
    refine ⟨by simp, ?_⟩
    vc_unfold
    vc_unfold
    have hin' := hin
    rw [inBounds_iff] at hin'
    obtain ⟨blk1, hblk1, hmeta, hpref⟩ := hfs.2 b off origin blk rfl hblk
    have hsz1 : blk1.size = blk.size := hmeta.1
    have hszlt := blk.sizeLt
    rw [ptrDiffLimit_val] at hszlt
    have hoffk : (Int64.ofInt (off.toInt + (k : Int))).toInt = off.toInt + k :=
      int64_ofInt_toInt (by omega) (by omega)
    have hbyte : PtrOrigin.covers origin (off.toInt + (k : Int)) 1 = true := by
      cases origin with
      | none => rfl
      | some o =>
        simp [PtrOrigin.covers] at hbound ⊢
        omega
    rw [evalPtrAdd_u8 hblk1 (by omega) (by omega) origin
      (covers_address_of_value hbound) (covers_address_of_value hbyte)]
    have hcovers : PtrOrigin.covers origin (Int64.ofInt (off.toInt + k)).toInt
        (sizeofTy prog.tags (.int .u8)) = true := by
      rw [hoffk, sizeofTy_int]
      exact hbyte
    have hsel : selectionOrigin prog.tags m1 .lval false b (Int64.ofInt (off.toInt + k))
        (.int .u8) origin none = some origin := by
      change (guard (PtrOrigin.covers origin _ (sizeofTy prog.tags (.int .u8)) = true) >>=
        fun _ : Unit => some origin) = some origin
      rw [hcovers]
      rfl
    change (match selectionOrigin prog.tags m1 .lval false b (Int64.ofInt (off.toInt + k))
        (.int .u8) origin none with | some _ => _ | none => False)
    rw [hsel]
    refine ⟨⟨blk1, hblk1⟩, by simp [ValScalarTyped, CTy.unqual], ?_⟩
    rw [writeVal_u8 hblk1 (by omega) V]
    obtain ⟨m', hm'⟩ := writeBytes_eq_some (bs := [.byte (UInt8.ofBitVec V)])
      (off := Int64.ofInt (off.toInt + (k : Int))) hblk1 (hmeta.2.2.1.trans hperm)
      (by rw [inBounds_iff, hoffk, hsz1]; simp only [List.length_cons, List.length_nil]; omega)
    rw [hm']
    vc_unfold
    vc_unfold
    have hinc : BitVec.ofNat IntKind.u64.bits k +
        BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
        BitVec.ofNat IntKind.u64.bits (k + 1) := by
      have h1 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
          BitVec.ofNat IntKind.u64.bits 1 := by decide
      rw [h1, BitVec.ofNat_add_ofNat]
    have hk1 : (BitVec.ofNat IntKind.u64.bits (k + 1)).toNat = k + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by simp [ValScalarTyped, CTy.unqual], fun bv' hbv' => ?_⟩
    subst hbv'
    rw [hinc]
    have hblk2 := writeBytes_blocks_eq hblk1 hm'
    refine ⟨?_, rfl, rfl, rfl, Val.ptr b off origin, N, V, k + 1, rfl, rfl, hkN,
      Or.inr ⟨b, off, blk, origin, rfl, hblk, hperm, hin, hbound⟩, fun b' hb' => ?_, fun b'' off'' origin' blk0 heq hb0 => ?_⟩
    · simp [fillMeas, RegEnv.lookup_cons, hk1, hkk]
      omega
    · have hne : b' ≠ b := fun h => hb' (by simp [PtrBlock, Val.address?, h])
      rw [writeBytes_blocks_ne hm' hne]
      exact hfs.1 b' hb'
    · cases heq
      rw [hblk] at hb0
      cases hb0
      refine ⟨_, hblk2, hmeta, fun i hi => ?_⟩
      dsimp only
      rw [hoffk]
      by_cases hik : i < k
      · rw [ite_eq_right (by simp only [List.length_cons, List.length_nil]; omega)]
        exact hpref i hik
      · rw [ite_eq_left (by simp only [List.length_cons, List.length_nil]; omega)]
        have : i = k := by omega
        subst this
        have h : (off.toInt + (i : Int)).toNat = off.toInt.toNat + i := by omega
        rw [h, Nat.sub_self]
        rfl
  · -- `i == n`: leave the loop
    have hkN : k = N.toNat := by
      by_cases hc : k < N.toNat
      · exfalso; apply hge; simp only [decide_eq_true_eq]; rw [ite_eq_left (by omega)]; decide
      · omega
    refine ⟨?_, FramePreserved.of_unchanged fun b hb => hfs.1 b fun hd => hb ⟨d, by simp, hd⟩⟩
    show N.toNat = 0 ∨ Filled m1 d (UInt64.ofBitVec N) (UInt8.ofBitVec V)
    rcases hw with h0 | ⟨b, off, blk, origin, rfl, hblk, _, _, _⟩
    · exact Or.inl h0
    · obtain ⟨blk1, hblk1, _, hpref⟩ := hfs.2 b off origin blk rfl hblk
      exact Or.inr ⟨b, off, blk1, origin, rfl, hblk1, fun i hi => hpref i (by rw [hkN]; exact hi)⟩

theorem fill_safe {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Example.allFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    ContractSafe prog gEnv fill_contract := by
  refine contractSafe_of_vcFn (fn := bytesTU_fn_fill) rfl
    (by rw [example_fns h]; rfl) (by rw [example_fnProtos h]; rfl) rfl rfl
    (erase_annotateCStmt fillCfg _)
    (fun p hp => by simp only [bytesTU_fn_fill, List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl ⟨rfl, fun m args rv m' hp => ?_⟩) ?_ (fill_vcFn prog)
  · simp only [fill_contract] at hp
    split at hp
    · split at hp
      · rfl
      · exact hp.elim
    · exact hp.elim
  · intro m args rv m1 m2 hblks
    simp only [fill_contract]
    split
    · split
      · rintro (h0 | ⟨b, off, blk, origin, hd, hb, hbytes⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨b, off, blk, origin, hd, (hblks b).trans hb, hbytes⟩
      · exact id
    · exact id

end Example.Proof
