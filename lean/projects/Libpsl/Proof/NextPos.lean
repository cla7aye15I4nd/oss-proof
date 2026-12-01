import Libpsl.Proof.Spec

/-!
# `NextPos` (`Libpsl.Proof.NextPos`)

`NextPos(&offset, &key, &multibyte_start)` writes only the three cells it is given:
- `++*pos` moves `offset` from graph byte `i < L` to `i + 1 ≤ L`;
- with `*multibyte_start` set (a key byte `jm < KL`), `++*key` moves `key` from `j < KL` to
  `j + 1 ≤ KL`; `*key - *multibyte_start` is a difference of two pointers into the key, and
  `**multibyte_start` reads key byte `jm`; `*multibyte_start = 0` stores a null pointer;
- otherwise `**key` reads key byte `j`, and either `*multibyte_start = *key` (a key byte `j < KL`)
  or `++*key`.

`GetMultibyteLength` is called through its spec; it changes no memory.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

/-- `p + 1` on a pointer `p` (as in `++*pos`), given the in-bounds result of the arithmetic. -/
theorem vcBinary_ptrAdd {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p v : Val} {t1 el : CTy}
    {K : Val → CTy → Prop} (ht : t1.unqual = .ptr el)
    (hadd : evalPtrAdd cfg tags m p el 1 = some v) (hp : ∃ b o, p = .ptr b o) :
    vcBinary cfg tags m .add p t1 (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K =
      K v t1.unqual := by
  obtain ⟨b, o, rfl⟩ := hp
  have ht1p : t1.isPtr = true := by
    unfold CTy.isPtr; rw [ht]
  unfold vcBinary
  have happ : Sem.applyBinary cfg tags m .add (.ptr b o) t1
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) = some (v, t1.unqual) := by
    unfold Sem.applyBinary
    have h1 : (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt
        else ↑(BitVec.ofInt IntKind.i32.bits 1).toNat) = 1 := by decide
    simp only [ht1p, Bool.true_or, ↓reduceIte, ht, valAsInt?]
    rw [h1, hadd]
    rfl
  have hne : (BinOp.add == .eq || BinOp.add == .ne) = false := rfl
  cases t1.intKind? <;> simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, happ]

/-- Two names `bp b o0 i = bp b' o0' i'` of one in-bounds pointer stay equal when both move by `d`. -/
theorem bp_eq_shift {m : Mem} {b b' : BlockId} {o0 o0' : Int64} {len len' i i' : Nat}
    (h : Region m b o0 len) (h' : Region m b' o0' len') (hi : i ≤ len) (hi' : i' ≤ len')
    (heq : bp b o0 i = bp b' o0' i') (d : Nat) : bp b o0 (i + d) = bp b' o0' (i' + d) := by
  have hti := h.toInt hi
  have hti' := h'.toInt hi'
  unfold bp at *
  simp only [Val.ptr.injEq] at heq ⊢
  obtain ⟨rfl, ho⟩ := heq
  refine ⟨rfl, ?_⟩
  have hc := congrArg Int64.toInt ho
  rw [hti, hti'] at hc
  congr 1
  push_cast
  omega

/-- A cell holds one value. -/
theorem Cell.val_eq {m : Mem} {cb : BlockId} {ty : CTy} {v v' : Val} (h : Cell m cb ty v)
    (h' : Cell m cb ty v') : v = v' := by
  obtain ⟨_, _, _, _, _, hr⟩ := h
  obtain ⟨_, _, _, _, _, hr'⟩ := h'
  have := (hr []).symm.trans (hr' [])
  exact Option.some.inj this

/-- `nextPosPost` from the cells written for one description `NPShape` of the entry state: the
key moved by `d ≤ 1` and `multibyte_start` is null, unchanged, or the old key. -/
theorem np_post {m m' : Mem} {bt oB kB mB gb kb : BlockId} {g0 k0 : Int64} {L i KL j : Nat}
    {mbv : Val} (hsh : NPShape m bt oB kB mB gb g0 L i kb k0 KL j mbv)
    (hfr : Frame m m' [oB, kB, mB]) (hO : Cell m' oB u8p (bp gb g0 (i + 1))) (d : Nat)
    (hd : d ≤ 1) (hK : Cell m' kB i8p (bp kb k0 (j + d))) (mv : Val) (hM : Cell m' mB i8p mv)
    (hmv : mv = .null ∨ mv = mbv ∨ mv = bp kb k0 j) :
    nextPosPost bt m [.ptr oB 0, .ptr kB 0, .ptr mB 0] .void m' := by
  refine ⟨rfl, fun oB' kB' mB' heq => ?_⟩
  simp only [List.cons.injEq, Val.ptr.injEq] at heq
  obtain ⟨⟨rfl, -⟩, ⟨rfl, -⟩, ⟨rfl, -⟩, -⟩ := heq
  refine ⟨hfr, fun gb' g0' L' i' kb' k0' KL' j' mbv' hsh' => ?_⟩
  obtain ⟨hg, hiL, hk, hjK, hcO, hcK, hcM, -⟩ := hsh
  obtain ⟨hg', hiL', hk', hjK', hcO', hcK', hcM', hmb', -⟩ := hsh'
  have hO' := bp_eq_shift hg hg' (Nat.le_of_lt hiL) (Nat.le_of_lt hiL') (hcO.val_eq hcO') 1
  have hK' := bp_eq_shift hk hk' (Nat.le_of_lt hjK) (Nat.le_of_lt hjK') (hcK.val_eq hcK')
  have hmbe := hcM.val_eq hcM'
  refine ⟨j' + d, mv, by omega, hO' ▸ hO, hK' d ▸ hK, hM, ?_⟩
  rcases hmv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact hmbe ▸ hmb'
  · exact Or.inr ⟨j', hjK', by simpa using hK' 0⟩

/-- A branch on an integer whose two continuations both hold. -/
theorem vcBranch_of_both {v : Val} {Kt Kf : Prop} (hv : ∃ k bv, v = .int k bv) (ht : Kt) (hf : Kf) :
    vcBranch v Kt Kf := by
  obtain ⟨k, bv, rfl⟩ := hv
  rw [vcBranch_int]
  exact ⟨fun _ => ht, fun _ => hf⟩

/-- Storing a null pointer into a cell. -/
theorem Cell.write_null {m : Mem} {cb : BlockId} {ty el : CTy} {v : Val}
    (h : Cell m cb ty v) (hty : ty.unqual = .ptr el) (hnc : ty.isConst = false) :
    ∃ m', Sem.writeVal m cb 0 ty .null = some m' ∧ Cell m' cb ty .null ∧
      m'.nextBlock = m.nextBlock ∧ (∀ b, b ≠ cb → m'.blocks b = m.blocks b) ∧
      ∀ blk, m.blocks cb = some blk → ∃ blk', m'.blocks cb = some blk' ∧ BlockMetaEq blk blk' := by
  obtain ⟨blk, hb, hp, hin, hal, _⟩ := h
  obtain ⟨m', hw⟩ := writeVal_ptr_some hnc hty hb hp hal hin (Or.inl rfl)
  have hwb : m.writeBytes cb 0 Mem.encodeNull = some m' := by
    unfold Sem.writeVal at hw
    simpa [hnc, hb, hty, hal, bind, Option.bind] using hw
  have hblk' := writeBytes_blocks_eq hb hwb
  refine ⟨m', hw, ⟨_, hblk', hp, ?_, ?_, fun tags => ?_⟩, writeBytes_nextBlock hwb,
    fun b hne => writeBytes_blocks_ne hwb hne, fun blk0 hb0 => ?_⟩
  · simpa [Mem.inBounds] using hin
  · simpa [Mem.isAligned] using hal
  · have hrd := readBytes_writeBytes_same hb hwb
    rw [encodeNull_length] at hrd
    unfold Sem.readVal
    rw [hty]
    simp only [hblk', bind, Option.bind, hrd, decodePtr_encodeNull, pure]
    have hal' : Mem.isAligned { blk with bytes := (fun i =>
        if (0 : Int64).toInt.toNat ≤ i ∧ i < (0 : Int64).toInt.toNat + Mem.encodeNull.length then
          Mem.encodeNull[i - (0 : Int64).toInt.toNat]?.getD .undef
        else blk.bytes i) } 0 8 = true := by
      simpa [Mem.isAligned] using hal
    simp only [hal', guard_true]
  · rw [hb] at hb0
    cases hb0
    exact ⟨_, hblk', rfl, rfl, rfl, rfl, rfl⟩

/-- The VC of `NextPos`. -/
theorem np_vcFn {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig libcExt}
    (hspec : ∃ sp, specs "GetMultibyteLength" = some sp ∧
      SpecIs sp lookupTU_fn_GetMultibyteLength (gmlPre bt)
        (fun m _ rv m' => MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) :
    vcFn prog strictPointerConfig specs lookupTU_fn_NextPos
      (annotateCStmt {} lookupTU_fn_NextPos.body)
      (fun m _ args => nextPosPre bt m args)
      (fun m os args rv m' os' => os' = os ∧ nextPosPost bt m args rv m') := by
  intro m os args _ _ hpre
  obtain ⟨htab, oB, kB, mB, rfl, gb, g0, L, i, kb, k0, KL, j, mbv, hsh⟩ := hpre
  have hstat := hP.statics "NextPos"
  obtain ⟨sp, hsp, hsym, hpty, hrty, hva, hpre_eq, hpost_eq⟩ := hspec
  dsimp only [lookupTU_fn_NextPos, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hstat]
  simp only [List.nil_append]
  vc_unfold
  vc_unfold
  vc_unfold
  obtain ⟨hg, hiL, hk, hjK, hcO, hcK, hcM, hmbok, hOK, hOM, hKM, hdist⟩ := id hsh
  obtain ⟨blkO, hbO, -, -, -, hrdO⟩ := id hcO
  refine ⟨⟨blkO, hbO⟩, ?_⟩
  rw [hrdO prog.tags]
  dsimp only
  have hadd := hg.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := i) (d := 1)
    (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) hiL
  rw [vcBinary_ptrAdd (p := bp gb g0 i) rfl (by simpa using hadd) ⟨_, _, rfl⟩]
  obtain ⟨m1, hw1, hc1, hn1, hne1, hmeta1⟩ := hcO.write (pb := gb)
    (po := Int64.ofInt (g0.toInt + ((i + 1 : Nat) : Int))) rfl rfl
  have hw1' : writeVal m oB 0 u8p (bp gb g0 (i + 1)) = some m1 := hw1
  rw [hw1']
  dsimp only
  have hd := hdist
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨-, hOk, hOt⟩, ⟨-, hKk, hKt⟩, -⟩ := hd
  have hfr1 : Frame m m1 [oB, kB, mB] := Frame.of_write (by simp) hn1 hne1 hmeta1
  have hk1 := Region.of_blocks_eq (hne1 kb (Ne.symm hOk)) hk
  have htab1 : TableReady m1 bt := Region.of_blocks_eq (hne1 bt (Ne.symm hOt)) htab
  have hcK1 := Cell.of_blocks_eq (hne1 kB (Ne.symm hOK)) hcK
  have hcM1 := Cell.of_blocks_eq (hne1 mB (Ne.symm hOM)) hcM
  obtain ⟨blkM1, hbM1, -, -, -, hrdM1⟩ := id hcM1
  refine ⟨⟨_, hbM1⟩, ?_⟩
  rw [hrdM1 prog.tags]
  dsimp only
  rcases hmbok with rfl | ⟨jm, hjm, rfl⟩
  · rw [vcBranch_null]
    refine ⟨fun h => h.elim, fun _ => ?_⟩
    vc_unfold
    vc_unfold
    have hen := hP.enum_none_of_mem (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)
    have hno := hP.noFunctionShadow "GetMultibyteLength"
      (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)
    have hpr : prog.fnProtos "GetMultibyteLength" =
        some (lookupTU_fn_GetMultibyteLength.retTy,
          lookupTU_fn_GetMultibyteLength.params.map (·.ty), false) := by
      rw [hP.proto_of_mem (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)]; rfl
    simp only [hen, hpr, hsp, hno, Option.map_some]
    refine ⟨hsym, by rw [hrty], by rw [hpty], by rw [hva]; rfl, ?_⟩
    vc_unfold
    obtain ⟨blkK1, hbK1, -, -, -, hrdK1⟩ := id hcK1
    refine ⟨⟨blkK1, hbK1⟩, ?_⟩
    rw [hrdK1 prog.tags]
    dsimp only
    simp only [bp]
    vc_unfold
    obtain ⟨bv, hbv⟩ := hk1.readByte (tags := prog.tags) (el := (CTy.int IntKind.i8).const_) hjK
      rfl rfl rfl
    refine ⟨by obtain ⟨blk, hb, _⟩ := hk1; exact ⟨blk, hb⟩, ?_⟩
    rw [hbv]
    vc_unfold
    have hco : Sem.coerceCallArgs m1 sp.paramTys sp.variadic
        [(Val.int IntKind.i8 bv, CTy.int IntKind.i8)] = some [.int .i8 bv] := by
      rw [hpty, hva]
      simp [lookupTU_fn_GetMultibyteLength, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    rw [hco, hpre_eq, hpost_eq]
    refine ⟨⟨htab1, bv, rfl⟩, fun rv m3 os' hpost => ?_⟩
    obtain ⟨rfl, hmu, r, rfl⟩ := hpost
    vc_unfold
    have hfr3 : Frame m m3 [oB, kB, mB] := hfr1.trans (Frame.of_memUnchanged _ hmu)
    have hcO3 := Cell.of_blocks_eq (hmu.2 oB) hc1
    have hcK3 := Cell.of_blocks_eq (hmu.2 kB) hcK1
    have hcM3 := Cell.of_blocks_eq (hmu.2 mB) hcM1
    have hk3 := Region.of_blocks_eq (hmu.2 kb) hk1
    obtain ⟨blkK3, hbK3, -, -, -, hrdK3⟩ := id hcK3
    refine ⟨fun _ => ⟨⟨blkK3, hbK3⟩, ?_⟩, fun _ => ⟨⟨blkK3, hbK3⟩, ?_⟩⟩
    · rw [hrdK3 prog.tags]
      dsimp only
      refine ⟨by obtain ⟨blk, hb, _⟩ := hcM3; exact ⟨blk, hb⟩, ?_⟩
      simp only [bp]
      vc_unfold
      obtain ⟨m4, hw4, hc4, hn4, hne4, hmeta4⟩ := hcM3.write (pb := kb)
        (po := Int64.ofInt (k0.toInt + (j : Int))) rfl rfl
      refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
      rw [hw4]
      dsimp only
      exact np_post hsh (hfr3.trans (Frame.of_write (by simp) hn4 hne4 hmeta4))
        (Cell.of_blocks_eq (hne4 oB hOM) hcO3) 0 (Nat.zero_le 1)
        (Cell.of_blocks_eq (hne4 kB hKM) hcK3) _ hc4 (Or.inr (Or.inr rfl))
    · rw [hrdK3 prog.tags]
      dsimp only
      have haddK := hk3.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := j) (d := 1)
        (el := (CTy.int IntKind.i8).const_) (sizeofTy_const_byte _ _ rfl) hjK
      rw [vcBinary_ptrAdd (p := bp kb k0 j) rfl (by simpa using haddK) ⟨_, _, rfl⟩]
      obtain ⟨m4, hw4, hc4, hn4, hne4, hmeta4⟩ := hcK3.write (pb := kb)
        (po := Int64.ofInt (k0.toInt + ((j + 1 : Nat) : Int))) rfl rfl
      have hw4' : writeVal m3 kB 0 i8p (bp kb k0 (j + 1)) = some m4 := hw4
      rw [hw4']
      dsimp only
      exact np_post hsh (hfr3.trans (Frame.of_write (by simp) hn4 hne4 hmeta4))
        (Cell.of_blocks_eq (hne4 oB hOK) hcO3) 1 (Nat.le_refl 1) hc4 _
        (Cell.of_blocks_eq (hne4 mB (Ne.symm hKM)) hcM3) (Or.inl rfl)
  · rw [show bp kb k0 jm = .ptr kb (Int64.ofInt (k0.toInt + jm)) from rfl, vcBranch_ptr]
    refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
    vc_unfold
    vc_unfold
    obtain ⟨blkK1, hbK1, -, -, -, hrdK1⟩ := id hcK1
    refine ⟨⟨blkK1, hbK1⟩, ?_⟩
    rw [hrdK1 prog.tags]
    dsimp only
    have haddK := hk1.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := j) (d := 1)
      (el := (CTy.int IntKind.i8).const_) (sizeofTy_const_byte _ _ rfl) hjK
    rw [vcBinary_ptrAdd (p := bp kb k0 j) rfl (by simpa using haddK) ⟨_, _, rfl⟩]
    obtain ⟨m2, hw2, hc2, hn2, hne2, hmeta2⟩ := hcK1.write (pb := kb)
      (po := Int64.ofInt (k0.toInt + ((j + 1 : Nat) : Int))) rfl rfl
    have hw2' : writeVal m1 kB 0 i8p (bp kb k0 (j + 1)) = some m2 := hw2
    rw [hw2']
    dsimp only
    have hfr2 : Frame m m2 [oB, kB, mB] :=
      hfr1.trans (Frame.of_write (by simp) hn2 hne2 hmeta2)
    have hk2 := Region.of_blocks_eq (hne2 kb (Ne.symm hKk)) hk1
    have htab2 : TableReady m2 bt := Region.of_blocks_eq (hne2 bt (Ne.symm hKt)) htab1
    have hcO2 := Cell.of_blocks_eq (hne2 oB hOK) hc1
    have hcM2 := Cell.of_blocks_eq (hne2 mB (Ne.symm hKM)) hcM1
    vc_unfold
    obtain ⟨blkK2, hbK2, -, -, -, hrdK2⟩ := id hc2
    refine ⟨⟨blkK2, hbK2⟩, ?_⟩
    rw [show Val.ptr kb (Int64.ofInt (k0.toInt + ((j + 1 : Nat) : Int))) = bp kb k0 (j + 1) from rfl]
      at hrdK2
    rw [hrdK2 prog.tags]
    dsimp only
    vc_unfold
    obtain ⟨blkM2, hbM2, -, -, -, hrdM2⟩ := id hcM2
    refine ⟨⟨blkM2, hbM2⟩, ?_⟩
    rw [hrdM2 prog.tags]
    dsimp only
    have hdiff := hk2.ptrDiff (cfg := strictPointerConfig) (tags := prog.tags) (i := j + 1) (j := jm)
      (el := (CTy.int IntKind.i8).const_) (sizeofTy_const_byte _ _ rfl) hjK (Nat.le_of_lt hjm)
    rw [vcBinary_ptrDiff rfl rfl hdiff ⟨_, _, rfl⟩]
    vc_unfold
    have hen := hP.enum_none_of_mem (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)
    have hno := hP.noFunctionShadow "GetMultibyteLength"
      (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)
    have hpr : prog.fnProtos "GetMultibyteLength" =
        some (lookupTU_fn_GetMultibyteLength.retTy,
          lookupTU_fn_GetMultibyteLength.params.map (·.ty), false) := by
      rw [hP.proto_of_mem (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)]; rfl
    simp only [hen, hpr, hsp, hno, Option.map_some]
    refine ⟨hsym, by rw [hrty], by rw [hpty], by rw [hva]; rfl, ?_⟩
    vc_unfold
    refine ⟨⟨blkM2, hbM2⟩, ?_⟩
    rw [hrdM2 prog.tags]
    dsimp only
    simp only [bp]
    vc_unfold
    obtain ⟨bv, hbv⟩ := hk2.readByte (tags := prog.tags) (el := (CTy.int IntKind.i8).const_) hjm
      rfl rfl rfl
    refine ⟨by obtain ⟨blk, hb, _⟩ := hk2; exact ⟨blk, hb⟩, ?_⟩
    rw [hbv]
    vc_unfold
    have hco : Sem.coerceCallArgs m2 sp.paramTys sp.variadic
        [(Val.int IntKind.i8 bv, CTy.int IntKind.i8)] = some [.int .i8 bv] := by
      rw [hpty, hva]
      simp [lookupTU_fn_GetMultibyteLength, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    rw [hco, hpre_eq, hpost_eq]
    refine ⟨⟨htab2, bv, rfl⟩, fun rv m3 os' hpost => ?_⟩
    obtain ⟨rfl, hmu, r, rfl⟩ := hpost
    vc_unfold
    simp only [hrty, lookupTU_fn_GetMultibyteLength]
    refine Eq.mpr (vcBinary_int (k1 := .i64) (k2 := .i32)) ⟨trivial, vcBranch_of_both ⟨_, _, rfl⟩ ?_ ?_⟩
    · have hcM3 := Cell.of_blocks_eq (hmu.2 mB) hcM2
      obtain ⟨m4, hw4, hc4, hn4, hne4, hmeta4⟩ := hcM3.write_null (el := (CTy.int IntKind.i8).const_)
        rfl rfl
      refine ⟨by obtain ⟨blk, hb, _⟩ := hcM3; exact ⟨blk, hb⟩, Or.inl rfl, ?_⟩
      rw [hw4]
      dsimp only
      have hfr4 : Frame m m4 [oB, kB, mB] := (hfr2.trans (Frame.of_memUnchanged _ hmu)).trans
        (Frame.of_write (by simp) hn4 hne4 hmeta4)
      exact np_post hsh hfr4
        (Cell.of_blocks_eq ((hne4 oB hOM).trans (hmu.2 oB)) hcO2) 1 (Nat.le_refl 1)
        (Cell.of_blocks_eq ((hne4 kB hKM).trans (hmu.2 kB)) hc2) _ hc4 (Or.inl rfl)
    · exact np_post hsh (hfr2.trans (Frame.of_memUnchanged _ hmu))
        (Cell.of_blocks_eq (hmu.2 oB) hcO2) 1 (Nat.le_refl 1)
        (Cell.of_blocks_eq (hmu.2 kB) hc2) _ (Cell.of_blocks_eq (hmu.2 mB) hcM2)
        (Or.inr (Or.inl rfl))

/-- The cells `NextPos(&offset, &key, &multibyte_start)` may write: the blocks its arguments point to. -/
def npCells : List Val → List BlockId
  | [.ptr oB _, .ptr kB _, .ptr mB _] => [oB, kB, mB]
  | _ => []

theorem NPShape.of_slot {bs : List BlockId} {m_clean m : Mem} {bt oB kB mB gb kb : BlockId}
    {g0 k0 : Int64} {L i KL j : Nat} {mbv : Val} (hslot : StackSlotExt bs m_clean m)
    (h : NPShape m_clean bt oB kB mB gb g0 L i kb k0 KL j mbv) :
    NPShape m bt oB kB mB gb g0 L i kb k0 KL j mbv := by
  obtain ⟨hg, hi, hk, hj, hcO, hcK, hcM, hrest⟩ := h
  exact ⟨Region.of_slot hslot hg, hi, Region.of_slot hslot hk, hj, Cell.of_slot hslot hcO,
    Cell.of_slot hslot hcK, Cell.of_slot hslot hcM, hrest⟩

theorem NPShape.isSome {m : Mem} {bt oB kB mB gb kb : BlockId} {g0 k0 : Int64} {L i KL j : Nat}
    {mbv : Val} (h : NPShape m bt oB kB mB gb g0 L i kb k0 KL j mbv) :
    ∀ c ∈ [oB, kB, mB], (m.blocks c).isSome = true := by
  obtain ⟨-, -, -, -, hcO, hcK, hcM, -⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl)
  · exact hcO.isSome
  · exact hcK.isSome
  · exact hcM.isSome

/-- The `CallSpec` of `NextPos`. -/
def npSpec {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig libcExt}
    (hspec : ∃ sp, specs "GetMultibyteLength" = some sp ∧
      SpecIs sp lookupTU_fn_GetMultibyteLength (gmlPre bt)
        (fun m _ rv m' => MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) :
    CallSpec prog strictPointerConfig libcExt :=
  mkSpec (specs := specs) lookupTU_fn_NextPos _ (nextPosPre bt) (nextPosPost bt) npCells
    (by rw [hP.fn_of_mem (by change "NextPos" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    (erase_annotateCStmt _ _)
    (fun p hp => by simp only [lookupTU_fn_NextPos, List.mem_cons, List.not_mem_nil,
      or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ hq => hq.1⟩)
    (fun _ _ _ _ _ hle hblks ⟨hrv, hq⟩ => ⟨hrv, fun oB kB mB heq => by
      obtain ⟨hfr, hres⟩ := hq oB kB mB heq
      refine ⟨⟨Nat.le_trans hfr.1 hle, fun b hb => (hblks b).trans (hfr.2.1 b hb),
        fun b hb blk h => ?_⟩, fun gb g0 L i kb k0 KL j mbv hsh => ?_⟩
      · obtain ⟨blk', h1, h2⟩ := hfr.2.2 b hb blk h
        exact ⟨blk', (hblks b).trans h1, h2⟩
      · obtain ⟨j', mbv', hj', hO, hK, hM, hmb⟩ := hres gb g0 L i kb k0 KL j mbv hsh
        exact ⟨j', mbv', hj', Cell.of_blocks_eq (hblks oB) hO, Cell.of_blocks_eq (hblks kB) hK,
          Cell.of_blocks_eq (hblks mB) hM, hmb⟩⟩)
    (fun _ _ _ _ hslot ⟨ht, oB, kB, mB, h1, gb, g0, L, i, kb, k0, KL, j, mbv, hsh⟩ =>
      ⟨Region.of_slot hslot ht, oB, kB, mB, h1, gb, g0, L, i, kb, k0, KL, j, mbv,
        hsh.of_slot hslot⟩)
    (fun _ _ _ _ args _ hslot ⟨_, oB, kB, mB, hargs, _, _, _, _, _, _, _, _, _, hsh0⟩ ⟨hrv, hq⟩ =>
      ⟨hrv, fun oB' kB' mB' heq => by
        obtain ⟨hfr, hres⟩ := hq oB' kB' mB' heq
        rw [hargs] at heq
        simp only [List.cons.injEq, Val.ptr.injEq] at heq
        obtain ⟨⟨rfl, -⟩, ⟨rfl, -⟩, ⟨rfl, -⟩, -⟩ := heq
        refine ⟨Frame.drop hslot hsh0.isSome hfr, fun gb g0 L i kb k0 KL j mbv hsh => ?_⟩
        obtain ⟨j', mbv', hj', hO, hK, hM, hmb⟩ := hres gb g0 L i kb k0 KL j mbv (hsh.of_slot hslot)
        have hs := hsh.isSome
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
        exact ⟨j', mbv', hj', Cell.of_blocks_eq (dropBlks_blocks_of_isSome hslot hs.1) hO,
          Cell.of_blocks_eq (dropBlks_blocks_of_isSome hslot hs.2.1) hK,
          Cell.of_blocks_eq (dropBlks_blocks_of_isSome hslot hs.2.2) hM, hmb⟩⟩)
    (fun _ _ _ _ ⟨_, oB, kB, mB, hargs, _⟩ hq => by
      subst hargs
      exact (hq.2 oB kB mB rfl).1)
    (fun _ _ ⟨_, oB, kB, mB, hargs, _, _, _, _, _, _, _, _, _, hsh⟩ => by
      subst hargs
      exact hsh.isSome)
    (np_vcFn hP hspec)

theorem npSpec_is {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig libcExt}
    (hspec : ∃ sp, specs "GetMultibyteLength" = some sp ∧
      SpecIs sp lookupTU_fn_GetMultibyteLength (gmlPre bt)
        (fun m _ rv m' => MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) :
    SpecIs (npSpec hP hspec) lookupTU_fn_NextPos (nextPosPre bt) (nextPosPost bt) :=
  mkSpec_is

end Libpsl.Proof
