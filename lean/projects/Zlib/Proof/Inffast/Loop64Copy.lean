import Zlib.Proof.Inffast.Prologue

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inffast

/-! ### 3c. `inflate_fast` 64-bit Fast Path (`ss[42]`) -/

noncomputable def inffastCallSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (load64Spec h userExt)
    (SpecEnv.insert (copyBackSpec h userExt) (inffastBaseSpecs h userExt))

theorem globalEnv_lookup_load64 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    prog.globalEnv.lookup "load64" = none := by
  rw [h.globalEnv_eq]; exact h.base.gEnv_lookup_none "load64" (by decide)

theorem enumConst_load64 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Sem.enumConst? prog.tags "load64" = none := by
  rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)

theorem globalEnv_lookup_copy_back {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    prog.globalEnv.lookup "copy_back" = none := by
  rw [h.globalEnv_eq]; exact h.base.gEnv_lookup_none "copy_back" (by decide)

theorem enumConst_copy_back {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Sem.enumConst? prog.tags "copy_back" = none := by
  rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)

theorem enumConst_LEN_ctx {tags : TypeEnv} (htags : tags = (progOfTUs Zlib.allFiles).tags) :
    Sem.enumConst? tags "LEN" = some 16200 := htags ▸ enumConst_LEN

theorem enumConst_TYPE_ctx {tags : TypeEnv} (htags : tags = (progOfTUs Zlib.allFiles).tags) :
    Sem.enumConst? tags "TYPE" = some 16191 := htags ▸ enumConst_TYPE

theorem enumConst_BAD_ctx {tags : TypeEnv} (htags : tags = (progOfTUs Zlib.allFiles).tags) :
    Sem.enumConst? tags "BAD" = some 16209 := htags ▸ enumConst_BAD

theorem InffastRegs.lookup_load64 (rv : InffastRegs) : rv.toEnv.lookup "load64" = none := rfl
theorem InffastRegs.lookup_copy_back (rv : InffastRegs) : rv.toEnv.lookup "copy_back" = none := rfl
theorem InffastRegs.lookup_memcpy (rv : InffastRegs) : rv.toEnv.lookup "memcpy" = none := rfl

theorem inffastCallSpecs_load64 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    inffastCallSpecs h userExt "load64" = some (load64Spec h userExt) := by
  have hsym : (load64Spec h userExt).sym = "load64" := rfl
  simp [inffastCallSpecs, SpecEnv.insert_apply, hsym]

theorem inffastCallSpecs_copy_back {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    inffastCallSpecs h userExt "copy_back" = some (copyBackSpec h userExt) := by
  have hsym_l : (load64Spec h userExt).sym = "load64" := rfl
  have hsym_c : (copyBackSpec h userExt).sym = "copy_back" := rfl
  simp [inffastCallSpecs, SpecEnv.insert_apply, hsym_l, hsym_c]

theorem inffastCallSpecs_memcpy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    inffastCallSpecs h userExt "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)) := by
  have hsym_l : (load64Spec h userExt).sym = "load64" := rfl
  have hsym_c : (copyBackSpec h userExt).sym = "copy_back" := rfl
  simp [inffastCallSpecs, inffastBaseSpecs, SpecEnv.insert_apply,
    hsym_l, hsym_c, memcpySpec, CallSpec.of_ext]

theorem roByteBuf_of_cursorBuf_memMut {m m' : Mem} {b : BlockId} {lo hi beg cur cap : Nat}
    (hro : ROByteBuf m b lo hi)
    (hcb' : CursorBuf m' b beg cur cap)
    (hmut : MemMutRange m m' b beg cur) :
    ROByteBuf m' b lo hi := by
  rcases hro with ⟨blk, hb, hlo_hi, hsz, hbytes⟩
  rcases hcb' with ⟨blk', hb', _, hbc, hcc, hcs, hcb_bytes⟩
  obtain ⟨blk'', hb'', hmeta, hmut_bytes⟩ := hmut.2.2 blk hb
  rw [hb'] at hb''; cases hb''
  refine ⟨blk', hb', hlo_hi, hmeta.1 ▸ hsz, fun i hi1 hi2 => ?_⟩
  by_cases hin_mut : beg ≤ i ∧ i < cur
  · exact hcb_bytes i hin_mut.1 hin_mut.2
  · rw [hmut_bytes i (by omega)]
    exact hbytes i hi1 hi2

theorem codeTableValid_of_memMut_ne {tags : TypeEnv} {m m' : Mem}
    {p : Val} {root count : Nat} {isDist : Bool} {b mutB : BlockId} {off : Int64} {lo hi : Nat}
    (h : CodeTableValid tags m p root count isDist)
    (hp : p = .ptr b off) (hne : b ≠ mutB)
    (hmut : MemMutRange m m' mutB lo hi) :
    CodeTableValid tags m' p root count isDist := by
  subst hp
  exact CodeTableValid.congr_block rfl (hmut.2.1 b hne) h

def ptrOffNat (v : Val) : Nat :=
  match v with
  | .ptr _ off => off.toInt.toNat
  | _ => 0

def u32ValNat (v : Val) : Nat :=
  match v with
  | .int .u32 bv => bv.toNat
  | _ => 0

def inffastLoop64Meas (s : SymState) : Nat :=
  let last8Pos := match s.regs.lookup "last8" with | some (v, _) => ptrOffNat v | none => 0
  let inPos := match s.regs.lookup "in" with | some (v, _) => ptrOffNat v | none => 0
  let bits := match s.regs.lookup "bits" with | some (v, _) => u32ValNat v | none => 0
  8 * (last8Pos + 16 - inPos) + bits

def inffastBlock42Stmt : CStmt :=
  match inffastBodyStmts.drop 42 with | s :: _ => s | _ => .nop

def inffastLoopFBStmt : CStmt :=
  match inffastBodyStmts.drop 43 with | s :: _ => s | _ => .nop

def inffastLeaveLabelStmt : CStmt :=
  match inffastBodyStmts.drop 44 with | s :: _ => s | _ => .nop

theorem inffastBodyStmts_drop42_eq :
    inffastBodyStmts.drop 42 =
      [inffastBlock42Stmt, inffastLoopFBStmt, inffastLeaveLabelStmt] ++ inffastLeaveStmts := rfl

theorem coerceCallArgs_load64 {m : Mem} {b : BlockId} {off : Int64} {t : CTy} :
    Sem.coerceCallArgs m [.ptr (.const_ (.int .u8))] false [(Val.ptr b off, t)] =
      some [.ptr b off] := by
  unfold Sem.coerceCallArgs
  change (do let _ ← guard (([(Val.ptr b off, t)]).length == 1)
             let a0 ← Sem.castVal m (.ptr (.const_ (.int .u8))) (.ptr b off)
             pure [a0]) = _
  have hc0 : Sem.castVal m (.ptr (.const_ (.int .u8))) (.ptr b off) = some (.ptr b off) :=
    castVal_ptr_ptr m (.const_ (.int .u8)) b off
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, guard_true,
    hc0, bind, Option.bind, pure, Pure.pure]

theorem coerceCallArgs_copy_back {m : Mem} {b : BlockId} {off : Int64}
    {t1 t2 t3 : CTy} {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} :
    Sem.coerceCallArgs m [.ptr (.int .u8), .int .u32, .int .u32] false
        [(Val.ptr b off, t1), (.int k1 bv1, t2), (.int k2 bv2, t3)] =
      some [.ptr b off,
        .int .u32 (BitVec.ofInt IntKind.u32.bits (if k1.signed then bv1.toInt else (bv1.toNat : Int))),
        .int .u32 (BitVec.ofInt IntKind.u32.bits (if k2.signed then bv2.toInt else (bv2.toNat : Int)))] := by
  unfold Sem.coerceCallArgs
  change (do let _ ← guard (([(Val.ptr b off, t1), (.int k1 bv1, t2), (.int k2 bv2, t3)]).length == 3)
             let a0 ← Sem.castVal m (.ptr (.int .u8)) (.ptr b off)
             let a1 ← Sem.castVal m (.int .u32) (.int k1 bv1)
             let a2 ← Sem.castVal m (.int .u32) (.int k2 bv2)
             pure [a0, a1, a2]) = _
  have hc0 : Sem.castVal m (.ptr (.int .u8)) (.ptr b off) = some (.ptr b off) :=
    castVal_ptr_ptr m (.int .u8) b off
  have hc1 := castVal_int m .u32 k1 bv1
  have hc2 := castVal_int m .u32 k2 bv2
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, guard_true,
    hc0, hc1, hc2, Sem.ofIntCast, bind, Option.bind, pure, Pure.pure]

theorem roByteBuf_shrink {m : Mem} {b : BlockId} {lo hi lo' hi' : Nat}
    (h : ROByteBuf m b lo hi) (hlo : lo ≤ lo') (hle : lo' ≤ hi') (hhi : hi' ≤ hi) :
    ROByteBuf m b lo' hi' := by
  rcases h with ⟨blk, hb, _, hsz, hbytes⟩
  exact ⟨blk, hb, hle, Nat.le_trans hhi hsz, fun i hi1 hi2 => hbytes i (by omega) (by omega)⟩

theorem vcStmtListGen_expr_any {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState}
    {e : CExpr} {tl : List AnnStmt} :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (AnnStmt.expr e :: tl) =
      vcExprDiscard prog cfg contracts baseEnv s [] [] e (fun s1 _ _ =>
        vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 tl) := by
  cases tl <;> simp [vcStmtListGen, vcStmtGen]

theorem inffast_refill64_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ib : BlockId} {inLo inPos bits hold8 inCap : Nat}
    {stmtRest : List AnnStmt}
    (hin_buf : ROByteBuf m ib inLo inCap)
    (hin_lo : inLo ≤ inPos)
    (hin_fit : inPos + 8 ≤ inCap)
    (hbits_lt : bits < 64)
    (hrv_in : rv.inPtr = .ptr ib (Int64.ofNat inPos))
    (hrv_hold8 : rv.hold8 = .int .u64 (BitVec.ofNat IntKind.u64.bits hold8))
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hk : ∀ (hold8' : Nat) (m1 : Mem),
      let adv := (63 - bits) / 8
      let inPos' := inPos + adv
      let bits' := 56 + bits % 8
      MemUnchanged m m1 →
      hold8' < 2 ^ 64 →
      vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
        { regs := { { { rv with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') }
            with inPtr := .ptr ib (Int64.ofNat inPos') }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }.toEnv,
          stack := [], mem := m1, os := os } stmtRest) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmtList
        [ CStmt.expr (CExpr.assign .orEq (CExpr.var "hold8")
            (CExpr.binary .shl ((CExpr.var "load64").call [CExpr.var "in"]) (CExpr.var "bits"))),
          CStmt.expr (CExpr.assign .addEq (CExpr.var "in")
            (CExpr.binary .shr (CExpr.binary .sub (CExpr.lit 63) (CExpr.var "bits")).paren (CExpr.lit 3))),
          CStmt.expr (CExpr.assign .orEq (CExpr.var "bits") (CExpr.lit 56)) ] ++ stmtRest) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hinPos_64 : (Int64.ofNat inPos).toInt = inPos := by
    rcases hin_buf with ⟨blk, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this
    exact int64_ofNat_toInt (by omega)
  have hbits_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hu32_bits]; omega)]
  have hbits_int : (BitVec.ofNat IntKind.u32.bits bits).toInt = (bits : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [hu32_bits, hbits_nat]; omega
  dsimp only [AnnStmt.ofCStmtList, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, List.cons_append, List.nil_append]
  -- `[0]` `hold8 |= load64(in) << bits;`
  rw [vcStmtListGen_expr_cons]; vc_unfold
  rw [InffastRegs.lookup_hold8]
  vc_unfold
  rw [InffastRegs.lookup_load64]
  vc_unfold
  rw [globalEnv_lookup_load64 h, enumConst_load64 h, h.prog_fnProtos_load64,
    inffastCallSpecs_load64 h userExt]
  vc_unfold
  rw [InffastRegs.lookup_in, hrv_in]
  vc_unfold
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [load64Spec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame, inffastTU_fn_load64, List.map]
  rw [coerceCallArgs_load64]
  dsimp only
  refine ⟨⟨ib, Int64.ofNat inPos, rfl, by omega,
    roByteBuf_shrink hin_buf (by rw [hinPos_64]; exact hin_lo) (by omega) (by rw [hinPos_64]; exact hin_fit)⟩, ?_⟩
  intro rv_l m1 os1 ⟨⟨bv_l, hrv_l⟩, hm1_unch, rfl⟩
  subst hrv_l
  -- `m1` unchanged -> `m1.blocks = m.blocks`
  have hblocks_eq : ∀ b, m1.blocks b = m.blocks b := hm1_unch.2
  have hin_buf1 : ROByteBuf m1 ib inLo inCap := hin_buf.blocks_eq (hblocks_eq ib)
  vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]
  vc_unfold
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  vc_unfold
  rw [InffastRegs.lookup_hold8, hrv_hold8]
  vc_unfold
  simp only [hbits_nat, Int.toNat_natCast]
  have hhold8'_bv : ∃ hold8' : Nat, hold8' < 2 ^ 64 ∧
      (BitVec.ofNat IntKind.u64.bits hold8 ||| (bv_l <<< bits)) =
        BitVec.ofNat IntKind.u64.bits hold8' := by
    let v := BitVec.ofNat IntKind.u64.bits hold8 ||| (bv_l <<< bits)
    refine ⟨v.toNat, v.isLt, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt v.isLt).symm
  rcases hhold8'_bv with ⟨hold8', hhold8'_lt, hhold8'_bv⟩
  rw [hhold8'_bv]
  vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro bv' rfl
  rw [InffastRegs.set_hold8]
  -- `[1]` `in += (63 - bits) >> 3;`
  rw [InffastRegs.lookup_in, hrv_in]; vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  have h63sub : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 63).toInt -
      BitVec.ofNat IntKind.u32.bits bits = BitVec.ofNat IntKind.u32.bits (63 - bits) := by
    apply BitVec.eq_of_toNat_eq
    have h63 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 63).toInt).toNat = 63 := rfl
    rw [BitVec.toNat_sub, h63, hbits_nat, BitVec.toNat_ofNat, hu32_bits,
      show 2 ^ 32 - bits + 63 = 2 ^ 32 + (63 - bits) by omega, Nat.add_mod_left]
  rw [h63sub]
  vc_unfold
  have h3 : (BitVec.ofInt IntKind.i32.bits 3).toInt = 3 := rfl
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hadv_bv : (BitVec.ofNat IntKind.u32.bits (63 - bits) >>> (BitVec.ofInt IntKind.i32.bits 3).toInt.toNat) =
      BitVec.ofNat IntKind.u32.bits ((63 - bits) / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, h3, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hadv_bv]
  vc_unfold
  rcases hin_buf1 with ⟨blk_i1, hbi1, _, hbi1_sz, _⟩
  rw [InffastRegs.lookup_in]
  dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?]
  rw [vcBinary_ptr_add_u32 (k := (63 - bits) / 8) rfl rfl rfl hbi1 (by omega)
    (by rw [hinPos_64]; omega) (by omega)]
  simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
  refine ⟨Or.inr ⟨ib, _, rfl⟩, ?_⟩
  dsimp only [vcBindVal]
  intro off' hoff'; subst hoff'
  rw [InffastRegs.set_in]
  have hoff'_eq : Int64.ofInt ((Int64.ofNat inPos).toInt + ((63 - bits) / 8 : Nat)) =
      Int64.ofNat (inPos + (63 - bits) / 8) := by
    have := blk_i1.sizeLt; rw [ptrDiffLimit_val] at this
    apply int64_eq_of_toInt_eq
    rw [hinPos_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
    omega
  rw [hoff'_eq]
  -- `[2]` `bits |= 56;`
  rw [vcStmtListGen_expr_any]; vc_unfold
  rw [InffastRegs.lookup_bits]; dsimp only [vcVarCont_some]; vc_unfold
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]; vc_unfold
  have h56_bv : (BitVec.ofNat IntKind.u32.bits bits |||
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 56).toInt) =
      BitVec.ofNat IntKind.u32.bits (56 + bits % 8) := by
    apply BitVec.eq_of_toNat_eq
    have h56 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 56).toInt).toNat = 56 := rfl
    rw [BitVec.toNat_or, h56, hbits_nat, BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    have hlor_64 : ∀ b : Fin 64, (b.val ||| 56) = 56 + b.val % 8 := by decide
    exact hlor_64 ⟨bits, hbits_lt⟩
  rw [h56_bv]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro bv' rfl
  rw [InffastRegs.set_bits]; exact hk hold8' m1 hm1_unch hhold8'_lt

theorem evalPtrAdd_codeTable {tags : TypeEnv} {m : Mem} {cBid : BlockId} {cOff : Int64}
    {root count idx : Nat} {isDist : Bool} {el : CTy}
    (htable : CodeTableValid tags m (.ptr cBid cOff) root count isDist)
    (hi : idx ≤ count) (hel : el.unqual = codeCTy.unqual) :
    Sem.evalPtrAdd zlibPointerConfig tags m (.ptr cBid cOff) el idx =
      some (.ptr cBid (Int64.ofInt (cOff.toInt + (idx * 4 : Nat)))) := by
  rcases htable with ⟨_, _, _, _, b, off, blk, hptr, hb, hin, _, _⟩
  cases hptr
  have h0_off : 0 ≤ cOff.toInt := (inBounds_iff.mp hin).1
  have hbound : cOff.toInt + 4 * (count : Int) ≤ blk.size := by
    have := (inBounds_iff.mp hin).2; omega
  have hsz_el : sizeofTy tags el = 4 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_unqual, sizeofTy_codeCTy]
  by_cases hkz : (idx : Int) == 0 && zlibPointerConfig.allowAddZeroAny
  · have hidx0 : idx = 0 := by simp at hkz; exact hkz.1
    subst hidx0
    have ha : zlibPointerConfig.allowAddZeroAny = true := by simpa using hkz
    simp [Sem.evalPtrAdd, ha, Int64.ofInt_toInt]
  · have hkz_f : ((idx : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hsz_el, bind, Option.bind, guard, Pure.pure]
    have hm4 : max (1 : Int) (↑(4 : Nat)) = 4 := rfl
    have hg1 : decide (0 ≤ cOff.toInt + (idx : Int) * (4 : Int)) = true := decide_eq_true (by omega)
    have hg2 : decide (cOff.toInt + (idx : Int) * (4 : Int) ≤ (blk.size : Int)) = true := decide_eq_true (by omega)
    rw [hm4, hg1, hg2]
    simp only [Bool.and_self, ↓reduceIte]
    have hlt63 := blk.sizeLt; rw [ptrDiffLimit_val] at hlt63
    refine congrArg (some ∘ Val.ptr cBid) (int64_eq_of_toInt_eq ?_)
    rw [int64_ofInt_toInt (by omega) (by omega), int64_ofInt_toInt (by omega) (by omega)]
    omega

theorem inffast_write_lit_vc {prog : Prog} {contracts : ContractEnv} {retTy : CTy} {k : ContPost}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob lcBid : BlockId} {hereOff : Int64} {begPos outPos outCap opv bitsv valv : Nat}
    {stmtRest : List AnnStmt}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hout_lt : outPos < outCap)
    (hout_fit : outPos + 1 ≤ outCap)
    (_hval_lt : valv < 65536)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_here : rv.here = .ptr lcBid hereOff)
    (hst_here : StructAt prog.tags m lcBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat 8 opv))).set
        "bits" (.int .u8 (BitVec.ofNat 8 bitsv))).set
        "val" (.int .u16 (BitVec.ofNat 16 valv))))
    (hk : ∀ m',
      CursorBuf m' ob begPos (outPos + 1) outCap →
      MemMutRange m m' ob outPos (outPos + 1) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := { rv with outPtr := .ptr ob (Int64.ofNat (outPos + 1)) }.toEnv,
          stack := [], mem := m', os := os } stmtRest) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.expr (CExpr.assign .eq
        (CExpr.deref (CExpr.incDec .postInc (CExpr.var "out")))
        (CExpr.cast (.int .u8) (CExpr.paren (CExpr.arrow (CExpr.var "here") "val")))) :: stmtRest) := by
  have houtPos_64 : (Int64.ofNat outPos).toInt = outPos := by
    rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; exact int64_ofNat_toInt (by omega)
  have hout1_64 : Int64.ofInt ((Int64.ofNat outPos).toInt + 1) = Int64.ofNat (outPos + 1) := by
    rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this
    apply int64_eq_of_toInt_eq
    rw [houtPos_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
    omega
  rw [vcStmtListGen_expr_any]; vc_unfold_to_loop
  rw [InffastRegs.lookup_out, hrv_out]; vc_unfold_to_loop
  have hout_add1 := hcb.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
    (el := .int .u8) houtPos_64 hout_fit rfl
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, CTy.isPtr, CTy.unqual,
    Bool.true_or, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 1).toInt = (1 : Int) from rfl]
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, hout_add1]
  dsimp only [Option.map_some, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨ob, _, rfl⟩, ?_⟩
  intro off' hoff'; subst hoff'
  rw [show (↑(1 : Nat) : Int) = (1 : Int) from rfl, hout1_64, InffastRegs.set_out]
  vc_unfold_to_loop
  have hst_here' := htags ▸ hst_here
  have hcode_ok : StructLayoutOK prog.tags codeCTySchema := htags ▸ codeCTyLayoutOK
  rw [hrv_here]
  vc_arrow_read
  vc_unfold
  let u8v : BitVec IntKind.u8.bits := BitVec.ofInt IntKind.u8.bits (BitVec.ofNat 16 valv).toNat
  obtain ⟨m', hwr', hcb', hmut'⟩ := hcb.writeByte_advance (el := .int .u8) houtPos_64 hout_lt rfl rfl u8v
  rcases hcb with ⟨blk0, hb0, _, _, _, _, _⟩
  refine ⟨⟨blk0, hb0⟩, ⟨_, rfl⟩, ?_⟩
  change match Sem.writeVal m ob (Int64.ofNat outPos) (.int .u8) (.int .u8 u8v) with
    | some m' => _ | none => False
  rw [hwr']
  dsimp only
  rw [← hrv_here]
  exact hk m' hcb' hmut'

structure Loop64Base (prog : Prog) (s0 : SymState) where
  sb : BlockId
  stBid : BlockId
  ob : BlockId
  ib : BlockId
  soff : Int64
  inOff0 : Int64
  outOff0 : Int64
  begPos : Nat
  inCap : Nat
  outCap : Nat
  bits0 : Nat
  start : BitVec 32
  wsize : Nat
  whave : Nat
  wnext : Nat
  winVal : Val
  winBid? : Option (BlockId × Int64)
  lcodeVal : Val
  dcodeVal : Val
  lcBid : BlockId
  dcBid : BlockId
  lcOff : Int64
  dcOff : Int64
  lenbits : Nat
  distbits : Nat
  lcnt : Nat
  dcnt : Nat
  lmask : BitVec 32
  distmask : BitVec 32
  rv0 : InffastRegs
  strmVals0 : FieldVals
  stateVals0 : FieldVals
  htags : prog.tags = (progOfTUs Zlib.allFiles).tags
  hs0_regs : s0.regs = rv0.toEnv
  hs0_stack : s0.stack = []
  hin_16 : 16 ≤ inCap - inOff0.toInt.toNat
  hout_275 : 275 ≤ outCap - outOff0.toInt.toNat
  hinOff0_nonneg : 0 ≤ inOff0.toInt
  houtOff0_nonneg : 0 ≤ outOff0.toInt
  hbeg_le : begPos ≤ outOff0.toInt.toNat
  houtCap_diff : outCap - begPos = start.toNat
  hstart_u32 : start.toNat < 2 ^ 32
  hinCap_lt63 : inCap < 2 ^ 63
  houtCap_lt63 : outCap < 2 ^ 63
  hbits0 : bits0 < 8
  hob_st : ob ≠ stBid
  hob_sb : ob ≠ sb
  hsb_st : sb ≠ stBid
  hib_st : ib ≠ stBid
  hib_sb : ib ≠ sb
  hib_ob : ib ≠ ob ∨ inCap ≤ outOff0.toInt.toNat ∨ outCap ≤ inOff0.toInt.toNat
  hwsize_u32 : wsize < 2 ^ 32
  hwsize_le : wsize ≤ 32768
  hwhave_u32 : whave < 2 ^ 32
  hwnext_u32 : wnext < 2 ^ 32
  hlcodeVal : lcodeVal = .ptr lcBid lcOff
  hdcodeVal : dcodeVal = .ptr dcBid dcOff
  hlc_ne_ob : lcBid ≠ ob
  hdc_ne_ob : dcBid ≠ ob
  hlbits : 1 ≤ lenbits ∧ lenbits ≤ 15 ∧ 2 ^ lenbits ≤ lcnt
  hdbits : 1 ≤ distbits ∧ distbits ≤ 15 ∧ 2 ^ distbits ≤ dcnt
  hlmask : lmask = BitVec.ofNat 32 (2 ^ lenbits - 1)
  hdmask : distmask = BitVec.ofNat 32 (2 ^ distbits - 1)
  hlc0 : CodeTableValid prog.tags s0.mem lcodeVal lenbits lcnt false
  hdc0 : CodeTableValid prog.tags s0.mem dcodeVal distbits dcnt true
  hstrm0 : StructAt prog.tags s0.mem sb soff zStreamSchema true strmVals0
  hstrm0_state : strmVals0 "state" = some (.ptr stBid 0)
  hstate0 : StructAt prog.tags s0.mem stBid 0 inflateStateSchema true stateVals0
  hstate0_mode : stateVals0 "mode" = some (.int .u32 (BitVec.ofNat 32 16200))
  hstate0_sane : stateVals0 "sane" = some (.int .i32 1)
  hin0_buf : ROByteBuf s0.mem ib inOff0.toInt.toNat inCap
  hout0_buf : CursorBuf s0.mem ob begPos outOff0.toInt.toNat outCap
  hwin0 :
    (winVal = .null ∧ wsize = 0 ∧ whave = 0 ∧ wnext = 0) ∨
      ∃ wb wblk, winVal = .ptr wb 0 ∧ winBid? = some (wb, 0) ∧
        wb ≠ stBid ∧ wb ≠ ob ∧ wb ≠ ib ∧ wb ≠ sb ∧
        s0.mem.blocks wb = some wblk ∧ wsize ≤ wblk.size ∧
        whave ≤ wsize ∧ wnext ≤ whave ∧ (whave = 0 ∨ ROByteBuf s0.mem wb 0 whave) ∧
        (whave < wsize → wnext = whave)
  hrv0_strm : rv0.strm = .ptr sb soff
  hrv0_start : rv0.start = .int .u32 start
  hrv0_state : rv0.state = .ptr stBid 0
  hrv0_in : rv0.inPtr = .ptr ib inOff0
  hrv0_last : rv0.lastPtr = .ptr ib (Int64.ofNat (inCap - 5))
  hrv0_out : rv0.outPtr = .ptr ob outOff0
  hrv0_beg : rv0.begPtr = .ptr ob (Int64.ofNat begPos)
  hrv0_end : rv0.endPtr = .ptr ob (Int64.ofNat (outCap - 257))
  hrv0_wsize : rv0.wsize = .int .u32 (BitVec.ofNat IntKind.u32.bits wsize)
  hrv0_whave : rv0.whave = .int .u32 (BitVec.ofNat IntKind.u32.bits whave)
  hrv0_wnext : rv0.wnext = .int .u32 (BitVec.ofNat IntKind.u32.bits wnext)
  hrv0_window : rv0.window = winVal
  hrv0_back : rv0.back = .int .i32 0
  hrv0_bits : rv0.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits0)
  hrv0_lcode : rv0.lcode = lcodeVal
  hrv0_dcode : rv0.dcode = dcodeVal
  hrv0_lmask : rv0.lmask = .int .u32 lmask
  hrv0_dmask : rv0.dmask = .int .u32 distmask
  hrv0_last8 : rv0.last8 = .ptr ib (Int64.ofNat (inCap - 16))
  hrv0_end8 : rv0.end8 = .ptr ob (Int64.ofNat (outCap - 275))

def Loop64RegsAgree {prog : Prog} {s0 : SymState} (b : Loop64Base prog s0) (rv : InffastRegs)
    (inPos outPos bits hold8 : Nat) : Prop :=
  rv.strm = .ptr b.sb b.soff ∧
  rv.start = .int .u32 b.start ∧
  rv.state = .ptr b.stBid 0 ∧
  rv.inPtr = .ptr b.ib (Int64.ofNat inPos) ∧
  rv.lastPtr = .ptr b.ib (Int64.ofNat (b.inCap - 5)) ∧
  rv.outPtr = .ptr b.ob (Int64.ofNat outPos) ∧
  rv.begPtr = .ptr b.ob (Int64.ofNat b.begPos) ∧
  rv.endPtr = .ptr b.ob (Int64.ofNat (b.outCap - 257)) ∧
  rv.wsize = .int .u32 (BitVec.ofNat IntKind.u32.bits b.wsize) ∧
  rv.whave = .int .u32 (BitVec.ofNat IntKind.u32.bits b.whave) ∧
  rv.wnext = .int .u32 (BitVec.ofNat IntKind.u32.bits b.wnext) ∧
  rv.window = b.winVal ∧
  rv.back = .int .i32 0 ∧
  rv.hold = b.rv0.hold ∧
  rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits) ∧
  rv.lcode = b.lcodeVal ∧
  rv.dcode = b.dcodeVal ∧
  rv.lmask = .int .u32 b.lmask ∧
  rv.dmask = .int .u32 b.distmask ∧
  rv.hold8 = .int .u64 (BitVec.ofNat IntKind.u64.bits hold8) ∧
  rv.last8 = .ptr b.ib (Int64.ofNat (b.inCap - 16)) ∧
  rv.end8 = .ptr b.ob (Int64.ofNat (b.outCap - 275))

def Loop64Inv (prog : Prog) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (b : Loop64Base prog s0) (rv : InffastRegs) (inPos outPos bits hold8 : Nat),
    s.regs = rv.toEnv ∧ s.stack = [] ∧ s.os = s0.os ∧
    n = 8 * (b.inCap - inPos) + bits ∧
    b.inOff0.toInt.toNat ≤ inPos ∧ inPos ≤ b.inCap - 16 ∧
    b.outOff0.toInt.toNat ≤ outPos ∧ outPos ≤ b.outCap - 275 ∧
    bits < 64 ∧ hold8 < 2 ^ 64 ∧
    8 * (inPos : Int) - (bits : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) ∧
    MemMutRange s0.mem s.mem b.ob b.outOff0.toInt.toNat b.outCap ∧
    CursorBuf s.mem b.ob b.begPos outPos b.outCap ∧
    Loop64RegsAgree b rv inPos outPos bits hold8 ∧
    (outPos = b.outOff0.toInt.toNat → s.mem.blocks b.ob = s0.mem.blocks b.ob)

def Dolen8Inv (prog : Prog) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (b : Loop64Base prog s0) (rv : InffastRegs) (inPos outPos bits hold8 idx : Nat) (hereOff : Int64),
    s.regs = rv.toEnv ∧ s.stack = [] ∧ s.os = s0.os ∧
    n = 8 * (b.inCap - inPos) + bits ∧
    b.inOff0.toInt.toNat ≤ inPos ∧ inPos ≤ b.inCap - 5 ∧
    b.outOff0.toInt.toNat ≤ outPos ∧ outPos ≤ b.outCap - 273 ∧
    (if idx < 2 ^ b.lenbits then 56 else 56 - b.lenbits) ≤ bits ∧ bits < 64 ∧
    hold8 < 2 ^ 64 ∧
    idx < b.lcnt ∧
    hereOff.toInt = b.lcOff.toInt + (idx * 4 : Nat) ∧
    rv.here = .ptr b.lcBid hereOff ∧
    8 * (inPos : Int) - (bits : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) ∧
    MemMutRange s0.mem s.mem b.ob b.outOff0.toInt.toNat b.outCap ∧
    CursorBuf s.mem b.ob b.begPos outPos b.outCap ∧
    Loop64RegsAgree b rv inPos outPos bits hold8 ∧
    (outPos = b.outOff0.toInt.toNat → s.mem.blocks b.ob = s0.mem.blocks b.ob)

def Dodist8Inv (prog : Prog) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (b : Loop64Base prog s0) (rv : InffastRegs) (inPos outPos bits hold8 len idx : Nat) (hereOff : Int64),
    s.regs = rv.toEnv ∧ s.stack = [] ∧ s.os = s0.os ∧
    n = 8 * (b.inCap - inPos) + bits ∧
    b.inOff0.toInt.toNat ≤ inPos ∧ inPos ≤ b.inCap - 5 ∧
    b.outOff0.toInt.toNat ≤ outPos ∧ outPos ≤ b.outCap - 273 ∧
    3 ≤ len ∧ len ≤ 258 ∧
    (if idx < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits ∧ bits < 64 ∧
    hold8 < 2 ^ 64 ∧
    idx < b.dcnt ∧
    hereOff.toInt = b.dcOff.toInt + (idx * 4 : Nat) ∧
    rv.here = .ptr b.dcBid hereOff ∧
    rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len) ∧
    8 * (inPos : Int) - (bits : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 ∧
    MemMutRange s0.mem s.mem b.ob b.outOff0.toInt.toNat b.outCap ∧
    CursorBuf s.mem b.ob b.begPos outPos b.outCap ∧
    Loop64RegsAgree b rv inPos outPos bits hold8 ∧
    (outPos = b.outOff0.toInt.toNat → s.mem.blocks b.ob = s0.mem.blocks b.ob)

def Loop64Done (prog : Prog) (s0 s : SymState) : Prop :=
  ∃ (b : Loop64Base prog s0) (rv : InffastRegs) (inPos outPos bits hold8 mode : Nat)
    (strmVals stateVals : FieldVals),
    s.regs = rv.toEnv ∧ s.stack = [] ∧ s.os = s0.os ∧
    b.inOff0.toInt.toNat + bits / 8 ≤ inPos ∧ inPos - bits / 8 ≤ b.inCap - 6 ∧ inPos ≤ b.inCap ∧
    b.outOff0.toInt.toNat ≤ outPos ∧ outPos ≤ b.outCap ∧
    bits < 64 ∧ hold8 < 2 ^ 64 ∧
    8 * (inPos : Int) - (bits : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 ∧
    (mode = 16200 ∨ mode = 16191 ∨ mode = 16209) ∧
    ((mode = 16209 →
      ∃ msg bmsg, strmVals "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
        bmsg ≠ b.ob ∧ bmsg ≠ b.sb ∧ bmsg ≠ b.stBid ∧ CString s.mem msg ∧
        ∃ blk, s.mem.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ s0.mem.nextBlock ≤ bmsg) ∧
      (mode ≠ 16209 → s.mem.blocks b.sb = s0.mem.blocks b.sb)) ∧
    LocalEffect s0.mem s.mem s0.os s.os
      (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) ∧
    StructAt prog.tags s.mem b.sb b.soff zStreamSchema true strmVals ∧
    strmVals "state" = some (.ptr b.stBid 0) ∧
    StructAt prog.tags s.mem b.stBid 0 inflateStateSchema true stateVals ∧
    stateVals "mode" = some (.int .u32 (BitVec.ofNat 32 mode)) ∧
    stateVals "sane" = some (.int .i32 1) ∧
    CursorBuf s.mem b.ob b.begPos outPos b.outCap ∧
    Loop64RegsAgree b rv inPos outPos bits hold8 ∧
    (mode = 16200 → MemMutRange s0.mem s.mem b.ob b.outOff0.toInt.toNat b.outCap) ∧
    (outPos = b.outOff0.toInt.toNat → s.mem.blocks b.ob = s0.mem.blocks b.ob)

theorem InffastRegs.lookup_BAD (rv : InffastRegs) : rv.toEnv.lookup "BAD" = none := rfl
theorem InffastRegs.lookup_TYPE (rv : InffastRegs) : rv.toEnv.lookup "TYPE" = none := rfl

theorem globalEnv_lookup_BAD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    prog.globalEnv.lookup "BAD" = none := by
  rw [h.globalEnv_eq]; exact h.base.gEnv_lookup_none "BAD" (by decide)

theorem globalEnv_lookup_TYPE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    prog.globalEnv.lookup "TYPE" = none := by
  rw [h.globalEnv_eq]; exact h.base.gEnv_lookup_none "TYPE" (by decide)

theorem inffast_msg_bad_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g)
    {contracts : ContractEnv} {retTy : CTy} {k : ContPost}
    {m0 m : Mem} {os : OSState} {rv : InffastRegs}
    {sb stBid ob : BlockId} {soff outOff0 : Int64} {begPos outPos outCap : Nat}
    {strmVals stateVals : FieldVals} {str : String} {stmtRest : List AnnStmt}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnz_str : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0)
    (hm_next : m0.nextBlock ≤ m.nextBlock)
    (hsb_lt : sb < m0.nextBlock) (hob_lt : ob < m0.nextBlock) (hst_lt : stBid < m0.nextBlock)
    (hsb_st : sb ≠ stBid) (hsb_ob : sb ≠ ob) (hst_ob : stBid ≠ ob)
    (hob0_some : (m0.blocks ob).isSome = true)
    (hmut_ob : MemMutRange m0 m ob outOff0.toInt.toNat outCap)
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hstrm0 : StructAt prog.tags m0 sb soff zStreamSchema true strmVals)
    (hstrm_state : strmVals "state" = some (.ptr stBid 0))
    (hstate0 : StructAt prog.tags m0 stBid 0 inflateStateSchema true stateVals)
    (hstate_sane : stateVals "sane" = some (.int .i32 1))
    (hrv_strm : rv.strm = .ptr sb soff)
    (hrv_state : rv.state = .ptr stBid 0)
    (hk : ∀ m' strmVals' stateVals',
      m0.nextBlock ≤ m'.nextBlock →
      LocalEffect m0 m' os os
        (inffastMutRanges sb soff ob outOff0 outCap stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' sb soff zStreamSchema true strmVals' →
      strmVals' "state" = some (.ptr stBid 0) →
      StructAt prog.tags m' stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 16209)) →
      stateVals' "sane" = some (.int .i32 1) →
      (∃ msg bmsg, strmVals' "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
        bmsg ≠ ob ∧ bmsg ≠ sb ∧ bmsg ≠ stBid ∧ CString m' msg ∧
        ∃ blk, m'.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ m0.nextBlock ≤ bmsg) →
      CursorBuf m' ob begPos outPos outCap →
      (∀ x, x ≠ sb → x ≠ stBid → (m.blocks x).isSome = true → m'.blocks x = m.blocks x) →
      k.onBreak { regs := rv.toEnv, stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmtList
        [ CStmt.expr (CExpr.assign .eq ((CExpr.var "strm").arrow "msg")
            (CExpr.cast (.ptr (.const_ (.int .i8))) (CExpr.strLit str))),
          CStmt.expr (CExpr.assign .eq ((CExpr.var "state").arrow "mode") (CExpr.var "BAD")),
          CStmt.breakStmt ] ++ stmtRest) := by
  dsimp only [AnnStmt.ofCStmtList, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, List.cons_append, List.nil_append]
  have hstrm : StructAt prog.tags m sb soff zStreamSchema true strmVals :=
    hstrm0.of_memMut_ne hmut_ob hsb_ob
  have hstate : StructAt prog.tags m stBid 0 inflateStateSchema true stateVals :=
    hstate0.of_memMut_ne hmut_ob hst_ob
  have hrv_strm_lu : rv.toEnv.lookup "strm" = some (.ptr sb soff, strmParamTy) := by
    rw [InffastRegs.lookup_strm, hrv_strm]
  have hrv_state_lu : rv.toEnv.lookup "state" = some (.ptr stBid 0, infStatePtrTy) := by
    rw [InffastRegs.lookup_state, hrv_state]
  have hob_in : TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) ob :=
    ⟨(ob, outOff0.toInt.toNat, outCap), by simp [inffastMutRanges], rfl⟩
  have hsb_in : TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) sb :=
    ⟨(sb, soff.toInt.toNat + 48, soff.toInt.toNat + 56), by simp [inffastMutRanges], rfl⟩
  have hst_in : TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) stBid :=
    ⟨(stBid, 8, 12), by simp [inffastMutRanges], rfl⟩
  have heff0 : LocalEffect m0 m0 os os
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    (LocalEffect.refl m0 os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
      (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)
  have heff_ob : LocalEffect m0 m os os
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.step_memMutRange heff0 hmut_ob hob0_some hob_in
      (fun i hi1 hi2 => ⟨(ob, outOff0.toInt.toNat, outCap), by simp [inffastMutRanges], rfl, hi1, hi2⟩)
  -- `[0]` `strm->msg = (z_const char *)str;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨hsz_str, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
  have hne_sb : bid ≠ sb := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hsb_lt hm_next) hle)
  have hne_ob : bid ≠ ob := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hob_lt hm_next) hle)
  have hne_st : bid ≠ stBid := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hst_lt hm_next) hle)
  have hm1_other : ∀ x, x ≠ bid → m1.blocks x = m.blocks x := fun x hx =>
    allocAt_blocks_ne m bid hle _ _ _ _ _ _ hsz_str (by decide) (Nat.mod_one _) hx
  have hm1_next : m.nextBlock ≤ m1.nextBlock := by
    simp only [m1, allocAt_nextBlock]; exact Nat.le_trans hle (Nat.le_succ bid)
  have hro1 : ROExt m m1 := by
    refine ⟨hm1_next, fun x hx => hm1_other x (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hle)), ?_⟩
    intro x blk hle_x hs
    by_cases heq : x = bid
    · subst heq
      have hblk := allocAt_blocks_eq m x hle (str.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
      rw [hs] at hblk; cases hblk
      exact ⟨rfl, rfl⟩
    · have hf := m.fresh x hle_x
      rw [← hm1_other x heq, hs] at hf; cases hf
  have heff1 : LocalEffect m0 m1 os os
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    have heff1_raw := LocalEffect.trans heff_ob (LocalEffect.of_roExt hro1)
    simpa only [or_false, false_or, false_and, and_false, List.append_nil] using heff1_raw
  have hcs1 : CString m1 (.ptr bid 0) :=
    ⟨bid, 0, str.utf8ByteSize, rfl, strlenAt_allocAt_strLit hle base str hsz_str hnz_str⟩
  have hstrm1 : StructAt prog.tags m1 sb soff zStreamSchema true strmVals :=
    hstrm.of_roExt hro1
  have hstate1 : StructAt prog.tags m1 stBid 0 inflateStateSchema true stateVals :=
    hstate.of_roExt hro1
  have hcb1 : CursorBuf m1 ob begPos outPos outCap := hcb.of_roExt hro1
  vc_unfold_to_loop
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ _ _ _
  vc_arrow_write
  dsimp only [vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m2 _ hstrm2 hmut2 => ?_⟩
  have hmut2_sb : MemMutRange m1 m2 sb (soff.toInt.toNat + 48) (soff.toInt.toNat + 56) :=
    hmut2.widen (by omega) (by omega)
  have hsb1_some : (m1.blocks sb).isSome = true := by
    rcases hstrm1.blk_some with ⟨_, h1⟩; simp [h1]
  have heff2 : LocalEffect m0 m2 os os
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.step_memMutRange heff1 hmut2_sb hsb1_some hsb_in
      (fun i hi1 hi2 => ⟨(sb, soff.toInt.toNat + 48, soff.toInt.toNat + 56), by simp [inffastMutRanges], rfl, hi1, hi2⟩)
  have hstate2 : StructAt prog.tags m2 stBid 0 inflateStateSchema true stateVals :=
    hstate1.of_memMut_ne hmut2 hsb_st.symm
  have hcb2 : CursorBuf m2 ob begPos outPos outCap := hcb1.of_memMut_ne hmut2 hsb_ob.symm
  have hcs2 : CString m2 (.ptr bid 0) :=
    cstring_congr_block rfl (hmut2.2.1 bid hne_sb) hcs1
  -- `[1]` `state->mode = BAD;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_arrow_write
  vc_unfold_to_loop
  rw [InffastRegs.lookup_BAD]; vc_unfold_to_loop
  rw [globalEnv_lookup_BAD h, enumConst_BAD_ctx h.prog_tags_eq]
  vc_unfold_to_loop
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ _ _ _
  vc_arrow_write
  vc_unfold
  refine ⟨⟨_, rfl⟩, fun m3 _ hstate3 hmut3 => ?_⟩
  have hmut3_st : MemMutRange m2 m3 stBid 8 12 := by
    simpa [Int64.toInt_zero] using hmut3
  have hst2_some : (m2.blocks stBid).isSome = true := by
    rcases hstate2.blk_some with ⟨_, h2⟩; simp [h2]
  have heff3 : LocalEffect m0 m3 os os
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.step_memMutRange heff2 hmut3_st hst2_some hst_in
      (fun i hi1 hi2 => ⟨(stBid, 8, 12), by simp [inffastMutRanges], rfl, hi1, hi2⟩)
  have hstrm3 : StructAt prog.tags m3 sb soff zStreamSchema true (strmVals.set "msg" (.ptr bid 0)) :=
    hstrm2.of_memMut_ne hmut3 hsb_st
  have hcb3 : CursorBuf m3 ob begPos outPos outCap := hcb2.of_memMut_ne hmut3 hst_ob.symm
  have hcs3 : CString m3 (.ptr bid 0) :=
    cstring_congr_block rfl (hmut3.2.1 bid hne_st) hcs2
  have hpres_m : ∀ x, x ≠ sb → x ≠ stBid → (m.blocks x).isSome = true → m3.blocks x = m.blocks x := by
    intro x hxs hxt hsome
    obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hsome
    exact (hmut3.2.1 x hxt).trans ((hmut2.2.1 x hxs).trans (hro1.2.1 x (lt_nextBlock_of_some hb)))
  have hglob3 : ∃ blk, m3.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro :=
    ⟨⟨str.utf8ByteSize + 1, 1, .ro, .global, base, fun i => .byte ((str.toUTF8[i]?).getD 0),
        hsz_str, by decide, Nat.mod_one _⟩,
      by rw [hmut3.2.1 bid hne_st, hmut2.2.1 bid hne_sb]
         exact allocAt_blocks_eq m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
           (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _),
      rfl, rfl⟩
  -- `[2]` `break;`
  cases stmtRest with
  | nil =>
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    refine hk m3 (strmVals.set "msg" (.ptr bid 0))
      (stateVals.set "mode" (Sem.ofIntCast .u32 (valIntNum .i32 (BitVec.ofInt 32 16209))))
      (Nat.le_trans hm_next (Nat.le_trans hm1_next (Nat.le_trans hmut2.1 hmut3.1)))
      heff3 hstrm3 (by simpa [FieldVals.set] using hstrm_state) hstate3
      (by simp [FieldVals.set]; decide)
      (by simpa [FieldVals.set] using hstate_sane)
      ⟨.ptr bid 0, bid, by simp [FieldVals.set], rfl, hne_ob, hne_sb, hne_st, hcs3,
        hglob3.imp fun _ h => ⟨h.1, h.2.1, h.2.2, Nat.le_trans hm_next hle⟩⟩ hcb3 hpres_m
  | cons _ _ =>
    rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]
    refine hk m3 (strmVals.set "msg" (.ptr bid 0))
      (stateVals.set "mode" (Sem.ofIntCast .u32 (valIntNum .i32 (BitVec.ofInt 32 16209))))
      (Nat.le_trans hm_next (Nat.le_trans hm1_next (Nat.le_trans hmut2.1 hmut3.1)))
      heff3 hstrm3 (by simpa [FieldVals.set] using hstrm_state) hstate3
      (by simp [FieldVals.set]; decide)
      (by simpa [FieldVals.set] using hstate_sane)
      ⟨.ptr bid 0, bid, by simp [FieldVals.set], rfl, hne_ob, hne_sb, hne_st, hcs3,
        hglob3.imp fun _ h => ⟨h.1, h.2.1, h.2.2, Nat.le_trans hm_next hle⟩⟩ hcb3 hpres_m

theorem inffast_type_break_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g)
    {contracts : ContractEnv} {retTy : CTy} {k : ContPost}
    {m0 m : Mem} {os : OSState} {rv : InffastRegs}
    {sb stBid ob : BlockId} {soff outOff0 : Int64} {begPos outPos outCap : Nat}
    {strmVals stateVals : FieldVals} {stmtRest : List AnnStmt}
    (hm_next : m0.nextBlock ≤ m.nextBlock)
    (hsb_st : sb ≠ stBid) (hsb_ob : sb ≠ ob) (hst_ob : stBid ≠ ob)
    (hob0_some : (m0.blocks ob).isSome = true)
    (hmut_ob : MemMutRange m0 m ob outOff0.toInt.toNat outCap)
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hstrm0 : StructAt prog.tags m0 sb soff zStreamSchema true strmVals)
    (_hstrm_state : strmVals "state" = some (.ptr stBid 0))
    (hstate0 : StructAt prog.tags m0 stBid 0 inflateStateSchema true stateVals)
    (hstate_sane : stateVals "sane" = some (.int .i32 1))
    (hrv_state : rv.state = .ptr stBid 0)
    (hk : ∀ m' stateVals',
      m0.nextBlock ≤ m'.nextBlock →
      LocalEffect m0 m' os os
        (inffastMutRanges sb soff ob outOff0 outCap stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' sb soff zStreamSchema true strmVals →
      StructAt prog.tags m' stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 16191)) →
      stateVals' "sane" = some (.int .i32 1) →
      CursorBuf m' ob begPos outPos outCap →
      (∀ x, x ≠ stBid → m'.blocks x = m.blocks x) →
      k.onBreak { regs := rv.toEnv, stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmtList
        [ CStmt.expr (CExpr.assign .eq ((CExpr.var "state").arrow "mode") (CExpr.var "TYPE")),
          CStmt.breakStmt ] ++ stmtRest) := by
  dsimp only [AnnStmt.ofCStmtList, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, List.cons_append, List.nil_append]
  have hstrm : StructAt prog.tags m sb soff zStreamSchema true strmVals :=
    hstrm0.of_memMut_ne hmut_ob hsb_ob
  have hstate : StructAt prog.tags m stBid 0 inflateStateSchema true stateVals :=
    hstate0.of_memMut_ne hmut_ob hst_ob
  have hrv_state_lu : rv.toEnv.lookup "state" = some (.ptr stBid 0, infStatePtrTy) := by
    rw [InffastRegs.lookup_state, hrv_state]
  have hob_in : TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) ob :=
    ⟨(ob, outOff0.toInt.toNat, outCap), by simp [inffastMutRanges], rfl⟩
  have hst_in : TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) stBid :=
    ⟨(stBid, 8, 12), by simp [inffastMutRanges], rfl⟩
  have heff0 : LocalEffect m0 m0 os os
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    (LocalEffect.refl m0 os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
      (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h) (fun _ h => h)
  have heff_ob : LocalEffect m0 m os os
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.step_memMutRange heff0 hmut_ob hob0_some hob_in
      (fun i hi1 hi2 => ⟨(ob, outOff0.toInt.toNat, outCap), by simp [inffastMutRanges], rfl, hi1, hi2⟩)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_arrow_write
  vc_unfold_to_loop
  rw [InffastRegs.lookup_TYPE]; vc_unfold_to_loop
  rw [globalEnv_lookup_TYPE h, enumConst_TYPE_ctx h.prog_tags_eq]
  vc_unfold_to_loop
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ _ _ _
  vc_arrow_write
  vc_unfold
  refine ⟨⟨_, rfl⟩, fun m1 _ hstate1 hmut1 => ?_⟩
  have hmut1_st : MemMutRange m m1 stBid 8 12 := by
    simpa [Int64.toInt_zero] using hmut1
  have hst0_some : (m.blocks stBid).isSome = true := by
    rcases hstate.blk_some with ⟨_, h1⟩; simp [h1]
  have heff1 : LocalEffect m0 m1 os os
      (inffastMutRanges sb soff ob outOff0 outCap stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.step_memMutRange heff_ob hmut1_st hst0_some hst_in
      (fun i hi1 hi2 => ⟨(stBid, 8, 12), by simp [inffastMutRanges], rfl, hi1, hi2⟩)
  have hstrm1 : StructAt prog.tags m1 sb soff zStreamSchema true strmVals :=
    hstrm.of_memMut_ne hmut1 hsb_st
  have hcb1 : CursorBuf m1 ob begPos outPos outCap := hcb.of_memMut_ne hmut1 hst_ob.symm
  have hpres_m : ∀ x, x ≠ stBid → m1.blocks x = m.blocks x :=
    fun x hxt => hmut1.2.1 x hxt
  cases stmtRest with
  | nil =>
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    exact hk m1 _ (Nat.le_trans hm_next hmut1.1) heff1 hstrm1 hstate1
      (by simp [FieldVals.set]; decide)
      (by simpa [FieldVals.set] using hstate_sane) hcb1 hpres_m
  | cons s ss =>
    rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]
    exact hk m1 _ (Nat.le_trans hm_next hmut1.1) heff1 hstrm1 hstate1
      (by simp [FieldVals.set]; decide)
      (by simpa [FieldVals.set] using hstate_sane) hcb1 hpres_m

def inffastBody42List : List CStmt :=
  match inffastBlock42Stmt with
  | .ifStmt _ (.block [_, _, _, .doWhileStmt (.block bs) _, _, _, _, _, _]) none => bs
  | _ => []

def inffastDodist8Block : List CStmt :=
  match inffastBody42List.drop 10 with
  | .ifStmt _ _ (some (.ifStmt _ (.block bs) _)) :: _ => bs
  | _ => []

def inffastCopyWin64Stmt : CStmt :=
  match inffastDodist8Block.drop 11 with
  | .ifStmt _ (.block bs) _ :: _ =>
    match bs.drop 6 with
    | s :: _ => s
    | _ => .nop
  | _ => .nop

def inffastCopy64TailStmts : List CStmt :=
  [ CStmt.ifStmt (CExpr.binary .gt (CExpr.var "op") (CExpr.var "len"))
      (CStmt.expr (CExpr.assign .eq (CExpr.var "op") (CExpr.var "len"))) none,
    CStmt.expr ((CExpr.var "memcpy").call [CExpr.var "out", CExpr.var "from", CExpr.var "op"]),
    CStmt.expr (CExpr.assign .addEq (CExpr.var "out") (CExpr.var "op")),
    CStmt.expr (CExpr.assign .subEq (CExpr.var "len") (CExpr.var "op")),
    CStmt.ifStmt (CExpr.var "len")
      (CStmt.expr (CExpr.assign .eq (CExpr.var "out")
        ((CExpr.var "copy_back").call [CExpr.var "out", CExpr.var "dist", CExpr.var "len"]))) none ]

def inffastCopyWin64Stmt_ast : CStmt :=
  .ifStmt (.binary .gt (.var "dist") (.var "op"))
    (.block ([
      .expr (.assign .eq (.var "op") (.binary .sub (.var "dist") (.var "op"))),
      .ifStmt (.binary .gt (.var "op") (.var "whave")) (.block [
        .ifStmt (.arrow (.var "state") "sane") (.block [
          .expr (.assign .eq (.arrow (.var "strm") "msg")
            (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid distance too far back"))),
          .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
          .breakStmt]) none]) none,
      .expr (.assign .eq (.var "from") (.var "window")),
      .ifStmt (.binary .eq (.var "wnext") (.lit 0 .i32 .none .dec none))
        (.expr (.assign .addEq (.var "from") (.binary .sub (.var "wsize") (.var "op"))))
        (some (.ifStmt (.binary .lt (.var "wnext") (.var "op"))
          (.block [
            .expr (.assign .addEq (.var "from")
              (.binary .sub (.binary .add (.var "wsize") (.var "wnext")) (.var "op"))),
            .expr (.assign .subEq (.var "op") (.var "wnext")),
            .ifStmt (.binary .lt (.var "op") (.var "len"))
              (.block [
                .expr (.call (.var "memcpy") [.var "out", .var "from", .var "op"]),
                .expr (.assign .addEq (.var "out") (.var "op")),
                .expr (.assign .subEq (.var "len") (.var "op")),
                .expr (.assign .eq (.var "from") (.var "window")),
                .expr (.assign .eq (.var "op") (.var "wnext"))]) none])
          (some (.expr (.assign .addEq (.var "from") (.binary .sub (.var "wnext") (.var "op")))))))
    ] ++ inffastCopy64TailStmts))
    (some (.expr (.assign .eq (.var "out")
      (.call (.var "copy_back") [.var "out", .var "dist", .var "len"]))))

theorem inffastCopyWin64Stmt_eq : inffastCopyWin64Stmt = inffastCopyWin64Stmt_ast := rfl

theorem inffast_copy64_tail_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost}
    {m : Mem} {os : OSState} {rv : InffastRegs}
    {ob wb : BlockId} {begPos outPos outCap fromPos opv lenv distv : Nat}
    (hne_wb_ob : wb ≠ ob)
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hwin_ro : ROByteBuf m wb fromPos (fromPos + opv))
    (hop_ge : 1 ≤ opv) (hop_u32 : opv < 2 ^ 32)
    (hlen_ge : 1 ≤ lenv) (hlen_u32 : lenv < 2 ^ 32)
    (hdist_ge : 1 ≤ distv) (hdist_u32 : distv < 2 ^ 32)
    (hbeg_dist : opv < lenv → begPos + distv ≤ outPos + opv)
    (hout_fit : outPos + lenv + 15 ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr wb (Int64.ofNat fromPos))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hrv_dist : rv.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv))
    (hk : ∀ m' op' len',
      CursorBuf m' ob begPos (outPos + lenv) outCap →
      MemMutRange m m' ob outPos outCap →
      k.normal
        { regs := { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
            with outPtr := .ptr ob (Int64.ofNat (outPos + lenv)) }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmtList inffastCopy64TailStmts) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have houtPos_64 : (Int64.ofNat outPos).toInt = outPos := by
    rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; exact int64_ofNat_toInt (by omega)
  have hfromPos_64 : (Int64.ofNat fromPos).toInt = fromPos := by
    rcases hwin_ro with ⟨blk, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; exact int64_ofNat_toInt (by omega)
  have houtCap_63 : outCap < 2 ^ 63 := by
    rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hop_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hop_u32]
  have hlen_nat : (BitVec.ofNat IntKind.u32.bits lenv).toNat = lenv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hlen_u32]
  dsimp only [inffastCopy64TailStmts, AnnStmt.ofCStmtList, AnnStmt.ofCStmt,
    AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack]
  -- `[0]` `if (op > len) op = len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  rw [InffastRegs.lookup_len, hrv_len]; vc_unfold
  have htail_after_min : ∀ (op1 : Nat),
      op1 = min opv lenv →
      vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
        { regs := { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }.toEnv,
          stack := [], mem := m, os := os }
        [ AnnStmt.expr ((CExpr.var "memcpy").call [CExpr.var "out", CExpr.var "from", CExpr.var "op"]),
          AnnStmt.expr (CExpr.assign .addEq (CExpr.var "out") (CExpr.var "op")),
          AnnStmt.expr (CExpr.assign .subEq (CExpr.var "len") (CExpr.var "op")),
          AnnStmt.ifStmt (CExpr.var "len")
            (AnnStmt.expr (CExpr.assign .eq (CExpr.var "out")
              ((CExpr.var "copy_back").call [CExpr.var "out", CExpr.var "dist", CExpr.var "len"]))) none ] := by
    intro op1 hop1_eq
    have hop1_le_opv : op1 ≤ opv := by omega
    have hop1_le_lenv : op1 ≤ lenv := by omega
    have hop1_ge : 1 ≤ op1 := by omega
    have hop1_u32 : op1 < 2 ^ 32 := by omega
    have hop1_nat : (BitVec.ofNat IntKind.u32.bits op1).toNat = op1 := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hop1_u32]
    -- `[1]` `memcpy(out, from, op);`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    vc_unfold
    rw [InffastRegs.lookup_memcpy]; vc_unfold
    rw [globalEnv_lookup_memcpy h, enumConst_memcpy h, h.prog_fnProtos_memcpy,
      inffastCallSpecs_memcpy h userExt]
    vc_unfold
    rw [InffastRegs.lookup_out, hrv_out]; vc_unfold
    rw [InffastRegs.lookup_from, hrv_from]; vc_unfold
    rw [InffastRegs.lookup_op]; vc_unfold
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [memcpySpec, CallSpec.of_ext]
    rw [coerceCallArgs_memcpy]
    dsimp only
    obtain ⟨bs, hbs_rd, hbs_len, hbs_concr⟩ := hwin_ro.readBytes (n := op1) hfromPos_64 (Nat.le_refl _) (by omega)
    let n_op1 : BitVec IntKind.u64.bits :=
      BitVec.ofInt IntKind.u64.bits
        (if IntKind.u32.signed = true then (BitVec.ofNat IntKind.u32.bits op1).toInt
         else ↑(BitVec.ofNat IntKind.u32.bits op1).toNat)
    have hn_op1_nat : n_op1.toNat = op1 := by
      dsimp only [n_op1]
      simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hop1_nat]
      rw [BitVec.toNat_ofInt, IntKind.bits, Int.emod_eq_of_lt (by omega) (by omega)]
      rfl
    have hdis : Libc.ptrDisjointOrEq ob (Int64.ofNat outPos) wb (Int64.ofNat fromPos)
        n_op1.toNat = true := by
      rw [hn_op1_nat]; simp [Libc.ptrDisjointOrEq, hne_wb_ob.symm]
    have hbs_rd' : m.readBytes wb (Int64.ofNat fromPos) n_op1.toNat = some bs := by
      rw [hn_op1_nat]; exact hbs_rd
    have hout_wr1 : outPos + n_op1.toNat ≤ outCap := by
      rw [hn_op1_nat]; omega
    refine ⟨⟨ob, wb, Int64.ofNat outPos, Int64.ofNat fromPos,
        n_op1, bs, rfl, hdis, hbs_rd',
        hcb.validWritableRange houtPos_64 hout_wr1⟩, ?_⟩
    intro rv_m m1 os1 ⟨bd, bs_w, od, os_w, n_w, hargs1, _, hos1, hm1_next, hm1_other, hm1_wr⟩
    cases hargs1
    rcases hos1 with rfl
    rcases hcb with ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
    have hcb0 : CursorBuf m ob begPos outPos outCap := ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
    obtain ⟨blk1, hb1, hwa1⟩ := hm1_wr blk0 bs hb0 hbs_rd'
    have hcb1 : CursorBuf m1 ob begPos (outPos + op1) outCap :=
      hcb0.write_advance hb0 hb1 hwa1 houtPos_64 (by rw [hbs_len]; omega)
        (by rw [hbs_len]; exact Nat.le_refl _)
        (fun j hj => by
          have hj_lt : j < bs.length := by rw [hbs_len]; exact hj
          have hmem := List.getElem_mem hj_lt
          rw [List.getElem?_eq_getElem hj_lt]
          rcases hbs_concr _ hmem with ⟨u, hu⟩
          exact ⟨u, congrArg some hu⟩)
    have hmut1 : MemMutRange m m1 ob outPos outCap :=
      MemMutRange.of_blockWrittenAt hm1_next hm1_other houtPos_64 (Nat.le_refl _)
        (by rw [hbs_len]; omega) (fun blk_x hbx => by rw [hb0] at hbx; cases hbx; exact ⟨blk1, hb1, hwa1⟩)
    -- `[2]` `out += op;`
    rw [InffastRegs.lookup_out]; vc_unfold
    rw [InffastRegs.lookup_op]; vc_unfold
    have hout_add := hcb1.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
      (el := .int .u8) (k := op1) houtPos_64 (by omega) rfl
    have ⟨blk1_c, hb1_c, _, _, _, hsz1_c, _⟩ := hcb1
    rw [InffastRegs.lookup_out]
    simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]
    rw [vcBinary_ptr_add_u32 (k := op1) rfl rfl rfl hb1_c (by rw [houtPos_64]; omega)
      (by rw [houtPos_64]; omega) (by omega)]
    simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
    have hout1_eq : Int64.ofInt ((Int64.ofNat outPos).toInt + (op1 : Nat)) = Int64.ofNat (outPos + op1) := by
      apply int64_eq_of_toInt_eq
      rw [houtPos_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
      omega
    rw [hout1_eq]
    refine ⟨Or.inr ⟨ob, _, rfl⟩, ?_⟩
    dsimp only [vcBindVal]
    intro off' hoff'; subst hoff'
    rw [InffastRegs.set_out]
    -- `[3]` `len -= op;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
    rw [InffastRegs.lookup_len, hrv_len]; vc_unfold
    rw [InffastRegs.lookup_op]; vc_unfold
    rw [InffastRegs.lookup_len]; vc_unfold
    have hlen_sub : BitVec.ofNat IntKind.u32.bits lenv - BitVec.ofNat IntKind.u32.bits op1 =
        BitVec.ofNat IntKind.u32.bits (lenv - op1) := by
      have hrhs : (BitVec.ofNat IntKind.u32.bits (lenv - op1)).toNat = lenv - op1 := by
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hlen_nat, hop1_nat, hrhs, hu32_bits,
        show 2 ^ 32 - op1 + lenv = 2 ^ 32 + (lenv - op1) by omega,
        Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hlen_sub]
    vc_unfold
    refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
    rw [InffastRegs.set_len]
    -- `[4]` `if (len) out = copy_back(out, dist, len);`
    rw [InffastRegs.lookup_len]; vc_unfold
    by_cases hlen_rem : lenv - op1 = 0
    · have hzero : (BitVec.ofNat IntKind.u32.bits (lenv - op1) == 0) = true := by
        rw [hlen_rem]; decide
      have hf : ¬ ((BitVec.ofNat IntKind.u32.bits (lenv - op1) : BitVec 32) ≠ 0) := by
        rw [hlen_rem]; decide
      constructor
      · intro hne; exact absurd hne hf
      · intro _
        have hout_eq : outPos + op1 = outPos + lenv := by omega
        rw [hout_eq] at hcb1 ⊢
        rw [← hrv_from]
        exact hk m1 op1 (lenv - op1) hcb1 hmut1
    · have hnz : (BitVec.ofNat IntKind.u32.bits (lenv - op1) : BitVec 32) ≠ 0 := by
        intro heq
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)] at ht
        exact hlen_rem ht
      have hop1_full : op1 = opv := by omega
      have hlen_rem_ge : 1 ≤ lenv - op1 := by omega
      constructor
      · intro _
        rw [vcStmtGen_expr_mk]; vc_unfold
        rw [InffastRegs.lookup_out]; vc_unfold
        rw [InffastRegs.lookup_copy_back]; vc_unfold
        rw [globalEnv_lookup_copy_back h, enumConst_copy_back h,
          h.prog_fnProtos_copy_back, inffastCallSpecs_copy_back h userExt]
        vc_unfold
        rw [InffastRegs.lookup_out]; vc_unfold
        rw [InffastRegs.lookup_dist, hrv_dist]; vc_unfold
        rw [InffastRegs.lookup_len]; vc_unfold
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        dsimp only [copyBackSpec, CallSpec.of_vcFn_frame, inffastTU_fn_copy_back, List.map]
        rw [coerceCallArgs_copy_back]
        dsimp only
        have hout1_64 : (Int64.ofNat (outPos + op1)).toInt = outPos + op1 :=
          int64_ofNat_toInt (by omega)
        have hlen_rem_nat : (BitVec.ofNat IntKind.u32.bits (lenv - op1)).toNat = lenv - op1 := by
          rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
        have hdist_nat : (BitVec.ofNat IntKind.u32.bits distv).toNat = distv := by
          rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hdist_u32]
        let d_c2 : BitVec IntKind.u32.bits := BitVec.ofInt IntKind.u32.bits
          (if IntKind.u32.signed then (BitVec.ofNat IntKind.u32.bits distv).toInt
           else ↑(BitVec.ofNat IntKind.u32.bits distv).toNat)
        let l_c2 : BitVec IntKind.u32.bits := BitVec.ofInt IntKind.u32.bits
          (if IntKind.u32.signed then (BitVec.ofNat IntKind.u32.bits (lenv - op1)).toInt
           else ↑(BitVec.ofNat IntKind.u32.bits (lenv - op1)).toNat)
        have hd_c2_nat : d_c2.toNat = distv := by
          dsimp only [d_c2]
          simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hdist_nat]
          rw [BitVec.toNat_ofInt, hu32_bits, Int.emod_eq_of_lt (by omega) (by omega)]
          rfl
        have hl_c2_nat : l_c2.toNat = lenv - op1 := by
          dsimp only [l_c2]
          simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hlen_rem_nat]
          rw [BitVec.toNat_ofInt, hu32_bits, Int.emod_eq_of_lt (by omega) (by omega)]
          rfl
        refine ⟨⟨ob, Int64.ofNat (outPos + op1), d_c2, l_c2, begPos, outCap, rfl,
            by omega, by rw [hd_c2_nat]; exact hdist_ge,
            by rw [hl_c2_nat]; exact hlen_rem_ge,
            by rw [hd_c2_nat, hout1_64]; omega,
            by rw [hl_c2_nat, hout1_64]; omega,
            by rw [hout1_64]; exact hcb1⟩, ?_⟩
        intro rv_c m2 os2 ⟨b2, o2, d2, l2, hargs2, hrv2, hos2, hcb_fn2⟩
        cases hargs2
        rcases hos2 with rfl
        have hout1_toNat : (Int64.ofNat (outPos + op1)).toInt.toNat = outPos + op1 := by omega
        obtain ⟨hcb2, hmut2⟩ := hcb_fn2 begPos outCap (by omega)
          (by rw [hd_c2_nat]; exact hdist_ge) (by rw [hl_c2_nat]; exact hlen_rem_ge)
          (by rw [hd_c2_nat, hout1_toNat]; omega) (by rw [hl_c2_nat, hout1_toNat]; omega)
          (by rw [hout1_toNat]; exact hcb1)
        have hcb2' : CursorBuf m2 ob begPos (outPos + lenv) outCap := by
          rwa [hl_c2_nat, hout1_toNat, show outPos + op1 + (lenv - op1) = outPos + lenv by omega] at hcb2
        have hmut2' : MemMutRange m1 m2 ob outPos outCap :=
          hmut2.widen (by rw [hout1_toNat]; omega) (Nat.le_refl _)
        have hout_final : Int64.ofInt ((Int64.ofNat (outPos + op1)).toInt + ↑l_c2.toNat) =
            Int64.ofNat (outPos + lenv) := by
          apply int64_eq_of_toInt_eq
          rw [hout1_64, hl_c2_nat, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
          omega
        vc_unfold
        rw [InffastRegs.lookup_out]; vc_unfold
        rw [hrv2]
        dsimp only [ValScalarTyped, vcBindVal]
        refine ⟨Or.inr ⟨ob, _, rfl⟩, ?_⟩
        intro off_c hoff_c
        have hrv2_eq : Val.ptr ob off_c = .ptr ob (Int64.ofNat (outPos + lenv)) := by
          rw [hoff_c]; exact congrArg (Val.ptr ob) hout_final
        rw [hrv2_eq, InffastRegs.set_out, ← hrv_from, ← hrv_dist]
        exact hk m2 op1 (lenv - op1) hcb2' (hmut1.trans hmut2')
      · intro hf; exact absurd hnz hf
  by_cases hgt : opv > lenv
  · have hlt_i : ((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) > (BitVec.ofNat IntKind.u32.bits lenv).toNat := by
      rw [hop_nat, hlen_nat]; omega
    simp only [hlt_i, decide_true, ↓reduceIte]
    constructor
    · intro _
      rw [vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      rw [InffastRegs.lookup_len, hrv_len]; vc_unfold
      dsimp only [vcDiscardAssignStepCont, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
      refine ⟨rfl, ⟨_, rfl⟩, ?_⟩; intro bv' hbv'
      have hbv'_eq : bv' = BitVec.ofNat IntKind.u32.bits lenv := by
        rw [hbv']
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        dsimp only [valIntNum, IntKind.signed]
        simp only [Bool.false_eq_true, ↓reduceIte, hlen_nat]
        rw [hu32_bits, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast,
          Nat.mod_eq_of_lt (by omega)]
      rw [hbv'_eq, InffastRegs.set_op]
      exact htail_after_min lenv (by omega)
    · intro hbad; exfalso; exact hbad (by decide)
  · have hle_i : ¬ (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) > (BitVec.ofNat IntKind.u32.bits lenv).toNat) := by
      rw [hop_nat, hlen_nat]; omega
    simp only [hle_i, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hbad; exfalso; exact hbad (by decide)
    · intro _
      have hrv_id : { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) } = rv := by
        cases rv; simp only [InffastRegs.mk.injEq, and_self, true_and, and_true]; exact hrv_op.symm
      simpa only [hrv_id] using htail_after_min opv (by omega)

theorem inffast_copy_window64_direct_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost} {s0 : SymState}
    (b : Loop64Base prog s0)
    {m : Mem} {os : OSState} {rv : InffastRegs}
    {outPos lenv distv : Nat}
    (hcb : CursorBuf m b.ob b.begPos outPos b.outCap)
    (hbeg_le_out : b.begPos ≤ outPos)
    (hgt_f : ¬ distv > outPos - b.begPos)
    (hlen_ge : 1 ≤ lenv) (hlen_le : lenv ≤ 258)
    (hdist_ge : 1 ≤ distv) (hdist_le : distv ≤ 32768)
    (hout_fit : outPos + lenv + 15 ≤ b.outCap)
    (hrv_out : rv.outPtr = .ptr b.ob (Int64.ofNat outPos))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hrv_dist : rv.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits (outPos - b.begPos)))
    (hk_norm : ∀ m' op' len' from',
      CursorBuf m' b.ob b.begPos (outPos + lenv) b.outCap →
      MemMutRange m m' b.ob outPos b.outCap →
      k.normal
        { regs := { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
            with fromPtr := from' }
            with outPtr := .ptr b.ob (Int64.ofNat (outPos + lenv)) }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmt (CStmt.expr (CExpr.assign .eq (CExpr.var "out")
        ((CExpr.var "copy_back").call [CExpr.var "out", CExpr.var "dist", CExpr.var "len"])))) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have houtPos_64 : (Int64.ofNat outPos).toInt = outPos := by
    have := b.houtCap_lt63; exact int64_ofNat_toInt (by omega)
  have hdist_nat : (BitVec.ofNat IntKind.u32.bits distv).toNat = distv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hlen_nat : (BitVec.ofNat IntKind.u32.bits lenv).toNat = lenv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  dsimp only [AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack]
  rw [vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_out, hrv_out]; vc_unfold
  rw [InffastRegs.lookup_copy_back]; vc_unfold
  rw [globalEnv_lookup_copy_back h, enumConst_copy_back h,
    h.prog_fnProtos_copy_back, inffastCallSpecs_copy_back h userExt]
  vc_unfold
  rw [InffastRegs.lookup_out, hrv_out]; vc_unfold
  rw [InffastRegs.lookup_dist, hrv_dist]; vc_unfold
  rw [InffastRegs.lookup_len, hrv_len]; vc_unfold
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [copyBackSpec, CallSpec.of_vcFn_frame, inffastTU_fn_copy_back, List.map]
  rw [coerceCallArgs_copy_back]
  dsimp only
  have houtPos_toNat : (Int64.ofNat outPos).toInt.toNat = outPos := by omega
  let d_c : BitVec IntKind.u32.bits := BitVec.ofInt IntKind.u32.bits
    (if IntKind.u32.signed then (BitVec.ofNat IntKind.u32.bits distv).toInt
     else ↑(BitVec.ofNat IntKind.u32.bits distv).toNat)
  let l_c : BitVec IntKind.u32.bits := BitVec.ofInt IntKind.u32.bits
    (if IntKind.u32.signed then (BitVec.ofNat IntKind.u32.bits lenv).toInt
     else ↑(BitVec.ofNat IntKind.u32.bits lenv).toNat)
  have hd_c_nat : d_c.toNat = distv := by
    dsimp only [d_c]
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hdist_nat]
    rw [BitVec.toNat_ofInt, hu32_bits, Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  have hl_c_nat : l_c.toNat = lenv := by
    dsimp only [l_c]
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hlen_nat]
    rw [BitVec.toNat_ofInt, hu32_bits, Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  refine ⟨⟨b.ob, Int64.ofNat outPos, d_c, l_c, b.begPos, b.outCap, rfl,
      by omega, by rw [hd_c_nat]; exact hdist_ge,
      by rw [hl_c_nat]; exact hlen_ge,
      by rw [hd_c_nat, houtPos_toNat]; omega,
      by rw [hl_c_nat, houtPos_toNat]; omega,
      by rw [houtPos_toNat]; exact hcb⟩, ?_⟩
  intro rv_c m1 os1 ⟨b1, o1, d1, l1, hargs1, hrv1, hos1, hcb_fn1⟩
  cases hargs1
  rcases hos1 with rfl
  obtain ⟨hcb1, hmut1⟩ := hcb_fn1 b.begPos b.outCap (by omega)
    (by rw [hd_c_nat]; exact hdist_ge) (by rw [hl_c_nat]; exact hlen_ge)
    (by rw [hd_c_nat, houtPos_toNat]; omega) (by rw [hl_c_nat, houtPos_toNat]; omega)
    (by rw [houtPos_toNat]; exact hcb)
  have hcb1' : CursorBuf m1 b.ob b.begPos (outPos + lenv) b.outCap := by
    rwa [hl_c_nat, houtPos_toNat] at hcb1
  have hmut1' : MemMutRange m m1 b.ob outPos b.outCap :=
    hmut1.widen (by rw [houtPos_toNat]; exact Nat.le_refl _) (Nat.le_refl _)
  have hout_final : Int64.ofInt ((Int64.ofNat outPos).toInt + ↑l_c.toNat) =
      Int64.ofNat (outPos + lenv) := by
    have := b.houtCap_lt63
    apply int64_eq_of_toInt_eq
    rw [houtPos_64, hl_c_nat, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
    omega
  vc_unfold_to_loop
  rw [InffastRegs.lookup_out]; vc_unfold_to_loop
  rw [hrv1]
  dsimp only [vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨b.ob, _, rfl⟩, ?_⟩
  intro off_c hoff_c
  have hrv1_eq : Val.ptr b.ob off_c = .ptr b.ob (Int64.ofNat (outPos + lenv)) := by
    rw [hoff_c]; exact congrArg (Val.ptr b.ob) hout_final
  rw [hrv1_eq, InffastRegs.set_out]
  have hrv_id : { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits (outPos - b.begPos)) }
        with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
        with fromPtr := rv.fromPtr }
        with outPtr := .ptr b.ob (Int64.ofNat (outPos + lenv)) } =
      { rv with outPtr := .ptr b.ob (Int64.ofNat (outPos + lenv)) } := by
    cases rv; simp only [InffastRegs.mk.injEq, and_self, true_and, and_true]
    exact ⟨hrv_op.symm, hrv_len.symm⟩
  simpa only [hrv_id] using hk_norm m1 (outPos - b.begPos) lenv rv.fromPtr hcb1' hmut1'

theorem inflate_fast_copy_window64_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost} {s0 : SymState}
    (b : Loop64Base prog s0)
    {m : Mem} {os : OSState} {rv : InffastRegs}
    {outPos lenv distv : Nat}
    (hm_next : s0.mem.nextBlock ≤ m.nextBlock)
    (_hsb_lt : b.sb < s0.mem.nextBlock) (_hob_lt : b.ob < s0.mem.nextBlock) (_hst_lt : b.stBid < s0.mem.nextBlock)
    (hmut_ob : MemMutRange s0.mem m b.ob b.outOff0.toInt.toNat b.outCap)
    (hcb : CursorBuf m b.ob b.begPos outPos b.outCap)
    (hout_ge : b.outOff0.toInt.toNat ≤ outPos)
    (hlen_ge : 1 ≤ lenv) (hlen_le : lenv ≤ 258)
    (hdist_ge : 1 ≤ distv) (hdist_le : distv ≤ 32768)
    (hout_fit : outPos + lenv + 15 ≤ b.outCap)
    (hrv_strm : rv.strm = .ptr b.sb b.soff)
    (hrv_state : rv.state = .ptr b.stBid 0)
    (hrv_out : rv.outPtr = .ptr b.ob (Int64.ofNat outPos))
    (hrv_wsize : rv.wsize = .int .u32 (BitVec.ofNat IntKind.u32.bits b.wsize))
    (hrv_whave : rv.whave = .int .u32 (BitVec.ofNat IntKind.u32.bits b.whave))
    (hrv_wnext : rv.wnext = .int .u32 (BitVec.ofNat IntKind.u32.bits b.wnext))
    (hrv_window : rv.window = b.winVal)
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hrv_dist : rv.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits (outPos - b.begPos)))
    (hk_norm : ∀ m' op' len' from',
      CursorBuf m' b.ob b.begPos (outPos + lenv) b.outCap →
      MemMutRange m m' b.ob outPos b.outCap →
      k.normal
        { regs := { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
            with fromPtr := from' }
            with outPtr := .ptr b.ob (Int64.ofNat (outPos + lenv)) }.toEnv,
          stack := [], mem := m', os := os })
    (hk_brk : ∀ m' strmVals' stateVals' op_brk,
      s0.mem.nextBlock ≤ m'.nextBlock →
      LocalEffect s0.mem m' os os
        (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' b.sb b.soff zStreamSchema true strmVals' →
      strmVals' "state" = some (.ptr b.stBid 0) →
      StructAt prog.tags m' b.stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 16209)) →
      stateVals' "sane" = some (.int .i32 1) →
      (∃ msg bmsg, strmVals' "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
        bmsg ≠ b.ob ∧ bmsg ≠ b.sb ∧ bmsg ≠ b.stBid ∧ CString m' msg ∧
        ∃ blk, m'.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ s0.mem.nextBlock ≤ bmsg) →
      CursorBuf m' b.ob b.begPos outPos b.outCap → m'.blocks b.ob = m.blocks b.ob →
      k.onBreak ⟨({ rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op_brk) } : InffastRegs).toEnv,
        [], m', os⟩) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      [AnnStmt.ofCStmt inffastCopyWin64Stmt] := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have houtPos_64 : (Int64.ofNat outPos).toInt = outPos := by
    have := b.houtCap_lt63; exact int64_ofNat_toInt (by omega)
  have hbeg_le_out : b.begPos ≤ outPos := by have := b.hbeg_le; omega
  have hop_u32 : outPos - b.begPos < 2 ^ 32 := by
    have := b.houtCap_diff; have := b.hstart_u32; omega
  have hop_nat : (BitVec.ofNat IntKind.u32.bits (outPos - b.begPos)).toNat = outPos - b.begPos := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hop_u32]
  have hdist_nat : (BitVec.ofNat IntKind.u32.bits distv).toNat = distv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hlen_nat : (BitVec.ofNat IntKind.u32.bits lenv).toNat = lenv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hwsize_nat : (BitVec.ofNat IntKind.u32.bits b.wsize).toNat = b.wsize := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt b.hwsize_u32]
  have hwhave_nat : (BitVec.ofNat IntKind.u32.bits b.whave).toNat = b.whave := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt b.hwhave_u32]
  have hwnext_nat : (BitVec.ofNat IntKind.u32.bits b.wnext).toNat = b.wnext := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt b.hwnext_u32]
  have hob0_some : (s0.mem.blocks b.ob).isSome = true := by
    rcases b.hout0_buf with ⟨blk, hb, _⟩; simp [hb]
  rw [inffastCopyWin64Stmt_eq, vcStmtListGen_singleton_mk]
  dsimp only [inffastCopyWin64Stmt_ast, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack]
  rw [vcStmtGen_ifStmt_some_mk]
  vc_unfold
  rw [InffastRegs.lookup_dist, hrv_dist]; vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  by_cases hgt : distv > outPos - b.begPos
  · have hgt_i : ((BitVec.ofNat IntKind.u32.bits distv).toNat : Int) >
        (BitVec.ofNat IntKind.u32.bits (outPos - b.begPos)).toNat := by
      rw [hdist_nat, hop_nat]; omega
    simp only [hgt_i, decide_true, ↓reduceIte]
    constructor
    · intro _
      dsimp only [AnnStmt.ofCStmtListWithStack]
      rw [vcStmtGen_block_cons_mk]
      dsimp only [AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack]
      -- `[0]` `op = dist - op;`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
      rw [InffastRegs.lookup_dist, hrv_dist]; vc_unfold
      rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
      let op1 := distv - (outPos - b.begPos)
      have hop1_ge : 1 ≤ op1 := by dsimp [op1]; omega
      have hop1_le : op1 ≤ distv := by dsimp [op1]; omega
      have hop1_u32 : op1 < 2 ^ 32 := by dsimp [op1]; omega
      have hop1_sub : BitVec.ofNat IntKind.u32.bits distv -
          BitVec.ofNat IntKind.u32.bits (outPos - b.begPos) = BitVec.ofNat IntKind.u32.bits op1 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hdist_nat, hop_nat, BitVec.toNat_ofNat, hu32_bits,
          Nat.mod_eq_of_lt (by omega : op1 < 2 ^ 32),
          show 2 ^ 32 - (outPos - b.begPos) + distv = 2 ^ 32 + op1 by dsimp [op1]; omega,
          Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega : op1 < 2 ^ 32)
      rw [hop1_sub]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      dsimp only [vcDiscardAssignStepCont, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
      refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
      rw [InffastRegs.set_op]
      -- `[1]` `if (op > whave) { if (state->sane) { strm->msg = ...; state->mode = BAD; break; } }`
      rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      rw [InffastRegs.lookup_whave, hrv_whave]; vc_unfold
      have hop1_nat : (BitVec.ofNat IntKind.u32.bits op1).toNat = op1 := by
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
      by_cases htoo_far : op1 > b.whave
      · have hgt_wh : ((BitVec.ofNat IntKind.u32.bits op1).toNat : Int) >
            (BitVec.ofNat IntKind.u32.bits b.whave).toNat := by
          rw [hop1_nat, hwhave_nat]; omega
        simp only [hgt_wh, decide_true, ↓reduceIte]
        constructor
        · intro _
          rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
          vc_unfold_to_loop
          have hstate : StructAt prog.tags m b.stBid 0 inflateStateSchema true b.stateVals0 :=
            b.hstate0.of_memMut_ne hmut_ob b.hob_st.symm
          have hst_sane := b.hstate0_sane
          rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_state, hrv_state]
          dsimp only [vcVarCont_some]
          simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
          refine ⟨by decide, ?_⟩
          have hinf_ok : StructLayoutOK prog.tags inflateStateSchema := b.htags ▸ inflateStateLayoutOK
          dsimp only [infStatePtrTy, CTy.decay, CTy.unqual]
          rw [StructLayoutOK.fieldLayout?_some hinf_ok (sty := .structTy "inflate_state")
            (fd := ⟨"sane", 8312, .int .i32, 4, 4⟩) rfl rfl]
          dsimp only
          refine StructAt.vc_read_match_by_mem hstate (fd := ⟨"sane", 8312, .int .i32, 4, 4⟩)
            (by simp [inflateStateSchema]) rfl (by simp only [Int64.toInt_zero]) (by decide)
            (by intro _ h; cases h) b.hstate0_sane ?_
          dsimp only [vcBranch]
          constructor
          · intro _
            rw [vcStmtGen_block_cons_mk]
            refine inffast_msg_bad_vc h (stmtRest := []) (str := "invalid distance too far back")
              (by decide) (by decide) hm_next
              (b.hstrm0.lt_nextBlock) (b.hout0_buf.lt_nextBlock) (b.hstate0.lt_nextBlock)
              b.hsb_st b.hob_sb.symm b.hob_st.symm hob0_some hmut_ob hcb
              b.hstrm0 b.hstrm0_state b.hstate0 b.hstate0_sane hrv_strm rfl ?_
            intro m' strmVals' stateVals' hm' heff' hstrm' hst_st' hstate' hmode' hsane' hmsg' hcb' hpres'
            simp only [symState_exitBlock_mk, InffastRegs.toEnv, List.length_cons,
              List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil,
              freeStack_nil]
            rw [← hrv_whave, ← hrv_state]
            exact hk_brk m' strmVals' stateVals' op1 hm' heff' hstrm' hst_st' hstate' hmode' hsane' hmsg' hcb'
              (hpres' b.ob b.hob_sb b.hob_st (by rcases hcb with ⟨blk, hb, _⟩; simp [hb]))
          · intro h0; exfalso; exact h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0)
        · intro hbad; exfalso; exact hbad (by decide)
      · have hle_wh : ¬ (((BitVec.ofNat IntKind.u32.bits op1).toNat : Int) >
            (BitVec.ofNat IntKind.u32.bits b.whave).toNat) := by
          rw [hop1_nat, hwhave_nat]; omega
        simp only [hle_wh, decide_false, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hbad; exfalso; exact hbad (by decide)
        · intro _
          -- Now `op1 ≤ b.whave`, so `1 ≤ b.whave`, hence `b.winVal = .ptr wb 0`.
          have hwhave_ge1 : 1 ≤ b.whave := by omega
          rcases b.hwin0 with ⟨_, _, hwh0, _⟩ |
              ⟨wb, wblk, hwin_eq, hwb_eq, hwb_st, hwb_ob, hwb_ib, hwb_sb, hwb_blk,
               hw_sz, hwh_le_ws, hwn_le_wh, hwh_ro, hwh_imp⟩
          · omega
          have hwb_ro0 : ROByteBuf s0.mem wb 0 b.whave := by
            rcases hwh_ro with h0 | hrb
            · omega
            · exact hrb
          have hwb_ro : ROByteBuf m wb 0 b.whave := hwb_ro0.blocks_eq (hmut_ob.2.1 wb hwb_ob)
          -- `[2]` `from = window;`
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
          rw [InffastRegs.lookup_from]; vc_unfold
          rw [InffastRegs.lookup_window, hrv_window, hwin_eq]; vc_unfold
          dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
          refine ⟨rfl, Or.inr ⟨wb, 0, rfl⟩, fun off_w hoff_w => ?_⟩; subst hoff_w
          rw [InffastRegs.set_from]
          -- Helper for the shared tail `[4..8]` (`inffast_copy64_tail_vc`)
          let k_blk : ContPost :=
            { normal := fun s' => k.normal (s'.exitBlock (List.length rv.toEnv) 0),
              onBreak := fun s' => k.onBreak (s'.exitBlock (List.length rv.toEnv) 0),
              onContinue := fun s' => k.onContinue (s'.exitBlock (List.length rv.toEnv) 0),
              onReturn := k.onReturn,
              onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock (List.length rv.toEnv) 0) }
          have htail_gen : ∀ (m_t : Mem) (outPos_t fromPos_t op_t len_t : Nat)
              (rv_t : InffastRegs),
              outPos ≤ outPos_t →
              CursorBuf m_t b.ob b.begPos outPos_t b.outCap →
              MemMutRange m m_t b.ob outPos b.outCap →
              ROByteBuf m_t wb fromPos_t (fromPos_t + op_t) →
              1 ≤ op_t → op_t < 2 ^ 32 →
              1 ≤ len_t → len_t < 2 ^ 32 →
              (op_t < len_t → b.begPos + distv ≤ outPos_t + op_t) →
              outPos_t + len_t = outPos + lenv →
              outPos_t + len_t + 15 ≤ b.outCap →
              rv_t.outPtr = .ptr b.ob (Int64.ofNat outPos_t) →
              rv_t.fromPtr = .ptr wb (Int64.ofNat fromPos_t) →
              rv_t.op = .int .u32 (BitVec.ofNat IntKind.u32.bits op_t) →
              rv_t.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len_t) →
              rv_t.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv) →
              (∀ op' len',
                { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
                    with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
                    with fromPtr := .ptr wb (Int64.ofNat fromPos_t) }
                    with outPtr := .ptr b.ob (Int64.ofNat (outPos + lenv)) } =
                { { { rv_t with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
                    with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
                    with outPtr := .ptr b.ob (Int64.ofNat (outPos_t + len_t)) }) →
              vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k_blk
                { regs := rv_t.toEnv, stack := [], mem := m_t, os := os }
                (AnnStmt.ofCStmtList inffastCopy64TailStmts) := by
            intro m_t outPos_t fromPos_t op_t len_t rv_t hout_le_t hcb_t hmut_t hwin_t
              hop_ge_t hop_u32_t hlen_ge_t hlen_u32_t hbeg_t hsum_t hfit_t
              hrvt_out hrvt_from hrvt_op hrvt_len hrvt_dist hrv_eq_t
            refine inffast_copy64_tail_vc h userExt
              hwb_ob hcb_t hwin_t hop_ge_t hop_u32_t hlen_ge_t hlen_u32_t hdist_ge (by omega)
              hbeg_t hfit_t hrvt_out hrvt_from hrvt_op hrvt_len hrvt_dist
              (fun m' op' len' hcb' hmut' => ?_)
            dsimp only [k_blk]
            simp only [symState_exitBlock_mk,
              show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
              Nat.sub_self, List.drop_zero]
            rw [← hrv_eq_t op' len']
            exact hk_norm m' op' len' (.ptr wb (Int64.ofNat fromPos_t))
              (by rw [← hsum_t]; exact hcb')
              (hmut_t.trans (hmut'.widen hout_le_t (Nat.le_refl _)))
          -- `[3]` `if (wnext == 0) ... else if (wnext < op) ... else ...`
          dsimp only [inffastCopy64TailStmts, AnnStmt.ofCStmtListWithStack, AnnStmt.ofCStmtList, List.map]
          rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_some_mk]; vc_unfold
          rw [InffastRegs.lookup_wnext, hrv_wnext]; vc_unfold
          have hwsize_u32 : b.wsize < 2 ^ 32 := b.hwsize_u32
          by_cases hwn0 : b.wnext = 0
          · have hwn0_eq : ((BitVec.ofNat IntKind.u32.bits b.wnext).toNat : Int) =
                ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int) := by
              rw [hwnext_nat, hwn0]; rfl
            simp only [beq_self_eq_true, hwn0_eq, decide_true, ↓reduceIte]
            constructor
            · intro _
              have hwh_eq_ws : b.whave = b.wsize := by
                by_cases hlt : b.whave < b.wsize
                · have := hwh_imp hlt; omega
                · omega
              have ⟨wblk_m, hwb_m, _, hwb_m_sz, _⟩ := hwb_ro
              rw [vcStmtGen_expr_mk]; vc_unfold
              rw [InffastRegs.lookup_from]; vc_unfold
              rw [InffastRegs.lookup_wsize, hrv_wsize]; vc_unfold
              rw [InffastRegs.lookup_op]; vc_unfold
              have hsub_ws : BitVec.ofNat IntKind.u32.bits b.wsize - BitVec.ofNat IntKind.u32.bits op1 =
                  BitVec.ofNat IntKind.u32.bits (b.wsize - op1) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub, hwsize_nat, hop1_nat, BitVec.toNat_ofNat, hu32_bits,
                  Nat.mod_eq_of_lt (by omega : b.wsize - op1 < 2 ^ 32),
                  show 2 ^ 32 - op1 + b.wsize = 2 ^ 32 + (b.wsize - op1) by omega,
                  Nat.add_mod_left]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hsub_ws]
              rw [InffastRegs.lookup_from]
              dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?]
              rw [vcBinary_ptr_add_u32 (k := b.wsize - op1) rfl rfl rfl hwb_m (by decide)
                (by simp [Int64.toInt_zero]; omega) (by omega)]
              simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
              have h0_add : Int64.ofInt ((0 : Int64).toInt + ↑(b.wsize - op1)) = Int64.ofNat (b.wsize - op1) := by
                have := wblk.sizeLt; rw [ptrDiffLimit_val] at this
                apply int64_eq_of_toInt_eq
                rw [Int64.toInt_zero, Int.zero_add, int64_ofInt_toInt (by omega) (by omega),
                  int64_ofNat_toInt (by omega)]
              rw [h0_add]
              refine ⟨Or.inr ⟨wb, _, rfl⟩, ?_⟩
              dsimp only [vcBindVal]
              intro off_f hoff_f; subst hoff_f
              rw [InffastRegs.set_from]
              exact htail_gen m outPos (b.wsize - op1) op1 lenv
                { { { { { { rv with wsize := .int .u32 (BitVec.ofNat IntKind.u32.bits b.wsize) }
                    with whave := .int .u32 (BitVec.ofNat IntKind.u32.bits b.whave) }
                    with wnext := .int .u32 (BitVec.ofNat IntKind.u32.bits b.wnext) }
                    with window := .ptr wb 0 }
                    with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
                    with fromPtr := .ptr wb (Int64.ofNat (b.wsize - op1)) }
                (Nat.le_refl _) hcb
                (MemMutRange.refl m b.ob outPos b.outCap)
                (roByteBuf_shrink hwb_ro (Nat.zero_le _) (by omega) (by omega))
                hop1_ge (by omega) hlen_ge (by omega) (fun _ => by dsimp [op1]; omega) rfl hout_fit
                hrv_out rfl rfl hrv_len hrv_dist
                (fun _ _ => by rw [hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hwin_eq])
            · intro hbad; exfalso; exact hbad (by decide)
          · have hwn_ne0 : ((BitVec.ofNat IntKind.u32.bits b.wnext).toNat : Int) ≠
                ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int) := by
              rw [hwnext_nat]; simp; omega
            simp only [beq_iff_eq, hwn_ne0, decide_false, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro hbad; exfalso; exact hbad (by decide)
            · intro _
              rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
              rw [InffastRegs.lookup_wnext]; vc_unfold
              rw [InffastRegs.lookup_op]; vc_unfold
              by_cases hwn_lt : b.wnext < op1
              · have hwn_lt_i : ((BitVec.ofNat IntKind.u32.bits b.wnext).toNat : Int) <
                    (BitVec.ofNat IntKind.u32.bits op1).toNat := by
                  rw [hwnext_nat, hop1_nat]; omega
                simp only [hwn_lt_i, decide_true, ↓reduceIte]
                constructor
                · intro _
                  have hwh_eq_ws : b.whave = b.wsize := by
                    by_cases hlt : b.whave < b.wsize
                    · have := hwh_imp hlt; omega
                    · omega
                  rw [vcStmtGen_block_cons_mk]
                  -- `from += wsize + wnext - op;`
                  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
                  rw [InffastRegs.lookup_from]; vc_unfold
                  rw [InffastRegs.lookup_wsize, hrv_wsize]; vc_unfold
                  rw [InffastRegs.lookup_wnext]; vc_unfold
                  have hadd_ws : BitVec.ofNat IntKind.u32.bits b.wsize + BitVec.ofNat IntKind.u32.bits b.wnext =
                      BitVec.ofNat IntKind.u32.bits (b.wsize + b.wnext) := by
                    have := b.hwsize_le
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_add, hwsize_nat, hwnext_nat, BitVec.toNat_ofNat, hu32_bits,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [hadd_ws]; vc_unfold
                  rw [InffastRegs.lookup_op]; vc_unfold
                  let fromPos1 := b.wsize + b.wnext - op1
                  have hsub_ws : BitVec.ofNat IntKind.u32.bits (b.wsize + b.wnext) -
                      BitVec.ofNat IntKind.u32.bits op1 = BitVec.ofNat IntKind.u32.bits fromPos1 := by
                    have := b.hwsize_le
                    have hlhs : (BitVec.ofNat IntKind.u32.bits (b.wsize + b.wnext)).toNat = b.wsize + b.wnext := by
                      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
                    have hrhs : (BitVec.ofNat IntKind.u32.bits fromPos1).toNat = fromPos1 := by
                      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by dsimp [fromPos1]; omega)]
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub, hlhs, hop1_nat, hrhs, hu32_bits,
                      show 2 ^ 32 - op1 + (b.wsize + b.wnext) = 2 ^ 32 + fromPos1 by dsimp [fromPos1]; omega,
                      Nat.add_mod_left]
                    exact Nat.mod_eq_of_lt (by dsimp [fromPos1]; omega)
                  rw [hsub_ws]
                  have ⟨wblk_m, hwb_m, _, hwb_m_sz, _⟩ := hwb_ro
                  rw [InffastRegs.lookup_from]
                  dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?]
                  rw [vcBinary_ptr_add_u32 (k := fromPos1) rfl rfl rfl hwb_m (by decide)
                    (by simp [Int64.toInt_zero]; dsimp [fromPos1]; omega) (by dsimp [fromPos1]; omega)]
                  simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
                  have h0_add : Int64.ofInt ((0 : Int64).toInt + ↑fromPos1) = Int64.ofNat fromPos1 := by
                    have := wblk.sizeLt; rw [ptrDiffLimit_val] at this
                    apply int64_eq_of_toInt_eq
                    rw [Int64.toInt_zero, Int.zero_add, int64_ofInt_toInt (by dsimp [fromPos1]; omega)
                      (by dsimp [fromPos1]; omega), int64_ofNat_toInt (by dsimp [fromPos1]; omega)]
                  rw [h0_add]
                  refine ⟨Or.inr ⟨wb, _, rfl⟩, ?_⟩
                  dsimp only [vcBindVal]
                  intro off_f hoff_f; subst hoff_f
                  rw [InffastRegs.set_from]
                  -- `op -= wnext;`
                  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
                  rw [InffastRegs.lookup_op]; vc_unfold
                  rw [InffastRegs.lookup_wnext]; vc_unfold
                  let op2 := op1 - b.wnext
                  have hop2_ge : 1 ≤ op2 := by dsimp [op2]; omega
                  have hop2_sub : BitVec.ofNat IntKind.u32.bits op1 - BitVec.ofNat IntKind.u32.bits b.wnext =
                      BitVec.ofNat IntKind.u32.bits op2 := by
                    have hrhs : (BitVec.ofNat IntKind.u32.bits op2).toNat = op2 := by
                      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by dsimp [op2]; omega)]
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub, hop1_nat, hwnext_nat, hrhs, hu32_bits,
                      show 2 ^ 32 - b.wnext + op1 = 2 ^ 32 + op2 by dsimp [op2]; omega,
                      Nat.add_mod_left]
                    exact Nat.mod_eq_of_lt (by dsimp [op2]; omega)
                  rw [InffastRegs.lookup_op]; vc_unfold
                  rw [hop2_sub]; vc_unfold
                  dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
                  refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
                  rw [InffastRegs.set_op]
                  -- `if (op < len) { memcpy(out, from, op); out += op; len -= op; from = window; op = wnext; }`
                  rw [InffastRegs.lookup_op]; vc_unfold
                  rw [InffastRegs.lookup_len, hrv_len]; vc_unfold
                  have hop2_nat : (BitVec.ofNat IntKind.u32.bits op2).toNat = op2 := by
                    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
                  by_cases hop2_lt : op2 < lenv
                  · have hlt_i : ((BitVec.ofNat IntKind.u32.bits op2).toNat : Int) <
                        (BitVec.ofNat IntKind.u32.bits lenv).toNat := by
                      rw [hop2_nat, hlen_nat]; omega
                    simp only [hlt_i, decide_true, ↓reduceIte]
                    constructor
                    · intro _
                      rw [vcStmtGen_block_cons_mk]
                      -- `memcpy(out, from, op);`
                      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
                      rw [InffastRegs.lookup_memcpy]; vc_unfold
                      rw [globalEnv_lookup_memcpy h, enumConst_memcpy h, h.prog_fnProtos_memcpy,
                        inffastCallSpecs_memcpy h userExt]
                      vc_unfold
                      rw [InffastRegs.lookup_out, hrv_out]; vc_unfold
                      rw [InffastRegs.lookup_from]; vc_unfold
                      rw [InffastRegs.lookup_op]; vc_unfold
                      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                      dsimp only [memcpySpec, CallSpec.of_ext]
                      rw [coerceCallArgs_memcpy]
                      dsimp only
                      have hfp1_64 : (Int64.ofNat fromPos1).toInt = fromPos1 := by
                        have := wblk.sizeLt; rw [ptrDiffLimit_val] at this
                        exact int64_ofNat_toInt (by dsimp [fromPos1]; omega)
                      have hwb_ro1 : ROByteBuf m wb fromPos1 (fromPos1 + op2) :=
                        roByteBuf_shrink hwb_ro (Nat.zero_le _) (by dsimp [fromPos1, op2]; omega) (by dsimp [fromPos1, op2]; omega)
                      obtain ⟨bs1, hbs1_rd, hbs1_len, hbs1_concr⟩ :=
                        hwb_ro1.readBytes (n := op2) hfp1_64 (Nat.le_refl _) (Nat.le_refl _)
                      let n_op2 : BitVec IntKind.u64.bits :=
                        BitVec.ofInt IntKind.u64.bits
                          (if IntKind.u32.signed = true then (BitVec.ofNat IntKind.u32.bits op2).toInt
                           else ↑(BitVec.ofNat IntKind.u32.bits op2).toNat)
                      have hn_op2_nat : n_op2.toNat = op2 := by
                        dsimp only [n_op2]
                        simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hop2_nat]
                        rw [BitVec.toNat_ofInt, IntKind.bits, Int.emod_eq_of_lt (by omega) (by omega)]
                        rfl
                      have hdis1 : Libc.ptrDisjointOrEq b.ob (Int64.ofNat outPos) wb (Int64.ofNat fromPos1)
                          n_op2.toNat = true := by
                        rw [hn_op2_nat]; simp [Libc.ptrDisjointOrEq, hwb_ob.symm]
                      have hbs1_rd' : m.readBytes wb (Int64.ofNat fromPos1) n_op2.toNat = some bs1 := by
                        rw [hn_op2_nat]; exact hbs1_rd
                      have hout_wr2 : outPos + n_op2.toNat ≤ b.outCap := by
                        rw [hn_op2_nat]; omega
                      refine ⟨⟨b.ob, wb, Int64.ofNat outPos, Int64.ofNat fromPos1,
                          n_op2, bs1, rfl, hdis1, hbs1_rd',
                          hcb.validWritableRange houtPos_64 hout_wr2⟩, ?_⟩
                      intro rv_m1 m1 os1 ⟨bd1, bs1_w, od1, os1_w, n1_w, hargs1, _, hos1, hm1_next, hm1_other, hm1_wr⟩
                      cases hargs1
                      rcases hos1 with rfl
                      rcases hcb with ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
                      have hcb0 : CursorBuf m b.ob b.begPos outPos b.outCap := ⟨blk0, hb0, hp0, h10, h20, h30, h40⟩
                      obtain ⟨blk1, hb1, hwa1⟩ := hm1_wr blk0 bs1 hb0 hbs1_rd'
                      have hcb1 : CursorBuf m1 b.ob b.begPos (outPos + op2) b.outCap :=
                        hcb0.write_advance hb0 hb1 hwa1 houtPos_64 (by rw [hbs1_len]; omega)
                          (by rw [hbs1_len]; exact Nat.le_refl _)
                          (fun j hj => by
                            have hj_lt : j < bs1.length := by rw [hbs1_len]; exact hj
                            have hmem := List.getElem_mem hj_lt
                            rw [List.getElem?_eq_getElem hj_lt]
                            rcases hbs1_concr _ hmem with ⟨u, hu⟩
                            exact ⟨u, congrArg some hu⟩)
                      have hmut1 : MemMutRange m m1 b.ob outPos b.outCap :=
                        MemMutRange.of_blockWrittenAt hm1_next hm1_other houtPos_64 (Nat.le_refl _)
                          (by rw [hbs1_len]; omega) (fun blk_x hbx => by rw [hb0] at hbx; cases hbx; exact ⟨blk1, hb1, hwa1⟩)
                      have hwb_ro_m1 : ROByteBuf m1 wb 0 b.whave :=
                        hwb_ro.blocks_eq (hm1_other wb hwb_ob)
                      -- `out += op;`
                      rw [InffastRegs.lookup_out]; vc_unfold
                      rw [InffastRegs.lookup_op]; vc_unfold
                      have ⟨blk1_c, hb1_c, _, _, _, hsz1_c, _⟩ := hcb1
                      rw [InffastRegs.lookup_out]
                      simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]
                      rw [vcBinary_ptr_add_u32 (k := op2) rfl rfl rfl hb1_c (by rw [houtPos_64]; omega)
                        (by rw [houtPos_64]; omega) (by omega)]
                      simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
                      have hout1_eq : Int64.ofInt ((Int64.ofNat outPos).toInt + (op2 : Nat)) = Int64.ofNat (outPos + op2) := by
                        have := b.houtCap_lt63
                        apply int64_eq_of_toInt_eq
                        rw [houtPos_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
                        omega
                      rw [hout1_eq]
                      refine ⟨Or.inr ⟨b.ob, _, rfl⟩, ?_⟩
                      dsimp only [vcBindVal]
                      intro off_o hoff_o; subst hoff_o
                      rw [InffastRegs.set_out]
                      -- `len -= op;`
                      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
                      rw [InffastRegs.lookup_len]; vc_unfold
                      rw [InffastRegs.lookup_op]; vc_unfold
                      rw [InffastRegs.lookup_len]
                      simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
                      have hlen1_sub : BitVec.ofNat IntKind.u32.bits lenv - BitVec.ofNat IntKind.u32.bits op2 =
                          BitVec.ofNat IntKind.u32.bits (lenv - op2) := by
                        have hrhs : (BitVec.ofNat IntKind.u32.bits (lenv - op2)).toNat = lenv - op2 := by
                          rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_sub, hlen_nat, hop2_nat, hrhs, hu32_bits,
                          show 2 ^ 32 - op2 + lenv = 2 ^ 32 + (lenv - op2) by omega,
                          Nat.add_mod_left]
                        exact Nat.mod_eq_of_lt (by omega)
                      rw [hlen1_sub]; vc_unfold
                      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
                      rw [InffastRegs.set_len]
                      -- `from = window;`
                      dsimp only [vcDiscardAssignVarCont]
                      rw [InffastRegs.lookup_from]; vc_unfold
                      rw [InffastRegs.lookup_window]; vc_unfold
                      dsimp only [vcDiscardAssignStepCont, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
                      refine ⟨rfl, Or.inr ⟨wb, 0, rfl⟩, fun off_w2 hoff_w2 => ?_⟩; subst hoff_w2
                      rw [InffastRegs.set_from]
                      -- `op = wnext;`
                      rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]; vc_unfold
                      rw [InffastRegs.lookup_op]; vc_unfold
                      rw [InffastRegs.lookup_wnext]; vc_unfold
                      dsimp only [vcDiscardAssignStepCont, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
                      refine ⟨rfl, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
                      rw [InffastRegs.set_op, bv_ofInt_valIntNum]
                      simp only [symState_exitBlock_mk,
                        show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
                        List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil,
                        freeStack_nil]
                      exact htail_gen m1 (outPos + op2) 0 b.wnext (lenv - op2)
                        { { { { { { { { rv with wsize := .int .u32 (BitVec.ofNat IntKind.u32.bits b.wsize) }
                            with whave := .int .u32 (BitVec.ofNat IntKind.u32.bits b.whave) }
                            with wnext := .int .u32 (BitVec.ofNat IntKind.u32.bits b.wnext) }
                            with window := .ptr wb 0 }
                            with outPtr := .ptr b.ob (Int64.ofNat (outPos + op2)) }
                            with op := .int .u32 (BitVec.ofNat IntKind.u32.bits b.wnext) }
                            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (lenv - op2)) }
                            with fromPtr := .ptr wb 0 }
                        (by omega) hcb1 hmut1
                        (roByteBuf_shrink hwb_ro_m1 (Nat.zero_le _) (Nat.zero_le _) (by omega))
                        (by omega) b.hwnext_u32 (by omega) (by omega)
                        (fun _ => by dsimp [op2, op1]; omega) (by omega) (by omega)
                        rfl rfl rfl rfl hrv_dist
                        (fun _ _ => by
                          rw [hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hwin_eq,
                            show outPos + op2 + (lenv - op2) = outPos + lenv by omega]
                          have h0_i64 : Int64.ofNat 0 = 0 := rfl
                          cases rv; simp only [h0_i64])
                    · intro hbad; exfalso; exact hbad (by decide)
                  · have hle_i : ¬ (((BitVec.ofNat IntKind.u32.bits op2).toNat : Int) <
                        (BitVec.ofNat IntKind.u32.bits lenv).toNat) := by
                      rw [hop2_nat, hlen_nat]; omega
                    simp only [hle_i, decide_false, Bool.false_eq_true, ↓reduceIte]
                    constructor
                    · intro hbad; exfalso; exact hbad (by decide)
                    · intro _
                      simp only [symState_exitBlock_mk,
                        show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
                        Nat.sub_self, List.drop_zero]
                      exact htail_gen m outPos fromPos1 op2 lenv
                        { { { { { { { rv with wsize := .int .u32 (BitVec.ofNat IntKind.u32.bits b.wsize) }
                            with whave := .int .u32 (BitVec.ofNat IntKind.u32.bits b.whave) }
                            with wnext := .int .u32 (BitVec.ofNat IntKind.u32.bits b.wnext) }
                            with window := .ptr wb 0 }
                            with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op2) }
                            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
                            with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
                        (Nat.le_refl _) hcb
                        (MemMutRange.refl m b.ob outPos b.outCap)
                        (roByteBuf_shrink hwb_ro (Nat.zero_le _) (by dsimp [fromPos1, op2]; omega) (by dsimp [fromPos1, op2]; omega))
                        hop2_ge (by omega) hlen_ge (by omega)
                        (fun hlt => False.elim (hop2_lt hlt)) rfl hout_fit
                        hrv_out rfl rfl rfl hrv_dist
                        (fun _ _ => by rw [hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hwin_eq, hrv_len])
                · intro hbad; exfalso; exact hbad (by decide)
              · have hwn_ge_i : ¬ (((BitVec.ofNat IntKind.u32.bits b.wnext).toNat : Int) <
                    (BitVec.ofNat IntKind.u32.bits op1).toNat) := by
                  rw [hwnext_nat, hop1_nat]; omega
                simp only [hwn_ge_i, decide_false, Bool.false_eq_true, ↓reduceIte]
                constructor
                · intro hbad; exfalso; exact hbad (by decide)
                · intro _
                  -- `from += wnext - op;`
                  have hwnext_u32 := b.hwnext_u32
                  rw [vcStmtGen_expr_mk]; vc_unfold
                  rw [InffastRegs.lookup_from]; vc_unfold
                  rw [InffastRegs.lookup_wnext]; vc_unfold
                  rw [InffastRegs.lookup_op]; vc_unfold
                  have hsub_wn : BitVec.ofNat IntKind.u32.bits b.wnext - BitVec.ofNat IntKind.u32.bits op1 =
                      BitVec.ofNat IntKind.u32.bits (b.wnext - op1) := by
                    have hrhs : (BitVec.ofNat IntKind.u32.bits (b.wnext - op1)).toNat = b.wnext - op1 := by
                      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub, hwnext_nat, hop1_nat, hrhs, hu32_bits,
                      show 2 ^ 32 - op1 + b.wnext = 2 ^ 32 + (b.wnext - op1) by omega,
                      Nat.add_mod_left]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [hsub_wn]
                  have ⟨wblk_m, hwb_m, _, hwb_m_sz, _⟩ := hwb_ro
                  rw [InffastRegs.lookup_from]
                  dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?]
                  rw [vcBinary_ptr_add_u32 (k := b.wnext - op1) rfl rfl rfl hwb_m (by decide)
                    (by simp [Int64.toInt_zero]; omega) (by omega)]
                  simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
                  have h0_add : Int64.ofInt ((0 : Int64).toInt + ↑(b.wnext - op1)) = Int64.ofNat (b.wnext - op1) := by
                    have := wblk.sizeLt; rw [ptrDiffLimit_val] at this
                    apply int64_eq_of_toInt_eq
                    rw [Int64.toInt_zero, Int.zero_add, int64_ofInt_toInt (by omega) (by omega),
                      int64_ofNat_toInt (by omega)]
                  rw [h0_add]
                  refine ⟨Or.inr ⟨wb, _, rfl⟩, ?_⟩
                  dsimp only [vcBindVal]
                  intro off_f hoff_f; subst hoff_f
                  rw [InffastRegs.set_from]
                  exact htail_gen m outPos (b.wnext - op1) op1 lenv
                    { { { { { rv with whave := .int .u32 (BitVec.ofNat IntKind.u32.bits b.whave) }
                        with wnext := .int .u32 (BitVec.ofNat IntKind.u32.bits b.wnext) }
                        with window := .ptr wb 0 }
                        with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
                        with fromPtr := .ptr wb (Int64.ofNat (b.wnext - op1)) }
                    (Nat.le_refl _) hcb
                    (MemMutRange.refl m b.ob outPos b.outCap)
                    (roByteBuf_shrink hwb_ro (Nat.zero_le _) (by omega) (by omega))
                    hop1_ge (by omega) hlen_ge (by omega) (fun _ => by dsimp [op1]; omega) rfl hout_fit
                    hrv_out rfl rfl hrv_len hrv_dist
                    (fun _ _ => by rw [hrv_whave, hrv_wnext, hrv_window, hwin_eq])
    · intro hbad; exfalso; exact hbad (by decide)
  · have hle_i : ¬ (((BitVec.ofNat IntKind.u32.bits distv).toNat : Int) >
        (BitVec.ofNat IntKind.u32.bits (outPos - b.begPos)).toNat) := by
      rw [hdist_nat, hop_nat]; omega
    simp only [hle_i, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hbad; exfalso; exact hbad (by decide)
    · intro _
      exact inffast_copy_window64_direct_vc h userExt b hcb hbeg_le_out hgt
        hlen_ge hlen_le hdist_ge hdist_le hout_fit hrv_out hrv_len hrv_dist hrv_op hk_norm

end Zlib.Proof
