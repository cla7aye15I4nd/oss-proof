import Zlib.Proof.Inffast.Loop64Copy

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast

/-! ### 3d. `inflate_fast` 64-bit Fast-Path Loop (`ss[42]`) AST, Sub-VCs, and Block VC -/

def inffastLoop64Cond : CExpr :=
  .logAnd (.binary .le (.var "in") (.var "last8")) (.binary .le (.var "out") (.var "end8"))

def inffastDodist8TailStmts : List CStmt :=
  [ .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "bits")))),
    .expr (.assign .shrEq (.var "hold8") (.var "op")),
    .expr (.assign .subEq (.var "bits") (.var "op")),
    .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "op")))),
    .ifStmt (.binary .bitAnd (.var "op") (.lit 16))
      (.block
        [ .expr (.assign .eq (.var "dist") (.cast (.int .u32) (.paren (.arrow (.var "here") "val")))),
          .expr (.assign .andEq (.var "op") (.lit 15)),
          .expr (.assign .addEq (.var "dist")
            (.binary .bitAnd (.cast (.int .u32) (.var "hold8"))
              (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.var "op"))) (.lit 1))))),
          .expr (.assign .shrEq (.var "hold8") (.var "op")),
          .expr (.assign .subEq (.var "bits") (.var "op")),
          .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.binary .sub (.var "out") (.var "beg"))))),
          inffastCopyWin64Stmt ])
      (some (.ifStmt (.binary .eq (.paren (.binary .bitAnd (.var "op") (.lit 64))) (.lit 0))
        (.block
          [ .expr (.assign .eq (.var "here")
              (.binary .add (.binary .add (.var "dcode") (.arrow (.var "here") "val"))
                (.paren (.binary .bitAnd (.var "hold8")
                  (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.var "op"))) (.lit 1))))))),
            .gotoStmt "dodist8" ])
        (some (.block
          [ .expr (.assign .eq (.arrow (.var "strm") "msg")
              (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid distance code"))),
            .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
            .breakStmt ])))) ]

def inffastDolen8TailStmts : List CStmt :=
  [ .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "bits")))),
    .expr (.assign .shrEq (.var "hold8") (.var "op")),
    .expr (.assign .subEq (.var "bits") (.var "op")),
    .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "op")))),
    .ifStmt (.binary .eq (.var "op") (.lit 0))
      (.block
        [ .nop,
          .expr (.assign .eq (.deref (.incDec .postInc (.var "out")))
            (.cast (.int .u8) (.paren (.arrow (.var "here") "val")))) ])
      (some (.ifStmt (.binary .bitAnd (.var "op") (.lit 16))
        (.block
          ([ .expr (.assign .eq (.var "len") (.cast (.int .u32) (.paren (.arrow (.var "here") "val")))),
             .expr (.assign .andEq (.var "op") (.lit 15)),
             .expr (.assign .addEq (.var "len")
               (.binary .bitAnd (.cast (.int .u32) (.var "hold8"))
                 (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.var "op"))) (.lit 1))))),
             .expr (.assign .shrEq (.var "hold8") (.var "op")),
             .expr (.assign .subEq (.var "bits") (.var "op")),
             .expr (.assign .eq (.var "here")
               (.binary .add (.var "dcode") (.paren (.binary .bitAnd (.var "hold8") (.var "dmask"))))),
             .labelStmt "dodist8" .nop ] ++ inffastDodist8TailStmts))
        (some (.ifStmt (.binary .eq (.paren (.binary .bitAnd (.var "op") (.lit 64))) (.lit 0))
          (.block
            [ .expr (.assign .eq (.var "here")
                (.binary .add (.binary .add (.var "lcode") (.arrow (.var "here") "val"))
                  (.paren (.binary .bitAnd (.var "hold8")
                    (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.var "op"))) (.lit 1))))))),
              .gotoStmt "dolen8" ])
          (some (.ifStmt (.binary .bitAnd (.var "op") (.lit 32))
            (.block
              [ .expr (.assign .eq (.arrow (.var "state") "mode") (.var "TYPE")),
                .breakStmt ])
            (some (.block
              [ .expr (.assign .eq (.arrow (.var "strm") "msg")
                  (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid literal/length code"))),
                .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
                .breakStmt ])))))))) ]

def inffastLoop64BodyStmts : List CStmt :=
  [ .expr (.assign .orEq (.var "hold8") (.binary .shl ((CExpr.var "load64").call [.var "in"]) (.var "bits"))),
    .expr (.assign .addEq (.var "in")
      (.binary .shr (.paren (.binary .sub (.lit 63) (.var "bits"))) (.lit 3))),
    .expr (.assign .orEq (.var "bits") (.lit 56)),
    .expr (.assign .eq (.var "here")
      (.binary .add (.var "lcode") (.paren (.binary .bitAnd (.var "hold8") (.var "lmask"))))),
    .ifStmt (.binary .eq (.arrow (.var "here") "op") (.lit 0))
      (.block
        [ .expr (.assign .shrEq (.var "hold8") (.arrow (.var "here") "bits")),
          .expr (.assign .subEq (.var "bits") (.arrow (.var "here") "bits")),
          .nop,
          .expr (.assign .eq (.deref (.incDec .postInc (.var "out")))
            (.cast (.int .u8) (.paren (.arrow (.var "here") "val")))),
          .expr (.assign .eq (.var "here")
            (.binary .add (.var "lcode") (.paren (.binary .bitAnd (.var "hold8") (.var "lmask"))))),
          .ifStmt (.binary .eq (.arrow (.var "here") "op") (.lit 0))
            (.block
              [ .expr (.assign .shrEq (.var "hold8") (.arrow (.var "here") "bits")),
                .expr (.assign .subEq (.var "bits") (.arrow (.var "here") "bits")),
                .nop,
                .expr (.assign .eq (.deref (.incDec .postInc (.var "out")))
                  (.cast (.int .u8) (.paren (.arrow (.var "here") "val")))),
                .expr (.assign .eq (.var "here")
                  (.binary .add (.var "lcode") (.paren (.binary .bitAnd (.var "hold8") (.var "lmask"))))),
                .ifStmt (.binary .eq (.arrow (.var "here") "op") (.lit 0))
                  (.block
                    [ .expr (.assign .shrEq (.var "hold8") (.arrow (.var "here") "bits")),
                      .expr (.assign .subEq (.var "bits") (.arrow (.var "here") "bits")),
                      .nop,
                      .expr (.assign .eq (.deref (.incDec .postInc (.var "out")))
                        (.cast (.int .u8) (.paren (.arrow (.var "here") "val")))),
                      .continueStmt ])
                  none ])
            none,
          .expr (.assign .orEq (.var "hold8") (.binary .shl ((CExpr.var "load64").call [.var "in"]) (.var "bits"))),
          .expr (.assign .addEq (.var "in")
            (.binary .shr (.paren (.binary .sub (.lit 63) (.var "bits"))) (.lit 3))),
          .expr (.assign .orEq (.var "bits") (.lit 56)) ])
      none,
    .labelStmt "dolen8" .nop ] ++ inffastDolen8TailStmts

def inffastBlock42AfterStmts : List CStmt :=
  [ .expr (.assign .eq (.var "len") (.binary .shr (.var "bits") (.lit 3))),
    .expr (.assign .subEq (.var "in") (.var "len")),
    .expr (.assign .subEq (.var "bits") (.binary .shl (.var "len") (.lit 3))),
    .expr (.assign .eq (.var "hold")
      (.cast (.int .u64) (.paren (.binary .bitAnd (.var "hold8")
        (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.var "bits"))) (.lit 1))))))),
    .ifStmt (.logOr (.binary .ne (.arrow (.var "state") "mode") (.var "LEN"))
      (.binary .ge (.var "out") (.var "end"))) (.gotoStmt "leave") none ]

def inffastBlock42Guard : CExpr :=
  .logAnd
    (.logAnd (.unary .logNot (.var "back"))
      (.binary .ge (.arrow (.var "strm") "avail_in") (.lit 16)))
    (.binary .ge (.arrow (.var "strm") "avail_out")
      (.binary .add (.binary .add (.lit 2) (.lit 258)) (.lit 15)))

def inffastBlock42PreStmts : List CStmt :=
  [ .expr (.assign .eq (.var "last8")
      (.binary .add (.var "in") (.paren (.binary .sub (.arrow (.var "strm") "avail_in") (.lit 16))))),
    .expr (.assign .eq (.var "end8")
      (.binary .add (.var "out")
        (.paren (.binary .sub (.arrow (.var "strm") "avail_out")
          (.paren (.binary .add (.binary .add (.lit 2) (.lit 258)) (.lit 15))))))),
    .expr (.assign .eq (.var "hold8") (.var "hold")) ]

def inffastBlock42Stmt_ast : CStmt :=
  .ifStmt inffastBlock42Guard
    (.block (inffastBlock42PreStmts ++
      [ .doWhileStmt (.block inffastLoop64BodyStmts) inffastLoop64Cond ] ++
      inffastBlock42AfterStmts))
    none

theorem inffastBlock42Stmt_eq : inffastBlock42Stmt = inffastBlock42Stmt_ast := rfl

def inffastLoop64BodyAnn : AnnStmt := AnnStmt.ofCStmt (.block inffastLoop64BodyStmts)

def inffastLoop64Ann (prog : Prog) : AnnStmt :=
  .doWhileGotos inffastLoop64BodyAnn inffastLoop64Cond (Loop64Inv prog)
    [("dolen8", Dolen8Inv prog), ("dodist8", Dodist8Inv prog)] inffastLoop64Meas

def inffastBlock42Ann (prog : Prog) : AnnStmt :=
  .ifStmt inffastBlock42Guard
    (.block (AnnStmt.ofCStmtList inffastBlock42PreStmts ++
      [ inffastLoop64Ann prog ] ++
      AnnStmt.ofCStmtList inffastBlock42AfterStmts))
    none

theorem inffastBlock42Ann_erase (prog : Prog) :
    (inffastBlock42Ann prog).erase = inffastBlock42Stmt := by
  rw [inffastBlock42Stmt_eq]; rfl

theorem findGotoAnn_dolen8_loop64 :
    AnnStmt.findGotoAnn "dolen8" inffastLoop64BodyAnn =
      some (.nop, [.stmts (AnnStmt.ofCStmtList inffastDolen8TailStmts), .blockEnd]) := rfl

theorem findGotoAnn_dodist8_loop64 :
    AnnStmt.findGotoAnn "dodist8" inffastLoop64BodyAnn =
      some (.nop, [.stmts (AnnStmt.ofCStmtList inffastDodist8TailStmts), .blockEnd, .blockEnd]) := rfl

theorem refill64_bit_cursor_eq {bits : Nat} (hbits : bits < 64) :
    8 * (((63 - bits) / 8 : Nat) : Int) - ((56 + bits % 8 : Nat) : Int) = - (bits : Int) := by
  omega

theorem bv_u64_bitAnd_u32_mask_eq {hold8 k : Nat}
    (hk15 : k ≤ 15) :
    ((BitVec.ofNat IntKind.u64.bits hold8) &&&
      BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat 32 (2 ^ k - 1)).toNat : Int)).toNat =
      hold8 % 2 ^ k := by
  have h2k_lt : 2 ^ k ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hk15
  have hm32 : (BitVec.ofNat 32 (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm64 : (BitVec.ofInt IntKind.u64.bits ((2 ^ k - 1 : Nat) : Int)).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_ofInt]
    change (((2 ^ k - 1 : Nat) : Int) % (2 ^ 64 : Int)).toNat = 2 ^ k - 1
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have hu64 : IntKind.u64.bits = 64 := rfl
  rw [hm32, BitVec.toNat_and, hm64, BitVec.toNat_ofNat, hu64]
  calc (hold8 % 2 ^ 64 &&& (2 ^ k - 1))
      = (hold8 % 2 ^ 64) % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod (hold8 % 2 ^ 64) k
    _ = hold8 % 2 ^ k := Nat.mod_mod_of_dvd hold8 (Nat.pow_dvd_pow 2 (by omega))

theorem bv_u64_bitAnd_shl1_sub1_eq {hold8 k : Nat} (hk : k ≤ 15) :
    ((BitVec.ofNat IntKind.u64.bits hold8) &&&
      BitVec.ofInt IntKind.u64.bits
        ((BitVec.ofNat IntKind.u32.bits (1 <<< k) - BitVec.ofInt IntKind.u32.bits 1).toNat : Int)).toNat =
      hold8 % 2 ^ k := by
  have h2k_lt : 2 ^ k ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hk
  have hsh : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hsub : (BitVec.ofNat IntKind.u32.bits (1 <<< k) - BitVec.ofInt IntKind.u32.bits 1).toNat = 2 ^ k - 1 := by
    have h1 : (BitVec.ofInt IntKind.u32.bits 1).toNat = 1 := rfl
    have h2k : (BitVec.ofNat IntKind.u32.bits (1 <<< k)).toNat = 2 ^ k := by
      rw [hsh, BitVec.toNat_ofNat]; change 2 ^ k % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, h1, h2k]; change (2 ^ 32 - 1 + 2 ^ k) % 2 ^ 32 = 2 ^ k - 1
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [show 2 ^ 32 - 1 + 2 ^ k = 2 ^ 32 + (2 ^ k - 1) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hu64 : IntKind.u64.bits = 64 := rfl
  have hm64 : (BitVec.ofInt IntKind.u64.bits ((2 ^ k - 1 : Nat) : Int)).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_ofInt]
    change (((2 ^ k - 1 : Nat) : Int) % (2 ^ 64 : Int)).toNat = 2 ^ k - 1
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  rw [hsub, BitVec.toNat_and, hm64, BitVec.toNat_ofNat, hu64]
  calc (hold8 % 2 ^ 64 &&& (2 ^ k - 1))
      = (hold8 % 2 ^ 64) % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod (hold8 % 2 ^ 64) k
    _ = hold8 % 2 ^ k := Nat.mod_mod_of_dvd hold8 (Nat.pow_dvd_pow 2 (by omega))

theorem bv_u32_cast_u64_bitAnd_shl1_sub1_eq {hold8 k : Nat} (hk : k ≤ 15) :
    ((BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold8).toNat : Int)) &&&
      (BitVec.ofNat IntKind.u32.bits (1 <<< k) - BitVec.ofInt IntKind.u32.bits 1)).toNat =
      hold8 % 2 ^ k := by
  have h2k_lt : 2 ^ k ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hk
  have hsh : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hsub : (BitVec.ofNat IntKind.u32.bits (1 <<< k) - BitVec.ofInt IntKind.u32.bits 1).toNat = 2 ^ k - 1 := by
    have h1 : (BitVec.ofInt IntKind.u32.bits 1).toNat = 1 := rfl
    have h2k : (BitVec.ofNat IntKind.u32.bits (1 <<< k)).toNat = 2 ^ k := by
      rw [hsh, BitVec.toNat_ofNat]; change 2 ^ k % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, h1, h2k]; change (2 ^ 32 - 1 + 2 ^ k) % 2 ^ 32 = 2 ^ k - 1
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [show 2 ^ 32 - 1 + 2 ^ k = 2 ^ 32 + (2 ^ k - 1) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hu64 : IntKind.u64.bits = 64 := rfl
  have hu32 : IntKind.u32.bits = 32 := rfl
  have hm32 : (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold8).toNat : Int)).toNat =
      (hold8 % 2 ^ 64) % 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, hu64, BitVec.toNat_ofInt, hu32]
    have : 0 ≤ ((hold8 % 2 ^ 64 : Nat) : Int) := Int.natCast_nonneg _
    rw [Int.toNat_emod this (by decide)]; rfl
  rw [BitVec.toNat_and, hsub, hm32]
  calc ((hold8 % 2 ^ 64 % 2 ^ 32) &&& (2 ^ k - 1))
      = (hold8 % 2 ^ 64 % 2 ^ 32) % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod (hold8 % 2 ^ 64 % 2 ^ 32) k
    _ = (hold8 % 2 ^ 64) % 2 ^ k := Nat.mod_mod_of_dvd (hold8 % 2 ^ 64) (Nat.pow_dvd_pow 2 (by omega))
    _ = hold8 % 2 ^ k := Nat.mod_mod_of_dvd hold8 (Nat.pow_dvd_pow 2 (by omega))

theorem hereOff_eq_of_toInt {tags : TypeEnv} {m : Mem} {cBid : BlockId} {cOff hereOff : Int64}
    {root count idx : Nat} {isDist : Bool}
    (htable : CodeTableValid tags m (.ptr cBid cOff) root count isDist)
    (hi : idx < count) (hhere : hereOff.toInt = cOff.toInt + (idx * 4 : Nat)) :
    hereOff = Int64.ofInt (cOff.toInt + (idx * 4 : Nat)) := by
  rcases htable with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩
  cases hptr
  have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt
  have hbounds := inBounds_iff.mp hin
  apply int64_eq_of_toInt_eq
  rw [int64_ofInt_toInt (by omega) (by omega)]
  exact hhere

theorem inffast_consume_here_bits_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {cBid : BlockId} {hereOff : Int64} {opv bitsv valv hold8 bits : Nat}
    {stmtRest : List AnnStmt}
    (hbitsv_ge : 1 ≤ bitsv) (hbitsv_le : bitsv ≤ 15) (hbits_ge : bitsv ≤ bits) (hbits_lt : bits < 64)
    (hopv_lt : opv < 256) (_hvalv_lt : valv < 65536)
    (hrv_here : rv.here = .ptr cBid hereOff)
    (hrv_hold8 : rv.hold8 = .int .u64 (BitVec.ofNat IntKind.u64.bits hold8))
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hst_here : StructAt prog.tags m cBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))))
    (hk : ∀ hold8' bits',
      hold8' < 2 ^ 64 →
      bits' = bits - bitsv →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
            with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }.toEnv,
          stack := [], mem := m, os := os } stmtRest) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmtList
        [ .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "bits")))),
          .expr (.assign .shrEq (.var "hold8") (.var "op")),
          .expr (.assign .subEq (.var "bits") (.var "op")),
          .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "op")))) ] ++ stmtRest) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hcode_ok : StructLayoutOK prog.tags codeCTySchema := htags ▸ codeCTyLayoutOK
  dsimp only [AnnStmt.ofCStmtList, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, List.cons_append, List.nil_append]
  -- `[0]` `op = (unsigned)(here->bits);`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_op]; vc_unfold_to_loop
  rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_here, hrv_here]
  dsimp only [vcVarCont_some]
  simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨by decide, ?_⟩
  dsimp only [codeConstPtrTy, CTy.decay, CTy.unqual]
  rw [← fieldLayout?_unqual]
  dsimp only [CTy.unqual]
  rw [fieldLayout?_unqual]
  rw [StructLayoutOK.fieldLayout?_some hcode_ok (sty := codeCTy)
    (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl rfl]
  dsimp only
  refine StructAt.vc_read_match_by_mem hst_here (fd := ⟨"bits", 1, .int .u8, 1, 1⟩)
    (by simp [codeCTySchema, codeSchema]) rfl rfl (by decide)
    (by intro _ h; cases h) rfl ?_
  rw [InffastRegs.lookup_op]
  vc_unfold
  have hbitsv_u32 : BitVec.ofInt IntKind.u32.bits
      ((BitVec.ofNat IntKind.u8.bits bitsv).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits bitsv := by
    apply BitVec.eq_of_toNat_eq
    have hu8_bits : IntKind.u8.bits = 8 := rfl
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hu8_bits, hu32_bits]
    rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hbitsv_u32]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_op]
  -- `[1]` `hold8 >>= op;`
  rw [vcStmtListGen_expr_cons]; vc_unfold
  rw [InffastRegs.lookup_hold8, hrv_hold8]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [InffastRegs.lookup_hold8]; vc_unfold
  have hbitsv_nat : (BitVec.ofNat IntKind.u32.bits bitsv).toNat = bitsv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  rw [hbitsv_nat]
  simp only [Int.toNat_natCast]
  let hold8' := (BitVec.ofNat IntKind.u64.bits hold8 >>> bitsv).toNat
  have hhold8'_lt : hold8' < 2 ^ 64 := BitVec.isLt _
  have hhold8'_bv : (BitVec.ofNat IntKind.u64.bits hold8 >>> bitsv) =
      BitVec.ofNat IntKind.u64.bits hold8' := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hu64_bits, Nat.mod_eq_of_lt hhold8'_lt]; rfl
  rw [hhold8'_bv]
  refine ⟨⟨by omega, by omega⟩, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_hold8]
  -- `[2]` `bits -= op;`
  rw [vcStmtListGen_expr_cons]; vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [InffastRegs.lookup_bits]; vc_unfold
  have hbits_sub : BitVec.ofNat IntKind.u32.bits bits - BitVec.ofNat IntKind.u32.bits bitsv =
      BitVec.ofNat IntKind.u32.bits (bits - bitsv) := by
    have hrhs : (BitVec.ofNat IntKind.u32.bits (bits - bitsv)).toNat = bits - bitsv := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    have hb_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hb_nat, hbitsv_nat, hrhs, hu32_bits,
      show 2 ^ 32 - bitsv + bits = 2 ^ 32 + (bits - bitsv) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hbits_sub]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_bits]
  -- `[3]` `op = (unsigned)(here->op);`
  rw [vcStmtListGen_expr_any]; vc_unfold_to_loop
  rw [InffastRegs.lookup_op]; vc_unfold_to_loop
  rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_here, hrv_here]
  dsimp only [vcVarCont_some]
  simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨by decide, ?_⟩
  dsimp only [codeConstPtrTy, CTy.decay, CTy.unqual]
  rw [← fieldLayout?_unqual]
  dsimp only [CTy.unqual]
  rw [fieldLayout?_unqual]
  rw [StructLayoutOK.fieldLayout?_some hcode_ok (sty := codeCTy)
    (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl]
  dsimp only
  refine StructAt.vc_read_match_by_mem hst_here (fd := ⟨"op", 0, .int .u8, 1, 1⟩)
    (by simp [codeCTySchema, codeSchema]) rfl rfl (by decide)
    (by intro _ h; cases h) rfl ?_
  rw [InffastRegs.lookup_op]
  vc_unfold
  have hopv_u32 : BitVec.ofInt IntKind.u32.bits
      ((BitVec.ofNat IntKind.u8.bits opv).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits opv := by
    apply BitVec.eq_of_toNat_eq
    have hu8_bits : IntKind.u8.bits = 8 := rfl
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hu8_bits, hu32_bits]
    rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hopv_u32]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_op, ← hrv_here]
  exact hk hold8' (bits - bitsv) hhold8'_lt rfl

theorem exitBlock_inffastRegs (rv1 : InffastRegs) (n k : Nat) (hn : n = 27) (hk : k = 0)
    (m1 : Mem) (os1 : OSState) :
    ({ regs := rv1.toEnv, stack := [], mem := m1, os := os1 } : SymState).exitBlock n k =
      { regs := rv1.toEnv, stack := [], mem := m1, os := os1 } := by
  have hlen : rv1.toEnv.length = 27 := rfl
  subst hk
  simp only [symState_exitBlock_mk, hlen, hn, List.length_nil, Nat.sub_self, List.drop_zero,
    List.take_zero, List.map_nil, freeStack_nil]

theorem vcExprR_here_val {prog : Prog} {contracts : ContractEnv}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {cBid : BlockId} {hereOff : Int64} {opv bitsv valv : Nat}
    (hrv_here : rv.here = .ptr cBid hereOff)
    (hst_here : StructAt prog.tags m cBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))))
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u16 (BitVec.ofNat IntKind.u16.bits valv)) (.int .u16)
      { regs := rv.toEnv, stack := [], mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts prog.globalEnv
      { regs := rv.toEnv, stack := [], mem := m, os := os } [] []
      ((CExpr.var "here").arrow "val") K := by
  have hcode_ok : StructLayoutOK prog.tags codeCTySchema := htags ▸ codeCTyLayoutOK
  rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_here, hrv_here]
  dsimp only [vcVarCont_some]
  simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨by decide, ?_⟩
  dsimp only [codeConstPtrTy, CTy.decay, CTy.unqual]
  rw [← fieldLayout?_unqual]
  dsimp only [CTy.unqual]
  rw [fieldLayout?_unqual]
  rw [StructLayoutOK.fieldLayout?_some hcode_ok (sty := codeCTy)
    (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl rfl]
  dsimp only
  exact StructAt.vc_read_match_by_mem hst_here (fd := ⟨"val", 2, .int .u16, 2, 2⟩)
    (by simp [codeCTySchema, codeSchema]) rfl rfl (by decide)
    (by intro _ h'; cases h') rfl hk

theorem codeSlotEntry_dist_props {isRoot : Bool} {count root op bits val : Nat}
    (h : CodeSlotEntryValid isRoot true count root op bits val) :
    1 ≤ bits ∧ bits ≤ 15 ∧ (if isRoot then bits ≤ root else root + bits ≤ 15) ∧
      ((op &&& 16 ≠ 0 ∧ (op &&& 15) ≤ 13 ∧ op &&& 64 = 0 ∧ 1 ≤ val ∧
          val + ((1 <<< (op &&& 15)) - 1) ≤ 32768) ∨
       (op &&& 16 = 0 ∧ op &&& 64 = 0 ∧ isRoot = true ∧ 1 ≤ op ∧ bits = root ∧
          op + root ≤ 15 ∧ 2 ^ root ≤ val ∧ val + (1 <<< op) ≤ count) ∨
       (op &&& 16 = 0 ∧ op &&& 64 ≠ 0)) := by
  rcases h with ⟨h1, h2, h3, hbody⟩
  refine ⟨h1, h2, h3, ?_⟩
  by_cases h16 : op &&& 16 ≠ 0
  · simp only [h16, ne_eq, not_false_eq_true, ↓reduceIte] at hbody
    exact Or.inl ⟨h16, hbody.1, hbody.2.1, hbody.2.2.1, hbody.2.2.2⟩
  · have h16z : op &&& 16 = 0 := Classical.not_not.mp h16
    simp only [h16z, ne_eq, not_true_eq_false, ↓reduceIte] at hbody
    by_cases h64 : op &&& 64 = 0
    · by_cases hop0 : op = 0
      · simp only [hop0, Nat.zero_and, not_true_eq_false, and_false, ↓reduceIte,
          Bool.true_eq_false, false_and, or_self] at hbody
      · simp only [h64, hop0, not_false_eq_true, and_self, ↓reduceIte] at hbody
        exact Or.inr (Or.inl ⟨h16z, h64, hbody.1, Nat.one_le_iff_ne_zero.mpr hop0,
          hbody.2.2.1, hbody.2.2.2.1, hbody.2.2.2.2.1, hbody.2.2.2.2.2⟩)
    · exact Or.inr (Or.inr ⟨h16z, h64⟩)

theorem codeSlotEntry_len_props {isRoot : Bool} {count root op bits val : Nat}
    (h : CodeSlotEntryValid isRoot false count root op bits val) :
    1 ≤ bits ∧ bits ≤ 15 ∧ (if isRoot then bits ≤ root else root + bits ≤ 15) ∧
      ((op = 0 ∧ val ≤ 258) ∨
       (op ≠ 0 ∧ op &&& 16 ≠ 0 ∧ (op &&& 15) ≤ 5 ∧ op &&& 64 = 0 ∧ 3 ≤ val ∧
          val + ((1 <<< (op &&& 15)) - 1) ≤ 258) ∨
       (op ≠ 0 ∧ op &&& 16 = 0 ∧ op &&& 64 = 0 ∧ isRoot = true ∧ 1 ≤ op ∧ bits = root ∧
          op + root ≤ 15 ∧ 2 ^ root ≤ val ∧ val + (1 <<< op) ≤ count) ∨
       (op ≠ 0 ∧ op &&& 16 = 0 ∧ op &&& 64 ≠ 0)) := by
  rcases h with ⟨h1, h2, h3, hbody⟩
  refine ⟨h1, h2, h3, ?_⟩
  by_cases hop0 : op = 0
  · subst hop0
    simp only [Nat.zero_and, ne_eq, not_true_eq_false, ↓reduceIte, and_false, true_and] at hbody
    rcases hbody with hlit | h64
    · exact Or.inl ⟨rfl, hlit⟩
    · exact False.elim h64
  · by_cases h16 : op &&& 16 ≠ 0
    · simp only [h16, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] at hbody
      exact Or.inr (Or.inl ⟨hop0, h16, hbody.1, hbody.2.1, hbody.2.2.1, hbody.2.2.2⟩)
    · have h16z : op &&& 16 = 0 := Classical.not_not.mp h16
      simp only [h16z, ne_eq, not_true_eq_false, ↓reduceIte] at hbody
      by_cases h64 : op &&& 64 = 0
      · simp only [h64, hop0, not_false_eq_true, and_self, ↓reduceIte] at hbody
        exact Or.inr (Or.inr (Or.inl ⟨hop0, h16z, h64, hbody.1,
          Nat.one_le_iff_ne_zero.mpr hop0, hbody.2.2.1, hbody.2.2.2.1,
          hbody.2.2.2.2.1, hbody.2.2.2.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hop0, h16z, h64⟩))

theorem inffastLoop64Meas_eq {prog : Prog} {s0 : SymState}
    (b : Loop64Base prog s0) {rv : InffastRegs} {inPos outPos bits hold8 : Nat}
    {m : Mem} {os : OSState}
    (hrv_agree : Loop64RegsAgree b rv inPos outPos bits hold8)
    (hin_le : inPos ≤ b.inCap) (hbits_lt : bits < 64) :
    inffastLoop64Meas ⟨rv.toEnv, [], m, os⟩ = 8 * (b.inCap - inPos) + bits := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  rcases hrv_agree with ⟨_, _, _, hrv_in, _, _, _, _, _, _, _, _, _, _, hrv_bits,
    _, _, _, _, _, hrv_last8, _⟩
  have h16_le : 16 ≤ b.inCap := by have := b.hin_16; omega
  have hlast8_nat : ptrOffNat (.ptr b.ib (Int64.ofNat (b.inCap - 16))) = b.inCap - 16 := by
    have := b.hinCap_lt63
    simp only [ptrOffNat, int64_ofNat_toInt (by omega : ((b.inCap - 16 : Nat) : Int) < 2 ^ 63)]
    rfl
  have hin_nat : ptrOffNat (.ptr b.ib (Int64.ofNat inPos)) = inPos := by
    have := b.hinCap_lt63
    simp only [ptrOffNat, int64_ofNat_toInt (by omega : (inPos : Int) < 2 ^ 63)]
    rfl
  have hbits_nat : u32ValNat (.int .u32 (BitVec.ofNat IntKind.u32.bits bits)) = bits := by
    simp only [u32ValNat, BitVec.toNat_ofNat, hu32_bits]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [inffastLoop64Meas, InffastRegs.lookup_last8, hrv_last8, InffastRegs.lookup_in, hrv_in,
    InffastRegs.lookup_bits, hrv_bits, hlast8_nat, hin_nat, hbits_nat]
  omega

theorem evalPtrAdd_codeTable_add {tags : TypeEnv} {m : Mem} {cBid : BlockId} {cOff : Int64}
    {root count i j : Nat} {isDist : Bool} {el : CTy}
    (htable : CodeTableValid tags m (.ptr cBid cOff) root count isDist)
    (hij : i + j ≤ count) (hel : el.unqual = codeCTy.unqual) :
    Sem.evalPtrAdd zlibPointerConfig tags m (.ptr cBid (Int64.ofInt (cOff.toInt + (i * 4 : Nat)))) el j =
      some (.ptr cBid (Int64.ofInt (cOff.toInt + ((i + j) * 4 : Nat)))) := by
  rcases htable with ⟨_, _, _, _, b, off, blk, hptr, hb, hin, _, _⟩
  cases hptr
  have h0_off : 0 ≤ cOff.toInt := (inBounds_iff.mp hin).1
  have hbound : cOff.toInt + 4 * (count : Int) ≤ blk.size := by
    have := (inBounds_iff.mp hin).2; omega
  have hlt63 := blk.sizeLt; rw [ptrDiffLimit_val] at hlt63
  have hi_off : (Int64.ofInt (cOff.toInt + (i * 4 : Nat))).toInt = cOff.toInt + (i * 4 : Nat) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz_el : sizeofTy tags el = 4 := by
    rw [← sizeofTy_unqual, hel, sizeofTy_unqual, sizeofTy_codeCTy]
  by_cases hkz : (j : Int) == 0 && zlibPointerConfig.allowAddZeroAny
  · have hj0 : j = 0 := by simp at hkz; exact hkz.1
    subst hj0
    have ha : zlibPointerConfig.allowAddZeroAny = true := by simpa using hkz
    simp [Sem.evalPtrAdd, ha]
  · have hkz_f : ((j : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hsz_el, bind, Option.bind, guard, Pure.pure]
    have hm4 : max (1 : Int) (↑(4 : Nat)) = 4 := rfl
    have hg1 : decide (0 ≤ (Int64.ofInt (cOff.toInt + (i * 4 : Nat))).toInt + (j : Int) * (4 : Int)) = true :=
      decide_eq_true (by omega)
    have hg2 : decide ((Int64.ofInt (cOff.toInt + (i * 4 : Nat))).toInt + (j : Int) * (4 : Int) ≤ (blk.size : Int)) = true :=
      decide_eq_true (by omega)
    rw [hm4, hg1, hg2]
    simp only [Bool.and_self, ↓reduceIte]
    refine congrArg (some ∘ Val.ptr cBid) (int64_eq_of_toInt_eq ?_)
    rw [int64_ofInt_toInt (by omega) (by omega), hi_off, int64_ofInt_toInt (by omega) (by omega)]
    omega

theorem applyBinary_codeConstPtr_add {tags : TypeEnv} {m : Mem} {cBid : BlockId} {cOff : Int64}
    {k2 : IntKind} {bv2 : BitVec k2.bits} {t2 : CTy} {v' : Val}
    (hk2 : k2.signed = false)
    (hadd : Sem.evalPtrAdd zlibPointerConfig tags m (.ptr cBid cOff) (.const_ codeCTy) bv2.toNat = some v') :
    Sem.applyBinary zlibPointerConfig tags m .add (.ptr cBid cOff) codeConstPtrTy (.int k2 bv2) t2 =
      some (v', codeConstPtrTy.unqual) := by
  have hptr : codeConstPtrTy.isPtr = true := rfl
  have hunq : codeConstPtrTy.unqual = .ptr (.const_ codeCTy) := rfl
  have hval : Sem.valAsInt? (.int k2 bv2) = some (k2, (bv2.toNat : Int)) := by
    simp [Sem.valAsInt?, hk2]
  unfold Sem.applyBinary
  simp only [hptr, Bool.true_or, ↓reduceIte, hunq, hval]
  rw [hadd]; rfl

theorem inffast_dodist8_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_dist : ContPost} {s0 : SymState}
    (b : Loop64Base prog s0)
    {m : Mem} {rv : InffastRegs}
    {inPos outPos bits hold8 len idx : Nat} {hereOff : Int64}
    (hm_next : s0.mem.nextBlock ≤ m.nextBlock)
    (hmut_ob : MemMutRange s0.mem m b.ob b.outOff0.toInt.toNat b.outCap)
    (hcb : CursorBuf m b.ob b.begPos outPos b.outCap)
    (_hin_ge : b.inOff0.toInt.toNat ≤ inPos) (hin_le : inPos ≤ b.inCap - 5)
    (hout_ge : b.outOff0.toInt.toNat ≤ outPos) (hout_le : outPos ≤ b.outCap - 273)
    (hlen_ge : 3 ≤ len) (hlen_le : len ≤ 258)
    (hbits_ge : (if idx < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits)
    (hbits_lt : bits < 64) (_hhold8_lt : hold8 < 2 ^ 64)
    (hidx_lt : idx < b.dcnt)
    (hhereOff : hereOff.toInt = b.dcOff.toInt + (idx * 4 : Nat))
    (hconserve : 8 * (inPos : Int) - (bits : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1)
    (hrv_agree : Loop64RegsAgree b rv inPos outPos bits hold8)
    (hrv_here : rv.here = .ptr b.dcBid hereOff)
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len))
    (hk_norm : ∀ (m' : Mem) (rv' : InffastRegs) (outPos' bits' hold8' : Nat),
      s0.mem.nextBlock ≤ m'.nextBlock →
      MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap → outPos < outPos' →
      8 ≤ bits' → bits' < 64 → hold8' < 2 ^ 64 →
      inPos - bits' / 8 ≤ b.inCap - 6 →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 2 →
      Loop64RegsAgree b rv' inPos outPos' bits' hold8' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_dist.normal { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_brk : ∀ (m' : Mem) (rv' : InffastRegs) (bits' hold8' : Nat) (strmVals' stateVals' : FieldVals),
      s0.mem.nextBlock ≤ m'.nextBlock →
      LocalEffect s0.mem m' s0.os s0.os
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
      8 ≤ bits' → bits' < 64 → hold8' < 2 ^ 64 →
      inPos - bits' / 8 ≤ b.inCap - 6 →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 2 →
      Loop64RegsAgree b rv' inPos outPos bits' hold8' →
      k_dist.onBreak { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_goto : ∀ (rv' : InffastRegs) (bits' hold8' idx' : Nat) (hereOff' : Int64),
      (if idx' < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.dcnt →
      hereOff'.toInt = b.dcOff.toInt + (idx' * 4 : Nat) →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 2 →
      Loop64RegsAgree b rv' inPos outPos bits' hold8' →
      rv'.here = .ptr b.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len) →
      inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_dist.onGoto "dodist8" { regs := rv'.toEnv, stack := [], mem := m, os := s0.os }) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      retTy k_dist { regs := rv.toEnv, stack := [], mem := m, os := s0.os }
      (AnnStmt.ofCStmtList inffastDodist8TailStmts) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu16_bits : IntKind.u16.bits = 16 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hdc : CodeTableValid prog.tags m b.dcodeVal b.distbits b.dcnt true :=
    codeTableValid_of_memMut_ne b.hdc0 b.hdcodeVal b.hdc_ne_ob hmut_ob
  have hdc_ptr : CodeTableValid prog.tags m (.ptr b.dcBid b.dcOff) b.distbits b.dcnt true :=
    b.hdcodeVal ▸ hdc
  obtain ⟨opv, bitsv, valv, hopv_lt, hbitsv_lt, hvalv_lt, hslot, hst_here⟩ :=
    hdc_ptr.elemStructAt b.htags hidx_lt
  have hhere_eq : hereOff = Int64.ofInt (b.dcOff.toInt + (idx * 4 : Nat)) :=
    hereOff_eq_of_toInt hdc_ptr hidx_lt hhereOff
  have hst_here' : StructAt prog.tags m b.dcBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))) :=
    hhere_eq ▸ hst_here
  obtain ⟨hbitsv_ge, hbitsv_le, hbitsv_root, hslot_cases⟩ := codeSlotEntry_dist_props hslot
  have hdb_le : b.distbits ≤ 15 := b.hdbits.2.1
  have hbits_sub_ok : bitsv ≤ bits := by
    by_cases hr : idx < 2 ^ b.distbits
    · simp only [hr, ↓reduceIte] at hbitsv_root hbits_ge; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_false] at hbitsv_root hbits_ge; omega
  rcases hrv_agree with ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg,
    hrv_end, hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits,
    hrv_lcode, hrv_dcode, hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  dsimp only [inffastDodist8TailStmts, AnnStmt.ofCStmtList, AnnStmt.ofCStmt,
    AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack, List.map]
  refine inffast_consume_here_bits_vc b.htags hbitsv_ge hbitsv_le hbits_sub_ok hbits_lt
    hopv_lt hvalv_lt hrv_here hrv_hold8 hrv_bits hst_here' ?_
  intro hold8' bits' hhold8'_lt hbits'_eq
  have hbits'_ge21 : 21 ≤ bits' := by
    by_cases hr : idx < 2 ^ b.distbits
    · simp only [hr, ↓reduceIte] at hbitsv_root hbits_ge; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_false] at hbitsv_root hbits_ge; omega
  -- `[4]` `if (op & 16) ... else if ((op & 64) == 0) ... else ...`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  have hopv_u32_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have h16_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16).toInt).toNat = 16 := rfl
  have h64_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat = 64 := rfl
  have hband16 : ((BitVec.ofNat IntKind.u32.bits opv &&&
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16).toInt).toNat) = opv &&& 16 := by
    rw [BitVec.toNat_and, hopv_u32_nat, h16_u32]
  rcases hslot_cases with
      ⟨h16_ne, hextra_le, _, hval_ge1, hval_bound⟩ |
      ⟨h16_eq, h64_eq, hisRoot, hopv_ge1, hbitsv_eq_root, hop_plus_root, h2r_le_val, hsub_cnt⟩ |
      ⟨h16_eq, h64_ne⟩
  · -- Case 1: `op & 16 != 0`
    constructor
    · intro _; rw [vcStmtGen_block_cons_mk]
      -- `[4.0]` `dist = (unsigned)(here->val);`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
      rw [InffastRegs.lookup_dist]; vc_unfold_to_loop
      refine vcExprR_here_val (rv := { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
          with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') }
          with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') })
        b.htags hrv_here hst_here' ?_
      vc_unfold
      rw [InffastRegs.lookup_dist]; vc_unfold
      have hvalv_u32 : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u16.bits valv).toNat : Int) =
          BitVec.ofNat IntKind.u32.bits valv := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hu16_bits, hu32_bits]
        rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        rfl
      rw [hvalv_u32]
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      rw [InffastRegs.set_dist]
      -- `[4.1]` `op &= 15;`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      have h15_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt).toNat = 15 := rfl
      have hband15 : (BitVec.ofNat IntKind.u32.bits opv &&&
          BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt) =
          BitVec.ofNat IntKind.u32.bits (opv &&& 15) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hopv_u32_nat, h15_u32, BitVec.toNat_ofNat, hu32_bits,
          Nat.mod_eq_of_lt (by omega)]
      rw [hband15]; vc_unfold
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      rw [InffastRegs.set_op]
      -- `[4.2]` `dist += (unsigned)hold8 & ((1U << op) - 1);`
      let op_e := opv &&& 15
      have hop_e_nat : (BitVec.ofNat IntKind.u32.bits op_e).toNat = op_e := by
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
      rw [InffastRegs.lookup_dist]; vc_unfold
      rw [InffastRegs.lookup_hold8]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      rw [hop_e_nat]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      vc_unfold
      simp only [Int.toNat_natCast]
      have h1shl : BitVec.ofInt IntKind.u32.bits 1 = BitVec.ofNat IntKind.u32.bits 1 := rfl
      have hshl_eq : (BitVec.ofNat IntKind.u32.bits 1 <<< op_e) =
          BitVec.ofNat IntKind.u32.bits (1 <<< op_e) := by
        apply BitVec.eq_of_toNat_eq
        have h1lt : 1 <<< op_e < 2 ^ 32 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hextra_le) (by decide)
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
          show (1 % 2 ^ 32) = 1 from rfl, Nat.mod_eq_of_lt h1lt]
      rw [h1shl, hshl_eq]
      have hextra_mask := bv_u32_cast_u64_bitAnd_shl1_sub1_eq (hold8 := hold8') (k := op_e) (by omega)
      let extra := (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold8').toNat : Int) &&&
        (BitVec.ofNat IntKind.u32.bits (1 <<< op_e) - BitVec.ofInt IntKind.u32.bits 1)).toNat
      have hextra_eq : extra = hold8' % 2 ^ op_e := hextra_mask
      have hextra_lt : extra < 2 ^ op_e := by rw [hextra_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hextra_bound : extra ≤ (1 <<< op_e) - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul] at *; omega
      let distv := valv + extra
      have hdistv_ge : 1 ≤ distv := by omega
      have hdistv_le : distv ≤ 32768 := by
        have hvb : valv + (2 ^ op_e - 1) ≤ 32768 := by
          dsimp only [op_e]; rw [Nat.shiftLeft_eq, Nat.one_mul] at hval_bound; exact hval_bound
        omega
      have hdist_add : BitVec.ofNat IntKind.u32.bits valv +
          (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold8').toNat : Int) &&&
            (BitVec.ofNat IntKind.u32.bits (1 <<< op_e) - BitVec.ofInt IntKind.u32.bits 1)) =
          BitVec.ofNat IntKind.u32.bits distv := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits]
        change (valv % 2 ^ 32 + extra) % 2 ^ 32 = distv % 2 ^ 32
        rw [Nat.mod_eq_of_lt (by omega : valv < 2 ^ 32)]
      rw [InffastRegs.lookup_dist]; vc_unfold
      rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hdist_add]; vc_unfold
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      rw [InffastRegs.set_dist]
      -- `[4.3]` `hold8 >>= op;`
      rw [InffastRegs.lookup_hold8]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      rw [InffastRegs.lookup_hold8]; vc_unfold
      rw [hop_e_nat]
      simp only [Int.toNat_natCast]
      let hold8'' := (BitVec.ofNat IntKind.u64.bits hold8' >>> op_e).toNat
      have hhold8''_lt : hold8'' < 2 ^ 64 := BitVec.isLt _
      have hhold8''_bv : (BitVec.ofNat IntKind.u64.bits hold8' >>> op_e) =
          BitVec.ofNat IntKind.u64.bits hold8'' := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hu64_bits, Nat.mod_eq_of_lt hhold8''_lt]; rfl
      rw [hhold8''_bv]
      refine ⟨⟨by omega, by omega⟩, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      rw [InffastRegs.set_hold8]
      -- `[4.4]` `bits -= op;`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_bits]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      rw [InffastRegs.lookup_bits]; vc_unfold
      let bits'' := bits' - op_e
      have hbits''_ge8 : 8 ≤ bits'' := by omega
      have hbits''_lt64 : bits'' < 64 := by omega
      have hbits''_sub : BitVec.ofNat IntKind.u32.bits bits' - BitVec.ofNat IntKind.u32.bits op_e =
          BitVec.ofNat IntKind.u32.bits bits'' := by
        have hrhs : (BitVec.ofNat IntKind.u32.bits bits'').toNat = bits'' := by
          rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
        have hb'_nat : (BitVec.ofNat IntKind.u32.bits bits').toNat = bits' := by
          rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hb'_nat, hop_e_nat, hrhs, hu32_bits,
          show 2 ^ 32 - op_e + bits' = 2 ^ 32 + bits'' by dsimp [bits'']; omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hbits''_sub]
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      rw [InffastRegs.set_bits]
      -- `[4.5]` `op = (unsigned)(out - beg);`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      rw [InffastRegs.lookup_out, hrv_out]; vc_unfold
      rw [InffastRegs.lookup_beg, hrv_beg]; vc_unfold
      have hcb' : CursorBuf m b.ob b.begPos outPos b.outCap := hcb
      have hop_diff := hcb.evalPtrDiff (cfg := zlibPointerConfig) (tags := prog.tags)
        (el := .int .u8) (p1 := outPos) (p2 := b.begPos)
        (int64_ofNat_toInt (by have := b.houtCap_lt63; omega))
        (int64_ofNat_toInt (by have := b.houtCap_lt63; have := b.hbeg_le; omega))
        (by omega) (by have := b.hbeg_le; omega) rfl
      rw [vcBinary_ptr_ptr_sub]
      simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, Bool.and_self, ↓reduceIte]
      rw [hop_diff]
      dsimp only [Option.map_some]
      vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      have hop_u32_diff : BitVec.ofInt IntKind.u32.bits
          (BitVec.ofInt IntKind.i64.bits (↑outPos - ↑b.begPos)).toInt =
          BitVec.ofNat IntKind.u32.bits (outPos - b.begPos) := by
        apply BitVec.eq_of_toNat_eq
        have hbeg_le_out : b.begPos ≤ outPos := by have := b.hbeg_le; omega
        have hdiff_64 : (BitVec.ofInt IntKind.i64.bits ((outPos : Int) - (b.begPos : Int))).toInt =
            (outPos : Int) - (b.begPos : Int) := by
          have := b.houtCap_lt63; exact int64_ofInt_toInt (by omega) (by omega)
        have hdiff_u32 : outPos - b.begPos < 2 ^ 32 := by
          have := b.houtCap_diff; have := b.hstart_u32; omega
        rw [hdiff_64, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hu32_bits,
          Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt hdiff_u32]
        omega
      rw [hop_u32_diff]
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      rw [InffastRegs.set_op]
      -- `[4.6]` `inffastCopyWin64Stmt`
      rw [← hrv_out, ← hrv_beg]
      let rv1 : InffastRegs :=
        { { { { rv with dist := .int .u32 (BitVec.ofNat IntKind.u32.bits distv) }
            with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8'') }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits'') }
            with op := .int .u32 (BitVec.ofNat IntKind.u32.bits (outPos - b.begPos)) }
      refine inflate_fast_copy_window64_vc (rv := rv1) h userExt b hm_next b.hstrm0.lt_nextBlock
        b.hout0_buf.lt_nextBlock b.hstate0.lt_nextBlock hmut_ob hcb' hout_ge (by omega) hlen_le
        hdistv_ge hdistv_le (by have := b.hout_275; omega) hrv_strm hrv_state hrv_out hrv_wsize
        hrv_whave hrv_wnext hrv_window hrv_len rfl rfl ?_ ?_
      · intro m' op' len' from' hcb'' hmut''
        let rv' : InffastRegs :=
          { { { { rv1 with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
              with fromPtr := from' }
              with outPtr := .ptr b.ob (Int64.ofNat (outPos + len)) }
        have hrv'_agree : Loop64RegsAgree b rv' inPos (outPos + len) bits'' hold8'' :=
          ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, rfl, hrv_beg, hrv_end, hrv_wsize,
            hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
            hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
        have hmeas' : inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < 8 * (b.inCap - inPos) + bits := by
          rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits''_lt64]; omega
        dsimp only
        rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
        have hmut''_wide : MemMutRange m m' b.ob b.outOff0.toInt.toNat b.outCap :=
          ⟨hmut''.1, hmut''.2.1, fun blk hb =>
            let ⟨blk', hb', hm, hby⟩ := hmut''.2.2 blk hb
            ⟨blk', hb', hm, fun i hi => hby i (hi.elim (fun h => Or.inl (by omega)) Or.inr)⟩⟩
        exact hk_norm m' rv' (outPos + len) bits'' hold8'' (Nat.le_trans hm_next hmut''.1)
          (hmut_ob.trans hmut''_wide) hcb'' (by omega) (by have := b.hout_275; omega) (by omega)
          hbits''_ge8 hbits''_lt64 hhold8''_lt (by omega) (by omega) hrv'_agree hmeas'
      · intro m' strmVals' stateVals' op_brk hm_next' heff' hstrm' hstrm_state' hstate' hstate_mode'
          hstate_sane' hmsg' hcb'' hobq
        let rv' : InffastRegs := { rv1 with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op_brk) }
        have hrv'_agree : Loop64RegsAgree b rv' inPos outPos bits'' hold8'' :=
          ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
            hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
            hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
        dsimp only
        rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
        exact hk_brk m' rv' bits'' hold8'' strmVals' stateVals' hm_next' heff' hstrm' hstrm_state'
          hstate' hstate_mode' hstate_sane' hmsg' hcb'' hobq hbits''_ge8 hbits''_lt64 hhold8''_lt
          (by omega) (by omega) hrv'_agree
    · intro h0; exfalso; apply h0; intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_and, hopv_u32_nat] at this
      exact h16_ne this
  · -- Case 2: `op & 16 == 0 ∧ op & 64 == 0` -> subtable `goto dodist8`
    constructor
    · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hopv_u32_nat]; exact h16_eq
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      have hband64_nat :
          ((BitVec.ofNat IntKind.u32.bits opv &&&
              BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat : Int) = 0 := by
        rw [BitVec.toNat_and, hopv_u32_nat, h64_u32, h64_eq]; rfl
      constructor
      · intro _; rw [vcStmtGen_block_cons_mk]
        -- `[0]` `here = (dcode + here->val) + (hold8 & ((1U << op) - 1));`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
        rw [InffastRegs.lookup_here]; vc_unfold_to_loop
        rw [InffastRegs.lookup_dcode, hrv_dcode, b.hdcodeVal]; vc_unfold_to_loop
        refine vcExprR_here_val (rv := { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
            with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }
            with dcode := .ptr b.dcBid b.dcOff })
          b.htags hrv_here hst_here' ?_
        vc_unfold
        have hadd1 : Sem.applyBinary zlibPointerConfig prog.tags m .add
            (.ptr b.dcBid b.dcOff) codeConstPtrTy
            (.int .u16 (BitVec.ofNat IntKind.u16.bits valv)) (.int .u16) =
            some (.ptr b.dcBid (Int64.ofInt (b.dcOff.toInt + (valv * 4 : Nat))),
              codeConstPtrTy.unqual) := by
          refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
          have hvn : (BitVec.ofNat IntKind.u16.bits valv).toNat = valv := by
            rw [BitVec.toNat_ofNat, hu16_bits, Nat.mod_eq_of_lt (by omega)]
          rw [hvn]
          have hvalv_le_dcnt : valv ≤ b.dcnt := by
            rw [Nat.shiftLeft_eq, Nat.one_mul] at hsub_cnt
            have := Nat.one_le_pow opv 2 (by decide); omega
          exact evalPtrAdd_codeTable hdc_ptr hvalv_le_dcnt rfl
        rw [hadd1]; vc_unfold
        rw [InffastRegs.lookup_hold8]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        have hopv_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := hopv_u32_nat
        rw [hopv_nat]
        have hopv_le14 : opv ≤ 14 := by have := b.hdbits.1; omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        vc_unfold
        simp only [Int.toNat_natCast]
        have h1shl : BitVec.ofInt IntKind.u32.bits 1 = BitVec.ofNat IntKind.u32.bits 1 := rfl
        have hshl_eq : (BitVec.ofNat IntKind.u32.bits 1 <<< opv) =
            BitVec.ofNat IntKind.u32.bits (1 <<< opv) := by
          apply BitVec.eq_of_toNat_eq
          have h1lt : 1 <<< opv < 2 ^ 32 := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : opv ≤ 15)) (by decide)
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
            show (1 % 2 ^ 32) = 1 from rfl, Nat.mod_eq_of_lt h1lt]
        rw [h1shl, hshl_eq]
        let extraBv := BitVec.ofNat IntKind.u64.bits hold8' &&&
          BitVec.ofInt IntKind.u64.bits
            ((BitVec.ofNat IntKind.u32.bits (1 <<< opv) - BitVec.ofInt IntKind.u32.bits 1).toNat : Int)
        have hextra_nat : extraBv.toNat = hold8' % 2 ^ opv :=
          bv_u64_bitAnd_shl1_sub1_eq (hold8 := hold8') (k := opv) (by omega)
        have hextra_lt : extraBv.toNat < 1 <<< opv := by
          rw [hextra_nat, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
        let idx' := valv + extraBv.toNat
        have hidx'_lt : idx' < b.dcnt := by omega
        let hereOff' := Int64.ofInt (b.dcOff.toInt + (idx' * 4 : Nat))
        have hadd2 : Sem.applyBinary zlibPointerConfig prog.tags m .add
            (.ptr b.dcBid (Int64.ofInt (b.dcOff.toInt + (valv * 4 : Nat))))
            codeConstPtrTy (.int .u64 extraBv) (.int .u64) =
            some (.ptr b.dcBid hereOff', codeConstPtrTy.unqual) := by
          refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
          exact evalPtrAdd_codeTable_add hdc_ptr (by omega) rfl
        rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hadd2]; vc_unfold
        rw [InffastRegs.lookup_here]; vc_unfold
        refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro bv' rfl
        rw [InffastRegs.set_here]
        -- `[1]` `goto dodist8;`
        rw [vcStmtListGen_singleton_mk, vcStmtGen_gotoStmt_mk]
        let rv' : InffastRegs :=
          { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
              with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') }
              with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }
              with here := .ptr b.dcBid hereOff' }
        have hrv'_agree : Loop64RegsAgree b rv' inPos outPos bits' hold8' :=
          ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
            hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
            hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
        have hhereOff'_toInt : hereOff'.toInt = b.dcOff.toInt + (idx' * 4 : Nat) := by
          rcases hdc_ptr with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩; cases hptr
          have h0 := (inBounds_iff.mp hin).1
          have hbnd := (inBounds_iff.mp hin).2
          have h63 := blk.sizeLt; rw [ptrDiffLimit_val] at h63
          exact int64_ofInt_toInt (by omega) (by omega)
        have hidx_root : idx < 2 ^ b.distbits := of_decide_eq_true hisRoot
        have hbits_ge36 : 36 ≤ bits := by
          simp only [hidx_root, ↓reduceIte] at hbits_ge; exact hbits_ge
        have hnot_root' : ¬ idx' < 2 ^ b.distbits := by omega
        have hbits'_root : (if idx' < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits' := by
          simp only [hnot_root', ↓reduceIte]; omega
        have hmeas' : inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits := by
          rw [inffastLoop64Meas_eq b hrv'_agree (by omega) (by omega)]; omega
        dsimp only
        rw [← b.hdcodeVal, ← hrv_dcode]
        rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
        exact hk_goto rv' bits' hold8' idx' hereOff' hbits'_root (by omega) hhold8'_lt hidx'_lt
          hhereOff'_toInt (by omega) hrv'_agree rfl hrv_len hmeas'
      · intro h0; exfalso; rw [hband64_nat] at h0; exact h0 (by decide)
  · -- Case 3: `op & 16 == 0 ∧ op & 64 != 0` -> `BAD`
    constructor
    · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hopv_u32_nat]; exact h16_eq
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      have hband64_pos :
          (BitVec.ofNat IntKind.u32.bits opv &&&
              BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat ≠ 0 := by
        rw [BitVec.toNat_and, hopv_u32_nat, h64_u32]; exact h64_ne
      have hband64_iff :
          (((BitVec.ofNat IntKind.u32.bits opv &&&
              BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat : Int) ==
            ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
        have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
        rw [h0_nat, beq_eq_false_iff_ne]; intro heq; apply hband64_pos; omega
      constructor
      · intro h0; exfalso; rw [hband64_iff] at h0; exact h0 (by decide)
      · intro _
        rw [vcStmtGen_block_cons_mk]
        have hob0_some : (s0.mem.blocks b.ob).isSome = true := by
          rcases b.hout0_buf with ⟨blk, hb, _⟩; simp [hb]
        let rv' : InffastRegs :=
          { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
              with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') }
              with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }
        have hrv'_agree : Loop64RegsAgree b rv' inPos outPos bits' hold8' :=
          ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
            hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
            hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
        refine inffast_msg_bad_vc h (rv := rv') (str := "invalid distance code") (by decide) (by decide)
          hm_next b.hstrm0.lt_nextBlock b.hout0_buf.lt_nextBlock b.hstate0.lt_nextBlock
          b.hsb_st b.hob_sb.symm b.hob_st.symm hob0_some hmut_ob hcb
          b.hstrm0 b.hstrm0_state b.hstate0 b.hstate0_sane hrv_strm hrv_state ?_
        intro m' strmVals' stateVals' hm_next' heff' hstrm' hstrm_state' hstate' hstate_mode'
          hstate_sane' hmsg' hcb' hpres'
        dsimp only; simp only [List.length_nil]
        rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
        exact hk_brk m' rv' bits' hold8' strmVals' stateVals' hm_next' heff' hstrm' hstrm_state'
          hstate' hstate_mode' hstate_sane' hmsg' hcb'
          (hpres' b.ob b.hob_sb b.hob_st (by rcases hcb with ⟨blk, hb, _⟩; simp [hb])) (by omega) (by omega) hhold8'_lt
          (by omega) (by omega) hrv'_agree

theorem vcStmtListGen_cons_nonempty {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {hd : AnnStmt} {tl' : List AnnStmt} (hne : tl' ≠ []) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl') =
      vcStmtGen strict prog cfg contracts baseEnv retTy
        { k with
          normal := fun s1 => vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 tl'
          onGoto := fun lbl s1 =>
            match hgt : AnnStmt.findGotoAnnList lbl tl' with
            | some (tgt, fs) =>
              have _hlt : sizeOf tgt + AnnStmt.framesSize fs < sizeOf tl' :=
                AnnStmt.findGotoAnnList_sizeOf_lt hgt
              vcStmtGen strict prog cfg contracts baseEnv retTy
                (vcFramesCont strict prog cfg contracts baseEnv retTy k s1 fs) s1 tgt
            | none =>
              AnnStmt.annHasLabelList lbl tl' = false ∧ k.onGoto lbl s1 }
        s hd := by
  cases tl' with
  | nil => exact absurd rfl hne
  | cons hd2 tl => rcases s with ⟨r, stk, m, os⟩; exact vcStmtListGen_cons_mk

def inffastDolen8Op16Stmts : List CStmt :=
  [ .expr (.assign .eq (.var "len") (.cast (.int .u32) (.paren (.arrow (.var "here") "val")))),
    .expr (.assign .andEq (.var "op") (.lit 15)),
    .expr (.assign .addEq (.var "len")
      (.binary .bitAnd (.cast (.int .u32) (.var "hold8"))
        (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.var "op"))) (.lit 1))))),
    .expr (.assign .shrEq (.var "hold8") (.var "op")),
    .expr (.assign .subEq (.var "bits") (.var "op")),
    .expr (.assign .eq (.var "here")
      (.binary .add (.var "dcode") (.paren (.binary .bitAnd (.var "hold8") (.var "dmask"))))),
    .labelStmt "dodist8" .nop ] ++ inffastDodist8TailStmts

theorem inffast_dolen8_op16_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_len : ContPost} {s0 : SymState}
    (b : Loop64Base prog s0)
    {m : Mem} {rv : InffastRegs}
    {inPos outPos bits bits' hold8' opv bitsv valv : Nat} {hereOff : Int64}
    (hm_next : s0.mem.nextBlock ≤ m.nextBlock)
    (hmut_ob : MemMutRange s0.mem m b.ob b.outOff0.toInt.toNat b.outCap)
    (hcb : CursorBuf m b.ob b.begPos outPos b.outCap)
    (hin_ge : b.inOff0.toInt.toNat ≤ inPos) (hin_le : inPos ≤ b.inCap - 5)
    (hout_ge : b.outOff0.toInt.toNat ≤ outPos) (hout_le : outPos ≤ b.outCap - 273)
    (_hbits_lt : bits < 64)
    (hbits'_ge41 : 41 ≤ bits') (hbits'_lt : bits' < 64) (_hhold8'_lt : hold8' < 2 ^ 64)
    (hopv_lt : opv < 256) (hvalv_lt : valv < 65536)
    (hextra_le : opv &&& 15 ≤ 5) (hval_ge3 : 3 ≤ valv)
    (hval_bound : valv + (2 ^ (opv &&& 15) - 1) ≤ 258)
    (hconserve : 8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1)
    (hmeas_le : bits' ≤ bits)
    (hrv_agree : Loop64RegsAgree b rv inPos outPos bits' hold8')
    (hrv_here : rv.here = .ptr b.lcBid hereOff)
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv))
    (hst_here : StructAt prog.tags m b.lcBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))))
    (hk_norm : ∀ (m' : Mem) (rv' : InffastRegs) (outPos' bits'' hold8'' : Nat),
      s0.mem.nextBlock ≤ m'.nextBlock →
      MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap → outPos < outPos' →
      8 ≤ bits'' → bits'' < 64 → hold8'' < 2 ^ 64 →
      inPos - bits'' / 8 ≤ b.inCap - 6 →
      8 * (inPos : Int) - (bits'' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos' bits'' hold8'' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_len.normal { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_brk : ∀ (m' : Mem) (rv' : InffastRegs) (bits'' hold8'' mode' : Nat) (strmVals' stateVals' : FieldVals),
      s0.mem.nextBlock ≤ m'.nextBlock →
      LocalEffect s0.mem m' s0.os s0.os
        (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' b.sb b.soff zStreamSchema true strmVals' →
      strmVals' "state" = some (.ptr b.stBid 0) →
      StructAt prog.tags m' b.stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 mode')) →
      (mode' = 16191 ∨ mode' = 16209) →
      ((mode' = 16209 →
        ∃ msg bmsg, strmVals' "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
          bmsg ≠ b.ob ∧ bmsg ≠ b.sb ∧ bmsg ≠ b.stBid ∧ CString m' msg ∧
          ∃ blk, m'.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ s0.mem.nextBlock ≤ bmsg) ∧
        (mode' ≠ 16209 → m'.blocks b.sb = s0.mem.blocks b.sb)) →
      stateVals' "sane" = some (.int .i32 1) →
      CursorBuf m' b.ob b.begPos outPos b.outCap → m'.blocks b.ob = m.blocks b.ob →
      8 ≤ bits'' → bits'' < 64 → hold8'' < 2 ^ 64 →
      inPos - bits'' / 8 ≤ b.inCap - 6 →
      8 * (inPos : Int) - (bits'' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos bits'' hold8'' →
      k_len.onBreak { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_goto_dist : ∀ (rv' : InffastRegs) (bits'' hold8'' len' idx' : Nat) (hereOff' : Int64),
      3 ≤ len' → len' ≤ 258 →
      (if idx' < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits'' →
      bits'' < 64 → hold8'' < 2 ^ 64 →
      idx' < b.dcnt →
      hereOff'.toInt = b.dcOff.toInt + (idx' * 4 : Nat) →
      8 * (inPos : Int) - (bits'' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos bits'' hold8'' →
      rv'.here = .ptr b.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len') →
      inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_len.onGoto "dodist8" { regs := rv'.toEnv, stack := [], mem := m, os := s0.os }) :
    vcStmtGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      retTy k_len { regs := rv.toEnv, stack := [], mem := m, os := s0.os }
      (.block (AnnStmt.ofCStmtListWithStack [] inffastDolen8Op16Stmts)) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu16_bits : IntKind.u16.bits = 16 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hopv_u32_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  rcases hrv_agree with ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg,
    hrv_end, hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits,
    hrv_lcode, hrv_dcode, hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  dsimp only [inffastDolen8Op16Stmts]
  simp only [List.cons_append, List.nil_append, AnnStmt.ofCStmtListWithStack,
    AnnStmt.ofCStmtWithStack]
  rw [vcStmtGen_block_cons_mk]
  -- `[0]` `len = (unsigned)(here->val);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
  rw [InffastRegs.lookup_len]; vc_unfold_to_loop
  refine vcExprR_here_val (rv := rv) b.htags hrv_here hst_here ?_
  vc_unfold
  rw [InffastRegs.lookup_len]; vc_unfold
  have hvalv_u32 : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u16.bits valv).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits valv := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hu16_bits, hu32_bits]
    rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hvalv_u32]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_len]
  -- `[1]` `op &= 15;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [hrv_op]; vc_unfold
  have h15_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt).toNat = 15 := rfl
  have hband15 : (BitVec.ofNat IntKind.u32.bits opv &&&
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt) =
      BitVec.ofNat IntKind.u32.bits (opv &&& 15) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hopv_u32_nat, h15_u32, BitVec.toNat_ofNat, hu32_bits,
      Nat.mod_eq_of_lt (by omega)]
  rw [hband15]; vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_op]
  -- `[2]` `len += (unsigned)hold8 & ((1U << op) - 1);`
  let op_e := opv &&& 15
  have hop_e_nat : (BitVec.ofNat IntKind.u32.bits op_e).toNat = op_e := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  rw [InffastRegs.lookup_len]; vc_unfold
  rw [InffastRegs.lookup_hold8, hrv_hold8]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [hop_e_nat]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  vc_unfold; simp only [Int.toNat_natCast]
  have h1shl : BitVec.ofInt IntKind.u32.bits 1 = BitVec.ofNat IntKind.u32.bits 1 := rfl
  have hshl_eq : (BitVec.ofNat IntKind.u32.bits 1 <<< op_e) =
      BitVec.ofNat IntKind.u32.bits (1 <<< op_e) := by
    apply BitVec.eq_of_toNat_eq
    have h1lt : 1 <<< op_e < 2 ^ 32 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hextra_le) (by decide)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
      show (1 % 2 ^ 32) = 1 from rfl, Nat.mod_eq_of_lt h1lt]
  rw [h1shl, hshl_eq]
  have hextra_mask := bv_u32_cast_u64_bitAnd_shl1_sub1_eq (hold8 := hold8') (k := op_e) (by omega)
  let extra := (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold8').toNat : Int) &&&
    (BitVec.ofNat IntKind.u32.bits (1 <<< op_e) - BitVec.ofInt IntKind.u32.bits 1)).toNat
  have hextra_eq : extra = hold8' % 2 ^ op_e := hextra_mask
  have hextra_lt : extra < 2 ^ op_e := by rw [hextra_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hextra_bound : extra ≤ (1 <<< op_e) - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul] at *; omega
  let lenv := valv + extra
  have hlenv_ge : 3 ≤ lenv := by omega
  have hlenv_le : lenv ≤ 258 := by
    have hvb : valv + (2 ^ op_e - 1) ≤ 258 := by
      dsimp only [op_e]; exact hval_bound
    omega
  have hlen_add : BitVec.ofNat IntKind.u32.bits valv +
      (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold8').toNat : Int) &&&
        (BitVec.ofNat IntKind.u32.bits (1 <<< op_e) - BitVec.ofInt IntKind.u32.bits 1)) =
      BitVec.ofNat IntKind.u32.bits lenv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits]
    change (valv % 2 ^ 32 + extra) % 2 ^ 32 = lenv % 2 ^ 32
    rw [Nat.mod_eq_of_lt (by omega : valv < 2 ^ 32)]
  rw [InffastRegs.lookup_len]; vc_unfold
  rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hlen_add]; vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_len]
  -- `[3]` `hold8 >>= op;`
  rw [InffastRegs.lookup_hold8]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [InffastRegs.lookup_hold8]; vc_unfold
  rw [hop_e_nat]; simp only [Int.toNat_natCast]
  let hold8'' := (BitVec.ofNat IntKind.u64.bits hold8' >>> op_e).toNat
  have hhold8''_lt : hold8'' < 2 ^ 64 := BitVec.isLt _
  have hhold8''_bv : (BitVec.ofNat IntKind.u64.bits hold8' >>> op_e) =
      BitVec.ofNat IntKind.u64.bits hold8'' := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hu64_bits, Nat.mod_eq_of_lt hhold8''_lt]; rfl
  rw [hhold8''_bv]
  refine ⟨⟨by omega, by omega⟩, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_hold8]
  -- `[4]` `bits -= op;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [InffastRegs.lookup_bits]; vc_unfold
  let bits'' := bits' - op_e
  have hbits''_ge36 : 36 ≤ bits'' := by omega
  have hbits''_lt64 : bits'' < 64 := by omega
  have hbits''_sub : BitVec.ofNat IntKind.u32.bits bits' - BitVec.ofNat IntKind.u32.bits op_e =
      BitVec.ofNat IntKind.u32.bits bits'' := by
    have hrhs : (BitVec.ofNat IntKind.u32.bits bits'').toNat = bits'' := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    have hb'_nat : (BitVec.ofNat IntKind.u32.bits bits').toNat = bits' := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hb'_nat, hop_e_nat, hrhs, hu32_bits,
      show 2 ^ 32 - op_e + bits' = 2 ^ 32 + bits'' by dsimp [bits'']; omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hbits''_sub]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_bits]
  -- `[5]` `here = dcode + (hold8 & dmask);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_here]; vc_unfold
  rw [InffastRegs.lookup_dcode, hrv_dcode, b.hdcodeVal]; vc_unfold
  rw [InffastRegs.lookup_hold8]; vc_unfold
  have hdmask_u32 : b.distmask =
      BitVec.ofNat IntKind.u32.bits (2 ^ b.distbits - 1) := b.hdmask
  rw [InffastRegs.lookup_dmask, hrv_dmask, hdmask_u32]; vc_unfold
  let dmBv := BitVec.ofNat IntKind.u64.bits hold8'' &&&
    BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat IntKind.u32.bits (2 ^ b.distbits - 1)).toNat : Int)
  have hdm_nat : dmBv.toNat = hold8'' % 2 ^ b.distbits :=
    bv_u64_bitAnd_u32_mask_eq b.hdbits.2.1
  have hdm_lt_root : dmBv.toNat < 2 ^ b.distbits := by
    rw [hdm_nat]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  let idx_d := dmBv.toNat
  have hidx_d_lt : idx_d < b.dcnt := by have := b.hdbits.2.2; omega
  let dHereOff := Int64.ofInt (b.dcOff.toInt + (idx_d * 4 : Nat))
  have hdc : CodeTableValid prog.tags m b.dcodeVal b.distbits b.dcnt true :=
    codeTableValid_of_memMut_ne b.hdc0 b.hdcodeVal b.hdc_ne_ob hmut_ob
  have hdc_ptr : CodeTableValid prog.tags m (.ptr b.dcBid b.dcOff) b.distbits b.dcnt true :=
    b.hdcodeVal ▸ hdc
  have hadd_d : Sem.applyBinary zlibPointerConfig prog.tags m .add
      (.ptr b.dcBid b.dcOff) codeConstPtrTy (.int .u64 dmBv) (.int .u64) =
      some (.ptr b.dcBid dHereOff, codeConstPtrTy.unqual) := by
    refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
    exact evalPtrAdd_codeTable hdc_ptr (by omega) rfl
  rw [hadd_d]; vc_unfold
  rw [InffastRegs.lookup_here]; vc_unfold
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_here]
  -- `[6]` `.labelStmt "dodist8" .nop`
  dsimp only
  rw [vcStmtListGen_cons_nonempty (by dsimp [AnnStmt.ofCStmtListWithStack, inffastDodist8TailStmts]; exact List.cons_ne_nil _ _),
    vcStmtGen_labelStmt_mk, vcStmtGen_nop_mk]
  -- `[7..]` `inffastDodist8TailStmts`
  dsimp only
  rw [← b.hdcodeVal, ← hrv_dcode, ← hdmask_u32, ← hrv_dmask]
  let rv1 : InffastRegs :=
    { { { { { rv with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
        with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op_e) }
        with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8'') }
        with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits'') }
        with here := .ptr b.dcBid dHereOff }
  have hrv1_agree : Loop64RegsAgree b rv1 inPos outPos bits'' hold8'' :=
    ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
      hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
      hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
  have hdHereOff_toInt : dHereOff.toInt = b.dcOff.toInt + (idx_d * 4 : Nat) := by
    rcases hdc_ptr with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩; cases hptr
    have h0 := (inBounds_iff.mp hin).1; have hbnd := (inBounds_iff.mp hin).2
    have h63 := blk.sizeLt; rw [ptrDiffLimit_val] at h63
    exact int64_ofInt_toInt (by omega) (by omega)
  have hbits_d_root : (if idx_d < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits'' := by
    dsimp only [idx_d]; simp only [hdm_lt_root, ↓reduceIte]; omega
  refine inffast_dodist8_vc h userExt b (rv := rv1) hm_next hmut_ob hcb hin_ge hin_le
    hout_ge hout_le hlenv_ge hlenv_le hbits_d_root hbits''_lt64 hhold8''_lt hidx_d_lt
    hdHereOff_toInt (by omega) hrv1_agree rfl rfl ?_ ?_ ?_
  · intro m' rv' outPos' bits''' hold8''' hm_next' hmut_ob' hcb'' hout_ge' hout_le' hlt'
      hbits'''_ge8 hbits'''_lt64 hhold8'''_lt hin_cap' hconserve' hrv'_agree hmeas''
    dsimp only
    rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
    have hmeas_lt : inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < 8 * (b.inCap - inPos) + bits := by
      rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'''_lt64] at hmeas'' ⊢; omega
    exact hk_norm m' rv' outPos' bits''' hold8''' hm_next' hmut_ob' hcb'' hout_ge' hout_le' hlt'
      hbits'''_ge8 hbits'''_lt64 hhold8'''_lt hin_cap' (by omega) hrv'_agree hmeas_lt
  · intro m' rv' bits''' hold8''' strmVals' stateVals' hm_next' heff' hstrm' hstrm_state'
      hstate' hstate_mode' hstate_sane' hmsg' hcb'' hobq hbits'''_ge8 hbits'''_lt64 hhold8'''_lt
      hin_cap' hconserve' hrv'_agree
    dsimp only
    rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
    exact hk_brk m' rv' bits''' hold8''' 16209 strmVals' stateVals' hm_next' heff' hstrm'
      hstrm_state' hstate' hstate_mode' (Or.inr rfl) ⟨fun _ => hmsg', fun hne => False.elim (hne rfl)⟩ hstate_sane' hcb'' hobq
      hbits'''_ge8 hbits'''_lt64 hhold8'''_lt hin_cap' (by omega) hrv'_agree
  · intro rv' bits''' hold8''' idx_d' hereOff_d' hbits'''_root hbits'''_lt64 hhold8'''_lt
      hidx_d'_lt hhereOff_d'_toInt hconserve' hrv'_agree hrv'_here hrv'_len hmeas''
    dsimp only
    rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
    have hmeas_lt : inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits := by
      rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'''_lt64] at hmeas'' ⊢; omega
    exact hk_goto_dist rv' bits''' hold8''' lenv idx_d' hereOff_d' (by omega) (by omega)
      hbits'''_root hbits'''_lt64 hhold8'''_lt hidx_d'_lt hhereOff_d'_toInt (by omega)
      hrv'_agree hrv'_here hrv'_len hmeas_lt

theorem inffast_dolen8_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_len : ContPost} {s0 : SymState}
    (b : Loop64Base prog s0)
    {m : Mem} {rv : InffastRegs}
    {inPos outPos bits hold8 idx : Nat} {hereOff : Int64}
    (hm_next : s0.mem.nextBlock ≤ m.nextBlock)
    (hmut_ob : MemMutRange s0.mem m b.ob b.outOff0.toInt.toNat b.outCap)
    (hcb : CursorBuf m b.ob b.begPos outPos b.outCap)
    (hin_ge : b.inOff0.toInt.toNat ≤ inPos) (hin_le : inPos ≤ b.inCap - 5)
    (hout_ge : b.outOff0.toInt.toNat ≤ outPos) (hout_le : outPos ≤ b.outCap - 273)
    (hbits_ge : (if idx < 2 ^ b.lenbits then 56 else 56 - b.lenbits) ≤ bits)
    (hbits_lt : bits < 64) (_hhold8_lt : hold8 < 2 ^ 64)
    (hidx_lt : idx < b.lcnt)
    (hhereOff : hereOff.toInt = b.lcOff.toInt + (idx * 4 : Nat))
    (hconserve : 8 * (inPos : Int) - (bits : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int))
    (hrv_agree : Loop64RegsAgree b rv inPos outPos bits hold8)
    (hrv_here : rv.here = .ptr b.lcBid hereOff)
    (hk_norm : ∀ (m' : Mem) (rv' : InffastRegs) (outPos' bits' hold8' : Nat),
      s0.mem.nextBlock ≤ m'.nextBlock →
      MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap → outPos < outPos' →
      8 ≤ bits' → bits' < 64 → hold8' < 2 ^ 64 →
      inPos - bits' / 8 ≤ b.inCap - 6 →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos' bits' hold8' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_len.normal { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_brk : ∀ (m' : Mem) (rv' : InffastRegs) (bits' hold8' mode' : Nat) (strmVals' stateVals' : FieldVals),
      s0.mem.nextBlock ≤ m'.nextBlock →
      LocalEffect s0.mem m' s0.os s0.os
        (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' b.sb b.soff zStreamSchema true strmVals' →
      strmVals' "state" = some (.ptr b.stBid 0) →
      StructAt prog.tags m' b.stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 mode')) →
      (mode' = 16191 ∨ mode' = 16209) →
      ((mode' = 16209 →
        ∃ msg bmsg, strmVals' "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
          bmsg ≠ b.ob ∧ bmsg ≠ b.sb ∧ bmsg ≠ b.stBid ∧ CString m' msg ∧
          ∃ blk, m'.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ s0.mem.nextBlock ≤ bmsg) ∧
        (mode' ≠ 16209 → m'.blocks b.sb = s0.mem.blocks b.sb)) →
      stateVals' "sane" = some (.int .i32 1) →
      CursorBuf m' b.ob b.begPos outPos b.outCap → m'.blocks b.ob = m.blocks b.ob →
      8 ≤ bits' → bits' < 64 → hold8' < 2 ^ 64 →
      inPos - bits' / 8 ≤ b.inCap - 6 →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos bits' hold8' →
      k_len.onBreak { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_goto_len : ∀ (rv' : InffastRegs) (bits' hold8' idx' : Nat) (hereOff' : Int64),
      (if idx' < 2 ^ b.lenbits then 56 else 56 - b.lenbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.lcnt →
      hereOff'.toInt = b.lcOff.toInt + (idx' * 4 : Nat) →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos bits' hold8' →
      rv'.here = .ptr b.lcBid hereOff' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_len.onGoto "dolen8" { regs := rv'.toEnv, stack := [], mem := m, os := s0.os })
    (hk_goto_dist : ∀ (rv' : InffastRegs) (bits' hold8' len' idx' : Nat) (hereOff' : Int64),
      3 ≤ len' → len' ≤ 258 →
      (if idx' < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.dcnt →
      hereOff'.toInt = b.dcOff.toInt + (idx' * 4 : Nat) →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos bits' hold8' →
      rv'.here = .ptr b.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len') →
      inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_len.onGoto "dodist8" { regs := rv'.toEnv, stack := [], mem := m, os := s0.os }) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      retTy k_len { regs := rv.toEnv, stack := [], mem := m, os := s0.os }
      (AnnStmt.ofCStmtList inffastDolen8TailStmts) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu16_bits : IntKind.u16.bits = 16 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hlc : CodeTableValid prog.tags m b.lcodeVal b.lenbits b.lcnt false :=
    codeTableValid_of_memMut_ne b.hlc0 b.hlcodeVal b.hlc_ne_ob hmut_ob
  have hlc_ptr : CodeTableValid prog.tags m (.ptr b.lcBid b.lcOff) b.lenbits b.lcnt false :=
    b.hlcodeVal ▸ hlc
  obtain ⟨opv, bitsv, valv, hopv_lt, hbitsv_lt, hvalv_lt, hslot, hst_here⟩ :=
    hlc_ptr.elemStructAt b.htags hidx_lt
  have hhere_eq : hereOff = Int64.ofInt (b.lcOff.toInt + (idx * 4 : Nat)) :=
    hereOff_eq_of_toInt hlc_ptr hidx_lt hhereOff
  have hst_here' : StructAt prog.tags m b.lcBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))) :=
    hhere_eq ▸ hst_here
  obtain ⟨hbitsv_ge, hbitsv_le, hbitsv_root, hslot_cases⟩ := codeSlotEntry_len_props hslot
  have hlb_le : b.lenbits ≤ 15 := b.hlbits.2.1
  have hbits_sub_ok : bitsv ≤ bits := by
    by_cases hr : idx < 2 ^ b.lenbits
    · simp only [hr, ↓reduceIte] at hbitsv_root hbits_ge; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_false] at hbitsv_root hbits_ge; omega
  rcases hrv_agree with ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg,
    hrv_end, hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits,
    hrv_lcode, hrv_dcode, hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  dsimp only [inffastDolen8TailStmts, AnnStmt.ofCStmtList, AnnStmt.ofCStmt,
    AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack, List.map]
  refine inffast_consume_here_bits_vc b.htags hbitsv_ge hbitsv_le hbits_sub_ok hbits_lt
    hopv_lt hvalv_lt hrv_here hrv_hold8 hrv_bits hst_here' ?_
  intro hold8' bits' hhold8'_lt hbits'_eq
  have hbits'_ge41 : 41 ≤ bits' := by
    by_cases hr : idx < 2 ^ b.lenbits
    · simp only [hr, ↓reduceIte] at hbitsv_root hbits_ge; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_false] at hbitsv_root hbits_ge; omega
  -- `[4]` `if (op == 0) ... else if (op & 16) ... else if ((op & 64) == 0) ... else if (op & 32) ... else ...`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  have hopv_u32_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have h16_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16).toInt).toNat = 16 := rfl
  have h32_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 32).toInt).toNat = 32 := rfl
  have h64_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat = 64 := rfl
  have hob0_some : (s0.mem.blocks b.ob).isSome = true := by
    rcases b.hout0_buf with ⟨blk, hb, _⟩; simp [hb]
  let rv_c : InffastRegs :=
    { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
        with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') }
        with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }
  rcases hslot_cases with
      ⟨hop0, hval_le⟩ |
      ⟨hop_ne, h16_ne, hextra_le, _, hval_ge3, hval_bound⟩ |
      ⟨hop_ne, h16_eq, h64_eq, hisRoot, hopv_ge1, hbitsv_eq_root, hop_plus_root, h2r_le_val, hsub_cnt⟩ |
      ⟨hop_ne, h16_eq, h64_ne⟩
  · -- Case 1: `op == 0` -> write literal
    have hop_eq_t :
        (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) ==
          ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = true := by
      have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
      rw [h0_nat, hopv_u32_nat, hop0]; rfl
    constructor
    · intro _
      rw [vcStmtGen_block_cons_mk]
      rw [vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
      have hout_fit : outPos + 1 ≤ b.outCap := by have := b.hout_275; omega
      refine inffast_write_lit_vc (rv := rv_c) b.htags hcb (by omega) hout_fit hvalv_lt
        hrv_out hrv_here (hhere_eq ▸ hst_here) ?_
      intro m' hcb' hmut'
      let rv' : InffastRegs := { rv_c with outPtr := .ptr b.ob (Int64.ofNat (outPos + 1)) }
      have hrv'_agree : Loop64RegsAgree b rv' inPos (outPos + 1) bits' hold8' :=
        ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, rfl, hrv_beg, hrv_end, hrv_wsize,
          hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
          hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
      have hmut'_wide : MemMutRange m m' b.ob b.outOff0.toInt.toNat b.outCap :=
        ⟨hmut'.1, hmut'.2.1, fun blk hb =>
          let ⟨blk', hb', hm, hby⟩ := hmut'.2.2 blk hb
          ⟨blk', hb', hm, fun i hi => hby i (hi.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩⟩
      have hmeas' : inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < 8 * (b.inCap - inPos) + bits := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) (by omega)]; omega
      rw [vcStmtListGen_nil_mk]; dsimp only
      rw [List.length_nil, show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_norm m' rv' (outPos + 1) bits' hold8' (Nat.le_trans hm_next hmut'.1)
        (hmut_ob.trans hmut'_wide) hcb' (by omega) (by omega) (by omega) (by omega) (by omega) hhold8'_lt
        (by omega) (by omega) hrv'_agree hmeas'
    · intro h0; exfalso; rw [hop_eq_t] at h0; exact h0 (by decide)
  · -- Case 2: `op != 0 ∧ op & 16 != 0` -> length + `dodist8`
    have hop_eq_f :
        (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) ==
          ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
      have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
      rw [h0_nat, hopv_u32_nat, beq_eq_false_iff_ne]; omega
    constructor
    · intro h0; exfalso; rw [hop_eq_f] at h0; exact h0 (by decide)
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      constructor
      · intro _
        have hrv_c_agree : Loop64RegsAgree b rv_c inPos outPos bits' hold8' :=
          ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
            hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
            hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
        refine inffast_dolen8_op16_vc h userExt b (rv := rv_c) (bits := bits) (bitsv := bitsv)
          hm_next hmut_ob hcb hin_ge hin_le hout_ge hout_le hbits_lt hbits'_ge41 (by omega)
          hhold8'_lt hopv_lt hvalv_lt hextra_le hval_ge3
          (by rw [Nat.shiftLeft_eq, Nat.one_mul] at hval_bound; exact hval_bound) (by omega) (by omega)
          hrv_c_agree hrv_here rfl hst_here' hk_norm hk_brk hk_goto_dist
      · intro h0; exfalso; apply h0; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_and, hopv_u32_nat] at this
        exact h16_ne this
  · -- Case 3: `op != 0 ∧ op & 16 == 0 ∧ op & 64 == 0` -> subtable `goto dolen8`
    have hop_eq_f :
        (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) ==
          ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
      have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
      rw [h0_nat, hopv_u32_nat, beq_eq_false_iff_ne]; omega
    constructor
    · intro h0; exfalso; rw [hop_eq_f] at h0; exact h0 (by decide)
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      constructor
      · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hopv_u32_nat]; exact h16_eq
      · intro _
        rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        have hband64_nat :
            ((BitVec.ofNat IntKind.u32.bits opv &&&
                BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat : Int) = 0 := by
          rw [BitVec.toNat_and, hopv_u32_nat, h64_u32, h64_eq]; rfl
        constructor
        · intro _; rw [vcStmtGen_block_cons_mk]
          -- `[0]` `here = (lcode + here->val) + (hold8 & ((1U << op) - 1));`
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
          rw [InffastRegs.lookup_here]; vc_unfold_to_loop
          rw [InffastRegs.lookup_lcode, hrv_lcode, b.hlcodeVal]; vc_unfold_to_loop
          refine vcExprR_here_val (rv := { rv_c with lcode := .ptr b.lcBid b.lcOff })
            b.htags hrv_here hst_here' ?_
          vc_unfold
          have hadd1 : Sem.applyBinary zlibPointerConfig prog.tags m .add
              (.ptr b.lcBid b.lcOff) codeConstPtrTy
              (.int .u16 (BitVec.ofNat IntKind.u16.bits valv)) (.int .u16) =
              some (.ptr b.lcBid (Int64.ofInt (b.lcOff.toInt + (valv * 4 : Nat))),
                codeConstPtrTy.unqual) := by
            refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
            have hvn : (BitVec.ofNat IntKind.u16.bits valv).toNat = valv := by
              rw [BitVec.toNat_ofNat, hu16_bits, Nat.mod_eq_of_lt (by omega)]
            rw [hvn]
            have hvalv_le_lcnt : valv ≤ b.lcnt := by
              rw [Nat.shiftLeft_eq, Nat.one_mul] at hsub_cnt
              have := Nat.one_le_pow opv 2 (by decide); omega
            exact evalPtrAdd_codeTable hlc_ptr hvalv_le_lcnt rfl
          rw [hadd1]; vc_unfold
          rw [InffastRegs.lookup_hold8]; vc_unfold
          rw [InffastRegs.lookup_op]; vc_unfold
          dsimp only [rv_c]; vc_unfold
          rw [hopv_u32_nat]
          have hopv_le14 : opv ≤ 14 := by have := b.hlbits.1; omega
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          vc_unfold; simp only [Int.toNat_natCast]
          have h1shl : BitVec.ofInt IntKind.u32.bits 1 = BitVec.ofNat IntKind.u32.bits 1 := rfl
          have hshl_eq : (BitVec.ofNat IntKind.u32.bits 1 <<< opv) =
              BitVec.ofNat IntKind.u32.bits (1 <<< opv) := by
            apply BitVec.eq_of_toNat_eq
            have h1lt : 1 <<< opv < 2 ^ 32 := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : opv ≤ 15)) (by decide)
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
              show (1 % 2 ^ 32) = 1 from rfl, Nat.mod_eq_of_lt h1lt]
          rw [h1shl, hshl_eq]
          let extraBv := BitVec.ofNat IntKind.u64.bits hold8' &&&
            BitVec.ofInt IntKind.u64.bits
              ((BitVec.ofNat IntKind.u32.bits (1 <<< opv) - BitVec.ofInt IntKind.u32.bits 1).toNat : Int)
          have hextra_nat : extraBv.toNat = hold8' % 2 ^ opv :=
            bv_u64_bitAnd_shl1_sub1_eq (hold8 := hold8') (k := opv) (by omega)
          have hextra_lt : extraBv.toNat < 1 <<< opv := by
            rw [hextra_nat, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
          let idx' := valv + extraBv.toNat
          have hidx'_lt : idx' < b.lcnt := by omega
          let hereOff' := Int64.ofInt (b.lcOff.toInt + (idx' * 4 : Nat))
          have hadd2 : Sem.applyBinary zlibPointerConfig prog.tags m .add
              (.ptr b.lcBid (Int64.ofInt (b.lcOff.toInt + (valv * 4 : Nat))))
              codeConstPtrTy (.int .u64 extraBv) (.int .u64) =
              some (.ptr b.lcBid hereOff', codeConstPtrTy.unqual) := by
            refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
            exact evalPtrAdd_codeTable_add hlc_ptr (by omega) rfl
          rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hadd2]; vc_unfold
          rw [InffastRegs.lookup_here]; vc_unfold
          refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro bv' rfl
          rw [InffastRegs.set_here]
          -- `[1]` `goto dolen8;`
          rw [vcStmtListGen_singleton_mk, vcStmtGen_gotoStmt_mk]
          let rv' : InffastRegs := { rv_c with here := .ptr b.lcBid hereOff' }
          have hrv'_agree : Loop64RegsAgree b rv' inPos outPos bits' hold8' :=
            ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
              hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
              hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
          have hhereOff'_toInt : hereOff'.toInt = b.lcOff.toInt + (idx' * 4 : Nat) := by
            rcases hlc_ptr with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩; cases hptr
            have h0 := (inBounds_iff.mp hin).1; have hbnd := (inBounds_iff.mp hin).2
            have h63 := blk.sizeLt; rw [ptrDiffLimit_val] at h63
            exact int64_ofInt_toInt (by omega) (by omega)
          have hidx_root : idx < 2 ^ b.lenbits := of_decide_eq_true hisRoot
          have hbits_ge56 : 56 ≤ bits := by
            simp only [hidx_root, ↓reduceIte] at hbits_ge; exact hbits_ge
          have hnot_root' : ¬ idx' < 2 ^ b.lenbits := by omega
          have hbits'_root : (if idx' < 2 ^ b.lenbits then 56 else 56 - b.lenbits) ≤ bits' := by
            simp only [hnot_root', ↓reduceIte]; omega
          have hmeas' : inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits := by
            rw [inffastLoop64Meas_eq b hrv'_agree (by omega) (by omega)]; omega
          dsimp only
          rw [← b.hlcodeVal, ← hrv_lcode]
          rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
          exact hk_goto_len rv' bits' hold8' idx' hereOff' hbits'_root (by omega) hhold8'_lt hidx'_lt
            hhereOff'_toInt (by omega) hrv'_agree rfl hmeas'
        · intro h0; exfalso; rw [hband64_nat] at h0; exact h0 (by decide)
  · -- Case 4: `op != 0 ∧ op & 16 == 0 ∧ op & 64 != 0` -> `TYPE` or `BAD`
    have hop_eq_f :
        (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) ==
          ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
      have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
      rw [h0_nat, hopv_u32_nat, beq_eq_false_iff_ne]; omega
    constructor
    · intro h0; exfalso; rw [hop_eq_f] at h0; exact h0 (by decide)
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      constructor
      · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hopv_u32_nat]; exact h16_eq
      · intro _
        rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        have hband64_pos :
            (BitVec.ofNat IntKind.u32.bits opv &&&
                BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat ≠ 0 := by
          rw [BitVec.toNat_and, hopv_u32_nat, h64_u32]; exact h64_ne
        have hband64_iff :
            (((BitVec.ofNat IntKind.u32.bits opv &&&
                BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat : Int) ==
              ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
          have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
          rw [h0_nat, beq_eq_false_iff_ne]; intro heq; apply hband64_pos; omega
        constructor
        · intro h0; exfalso; rw [hband64_iff] at h0; exact h0 (by decide)
        · intro _
          rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
          rw [InffastRegs.lookup_op]; vc_unfold
          have hrv_c_agree : Loop64RegsAgree b rv_c inPos outPos bits' hold8' :=
            ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
              hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
              hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
          by_cases h32 : opv &&& 32 ≠ 0
          · constructor
            · intro _
              rw [vcStmtGen_block_cons_mk]
              refine inffast_type_break_vc h (rv := rv_c) hm_next b.hsb_st b.hob_sb.symm
                b.hob_st.symm hob0_some hmut_ob hcb b.hstrm0 b.hstrm0_state b.hstate0
                b.hstate0_sane hrv_state ?_
              intro m' stateVals' hm_next' heff' hstrm' hstate' hstate_mode' hstate_sane' hcb' hpres'
              dsimp only
              rw [List.length_nil, show List.length _ = 27 from rfl, exitBlock_inffastRegs rv_c 27 0 rfl rfl]
              exact hk_brk m' rv_c bits' hold8' 16191 b.strmVals0 stateVals' hm_next' heff'
                hstrm' b.hstrm0_state hstate' hstate_mode' (Or.inl rfl)
                ⟨(fun hbad => nomatch hbad), fun _ => (hpres' b.sb b.hsb_st).trans (hmut_ob.2.1 b.sb b.hob_sb.symm)⟩
                hstate_sane' hcb' (hpres' b.ob b.hob_st) (by omega) (by omega)
                hhold8'_lt (by omega) (by omega) hrv_c_agree
            · intro h0; exfalso; apply h0; intro heq
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_and, hopv_u32_nat] at this; exact h32 this
          · have h32z : opv &&& 32 = 0 := Classical.not_not.mp h32
            constructor
            · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_and, hopv_u32_nat]; exact h32z
            · intro _
              rw [vcStmtGen_block_cons_mk]
              refine inffast_msg_bad_vc h (rv := rv_c) (str := "invalid literal/length code")
                (by decide) (by decide) hm_next b.hstrm0.lt_nextBlock b.hout0_buf.lt_nextBlock
                b.hstate0.lt_nextBlock b.hsb_st b.hob_sb.symm b.hob_st.symm hob0_some hmut_ob hcb
                b.hstrm0 b.hstrm0_state b.hstate0 b.hstate0_sane hrv_strm hrv_state ?_
              intro m' strmVals' stateVals' hm_next' heff' hstrm' hstrm_state' hstate'
                hstate_mode' hstate_sane' hmsg' hcb' hpres'
              dsimp only
              rw [List.length_nil, show List.length _ = 27 from rfl, exitBlock_inffastRegs rv_c 27 0 rfl rfl]
              exact hk_brk m' rv_c bits' hold8' 16209 strmVals' stateVals' hm_next' heff'
                hstrm' hstrm_state' hstate' hstate_mode' (Or.inr rfl) ⟨fun _ => hmsg', fun hne => False.elim (hne rfl)⟩
                hstate_sane' hcb' (hpres' b.ob b.hob_sb b.hob_st (by rcases hcb with ⟨blk, hb, _⟩; simp [hb]))
                (by omega) (by omega) hhold8'_lt (by omega) (by omega) hrv_c_agree

theorem vcExprR_here_op {prog : Prog} {contracts : ContractEnv}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {cBid : BlockId} {hereOff : Int64} {opv bitsv valv : Nat}
    (hrv_here : rv.here = .ptr cBid hereOff)
    (hst_here : StructAt prog.tags m cBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))))
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u8 (BitVec.ofNat IntKind.u8.bits opv)) (.int .u8)
      { regs := rv.toEnv, stack := [], mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts prog.globalEnv
      { regs := rv.toEnv, stack := [], mem := m, os := os } [] []
      ((CExpr.var "here").arrow "op") K := by
  have hcode_ok : StructLayoutOK prog.tags codeCTySchema := htags ▸ codeCTyLayoutOK
  rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_here, hrv_here]
  dsimp only [vcVarCont_some]
  simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨by decide, ?_⟩
  dsimp only [codeConstPtrTy, CTy.decay, CTy.unqual]
  rw [← fieldLayout?_unqual]
  dsimp only [CTy.unqual]
  rw [fieldLayout?_unqual]
  rw [StructLayoutOK.fieldLayout?_some hcode_ok (sty := codeCTy)
    (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl]
  dsimp only
  exact StructAt.vc_read_match_by_mem hst_here (fd := ⟨"op", 0, .int .u8, 1, 1⟩)
    (by simp [codeCTySchema, codeSchema]) rfl rfl (by decide)
    (by intro _ h'; cases h') rfl hk

theorem vcExprR_here_bits {prog : Prog} {contracts : ContractEnv}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {cBid : BlockId} {hereOff : Int64} {opv bitsv valv : Nat}
    (hrv_here : rv.here = .ptr cBid hereOff)
    (hst_here : StructAt prog.tags m cBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))))
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv)) (.int .u8)
      { regs := rv.toEnv, stack := [], mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts prog.globalEnv
      { regs := rv.toEnv, stack := [], mem := m, os := os } [] []
      ((CExpr.var "here").arrow "bits") K := by
  have hcode_ok : StructLayoutOK prog.tags codeCTySchema := htags ▸ codeCTyLayoutOK
  rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_here, hrv_here]
  dsimp only [vcVarCont_some]
  simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨by decide, ?_⟩
  dsimp only [codeConstPtrTy, CTy.decay, CTy.unqual]
  rw [← fieldLayout?_unqual]
  dsimp only [CTy.unqual]
  rw [fieldLayout?_unqual]
  rw [StructLayoutOK.fieldLayout?_some hcode_ok (sty := codeCTy)
    (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl rfl]
  dsimp only
  exact StructAt.vc_read_match_by_mem hst_here (fd := ⟨"bits", 1, .int .u8, 1, 1⟩)
    (by simp [codeCTySchema, codeSchema]) rfl rfl (by decide)
    (by intro _ h'; cases h') rfl hk

theorem inffast_load_lhere_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost} {s0 : SymState} (b : Loop64Base prog s0)
    {m : Mem} {rv : InffastRegs} {inPos outPos bits hold8 : Nat} {stmtRest : List AnnStmt}
    (hmut_ob : MemMutRange s0.mem m b.ob b.outOff0.toInt.toNat b.outCap)
    (hrv_agree : Loop64RegsAgree b rv inPos outPos bits hold8)
    (hk : ∀ (idx : Nat) (hereOff : Int64) (opv bitsv valv : Nat),
      idx < 2 ^ b.lenbits →
      idx < b.lcnt →
      hereOff.toInt = b.lcOff.toInt + (idx * 4 : Nat) →
      opv < 256 → bitsv < 256 → valv < 65536 →
      CodeSlotEntryValid true false b.lcnt b.lenbits opv bitsv valv →
      StructAt prog.tags m b.lcBid hereOff codeCTySchema false
        (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
          "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
          "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))) →
      vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
        { regs := { rv with here := .ptr b.lcBid hereOff }.toEnv, stack := [], mem := m, os := s0.os }
        stmtRest) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := s0.os }
      (AnnStmt.expr (.assign .eq (.var "here")
        (.binary .add (.var "lcode") (.paren (.binary .bitAnd (.var "hold8") (.var "lmask"))))) :: stmtRest) := by
  rcases hrv_agree with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hrv_lcode, _, hrv_lmask, _, hrv_hold8, _, _⟩
  rw [vcStmtListGen_expr_any]; vc_unfold
  rw [InffastRegs.lookup_here]; vc_unfold
  rw [InffastRegs.lookup_lcode, hrv_lcode, b.hlcodeVal]; vc_unfold
  rw [InffastRegs.lookup_hold8, hrv_hold8]; vc_unfold
  have hlmask_u32 : b.lmask = BitVec.ofNat IntKind.u32.bits (2 ^ b.lenbits - 1) := b.hlmask
  rw [InffastRegs.lookup_lmask, hrv_lmask, hlmask_u32]; vc_unfold
  let lmBv := BitVec.ofNat IntKind.u64.bits hold8 &&&
    BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat IntKind.u32.bits (2 ^ b.lenbits - 1)).toNat : Int)
  have hlm_nat : lmBv.toNat = hold8 % 2 ^ b.lenbits :=
    bv_u64_bitAnd_u32_mask_eq b.hlbits.2.1
  have hlm_lt_root : lmBv.toNat < 2 ^ b.lenbits := by
    rw [hlm_nat]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  let idx := lmBv.toNat
  have hidx_lt : idx < b.lcnt := by have := b.hlbits.2.2; omega
  let hereOff := Int64.ofInt (b.lcOff.toInt + (idx * 4 : Nat))
  have hlc : CodeTableValid prog.tags m b.lcodeVal b.lenbits b.lcnt false :=
    codeTableValid_of_memMut_ne b.hlc0 b.hlcodeVal b.hlc_ne_ob hmut_ob
  have hlc_ptr : CodeTableValid prog.tags m (.ptr b.lcBid b.lcOff) b.lenbits b.lcnt false :=
    b.hlcodeVal ▸ hlc
  have hadd : Sem.applyBinary zlibPointerConfig prog.tags m .add
      (.ptr b.lcBid b.lcOff) codeConstPtrTy (.int .u64 lmBv) (.int .u64) =
      some (.ptr b.lcBid hereOff, codeConstPtrTy.unqual) := by
    refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
    exact evalPtrAdd_codeTable hlc_ptr (by omega) rfl
  rw [hadd]; vc_unfold
  rw [InffastRegs.lookup_here]; vc_unfold
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_here]
  obtain ⟨opv, bitsv, valv, hopv_lt, hbitsv_lt, hvalv_lt, hslot, hst_here⟩ :=
    hlc_ptr.elemStructAt b.htags hidx_lt
  have hhereOff_toInt : hereOff.toInt = b.lcOff.toInt + (idx * 4 : Nat) := by
    rcases hlc_ptr with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩; cases hptr
    have h0 := (inBounds_iff.mp hin).1; have hbnd := (inBounds_iff.mp hin).2
    have h63 := blk.sizeLt; rw [ptrDiffLimit_val] at h63
    exact int64_ofInt_toInt (by omega) (by omega)
  have hhere_eq : hereOff = Int64.ofInt (b.lcOff.toInt + (idx * 4 : Nat)) :=
    hereOff_eq_of_toInt hlc_ptr hidx_lt hhereOff_toInt
  exact hk idx hereOff opv bitsv valv hlm_lt_root hidx_lt hhereOff_toInt
    hopv_lt hbitsv_lt hvalv_lt (decide_eq_true hlm_lt_root ▸ hslot) (hhere_eq ▸ hst_here)

theorem inffast_fastlit_step_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob lcBid : BlockId} {hereOff : Int64}
    {begPos outPos outCap bits hold8 bitsv valv : Nat}
    {stmtRest : List AnnStmt}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hout_lt : outPos < outCap)
    (hout_fit : outPos + 1 ≤ outCap)
    (hbitsv_ge : 1 ≤ bitsv) (hbitsv_le : bitsv ≤ 15) (hbits_ge : bitsv ≤ bits) (hbits_lt : bits < 64)
    (hvalv_lt : valv < 65536)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_here : rv.here = .ptr lcBid hereOff)
    (hrv_hold8 : rv.hold8 = .int .u64 (BitVec.ofNat IntKind.u64.bits hold8))
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hst_here : StructAt prog.tags m lcBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits 0))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))))
    (hk : ∀ (m' : Mem) (hold8' : Nat),
      hold8' < 2 ^ 64 →
      CursorBuf m' ob begPos (outPos + 1) outCap →
      MemMutRange m m' ob outPos (outPos + 1) →
      vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
        { regs := { { { rv with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits (bits - bitsv)) }
            with outPtr := .ptr ob (Int64.ofNat (outPos + 1)) }.toEnv,
          stack := [], mem := m', os := os } stmtRest) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.expr (.assign .shrEq (.var "hold8") (.arrow (.var "here") "bits")) ::
       AnnStmt.expr (.assign .subEq (.var "bits") (.arrow (.var "here") "bits")) ::
       AnnStmt.nop ::
       AnnStmt.expr (.assign .eq (.deref (.incDec .postInc (.var "out")))
         (.cast (.int .u8) (.paren (.arrow (.var "here") "val")))) :: stmtRest) := by
  have hu8_bits : IntKind.u8.bits = 8 := rfl
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hbitsv_lt256 : bitsv < 256 := by omega
  have hb8 : (BitVec.ofNat IntKind.u8.bits bitsv).toNat = bitsv := by
    rw [BitVec.toNat_ofNat, hu8_bits]; exact Nat.mod_eq_of_lt (by omega)
  -- `[0]` `hold8 >>= here->bits;`
  rw [vcStmtListGen_expr_any]; vc_unfold_to_loop
  rw [InffastRegs.lookup_hold8]; vc_unfold_to_loop
  refine vcExprR_here_bits (rv := rv) htags hrv_here hst_here ?_
  vc_unfold
  rw [InffastRegs.lookup_hold8, hrv_hold8]; vc_unfold
  rw [hb8, Int.toNat_natCast]
  let hold8' := (BitVec.ofNat IntKind.u64.bits hold8 >>> bitsv).toNat
  have hhold8'_lt : hold8' < 2 ^ 64 := BitVec.isLt _
  have hhold8'_bv : (BitVec.ofNat IntKind.u64.bits hold8 >>> bitsv) =
      BitVec.ofNat IntKind.u64.bits hold8' := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hu64_bits, Nat.mod_eq_of_lt hhold8'_lt]; rfl
  rw [hhold8'_bv]
  refine ⟨⟨by omega, by omega⟩, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_hold8]
  -- `[1]` `bits -= here->bits;`
  rw [vcStmtListGen_expr_any]; vc_unfold_to_loop
  rw [InffastRegs.lookup_bits]; vc_unfold_to_loop
  refine vcExprR_here_bits (rv := { rv with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8') })
    htags hrv_here hst_here ?_
  vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  have hb_sub : BitVec.ofNat IntKind.u32.bits bits -
      BitVec.ofInt IntKind.u32.bits (BitVec.ofNat IntKind.u8.bits bitsv).toNat =
      BitVec.ofNat IntKind.u32.bits (bits - bitsv) := by
    have hbv_u32 : (BitVec.ofInt IntKind.u32.bits (bitsv : Int)).toNat = bitsv := by
      rw [BitVec.toNat_ofInt, hu32_bits, Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    have hbn : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    have hres : (BitVec.ofNat IntKind.u32.bits (bits - bitsv)).toNat = bits - bitsv := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hb8, hbn, hbv_u32, hres, hu32_bits,
      show 2 ^ 32 - bitsv + bits = 2 ^ 32 + (bits - bitsv) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hb_sub]; vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_bits]
  -- `[2]` `.nop` and `[3]` `*out++ = (unsigned char)(here->val);`
  dsimp only
  refine inffast_write_lit_vc htags hcb hout_lt hout_fit hvalv_lt hrv_out hrv_here hst_here ?_
  intro m' hcb' hmut'
  exact hk m' hold8' hhold8'_lt hcb' hmut'

end Zlib.Proof
