import Zlib.Proof.Inffast.Loop64Tail

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast

/-! ## Section 5: `[43]` Fallback Loop (`inffastLoopFBStmt`) -/

def inffastDecOpCopyStmt : CStmt :=
  .doWhileStmt
    (.block [
      .expr (.assign .eq
        (.deref (.incDec .postInc (.var "out")))
        (.deref (.incDec .postInc (.var "from"))))])
    (.incDec .preDec (.var "op"))

def inffastCopyTriplesWhileStmt : CStmt :=
  .whileStmt (.binary .gt (.var "len") (.lit 2 .i32 .none .dec none))
    (.block [
      .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
      .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
      .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
      .expr (.assign .subEq (.var "len") (.lit 3 .i32 .none .dec none)) ])

def inffastCopyTriplesDoStmt : CStmt :=
  .doWhileStmt
    (.block [
      .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
      .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
      .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
      .expr (.assign .subEq (.var "len") (.lit 3 .i32 .none .dec none)) ])
    (.binary .gt (.var "len") (.lit 2 .i32 .none .dec none))

def inffastCopyTailLt3Stmt : CStmt :=
  .ifStmt (.var "len")
    (.block [
      .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
      .ifStmt (.binary .gt (.var "len") (.lit 1 .i32 .none .dec none))
        (.expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))))
        none ])
    none

def inffastCopyWinFBStmt : CStmt :=
  .ifStmt (.binary .gt (.var "dist") (.var "op"))
    (.block [
      .expr (.assign .eq (.var "op") (.binary .sub (.var "dist") (.var "op"))),
      .ifStmt (.binary .gt (.var "op") (.var "whave"))
        (.block [
          .ifStmt (.arrow (.var "state") "sane")
            (.block [
              .expr (.assign .eq (.arrow (.var "strm") "msg")
                (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid distance too far back"))),
              .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
              .breakStmt ])
            none ])
        none,
      .expr (.assign .eq (.var "from") (.var "window")),
      .ifStmt (.binary .eq (.var "wnext") (.lit 0 .i32 .none .dec none))
        (.block [
          .expr (.assign .addEq (.var "from") (.binary .sub (.var "wsize") (.var "op"))),
          .ifStmt (.binary .lt (.var "op") (.var "len"))
            (.block [
              .expr (.assign .subEq (.var "len") (.var "op")),
              inffastDecOpCopyStmt,
              .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
            none ])
        (some (.ifStmt (.binary .lt (.var "wnext") (.var "op"))
          (.block [
            .expr (.assign .addEq (.var "from")
              (.binary .sub (.binary .add (.var "wsize") (.var "wnext")) (.var "op"))),
            .expr (.assign .subEq (.var "op") (.var "wnext")),
            .ifStmt (.binary .lt (.var "op") (.var "len"))
              (.block [
                .expr (.assign .subEq (.var "len") (.var "op")),
                inffastDecOpCopyStmt,
                .expr (.assign .eq (.var "from") (.var "window")),
                .ifStmt (.binary .lt (.var "wnext") (.var "len"))
                  (.block [
                    .expr (.assign .eq (.var "op") (.var "wnext")),
                    .expr (.assign .subEq (.var "len") (.var "op")),
                    inffastDecOpCopyStmt,
                    .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
                  none ])
              none ])
          (some (.block [
            .expr (.assign .addEq (.var "from") (.binary .sub (.var "wnext") (.var "op"))),
            .ifStmt (.binary .lt (.var "op") (.var "len"))
              (.block [
                .expr (.assign .subEq (.var "len") (.var "op")),
                inffastDecOpCopyStmt,
                .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
              none ])))),
      inffastCopyTriplesWhileStmt,
      inffastCopyTailLt3Stmt ])
    (some (.block [
      .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))),
      inffastCopyTriplesDoStmt,
      inffastCopyTailLt3Stmt ]))

def inffastRefillFB2Stmt : CStmt :=
  .ifStmt (.binary .lt (.var "bits") (.lit 15 .i32 .none .dec none))
    (.block [
      .expr (.assign .addEq (.var "hold")
        (.binary .shl (.cast (.int .u64) (.paren (.deref (.incDec .postInc (.var "in"))))) (.var "bits"))),
      .expr (.assign .addEq (.var "bits") (.lit 8 .i32 .none .dec none)),
      .expr (.assign .addEq (.var "hold")
        (.binary .shl (.cast (.int .u64) (.paren (.deref (.incDec .postInc (.var "in"))))) (.var "bits"))),
      .expr (.assign .addEq (.var "bits") (.lit 8 .i32 .none .dec none)) ])
    none

def inffastRefillFB1Stmt : CStmt :=
  .ifStmt (.binary .lt (.var "bits") (.var "op"))
    (.block [
      .expr (.assign .addEq (.var "hold")
        (.binary .shl (.cast (.int .u64) (.paren (.deref (.incDec .postInc (.var "in"))))) (.var "bits"))),
      .expr (.assign .addEq (.var "bits") (.lit 8 .i32 .none .dec none)) ])
    none

def inffastDodistFBTailStmts : List CStmt :=
  [ .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "bits")))),
    .expr (.assign .shrEq (.var "hold") (.var "op")),
    .expr (.assign .subEq (.var "bits") (.var "op")),
    .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "op")))),
    .ifStmt (.binary .bitAnd (.var "op") (.lit 16 .i32 .none .dec none))
      (.block [
        .expr (.assign .eq (.var "dist") (.cast (.int .u32) (.paren (.arrow (.var "here") "val")))),
        .expr (.assign .andEq (.var "op") (.lit 15 .i32 .none .dec none)),
        .ifStmt (.binary .lt (.var "bits") (.var "op"))
          (.block [
            .expr (.assign .addEq (.var "hold")
              (.binary .shl (.cast (.int .u64) (.paren (.deref (.incDec .postInc (.var "in"))))) (.var "bits"))),
            .expr (.assign .addEq (.var "bits") (.lit 8 .i32 .none .dec none)),
            inffastRefillFB1Stmt ])
          none,
        .expr (.assign .addEq (.var "dist")
          (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
            (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U .dec none) (.var "op"))) (.lit 1 .i32 .none .dec none))))),
        .expr (.assign .shrEq (.var "hold") (.var "op")),
        .expr (.assign .subEq (.var "bits") (.var "op")),
        .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.binary .sub (.var "out") (.var "beg"))))),
        inffastCopyWinFBStmt ])
      (some (.ifStmt (.binary .eq (.paren (.binary .bitAnd (.var "op") (.lit 64 .i32 .none .dec none))) (.lit 0 .i32 .none .dec none))
        (.block [
          .expr (.assign .eq (.var "here")
            (.binary .add (.binary .add (.var "dcode") (.arrow (.var "here") "val"))
              (.paren (.binary .bitAnd (.var "hold")
                (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U .dec none) (.var "op"))) (.lit 1 .i32 .none .dec none))))))),
          .gotoStmt "dodist" ])
        (some (.block [
          .expr (.assign .eq (.arrow (.var "strm") "msg")
            (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid distance code"))),
          .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
          .breakStmt ])))) ]

def inffastDolenFBTailStmts : List CStmt :=
  [ .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "bits")))),
    .expr (.assign .shrEq (.var "hold") (.var "op")),
    .expr (.assign .subEq (.var "bits") (.var "op")),
    .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "op")))),
    .ifStmt (.binary .eq (.var "op") (.lit 0 .i32 .none .dec none))
      (.block [
        .expr (.assign .eq
          (.deref (.incDec .postInc (.var "out")))
          (.cast (.int .u8) (.paren (.arrow (.var "here") "val")))) ])
      (some (.ifStmt (.binary .bitAnd (.var "op") (.lit 16 .i32 .none .dec none))
        (.block ([
          .expr (.assign .eq (.var "len") (.cast (.int .u32) (.paren (.arrow (.var "here") "val")))),
          .expr (.assign .andEq (.var "op") (.lit 15 .i32 .none .dec none)),
          .ifStmt (.var "op")
            (.block [
              inffastRefillFB1Stmt,
              .expr (.assign .addEq (.var "len")
                (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
                  (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U .dec none) (.var "op"))) (.lit 1 .i32 .none .dec none))))),
              .expr (.assign .shrEq (.var "hold") (.var "op")),
              .expr (.assign .subEq (.var "bits") (.var "op")) ])
            none,
          inffastRefillFB2Stmt,
          .expr (.assign .eq (.var "here")
            (.binary .add (.var "dcode") (.paren (.binary .bitAnd (.var "hold") (.var "dmask"))))),
          .labelStmt "dodist" .nop ] ++ inffastDodistFBTailStmts))
        (some (.ifStmt (.binary .eq (.paren (.binary .bitAnd (.var "op") (.lit 64 .i32 .none .dec none))) (.lit 0 .i32 .none .dec none))
          (.block [
            .expr (.assign .eq (.var "here")
              (.binary .add (.binary .add (.var "lcode") (.arrow (.var "here") "val"))
                (.paren (.binary .bitAnd (.var "hold")
                  (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U .dec none) (.var "op"))) (.lit 1 .i32 .none .dec none))))))),
            .gotoStmt "dolen" ])
          (some (.ifStmt (.binary .bitAnd (.var "op") (.lit 32 .i32 .none .dec none))
            (.block [
              .expr (.assign .eq (.arrow (.var "state") "mode") (.var "TYPE")),
              .breakStmt ])
            (some (.block [
              .expr (.assign .eq (.arrow (.var "strm") "msg")
                (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid literal/length code"))),
              .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
              .breakStmt ])))))))) ]

def inffastLoopFBBodyStmts : List CStmt :=
  [ inffastRefillFB2Stmt,
    .expr (.assign .eq (.var "here")
      (.binary .add (.var "lcode") (.paren (.binary .bitAnd (.var "hold") (.var "lmask"))))),
    .labelStmt "dolen" .nop ] ++ inffastDolenFBTailStmts

def inffastLoopFBCond : CExpr :=
  .logAnd (.binary .lt (.var "in") (.var "last")) (.binary .lt (.var "out") (.var "end"))

def inffastLoopFBStmt_ast : CStmt :=
  .doWhileStmt (.block inffastLoopFBBodyStmts) inffastLoopFBCond

theorem inffastLoopFBStmt_eq : inffastLoopFBStmt = inffastLoopFBStmt_ast := rfl

def SrcBuf (m : Mem) (ob : BlockId) (begPos outPos fbId fromPos rem : Nat) : Prop :=
  (fbId = ob ∧ begPos ≤ fromPos ∧ fromPos < outPos) ∨
  (∃ lo hi, ROByteBuf m fbId lo hi ∧ lo ≤ fromPos ∧ fromPos + rem ≤ hi)

theorem roByteBuf_of_cursorBuf_mut {m m' : Mem} {ob fb : BlockId}
    {begPos outPos1 outPos2 outCap lo hi : Nat}
    (hcb' : CursorBuf m' ob begPos outPos2 outCap)
    (hmut : MemMutRange m m' ob outPos1 outPos2)
    (hle : begPos ≤ outPos1)
    (hro : ROByteBuf m fb lo hi) :
    ROByteBuf m' fb lo hi := by
  by_cases hfeq : fb = ob
  · subst hfeq
    rcases hro with ⟨blk, hb, h1, h2, hbytes⟩
    obtain ⟨blk', hb', hmeta, hkeep⟩ := hmut.2.2 blk hb
    rcases hcb' with ⟨blk'', hb'', _, _, _, _, hbytes'⟩
    rw [hb'] at hb''; cases hb''
    refine ⟨blk', hb', h1, hmeta.1.symm ▸ h2, fun i hlo hhi => ?_⟩
    by_cases hin : outPos1 ≤ i ∧ i < outPos2
    · exact hbytes' i (by omega) hin.2
    · rw [hkeep i (by omega)]
      exact hbytes i hlo hhi
  · exact ROByteBuf.of_memMut_ne hro hmut hfeq

theorem cursorBuf_reanchor {m m' : Mem} {ob : BlockId}
    {begPos begPos0 outPos outPos' outCap outCap0 : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hcb' : CursorBuf m' ob begPos0 outPos' outCap0)
    (hmut : MemMutRange m m' ob outPos outPos')
    (hbeg0_le : begPos0 ≤ outPos)
    (hle : outPos ≤ outPos')
    (hfit : outPos' ≤ outCap) :
    CursorBuf m' ob begPos outPos' outCap := by
  rcases hcb with ⟨blk, hb, _, hbeg_le, _, hsz, hbytes⟩
  rcases hcb' with ⟨blk', hb', hvalid', _, _, _, hbytes'⟩
  obtain ⟨blk'', hb'', hmeta, hkeep⟩ := hmut.2.2 blk hb
  rw [hb'] at hb''; cases hb''
  refine ⟨blk', hb', hvalid', by omega, hfit, hmeta.1.symm ▸ hsz, fun i hi_ge hi_lt => ?_⟩
  by_cases hlt : i < outPos
  · rw [hkeep i (by omega)]
    exact hbytes i hi_ge hlt
  · exact hbytes' i (by omega) hi_lt

theorem SrcBuf.lt_nextBlock {m : Mem} {ob : BlockId} {begPos outPos fbId fromPos rem : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos rem) :
    fbId < m.nextBlock := by
  rcases hsrc with ⟨rfl, _⟩ | ⟨_, _, hro, _⟩
  · exact hcb.lt_nextBlock
  · exact hro.lt_nextBlock

theorem SrcBuf.sizeLt {m : Mem} {ob : BlockId} {begPos outPos fbId fromPos rem outCap : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos rem)
    (hrem : 1 ≤ rem) :
    ∃ blk, m.blocks fbId = some blk ∧ fromPos + 1 ≤ blk.size := by
  rcases hsrc with ⟨rfl, h1, h2⟩ | ⟨lo, hi, hro, h1, h2⟩
  · rcases hcb with ⟨blk, hb, _, _, _, hsz, _⟩
    exact ⟨blk, hb, by omega⟩
  · rcases hro with ⟨blk, hb, _, hsz, _⟩
    exact ⟨blk, hb, by have := blk.sizeLt; omega⟩

theorem SrcBuf.evalPtrAdd_1 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {ob fbId : BlockId} {begPos outPos outCap fromPos rem : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos rem)
    (hrem : 1 ≤ rem) :
    ∃ blk, m.blocks fbId = some blk ∧
      (Int64.ofNat fromPos).toInt = fromPos ∧
      Int64.ofInt ((Int64.ofNat fromPos).toInt + 1) = Int64.ofNat (fromPos + 1) ∧
      Sem.evalPtrAdd cfg tags m (.ptr fbId (Int64.ofNat fromPos)) (.int .u8) 1 =
        some (.ptr fbId (Int64.ofNat (fromPos + 1))) := by
  rcases hsrc with ⟨rfl, h1, h2⟩ | ⟨lo, hi, hro, h1, h2⟩
  · have hcb_copy := hcb
    rcases hcb_copy with ⟨blk, hb, _, _, _, hsz, _⟩
    have hlt63 := blk.sizeLt; rw [ptrDiffLimit_val] at hlt63
    have hfrom_64 : (Int64.ofNat fromPos).toInt = fromPos := int64_ofNat_toInt (by omega)
    have hfrom1_64 : Int64.ofInt ((Int64.ofNat fromPos).toInt + 1) = Int64.ofNat (fromPos + 1) := by
      apply int64_eq_of_toInt_eq
      rw [hfrom_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
    have hadd := hcb.evalPtrAdd_nat (cfg := cfg) (tags := tags) (el := .int .u8) (k := 1)
      hfrom_64 (by omega) rfl
    rw [show (↑(1 : Nat) : Int) = 1 from rfl, hfrom1_64] at hadd
    exact ⟨blk, hb, hfrom_64, hfrom1_64, hadd⟩
  · have hro_copy := hro
    rcases hro_copy with ⟨blk, hb, _, hsz, _⟩
    have hlt63 := blk.sizeLt; rw [ptrDiffLimit_val] at hlt63
    have hfrom_64 : (Int64.ofNat fromPos).toInt = fromPos := int64_ofNat_toInt (by omega)
    have hfrom1_64 : Int64.ofInt ((Int64.ofNat fromPos).toInt + 1) = Int64.ofNat (fromPos + 1) := by
      apply int64_eq_of_toInt_eq
      rw [hfrom_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
    have hadd := hro.evalPtrAdd_nat (cfg := cfg) (tags := tags) (el := .int .u8) (k := 1)
      hfrom_64 (by omega) rfl
    rw [show (↑(1 : Nat) : Int) = 1 from rfl, hfrom1_64] at hadd
    exact ⟨blk, hb, hfrom_64, hfrom1_64, hadd⟩

theorem SrcBuf.readByte {tags : TypeEnv} {m : Mem}
    {ob fbId : BlockId} {begPos outPos outCap fromPos rem : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos rem)
    (hfrom_64 : (Int64.ofNat fromPos).toInt = fromPos)
    (hrem : 1 ≤ rem) :
    ∃ u : UInt8, Sem.readVal tags m fbId (Int64.ofNat fromPos) (.int .u8) = some (.int .u8 u.toBitVec) := by
  rcases hsrc with ⟨rfl, h1, h2⟩ | ⟨lo, hi, hro, h1, h2⟩
  · exact hcb.readByte hfrom_64 h1 h2 rfl
  · exact hro.readByte hfrom_64 h1 (by omega) rfl

theorem SrcBuf.advance_writeByte {m m' : Mem}
    {ob fbId : BlockId} {begPos outPos outCap fromPos rem : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hcb' : CursorBuf m' ob begPos (outPos + 1) outCap)
    (hmut : MemMutRange m m' ob outPos (outPos + 1))
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos rem)
    (hrem : 1 ≤ rem) :
    SrcBuf m' ob begPos (outPos + 1) fbId (fromPos + 1) (rem - 1) := by
  rcases hsrc with ⟨rfl, h1, h2⟩ | ⟨lo, hi, hro, h1, h2⟩
  · exact Or.inl ⟨rfl, by omega, by omega⟩
  · have hcb_c := hcb; rcases hcb_c with ⟨_, _, _, hbeg, _⟩
    exact Or.inr ⟨lo, hi, roByteBuf_of_cursorBuf_mut hcb' hmut hbeg hro, by omega, by omega⟩

theorem inffast_copy_byte_vc {prog : Prog} {contracts : ContractEnv} {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap fromPos rem : Nat}
    {stmtRest : List AnnStmt}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hout_fit : outPos + 1 ≤ outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos rem)
    (hrem : 1 ≤ rem)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hk : ∀ m',
      CursorBuf m' ob begPos (outPos + 1) outCap →
      MemMutRange m m' ob outPos (outPos + 1) →
      SrcBuf m' ob begPos (outPos + 1) fbId (fromPos + 1) (rem - 1) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + 1)) }
            with fromPtr := .ptr fbId (Int64.ofNat (fromPos + 1)) }.toEnv,
          stack := [], mem := m', os := os } stmtRest) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.expr (.assign .eq
        (.deref (.incDec .postInc (.var "out")))
        (.deref (.incDec .postInc (.var "from")))) :: stmtRest) := by
  have houtPos_64 : (Int64.ofNat outPos).toInt = outPos := by
    have hcb_c := hcb; rcases hcb_c with ⟨blk, _, _, _, _, _, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; exact int64_ofNat_toInt (by omega)
  have hout1_64 : Int64.ofInt ((Int64.ofNat outPos).toInt + 1) = Int64.ofNat (outPos + 1) := by
    have hcb_c := hcb; rcases hcb_c with ⟨blk, _, _, _, _, _, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this
    apply int64_eq_of_toInt_eq
    rw [houtPos_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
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
  rw [InffastRegs.lookup_from, hrv_from, vcIncDecVarCont_some]
  simp only [List.mem_cons, List.not_mem_nil, CTy.isConst,
    ne_eq, String.reduceEq, true_and]
  refine ⟨by decide, (fun h => by cases h), ?_⟩
  dsimp only [vcBinary, CTy.isPtr, CTy.unqual, isFnCTy]
  simp only [Bool.or_false, Bool.true_and,
    show (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  obtain ⟨blk_f, hb_f, hfromPos_64, _, hfrom_add1⟩ :=
    hsrc.evalPtrAdd_1 (cfg := zlibPointerConfig) (tags := prog.tags) hcb hrem
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, CTy.isPtr, CTy.unqual,
    Bool.true_or, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 1).toInt = (1 : Int) from rfl]
  rw [hfrom_add1]
  dsimp only [Option.map_some, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨fbId, _, rfl⟩, ?_⟩
  intro foff' hfoff'; subst hfoff'
  rw [InffastRegs.set_from]
  dsimp only [vcReadHeapPlace, isNonAggRvalTy, CTy.unqual, sizeofTy, IntKind.bytes]
  obtain ⟨u, hread_u⟩ := hsrc.readByte (tags := prog.tags) hcb hfromPos_64 hrem
  refine ⟨rfl, ⟨blk_f, hb_f⟩, (fun _ h => by cases h), ?_⟩
  rw [hread_u]
  dsimp only [vcAssignPlaceFinish, sizeofTy, IntKind.bytes, Sem.assignOpToBin?,
    vcCast, vcPureCast?, ValScalarTyped]
  have hcb_c := hcb; rcases hcb_c with ⟨blk_o, hb_o, _, _, _, _, _⟩
  obtain ⟨m', hwr', hcb', hmut'⟩ := hcb.writeByte_advance (el := .int .u8) houtPos_64
    (by omega) rfl rfl u.toBitVec
  refine ⟨⟨blk_o, hb_o⟩, (fun _ h => by cases h), ⟨_, rfl⟩, ?_⟩
  have hu_id : ofIntCast IntKind.u8 (valIntNum IntKind.u8 u.toBitVec) = .int .u8 u.toBitVec := by
    dsimp only [ofIntCast, valIntNum, IntKind.signed]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    change BitVec.ofInt 8 ↑u.toBitVec.toNat = u.toBitVec
    apply BitVec.eq_of_toNat_eq
    have := u.toBitVec.isLt
    simp
  change match Sem.writeVal m ob (Int64.ofNat outPos) (.int .u8)
      (ofIntCast IntKind.u8 (valIntNum IntKind.u8 u.toBitVec)) with
    | some m' => _ | none => False
  rw [hu_id, hwr']
  exact hk m' hcb' hmut' (hsrc.advance_writeByte hcb hcb' hmut' hrem)

theorem memMutRange_weaken {m1 m2 : Mem} {b : BlockId} {lo lo' hi hi' : Nat}
    (h : MemMutRange m1 m2 b lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemMutRange m1 m2 b lo' hi' :=
  ⟨h.1, h.2.1, fun blk hb => let ⟨blk', hb', hm, hkeep⟩ := h.2.2 blk hb
    ⟨blk', hb', hm, fun i hi_out => hkeep i (by omega)⟩⟩

theorem memMutRange_trans_step {m0 m1 m2 : Mem} {b : BlockId} {lo cur cur' : Nat}
    (h01 : MemMutRange m0 m1 b lo cur) (h12 : MemMutRange m1 m2 b cur cur')
    (hle1 : lo ≤ cur) (hle2 : cur ≤ cur') :
    MemMutRange m0 m2 b lo cur' :=
  MemMutRange.trans (memMutRange_weaken h01 (Nat.le_refl lo) hle2)
    (memMutRange_weaken h12 hle1 (Nat.le_refl cur'))

theorem vcIntBinOp_gt_u32_i32_2 (a : Nat) (ha : a < 2 ^ 32) :
    (vcIntBinOp .gt .u32 (BitVec.ofNat IntKind.u32.bits a) .i32
      (BitVec.ofInt IntKind.i32.bits 2)).1 ∧
    (vcIntBinOp .gt .u32 (BitVec.ofNat IntKind.u32.bits a) .i32
      (BitVec.ofInt IntKind.i32.bits 2)).2.1 =
        .int .i32 (if decide (a > 2) then (1 : BitVec IntKind.i32.bits) else 0) := by
  unfold vcIntBinOp
  rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  dsimp only [valIntNum, IntKind.signed]
  refine ⟨trivial, ?_⟩
  have h1 : (BitVec.ofInt IntKind.u32.bits
      (BitVec.ofNat IntKind.u32.bits a).toNat).toNat = a := by
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt ha]
    omega
  have h2 : (BitVec.ofInt IntKind.u32.bits
      (BitVec.ofInt IntKind.i32.bits 2).toInt).toNat = 2 := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, Sem.cmpOrd]
  by_cases h : a > 2
  · rw [decide_eq_true h, decide_eq_true (by omega : (a : Int) > ((2 : Nat) : Int))]
  · rw [decide_eq_false h, decide_eq_false (by omega : ¬ (a : Int) > ((2 : Nat) : Int))]

def inffastDecOpCopyBodyAnn : AnnStmt :=
  AnnStmt.ofCStmt (.block [.expr (.assign .eq
    (.deref (.incDec .postInc (.var "out")))
    (.deref (.incDec .postInc (.var "from"))))])

def inffastDecOpCopyInv (ob fbId : BlockId) (begPos outCap lo hi outPos0 fromPos0 op0 : Nat)
    (rv0 : InffastRegs) (m0 : Mem) (os0 : OSState) (_s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ rv' m' outPos' fromPos',
    s = { regs := rv'.toEnv, stack := [], mem := m', os := os0 } ∧
    1 ≤ n ∧ n ≤ op0 ∧ outPos' + n = outPos0 + op0 ∧ fromPos' + n = fromPos0 + op0 ∧
    CursorBuf m' ob begPos outPos' outCap ∧
    MemMutRange m0 m' ob outPos0 outPos' ∧
    ROByteBuf m' fbId lo hi ∧ lo ≤ fromPos' ∧ fromPos' + n ≤ hi ∧
    rv' = { { { rv0 with outPtr := .ptr ob (Int64.ofNat outPos') }
      with fromPtr := .ptr fbId (Int64.ofNat fromPos') }
      with op := .int .u32 (BitVec.ofNat IntKind.u32.bits n) }

def inffastDecOpCopyMeas (s : SymState) : Nat :=
  match s.regs.lookup "op" with | some (v, _) => u32ValNat v | none => 0

def inffastDecOpCopyAnn (ob fbId : BlockId) (begPos outCap lo hi outPos0 fromPos0 op0 : Nat)
    (rv0 : InffastRegs) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  .doWhileLoop inffastDecOpCopyBodyAnn (.incDec .preDec (.var "op"))
    (inffastDecOpCopyInv ob fbId begPos outCap lo hi outPos0 fromPos0 op0 rv0 m0 os0)
    inffastDecOpCopyMeas

theorem inffast_decop_copy_loop_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap lo hi fromPos opv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hro : ROByteBuf m fbId lo hi)
    (hlo : lo ≤ fromPos) (hhi : fromPos + opv ≤ hi)
    (hop_ge : 1 ≤ opv) (hop_u32 : opv < 2 ^ 32)
    (hout_fit : outPos + opv ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv))
    (hk_done : ∀ m',
      CursorBuf m' ob begPos (outPos + opv) outCap →
      MemMutRange m m' ob outPos (outPos + opv) →
      ROByteBuf m' fbId lo hi →
      k.normal
        { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + opv)) }
            with fromPtr := .ptr fbId (Int64.ofNat (fromPos + opv)) }
            with op := .int .u32 0 }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (inffastDecOpCopyAnn ob fbId begPos outCap lo hi outPos fromPos opv rv m os) := by
  let s0 : SymState := { regs := rv.toEnv, stack := [], mem := m, os := os }
  let rvBase := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos) }
    with fromPtr := .ptr fbId (Int64.ofNat fromPos) }
    with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
  have hrvBase_eq : rvBase = rv := by
    cases rv; dsimp only [rvBase] at *; rw [hrv_out, hrv_from, hrv_op]
  have hmeas0 : inffastDecOpCopyMeas s0 = opv := by
    dsimp only [inffastDecOpCopyMeas, s0]
    rw [InffastRegs.lookup_op, hrv_op]
    simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt hop_u32]
  have hinit : inffastDecOpCopyInv ob fbId begPos outCap lo hi outPos fromPos opv rv m os s0
      (inffastDecOpCopyMeas s0) s0 := by
    rw [hmeas0]
    exact ⟨rv, m, outPos, fromPos, rfl, hop_ge, Nat.le_refl _, rfl, rfl, hcb,
      MemMutRange.refl m ob outPos outPos, hro, hlo, hhi, hrvBase_eq.symm⟩
  refine vcStmtGen_doWhileLoop_intro hinit ?_
  intro n s1 ⟨rv', m', outPos', fromPos', hs1, hn_ge, hn_le, hout_sum, hfrom_sum,
    hcb', hmut', hro', hlo', hhi', hrv'_eq⟩
  have hn_le' : n ≤ opv := hmeas0 ▸ hn_le
  subst hs1
  dsimp only [inffastDecOpCopyBodyAnn, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack]
  rw [vcStmtGen_block_cons_mk]
  have hsrc' : SrcBuf m' ob begPos outPos' fbId fromPos' n := Or.inr ⟨lo, hi, hro', hlo', hhi'⟩
  have hrv'_out : rv'.outPtr = .ptr ob (Int64.ofNat outPos') := by rw [hrv'_eq]
  have hrv'_from : rv'.fromPtr = .ptr fbId (Int64.ofNat fromPos') := by rw [hrv'_eq]
  have hrv'_op : rv'.op = .int .u32 (BitVec.ofNat IntKind.u32.bits n) := by rw [hrv'_eq]
  refine inffast_copy_byte_vc hcb' (by omega) hsrc' hn_ge hrv'_out hrv'_from ?_
  intro m'' hcb'' hmut_step hsrc''
  have hmut_total : MemMutRange m m'' ob outPos (outPos' + 1) :=
    memMutRange_trans_step hmut' hmut_step (by omega) (by omega)
  have hcb'_c := hcb'; rcases hcb'_c with ⟨_, _, _, hbeg', _⟩
  have hro'' : ROByteBuf m'' fbId lo hi :=
    roByteBuf_of_cursorBuf_mut hcb'' hmut_step hbeg' hro'
  rw [vcStmtListGen_nil_mk]
  simp only [symState_exitBlock_mk,
    show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
    Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  rw [vcExprR_incDec_var_mk, InffastRegs.lookup_op]
  rw [hrv'_op]
  dsimp only [vcIncDecVarCont_some]
  simp only [List.not_mem_nil, val_int_ne_undef, CTy.isConst,
    not_false_eq_true, true_and]
  dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ↓reduceDIte]
  have hn_lt32 : n < 2 ^ 32 := by omega
  have hsub1 : (vcIntBinOp .add .u32 (BitVec.ofNat IntKind.u32.bits n) .i32
      (BitVec.ofInt IntKind.i32.bits (-1))) =
      (True, .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 1)), .int .u32) := by
    unfold vcIntBinOp
    rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
    dsimp only [valIntNum, IntKind.signed]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofNat IntKind.u32.bits n).toNat +
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
        BitVec.ofNat IntKind.u32.bits (n - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
        Nat.mod_eq_of_lt hn_lt32,
        show (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 from by decide]
      omega
    exact Prod.ext (propext ⟨fun _ => trivial, fun _ h => False.elim h⟩)
      (Prod.ext (congrArg (Val.int .u32) hbv) rfl)
  rw [hsub1]; dsimp only [vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨trivial, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_op]
  rw [show BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits (n - 1))) =
      BitVec.ofNat IntKind.u32.bits (n - 1) by
    apply BitVec.eq_of_toNat_eq
    dsimp only [valIntNum, IntKind.signed]
    rw [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32), BitVec.toNat_ofInt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (↑(2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((n - 1 : Nat) : Int) < (2 ^ 32 : Int)),
      Int.toNat_natCast]]
  dsimp only [vcBranch_int]
  by_cases hn1 : n = 1
  · subst hn1
    have hbv0 : BitVec.ofNat IntKind.u32.bits (1 - 1) = 0 := by decide
    rw [hbv0]
    refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
    have hrv_done :
        { { { rv' with outPtr := .ptr ob (Int64.ofNat (outPos' + 1)) }
            with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 1)) }
            with op := .int .u32 0 } =
        { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + opv)) }
            with fromPtr := .ptr fbId (Int64.ofNat (fromPos + opv)) }
            with op := .int .u32 0 } := by
      rw [hrv'_eq, show outPos' + 1 = outPos + opv by omega,
        show fromPos' + 1 = fromPos + opv by omega]
    rw [hrv_done]
    rw [show outPos' + 1 = outPos + opv by omega] at hcb'' hmut_total
    exact hk_done m'' hcb'' hmut_total hro''
  · have hbv_ne0 : BitVec.ofNat IntKind.u32.bits (n - 1) ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
        Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)] at this
      have hbz : BitVec.toNat (0 : BitVec IntKind.u32.bits) = 0 := rfl
      rw [hbz] at this
      omega
    refine ⟨fun _ => ?_, fun h0 => False.elim (h0 hbv_ne0)⟩
    have hmeas_lt : inffastDecOpCopyMeas
        { regs := { { { rv' with outPtr := .ptr ob (Int64.ofNat (outPos' + 1)) }
            with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 1)) }
            with op := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 1)) }.toEnv,
          stack := [], mem := m'', os := os } = n - 1 := by
      dsimp only [inffastDecOpCopyMeas]
      rw [InffastRegs.lookup_op]
      simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
        Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
    rw [hmeas_lt]
    refine ⟨by omega, _, m'', outPos' + 1, fromPos' + 1, rfl, by omega, by omega,
      by omega, by omega, hcb'', hmut_total, hro'', by omega, by omega, ?_⟩
    rw [hrv'_eq]

def inffastCopyTriplesBodyAnn : AnnStmt :=
  AnnStmt.ofCStmt (.block [
    .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
    .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
    .expr (.assign .eq (.deref (.incDec .postInc (.var "out"))) (.deref (.incDec .postInc (.var "from")))),
    .expr (.assign .subEq (.var "len") (.lit 3 .i32 .none .dec none)) ])

def inffastCopyTriplesInv (isDo : Bool) (ob fbId : BlockId)
    (begPos outCap outPos0 fromPos0 len0 : Nat)
    (rv0 : InffastRegs) (m0 : Mem) (os0 : OSState) (_s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ rv' m' outPos' fromPos',
    s = { regs := rv'.toEnv, stack := [], mem := m', os := os0 } ∧
    n ≤ len0 ∧ (isDo = true → 3 ≤ n) ∧
    outPos' + n = outPos0 + len0 ∧ fromPos' + n = fromPos0 + len0 ∧
    CursorBuf m' ob begPos outPos' outCap ∧
    MemMutRange m0 m' ob outPos0 outPos' ∧
    SrcBuf m' ob begPos outPos' fbId fromPos' n ∧
    rv' = { { { rv0 with outPtr := .ptr ob (Int64.ofNat outPos') }
      with fromPtr := .ptr fbId (Int64.ofNat fromPos') }
      with len := .int .u32 (BitVec.ofNat IntKind.u32.bits n) }

def inffastCopyTriplesMeas (s : SymState) : Nat :=
  match s.regs.lookup "len" with | some (v, _) => u32ValNat v | none => 0

def inffastCopyTriplesWhileAnn (ob fbId : BlockId) (begPos outCap outPos0 fromPos0 len0 : Nat)
    (rv0 : InffastRegs) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  .whileLoop (.binary .gt (.var "len") (.lit 2 .i32 .none .dec none)) inffastCopyTriplesBodyAnn
    (inffastCopyTriplesInv false ob fbId begPos outCap outPos0 fromPos0 len0 rv0 m0 os0)
    inffastCopyTriplesMeas

def inffastCopyTriplesDoAnn (ob fbId : BlockId) (begPos outCap outPos0 fromPos0 len0 : Nat)
    (rv0 : InffastRegs) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  .doWhileLoop inffastCopyTriplesBodyAnn (.binary .gt (.var "len") (.lit 2 .i32 .none .dec none))
    (inffastCopyTriplesInv true ob fbId begPos outCap outPos0 fromPos0 len0 rv0 m0 os0)
    inffastCopyTriplesMeas

theorem inffast_copy_triples_step_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv0 rv' : InffastRegs} {m0 m' : Mem} {os0 : OSState}
    {ob fbId : BlockId} {begPos outCap outPos0 fromPos0 len0 outPos' fromPos' n : Nat}
    (hn_ge : 3 ≤ n) (hn_le : n ≤ len0) (hout_fit : outPos0 + len0 ≤ outCap) (hlen_u32 : len0 < 2 ^ 32)
    (hout_sum : outPos' + n = outPos0 + len0) (hfrom_sum : fromPos' + n = fromPos0 + len0)
    (hcb' : CursorBuf m' ob begPos outPos' outCap)
    (hmut' : MemMutRange m0 m' ob outPos0 outPos')
    (hsrc' : SrcBuf m' ob begPos outPos' fbId fromPos' n)
    (hrv'_eq : rv' = { { { rv0 with outPtr := .ptr ob (Int64.ofNat outPos') }
      with fromPtr := .ptr fbId (Int64.ofNat fromPos') }
      with len := .int .u32 (BitVec.ofNat IntKind.u32.bits n) })
    (hk : ∀ m3,
      CursorBuf m3 ob begPos (outPos' + 3) outCap →
      MemMutRange m0 m3 ob outPos0 (outPos' + 3) →
      SrcBuf m3 ob begPos (outPos' + 3) fbId (fromPos' + 3) (n - 3) →
      k.normal
        { regs := { { { rv0 with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
            with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 3)) }.toEnv,
          stack := [], mem := m3, os := os0 }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv'.toEnv, stack := [], mem := m', os := os0 }
      inffastCopyTriplesBodyAnn := by
  dsimp only [inffastCopyTriplesBodyAnn, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack]
  rw [vcStmtGen_block_cons_mk]
  have hrv'_out : rv'.outPtr = .ptr ob (Int64.ofNat outPos') := by rw [hrv'_eq]
  have hrv'_from : rv'.fromPtr = .ptr fbId (Int64.ofNat fromPos') := by rw [hrv'_eq]
  have hrv'_len : rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits n) := by rw [hrv'_eq]
  refine inffast_copy_byte_vc hcb' (by omega) hsrc' (by omega) hrv'_out hrv'_from ?_
  intro m1 hcb1 hmut1 hsrc1
  refine inffast_copy_byte_vc hcb1 (by omega) hsrc1 (by omega) rfl rfl ?_
  intro m2 hcb2 hmut2 hsrc2
  refine inffast_copy_byte_vc hcb2 (by omega) hsrc2 (by omega) rfl rfl ?_
  intro m3 hcb3 hmut3 hsrc3
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_len]; vc_unfold
  rw [hrv'_len]; vc_unfold
  rw [InffastRegs.lookup_len]
  simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
  rw [bv_sub_u32_i32 n 3 (by decide) (by decide) hn_ge (by omega)]; vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_len]
  simp only [show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
    Nat.sub_self, List.drop_zero]
  have hmut01 : MemMutRange m0 m1 ob outPos0 (outPos' + 1) :=
    memMutRange_trans_step hmut' hmut1 (by omega) (by omega)
  have hmut02 : MemMutRange m0 m2 ob outPos0 (outPos' + 2) :=
    memMutRange_trans_step hmut01 hmut2 (by omega) (by omega)
  have hmut03 : MemMutRange m0 m3 ob outPos0 (outPos' + 3) :=
    memMutRange_trans_step hmut02 hmut3 (by omega) (by omega)
  have hrv3_eq :
      { { { { { { { rv' with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
              with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
              with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
          with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 3)) } =
      { { { rv0 with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
          with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
          with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 3)) } := by
    rw [hrv'_eq]
  rw [show Int.toNat 3 = 3 from rfl,
    show outPos' + 1 + 1 + 1 = outPos' + 3 by omega,
    show fromPos' + 1 + 1 + 1 = fromPos' + 3 by omega]
  rw [hrv3_eq]
  rw [show outPos' + 1 + 1 + 1 = outPos' + 3 by omega] at hcb3 hmut03 hsrc3
  rw [show fromPos' + 1 + 1 + 1 = fromPos' + 3 by omega,
    show n - 1 - 1 - 1 = n - 3 by omega] at hsrc3
  exact hk m3 hcb3 hmut03 hsrc3

theorem inffast_copy_triples_while_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap fromPos lenv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos lenv)
    (hlen_u32 : lenv < 2 ^ 32)
    (hout_fit : outPos + lenv ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hk_done : ∀ m' outPos' fromPos' lenv',
      lenv' ≤ 2 →
      lenv' ≤ lenv →
      outPos' + lenv' = outPos + lenv →
      fromPos' + lenv' = fromPos + lenv →
      CursorBuf m' ob begPos outPos' outCap →
      MemMutRange m m' ob outPos outPos' →
      SrcBuf m' ob begPos outPos' fbId fromPos' lenv' →
      k.normal
        { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos') }
            with fromPtr := .ptr fbId (Int64.ofNat fromPos') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (inffastCopyTriplesWhileAnn ob fbId begPos outCap outPos fromPos lenv rv m os) := by
  let s0 : SymState := { regs := rv.toEnv, stack := [], mem := m, os := os }
  let rvBase := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos) }
    with fromPtr := .ptr fbId (Int64.ofNat fromPos) }
    with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
  have hrvBase_eq : rvBase = rv := by
    cases rv; dsimp only [rvBase] at *; rw [hrv_out, hrv_from, hrv_len]
  have hmeas0 : inffastCopyTriplesMeas s0 = lenv := by
    dsimp only [inffastCopyTriplesMeas, s0]; rw [InffastRegs.lookup_len, hrv_len]
    simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt hlen_u32]
  dsimp only [inffastCopyTriplesWhileAnn]
  rw [vcStmtGen_whileLoop_mk]
  refine ⟨?_, ?_⟩
  · rw [hmeas0]
    exact ⟨rv, m, outPos, fromPos, rfl, Nat.le_refl _, (fun h => by cases h),
      rfl, rfl, hcb, MemMutRange.refl m ob outPos outPos, hsrc, hrvBase_eq.symm⟩
  · intro n s1 ⟨rv', m', outPos', fromPos', hs1, hn_le, _, hout_sum, hfrom_sum,
      hcb', hmut', hsrc', hrv'_eq⟩
    subst hs1
    rw [vcExprR_binary_mk, vcExprR_var_mk, InffastRegs.lookup_len]
    have hrv'_len : rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits n) := by rw [hrv'_eq]
    rw [hrv'_len]
    dsimp only [vcVarCont_some]
    simp only [val_int_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
      CTy.unqual, true_and]
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ofIntCast, ↓reduceDIte]
    have hgt_res := vcIntBinOp_gt_u32_i32_2 n (by omega)
    refine ⟨hgt_res.1, ?_⟩
    rw [hgt_res.2]
    by_cases hgt2 : n > 2
    · rw [decide_eq_true hgt2]; dsimp only [↓reduceIte, vcBranch_int]
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_32_one_ne_zero)⟩
      refine inffast_copy_triples_step_vc (by omega) hn_le hout_fit hlen_u32 hout_sum hfrom_sum
        hcb' hmut' hsrc' hrv'_eq ?_
      intro m3 hcb3 hmut3 hsrc3
      simp only [↓reduceIte]
      have hmeas3 : inffastCopyTriplesMeas
          { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 3)) }.toEnv,
            stack := [], mem := m3, os := os } = n - 3 := by
        dsimp only [inffastCopyTriplesMeas]; rw [InffastRegs.lookup_len]
        simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : n - 3 < 2 ^ 32)]
      rw [hmeas3]
      refine ⟨by omega, _, m3, outPos' + 3, fromPos' + 3, rfl, by omega, (fun h => by cases h),
        by omega, by omega, hcb3, hmut3, hsrc3, rfl⟩
    · rw [decide_eq_false hgt2]; dsimp only [Bool.false_eq_true, ↓reduceIte, vcBranch_int]
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      rw [hrv'_eq]
      exact hk_done m' outPos' fromPos' n (by omega) (hmeas0 ▸ hn_le) hout_sum hfrom_sum hcb' hmut' hsrc'

theorem inffast_copy_triples_do_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap fromPos lenv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos lenv)
    (hlen_ge3 : 3 ≤ lenv) (hlen_u32 : lenv < 2 ^ 32)
    (hout_fit : outPos + lenv ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hk_done : ∀ m' outPos' fromPos' lenv',
      lenv' ≤ 2 →
      lenv' ≤ lenv →
      outPos' + lenv' = outPos + lenv →
      fromPos' + lenv' = fromPos + lenv →
      CursorBuf m' ob begPos outPos' outCap →
      MemMutRange m m' ob outPos outPos' →
      SrcBuf m' ob begPos outPos' fbId fromPos' lenv' →
      k.normal
        { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos') }
            with fromPtr := .ptr fbId (Int64.ofNat fromPos') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (inffastCopyTriplesDoAnn ob fbId begPos outCap outPos fromPos lenv rv m os) := by
  let s0 : SymState := { regs := rv.toEnv, stack := [], mem := m, os := os }
  let rvBase := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos) }
    with fromPtr := .ptr fbId (Int64.ofNat fromPos) }
    with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
  have hrvBase_eq : rvBase = rv := by
    cases rv; dsimp only [rvBase] at *; rw [hrv_out, hrv_from, hrv_len]
  have hmeas0 : inffastCopyTriplesMeas s0 = lenv := by
    dsimp only [inffastCopyTriplesMeas, s0]; rw [InffastRegs.lookup_len, hrv_len]
    simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt hlen_u32]
  dsimp only [inffastCopyTriplesDoAnn]
  refine vcStmtGen_doWhileLoop_intro ?_ ?_
  · rw [hmeas0]
    exact ⟨rv, m, outPos, fromPos, rfl, Nat.le_refl _, (fun _ => hlen_ge3),
      rfl, rfl, hcb, MemMutRange.refl m ob outPos outPos, hsrc, hrvBase_eq.symm⟩
  · intro n s1 ⟨rv', m', outPos', fromPos', hs1, hn_le, hn_ge3, hout_sum, hfrom_sum,
      hcb', hmut', hsrc', hrv'_eq⟩
    subst hs1
    have hn3 : 3 ≤ n := hn_ge3 rfl
    refine inffast_copy_triples_step_vc hn3 hn_le hout_fit hlen_u32 hout_sum hfrom_sum
      hcb' hmut' hsrc' hrv'_eq ?_
    intro m3 hcb3 hmut3 hsrc3
    dsimp only
    rw [vcExprR_binary_mk, vcExprR_var_mk, InffastRegs.lookup_len]
    dsimp only [vcVarCont_some]
    simp only [val_int_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
      CTy.unqual, true_and]
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ofIntCast, ↓reduceDIte]
    have hgt_res := vcIntBinOp_gt_u32_i32_2 (n - 3) (by omega)
    refine ⟨hgt_res.1, ?_⟩
    rw [hgt_res.2]
    by_cases hgt2 : n - 3 > 2
    · rw [decide_eq_true hgt2]; dsimp only [↓reduceIte, vcBranch_int]
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_32_one_ne_zero)⟩
      have hmeas3 : inffastCopyTriplesMeas
          { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 3)) }.toEnv,
            stack := [], mem := m3, os := os } = n - 3 := by
        dsimp only [inffastCopyTriplesMeas]; rw [InffastRegs.lookup_len]
        simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : n - 3 < 2 ^ 32)]
      rw [hmeas3]
      refine ⟨by omega, _, m3, outPos' + 3, fromPos' + 3, rfl, by omega, (fun _ => by omega),
        by omega, by omega, hcb3, hmut3, hsrc3, rfl⟩
    · rw [decide_eq_false hgt2]; dsimp only [Bool.false_eq_true, ↓reduceIte, vcBranch_int]
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      exact hk_done m3 (outPos' + 3) (fromPos' + 3) (n - 3) (by omega) (by omega) (by omega) (by omega)
        hcb3 hmut3 hsrc3

theorem inffast_copy_tail_lt3_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap fromPos lenv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos lenv)
    (hlen_le2 : lenv ≤ 2)
    (hout_fit : outPos + lenv ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hk : ∀ m' outPos' fromPos',
      outPos' = outPos + lenv →
      CursorBuf m' ob begPos outPos' outCap →
      MemMutRange m m' ob outPos outPos' →
      k.normal
        { regs := { { rv with outPtr := .ptr ob (Int64.ofNat outPos') }
            with fromPtr := .ptr fbId (Int64.ofNat fromPos') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      [AnnStmt.ofCStmt inffastCopyTailLt3Stmt] := by
  dsimp only [inffastCopyTailLt3Stmt, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  rw [vcExprR_var_mk, InffastRegs.lookup_len, hrv_len]
  dsimp only [vcVarCont_some]
  simp only [val_int_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
    CTy.unqual, true_and, vcBranch_int]
  rcases show lenv = 0 ∨ lenv = 1 ∨ lenv = 2 by omega with rfl | rfl | rfl
  · refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
    rw [show rv = { { rv with outPtr := .ptr ob (Int64.ofNat outPos) }
        with fromPtr := .ptr fbId (Int64.ofNat fromPos) } from by
      cases rv; dsimp only at *; rw [hrv_out, hrv_from]]
    exact hk m outPos fromPos rfl hcb (MemMutRange.refl m ob outPos outPos)
  · refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_32_one_ne_zero)⟩
    dsimp only [AnnStmt.ofCStmtListWithStack]
    rw [vcStmtGen_block_cons_mk]
    refine inffast_copy_byte_vc hcb (by omega) hsrc (by omega) hrv_out hrv_from ?_
    intro m1 hcb1 hmut1 hsrc1
    dsimp only [AnnStmt.ofCStmtWithStack]
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
    rw [vcExprR_binary_mk, vcExprR_var_mk, InffastRegs.lookup_len, hrv_len]
    dsimp only [vcVarCont_some]
    simp only [val_int_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
      CTy.unqual, true_and]
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ofIntCast, ↓reduceDIte]
    have hgt1 : (vcIntBinOp .gt .u32 (BitVec.ofNat IntKind.u32.bits 1) .i32
        (BitVec.ofInt IntKind.i32.bits 1)).1 ∧
        (vcIntBinOp .gt .u32 (BitVec.ofNat IntKind.u32.bits 1) .i32
          (BitVec.ofInt IntKind.i32.bits 1)).2.1 = .int .i32 0 := by
      unfold vcIntBinOp
      rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
      dsimp only [valIntNum, IntKind.signed]
      refine ⟨trivial, ?_⟩
      decide
    refine ⟨hgt1.1, ?_⟩
    rw [hgt1.2]
    simp only [vcBranch_int]
    refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
    simp only [symState_exitBlock_mk,
      show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
      Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    rw [← hrv_len]
    exact hk m1 (outPos + 1) (fromPos + 1) rfl hcb1 hmut1
  · refine ⟨fun _ => ?_, fun h0 => False.elim (h0 (by decide))⟩
    dsimp only [AnnStmt.ofCStmtListWithStack]
    rw [vcStmtGen_block_cons_mk]
    refine inffast_copy_byte_vc hcb (by omega) hsrc (by omega) hrv_out hrv_from ?_
    intro m1 hcb1 hmut1 hsrc1
    dsimp only [AnnStmt.ofCStmtWithStack]
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
    rw [vcExprR_binary_mk, vcExprR_var_mk, InffastRegs.lookup_len, hrv_len]
    dsimp only [vcVarCont_some]
    simp only [val_int_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
      CTy.unqual, true_and]
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ofIntCast, ↓reduceDIte]
    have hgt2 : (vcIntBinOp .gt .u32 (BitVec.ofNat IntKind.u32.bits 2) .i32
        (BitVec.ofInt IntKind.i32.bits 1)).1 ∧
        (vcIntBinOp .gt .u32 (BitVec.ofNat IntKind.u32.bits 2) .i32
          (BitVec.ofInt IntKind.i32.bits 1)).2.1 = .int .i32 1 := by
      unfold vcIntBinOp
      rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
      dsimp only [valIntNum, IntKind.signed]
      refine ⟨trivial, ?_⟩
      decide
    refine ⟨hgt2.1, ?_⟩
    rw [hgt2.2]
    simp only [vcBranch_int]
    refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_32_one_ne_zero)⟩
    rw [← hrv_len, ← vcStmtListGen_singleton_mk]
    refine inffast_copy_byte_vc
      (rv := { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + 1)) }
        with fromPtr := .ptr fbId (Int64.ofNat (fromPos + 1)) })
      hcb1 (by omega) hsrc1 (by omega) rfl rfl ?_
    intro m2 hcb2 hmut2 hsrc2
    rw [vcStmtListGen_nil_mk]
    simp only [symState_exitBlock_mk,
      show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
      Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    have hmut_tot : MemMutRange m m2 ob outPos (outPos + 2) :=
      memMutRange_trans_step hmut1 hmut2 (by omega) (by omega)
    rw [show outPos + 1 + 1 = outPos + 2 by omega,
        show fromPos + 1 + 1 = fromPos + 2 by omega]
    have hrv2_eq :
        { { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + 1)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos + 1)) }
            with outPtr := .ptr ob (Int64.ofNat (outPos + 2)) }
          with fromPtr := .ptr fbId (Int64.ofNat (fromPos + 2)) } =
        { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + 2)) }
          with fromPtr := .ptr fbId (Int64.ofNat (fromPos + 2)) } := by
      cases rv; rfl
    rw [hrv2_eq]
    exact hk m2 (outPos + 2) (fromPos + 2) rfl hcb2 hmut_tot

/-! ### 3f. `[43]` Chunk B: Dynamic Copy Loops, `inffastCopyWinFBStmt`, & Refill Helpers -/

theorem InffastRegs.toEnv_inj {r1 r2 : InffastRegs} (h : r1.toEnv = r2.toEnv) : r1 = r2 := by
  cases r1; cases r2
  simp only [InffastRegs.toEnv, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at h
  simp [h]

theorem int64_ofNat_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have h' := congrArg Int64.toInt h
  rw [int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)] at h'
  omega

theorem bitVec32_ofNat_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.ofNat IntKind.u32.bits a = BitVec.ofNat IntKind.u32.bits b) : a = b := by
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

def inffastDecOpFBInv (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ ob begPos outCap rv0 fbId lo hi outPos0 fromPos0 op0,
    s0 = { regs := rv0.toEnv, stack := [], mem := s0.mem, os := s0.os } ∧
    rv0.outPtr = .ptr ob (Int64.ofNat outPos0) ∧
    rv0.fromPtr = .ptr fbId (Int64.ofNat fromPos0) ∧
    rv0.op = .int .u32 (BitVec.ofNat IntKind.u32.bits op0) ∧
    1 ≤ op0 ∧ op0 < 2 ^ 32 ∧ outPos0 + op0 ≤ outCap ∧
    CursorBuf s0.mem ob begPos outPos0 outCap ∧
    ROByteBuf s0.mem fbId lo hi ∧ lo ≤ fromPos0 ∧ fromPos0 + op0 ≤ hi ∧
    inffastDecOpCopyInv ob fbId begPos outCap lo hi outPos0 fromPos0 op0 rv0 s0.mem s0.os s0 n s

def inffastDecOpFBAnn : AnnStmt :=
  .doWhileLoop inffastDecOpCopyBodyAnn (.incDec .preDec (.var "op"))
    inffastDecOpFBInv inffastDecOpCopyMeas

theorem inffastDecOpFBAnn_erase :
    inffastDecOpFBAnn.erase = inffastDecOpCopyStmt := rfl

theorem inffast_decop_copy_fb_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap lo hi fromPos opv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hro : ROByteBuf m fbId lo hi)
    (hlo : lo ≤ fromPos) (hhi : fromPos + opv ≤ hi)
    (hop_ge : 1 ≤ opv) (hop_u32 : opv < 2 ^ 32)
    (hout_fit : outPos + opv ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv))
    (hk_done : ∀ m',
      CursorBuf m' ob begPos (outPos + opv) outCap →
      MemMutRange m m' ob outPos (outPos + opv) →
      ROByteBuf m' fbId lo hi →
      k.normal
        { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + opv)) }
            with fromPtr := .ptr fbId (Int64.ofNat (fromPos + opv)) }
            with op := .int .u32 0 }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      inffastDecOpFBAnn := by
  let s0 : SymState := { regs := rv.toEnv, stack := [], mem := m, os := os }
  let rvBase := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos) }
    with fromPtr := .ptr fbId (Int64.ofNat fromPos) }
    with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
  have hrvBase_eq : rvBase = rv := by
    cases rv; dsimp only [rvBase] at *; rw [hrv_out, hrv_from, hrv_op]
  have hmeas0 : inffastDecOpCopyMeas s0 = opv := by
    dsimp only [inffastDecOpCopyMeas, s0]; rw [InffastRegs.lookup_op, hrv_op]
    simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt hop_u32]
  refine vcStmtGen_doWhileLoop_intro ?_ ?_
  · rw [hmeas0]
    exact ⟨ob, begPos, outCap, rv, fbId, lo, hi, outPos, fromPos, opv, rfl, hrv_out, hrv_from, hrv_op,
      hop_ge, hop_u32, hout_fit, hcb, hro, hlo, hhi,
      rv, m, outPos, fromPos, rfl, hop_ge, Nat.le_refl _, rfl, rfl, hcb,
      MemMutRange.refl m ob outPos outPos, hro, hlo, hhi, hrvBase_eq.symm⟩
  · intro n s1 ⟨ob0, begPos0, outCap0, rv0, fbId0, lo0, hi0, outPos0, fromPos0, op0,
      hs0_eq, hrv0_out, hrv0_from, hrv0_op,
      hop0_ge, hop0_u32, hout0_fit, hcb0, hro0, hlo0, hhi0,
      rv', m', outPos', fromPos', hs1, hn_ge, hn_le, hout_sum, hfrom_sum,
      hcb', hmut', hro', hlo', hhi', hrv'_eq⟩
    have hrv0_eq : rv0 = rv := InffastRegs.toEnv_inj (congrArg SymState.regs hs0_eq).symm
    subst rv0
    have hob_out_eq : ob0 = ob ∧ outPos0 = outPos := by
      have hp : Val.ptr ob0 (Int64.ofNat outPos0) = Val.ptr ob (Int64.ofNat outPos) :=
        hrv0_out.symm.trans hrv_out
      injection hp with hob hoff
      refine ⟨hob, ?_⟩
      have hlt1 : outPos0 < 2 ^ 63 := by
        rcases hcb0 with ⟨blk0, _, _, _, _, hsz0, _⟩
        have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have hlt2 : outPos < 2 ^ 63 := by
        rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
        have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
      exact int64_ofNat_inj hlt1 hlt2 hoff
    rcases hob_out_eq with ⟨hob_eq, hout0_eq⟩
    subst ob0 outPos0
    have hfb_from_eq : fbId0 = fbId ∧ fromPos0 = fromPos := by
      have hp : Val.ptr fbId0 (Int64.ofNat fromPos0) = Val.ptr fbId (Int64.ofNat fromPos) :=
        hrv0_from.symm.trans hrv_from
      injection hp with hfb hoff
      refine ⟨hfb, ?_⟩
      have hlt1 : fromPos0 < 2 ^ 63 := by
        rcases hro0 with ⟨blk0, _, _, hsz0, _⟩
        have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have hlt2 : fromPos < 2 ^ 63 := by
        rcases hro with ⟨blk, _, _, hsz, _⟩
        have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
      exact int64_ofNat_inj hlt1 hlt2 hoff
    rcases hfb_from_eq with ⟨hfb_eq, hfrom_eq⟩
    subst fbId0 fromPos0
    have hop0_eq : op0 = opv := by
      have hp : Val.int .u32 (BitVec.ofNat IntKind.u32.bits op0) =
          Val.int .u32 (BitVec.ofNat IntKind.u32.bits opv) := hrv0_op.symm.trans hrv_op
      injection hp with _ hbv
      exact bitVec32_ofNat_inj hop0_u32 hop_u32 hbv
    subst op0
    have hn_le' : n ≤ opv := hmeas0 ▸ hn_le
    subst hs1
    dsimp only [inffastDecOpCopyBodyAnn, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
      AnnStmt.ofCStmtListWithStack]
    rw [vcStmtGen_block_cons_mk]
    have hsrc' : SrcBuf m' ob begPos0 outPos' fbId fromPos' n := Or.inr ⟨lo0, hi0, hro', hlo', hhi'⟩
    have hrv'_out : rv'.outPtr = .ptr ob (Int64.ofNat outPos') := by rw [hrv'_eq]
    have hrv'_from : rv'.fromPtr = .ptr fbId (Int64.ofNat fromPos') := by rw [hrv'_eq]
    have hrv'_op : rv'.op = .int .u32 (BitVec.ofNat IntKind.u32.bits n) := by rw [hrv'_eq]
    refine inffast_copy_byte_vc hcb' (by omega) hsrc' hn_ge hrv'_out hrv'_from ?_
    intro m'' hcb'' hmut_step hsrc''
    have hmut_total : MemMutRange m m'' ob outPos (outPos' + 1) :=
      memMutRange_trans_step hmut' hmut_step (by omega) (by omega)
    have hcb'_c := hcb'; rcases hcb'_c with ⟨_, _, _, hbeg', _⟩
    have hro'' : ROByteBuf m'' fbId lo0 hi0 :=
      roByteBuf_of_cursorBuf_mut hcb'' hmut_step hbeg' hro'
    rw [vcStmtListGen_nil_mk]
    simp only [symState_exitBlock_mk,
      show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
      Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    rw [vcExprR_incDec_var_mk, InffastRegs.lookup_op, hrv'_op]
    dsimp only [vcIncDecVarCont_some]
    simp only [List.not_mem_nil, val_int_ne_undef, CTy.isConst, not_false_eq_true, true_and]
    dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ↓reduceDIte]
    have hn_lt32 : n < 2 ^ 32 := by omega
    have hsub1 : (vcIntBinOp .add .u32 (BitVec.ofNat IntKind.u32.bits n) .i32
        (BitVec.ofInt IntKind.i32.bits (-1))) =
        (True, .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 1)), .int .u32) := by
      unfold vcIntBinOp
      rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
      dsimp only [valIntNum, IntKind.signed]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofNat IntKind.u32.bits n).toNat +
          BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
          BitVec.ofNat IntKind.u32.bits (n - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
          Nat.mod_eq_of_lt hn_lt32,
          show (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 from by decide]
        omega
      exact Prod.ext (propext ⟨fun _ => trivial, fun _ h => False.elim h⟩)
        (Prod.ext (congrArg (Val.int .u32) hbv) rfl)
    rw [hsub1]; dsimp only [vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
    refine ⟨trivial, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
    rw [InffastRegs.set_op]
    rw [show BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits (n - 1))) =
        BitVec.ofNat IntKind.u32.bits (n - 1) by
      apply BitVec.eq_of_toNat_eq
      dsimp only [valIntNum, IntKind.signed]
      rw [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
        Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32), BitVec.toNat_ofInt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (↑(2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((n - 1 : Nat) : Int) < (2 ^ 32 : Int)),
        Int.toNat_natCast]]
    dsimp only [vcBranch_int]
    by_cases hn1 : n = 1
    · subst hn1
      have hbv0 : BitVec.ofNat IntKind.u32.bits (1 - 1) = 0 := by decide
      rw [hbv0]
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      have hrv_done :
          { { { rv' with outPtr := .ptr ob (Int64.ofNat (outPos' + 1)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 1)) }
              with op := .int .u32 0 } =
          { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + opv)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos + opv)) }
              with op := .int .u32 0 } := by
        rw [hrv'_eq, show outPos' + 1 = outPos + opv by omega,
          show fromPos' + 1 = fromPos + opv by omega]
      rw [hrv_done]
      rw [show outPos' + 1 = outPos + opv by omega] at hcb'' hmut_total
      have hbeg0_le : begPos0 ≤ outPos := by rcases hcb0 with ⟨_, _, _, h, _⟩; exact h
      have hcb_out : CursorBuf m'' ob begPos (outPos + opv) outCap :=
        cursorBuf_reanchor hcb hcb'' hmut_total hbeg0_le (by omega) hout_fit
      have hro_m : ROByteBuf m'' fbId lo hi := by
        have hcb_c := hcb; rcases hcb_c with ⟨_, _, _, hbeg, _⟩
        exact roByteBuf_of_cursorBuf_mut hcb_out hmut_total hbeg hro
      exact hk_done m'' hcb_out hmut_total hro_m
    · have hbv_ne0 : BitVec.ofNat IntKind.u32.bits (n - 1) ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)] at this
        have hbz : BitVec.toNat (0 : BitVec IntKind.u32.bits) = 0 := rfl
        rw [hbz] at this; omega
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 hbv_ne0)⟩
      have hmeas_lt : inffastDecOpCopyMeas
          { regs := { { { rv' with outPtr := .ptr ob (Int64.ofNat (outPos' + 1)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 1)) }
              with op := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 1)) }.toEnv,
            stack := [], mem := m'', os := os } = n - 1 := by
        dsimp only [inffastDecOpCopyMeas]; rw [InffastRegs.lookup_op]
        simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
      rw [hmeas_lt]
      refine ⟨by omega, ob, begPos0, outCap0, rv, fbId, lo0, hi0, outPos, fromPos, opv,
        rfl, hrv_out, hrv_from, hrv_op,
        hop_ge, hop_u32, hout0_fit, hcb0, hro0, hlo0, hhi0,
        _, m'', outPos' + 1, fromPos' + 1, rfl, by omega, by omega,
        by omega, by omega, hcb'', hmut_total, hro'', by omega, by omega, ?_⟩
      rw [hrv'_eq]

def inffastCopyTriplesFBInv (isDo : Bool)
    (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ ob begPos outCap rv0 fbId outPos0 fromPos0 len0,
    s0 = { regs := rv0.toEnv, stack := [], mem := s0.mem, os := s0.os } ∧
    rv0.outPtr = .ptr ob (Int64.ofNat outPos0) ∧
    rv0.fromPtr = .ptr fbId (Int64.ofNat fromPos0) ∧
    rv0.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len0) ∧
    len0 < 2 ^ 32 ∧ outPos0 + len0 ≤ outCap ∧
    CursorBuf s0.mem ob begPos outPos0 outCap ∧
    SrcBuf s0.mem ob begPos outPos0 fbId fromPos0 len0 ∧
    inffastCopyTriplesInv isDo ob fbId begPos outCap outPos0 fromPos0 len0 rv0 s0.mem s0.os s0 n s

def inffastCopyTriplesWhileFBAnn : AnnStmt :=
  .whileLoop (.binary .gt (.var "len") (.lit 2 .i32 .none .dec none)) inffastCopyTriplesBodyAnn
    (inffastCopyTriplesFBInv false) inffastCopyTriplesMeas

def inffastCopyTriplesDoFBAnn : AnnStmt :=
  .doWhileLoop inffastCopyTriplesBodyAnn (.binary .gt (.var "len") (.lit 2 .i32 .none .dec none))
    (inffastCopyTriplesFBInv true) inffastCopyTriplesMeas

theorem inffastCopyTriplesWhileFBAnn_erase :
    inffastCopyTriplesWhileFBAnn.erase = inffastCopyTriplesWhileStmt := rfl

theorem inffastCopyTriplesDoFBAnn_erase :
    inffastCopyTriplesDoFBAnn.erase = inffastCopyTriplesDoStmt := rfl

end Zlib.Proof
