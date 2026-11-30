import Zlib.Proof.Gzread.Rd.ReadLoop

/-! # `gz_read` loop: the body block, and VC lemmas for the stack slot `n` (`Zlib.Proof.GzreadRdLoop1`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdV (x : String) : CExpr := CExpr.var x
abbrev gzrdHave : CExpr := ((CExpr.var "state").arrow "x").member "have"
abbrev gzrdNext : CExpr := ((CExpr.var "state").arrow "x").member "next"

abbrev gzrdS1 : AnnStmt :=
  .expr (CExpr.assign AssignOp.eq (gzrdV "n") (CExpr.cast (CTy.int IntKind.u32) (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 1)))))
abbrev gzrdS2 : AnnStmt :=
  .ifStmt (CExpr.binary BinOp.gt (gzrdV "n") (gzrdV "len"))
    (.expr (CExpr.assign AssignOp.eq (gzrdV "n") (CExpr.cast (CTy.int IntKind.u32) (gzrdV "len")))) none
abbrev gzrdS3 : AnnStmt :=
  .expr (CExpr.assign AssignOp.eq (gzrdV "n") ((CExpr.var "gz_room").call [gzrdV "state", gzrdV "n"]))
abbrev gzrdS4 : AnnStmt :=
  .ifStmt ((CExpr.binary BinOp.eq (gzrdV "n") (CExpr.lit (Int.ofNat 0))).logAnd gzrdHave)
    (.block [.expr (CExpr.assign AssignOp.eq gzrdHave (CExpr.lit (Int.ofNat 0))),
      .expr ((CExpr.var "gz_error").call [gzrdV "state", (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 3))).paren,
        CExpr.strLit "position overflow"]),
      .breakStmt]) none
abbrev gzrdCopyArm : AnnStmt :=
  .block [.ifStmt (CExpr.binary BinOp.lt gzrdHave (gzrdV "n")) (.expr (CExpr.assign AssignOp.eq (gzrdV "n") gzrdHave)) none,
    .expr ((CExpr.var "memcpy").call [gzrdV "buf", gzrdNext, gzrdV "n"]),
    .expr (CExpr.assign AssignOp.addEq gzrdNext (gzrdV "n")),
    .expr (CExpr.assign AssignOp.subEq gzrdHave (gzrdV "n")),
    .ifStmt (CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err") (CExpr.lit (Int.ofNat 0)))
      (.expr (CExpr.assign AssignOp.eq (gzrdV "err") (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 1))))) none]
abbrev gzrdEofArm : AnnStmt :=
  .block [.ifStmt
      ((CExpr.binary BinOp.eq ((CExpr.var "state").arrow "how")
            (CExpr.lit (Int.ofNat 2) IntKind.i32 LitSuffix.none LitRadix.dec (some "GZIP"))).logAnd
        (CExpr.binary BinOp.eq ((CExpr.var "state").arrow "err") (CExpr.lit (Int.ofNat 0))))
      (.expr ((CExpr.var "gz_error").call [gzrdV "state", (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 5))).paren,
        CExpr.strLit "unexpected end of file"])) none,
    .breakStmt]
abbrev gzrdFetchArm : AnnStmt :=
  .block [.ifStmt
      ((CExpr.binary BinOp.eq ((CExpr.var "gz_fetch").call [gzrdV "state"]) (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 1)))).logAnd
        (CExpr.binary BinOp.eq gzrdHave (CExpr.lit (Int.ofNat 0))))
      (.expr (CExpr.assign AssignOp.eq (gzrdV "err") (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 1))))) none,
    .continueStmt]
abbrev gzrdLoadArm : AnnStmt :=
  .expr (CExpr.assign AssignOp.eq (gzrdV "err") ((CExpr.var "gz_load").call
    [gzrdV "state", CExpr.cast (CTy.int IntKind.u8).ptr (gzrdV "buf"), gzrdV "n", (gzrdV "n").addrOf]))
abbrev gzrdDecompArm : AnnStmt :=
  .block [.expr (CExpr.assign AssignOp.eq (((CExpr.var "state").arrow "strm").member "avail_out") (gzrdV "n")),
    .expr (CExpr.assign AssignOp.eq (((CExpr.var "state").arrow "strm").member "next_out")
      (CExpr.cast (CTy.int IntKind.u8).ptr (gzrdV "buf"))),
    .expr (CExpr.assign AssignOp.eq (gzrdV "err") ((CExpr.var "gz_decomp").call [gzrdV "state"])),
    .expr (CExpr.assign AssignOp.eq (gzrdV "n") gzrdHave),
    .expr (CExpr.assign AssignOp.eq gzrdHave (CExpr.lit (Int.ofNat 0)))]
abbrev gzrdS5 : AnnStmt :=
  .ifStmt gzrdHave gzrdCopyArm
    (some (.ifStmt (((CExpr.var "state").arrow "eof").logAnd
        (CExpr.binary BinOp.eq (((CExpr.var "state").arrow "strm").member "avail_in") (CExpr.lit (Int.ofNat 0))))
      gzrdEofArm
      (some (.ifStmt ((CExpr.binary BinOp.eq ((CExpr.var "state").arrow "how")
            (CExpr.lit (Int.ofNat 0) IntKind.i32 LitSuffix.none LitRadix.dec (some "LOOK"))).logOr
          (CExpr.binary BinOp.lt (gzrdV "n")
            (CExpr.binary BinOp.shl ((CExpr.var "state").arrow "size") (CExpr.lit (Int.ofNat 1))).paren))
        gzrdFetchArm
        (some (.ifStmt (CExpr.binary BinOp.eq ((CExpr.var "state").arrow "how")
              (CExpr.lit (Int.ofNat 1) IntKind.i32 LitSuffix.none LitRadix.dec (some "COPY")))
          gzrdLoadArm (some gzrdDecompArm)))))))
abbrev gzrdAcct : List AnnStmt :=
  [.expr (CExpr.assign AssignOp.subEq (gzrdV "len") (gzrdV "n")),
    .expr (CExpr.assign AssignOp.eq (gzrdV "buf")
      (CExpr.binary BinOp.add (CExpr.cast (CTy.int IntKind.i8).ptr (gzrdV "buf")) (gzrdV "n"))),
    .expr (CExpr.assign AssignOp.addEq (gzrdV "got") (gzrdV "n")),
    .expr (CExpr.assign AssignOp.addEq (((CExpr.var "state").arrow "x").member "pos") (gzrdV "n"))]

theorem gzrd_readLoopBody_eq (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    gzrdReadLoopBody inv meas = .block ([gzrdS1, gzrdS2, gzrdS3, gzrdS4, gzrdS5] ++ gzrdAcct) := rfl

end Zlib.Proof.GzreadRd
