import Zlib.Proof.Deflate.Main.Gz.Ann

/-!
# `deflate()` NAME / COMMENT — the re-annotated then-branch, unfolded (`Zlib.Proof.DeflateMainGzLoopA`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `HCRC_UPDATE(beg)` with the trivial annotation. -/
def dmgHcrcU : AnnStmt :=
  (AnnStmt.block [.ifStmt ((((CExpr.var "s").arrow "gzhead").arrow "hcrc").logAnd
      (.binary .gt ((CExpr.var "s").arrow "pending") (CExpr.var "beg").paren))
    (.expr (.assign .eq ((CExpr.var "strm").arrow "adler") ((CExpr.var "crc32_z").call
      [(CExpr.var "strm").arrow "adler", .binary .add ((CExpr.var "s").arrow "pending_buf") (CExpr.var "beg").paren,
       .binary .sub ((CExpr.var "s").arrow "pending") (CExpr.var "beg").paren]))) none]).doWhileLoop
    (CExpr.lit 0) dmgTrivLoop.inv dmgTrivLoop.meas

def dmgFullIf : AnnStmt :=
  .ifStmt (.binary .eq ((CExpr.var "s").arrow "pending") ((CExpr.var "s").arrow "pending_buf_size"))
    (.block [dmgHcrcU, dmgFpCall, dmgIfPend, .expr (.assign .eq (.var "beg") (.lit 0))]) none

def dmgRdC (fld : String) : AnnStmt :=
  .expr (.assign .eq (.var "val") ((((CExpr.var "s").arrow "gzhead").arrow fld).index
    (.incDec .postInc ((CExpr.var "s").arrow "gzindex"))))

def dmgPutV : AnnStmt :=
  .block [.expr (.assign .eq (((CExpr.var "s").arrow "pending_buf").index
    (.incDec .postInc ((CExpr.var "s").arrow "pending")))
    (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (CExpr.var "val").paren))]

def dmgBodyC (fld : String) : AnnStmt := .block [dmgFullIf, dmgRdC fld, dmgPutV]

def dmgDeclBeg : AnnStmt :=
  .decl { name := "beg", ty := .typedef "ulg" (.int .u64), init? := some (.expr ((CExpr.var "s").arrow "pending")) }
def dmgDeclVal : AnnStmt := .decl { name := "val", ty := .int .i32 }

def dmgLoopC (fld : String) (L : LoopAnn) : AnnStmt :=
  .doWhileLoop (dmgBodyC fld) (.binary .ne (.var "val") (.lit 0)) L.inv L.meas

theorem dmg_u3 (L : LoopAnn) : dmgU 3 L = .block [dmgDeclBeg, dmgDeclVal, dmgLoopC "comment" L, dmgHcrcU] := by
  unfold dmgU
  dsimp only [dmgIfTC, dmgCStmts, deflateTU_fn_deflate]
  simp only [List.drop, List.take, List.headD]
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, dmgCfg, List.contains_nil, Bool.false_eq_true,
    ↓reduceIte, List.any_nil, List.any_cons]
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true]
  rfl

theorem dmg_u2 (L : LoopAnn) : dmgU 2 L = .block [dmgDeclBeg, dmgDeclVal, dmgLoopC "name" L, dmgHcrcU,
    .expr (.assign .eq ((CExpr.var "s").arrow "gzindex") (.lit 0))] := by
  unfold dmgU
  dsimp only [dmgIfTC, dmgCStmts, deflateTU_fn_deflate]
  simp only [List.drop, List.take, List.headD]
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, dmgCfg, List.contains_nil, Bool.false_eq_true,
    ↓reduceIte, List.any_nil, List.any_cons]
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true]
  rfl

end Zlib.Proof.DeflateMainGz
