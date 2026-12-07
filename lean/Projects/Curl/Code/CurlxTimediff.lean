import Core

/-!
# Auto-translated Core-IR unit: `timediff.c` (`Curl.Code.CurlxTimediff`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.CurlxTimediff

open Core

def tu : Core.TranslationUnit where
  tuId := "timediff.c"
  cFile := "timediff.c"
  includes := ["\"curlx/timediff.h\""]
  tags := [
    { tag := "timeval", isUnion := false, size := 16, align := 8, fields := [{ name := "tv_sec", offset := 0, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "tv_usec", offset := 8, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }] }
  ]
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "curlx_mstotv"⟩
      retTy := (Core.CTy.ptr (Core.CTy.structTy "timeval"))
      params := [("tv", (Core.CTy.ptr (Core.CTy.structTy "timeval"))), ("ms", (Core.CTy.int Core.IntKind.i64))]
      variadic := false
      locals := []
      body := (Core.Stmt.seq
          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "tv" (Core.CTy.ptr (Core.CTy.structTy "timeval"))) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.returnStmt (some (Core.Expr.nullPtr (Core.CTy.structTy "timeval"))))
            Core.Stmt.skip)
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "ms" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.nullPtr (Core.CTy.structTy "timeval"))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "ms" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.scope [{ name := "tv_sec", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "tv_usec", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "tv_sec" (Core.Expr.binary Core.BinOp.div (Core.Expr.var "ms" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1000 : Int))) (Core.CTy.int Core.IntKind.i64)))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "tv_usec" (Core.Expr.binary Core.BinOp.mul (Core.Expr.binary Core.BinOp.mod (Core.Expr.var "ms" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1000 : Int))) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1000 : Int))) (Core.CTy.int Core.IntKind.i64)))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t0" (Core.Expr.var "tv_sec" (Core.CTy.int Core.IntKind.i64)))
                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "tv" (Core.CTy.ptr (Core.CTy.structTy "timeval"))) "timeval" "tv_sec") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i64))))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t1" (Core.Expr.var "tv_usec" (Core.CTy.int Core.IntKind.i64)))
                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "tv" (Core.CTy.ptr (Core.CTy.structTy "timeval"))) "timeval" "tv_usec") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i64))))))))
                (Core.Stmt.scope [{ name := "__t2", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t2" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "tv" (Core.CTy.ptr (Core.CTy.structTy "timeval"))) "timeval" "tv_sec") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i64))))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t3" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "tv" (Core.CTy.ptr (Core.CTy.structTy "timeval"))) "timeval" "tv_usec") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i64)))))))
              (Core.Stmt.returnStmt (some (Core.Expr.var "tv" (Core.CTy.ptr (Core.CTy.structTy "timeval"))))))))
    },
    {
      sym := ⟨none, "curlx_tvtoms"⟩
      retTy := (Core.CTy.int Core.IntKind.i64)
      params := [("tv", (Core.CTy.ptr (Core.CTy.structTy "timeval")))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "tv" (Core.CTy.ptr (Core.CTy.structTy "timeval"))) "timeval" "tv_sec") (Core.CTy.int Core.IntKind.i64))
          (Core.Stmt.seq
            (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "tv" (Core.CTy.ptr (Core.CTy.structTy "timeval"))) "timeval" "tv_usec") (Core.CTy.int Core.IntKind.i64))
            (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1000 : Int))) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.binary Core.BinOp.div (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1000 : Int))) (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))))))
    }
  ]
  contracts := []

end Curl.Code.CurlxTimediff
