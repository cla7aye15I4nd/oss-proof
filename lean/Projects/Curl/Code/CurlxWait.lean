import Core

/-!
# Auto-translated Core-IR unit: `wait.c` (`Curl.Code.CurlxWait`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.CurlxWait

open Core

def tu : Core.TranslationUnit where
  tuId := "wait.c"
  cFile := "wait.c"
  includes := ["\"curl_setup.h\"", "<sys/select.h>", "\"curlx/timediff.h\"", "\"curlx/wait.h\""]
  tags := [
    { tag := "timeval", isUnion := false, size := 16, align := 8, fields := [{ name := "tv_sec", offset := 0, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "tv_usec", offset := 8, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "__errno_location"⟩, retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), params := [], variadic := false },
    { sym := ⟨none, "curlx_mstotv"⟩, retTy := (Core.CTy.ptr (Core.CTy.structTy "timeval")), params := [(Core.CTy.ptr (Core.CTy.structTy "timeval")), (Core.CTy.int Core.IntKind.i64)], variadic := false },
    { sym := ⟨none, "select"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.ptr (Core.CTy.structTy "timeval"))], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "curlx_wait_ms"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("timeout_ms", (Core.CTy.int Core.IntKind.i64))]
      variadic := false
      locals := [{ name := "r", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "r" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "timeout_ms" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "timeout_ms" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.scope [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "__errno_location"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) [] false) [])
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (22 : Int)))
                        (Core.Stmt.store (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))))
                    (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))))
                Core.Stmt.skip)
              (Core.Stmt.seq
                (Core.Stmt.scope [{ name := "pending_tv", ty := (Core.CTy.structTy "timeval"), isAddressTaken := true }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.structTy "timeval")), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "curlx_mstotv"⟩ (Core.CTy.ptr (Core.CTy.structTy "timeval")) [(Core.CTy.ptr (Core.CTy.structTy "timeval")), (Core.CTy.int Core.IntKind.i64)] false) [(Core.Expr.addrOfLocal "pending_tv" (Core.CTy.structTy "timeval")), (Core.Expr.var "timeout_ms" (Core.CTy.int Core.IntKind.i64))])
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "select"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.ptr (Core.CTy.structTy "timeval"))] false) [(Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i32)), (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i32)), (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i32)), (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.structTy "timeval")))])
                      (Core.Stmt.setLocal "r" (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32))))))
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.scope [{ name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "__errno_location"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) [] false) [])
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t6" (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.setLocal "__t4" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                          (Core.Stmt.setLocal "__t4" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                        (Core.Stmt.ifElse (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.setLocal "r" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                          (Core.Stmt.setLocal "r" (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))))
                    Core.Stmt.skip)
                  (Core.Stmt.returnStmt (some (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)))))))))
    }
  ]
  contracts := []

end Curl.Code.CurlxWait
