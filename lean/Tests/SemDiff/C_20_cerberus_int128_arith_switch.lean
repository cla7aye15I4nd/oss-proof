import Core

/-!
# Auto-translated Core-IR unit: `20_cerberus_int128_arith_switch.c` (`Tests.SemDiff.C_20_cerberus_int128_arith_switch`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_20_cerberus_int128_arith_switch

open Core

def tu : Core.TranslationUnit where
  tuId := "20_cerberus_int128_arith_switch.c"
  cFile := "20_cerberus_int128_arith_switch.c"
  includes := []
  tags := []
  globals := []
  extProtos := []
  constAsserts := [("alignof(i128)", (16 : Int)), ("alignof(u128)", (16 : Int)), ("sizeof(i128)", (16 : Int))]
  fns := [
    {
      sym := ⟨some "20_cerberus_int128_arith_switch.c", "sw_u128"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("x", (Core.CTy.int Core.IntKind.u128))]
      variadic := false
      locals := []
      body := (Core.Stmt.switchStmt (Core.Expr.var "x" (Core.CTy.int Core.IntKind.u128))
          (Core.Stmt.switchCase (some (18446744073709551616 : Int))
            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
            (Core.Stmt.switchCase (some (340282366920938463463374607431768211454 : Int))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
              (Core.Stmt.switchCase (some (3 : Int))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                (Core.Stmt.switchCase none
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                  Core.Stmt.skip)))))
    },
    {
      sym := ⟨some "20_cerberus_int128_arith_switch.c", "check_arith"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "a", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "umax", ty := (Core.CTy.int Core.IntKind.u128), isAddressTaken := false }, { name := "imax", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "imin", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "a" (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i64 (81985529216486895 : Int))) (Core.Expr.intLit Core.IntKind.i32 (64 : Int)) (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.u64 (18364758544493064720 : Int))) (Core.CTy.int Core.IntKind.i128)))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "umax" (Core.Expr.unary Core.UnOp.bitNot (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.u128)))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "imax" (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.binary Core.BinOp.shr (Core.Expr.var "umax" (Core.CTy.int Core.IntKind.u128)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.u128))))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "imin" (Core.Expr.binary Core.BinOp.sub (Core.Expr.unary Core.UnOp.neg (Core.Expr.var "imax" (Core.CTy.int Core.IntKind.i128)) (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i128)))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.intLit Core.IntKind.u64 (16 : Int)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (16 : Int))) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                          Core.Stmt.skip)
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.intLit Core.IntKind.u64 (16 : Int)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (16 : Int))) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                            Core.Stmt.skip)
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.intLit Core.IntKind.u64 (16 : Int)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (16 : Int))) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                              Core.Stmt.skip)
                            Core.Stmt.skip)
                          (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                            Core.Stmt.skip)))))
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.binary Core.BinOp.shr (Core.Expr.var "a" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i32 (64 : Int)) (Core.CTy.int Core.IntKind.i128))) (Core.Expr.intLit Core.IntKind.u64 (81985529216486895 : Int)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "a" (Core.CTy.int Core.IntKind.i128))) (Core.Expr.intLit Core.IntKind.u64 (18364758544493064720 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.add (Core.Expr.var "umax" (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                            (Core.Stmt.setLocal "__t1" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.var "umax" (Core.CTy.int Core.IntKind.u128)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                          (Core.Stmt.ifElse (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                            Core.Stmt.skip))
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.add (Core.Expr.var "imax" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.var "imin" (Core.CTy.int Core.IntKind.i128)) (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                            Core.Stmt.skip)
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.div (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (7 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                (Core.Stmt.setLocal "__t2" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.mod (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (7 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                              (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (6 : Int))))
                                Core.Stmt.skip))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.shr (Core.Expr.var "imin" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i32 (127 : Int)) (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "__t3" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                  (Core.Stmt.setLocal "__t3" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.shr (Core.Expr.var "umax" (Core.CTy.int Core.IntKind.u128)) (Core.Expr.intLit Core.IntKind.i32 (127 : Int)) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                (Core.Stmt.ifElse (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (7 : Int))))
                                  Core.Stmt.skip))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))))))))
    },
    {
      sym := ⟨some "20_cerberus_int128_arith_switch.c", "check_switch"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "20_cerberus_int128_arith_switch.c", "sw_u128"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u128)] false) [(Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.Expr.intLit Core.IntKind.i32 (64 : Int)) (Core.CTy.int Core.IntKind.u128))])
            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨some "20_cerberus_int128_arith_switch.c", "sw_u128"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u128)] false) [(Core.Expr.binary Core.BinOp.sub (Core.Expr.unary Core.UnOp.bitNot (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u128))])
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨some "20_cerberus_int128_arith_switch.c", "sw_u128"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u128)] false) [(Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)))])
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨some "20_cerberus_int128_arith_switch.c", "sw_u128"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u128)] false) [(Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.Expr.intLit Core.IntKind.i32 (64 : Int)) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.int Core.IntKind.u128))])
                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                    Core.Stmt.skip))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "groups", ty := (Core.CTy.array (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) 2), isAddressTaken := true }, { name := "k", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "groups" (Core.CTy.array (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) 2)) (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) (Core.Expr.addrOfFn ⟨some "20_cerberus_int128_arith_switch.c", "check_arith"⟩ (Core.CTy.int Core.IntKind.i32) [] false))
            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "groups" (Core.CTy.array (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) 2)) (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) (Core.Expr.addrOfFn ⟨some "20_cerberus_int128_arith_switch.c", "check_switch"⟩ (Core.CTy.int Core.IntKind.i32) [] false)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "k" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
              (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "k" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.scope [{ name := "r", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t1" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "groups" (Core.CTy.array (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) 2)) (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false) (Core.Expr.var "k" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false))
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t2") (Core.Expr.var "__t1" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [] false)) [])
                          (Core.Stmt.setLocal "r" (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)))))
                      (Core.Stmt.ifElse (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.Expr.binary Core.BinOp.add (Core.Expr.var "k" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                        Core.Stmt.skip)))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t0" (Core.Expr.var "k" (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.setLocal "k" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))
            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_20_cerberus_int128_arith_switch
