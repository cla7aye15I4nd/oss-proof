import Core

/-!
# Auto-translated Core-IR unit: `08_multidim_array_ptr_to_array.c` (`Tests.SemDiff.C_08_multidim_array_ptr_to_array`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_08_multidim_array_ptr_to_array

open Core

def tu : Core.TranslationUnit where
  tuId := "08_multidim_array_ptr_to_array.c"
  cFile := "08_multidim_array_ptr_to_array.c"
  includes := ["<stdint.h>"]
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "08_multidim_array_ptr_to_array.c", "sum_row"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("row", (Core.CTy.ptr (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 16)))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.load "__t0" (Core.Expr.ptrAdd (Core.Expr.var "row" (Core.CTy.ptr (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 16))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))
          (Core.Stmt.seq
            (Core.Stmt.load "__t1" (Core.Expr.ptrAdd (Core.Expr.var "row" (Core.CTy.ptr (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 16))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.intLit Core.IntKind.i32 (15 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))
            (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.int Core.IntKind.i32))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "mat", ty := (Core.CTy.array (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4) 3), isAddressTaken := true }, { name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "block", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16), isAddressTaken := true }, { name := "k", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "p", ty := (Core.CTy.ptr (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 16)), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
            (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.seq
                (Core.Stmt.scope [{ name := "j", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "j" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                    (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t2" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "mat" (Core.CTy.array (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4) 3)) (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t1" (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.setLocal "j" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))))))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t0" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                  (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "k" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
              (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "k" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (16 : Int)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t4" (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.binary Core.BinOp.add (Core.Expr.var "k" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                    (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "block" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16)) (Core.CTy.int Core.IntKind.u8) (Core.Expr.var "k" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.u8) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u8))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t3" (Core.Expr.var "k" (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.setLocal "k" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "p" (Core.Expr.addrOfLocal "block" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16)))
              (Core.Stmt.seq
                (Core.Stmt.load "__t5" (Core.Expr.ptrAdd (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "mat" (Core.CTy.array (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4) 3)) (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t6") (Core.Expr.addrOfFn ⟨some "08_multidim_array_ptr_to_array.c", "sum_row"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 16))] false) [(Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 16)))])
                  (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_08_multidim_array_ptr_to_array
