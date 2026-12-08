import Core

/-!
# Auto-translated Core-IR unit: `19_cerberus_anon_struct_union_init.c` (`Tests.SemDiff.C_19_cerberus_anon_struct_union_init`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_19_cerberus_anon_struct_union_init

open Core

def tu : Core.TranslationUnit where
  tuId := "19_cerberus_anon_struct_union_init.c"
  cFile := "19_cerberus_anon_struct_union_init.c"
  includes := []
  tags := [
    { tag := "anon_s", isUnion := false, size := 16, align := 4, fields := [{ name := "a", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "b", offset := 4, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "c", offset := 8, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "d", offset := 12, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] },
    { tag := "anon_u", isUnion := false, size := 8, align := 4, fields := [{ name := "i", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "c", offset := 0, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 4), bitOffset? := none }, { name := "d", offset := 4, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "x", ty := (Core.CTy.structTy "anon_s"), isAddressTaken := true }, { name := "y", ty := (Core.CTy.structTy "anon_s"), isAddressTaken := true }, { name := "z", ty := (Core.CTy.structTy "anon_s"), isAddressTaken := true }, { name := "u", ty := (Core.CTy.structTy "anon_u"), isAddressTaken := true }, { name := "s1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "s2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "s3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (16 : Int))])
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s")) "anon_s" "a") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s")) "anon_s" "b") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s")) "anon_s" "c") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)))
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s")) "anon_s" "d") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)))))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (16 : Int))])
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s")) "anon_s" "a") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s")) "anon_s" "b") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))
                  (Core.Stmt.seq
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s")) "anon_s" "c") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s")) "anon_s" "d") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)))))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "z" (Core.CTy.structTy "anon_s"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (16 : Int))])
                (Core.Stmt.seq
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "z" (Core.CTy.structTy "anon_s")) "anon_s" "b") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))
                  (Core.Stmt.seq
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "z" (Core.CTy.structTy "anon_s")) "anon_s" "c") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "z" (Core.CTy.structTy "anon_s")) "anon_s" "d") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "u" (Core.CTy.structTy "anon_u"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                  (Core.Stmt.seq
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "u" (Core.CTy.structTy "anon_u")) "anon_u" "i") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "u" (Core.CTy.structTy "anon_u")) "anon_u" "d") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s")) "anon_s" "a") (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s")) "anon_s" "b") (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s")) "anon_s" "c") (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "x" (Core.CTy.structTy "anon_s")) "anon_s" "d") (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s")) "anon_s" "a") (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t5" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s")) "anon_s" "b") (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s")) "anon_s" "c") (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "y" (Core.CTy.structTy "anon_s")) "anon_s" "d") (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "s1" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t8" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "z" (Core.CTy.structTy "anon_s")) "anon_s" "a") (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t9" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "z" (Core.CTy.structTy "anon_s")) "anon_s" "b") (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t10" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "z" (Core.CTy.structTy "anon_s")) "anon_s" "c") (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t11" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "z" (Core.CTy.structTy "anon_s")) "anon_s" "d") (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "s2" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t12" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "u" (Core.CTy.structTy "anon_u")) "anon_u" "i") (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t13" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "u" (Core.CTy.structTy "anon_u")) "anon_u" "d") (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.setLocal "s3" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t14" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "s1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (20 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.setLocal "__t14" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                              Core.Stmt.skip)
                            Core.Stmt.skip)
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "s2" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (9 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "__t14" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                Core.Stmt.skip)
                              Core.Stmt.skip)
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "s3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "__t14" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                  Core.Stmt.skip)
                                Core.Stmt.skip)
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "__t15" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                  (Core.Stmt.setLocal "__t15" (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                (Core.Stmt.returnStmt (some (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.i32))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_19_cerberus_anon_struct_union_init
