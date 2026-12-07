import Core

/-!
# Auto-translated Core-IR unit: `llist.c` (`Curl.Code.LibLlist`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.LibLlist

open Core

def tu : Core.TranslationUnit where
  tuId := "llist.c"
  cFile := "llist.c"
  includes := ["\"curl_setup.h\"", "\"llist.h\""]
  tags := [
    { tag := "Curl_llist", isUnion := false, size := 32, align := 8, fields := [{ name := "_head", offset := 0, ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), bitOffset? := none }, { name := "_tail", offset := 8, ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), bitOffset? := none }, { name := "_dtor", offset := 16, ty := (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false), bitOffset? := none }, { name := "_size", offset := 24, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }] },
    { tag := "Curl_llist_node", isUnion := false, size := 32, align := 8, fields := [{ name := "_list", offset := 0, ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), bitOffset? := none }, { name := "_ptr", offset := 8, ty := (Core.CTy.ptr Core.CTy.void), bitOffset? := none }, { name := "_prev", offset := 16, ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), bitOffset? := none }, { name := "_next", offset := 24, ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "Curl_node_take_elem"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "Curl_llist_init"⟩
      retTy := Core.CTy.void
      params := [("l", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))), ("dtor", (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "__t0" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "l" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_size") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t1" (Core.Expr.var "dtor" (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false)))
              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "l" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_dtor") (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false) (Core.Expr.var "__t1" (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t2" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist_node")))
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "l" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t3" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist_node")))
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "l" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_tail") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))))
    },
    {
      sym := ⟨some "llist.c", "llist_insert_next"⟩
      retTy := Core.CTy.void
      params := [("list", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))), ("e", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))), ("p", (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))), ("ne", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t0" (Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))))))
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_ptr") (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t0" (Core.CTy.ptr Core.CTy.void))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t1" (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_list") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")) (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_size") (Core.CTy.int Core.IntKind.u64))
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.scope [{ name := "__t3", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "__t3" (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t5" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist_node")))
                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "__t4" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t7" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist_node")))
                                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "__t6" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t8" (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_tail") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t8" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))))))
                        (Core.Stmt.scope [{ name := "__t9", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t9" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                  (Core.Stmt.setLocal "__t11" (Core.Expr.var "__t9" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t10" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                  (Core.Stmt.setLocal "__t11" (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t12" (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t12" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t13" (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t13" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.scope [{ name := "__t14", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t14" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "__t15" (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "__t14" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t15" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "__t16" (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t16" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t17" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                    (Core.Stmt.ifElse (Core.Expr.var "__t17" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                      (Core.Stmt.scope [{ name := "__t18", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t18" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "__t19" (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "__t18" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t19" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))))
                                      (Core.Stmt.scope [{ name := "__t20", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "__t20" (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_tail") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t20" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))))))
                                (Core.Stmt.ifElse (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t21" (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t21" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))
                                  Core.Stmt.skip)))))))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t22" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_size") (Core.CTy.int Core.IntKind.u64))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t23" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t22" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)))
                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_size") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t23" (Core.CTy.int Core.IntKind.u64)))))))))))
    },
    {
      sym := ⟨none, "Curl_llist_append"⟩
      retTy := Core.CTy.void
      params := [("list", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))), ("p", (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))), ("ne", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_tail") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "llist.c", "llist_insert_next"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))] false) [(Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))), (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))), (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))), (Core.Expr.var "ne" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))])))))
    },
    {
      sym := ⟨none, "Curl_node_take_elem"⟩
      retTy := (Core.CTy.ptr Core.CTy.void)
      params := [("e", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))]
      variadic := false
      locals := [{ name := "ptr", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "list", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t24", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.returnStmt (some (Core.Expr.nullPtr Core.CTy.void)))
            Core.Stmt.skip)
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_list") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))
              (Core.Stmt.setLocal "list" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                      Core.Stmt.breakStmt
                      Core.Stmt.skip))
                  (Core.Stmt.seq
                    (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                        Core.Stmt.breakStmt
                        Core.Stmt.skip))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))
                        (Core.Stmt.scope [{ name := "__t1", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.scope [{ name := "__t2", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "__t3" (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_head") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t4" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "__t5" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist_node")))
                                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_tail") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "__t7" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist_node")))
                                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "__t6" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))))))
                                (Core.Stmt.scope [{ name := "__t8", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t8" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                      (Core.Stmt.ifElse (Core.Expr.var "__t8" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t9" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t10" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                            (Core.Stmt.seq
                                              (Core.Stmt.setLocal "__t11" (Core.Expr.var "__t9" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))))
                                        Core.Stmt.skip))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t12" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t12" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t13" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "__t14" (Core.Expr.var "__t13" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_tail") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t14" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t15" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t16" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                                            (Core.Stmt.seq
                                              (Core.Stmt.setLocal "__t17" (Core.Expr.var "__t15" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
                                              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "__t16" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t17" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))))))))))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t18" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_size") (Core.CTy.int Core.IntKind.u64))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t19" (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)))
                                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_size") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t19" (Core.CTy.int Core.IntKind.u64)))))))
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t20" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_ptr") (Core.CTy.ptr Core.CTy.void))
                          (Core.Stmt.setLocal "ptr" (Core.Expr.var "__t20" (Core.CTy.ptr Core.CTy.void))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "__t21" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist")))
                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_list") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")) (Core.Expr.var "__t21" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "__t22" (Core.Expr.nullPtr Core.CTy.void))
                              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_ptr") (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t22" (Core.CTy.ptr Core.CTy.void))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t23" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist_node")))
                                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_prev") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t23" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t24" (Core.Expr.nullPtr (Core.CTy.structTy "Curl_llist_node")))
                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_next") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")) (Core.Expr.var "__t24" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))
                                (Core.Stmt.returnStmt (some (Core.Expr.var "ptr" (Core.CTy.ptr Core.CTy.void))))))))))))))))
    },
    {
      sym := ⟨some "llist.c", "node_uremove"⟩
      retTy := Core.CTy.void
      params := [("e", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))), ("user", (Core.CTy.ptr Core.CTy.void))]
      variadic := false
      locals := [{ name := "list", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), isAddressTaken := false }, { name := "ptr", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.returnStmt none)
            Core.Stmt.skip)
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))) "Curl_llist_node" "_list") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))
              (Core.Stmt.setLocal "list" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.ifElse (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))
                (Core.Stmt.scope [{ name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "Curl_node_take_elem"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))] false) [(Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))])
                      (Core.Stmt.setLocal "ptr" (Core.Expr.var "__t1" (Core.CTy.ptr Core.CTy.void))))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_dtor") (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false))
                      (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_dtor") (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false))
                          (Core.Stmt.call none (Core.Expr.var "__t3" (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr Core.CTy.void)] false)) [(Core.Expr.var "user" (Core.CTy.ptr Core.CTy.void)), (Core.Expr.var "ptr" (Core.CTy.ptr Core.CTy.void))]))
                        Core.Stmt.skip))))
                Core.Stmt.skip))))
    },
    {
      sym := ⟨none, "Curl_node_remove"⟩
      retTy := Core.CTy.void
      params := [("e", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))]
      variadic := false
      locals := []
      body := (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "llist.c", "node_uremove"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), (Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.var "e" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))), (Core.Expr.nullPtr Core.CTy.void)])
    },
    {
      sym := ⟨none, "Curl_llist_destroy"⟩
      retTy := Core.CTy.void
      params := [("list", (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))), ("user", (Core.CTy.ptr Core.CTy.void))]
      variadic := false
      locals := []
      body := (Core.Stmt.ifElse (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))
          (Core.Stmt.scope [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.seq
                  (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_size") (Core.CTy.int Core.IntKind.u64))
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                      Core.Stmt.breakStmt
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))) "Curl_llist" "_tail") (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))
                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "llist.c", "node_uremove"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), (Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))), (Core.Expr.var "user" (Core.CTy.ptr Core.CTy.void))])))))))
          Core.Stmt.skip)
    },
    {
      sym := ⟨none, "Curl_llist_head"⟩
      retTy := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))
      params := [("list", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist"))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist")))) "Curl_llist" "_head") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))))))
    },
    {
      sym := ⟨none, "Curl_llist_count"⟩
      retTy := (Core.CTy.int Core.IntKind.u64)
      params := [("list", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist"))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist")))) "Curl_llist" "_size") (Core.CTy.const_ (Core.CTy.int Core.IntKind.u64)))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u64))))))))
    },
    {
      sym := ⟨none, "Curl_node_elem"⟩
      retTy := (Core.CTy.ptr Core.CTy.void)
      params := [("n", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist_node"))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "n" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist_node")))) "Curl_llist_node" "_ptr") (Core.CTy.const_ (Core.CTy.ptr Core.CTy.void)))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr Core.CTy.void))))))))
    },
    {
      sym := ⟨none, "Curl_node_next"⟩
      retTy := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))
      params := [("n", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist_node"))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "n" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist_node")))) "Curl_llist_node" "_next") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node"))))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.structTy "Curl_llist_node")))))))))
    },
    {
      sym := ⟨none, "Curl_node_llist"⟩
      retTy := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))
      params := [("n", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist_node"))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "n" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "Curl_llist_node")))) "Curl_llist_node" "_list") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.structTy "Curl_llist"))))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.structTy "Curl_llist")))))))))
    }
  ]
  contracts := []

end Curl.Code.LibLlist
