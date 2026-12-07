import Core

/-!
# Auto-translated Core-IR unit: `slist_wc.c` (`Curl.Code.SlistWc`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.SlistWc

open Core

def tu : Core.TranslationUnit where
  tuId := "slist_wc.c"
  cFile := "slist_wc.c"
  includes := ["\"tool_setup.h\"", "\"slist_wc.h\""]
  tags := [
    { tag := "curl_slist", isUnion := false, size := 16, align := 8, fields := [{ name := "data", offset := 0, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "next", offset := 8, ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), bitOffset? := none }] },
    { tag := "slist_wc", isUnion := false, size := 16, align := 8, fields := [{ name := "first", offset := 0, ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), bitOffset? := none }, { name := "last", offset := 8, ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "curl_slist_append"⟩, retTy := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), params := [(Core.CTy.ptr (Core.CTy.structTy "curl_slist")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "curl_slist_free_all"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.structTy "curl_slist"))], variadic := false },
    { sym := ⟨none, "free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "malloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := [("sizeof(struct slist_wc)", (16 : Int))]
  fns := [
    {
      sym := ⟨none, "slist_wc_append"⟩
      retTy := (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))
      params := [("list", (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))), ("data", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "new_item", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "curl_slist_append"⟩ (Core.CTy.ptr (Core.CTy.structTy "curl_slist")) [(Core.CTy.ptr (Core.CTy.structTy "curl_slist")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.nullPtr (Core.CTy.structTy "curl_slist")), (Core.Expr.var "data" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
            (Core.Stmt.setLocal "new_item" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "new_item" (Core.CTy.ptr (Core.CTy.structTy "curl_slist"))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.nullPtr (Core.CTy.structTy "slist_wc"))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.scope [{ name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "malloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.intLit Core.IntKind.u64 (16 : Int))])
                      (Core.Stmt.setLocal "list" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.structTy "slist_wc")) (Core.Expr.var "__t1" (Core.CTy.ptr Core.CTy.void)))))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "curl_slist_free_all"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "curl_slist"))] false) [(Core.Expr.var "new_item" (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))])
                          (Core.Stmt.returnStmt (some (Core.Expr.nullPtr (Core.CTy.structTy "slist_wc")))))
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t2" (Core.Expr.var "new_item" (Core.CTy.ptr (Core.CTy.structTy "curl_slist"))))
                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) "slist_wc" "first") (Core.CTy.ptr (Core.CTy.structTy "curl_slist")) (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "__t3" (Core.Expr.var "new_item" (Core.CTy.ptr (Core.CTy.structTy "curl_slist"))))
                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) "slist_wc" "last") (Core.CTy.ptr (Core.CTy.structTy "curl_slist")) (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))))
                          (Core.Stmt.returnStmt (some (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))))))))))
                Core.Stmt.skip)
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) "slist_wc" "last") (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t5" (Core.Expr.var "new_item" (Core.CTy.ptr (Core.CTy.structTy "curl_slist"))))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "__t4" (Core.CTy.ptr (Core.CTy.structTy "curl_slist"))) "curl_slist" "next") (Core.CTy.ptr (Core.CTy.structTy "curl_slist")) (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.structTy "curl_slist"))))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) "slist_wc" "last") (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.var "__t6" (Core.CTy.ptr (Core.CTy.structTy "curl_slist"))) "curl_slist" "next") (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t8" (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.structTy "curl_slist"))))
                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) "slist_wc" "last") (Core.CTy.ptr (Core.CTy.structTy "curl_slist")) (Core.Expr.var "__t8" (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))))))
                  (Core.Stmt.returnStmt (some (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))))))))))
    },
    {
      sym := ⟨none, "slist_wc_free_all"⟩
      retTy := Core.CTy.void
      params := [("list", (Core.CTy.ptr (Core.CTy.structTy "slist_wc")))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "curl_slist")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.returnStmt none)
            Core.Stmt.skip)
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))) "slist_wc" "first") (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))
              (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "curl_slist_free_all"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "curl_slist"))] false) [(Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.structTy "curl_slist")))]))
            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "list" (Core.CTy.ptr (Core.CTy.structTy "slist_wc"))))])))
    }
  ]
  contracts := []

end Curl.Code.SlistWc
