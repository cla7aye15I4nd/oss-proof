import Zlib.Proof.Inflate.Main.Tbl.CdlD
import Zlib.Proof.Inflate.Main.Tbl.Facts

/-!
# `Zlib.Proof.InflateMainTblLens1` — CODELENS items 117..125: shapes and the field stores

`tl_cdlSegT_eq`: `tlCdlSegT = [tlA106, tlB118, tlB119, .expr tlLensCallE, tlB121, tlB122, tlB123,
.expr tlDistsCallE, tlB125]`, and the VCs of the stores `lencode = next`, `lenbits = 10`,
`distcode = next`, `distbits = 8`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

def tlB118 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "lencode")
  (.cast (.ptr codeConstTy) (.paren (.arrow (.var "state") "next"))))
def tlB119 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "lenbits") (.lit 10))
def tlLensCallE : CExpr :=
  .assign .eq (.var "ret") (.call (.var "inflate_table")
    [.var "LENS", .arrow (.var "state") "lens", .arrow (.var "state") "nlen",
     .addrOf (.paren (.arrow (.var "state") "next")), .addrOf (.paren (.arrow (.var "state") "lenbits")),
     .arrow (.var "state") "work"])
def tlRetBad (msg : String) : AnnStmt :=
  .ifStmt (.var "ret")
    (.block [ .expr (.assign .eq (.arrow (.var "strm") "msg")
        (.cast (.ptr (.const_ (.int .i8))) (.strLit msg))),
      .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ]) none
def tlB121 : AnnStmt := tlRetBad "invalid literal/lengths set"
def tlB122 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "distcode")
  (.cast (.ptr codeConstTy) (.paren (.arrow (.var "state") "next"))))
def tlB123 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "distbits") (.lit 8))
def tlDistsCallE : CExpr :=
  .assign .eq (.var "ret") (.call (.var "inflate_table")
    [.var "DISTS", .binary .add (.arrow (.var "state") "lens") (.arrow (.var "state") "nlen"),
     .arrow (.var "state") "ndist",
     .addrOf (.paren (.arrow (.var "state") "next")), .addrOf (.paren (.arrow (.var "state") "distbits")),
     .arrow (.var "state") "work"])
def tlB125 : AnnStmt := tlRetBad "invalid distances set"

theorem tl_cdlSegT_eq : tlCdlSegT = [tlA106, tlB118, tlB119, .expr tlLensCallE, tlB121, tlB122, tlB123,
    .expr tlDistsCallE, tlB125] := rfl

/-- `state->lencode = (const code *)(state->next);` -/
theorem tl_vc_b118 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s) (hsn : ∃ b o, sf.snext = .ptr b o)
    (hk : ∀ s', IfCore ctx rv { sf with lencode := sf.snext } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 120 (120 + 8) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlB118 :=
  vc_st_set_e (sf' := { sf with lencode := sf.snext }) (v := sf.snext) (vty := .ptr codeConstTy)
    (cv := sf.snext)
    (sz := 8) (al := 8) hc (tl_fl_ptr ctx "lencode" 120 codeConstTy (by zlib_schema_field_tac)) rfl
    (fun K hK => by
      rcases s with ⟨_, _, _, _⟩
      rw [vcExprR_cast_mk, vcExprR_paren_mk]
      refine tl_read_state_ptrf hc (tl_fl_ptr ctx "next" 160 codeCTy (by zlib_schema_field_tac))
        (hc.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])) (by simp) rfl ?_
      rw [vcCast_ptrTy_id _ _ _ (Or.inr hsn)]
      exact hK)
    (fun m K => vcCast_ptrTy_id m _ _ (Or.inr hsn) K) (Or.inr hsn) rfl
    (sizeofTy_ptr _ _) (tl_align_ptr _ _) ⟨1, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s' hc' _ _ hos hmut => hk s' hc' hos hmut)

/-- `state->distcode = (const code *)(state->next);` -/
theorem tl_vc_b122 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s) (hsn : ∃ b o, sf.snext = .ptr b o)
    (hk : ∀ s', IfCore ctx rv { sf with distcode := sf.snext } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 128 (128 + 8) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlB122 :=
  vc_st_set_e (sf' := { sf with distcode := sf.snext }) (v := sf.snext) (vty := .ptr codeConstTy)
    (cv := sf.snext)
    (sz := 8) (al := 8) hc (tl_fl_ptr ctx "distcode" 128 codeConstTy (by zlib_schema_field_tac)) rfl
    (fun K hK => by
      rcases s with ⟨_, _, _, _⟩
      rw [vcExprR_cast_mk, vcExprR_paren_mk]
      refine tl_read_state_ptrf hc (tl_fl_ptr ctx "next" 160 codeCTy (by zlib_schema_field_tac))
        (hc.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])) (by simp) rfl ?_
      rw [vcCast_ptrTy_id _ _ _ (Or.inr hsn)]
      exact hK)
    (fun m K => vcCast_ptrTy_id m _ _ (Or.inr hsn) K) (Or.inr hsn) rfl
    (sizeofTy_ptr _ _) (tl_align_ptr _ _) ⟨1, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s' hc' _ _ hos hmut => hk s' hc' hos hmut)

/-- `state->lenbits = LENBITS;` (10 in the pinned build) -/
theorem tl_vc_b119 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with lenbits := 10 } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 136 (136 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlB119 :=
  vc_st_set_e (sf' := { sf with lenbits := 10 }) (v := .int .i32 (BitVec.ofInt IntKind.i32.bits 10))
    (vty := .int .i32) (cv := .int .u32 10)
    (sz := 4) (al := 4) hc (if_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)) rfl
    (fun K hK => by rcases s with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun m K => by unfold vcCast vcPureCast?; rfl) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
    ⟨2, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s' hc' _ _ hos hmut => hk s' hc' hos hmut)

/-- `state->distbits = DISTBITS;` (8 in the pinned build) -/
theorem tl_vc_b123 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with distbits := 8 } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 140 (140 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlB123 :=
  vc_st_set_e (sf' := { sf with distbits := 8 }) (v := .int .i32 (BitVec.ofInt IntKind.i32.bits 8))
    (vty := .int .i32) (cv := .int .u32 8)
    (sz := 4) (al := 4) hc (if_fl_u32 ctx "distbits" 140 (by zlib_schema_field_tac)) rfl
    (fun K hK => by rcases s with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun m K => by unfold vcCast vcPureCast?; rfl) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
    ⟨2, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s' hc' _ _ hos hmut => hk s' hc' hos hmut)

end Zlib.Proof.InflateMain.Tbl
