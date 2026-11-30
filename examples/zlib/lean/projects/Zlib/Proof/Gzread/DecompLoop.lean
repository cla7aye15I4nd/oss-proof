import Zlib.Proof.Gzread.DecompVC2

/-! # `gz_decomp`: the `do … while (strm->avail_out && ret != Z_STREAM_END)` rule reduced to one
iteration (`Zlib.Proof.GzreadDecompLoop`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzrDecompLoopBody (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  match (gzrDecompBodyList inv meas).drop 4 with
  | AnnStmt.doWhileLoop b _ _ _ :: _ => b
  | _ => .nop

def gzrDecompCond (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : CExpr :=
  match (gzrDecompBodyList inv meas).drop 4 with
  | AnnStmt.doWhileLoop _ c _ _ :: _ => c
  | _ => .lit 0

theorem gzr_decompList_drop4 (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    (gzrDecompBodyList inv meas).drop 4 =
      .doWhileLoop (gzrDecompLoopBody inv meas) (gzrDecompCond inv meas) inv meas ::
        (gzrDecompBodyList inv meas).drop 5 := rfl

def gzrDecompLoopK (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (K : ContPost) (s0 : SymState) (n : Nat) :
    ContPost :=
  { normal := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv s2 [] [] (gzrDecompCond inv meas) fun vc _ s3 _ _ =>
      vcBranch vc (if strict then meas s3 < n ∧ inv s0 (meas s3) s3 else inv s0 0 s3)
        (vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s3 ((gzrDecompBodyList inv meas).drop 5))
    onBreak := fun s3 => vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s3
      ((gzrDecompBodyList inv meas).drop 5)
    onContinue := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv s2 [] [] (gzrDecompCond inv meas)
      fun vc _ s3 _ _ =>
      vcBranch vc (if strict then meas s3 < n ∧ inv s0 (meas s3) s3 else inv s0 0 s3)
        (vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s3 ((gzrDecompBodyList inv meas).drop 5))
    onReturn := K.onReturn
    onGoto := fun _ _ => False }

theorem gzr_decomp_loop {strict : Bool} {prog : Prog} {contracts : ContractEnv} {gEnv : Env}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} {K : ContPost} {s0 : SymState}
    (HI : if strict then inv s0 (meas s0) s0 else inv s0 0 s0)
    (HB : ∀ n s1, (if strict then inv s0 n s1 else n = 0 ∧ inv s0 0 s1) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzrDecompLoopK strict prog contracts gEnv inv meas K s0 n) s1 (gzrDecompLoopBody inv meas)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s0 ((gzrDecompBodyList inv meas).drop 4) := by
  rcases s0 with ⟨r, stk, m, os⟩
  obtain ⟨x, xs, e5⟩ : ∃ x xs, (gzrDecompBodyList inv meas).drop 5 = x :: xs := ⟨_, _, rfl⟩
  rw [gzr_decompList_drop4, e5, vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  refine ⟨HI, fun n s1 hn => ?_⟩
  refine vcStmtGen_mono (k1 := gzrDecompLoopK strict prog contracts gEnv inv meas K _ n) ?_ (HB n s1 hn)
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ _ _ h => h, fun _ _ h => False.elim h⟩
  · simpa [gzrDecompLoopK, e5] using h
  · simpa [gzrDecompLoopK, e5] using h
  · simpa [gzrDecompLoopK, e5] using h

end Zlib.Proof.Gzread
