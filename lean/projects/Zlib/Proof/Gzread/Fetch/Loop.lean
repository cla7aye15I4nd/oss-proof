import Zlib.Proof.Gzread.Fetch.Cond

/-! # `gz_fetch`: the `do … while` rule reduced to one iteration of the body
(`Zlib.Proof.GzreadFetchLoop`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzrFetchLoopBody (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  match (gzrFetchBodyList inv meas).drop 3 with
  | AnnStmt.doWhileLoop b _ _ _ :: _ => b
  | _ => .nop

theorem gzr_fetchList_drop3 (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    (gzrFetchBodyList inv meas).drop 3 =
      [.doWhileLoop (gzrFetchLoopBody inv meas) gzrFetchCond inv meas, .returnStmt (some (.lit 0))] := rfl

/-- The continuation of one loop iteration. -/
def gzrFetchLoopK (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (K : ContPost) (s0 : SymState) (n : Nat) :
    ContPost :=
  { normal := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv s2 [] [] gzrFetchCond fun vc _ s3 _ _ =>
      vcBranch vc (if strict then meas s3 < n ∧ inv s0 (meas s3) s3 else inv s0 0 s3)
        (vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s3 [.returnStmt (some (.lit 0))])
    onBreak := fun s3 => vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s3
      [.returnStmt (some (.lit 0))]
    onContinue := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv s2 [] [] gzrFetchCond fun vc _ s3 _ _ =>
      vcBranch vc (if strict then meas s3 < n ∧ inv s0 (meas s3) s3 else inv s0 0 s3)
        (vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s3 [.returnStmt (some (.lit 0))])
    onReturn := K.onReturn
    onGoto := fun _ _ => False }

theorem gzr_fetch_loop {strict : Bool} {prog : Prog} {contracts : ContractEnv} {gEnv : Env}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} {K : ContPost} {s0 : SymState}
    (HI : if strict then inv s0 (meas s0) s0 else inv s0 0 s0)
    (HB : ∀ n s1, (if strict then inv s0 n s1 else n = 0 ∧ inv s0 0 s1) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzrFetchLoopK strict prog contracts gEnv inv meas K s0 n) s1 (gzrFetchLoopBody inv meas)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s0 ((gzrFetchBodyList inv meas).drop 3) := by
  rcases s0 with ⟨r, stk, m, os⟩
  rw [gzr_fetchList_drop3, vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  refine ⟨HI, fun n s1 hn => ?_⟩
  refine vcStmtGen_mono (k1 := gzrFetchLoopK strict prog contracts gEnv inv meas K _ n) ?_ (HB n s1 hn)
  exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ _ h => False.elim h⟩

end Zlib.Proof.Gzread
