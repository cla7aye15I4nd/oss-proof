import Zlib.Proof.Gzread.Rd.ReadSpec

/-! # `gz_read`: the `do … while (len && !err)` rule reduced to one iteration of the body
(`Zlib.Proof.GzreadRdReadLoop`)

`gzrd_read_loop` turns the statement list after `got = 0; err = 0;` into: the invariant at the loop entry
(`HI`), one iteration `gzrdReadLoopBody` against `gzrdReadLoopK` (back edge through `gzrdReadCond`, `break` and
the loop exit into the tail `gzrdReadTail` = `if (len && state->eof) state->past = 1; return got;`).

## Hand-off (newest file of the `gzread.c` upper layer; last updated at the end of the first session)
Proved: `gz_skip_have` (coherent, `gzrdSkipHaveSpecCoh`), `gz_skip` (`gzrdSkipSpecFull h userExt F`), `gz_read`
up to its loop: `gzrdReadSpecL h userExt F L D invS invT measS measT LS LT`, whose remaining hypotheses `LS`/`LT`
are `GzrdReadLoopObl` (the loop and the tail at the state after `got = 0; err = 0;`). Apply `gzrd_read_loop` to it.
Suggested loop invariant at a loop head (relative to the post-slot memory `mA`, entry witness `gw`):
`GzReadStepPre m1 os1 gw1`, `FrozenGzReadStepPost mA os gw (fun b => len0 > 0 ∧ PtrBlock buf0 = some b) m1 os1 gw1`,
budget clauses, `got + len = len0`, `buf = buf0 + got` (same block), `got = 0 ∨ Readable m1 buf0 got`,
`PreservesOutsideRange mA m1` outside `[buf0, buf0 + len0)`, `len = 0 ∨ Writable m1 buf len`, the stack slot `n`
unchanged, and the tight `GzStateInv` transport only in the weakened form "tight, or `x.pos = GZ_OFF_MAX` and the
previous arm was `gz_fetch`" (R6 in `GzreadRdSkip`). Measure (strict mode): `rb * 2^70 + 4 * len + phase`
(`have > 0` or `eof ∧ avail_in = 0` ↦ 0; `LOOK`/`COPY` ↦ 1; `GZIP` ↦ 2). Arms: overflow (`x.have = 0`,
`gz_error(-3, "position overflow")`, `break`: copy `gzrd_gzError_step`), copy (`memcpy`, `x.next += n`,
`x.have -= n`), `eof` (`gz_error(-5)` with `gzrd_gzError_step`, `break`), `gz_fetch` (`continue`; transfer as in
`gzrd_skipInv_fetch`), `gz_load(state, buf, n, &n)` (`GzrLoadPostCohA`; `&n` is the slot), `gz_decomp` after
`avail_out = n; next_out = buf` (its post is `checkReadX = false`; it is restored by `x.have = 0`).
The public functions and `gzclose_r` are still named hypotheses of `Zlib.Proof.GzreadApi.frozenGzreadSpecs`. -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdReadCond : CExpr := (CExpr.var "len").logAnd (CExpr.unary UnOp.logNot (CExpr.var "err"))

abbrev gzrdReadTail : List AnnStmt :=
  [.ifStmt ((CExpr.var "len").logAnd ((CExpr.var "state").arrow "eof"))
      (.expr (CExpr.assign AssignOp.eq ((CExpr.var "state").arrow "past") (CExpr.lit (Int.ofNat 1)))) none,
    .returnStmt (some (CExpr.var "got"))]

def gzrdReadLoopBody (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  match (gzrdReadBodyList inv meas).drop 7 with
  | AnnStmt.doWhileLoop b _ _ _ :: _ => b
  | _ => .nop

theorem gzrd_readList_drop7 (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    (gzrdReadBodyList inv meas).drop 7 =
      .doWhileLoop (gzrdReadLoopBody inv meas) gzrdReadCond inv meas :: gzrdReadTail := rfl

/-- Continuation of one iteration of the `gz_read` loop. -/
def gzrdReadLoopK (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (K : ContPost) (s0 : SymState) (n : Nat) :
    ContPost :=
  { normal := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv s2 [] [] gzrdReadCond fun vc _ s3 _ _ =>
      vcBranch vc (if strict then meas s3 < n ∧ inv s0 (meas s3) s3 else inv s0 0 s3)
        (vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K s3 gzrdReadTail)
    onBreak := fun s3 => vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K s3 gzrdReadTail
    onContinue := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv s2 [] [] gzrdReadCond fun vc _ s3 _ _ =>
      vcBranch vc (if strict then meas s3 < n ∧ inv s0 (meas s3) s3 else inv s0 0 s3)
        (vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K s3 gzrdReadTail)
    onReturn := K.onReturn
    onGoto := fun _ _ => False }

theorem gzrd_read_loop {strict : Bool} {prog : Prog} {contracts : ContractEnv} {gEnv : Env}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} {K : ContPost} {s0 : SymState}
    (HI : if strict then inv s0 (meas s0) s0 else inv s0 0 s0)
    (HB : ∀ n s1, (if strict then inv s0 n s1 else n = 0 ∧ inv s0 0 s1) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy
        (gzrdReadLoopK strict prog contracts gEnv inv meas K s0 n) s1 (gzrdReadLoopBody inv meas)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K s0 ((gzrdReadBodyList inv meas).drop 7) := by
  rcases s0 with ⟨r, stk, m, os⟩
  rw [gzrd_readList_drop7, vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  refine ⟨HI, fun n s1 hn => ?_⟩
  refine vcStmtGen_mono (k1 := gzrdReadLoopK strict prog contracts gEnv inv meas K _ n) ?_ (HB n s1 hn)
  exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ _ h => False.elim h⟩

end Zlib.Proof.GzreadRd
