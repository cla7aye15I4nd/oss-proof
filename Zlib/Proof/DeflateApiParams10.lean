import Zlib.Proof.DeflateApiParams9

/-!
# `deflateParams`: assembly of segments 2–3 (`Zlib.Proof.DeflateApiParams10`)

`deflateParams_safe_of_tail4` is the bundle field `FrozenDeflateExportSpecs.deflateParams_safe` from
the `deflate` spec parameter `fd` (type of `deflateSpecW_of_tail27`) and the named hypotheses
`DapTail4` (segments 4–5: the level block, `s->strategy = strategy; return Z_OK;`), `DapFrame`
(`heff`/`ext`/`drop` for `FrozenDeflateParamsPost`), `DapSafeObl` (the `ZlibInv` bridge) and
`DapExtra` (P1).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dapVC_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) (X : DapExtra prog gEnv m0 os0)
    (ht : DapTail4 h userExt fd) : DapVC h userExt fd :=
  dapVC_of_tail1 h userExt fd (dapTail1_of h userExt fd (dapTail2_of h userExt fd
    (dapTail3_of h userExt fd (dapFlushBlock_of h userExt fd X) ht)))

/-- The `deflateParams_safe` field; remaining: `DapTail4`, `DapFrame`, `DapSafeObl`, `DapExtra`. -/
theorem deflateParams_safe_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (X : DapExtra prog gEnv m0 os0) (ht : DapTail4 h userExt fd)
    (hfr : DapFrame prog gEnv m0 os0) (hobl : DapSafeObl prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  deflateParams_safe_of h fd hfr (dapVC_of_tail4 h userExt fd X ht) hobl

/-! ## Segment 4 preliminaries: the state after S6 -/

/-- After a flush that passed S6c: `strstart = block_start`, `lookahead = 0`, `match_available = 0` (P4),
`avail_in = 0`. -/
theorem dap_after_flush_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mc m1 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (hA : DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw) :
    ∃ (ss : Nat) (bs ma : Int),
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 ∧
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some ma ∧
      (ss : Int) = bs ∧ ma = 0 := by
  obtain ⟨_, _, _, _, ss, look, bs, rss, rbs, rlook, hz⟩ := hA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bs', ml, _, ma, ss', _, look', _, _, _, _, _,
    ins, _, _, _, rbs', rml, _, rma, rss', _, rlook', _, _, _, _, _, rins, _, _, _, _, _, _, hbs0, _, hma01, _⟩ :=
    hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, lf, lvl, sg, _, _, _, rlf, rlvl, _, _, rsg, _, _⟩ := hinv1.1.2.2.2.2.2.2.2.2.2.2.2.1
  rw [rss] at rss'; rw [rbs] at rbs'; rw [rlook] at rlook'
  injection rss' with e1; injection rbs' with e2; injection rlook' with e3
  subst e1 e2 e3
  obtain ⟨e4, e5⟩ := dap_test_zero hbs0 hz
  subst e5
  obtain ⟨_, _, hmatch⟩ := hinv1.2.1
  obtain ⟨_, hm1, _⟩ := hmatch ml ma 0 lvl sg lf bs ss ins rml rma rlook rlvl rsg rlf rbs rss rins
  refine ⟨ss, bs, ma, rss, rbs, rlook, rma, e4, ?_⟩
  rcases hma01 with h0 | h1
  · exact h0
  · have := (hm1 h1).2.2.2.2; omega

end Zlib.Proof.DeflateApiParams
