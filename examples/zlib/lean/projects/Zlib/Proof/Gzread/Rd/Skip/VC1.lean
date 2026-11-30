import Zlib.Proof.Gzread.Rd.Skip.Basic
import Zlib.Proof.Gzread.Fetch.VC1

/-! # `gz_skip`: annotated body, loop invariant on symbolic states, the `do … while` rule and the
`vcFnSafeSplit` from one-iteration obligations (`Zlib.Proof.GzreadRdSkipVC1`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdStTy : CTy := .typedef "gz_statep" (.ptr gzStateAnonTy)
abbrev gzrdSkipRegs (gz : BlockId) : RegEnv := [("state", .ptr gz 0, gzrdStTy)]

def gzrdSkipCfg (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnConfig :=
  { loops := fun i => if i = 0 then some ⟨inv, meas⟩ else none }

abbrev gzrdSkipCond : CExpr := (CExpr.var "state").arrow "skip"

abbrev gzrdSkipEofCond : CExpr :=
  ((CExpr.var "state").arrow "eof").logAnd
    (CExpr.binary BinOp.eq (((CExpr.var "state").arrow "strm").member "avail_in") (CExpr.lit (Int.ofNat 0)))

abbrev gzrdSkipEofBlk : AnnStmt :=
  .block [.ifStmt
      ((CExpr.binary BinOp.eq ((CExpr.var "state").arrow "how")
            (CExpr.lit (Int.ofNat 2) IntKind.i32 LitSuffix.none LitRadix.dec (some "GZIP"))).logAnd
        (CExpr.binary BinOp.eq ((CExpr.var "state").arrow "err") (CExpr.lit (Int.ofNat 0))))
      (.expr ((CExpr.var "gz_error").call
        [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 5))).paren,
          CExpr.strLit "unexpected end of file"]))
      none,
    .expr (CExpr.assign AssignOp.eq ((CExpr.var "state").arrow "skip") (CExpr.lit (Int.ofNat 0))),
    .expr (CExpr.assign AssignOp.eq ((CExpr.var "state").arrow "past") (CExpr.lit (Int.ofNat 1))),
    .breakStmt]

abbrev gzrdSkipFetchCond : CExpr :=
  (CExpr.binary BinOp.eq ((CExpr.var "gz_fetch").call [CExpr.var "state"])
      (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 1)))).logAnd
    (CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "have") (CExpr.lit (Int.ofNat 0)))

abbrev gzrdSkipFetchBlk : AnnStmt :=
  .block [.ifStmt gzrdSkipFetchCond (.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 1))))) none]

abbrev gzrdSkipIf : AnnStmt :=
  .ifStmt (((CExpr.var "state").arrow "x").member "have")
    (.expr ((CExpr.var "gz_skip_have").call [CExpr.var "state"]))
    (some (.ifStmt gzrdSkipEofCond gzrdSkipEofBlk (some gzrdSkipFetchBlk)))

theorem gzrd_skip_ann (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    annotateCStmt (gzrdSkipCfg inv meas) gzreadTU_fn_gz_skip.body =
      .block [.doWhileLoop (.block [gzrdSkipIf]) gzrdSkipCond inv meas, .returnStmt (some (.lit 0))] := rfl

/-! ## Invariant on symbolic states -/

/-- Loop-head invariant relative to the entry state `s0`. -/
def GzrdSkipCore (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s : SymState) : Prop :=
  s.regs = s0.regs ∧ s.stack = [] ∧ ∃ gw gw1, s0.regs = gzrdSkipRegs gw.gzBid ∧
    GzReadStepPre prog gEnv m0 os0 s0.mem s0.os gw ∧
    GzrdSkipInv prog gEnv m0 os0 s0.mem s0.os gw s.mem s.os gw1 ∧
    ∃ skip, readIntField? prog.tags s.mem (.ptr gw.gzBid 0) "gz_state" "skip" = some skip ∧ 0 < skip

def gzrdSkipMeas (prog : Prog) (s : SymState) : Nat :=
  match s.regs with
  | [(_, .ptr gz _, _)] => gzrdSkipMeasAt prog.tags s.mem s.os gz
  | _ => 0

def gzrdSkipInvS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Nat → SymState → Prop :=
  fun s0 _ s => GzrdSkipCore prog gEnv m0 os0 s0 s

def gzrdSkipInvT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Nat → SymState → Prop :=
  fun s0 n s => GzrdSkipCore prog gEnv m0 os0 s0 s ∧ n = gzrdSkipMeas prog s

/-- The invariant used by mode `strict`. -/
def gzrdSkipInv (strict : Bool) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    SymState → Nat → SymState → Prop :=
  if strict then gzrdSkipInvT prog gEnv m0 os0 else gzrdSkipInvS prog gEnv m0 os0

/-- Back-edge obligation of the `do … while` rule. -/
def GzrdSkipBE (strict : Bool) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (s0 : SymState) (n : Nat) (s3 : SymState) : Prop :=
  if strict then gzrdSkipMeas prog s3 < n ∧ gzrdSkipInv strict prog gEnv m0 os0 s0 (gzrdSkipMeas prog s3) s3
  else gzrdSkipInv strict prog gEnv m0 os0 s0 0 s3

theorem gzrd_skipBE_of {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {s0 s3 : SymState} {n : Nat} (hc : GzrdSkipCore prog gEnv m0 os0 s0 s3)
    (hm : strict = true → gzrdSkipMeas prog s3 < n) : GzrdSkipBE strict prog gEnv m0 os0 s0 n s3 := by
  cases strict
  · exact hc
  · exact ⟨hm rfl, hc, rfl⟩

/-! ## Continuations -/

def gzrdKBlk (k : ContPost) : ContPost :=
  { normal := fun s' => k.normal (s'.exitBlock 1 0)
    onBreak := fun s' => k.onBreak (s'.exitBlock 1 0)
    onContinue := fun s' => k.onContinue (s'.exitBlock 1 0)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 1 0) }

/-- After the loop: `return 0;`. -/
def gzrdSkipAfter (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (K : ContPost)
    (s : SymState) : Prop :=
  vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzrdKBlk K) s
    [.returnStmt (some (.lit 0))]

/-- Continuation of one loop iteration (inside the body block). -/
def gzrdSkipIterK (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (K : ContPost) (s0 : SymState) (n : Nat) : ContPost :=
  { normal := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv (s2.exitBlock 1 0) [] [] gzrdSkipCond
      fun vc _ s3 _ _ => vcBranch vc (GzrdSkipBE strict prog gEnv m0 os0 s0 n s3)
        (gzrdSkipAfter strict prog contracts gEnv K s3)
    onBreak := fun s2 => gzrdSkipAfter strict prog contracts gEnv K (s2.exitBlock 1 0)
    onContinue := fun s2 => vcExprR prog zlibPointerConfig contracts gEnv (s2.exitBlock 1 0) [] [] gzrdSkipCond
      fun vc _ s3 _ _ => vcBranch vc (GzrdSkipBE strict prog gEnv m0 os0 s0 n s3)
        (gzrdSkipAfter strict prog contracts gEnv K s3)
    onReturn := (gzrdKBlk K).onReturn
    onGoto := fun _ _ => False }

/-- The one-iteration obligation at a loop head `s1` (registers and stack as at entry). -/
def GzrdSkipIterVC (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (K : ContPost) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
    (gzrdSkipIterK strict prog contracts gEnv m0 os0 K s0 n) s1 gzrdSkipIf

theorem gzrd_skip_loop {strict : Bool} {prog : Prog} {contracts : ContractEnv} {gEnv : Env}
    {m0 : Mem} {os0 : OSState} {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    (HI : GzrdSkipCore prog gEnv m0 os0 { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os }
      { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os })
    (HB : ∀ n m1 os1, GzrdSkipCore prog gEnv m0 os0 { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os }
        { regs := gzrdSkipRegs gz, stack := [], mem := m1, os := os1 } →
      (strict = true → n = gzrdSkipMeas prog { regs := gzrdSkipRegs gz, stack := [], mem := m1, os := os1 }) →
      GzrdSkipIterVC strict prog contracts gEnv m0 os0 K { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os } n
        { regs := gzrdSkipRegs gz, stack := [], mem := m1, os := os1 }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os }
      (annotateCStmt (gzrdSkipCfg (gzrdSkipInv strict prog gEnv m0 os0) (gzrdSkipMeas prog))
        gzreadTU_fn_gz_skip.body) := by
  rw [gzrd_skip_ann, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  refine ⟨?_, fun n s1 hn => ?_⟩
  · cases strict
    · exact HI
    · exact ⟨HI, rfl⟩
  · have hc : GzrdSkipCore prog gEnv m0 os0 { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os } s1 ∧
        (strict = true → n = gzrdSkipMeas prog s1) := by
      cases strict
      · exact ⟨hn.2, fun h => absurd h (by decide)⟩
      · exact ⟨hn.1, fun _ => hn.2⟩
    obtain ⟨hc1, hc2⟩ := hc
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    have hr1 : r1 = gzrdSkipRegs gz := hc1.1
    have hs1 : stk1 = [] := hc1.2.1
    subst hr1; subst hs1
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    exact vcStmtGen_mono (k1 := gzrdSkipIterK strict prog contracts gEnv m0 os0 K
        { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os } n) ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ _ h => False.elim h⟩
      (HB n m1 os1 hc1 hc2)

/-! ## Callee environment and the `vcFnSafeSplit` from the one-iteration obligations -/

/-- Callee environment of `gz_skip`: `gz_skip_have` (coherent, proved here), `gz_fetch` (coherent, parameter),
`gz_error`. -/
noncomputable def gzrdSkipSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_skip_have" => some (gzrdSkipHaveSpecCoh h userExt).spec.toSafeSpec
  | "gz_fetch" => some F.spec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec.toSafeSpec
  | _ => none

/-- The one-iteration obligations of `gz_skip` in mode `strict` (`term` mode: with a read budget). -/
def GzrdSkipIterObl (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    Prop :=
  ∀ m os (gw : GzWitness), GzSkipPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    (strict = true → os.readBudget.isSome = true) →
    ∀ n m1 os1, GzrdSkipCore prog gEnv m0 os0 { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os }
        { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m1, os := os1 } →
      (strict = true → n = gzrdSkipMeas prog { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m1, os := os1 }) →
      GzrdSkipIterVC strict prog contracts gEnv m0 os0
        (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n
        { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m1, os := os1 }

theorem gzrd_skip_vcFnSafeSplit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HS : GzrdSkipIterObl false prog specs.toContracts gEnv m0 os0)
    (HT : GzrdSkipIterObl true prog specs.toTermSpecs.toContracts gEnv m0 os0) :
    vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_skip
      (annotateCStmt (gzrdSkipCfg (gzrdSkipInv false prog gEnv m0 os0) (gzrdSkipMeas prog)) gzreadTU_fn_gz_skip.body)
      (annotateCStmt (gzrdSkipCfg (gzrdSkipInv true prog gEnv m0 os0) (gzrdSkipMeas prog)) gzreadTU_fn_gz_skip.body)
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCohSz prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, rfl, hst, skip, hsk, hpos⟩ := hpre
  have HI : GzrdSkipCore prog gEnv m0 os0 { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os }
      { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } :=
    ⟨rfl, rfl, gw, gw, rfl, hst, gzrd_skipInv_init hst, skip, hsk, hpos⟩
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig specs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_skip.name ++ prog.globalEnv) gzreadTU_fn_gz_skip.retTy _
      (fnEntryState gzreadTU_fn_gz_skip m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_skip.name = [] from h.prog_fnStatics_gz_skip, List.nil_append,
      h.base.globalEnv_eq]
    exact gzrd_skip_loop HI (fun n m1 os1 hc hn => HS m os gw hpre0 (fun h => absurd h (by decide)) n m1 os1 hc hn)
  · show vcStmtGen true prog zlibPointerConfig specs.toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_skip.name ++ prog.globalEnv) gzreadTU_fn_gz_skip.retTy _
      (fnEntryState gzreadTU_fn_gz_skip m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_skip.name = [] from h.prog_fnStatics_gz_skip, List.nil_append,
      h.base.globalEnv_eq]
    exact gzrd_skip_loop HI (fun n m1 os1 hc hn => HT m os gw hpre0 (fun _ => hbud) n m1 os1 hc hn)

/-- `gz_skip` against `FrozenGzSkipPostCoh`, from the one-iteration obligations in both modes. -/
noncomputable def gzrdSkipSpecCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (HS : GzrdSkipIterObl false prog (gzrdSkipSpecs h userExt F).toContracts gEnv m0 os0)
    (HT : GzrdSkipIterObl true prog (gzrdSkipSpecs h userExt F).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCohSz prog gEnv m0 os0) :=
  gzrdSkipSpecSzOfVC h userExt (gzrdSkipSpecs h userExt F) _ _ (gzrd_skip_vcFnSafeSplit h _ HS HT)

end Zlib.Proof.GzreadRd
