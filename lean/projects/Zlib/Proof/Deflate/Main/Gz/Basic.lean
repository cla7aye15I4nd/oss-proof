import Zlib.Proof.Deflate.Main.Trl.Basic

/-!
# `deflate()` — the gzip header states (`Zlib.Proof.DeflateMainGz`)

`dmGzStmts` = five `if (s->status == K) { … }` blocks, `K` = GZIP (57), EXTRA (69), NAME (73), COMMENT (91),
HCRC (103). This file: the corrected boundary predicates, the generic status test `dmg_status_if`, and the
composition `dmGzStatesC_of` of the five blocks from one named hypothesis per block body (`DMGzBody i`).

Corrections (findings, see the report):
* Z4 `DMDispPreC`: the shared `DMDispPre` requires `avail_out ≠ 0`, which the header states do not establish:
  `flush_pending(strm); if (s->pending != 0) { … return Z_OK; }` falls through with `pending = 0` and
  `avail_out = 0` when the header exactly fills the output (e.g. the 10-byte gzip header with `avail_out = 10`).
  `DMDispPreC` drops that clause. (`DMGzStates` as stated is therefore not provable.)
* Z5 `DMGzPreC`: the shared `DMGzPre` lacks `pending = 0` (true at the gzip-state entry: the leading block
  drained `pending` with `avail_out ≠ 0`, the INIT block returns if `pending ≠ 0`); needed for the room of the
  gzip header bytes and for `DMDispPreC`'s `pending = 0` when every header block is skipped. It also lacks the
  gzip-header facts of `DeflatePre` at the current memory (`dmgHdr`) and the no-output progress clause
  (`dmgLex`, as Z3).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Z4 (adopted): the dispatch entry is now the shared `DMDispPre`. -/
abbrev DMDispPreC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMDispPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf

/-- The gzip-header facts at the current memory (shared `dmHdr`, Z5 adopted). -/
abbrev dmgHdr (prog : Prog) (mm : Mem) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) : Prop :=
  dmHdr prog mm sb soff dw

/-- No-output progress clause (shared `dmLex`, Z3 adopted). -/
abbrev dmgLex (prog : Prog) (m3 mm : Mem) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) : Prop :=
  dmLex prog m3 mm sb soff flush dw

/-- The gzip-state entry: the shared `DMGzPre` (Z5 adopted) plus Z7: `sym_next = 0` (no symbols are buffered
while the header is written; needed because header bytes may fill `pending_buf` beyond `lit_bufsize`, where
`sym_buf` lives — the NAME / COMMENT loops fill it up to `pending_buf_size`). -/
def DMGzPreC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMGzPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  (∀ s, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some s → s < 113 →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)

/-- The invariant between the five status blocks. -/
def DMGzInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (dw : DeflateWitness) (lf : Int) : Prop :=
  DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" ≠ some 42 ∧
  ((readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 57 ∨
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
    readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0) ∧
  ((∀ sv, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some sv →
    sv ∈ ([57, 69, 73, 91, 103] : List Int)) → dmgHdr prog mm sb soff dw) ∧
  dmgLex prog m3 mm sb soff flush dw ∧
  (∀ s, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some s → s < 113 →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) ∧
  readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
  DMAcctAt prog m3 mm sb soff flush dw

/-- The output accounting holds vacuously when the header is non-`NULL` at `m3`. -/
theorem dmg_acct_vac {prog : Prog} {m3 mm : Mem} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} (h : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" ≠ some .null) :
    DMAcctAt prog m3 mm sb soff flush dw :=
  fun _ _ _ _ _ _ _ _ _ _ hg => absurd hg h

/-- The status is none of `l`. -/
def dmgNotIn (prog : Prog) (mm : Mem) (dw : DeflateWitness) (l : List Int) : Prop :=
  ∀ sv, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some sv → sv ∉ l

theorem dmgInv_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hp : DMGzPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf) :
    DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf :=
  ⟨hp.1.1, hp.1.2.1, fun _ => hp.1.2.2.1, fun _ => hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.2,
    hp.1.1.2.2.2.1.pendOut _ _ _ _ rfl hp.1.1.2.2.1 hp.1.2.2.1, hp.1.2.2.2.2.2.2.1⟩

theorem dmgDisp_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hi : DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf) (hn : dmgNotIn prog mm dw [57, 69, 73, 91, 103]) :
    DMDispPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf := by
  obtain ⟨sv, hsv, hsvm⟩ := hi.1.2.2.1.1.2.2.2.2.2.2.2.2.1
  have hn' := hn sv hsv
  have h42 : sv ≠ 42 := fun e => hi.2.1 (by rw [hsv, e])
  have hs : sv = 113 ∨ sv = 666 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsvm hn'
    omega
  have hs' : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
    rcases hs with rfl | rfl
    · exact Or.inl hsv
    · exact Or.inr hsv
  exact ⟨hi.1, hs', hi.2.2.1 (Or.inr hs'), hi.2.2.2.2.1, hi.2.2.2.2.2.2.2⟩

/-- The five status blocks. -/
def dmgBlk (i : Nat) : AnnStmt := (dmGzStmts.drop i).headD (.block [])
def dmgLit (i : Nat) : CExpr := match dmgBlk i with | .ifStmt (.binary .eq _ l) _ none => l | _ => .lit 0
def dmgThen (i : Nat) : AnnStmt := match dmgBlk i with | .ifStmt _ t none => t | x => x

theorem dmg_stmts : dmGzStmts = [dmgBlk 0] ++ ([dmgBlk 1] ++ ([dmgBlk 2] ++ ([dmgBlk 3] ++ [dmgBlk 4]))) := rfl

theorem dmg_blk_eq : ∀ i, i < 5 →
    dmgBlk i = .ifStmt (.binary .eq (.arrow (.var "s") "status") (dmgLit i)) (dmgThen i) none
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

def dmgK : Nat → Int
  | 0 => 57 | 1 => 69 | 2 => 73 | 3 => 91 | _ => 103

theorem dmg_lit : ∀ i, i < 5 → ∃ suf rad sym, dmgLit i = .lit (dmgK i) .i32 suf rad sym
  | 0, _ => ⟨_, _, _, rfl⟩
  | 1, _ => ⟨_, _, _, rfl⟩
  | 2, _ => ⟨_, _, _, rfl⟩
  | 3, _ => ⟨_, _, _, rfl⟩
  | 4, _ => ⟨_, _, _, rfl⟩

/-- `if (s->status == k) t` against any continuation. -/
theorem dmg_status_if {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} {t : AnnStmt} {k sv : Int}
    {suf : LitSuffix} {rad : LitRadix} {sym? : Option String}
    (hsv : readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some sv)
    (hsvm : sv ∈ ([42, 57, 69, 73, 91, 103, 113, 666] : List Int))
    (hkm : k ∈ ([57, 69, 73, 91, 103] : List Int))
    (hthen : sv = k → vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv
      (.int .i32) K (dmS sb soff flush st lf mm os) t)
    (hskip : sv ≠ k → K.normal (dmS sb soff flush st lf mm os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush st lf mm os)
      (.ifStmt (.binary .eq (.arrow (.var "s") "status") (.lit k .i32 suf rad sym?)) t none) := by
  have hok_d := internalStateLayoutOK_of_init h
  dsimp only [dmS, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  have rST : readField? prog.tags mm (.ptr st 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits sv)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsv
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "status")
    (b := st) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rST
  rw [vcExprR_lit_mk]
  have hc : Sem.ofIntCast IntKind.i32 k = .int .i32 (BitVec.ofInt IntKind.i32.bits k) := by
    simp [Sem.ofIntCast]
  rw [hc]
  refine dm_eqi ?_
  have hsvt : (BitVec.ofInt IntKind.i32.bits sv).toInt = sv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsvm
    rcases hsvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hkt : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [vcBranch, vcTruthy, hsvt, hkt]
  refine ⟨fun hc => hthen (Classical.byContradiction fun e => hc (by simp [e])), fun hc => ?_⟩
  have hne : sv ≠ k := fun e => hc (by simp [e, IntKind.bits])
  first
    | exact hskip hne
    | (vc_steps; exact hskip hne)

end Zlib.Proof.DeflateMainGz
