import Zlib.Proof.Deflate.Stored.Tail.St
import Zlib.Proof.Deflate.Stored.Tail.Tail1

/-!
# `deflate_stored` tail: segment decomposition (`Zlib.Proof.DeflateStoredTailSeg`)

`dsTailRest = [T1, T2] ++ [T3, T4] ++ R`: `T1` is `if (used) { ... }`, `T2` the `high_water` update,
`T3` `if (last) { s->bi_used = 8; return finish_done; }`, `T4` the `flush` early return, `R` the fill
section and the final block.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def dsT3 : AnnStmt :=
  .ifStmt (.var "last")
    (.block [.expr (.assign .eq ((CExpr.var "s").arrow "bi_used") (.lit 8)),
      .returnStmt (some (.var "finish_done"))]) none

def dsT4cond : CExpr :=
  (((CExpr.binary .ne (.var "flush") (.lit 0)).logAnd (CExpr.binary .ne (.var "flush") (.lit 4))).logAnd
    (CExpr.binary .eq (((CExpr.var "s").arrow "strm").arrow "avail_in") (.lit 0))).logAnd
    (CExpr.binary .eq (.cast (.int .i64) ((CExpr.var "s").arrow "strstart")) ((CExpr.var "s").arrow "block_start"))

def dsT4 : AnnStmt := .ifStmt dsT4cond (.returnStmt (some (.var "block_done"))) none

theorem dsTailRest_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsTailRest prog gEnv m0 os0 =
      [(dsTailRest prog gEnv m0 os0).getD 0 .nop, (dsTailRest prog gEnv m0 os0).getD 1 .nop] ++
        ([dsT3, dsT4] ++ (dsTailRest prog gEnv m0 os0).drop 4) := rfl

/-- Emission-measure accounting since the entry (`m0E`), current memory `m`: no increase, strict once output
was produced. -/
def DsTupleProg (prog : Prog) (m0E m : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : Prop :=
  ∀ (dw : DeflateWitness) sb soff aInE aOE aIn aOut, stBid = dw.stBid →
    readField? prog.tags m0E (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readNatField? prog.tags m0E (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
    readNatField? prog.tags m0E (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aOut →
    (deflateEmitTuple prog.tags m dw aIn flush.toInt).1 ≤ (deflateEmitTuple prog.tags m0E dw aInE flush.toInt).1 ∧
    (aOut < aOE →
      (deflateEmitTuple prog.tags m dw aIn flush.toInt).1 < (deflateEmitTuple prog.tags m0E dw aInE flush.toInt).1)

/-- State after `if (used) {...}` and the `high_water` update. -/
def DsTailB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  s.stack = [] ∧ s.os = s0.os ∧
  s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
  s.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
  s.regs.lookup "finish_done" = none ∧ s.regs.lookup "block_done" = none ∧
  (∃ l : BitVec IntKind.i32.bits, s.regs.lookup "last" = some (.int .i32 l, .int .i32) ∧ (l = 0 ∨ l = 1) ∧
    (l = 1 → StoredLastFacts prog.tags s.mem stBid flush)) ∧
  DsTailSt prog gEnv m0 os0 s0.mem s.mem s.os stBid flush ∧
  readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "pending" = some 0 ∧
  readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "sym_next" = some 0 ∧
  (∃ pb, readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "pending_buf" = some (.ptr pb 0) ∧
    readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "pending_out" = some (.ptr pb 0)) ∧
  (∀ (l : BitVec IntKind.i32.bits) (dw : DeflateWitness) sb soff aInE aOE aOut,
    s.regs.lookup "last" = some (.int .i32 l, .int .i32) → l = 0 → stBid = dw.stBid →
    readField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
    readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
    readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOut → aOut < aOE →
    0 < (deflateEmitTuple prog.tags s0.mem dw aInE flush.toInt).1) ∧
  (∃ bv, readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8) ∧
  (∀ x, x ∈ (["have", "min_block", "left", "len"] : List String) →
    ∃ v : Val, s.regs.lookup x = some (v, .int .u32)) ∧
  s.regs.lookup "finish_started" = none ∧ s.regs.lookup "need_more" = none ∧
  (∀ x, x ∉ (["used", "have", "left", "len", "all", "last", "min_block", "flush", "s"] : List String) →
    s.regs.lookup x = none) ∧
  (∃ bs, readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some bs ∧ 0 ≤ bs) ∧
  (∀ l : BitVec IntKind.i32.bits, s.regs.lookup "last" = some (.int .i32 l, .int .i32) → l = 0 →
    DsTupleProg prog s0.mem s.mem stBid flush) ∧
  (∀ (l : BitVec IntKind.i32.bits) (mbv : BitVec IntKind.u32.bits),
    s.regs.lookup "last" = some (.int .i32 l, .int .i32) → l = 0 →
    s0.regs.lookup "min_block" = some (.int .u32 mbv, .int .u32) →
    StoredBreakFacts prog.tags s.mem stBid flush mbv.toNat)

/-- State after `if (last) ...` and the `flush` early return, both not taken. -/
def DsTailC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  DsTailB prog gEnv m0 os0 s0 stBid flush s ∧ s.regs.lookup "last" = some (.int .i32 0, .int .i32) ∧
  (flush.toInt = 0 ∨ flush.toInt = 4 ∨
    ∀ sb soff, readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      ∀ ai ss bks, readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
        readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss →
        readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some bks →
        ai ≠ 0 ∨ (ss : Int) ≠ bks)

/-- Obligation (tail segment A): `if (used) { ... }` and the first `high_water` update. -/
def DsTailAVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s3 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailM1 prog gEnv m0 os0 s0 s3 →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailB prog gEnv m0 os0 s0 stBid flush } s3
      [(dsTailRest prog gEnv m0 os0).getD 0 .nop, (dsTailRest prog gEnv m0 os0).getD 1 .nop]

/-- Obligation (tail segment B): `if (last) ...` and the `flush` early return. -/
def DsTailBVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailB prog gEnv m0 os0 s0 stBid flush s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailC prog gEnv m0 os0 s0 stBid flush } s [dsT3, dsT4]

/-- Obligation (tail segment C): the fill section and the final block. -/
def DsTailCVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailC prog gEnv m0 os0 s0 stBid flush s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s ((dsTailRest prog gEnv m0 os0).drop 4)

theorem dsTail2VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hA : DsTailAVC h userExt) (hB : DsTailBVC h userExt) (hC : DsTailCVC h userExt) :
    DsTail2VC h userExt := by
  intro K s0 s3 stBid flush mb used hr0 hs0 hent hm hR
  rw [dsTailRest_shape]
  exact vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) (hA K s0 s3 stBid flush mb used hr0 hs0 hent hm hR)
    (fun s' hB' => vcStmtListGen_append (fun _ => rfl) (fun _ => rfl)
      (hB K s0 s' stBid flush mb used hr0 hs0 hent hB' hR)
      (fun s'' hC' => hC K s0 s'' stBid flush mb used hr0 hs0 hent hC' hR))

/-- `StoredBreakFacts` survives a step that keeps `strm`, `bi_valid`, `avail_out` and
`strstart - block_start + avail_in`. -/
theorem ds_brk_move {tags : TypeEnv} {m m' : Mem} {stBid sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {mbN ss ss' aI aI' : Nat} {bks bks' : Int}
    (hB : StoredBreakFacts tags m stBid flush mbN)
    (hstrm : readField? tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hstrm' : readField? tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hbv : readNatField? tags m' (.ptr stBid 0) "internal_state" "bi_valid" =
      readNatField? tags m (.ptr stBid 0) "internal_state" "bi_valid")
    (hao : readNatField? tags m' (.ptr sb soff) "z_stream_s" "avail_out" =
      readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_out")
    (hss : readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hbs : readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" = some bks)
    (hai : readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI)
    (hss' : readNatField? tags m' (.ptr stBid 0) "internal_state" "strstart" = some ss')
    (hbs' : readIntField? tags m' (.ptr stBid 0) "internal_state" "block_start" = some bks')
    (hai' : readNatField? tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI')
    (hT : (ss' : Int) - bks' + aI' = (ss : Int) - bks + aI) :
    StoredBreakFacts tags m' stBid flush mbN := by
  obtain ⟨sb0, soff0, bv, aIn, aOut, ss0, bks0, f1, f2, f3, f4, f5, f6, hc⟩ := hB
  have es := Option.some.inj (f1.symm.trans hstrm)
  simp only [Val.ptr.injEq] at es
  obtain ⟨e1, e2⟩ := es
  subst e1 e2
  have q1 := Option.some.inj (f3.symm.trans hai)
  have q2 := Option.some.inj (f5.symm.trans hss)
  have q3 := Option.some.inj (f6.symm.trans hbs)
  subst q1 q2 q3
  refine ⟨sb0, soff0, bv, aI', aOut, ss', bks', hstrm', by rw [hbv]; exact f2, hai', by rw [hao]; exact f4, hss', hbs', ?_⟩
  rw [hT]; exact hc

end Zlib.Proof
