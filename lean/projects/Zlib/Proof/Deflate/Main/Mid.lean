import Zlib.Proof.Deflate.Main.Init.If

/-!
# `deflate()` — the three-way split of `DM7Tail` (`Zlib.Proof.DeflateMainMid`)

`dmStmts.drop 12` = `dmGzStmts` (GZIP/EXTRA/NAME/COMMENT/HCRC state blocks) ++ `dmDispStmts` (the compression
dispatch `if (strm->avail_in != 0 || s->lookahead != 0 || …) { … }`) ++ `dmTrlStmts` (from
`if (flush != Z_FINISH) return Z_OK;` to the end). Boundary predicates (all relative to the post-`last_flush`
memory `m3`, the current memory `mm`, the stream `sb soff`, `flush`, the witness `dw` and the entry `last_flush`
value `lf`; register file `dmRegs3`, empty stack — state `dmS`):

* `DMMid`: the accumulated effect `m3 → mm` satisfies every return-independent clause of the corrected post
  (`FrozenDeflatePostC … (.int .i32 (-2)) mm` — with `r = Z_STREAM_ERROR` the return-specific clauses are
  vacuous), `DeflateProgressG m3 … mm`; `DeflateStateInv mm`, `DMExtra … mm` (re-established at rest),
  `last_flush = flush` at `mm`, and the idle-case exclusion carried from the leading block.
* `DMGzPre` = `DMMid` ∧ `status ≠ INIT_STATE` (entry of the gzip header states);
* `DMDispPre` = `DMMid` ∧ `status ∈ {BUSY_STATE, FINISH_STATE}` ∧ `pending = 0` ∧ `avail_out ≠ 0`
  (exit of the header states, entry of the dispatch);
* `DMTrlPre` = `DMMid` ∧ `status ∈ {BUSY, FINISH}` ∧ (`flush = Z_FINISH → status = FINISH_STATE`) ∧ progress
  made unless `flush ≥ Z_FINISH` (for `return Z_OK`) ∧ `Z_NO_FLUSH` drained input if output space is left ∧
  `pending = 0` if output space is left (exit of the dispatch, entry of the trailer).

The predicates live in `DeflateMainBoundary`. Parts (named hypotheses): `DMGzStates`,
`DMDispatch`, `DMTrailer`; composition `dm7Tail_of_parts`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def dmGzStmts : List AnnStmt := (dmStmts.drop 12).take 5
def dmDispStmts : List AnnStmt := (dmStmts.drop 17).take 1
def dmTrlStmts : List AnnStmt := dmStmts.drop 18

/-- Shape checks for the split points. -/
def dmIsFlushNeFinish : AnnStmt → Bool
  | .ifStmt (.binary .ne (.var "flush") _) _ none => true
  | _ => false

def dmIsStatusIf (k : Nat) : AnnStmt → Bool
  | .ifStmt (.binary .eq (.arrow (.var "s") "status") (.lit n _ _ _)) _ none => n == k
  | _ => false

def dmIsDispatch : AnnStmt → Bool
  | .ifStmt (.logOr (.logOr (.binary .ne (.arrow (.var "strm") "avail_in") _) _) _) _ none => true
  | _ => false

theorem dm_split_check :
    (dmGzStmts.map (dmIsStatusIf 0)).length = 5 ∧
    dmIsStatusIf 57 (dmGzStmts.headD (.block [])) = true ∧
    dmIsStatusIf 103 (dmGzStmts.getLastD (.block [])) = true ∧
    dmIsDispatch (dmDispStmts.headD (.block [])) = true ∧
    dmIsFlushNeFinish (dmTrlStmts.headD (.block [])) = true := by
  decide

/-- Named hypothesis: the gzip header states, from `DMGzPre` to `DMDispPre` (or a return). -/
def DMGzStates {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ mm, DMGzPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMDispPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) dmGzStmts

/-- Named hypothesis: the compression dispatch, from `DMDispPre` to `DMTrlPre` (or a return). -/
def DMDispatch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ mm, DMDispPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMTrlPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) dmDispStmts

/-- Named hypothesis: the trailer, from `DMTrlPre` to the final return. -/
def DMTrailer {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ mm, DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      (dmS sb soff flush st lf mm os) dmTrlStmts

theorem dm7Tail_of_parts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DMGzStates h userExt B) (hdisp : DMDispatch h userExt B) (htrl : DMTrailer h userExt B) :
    DM7Tail h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5 m6 h7 hinv6
  have hgz' := hgz m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  have hdisp' := hdisp m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv
    hinv3
  have htrl' := htrl m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  have e1 : dmStmts.drop 12 = dmGzStmts ++ (dmDispStmts ++ dmTrlStmts) := by
    unfold dmGzStmts dmDispStmts dmTrlStmts
    rw [show dmStmts.drop 17 = (dmStmts.drop 12).drop 5 by rw [List.drop_drop],
      show dmStmts.drop 18 = ((dmStmts.drop 12).drop 5).drop 1 by rw [List.drop_drop, List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  rw [e1]
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) (hgz' m6 h7) ?_
  rintro s' ⟨mm', hd, rfl⟩
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) (hdisp' mm' hd) ?_
  rintro s' ⟨mm'', ht, rfl⟩
  exact htrl' mm'' ht

end Zlib.Proof
