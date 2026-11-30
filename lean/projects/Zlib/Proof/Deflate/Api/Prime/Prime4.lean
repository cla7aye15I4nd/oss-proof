import Zlib.Proof.Deflate.Api.Prime.Prime3

/-!
# `deflatePrime` body VC, the `do … while (bits)` loop (`Zlib.Proof.DeflateApiPrime4`)

Segment (c): `primeLoopSeg_of` proves `PrimeLoopSeg` for the annotated loop `prLoopAnn` and the
final `return Z_OK;`, from the per-iteration body segment `PrimeBodySeg`. The loop invariant
`prInv` keeps full `DeflateStateInv`, `pending_out == pending_buf`, `sym_next == 0`, the output
budget `pending + (bi_valid + bits) / 8 ≤ pending_buf_size`, `0 ≤ bits ≤ 16`, and the effect within
`dw.ownedList`; the measure `prMeas` is `2 * bits + [bi_valid ≥ 8]` (an iteration with
`bi_valid == 16` puts no bits but empties `bi_valid` through `_tr_flush_bits`).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def prRegsP (stBid : BlockId) (bits value : BitVec IntKind.i32.bits) (putV needV strmPtr : Val) : RegEnv :=
  [("need", needV, .int .i32),
   ("put", putV, .int .i32),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("value", .int .i32 value, .int .i32),
   ("bits", .int .i32 bits, .int .i32),
   ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

/-- Loop measure: `2 * bits + [bi_valid ≥ 8]`. -/
noncomputable def prMeas (tags : TypeEnv) (s : SymState) : Nat :=
  (match s.regs.lookup "bits" with
    | some (.int _ b, _) => 2 * b.toNat
    | _ => 0) +
  (match s.regs.lookup "s" with
    | some (.ptr st _, _) =>
      match readIntField? tags s.mem (.ptr st 0) "internal_state" "bi_valid" with
      | some x => if 8 ≤ x then 1 else 0
      | none => 0
    | _ => 0)

/-- Loop invariant (relative to the loop-entry state `s0`). -/
def prInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Nat → SymState → Prop :=
  fun s0 n s1 =>
    n = prMeas prog.tags s1 ∧ s1.stack = [] ∧ s1.os = s0.os ∧
    ∃ (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (b v : BitVec IntKind.i32.bits) (putV needV : Val)
      (bv : Int) (pend pbsz : Nat),
      s1.regs = prRegsP dw.stBid b v putV needV (.ptr sb soff) ∧
      (∃ t, s0.regs.lookup "strm" = some (.ptr sb soff, t)) ∧
      LibGlobalsOk prog gEnv m0 os0 s1.mem s1.os ∧
      DeflateStateInv prog.tags gEnv s1.mem (.ptr sb soff) dw ∧ sb ∉ dw.ownedList ∧
      readField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
      readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
      readIntField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
      readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz ∧
      (pend : Int) + (bv + b.toInt) / 8 ≤ pbsz ∧ 0 ≤ b.toInt ∧ b.toInt ≤ 16 ∧
      PrimeMutPost prog gEnv s0.mem s0.os (.ptr sb soff) s1.mem

noncomputable def prCfg (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnConfig where
  loops := fun _ => some ⟨prInv prog gEnv m0 os0, prMeas prog.tags⟩

def prLoopC : CStmt := match prRestC with | _ :: _ :: _ :: a :: _ => a | _ => .nop
def prRetC : CStmt := match prRestC with | _ :: _ :: _ :: _ :: a :: _ => a | _ => .nop
def prBodyC : CStmt := match prLoopC with | .doWhileStmt b _ => b | _ => .nop

noncomputable def prLoopAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  annotateCStmt (prCfg prog gEnv m0 os0) prLoopC
def prRetAnn : AnnStmt := annotateCStmt {} prRetC
def prBodyAnn : AnnStmt := annotateCStmt {} prBodyC

/-- Post-condition of one loop iteration (before evaluating `bits`). -/
def PrimeBodyPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  prInv prog gEnv m0 os0 s0 (prMeas prog.tags s2) s2 ∧
  (∀ b, (∃ t, s2.regs.lookup "bits" = some (.int .i32 b, t)) → b ≠ 0 → prMeas prog.tags s2 < n)

/-- Remaining segment (c)/(d) body: one iteration of the `do … while (bits)` body
(`put` computation, `bi_buf` / `bi_valid` update, `_tr_flush_bits(s)`, `value >>= put`, `bits -= put`). -/
def PrimeBodySeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (k : ContPost) (s0 : SymState) (n : Nat) (s1 : SymState),
    prInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, PrimeBodyPost prog gEnv m0 os0 s0 n s2 → k.normal s2) →
    vcStmtGen true prog zlibPointerConfig (primeSpecs h userExt).toContracts gEnv (.int .i32) k s1
      ((annotateCStmtAux (prCfg prog gEnv m0 os0) 1 0 prBodyC).1)

set_option maxHeartbeats 12000000 in
theorem primeLoopSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hb : PrimeBodySeg h userExt) :
    PrimeLoopSeg h userExt [prLoopAnn prog gEnv m0 os0, prRetAnn] := by
  intro K mc os sb soff dw bits value needV bv pend pbsz hlib hdw hsb hpo hsn hbv hpend hpbsz hbud hb0 hb16 hret
  rw [vcStmtListGen_cons_mk]
  rw [show prLoopAnn prog gEnv m0 os0 = AnnStmt.doWhileLoop ((annotateCStmtAux (prCfg prog gEnv m0 os0) 1 0 prBodyC).1)
      (.var "bits") (prInv prog gEnv m0 os0) (prMeas prog.tags) from rfl]
  refine vcStmtGen_doWhileLoop_intro
    ⟨rfl, rfl, rfl, sb, soff, dw, bits, value, .undef, needV, bv, pend, pbsz, rfl, ⟨_, rfl⟩, hlib, hdw, hsb, hpo, hsn,
      hbv, hpend, hpbsz, hbud, hb0, hb16, Or.inl (MemBlocksUnchanged.refl _)⟩ ?_
  intro n s1 hinv
  refine hb _ _ n s1 hinv ?_
  rintro ⟨r2, stk2, mm2, oo2⟩ hpost
  have hpost' := hpost
  obtain ⟨⟨_, hstk, hos, sb', soff', dw', b, v, putV, needV', bv', pend', pbsz', hregs, ⟨t, hs0⟩, hlib', hdw', hsb',
    hpo', hsn', hbv', hpend', hpbsz', hbud', hb0', hb16', hmp⟩, hdec⟩ := hpost'
  dsimp only at hstk hos hregs hlib' hmp hdec ⊢
  subst hstk hregs
  have e : (Val.ptr sb soff, CTy.typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) =
      (Val.ptr sb' soff', t) := Option.some.inj hs0
  injection e with e1; injection e1 with e2 e3; subst e2 e3
  dsimp only [prRegsP]
  dapi_steps
  bz_steps
  refine ⟨fun hne => ⟨hdec b ⟨_, rfl⟩ hne, hpost.1⟩, fun _ => ?_⟩
  dsimp only [prRetAnn, annotateCStmt, prRetC, prRestC, prBodyList, deflateTU_fn_deflatePrime, annotateCStmtAux]
  dapi_steps
  subst hos
  first
    | exact ⟨⟨by decide, by decide⟩, hret _ mm2 hlib' hmp⟩
    | exact hret _ mm2 hlib' hmp

end Zlib.Proof.DeflateApi
