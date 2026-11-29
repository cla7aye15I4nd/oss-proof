import Zlib.Proof.DeflateApiSetDict11
import Zlib.Proof.DeflateApiSetDictIns

/-!
# `deflateSetDictionary`: the insert loop (`Zlib.Proof.DeflateApiSetDict12`)

`while (s->lookahead >= MIN_MATCH) { str = s->strstart; n = s->lookahead - (MIN_MATCH-1);
do { … } while (--n); s->strstart = str; s->lookahead = MIN_MATCH-1; fill_window(s); }`

The outer loop is annotated with `sdL1 P M1` (register file fixed up to `str` / `n`, abstract memory
predicate `P` of the loop-entry state, abstract measure `M1`). `sdLoopSeg_of` proves the loop rule (entry,
condition, exit) from the named obligations `SDLInit`, `SDLRead`, `SDLExit` and the body obligation
`SDLBody`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapiL_readField_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧
      readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

theorem dapiL_u32_rt (n : Nat) (hn : n < 2 ^ 32) :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits n))) = n := by
  show ((BitVec.ofInt 32 ((BitVec.ofNat 32 n).toNat : Int)).toNat : Int) = n
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : n < 4294967296 := hn
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt this]

theorem dapiL_branch {c : Bool} {Kt Kf : Prop} (ht : c = true → Kt) (hf : c = false → Kf) :
    vcBranch (.int .i32 (if c = true then 1 else 0)) Kt Kf := by
  cases c
  · unfold vcBranch vcTruthy; exact ⟨fun hc => False.elim (hc rfl), fun _ => hf rfl⟩
  · unfold vcBranch vcTruthy; exact ⟨fun _ => ht rfl, fun hc => False.elim (hc (by decide))⟩

/-- Replace the `str` / `n` registers. -/
def sdLSetV (r : RegEnv) (strV nV : Val) : RegEnv :=
  r.map fun e => if e.1 = "str" then (e.1, strV, e.2.2) else if e.1 = "n" then (e.1, nV, e.2.2) else e

theorem sdLSetV_X (stBid : BlockId) (dictPtr : Val) (dlen : BitVec IntKind.u32.bits) (strmPtr : Val)
    (w : BitVec IntKind.i32.bits) (availV nextV strV nV : Val) :
    sdLSetV (sdRegsX stBid dictPtr dlen strmPtr w availV nextV) strV nV =
      sdRegsY stBid dictPtr dlen strmPtr w availV nextV strV nV := by
  simp [sdLSetV, sdRegsX, sdRegsY]

/-- Outer loop invariant: registers as at entry up to `str` / `n`, abstract memory predicate `P`. -/
def sdL1Inv (P : SymState → Mem → Prop) (M1 : SymState → Nat) : SymState → Nat → SymState → Prop :=
  fun s0 k s1 => ∃ (strV nV : Val) (m1 : Mem),
    s1 = { regs := sdLSetV s0.regs strV nV, stack := [], mem := m1, os := s0.os } ∧ P s0 m1 ∧ k = M1 s1

def sdL1 (P : SymState → Mem → Prop) (M1 : SymState → Nat) : LoopAnn := ⟨sdL1Inv P M1, M1⟩

/-- The annotated outer `while`. -/
def sdLWhileAnn (L1 L2 : LoopAnn) : AnnStmt := ((sdRestAnn L1 L2).drop 10).headD (.block [])

def sdLCond : CExpr := match sdLWhileAnn sdLA0 sdLA0 with
  | .whileLoop c _ _ _ => c
  | _ => .var "s"

def sdLBody (L1 L2 : LoopAnn) : AnnStmt := match sdLWhileAnn L1 L2 with
  | .whileLoop _ b _ _ => b
  | _ => .block []

theorem sdLWhileAnn_eq (L1 L2 : LoopAnn) :
    sdLWhileAnn L1 L2 = .whileLoop sdLCond (sdLBody L1 L2) L1.inv L1.meas := rfl

theorem sdLCond_eq : sdLCond = .binary .ge ((CExpr.var "s").arrow "lookahead") (.lit 3 .i32 .none .dec none) := rfl

/-- The premises of `SDLoopSeg`, as one conjunction. -/
def SDLPrem (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat) (mA m4 m5 : Mem) (av : Nat) (nv : Val) : Prop :=
    LibGlobalsOk prog gEnv m0 os0 mc os ∧
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw ∧ SDEnt prog.tags mc (.ptr sb soff) dw ∧ sb ∉ dw.ownedList ∧
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) ∧
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) ∧
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) ∧
    Readable mc (.ptr dictB dictOff) dlen.toNat ∧
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w ∧
    SDGuardOK prog.tags mc dw.stBid w ∧
    ROExt mc mR ∧ MemMutRange mR m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) ∧
    (∃ ad, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some ad) ∧
    MemMutRange m1 m2 dw.stBid ((0 : Int64).toInt.toNat + (dcFd "wrap").off)
      ((0 : Int64).toInt.toNat + (dcFd "wrap").off + (dcFd "wrap").sz) ∧
    StructAt prog.tags m2 dw.stBid 0 internalStateSchema true (FieldVals.empty.set "wrap" (.int .i32 0)) ∧
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize ∧
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize ∧
    SDOverPost prog.tags m2 m3 dw dictOff dictOff' dlen dlen' w wsize hsize ∧
    readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some av ∧
    readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some nv ∧
    MemMutRange m3 mA sb (soff.toInt.toNat + 8) (soff.toInt.toNat + 8 + 4) ∧
    MemMutRange mA m4 sb (soff.toInt.toNat + 0) (soff.toInt.toNat + 0 + 8) ∧
    StructAt prog.tags m4 sb soff zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 dlen')).set "next_in" (.ptr dictB dictOff')) ∧
    FillWindowPre prog gEnv m0 os0 m4 os [.ptr dw.stBid 0] ∧
    FrozenFillWindowPost prog gEnv m0 os0 m4 os [.ptr dw.stBid 0] .void m5 os

/-- The loop-entry state. -/
def sdLS0 (dw : DeflateWitness) (dictB : BlockId) (dictOff' : Int64) (dlen' : BitVec IntKind.u32.bits)
    (sb : BlockId) (soff : Int64) (w : Int) (av : Nat) (nv : Val) (m5 : Mem) (os : OSState) : SymState :=
  { regs := sdRegsX dw.stBid (.ptr dictB dictOff') dlen' (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits av)) nv,
    stack := [], mem := m5, os := os }

/-- A loop-head state (`str` / `n` arbitrary). -/
def sdLS1 (dw : DeflateWitness) (dictB : BlockId) (dictOff' : Int64) (dlen' : BitVec IntKind.u32.bits)
    (sb : BlockId) (soff : Int64) (w : Int) (av : Nat) (nv strV nV : Val) (m : Mem) (os : OSState) : SymState :=
  { regs := sdRegsY dw.stBid (.ptr dictB dictOff') dlen' (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits av)) nv strV nV,
    stack := [], mem := m, os := os }

/-- (init) The outer predicate holds at loop entry (after the first `fill_window`). -/
def SDLInit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv,
    SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv →
    P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m5

/-- (read) Under the outer predicate, `s->lookahead` reads as a number. -/
def SDLRead (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem),
    SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv →
    P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m →
    ∃ la, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la

/-- (exit) The outer predicate with `lookahead < MIN_MATCH` gives the exit predicate `SDExitC X`. -/
def SDLExit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop) (X : SDExitX) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem)
    (la : Nat) (strV nV : Val),
    SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv →
    P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la → la < 3 →
    SDExitC prog gEnv m0 os0 X mc os sb soff dw av nv w (sdLS1 dw dictB dictOff' dlen' sb soff w av nv strV nV m os)

/-- (body) The VC of the loop body (`str = …; n = …; do … while (--n); …; fill_window(s);`) from a loop-head
state with `lookahead ≥ MIN_MATCH`, to the invariant at a smaller measure. -/
def SDLBody {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (P : SymState → Mem → Prop) (M1 : SymState → Nat) (L2 : LoopAnn) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem)
    (la : Nat) (strV nV : Val) (k : ContPost),
    SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv →
    P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la → 3 ≤ la →
    vcStmtGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32)
      { normal := fun s3 => M1 s3 < M1 (sdLS1 dw dictB dictOff' dlen' sb soff w av nv strV nV m os) ∧
          sdL1Inv P M1 (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) (M1 s3) s3
        onBreak := k.normal
        onContinue := fun s3 => M1 s3 < M1 (sdLS1 dw dictB dictOff' dlen' sb soff w av nv strV nV m os) ∧
          sdL1Inv P M1 (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) (M1 s3) s3
        onReturn := k.onReturn
        onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl (sdLBody (sdL1 P M1) L2) = false ∧ k.onGoto lbl s3 }
      (sdLS1 dw dictB dictOff' dlen' sb soff w av nv strV nV m os) (sdLBody (sdL1 P M1) L2)

set_option maxHeartbeats 40000000 in
/-- The insert loop from `SDLInit`, `SDLRead`, `SDLExit` and `SDLBody`. -/
theorem sdLoopSeg_of_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (P : SymState → Mem → Prop) (M1 : SymState → Nat) (L2 : LoopAnn) (X : SDExitX)
    (hinit : SDLInit prog gEnv m0 os0 P) (hrd : SDLRead prog gEnv m0 os0 P) (hexit : SDLExit prog gEnv m0 os0 P X)
    (hbody : SDLBody h userExt P M1 L2) :
    SDLoopSeg h userExt (sdL1 P M1) L2 (SDExitC prog gEnv m0 os0 X) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 k hk
  have hp : SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
      mA m4 m5 av nv :=
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23,
      a24, a25, a26, a27⟩
  have hok := internalStateLayoutOK_of_init h
  change vcStmtGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) k
    (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) (sdLWhileAnn (sdL1 P M1) L2)
  rw [sdLWhileAnn_eq]
  dsimp only [sdLS0]
  rw [vcStmtGen_whileLoop_mk]
  simp only [↓reduceIte]
  refine ⟨⟨.undef, .undef, m5, by rw [sdLSetV_X], hinit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp, rfl⟩,
    fun n s1 hinv => ?_⟩
  obtain ⟨strV, nV, m, rfl, hP, hn⟩ := hinv
  dsimp only at hP hn ⊢
  rw [sdLSetV_X]
  rw [sdLSetV_X] at hn
  obtain ⟨la, hla⟩ := hrd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hp hP
  obtain ⟨hla32, hla_rf⟩ := dapiL_readField_u32 hok rfl (by deflate_schema_field_tac) rfl hla
  rw [sdLCond_eq, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok rfl (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hla_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [dapiL_u32_rt la hla32]
  refine dapiL_branch (fun hc => ?_) (fun hc => ?_)
  · have h3 : 3 ≤ la := by
      simp [Sem.cmpOrd] at hc; omega
    subst hn
    exact hbody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la strV nV k hp hP hla h3
  · have h3 : la < 3 := by
      simp [Sem.cmpOrd] at hc; omega
    exact hk _ (hexit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la strV nV hp hP hla h3)

end Zlib.Proof.DeflateApi
