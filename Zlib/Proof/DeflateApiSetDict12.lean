import Zlib.Proof.DeflateApiSetDict11
import Zlib.Proof.DeflateApiSetDictIns

/-!
# `deflateSetDictionary`: the insert loop (`Zlib.Proof.DeflateApiSetDict12`)

`while (s->lookahead >= MIN_MATCH) { str = s->strstart; n = s->lookahead - (MIN_MATCH-1);
do { … } while (--n); s->strstart = str; s->lookahead = MIN_MATCH-1; fill_window(s); }`

The outer loop is annotated with `sdL1 P M1` (registers fixed up to `str` / `n`, abstract memory predicate
`P` of the loop-entry state, abstract measure `M1`), the inner `do … while (--n)` with `sdL2 Q` (registers
fixed up to `str` / `n` as numbers, abstract memory predicate `Q`, measure `n`). Proved: the loop rule of both
loops, the condition reads, `str = s->strstart; n = s->lookahead - 2;`, and each insert step through
`dapiI_body_vc` / `dapiI_cond_vc`. Named obligations: `SDLInit`, `SDLRead`, `SDLReadSS`, `SDLExit` (outer),
`SDLQInit`, `SDLQPre`, `SDLQStep` (inner), `SDLAView`, `SDLAFill` (memory facts around the two writes and the
second `fill_window`, whose call is proved); wrapper `deflateSetDictionary_safe_of_loopHyps`.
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

theorem dapiL_lit3 : (if IntKind.u32.signed = true then
        (if IntKind.i32.signed = true then (3#IntKind.i32.bits).toInt else 3 % 2 ^ IntKind.i32.bits).bmod 4294967296
      else
        max ((if IntKind.i32.signed = true then (3#IntKind.i32.bits).toInt else 3 % 2 ^ IntKind.i32.bits) % 4294967296)
          0) = (3 : Int) := by decide

theorem dapiL_sub2 {la : Nat} (h2 : 2 ≤ la) (hla : la < 2 ^ 32) :
    BitVec.ofNat IntKind.u32.bits la -
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 3 - BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits (la - 2) := by
  have e : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 3 - BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat 32 2 := rfl
  rw [e]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 32 la - BitVec.ofNat 32 2).toNat = (BitVec.ofNat 32 (la - 2)).toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : la < 4294967296 := hla
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega : la - 2 < 4294967296)]
  omega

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
  refine ⟨⟨.undef, .undef, m5, by rw [sdLSetV_X]; rfl, hinit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp, rfl⟩,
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
      simp [Sem.cmpOrd] at hc; simp only [dapiL_lit3] at hc; omega
    subst hn
    exact hbody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la strV nV k hp hP hla h3
  · have h3 : la < 3 := by
      simp [Sem.cmpOrd] at hc; simp only [dapiL_lit3] at hc; omega
    exact hk _ (hexit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la strV nV hp hP hla h3)

/-! ## The loop body: `str = s->strstart; n = s->lookahead - (MIN_MATCH-1);` -/

theorem sdLBody_eq (L1 L2 : LoopAnn) : sdLBody L1 L2 = .block
    [.expr (.assign .eq (.var "str") (.arrow (.var "s") "strstart")),
     .expr (.assign .eq (.var "n") (.binary .sub (.arrow (.var "s") "lookahead") (.paren (.binary .sub (.lit 3) (.lit 1))))),
     .doWhileLoop (.block dapiIBody) (.incDec .preDec (.var "n")) L2.inv L2.meas,
     .expr (.assign .eq (.arrow (.var "s") "strstart") (.var "str")),
     .expr (.assign .eq (.arrow (.var "s") "lookahead") (.binary .sub (.lit 3) (.lit 1))),
     .expr (.call (.var "fill_window") [.var "s"])] := rfl

/-- The continuation of the loop body (as in `SDLBody`). -/
def sdLBodyK (P : SymState → Mem → Prop) (M1 : SymState → Nat) (L2 : LoopAnn) (s0 s1 : SymState) (k : ContPost) :
    ContPost :=
  { normal := fun s3 => M1 s3 < M1 s1 ∧ sdL1Inv P M1 s0 (M1 s3) s3
    onBreak := k.normal
    onContinue := fun s3 => M1 s3 < M1 s1 ∧ sdL1Inv P M1 s0 (M1 s3) s3
    onReturn := k.onReturn
    onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl (sdLBody (sdL1 P M1) L2) = false ∧ k.onGoto lbl s3 }

/-- (strstart) Under the outer predicate, `s->strstart` reads as a number. -/
def SDLReadSS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem),
    SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv →
    P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m →
    ∃ ss, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss

/-- (rest) The VC of `do { … } while (--n); s->strstart = str; s->lookahead = MIN_MATCH-1; fill_window(s);`
from `str = strstart`, `n = lookahead - 2`. -/
def SDLRest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (P : SymState → Mem → Prop) (M1 : SymState → Nat) (L2 : LoopAnn) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem)
    (la ss : Nat) (strV nV : Val),
    SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv →
    P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la → 3 ≤ la →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
    ∀ (KB : ContPost), (∀ s', M1 (s'.exitBlock 9 0) < M1 (sdLS1 dw dictB dictOff' dlen' sb soff w av nv strV nV m os) ∧
        sdL1Inv P M1 (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) (M1 (s'.exitBlock 9 0))
          (s'.exitBlock 9 0) → KB.normal s') →
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) KB
      (sdLS1 dw dictB dictOff' dlen' sb soff w av nv (.int .u32 (BitVec.ofNat 32 ss))
        (.int .u32 (BitVec.ofNat 32 (la - 2))) m os)
      [.doWhileLoop (.block dapiIBody) (.incDec .preDec (.var "n")) L2.inv L2.meas,
       .expr (.assign .eq (.arrow (.var "s") "strstart") (.var "str")),
       .expr (.assign .eq (.arrow (.var "s") "lookahead") (.binary .sub (.lit 3) (.lit 1))),
       .expr (.call (.var "fill_window") [.var "s"])]

set_option maxHeartbeats 40000000 in
theorem sdLBody_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (P : SymState → Mem → Prop) (M1 : SymState → Nat) (L2 : LoopAnn)
    (hss : SDLReadSS prog gEnv m0 os0 P) (hrest : SDLRest h userExt P M1 L2) :
    SDLBody h userExt P M1 L2 := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la strV nV k
    hp hP hla h3
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨ss, hssr⟩ := hss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hp hP
  obtain ⟨hla32, hla_rf⟩ := dapiL_readField_u32 hok rfl (by deflate_schema_field_tac) rfl hla
  obtain ⟨hss32, hss_rf⟩ := dapiL_readField_u32 hok rfl (by deflate_schema_field_tac) rfl hssr
  have hR := hrest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la ss strV nV hp hP hla h3 hssr
  rw [sdLBody_eq]
  dsimp only [sdLS1, sdRegsY] at hR ⊢
  rw [vcStmtGen_block_cons_mk]
  refine vcStmtListGen_append
    (ss1 := [.expr (.assign .eq (.var "str") (.arrow (.var "s") "strstart")),
     .expr (.assign .eq (.var "n") (.binary .sub (.arrow (.var "s") "lookahead") (.paren (.binary .sub (.lit 3) (.lit 1)))))])
    (J := fun s' => s' = sdLS1 dw dictB dictOff' dlen' sb soff w av nv
      (.int .u32 (BitVec.ofNat 32 ss)) (.int .u32 (BitVec.ofNat 32 (la - 2))) m os)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' rfl
    exact hR _ (fun s' hs' => hs')
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  refine vcExprR_arrow_readField?_schema hok rfl (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  dapi_steps
  refine ⟨⟨_, rfl⟩, ?_⟩
  refine vcExprR_arrow_readField?_schema hok rfl (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hla_rf ?_
  dapi_steps
  rw [dapiL_sub2 (by omega) hla32]
  refine ⟨by decide, ⟨_, rfl⟩, ?_⟩
  first | rfl | (rw [vcStmtListGen_nil_mk]; rfl)

/-! ## The inner `do { … } while (--n)` loop -/

theorem sdLSetV_Y (stBid : BlockId) (dictPtr : Val) (dlen : BitVec IntKind.u32.bits) (strmPtr : Val)
    (w : BitVec IntKind.i32.bits) (availV nextV strV0 nV0 strV nV : Val) :
    sdLSetV (sdRegsY stBid dictPtr dlen strmPtr w availV nextV strV0 nV0) strV nV =
      sdRegsY stBid dictPtr dlen strmPtr w availV nextV strV nV := by
  simp [sdLSetV, sdRegsY]

/-- Inner loop invariant: registers as at the inner entry up to `str` / `n` (numbers), memory predicate `Q`. -/
def sdL2Inv (Q : SymState → Nat → Nat → Mem → Prop) : SymState → Nat → SymState → Prop :=
  fun s0 k s1 => ∃ (str n : Nat) (m : Mem),
    s1 = { regs := sdLSetV s0.regs (.int .u32 (BitVec.ofNat 32 str)) (.int .u32 (BitVec.ofNat 32 n)),
           stack := [], mem := m, os := s0.os } ∧
    Q s0 str n m ∧ k = n ∧ 1 ≤ n ∧ n < 2 ^ 32

def sdL2Meas (s : SymState) : Nat :=
  match s.regs.lookup "n" with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

def sdL2 (Q : SymState → Nat → Nat → Mem → Prop) : LoopAnn := ⟨sdL2Inv Q, sdL2Meas⟩

theorem sdL2Meas_eq (stBid : BlockId) (dictPtr : Val) (dlen : BitVec IntKind.u32.bits) (strmPtr : Val)
    (w : BitVec IntKind.i32.bits) (availV nextV strV : Val) (n : Nat) (hn : n < 2 ^ 32) (stk : Env) (m : Mem)
    (os : OSState) :
    sdL2Meas (SymState.mk (sdRegsY stBid dictPtr dlen strmPtr w availV nextV strV (.int .u32 (BitVec.ofNat 32 n)))
      stk m os) = n := by
  simp [sdL2Meas, sdRegsY]
  omega

/-- The premises of `dapiI_body_vc` (one insert step at `str`), with their witnesses. -/
def SDLInsPreW (prog : Prog) (dw : DeflateWitness) (m : Mem) (str : Nat)
    (vals : FieldVals) (ih : BitVec 32) (hsh hm wk hsize : Nat) (wblk pblk hblk : Block) : Prop :=
  StructAt prog.tags m dw.stBid 0 internalStateSchema true vals ∧
  vals "ins_h" = some (.int .u32 ih) ∧
  vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
  vals "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧
  vals "window" = some (.ptr dw.winBid 0) ∧
  vals "prev" = some (.ptr dw.prevBid 0) ∧
  vals "head" = some (.ptr dw.headBid 0) ∧
  vals "w_mask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wk - 1))) ∧ wk ≤ 15 ∧
  hsh ≤ 16 ∧ hm < 2 ^ 32 ∧ hm < hsize ∧ str + 3 < 65536 ∧
  m.blocks dw.winBid = some wblk ∧ str + 2 < wblk.size ∧ (∃ u : UInt8, wblk.bytes (str + 2) = .byte u) ∧
  m.blocks dw.prevBid = some pblk ∧ pblk.perm = .rw ∧ 2 * 2 ^ wk ≤ pblk.size ∧ pblk.baseAddr.toNat % 2 = 0 ∧
  m.blocks dw.headBid = some hblk ∧ hblk.perm = .rw ∧ 2 * hsize ≤ hblk.size ∧ hblk.baseAddr.toNat % 2 = 0 ∧
  (∀ i < hsize, ∃ hv : BitVec 16,
    Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv)) ∧
  dw.stBid ≠ dw.prevBid ∧ dw.stBid ≠ dw.headBid ∧ dw.prevBid ≠ dw.headBid

/-- The write facts `dapiI_body_vc` hands its continuation. -/
def SDLInsPostW (prog : Prog) (dw : DeflateWitness) (m : Mem) (os : OSState) (str : Nat)
    (vals : FieldVals) (hm wk : Nat) (pblk hblk : Block)
    (H : BitVec 32) (mA : Mem) (hv : BitVec 16) (m1 : Mem) (pblk1 : Block) (m2 : Mem) (hblk2 : Block) : Prop :=
  H.toNat ≤ hm ∧
  SymHeap1B prog.tags m os mA os dw.stBid 0 internalStateSchema (vals.set "ins_h" (.int .u32 H)) ["ins_h"] ∧
  mA.blocks dw.prevBid = m.blocks dw.prevBid ∧ mA.blocks dw.headBid = m.blocks dw.headBid ∧
  Sem.readVal prog.tags mA dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) = some (.int .u16 hv) ∧
  m1.blocks dw.prevBid = some pblk1 ∧
  BlockWrittenAt pblk pblk1 (Int64.ofNat (2 * (str % 2 ^ wk))) (Mem.encodeInt .u16 hv) ∧
  MemMutRange mA m1 dw.prevBid (2 * (str % 2 ^ wk)) (2 * (str % 2 ^ wk) + 2) ∧
  Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * (str % 2 ^ wk))) (.int .u16) = some (.int .u16 hv) ∧
  (∀ j, j ≠ str % 2 ^ wk → 2 * j + 2 ≤ pblk.size →
    Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
      Sem.readVal prog.tags mA dw.prevBid (Int64.ofNat (2 * j)) (.int .u16)) ∧
  m2.blocks dw.headBid = some hblk2 ∧
  BlockWrittenAt hblk hblk2 (Int64.ofNat (2 * H.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 str)) ∧
  MemMutRange m1 m2 dw.headBid (2 * H.toNat) (2 * H.toNat + 2) ∧
  Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 str)) ∧
  (∀ j, j ≠ H.toNat → 2 * j + 2 ≤ hblk.size →
    Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * j)) (.int .u16) =
      Sem.readVal prog.tags m1 dw.headBid (Int64.ofNat (2 * j)) (.int .u16))

/-- The inner-loop entry state (`str = strstart`, `n = lookahead - 2`). -/
abbrev sdLIn (dw : DeflateWitness) (dictB : BlockId) (dictOff' : Int64) (dlen' : BitVec IntKind.u32.bits)
    (sb : BlockId) (soff : Int64) (w : Int) (av : Nat) (nv : Val) (str n : Nat) (m : Mem) (os : OSState) : SymState :=
  sdLS1 dw dictB dictOff' dlen' sb soff w av nv (.int .u32 (BitVec.ofNat 32 str)) (.int .u32 (BitVec.ofNat 32 n)) m os

/-- Head context of one outer iteration (used by the inner-loop obligations). -/
def SDLHead (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop)
    (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat) (mA m4 m5 : Mem) (av : Nat) (nv : Val)
    (m : Mem) (la ss : Nat) : Prop :=
  SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv ∧
  P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) m ∧
  readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la ∧ 3 ≤ la ∧
  readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss

/-- (inner-init) `Q` holds at the inner-loop entry. -/
def SDLQInit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop)
    (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat),
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) ss (la - 2) m

/-- (inner-pre) `Q` at `str`, `n ≥ 1` gives the premises of one insert step. -/
def SDLQPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop)
    (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (str n : Nat) (mI : Mem),
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str n mI → 1 ≤ n →
    ∃ vals ih hsh hm wk hsz wblk pblk hblk, SDLInsPreW prog dw mI str vals ih hsh hm wk hsz wblk pblk hblk

/-- (inner-step) One insert step re-establishes `Q` at `str + 1`, `n - 1`. -/
def SDLQStep (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop)
    (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (str n : Nat) (mI : Mem) vals ih hsh hm wk hsz wblk pblk hblk H mA' hv m1' pblk1 m2' hblk2,
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str n mI → 1 ≤ n →
    SDLInsPreW prog dw mI str vals ih hsh hm wk hsz wblk pblk hblk →
    SDLInsPostW prog dw mI os str vals hm wk pblk hblk H mA' hv m1' pblk1 m2' hblk2 →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) (str + 1) (n - 1) m2'

/-- (after) The VC of `s->strstart = str; s->lookahead = MIN_MATCH-1; fill_window(s);` at the inner-loop exit. -/
def SDLAfter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (P : SymState → Mem → Prop) (M1 : SymState → Nat) (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (strV nV : Val) (str : Nat) (mI : Mem),
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str 0 mI →
    ∀ (KB : ContPost), (∀ s', M1 (s'.exitBlock 9 0) < M1 (sdLS1 dw dictB dictOff' dlen' sb soff w av nv strV nV m os) ∧
        sdL1Inv P M1 (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) (M1 (s'.exitBlock 9 0))
          (s'.exitBlock 9 0) → KB.normal s') →
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) KB
      (sdLIn dw dictB dictOff' dlen' sb soff w av nv str 0 mI os)
      [.expr (.assign .eq (.arrow (.var "s") "strstart") (.var "str")),
       .expr (.assign .eq (.arrow (.var "s") "lookahead") (.binary .sub (.lit 3) (.lit 1))),
       .expr (.call (.var "fill_window") [.var "s"])]

set_option maxHeartbeats 40000000 in
theorem sdLRest_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (P : SymState → Mem → Prop) (M1 : SymState → Nat) (Q : SymState → Nat → Nat → Mem → Prop)
    (hqi : SDLQInit prog gEnv m0 os0 P Q) (hqp : SDLQPre prog gEnv m0 os0 P Q) (hqs : SDLQStep prog gEnv m0 os0 P Q)
    (haft : SDLAfter h userExt P M1 Q) :
    SDLRest h userExt P M1 (sdL2 Q) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss strV nV
    hp hP hla h3 hssr KB hKB
  have hH : SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
      mA m4 m5 av nv m la ss := ⟨hp, hP, hla, h3, hssr⟩
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hla32, _⟩ := dapiL_readField_u32 hok rfl (by deflate_schema_field_tac) rfl hla
  dsimp only [sdLS1]
  rw [vcStmtListGen_cons_mk]
  dsimp only [sdL2]
  rw [vcStmtGen_doWhileLoop_mk]
  simp only [↓reduceIte]
  refine ⟨⟨ss, la - 2, m, by rw [sdLSetV_Y], hqi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la ss hH,
    sdL2Meas_eq _ _ _ _ _ _ _ _ _ (by omega) _ _ _, by omega, by omega⟩, fun n s1 hinv => ?_⟩
  obtain ⟨str, nn, mI, rfl, hQ, hnn, h1, h32⟩ := hinv
  subst n
  dsimp only at hQ ⊢
  rw [sdLSetV_Y]
  obtain ⟨vals, ih, hsh, hm, wk, hsz, wblk, pblk, hblk, hpre⟩ :=
    hqp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la ss str nn mI hH hQ h1
  have hpre' := hpre
  obtain ⟨hs, hv_ih, hv_sh, hv_hm, hv_win, hv_pv, hv_hd, hv_wm, hwk, hsh16, hm32, hhm, hstr, hwb, hwsz, hwinit,
    hpb, hpp, hpsz, hpev, hhb, hhp, hhsz, hhev, hhd_rd, hne_sp, hne_sh, hne_ph⟩ := hpre'
  rw [dapiIBody_eq, vcStmtGen_block_cons_mk, ← dapiIBody_eq]
  refine dapiI_body_vc (str := str) (dictV := .ptr dictB dictOff') (dlenV := dlen') (strmV := .ptr sb soff)
    (wv := BitVec.ofInt IntKind.i32.bits w) (availV := .int .u32 (BitVec.ofNat IntKind.u32.bits av)) (nextV := nv)
    (nV := .int .u32 (BitVec.ofNat 32 nn))
    hs hv_ih hv_sh hv_hm hv_win hv_pv hv_hd hv_wm hwk hsh16 hm32 hhm hstr hwb hwsz hwinit hpb hpp hpsz hpev
    hhb hhp hhsz hhev hhd_rd hne_sp hne_sh hne_ph ?_
  intro H mA' hv m1' pblk1 m2' hblk2 hHle shbA hApv hAhd hhv hb1 hwa1 hmut1 hrds1 hrdo1 hb2 hwa2 hmut2 hrds2 hrdo2
  have hpost : SDLInsPostW prog dw mI os str vals hm wk pblk hblk H mA' hv m1' pblk1 m2' hblk2 :=
    ⟨hHle, shbA, hApv, hAhd, hhv, hb1, hwa1, hmut1, hrds1, hrdo1, hb2, hwa2, hmut2, hrds2, hrdo2⟩
  have hQ' := hqs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la ss str nn mI vals ih hsh hm wk hsz wblk pblk hblk
    H mA' hv m1' pblk1 m2' hblk2 hH hQ h1 hpre hpost
  dsimp only [symState_exitBlock_mk, dapiIRegs, sdRegsY, SymState.exitBlock, List.length, Nat.sub_self, List.drop,
    List.take, List.map]
  try simp only [freeStack_nil]
  refine dapiI_cond_vc (strv := str + 1) h1 h32 ?_
  simp only [List.take_nil, List.map_nil, freeStack_nil]
  erw [vcBranch_int]
  refine ⟨fun hne => ?_, fun hz => ?_⟩
  · refine ⟨by simp [sdL2Meas, dapiIRegs]; omega, str + 1, nn - 1, m2',
      by simp [sdLSetV, dapiIRegs], hQ', by simp [sdL2Meas, dapiIRegs]; omega, ?_, by omega⟩
    exact Classical.byContradiction fun hc => hne (by rw [show nn - 1 = 0 by omega]; rfl)
  · have e : nn - 1 = 0 := Classical.byContradiction fun hne' => hz (fw_ofNat32_ne_zero (by omega) hne')
    have hQ0 := hQ'
    rw [e] at hQ0
    have := haft _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la ss strV nV (str + 1) m2' hH hQ0 KB hKB
    simp only [e]
    exact this

/-! ## After the inner loop: `s->strstart = str; s->lookahead = MIN_MATCH-1; fill_window(s);` -/

/-- (after-view) At the inner-loop exit the state has a writable struct view. -/
def SDLAView (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop)
    (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (str : Nat) (mI : Mem),
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str 0 mI →
    StructAt prog.tags mI dw.stBid 0 internalStateSchema true FieldVals.empty

/-- (fill) After `s->strstart = str; s->lookahead = 2;`: `FillWindowPre` holds, and `fill_window`'s strong post
re-establishes `P` with a smaller outer measure. -/
def SDLAFill (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (P : SymState → Mem → Prop) (M1 : SymState → Nat)
    (Q : SymState → Nat → Nat → Mem → Prop) : Prop :=
  ∀ mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv (m : Mem) (la ss : Nat)
    (strV nV : Val) (str : Nat) (mI mW : Mem) (written : List String),
    SDLHead prog gEnv m0 os0 P mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5
      av nv m la ss →
    Q (sdLIn dw dictB dictOff' dlen' sb soff w av nv ss (la - 2) m os) str 0 mI →
    SymHeap1B prog.tags mI os mW os dw.stBid 0 internalStateSchema
      ((FieldVals.empty.set "strstart" (.int .u32 (BitVec.ofNat 32 str))).set "lookahead"
        (.int .u32 (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 3).toInt -
          BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt))) written →
    FillWindowPre prog gEnv m0 os0 mW os [.ptr dw.stBid 0] ∧
    ∀ mP, FrozenFillWindowPost prog gEnv m0 os0 mW os [.ptr dw.stBid 0] .void mP os →
      P (sdLS0 dw dictB dictOff' dlen' sb soff w av nv m5 os) mP ∧
      M1 (sdLIn dw dictB dictOff' dlen' sb soff w av nv str 0 mP os) <
        M1 (sdLS1 dw dictB dictOff' dlen' sb soff w av nv strV nV m os)

set_option hygiene false in
local macro "sdl_eq_step " shb:ident " , " fld:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide) | (intro _p _hp; cases _hp))
  focus (first | exact dapi_pure_uInt _ | rfl | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl))
  focus (simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)
  clear $shb; intro m_cur $shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 40000000 in
theorem sdLAfter_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (P : SymState → Mem → Prop) (M1 : SymState → Nat) (Q : SymState → Nat → Nat → Mem → Prop)
    (hview : SDLAView prog gEnv m0 os0 P Q) (hfill : SDLAFill prog gEnv m0 os0 P M1 Q) :
    SDLAfter h userExt P M1 Q := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss strV nV
    str mI hH hQ KB hKB
  have hst := hview _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la ss str mI hH hQ
  have shb := SymHeap1B.init (os := os) hst
  dsimp only [sdLIn, sdLS1, sdRegsY]
  -- `s->strstart = str;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  rw [vcExprR_var_mk]
  simp only [List.lookup, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  try dsimp only
  sdl_eq_step shb , "strstart"
  -- `s->lookahead = MIN_MATCH - 1;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  simp only [IntKind.signed, ↓reduceIte, IntKind.inRange, valIntNum]
  refine ⟨by decide, ?_⟩
  sdl_eq_step shb , "lookahead"
  obtain ⟨hpre, hpost⟩ := hfill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m la ss strV nV str mI m_cur _ hH hQ shb
  -- `fill_window(s);`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_fill_window ?_
  dsimp only [CTy.unqual]; rw [sdSpecs_fw h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨(fillWindowSpecStrong h userExt).sym_eq.symm, (fillWindowSpecStrong h userExt).retTy_eq.symm,
    by rw [(fillWindowSpecStrong h userExt).paramTys_eq], (fillWindowSpecStrong h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  try simp only [List.lookup, vcVarCont_some]
  try rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m_cur (fillWindowSpecStrong h userExt).spec.paramTys
      (fillWindowSpecStrong h userExt).spec.variadic
      [(.ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr.decay)] =
      some [.ptr dw.stBid 0] := by
    rw [(fillWindowSpecStrong h userExt).paramTys_eq, (fillWindowSpecStrong h userExt).variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
  dsimp only [CTy.decay] at hco
  rw [hco]; dsimp only; rw [(fillWindowSpecStrong h userExt).pre_eq]
  refine ⟨hpre, ?_⟩
  intro rv mP osP hpo
  rw [(fillWindowSpecStrong h userExt).post_eq] at hpo
  have hrv : rv = .void := hpo.1.1.1
  have hosP : osP = os := hpo.1.1.2.1
  subst hrv osP
  obtain ⟨hPm, hlt⟩ := hpost mP hpo
  refine hKB _ ⟨hlt, .int .u32 (BitVec.ofNat 32 str), .int .u32 (BitVec.ofNat 32 0), mP,
    by simp [SymState.exitBlock, sdLS0, sdLSetV, sdRegsX], hPm, rfl⟩

/-- `deflateSetDictionary_safe` from the loop obligations: (outer) `SDLInit`, `SDLRead`, `SDLReadSS`, `SDLExit`;
(inner) `SDLQInit`, `SDLQPre`, `SDLQStep`; (after the inner loop) `SDLAView`, `SDLAFill`; (tail) `SDTailPost`. -/
theorem deflateSetDictionary_safe_of_loopHyps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (P : SymState → Mem → Prop) (M1 : SymState → Nat) (Q : SymState → Nat → Nat → Mem → Prop) (X : SDExitX)
    (hinit : SDLInit prog gEnv m0 os0 P) (hrd : SDLRead prog gEnv m0 os0 P) (hss : SDLReadSS prog gEnv m0 os0 P)
    (hexit : SDLExit prog gEnv m0 os0 P X)
    (hqi : SDLQInit prog gEnv m0 os0 P Q) (hqp : SDLQPre prog gEnv m0 os0 P Q) (hqs : SDLQStep prog gEnv m0 os0 P Q)
    (hview : SDLAView prog gEnv m0 os0 P Q) (hfill : SDLAFill prog gEnv m0 os0 P M1 Q)
    (hpost : SDTailPost prog gEnv m0 os0 X) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_loop h
    ⟨sdL1 P M1, sdL2 Q, X, sdLoopSeg_of_body h userExt P M1 (sdL2 Q) X hinit hrd hexit
      (sdLBody_of h userExt P M1 (sdL2 Q) hss (sdLRest_of h userExt P M1 Q hqi hqp hqs (sdLAfter_of h userExt P M1 Q hview hfill))), hpost⟩

end Zlib.Proof.DeflateApi
