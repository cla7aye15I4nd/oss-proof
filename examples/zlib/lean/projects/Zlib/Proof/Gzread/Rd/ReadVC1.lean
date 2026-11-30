import Zlib.Proof.Gzread.Rd.Read

/-! # `gz_read`: annotation config, the three declarations (`got`, the stack slot `n`, `err`), and the spec
from the post-declaration VC (`Zlib.Proof.GzreadRdReadVC1`)

The remaining obligation is `GzrdReadRestVC` (everything after the declarations), stated at the explicit
symbolic state `gzrdReadState` (registers `err`, `got`, `len`, `buf`, `state`; stack slot `n` in a fresh block
`bid`). It is the named hypothesis of `gzrdReadSpecCoh`. -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzrdReadCfg (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnConfig :=
  { stkVars := ["n"], loops := fun i => if i = 0 then some ⟨inv, meas⟩ else none }

def gzrdReadBodyList (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  match annotateCStmt (gzrdReadCfg inv meas) gzreadTU_fn_gz_read.body with
  | .block l => l
  | _ => []

abbrev gzrdBufTy : CTy := .typedef "voidp" CTy.void.ptr
abbrev gzrdLenTy : CTy := .typedef "z_size_t" (.int .u64)

/-- Registers after the declarations. -/
abbrev gzrdReadRegs (gz : BlockId) (bufPtr : Val) (len : BitVec 64) (got err : Val) : RegEnv :=
  [("err", err, .int .i32), ("got", got, gzrdLenTy), ("len", .int .u64 len, gzrdLenTy), ("buf", bufPtr, gzrdBufTy),
    ("state", .ptr gz 0, gzrdStTy)]

/-- Continuation of the function body block (5 registers, no stack slot at entry). -/
def gzrdKBlk5 (k : ContPost) : ContPost :=
  { normal := fun s' => k.normal (s'.exitBlock 3 0)
    onBreak := fun s' => k.onBreak (s'.exitBlock 3 0)
    onContinue := fun s' => k.onContinue (s'.exitBlock 3 0)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 3 0) }

/-- The VC of `gz_read` after its declarations, for every placement of the stack slot `n`. -/
def GzrdReadRestVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) (bufPtr : Val) (len : BitVec 64) : Prop :=
  ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
    (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32))),
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy (gzrdKBlk5 k)
      { regs := gzrdReadRegs gz bufPtr len .undef .undef,
        stack := [("n", bid, .int .u32)],
        mem := allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
          .rw .stack base (fun _ => .undef) hsz hal hba,
        os := os }
      ((gzrdReadBodyList inv meas).drop 3)

theorem gzrd_read_decls {prog : Prog} {gEnv : Env}
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {bufPtr : Val} {len : BitVec 64}
    (H : GzrdReadRestVC prog strict contracts gEnv inv meas k m os gz bufPtr len) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy k
      (fnEntryState gzreadTU_fn_gz_read m os [.ptr gz 0, bufPtr, .int .u64 len])
      (annotateCStmt (gzrdReadCfg inv meas) gzreadTU_fn_gz_read.body) := by
  unfold GzrdReadRestVC gzrdReadBodyList at H
  dsimp only [gzreadTU_fn_gz_read, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrdReadCfg,
    fnEntryState] at H ⊢
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte, String.reduceBEq, beq_self_eq_true] at H ⊢
  -- `z_size_t got;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  -- `unsigned n;` (stack slot)
  rw [vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk, vcDeclList_stk_none_mk]
  have hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit := of_eq_true (decl_sz_int _ _)
  have hal : 0 < max 1 (alignofTy prog.tags (.int .u32)) := of_eq_true (decl_al_int _ _)
  refine ⟨hsz, hal, rfl, fun bid hle base hba => ?_⟩
  dsimp only
  simp only [vcDeclList_nil_mk]
  -- `int err;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  exact H bid hle base hba hsz hal

/-- The post-declaration VC of `gz_read` in both modes. -/
structure GzrdReadBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (invS invT : SymState → Nat → SymState → Prop) (measS measT : SymState → Nat) : Prop where
  safe : ∀ m os (gw : GzWitness) bufPtr len, GzReadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] →
    GzrdReadRestVC prog false specs.toContracts gEnv invS measS
      (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
      m os gw.gzBid bufPtr len
  term : ∀ m os (gw : GzWitness) bufPtr len, GzReadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] →
    os.readBudget.isSome = true →
    GzrdReadRestVC prog true specs.toTermSpecs.toContracts gEnv invT measT
      (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
      m os gw.gzBid bufPtr len

theorem gzrd_read_vcFnSafeSplit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    {invS invT : SymState → Nat → SymState → Prop} {measS measT : SymState → Nat}
    (V : GzrdReadBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs invS invT measS measT) :
    vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_read
      (annotateCStmt (gzrdReadCfg invS measS) gzreadTU_fn_gz_read.body)
      (annotateCStmt (gzrdReadCfg invT measT) gzreadTU_fn_gz_read.body)
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, bufPtr, len, rfl, _⟩ := hpre
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig specs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_read.name ++ prog.globalEnv) gzreadTU_fn_gz_read.retTy _
      (fnEntryState gzreadTU_fn_gz_read m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_read.name = [] from h.prog_fnStatics_gz_read, List.nil_append,
      h.base.globalEnv_eq]
    exact gzrd_read_decls (V.safe m os gw bufPtr len hpre0)
  · show vcStmtGen true prog zlibPointerConfig specs.toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_read.name ++ prog.globalEnv) gzreadTU_fn_gz_read.retTy _
      (fnEntryState gzreadTU_fn_gz_read m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_read.name = [] from h.prog_fnStatics_gz_read, List.nil_append,
      h.base.globalEnv_eq]
    exact gzrd_read_decls (V.term m os gw bufPtr len hpre0 hbud)

/-- `gz_read` against `FrozenGzReadPostCoh`, from its post-declaration VC (named hypothesis `V`). -/
noncomputable def gzrdReadSpecCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (invS invT : SymState → Nat → SymState → Prop) (measS measT : SymState → Nat)
    (V : GzrdReadBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs invS invT measS measT) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecSHOfVC h userExt specs _ _ (gzrd_read_vcFnSafeSplit h specs V)

end Zlib.Proof.GzreadRd
