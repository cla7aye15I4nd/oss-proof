import Zlib.Proof.Gzread.ErrObl

/-! # `gz_avail` body, segment 1: declarations (`Zlib.Proof.GzreadAvailVC1`)

`unsigned got;` (on the stack: its address is passed to `gz_load`) and
`z_streamp strm = &(state->strm);`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- State of the byte-copy loop `do { *p++ = *q++; } while (--n);` relative to its entry state `s0`:
`j` bytes copied, both pointers inside the same block, the destination `[0, j)` concrete and the
source `[Q, Q + A)` concrete. -/
def gzAvailCopyCore (s0 s : SymState) : Prop :=
  ∃ (b : BlockId) (A Q j : Nat) (nty qty pty : CTy) (rest : RegEnv),
    s0.regs = ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits A), nty) :: ("q", .ptr b (Int64.ofNat Q), qty) ::
      ("p", .ptr b (Int64.ofNat 0), pty) :: rest ∧
    s.regs = ("n", .int .u32 (BitVec.ofNat IntKind.u32.bits (A - j)), nty) :: ("q", .ptr b (Int64.ofNat (Q + j)), qty) ::
      ("p", .ptr b (Int64.ofNat j), pty) :: rest ∧
    s.stack = s0.stack ∧ s.os = s0.os ∧ j < A ∧ A < 2 ^ 32 ∧ Q + A < 2 ^ 63 ∧
    CursorBuf s.mem b 0 j A ∧ MemMutRange s0.mem s.mem b 0 j ∧ ROByteBuf s.mem b Q (Q + A)

/-- Loop measure: the remaining count `n`. -/
def gzAvailCopyMeas (s : SymState) : Nat :=
  match s.regs with
  | (_, .int _ bv, _) :: _ => bv.toNat
  | _ => 0

/-- Loop invariant (the measure index is only tracked in termination mode). -/
def gzAvailCopyInv (strict : Bool) : SymState → Nat → SymState → Prop := fun s0 n s =>
  gzAvailCopyCore s0 s ∧ (strict = true → n = gzAvailCopyMeas s)

/-- Annotation config for `gz_avail`: `got` lives on the stack; loop 0 is the byte copy. -/
def gzAvailCfg (strict : Bool) : AnnConfig :=
  { stkVars := ["got"], loops := fun i => if i = 0 then some ⟨gzAvailCopyInv strict, gzAvailCopyMeas⟩ else none }

/-- The statements of the annotated `gz_avail` body block. -/
def gzAvailBodyList (strict : Bool) : List AnnStmt :=
  match annotateCStmt (gzAvailCfg strict) gzreadTU_fn_gz_avail.body with
  | .block l => l
  | _ => []

abbrev gzAvailStateTy : CTy := .typedef "gz_statep" (.ptr gzStateAnonTy)
abbrev gzAvailStrmTy : CTy := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr

/-- Remaining VC of `gz_avail` after the declarations: the `err` / `eof` tests and the refill block. -/
def GzAvailRestVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
    (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32))),
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
          ("state", .ptr gz 0, gzAvailStateTy)],
        stack := [("got", bid, .int .u32)],
        mem := allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
          .rw .stack base (fun _ => .undef) hsz hal hba,
        os := os }
      ((gzAvailBodyList strict).drop 2)

theorem gzAvail_decls {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (H : GzAvailRestVC prog strict contracts gEnv k m os gz) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      (fnEntryState gzreadTU_fn_gz_avail m os [.ptr gz 0]) (annotateCStmt (gzAvailCfg strict) gzreadTU_fn_gz_avail.body) := by
  dsimp only [gzreadTU_fn_gz_avail, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzAvailCfg, fnEntryState]
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte, String.reduceBEq, beq_self_eq_true]
  rw [vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk, vcDeclList_stk_none_mk]
  have hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit := of_eq_true (decl_sz_int _ _)
  have hal : 0 < max 1 (alignofTy prog.tags (.int .u32)) := of_eq_true (decl_al_int _ _)
  refine ⟨hsz, hal, rfl, fun bid hle base hba => ?_⟩
  dsimp only
  simp only [vcDeclList_nil_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_addrOf_mk, vcExprL_paren_mk,
    vcExprL_arrow_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only
  rw [vcCast_ptr]
  have hpc : vcPureCast? (CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr).stripConst
      (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
      some (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
  rw [hpc]
  dsimp only
  have hszp : max 1 (sizeofTy prog.tags gzAvailStrmTy) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; exact of_eq_true (decl_sz_ptr _ _)
  have halp : 0 < max 1 (alignofTy prog.tags gzAvailStrmTy) := by
    rw [← alignofTy_unqual]; exact of_eq_true (decl_al_ptr _ _)
  refine ⟨hszp, halp, rfl, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]
  intro off' hoff'
  subst hoff'
  simp only [vcDeclList_nil_mk]
  exact H bid hle base hba hsz hal

end Zlib.Proof
