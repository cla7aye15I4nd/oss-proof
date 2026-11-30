import Zlib.Proof.Gzread.Look.VC.VC3

/-! # `gz_look`, allocation block: split into the allocation segment and the setup segment
(`Zlib.Proof.GzreadLookVC4`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Continuation inside a block entered with 2 registers and no stack slots. -/
def gzLookBlkK (k : ContPost) : ContPost :=
  { normal := fun s' => k.normal (s'.exitBlock 2 0)
    onBreak := fun s' => k.onBreak (s'.exitBlock 2 0)
    onContinue := fun s' => k.onContinue (s'.exitBlock 2 0)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 2 0) }

/-- `state->in = malloc(want); state->out = malloc(want << 1); if (in == NULL || out == NULL) {...}`. -/
def gzLookAllocList : List AnnStmt :=
  match gzLookInitBlock with
  | .block l => l.take 3
  | _ => []

/-- `state->size = state->want;`, the five `strm` stores and the `inflateInit2` test. -/
def gzLookSetupList : List AnnStmt :=
  match gzLookInitBlock with
  | .block l => l.drop 3
  | _ => []

theorem gzLook_initBlock {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {K : ContPost}
    {s0 : SymState} (hregs : s0.regs.length = 2) (hstk : s0.stack.length = 0) (J1 : SymState → Prop)
    (HA : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLookBlkK K with normal := J1 } s0
      gzLookAllocList)
    (HS : ∀ s', J1 s' → vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK K) s'
      gzLookSetupList) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s0 gzLookInitBlock := by
  rcases s0 with ⟨r, stk, m, os⟩
  dsimp only at hregs hstk
  dsimp only [gzLookAllocList, gzLookSetupList, gzLookInitBlock, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look] at HA HS ⊢
  simp only [List.drop, List.take] at HA HS ⊢
  rw [vcStmtGen_block_cons_mk, hregs, hstk]
  exact vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) HA HS

end Zlib.Proof
