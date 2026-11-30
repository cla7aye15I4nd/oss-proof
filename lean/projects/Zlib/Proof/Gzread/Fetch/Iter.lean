import Zlib.Proof.Gzread.Fetch.Loop
import Zlib.Proof.Gzread.Fetch.VC2

/-! # `gz_fetch`: one loop iteration (`switch (state->how)`) (`Zlib.Proof.GzreadFetchIter`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzrFetchSwitchBody (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  match gzrFetchLoopBody inv meas with
  | .block [.switchStmt _ b] => b
  | _ => .nop

theorem gzr_fetchLoopBody_eq (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    gzrFetchLoopBody inv meas = .block [.switchStmt ((CExpr.var "state").arrow "how") (gzrFetchSwitchBody inv meas)] :=
  rfl

/-- One iteration: read `state->how` and dispatch to the arm for its value. -/
theorem gzr_fetch_iterBody {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {K : ContPost} {gz : BlockId} {room : Val} {m1 : Mem} {os1 : OSState} {vals : FieldVals} {hw : Int}
    (hsat : StructAt prog.tags m1 gz 0 gzStateSchema true vals)
    (hvh : vals "how" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits hw)))
    (H : ∀ iv, (BitVec.ofInt IntKind.i32.bits hw).toInt = iv →
      match AnnStmt.findSwitchAnnTarget iv (gzrFetchSwitchBody inv meas) with
      | none => (gzLoadKBlk K 3).normal { regs := gzrFetchRegs gz room, stack := [], mem := m1, os := os1 }
      | some tgt => vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
          { gzLoadKBlk K 3 with onBreak := (gzLoadKBlk K 3).normal }
          { regs := gzrFetchRegs gz room, stack := [], mem := m1, os := os1 } tgt) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrFetchRegs gz room, stack := [], mem := m1, os := os1 } (gzrFetchLoopBody inv meas) := by
  rw [gzr_fetchLoopBody_eq, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
  refine vcStmtGen_switch_dispatch ?_
  refine vcExprR_arrow_gzState (mv := []) (mh := []) h rfl (by decide) hsat
    (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) (by decide) (fun _ hp => by cases hp) hvh ?_
  exact ⟨_, _, rfl, H _ rfl⟩

end Zlib.Proof.Gzread
