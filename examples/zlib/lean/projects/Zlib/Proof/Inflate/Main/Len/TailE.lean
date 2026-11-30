import Zlib.Proof.Inflate.Main.Len.TailD

/-!
# `Zlib.Proof.InflateMainLenTailE` — `ln_len_post`: LEN items 135..142
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx
open Zlib.Proof.Infback (infStatePtrTy CodeVal)

set_option maxRecDepth 200000

def lnBM1 : BitVec 32 := BitVec.ofInt IntKind.i32.bits (-valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1))

theorem lnBM1_toInt : lnBM1.toInt = -1 := by decide

/-- `state->back = -1;` -/
theorem ln_vc_backm1 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv { sf with back := lnBM1 } sv s' →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 8316 (8316 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s lnBackM1 :=
  vc_st_set_e (sf' := { sf with back := lnBM1 }) (v := .int .i32 lnBM1)
    (vty := .int .i32) (cv := .int .i32 lnBM1)
    (sz := 4) (al := 4) hc
    ((inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "back" = some ⟨"back", 8316, .int .i32, 4, 4⟩)) rfl
    (fun K hK => by
      rcases s with ⟨_, _, _, _⟩
      rw [vcExprR_unary_mk, vcExprR_lit_mk]
      dsimp only [Sem.ofIntCast]
      erw [vcUnary_neg_i32]
      exact ⟨fun _ => by decide, hK⟩)
    (fun m K => by unfold vcCast vcPureCast?; rfl) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
    ⟨2, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s' hc' _ _ hos hmut => hk s' hc' hos hmut)

end Zlib.Proof.InflateMain.Len
