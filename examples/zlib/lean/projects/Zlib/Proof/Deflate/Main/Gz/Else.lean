import Zlib.Proof.Deflate.Main.Gz.IdxInv

/-!
# `deflate()` GZIP_STATE with a header — the tail `s->gzindex = 0; s->status = EXTRA_STATE;`
(`Zlib.Proof.DeflateMainGzElse`)

`DMGzEOut mm m11`: the state after the header bytes and the optional header CRC (a `DMStep` from the block
entry `mm` that leaves the header blocks alone). `dmg_else_tail`: the two writes, ending in `dmgJ 1`.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def dmgElse : List AnnStmt := match dmgNullElse with | .block l => l | _ => []

theorem dmg_else_eq : dmgNullElse = .block (dmgElse.headD (.block []) :: dmgElse.drop 1) := rfl

theorem dmg_else_split : dmgElse.headD (.block []) :: dmgElse.drop 1 =
    dmgElse.take 7 ++ ([dmgElse.getD 7 (.block [])] ++ ([dmgElse.getD 8 (.block [])] ++ dmgElse.drop 9)) := rfl

theorem dmg_else_tl : ∃ s1 r1 y1 s2 r2 y2, dmgElse.drop 9 =
    [.expr (.assign .eq (.arrow (.var "s") "gzindex") (.lit 0 .i32 s1 r1 y1)),
     .expr (.assign .eq (.arrow (.var "s") "status") (.lit 69 .i32 s2 r2 y2))] := ⟨_, _, _, _, _, _, rfl⟩

theorem dmg_gzidx_write {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness}
    {suf : LitSuffix} {rad : LitRadix} {sym? : Option String}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hK : ∀ m', MemMutRange mm m' dw.stBid 64 72 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" = some (.int .u64 0) →
      K.normal (dmS sb soff flush dw.stBid lf m' os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmS sb soff flush dw.stBid lf mm os)
      (.expr (.assign .eq (.arrow (.var "s") "gzindex") (.lit 0 .i32 suf rad sym?))) := by
  have hsa := dmg_structAt h hinv
  dsimp only [dmS, dmRegs3]
  rw [vcStmtGen_expr_mk]
  apply sh1_vcExprDiscard_assign_arrow hsa
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at (fd := ⟨"gzindex", 64, .typedef "ulg" (.int .u64), 8, 8⟩) (fld := "gzindex") hsa
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .u64 0)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  have hm' : MemMutRange mm m' dw.stBid 64 72 := by
    have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut'
  have hrd : readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" = some (.int .u64 0) :=
    structAt_readField?_eq hs' rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  first
    | exact hK m' hm' hrd
    | (vc_steps; exact hK m' hm' hrd)

end Zlib.Proof.DeflateMainGz
