import Zlib.Proof.Inflate.Main.Tbl.Rep3

/-!
# `Zlib.Proof.InflateMainTblRep4` — `TlCdlRepVC` from `TlRepArmsVC`
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

theorem tl_cdl_rep_vc {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {chain : AnnStmt}
    (harms : TlRepArmsVC ctx strict contracts chain) :
    TlCdlRepVC ctx strict contracts (tlCdlElse ctx strict chain) := by
  intro rv sf sv s rv1 sv1 s1 cv k hh hmode hlt hc1 hhere hag hhv hblk hos hbits hb15 h16 hnorm hbrk hg
  have hexit : ∀ (s' : SymState) rv' sf' sv', IfCore ctx rv' sf' sv' s' →
      s'.exitBlock (mkIfRegs ctx rv1).length ctx.stkEnv.length = s' := fun s' _ _ _ hc' =>
    Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length])
      (by rw [hc'.stack_eq])
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 : r1 = mkIfRegs ctx rv1 := hc1.regs_eq
  have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
  subst hr1 hs1
  unfold tlCdlElse
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine harms rv sf sv s rv1 sv1 _ cv _ hh hmode hlt hc1 hhere hag hhv hblk hos hbits hb15 h16
    (fun rv2 sv2 s2 c L hh2 hcp hln hL hc3 hc138 hme2 => ?_)
    (fun rv' sf' sv' s' hh' hbad => ?_) (fun s' hp => ?_)
  · obtain ⟨_, b2, _, b4, b5, _, _, _⟩ := tl_cdl_facts hh2 hmode
    have hc2 := hh2.core
    rcases s2 with ⟨r2, st2, m2, os2⟩
    have hr2 : r2 = mkIfRegs ctx rv2 := hc2.regs_eq
    have hs2 : st2 = ctx.stkEnv := hc2.stack_eq
    subst hr2 hs2
    dsimp only
    rw [vcStmtListGen_cons_mk]
    refine tl_vc_rep_tail hc2 hcp (by omega) (by omega)
      (fun s' bid hc' _ _ hbin hrd hblkm hch hcs => ?_) (fun hle => ?_)
    · have hhb := (tl_bad_head hh2 (by rw [hmode]; decide) hc' hch hbin hrd hblkm hcs).1
      show k.onBreak (s'.exitBlock _ _)
      rw [hexit s' _ _ _ hc']
      exact hbrk _ _ _ _ hhb rfl
    · dsimp only
      rw [vcStmtListGen_singleton_mk]
      refine tl_vc_fill hh2 hmode hcp (by omega) hln hL hle (fun rv' sf' sv' s' hh' hgt hme => ?_)
      show k.normal (s'.exitBlock _ _)
      rw [hexit s' _ _ _ hh'.1.core]
      exact hnorm _ _ _ _ hh' hgt (Nat.le_trans hme hme2)
  · show k.onBreak (s'.exitBlock _ _)
    rw [hexit s' _ _ _ hh'.core]
    exact hbrk _ _ _ _ hh' hbad
  · refine ⟨rfl, ?_⟩
    obtain ⟨_, _, _, hc', _⟩ := id hp
    show k.onGoto "inf_leave" (s'.exitBlock _ _)
    rw [hexit s' _ _ _ hc']
    exact hg _ hp

end Zlib.Proof.InflateMain.Tbl
