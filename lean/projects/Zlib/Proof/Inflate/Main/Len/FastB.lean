import Zlib.Proof.Inflate.Main.Len.FastA
import Zlib.Proof.Inflate.Main.Leave1

/-!
# `Zlib.Proof.InflateMainLenFastB` — `LnLenFastVC` from `RESTORE`, the call, and two narrowed
obligations

* `LnFastPreOK` (open, spec-level, no VC): `InflateFastPre` at the restored state;
* `LnFastPostVC` (open): `LOAD(); if (state->mode == TYPE) state->back = -1; break;` from the
  callee's frozen post (this is where `LnG8` / `LnG31` and the measure clause
  `mode' ∈ {LEN, TYPE} → 8 * avail_in' + bits' < 8 * avail_in + bits` enter).
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

/-- The restored state of the fast path. -/
def LnFastRestored (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s s1 : SymState) : Prop :=
  IfHead ctx rv sf sv s ∧ sf.mode.toNat = 16200 ∧ 6 ≤ rv.have_ ∧ 258 ≤ rv.left ∧ rv.bits < 8 ∧
    IfCore ctx rv (restoreFields rv sf) sv s1 ∧ s1.regs = mkIfRegs ctx rv ∧ s1.stack = ctx.stkEnv ∧
    s1.os = s.os ∧ IfRestored ctx rv s1.mem ∧
    InflateStateInv ctx.prog.tags ctx.gEnv s1.mem (.ptr ctx.sb ctx.soff) ctx.iw ∧
    IfRestoreFrame ctx s.mem s1.mem

/-- **Open** (spec-level): the callee's precondition at the restored state. -/
def LnFastPreOK (ctx : IfCtx) : Prop :=
  ∀ rv sf sv s s1, LnFastRestored ctx rv sf sv s s1 →
    InflateFastPre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s1.mem s1.os (lnFastArgs ctx rv)

/-- **Open**: `LOAD(); if (state->mode == TYPE) state->back = -1; break;` after the call. -/
def LnFastPostVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ rv sf sv s s1 (rv' : Val) (m' : Mem) (os' : OSState) (n : Nat) (k : ContPost),
    LnFastRestored ctx rv sf sv s s1 → (strict = true → ifMeas ctx s ≤ n) →
    FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s1.mem s1.os (lnFastArgs ctx rv) rv' m' os' →
    (∀ rv' sf' sv' s', IfHead ctx rv' sf' sv' s' → (strict = true → ifMeas ctx s' < n) → k.onBreak s') →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      ⟨mkIfRegs ctx rv, ctx.stkEnv, m', os'⟩ [lnLoadAnn, lnTypeBack, .breakStmt]

theorem ln_fast_vc {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hpre : LnFastPreOK ctx) (hpost : LnFastPostVC ctx strict (ctx.contracts strict)) :
    LnLenFastVC ctx strict (ctx.contracts strict) lnFastAnn := by
  intro rv sf sv s n k hh hm hn h6 h258 hb8 hbrk hg
  have hc := hh.core
  have hpos : 0 < rv.left := by omega
  obtain ⟨_, _, po, _, _, hput, _⟩ := hc.out_buf.put_bounds hpos
  have hnext : rv.next = .null ∨ ∃ b o, rv.next = .ptr b o := by
    rcases hc.in_buf.2.1 with h0 | ⟨b, o, _, hp, _⟩
    · omega
    · exact Or.inr ⟨b, o, hp⟩
  have hexit : ∀ (s' : SymState) rv' sf' sv', IfCore ctx rv' sf' sv' s' →
      s'.exitBlock (mkIfRegs ctx rv).length ctx.stkEnv.length = s' := fun s' _ _ _ hc' =>
    Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length])
      (by rw [hc'.stack_eq])
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold lnFastAnn
  rw [vcStmtGen_block_cons_mk]
  refine if_seq1 (fun s1 => LnFastRestored ctx rv sf sv ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ s1)
    (fun _ => rfl) (fun _ => rfl)
    (vc_restore_inv hc (Or.inr ⟨_, _, hput⟩) hnext hh.inv
      (fun s1 hc1 hr1 hs1 hos1 hres hinv1 hfr1 => ⟨hh, hm, h6, h258, hb8, hc1, hr1, hs1, hos1, hres, hinv1, hfr1⟩))
    ?_
  intro s1 hR
  obtain ⟨_, _, _, _, _, hc1, hr1, hs1, _, _, _, _⟩ := id hR
  rcases s1 with ⟨r1, st1, m1, os1⟩
  simp only at hr1 hs1
  subst hr1 hs1
  refine if_seq1 (fun s2 => ∃ rv', FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m1 os1
      (lnFastArgs ctx rv) rv' s2.mem s2.os ∧ s2.regs = mkIfRegs ctx rv ∧ s2.stack = ctx.stkEnv)
    (fun _ => rfl) (fun _ => rfl)
    (ln_vc_fast_call (ctx.hasContract_fast strict hbud) hc1 (hpre _ _ _ _ _ hR)
      (fun rv' m' os' hpo => ⟨rv', hpo, rfl, rfl⟩)) ?_
  rintro ⟨r2, st2, m2, os2⟩ ⟨rv', hpo, hr2, hs2⟩
  simp only at hr2 hs2 hpo
  subst hr2 hs2
  exact hpost rv sf sv _ _ rv' m2 os2 n _ hR hn hpo
    (fun rv'' sf' sv' s' hh' hme => by
      show k.onBreak (s'.exitBlock _ _)
      rw [hexit s' _ _ _ hh'.core]
      exact hbrk _ _ _ _ hh' hme)
    (fun s' hp => by
      obtain ⟨_, _, _, hc', _⟩ := id hp
      show k.onGoto "inf_leave" (s'.exitBlock _ _)
      rw [hexit s' _ _ _ hc']
      exact hg _ hp)

end Zlib.Proof.InflateMain.Len
