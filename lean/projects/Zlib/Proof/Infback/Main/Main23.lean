import Zlib.Proof.Infback.Main.Main22

/-!
# `Zlib.Proof.InfbackMain23` — `IbCore` / `IbLoopInv` after statement 24 (all late fields unknown)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Registers after statement 24. -/
def ibRegsInit (ctx : IbCtx) (hv : Nat) : IbRegs :=
  { ret := .undef, len := .undef, from_ := .undef, copy := .undef, bits := 0, hold := 0,
    left := 2 ^ ctx.ibw.wbits, have_ := hv, put := .ptr ctx.ibw.winBid ctx.ibw.winOff }

/-- State fields after statement 24: `mode = TYPE`, `last = 0`, `whave = 0`, late fields unknown. -/
def ibFieldsInit : IbFields :=
  { mode := MODE_TYPE, last := 0, whave := 0, length := 2 ^ 32, offset := 2 ^ 32, extra := 2 ^ 32,
    lencode := .undef, distcode := .undef, lenbits := 2 ^ 32, distbits := 2 ^ 32, ncode := 2 ^ 32,
    nlen := 2 ^ 32, ndist := 2 ^ 32, shave := 2 ^ 32, snext := .undef }

theorem ib_stateAt_init {ctx : IbCtx} {m : Mem}
    (hmode : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 8 (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 MODE_TYPE)))
    (hlast : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 12 (.int .i32) =
      some (.int .i32 (BitVec.ofNat 32 0)))
    (hwhave : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 76 (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 0))) :
    IbStateAt ctx m ibFieldsInit := by
  have hk : ¬ ((2 : Nat) ^ 32 < 2 ^ 32) := Nat.lt_irrefl _
  have hu : ¬ (Val.undef ≠ Val.undef) := fun h => h rfl
  refine ⟨by decide, Or.inl rfl, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Or.inr rfl, Or.inr rfl, Or.inr rfl, hmode, hlast, hwhave,
    fun h => absurd h hk, fun h => absurd h hk, fun h => absurd h hk, fun h => absurd h hu,
    fun h => absurd h hu, fun h => absurd h hk, fun h => absurd h hk, fun h => absurd h hk,
    fun h => absurd h hk, fun h => absurd h hk, fun h => absurd h hk, fun h => absurd h hu⟩

theorem ib_win_init {ctx : IbCtx} {m : Mem}
    (hw : Writable m (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits)) :
    IbWin ctx m 0 (2 ^ ctx.ibw.wbits) (.ptr ctx.ibw.winBid ctx.ibw.winOff) := by
  rcases hw with ⟨_, _, wblk, hinj, hwb, _, hwin⟩; cases hinj
  obtain ⟨h0w, hbw⟩ := inBounds_iff.mp hwin
  have hsz := wblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hpos : 0 < 2 ^ ctx.ibw.wbits := Nat.two_pow_pos _
  refine ⟨Or.inl rfl, Nat.le_refl _, ?_, ?_⟩
  · congr 1
    apply int64_eq_of_toInt_eq
    rw [Nat.sub_self]
    simp only [Int.natCast_zero, Int.add_zero]
    rw [int64_ofInt_toInt (by omega) (by omega)]
  · simp only [↓reduceIte, Nat.sub_self]
    exact ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk, rfl, hwb, inBounds_iff.mpr ⟨h0w, by omega⟩,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem ib_core_init {ctx : IbCtx} {strict : Bool} {m : Mem} {os : OSState} {hv : Nat} {nin : Val}
    (hfr : IbFrame ctx m os) (hss : IbSbSt ctx m) (hbud : strict = true → os.readBudget.isSome = true)
    (hst : IbStateAt ctx m ibFieldsInit)
    (hstk : IbStkAt ctx m { next := nin, here := none, last := none })
    (hin : IbInBuf ctx m hv nin) (hhv : hv < 2 ^ 32) :
    IbCore ctx strict (ibRegsInit ctx hv) ibFieldsInit { next := nin, here := none, last := none }
      ⟨mkIbRegs ctx (ibRegsInit ctx hv), ctx.stkEnv, m, os⟩ :=
  ⟨rfl, rfl, hbud, hfr, hss.1, hss.2, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Nat.zero_le _,
    Nat.zero_lt_one, hhv, hst, hstk, hin, ib_win_init hss.2.2.2.2.2.2.1⟩

theorem ib_loopInv_init {ctx : IbCtx} {strict : Bool} {m : Mem} {os : OSState} {hv : Nat} {nin : Val}
    (hc : IbCore ctx strict (ibRegsInit ctx hv) ibFieldsInit { next := nin, here := none, last := none }
      ⟨mkIbRegs ctx (ibRegsInit ctx hv), ctx.stkEnv, m, os⟩) :
    IbLoopInv ctx strict (ibMeas ctx ⟨mkIbRegs ctx (ibRegsInit ctx hv), ctx.stkEnv, m, os⟩)
      ⟨mkIbRegs ctx (ibRegsInit ctx hv), ctx.stkEnv, m, os⟩ :=
  ⟨_, _, _, hc, fun _ => rfl, fun _ => show 0 < 8 by decide, fun h => absurd h (by decide)⟩

end Zlib.Proof.Infback
