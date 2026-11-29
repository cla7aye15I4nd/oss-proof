import Zlib.Proof.DeflateApiParams5

/-!
# `deflateParams`: reading `configuration_table[level].<fld>` with a register index
(`Zlib.Proof.DeflateApiParams6`)

`dap_cfg_var`: the `func` field (flush condition S6), `dap_cfg_var_u16`: the `ush` fields (S7c).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Pointer arithmetic `configuration_table + lvl`. -/
theorem dap_cfg_add {prog : Prog} {cfg : PointerConfig} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {mm : Mem} {b_ct : BlockId} {blk_ct : Block} {lvl : Int}
    (h : InitLibzAllProps prog gEnv m0 os0) (hb_ct : mm.blocks b_ct = some blk_ct) (hsz_ct : blk_ct.size = 160)
    (hlvl_lo : 0 ≤ lvl) (hlvl_hi : lvl ≤ 9) :
    Sem.evalPtrAdd cfg prog.tags mm (.ptr b_ct 0) configConstTy lvl =
      some (.ptr b_ct (Int64.ofInt (16 * lvl))) := by
  have hok_cfg := configLayoutOK_of_init h
  have hsz16 : sizeofTy prog.tags configConstTy = 16 := by
    rw [← sizeofTy_unqual]; exact hok_cfg.sizeEq
  by_cases hkz : (lvl == 0 && cfg.allowAddZeroAny) = true
  · have hl0 : lvl = 0 := by
      have h1 := (Bool.and_eq_true _ _).mp hkz |>.1
      simpa using h1
    subst hl0; unfold Sem.evalPtrAdd; rw [hkz]; rfl
  · have hkz_f : (lvl == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    have hmax16 : max (1 : Int) (16 : Nat) = 16 := by decide
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb_ct, hsz16,
      show (0 : Int64).toInt = 0 from rfl, Int.zero_add, hmax16,
      bind, Option.bind, guard, Pure.pure]
    have hg : (0 ≤ lvl * 16 && lvl * 16 ≤ (blk_ct.size : Int)) = true := by
      rw [hsz_ct]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [hg]; simp only [↓reduceIte, Option.some.injEq]
    rw [Int.mul_comm]

theorem dap_cfg_off {lvl : Int} {off : Nat} (hlvl_lo : 0 ≤ lvl) (hlvl_hi : lvl ≤ 9) :
    Int64.ofInt ((Int64.ofInt (16 * lvl)).toInt + (off : Int)) = Int64.ofNat (16 * lvl.toNat + off) := by
  have h1 : (Int64.ofInt (16 * lvl)).toInt = 16 * lvl := int64_ofInt_toInt (by omega) (by omega)
  rw [h1]
  have h2 : 16 * lvl + (off : Int) = ((16 * lvl.toNat + off : Nat) : Int) := by omega
  rw [h2]
  exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)

/-- `configuration_table[level].<fld>` for a register `level` holding `lvl ∈ [0, 9]`. -/
theorem dap_cfg_var {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {r : RegEnv} {mm : Mem} {os : OSState} {mv : List String}
    {b_ct : BlockId} {blk_ct : Block} {lvl : Int} {fld : String} {fd : FieldDesc} {rv : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlu : gEnv.lookup "configuration_table" = some (b_ct, configConstTy.array (some 10)))
    (hb_ct : mm.blocks b_ct = some blk_ct)
    (hsz_ct : blk_ct.size = 160)
    (hreg_ct : r.lookup "configuration_table" = none)
    (hlv_reg : r.lookup "level" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits lvl), .int .i32))
    (hnmv : "level" ∉ mv)
    (hlvl_lo : 0 ≤ lvl) (hlvl_hi : lvl ≤ 9)
    (hf : configSchema.field? fld = some fd)
    (hfty : fd.ty = configFuncFieldTy ∨ fd.ty = .typedef "ush" (.int .u16))
    (hrv : Sem.readVal prog.tags mm b_ct (Int64.ofNat (16 * lvl.toNat + fd.off)) fd.ty = some rv)
    (hk : K rv fd.ty.decay { regs := r, stack := [], mem := mm, os := os } mv []) :
    vcExprR prog cfg contracts gEnv { regs := r, stack := [], mem := mm, os := os } mv []
      (.member (.index (.var "configuration_table") (.var "level")) fld) K := by
  have hok_cfg := configLayoutOK_of_init h
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  have hfl_cfg : fieldLayout? prog.tags configConstTy fld = some (fd.off, fd.ty) := by
    rw [← fieldLayout?_unqual]
    have hu : configConstTy.unqual = configSchema.ty := rfl
    rw [hu, ← hname_fd]
    exact hok_cfg.fieldLayoutSome fd hmem_fd
  have hlvl_toInt : (BitVec.ofInt IntKind.i32.bits lvl).toInt = lvl := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hadd_ct := dap_cfg_add (cfg := cfg) h hb_ct hsz_ct hlvl_lo hlvl_hi
  have hoff_eq : Int64.ofInt ((Int64.ofInt (16 * lvl)).toInt + (fd.off : Int)) =
      Int64.ofNat (16 * lvl.toNat + fd.off) := dap_cfg_off hlvl_lo hlvl_hi
  unfold vcExprR vcExprL
  refine vcExprR_var_global_array hreg_ct rfl hlu ?_
  rw [vcExprR_var_mk, hlv_reg]
  simp only [vcVarCont]
  refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  simp only [CTy.unqual, Sem.valAsInt?, IntKind.signed, ↓reduceIte]
  rw [hlvl_toInt, hadd_ct]
  dsimp only
  rw [hfl_cfg]
  dsimp only
  rw [hoff_eq]
  unfold vcReadHeapPlace
  rcases hfty with e | e <;>
  · rw [e] at hrv hk ⊢
    simp only [configFuncFieldTy, CTy.unqual] at hrv hk ⊢
    refine ⟨rfl, ⟨blk_ct, hb_ct⟩, fun _ hp => by simp at hp, ?_⟩
    rw [hrv]; exact hk

end Zlib.Proof.DeflateApiParams
