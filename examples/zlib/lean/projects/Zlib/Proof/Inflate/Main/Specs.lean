import Zlib.Proof.Inflate.Main.Fixed
import Zlib.Proof.Deflate.WinReadHelpers

/-!
# `Zlib.Proof.InflateMainSpecs` — the Contract Environment of `inflate()` (gap G21)

`IfCtx.specs`: libc (`zlibLibcSafeSpecEnv`) + the callees `inflate_fixed`, `inflate_table`,
`inflate_fast`, `updatewindow` (from the `IfCtx` frozen specs), `crc32`, `adler32`
(`crc32ProtoCallSpec` — prototype-typed, `const Bytef *`, as at the call sites — / `adler32_vcTermSpec`). `IfCtx.contracts strict := contractsFor strict
ctx.specs` is the contract environment of all case theorems. Lookups: `IfCtx.specs_*`;
`IfHasContract.of_frozen` turns a lookup into an `IfHasContract` (budget-conditional pre in strict
mode); `if_fixed_arm_ctx` discharges G21 for `inflate_fixed`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (contractsFor contractsFor_lookup)

noncomputable def IfCtx.specs (ctx : IfCtx) : SafeSpecEnv ctx.prog zlibPointerConfig (zlibExt ctx.userExt) :=
  SafeSpecEnv.insert
    (SafeSpecEnv.insert
      (SafeSpecEnv.insert
        (SafeSpecEnv.insert
          (SafeSpecEnv.insert
            (SafeSpecEnv.insert (zlibLibcSafeSpecEnv ctx.h.base ctx.userExt)
              ctx.inflateFixed.spec.toSafeSpec)
            ctx.inflateTable.spec.toSafeSpec)
          ctx.inflateFast.spec.toSafeSpec)
        ctx.updatewindow.spec.toSafeSpec)
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toSafeSpec)
    (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).toSafeSpec

noncomputable def IfCtx.contracts (ctx : IfCtx) (strict : Bool) : ContractEnv :=
  contractsFor strict ctx.specs

section lookups
variable (ctx : IfCtx)

private theorem sym_fixed : ctx.inflateFixed.spec.toSafeSpec.sym = "inflate_fixed" := by
  change ctx.inflateFixed.spec.sym = _; rw [ctx.inflateFixed.sym_eq]; rfl
private theorem sym_table : ctx.inflateTable.spec.toSafeSpec.sym = "inflate_table" := by
  change ctx.inflateTable.spec.sym = _; rw [ctx.inflateTable.sym_eq]; rfl
private theorem sym_fast : ctx.inflateFast.spec.toSafeSpec.sym = "inflate_fast" := by
  change ctx.inflateFast.spec.sym = _; rw [ctx.inflateFast.sym_eq]; rfl
private theorem sym_upd : ctx.updatewindow.spec.toSafeSpec.sym = "updatewindow" := by
  change ctx.updatewindow.spec.sym = _; rw [ctx.updatewindow.sym_eq]; rfl
private theorem sym_crc :
    (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toSafeSpec.sym = "crc32" := rfl
private theorem sym_adl :
    (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).toSafeSpec.sym = "adler32" := rfl

theorem IfCtx.specs_adler32 :
    ctx.specs "adler32" = some (adler32_vcTermSpec (ext := zlibExt ctx.userExt) ctx.h.base).toSafeSpec := by
  unfold IfCtx.specs; rw [← sym_adl ctx, SafeSpecEnv.insert_self]

theorem IfCtx.specs_crc32 :
    ctx.specs "crc32" = some (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).toSafeSpec := by
  unfold IfCtx.specs
  rw [SafeSpecEnv.insert_ne _ _ (by rw [sym_adl]; decide), ← sym_crc ctx, SafeSpecEnv.insert_self]

theorem IfCtx.specs_updatewindow :
    ctx.specs "updatewindow" = some ctx.updatewindow.spec.toSafeSpec := by
  unfold IfCtx.specs
  rw [SafeSpecEnv.insert_ne _ _ (by rw [sym_adl]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_crc]; decide), ← sym_upd ctx, SafeSpecEnv.insert_self]

theorem IfCtx.specs_inflate_fast :
    ctx.specs "inflate_fast" = some ctx.inflateFast.spec.toSafeSpec := by
  unfold IfCtx.specs
  rw [SafeSpecEnv.insert_ne _ _ (by rw [sym_adl]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_crc]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_upd]; decide), ← sym_fast ctx, SafeSpecEnv.insert_self]

theorem IfCtx.specs_inflate_table :
    ctx.specs "inflate_table" = some ctx.inflateTable.spec.toSafeSpec := by
  unfold IfCtx.specs
  rw [SafeSpecEnv.insert_ne _ _ (by rw [sym_adl]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_crc]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_upd]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_fast]; decide), ← sym_table ctx, SafeSpecEnv.insert_self]

theorem IfCtx.specs_inflate_fixed :
    ctx.specs "inflate_fixed" = some ctx.inflateFixed.spec.toSafeSpec := by
  unfold IfCtx.specs
  rw [SafeSpecEnv.insert_ne _ _ (by rw [sym_adl]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_crc]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_upd]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_fast]; decide),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_table]; decide), ← sym_fixed ctx, SafeSpecEnv.insert_self]

/-- Libc symbols other than the six callees resolve to `zlibLibcSafeSpecEnv`. -/
theorem IfCtx.specs_libc {sym : String}
    (h1 : sym ≠ "adler32") (h2 : sym ≠ "crc32") (h3 : sym ≠ "updatewindow")
    (h4 : sym ≠ "inflate_fast") (h5 : sym ≠ "inflate_table") (h6 : sym ≠ "inflate_fixed") :
    ctx.specs sym = zlibLibcSafeSpecEnv ctx.h.base ctx.userExt sym := by
  unfold IfCtx.specs
  rw [SafeSpecEnv.insert_ne _ _ (by rw [sym_adl]; exact h1),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_crc]; exact h2),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_upd]; exact h3),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_fast]; exact h4),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_table]; exact h5),
    SafeSpecEnv.insert_ne _ _ (by rw [sym_fixed]; exact h6)]

end lookups

/-- A frozen callee found in a `SafeSpecEnv` gives an `IfHasContract` entry of `contractsFor`. -/
theorem IfHasContract.of_frozen {prog : Prog} {ext : ExtHandler} {strict : Bool}
    {specs : SafeSpecEnv prog zlibPointerConfig ext} {os : OSState} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (fs : FrozenCallSpec prog zlibPointerConfig ext fn Pre Post)
    (hsp : specs fn.name = some fs.spec.toSafeSpec)
    (hbud : strict = true → os.readBudget.isSome = true) :
    IfHasContract (contractsFor strict specs) os fn Pre Post := by
  obtain ⟨c, hlu, hsym, hret, hpt, hvar, hpre, hpost⟩ := contractsFor_lookup (strict := strict) hsp
  refine ⟨c, hlu, hsym.trans fs.sym_eq, hret.trans fs.retTy_eq, hpt.trans fs.paramTys_eq,
    hvar.trans fs.variadic_eq, fun m args h => hpre m os args hbud ?_, hpost.trans fs.post_eq⟩
  change fs.spec.pre m os args
  rw [fs.pre_eq]; exact h

/-- G21 for `inflate_fixed`. -/
theorem IfCtx.hasContract_fixed (ctx : IfCtx) (strict : Bool)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfHasContract (ctx.contracts strict) ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_fixed
      (InflateFixedPre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateFixedPost ctx.prog ctx.gEnv ctx.m0 ctx.os0) :=
  IfHasContract.of_frozen ctx.inflateFixed (ctx.specs_inflate_fixed) hbud

theorem IfCtx.hasContract_table (ctx : IfCtx) (strict : Bool)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfHasContract (ctx.contracts strict) ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0) :=
  IfHasContract.of_frozen ctx.inflateTable (ctx.specs_inflate_table) hbud

theorem IfCtx.hasContract_fast (ctx : IfCtx) (strict : Bool)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfHasContract (ctx.contracts strict) ctx.osIn Zlib.Inffast.inffastTU_fn_inflate_fast
      (InflateFastPre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0) :=
  IfHasContract.of_frozen ctx.inflateFast (ctx.specs_inflate_fast) hbud

theorem IfCtx.hasContract_updatewindow (ctx : IfCtx) (strict : Bool)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfHasContract (ctx.contracts strict) ctx.osIn inflateTU_fn_updatewindow
      (UpdatewindowPre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0) :=
  IfHasContract.of_frozen ctx.updatewindow (ctx.specs_updatewindow) hbud

/-- The fixed arm against the concrete contract environment (G21 discharged). -/
theorem if_fixed_arm_ctx (ctx : IfCtx) (strict : Bool)
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfTypeFixedArm ctx strict (ctx.contracts strict) :=
  if_fixed_arm (ctx.hasContract_fixed strict hbud)


/-- The G32 `updatewindow` footprint (`inflate_state` ranges `[72,84)`, `[88,96)` plus the window
block) coarsened to "the owned blocks of the witness" (the pre-merge shape). -/
theorem ifuw_coarse {m m' : Mem} {os os' : OSState} {iw : InflateWitness} {mb alloced : BlockId → Prop}
    (heff : LocalEffect m m' os os' [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] mb alloced (fun _ => False))
    (hmb : ∀ b, mb b → iw.win? = some b) :
    ∃ mb' : BlockId → Prop, LocalEffect m m' os os' [] mb' alloced (fun _ => False) ∧
      ∀ b, mb' b → b ∈ iw.ownedList := by
  have hst : ∀ b, TouchesBlock [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] b → b = iw.stBid := by
    rintro b ⟨r, hr, hrb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact hrb.symm
  have hown : ∀ b, (TouchesBlock [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] b ∨ mb b) → b ∈ iw.ownedList := by
    rintro b (ht | hm)
    · rw [hst b ht]; simp [InflateWitness.ownedList]
    · simp [InflateWitness.ownedList, hmb b hm]
  refine ⟨fun b => TouchesBlock [(iw.stBid, 72, 84), (iw.stBid, 88, 96)] b ∨ mb b, ?_, hown⟩
  rcases heff with ⟨hn, hos, hp, hmut, hfr, hal⟩
  refine ⟨hn, hos, fun b hs _ hnm hf => hp b hs (fun h => hnm (Or.inl h)) (fun h => hnm (Or.inr h)) hf,
    fun b blk hb ht hf => ?_, hfr, hal⟩
  rcases ht with ht | ht
  · exact absurd ht (fun ⟨_, hr, _⟩ => by cases hr)
  · obtain ⟨blk', h1, h2, _⟩ := hmut b blk hb ht hf
    exact ⟨blk', h1, h2, fun hnm => absurd ht hnm⟩

end Zlib.Proof.InflateMain
