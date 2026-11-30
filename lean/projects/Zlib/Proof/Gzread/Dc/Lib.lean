import Zlib.Proof.Gzread.Avail.OkInv
import Zlib.Proof.Gzread.Look.Init2Pre
import Zlib.Proof.Gzread.Look.ResetAt
import Zlib.Proof.Gzread.Look.ResetPre

/-! # `gz_decomp`: local copies of four memory lemmas of `GzreadLookResetRel` / `GzreadLookResetTail`
(decouples this chain from the `gz_look` top files) (`Zlib.Proof.GzreadDcLib`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_por_mut {m m' : Mem} {b : BlockId} {poff : Int64} {len : Nat}
    (hpr : PreservesOutsideRange m m' b poff len) (hpo : 0 ≤ poff.toInt) :
    ∃ mA : Mem, MemMutRange m mA b poff.toInt.toNat (poff.toInt.toNat + len) ∧ mA.blocks b = m'.blocks b := by
  let mA : Mem :=
    { blocks := fun x => if x = b then m'.blocks b else m.blocks x
      nextBlock := max m.nextBlock m'.nextBlock
      fresh := fun x hx => by
        by_cases hxb : x = b
        · subst hxb; simp only [ite_true]; exact m'.fresh x (Nat.le_trans (Nat.le_max_right _ _) hx)
        · simp only [hxb, ite_false]; exact m.fresh x (Nat.le_trans (Nat.le_max_left _ _) hx) }
  refine ⟨mA, ⟨Nat.le_max_left _ _, fun x hx => by simp [mA, hx], fun blk hb => ?_⟩, by simp [mA]⟩
  obtain ⟨blk', hb', hby⟩ := hpr.2 blk hb
  obtain ⟨blk2, hb2, h1, h2, h3, h4, h5⟩ := hpr.1 blk hb
  rw [hb'] at hb2; cases hb2
  exact ⟨blk', by simp [mA, hb'], ⟨h1, h2, h3, h4, h5⟩, fun i hi => hby i (by omega)⟩

theorem gzd_rf_mut {tags : TypeEnv} {m m' : Mem} {os : OSState} {b : BlockId} {blk : Block} {lo hi : Nat}
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk) (hne : b ≠ os.errnoBlk)
    {schema : StructSchema} {st : String} (hty : schema.ty = .structTy st)
    (hcomp : StructSchemaComplete tags schema) (hok : StructLayoutOK tags schema)
    {off : Int64} {base : Nat} (hoff : off.toInt = base) (hsmall : base + schema.size < 2 ^ 62) {fld : String}
    (hdisj : ∀ fd ∈ schema.fields, fd.name = fld → hi ≤ base + fd.off ∨ base + fd.off + fd.sz ≤ lo) :
    readField? tags m' (.ptr b off) st fld = readField? tags m (.ptr b off) st fld := by
  have E : OSLocalEffect m m' os os [(b, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m os).mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut (by simp [hb]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  exact gzAv_readField_pres E hb hne id (fun _ => rfl) hty hcomp hok hoff hsmall hdisj

theorem gzd_gzState_m1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (hI : InitLibzAllProps prog gEnv m0 os0)
    {m m1 : Mem} {os : OSState} {gz : BlockId} {blk : Block}
    (hpr : PreservesOutsideRange m m1 gz 136 112) (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk)
    {fld : String} (hfld : fld ≠ "strm") :
    readField? prog.tags m1 (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld := by
  obtain ⟨mA, hmA, hmAb⟩ := gzd_por_mut hpr (by decide)
  have hdec : (136 : Int64).toInt.toNat = 136 := by decide
  rw [hdec] at hmA
  rw [readField?_congr_block prog.tags hmAb.symm,
    gzd_rf_mut hmA hb hne rfl (gzStateSchemaComplete_of_init hI) (gzStateLayoutOK_of_init hI) (base := 0) (by decide)
      (by decide) (fun fd hmem hname => ?_)]
  have hall : gzStateSchema.fields.all (fun f => f.name == "strm" ||
      decide (248 ≤ f.off ∨ f.off + f.sz ≤ 136)) = true := by decide
  have := List.all_eq_true.mp hall fd hmem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with e | e
  · exact absurd (hname.symm.trans e) hfld
  · omega

theorem gzd_readInt_of_structAt {tags : TypeEnv} {m : Mem} {gz : BlockId} {vals : FieldVals} {fld : String}
    {fd : FieldDesc} {v : BitVec 32}
    (hs : StructAt tags m gz 0 gzStateSchema true vals) (hf : gzStateSchema.field? fld = some fd)
    (hv : vals fld = some (.int .i32 v)) :
    readIntField? tags m (.ptr gz 0) "gz_state" fld = some v.toInt := by
  unfold readIntField?; rw [gzL_structAt_readField? hs rfl hf hv]; rfl

end Zlib.Proof.GzreadDc
