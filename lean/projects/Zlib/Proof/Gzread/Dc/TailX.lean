import Zlib.Proof.Gzread.Dc.Post
import Zlib.Proof.Gzread.Dc.Tail

/-! # `gz_decomp` (4): `GzdTailObl` from the exit state (`Zlib.Proof.GzreadDcTailX`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  {mA mB : Mem} {os : OSState} {gz : BlockId} {blk : Block} {lo hi : Nat}
  (hmut : MemMutRange mA mB gz lo hi) (hb : mA.blocks gz = some blk) (hne : gz ≠ os.errnoBlk)
include h hmut hb hne

theorem gzd_mut_gs {fld : String}
    (hc : (gzStateSchema.fields.all fun f => f.name != fld || decide (hi ≤ f.off ∨ f.off + f.sz ≤ lo)) = true) :
    readField? prog.tags mB (.ptr gz 0) "gz_state" fld = readField? prog.tags mA (.ptr gz 0) "gz_state" fld :=
  gzd_rf_mut (os := os) hmut hb hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h) (base := 0)
    (by decide) (by decide) (fun fd hmem hname => by
      have := List.all_eq_true.mp hc fd hmem
      simp only [hname, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
      omega)

theorem gzd_mut_gf {fld : String}
    (hc : (gzFileSchema.fields.all fun f => f.name != fld || decide (hi ≤ f.off ∨ f.off + f.sz ≤ lo)) = true) :
    readField? prog.tags mB (.ptr gz 0) "gzFile_s" fld = readField? prog.tags mA (.ptr gz 0) "gzFile_s" fld :=
  gzd_rf_mut (os := os) hmut hb hne rfl (h.base.prog_tags_eq ▸ gzFileSchemaComplete) (gzFileLayoutOK_of_init h)
    (base := 0) (by decide) (by decide) (fun fd hmem hname => by
      have := List.all_eq_true.mp hc fd hmem
      simp only [hname, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
      omega)

theorem gzd_mut_zs (hhi : hi ≤ 136) (fld : String) :
    readField? prog.tags mB (.ptr gz 136) "z_stream_s" fld = readField? prog.tags mA (.ptr gz 136) "z_stream_s" fld :=
  gzd_rf_mut (os := os) hmut hb hne rfl (zStreamSchemaComplete_of_init h) (zStreamLayoutOK_of_init h) (base := 136)
    (by decide) (by decide) (fun _ _ _ => Or.inl (by omega))

end

theorem gzd_mut_meta {mA mB : Mem} {gz : BlockId} {lo hi : Nat} (hmut : MemMutRange mA mB gz lo hi) {blk : Block}
    (hb : mA.blocks gz = some blk) : ∃ blk', mB.blocks gz = some blk' ∧ BlockMetaEq blk blk' := by
  obtain ⟨blk', h1, h2, _⟩ := hmut.2.2 blk hb
  exact ⟨blk', h1, h2⟩

theorem gzd_mut_gs_exc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mA mB : Mem} {os : OSState} {gz : BlockId} {blk : Block} {lo hi : Nat}
    (hmut : MemMutRange mA mB gz lo hi) (hb : mA.blocks gz = some blk) (hne : gz ≠ os.errnoBlk) (exc : String)
    (hc : (gzStateSchema.fields.all fun f => f.name == exc || decide (hi ≤ f.off ∨ f.off + f.sz ≤ lo)) = true)
    {fld : String} (hf : fld ≠ exc) :
    readField? prog.tags mB (.ptr gz 0) "gz_state" fld = readField? prog.tags mA (.ptr gz 0) "gz_state" fld :=
  gzd_rf_mut (os := os) hmut hb hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h) (base := 0)
    (by decide) (by decide) (fun fd hmem hname => by
      have := List.all_eq_true.mp hc fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with e | e
      · exact absurd (hname.symm.trans e) hf
      · omega)

/-- Effect of the gz-only stores of the tail (ranges inside the handle block). -/
theorem gzd_tail_eff {mA mB mC : Mem} {os : OSState} {gz : BlockId} {mr : List (BlockId × Nat × Nat)}
    (E : OSLocalEffect mA mB os os mr (fun _ => False) (fun _ => False) (fun _ => False)) {lo hi : Nat}
    (hmut : MemMutRange mB mC gz lo hi) (hsome : (mB.blocks gz).isSome = true) (hmem : (gz, lo, hi) ∈ mr) :
    OSLocalEffect mA mC os os mr (fun _ => False) (fun _ => False) (fun _ => False) :=
  OSLocalEffect.step_range_mem E hmut hsome hmem (Nat.le_refl _) (Nat.le_refl _)

theorem gzd_tail_eff0 (m : Mem) (os : OSState) (mr : List (BlockId × Nat × Nat)) :
    OSLocalEffect m m os os mr (fun _ => False) (fun _ => False) (fun _ => False) :=
  (OSLocalEffect.refl m os).mono (fun _ _ ⟨_, h, _⟩ => by cases h) (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h)
    (fun _ h => h)

end Zlib.Proof.GzreadDc
