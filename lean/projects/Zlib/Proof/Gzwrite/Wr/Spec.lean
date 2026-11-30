import Zlib.Proof.Gzwrite.Wr.Large
import Zlib.Proof.Core.AutoHelpers

/-! # `gz_write` as a frozen call spec (`Zlib.Proof.GzwriteWrSpec`)

Frame lemmas for `GzWritePreT` / `GzWritePostC` (callee stack slots, block extension, drop) and
`gzwwWriteSpecOfVC`: the `FrozenCallSpec` of `gz_write` against `GzWritePreT` / `GzWritePostC` from a `vcFn` proof. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

private theorem gz_write_params_scalar : ∀ q ∈ gzwriteTU_fn_gz_write.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzwriteTU_fn_gz_write, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl

theorem gzww_preT_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzWritePreT prog gEnv m0 os0 m_clean os args) :
    GzWritePreT prog gEnv m0 os0 m os args := by
  obtain ⟨⟨gw, bufPtr, len, hargs, hstep, hrd, hdis⟩, hT⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hga : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  refine ⟨⟨gw, bufPtr, len, hargs, hslot.gzWriteStepPreCore hstep, hrd.imp id hslot.readable, hdis⟩,
    fun gz hgz => ?_⟩
  have hgz' : gz = gw.gzBid := by
    rw [hargs] at hgz; simp only [List.head?, Option.some.injEq, Val.ptr.injEq, and_true] at hgz; exact hgz.symm
  subst hgz'
  intro sz hsz hpos
  rw [readNatField?_congr_block prog.tags hga] at hsz
  obtain ⟨nI, aI, h1, h2, h3⟩ := hT gw.gzBid (by rw [hargs]; rfl) sz hsz hpos
  exact ⟨nI, aI, by rw [readField?_congr_block prog.tags hga]; exact h1,
    by rw [readNatField?_congr_block prog.tags hga]; exact h2, h3⟩

theorem gzww_postC_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzWritePostC prog gEnv m0 os0 m os args rv m1 os') :
    GzWritePostC prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨⟨⟨gw, b, l, r, gw', ha, hr, hle', S⟩, gwa, ba, la, gwa', haa, Fa⟩, hC⟩ := hpo
  exact ⟨⟨⟨gw, b, l, r, gw', ha, hr, hle', S.post_ext hle hblks⟩, gwa, ba, la, gwa', haa, Fa.post_ext hle hblks⟩,
    fun gwX bX lX hX hpX => let ⟨g', hg, F, hR⟩ := hC gwX bX lX hX hpX;
      ⟨g', hg, F.post_ext hle hblks, fun hr => (hR hr).congr_block (hblks _)⟩⟩

theorem gzww_postC_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzWritePreT prog gEnv m0 os0 m_clean os args)
    (hpo : GzWritePostC prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, hstep⟩, _⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzww_postC_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzWritePreT prog gEnv m0 os0 m_clean os args)
    (hpo : GzWritePostC prog gEnv m0 os0 m os args rv m_after os') :
    GzWritePostC prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hlib0 := hp.1.choose_spec.choose_spec.choose_spec.2.1.1
  obtain ⟨⟨⟨gw, b, l, r, gw', ha, hr, hle', S⟩, gwa, ba, la, gwa', haa, Fa⟩, hC⟩ := hpo
  exact ⟨⟨⟨gw, b, l, r, gw', ha, hr, hle', S.drop hslot hstk hlib0⟩, gwa, ba, la, gwa', haa,
    Fa.drop hslot hstk hlib0⟩,
    (fun gwX bX lX hX hpX => by
      obtain ⟨g', hg, F, hR⟩ := hC gwX bX lX hX (hslot.gzWriteStepPreCore hpX)
      have hgzS : (m_clean.blocks gwX.gzBid).isSome = true := by
        obtain ⟨blk, hb, _⟩ := hpX.2.1.2.1; rw [hb]; rfl
      have hnb := hslot.not_mem_of_isSome hgzS
      exact ⟨g', hg, F.drop hslot hstk hlib0, fun hr =>
        (hR (hr.congr_block (hslot.agree _ hnb))).congr_block (dropBlks_blocks_not_mem _ _ hnb)⟩)⟩

/-- `gz_write` against `GzWritePreT` / `GzWritePostC`, from a `vcFn` proof of its body. -/
noncomputable def gzwwWriteSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (L : Nat → Option LoopAnn)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_write
      (annotateCStmt (gzwwCfg L) gzwriteTU_fn_gz_write.body)
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_write
    (annotateCStmt (gzwwCfg L) gzwriteTU_fn_gz_write.body) _ _
    h.prog_fns_gz_write (erase_annotateCStmt _ _) gz_write_params_scalar (Or.inl rfl)
    gzww_postC_ext gzww_preT_mono gzww_postC_stack
    (fun hslot hp hpo => gzww_postC_drop hslot (gzww_postC_stack hslot hp hpo).2.1 hp hpo) hvc

end Zlib.Proof.GzwriteWr
