import Zlib.Proof.Gzwrite.Zero.Top
import Zlib.Proof.Gzwrite.Init.Spec

/-! # `gz_zero` as a frozen call spec from a `vcFn` proof (`Zlib.Proof.GzwriteZeroSpecOf`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

private theorem gz_zero_params_scalar : ∀ q ∈ gzwriteTU_fn_gz_zero.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzwriteTU_fn_gz_zero, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

theorem gzw_zeroPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzZeroPre prog gEnv m0 os0 m_clean os args) :
    GzZeroPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, hargs, hstep⟩ := hp
  exact ⟨gw, hargs, hslot.gzWriteStepPreCore hstep⟩

theorem gzw_frozenZeroPost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzZeroPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzZeroPost prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hstep, hflds, hsz, herr, hsk⟩, gwa, gwa', hargsa, hfz⟩ := hpo
  have hg := hblks gw'.gzBid
  exact ⟨⟨gw, r, gw', hargs, hrv, hr, hstep.post_ext hle hblks,
    fun fld hf => by rw [readField?_congr_block prog.tags hg]; exact hflds fld hf,
    fun s hs hp => by rw [readNatField?_congr_block prog.tags hg]; exact hsz s hs hp,
    fun h1 => by simp only [readIntField?_congr_block prog.tags hg]; exact herr h1,
    fun h0 => by rw [readIntField?_congr_block prog.tags hg]; exact hsk h0⟩,
    gwa, gwa', hargsa, hfz.post_ext hle hblks⟩

theorem gzw_frozenZeroPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzZeroPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzZeroPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨_, _, _, _, _, _, hstep, _⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzw_frozenZeroPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzZeroPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzZeroPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzZeroPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, hargs0, hstep0⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hstep, hflds, hsz, herr, hsk⟩, gwa, gwa', hargsa, hfz⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    rw [hargs0] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid', hgeq]; exact hgz_n
  have hgzw : gw.gzBid ∉ bs := by rw [hgeq]; exact hgz_n
  have hDg : (dropBlks m_after bs).blocks gw'.gzBid = m_after.blocks gw'.gzBid := dropBlks_blocks_not_mem _ _ hgz'
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgzw
  exact ⟨⟨gw, r, gw', hargs, hrv, hr, hstep.drop hslot hstk hlib0,
    fun fld hf => by rw [readField?_congr_block prog.tags hDg, hflds fld hf, readField?_congr_block prog.tags hAg],
    fun s hs hp => by
      rw [readNatField?_congr_block prog.tags hDg]; rw [← readNatField?_congr_block prog.tags hAg] at hs; exact hsz s hs hp,
    fun h1 => by simp only [readIntField?_congr_block prog.tags hDg]; exact herr h1,
    fun h0 => by rw [readIntField?_congr_block prog.tags hDg]; exact hsk h0⟩,
    gwa, gwa', hargsa, hfz.drop hslot hstk hlib0⟩

/-- `gz_zero` as a frozen call spec from a `vcFn` proof of its body. -/
noncomputable def gzZeroSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfg : AnnConfig)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_zero
      (annotateCStmt cfg gzwriteTU_fn_gz_zero.body)
      (GzZeroPre prog gEnv m0 os0) (FrozenGzZeroPost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (FrozenGzZeroPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_zero
    (annotateCStmt cfg gzwriteTU_fn_gz_zero.body) _ _
    h.prog_fns_gz_zero (erase_annotateCStmt _ _) gz_zero_params_scalar (Or.inl rfl)
    gzw_frozenZeroPost_ext gzw_zeroPre_mono gzw_frozenZeroPost_stack
    (fun hslot hp hpo => gzw_frozenZeroPost_drop hslot (gzw_frozenZeroPost_stack hslot hp hpo).2.1 hp hpo) hvc

theorem gzw_zeroPostC_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzwZeroPostC prog gEnv m0 os0 m os args rv m1 os') :
    GzwZeroPostC prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨gzw_frozenZeroPost_ext hle hblks hpo.1, fun gwX ha hX =>
    let ⟨gw', hg, F, hav⟩ := hpo.2 gwX ha hX
    ⟨gw', hg, F.post_ext hle hblks, fun h0 => by rw [readNatField?_congr_block prog.tags (hblks gwX.gzBid)]; exact hav h0⟩⟩

theorem gzw_zeroPostC_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzZeroPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzwZeroPostC prog gEnv m0 os0 m os args rv m_after os') :
    GzwZeroPostC prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨gzw_frozenZeroPost_drop hslot hstk hp hpo.1, fun gwX ha hX => ?_⟩
  obtain ⟨gw', hg, F, hav⟩ := hpo.2 gwX ha (hslot.gzWriteStepPreCore hX)
  obtain ⟨gblk, hgb, _⟩ := hX.2.1.2.1
  have hn : gwX.gzBid ∉ bs := hslot.not_mem_of_some hgb
  exact ⟨gw', hg, F.drop hslot hstk hX.1, fun h0 => by
    rw [readNatField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hn)]; exact hav h0⟩

/-- `gz_zero` against the coherent post, from a `vcFn` proof of its body. -/
noncomputable def gzZeroSpecOfVCC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfg : AnnConfig)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_zero
      (annotateCStmt cfg gzwriteTU_fn_gz_zero.body)
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostC prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_zero
    (annotateCStmt cfg gzwriteTU_fn_gz_zero.body) _ _
    h.prog_fns_gz_zero (erase_annotateCStmt _ _) gz_zero_params_scalar (Or.inl rfl)
    gzw_zeroPostC_ext gzw_zeroPre_mono (fun hslot hp hpo => gzw_frozenZeroPost_stack hslot hp hpo.1)
    (fun hslot hp hpo => gzw_zeroPostC_drop hslot (gzw_frozenZeroPost_stack hslot hp hpo.1).2.1 hp hpo) hvc

theorem gzw_zeroPostCQ_ext {Q : Prop} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzwZeroPostCQ Q prog gEnv m0 os0 m os args rv m1 os') :
    GzwZeroPostCQ Q prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨gzw_zeroPostC_ext hle hblks hpo.1, fun hq gz ha hr => GzWriteRest.congr_block (hblks gz) (hpo.2 hq gz ha hr)⟩

theorem gzw_zeroPostCQ_drop {Q : Prop} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzZeroPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzwZeroPostCQ Q prog gEnv m0 os0 m os args rv m_after os') :
    GzwZeroPostCQ Q prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨gzw_zeroPostC_drop hslot hstk hp hpo.1, fun hq gz ha hr => ?_⟩
  have hp0 := hp
  obtain ⟨gw0, hargs0, hstep0⟩ := hp0
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hg : gz = gw0.gzBid := by
    rw [ha] at hargs0; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs0; exact hargs0
  have hn : gz ∉ bs := by rw [hg]; exact hslot.not_mem_of_some hgb
  exact GzWriteRest.congr_block (dropBlks_blocks_not_mem _ _ hn)
    (hpo.2 hq gz ha (GzWriteRest.congr_block (hslot.agree _ hn) hr))

/-- `gz_zero` against `GzwZeroPostCQ Q`, from a `vcFn` proof of its body. -/
noncomputable def gzZeroSpecOfVCCQ {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (Q : Prop)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfg : AnnConfig)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_zero
      (annotateCStmt cfg gzwriteTU_fn_gz_zero.body)
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostCQ Q prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostCQ Q prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_zero
    (annotateCStmt cfg gzwriteTU_fn_gz_zero.body) _ _
    h.prog_fns_gz_zero (erase_annotateCStmt _ _) gz_zero_params_scalar (Or.inl rfl)
    gzw_zeroPostCQ_ext gzw_zeroPre_mono (fun hslot hp hpo => gzw_frozenZeroPost_stack hslot hp hpo.1.1)
    (fun hslot hp hpo => gzw_zeroPostCQ_drop hslot (gzw_frozenZeroPost_stack hslot hp hpo.1.1).2.1 hp hpo) hvc

end Zlib.Proof
