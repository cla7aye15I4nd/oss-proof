import Zlib.Proof.Gzread.Rd.Skip.Eof5

/-! # `gz_read`: packaging of the coherent post `FrozenGzReadPostCoh` (extension, stack, drop), the spec from a
body VC, and its weakening to the frozen field type (`Zlib.Proof.GzreadRdRead`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_readPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzReadPre prog gEnv m0 os0 m_clean os args) :
    GzReadPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, bufPtr, len, hargs, hstep, hw, hdj⟩ := hp
  refine ⟨gw, bufPtr, len, hargs, hslot.gzReadStepPreCore hstep, ?_, hdj⟩
  rcases hw with h0 | ⟨b, off, blk, rfl, hb, hp, hin⟩
  · exact Or.inl h0
  · exact Or.inr ⟨b, off, blk, rfl, hslot.blocks_eq_of_some hb, hp, hin⟩

/-- The user buffer's block is not one of the callee's fresh stack slots when the buffer is non-empty. -/
theorem gzrd_buf_not_mem {m_clean m : Mem} {bs : List BlockId} {bufPtr : Val} {len : Nat} {bb : BlockId} {boff : Int64}
    (hslot : StackSlotExt bs m_clean m) (hw : len = 0 ∨ Writable m_clean bufPtr len) (hbp : bufPtr = .ptr bb boff)
    (hpos : 0 < len) : bb ∉ bs := by
  rcases hw with h0 | ⟨b, off, blk, hp, hb, _, _⟩
  · omega
  · rw [hbp] at hp; cases hp; exact hslot.not_mem_of_some hb

theorem gzrd_readPostCoh_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzReadPostCoh prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzReadPostCoh prog gEnv m0 os0 m os args rv m2 os' := by
  intro gwX bufPtr len hX hsX
  obtain ⟨r, gw', hrv, hle', hinvT, hrd, hpor, hb1, hb2, F⟩ := hpo gwX bufPtr len hX hsX
  refine ⟨r, gw', hrv, hle', fun hi => GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) (hinvT hi),
    ?_, fun bb boff hbp => PreservesOutsideRange.congr_block rfl (hblks bb) (hpor bb boff hbp), hb1, hb2,
    F.post_ext hle hblks⟩
  rcases hrd with h0 | ⟨b, off, blk, hp, hb, hin, hc⟩
  · exact Or.inl h0
  · exact Or.inr ⟨b, off, blk, hp, (hblks b).trans hb, hin, hc⟩

theorem gzrd_readPostCoh_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzReadPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzReadPostCoh prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨gw0, bufPtr, len, hargs0, hstep0, hw, _⟩ := hp
  obtain ⟨_, _, _, _, _, _, _, _, _, F⟩ := hpo gw0 bufPtr len hargs0 (hslot.gzReadStepPreCore hstep0)
  have hspp := F.1.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hspp.1, fun x hx blk hbm hk => (hspp.2 x blk hbm hk).1 ?_, fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩
  rintro ⟨hpos, hpb⟩
  cases bufPtr with
  | ptr bb boff =>
    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    exact gzrd_buf_not_mem hslot hw rfl hpos hx
  | _ => simp [PtrBlock] at hpb

theorem gzrd_readPostCoh_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzReadPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzReadPostCoh prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzReadPostCoh prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  intro gw bufPtr len hargs hst
  obtain ⟨gw0, bufPtr0, len0, hargs0, _, hw0, _⟩ := hp
  have he := hargs0.symm.trans hargs
  simp only [List.cons.injEq, Val.int.injEq, and_true, true_and] at he
  obtain ⟨_, rfl, rfl⟩ := he
  have hlib0 := hst.1
  obtain ⟨r, gw', hrv, hle', hinvT, hrd, hpor, hb1, hb2, F⟩ := hpo gw bufPtr0 len0 hargs (hslot.gzReadStepPreCore hst)
  have hD : ∀ x, x ∉ bs → (dropBlks m_after bs).blocks x = m_after.blocks x := fun x hx => dropBlks_blocks_not_mem _ _ hx
  refine ⟨r, gw', hrv, hle', fun hi => hslot.drop_gzStateInvBase hstk (hinvT (hslot.mono_gzStateInv hi)), ?_,
    fun bb boff hbp => ?_, hb1, hb2, F.drop hslot hstk hlib0⟩
  · by_cases hr0 : r.toNat = 0
    · exact Or.inl hr0
    · rcases hrd with h0 | ⟨b, off, blk, hp, hb, hin, hc⟩
      · exact Or.inl h0
      · refine Or.inr ⟨b, off, blk, hp, ?_, hin, hc⟩
        have hpos : 0 < len0.toNat := by omega
        rw [hD b (gzrd_buf_not_mem hslot hw0 hp hpos)]; exact hb
  · by_cases hbs : bb ∈ bs
    · have hcl := hslot.abs_clean bb hbs
      refine ⟨fun blk (hb : m_clean.blocks bb = some blk) => (by rw [hcl] at hb; cases hb),
        fun blk (hb : m_clean.blocks bb = some blk) => (by rw [hcl] at hb; cases hb)⟩
    · exact PreservesOutsideRange.congr_block (hslot.agree bb hbs).symm (hD bb hbs) (hpor bb boff hbp)

private theorem gzrd_read_params_scalar : ∀ q ∈ gzreadTU_fn_gz_read.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzreadTU_fn_gz_read, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl

/-- `gz_read` against `FrozenGzReadPostCoh`, from a `vcFnSafeSplit` proof of its body. -/
noncomputable def gzrdReadSpecCohOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_read
      (annotateCStmt cfgS gzreadTU_fn_gz_read.body) (annotateCStmt cfgT gzreadTU_fn_gz_read.body)
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs gzreadTU_fn_gz_read
    (annotateCStmt cfgS gzreadTU_fn_gz_read.body) (annotateCStmt cfgT gzreadTU_fn_gz_read.body) _ _
    h.prog_fns_gz_read (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gzrd_read_params_scalar (Or.inl rfl)
    gzrd_readPostCoh_ext gzrd_readPre_mono gzrd_readPostCoh_stack
    (fun hslot hp hpo => gzrd_readPostCoh_drop hslot (gzrd_readPostCoh_stack hslot hp hpo).2.1 hp hpo) hvc

/-! ## Frozen `gz_read` post: stack and drop, and the weakening -/

theorem gzrd_readPostFrozen_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzReadPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzReadPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨gw0, bufPtr0, len0, hargs0, _, hw, _⟩ := hp
  obtain ⟨⟨gw, bufPtr, len, _, _, hargs, _, _, _, _, _, _, _, hstep⟩, _⟩ := hpo
  have he := hargs0.symm.trans hargs
  simp only [List.cons.injEq, Val.int.injEq, and_true, true_and] at he
  obtain ⟨_, rfl, rfl⟩ := he
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hspp.1, fun x hx blk hbm hk => (hspp.2 x blk hbm hk).1 ?_, fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩
  rintro ⟨hpos, hpb⟩
  cases bufPtr0 with
  | ptr bb boff =>
    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    exact gzrd_buf_not_mem hslot hw rfl hpos hx
  | _ => simp [PtrBlock] at hpb

theorem gzrd_readPostFrozen_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzReadPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzReadPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzReadPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, bufPtr0, len0, hargs0, hst0, hw0, _⟩ := hp
  have hlib0 := hst0.1
  obtain ⟨⟨gw, bufPtr, len, r, gw', hargs, hrv, hle', hinvT, hrd, hpor, hb1, hb2, hstep⟩,
    gwB, bufB, lenB, gwB', hargsB, F⟩ := hpo
  have he := hargs0.symm.trans hargs
  simp only [List.cons.injEq, Val.int.injEq, and_true, true_and] at he
  obtain ⟨_, rfl, rfl⟩ := he
  have hD : ∀ x, x ∉ bs → (dropBlks m_after bs).blocks x = m_after.blocks x := fun x hx => dropBlks_blocks_not_mem _ _ hx
  refine ⟨⟨gw, bufPtr0, len0, r, gw', hargs, hrv, hle', fun hi => hslot.drop_gzStateInvBase hstk (hinvT (hslot.mono_gzStateInv hi)),
    ?_, fun bb boff hbp => ?_, hb1, hb2, hstep.drop hslot hstk hlib0⟩, gwB, bufB, lenB, gwB', hargsB, F.drop hslot hstk hlib0⟩
  · by_cases hr0 : r.toNat = 0
    · exact Or.inl hr0
    · rcases hrd with h0 | ⟨b, off, blk, hp, hb, hin, hc⟩
      · exact Or.inl h0
      · refine Or.inr ⟨b, off, blk, hp, ?_, hin, hc⟩
        have hpos : 0 < len0.toNat := by omega
        rw [hD b (gzrd_buf_not_mem hslot hw0 hp hpos)]; exact hb
  · by_cases hbs : bb ∈ bs
    · have hcl := hslot.abs_clean bb hbs
      refine ⟨fun blk (hb : m_clean.blocks bb = some blk) => (by rw [hcl] at hb; cases hb),
        fun blk (hb : m_clean.blocks bb = some blk) => (by rw [hcl] at hb; cases hb)⟩
    · exact PreservesOutsideRange.congr_block (hslot.agree bb hbs).symm (hD bb hbs) (hpor bb boff hbp)

/-- The frozen-typed `gz_read` spec (field `gz_read` of `FrozenGzreadSpecs`) from the coherent one. -/
noncomputable def gzrdReadSpecFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPost prog gEnv m0 os0) :=
  gzrdWeakenPostPre S (fun _ _ _ _ _ _ hp h => gzr_readFrozen_of_coh hp h)
    (fun hslot hp hpo => gzrd_readPostFrozen_stack hslot hp hpo)
    (fun hslot hp hpo => gzrd_readPostFrozen_drop hslot (gzrd_readPostFrozen_stack hslot hp hpo).2.1 hp hpo)

/-! ## The post with the exported clause `skip ≠ 0 → x.have = 0` (preserved from entry) -/

/-- The invariant clause "a pending skip implies an empty output buffer" for the handle at `gz`. -/
def GzrdSkipHaveOK (tags : TypeEnv) (m : Mem) (gz : BlockId) : Prop :=
  ∀ s h, readIntField? tags m (.ptr gz 0) "gz_state" "skip" = some s →
    readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some h → s ≠ 0 → h = 0

theorem GzrdSkipHaveOK.congr {tags : TypeEnv} {m m' : Mem} {gz : BlockId} (hb : m'.blocks gz = m.blocks gz)
    (h : GzrdSkipHaveOK tags m gz) : GzrdSkipHaveOK tags m' gz := fun s hv hs hh hne =>
  h s hv (by rw [← readIntField?_congr_block tags hb]; exact hs) (by rw [← readNatField?_congr_block tags hb]; exact hh) hne

theorem GzrdSkipHaveOK.of_have0 {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (h : readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some 0) : GzrdSkipHaveOK tags m gz :=
  fun _ hv _ hh _ => by rw [h] at hh; cases hh; rfl

theorem GzrdSkipHaveOK.of_skip0 {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (h : readIntField? tags m (.ptr gz 0) "gz_state" "skip" = some 0) : GzrdSkipHaveOK tags m gz :=
  fun s _ hs _ hne => by rw [h] at hs; cases hs; exact absurd rfl hne

def FrozenGzReadPostCohSH (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzReadPostCoh prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gz bufPtr len, args = [.ptr gz 0, bufPtr, .int .u64 len] →
    GzrdSkipHaveOK prog.tags m gz → GzrdSkipHaveOK prog.tags m' gz

theorem gzrd_readPostSH_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzReadPostCohSH prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzReadPostCohSH prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨gzrd_readPostCoh_ext hle hblks hpo.1, fun gz b l ha h0 => (hpo.2 gz b l ha h0).congr (hblks gz)⟩

theorem gzrd_readPostSH_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzReadPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzReadPostCohSH prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzReadPostCohSH prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨gzrd_readPostCoh_drop hslot hstk hp hpo.1, fun gz b l ha h0 => ?_⟩
  obtain ⟨gw0, _, _, hargs0, hst0, _, _⟩ := hp
  have e0 : gz = gw0.gzBid := by
    rw [hargs0] at ha; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.1.symm
  subst e0
  obtain ⟨gblk, hgb, _⟩ := hst0.2.1.2.1
  have hnb : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  exact (hpo.2 _ b l ha (h0.congr (hslot.agree _ hnb))).congr (dropBlks_blocks_not_mem _ _ hnb)

/-- `gz_read` against `FrozenGzReadPostCohSH`, from a `vcFnSafeSplit` proof of its body. -/
noncomputable def gzrdReadSpecSHOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_read
      (annotateCStmt cfgS gzreadTU_fn_gz_read.body) (annotateCStmt cfgT gzreadTU_fn_gz_read.body)
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs gzreadTU_fn_gz_read
    (annotateCStmt cfgS gzreadTU_fn_gz_read.body) (annotateCStmt cfgT gzreadTU_fn_gz_read.body) _ _
    h.prog_fns_gz_read (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gzrd_read_params_scalar (Or.inl rfl)
    gzrd_readPostSH_ext gzrd_readPre_mono (fun hslot hp hpo => gzrd_readPostCoh_stack hslot hp hpo.1)
    (fun hslot hp hpo => gzrd_readPostSH_drop hslot (gzrd_readPostCoh_stack hslot hp hpo.1).2.1 hp hpo) hvc

/-- The coherent `gz_read` spec from the one with the exported clause. -/
noncomputable def gzrdReadCohOfSH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0) :=
  gzrdWeakenPostPre S (fun _ _ _ _ _ _ _ h => h.1) (fun hslot hp hpo => gzrd_readPostCoh_stack hslot hp hpo)
    (fun hslot hp hpo => gzrd_readPostCoh_drop hslot (gzrd_readPostCoh_stack hslot hp hpo).2.1 hp hpo)

end Zlib.Proof.GzreadRd
