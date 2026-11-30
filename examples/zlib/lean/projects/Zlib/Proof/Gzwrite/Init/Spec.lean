import Zlib.Proof.Gzwrite.Init.Preds
import Zlib.Proof.Gzwrite.Init.Coh

/-! # `gz_init` frame obligations and packaging (`Zlib.Proof.GzwriteInitSpec`)

`gzInitSpecs` is the callee environment of `gz_init` (`deflateInit2_` as a parameter with its frozen field
type, `gz_error` (core spec), libc `malloc` / `free`); `gzInitSpecOfVC` turns a `vcFn` proof of the body
into the `gz_init` field of `FrozenGzwriteSpecs`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

noncomputable def gzInitSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "deflateInit2_" => some D.spec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec
  | "malloc" => some (mallocSpec h.prog_fns_malloc fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "free" => some (freeSpec h.prog_fns_free fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | _ => none

theorem gzInitPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzInitPre prog gEnv m0 os0 m_clean os args) :
    GzInitPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, hargs, hstep, hsz⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  exact ⟨gw, hargs, hslot.gzWriteStepPreCore hstep, by rw [readNatField?_congr_block prog.tags hag]; exact hsz⟩

theorem gzInitTail_congr {prog : Prog} {m1 m2 : Mem} {gw' : GzWitness} {r : BitVec 32}
    (hg : m2.blocks gw'.gzBid = m1.blocks gw'.gzBid)
    (h1 : r.toInt = -1 → ∃ err', readIntField? prog.tags m1 (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0)
    (h0 : r.toInt = 0 →
      readNatField? prog.tags m1 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0 ∧
      ∃ sz, readNatField? prog.tags m1 (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8) :
    (r.toInt = -1 → ∃ err', readIntField? prog.tags m2 (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0) ∧
    (r.toInt = 0 →
      readNatField? prog.tags m2 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0 ∧
      ∃ sz, readNatField? prog.tags m2 (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8) := by
  simp only [readNatField?_congr_block prog.tags hg, readIntField?_congr_block prog.tags hg]
  exact ⟨h1, h0⟩

theorem frozenGzInitPost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzInitPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzInitPost prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hstep, hflds, hpos, herr, hok⟩, gwa, gwa', hargsa, hfz⟩ := hpo
  have hg := hblks gw'.gzBid
  obtain ⟨herr', hok'⟩ := gzInitTail_congr hg herr hok
  exact ⟨⟨gw, r, gw', hargs, hrv, hr, hstep.post_ext hle hblks,
    fun fld hf => by rw [readField?_congr_block prog.tags hg]; exact hflds fld hf,
    by rw [readIntField?_congr_block prog.tags hg]; exact hpos, herr', hok'⟩,
    gwa, gwa', hargsa, hfz.post_ext hle hblks⟩

theorem frozenGzInitPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzInitPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzInitPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨_, _, _, _, _, _, hstep, _⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem frozenGzInitPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzInitPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzInitPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzInitPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, hargs0, hstep0, _⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hstep, hflds, hpos, herr, hok⟩, gwa, gwa', hargsa, hfz⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    rw [hargs0] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid', hgeq]; exact hgz_n
  have hgzw : gw.gzBid ∉ bs := by rw [hgeq]; exact hgz_n
  have hDg : (dropBlks m_after bs).blocks gw'.gzBid = m_after.blocks gw'.gzBid := dropBlks_blocks_not_mem _ _ hgz'
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgzw
  obtain ⟨herr', hok'⟩ := gzInitTail_congr hDg herr hok
  exact ⟨⟨gw, r, gw', hargs, hrv, hr, hstep.drop hslot hstk hlib0,
    fun fld hf => by rw [readField?_congr_block prog.tags hDg, hflds fld hf, readField?_congr_block prog.tags hAg],
    by rw [readIntField?_congr_block prog.tags hDg, hpos, readIntField?_congr_block prog.tags hAg], herr', hok'⟩,
    gwa, gwa', hargsa, hfz.drop hslot hstk hlib0⟩

private theorem gz_init_params_scalar : ∀ q ∈ gzwriteTU_fn_gz_init.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzwriteTU_fn_gz_init, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

/-- `gz_init` as the `gz_init` field of `FrozenGzwriteSpecs`, from a `vcFn` proof of its body. -/
noncomputable def gzInitSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfg : AnnConfig)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_init
      (annotateCStmt cfg gzwriteTU_fn_gz_init.body)
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_init
    (annotateCStmt cfg gzwriteTU_fn_gz_init.body) _ _
    h.prog_fns_gz_init (erase_annotateCStmt _ _) gz_init_params_scalar (Or.inl rfl)
    frozenGzInitPost_ext gzInitPre_mono frozenGzInitPost_stack
    (fun hslot hp hpo => frozenGzInitPost_drop hslot (frozenGzInitPost_stack hslot hp hpo).2.1 hp hpo) hvc

theorem gzw_frozenInitPostC_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzInitPostC prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzInitPostC prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨frozenGzInitPost_ext hle hblks hpo.1, fun gwX ha hX =>
    let ⟨gw', F⟩ := hpo.2.1 gwX ha hX; ⟨gw', F.post_ext hle hblks⟩,
    fun gz ha => GzWriteRest.congr_block (hblks gz) (hpo.2.2 gz ha)⟩

theorem gzw_frozenInitPostC_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzInitPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzInitPostC prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) :=
  frozenGzInitPost_stack hslot hp hpo.1

theorem gzw_frozenInitPostC_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzInitPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzInitPostC prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzInitPostC prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨frozenGzInitPost_drop hslot hstk hp hpo.1, fun gwX ha hX =>
    let ⟨gw', F⟩ := hpo.2.1 gwX ha (hslot.gzWriteStepPreCore hX); ⟨gw', F.drop hslot hstk hX.1⟩, fun gz ha => ?_⟩
  obtain ⟨gw, hargs, hst, _⟩ := hp
  have hg : gz = gw.gzBid := by
    rw [ha] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs
  obtain ⟨gblk, hgb, _⟩ := hst.2.1.2.1
  have hnb : gz ∉ bs := by rw [hg]; exact hslot.not_mem_of_some hgb
  exact GzWriteRest.congr_block (dropBlks_blocks_not_mem _ _ hnb) (hpo.2.2 gz ha)

theorem gzw_frozenInitPostC0_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzInitPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzInitPostC0 prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' :=
  ⟨frozenGzInitPost_drop hslot hstk hp hpo.1, fun gwX ha hX =>
    let ⟨gw', F⟩ := hpo.2 gwX ha (hslot.gzWriteStepPreCore hX); ⟨gw', F.drop hslot hstk hX.1⟩⟩

/-- `gz_init` against the coherent post, from a `vcFn` proof of its body. -/
noncomputable def gzInitSpecOfVCC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfg : AnnConfig)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_init
      (annotateCStmt cfg gzwriteTU_fn_gz_init.body)
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_init
    (annotateCStmt cfg gzwriteTU_fn_gz_init.body) _ _
    h.prog_fns_gz_init (erase_annotateCStmt _ _) gz_init_params_scalar (Or.inl rfl)
    gzw_frozenInitPostC_ext gzInitPre_mono gzw_frozenInitPostC_stack
    (fun hslot hp hpo => gzw_frozenInitPostC_drop hslot (gzw_frozenInitPostC_stack hslot hp hpo).2.1 hp hpo) hvc

end Zlib.Proof
