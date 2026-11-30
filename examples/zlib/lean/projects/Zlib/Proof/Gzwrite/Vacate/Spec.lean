import Zlib.Proof.Gzwrite.Base

/-! # `gz_vacate` frame obligations and packaging (`Zlib.Proof.GzwriteVacateSpec`)

`gzVacateSpecOfVC` turns a `vcFn` proof of the `gz_vacate` body, under any callee environment, into the
`gz_vacate` field of `FrozenGzwriteSpecs`.  `gzVacateSpecs` is the callee environment actually used by
`gz_vacate` (`gz_comp`, taken as a parameter with its frozen field type, and libc `memmove`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callee environment of `gz_vacate`. -/
noncomputable def gzVacateSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_comp" => some C.spec
  | "memmove" => some (memmoveSpec h.prog_fns_memmove fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | _ => none

theorem gzVacatePre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzVacatePre prog gEnv m0 os0 m_clean os args) :
    GzVacatePre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, sz, hargs, hstep, hsz, hpos⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  exact ⟨gw, sz, hargs, hslot.gzWriteStepPreCore hstep, by rw [readNatField?_congr_block prog.tags hag]; exact hsz, hpos⟩

/-- The `r = 0` / `r = 1` tails of `GzVacatePost` only read `gw'.gzBid` in the post state. -/
theorem gzVacateTail_congr {prog : Prog} {m1 m2 : Mem} {gw' : GzWitness} {r : BitVec 32}
    (hg : m2.blocks gw'.gzBid = m1.blocks gw'.gzBid)
    (h0 : r.toInt = 0 →
      ∀ sz', readNatField? prog.tags m1 (.ptr gw'.gzBid 0) "gz_state" "size" = some sz' → sz' > 0 →
      ∃ nextIn' availIn',
        readField? prog.tags m1 (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m1 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        ((nextIn' = .null ∧ availIn' = 0) ∨
         (∃ o' ib', gw'.in? = some ib' ∧
            nextIn' = .ptr ib' (Int64.ofNat o') ∧ o' + availIn' ≤ sz')))
    (h1 : r.toInt = 1 →
      ∃ err' sz' ib' availIn',
        readIntField? prog.tags m1 (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0 ∧
        readNatField? prog.tags m1 (.ptr gw'.gzBid 0) "gz_state" "size" = some sz' ∧
        gw'.in? = some ib' ∧
        readField? prog.tags m1 (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib' 0) ∧
        readNatField? prog.tags m1 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        sz' < availIn') :
    (r.toInt = 0 →
      ∀ sz', readNatField? prog.tags m2 (.ptr gw'.gzBid 0) "gz_state" "size" = some sz' → sz' > 0 →
      ∃ nextIn' availIn',
        readField? prog.tags m2 (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m2 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        ((nextIn' = .null ∧ availIn' = 0) ∨
         (∃ o' ib', gw'.in? = some ib' ∧
            nextIn' = .ptr ib' (Int64.ofNat o') ∧ o' + availIn' ≤ sz'))) ∧
    (r.toInt = 1 →
      ∃ err' sz' ib' availIn',
        readIntField? prog.tags m2 (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0 ∧
        readNatField? prog.tags m2 (.ptr gw'.gzBid 0) "gz_state" "size" = some sz' ∧
        gw'.in? = some ib' ∧
        readField? prog.tags m2 (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib' 0) ∧
        readNatField? prog.tags m2 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        sz' < availIn') := by
  simp only [readNatField?_congr_block prog.tags hg, readIntField?_congr_block prog.tags hg,
    readField?_congr_block prog.tags hg]
  exact ⟨h0, h1⟩

theorem frozenGzVacatePost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzVacatePost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzVacatePost prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hstep, hsz, hskip, hpos, hin, h0, h1⟩, gwa, gwa', hargsa, hfz⟩ := hpo
  have hg := hblks gw'.gzBid
  obtain ⟨h0', h1'⟩ := gzVacateTail_congr hg h0 h1
  exact ⟨⟨gw, r, gw', hargs, hrv, hr, hstep.post_ext hle hblks,
    by rw [readNatField?_congr_block prog.tags hg]; exact hsz,
    by rw [readIntField?_congr_block prog.tags hg]; exact hskip,
    by rw [readIntField?_congr_block prog.tags hg]; exact hpos, hin, h0', h1'⟩,
    gwa, gwa', hargsa, hfz.post_ext hle hblks⟩

theorem frozenGzVacatePost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzVacatePre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzVacatePost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨_, _, _, _, _, _, hstep, _⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem frozenGzVacatePost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzVacatePre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzVacatePost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzVacatePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, _, hargs0, hstep0, _⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hstep, hsz, hskip, hpos, hin, h0, h1⟩, gwa, gwa', hargsa, hfz⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    rw [hargs0] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid', hgeq]; exact hgz_n
  have hgzw : gw.gzBid ∉ bs := by rw [hgeq]; exact hgz_n
  have hDg : (dropBlks m_after bs).blocks gw'.gzBid = m_after.blocks gw'.gzBid := dropBlks_blocks_not_mem _ _ hgz'
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgzw
  obtain ⟨h0', h1'⟩ := gzVacateTail_congr hDg h0 h1
  exact ⟨⟨gw, r, gw', hargs, hrv, hr, hstep.drop hslot hstk hlib0,
    by rw [readNatField?_congr_block prog.tags hDg, hsz, readNatField?_congr_block prog.tags hAg],
    by rw [readIntField?_congr_block prog.tags hDg, hskip, readIntField?_congr_block prog.tags hAg],
    by rw [readIntField?_congr_block prog.tags hDg, hpos, readIntField?_congr_block prog.tags hAg],
    fun sz hs hp => hin sz (by rwa [readNatField?_congr_block prog.tags hAg]) hp, h0', h1'⟩,
    gwa, gwa', hargsa, hfz.drop hslot hstk hlib0⟩

private theorem gz_vacate_params_scalar : ∀ q ∈ gzwriteTU_fn_gz_vacate.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzwriteTU_fn_gz_vacate, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

/-- `gz_vacate` as the `gz_vacate` field of `FrozenGzwriteSpecs`, from a `vcFn` proof of its body under any
callee environment and annotation config. -/
noncomputable def gzVacateSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfg : AnnConfig)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_vacate
      (annotateCStmt cfg gzwriteTU_fn_gz_vacate.body)
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_vacate
    (annotateCStmt cfg gzwriteTU_fn_gz_vacate.body) _ _
    h.prog_fns_gz_vacate (erase_annotateCStmt _ _) gz_vacate_params_scalar (Or.inl rfl)
    frozenGzVacatePost_ext gzVacatePre_mono frozenGzVacatePost_stack
    (fun hslot hp hpo => frozenGzVacatePost_drop hslot (frozenGzVacatePost_stack hslot hp hpo).2.1 hp hpo) hvc

end Zlib.Proof
