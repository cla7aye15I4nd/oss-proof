import Zlib.Proof.Gzwrite.Comp.ExitIn

/-! # The loop invariant across the pending-output block (`Zlib.Proof.GzwriteCompFlushLI`)

`gzw_cli_flushOut`: `GzCompFlushOut` keeps the concrete loop invariant `GzwCLI`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_readable_congr2 {m m' : Mem} {p : Val} {n : Nat} {bad : BlockId → Prop}
    (hfr : ∀ b, ¬ bad b → m'.blocks b = m.blocks b) (hp : ∀ b o, p = .ptr b o → ¬ bad b)
    (hr : Readable m p n) : Readable m' p n := by
  obtain ⟨b, off, blk, rfl, hb, hin, hby⟩ := hr
  exact ⟨b, off, blk, rfl, (hfr b (hp b off rfl)).trans hb, hin, hby⟩

theorem gzw_cli_flushRel {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState} {mp : Mem}
    {osp : OSState}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m os)
    (c1 : ∀ b, b ≠ gz → b ≠ os0.errnoBlk → mp.blocks b = m.blocks b)
    (c2 : ∀ fld, fld ∈ (["next_in", "avail_in", "state"] : List String) →
      readField? prog.tags mp (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld)
    (hosp : osp = os)
    (hE : ∃ mr, OSLocalEffect m mp os os mr (fun _ => False) (fun _ => False) (fun _ => False) ∧
      ∀ b, TouchesBlock mr b → b = gz)
    (hinvF : ∀ gw : GzWitness, gw.gzBid = gz → GzStateInvBase true true false prog.tags gEnv m gw →
      GzStateInvBase true true false prog.tags gEnv mp gw)
    (hG : ∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "again" →
      readField? prog.tags mp (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld)
    (hposX : readField? prog.tags mp (.ptr gz 0) "gzFile_s" "pos" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "pos") :
    GzwCLI prog gEnv m0 os0 gz flush mm osm mp osp := by
  obtain ⟨hf0, hf5, gwM, gwY, sz, hgM, hgY, hpM, T2, hinY, hibY, hszmm, hsz', h8, hinF, hrel, hpos, hfl, hdir, hrd, hrds⟩ := hli
  obtain ⟨mr, E, htouch⟩ := hE
  subst hosp
  have inv := T2.1.2.2.2.2.2.1
  have hfresh := T2.1.2.2.2.2.2.2.2.1
  have invp := hinvF gwY hgY inv
  have hmode := T2.1.2.2.2.2.2.2.1
  rw [hgY] at hmode
  have hmodep : readIntField? prog.tags mp (.ptr gz 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at hmode ⊢; rw [hG "mode" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hmode
  have hgz_own : gwY.gzBid ∈ gwY.ownedList := by simp [GzWitness.ownedList]
  have T3 := gzw_frozenStep_local (gzw_pre_of_post T2.1) E
    (fun b ht => by rw [htouch b ht, ← hgY]; exact hgz_own) invp (by rw [hgY]; exact hmodep)
    (gzStrmMsgSafe_of_write (by rw [hgY]; exact hmodep))
  have T := gzw_frozenStepPost_trans T2 T3
  have hnd := inv.1
  have hnd' := hnd
  dsimp only [GzWitness.ownedList] at hnd'
  have hZ : ∀ fld, fld ∈ (["next_in", "avail_in", "state"] : List String) →
      readField? prog.tags mp (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld :=
    fun fld h1 => c2 fld h1
  refine ⟨hf0, hf5, gwM, gwY, sz, hgM, hgY, hpM, T, hinY, fun ib hi => ?_, hszmm, ?_, h8, ?_,
    fun nI aI hni hai => ?_, ?_, fun fld hf => ?_, ?_, ?_, ?_⟩
  · have hiY : gwY.in? = some ib := hinY.trans hi
    have hown : ib ∈ gwY.ownedList := by simp [GzWitness.ownedList, hiY]
    have hng : ib ≠ gz := fun e => (List.nodup_cons.mp hnd').1 (by rw [hgY, ← e]; simp [hiY])
    exact (c1 ib hng (hfresh _ hown).2).trans (hibY ib hi)
  · unfold readNatField? at hsz' ⊢; rw [hG "size" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hsz'
  · rw [hG "in" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hinF
  · obtain ⟨nI', aI', hni', hai', hle, heq, hlt⟩ := hrel nI aI hni hai
    refine ⟨nI', aI', by rw [hZ "next_in" (by simp)]; exact hni',
      by unfold readNatField? at hai' ⊢; rw [hZ "avail_in" (by simp)]; exact hai', hle, heq, fun hl => ?_⟩
    obtain ⟨ib, ioff, h1, hib, h2, h3⟩ := hlt hl
    refine ⟨ib, ioff, h1, hib, h2, h3.imp id (gzw_readable_congr2 (bad := fun b => b = gz ∨ b = os0.errnoBlk)
      (fun b hb => c1 b (fun e => hb (Or.inl e)) (fun e => hb (Or.inr e))) (fun b o hp => ?_))⟩
    rw [h2] at hp; cases hp
    rintro (e | e)
    · exact hib.1 e
    · exact hib.2 e
  · unfold readIntField?; rw [hposX]; exact hpos
  · have hne : fld ≠ "again" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
    have hf' := hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl <;>
      (rw [hG _ _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hfl _ hf)
  · unfold readIntField? at hdir ⊢; rw [hG "direct" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hdir
  · exact gzw_rd_transfer hrd (hZ "next_in" (by simp))
      (by unfold readNatField?; rw [hZ "avail_in" (by simp)]) (fun b _ hg he _ _ => c1 b hg he)
  · exact gzw_rds_transfer hrds (hZ "next_in" (by simp)) (by unfold readNatField?; rw [hZ "avail_in" (by simp)])

theorem gzw_cli_flushOut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState} {mp : Mem}
    {osp : OSState}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m os) (hfo : GzCompFlushOut prog gEnv os0 gz m os mp osp) :
    GzwCLI prog gEnv m0 os0 gz flush mm osm mp osp := by
  obtain ⟨c1, c2, _, _, hosp, hE, hinvF, hG, hposX⟩ := hfo
  exact gzw_cli_flushRel hli c1 c2 hosp hE hinvF hG hposX

end Zlib.Proof
