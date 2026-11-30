import Zlib.Proof.Gzwrite.PendExit
import Zlib.Proof.Gzwrite.ErrStrF

/-! # The `write` failure exit of the pending-output loop (`Zlib.Proof.GzwritePendErr`)

`gzw_cli_pend`: the loop invariant at a pending-output loop state (after `x.next += writ` steps and the optional
`state->again = 1`).  `gzw_cl_pendErr`: `GzwCLPendErrHyp`, via the reusable strerror-message `gz_error` step
`gzwF_errStr_step` and `gzw_cl_postM1`.  `gzw_cl_flushC`: `GzwCLFlushHyp` closed. -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

theorem gzw_cli_pend {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState} {m3 m4 : Mem}
    {fd : BitVec IntKind.i32.bits} {ob : BlockId} {o1 o2 : Nat}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m os) (hI : GzPendInvAt prog os0 gz m m3 os fd ob o1 o2)
    (hm4 : m4 = m3 ∨ (MemMutRange m3 m4 gz 76 80 ∧
      readIntField? prog.tags m4 (.ptr gz 0) "gz_state" "again" = some 1)) :
    GzwCLI prog gEnv m0 os0 gz flush mm osm m4 os := by
  obtain ⟨vg, vz, vx, w, ao, oblk, eblk, hsg, _, hvs, hvo, hsZ, hvn, hvao, hao, hsx, hvx, h21, hob, hle1, hobg, hobe,
    hne, hos, heb, _, _, _, _, _, hfr, hnb, hgzF, herrF, hagv, hbyO⟩ := hI
  have F4 : (∀ b, b ≠ gz → b ≠ os0.errnoBlk → m4.blocks b = m.blocks b) ∧ m.nextBlock ≤ m4.nextBlock ∧
      (∀ blk1, m.blocks gz = some blk1 → ∃ blk, m4.blocks gz = some blk ∧ BlockMetaEq blk1 blk ∧
        ∀ i, ¬ (8 ≤ i ∧ i < 16) → ¬ (76 ≤ i ∧ i < 80) → blk.bytes i = blk1.bytes i) ∧
      (∀ blk1, m.blocks os0.errnoBlk = some blk1 → ∃ blk, m4.blocks os0.errnoBlk = some blk ∧ BlockMetaEq blk1 blk ∧
      (BytesConcrete blk1 4 → BytesConcrete blk 4)) ∧
      (∃ v, readIntField? prog.tags m4 (.ptr gz 0) "gz_state" "again" = some v) ∧
      StructAt prog.tags m4 gz 0 gzFileSchema true vx ∧ StructAt prog.tags m4 gz 136 zStreamSchema true vz := by
    rcases hm4 with rfl | ⟨hmut, hag1⟩
    · exact ⟨hfr, hnb, hgzF, herrF, hagv, hsx, hsZ⟩
    · refine ⟨fun b h1 h2 => (hmut.2.1 b h1).trans (hfr b h1 h2), Nat.le_trans hnb hmut.1, fun blk1 hb1 => ?_,
        fun blk1 hb1 => ?_, ⟨1, hag1⟩, hsx.of_memMut_disjoint hmut (Or.inr (by decide)),
        hsZ.of_memMut_disjoint hmut (Or.inl (by decide))⟩
      · obtain ⟨blk, hb, hme, hby⟩ := hgzF blk1 hb1
        obtain ⟨blk2, hb2, hme2, hby2⟩ := hmut.2.2 blk hb
        exact ⟨blk2, hb2, hme.trans hme2, fun i h1 h2 => by rw [hby2 i (by omega), hby i h1 h2]⟩
      · obtain ⟨blk, hb, hme, hc⟩ := herrF blk1 hb1
        exact ⟨blk, by rw [hmut.2.1 _ (Ne.symm hne)]; exact hb, hme, hc⟩
  obtain ⟨hfr4, hnb4, hgzF4, herrF4, hag4, hsx4, hsZ4⟩ := F4
  obtain ⟨gwY, sz, outBid, dw, xOff, outOff, avOut, hgY, inv, _, hsz, h8, _, _, ⟨outBlk, _, _, _, hosz, _⟩,
    hof, _, _, _, hno, hao0, _, hoa, _⟩ := gzw_cli_defl hli
  have hbl0 := block_size_lt_2_63 outBlk
  obtain ⟨gzb, hgzb, _⟩ := inv.2.1
  rw [hgY] at hgzb
  have hlibm : LibGlobalsOk prog gEnv m0 os0 m os := by
    obtain ⟨_, _, _, _, _, _, _, _, T2, _⟩ := hli; exact T2.1.1
  obtain ⟨eb0, heb0, _⟩ := hlibm.2.2.errnoValid
  rw [hlibm.2.2.errnoBlkEq] at heb0
  have hneo : gz ≠ os.errnoBlk := fun e => hne (e.trans hos)
  have E3 := gzw_osLE_of_frame2 (os := os) hnb (fun b h1 h2 => hfr b h1 h2) hgzF herrF (by rw [hgzb]; rfl)
    (by rw [heb0]; rfl) hos
  have E := gzw_osLE_of_frame2 (os := os) hnb4 (fun b h1 h2 => hfr4 b h1 h2) hgzF4 herrF4 (by rw [hgzb]; rfl)
    (by rw [heb0]; rfl) hos
  have hmr2 : ∀ r ∈ [(gz, 8, 16), (gz, 76, 80)], r.1 = gz ∧
      ((8 ≤ r.2.1 ∧ r.2.2 ≤ 16) ∨ (76 ≤ r.2.1 ∧ r.2.2 ≤ 80) ∨ (160 ≤ r.2.1 ∧ r.2.2 ≤ 172)) := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨rfl, Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · exact ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  have Z3 : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m3 (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E3 hgzb hneo id (fun _ => rfl) hf (fun r hr _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (dsimp only; omega))
  have hobe' : ob = outBid := by
    have r1 := structAt_readField?_eq_i hsg rfl (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) hvo
    rw [readField?_gz_of_osLocalEffect h E3 hgzb hneo id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) (fun r hr _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (dsimp only; omega)), hof] at r1
    cases r1; rfl
  subst hobe'
  have hno3 : readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat o1)) :=
    structAt_readField?_eq_i hsZ rfl (by gz_schema_field_tac) hvn
  have hob0 := hfr ob hobg hobe
  have hblo := block_size_lt_2_63 oblk
  have hq1 : o1 = outOff := by
    rw [Z3 "next_out" _ (by gz_schema_field_tac), hno] at hno3
    simp only [Option.some.injEq, Val.ptr.injEq, true_and] at hno3
    exact (gzw_int64_ofNat_inj_lt (by omega) (by omega) hno3).symm
  subst hq1
  have hao3 : readNatField? prog.tags m3 (.ptr gz 136) "z_stream_s" "avail_out" = some ao :=
    gzw_readNat_of_vals hsZ ⟨_, by gz_schema_field_tac⟩ hvao hao
  have hq2 : ao = avOut := by
    unfold readNatField? at hao3 hao0; rw [Z3 "avail_out" _ (by gz_schema_field_tac), hao0] at hao3
    exact (Option.some.inj hao3).symm
  subst hq2
  refine gzw_cli_of_eff h hli E hmr2 hfr4 (fun blk1 hb1 => let ⟨blk2, hb2, hme, _⟩ := hgzF4 blk1 hb1; ⟨blk2, hb2, hme⟩)
    hag4 (fun ob' sz' hof' hsz' => ?_)
  have e : ob' = ob := by rw [hof] at hof'; cases hof'; rfl
  subst e
  have e2 : sz' = sz := by rw [hsz] at hsz'; cases hsz'; rfl
  subst e2
  refine ⟨o2, o1, ao, structAt_readField?_eq_i hsx4 rfl (by gz_schema_field_tac) hvx,
    structAt_readField?_eq_i hsZ4 rfl (by gz_schema_field_tac) hvn,
    gzw_readNat_of_vals hsZ4 ⟨_, by gz_schema_field_tac⟩ hvao hao, h21, by omega, fun blk hb => ?_⟩
  rw [← hob0, hob] at hb; cases hb; exact hbyO

/-- **The `write` failure exit** `gz_error(state, Z_ERRNO, zstrerror()); return -1;` (`GzwCLPendErrHyp`). -/
theorem gzw_cl_pendErr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) : GzwCLPendErrHyp prog gEnv m0 os0 h userExt := by
  intro mE osE gw flush hpre mm osm hE m os hli m3 os3 m4 e sb m' os' fd ob o1 o2 hI3 hos3 hm4 hsp
  subst hos3
  have hli4 := gzw_cli_pend h hli hI3 hm4
  have hli40 := hli4
  obtain ⟨_, _, _, gwY, sz, _, hgY, _, T2, _, _, _, hsz, h8, _⟩ := hli40
  have hP := gzw_pre_of_post T2.1
  have L := gzwF_errStr_step h hP (by rw [hgY]; exact hsz) (by omega) hsp
  obtain ⟨L1, L2⟩ := L
  show (gz_errorCoreSpec h userExt).spec.pre _ _ _ ∧
    ∀ rv2 m'' os'', (gz_errorCoreSpec h userExt).spec.post _ _ _ rv2 m'' os'' → _
  rw [(gz_errorCoreSpec h userExt).pre_eq, (gz_errorCoreSpec h userExt).post_eq]
  rw [hgY] at L1
  refine ⟨L1, fun rv2 m'' os'' hpo2 => ?_⟩
  obtain ⟨nm, F, herr, hG, hS, hX, hB⟩ := L2 rv2 m'' os'' (by rw [hgY]; exact hpo2)
  rw [hgY] at herr hG hS hX
  exact gzw_cl_postM1 hpre hE hli4 hgY T2.1.2.2.2.2.2.1 F rfl herr hG hS
    (fun fld hf => hX fld (by simpa using hf)) (fun b hs h1 h2 h3 h4 => hB b hs (by rw [hgY]; exact h1) h2 h3 h4)

end Zlib.Proof.Gzwrite
