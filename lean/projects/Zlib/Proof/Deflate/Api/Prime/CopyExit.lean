import Zlib.Proof.Deflate.Api.Prime.CopyIter

/-!
# `deflatePrime` segment (b), `s->pending_out = s->pending_buf;` after the copy loop
(`Zlib.Proof.DeflateApiPrimeCopyExit`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- `DeflateRestSlack` survives a byte-range write of the `internal_state` block that misses the
six fields it reads. -/
theorem restSlack_of_memMutRange {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {lo hi : Nat}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hmut : MemMutRange m m' dw.stBid lo hi) (hs0 : ∃ s0, m.blocks dw.stBid = some s0)
    (hdisj : ∀ fd ∈ internalStateSchema.fields, fd.name ∈ restSlackFields →
      fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off)
    (h : DeflateRestSlack tags m dw) : DeflateRestSlack tags m' dw := by
  obtain ⟨s0, hs0⟩ := hs0
  have hbm : Zlib.Proof.TreesBuild.BlkMut m m' dw.stBid (fun i => lo ≤ i ∧ i < hi) :=
    ⟨hmut.1, hmut.2.1, fun s hs => by
      obtain ⟨b', h', hm, hb⟩ := hmut.2.2 s hs
      exact ⟨b', h', hm, fun i hi' => hb i (by omega)⟩⟩
  refine DeflateRestSlack.of_fields (fun fld hf => hbm.readField?_unchanged hok hcomp hs0
    (fun fd hfd hn j hj => ?_)) h
  have := hdisj fd hfd (hn ▸ hf)
  omega

/-- Remaining piece: `DeflateStateInv` after the in-place copy of `pending_buf` and the
`pending_out` reset. -/
def PrimeCopyPostInv (prog : Prog) (gEnv : Env) : Prop :=
  ∀ (mc mm m2 : Mem) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (po pend : Nat) (pblk blk1 : Block),
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat po)) → po < 2 ^ 63 →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend →
    mc.blocks dw.pbufBid = some pblk →
    mm.nextBlock = mc.nextBlock → (∀ b, b ≠ dw.pbufBid → mm.blocks b = mc.blocks b) →
    mm.blocks dw.pbufBid = some blk1 → BlockMetaEq pblk blk1 →
    (∀ i, blk1.bytes i = if i < pend then pblk.bytes (po + i) else pblk.bytes i) →
    MemMutRange mm m2 dw.stBid 32 40 →
    readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) →
    DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw ∧
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0

theorem localEffect_two_blocks {m m' : Mem} {os : OSState} {x1 x2 : BlockId}
    (hnb : m.nextBlock ≤ m'.nextBlock)
    (hoth : ∀ b, b ≠ x1 → b ≠ x2 → m'.blocks b = m.blocks b)
    (h1 : ∀ blk, m.blocks x1 = some blk → ∃ blk', m'.blocks x1 = some blk' ∧ BlockMetaEq blk blk')
    (h2 : ∀ blk, m.blocks x2 = some blk → ∃ blk', m'.blocks x2 = some blk' ∧ BlockMetaEq blk blk')
    (hs1 : (m.blocks x1).isSome = true) (hs2 : (m.blocks x2).isSome = true) :
    LocalEffect m m' os os [] (fun b => b = x1 ∨ b = x2) (fun _ => False) (fun _ => False) := by
  refine ⟨hnb, rfl, fun b _ _ hmb _ => hoth b (fun e => hmb (Or.inl e)) (fun e => hmb (Or.inr e)),
    fun b blk hb hmb _ => ?_, fun b hf => False.elim hf, fun b blk hn hs => ?_⟩
  · rcases hmb with ht | hm
    · exact False.elim (touchesBlock_nil b ht)
    · rcases hm with rfl | rfl
      · obtain ⟨blk', h', hm'⟩ := h1 blk hb; exact ⟨blk', h', hm', fun hc => False.elim (hc (Or.inl rfl))⟩
      · obtain ⟨blk', h', hm'⟩ := h2 blk hb; exact ⟨blk', h', hm', fun hc => False.elim (hc (Or.inr rfl))⟩
  · have hb1 : b ≠ x1 := fun e => by subst e; simp [hn] at hs1
    have hb2 : b ≠ x2 := fun e => by subst e; simp [hn] at hs2
    rw [hoth b hb1 hb2, hn] at hs; cases hs

set_option maxHeartbeats 12000000 in
theorem primeCopyExitSeg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hpi : PrimeCopyPostInv prog gEnv) :
    PrimeCopyExitSeg h userExt := by
  intro K' mc os sb soff dw bits value po pend pblk blk1 mm nv hlib hdw hsb hsn hpo hpo63 hpend hpblk hnext hother hblk1
    hmeta hbytes1 hK'
  have hok_d := internalStateLayoutOK_of_init h
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po', pd, sn, se, ol, sl, mt, bb, bvi, bu, pblk',
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hnd := hdw.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hst_ne : dw.stBid ≠ dw.pbufBid := hnd.1.2.2.2
  obtain ⟨biBuf, pblk2, hne, hs0, _, _, _, _, _, _, _, _, _, _⟩ :=
    deflateCore_bitStream_setup h hdw.1 r5 (readNatField?_of_readIntField?_nonneg_pr r13 k7) r2
  have hsm := hs0.of_blocks_eq (hother dw.stBid hst_ne)
  have r3m : readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending_buf" = some (.ptr dw.pbufBid 0) :=
    (readField?_congr_block prog.tags (hother dw.stBid hst_ne)).trans r3
  rw [show [prWriteAnn] = [AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "pending_out")
      ((CExpr.var "s").arrow "pending_buf"))] from rfl, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl (by decide) List.not_mem_nil rfl rfl hsm fd_pending_out
    (by decide) ?_
  bz_steps
  bz_rd
  bz_steps
  refine hsm.vc_write_match fd_pending_out (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .ptr dw.pbufBid 0) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m2 _ hs2 hmut2 => ?_⟩
  have hmut2' : MemMutRange mm m2 dw.stBid 32 40 := by simpa [bv_toInt_zero] using hmut2
  have hpo2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) :=
    hs2.readField?_eq rfl fd_pending_out (by vc_field_vals_tac)
  obtain ⟨hinv2, hsn2⟩ := hpi mc mm m2 sb soff dw po pend pblk blk1 hdw hsb hsn hpo hpo63 hpend hpblk hnext hother hblk1
    hmeta hbytes1 hmut2' hpo2
  obtain ⟨stblk, hstb, _⟩ := hdw.1.2.1
  have heff2 : LocalEffect mc m2 os os [] (fun b => b = dw.pbufBid ∨ b = dw.stBid) (fun _ => False) (fun _ => False) := by
    refine localEffect_two_blocks (hnext ▸ hmut2'.1) (fun b h1 h2 => (hmut2'.2.1 b h2).trans (hother b h1))
      (fun blk hb => ?_) (fun blk hb => ?_) (by simp [hpblk]) (by simp [hstb])
    · rw [hpblk] at hb; cases hb
      exact ⟨blk1, (hmut2'.2.1 _ (Ne.symm hst_ne)).trans hblk1, hmeta⟩
    · obtain ⟨blk', h', hm', _⟩ := hmut2'.2.2 blk ((hother dw.stBid hst_ne).trans hb)
      exact ⟨blk', h', hm'⟩
  have heff : LocalEffect mc m2 os os [] (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False) :=
    heff2.mono (fun _ _ h => h) (fun _ h => h)
      (fun x hx => by rcases hx with rfl | rfl <;> simp [DeflateWitness.ownedList]) (fun _ h => h)
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := by
    refine LocalEffect.to_libGlobalsOk hlib heff (fun x hm0x hne => ⟨fun ht => touchesBlock_nil x ht, fun hx => ?_, id⟩)
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlib.2.1.1 x blk0 hblk0 hne
    have hinit := (hlib.2.2.roGlobals x hm0x hne).trans hblk0
    obtain ⟨blk, hb, _, hp⟩ := DeflateStateInv.owned_heap hdw x hx
    rw [hinit] at hb; cases hb
    rw [hp] at hro0; exact absurd hro0.1 (by decide)
  have hslk : DeflateRestSlack prog.tags mc dw → DeflateRestSlack prog.tags m2 dw := fun hs =>
    restSlack_of_memMutRange (internalStateLayoutOK_of_init h) (internalStateSchemaComplete_of_init h)
      hmut2' ⟨stblk, (hother dw.stBid hst_ne).trans hstb⟩ (by decide)
      (hs.congr_block (hother dw.stBid hst_ne))
  exact hK' _ rfl rfl rfl rfl hlib2 ⟨hinv2, hpo2, hsn2, Or.inr ⟨sb, soff, dw, rfl, hdw, hinv2, heff, hslk⟩⟩

/-- `ContractSafe` for `deflatePrime`, given the invariant transfer `PrimeCopyPostInv`. -/
theorem deflatePrime_safe_of_postInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hpi : PrimeCopyPostInv prog gEnv) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_exit h (primeCopyExitSeg_of h userExt hpi)

end Zlib.Proof.DeflateApi
