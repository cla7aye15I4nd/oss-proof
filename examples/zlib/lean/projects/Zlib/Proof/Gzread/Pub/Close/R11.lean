import Zlib.Proof.Gzread.Pub.Close.R10

/-! # `gzclose_r` semantics: the state block across the callee steps (`Zlib.Proof.GzreadPubCloseR11`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The state block stays a heap rw block and its fields below `L` keep their values. -/
def GzrpGzFrame (tags : TypeEnv) (L : Nat) (gz : BlockId) (m m' : Mem) : Prop :=
  HeapRwBlock m' gz 248 8 ∧ ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ L →
    readField? tags m' (.ptr gz 0) "gz_state" fld = readField? tags m (.ptr gz 0) "gz_state" fld

theorem GzrpGzFrame.refl {tags : TypeEnv} {L : Nat} {gz : BlockId} {m : Mem} (hh : HeapRwBlock m gz 248 8) :
    GzrpGzFrame tags L gz m m := ⟨hh, fun _ _ _ _ => rfl⟩

theorem GzrpGzFrame.weaken {tags : TypeEnv} {L L' : Nat} {gz : BlockId} {m m' : Mem} (h : GzrpGzFrame tags L gz m m')
    (hle : L' ≤ L) : GzrpGzFrame tags L' gz m m' :=
  ⟨h.1, fun fld fd hf hl => h.2 fld fd hf (Nat.le_trans hl hle)⟩

/-- One callee step with an `OSLocalEffect` that does not free the state block and mutates it only at or above `L`. -/
theorem GzrpGzFrame.step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {L : Nat} {gz : BlockId} {m m1 m2 : Mem} {os1 os2 : OSState} {mr : List (BlockId × Nat × Nat)} {a f : BlockId → Prop}
    (F : GzrpGzFrame prog.tags L gz m m1) (heff : OSLocalEffect m1 m2 os1 os2 mr (fun _ => False) a f)
    (hne : gz ≠ os1.errnoBlk) (hnf : ¬ f gz) (hse : os1.strerrorBlk = some gz → os2.strerrorBlk = os1.strerrorBlk)
    (hmr : ∀ r ∈ mr, r.1 = gz → L ≤ r.2.1) :
    GzrpGzFrame prog.tags L gz m m2 := by
  obtain ⟨⟨blk, hb, hk, hp, hs, ha⟩, hrd⟩ := F
  have hmeta : ∃ blk', m2.blocks gz = some blk' ∧ BlockMetaEq blk blk' := by
    by_cases ht : TouchesBlock mr gz
    · obtain ⟨blk', hb', hm, _⟩ := heff.2.2.2.2.2.1 gz blk hb hne (Or.inl ht) hnf hse
      exact ⟨blk', hb', hm⟩
    · exact ⟨blk, (heff.2.2.2.2.1 gz (by simp [hb]) ht id hnf hne hse).trans hb, BlockMetaEq.refl blk⟩
  obtain ⟨blk', hb', hm⟩ := hmeta
  refine ⟨⟨blk', hb', hm.2.2.2.1.trans hk, hm.2.2.1.trans hp, hm.1.symm ▸ hs, hm.2.1.symm ▸ ha⟩,
    fun fld fd hf hl => ?_⟩
  rw [readField?_gz_of_osLocalEffect h heff hb hne hnf hse hf (fun r hr hrb => Or.inr (by
    have := hmr r hr hrb; omega))]
  exact hrd fld fd hf hl

/-- A `gz_state` structure view at `m'` with one field whose value is read through the frame. -/
theorem gzrp_structAt_of_frame {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {L : Nat} {gz : BlockId} {m m' : Mem} {pv : Val} {fld : String} {fd : FieldDesc} {v : Val}
    (F : GzrpGzFrame prog.tags L gz m m')
    (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (hf : gzStateSchema.field? fld = some fd) (hl : fd.off + fd.sz ≤ L) (hL : 40 ≤ L)
    (hv : readField? prog.tags m (.ptr gz 0) "gz_state" fld = some v) :
    StructAt prog.tags m' gz 0 gzStateSchema true (FieldVals.empty.set fld v) := by
  have hp' : readField? prog.tags m' (.ptr gz 0) "gz_state" "path" = some pv := by
    rw [F.2 "path" _ (by gz_schema_field_tac) (by simp; omega)]; exact hpath
  have hv' : readField? prog.tags m' (.ptr gz 0) "gz_state" fld = some v := by rw [F.2 fld fd hf hl]; exact hv
  exact (gzState_to_structAt_empty h F.1 hp').withField hf
    (readVal_of_readField?_schema (gzStateLayoutOK_of_init h) rfl hf hv')

end Zlib.Proof.GzreadPub
