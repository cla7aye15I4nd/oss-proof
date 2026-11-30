import Zlib.Proof.Trees.Flush.Block.ArmExt

/-!
# `_tr_flush_block`: `TfbArmPre` for the `level > 0` state (`Zlib.Proof.TreesFlushBlockArmPre`)

`tfb_armPre_pos`: the entry memory `m`, the `data_type` write (`TfbDtEff`), the two `build_tree`
calls and `build_bl_tree` give `TfbArmPre` at `m4`, provided the tree-shape facts `TfbBlShape` hold at
`m4`. These facts (bl tree entries, `bl_desc.max_code`, `heap_len`, `heap_max`, `bl_count`, `depth`)
are established by the internal `build_tree(&s->bl_desc)` and exported by the
`BuildBlTreeShape` conjunct of `TreesBlTree.BuildBlTreePost` (see `tfb_blShape_of_posW`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup

/-- Tree-shape facts after `build_bl_tree` (from `BuildBlTreePost`'s `BuildBlTreeShape`). -/
def TfbBlShape (tags : TypeEnv) (m : Mem) (st : BlockId) : Prop :=
  (∃ blmc, Sem.readVal tags m st 2960 (.int .i32) = some (.int .i32 blmc)) ∧
  (∃ hl, readIntField? tags m (.ptr st 0) "internal_state" "heap_len" = some hl ∧ 0 ≤ hl ∧ hl ≤ 572) ∧
  (∃ hm, readIntField? tags m (.ptr st 0) "internal_state" "heap_max" = some hm ∧ 0 ≤ hm ∧ hm ≤ 573) ∧
  (∀ i < 39, ∃ fc dl : BitVec 16,
    Sem.readVal tags m st (Int64.ofNat (2748 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m st (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
  (∀ i < 16, ∃ bv : BitVec 16,
    Sem.readVal tags m st (Int64.ofNat (2976 + 2 * i)) (.int .u16) = some (.int .u16 bv)) ∧
  (∀ i < 573, ∃ bv : BitVec 8,
    Sem.readVal tags m st (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 bv))

/-- Bytes of `deflate_state` that the three tree-building calls may modify. -/
def TfbStMod (i : Nat) : Prop :=
  (212 ≤ i ∧ i < 2904) ∨ (2912 ≤ i ∧ i < 2916) ∨ (2936 ≤ i ∧ i < 2940) ∨ (2960 ≤ i ∧ i < 2964) ∨
  (2976 ≤ i ∧ i < 5881) ∨ (5912 ≤ i ∧ i < 5928) ∨ 5968 ≤ i

def tfbStModNames : List String :=
  ["dyn_ltree", "dyn_dtree", "bl_tree", "l_desc", "d_desc", "bl_desc", "bl_count", "heap", "heap_len",
   "heap_max", "depth", "opt_len", "static_len"]

theorem tfb_stMod_field_disj {fd : FieldDesc} (hmem : fd ∈ internalStateSchema.fields)
    (hnf : fd.name ∉ tfbStModNames) {j : Nat} (hj : j < fd.sz) : ¬ TfbStMod (fd.off + j) := by
  have hdisj : ∀ f ∈ internalStateSchema.fields, f.name ∉ tfbStModNames →
      (f.off + f.sz ≤ 212 ∨ (5881 ≤ f.off ∧ f.off + f.sz ≤ 5912) ∨ (5928 ≤ f.off ∧ f.off + f.sz ≤ 5968)) := by decide
  have hr := hdisj fd hmem hnf
  unfold TfbStMod
  omega

theorem tfb_post_not_stMod : ∀ fld ∈ tfbPostFields, fld ∉ tfbStModNames := by decide
theorem tfb_core_not_stMod : ∀ fld ∈ tfbCoreFields, fld ∉ tfbStModNames := by decide

theorem tfb_stMod_readField {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m1 m4 : Mem} {st : BlockId} {s1 : Block} {fld : String}
    (hs1 : m1.blocks st = some s1) (hbm : BlkMut m1 m4 st TfbStMod) (hnf : fld ∉ tfbStModNames) :
    readField? prog.tags m4 (.ptr st 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr st 0) "internal_state" fld :=
  hbm.readField?_unchanged (internalStateLayoutOK_of_init h)
    (h.base.prog_tags_eq ▸ internalStateSchemaComplete) hs1
    (fun fd hfd hn j hj => tfb_stMod_field_disj hfd (by rw [hn]; exact hnf) hj)

theorem tfb_le_of_blkMut_range {m m' : Mem} {os : OSState} {sb : BlockId} {lo hi : Nat} {P : Nat → Prop}
    (hbm : BlkMut m m' sb P) (hP : ∀ i, P i → lo ≤ i ∧ i < hi) (hsome : (m.blocks sb).isSome = true) :
    LocalEffect m m' os os [(sb, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) := by
  refine ⟨hbm.nextLe, rfl, fun b _ hnt _ _ => hbm.otherEq b (fun he => hnt ⟨(sb, lo, hi), by simp, he.symm⟩),
    fun b blk hb ht _ => ?_, fun _ hf => hf.elim, fun b blk hn hs => ?_⟩
  · rcases ht with ht | hf
    · have hbs := tfb_touches_single ht; subst hbs
      obtain ⟨s1, hs1, hmeta, hby⟩ := hbm.blkRel blk hb
      refine ⟨s1, hs1, hmeta, fun _ i hin => hby i (fun hp => hin ⟨(b, lo, hi), by simp, rfl, (hP i hp).1, (hP i hp).2⟩)⟩
    · exact hf.elim
  · exfalso
    by_cases he : b = sb
    · subst he; rw [hn] at hsome; cases hsome
    · rw [hbm.otherEq b he, hn] at hs; cases hs

end Zlib.Proof.TreesFlushBlock
