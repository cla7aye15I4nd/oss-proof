import Zlib.Proof.Trees.Flush.Block.StaticPos

/-!
# `_tr_flush_block`: top-level specification (`Zlib.Proof.TreesFlushBlockTopStatic`)

Intermediate top level; superseded by `trFlushBlockSpec` (`Zlib.Proof.TreesFlushBlockFinal2`).
(The `TfbShapeObl` notes below are historical: it is now discharged by `tfb_blShape_of_posW`.) Proved: stages (i)-(ii) for both levels, the `level <= 0` stored arm, and for
`level > 0` the stored arm (`tfb_storedPos`) and the static arm (`tfb_staticPos`), and the tail (vi).

Open hypotheses of `trFlushBlockSpecStatic`:
* `HdrSmallObl` (mathematical, `TreesFlushBlockFrame`).
* `TfbShapeObl` (`TreesFlushBlockStoredPos3`): FROZEN CALLEE-POST GAP. `TreesBlTree.BuildBlTreePost`
  does not re-export the shape facts that its internal `build_tree(s, &s->bl_desc)` establishes
  (`TfbBlShape`: 39 `bl_tree` entries readable, `bl_desc.max_code` @2960, `heap_len ≤ 572`,
  `heap_max ≤ 573`, 16 `bl_count`, 573 `depth`). The post-flush `DeflateStateInv` needs them via
  `TfbTreeRegion`. Discharge by adding `TfbBlShape … m' st` to `BuildBlTreePost`.
* `TfbDynPosObl` (below): the dynamic arm `send_bits(DYN_TREES) ; send_all_trees ; compress_block`.
  Follow `tfb_staticPos` (`TreesFlushBlockStaticPos`): the same entry state at `m4`
  (`tfb_armPre_pos`, `BitStreamHeap.init`), the header via a copy of `tfb_static_send` with literal
  `DYN_TREES = 2`, then `sendAllTreesSpec` and `compressBlockSpec` with the `dyn_ltree` / `dyn_dtree`
  tables (`TreesNearOpt.dynCodeLens_of_buildTree`, `dyn_compress_total_fit`,
  `dyn_compress_prefix_safe'`; `HdrSmallObl` for `litBuf < 384`), and `tfb_armDone_ext` at the end.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof

/-- **Open obligation:** the dynamic arm for `level > 0`. -/
def TfbDynPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb,
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    (bufPtr = .null ∨ ¬ (tfbSL4 storedLen).toNat ≤ olb.toNat) → tfbLenb sl ≠ olb →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
      { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }
      tfbDyn4

theorem tfb_elsePos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hD : TfbDynPosObl h userExt) : TfbElsePosObl h userExt := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb hpre hW hc
  exact tfb_else3_split h userExt _
    (fun _ => tfb_staticPos h userExt m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n
      pblk ol sl stg olb hpre hW)
    (fun hne => hD m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb
      hpre hW hc hne)

/-- **`_tr_flush_block`.** Remaining hypotheses: `HdrSmallObl`, `TfbShapeObl` (frozen
`BuildBlTreePost` gap) and `TfbDynPosObl` (the dynamic arm). -/
noncomputable def trFlushBlockSpecStatic {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : HdrSmallObl) (hD : TfbDynPosObl h userExt) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpecPos h userExt hHdrSmall (tfb_elsePos h userExt hD)

end Zlib.Proof.TreesFlushBlock
