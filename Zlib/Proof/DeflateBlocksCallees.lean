import Zlib.Proof.DeflateFillWindowClosed
import Zlib.Proof.TreesFlushBlockFinal2
import Zlib.Proof.TreesBundle
import Zlib.Proof.DeflateBlocksFinishW

/-!
# Plugging in the finished callees (`Zlib.Proof.DeflateBlocksCallees`)

`FillWindowSpec2` from `fillWindowSpecStrong`, `TrFlushBlockSpecF` from `trFlushBlockSpec`, and the
closed `deflate_huff` spec.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem fillWindowPost2_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : FillWindowPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FillWindowPost2 prog gEnv m0 os0 m os args rv m_after os') :
    FillWindowPost2 prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨fillWindow_post_drop hslot hp hpo.1, ?_⟩
  obtain ⟨sb, soff, dw, hargs, _, hwin_m, ⟨sblk, hsblk⟩, _, hown_eq, hown_heap, _, _⟩ :=
    fillWindow_pre_post_link hslot hp hpo.1
  obtain ⟨stBid, sb2, soff2, look', ai', e1, e2, e3, e4, e5, e6⟩ := hpo.2
  have hst : dw.stBid = stBid := by
    rw [hargs] at e1; injection e1 with h1; injection h1 with h2
  subst hst
  have hst_mem : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hown_eq _ hst_mem
  obtain ⟨stb, hstb, _⟩ := hown_heap _ hst_mem
  have hst_drop : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs (hslot.not_mem_of_some hstb)
  have r_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwin_m.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  rw [r_strm] at e2
  injection e2 with e7; injection e7 with esb esoff
  subst esb esoff
  have hsb_drop : (dropBlks m_after bs).blocks sb = m_after.blocks sb :=
    dropBlks_blocks_not_mem m_after bs (hslot.not_mem_of_some hsblk)
  exact ⟨dw.stBid, sb, soff, look', ai', e1, (readField?_congr_block _ hst_c).symm.trans r_strm,
    (readNatField?_congr_block _ hst_drop).trans e3, (readNatField?_congr_block _ hsb_drop).trans e4, e5,
    fun fld hf => (readField?_congr_block _ hst_drop).trans ((e6 fld hf).trans (readField?_congr_block _ hst_c))⟩

theorem dbA2_fillPost_m5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : FillWindowPostStrong prog gEnv m0 os0 m os args ret m' os') :
    ∃ stBid sb soff look' availIn', args = [.ptr stBid 0] ∧
      readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some look' ∧
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' ∧
      (262 ≤ look' ∨ availIn' = 0) ∧
      (∀ fld, fld ∈ (["sym_end", "lit_bufsize", "sym_buf", "prev_length", "match_length"] : List String) →
        readField? prog.tags m' (.ptr stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr stBid 0) "internal_state" fld) := by
  obtain ⟨_, stBid, sb, soff, look', availIn', e1, e2, e3, e4, e5, e6⟩ := hp
  refine ⟨stBid, sb, soff, look', availIn', e1, e2, e3, e4, e5, fun fld hf => e6 fld ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `fill_window` against the corrected `FillWindowPost2` used by the block functions. -/
noncomputable def fillWindowSpec2_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FillWindowSpec2 prog gEnv m0 os0 userExt :=
  fwFrozenWeakenPost (fillWindowSpecStrong h userExt)
    (fun _ _ _ _ _ _ _ hpo => ⟨hpo.1, dbA2_fillPost_m5 hpo⟩)
    (fun _ h1 h2 h3 h4 h5 hp hpo => fillWindow_post_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => fillWindowPost2_drop ⟨h1, h2, h3, h4, h5⟩ hp hpo)

/-- `_tr_flush_block` with the frozen field type. -/
noncomputable def trFlushBlockSpecF_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl) :
    TrFlushBlockSpecF prog gEnv m0 os0 userExt :=
  Zlib.Proof.TreesFlushBlock.trFlushBlockSpec h userExt hHdrSmall

/-- `deflate_huff`, closed: only the open `_tr_flush_block` header bound `HdrSmallObl` remains. -/
noncomputable def deflateHuffSpec_closedAll {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateHuffSpec_final h userExt (fillWindowSpec2_closed h userExt) (trFlushBlockSpecF_closed0 h userExt)

end Zlib.Proof
