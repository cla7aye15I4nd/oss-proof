import Zlib.Proof.InflateMainEnv

/-!
# `Zlib.Proof.InflateMainMsg` — the post's `strm->msg` clause (G29)

`InflatePostG` demands: if `msg` at entry is `NULL` or `ptr mb0 0` into a global read-only
block that is a C string at entry, then `msg` at exit is `NULL` or `ptr mb' 0` into a global
read-only block that is a C string at exit.

* unchanged `msg`: the precondition's `CString` survives because a global read-only block of the
  entry memory is never in `MayWrite` (`ifm_not_mayWrite_ro`), so `IfFrame.pres_other` keeps it;
* fresh literal: `IfMsgOk` records the block (fresh, global, read-only) but not its bytes, so the
  `CString` fact is the hypothesis `hstr` of `ifm_post_msg` (G29b).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- A read-only block of the entry memory is not in this call's write footprint. -/
theorem ifm_not_mayWrite_ro {ctx : IfCtx} {b : BlockId} {blk : Block}
    (hb : ctx.mIn.blocks b = some blk) (hp : blk.perm = .ro) : ¬ ctx.MayWrite b := by
  rintro (rfl | hown | ⟨hpos, hob⟩ | hstk | hhd)
  · rcases ctx.htc0 with ⟨_, _, sblk, hinj, hsb0, hperm, _⟩
    cases hinj; rw [hsb0] at hb; cases hb; rw [hperm] at hp; cases hp
  · obtain ⟨blk', hb', _, hp'⟩ := ctx.hinv0.owned_heap b hown
    rw [hb] at hb'; cases hb'; rw [hp'] at hp; cases hp
  · obtain ⟨⟨_, _, wblk, hptr, hwb, hwperm, _⟩, _⟩ := ctx.out_writable hpos
    simp only [IfCtx.outBlk?, hptr, PtrBlock, Option.some.injEq] at hob
    subst hob; rw [hb] at hwb; cases hwb; rw [hwperm] at hp; cases hp
  · exact ctx.not_stk_of_mIn (by rw [hb]; rfl) hstk
  · obtain ⟨⟨blk', hb', hp'⟩, _⟩ := ctx.hheadBlks b hhd
    rw [hb] at hb'; cases hb'; rw [hp'] at hp; cases hp

/-- The `msg` clause of `InflatePostG` for this call. -/
def IfPostMsg (ctx : IfCtx) (m' : Mem) : Prop :=
  ∀ msg0, readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "msg" = some msg0 →
    (msg0 = .null ∨ ∃ mb0 mblk0, msg0 = .ptr mb0 0 ∧ ctx.mIn.blocks mb0 = some mblk0 ∧
      mblk0.kind = .global ∧ mblk0.perm = .ro ∧ CString ctx.mIn msg0) →
    ∃ msg', readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" = some msg' ∧
      (msg' = .null ∨ ∃ mb' mblk', msg' = .ptr mb' 0 ∧ m'.blocks mb' = some mblk' ∧
        mblk'.kind = .global ∧ mblk'.perm = .ro ∧ CString m' msg')

/-- G29b: the `CString` fact for a fresh `msg` literal (not recorded by `IfMsgOk`). -/
def IfMsgStr (ctx : IfCtx) (m' : Mem) : Prop :=
  ∀ b blk, readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" = some (.ptr b 0) →
    ctx.mIn.blocks b = none → m'.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
    CString m' (.ptr b 0)

theorem ifm_post_msg {ctx : IfCtx} {m' : Mem} {os' : OSState} (hf : IfFrame ctx m' os')
    (hmsg : IfMsgOk ctx m') (hstr : IfMsgStr ctx m') : IfPostMsg ctx m' := by
  intro msg0 h0 hpre
  obtain ⟨msg', hrd, hor⟩ := hmsg msg0 h0
  refine ⟨msg', hrd, ?_⟩
  rcases hor with rfl | ⟨b, blk, rfl, hin, hb, hk, hp⟩
  · rcases hpre with rfl | ⟨mb0, mblk0, rfl, hb0, hk0, hp0, hcs⟩
    · exact Or.inl rfl
    · have heq : m'.blocks mb0 = ctx.mIn.blocks mb0 :=
        hf.pres_other mb0 (by rw [hb0]; rfl) (ifm_not_mayWrite_ro hb0 hp0)
      refine Or.inr ⟨mb0, mblk0, rfl, heq.trans hb0, hk0, hp0, ?_⟩
      obtain ⟨b1, off1, len, hp1, hlen⟩ := hcs
      cases hp1
      exact ⟨mb0, 0, len, rfl, by rw [strlenAt_of_blocks_eq heq]; exact hlen⟩
  · exact Or.inr ⟨b, blk, rfl, hb, hk, hp, hstr b blk hrd hin hb hk hp⟩

/-- G29b with existence: the fresh `msg` block is a read-only global C string (transportable along
any step that keeps the read-only global blocks). -/
def IfMsgStrE (ctx : IfCtx) (m : Mem) : Prop :=
  ∀ b, readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" = some (.ptr b 0) →
    ctx.mIn.blocks b = none →
    ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ CString m (.ptr b 0)

theorem IfMsgStrE.toStr {ctx : IfCtx} {m : Mem} (h : IfMsgStrE ctx m) : IfMsgStr ctx m := by
  intro b _ hrd hin _ _ _
  obtain ⟨_, _, _, _, hc⟩ := h b hrd hin
  exact hc

theorem IfMsgStrE.congr {ctx : IfCtx} {m m' : Mem} (h : IfMsgStrE ctx m)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg")
    (hg : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b) : IfMsgStrE ctx m' := by
  intro b hr hin
  rw [hrd] at hr
  obtain ⟨blk, hb, hk, hp, b1, o1, len, hp1, hl⟩ := h b hr hin
  have he := hg b blk hb hk hp
  refine ⟨blk, he.trans hb, hk, hp, b1, o1, len, hp1, ?_⟩
  cases hp1; rw [strlenAt_of_blocks_eq he]; exact hl

end Zlib.Proof.InflateMain
