import Zlib.Proof.Inflate.Main.Env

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

/-- B4: the current `msg` is the entry one or a fresh read-only global block (the reverse of
`IfMsgOk`, which assumes the entry `msg` readable). -/
def IfMsgRev (ctx : IfCtx) (m : Mem) : Prop :=
  ∀ msg', readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" = some msg' →
    readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "msg" = some msg' ∨
    ∃ b blk, msg' = .ptr b 0 ∧ ctx.mIn.blocks b = none ∧ m.blocks b = some blk ∧
      blk.kind = .global ∧ blk.perm = .ro

theorem IfMsgRev.congr {ctx : IfCtx} {m m' : Mem} (h : IfMsgRev ctx m)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg")
    (hg : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b) : IfMsgRev ctx m' := by
  intro msg' hm
  rw [hrd] at hm
  rcases h msg' hm with h1 | ⟨b, blk, rfl, hin, hb, hk, hp⟩
  · exact Or.inl h1
  · exact Or.inr ⟨b, blk, rfl, hin, (hg b blk hb hk hp).trans hb, hk, hp⟩

/-- G29b / B4 loop clause: the current `msg` is the entry one, or a fresh read-only global block
holding a C string (no assumption on the entry `msg`). -/
def IfMsgC (ctx : IfCtx) (m : Mem) : Prop :=
  ∀ msg', readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" = some msg' →
    readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "msg" = some msg' ∨
    ∃ b blk, msg' = .ptr b 0 ∧ (ctx.mIn.blocks b).isNone = true ∧ m.blocks b = some blk ∧
      blk.kind = .global ∧ blk.perm = .ro ∧ CString m msg'

/-- G29b / B4 (the loop clause `IfMsgC`). -/
def IfMsgStr (ctx : IfCtx) (m' : Mem) : Prop := IfMsgC ctx m'

/-- B4 at a memory: the reverse fact with the C-string fact. -/
theorem IfMsgStr.revC {ctx : IfCtx} {m : Mem} (h : IfMsgStr ctx m) :
    ∀ msg', readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" = some msg' →
      readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "msg" = some msg' ∨
      ∃ b blk, msg' = .ptr b 0 ∧ (ctx.mIn.blocks b).isNone = true ∧ m.blocks b = some blk ∧
        blk.kind = .global ∧ blk.perm = .ro ∧ CString m msg' := h

theorem ifm_post_msg {ctx : IfCtx} {m' : Mem} {os' : OSState} (hf : IfFrame ctx m' os')
    (hmsg : IfMsgOk ctx m') (hstr : IfMsgStr ctx m') : IfPostMsg ctx m' := by
  intro msg0 h0 hpre
  obtain ⟨msg', hrd, _⟩ := hmsg msg0 h0
  refine ⟨msg', hrd, ?_⟩
  rcases hstr msg' hrd with he | ⟨b, blk, rfl, _, hb, hk, hp, hcs⟩
  · rw [h0] at he; cases he
    rcases hpre with rfl | ⟨mb0, mblk0, rfl, hb0, hk0, hp0, hcs⟩
    · exact Or.inl rfl
    · have heq : m'.blocks mb0 = ctx.mIn.blocks mb0 :=
        hf.pres_other mb0 (by rw [hb0]; rfl) (ifm_not_mayWrite_ro hb0 hp0)
      refine Or.inr ⟨mb0, mblk0, rfl, heq.trans hb0, hk0, hp0, ?_⟩
      obtain ⟨b1, off1, len, hp1, hlen⟩ := hcs
      cases hp1
      exact ⟨mb0, 0, len, rfl, by rw [strlenAt_of_blocks_eq heq]; exact hlen⟩
  · exact Or.inr ⟨b, blk, rfl, hb, hk, hp, hcs⟩

/-- G29b loop form (now the B4 clause `IfMsgC`). -/
def IfMsgStrE (ctx : IfCtx) (m : Mem) : Prop := IfMsgC ctx m

theorem IfMsgStrE.toStr {ctx : IfCtx} {m : Mem} (h : IfMsgStrE ctx m) : IfMsgStr ctx m := h

theorem IfMsgStr.toC {ctx : IfCtx} {m : Mem} (h : IfMsgStr ctx m) : IfMsgC ctx m := h

theorem IfMsgStrE.toC {ctx : IfCtx} {m : Mem} (h : IfMsgStrE ctx m) : IfMsgC ctx m := h

/-- At entry. -/
theorem IfMsgC.entry (ctx : IfCtx) : IfMsgC ctx ctx.mIn := fun _ h => Or.inl h

/-- Steps keeping `msg` and the read-only global blocks. -/
theorem IfMsgC.congr {ctx : IfCtx} {m m' : Mem} (h : IfMsgC ctx m)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg")
    (hg : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b) : IfMsgC ctx m' := by
  intro msg' hm
  rw [hrd] at hm
  rcases h msg' hm with h1 | ⟨b, blk, rfl, hin, hb, hk, hp, b1, o1, len, hp1, hl⟩
  · exact Or.inl h1
  · have he := hg b blk hb hk hp
    refine Or.inr ⟨b, blk, rfl, hin, he.trans hb, hk, hp, b1, o1, len, hp1, ?_⟩
    cases hp1; rw [strlenAt_of_blocks_eq he]; exact hl

/-- The `strm->msg = "literal"` store: the new `msg` is a fresh read-only global C string. -/
theorem IfMsgC.of_lit {ctx : IfCtx} {m' : Mem} {b : BlockId} {blk : Block}
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" = some (.ptr b 0))
    (hin : ctx.mIn.blocks b = none) (hb : m'.blocks b = some blk) (hk : blk.kind = .global)
    (hp : blk.perm = .ro) (hcs : CString m' (.ptr b 0)) : IfMsgC ctx m' := by
  intro msg' hm
  rw [hrd] at hm; cases hm
  exact Or.inr ⟨b, blk, rfl, by rw [hin]; rfl, hb, hk, hp, hcs⟩

/-- `IfPostMsg` from `IfMsgOk` and the loop clause. -/
theorem ifm_post_msgC {ctx : IfCtx} {m' : Mem} {os' : OSState} (hf : IfFrame ctx m' os')
    (hmsg : IfMsgOk ctx m') (hstr : IfMsgC ctx m') : IfPostMsg ctx m' := by
  intro msg0 h0 hpre
  obtain ⟨msg', hrd, _⟩ := hmsg msg0 h0
  refine ⟨msg', hrd, ?_⟩
  rcases hstr msg' hrd with he | ⟨b, blk, rfl, _, hb, hk, hp, hcs⟩
  · rw [h0] at he; cases he
    rcases hpre with rfl | ⟨mb0, mblk0, rfl, hb0, hk0, hp0, hcs⟩
    · exact Or.inl rfl
    · have heq : m'.blocks mb0 = ctx.mIn.blocks mb0 :=
        hf.pres_other mb0 (by rw [hb0]; rfl) (ifm_not_mayWrite_ro hb0 hp0)
      refine Or.inr ⟨mb0, mblk0, rfl, heq.trans hb0, hk0, hp0, ?_⟩
      obtain ⟨b1, off1, len, hp1, hlen⟩ := hcs
      cases hp1
      exact ⟨mb0, 0, len, rfl, by rw [strlenAt_of_blocks_eq heq]; exact hlen⟩
  · exact Or.inr ⟨b, blk, rfl, hb, hk, hp, hcs⟩

/-- A block whose bytes are all initialised and contain a `0` has a C string at offset 0. -/
theorem ifm_strlen_of_zero {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hby : ∀ i < blk.size, ∃ u, blk.bytes i = .byte u) (hz : ∃ j < blk.size, blk.bytes j = .byte 0) :
    ∃ len, m.strlenAt b 0 = some len := by
  obtain ⟨j, hj, hj0⟩ := hz
  unfold Mem.strlenAt; rw [hb]
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hg : (0 ≤ (0 : Int64).toInt && decide ((0 : Int64).toInt.toNat ≤ blk.size)) = true := by
    simp [h0]
  dsimp only [bind, Option.bind, pure, Pure.pure, guard]
  have hrec : ∀ rem pos, pos + rem = j → ∃ len, Mem.strlenAt.go blk 0 pos = some len := by
    intro rem
    induction rem with
    | zero =>
      intro pos hsum
      have hpj : pos = j := by omega
      subst hpj
      unfold Mem.strlenAt.go
      simp only [hj, ↓reduceDIte, hj0]
      exact ⟨_, rfl⟩
    | succ r ih =>
      intro pos hsum
      unfold Mem.strlenAt.go
      have hlt : pos < blk.size := by omega
      simp only [hlt, ↓reduceDIte]
      obtain ⟨u, hu⟩ := hby pos hlt
      rw [hu]
      split
      · exact ⟨_, rfl⟩
      · exact ih (pos + 1) (by omega)
      · rename_i _ hne2; exact False.elim (hne2 u rfl)
  simpa [h0, hg] using hrec j 0 (by omega)

theorem IfMsgStrE.congr {ctx : IfCtx} {m m' : Mem} (h : IfMsgStrE ctx m)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg")
    (hg : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b) : IfMsgStrE ctx m' := IfMsgC.congr h hrd hg

end Zlib.Proof.InflateMain
