import Zlib.Proof.Inflate.Main.Head.DictRet
import Zlib.Proof.Inflate.Main.PostMem
import Zlib.Proof.Inflate.Main.TableStep

/-!
# `Zlib.Proof.InflateMainHeadDictPost` — the `Z_NEED_DICT` return post (G30)

`hd_dict_post`: `IfCallPostG ctx 2` at `return Z_NEED_DICT;` via the owner's `ifp_post_of`, every
input derived from `HdDictRetPre` except the three that the frozen loop invariant does not carry
(`HdDictGap`): `IfMsgStr` (G29b) and the unchanged output block when nothing was written
(G31 `hout`).  The accumulator clause (`hacc`) now comes from the loop-carried `IfTotals`
(`IfAccOk`, third component). The return code enters only `hR1`..`hR3`, which hold for `2` by evaluation.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- G30: the `Z_NEED_DICT` return post (`IfCallPostG ctx 2`) from the facts at that return. -/
abbrev HdDictPost (ctx : IfCtx) : Prop :=
  ∀ rv sf sv s', HdDictRetPre ctx rv sf sv s' →
    IfCallPostG ctx (.int .i32 (BitVec.ofInt IntKind.i32.bits 2)) s'.exitFn s'.os

/-- The inputs of `ifp_post_of` that the loop invariant does not carry (as in the owner's `hmgap`). -/
abbrev HdDictGap (ctx : IfCtx) : Prop :=
  ∀ rv sf sv s', HdDictRetPre ctx rv sf sv s' →
    IfMsgStr ctx s'.mem ∧
    (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
      s'.mem.blocks b = ctx.mIn.blocks b)

/-- `HdDictGap` holds: `IfMsgC` and `IfOutUnch` are carried by the loop invariant (`IfHead.lf`)
to the `Z_NEED_DICT` return (`HdDictRetPre`). -/
theorem hd_dictGap_holds (ctx : IfCtx) : HdDictGap ctx := by
  intro rv sf sv s' hp
  obtain ⟨s2, hc2, _, _, _, _, _, _, hou, hmc, _⟩ := hp
  refine ⟨hmc, fun b hpos hob hnl => hou ?_ b hpos hob⟩
  have := hc2.left_le; have := hc2.out_le
  omega

theorem hd_dict_post {ctx : IfCtx} (hgap : HdDictGap ctx) : HdDictPost ctx := by
  intro rv sf sv s' hp
  obtain ⟨hstr, hout⟩ := hgap rv sf sv s' hp
  obtain ⟨s2, hc2, hres, hinv2, hmsg2, hhd, hws0, htotP, _, _, hr, hst, ho, lo, hi, hmut, hlo, hhi⟩ := hp
  rcases s' with ⟨r', st', m', o'⟩
  dsimp only at hr hst ho hmut hstr hout htotP ⊢
  subst hr hst ho
  obtain ⟨sblk, hsb, hsp, h0, hsize, _⟩ := hc2.strm_bounds
  have hc' : IfCore ctx rv (restoreFields rv sf) sv { s2 with mem := m' } :=
    hc2.step_sb_mut hmut (by omega) (by omega) (Or.inl (by omega))
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw :=
    InflateStateInv.of_strm_mut hinv2 hmut ⟨sblk, hsb, hsp, h0, hsize⟩ (by omega)
  have hszI : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hmsgP := ctx.strm_field_pres (fld := "msg") (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩)
    hsb h0 hsize hmut (by rw [sizeofTy_ptr]; decide) (Or.inl (by dsimp only; omega))
  have hmsg' : IfMsgOk ctx m' := by
    intro msg0 hm0
    obtain ⟨msg', hrd, hor⟩ := hmsg2 msg0 hm0
    refine ⟨msg', hmsgP.trans hrd, ?_⟩
    rcases hor with h | ⟨b, blk, hb, hin, hbb, hk, hpm⟩
    · exact Or.inl h
    · have h1 : b ≠ ctx.sb := fun he => by subst he; rw [hsb] at hbb; cases hbb; rw [hsp] at hpm; cases hpm
      exact Or.inr ⟨b, blk, hb, hin, (hmut.2.1 b h1).trans hbb, hk, hpm⟩
  have hh : rv.have_ < 2 ^ 32 := Nat.lt_of_le_of_lt hc2.in_buf.1 hc2.in_lt
  have hl : rv.left < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hc2.left_le hc2.out_le) hc2.out_lt
  obtain ⟨h1, h2, h3, h4⟩ := ifp_restored_reads hres hh hl
  have p1 := ctx.strm_field_pres (fld := "next_in")
    (fd := ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩)
    hsb h0 hsize hmut (by rw [sizeofTy_ptr]; decide) (Or.inr (by rw [sizeofTy_ptr]; dsimp only; omega))
  have p2 := ctx.strm_field_pres (fld := "avail_in") (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩)
    hsb h0 hsize hmut (by rw [hszI]; decide) (Or.inr (by rw [hszI]; dsimp only; omega))
  have p3 := ctx.strm_field_pres (fld := "next_out")
    (fd := ⟨"next_out", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    hsb h0 hsize hmut (by rw [sizeofTy_ptr]; decide) (Or.inl (by dsimp only; omega))
  have p4 := ctx.strm_field_pres (fld := "avail_out") (fd := ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
    hsb h0 hsize hmut (by rw [hszI]; decide) (Or.inl (by dsimp only; omega))
  obtain ⟨hti, hto⟩ := ifp_totals_reads htotP
  have hhead : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" := by
    rw [ctx.hhead0, show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
      readField?_state_eq (fd := ⟨"head", 56,
        .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩), ← hhd]
    simpa [Sem.readVal, CTy.unqual, restoreFields] using hc'.state_at.rd_head
  exact ifp_post_of (s := { s2 with mem := m' }) hc'.stack_eq hc'.frame hinv' hmsg' hstr
    (p1.trans h1) (by unfold readNatField? at h2 ⊢; rw [p2]; exact h2) (p3.trans h3)
    (by unfold readNatField? at h4 ⊢; rw [p4]; exact h4) hc'.in_buf hc'.out_buf hti hto htotP.2.2 hhead
    (fun wb hw => PreservesBlockMeta.of_blocks_eq (hc'.base.win_blk wb hw).2) hout
    (fun h => absurd h (by decide)) (fun _ _ _ => Or.inr (Or.inr (Or.inl (by decide))))
    (fun _ _ h => absurd h (by decide))
    (fun _ hw0 => by
      have e : ctx.wsize0 = 0 := by
        have h := ctx.hwsize0; rw [hw0] at h; injection h with h; exact h.symm
      rw [IfStateAt.readNat_u32 hc'.state_at (fld := "wsize") (off := 72)
        (get := fun sf => sf.wsize) (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
      show some (restoreFields rv sf).wsize.toNat = some 0
      rw [show (restoreFields rv sf).wsize = sf.wsize from rfl, hws0, e])

end Zlib.Proof.InflateMain
