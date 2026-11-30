import Zlib.Proof.Inflate.Main.PostFrame
import Zlib.Proof.Inflate.Main.PostRet
import Zlib.Proof.Inflate.Main.Msg
import Zlib.Proof.Inflate.Main.Post

/-!
# `Zlib.Proof.InflateMainPostAsm` — `IfCallPostG` at `return`, assembled conjunct by conjunct

`ifp_post_of`: the full `FrozenInflatePostLG` for a return from a state `s` (memory before the
stack cells are freed) on an `IfFrame` path whose witness is still `ctx.iw` (window unchanged),
from:
* frame / footprint: `ifp_frame`, `ifp_stack`, `ifp_noLeak`, `ifp_localEffect`, `ifp_sb_range`,
  `ifp_libOk`, `ifp_inv_exit` (PostFrame);
* stream buffers: `ifp_in_clauses`, `ifp_out_clauses` (PostRet);
* `msg`: `ifm_post_msg` (Msg) and `ifp_msgFresh` (PostFrame);
* return codes: hypotheses `hR1`..`hR3` (`ifp_ret_clauses` provides them at statement 34).
Remaining named inputs: `hstr` (G29b), `hout` (G31), `hwin`, `hacc`, `hhead`, `hti` / `hto`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifpa_rd {m1 m2 : Mem} {p : Val} {n : Nat} (h : Readable m1 p n)
    (heq : ∀ b off, p = .ptr b off → m2.blocks b = m1.blocks b) : Readable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, (heq b off hp).trans hb, hin, hby⟩

private theorem ifpa_wr {m1 m2 : Mem} {p : Val} {n : Nat} (h : Writable m1 p n)
    (heq : ∀ b off, p = .ptr b off → m2.blocks b = m1.blocks b) : Writable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := h
  exact ⟨b, off, blk, hp, (heq b off hp).trans hb, hperm, hin⟩

private theorem ifpa_some_of_rd {m : Mem} {p : Val} {n : Nat} (h : Readable m p n) :
    ∀ b off, p = .ptr b off → (m.blocks b).isSome = true := by
  obtain ⟨b, off, blk, hp, hb, _⟩ := h
  intro b' off' hp'; rw [hp] at hp'; cases hp'; rw [hb]; rfl

private theorem ifpa_some_of_wr {m : Mem} {p : Val} {n : Nat} (h : Writable m p n) :
    ∀ b off, p = .ptr b off → (m.blocks b).isSome = true := by
  obtain ⟨b, off, blk, hp, hb, _⟩ := h
  intro b' off' hp'; rw [hp] at hp'; cases hp'; rw [hb]; rfl

/-- The post's `msg` clause moves from the memory before `return` to `exitFn` (the message
blocks are global, the freed cells are stack blocks). -/
theorem ifpa_msg_exit {ctx : IfCtx} {s : SymState} {os : OSState} (hst : s.stack = ctx.stkEnv)
    (hf : IfFrame ctx s.mem os) (h : IfPostMsg ctx s.mem) : IfPostMsg ctx s.exitFn := by
  intro msg0 h0 hpre
  obtain ⟨msg', hrd, hor⟩ := h msg0 h0 hpre
  refine ⟨msg', (readField?_congr_block _ (ifp_exit_of_mIn hst hf (ifp_sb_some ctx))).trans hrd, ?_⟩
  rcases hor with h1 | ⟨mb, mblk, rfl, hb, hk, hp, hcs⟩
  · exact Or.inl h1
  · have hns : mb ∉ ctx.stkBlks := by
      intro hm
      obtain ⟨sblk, hsb, hsk⟩ := hf.stk_kind mb hm
      rw [hb] at hsb; cases hsb; rw [hk] at hsk; cases hsk
    have he : s.exitFn.blocks mb = s.mem.blocks mb := by
      rw [ifp_exit_blocks hst hf.stk_kind mb]; simp only [hns, ↓reduceIte]
    refine Or.inr ⟨mb, mblk, rfl, he.trans hb, hk, hp, ?_⟩
    obtain ⟨b1, off1, len, hp1, hlen⟩ := hcs
    cases hp1
    exact ⟨mb, 0, len, rfl, by rw [strlenAt_of_blocks_eq he]; exact hlen⟩

theorem ifp_post_of {ctx : IfCtx} {s : SymState} {os : OSState} {have_ left : Nat}
    {next put : Val} {r' : BitVec 32}
    (hst : s.stack = ctx.stkEnv) (hf : IfFrame ctx s.mem os)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (hmsg : IfMsgOk ctx s.mem) (hstr : IfMsgStr ctx s.mem)
    (hrni : readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "next_in" = some next)
    (hrai : readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "avail_in" = some have_)
    (hrno : readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "next_out" = some put)
    (hrao : readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "avail_out" = some left)
    (hib : IfInBuf ctx s.mem have_ next) (hob : IfOutBuf ctx s.mem left put)
    (hti : ∃ ti, readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "total_in" = some ti)
    (hto : ∃ to_, readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "total_out" = some to_)
    (hacc : StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
      StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm)
    (hhead : readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hwin : ∀ wb, ctx.iw.win? = some wb → PreservesBlockMeta ctx.mIn s.mem wb)
    (hout : ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ left < ctx.availOut0 →
      s.mem.blocks b = ctx.mIn.blocks b)
    (hR1 : r'.toInt = 0 → have_ < ctx.availIn0 ∨ left < ctx.availOut0)
    (hR2 : ctx.flush.toInt = 0 → ctx.availIn0 > 0 → ctx.availOut0 > 0 →
      r'.toInt = 0 ∨ r'.toInt = 1 ∨ r'.toInt = 2 ∨ r'.toInt = -2 ∨ r'.toInt = -3 ∨ r'.toInt = -4)
    (hR3 : ctx.mode0 = 16180 → ctx.bits0 = 0 → r'.toInt = 1 → have_ < ctx.availIn0)
    (hws : left = ctx.availOut0 →
      readNatField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0 →
      readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0) :
    IfCallPostG ctx (.int .i32 r') s.exitFn os := by
  have hos : os = ctx.osIn := hf.os_eq
  subst hos
  have hsbS := ifp_sb_some ctx
  have hsbE : s.exitFn.blocks ctx.sb = s.mem.blocks ctx.sb := ifp_exit_of_mIn hst hf hsbS
  have Fs : ∀ fld, readField? ctx.prog.tags s.exitFn ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld := fun _ => readField?_congr_block _ hsbE
  have Ns : ∀ fld, readNatField? ctx.prog.tags s.exitFn ctx.strm "z_stream_s" fld =
      readNatField? ctx.prog.tags s.mem ctx.strm "z_stream_s" fld :=
    fun _ => readNatField?_congr_block _ hsbE
  obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1
  have hstE : s.exitFn.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid :=
    ifp_exit_of_mIn hst hf (by rw [hstb0]; rfl)
  have hexIn : ∀ b, (ctx.mIn.blocks b).isSome = true → s.exitFn.blocks b = s.mem.blocks b :=
    fun b hb => ifp_exit_of_mIn hst hf hb
  -- buffers
  obtain ⟨hinle, hineq, hinlt⟩ := ifp_in_clauses hib
  obtain ⟨houtle, houteq, houtlt⟩ := ifp_out_clauses hob hf
  have hinlt' : have_ < ctx.availIn0 → ∃ ib ioff, ctx.nextIn0 = .ptr ib ioff ∧
      next = .ptr ib (Int64.ofInt (ioff.toInt + (ctx.availIn0 - have_))) ∧
      (have_ = 0 ∨ Readable s.exitFn next have_) := by
    intro hlt
    obtain ⟨ib, ioff, h0, h1, h2⟩ := hinlt hlt
    have hrdIn : Readable ctx.mIn ctx.nextIn0 ctx.availIn0 :=
      (ctx.hin_buf.resolve_left (by omega)).1
    have hib_some : (ctx.mIn.blocks ib).isSome = true := ifpa_some_of_rd hrdIn ib ioff h0
    refine ⟨ib, ioff, h0, h1, ?_⟩
    rcases h2 with h | h
    · exact Or.inl h
    · refine Or.inr (ifpa_rd h fun b off hp => ?_)
      rw [h1] at hp; cases hp; exact hexIn _ hib_some
  have houtlt' : left < ctx.availOut0 → ∃ ob ooff, ctx.nextOut0 = .ptr ob ooff ∧
      put = .ptr ob (Int64.ofInt (ooff.toInt + (ctx.availOut0 - left))) ∧
      Readable s.exitFn ctx.nextOut0 (ctx.availOut0 - left) ∧
      PreservesOutsideRange ctx.mIn s.exitFn ob ooff ctx.availOut0 ∧
      (left = 0 ∨ Writable s.exitFn put left) := by
    intro hlt
    obtain ⟨ob, ooff, h0, h1, h2, h3, h4⟩ := houtlt hlt
    have hwIn : Writable ctx.mIn ctx.nextOut0 ctx.availOut0 :=
      (ctx.out_writable (by omega)).1
    have hob_some : (ctx.mIn.blocks ob).isSome = true := ifpa_some_of_wr hwIn ob ooff h0
    have he := hexIn _ hob_some
    refine ⟨ob, ooff, h0, h1, ifpa_rd h2 fun b off hp => ?_, PreservesOutsideRange.congr1 h3 he, ?_⟩
    · rw [h0] at hp; cases hp; exact he
    · rcases h4 with h | h
      · exact Or.inl h
      · refine Or.inr (ifpa_wr h fun b off hp => ?_)
        rw [h1] at hp; cases hp; exact he
  refine ⟨⟨⟨rfl, ifp_libOk hst hf, ctx.strm, ctx.flush, r', rfl, rfl, Or.inr ?_⟩, ?_⟩,
    ifp_msgFresh hst hf hstr.revC⟩
  · refine ⟨ctx.sb, ctx.soff, ctx.iw, ctx.iw, ctx.nextIn0, next, ctx.nextOut0, put,
      ctx.availIn0, have_, ctx.availOut0, left, rfl, ctx.hinv0,
      ifp_inv_exit hst hf.stk_kind hinv, ?_, ?_, ?_, ?_, rfl, Or.inl rfl,
      ctx.hnin, ctx.hain, ctx.hnout, ctx.haout,
      (Fs _).trans hrni, (Ns _).trans hrai, (Fs _).trans hrno, (Ns _).trans hrao,
      hinle, houtle, hineq, hinlt', houteq, houtlt', hR1, hR2, ?_, ?_,
      ifp_sb_range hst hf, ifp_frame hst hf (fun _ h => h) hout, ifp_stack hst hf hout,
      ⟨ifp_noLeak _ hst hf, fun hl hw0 => by rw [readNatField?_congr_block _ hstE]; exact hws hl hw0⟩⟩
    · obtain ⟨ti, h⟩ := hti; exact ⟨ti, (Ns _).trans h⟩
    · obtain ⟨to_, h⟩ := hto; exact ⟨to_, (Ns _).trans h⟩
    · intro h0
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hacc h0
      refine ⟨⟨a, (Ns _).trans ha⟩, ⟨b, (Ns _).trans hb⟩, ⟨c, (Ns _).trans hc⟩, ⟨d, ?_⟩⟩
      unfold readIntField? at hd ⊢
      rw [Fs]; exact hd
    · rw [readField?_congr_block _ hstE]; exact hhead
    · intro hm hb hr
      rw [ctx.hmode0] at hm
      rw [ctx.hbits0] at hb
      exact hR3 (Option.some.inj hm) (Option.some.inj hb) hr
    · exact ifpa_msg_exit hst hf (ifm_post_msg hf hmsg hstr)
  · refine ⟨ctx.strm, [], ifPostMb ctx left, fun _ => False, rfl, ifp_localEffect hst hf hwin hout,
      fun h => by simp [IfCtx.strm] at h, ?_, fun h0 => (hf.errno_rd h0).congr (hexIn _ (by obtain ⟨eblk, heb, _⟩ := ctx.hlib0.2.2.errnoValid; rw [heb]; rfl))⟩
    intro sb soff iw nextOut availOut availOut' hp hiw hno hao hao'
    have hp' : Val.ptr ctx.sb ctx.soff = .ptr sb soff := hp
    cases hp'
    have hiweq : iw = ctx.iw := InflateStateInv.wit_eq hiw ctx.hinv0
    subst hiweq
    have e1 : some ctx.nextOut0 = some nextOut :=
      (ctx.hnout : readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "next_out" = _).symm.trans hno
    have e2 : some ctx.availOut0 = some availOut :=
      (ctx.haout : readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "avail_out" = _).symm.trans hao
    have e3 : some left = some availOut' := hrao.symm.trans ((Ns _).symm.trans hao')
    cases e1; cases e2; cases e3
    refine ⟨fun b hb => ?_, fun b h => h.elim⟩
    rcases hb with h | h
    · exact absurd h (touchesBlock_nil b)
    rcases h with rfl | ho | h3 | hhd
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ho)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (ifp_head_allowed hhd)))

end Zlib.Proof.InflateMain
