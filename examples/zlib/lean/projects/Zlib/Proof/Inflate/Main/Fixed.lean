import Zlib.Proof.Inflate.Main.TypeStep
import Zlib.Proof.Inflate.Main.Inv

/-!
# `Zlib.Proof.InflateMainFixed` — the `inflate_fixed(state)` Arm of TYPEDO

* `LocalEffect.st_facts`: the shape of a "state block only" `LocalEffect` (inflate_fixed's).
* `IfFrame.step_st_local`, `IfCore.step_st_local`: the core after such an effect.
* `IfStateAt.of_fixed`, `InflateStateInv.of_fixed` / `of_mode_len`: invariant after the call and
  after `state->mode = LEN_` (per-mode table clause from `codeTableValid_of_lenfix` / `_distfix`).
* `IfHasContract`, `vc_call_fixed`: the call `inflate_fixed(state);` against
  `InflateFixedPre` / `FrozenInflateFixedPost`.
* `if_fixed_arm : IfHasContract … → IfTypeFixedArm ctx strict contracts` (proved).
* `IfCtx.ptrShapes : IfPtrShapes ctx` (proved; discharges the `IfPtrShapes` hypothesis of
  `if_leave_of_tail`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

theorem LocalEffect.st_facts {m m' : Mem} {os : OSState} {st : BlockId}
    (heff : LocalEffect m m' os os [] (fun b => b = st) (fun _ => False) (fun _ => False)) :
    (∀ b, (m.blocks b).isSome = true → b ≠ st → m'.blocks b = m.blocks b) ∧
    (∀ blk, m.blocks st = some blk → ∃ blk', m'.blocks st = some blk' ∧ BlockMetaEq blk blk') ∧
    (∀ b blk, m.blocks b = none → m'.blocks b = some blk → blk.kind = .global ∧ blk.perm = .ro) ∧
    m.nextBlock ≤ m'.nextBlock := by
  obtain ⟨hnb, _, hun, hmut, _, hnew⟩ := heff
  have hnt : ∀ b, ¬ TouchesBlock [] b := fun b ⟨r, hr, _⟩ => by cases hr
  refine ⟨fun b hs hne => hun b hs (hnt b) hne (fun h => h), fun blk hb => ?_,
    fun b blk hn hs => ?_, hnb⟩
  · obtain ⟨blk', h1, h2, _⟩ := hmut st blk hb (Or.inr rfl) (fun h => h)
    exact ⟨blk', h1, h2⟩
  · rcases (hnew b blk hn hs).2.2 with h | ⟨h, _⟩
    · exact h
    · exact h.elim

theorem PreservesOutsideRange.congr1 {mI m m' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h : PreservesOutsideRange mI m b off len) (heq : m'.blocks b = m.blocks b) :
    PreservesOutsideRange mI m' b off len :=
  ⟨fun blk0 hb0 => let ⟨blk1, hb1, r⟩ := h.1 blk0 hb0; ⟨blk1, heq.trans hb1, r⟩,
   fun blk0 hb0 => let ⟨blk1, hb1, r⟩ := h.2 blk0 hb0; ⟨blk1, heq.trans hb1, r⟩⟩

theorem IfFrame.step_st_local {ctx : IfCtx} {m m' : Mem} {os : OSState}
    (hf : IfFrame ctx m os)
    (heff : LocalEffect m m' os os [] (fun b => b = ctx.iw.stBid) (fun _ => False) (fun _ => False))
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os) :
    IfFrame ctx m' os := by
  obtain ⟨hun, hmeta, hnew, hnb⟩ := LocalEffect.st_facts heff
  obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1
  have hst_mw : ctx.MayWrite ctx.iw.stBid := Or.inr (Or.inl ctx.st_mem_owned)
  have hsome_of_meta : ∀ b blk, ctx.mIn.blocks b = some blk → PreservesBlockMeta ctx.mIn m b →
      (m.blocks b).isSome = true := fun b blk hb hp => by
    obtain ⟨blk', hb', _⟩ := hp blk hb; rw [hb']; rfl
  refine ⟨hlib', Nat.le_trans hf.next_le hnb, hf.os_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h0 => (hf.errno_rd h0).congr (hun _ hf.errno_some (Ne.symm hf.st_ne_errno))⟩
  · intro x hx hnw
    have hne : x ≠ ctx.iw.stBid := fun h => hnw (h ▸ hst_mw)
    have hm := hf.pres_other x hx hnw
    exact (hun x (by rw [hm]; exact hx) hne).trans hm
  · rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩; cases hinj
    exact PreservesOutsideRange.congr1 hf.sb_range
      (hun _ (hsome_of_meta _ _ hsb0 hf.sb_range.1) ctx.sb_ne_st)
  · intro blk0 hb0
    obtain ⟨blk1, hb1, a1, a2, a3, a4, a5⟩ := hf.st_meta blk0 hb0
    obtain ⟨blk2, hb2, b1, b2, b3, b4, b5⟩ := hmeta blk1 hb1
    exact ⟨blk2, hb2, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩
  · intro ob oo hpos hno
    obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, hdisj⟩ := ctx.out_writable hpos
    rw [hno] at hptr; cases hptr
    have hne : ob ≠ ctx.iw.stBid := fun h => hdisj ob (by simp [hno, PtrBlock]) (Or.inl (h ▸ ctx.st_mem_owned))
    exact PreservesOutsideRange.congr1 (hf.out_range ob oo hpos hno)
      (hun _ (hsome_of_meta _ _ hwb (hf.out_range ob oo hpos hno).1) hne)
  · intro x blk hnone hs
    cases hmx : m.blocks x with
    | none => exact Or.inr (hnew x blk hmx hs)
    | some blk0 =>
      have hne : x ≠ ctx.iw.stBid := fun h => by rw [h, hstb0] at hnone; cases hnone
      rw [hun x (by rw [hmx]; rfl) hne, hmx] at hs; cases hs
      exact hf.new_ok x blk hnone hmx
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    have hne : x ≠ ctx.iw.stBid := fun h => by
      subst h; exact ctx.not_stk_of_mIn (by rw [hstb0]; rfl) hx
    exact ⟨sblk, (hun x (by rw [hsblk]; rfl) hne).trans hsblk, hsk⟩
  · intro x hx
    obtain ⟨⟨hblk0, hm0, _⟩, _, hnown, _⟩ := ctx.hheadBlks x hx
    have hne : x ≠ ctx.iw.stBid := fun h => hnown (h ▸ ctx.st_mem_owned)
    exact (hf.head_meta x hx).trans
      (PreservesBlockMeta.of_blocks_eq (hun x (hsome_of_meta _ _ hm0 (hf.head_meta x hx)) hne))
  · intro x hnone hs
    cases hmx : m.blocks x with
    | none =>
      rcases Option.isSome_iff_exists.mp hs with ⟨blk, hb⟩
      exact Nat.le_trans hf.next_le (heff.2.2.2.2.2 x blk hmx hb).1
    | some _ => exact hf.new_ge x hnone (by rw [hmx]; rfl)

/-- The core after a "state block only" effect (inflate_fixed), given the new flat state. -/
theorem IfCore.step_st_local {ctx : IfCtx} {rv : IfRegs} {sf sf' : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem}
    (hc : IfCore ctx rv sf sv s)
    (heff : LocalEffect s.mem m' s.os s.os [] (fun b => b = ctx.iw.stBid) (fun _ => False) (fun _ => False))
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' s.os)
    (hsa : IfStateAt ctx m' sf') :
    IfCore ctx rv sf' sv { s with mem := m' } := by
  obtain ⟨hun, hmeta, _, _⟩ := LocalEffect.st_facts heff
  obtain ⟨stblk, hstb, hk, hp, hsz, hal, hba⟩ := hc.base.st_meta
  obtain ⟨sblk, hsb, _⟩ := hc.strm_bounds
  have hsb_eq : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hun _ (by rw [hsb]; rfl) ctx.sb_ne_st
  have hforeign : ∀ b, ctx.Foreign b → (s.mem.blocks b).isSome = true →
      m'.blocks b = s.mem.blocks b :=
    fun b hf hs => hun b hs (fun h => hf.1 (h ▸ ctx.st_mem_owned))
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_not_stk : ctx.iw.stBid ∉ ctx.stkBlks := ctx.not_stk_of_mIn (by rw [hstb0]; rfl)
  have hstk : ∀ b ∈ ctx.stkBlks, m'.blocks b = s.mem.blocks b := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hc.frame.stk_kind b hb
    exact hun b (by rw [hblk]; rfl) (fun h => hst_not_stk (h ▸ hb))
  obtain ⟨stblk', hstb', m1, m2, m3, m4, m5⟩ := hmeta stblk hstb
  have hbase : IfBase ctx m' :=
    { st_meta := ⟨stblk', hstb', m4.trans hk, m3.trans hp, by rw [m1]; exact hsz,
        by rw [m2]; exact hal, by rw [m5]; exact hba⟩
      win_ne := hc.base.win_ne
      s_state := (readField?_congr_block _ hsb_eq).trans hc.base.s_state
      s_zalloc := (readField?_congr_block _ hsb_eq).trans hc.base.s_zalloc
      s_zfree := (readField?_congr_block _ hsb_eq).trans hc.base.s_zfree
      s_opaque := by
        obtain ⟨op, hop, hop'⟩ := hc.base.s_opaque
        exact ⟨op, (readField?_congr_block _ hsb_eq).trans hop, hop'⟩
      win_blk := fun wb hw => by
        obtain ⟨h1, h2⟩ := hc.base.win_blk wb hw
        exact ⟨h1, (hun wb (by rw [h2]; exact h1) (hc.base.win_ne wb hw)).trans h2⟩ }
  exact
    { regs_eq := hc.regs_eq
      stack_eq := hc.stack_eq
      frame := hc.frame.step_st_local heff hlib'
      sb_tc := Zlib.Proof.Infback.TypedCell.congr_block hsb_eq hc.sb_tc
      base := hbase
      ret_ty := hc.ret_ty
      len_ty := hc.len_ty
      from_ty := hc.from_ty
      copy_ty := hc.copy_ty
      bits_le := hc.bits_le
      hold_lt := hc.hold_lt
      in_eq := hc.in_eq
      left_le := hc.left_le
      out_le := hc.out_le
      out_lt := hc.out_lt
      in_lt := hc.in_lt
      state_at := hsa
      stk_at := hc.stk_at.congr hstk
      in_buf := hc.in_buf.congr hforeign
      out_buf := hc.out_buf.congr hforeign }


theorem readVal_int_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {k : IntKind}
    {v : Val} (h : Sem.readVal tags m b off (.int k) = some v) : ∃ bv, v = .int k bv := by
  unfold Sem.readVal at h
  dsimp only [CTy.unqual, CTy.intKind?] at h
  cases hb : m.blocks b with
  | none => simp [hb, bind, Option.bind] at h
  | some blk =>
    rw [hb] at h
    cases hal : Mem.isAligned blk off k.align
    · simp [hal, guard, bind, Option.bind] at h
    · cases hrb : m.readBytes b off k.bytes with
      | none => simp [hal, hrb, guard, bind, Option.bind] at h
      | some bs =>
        cases hd : Mem.decodeInt k bs with
        | none => simp [hal, hrb, hd, guard, bind, Option.bind] at h
        | some bv =>
          simp [hal, hrb, hd, guard, bind, Option.bind, pure] at h
          exact ⟨bv, h.symm⟩

/-- `IfStateAt` after `inflate_fixed(state)` (all fields but the four table fields unchanged). -/
theorem IfStateAt.of_fixed {ctx : IfCtx} {m m' : Mem} {sf : IfFields} {lc dc : Val} {lb db : BitVec 32}
    (h : IfStateAt ctx m sf)
    (hfld : ∀ fld, fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld)
    (hlc : readField? ctx.prog.tags m' ctx.st "inflate_state" "lencode" = some lc)
    (hdc : readField? ctx.prog.tags m' ctx.st "inflate_state" "distcode" = some dc)
    (hlb : readField? ctx.prog.tags m' ctx.st "inflate_state" "lenbits" = some (.int .u32 lb))
    (hdb : readField? ctx.prog.tags m' ctx.st "inflate_state" "distbits" = some (.int .u32 db)) :
    IfStateAt ctx m' { sf with lencode := lc, distcode := dc, lenbits := lb, distbits := db } := by
  intro e he
  have he' := he
  simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "strm")).symm.trans ((hfld "strm" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "strm")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "mode")).symm.trans ((hfld "mode" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "mode")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "last")).symm.trans ((hfld "last" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "last")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "wrap")).symm.trans ((hfld "wrap" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "wrap")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "reqwrap")).symm.trans ((hfld "reqwrap" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "reqwrap")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "havedict")).symm.trans ((hfld "havedict" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "havedict")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "flags")).symm.trans ((hfld "flags" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "flags")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "dmax")).symm.trans ((hfld "dmax" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "dmax")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "check")).symm.trans ((hfld "check" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "check")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "total")).symm.trans ((hfld "total" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "total")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "head")).symm.trans ((hfld "head" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "head")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "reqbits")).symm.trans ((hfld "reqbits" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "reqbits")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "wbits")).symm.trans ((hfld "wbits" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "wbits")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "wsize")).symm.trans ((hfld "wsize" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "wsize")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "whave")).symm.trans ((hfld "whave" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "whave")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "wnext")).symm.trans ((hfld "wnext" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "wnext")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "window")).symm.trans ((hfld "window" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "window")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "hold")).symm.trans ((hfld "hold" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "hold")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "bits")).symm.trans ((hfld "bits" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "bits")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "length")).symm.trans ((hfld "length" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "length")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "offset")).symm.trans ((hfld "offset" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "offset")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "extra")).symm.trans ((hfld "extra" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "extra")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "lencode")).symm.trans hlc
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "distcode")).symm.trans hdc
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "lenbits")).symm.trans hlb
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "distbits")).symm.trans hdb
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "ncode")).symm.trans ((hfld "ncode" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "ncode")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "nlen")).symm.trans ((hfld "nlen" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "nlen")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "ndist")).symm.trans ((hfld "ndist" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "ndist")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "have")).symm.trans ((hfld "have" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "have")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "next")).symm.trans ((hfld "next" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "next")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "sane")).symm.trans ((hfld "sane" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "sane")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "back")).symm.trans ((hfld "back" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "back")).trans (h _ he')))
  · exact (readField?_state_eq (ctx := ctx) (m := m') (fld := "was")).symm.trans ((hfld "was" (by decide)).trans ((readField?_state_eq (ctx := ctx) (m := m) (fld := "was")).trans (h _ he')))


theorem IfCtx.lenfix_at (ctx : IfCtx) {m : Mem} {os : OSState} {lfb : BlockId} {lfty : CTy}
    (hlib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os)
    (hlf : ctx.gEnv.lookup "lenfix" = some (lfb, lfty)) :
    lfty = codeConstTy.array (some 512) ∧
      ∃ blk, m.blocks lfb = some blk ∧ blk.kind = .global ∧ blk.perm = .ro := by
  rcases ctx.h.lenfix_prop with ⟨b', blk, hlu', hm0b, hperm, hkind, hsz, _⟩
  rw [hlf] at hlu'; cases hlu'
  have hne_err : lfb ≠ ctx.os0.errnoBlk := fun he => by
    subst he; obtain ⟨eb, heb, hesz, _⟩ := ctx.h.base.errno_blk
    rw [hm0b] at heb; cases heb; omega
  refine ⟨rfl, blk, (hlib.2.2.roGlobals lfb (by rw [hm0b]; rfl) hne_err).trans hm0b, hkind, hperm⟩

theorem IfCtx.distfix_at (ctx : IfCtx) {m : Mem} {os : OSState} {dfb : BlockId} {dfty : CTy}
    (hlib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os)
    (hdf : ctx.gEnv.lookup "distfix" = some (dfb, dfty)) :
    dfty = codeConstTy.array (some 32) ∧
      ∃ blk, m.blocks dfb = some blk ∧ blk.kind = .global ∧ blk.perm = .ro := by
  rcases ctx.h.distfix_prop with ⟨b', blk, hlu', hm0b, hperm, hkind, hsz, _⟩
  rw [hdf] at hlu'; cases hlu'
  have hne_err : dfb ≠ ctx.os0.errnoBlk := fun he => by
    subst he; obtain ⟨eb, heb, hesz, _⟩ := ctx.h.base.errno_blk
    rw [hm0b] at heb; cases heb; omega
  refine ⟨rfl, blk, (hlib.2.2.roGlobals dfb (by rw [hm0b]; rfl) hne_err).trans hm0b, hkind, hperm⟩

/-- `InflateStateInv` after `inflate_fixed(state)` in a mode without a per-mode clause. -/
theorem InflateStateInv.of_fixed {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    {os : OSState} {lfb dfb : BlockId} {lfty dfty : CTy}
    (heff : LocalEffect m m' os os [] (fun b => b = ctx.iw.stBid) (fun _ => False) (fun _ => False))
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os)
    (hsbm : (m.blocks ctx.sb).isSome = true)
    (hfld : ∀ fld, fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld)
    (hlf : ctx.gEnv.lookup "lenfix" = some (lfb, lfty))
    (hdf : ctx.gEnv.lookup "distfix" = some (dfb, dfty))
    (hlc : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "lencode" = some (.ptr lfb 0))
    (hdc : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" = some (.ptr dfb 0))
    (hlb : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some 9)
    (hdb : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "distbits" = some 5)
    (hmd : ∀ mode, readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mode →
      ¬ (16197 ≤ mode ∧ mode ≤ 16205)) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, hmodes⟩
  obtain ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩ := hh
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
  have hsb_ne : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
  obtain ⟨hun, hmeta, _, _⟩ := LocalEffect.st_facts heff
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hun _ hsbm hsb_ne
  have Pf : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun fld {_} _ hd => hfld fld hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun fld {_} _ hd => by unfold readNatField?; rw [hfld fld hd]
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun fld {_} _ hd => by unfold readIntField?; rw [hfld fld hd]
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hnotst_ro : ∀ b blk, m.blocks b = some blk → blk.kind = .global → b ≠ ctx.iw.stBid := by
    intro b blk hb hk he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  obtain ⟨stblk', hstb2, ms, ma, mp, mk, _⟩ := hmeta stblk hstb
  refine ⟨⟨stblk', hstb2, mk.trans hstk, mp.trans hstp, by rw [ms]; exact hstsz, by rw [ma]; exact hstal⟩,
    hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readField?_congr_block _ hsb_eq]; exact hs_st
  · rw [readField?_congr_block _ hsb_eq]; exact hs_za
  · rw [readField?_congr_block _ hsb_eq]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [readField?_congr_block _ hsb_eq]; exact h1, h2⟩
  · rw [Pf "strm" (by zlib_schema_field_tac) (by decide)]; exact hstrm
  · obtain ⟨md0, hmd0, hlo0, hhi0, hl0⟩ := hmode
    exact ⟨md0, by rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd0, hlo0, hhi0,
      fun he => by rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hl0 he⟩
  · rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hlast
  · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (by decide)]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (by decide)]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (by decide)]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (by decide)]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (by decide)]; exact htot
  · rw [Pf "head" (by zlib_schema_field_tac) (by decide)]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, hm_b, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, hm_b, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (by decide)]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (by decide)]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (by decide)]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (by decide)]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (by decide)]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hrwr
    · rw [Pn "mode" (by zlib_schema_field_tac) (by decide)]; exact hmd
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        have hwin_blk : m'.blocks winb = m.blocks winb := by
          rcases hmatch with ⟨_, _, _, wblk0, hmb0, _⟩
          exact hun _ (by rw [hmb0]; rfl) (hdisj winb hw_eq)
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    exact ⟨ho, bi, le, off, ex, 9, 5, nc, nl, nd, hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      hlb,
      hdb,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h10,
      by rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h11,
      by rw [Pi "sane" (by zlib_schema_field_tac) (by decide)]; exact h12, h12b,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h13, h13b, h13c,
      by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h14⟩
  · obtain ⟨ni, hni, hrd⟩ := hnext
    exact ⟨ni, hni, by rw [Pf "next" (by zlib_schema_field_tac) (by decide)]; exact hrd⟩
  · obtain ⟨hlfty, blk_lf, hm_lf, hk_lf, hp_lf⟩ := ctx.lenfix_at hlib' hlf
    obtain ⟨hdfty, blk_df, hm_df, hk_df, hp_df⟩ := ctx.distfix_at hlib' hdf
    subst hlfty hdfty
    exact ⟨_, _, hlc, hdc, Or.inr ⟨lfb, blk_lf, dfb, blk_df, hlf, hm_lf, hk_lf, hp_lf, rfl, hdf,
      hm_df, hk_df, hp_df, rfl⟩⟩
  · intro mode hmd'
    rw [Pn "mode" (by zlib_schema_field_tac) (by decide)] at hmd'
    have hn := hmd mode hmd'
    exact ⟨fun h => absurd ⟨by omega, by omega⟩ hn, fun h => absurd ⟨by omega, by omega⟩ hn,
      fun h => absurd ⟨by omega, by omega⟩ hn⟩

/-- `InflateStateInv` after `state->mode = LEN_;` following `inflate_fixed`. -/
theorem InflateStateInv.of_mode_len {ctx : IfCtx} {m m' : Mem}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.iw.stBid 8 12)
    {os : OSState} {lfb dfb : BlockId}
    (hmode' : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16199)
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os)
    (hlf : ctx.gEnv.lookup "lenfix" = some (lfb, codeConstTy.array (some 512)))
    (hdf : ctx.gEnv.lookup "distfix" = some (dfb, codeConstTy.array (some 32)))
    (hlc : readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "lencode" = some (.ptr lfb 0))
    (hdc : readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" = some (.ptr dfb 0))
    (hlb : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some 9)
    (hdb : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "distbits" = some 5)
    (hwbits : ∀ wbits, readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" = some wbits →
      8 ≤ wbits) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  rcases h with ⟨hh, hdisj, hs_st, hs_za, hs_zf, hs_op, hstrm, hmode, hlast, hwrap, hreqw,
    hhd, hfl, hdm, hck, htot, hhead, hwin, hsc, hnext, hcodes, hmodes⟩
  obtain ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩ := hh
  have hstb' : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := ⟨stblk, hstb, hstsz⟩
  have hsb_ne : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
  have hsb_eq : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ hsb_ne
  have Pf : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ 12 ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_read_pres hmut hstb' hf hd
  have Pn : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ 12 ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readNat_pres hmut hstb' hf hd
  have Pi : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ 12 ≤ fd.off) →
      readIntField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld :=
    fun _ {_} hf hd => ctx.st_readInt_pres hmut hstb' hf hd
  have hsz := stblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have Pv : ∀ (k : Nat) (ty : CTy), 12 ≤ k → k + sizeofTy ctx.prog.tags ty ≤ 8328 →
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat k) ty =
        Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat k) ty := by
    intro k ty hk hk2
    have ho : (Int64.ofNat k).toInt = (k : Int) := int64_ofNat_toInt (by omega)
    exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
      (by rw [ho]; omega) (by rw [ho]; omega)
  have hnotst_ro : ∀ b blk, m.blocks b = some blk → blk.kind = .global → b ≠ ctx.iw.stBid := by
    intro b blk hb hk he; subst he; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  have hstcode : ∀ (p : Val), (p = .ptr ctx.iw.stBid 1384 ∨
      ∃ doff : Nat, p = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) →
      ∀ off, p = .ptr ctx.iw.stBid off → ((12 : Nat) : Int) ≤ off.toInt := by
    intro p hp off hpo
    rcases hp with rfl | ⟨doff, rfl, hdoff⟩
    · cases hpo; decide
    · cases hpo
      rw [int64_ofNat_toInt (by omega)]; omega
  obtain ⟨stblk', hstb2, ⟨ms, ma, mp, mk, _⟩, _⟩ := hmut.2.2 stblk hstb
  refine ⟨⟨stblk', hstb2, mk.trans hstk, mp.trans hstp, by rw [ms]; exact hstsz, by rw [ma]; exact hstal⟩,
    hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readField?_congr_block _ hsb_eq]; exact hs_st
  · rw [readField?_congr_block _ hsb_eq]; exact hs_za
  · rw [readField?_congr_block _ hsb_eq]; exact hs_zf
  · obtain ⟨op, h1, h2⟩ := hs_op
    exact ⟨op, by rw [readField?_congr_block _ hsb_eq]; exact h1, h2⟩
  · rw [Pf "strm" (by zlib_schema_field_tac) (by decide)]; exact hstrm
  · exact ⟨16199, hmode', by decide, by decide, fun he => absurd he (by decide)⟩
  · rw [Pi "last" (by zlib_schema_field_tac) (by decide)]; exact hlast
  · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwrap
  · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hreqw
  · rw [Pi "havedict" (by zlib_schema_field_tac) (by decide)]; exact hhd
  · rw [Pi "flags" (by zlib_schema_field_tac) (by decide)]; exact hfl
  · rw [Pn "dmax" (by zlib_schema_field_tac) (by decide)]; exact hdm
  · rw [Pn "check" (by zlib_schema_field_tac) (by decide)]; exact hck
  · rw [Pn "total" (by zlib_schema_field_tac) (by decide)]; exact htot
  · rw [Pf "head" (by zlib_schema_field_tac) (by decide)]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, hm_b, hmatch⟩
    refine ⟨rb, wb, ws, wh, wn, wr, rwr, 16199,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrb_b, hwb_b, hrw_b, hw_b, fun _ => hwbits wb hwb, ?_⟩
    · rw [Pn "reqbits" (by zlib_schema_field_tac) (by decide)]; exact hrb
    · rw [Pn "wbits" (by zlib_schema_field_tac) (by decide)]; exact hwb
    · rw [Pn "wsize" (by zlib_schema_field_tac) (by decide)]; exact hws
    · rw [Pn "whave" (by zlib_schema_field_tac) (by decide)]; exact hwh
    · rw [Pn "wnext" (by zlib_schema_field_tac) (by decide)]; exact hwn
    · rw [Pi "wrap" (by zlib_schema_field_tac) (by decide)]; exact hwr
    · rw [Pi "reqwrap" (by zlib_schema_field_tac) (by decide)]; exact hrwr
    · exact hmode'
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨h1, h2⟩ := hmatch
        exact ⟨by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact h1, h2⟩
      | some winb =>
        rw [hw_eq] at hmatch
        have hwin_blk : m'.blocks winb = m.blocks winb := hmut.2.1 _ (hdisj winb hw_eq)
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        exact ⟨h1, h2, by rw [Pf "window" (by zlib_schema_field_tac) (by decide)]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    exact ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      by rw [Pn "hold" (by zlib_schema_field_tac) (by decide)]; exact h1,
      by rw [Pn "bits" (by zlib_schema_field_tac) (by decide)]; exact h2, h2b,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3,
      by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact h6,
      by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact h7,
      by rw [Pn "ncode" (by zlib_schema_field_tac) (by decide)]; exact h8,
      by rw [Pn "nlen" (by zlib_schema_field_tac) (by decide)]; exact h9,
      by rw [Pn "ndist" (by zlib_schema_field_tac) (by decide)]; exact h10,
      by rw [Pn "have" (by zlib_schema_field_tac) (by decide)]; exact h11,
      by rw [Pi "sane" (by zlib_schema_field_tac) (by decide)]; exact h12, h12b,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h13, h13b, h13c,
      by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h14⟩
  · obtain ⟨ni, hni, hrd⟩ := hnext
    exact ⟨ni, hni, by rw [Pf "next" (by zlib_schema_field_tac) (by decide)]; exact hrd⟩
  · rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
    refine ⟨lc, dc, by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact hlc, by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdc, ?_⟩
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
        ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
    · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
    · exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
        (hmut.2.1 _ (hnotst_ro _ _ hm_lf hk_lf)).trans hm_lf, hk_lf, hp_lf, rfl, hlu_df,
        (hmut.2.1 _ (hnotst_ro _ _ hm_df hk_df)).trans hm_df, hk_df, hp_df, rfl⟩
  · intro mode hmd
    rw [hmode'] at hmd; cases hmd
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    rcases hsc with ⟨_, _, le, off, ex, lb, db, _, _, _, _, _, bk, ws,
      _, _, _, h3, h4, h5, h6, h7, _, _, _, _, _, _, h13, _, _, h14⟩
    refine ⟨.ptr lfb 0, .ptr dfb 0, 9, 5, le, off, ex, ws, bk,
      by rw [Pf "lencode" (by zlib_schema_field_tac) (by decide)]; exact hlc, by rw [Pf "distcode" (by zlib_schema_field_tac) (by decide)]; exact hdc,
      by rw [Pn "lenbits" (by zlib_schema_field_tac) (by decide)]; exact hlb, by rw [Pn "distbits" (by zlib_schema_field_tac) (by decide)]; exact hdb,
      by rw [Pn "length" (by zlib_schema_field_tac) (by decide)]; exact h3, by rw [Pn "offset" (by zlib_schema_field_tac) (by decide)]; exact h4,
      by rw [Pn "extra" (by zlib_schema_field_tac) (by decide)]; exact h5, by rw [Pn "was" (by zlib_schema_field_tac) (by decide)]; exact h14,
      by rw [Pi "back" (by zlib_schema_field_tac) (by decide)]; exact h13, by decide, by decide,
      ⟨512, codeTableValid_of_lenfix ctx.h hlib'.2.2 hlf, fun h => absurd h (by
        intro he; injection he with _ ho; exact absurd ho (by decide))⟩,
      ⟨32, codeTableValid_of_distfix ctx.h hlib'.2.2 hdf, fun doff hdoff he => by
        injection he with _ ho
        have h1 := congrArg Int64.toInt ho
        rw [int64_ofNat_toInt (by omega)] at h1
        exact absurd h1 (by simp; omega)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩


/-! ## The `inflate_fixed(state)` call -/

/-- A contract-environment entry for `fn` implied by `Pre` / equal to `Post`. -/
def IfHasContract (contracts : ContractEnv) (os : OSState) (fn : FnDef)
    (Pre : Mem → OSState → List Val → Prop)
    (Post : Mem → OSState → List Val → Val → Mem → OSState → Prop) : Prop :=
  ∃ c, contracts fn.name = some c ∧ c.sym = fn.name ∧ c.retTy = fn.retTy ∧
    c.paramTys = fn.params.map (·.ty) ∧ c.variadic = fn.variadic ∧
    (∀ m args, Pre m os args → c.pre m os args) ∧ c.post = Post

theorem if_var_fnProto {ctx : IfCtx} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {rt : CTy} {ptys : List CTy} {va : Bool}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none) (hstk : s.stack.lookup x = none)
    (hng : x ∉ allGlobalVarNames) (hne : x ∉ allEnumConstNames) (hord : x ≠ "order")
    (hproto : ctx.prog.fnProtos x = some (rt, ptys, va))
    (hk : K (.fnPtr x) (.fnPtr rt ptys va) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.var x) K := by
  unfold vcExprR
  rw [hreg, hstk, ifCtx_baseEnv_lookup_none ctx x hord (ctx.h.base.gEnv_lookup_none x hng),
    ctx.h.base.prog_tags_eq, enumConst_none_of_not_mem hne, hproto]
  exact hk

/-- `inflate_fixed(state);` -/
theorem vc_call_fixed {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hcon : IfHasContract contracts ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_fixed
      (InflateFixedPre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateFixedPost ctx.prog ctx.gEnv ctx.m0 ctx.os0))
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ (lfb dfb : BlockId) (lfty dfty : CTy) (lb db : BitVec 32) (m' : Mem),
      ctx.gEnv.lookup "lenfix" = some (lfb, lfty) → ctx.gEnv.lookup "distfix" = some (dfb, dfty) →
      IfCore ctx rv { sf with lencode := .ptr lfb 0, distcode := .ptr dfb 0, lenbits := lb, distbits := db } sv
        { s with mem := m' } →
      LocalEffect s.mem m' s.os s.os [] (fun b => b = ctx.iw.stBid) (fun _ => False) (fun _ => False) →
      LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' s.os →
      (∀ fld, fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
        readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
          readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "lencode" = some (.ptr lfb 0) →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" = some (.ptr dfb 0) →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some 9 →
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "distbits" = some 5 →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.call (.var "inflate_fixed") [.var "state"])) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hos0 : os = ctx.osIn := hc.frame.os_eq
  subst hos0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  have hproto : ctx.prog.fnProtos "inflate_fixed" =
      some (fnDefSig Zlib.Inftrees.inftreesTU_fn_inflate_fixed) :=
    (congrFun ctx.h.base.prog_fnProtos_eq "inflate_fixed").trans prog0_fnProtos_inflate_fixed
  refine if_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  obtain ⟨c, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ := hcon
  try dsimp only [fnDefSig, CTy.unqual]
  have hc_lu' : contracts "inflate_fixed" = some c := hc_lu
  rw [hc_lu']
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys], hc_var.symm, ?_⟩
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  unfold vcCallArgs; rw [vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  try dsimp only [List.nil_append, List.cons_append]
  have hpt' : c.paramTys = [.ptr (.structTy "inflate_state")] := hc_ptys
  have hvar' : c.variadic = false := hc_var
  rw [hpt', hvar']
  have hco : Sem.coerceCallArgs m [.ptr (.structTy "inflate_state")] false
      [(.ptr ctx.iw.stBid 0, infStatePtrTy.decay)] = some [.ptr ctx.iw.stBid 0] := by
    simp [CTy.decay, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, bind, Option.bind]
  rw [hco]
  obtain ⟨stblk, hstb, _, hsperm, hssz, hsal, hsba⟩ := hc.base.st_meta
  have htc : TypedCell ctx.prog.tags m (.ptr ctx.iw.stBid 0) (.structTy "inflate_state") := by
    have hsz_s : sizeofTy ctx.prog.tags (.structTy "inflate_state") = 8328 :=
      (inflateStateLayoutOK_of_init ctx.h).sizeEq
    have hal_s : alignofTy ctx.prog.tags (.structTy "inflate_state") = 8 :=
      (inflateStateLayoutOK_of_init ctx.h).alignEq
    refine ⟨ctx.iw.stBid, 0, stblk, rfl, hstb, hsperm, ?_, ?_⟩
    · rw [hsz_s, inBounds_iff]; refine ⟨by decide, ?_⟩
      have h0 : (0 : Int64).toInt.toNat = 0 := rfl
      rw [h0]; omega
    · rw [hal_s]; unfold Mem.isAligned
      have h0 : (0 : Int64).toInt = 0 := rfl
      rw [h0]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨by decide, by decide⟩, by omega⟩
  refine ⟨hc_pre m _ ⟨hc.frame.libOk, _, _, _, rfl, rfl, htc⟩, fun rv' m' os' hpo => ?_⟩
  rw [hc_post] at hpo
  obtain ⟨⟨_, hos, hlib', p1, b1, o1, hargs1, hp1, _, _, hfld, ⟨lfb, lfty, _, hlf, _, hlc⟩,
    ⟨dfb, dfty, _, hdf, _, hdc⟩, hlb, hdb⟩, p2, b2, o2, hargs2, hp2, heff⟩ := hpo
  simp only [List.cons.injEq, and_true] at hargs1 hargs2
  subst hargs1 hargs2 hos
  cases hp1; cases hp2
  have hshape : ∀ (fld : String) (fd : FieldDesc), inflateStateSchema.field? fld = some fd →
      fd.ty = .int .u32 → ∀ n, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld = some n →
      ∃ bv : BitVec 32, readField? ctx.prog.tags m' ctx.st "inflate_state" fld = some (.int .u32 bv) := by
    intro fld fd hf hty n hn
    have hr := readField?_state_eq (ctx := ctx) (m := m') hf
    rw [hty] at hr
    unfold readNatField? at hn
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl] at hn
    cases hv : readField? ctx.prog.tags m' ctx.st "inflate_state" fld with
    | none => change readField? ctx.prog.tags m' ctx.st "inflate_state" fld = none at hv; simp [hv] at hn
    | some v =>
      rw [hv] at hr
      obtain ⟨bv, rfl⟩ := readVal_int_shape hr.symm
      exact ⟨bv, rfl⟩
  obtain ⟨lb, hlb'⟩ := hshape "lenbits" _ (by zlib_schema_field_tac) rfl 9 hlb
  obtain ⟨db, hdb'⟩ := hshape "distbits" _ (by zlib_schema_field_tac) rfl 5 hdb
  have hsa := IfStateAt.of_fixed (ctx := ctx) hc.state_at hfld hlc hdc hlb' hdb'
  have hc' := IfCore.step_st_local hc heff hlib' hsa
  exact hk lfb dfb lfty dfty lb db m' hlf hdf hc' heff hlib' hfld hlc hdc hlb hdb


/-- The `case 1:` arm of TYPEDO's inner switch, given the `inflate_fixed` contract entry. -/
theorem if_fixed_arm {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hcon : IfHasContract contracts ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_fixed
      (InflateFixedPre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateFixedPost ctx.prog ctx.gEnv ctx.m0 ctx.os0)) :
    IfTypeFixedArm ctx strict contracts := by
  intro rv sf sv s k hc _ hb2 hmd hbrk hgt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ifTypeFixedTgt
  simp only [ifInnerList, List.drop_succ_cons, List.drop_zero]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_call_fixed hcon hc
    (fun lfb dfb lfty dfty lb db m' hlf hdf hc1 heff hlib' hfld hlc hdc hlb hdb => ?_)
  try dsimp only
  obtain ⟨hlfty, _⟩ := ctx.lenfix_at hlib' hlf
  obtain ⟨hdfty, _⟩ := ctx.distfix_at hlib' hdf
  subst hlfty hdfty
  rw [vcStmtListGen_cons_mk]
  refine vc_set_mode_named_mut (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hc1
    (fun s2 hc2 hos2 hr2 hs2 hmut2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  simp only at hr2 hs2 hos2
  subst hr2 hs2 hos2
  try dsimp only
  obtain ⟨hun, _, _, _⟩ := LocalEffect.st_facts heff
  obtain ⟨sblk, hsb, _⟩ := hc.strm_bounds
  have hrange : 16181 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16208 := by
    rcases hmd with h | h <;> rw [h] <;> decide
  -- the fixed-arm outcome relative to the entry memory `m`
  have hout : IfFixedOut ctx m m2 (fixedFields sf (.ptr lfb 0) (.ptr dfb 0) lb db) := by
    refine ⟨rfl, fun hinv => ?_, fun hmsg => ?_, fun b hb hs => ?_⟩
    · have inv1 := InflateStateInv.of_fixed (ctx := ctx) hinv heff hlib' (by rw [hsb]; rfl) hfld hlf hdf
        hlc hdc hlb hdb (fun mode hmode => by
          rw [hc.readNat_mode] at hmode; cases hmode
          rcases hmd with h | h <;> rw [h] <;> decide)
      have hmode1 : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
          some sf.mode.toNat := by
        unfold readNatField?; rw [hfld "mode" (by decide)]; exact hc.readNat_mode
      exact InflateStateInv.of_mode_len (ctx := ctx) inv1 hmut2 (by rw [hc2.readNat_mode]; rfl)
        hc2.frame.libOk hlf hdf hlc hdc hlb hdb
        (fun w hw => InflateStateInv.wbits8 inv1 hmode1 hrange hw)
    · have hsb1 : m'.blocks ctx.sb = m.blocks ctx.sb := hun _ (by rw [hsb]; rfl) ctx.sb_ne_st
      refine IfMsgOk.of_pres hmsg ((hmut2.2.1 _ ctx.sb_ne_st).trans hsb1) (fun b blk hb hk => ?_)
      have hne := hc.glob_ne_st hb hk
      exact (hmut2.2.1 b hne).trans (hun b (by rw [hb]; rfl) hne)
    · exact (hmut2.2.1 b hb).trans (hun b hs hb)
  -- `if (flush == Z_TREES) { DROPBITS(2); goto inf_leave; }`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "flush" = some (.int .i32 ctx.flush, .int .i32) := rfl
  rw [hlu, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32]
  refine ⟨trivial, ?_⟩
  have h6 : (BitVec.ofInt IntKind.i32.bits 6).toInt = 6 := by decide
  rw [h6]
  unfold vcBranch vcTruthy
  try dsimp only
  split
  · rename_i h6c
    have hf6 := h6c
    simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at hf6
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine vc_dropbits_expr (n := 2) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 2) hc2 hb2
      (by decide) (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
      (fun s3 hc3 hm3 ho3 => ?_)
    rcases s3 with ⟨r3, st3, m3, os3⟩
    have hr3 := hc3.regs_eq
    have hs3 := hc3.stack_eq
    simp only at hr3 hs3 hm3 ho3
    subst hr3 hs3 hm3 ho3
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_gotoStmt_mk]
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rfl) (by rfl)]
    exact ⟨rfl, hgt _ _ hc3 rfl hf6 hout ⟨_, _, _, _, rfl⟩⟩
  · refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    exact vcStmtListGen_break_cons (hbrk _ _ hc2 rfl rfl rfl hout ⟨_, _, _, _, rfl⟩)


/-! ## `IfPtrShapes` -/

theorem readVal_ptr_shape' {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {t : CTy}
    {v : Val} (h : Sem.readVal tags m b off (.ptr t) = some v) : v = .null ∨ ∃ pb po, v = .ptr pb po := by
  unfold Sem.readVal at h
  dsimp only [CTy.unqual] at h
  cases hb : m.blocks b with
  | none => simp [hb, bind, Option.bind] at h
  | some blk =>
    rw [hb] at h
    cases hal : Mem.isAligned blk off 8
    · simp [hal, guard, bind, Option.bind] at h
    · cases hrb : m.readBytes b off 8 with
      | none => simp [hal, hrb, guard, bind, Option.bind] at h
      | some bs =>
        cases hd : Mem.decodePtr bs with
        | none => simp [hal, hrb, hd, guard, bind, Option.bind] at h
        | some dp =>
          cases dp with
          | null => simp [hal, hrb, hd, guard, bind, Option.bind, pure] at h; exact Or.inl h.symm
          | ptr pb po => simp [hal, hrb, hd, guard, bind, Option.bind, pure] at h; exact Or.inr ⟨pb, po, h.symm⟩
          | fnPtr _ => simp [hal, hrb, hd, guard, bind, Option.bind, pure] at h

/-- `IfPtrShapes` holds for every context (pointer-typed reads only return `NULL` or pointers). -/
theorem IfCtx.ptrShapes (ctx : IfCtx) : IfPtrShapes ctx := by
  have h1 : readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "next_in" = some ctx.nextIn0 := ctx.hnin
  have h2 : readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "next_out" = some ctx.nextOut0 :=
    ctx.hnout
  rw [readField?_strm_eq (ctx := ctx) (fld := "next_in")] at h1
  rw [readField?_strm_eq (ctx := ctx) (fld := "next_out")] at h2
  exact ⟨readVal_ptr_shape' h1, readVal_ptr_shape' h2⟩

end Zlib.Proof.InflateMain
