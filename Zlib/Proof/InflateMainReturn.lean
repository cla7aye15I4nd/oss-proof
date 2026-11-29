import Zlib.Proof.InflateMainTerm
import Zlib.Proof.InflateMainLeave
import Zlib.Proof.InflateMainPost
import Zlib.Proof.SymHeapBridge

/-!
# `Zlib.Proof.InflateMainReturn` — the in-loop `return`s (`IfReturnErr`, via G22)

* `IfAtEntry.exit_unchanged`: at an entry-only mode, the memory after freeing the three stack
  cells has exactly the entry blocks (`MemBlocksUnchanged ctx.mIn s.exitFn`).
* `ifCallPost_of_unchanged`: `FrozenInflatePostL` for `return -4` / `return -2` from such a memory.
* `if_return_err`: `IfReturnErr ctx (IfCallPost ctx)`, given the entry facts not recorded in
  `IfCtx`: `head0 = NULL` (`FrozenInflatePost` demands `state->head == NULL` at exit, G5) and
  `total_in` / `total_out` readable (G23; both are in `InflatePre`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem IfAtEntry.exit_unchanged {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) (he : IfAtEntry ctx rv s) :
    MemBlocksUnchanged ctx.mIn s.exitFn := by
  obtain ⟨_, _, _, _, hold, hnew⟩ := he
  refine ⟨hc.frame.next_le, fun b => ?_⟩
  have hst : s.stack = ctx.stkEnv := hc.stack_eq
  unfold SymState.exitFn Mem.freeStack
  rw [hst]
  dsimp only
  by_cases hb : b ∈ ctx.stkBlks
  · have hin : (ctx.stkEnv.map (·.2.1)).contains b = true := by
      simp only [IfCtx.stkEnv, IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      rcases hb with rfl | rfl | rfl <;> simp
    simp only [hin, ↓reduceIte]
    obtain ⟨blk, hblk, hk⟩ := hc.frame.stk_kind b hb
    rw [hblk]
    simp only [hk, beq_self_eq_true, ↓reduceIte]
    cases h : ctx.mIn.blocks b with
    | none => rfl
    | some _ => exact absurd hb (ctx.not_stk_of_mIn (by rw [h]; rfl))
  · have hin : (ctx.stkEnv.map (·.2.1)).contains b = false := by
      simp only [IfCtx.stkEnv, IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr (Or.inl h)),
        fun h => hb (Or.inr (Or.inr h))⟩
    simp only [hin, Bool.false_eq_true, ↓reduceIte]
    cases h : ctx.mIn.blocks b with
    | some blk => rw [← h]; exact hold b (by rw [h]; rfl)
    | none =>
      cases h' : s.mem.blocks b with
      | none => rfl
      | some _ => exact absurd (hnew b h (by rw [h']; rfl)) hb


/-- `FrozenInflatePostL` for an error return from a memory with exactly the entry blocks. -/
theorem ifCallPost_of_unchanged (ctx : IfCtx) {m' : Mem} {r : BitVec 32}
    (hU : MemBlocksUnchanged ctx.mIn m') (hr : r.toInt = -4 ∨ r.toInt = -2)
    (hhead : ctx.head0 = .null)
    (hti : ∃ ti, readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "total_in" = some ti)
    (hto : ∃ to_, readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "total_out" = some to_) :
    IfCallPost ctx (.int .i32 r) m' ctx.osIn := by
  obtain ⟨hnb, hbl⟩ := hU
  have hsb : m'.blocks ctx.sb = ctx.mIn.blocks ctx.sb := hbl _
  have Fs : ∀ fld, readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" fld :=
    fun _ => readField?_congr_block _ hsb
  have Ns : ∀ fld, readNatField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" fld :=
    fun _ => readNatField?_congr_block _ hsb
  have Is : ∀ fld, readIntField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readIntField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" fld :=
    fun _ => readIntField?_congr_block _ hsb
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw :=
    InflateStateInv.congr_all_blocks hbl ctx.hinv0
  have hnt : ∀ b, ¬ TouchesBlock [] b := fun b ⟨r, hr, _⟩ => by cases hr
  have hr0 : r.toInt ≠ 0 := by omega
  have hr1 : r.toInt ≠ 1 := by omega
  refine ⟨⟨⟨rfl, LibGlobalsOk.congr_blocks hbl ctx.hlib0, ctx.strm, ctx.flush, r, rfl, rfl,
    Or.inr ⟨ctx.sb, ctx.soff, ctx.iw, ctx.iw, ctx.nextIn0, ctx.nextIn0, ctx.nextOut0, ctx.nextOut0,
      ctx.availIn0, ctx.availIn0, ctx.availOut0, ctx.availOut0, rfl, ctx.hinv0, hinv',
      by obtain ⟨ti, h⟩ := hti; exact ⟨ti, (Ns _).trans h⟩,
      by obtain ⟨to_, h⟩ := hto; exact ⟨to_, (Ns _).trans h⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ =>
        ⟨⟨a, (Ns _).trans ha⟩, ⟨b, (Ns _).trans hb⟩, ⟨c, (Ns _).trans hc⟩, ⟨d, (Is _).trans hd⟩⟩,
      by rw [readField?_congr_block _ (hbl _), ctx.hhead0, hhead], rfl, Or.inl rfl,
      ctx.hnin, ctx.hain, ctx.hnout, ctx.haout,
      (Fs _).trans ctx.hnin, (Ns _).trans ctx.hain, (Fs _).trans ctx.hnout, (Ns _).trans ctx.haout,
      Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
      fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h hr0,
      fun _ _ _ => by
        rcases hr with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h))),
      fun _ _ h => absurd h hr1, fun msg0 hm0 hsh => ⟨msg0, (Fs _).trans hm0, ?_⟩,
      ⟨fun blk hb => ⟨blk, (hbl _).trans hb, rfl, rfl, rfl, rfl, rfl⟩,
        fun blk hb => ⟨blk, (hbl _).trans hb, fun _ _ => rfl⟩⟩,
      ⟨fun b _ _ => hbl b, fun b blk hn hs _ => by rw [hbl b, hn] at hs; cases hs⟩,
      ⟨hnb, fun b blk hb hk => ⟨fun _ => (hbl b).trans hb, blk, (hbl b).trans hb, hk⟩⟩,
      fun b blk hb _ => Or.inl (by rw [← hbl b, hb]; rfl)⟩⟩,
    ctx.strm, [], (fun _ => False), (fun _ => False), rfl,
    ⟨hnb, rfl, fun b _ _ _ _ => hbl b, fun b blk _ h _ => by rcases h with h | h; exact absurd h (hnt b); exact h.elim,
      fun b h => h.elim, fun b blk hn hs => by rw [hbl b, hn] at hs; cases hs⟩,
    ⟨(fun h => by cases h),
    fun sb soff iw nextOut availOut availOut' _ _ _ _ _ =>
      ⟨fun b h => by rcases h with h | h; exact absurd h (hnt b); exact h.elim, fun b h => h.elim⟩⟩⟩,
    fun sb' soff' msg0 hargs hm0 => ⟨msg0, ?_, Or.inl rfl⟩⟩
  · rcases hsh with h | ⟨mb0, mblk0, rfl, hmb, hk, hp, ⟨b, off, len, hp', hlen⟩⟩
    · exact Or.inl h
    · refine Or.inr ⟨mb0, mblk0, rfl, (hbl _).trans hmb, hk, hp, ⟨b, off, len, hp', ?_⟩⟩
      cases hp'
      exact strlenAt_congr_block (hbl _) hlen
  · simp only [List.head?_cons, Option.some.injEq] at hargs
    rw [← hargs]
    exact (Fs _).trans (by rw [hargs]; exact hm0)

/-- `IfReturnErr` restricted to the entry-only modes (the only ones that reach the `return`s). -/
def IfReturnErrE (ctx : IfCtx) (R : Val → Mem → OSState → Prop) : Prop :=
  ∀ rv sf sv s (r : BitVec 32), IfHead ctx rv sf sv s → IfEntryMode sf.mode.toNat →
    (r.toInt = -4 ∨ r.toInt = -2) → R (.int .i32 r) s.exitFn s.os

/-- G22 discharged: the in-loop error returns satisfy the corrected post. -/
theorem if_return_errE (ctx : IfCtx) (hhead : ctx.head0 = .null)
    (hti : ∃ ti, readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "total_in" = some ti)
    (hto : ∃ to_, readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "total_out" = some to_) :
    IfReturnErrE ctx (IfCallPost ctx) := by
  intro rv sf sv s r hh hent hr
  have hU := IfAtEntry.exit_unchanged hh.core (hh.entry hent)
  rw [hh.core.frame.os_eq]
  exact ifCallPost_of_unchanged ctx hU hr hhead hti hto

/-- `case MEM: return Z_MEM_ERROR;` against `IfReturnErrE`. -/
theorem if_case_memE {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = M_MEM) (hR : IfReturnErrE ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 188) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _ (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  exact vc_return_neg_lit (n := 4) (by decide) (by decide)
    (hR rv sf sv _ _ hh (Or.inl hmode) (Or.inl (by decide)))

/-- `case SYNC: default: return Z_STREAM_ERROR;` against `IfReturnErrE`. -/
theorem if_case_syncE {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16211) (hR : IfReturnErrE ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 190) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    [AnnStmt.defaultStmt .nop, _]
  rw [vcStmtListGen_cons_mk, vcStmtGen_defaultStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  exact vc_return_neg_lit (n := 2) (by decide) (by decide)
    (hR rv sf sv _ _ hh (Or.inr (Or.inl hmode)) (Or.inr (by decide)))

/-- `default: return Z_STREAM_ERROR;` against `IfReturnErrE` (mode outside `16180..16211`). -/
theorem if_case_defaultE {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : IfEntryMode sf.mode.toNat)
    (hR : IfReturnErrE ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 191) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _ [_]
  rw [vcStmtListGen_singleton_mk]
  exact vc_return_neg_lit (n := 2) (by decide) (by decide) (hR rv sf sv _ _ hh hmode (Or.inr (by decide)))

/-- Return obligation of the loop rule: any `return` inside a case (`DICT`'s `Z_NEED_DICT`,
`MEM` / `SYNC` / `default`) is discharged by establishing the call post `IfCallPost` on the
returned value, the memory after freeing the stack cells (`s.exitFn`) and `s.os`. -/
def IfRetK (ctx : IfCtx) (kp : ContPost) : Prop :=
  ∀ v m os, IfCallPost ctx v m os → kp.onReturn v m os

/-- The entry-only returns from `IfRetK` (given the G5 / G23 entry facts). -/
theorem IfRetK.errE {ctx : IfCtx} {kp : ContPost} (hR : IfRetK ctx kp) (hhead : ctx.head0 = .null)
    (hti : ∃ ti, readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "total_in" = some ti)
    (hto : ∃ to_, readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" "total_out" = some to_) :
    IfReturnErrE ctx kp.onReturn :=
  fun rv sf sv s r hh he hr => hR _ _ _ (if_return_errE ctx hhead hti hto rv sf sv s r hh he hr)

/-- The G5-corrected post (`IfCallPostG`, no `head0 = NULL` needed) for an error return from a memory with exactly the entry blocks. -/
theorem ifCallPostG_of_unchanged (ctx : IfCtx) {m' : Mem} {r : BitVec 32}
    (hU : MemBlocksUnchanged ctx.mIn m') (hr : r.toInt = -4 ∨ r.toInt = -2)
    : IfCallPostG ctx (.int .i32 r) m' ctx.osIn := by
  have hti := ctx.htin
  have hto := ctx.htout
  obtain ⟨hnb, hbl⟩ := hU
  have hsb : m'.blocks ctx.sb = ctx.mIn.blocks ctx.sb := hbl _
  have Fs : ∀ fld, readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" fld :=
    fun _ => readField?_congr_block _ hsb
  have Ns : ∀ fld, readNatField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readNatField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" fld :=
    fun _ => readNatField?_congr_block _ hsb
  have Is : ∀ fld, readIntField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readIntField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" fld :=
    fun _ => readIntField?_congr_block _ hsb
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw :=
    InflateStateInv.congr_all_blocks hbl ctx.hinv0
  have hnt : ∀ b, ¬ TouchesBlock [] b := fun b ⟨r, hr, _⟩ => by cases hr
  have hr0 : r.toInt ≠ 0 := by omega
  have hr1 : r.toInt ≠ 1 := by omega
  refine ⟨⟨⟨rfl, LibGlobalsOk.congr_blocks hbl ctx.hlib0, ctx.strm, ctx.flush, r, rfl, rfl,
    Or.inr ⟨ctx.sb, ctx.soff, ctx.iw, ctx.iw, ctx.nextIn0, ctx.nextIn0, ctx.nextOut0, ctx.nextOut0,
      ctx.availIn0, ctx.availIn0, ctx.availOut0, ctx.availOut0, rfl, ctx.hinv0, hinv',
      by obtain ⟨ti, h⟩ := hti; exact ⟨ti, (Ns _).trans h⟩,
      by obtain ⟨to_, h⟩ := hto; exact ⟨to_, (Ns _).trans h⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ =>
        ⟨⟨a, (Ns _).trans ha⟩, ⟨b, (Ns _).trans hb⟩, ⟨c, (Ns _).trans hc⟩, ⟨d, (Is _).trans hd⟩⟩,
      readField?_congr_block _ (hbl _), rfl, Or.inl rfl,
      ctx.hnin, ctx.hain, ctx.hnout, ctx.haout,
      (Fs _).trans ctx.hnin, (Ns _).trans ctx.hain, (Fs _).trans ctx.hnout, (Ns _).trans ctx.haout,
      Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
      fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h hr0,
      fun _ _ _ => by
        rcases hr with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h))),
      fun _ _ h => absurd h hr1, fun msg0 hm0 hsh => ⟨msg0, (Fs _).trans hm0, ?_⟩,
      ⟨fun blk hb => ⟨blk, (hbl _).trans hb, rfl, rfl, rfl, rfl, rfl⟩,
        fun blk hb => ⟨blk, (hbl _).trans hb, fun _ _ => rfl⟩⟩,
      ⟨fun b _ _ => hbl b, fun b blk hn hs _ => by rw [hbl b, hn] at hs; cases hs⟩,
      ⟨hnb, fun b blk hb hk => ⟨fun _ => (hbl b).trans hb, blk, (hbl b).trans hb, hk⟩⟩,
      fun b blk hb _ => Or.inl (by rw [← hbl b, hb]; rfl)⟩⟩,
    ctx.strm, [], (fun _ => False), (fun _ => False), rfl,
    ⟨hnb, rfl, fun b _ _ _ _ => hbl b, fun b blk _ h _ => by rcases h with h | h; exact absurd h (hnt b); exact h.elim,
      fun b h => h.elim, fun b blk hn hs => by rw [hbl b, hn] at hs; cases hs⟩,
    ⟨(fun h => by cases h),
    fun sb soff iw nextOut availOut availOut' _ _ _ _ _ =>
      ⟨fun b h => by rcases h with h | h; exact absurd h (hnt b); exact h.elim, fun b h => h.elim⟩⟩⟩,
    fun sb' soff' msg0 hargs hm0 => ⟨msg0, ?_, Or.inl rfl⟩⟩
  · rcases hsh with h | ⟨mb0, mblk0, rfl, hmb, hk, hp, ⟨b, off, len, hp', hlen⟩⟩
    · exact Or.inl h
    · refine Or.inr ⟨mb0, mblk0, rfl, (hbl _).trans hmb, hk, hp, ⟨b, off, len, hp', ?_⟩⟩
      cases hp'
      exact strlenAt_congr_block (hbl _) hlen
  · simp only [List.head?_cons, Option.some.injEq] at hargs
    rw [← hargs]
    exact (Fs _).trans (by rw [hargs]; exact hm0)

/-- G22 against the corrected post, with no extra hypotheses. -/
theorem if_return_errG (ctx : IfCtx) : IfReturnErrE ctx (IfCallPostG ctx) := by
  intro rv sf sv s r hh hent hr
  have hU := IfAtEntry.exit_unchanged hh.core (hh.entry hent)
  rw [hh.core.frame.os_eq]
  exact ifCallPostG_of_unchanged ctx hU hr

/-- Return obligation against the corrected post. -/
def IfRetKG (ctx : IfCtx) (kp : ContPost) : Prop :=
  ∀ v m os, IfCallPostG ctx v m os → kp.onReturn v m os

theorem IfRetKG.errE {ctx : IfCtx} {kp : ContPost} (hR : IfRetKG ctx kp) :
    IfReturnErrE ctx kp.onReturn :=
  fun rv sf sv s r hh he hr => hR _ _ _ (if_return_errG ctx rv sf sv s r hh he hr)

end Zlib.Proof.InflateMain
