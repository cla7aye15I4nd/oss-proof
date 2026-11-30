import Zlib.Proof.Gzwrite.Api.Flush
import Zlib.Proof.Gzwrite.StepLocal

/-! # `gzflush` body, segment 3, and the `gz_error(state, Z_OK, NULL)` write step (`Zlib.Proof.GzwriteApiFlush2`)

`gzwa_frozenStep_clearMsg`: a footprint effect on the handle that frees the old message and re-establishes the
invariant for `{gw with msg? := none}` is a coherent write step (`FrozenGzWriteStepPostCore`); this is the effect of
`gz_error(state, Z_OK, NULL)` that every public write function performs first.

`gzwa_flush_tail2`: `if (flush < 0 || flush > Z_FINISH) return Z_STREAM_ERROR;` (the return is that write step),
from the named continuation `GzwaFlushTail3Hyp` (the `gz_zero` / `gz_comp` / `return state->err` tail). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzwa_mem_clear_msg {gw : GzWitness} {b : BlockId}
    (h : b ∈ ({ gw with msg? := none } : GzWitness).ownedList) : b ∈ gw.ownedList := by
  dsimp only [GzWitness.ownedList] at h ⊢
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ List.mem_cons_self
  rcases List.mem_cons.mp h with h | h
  · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa using hx)))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

private theorem gzwa_msg_of_not_clear {gw : GzWitness} {b : BlockId} (h1 : b ∈ gw.ownedList)
    (h2 : b ∉ ({ gw with msg? := none } : GzWitness).ownedList) : gw.msg? = some b := by
  refine Classical.byContradiction fun hne => h2 ?_
  dsimp only [GzWitness.ownedList] at h1 ⊢
  rcases List.mem_cons.mp h1 with h | h
  · exact h ▸ List.mem_cons_self
  rcases List.mem_cons.mp h with h | h
  · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact absurd (Option.mem_toList.mp hx) hne
      · exact List.mem_append_left _ (List.mem_append_left _ (by simpa using hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

/-- A handle-footprint effect that frees the old message is a coherent write step to `{gw with msg? := none}`. -/
theorem gzwa_frozenStep_clearMsg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {c c' : Bool}
    {m m1 : Mem} {os : OSState} {gw : GzWitness}
    (hpre : GzWriteStepPreCore c prog gEnv m0 os0 m os gw)
    {mr : List (BlockId × Nat × Nat)}
    (heff : OSLocalEffect m m1 os os mr (fun _ => False) (fun _ => False) (fun b => gw.msg? = some b))
    (htouch : ∀ b, TouchesBlock mr b → b ∈ gw.ownedList)
    (hinv1 : GzStateInvBase true true c' prog.tags gEnv m1 { gw with msg? := none })
    (hmode1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hms1 : GzStrmMsgSafe prog.tags m1 os gw.gzBid) :
    FrozenGzWriteStepPostCore c' prog gEnv m0 os0 m os gw m1 os { gw with msg? := none } := by
  obtain ⟨hlib, hinv, _, hfresh, hsv, _⟩ := hpre
  have hmsg_own : ∀ b, gw.msg? = some b → b ∈ gw.ownedList := fun b hb => by simp [GzWitness.ownedList, hb]
  have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := OSLocalEffect.to_libGlobalsOk hlib heff
    (fun b hm0 _ => ⟨fun ht => (by
        have := (hfresh _ (htouch b ht)).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
      id, fun hf => (by
        have := (hfresh _ (hmsg_own b hf)).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
      fun _ => rfl⟩) (fun _ => rfl)
  have hsv1 : OsStrerrorValid m0 m1 os (fun b => b ∈ ({ gw with msg? := none } : GzWitness).ownedList) :=
    fun b hb => by
      obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hsv b hb
      exact ⟨fun hm => h1 (gzwa_mem_clear_msg hm), h2, h3, blk,
        (heff.2.2.2.2.1 b (by rw [hblk]; rfl) (fun ht => h1 (htouch b ht)) id (fun hf => h1 (hmsg_own b hf)) h3
          (fun _ => rfl)).trans hblk, hk, hp⟩
  have FR : FramePreserved m m1 (fun b =>
      b ∈ gw.ownedList ∨ b ∈ ({ gw with msg? := none } : GzWitness).ownedList ∨ b = os.errnoBlk ∨
        os.strerrorBlk = some b ∨ os.strerrorBlk = some b) :=
    OSLocalEffect.to_framePreserved heff
      (fun b _ hna => ⟨fun ht => hna (Or.inl (htouch b ht)), id, fun hf => hna (Or.inl (hmsg_own b hf)),
        fun e => hna (Or.inr (Or.inr (Or.inl e))), fun _ => rfl⟩) (fun b _ _ h => h.elim)
  have SP : StackPostPreserved m m1 (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
    (fun b blk hb hk => ⟨fun ht => (by
      obtain ⟨blk', h1, h2, _⟩ := hinv.owned_heap b (htouch b ht)
      rw [hb] at h1; cases h1; rw [hk] at h2; cases h2), id⟩)
  have NHL : NoHeapLeak m m1 (fun b => b ∈ ({ gw with msg? := none } : GzWitness).ownedList) :=
    OSLocalEffect.to_noHeapLeak heff (fun b h => h.elim)
  refine ⟨⟨hlib1, rfl, rfl, rfl, rfl, hinv1, hmode1, fun b hb => hfresh b (gzwa_mem_clear_msg hb),
    fun b hb hn => absurd (gzwa_mem_clear_msg hb) hn, hsv1, fun b hb => Or.inl hb, FR, SP, NHL, hms1⟩,
    mr, fun _ => False, ?_, fun b hb => ?_⟩
  · exact gzw_osEff_congr (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 (gzwa_mem_clear_msg h1)).elim⟩)
      (fun b => ⟨fun h => gw_msg_owned_not_clear hinv.1 h, fun ⟨h1, h2⟩ => gzwa_msg_of_not_clear h1 h2⟩) heff
  · rcases hb with ht | h
    · exact Or.inl (htouch b ht)
    · exact h.elim

private theorem gzwa_vcBinary_i32_ltgt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .lt ∨ op = .gt) {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
    exact ⟨trivial, hk⟩

/-- Statements 6.. of the annotated `gzflush` body (after the `flush` range test). -/
def gzwaFlushTail3 : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzflush.body with
  | .block ss => ss.drop 6
  | _ => []

/-- Named continuation (segment 4): `if (state->skip && gz_zero(state) == -1) return state->err;
(void)gz_comp(state, flush); return state->err;` from the state after `gz_error` with `0 ≤ flush ≤ Z_FINISH`. -/
def GzwaFlushTail3Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fl : BitVec 32) (k : ContPost) (m3 : Mem),
    LibGlobalsOk prog gEnv m0 os0 m os → GzStateInv prog.tags gEnv m gw →
    HeapBlocksFreshFromLib m0 os0 gw.ownedList → OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } →
    readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 →
    0 ≤ fl.toInt → fl.toInt ≤ 4 → GzwaRest prog.tags m3 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzflush (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 fl]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
          ("flush", .int .i32 fl, .int .i32), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))],
        stack := [], mem := m3, os := os } gzwaFlushTail3

/-- Segment 3: the `flush` range test. -/
theorem gzwa_flush_tail2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} (HT3 : GzwaFlushTail3Hyp prog gEnv m0 os0 contracts) :
    GzwaFlushTail2Hyp prog gEnv m0 os0 contracts := by
  intro m os gw fl k m3 hlib hinv0 hfresh hstrv hmode _ hinv3 heff3 hmode3 herr3 hrest3 hk
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } :=
    gzwa_frozenStep_clearMsg ⟨hlib, hinv0, hmode, hfresh, hstrv, gzStrmMsgSafe_of_write hmode⟩ heff3
      (fun b ⟨r, hr, hrx⟩ => by
        simp only [List.mem_singleton] at hr; subst hr; rw [← hrx]; simp [GzWitness.ownedList])
      hinv3 hmode3 (gzStrmMsgSafe_of_write hmode3)
  dsimp only [gzwaFlushTail2, gzwriteTU_fn_gzflush, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  gz_cons
  refine vcStmt_if_logOr_pure (P := decide (fl.toInt < 0)) (Q := decide (fl.toInt > 4)) ?_ (fun _ => ?_)
    (fun _ => ?_) (fun hP hQ => ?_)
  · unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR
    refine gzwa_vcBinary_i32_ltgt (Or.inl rfl) ?_
    refine ⟨?_, rfl⟩; simp [Sem.cmpOrd, IntKind.bits]
  · unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR
    refine gzwa_vcBinary_i32_ltgt (Or.inr rfl) ?_
    refine ⟨?_, rfl⟩; simp [Sem.cmpOrd, IntKind.bits]
  · unfold vcStmtGen
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
    refine ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => ?_⟩⟩
    cases gzWitness_eq_of_inv hb0 hi0 hinv0
    exact ⟨_, F, hrest3⟩
  · have h0 : 0 ≤ fl.toInt := by simpa using hP
    have h4 : fl.toInt ≤ 4 := by simpa using hQ
    exact HT3 m os gw fl k m3 hlib hinv0 hfresh hstrv hmode F herr3 h0 h4 hrest3 hk

end Zlib.Proof.GzwriteApi
