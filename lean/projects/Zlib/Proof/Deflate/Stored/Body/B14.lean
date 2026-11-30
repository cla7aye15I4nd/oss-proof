import Zlib.Proof.Deflate.Stored.Body.B13

/-!
# `deflate_stored` segment 2b-xiv: `StoredIterEnd` assembly (`Zlib.Proof.DeflateStoredBodyB14`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Obligation (segment 2b-xv): the memory part of `StoredIterEnd` after statement 18. -/
def DsIterMemVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) : Prop :=
  ∀ (s0 s6 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits) (l : BitVec IntKind.i32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB5 prog gEnv m0 os0 s0 n s6 →
    s6.regs.lookup "last" = some (.int .i32 l, .int .i32) →
    StoredLoopState prog gEnv m0 os0 s0.mem s6.mem s6.os stBid flush ∧
    (l = 0 → StoredStrict prog.tags s0.mem s6.mem stBid flush) ∧
    (l = 1 → StoredLastFacts prog.tags s6.mem stBid flush)

theorem ds_locals_s6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s6 : SymState} {n : Nat}
    (hmid : DsMidB5 prog gEnv m0 os0 s0 n s6) :
    DsLocalsOk s0 s6 ∧ ∃ l : BitVec IntKind.i32.bits,
      s6.regs.lookup "last" = some (.int .i32 l, .int .i32) ∧ (l = 0 ∨ l = 1) := by
  obtain ⟨s5, hmid4, hregs6, hstk6, len5, hlen5, hcase⟩ := hmid
  have hos65 : s6.os = s5.os := by
    rcases hcase with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpo, _⟩
    · rfl
    · exact hpo.1.1
  obtain ⟨s4, hmid3, _, hstk54, lft0, hleft4, hcw⟩ := hmid4
  have h54 : (∀ x, x ∉ (["len", "left"] : List String) → s5.regs.lookup x = s4.regs.lookup x) ∧
      s5.os = s4.os ∧ ∃ v, s5.regs.lookup "left" = some (v, .int .u32) := by
    rcases hcw with ⟨_, rfl⟩ | ⟨_, lft, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, hregs5, _, hos5, _⟩
    · exact ⟨fun _ _ => rfl, rfl, _, hleft4⟩
    · refine ⟨fun x hx => ?_, hos5, .int .u32 lft, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [hregs5, RegEnv.lookup_set_ne _ _ _ (Ne.symm hx.1), RegEnv.lookup_set_ne _ _ _ (Ne.symm hx.2)]
      · rw [hregs5, RegEnv.lookup_set_ne _ _ _ (by decide)]; exact RegEnv.lookup_set_eq _ hleft4
  obtain ⟨h54r, h54o, lv, hlv⟩ := h54
  obtain ⟨s3, ⟨s2, ⟨sh, hA, hr2, hst2, _, _, _, _, _, _, hpost1⟩, hr3, hst3, ho3, _⟩, hr4, hst4, _, _, _, _, _, _, hpost3⟩ := hmid3
  obtain ⟨hosA, hstkA, hregsA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlenA, hleftA, hhaveA, hallA, hlastA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlastv⟩ := hA
  have hr64 : ∀ x, x ∉ (["len", "left"] : List String) → s6.regs.lookup x = sh.regs.lookup x := fun x hx => by
    rw [hregs6, h54r x hx, hr4, hr3, hr2]
  refine ⟨⟨?_, ?_, fun x hx => ?_, fun x hx => ?_, ⟨_, (hr64 "all" (by decide)).trans hallA⟩⟩, _,
    (hr64 "last" (by decide)).trans hlastA, ?_⟩
  · rw [hos65, h54o, hpost3.1.2.1, ho3, hpost1.1.2.1, hosA]
  · rw [hstk6, hstk54, hst4, hst3, hst2, hstkA]
  · have hx' : x ∉ (["len", "left"] : List String) := by
      intro hm; apply hx; simp only [dsLoopLocals, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with h | h <;> simp [h]
    rw [hr64 x hx']; exact hregsA x hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, by rw [hregs6]; exact hlen5⟩
    · exact ⟨_, by rw [hregs6]; exact hlv⟩
    · exact ⟨_, (hr64 "have" (by decide)).trans hhaveA⟩
  · rw [hlastv]; split <;> simp

theorem dsBodyB6VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} (hM : DsIterMemVC h) : DsBodyB6VC h := by
  intro s0 s6 n stBid flush mb used hr0 hs0 hent hmid
  obtain ⟨hloc, l, hl, hl01⟩ := ds_locals_s6 hmid
  obtain ⟨hst, hstr, hlast⟩ := hM s0 s6 n stBid flush mb used l hr0 hs0 hent hmid hl
  exact ⟨hloc, l, stBid, flush, hl, hl01, by rw [hr0]; rfl, by rw [hr0]; rfl, hst,
    fun _ => ds_meas_s6 h hr0 hmid, hstr, hlast⟩

end Zlib.Proof
