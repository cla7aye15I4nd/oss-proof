import Zstd.Safety
import VCGen.Stateless

namespace Zstd.Proof
open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Zstd.Spec Zstd.Common

private abbrev VersionPost (m : Mem) (_ : OSState) (_ : List Val) (rv : Val) (m' : Mem) (_ : OSState) :=
  VersionText m' rv ∧ FramePreserved m m' (fun _ => False)

private theorem version_literal (m : Mem) (b : BlockId) (hle : m.nextBlock ≤ b) (base : UInt64)
    (hsz : "1.6.0".utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m b hle ("1.6.0".utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte (("1.6.0".toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    VersionText m' (.ptr b 0) ∧ FramePreserved m m' (fun _ => False) := by
  dsimp only
  constructor
  · refine ⟨b, _, rfl, allocAt_blocks_eq .., rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    unfold Mem.strlenAt
    rw [allocAt_blocks_eq]
    cbv
  · constructor
    · intro old present _
      apply allocAt_blocks_ne
      rintro rfl
      simp [m.fresh _ hle] at present
    · intro new blk absent live _
      by_cases h : new = b
      · subst new
        rw [allocAt_blocks_eq] at live
        cases live
        exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne (hne := h), absent] at live
        cases live

private theorem version_body (prog : Prog) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) commonTU_fn_ZSTD_versionString
      (annotateCStmt {} commonTU_fn_ZSTD_versionString.body) (fun _ _ args => args = []) VersionPost := by
  intro m os args _ _ ha
  subst args
  dsimp only [commonTU_fn_ZSTD_versionString, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost]
  vc_unfold
  vc_unfold
  unfold vcStrLit
  refine ⟨by decide, ?_⟩
  intro b hle base
  exact version_literal m b hle base (by decide)

theorem versionString_call {prog : Prog} {m0 env}
    (hf : prog.fns "ZSTD_versionString" = some commonTU_fn_ZSTD_versionString)
    (hp : prog.fnProtos "ZSTD_versionString" = some (commonTU_fn_ZSTD_versionString.retTy, [], false)) :
    StatelessCall strict Libc.ExtStep false prog env m0 ZSTD_versionString_contract := by
  intro m os args _ len _ _
  obtain rfl : args = [] := List.eq_nil_of_length_eq_zero len
  have start : ∃ s, callState prog env m os "ZSTD_versionString" [] = some s := by
    unfold callState
    rw [hp]
    exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := start
  have wp := WPTerm.callState_of_vcFn (fn := commonTU_fn_ZSTD_versionString) (post := VersionPost)
    hf hp rfl (erase_annotateCStmt {} _) (by simp [commonTU_fn_ZSTD_versionString])
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => by
      obtain ⟨b, _, ret, _⟩ := h.1
      exact Or.inr ⟨b, 0, ret⟩⟩)
    (fun _ _ _ _ _ _ _ _ eq h => by
      obtain ⟨b, blk, ret, live, kind, perm, size, bytes, length⟩ := h.1
      exact ⟨⟨b, blk, ret, (eq b).trans live, kind, perm, size, bytes,
        (strlenAt_of_blocks_eq (eq b)).trans length⟩, h.2.of_blocks_eq eq⟩)
    (version_body prog) rfl (by simp) rfl hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, ?_⟩
  intro rv m' os' hr
  obtain ⟨post, frame⟩ := wp.post hr
  refine ⟨?_, post, frame.mono fun _ h => h.elim⟩
  obtain ⟨b, _, ret, _⟩ := post
  exact Or.inr ⟨b, 0, ret⟩

end Zstd.Proof
