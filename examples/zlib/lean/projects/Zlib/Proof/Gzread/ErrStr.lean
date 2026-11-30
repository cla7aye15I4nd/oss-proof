import Zlib.Proof.Gzread.ErrMid

/-! # `gz_load` error exit: the `strerror` step (`Zlib.Proof.GzreadErrStr`)

`strerror` frees the previous message buffer. The `gz_state` invariant survives this only if
`state->strm.msg` does not point into that buffer (`StrmMsgSafe`); `GzLoadPre` does not exclude it. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `state->strm.msg` does not point into the current `strerror` buffer. -/
def StrmMsgSafe (tags : TypeEnv) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ old, os.strerrorBlk = some old → ∀ mb, readField? tags m (.ptr gz 136) "z_stream_s" "msg" = some (.ptr mb 0) → mb ≠ old

theorem gzErr_strerror {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mX m'' : Mem} {osX os'' : OSState} {gw : GzWitness} {e : BitVec 32} {sb : BlockId}
    (hlibX : LibGlobalsOk prog gEnv m0 os0 mX osX) (hinvX : GzStateInvBase false true true prog.tags gEnv mX gw)
    (hstrX : OsStrerrorValid m0 mX osX (fun b => b ∈ gw.ownedList))
    (hsafe : StrmMsgSafe prog.tags mX osX gw.gzBid)
    (hS : StrerrorPost mX osX [.int .i32 e] (.ptr sb 0) m'' os'') :
    GzStateInvBase false true true prog.tags gEnv m'' gw ∧ LibGlobalsOk prog gEnv m0 os0 m'' os'' ∧
    OsStrerrorValid m0 m'' os'' (fun b => b ∈ gw.ownedList) ∧
    (∀ b, b ≠ sb → (∀ old, osX.strerrorBlk = some old → b ≠ old) → m''.blocks b = mX.blocks b) ∧
    os'' = { osX with strerrorBlk := some sb } ∧ mX.blocks sb = none ∧ mX.nextBlock ≤ sb ∧ m''.nextBlock ≥ mX.nextBlock ∧
    (∃ sblk, m''.blocks sb = some sblk ∧ sblk.kind = .global ∧ sblk.perm = .ro) ∧
    (∀ old, osX.strerrorBlk = some old → m''.blocks old = none) := by
  have hS' := hS
  obtain ⟨hnb, bid, sblk, bs, hrv, hos, hle1, _, hnone, hsome, _, _, hperm, hkind, _, _, _, hold, hother⟩ := hS
  simp only [Val.ptr.injEq, and_true] at hrv
  subst hrv
  have hlib'' := LibGlobalsOk.of_strerrorPost hlibX (fun b hb => ⟨(hstrX b hb).2.1, (hstrX b hb).2.2.1⟩) hS'
  have hstr'' := OsStrerrorValid.of_strerrorPost (disj := fun b => b ∈ gw.ownedList) hlibX
    (fun b hb => by obtain ⟨blk, hblk, _⟩ := hinvX.owned_heap b hb; simp [hblk]) hS'
  have hown : ∀ b, b ∈ gw.ownedList → m''.blocks b = mX.blocks b := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hinvX.owned_heap b hb
    refine hother b (fun he => by rw [he, hnone] at hblk; cases hblk) (fun old ho he => ?_)
    subst he; exact (hstrX b ho).1 hb
  have hinv'' : GzStateInvBase false true true prog.tags gEnv m'' gw := by
    cases hso : osX.strerrorBlk with
    | none =>
      refine GzStateInvBase.congr_blocks hown (fun b blk hb _ _ => hother b (fun he => by rw [he, hnone] at hb; cases hb)
        (fun old ho => by rw [hso] at ho; cases ho)) hinvX
    | some old =>
      have hold0 := (hstrX old hso).2.1
      have hm0ne : ∀ b, (m0.blocks b).isSome = true → b ≠ old := fun b hb he => by
        rw [he] at hb; cases hm : m0.blocks old <;> simp [hm] at hb hold0
      refine GzStateInvBase.congr_blocks_x (x := old) hown
        (fun b blk hb _ _ hne => hother b (fun he => by rw [he, hnone] at hb; cases hb)
          (fun o ho => by rw [hso] at ho; cases ho; exact hne))
        (fun b hlu => by
          obtain ⟨b', blk, hlu', hm0b, _⟩ := h.lenfix_prop
          rw [hlu] at hlu'; cases hlu'; exact hm0ne _ (by simp [hm0b]))
        (fun b hlu => by
          obtain ⟨b', blk, hlu', hm0b, _⟩ := h.distfix_prop
          rw [hlu] at hlu'; cases hlu'; exact hm0ne _ (by simp [hm0b]))
        (hsafe old hso) hinvX
  exact ⟨hinv'', hlib'', hstr'', hother, hos, hnone, hle1, hnb, ⟨sblk, hsome, hkind, hperm⟩, hold⟩

theorem gzErr_corePre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {mX m'' : Mem} {osX os'' : OSState} {gw : GzWitness} {e : BitVec 32} {sb : BlockId}
    (hlibX : LibGlobalsOk prog gEnv m0 os0 mX osX) (hinvX : GzStateInvBase false true true prog.tags gEnv mX gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hstrX : OsStrerrorValid m0 mX osX (fun b => b ∈ gw.ownedList))
    (hS : StrerrorPost mX osX [.int .i32 e] (.ptr sb 0) m'' os'') :
    GzErrorCorePre prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] :=
  gzErrorCorePre_after_strerror (gzErrorCorePre_of_inv (BitVec.ofInt 32 (-1)) hlibX hinvX hfresh)
    (fun b hb => let ⟨_, h1, h2, blk, hblk, hk, _⟩ := hstrX b hb; ⟨h1, h2, blk, hblk, hk⟩) hS

end Zlib.Proof
