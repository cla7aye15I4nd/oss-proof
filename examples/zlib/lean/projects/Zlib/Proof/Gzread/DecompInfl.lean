import Zlib.Proof.Gzread.Fetch.Coh

/-! # `gz_decomp`: the locally corrected `inflate` callee post with `msg` freshness
(`Zlib.Proof.GzreadDecompInfl`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `inflate` post with `msg` freshness: after the call `strm->msg` is `NULL`, unchanged, or points to a
block that did not exist before the call (a string literal), so it is never the current `strerror`
buffer (needed to re-establish `GzStrmMsgSafe`). -/
def GzrInflatePostL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflatePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ strmPtr rest mb, args = strmPtr :: rest →
    readField? prog.tags m' strmPtr "z_stream_s" "msg" = some (.ptr mb 0) →
    (m.blocks mb).isNone = true ∨ readField? prog.tags m strmPtr "z_stream_s" "msg" = some (.ptr mb 0)

theorem gzr_inflatePostL_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzrInflatePostL prog gEnv m0 os0 m os args ret m' os') : FrozenInflatePost prog gEnv m0 os0 m os args ret m' os' :=
  h.1

/-- `GzStrmMsgSafe` after an `inflate` call satisfying `GzrInflatePostL`, given the `strerror` buffer
is unchanged and existed before the call, and the pre-call state was safe. -/
theorem gzr_strmMsgSafe_after_inflate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os os' : OSState} {m' : Mem} {gz : BlockId} {rest : List Val} {ret : Val}
    (hL : GzrInflatePostL prog gEnv m0 os0 m os (.ptr gz 136 :: rest) ret m' os')
    (hstr : os'.strerrorBlk = os.strerrorBlk)
    (hold : ∀ b, os.strerrorBlk = some b → (m.blocks b).isSome = true)
    (hsafe : ∀ mb, readField? prog.tags m (.ptr gz 136) "z_stream_s" "msg" = some (.ptr mb 0) →
      ∀ old, os.strerrorBlk = some old → mb ≠ old) :
    ∀ mb, readField? prog.tags m' (.ptr gz 136) "z_stream_s" "msg" = some (.ptr mb 0) →
      ∀ old, os'.strerrorBlk = some old → mb ≠ old := by
  intro mb hmb old ho he
  subst he
  rw [hstr] at ho
  rcases hL.2 _ rest mb rfl hmb with h1 | h1
  · have := hold mb ho; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at this; cases this
  · exact hsafe mb h1 mb ho rfl

end Zlib.Proof.Gzread
