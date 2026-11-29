import Zlib.Proof.GzreadDecompInfl

/-! # `GzrInflatePostL` from the frozen `inflate` post (`Zlib.Proof.GzreadInflPostL`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

/-- The frozen `inflate` post implies `GzrInflatePostL` (no premise on the pre-call `strm->msg`). -/
theorem gzr_inflatePostL_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {rest : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : FrozenInflatePost prog gEnv m0 os0 m os (.ptr sb soff :: rest) ret m' os') :
    GzrInflatePostL prog gEnv m0 os0 m os (.ptr sb soff :: rest) ret m' os' := by
  refine ⟨h, fun sp rest mb hargs hm' => ?_⟩
  simp only [List.cons.injEq] at hargs; obtain ⟨rfl, rfl⟩ := hargs
  rcases h.2 sb soff (.ptr mb 0) rfl hm' with hold | ⟨b, blk, e, hb, _⟩
  · exact Or.inr hold
  · injection e with e1; subst e1; exact Or.inl hb

/-- The earlier premise form (kept as a corollary). -/
theorem gzr_inflatePostL_of_frozen' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {rest : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : FrozenInflatePost prog gEnv m0 os0 m os (.ptr sb soff :: rest) ret m' os')
    (_hmsg : ∃ v, readField? prog.tags m (.ptr sb soff) "z_stream_s" "msg" = some v) :
    GzrInflatePostL prog gEnv m0 os0 m os (.ptr sb soff :: rest) ret m' os' :=
  gzr_inflatePostL_of_frozen h

end Zlib.Proof.Gzread
