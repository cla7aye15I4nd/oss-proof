import Zlib.Proof.GzreadDecompInfl

/-! # `GzrInflatePostL` from the frozen `inflate` post (`Zlib.Proof.GzreadInflPostL`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

/-- The frozen `inflate` post implies `GzrInflatePostL` when the pre-call `strm->msg` is readable. -/
theorem gzr_inflatePostL_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {rest : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : FrozenInflatePost prog gEnv m0 os0 m os (.ptr sb soff :: rest) ret m' os')
    (hmsg : ∃ v, readField? prog.tags m (.ptr sb soff) "z_stream_s" "msg" = some v) :
    GzrInflatePostL prog gEnv m0 os0 m os (.ptr sb soff :: rest) ret m' os' := by
  refine ⟨h, fun strmPtr rest' mb hargs hm' => ?_⟩
  simp only [List.cons.injEq] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  obtain ⟨v, hv⟩ := hmsg
  obtain ⟨msg', h1, h2⟩ := h.2 sb soff v rfl hv
  rw [hm'] at h1; cases h1
  rcases h2 with e | ⟨b, e, hb⟩
  · exact Or.inr (by rw [hv, e])
  · injection e with e1; subst e1; exact Or.inl hb

end Zlib.Proof.Gzread
