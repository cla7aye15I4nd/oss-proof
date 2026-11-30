import Zlib.Proof.Gzread.Look.Top.Top6

/-! # `Zlib.Proof.InflateInit2PostW` — the frozen `inflateInit2_` post implies the `gz_look`
caller's locally corrected post `GzrInflateInit2PostW` (the failure clause is now frozen). -/

namespace Zlib.Proof
open C99 Machine C99.Sem Zlib.Spec

theorem FrozenInflateInit2Post.toGzrW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : FrozenInflateInit2Post prog gEnv m0 os0 m os args ret m' os') :
    GzrInflateInit2PostW prog gEnv m0 os0 m os args ret m' os' :=
  ⟨h, h.2⟩

end Zlib.Proof
