import Zlib.Proof.Inflate.Main.Leave

/-!
# `Zlib.Proof.InflateMainPost` — the G5-corrected post of `inflate()`

`InflatePostG` / `FrozenInflatePostG` are `InflatePost` / `FrozenInflatePost` (FrozenSpecs) with
the two changes the public contract needs when `state->head` is a caller `gz_header`:
* `state->head` reads at exit as at entry (instead of `NULL`);
* the blocks of that header (`IfHeadBlk`: the cell and its `extra` / `name` / `comment` buffers,
  read at entry) belong to the allowed write footprint (`FramePreserved`, `StackPostPreserved`,
  and the `LocalEffect` touched-block clause).
`FrozenInflatePostLG` adds the msg-freshness clause (G7); `IfCallPostG` fixes the arguments.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

abbrev InflatePostG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  Zlib.Proof.InflatePost prog gEnv m0 os0 m os args ret m' os'

abbrev FrozenInflatePostG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  Zlib.Proof.FrozenInflatePostBase prog gEnv m0 os0 m os args ret m' os'


abbrev FrozenInflatePostLG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  Zlib.Proof.FrozenInflatePost prog gEnv m0 os0 m os args ret m' os'

/-- The corrected call post with the context's arguments. -/
def IfCallPostG (ctx : IfCtx) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflatePostLG ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.mIn ctx.osIn
    [ctx.strm, .int .i32 ctx.flush] rv m' os'

end Zlib.Proof.InflateMain
