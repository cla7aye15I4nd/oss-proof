import Zlib.Proof.Gzwrite.Comp.Spec

/-! # `gz_comp` entry: the `gz_init` precondition from `GzCompPre` when `size == 0`
(`Zlib.Proof.GzwriteCompEntryPre`)

`GzCompPre` carries the write step invariant with `checkWriteIn = false`; `GzInitPre` needs `checkWriteIn = true`.
The `checkWriteIn` clause sits under `0 < size`, so it is vacuous when `size = 0`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem GzStateInvBase.checkWriteIn_of_size0 {tP cX : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX false tags gEnv m gw)
    (h0 : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) :
    GzStateInvBase tP cX true tags gEnv m gw := by
  rcases h with ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  have hs : size = 0 := by rw [h0] at f3; cases f3; rfl
  refine ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, fun hw => absurd hw.1 (by omega)⟩

theorem gzInitPre_of_gzCompPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {flush : BitVec 32}
    (hp : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (h0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) :
    GzInitPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] := by
  obtain ⟨gw', flush', hargs, ⟨hlib, hinv, hmode, hfresh, hstr, hsafe⟩, _⟩ := hp
  have hg : gw'.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1.symm
  refine ⟨gw', by rw [hg], ⟨hlib, GzStateInvBase.checkWriteIn_of_size0 hinv (by rw [hg]; exact h0), hmode, hfresh, hstr,
    hsafe⟩, by rw [hg]; exact h0⟩

end Zlib.Proof
