import Zlib.Proof.Core.RangeFrame
import Zlib.Proof.Deflate.Init.Top

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

/-- The frozen public initializer preserves every disjoint stream in the target's
backing allocation, for arbitrary stream kinds and byte offsets. -/
theorem StreamStateInvAt.of_deflateInit2Post_same_block
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {b : BlockId} {targetOff neighborOff : Int64} {k : StreamKind} {sw : StreamWit}
    {level method wb ml strat streamSz : BitVec 32} {ver rv : Val}
    (hneighbor : StreamStateInvAt prog.tags gEnv m (.ptr b neighborOff) k sw)
    (hblock : (m.blocks b).isSome = true)
    (hoff : 0 ≤ neighborOff.toInt ∧ neighborOff.toInt + zStreamSchema.size < 2 ^ 63)
    (hlayout : StructLayoutOK prog.tags zStreamSchema)
    (hsep : targetOff.toInt + 112 ≤ neighborOff.toInt ∨
      neighborOff.toInt + zStreamSchema.size ≤ targetOff.toInt)
    (howned : ∀ x ∈ sw.ownedList, m'.blocks x = m.blocks x)
    (hroG : ∀ x blk, m.blocks x = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks x = m.blocks x)
    (hwin : ∀ ibw, sw = .inflateBack ibw →
      Writable m' (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits))
    (post : FrozenDeflateInit2Post prog gEnv m0 os0 m os
      [.ptr b targetOff, .int .i32 level, .int .i32 method, .int .i32 wb,
       .int .i32 ml, .int .i32 strat, ver, .int .i32 streamSz] rv m' os') :
    StreamStateInvAt prog.tags gEnv m' (.ptr b neighborOff) k sw := by
  rcases post.1.1 with ⟨_, _, strm, lev, meth, w, mem, st, sz, vp, r, args, _, _, result⟩
  have hp : strm = .ptr b targetOff := by
    have h := congrArg List.head? args
    simpa using h.symm
  subst strm
  have hpres : PreservesOutsideRange m m' b targetOff 112 := by
    rcases result with ⟨_, sb, soff, dw, heq, _, _, _, _, _, _, _, _, _, hpres, _⟩ | fail
    · cases heq
      exact hpres
    · exact fail.2.1 b targetOff rfl
  exact StreamStateInvAt.rangeFrame hneighbor hblock hoff hlayout hpres hsep howned hroG hwin

end Zlib.Proof
