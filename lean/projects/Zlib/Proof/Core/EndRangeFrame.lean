import Zlib.Proof.Core.RangeFrame
import Zlib.Proof.Core.FrozenSpecs

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

/-- The frozen live `deflateEnd` post preserves any distinct stream whose
object is byte-disjoint from the target object in the same allocation. -/
theorem StreamStateInvAt.of_deflateEndLivePost_same_block
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {b : BlockId} {targetOff neighborOff : Int64} {k : StreamKind} {sw : StreamWit}
    {rv : Val}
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
    (post : FrozenDeflateEndLivePost prog gEnv m0 os0 m os
      [.ptr b targetOff] rv m' os') :
    StreamStateInvAt prog.tags gEnv m' (.ptr b neighborOff) k sw := by
  rcases post.1 with ⟨_, _, strm, sb, soff, dw, r, hargs, hptr, _, _, _, _, _, hpres, _⟩
  have hp : strm = .ptr b targetOff := by
    have h := congrArg List.head? hargs
    simpa using h.symm
  subst strm
  cases hp
  exact StreamStateInvAt.rangeFrame hneighbor hblock hoff hlayout hpres hsep howned hroG hwin

end Zlib.Proof
