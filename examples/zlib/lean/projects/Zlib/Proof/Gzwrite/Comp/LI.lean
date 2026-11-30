import Zlib.Proof.Gzwrite.Comp.Top

/-! # The concrete compressed-loop invariant of `gz_comp` (`Zlib.Proof.GzwriteCompLI`)

`GzCompLI` is the loop invariant at the head of `do { ... } while (have)`, relative to the loop-entry state
`(mm, osm)`; `GzCompTermHypC` is the isolated termination hypothesis instantiated with it. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- Loop invariant of the compressed loop: library globals, the `gz_state` / `z_stream` layouts, a fixed
`size ≥ 8`, a live deflate state with no gzip header, the output window `[out, out + size)` with
`x.next ≤ next_out = out + (size − avail_out)`, and the frame (blocks other than `gz_state`, `errno`, the deflate
owned blocks and the output buffer are those of the loop entry). -/
def GzCompLI (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (gz : BlockId) (_flush : BitVec 32) (mm : Mem) (_osm : OSState) (m : Mem) (os : OSState) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty ∧
  StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty ∧
  ∃ (sz : Nat) (dw : DeflateWitness) (ob : BlockId) (o2 ao : Nat),
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧ 8 ≤ sz ∧
    readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some sz ∧
    DeflateStateInv prog.tags gEnv m (.ptr gz 136) dw ∧
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
    readField? prog.tags m (.ptr gz 0) "gz_state" "out" = some (.ptr ob 0) ∧
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao ∧ ao ≤ sz ∧
    readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr ob (Int64.ofNat (sz - ao))) ∧
    readField? prog.tags m (.ptr gz 0) "gzFile_s" "next" = some (.ptr ob (Int64.ofNat o2)) ∧ o2 ≤ sz - ao ∧
    (∃ oblk, m.blocks ob = some oblk ∧ sz ≤ oblk.size) ∧ ob ≠ gz ∧ ob ≠ os0.errnoBlk ∧
    ∀ b, b ≠ gz → b ≠ os0.errnoBlk → b ∉ dw.ownedList → b ≠ ob → m.blocks b = mm.blocks b

/-- `GzCompTermHyp` for the concrete invariant. -/
abbrev GzCompTermHypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  GzCompTermHyp prog gEnv m0 os0 (GzCompLI prog gEnv m0 os0)

end Zlib.Proof
