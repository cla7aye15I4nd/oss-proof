import Zlib.Proof.GzwriteInitWire2
import Zlib.Proof.GzwriteInitFail

/-! # `gz_init`: top-level spec from the remaining obligations (`Zlib.Proof.GzwriteInitTop`)

`gzInitSpecW` is the `gz_init` field of `FrozenGzwriteSpecs` (frozen `GzInitPre` / `FrozenGzInitPost`), from the
`deflateInit2_` field (frozen type) and four remaining obligations: the semantic post of the `in` failure
branch (`GzInitInFailSemHyp`), the `out` failure branch VC (`GzInitOutFailHyp`), the rest of the compressed
block (`GzInitDirRestHyp`: allocator stores, `deflateInit2` call, its failure branch, final stores), and the
direct-mode `return 0` post (`GzInitDirectRetHyp`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def GzInitInFailSemHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness), GzInitPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    ∀ n m' os' m'', MallocPost m os [.int .u64 n] .null m' os' →
      Sem.writeVal m' gw.gzBid gzwOffIn (CTy.int IntKind.u8).ptr .null = some m'' →
      ∀ (sb : BlockId) (hle : m''.nextBlock ≤ sb) (base : UInt64),
        GzErrorCorePre prog gEnv m0 os0 (gzwOomMem m'' sb hle base) os'
          [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
        ∀ rv m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwOomMem m'' sb hle base) os'
          [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m2 os2 →
          FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2

theorem gzInitInFail_of_sem {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (HS : GzInitInFailSemHyp prog gEnv m0 os0) :
    GzInitInFailHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D) := by
  intro m os gw hp n m' os' m'' hpo hw kk hkk
  refine gzInit_inFail_vc h (fun sb hle base => ?_)
  obtain ⟨hpre, hpost⟩ := HS m os gw hp n m' os' m'' hpo hw sb hle base
  exact ⟨hpre, fun rv m2 os2 hpo2 => by rw [hkk]; exact hpost rv m2 os2 hpo2⟩

/-- **`gz_init`**: the `gz_init` field of `FrozenGzwriteSpecs`, from the `deflateInit2_` field and the four
remaining obligations. -/
noncomputable def gzInitSpecW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (HS : GzInitInFailSemHyp prog gEnv m0 os0)
    (HOF : GzInitOutFailHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D))
    (HDR : GzInitDirRestHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D))
    (HDT : GzInitDirectRetHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0) :=
  gzInitSpecOfHyps h userExt D (gzInitInFail_of_sem h userExt D HS) (gzInitAfterIn_of h userExt D HOF HDR HDT)

end Zlib.Proof
