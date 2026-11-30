import Zlib.Proof.Gzwrite.Base

/-! # Locally corrected `deflateInit2_` post for gzwrite (`Zlib.Proof.GzwriteInitPreds`)

Audit item 21: `DeflateInit2Post2` lets a failed `deflateInit2_` rewrite the whole 112-byte `z_stream`.  The
corrected post keeps the frozen one and, on failure, preserves every `z_stream` field except `msg`, `zalloc`,
`zfree`, `opaque` and `state`, with `state` unchanged or `NULL` (the strongest true clause, per the `deflate()`
side). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

def DeflateInit2PostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenDeflateInit2Post prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ sb soff (r : BitVec 32), args.head? = some (.ptr sb soff) → ret = .int .i32 r → r.toInt ≠ 0 →
    (∀ fld, fld ∉ (["msg", "zalloc", "zfree", "opaque", "state"] : List String) →
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
    (readField? prog.tags m' (.ptr sb soff) "z_stream_s" "state" =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" ∨
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" "state" = some .null)

theorem DeflateInit2PostW.toFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : DeflateInit2PostW prog gEnv m0 os0 m os args ret m' os') :
    FrozenDeflateInit2Post prog gEnv m0 os0 m os args ret m' os' := h.1

end Zlib.Proof

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

/-- What the `gz_init` failure path needs from a failed `deflateInit2_` (audit items 17/21): `avail_in`,
`next_in`, `next_out`, `avail_out` read as before. -/
theorem DeflateInit2PostW.fail_fields {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {rest : List Val} {r : BitVec 32} {m' : Mem} {os' : OSState}
    (h : DeflateInit2PostW prog gEnv m0 os0 m os (.ptr sb soff :: rest) (.int .i32 r) m' os') (hr : r.toInt ≠ 0) :
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" =
        readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" ∧
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" ∧
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" =
        readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ∧
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_out" =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" := by
  obtain ⟨hf, _⟩ := h.2 sb soff r rfl rfl hr
  refine ⟨?_, hf _ (by decide), ?_, hf _ (by decide)⟩
  · unfold readNatField?; rw [hf _ (by decide)]
  · unfold readNatField?; rw [hf _ (by decide)]

end Zlib.Proof
