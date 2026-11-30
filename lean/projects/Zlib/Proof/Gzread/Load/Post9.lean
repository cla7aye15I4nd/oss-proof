import Zlib.Proof.Gzread.Load.Post8

/-! # `gz_load` exit posts: precondition bundle and prologue+loop footprint (`Zlib.Proof.GzreadLoadPost9`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `GzLoadPre` with its witness fixed. -/
structure GzLoadPreW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) : Prop where
  step : GzReadStepPre prog gEnv m0 os0 m os gw
  cell : TypedCell prog.tags m (.ptr hb hoff) (.int .u32)
  hpath : hb ≠ gw.pathBid
  hmsg : ∀ mb, gw.msg? = some mb → hb ≠ mb
  he : hb ≠ os.errnoBlk
  hs : ∀ b, os.strerrorBlk = some b → hb ≠ b
  hstrm : ∀ b ∈ GzWitness.streamOwnedList gw.stream?, hb ≠ b
  hin : ∀ b, gw.in? = some b → hb ≠ b
  hout : ∀ b, gw.out? = some b → hb ≠ b
  hgzhb : hb = gw.gzBid → hoff = 0
  wr : Writable m (.ptr bb (Int64.ofNat bo)) len.toNat
  bo_lt : bo + len.toNat < 2 ^ 63
  disj : DisjointFrom (.ptr bb (Int64.ofNat bo)) (fun b =>
      b = gw.gzBid ∨ b = gw.pathBid ∨ gw.msg? = some b ∨
      b ∈ GzWitness.streamOwnedList gw.stream? ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b)
  gzc : hb = gw.gzBid →
      ∃ sz ob, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧
        gw.out? = some ob ∧ Val.ptr bb (Int64.ofNat bo) = .ptr ob 0 ∧ len.toNat ≤ 2 * sz ∧
        readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0)
  disj2 : DisjointFrom (.ptr bb (Int64.ofNat bo)) (fun b => b = hb)
  pos1 : hb = gw.gzBid → ∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      0 ≤ xPos ∧ xPos + (len.toNat : Int) ≤ 2 ^ 63
  eof2 : ∀ eof, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some eof → eof ≠ 0 →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0
  sz : ∃ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz

theorem GzLoadPre.toW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gz bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64}
    (hp : GzLoadPre prog gEnv m0 os0 m os [.ptr gz 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff])
    (hbo : bo + len.toNat < 2 ^ 63) :
    ∃ gw, gw.gzBid = gz ∧ GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff := by
  obtain ⟨gw, bufPtr, len', havePtr, hb', hoff', hargs, hstep, hhp, hcell, h1, h2, h3, h4, h5, h6, h7, h8, hwr, hdisj,
    hgzc, hdisj2, hpos1, heof2, hsz⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgz, rfl, hleq, rfl⟩ := hargs
  have hlen : len = len' := by cases hleq; rfl
  subst hlen
  simp only [Val.ptr.injEq] at hhp
  obtain ⟨rfl, rfl⟩ := hhp
  exact ⟨gw, hgz.symm, ⟨hstep, hcell, h1, h2, h3, h4, h5, h6, h7, h8, hwr, hbo, hdisj, hgzc, hdisj2, hpos1, heof2, hsz⟩⟩

end Zlib.Proof
