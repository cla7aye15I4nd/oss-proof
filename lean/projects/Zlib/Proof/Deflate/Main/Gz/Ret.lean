import Zlib.Proof.Deflate.Main.Gz.CrcA

/-!
# `deflate()` gzip states — the `Z_OK` return after a full output buffer (`Zlib.Proof.DeflateMainGzRet`)

`dmg_ret_post`: with a non-`NULL` header, a step `mA → mC` that leaves `avail_out = 0` gives the `Z_OK` post.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmg_ret_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mA mC : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hmid : DMMid prog gEnv m0 os0 m3 mA os sb soff flush dw lf)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (Fwr3 : ∀ nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aO ≠ 0 ∧ Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))
    (Fin3 : ∀ nI aI nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aI = 0 ∨ (Readable m3 nI aI ∧ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
        SeparatedSlices nI aI nO aO))
    (hA3 : ∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0)
    (hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" ≠ some .null)
    (hst : DMStep prog gEnv m0 os0 mA mC os sb soff dw)
    (hao : readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "avail_out" = some 0)
    (f0 : 0 ≤ flush.toInt)
    (hlf3 : ∀ dw, DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (hE : DeflateMain.DeflateXExtraC prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC) :
    DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC os := by
  refine dmtPostWCL_mk' (fun h => hst.errno (hmid.errno h)) f0 hlf3 hE (dmt_compose 0 hmid.1 hinv3 Fwr3 Fin3 hst (fun aI aI' aO aO' wrap0 hd0 _ h2 _ h4 _ h6 => ?_)) ?_ ?_ ?_ ?_
  · have hA := hA3 aO h2
    rw [hao] at h4; injection h4 with e; subst e
    exact ⟨fun h0 => absurd h0 hA, fun _ _ _ _ _ _ => Or.inr (by omega),
      fun hn => absurd (by rw [← hn]; exact h6) hgz3, fun _ _ _ _ _ heq _ => by omega⟩
  · intro sb2 soff2 fl r2 aI2 aO2 ha _ _ _ _ _ h2 h3
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    rw [hao] at h2; injection h2 with e; omega
  · intro sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha hi hg
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact absurd hg hgz3
  · intro sb2 soff2 fl dw2 aO2 ha hi _ _ f4 hlf' hai hpd
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact (hmid.2.2.2.2.2.1 hai hlf' f4 hpd).elim
  · intro sb2 soff2 fl r2 dw2 aO2 p2 ha _ _ _ h1 h2 _
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    rw [hao] at h1; injection h1 with e; omega

end Zlib.Proof.DeflateMainGz
