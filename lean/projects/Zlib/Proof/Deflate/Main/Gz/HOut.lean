import Zlib.Proof.Deflate.Main.Gz.Ret

/-!
# `deflate()` HCRC_STATE — `DMGzIfOut 4` after the `hcrc` branch (`Zlib.Proof.DeflateMainGzHOut`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

/-- A non-`NULL`-header step keeps `DMMid` (`dmt_compose` at `Z_STREAM_ERROR`). -/
theorem dmg_mid_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mA mE : Mem} {os : OSState}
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
    (hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" ≠ some .null)
    (hst : DMStep prog gEnv m0 os0 mA mE os sb soff dw)
    (hinvE : DeflateStateInv prog.tags gEnv mE (.ptr sb soff) dw)
    (hxE : DMExtra prog gEnv m0 mE [.ptr sb soff, .int .i32 flush])
    (hlfE : readIntField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt)
    (h666 : readIntField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666)
    (hsymE : readNatField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) :
    DMMid prog gEnv m0 os0 m3 mE os sb soff flush dw lf := by
  refine ⟨dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hst (fun aI aI' aO aO' wrap0 hd0 _ _ _ _ _ h6 =>
      ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide),
        fun hn => absurd (by rw [← hn]; exact h6) hgz3, fun _ _ _ _ hr => absurd rfl hr⟩),
    fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha hi hg => ?_, hinvE, hxE, hlfE, hmid.2.2.2.2.2.1,
    fun h => absurd h h666, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 hsymE,
    fun he => hst.errno (hmid.errno he)⟩
  obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
  have e := deflateStateInv_unique_de hinv3 hi; subst e
  exact absurd hg hgz3

end Zlib.Proof.DeflateMainGz
