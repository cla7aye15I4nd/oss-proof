import Zlib.Proof.Deflate.Main.Trl.Done

/-!
# `deflate()` — `DMExtra` across a header step (`Zlib.Proof.DeflateMainGzExtra`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

def dmgXFields : List String :=
  ["sym_next", "sym_end", "strstart", "block_start", "level", "last_flush", "matches", "lookahead", "hash_size"]

theorem dmg_extra_tr {prog : Prog} {gEnv : Env} {m0 mA mB : Mem} {sb : BlockId} {soff : Int64}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hx : DMExtra prog gEnv m0 mA [.ptr sb soff, .int .i32 flush])
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hinvB : DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw)
    (hT : ∀ fld, fld ∈ dmgXFields → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld)
    (hbvB : ∀ z, readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "bi_valid" = some z → z < 8)
    (hhd : mB.blocks dw.headBid = mA.blocks dw.headBid)
    (hpo : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0)) :
    DMExtra prog gEnv m0 mB [.ptr sb soff, .int .i32 flush] := by
  have rN : ∀ fld, fld ∈ dmgXFields → readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h => by unfold readNatField?; rw [hT fld h]
  have rI : ∀ fld, fld ∈ dmgXFields → readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h => by unfold readIntField?; rw [hT fld h]
  refine ⟨hx.zerr, fun sb' soff' fl dw' ha hi sn se ss bs lvl bv h1 h2 h3 h4 h5 h6 => ?_,
    fun sb' soff' fl dw' ha hi lfv h1 => ?_, fun sb' soff' fl dw' ha hi h1 => ?_,
    fun sb' soff' fl dw' ha hi lvl mt h1 h2 hc => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinvB hi; subst e
    rw [rN _ (by simp [dmgXFields])] at h1 h2 h3
    rw [rI _ (by simp [dmgXFields])] at h4 h5
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13, _⟩ :=
      hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨c1, c2, c3, _⟩ := hx.st _ _ _ _ rfl hinvA sn se ss bs lvl _ h1 h2 h3 h4 h5 r13
    exact ⟨c1, c2, c3, hbvB bv h6⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinvB hi; subst e
    rw [rI _ (by simp [dmgXFields])] at h1
    exact hx.lastFlushRange _ _ _ _ rfl hinvA lfv h1
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinvB hi; subst e
    exact hpo h1
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinvB hi; subst e
    rw [rI _ (by simp [dmgXFields])] at h1
    rw [rN _ (by simp [dmgXFields])] at h2
    have hA := hx.m11 _ _ _ _ rfl hinvA lvl mt h1 h2 hc
    intro ss look hsize g1 g2 g3 i hi'
    rw [rN _ (by simp [dmgXFields])] at g1 g2 g3
    obtain ⟨hv, e1, e2⟩ := hA ss look hsize g1 g2 g3 i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhd]; exact e1, e2⟩

end Zlib.Proof.DeflateMainGz
