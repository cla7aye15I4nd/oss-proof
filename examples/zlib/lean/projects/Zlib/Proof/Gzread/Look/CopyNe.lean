import Zlib.Proof.Gzread.Look.ResetInv

/-! # Witness distinctness facts for the `gz_look` raw-copy branch (`Zlib.Proof.GzreadLookCopyNe`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

private theorem gzr_disj_of_nodup {l1 l2 : List BlockId} (h : (l1 ++ l2).Nodup) {a : BlockId}
    (h1 : a ∈ l1) (h2 : a ∈ l2) : False := by
  have hd := (List.nodup_append.mp h).2.2
  first | exact hd h1 h2 | exact hd a h1 a h2 rfl

theorem gzr_ne_out_pre {gw : GzWitness} (hnd : gw.ownedList.Nodup) {ob : BlockId} (hout : gw.out? = some ob)
    {b : BlockId} (hb : b ∈ gw.gzBid :: gw.pathBid :: gw.msg?.toList ++ gw.in?.toList) : b ≠ ob := by
  intro he; subst he
  simp only [GzWitness.ownedList] at hnd
  have hA := (List.nodup_append.mp hnd).1
  exact gzr_disj_of_nodup hA hb (by simp [hout])

theorem gzr_ne_out_stream {gw : GzWitness} (hnd : gw.ownedList.Nodup) {ob : BlockId} (hout : gw.out? = some ob)
    {b : BlockId} (hb : b ∈ GzWitness.streamOwnedList gw.stream?) : b ≠ ob := by
  intro he; subst he
  simp only [GzWitness.ownedList] at hnd
  exact gzr_disj_of_nodup hnd (by simp [hout]) hb

theorem gzr_ne_msg_tail {gw : GzWitness} (hnd : gw.ownedList.Nodup) {mb : BlockId} (hm : gw.msg? = some mb)
    {b : BlockId} (hb : b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream?) : b ≠ mb :=
  fun he => (gw_owned_other_ne hnd hb).2.2 (he ▸ hm)

theorem gzr_path_ne_msg {gw : GzWitness} (hnd : gw.ownedList.Nodup) {mb : BlockId} (hm : gw.msg? = some mb) :
    gw.pathBid ≠ mb := by
  intro he
  simp only [GzWitness.ownedList, hm, ← he] at hnd
  simp only [Option.toList_some, List.cons_append] at hnd
  exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp)

end Zlib.Proof.Gzread
