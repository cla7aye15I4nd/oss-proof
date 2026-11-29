import Zlib.Proof.GzreadDcTailX
import Zlib.Proof.GzreadLookCopyVC

/-! # `gz_decomp` (4): the tail obligation `GzdTailObl` from an exit state (`Zlib.Proof.GzreadDcTailY`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- The `eof` alternative of the coherent post at memory `M`. -/
def GzdEofCl (tags : TypeEnv) (gz : BlockId) (M : Mem) : Prop :=
  (∃ eof', readIntField? tags M (.ptr gz 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
    readNatField? tags M (.ptr gz 136) "z_stream_s" "avail_in" = some 0

/-- The budget alternative of the coherent post at memory `M` (entry `m`, `os`, `gw`). -/
def GzdBudCl (tags : TypeEnv) (m : Mem) (os : OSState) (gw : GzWitness) (M : Mem) (os2 : OSState) : Prop :=
  ∀ rb, os.readBudget = some rb →
    ∃ rb', os2.readBudget = some rb' ∧
      (rb' < rb ∨
        (rb' = rb ∧
          ∀ availIn0 availIn',
            readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
            readNatField? tags M (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
            availIn' ≤ availIn0 ∧
            ((∃ iw, gw.stream? = some (.inl iw) ∧
                readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 ∧
                readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "bits" = some 0) →
              availIn' < availIn0)))

theorem gzd_eofCl_congr {tags : TypeEnv} {gz : BlockId} {M M' : Mem}
    (he : readField? tags M' (.ptr gz 0) "gz_state" "eof" = readField? tags M (.ptr gz 0) "gz_state" "eof")
    (ha : readField? tags M' (.ptr gz 136) "z_stream_s" "avail_in" = readField? tags M (.ptr gz 136) "z_stream_s" "avail_in")
    (h : GzdEofCl tags gz M) : GzdEofCl tags gz M' := by
  unfold GzdEofCl at h ⊢
  rw [gzd_readInt_congr he, gzd_readNat_congr ha]; exact h

theorem gzd_budCl_congr {tags : TypeEnv} {m : Mem} {os : OSState} {gw : GzWitness} {M M' : Mem} {os2 : OSState}
    (ha : readField? tags M' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      readField? tags M (.ptr gw.gzBid 136) "z_stream_s" "avail_in")
    (h : GzdBudCl tags m os gw M os2) : GzdBudCl tags m os gw M' os2 := by
  unfold GzdBudCl at h ⊢
  rw [gzd_readNat_congr ha]; exact h

theorem gzd_readNat_u32_set {tags : TypeEnv} {m : Mem} {gz : BlockId} {vals : FieldVals} {k : Nat} (hk : k < 2 ^ 32)
    (hfs : StructAt tags m gz 0 gzFileSchema true vals) (hv : vals "have" = some (.int .u32 (BitVec.ofNat 32 k))) :
    readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some k := by
  have e : readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some (BitVec.ofNat 32 k).toNat := by
    unfold readNatField?
    rw [gzL_structAt_readField? hfs rfl (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) hv]; rfl
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

end Zlib.Proof.GzreadDc
