import Zlib.Proof.Gzread.Load.Post3

/-! # `gz_load` exit posts: the `gz_state` invariant (`Zlib.Proof.GzreadLoadPost4`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem readNatField?_of_field_eq {tags : TypeEnv} {m m' : Mem} {p : Val} {st fld : String} {n : Nat}
    (heq : readField? tags m' p st fld = readField? tags m p st fld) (h : readNatField? tags m p st fld = some n) :
    readNatField? tags m' p st fld = some n := by
  unfold readNatField? at h ⊢; rw [heq]; exact h

theorem readIntField?_of_field_eq {tags : TypeEnv} {m m' : Mem} {p : Val} {st fld : String} {n : Int}
    (heq : readField? tags m' p st fld = readField? tags m p st fld) (h : readIntField? tags m p st fld = some n) :
    readIntField? tags m' p st fld = some n := by
  unfold readIntField? at h ⊢; rw [heq]; exact h

namespace GzLoadFin
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gw : GzWitness}
  {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {mf : Mem} {osf : OSState}
  {hv : BitVec 32} {again' eof' : Int}

theorem have_ne (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof')
    (hne : hb ≠ gw.gzBid) :
    readField? prog.tags mf (.ptr gw.gzBid 0) "gzFile_s" "have" = readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" := by
  obtain ⟨gblk, hgb, _⟩ := F.step.2.1.2.1
  refine readField?_eq_of_osLocalEffect_ranges F.eff hgb F.gz_ne_err id (fun hs => absurd hs F.gz_ne_str)
    (F.step.1.1.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide) (fun r hr hr1 => ?_)
  rcases F.ranges_ne hne r hr hr1 with h1 | h1 <;> rw [h1] <;> dsimp only <;> rw [sizeofTy_int] <;> decide

theorem have_eq (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof')
    (hg : hb = gw.gzBid) :
    readNatField? prog.tags mf (.ptr gw.gzBid 0) "gzFile_s" "have" = some hv.toNat := by
  have h0 := F.hgzhb hg
  have hrd := F.rd
  rw [hg, h0] at hrd
  unfold readNatField? readField?
  rw [F.step.1.1.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← F.step.1.1.base.prog_tags_eq]
  simp only [bind, Option.bind]
  rw [show Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 from rfl, hrd]
  rfl

end GzLoadFin

end Zlib.Proof
