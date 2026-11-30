import Zlib.Proof.Gzwrite.Zero.Help
import Zlib.Proof.Gzwrite.Zero.Preds

/-! # `gz_comp` keeps the write-handle rest point (`Zlib.Proof.GzwriteCompRestL`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- `gz_comp` on a handle with buffers keeps the rest point (`GzCompPostC`; input consumed from the front). -/
theorem gzw_compPostC_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {tP cX : Bool} {m m' : Mem} {os os' : OSState} {gw : GzWitness} {fl : BitVec 32} {rv : Val} {sz : Nat}
    (hinv : GzStateInvBase tP cX true prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hpo : GzCompPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 fl] rv m' os')
    (hr : GzWriteRest prog.tags m gw.gzBid) : GzWriteRest prog.tags m' gw.gzBid := by
  obtain ⟨gwE, _, _, gwE', hargsE, _, _, _, _, _, _, hszE, PE⟩ := hpo.1.1.1
  have hbE : gwE.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsE; exact hargsE.1.symm
  have hbE' : gwE'.gzBid = gwE.gzBid := PE.2.2.2.1
  obtain ⟨ib, _, nI, aI, _, hinF, _, _, hni, hav, _⟩ := gzw_inClause_of_inv hinv hmode hsz hpos
  obtain ⟨_, hsz5, _, nI', aI', hni', hav', hle, heqc, hltc, _⟩ :=
    hszE sz nI aI (by rw [hbE]; exact hsz) hpos (by rw [hbE]; exact hni) (by rw [hbE]; exact hav)
  rw [hbE', hbE] at hsz5 hni' hav'
  have hin' : readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hpo.1.2 gw.gzBid sz rfl hsz hpos]; exact hinF
  have hsz_lt := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hsz
  intro size' hsz' _ _ inBid' hinX nX aX hniX haX
  rw [hsz5] at hsz'; cases hsz'
  rw [hin'] at hinX
  have e5 : ib = inBid' := by injection hinX with h1; injection h1
  subst e5
  rw [hni'] at hniX; cases hniX
  rw [hav'] at haX; cases haX
  rcases hr sz hsz hpos hmode ib hinF nI aI hni hav with ⟨h0, hc0⟩ | ⟨o, rfl, hoa⟩
  · have : aI' = aI := by omega
    subst this
    rw [heqc rfl]; exact Or.inl ⟨h0, hc0⟩
  · by_cases heq : aI' = aI
    · subst heq; rw [heqc rfl]; exact Or.inr ⟨o, rfl, hoa⟩
    · have hlt : aI' < aI := by omega
      obtain ⟨ib2, ioff, hnI, hnI', _⟩ := hltc hlt
      simp only [Val.ptr.injEq] at hnI; obtain ⟨rfl, rfl⟩ := hnI
      have hoT := gzw_int64_ofNat_toInt (a := o) (by omega)
      have hcast : (Int64.ofNat o).toInt + ((aI : Int) - (aI' : Int)) =
          ((o + (aI - aI') : Nat) : Int) := by rw [hoT]; omega
      have hni2 : nI' = .ptr ib (Int64.ofNat (o + (aI - aI'))) := by
        rw [hnI']; first | (rw [hcast]; rfl) | (simp only [hcast]; rfl) | (rw [gzw_int64_ofNat_eq_ofInt]; congr 2; omega)
      by_cases ha0 : aI' = 0
      · exact Or.inl ⟨ha0, Or.inr ⟨o + (aI - aI'), by omega, hni2⟩⟩
      · exact Or.inr ⟨o + (aI - aI'), hni2, by omega⟩

end Zlib.Proof
