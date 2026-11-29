import Zlib.Proof.GzwriteApiStep
import Zlib.Proof.GzwriteWrBase
import Zlib.Proof.GzwriteWrW3

/-! # The write-handle rest point (`Zlib.Proof.GzwriteApiRest`)

`GzwaRest` is the body of the frozen `GzWriteRest` (the per-handle rest-point clause of `ZlibInv`): for a write
handle with buffers, `next_in − in + avail_in ≤ size`, or `avail_in = 0` with `next_in` null or within `size`.
`gzwa_rest_comp`: `gz_comp` on a handle with buffers keeps it (input consumed from the front). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

theorem gzwa_i64_ofNat_toInt {x : Nat} (hx : x < 2 ^ 63) : (Int64.ofNat x).toInt = (x : Int) := by
  change (BitVec.ofNat 64 x).toInt = (x : Int)
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem gzwa_in_field {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ ib blk, gw.in? = some ib ∧ m.blocks ib = some blk ∧ 2 * sz ≤ blk.size ∧
      readField? tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨_, _, inBid, inBlk, hinw, hin_m, _, _, hin_sz, _, hin_f, _⟩ := hwrite ⟨hpos, rfl⟩
  exact ⟨inBid, inBlk, hinw, hin_m, hin_sz, hin_f⟩

/-- The rest point gives the tight clause `gz_write`'s pre asks for. -/
theorem gzwa_tight_of_rest {tP cX : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX true tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hr : GzwaRest tags m gw.gzBid) : GzwwTight tags m gw.gzBid := by
  intro sz hsz hpos
  obtain ⟨ib, _, _, _, _, hin⟩ := gzwa_in_field hinv hmode hsz hpos
  obtain ⟨_, _, _, _, _, nI, aI, hni, hav, _⟩ := gzww_inClause_of_inv hinv hmode hsz hpos
  rcases hr sz hsz hpos hmode ib hin nI aI hni hav with ⟨h0, _⟩ | ⟨o, rfl, ho⟩
  · exact ⟨nI, aI, hni, hav, Or.inl h0⟩
  · exact ⟨_, aI, hni, hav, Or.inr ⟨ib, o, rfl, ho⟩⟩

end Zlib.Proof.GzwriteApi

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

/-- `gz_comp` on a handle with buffers keeps the rest point (the input is consumed from the front). -/
theorem gzwa_rest_comp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m4 m5 : Mem} {os4 os5 : OSState} {gw4 gw5 : GzWitness} {fl : BitVec 32} {rv : Val} {sz : Nat}
    (hinv4 : GzStateInvBase true true true prog.tags gEnv m4 gw4)
    (hmode4 : readIntField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "mode" = some 31153)
    (hP : GzCompPost prog gEnv m0 os0 m4 os4 [.ptr gw4.gzBid 0, .int .i32 fl] rv m5 os5)
    (S : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m4 os4 gw4 m5 os5 gw5) (hin5 : gw5.in? = gw4.in?)
    (hsz : readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hr : GzwaRest prog.tags m4 gw4.gzBid) : GzwaRest prog.tags m5 gw4.gzBid := by
  obtain ⟨gwE, flE, r, gwE', hargsE, _, _, _, _, _, _, hszE, PE⟩ := hP
  have hbE : gwE.gzBid = gw4.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsE; exact hargsE.1.symm
  have hbE' : gwE'.gzBid = gwE.gzBid := PE.2.2.2.1
  have hb5 : gw5.gzBid = gw4.gzBid := S.1.2.2.2.1
  obtain ⟨inBid4, inBlk4, hinw4, hb4, hle4, nextIn, availIn, hni, hav, _⟩ :=
    gzww_inClause_of_inv hinv4 hmode4 hsz hpos
  obtain ⟨ib4', _, hinw4', _, _, hin4⟩ := gzwa_in_field hinv4 hmode4 hsz hpos
  rw [hinw4] at hinw4'; cases hinw4'
  obtain ⟨_, hsz5, _, nextIn', availIn', hni', hav', hle, heqc, hltc, _⟩ :=
    hszE sz nextIn availIn (by rw [hbE]; exact hsz) hpos (by rw [hbE]; exact hni) (by rw [hbE]; exact hav)
  rw [hbE', hbE] at hsz5 hni' hav'
  have hsz_lt := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hsz
  intro size' hsz' hpos' hmode' inBid' hin' nI' aI' hniA haA
  rw [hsz5] at hsz'; cases hsz'
  rw [hni'] at hniA; cases hniA
  rw [hav'] at haA; cases haA
  have hinv5 := S.1.2.2.2.2.2.1
  have hmode5 : readIntField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "mode" = some 31153 := by
    rw [hb5]; exact hmode'
  obtain ⟨ib5, _, hinw5, _, _, hin5f⟩ := gzwa_in_field hinv5 hmode5 (by rw [hb5]; exact hsz5) hpos
  rw [hb5, hin'] at hin5f
  have e5 : inBid' = ib5 := by injection hin5f with h1; injection h1
  subst e5
  rw [hin5, hinw4] at hinw5
  have e6 : inBid4 = inBid' := Option.some.inj hinw5
  subst e6
  rcases hr sz hsz hpos hmode4 inBid4 hin4 nextIn availIn hni hav with ⟨h0, hc0⟩ | ⟨o, rfl, hoa⟩
  · have : availIn' = availIn := by omega
    subst this
    rw [heqc rfl]; exact Or.inl ⟨h0, hc0⟩
  · by_cases heq : availIn' = availIn
    · subst heq; rw [heqc rfl]; exact Or.inr ⟨o, rfl, hoa⟩
    · have hlt : availIn' < availIn := by omega
      obtain ⟨ib, ioff, hnI, hnI', _⟩ := hltc hlt
      simp only [Val.ptr.injEq] at hnI; obtain ⟨rfl, rfl⟩ := hnI
      have hoT := gzwa_i64_ofNat_toInt (x := o) (by omega)
      have hcast : (Int64.ofNat o).toInt + ((availIn : Int) - (availIn' : Int)) =
          ((o + (availIn - availIn') : Nat) : Int) := by rw [hoT]; omega
      have hni2 : nextIn' = .ptr inBid4 (Int64.ofNat (o + (availIn - availIn'))) := by
        rw [hnI']; first | (rw [hcast]; rfl) | (simp only [hcast]; rfl)
      by_cases ha0 : availIn' = 0
      · exact Or.inl ⟨ha0, Or.inr ⟨o + (availIn - availIn'), by omega, hni2⟩⟩
      · exact Or.inr ⟨o + (availIn - availIn'), hni2, by omega⟩

/-- Named lower-layer obligation (W20): `gz_zero` keeps the rest point (its loop resets `next_in = in` with
`avail_in = n ≤ size` before each `gz_comp`, and both exits leave the tight clause). -/
def GzwaZeroRestHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (rv : Val) (m' : Mem) (os' : OSState),
    GzZeroPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzZeroPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os' →
    GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m' gw.gzBid

/-- Named lower-layer obligation (W20): `gz_comp` on a handle without buffers (it runs `gz_init`, which sets
`next_in = NULL`, `avail_in = 0`) ends at a rest point. -/
def GzwaComp0RestHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fl : BitVec 32) (rv : Val) (m' : Mem) (os' : OSState),
    GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 fl] →
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
    GzCompPostC2 prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 fl] rv m' os' →
    GzwaRest prog.tags m' gw.gzBid

/-- `gz_comp` keeps the rest point. -/
theorem gzwa_rest_compC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (HC0 : GzwaComp0RestHyp prog gEnv m0 os0)
    {m4 m5 : Mem} {os4 os5 : OSState} {gw4 : GzWitness} {fl : BitVec 32} {rv : Val}
    (hpre4 : GzWriteStepPre prog gEnv m0 os0 m4 os4 gw4)
    (hcpre : GzCompPre prog gEnv m0 os0 m4 os4 [.ptr gw4.gzBid 0, .int .i32 fl])
    (hpo : GzCompPostC2 prog gEnv m0 os0 m4 os4 [.ptr gw4.gzBid 0, .int .i32 fl] rv m5 os5)
    (hr : GzwaRest prog.tags m4 gw4.gzBid) : GzwaRest prog.tags m5 gw4.gzBid := by
  obtain ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩ := hpre4
  have hpreF : GzWriteStepPreCore false prog gEnv m0 os0 m4 os4 gw4 :=
    ⟨hlib4, GzStateInvBase.weaken id id (fun _ => rfl) hinv4, hmode4, hfresh4, hsv4, hms4⟩
  obtain ⟨s, hs⟩ : ∃ s, readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" = some s := by
    have hi := hinv4
    rcases hi with ⟨_, _, _, _, _, _, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩
    exact ⟨size, f3⟩
  by_cases hs0 : s = 0
  · subst hs0; exact HC0 m4 os4 gw4 fl rv m5 os5 hcpre hs hpo
  · obtain ⟨gw5, _, hin5, _, S⟩ := hpo.1.2 gw4 fl rfl hpreF s hs (by omega)
    exact gzwa_rest_comp h hinv4 hmode4 hpo.1.1.1.1 S hin5 hs (by omega) hr

/-- The lower-layer rest-point obligations (W20). -/
def GzwaLowerRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  GzwaZeroRestHyp prog gEnv m0 os0 ∧ GzwaComp0RestHyp prog gEnv m0 os0

/-- The rest clause after consuming `aI - aI'` bytes from the front. -/
theorem gzwa_restclause_step {nI nI' : Val} {aI aI' B : Nat} {ib : BlockId} (hB : B < 2 ^ 62)
    (hcl : (aI = 0 ∧ (nI = .null ∨ ∃ o ≤ B, nI = .ptr ib (Int64.ofNat o))) ∨
      (∃ o : Nat, nI = .ptr ib (Int64.ofNat o) ∧ o + aI ≤ B))
    (hle : aI' ≤ aI) (h19 : aI' = aI → nI' = nI)
    (h20 : aI' < aI → ∃ ib2 ioff, nI = .ptr ib2 ioff ∧ nI' = .ptr ib2 (Int64.ofInt (ioff.toInt + (aI - aI')))) :
    (aI' = 0 ∧ (nI' = .null ∨ ∃ o ≤ B, nI' = .ptr ib (Int64.ofNat o))) ∨
      (∃ o : Nat, nI' = .ptr ib (Int64.ofNat o) ∧ o + aI' ≤ B) := by
  by_cases heq : aI' = aI
  · rw [h19 heq, heq]; exact hcl
  have hlt : aI' < aI := Nat.lt_of_le_of_ne hle heq
  obtain ⟨ib2, ioff, hp, hp'⟩ := h20 hlt
  rcases hcl with ⟨ha0, _⟩ | ⟨o, ho, hoa⟩
  · exact absurd ha0 (by omega)
  rw [ho] at hp
  simp only [Val.ptr.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hoT := gzwa_i64_ofNat_toInt (x := o) (by omega)
  have hcast : (Int64.ofNat o).toInt + ((aI : Int) - (aI' : Int)) = ((o + (aI - aI') : Nat) : Int) := by
    rw [hoT]; omega
  have hp2 : nI' = .ptr ib (Int64.ofNat (o + (aI - aI'))) := by
    rw [hp']; first | (rw [hcast]; rfl) | (simp only [hcast]; rfl)
  by_cases ha' : aI' = 0
  · exact Or.inl ⟨ha', Or.inr ⟨o + (aI - aI'), by omega, hp2⟩⟩
  · exact Or.inr ⟨o + (aI - aI'), hp2, by omega⟩

/-- `gz_write`'s tight pre from the rest point at the call. -/
theorem gzwa_preT_of_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gz : BlockId} {bufPtr : Val} {len : BitVec 64}
    (hp : GzWritePre prog gEnv m0 os0 m os [.ptr gz 0, bufPtr, .int .u64 len]) (hr : GzwaRest prog.tags m gz) :
    GzWritePreT prog gEnv m0 os0 m os [.ptr gz 0, bufPtr, .int .u64 len] := by
  refine ⟨hp, fun gz' hhd => ?_⟩
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hhd
  subst hhd
  obtain ⟨gw, _, _, hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgz, _⟩ := hargs
  rw [hgz] at hr ⊢
  exact gzwa_tight_of_rest hstep.2.1 hstep.2.2.1 hr

/-- Lower-layer rest point after `gz_init` (both exits): `avail_in = 0`, `next_in = NULL` on success, `size = 0`
on failure. -/
def GzwaInitRestHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (rv : Val) (m' : Mem) (os' : OSState),
    GzInitPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzInitPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os' →
    GzwaRest prog.tags m' gw.gzBid

/-- Named obligation on this layer's own `gz_write` (W20): it ends at a rest point. -/
def GzwaWriteRestHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (gz : BlockId) (bufPtr : Val) (len : BitVec 64) (rv : Val) (m' : Mem) (os' : OSState),
    GzWritePreT prog gEnv m0 os0 m os [.ptr gz 0, bufPtr, .int .u64 len] →
    GzWritePostC prog gEnv m0 os0 m os [.ptr gz 0, bufPtr, .int .u64 len] rv m' os' →
    GzwaRest prog.tags m gz → GzwaRest prog.tags m' gz

/-- A rest point from the four field values. -/
theorem gzwa_rest_of_vals {tags : TypeEnv} {m : Mem} {gz : BlockId} {sz : Nat} {ib : BlockId} {nI : Val} {aI : Nat}
    (hsz : readNatField? tags m (.ptr gz 0) "gz_state" "size" = some sz)
    (hin : readField? tags m (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI)
    (hav : readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some aI)
    (hc : (aI = 0 ∧ (nI = .null ∨ ∃ o ≤ sz, nI = .ptr ib (Int64.ofNat o))) ∨
      (∃ o : Nat, nI = .ptr ib (Int64.ofNat o) ∧ o + aI ≤ sz)) :
    GzwaRest tags m gz := by
  intro size hs _ _ inBid hin' nI' aI' hni' hav'
  rw [hsz] at hs; cases hs
  rw [hin] at hin'; cases hin'
  rw [hni] at hni'; cases hni'
  rw [hav] at hav'; cases hav'
  exact hc

/-- `GzwaWriteRestHyp` holds: `GzWritePostC` carries the rest implication. -/
theorem gzwa_writeRest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    GzwaWriteRestHyp prog gEnv m0 os0 := by
  intro m os gz bufPtr len rv m' os' hpre hpo hr
  obtain ⟨⟨gw, b, l, hargs, hstep, _, _⟩, _⟩ := hpre
  obtain ⟨_, _, _, hR⟩ := hpo.2 gw b l hargs hstep
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgz, _, _⟩ := hargs
  subst hgz
  exact hR hr

end Zlib.Proof.GzwriteApi
