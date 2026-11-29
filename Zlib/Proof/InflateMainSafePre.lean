import Zlib.Proof.InflateMainCtxMk
import Zlib.Proof.InflateSyncCopy

/-!
# `Zlib.Proof.InflateMainSafePre` — `InflatePreG` from `inflate_contract.pre` and `ZlibInv`

Every clause follows from the contract's `requires` and `ZlibInv` (G1 `HeadLastZero` from
`InflateStateInv.headLastZero`), except one fact not (yet) in `InflateStateInv` (`IfInvGap`):
* G56: mode EXTRA ⇒ `flags` is non-negative (the contract states the `extra_len` bound with
  `flags` read as a natural number, `IfHeadContract` with the raw `i32`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- Invariant gap G56 (G1 `HeadLastZero` is now `InflateStateInv.headLastZero`). -/
def IfInvGap (prog : Prog) (gEnv : Env) : Prop :=
  ∀ (m : Mem) (sb : BlockId) (iw : InflateWitness),
    InflateStateInv prog.tags gEnv m (.ptr sb 0) iw →
    readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some 16185 →
      ∃ fl, readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "flags" = some fl

private theorem ifsp_dj {p : Val} {A B : BlockSet} (h : DisjointFrom p A) (hBA : ∀ b, B b → A b) :
    DisjointFrom p B := fun b hb hB => h b hb (hBA b hB)

private theorem ifsp_ready {tags : TypeEnv} {A B : BlockSet} {m : Mem} {hd : Val}
    (h : InflateHeaderReady tags A m hd) (hBA : ∀ b, B b → A b) : InflateHeaderReady tags B m hd := by
  obtain ⟨htc, hdj, hel, ep, emax, np, nmax, cp, cmax, h1, h2, h3, h4, h5, h6, he, hn, hc, rest⟩ := h
  refine ⟨htc, ifsp_dj hdj hBA, hel, ep, emax, np, nmax, cp, cmax, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, rest⟩
  · rcases he with e | ⟨w, d⟩
    · exact Or.inl e
    · exact Or.inr ⟨w, ifsp_dj d hBA⟩
  · rcases hn with e | ⟨w, d⟩
    · exact Or.inl e
    · exact Or.inr ⟨w, ifsp_dj d hBA⟩
  · rcases hc with e | ⟨w, d⟩
    · exact Or.inl e
    · exact Or.inr ⟨w, ifsp_dj d hBA⟩

private theorem ifsp_flags {tags : TypeEnv} {m : Mem} {p : Val} {fl : BitVec 32} {n : Nat}
    (hf : readField? tags m p "inflate_state" "flags" = some (.int .i32 fl))
    (hn : readNatField? tags m p "inflate_state" "flags" = some n)
    (hb : (fl &&& 0x400#32) ≠ 0#32) : n &&& 1024 ≠ 0 := by
  unfold readNatField? at hn
  rw [hf] at hn
  simp only [bind, Option.bind] at hn
  have hsg : IntKind.i32.signed = true := rfl
  simp only [hsg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hn
  split at hn
  · rename_i h0
    injection hn with hn
    have hnat : fl.toInt.toNat = fl.toNat := by
      have e := BitVec.toInt_eq_toNat_cond fl
      have hl := fl.isLt
      have h0' : (0 : Int) ≤ fl.toInt := h0
      split at e <;> omega
    erw [hnat] at hn
    subst hn
    intro hz
    apply hb
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact hz
  · cases hn

/-- `InflatePreG` at a call of `inflate()` satisfying the contract. -/
theorem ifs_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hG : IfInvGap prog gEnv)
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {args : List Val}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hcp : Zlib.Inflate.inflate_contract.pre prog.tags owned v m args) :
    InflatePreG prog gEnv m0 os0 m os args := by
  dsimp only [Zlib.Inflate.inflate_contract] at hcp
  split at hcp
  case h_2 => exact hcp.elim
  rename_i strm bv
  obtain ⟨hsr, hrest⟩ := hcp
  refine ⟨hInv.toLibGlobalsOk, strm, bv, rfl, ?_⟩
  rcases hsr with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, hdisj, hti, hto, nIn, avIn, nOut, avOut,
    hni, hai, hno, hao, hinb, houtb, hio⟩
  · exact Or.inl rfl
  simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
  obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hkind, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
  cases sw with
  | deflate _ | inflateBack _ => cases hkind
  | inflate iw =>
  have hiw : InflateStateInv prog.tags gEnv m (.ptr sb 0) iw := hsw_inv
  obtain ⟨hm0, hne_e⟩ := Zlib.Proof.InflateSyncCopy.zStream_cell_fresh_m0 h hInv htc
  have hown : ∀ b, (b ∈ iw.ownedList ∨ b = sb) → owned b ∨ PtrBlock (Val.ptr sb 0) = some b := by
    rintro b (hb | rfl)
    · exact Or.inl (hsw_own b hb)
    · exact Or.inr rfl
  have hHLZ := hiw.headLastZero
  have hFl := hG m sb iw hiw
  have hst : readField? prog.tags m (.ptr sb 0) "z_stream_s" "state" = some (.ptr iw.stBid 0) := hiw.2.2.1
  rcases hrest with hnull | hrest
  · cases hnull
  have hR := fun hd hhd => hrest _ hst hd hhd
  refine Or.inr ⟨sb, 0, iw, nIn, nOut, avIn, avOut, rfl, htc, hiw, hti, hto,
    fun hm => hnot_sb (hsw_own sb hm), hfr, hm0, hne_e, hni, hai, hno, hao, ?_, ?_, hio, ?_, ?_, hHLZ⟩
  · rcases hinb with h0 | ⟨hr, hd⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hr, ifsp_dj hd hown⟩
  · rcases houtb with h0 | ⟨hw, hd⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hw, ifsp_dj hd hown⟩
  · intro hz ws hws
    have hiw2 := hiw
    rcases hiw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hd, hhd, _⟩, _⟩
    rcases (hR hd hhd).1 with hA | hB | hC
    · have := hA avOut hao; omega
    · exact Or.inl (hB ws hws)
    · exact Or.inr (hC nOut hno)
  · intro hd hhd
    rcases (hR hd hhd).2 with hn | ⟨hrdy, hdj, hin, hout, hx⟩
    · exact Or.inl hn
    refine Or.inr ⟨ifsp_ready hrdy (fun b hb => hsw_own b hb), hdj, ?_, ?_, ?_⟩
    · rcases hin with hA | hB
      · exact Or.inl (hA avIn hai)
      · exact Or.inr (hB nIn hni)
    · rcases hout with hA | hB
      · exact Or.inl (hA avOut hao)
      · exact Or.inr (hB nOut hno)
    · intro fl len elen hmd hfl hfb hln hel
      obtain ⟨nfl, hnfl⟩ := hFl hmd
      have hb := ifsp_flags hfl hnfl hfb
      have hx' := hx 16185 hmd nfl hnfl ⟨rfl, hb⟩
      exact ⟨hx'.1 len hln elen hel, hx'.2 elen hel⟩

end Zlib.Proof.InflateMain
