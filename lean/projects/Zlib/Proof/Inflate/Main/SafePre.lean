import Zlib.Proof.Inflate.Main.CtxMk
import Zlib.Proof.Inflate.SyncCopy

/-!
# `Zlib.Proof.InflateMainSafePre` — `InflatePreG` from `inflate_contract.pre` and `ZlibInv`

Every clause follows from the contract's `requires` and `ZlibInv` (G1 `HeadLastZero` from
`InflateStateInv.headLastZero`; the `EXTRA` bound from the contract's `st->mode == 16185 ==> …`).
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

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

/-- `InflatePreG` at a call of `inflate()` satisfying the contract. -/
theorem ifs_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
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
  · intro hn hz ws hws
    have hiw2 := hiw
    rcases hiw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hd, hhd, _⟩, _⟩
    rcases (hR hd hhd).1 with hNull | hA | hB | hC
    · exact (hn (hNull nOut hno)).elim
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
    · intro fl len elen hmd _ _ hln hel
      have hx' := hx 16185 hmd rfl
      exact ⟨hx'.1 len hln elen hel, hx'.2 elen hel⟩

end Zlib.Proof.InflateMain
