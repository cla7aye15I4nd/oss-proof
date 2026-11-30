import Zlib.Proof.Deflate.Fill.WindowWinXfer

/-!
# `fill_window`: the `read_buf` precondition from `DeflateWindowInv'` (`Zlib.Proof.DeflateFillWindowReadPre`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem fw_readBufPre_of_win {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {nextIn : Val}
    {availIn strstart look more : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw)
    (hti : ∃ ti, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_in" = some ti)
    (hsb : sb ∉ dw.ownedList)
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn)
    (hin_or : availIn = 0 ∨ (Readable m nextIn availIn ∧
      DisjointFrom nextIn (fun b => b = sb ∨ b ∈ dw.ownedList)))
    (r_ss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart)
    (r_lk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hmore : ∀ wsize, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      strstart + look + more ≤ 2 * wsize) :
    ReadBufPre' prog gEnv m0 os0 m os
      [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)), .int .u32 (BitVec.ofNat 32 more)] := by
  have hwin0 := hwin
  rcases hwin.1 with ⟨hnd, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize, _, winSize, _, r_ws, _, _, _, h15, hws_eq, _, hwinsz, _, hwin_rw, _, _, _, _, _, hgrp⟩
  rcases hgrp with ⟨_, _, _, _, strstart0, _, look0, _, _, _, _, _, _, _, _, _, _, _, _, _, r_ss0, _, r_lk0, _, _,
    _, _, _, _, _, _, _, hfit, _, _, _, _, _, _, _, _, _, _, _⟩
  have e1 : strstart = strstart0 := Option.some.inj (r_ss.symm.trans r_ss0)
  have e2 : look = look0 := Option.some.inj (r_lk.symm.trans r_lk0)
  subst e1 e2
  have hm := hmore wsize r_ws
  rcases hwin_rw with ⟨wb, hwb, _, hwp, hwsz, _⟩
  have hsz' : 2 * wsize ≤ wb.size := hwinsz ▸ hwsz
  have hpow : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hws15 : wsize ≤ 32768 := by rw [hws_eq]; exact Nat.le_trans hpow (by decide)
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hwin_own : dw.winBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hoff : (Int64.ofInt ((strstart + look : Nat) : Int)).toInt = ((strstart + look : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  refine ⟨hlib, .ptr sb soff, _, _, sb, soff, dw, nextIn, availIn, rfl, rfl, htc, hwin0, hti, hsb, r_ni, r_ai,
    hin_or, ?_⟩
  rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, hni, _⟩, hdisj⟩
  · exact Or.inr (Or.inl h0)
  · refine Or.inr (Or.inr ⟨⟨dw.winBid, _, wb, rfl, hwb, hwp, inBounds_iff.mpr ⟨by rw [hoff]; omega, ?_⟩⟩, ?_, ?_⟩)
    · have h1 : (BitVec.ofNat IntKind.u32.bits more).toNat ≤ more := by
        show (BitVec.ofNat 32 more).toNat ≤ more
        rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
      have h2 : min availIn (BitVec.ofNat IntKind.u32.bits more).toNat ≤ more :=
        Nat.le_trans (Nat.min_le_right _ _) h1
      have hoff' : (Int64.ofInt ((strstart + look : Nat) : Int)).toInt.toNat = strstart + look := by
        rw [hoff, Int.toNat_natCast]
      rw [hoff']
      exact Nat.le_trans (Nat.add_le_add_left h2 _) (Nat.le_trans hm hsz')
    · intro b hb
      simp only [PtrBlock, Option.some.injEq] at hb
      subst hb
      rintro (h | h | h | h | h)
      · exact hsb (h ▸ hwin_own)
      · exact hnd'.1.1 h.symm
      · exact hnd'.2.1.1 h
      · exact hnd'.2.1.2.1 h
      · exact hnd'.2.1.2.2.1 h
    · subst hni
      intro heq
      simp only [PtrBlock, Option.some.injEq] at heq
      exact hdisj ib rfl (Or.inr (heq ▸ hwin_own))

end Zlib.Proof
