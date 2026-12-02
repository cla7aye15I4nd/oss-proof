import Zlib.Proof.Gzwrite.Api.Setp5
import Zlib.Proof.Gzwrite.Comp.DeflPre

/-! # `deflateParams`'s pre inside `gzsetparams` (`Zlib.Proof.GzwriteApiSetp6`)

`gzwa_setp_dpPre`: `DeflateParamsPre` at a write handle with `size > 0` and `direct = 0`, from the deflate branch of
the gz invariant and its write-mode input clause (`gzw_rd_of_inv`); the proof follows `gzw_cl_deflPre`. -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

theorem gzwa_setp_dpPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {sz : Nat} (lv st : BitVec 32)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (inv : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hdir : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "direct" = some 0) :
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr gw.gzBid 136, .int .i32 lv, .int .i32 st] := by
  have hrd := gzw_rd_of_inv inv hmode hsz hpos hfresh
  have hnd := inv.1
  have inv0 := inv
  obtain ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := inv0
  rw [f3] at hsz; cases hsz
  rw [f5] at hdir; cases hdir
  rw [f1] at hmode; cases hmode
  obtain ⟨_, _, inBid, inBlk, _, _, _, _, _, _, _, _, _, hD⟩ := b15 ⟨hpos, rfl⟩
  obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, ho, hs, hob, hok, hop, hosz, _, hof, hdsi, hgzh, _, hacc, hxn,
    hno, hao, hxo, hoa, _, hrs⟩ := hD rfl
  have hnd' := hnd
  dsimp only [GzWitness.ownedList] at hnd'
  have htl : ∀ b, b ∈ (gw.pathBid :: (gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList ++
      GzWitness.streamOwnedList gw.stream?)) → b ≠ gw.gzBid := fun b hb e =>
    (List.nodup_cons.mp hnd').1 (by rw [← e]; simpa using hb)
  have hdwo : ∀ b ∈ dw.ownedList, b ∈ gw.ownedList := fun b hb => by
    simp [GzWitness.ownedList, hs, GzWitness.streamOwnedList, hb]
  have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hout_dw : outBid ∉ dw.ownedList := fun hm =>
    gw_owned_other_ne hnd (b := outBid) (by simp [ho]) |>.2.2 (by
      exfalso
      have hnd2 := hnd
      dsimp only [GzWitness.ownedList] at hnd2
      have hr := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).2
      exact (List.nodup_append.mp hr).2.2 outBid (by simp [ho]) outBid (by rw [hs]; exact hm) rfl)
  have hout_gz : outBid ≠ gw.gzBid := htl outBid (by simp [ho])
  have hblt := block_size_lt_2_63 outBlk
  have hoo : (Int64.ofNat outOff).toInt = (outOff : Int) := gzw_int64_ofNat_toInt (by omega)
  obtain ⟨⟨nI, aI, hni, hai⟩, hrdc⟩ := hrd
  obtain ⟨⟨ti, hti⟩, ⟨to_, hto⟩, _, ⟨dt, hdt⟩⟩ := hacc
  refine ⟨hlib, .ptr gw.gzBid 136, lv, st, rfl, Or.inr ⟨gw.gzBid, 136, dw, nI, .ptr outBid (Int64.ofNat outOff),
    aI, avOut, fun b => b ∈ dw.ownedList, .null, rfl, (gzw_strm_structAt h inv).toTypedCell, hdsi, ⟨ti, hti⟩,
    ⟨to_, hto⟩, ⟨dt, hdt⟩, fun b hb => hb, hgzh, Or.inr ⟨Or.inl rfl, Or.inl rfl⟩,
    fun hm => htl _ (by simp [hs, GzWitness.streamOwnedList, hm]) rfl,
    fun b hb => hfresh b (hdwo b hb), (hfresh _ hgz_own).1, (hfresh _ hgz_own).2, hni, hai, hno, hao, ?_, ?_, ?_, hrs⟩⟩
  · rcases hrdc nI aI hni hai with h0 | ⟨hR, hD⟩
    · exact Or.inl h0
    · refine Or.inr ⟨hR, fun b hb hbad => hD b hb ?_⟩
      rcases hbad with e | e
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hs]; exact e))))
      · exact Or.inl e
  · by_cases ha : avOut = 0
    · exact Or.inl ha
    · refine Or.inr ⟨⟨outBid, Int64.ofNat outOff, outBlk, rfl, hob, hop, ?_⟩, fun b hb hbad => ?_⟩
      · simp only [Mem.inBounds, hoo, Bool.and_eq_true, decide_eq_true_eq]; omega
      · simp only [PtrBlock, Option.some.injEq] at hb; subst hb
        rcases hbad with e | e
        · exact hout_dw e
        · exact hout_gz e
  · rcases hrdc nI aI hni hai with h0 | ⟨hR, hD⟩
    · cases nI <;> simp [SeparatedSlices, h0]
    · refine separatedSlices_of_ptrBlock_ne (fun he => ?_)
      obtain ⟨b, off, _, hp, _⟩ := hR
      have := hD b (by rw [hp]; rfl)
      apply this
      right; right; left
      rw [hp] at he; simp only [PtrBlock, Option.some.injEq] at he; rw [he, ho]

end Zlib.Proof.GzwriteApi

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

/-- Narrowed obligation: a `deflateParams` call on the handle's own stream (`size > 0`, `direct = 0`) is one
local write step of the handle (the deflate state, the output window inside `state->out`, the input consumed from
the front; cf. `gzw_cli_deflStep` for `deflate`). -/
def GzwaSetpDPPostHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m5 : Mem) (os5 : OSState) (gw5 : GzWitness) (lv st : BitVec 32) (sz : Nat),
    GzWriteStepPre prog gEnv m0 os0 m5 os5 gw5 →
    readNatField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readIntField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "direct" = some 0 →
    ∀ rv m6 os6, FrozenDeflateParamsPost prog gEnv m0 os0 m5 os5 [.ptr gw5.gzBid 136, .int .i32 lv, .int .i32 st]
      rv m6 os6 → ∃ gw6, FrozenGzWriteStepPost prog gEnv m0 os0 m5 os5 gw5 m6 os6 gw6 ∧
        (GzwaRest prog.tags m5 gw5.gzBid → GzwaRest prog.tags m6 gw5.gzBid)

theorem gzwa_setp_dp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (HP : GzwaSetpDPPostHyp prog gEnv m0 os0) : GzwaSetpDPHyp prog gEnv m0 os0 := by
  intro m os gw m5 os5 gw5 lv st _ F ⟨sz, hsz, hpos⟩ hdir
  obtain ⟨hlib5, hinv5, hmode5, hfresh5, hsv5, hms5⟩ := gzww_pre_of_post F.1
  refine ⟨gzwa_setp_dpPre h lv st hlib5 hinv5 hmode5 hfresh5 hsz hpos hdir, fun rv m6 os6 hpo => ?_⟩
  obtain ⟨gw6, F6, hR6⟩ := HP m5 os5 gw5 lv st sz ⟨hlib5, hinv5, hmode5, hfresh5, hsv5, hms5⟩ hsz hpos hdir rv m6 os6 hpo
  exact ⟨gw6, gzw_frozenStepPost_trans F F6, hR6⟩

end Zlib.Proof.GzwriteApi
