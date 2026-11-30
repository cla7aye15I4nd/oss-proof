import Zlib.Proof.Gzwrite.StepLocal
import Zlib.Proof.Gzwrite.Zero.Term

/-! # The `gz_zero` loop invariant and its exit (`Zlib.Proof.GzwriteZeroLI`)

`GzwZeroLI gz mm osm m os f` relates the loop-entry state `(mm, osm)` to the state `(m, os)` at the head of the
`do { ... } while (state->skip)` loop with `first = f`: fixed `size ≥ 8` and `in` buffer, the unchanged
`want`/`direct`/`level`/`strategy`, a coherent frozen step from every entry witness, `avail_in = 0`, `next_in`
inside the `in` buffer, and (when `first = 0`) the bytes `[0, min(size, skip))` of the `in` buffer initialised. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwZeroMem (prog : Prog) (gz : BlockId) (mm m : Mem) (sz : Nat) (ib : BlockId) : Prop :=
  readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧ 8 ≤ sz ∧
  readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some sz ∧
  readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0) ∧
  ∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
    readField? prog.tags m (.ptr gz 0) "gz_state" fld = readField? prog.tags mm (.ptr gz 0) "gz_state" fld

def GzwZeroWit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (gz : BlockId) (mm : Mem) (osm : OSState)
    (m : Mem) (os : OSState) (ib : BlockId) : Prop :=
  (∃ gwM, gwM.gzBid = gz ∧ GzWriteStepPreCore false prog gEnv m0 os0 mm osm gwM) ∧
  ∀ gwM, gwM.gzBid = gz → GzWriteStepPreCore false prog gEnv m0 os0 mm osm gwM →
    ∃ gw, gw.gzBid = gz ∧ gw.in? = some ib ∧ FrozenGzWriteStepPostCore false prog gEnv m0 os0 mm osm gwM m os gw

def GzwZeroLI (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (gz : BlockId) (mm : Mem) (osm : OSState) (m : Mem) (os : OSState) (f : BitVec 32) : Prop :=
  ∃ sz ib, GzwZeroMem prog gz mm m sz ib ∧ GzwZeroWit prog gEnv m0 os0 gz mm osm m os ib ∧
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0 ∧
    (∃ nI, readField? prog.tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI ∧
      (nI = .null ∨ ∃ o ≤ 2 * sz, nI = .ptr ib (Int64.ofNat o)) ∧
      ((f = 0 ∨ GzWriteRest prog.tags mm gz) → nI = .null ∨ ∃ o ≤ sz, nI = .ptr ib (Int64.ofNat o))) ∧
    (f = 0 → ∀ blk, m.blocks ib = some blk → ∀ s, readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some s →
      ∀ j : Nat, j < sz → (j : Int) < s → ∃ u : UInt8, blk.bytes j = .byte u)

/-- The rest point from the tight `next_in` clause with `avail_in = 0`. -/
theorem gzw_rest_of_tight {tags : TypeEnv} {m : Mem} {gz ib : BlockId} {sz : Nat} {nI : Val}
    (hsz : readNatField? tags m (.ptr gz 0) "gz_state" "size" = some sz)
    (hin : readField? tags m (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI)
    (hav : readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0)
    (ht : nI = .null ∨ ∃ o ≤ sz, nI = .ptr ib (Int64.ofNat o)) : GzWriteRest tags m gz := by
  intro size hs _ _ inBid hin' nX aX hn ha
  rw [hsz] at hs; cases hs
  rw [hin] at hin'
  have e : ib = inBid := by injection hin' with h1; injection h1
  subst e
  rw [hni] at hn; cases hn
  rw [hav] at ha; cases ha
  exact Or.inl ⟨rfl, ht⟩

/-- The tight `next_in` clause from the rest point with `avail_in = 0`. -/
theorem gzw_tight_of_rest {tags : TypeEnv} {m : Mem} {gz ib : BlockId} {sz : Nat} {nI : Val}
    (hr : GzWriteRest tags m gz)
    (hsz : readNatField? tags m (.ptr gz 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmode : readIntField? tags m (.ptr gz 0) "gz_state" "mode" = some 31153)
    (hin : readField? tags m (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI)
    (hav : readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0) :
    nI = .null ∨ ∃ o ≤ sz, nI = .ptr ib (Int64.ofNat o) := by
  rcases hr sz hsz hpos hmode ib hin nI 0 hni hav with ⟨_, h⟩ | ⟨o, h1, h2⟩
  · exact h
  · exact Or.inr ⟨o, by omega, h1⟩

theorem gzw_pre_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {c : Bool}
    {m : Mem} {os : OSState} {gw : GzWitness} {m' : Mem} {os' : OSState} {gw' : GzWitness}
    (P : GzWriteStepPostCore c prog gEnv m0 os0 m os gw m' os' gw') :
    GzWriteStepPreCore false prog gEnv m0 os0 m' os' gw' := by
  obtain ⟨L, _, _, _, _, inv, mo, fr, _, sv, _, _, _, _, ms⟩ := P
  exact ⟨L, GzStateInvBase.weaken id id (fun h => by cases h) inv, mo, fr, sv, ms⟩

/-- Upgrade of a relaxed step post when `avail_in = 0` and `next_in` lies in the `in` buffer. -/
theorem gzw_frozen_upgrade_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m' : Mem} {os' : OSState} {gw' : GzWitness} {sz : Nat} {ib : BlockId}
    {nI : Val}
    (P : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw')
    (hsz : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin : readField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hav : readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hni : readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nI)
    (hnic : nI = .null ∨ ∃ o ≤ 2 * sz, nI = .ptr ib (Int64.ofNat o)) :
    FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gw m' os' gw' := by
  obtain ⟨⟨L, e, rb, g, pa, inv, mo, fr, nw, sv, st, FR, SP, NHL, ms⟩, rest⟩ := P
  have inv0 := inv
  obtain ⟨_, hgz, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, _⟩ := inv0
  have inv' : GzStateInvBase true true true prog.tags gEnv m' gw' :=
    gzwInv_transfer inv mo hsz hpos hin (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun s p hs hp => ⟨s, p, hs, hp, rfl, by rw [f10] at hs; cases hs; exact b6, Int.le_refl _⟩)
      (fun _ _ _ _ => rfl) hgz (fun _ _ _ _ => rfl)
      (fun blk1 h => ⟨blk1, h, BlockMetaEq.refl _, fun _ => ⟨nI, 0, hni, hav, Or.inl ⟨rfl, hnic⟩⟩⟩)
  exact ⟨⟨L, e, rb, g, pa, inv', mo, fr, nw, sv, st, FR, SP, NHL, ms⟩, rest⟩

/-- The loop exit (`state->skip == 0`) establishes the frozen `gz_zero` post, given the step from the
function entry to the loop entry. -/
theorem gzw_zero_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cE : Bool}
    {m : Mem} {os : OSState} {gwE gwM0 : GzWitness} {gz : BlockId} {mm : Mem} {osm : OSState}
    {m' : Mem} {os' : OSState} {f : BitVec 32}
    (hgE : gwE.gzBid = gz) (hgM : gwM0.gzBid = gz)
    (Pe : FrozenGzWriteStepPostCore cE prog gEnv m0 os0 m os gwE mm osm gwM0)
    (hfE : ∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
      readField? prog.tags mm (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld)
    (hszE : ∀ s, readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some s → s > 0 →
      readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some s)
    (hli : GzwZeroLI prog gEnv m0 os0 gz mm osm m' os' f)
    (hsk : readIntField? prog.tags m' (.ptr gz 0) "gz_state" "skip" = some 0)
    (hPE : GzWriteStepPre prog gEnv m0 os0 m os gwE) (Q : Prop)
    (hRm : Q → GzWriteRest prog.tags m gz → GzWriteRest prog.tags mm gz) :
    GzwZeroPostCQ Q prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 0) m' os' := by
  obtain ⟨sz, ib, ⟨hsz, h8, hszM, hin, hfl⟩, ⟨_, W⟩, hav, ⟨nI, hni, hnic, htg⟩, _⟩ := hli
  have hR' : Q → GzWriteRest prog.tags m gz → GzWriteRest prog.tags m' gz := fun hq hr =>
    gzw_rest_of_tight hsz hin hni hav (htg (Or.inr (hRm hq hr)))
  refine ⟨?_, fun hq gz' ha hr => ?_⟩
  rotate_left
  · have e : gz' = gz := by simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
    subst e; exact hR' hq hr
  obtain ⟨gw, hg, _, F⟩ := W gwM0 hgM (gzw_pre_of_post Pe.1)
  have T := gzw_frozenStepPost_trans Pe F
  rw [← hg] at hsz hin hav hni
  have T' := gzw_frozen_upgrade_in T hsz (by omega) hin hav hni hnic
  subst hgE
  refine gzw_zeroPostC_mk rfl hPE ⟨⟨gwE, 0, gw, rfl, rfl, Or.inl (by decide), T'.1, fun fld hm => ?_, fun s hs hp => ?_,
    fun h => absurd h (by decide), fun _ => by rw [hg]; exact hsk⟩, gwE, gw, rfl, T'⟩ T' (fun _ => by rw [← hg]; exact hav)
  · rw [hg, hfl fld hm, hfE fld hm]
  · have := hszE s hs hp; rw [hszM] at this; cases this; exact hsz

end Zlib.Proof
