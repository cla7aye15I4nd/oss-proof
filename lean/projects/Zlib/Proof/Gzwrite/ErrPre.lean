import Zlib.Proof.Gzwrite.InvTransferM
import Zlib.Proof.Gzwrite.Comp.EntryC

/-! # `strerror` / `gz_error` preliminaries for the `gz_comp` error exits (`Zlib.Proof.GzwriteErrPre`)

Copies (renamed, not imported) of the `strerror` footprint lemmas of `GzreadSafe`, and the `gz_error` core
precondition with a `NULL` message from the write invariant. -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- The memory/OS footprint of a `strerror` call as an `OSLocalEffect` with no mutated ranges:
the new string block is a fresh read-only global and the old `strerror` block (if any) is
dropped through the `strerrorBlk` disjunct. -/
theorem gzw_osLE_of_strerrorPost {m m' : Mem} {os os' : OSState}
    {args : List Val} {rv : Val} (hp : StrerrorPost m os args rv m' os') :
    OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) := by
  obtain ⟨hle, bid, blk, bs, _, hos, hle2, hlt, hnone, hsome, _, _, hperm, hkind, _, _, _, hold, hother⟩ := hp
  subst hos
  have hne_some : ∀ b, (m.blocks b).isSome = true → b ≠ bid := fun b hb heq => by
    subst heq; rw [hnone] at hb; cases hb
  have hpres : ∀ b, (m.blocks b).isSome = true → (os.strerrorBlk = some b → some bid = os.strerrorBlk) →
      m'.blocks b = m.blocks b := fun b hb hs =>
    hother b (hne_some b hb) fun old hold' heq => by
      subst heq; have := hs hold'; rw [hold'] at this; cases this; exact hne_some _ hb rfl
  refine ⟨hle, rfl, fun h => h, Or.inr ⟨bid, blk, rfl, hnone, hsome, hle2, hlt, hkind, hperm,
    fun old _ hs _ => hold old hs⟩, fun b hb _ _ _ _ hs => hpres b hb hs,
    fun b _ _ _ htm => False.elim (htm.elim (fun ⟨_, hr, _⟩ => by cases hr) id),
    fun eblk he _ hs => ⟨eblk, (hpres _ (by simp [he]) hs).trans he, BlockMetaEq.refl _, fun hc _ _ => hc⟩,
    fun _ hf => absurd hf id, fun b blk0 hb hb' => Or.inr ?_, fun b blk0 hb hb' => ?_⟩
  · by_cases hs : os.strerrorBlk = some b
    · refine ⟨hs, fun heq => ?_⟩
      have : bid = b := by rw [hs] at heq; exact Option.some.inj heq
      subst this; rw [hnone] at hb; cases hb
    · exfalso
      have := hother b (hne_some b (by simp [hb])) (fun old hold' heq => hs (heq ▸ hold'))
      rw [this, hb] at hb'; cases hb'
  · by_cases hbb : b = bid
    · subst hbb; rw [hsome] at hb'; cases hb'; exact ⟨hle2, hlt, Or.inl ⟨hkind, hperm⟩⟩
    · by_cases hs : ∃ old, os.strerrorBlk = some old ∧ b = old
      · obtain ⟨old, hso, rfl⟩ := hs; rw [hold b hso] at hb'; cases hb'
      · have := hother b hbb (fun old hso heq => hs ⟨old, hso, heq⟩)
        rw [this, hb] at hb'; cases hb'

/-- `LibGlobalsOk` survives a `strerror` call when the old `strerror` block is not a protected
initial global (`OsStrerrorValid` gives `m0.blocks b = none`) and is not `errno`. -/
theorem gzw_lib_of_strerrorPost {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {args : List Val} {rv : Val}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hstr : ∀ b, os.strerrorBlk = some b → (m0.blocks b).isNone = true ∧ b ≠ os.errnoBlk)
    (hp : StrerrorPost m os args rv m' os') :
    LibGlobalsOk prog gEnv m0 os0 m' os' := by
  obtain ⟨hinit, hro, ⟨hroG, herrEq, ⟨eblk, he, hes, hea, hep, hek⟩, _, _⟩⟩ := hlib
  have heff := gzw_osLE_of_strerrorPost hp
  obtain ⟨_, bid, _, _, _, hos, _, _, hnone, _, _, _, _, _, _, _, _, hold, hother⟩ := hp
  subst hos
  have hkeep : ∀ b, (m.blocks b).isSome = true → (∀ old, os.strerrorBlk = some old → b ≠ old) →
      m'.blocks b = m.blocks b := fun b hb hno =>
    hother b (fun heq => by subst heq; rw [hnone] at hb; cases hb) hno
  refine ⟨hinit, hro, ⟨fun b hb0 hbe => ?_, herrEq, ⟨eblk, ?_, hes, hea, hep, hek⟩,
    fun _ hf => absurd hf id, fun _ _ hf => absurd hf id, fun _ _ hf => nomatch hf⟩⟩
  · have hmb := hroG b hb0 hbe
    rw [hkeep b (by rw [hmb]; exact hb0) (fun old hso heq => by
      subst heq; have := Option.isNone_iff_eq_none.mp (hstr _ hso).1; rw [this] at hb0; cases hb0), hmb]
  · rw [hkeep _ (by simp [he]) (fun old hso heq => (hstr old hso).2 heq.symm)]; exact he

/-- Under `StrerrorPost`, heap blocks are untouched (the only dropped block is the old,
global `strerror` block; the only new block is fresh). -/
theorem gzw_strerrorPost_heap_keep {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hstr : ∀ b, os.strerrorBlk = some b → ∃ sblk, m.blocks b = some sblk ∧ sblk.kind = .global)
    (hp : StrerrorPost m os args rv m' os') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.kind = .heap) : m'.blocks b = m.blocks b := by
  obtain ⟨_, bid, _, _, _, _, _, _, hnone, _, _, _, _, _, _, _, _, _, hother⟩ := hp
  refine hother b (fun heq => by subst heq; rw [hnone] at hb; cases hb) (fun old hso heq => ?_)
  subst heq; obtain ⟨sblk, hsb, hsk⟩ := hstr b hso; rw [hsb] at hb; cases hb; rw [hsk] at hk; cases hk

/-- `strerror`'s new string is a C string disjoint from every block live before the call. -/
theorem gzw_strerrorPost_ret {m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hp : StrerrorPost m os args rv m' os') :
    CString m' rv ∧ ∀ b, PtrBlock rv = some b → m.blocks b = none := by
  obtain ⟨_, bid, _, bs, hrv, _, _, _, hnone, _, _, _, _, _, _, _, hsl, _, _⟩ := hp
  subst hrv
  exact ⟨⟨bid, 0, bs.length, rfl, hsl⟩, fun b hb => by cases hb; exact hnone⟩

/-- `GzErrorCorePre` for `gz_error(state, err, strerror(errno))`: established from the same
precondition with a `NULL` message before the `strerror` call. -/
theorem gzw_errPre_after_strerror {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {st : Val} {ev : BitVec 32} {sargs : List Val} {rv : Val}
    (hpre : GzErrorCorePre prog gEnv m0 os0 m os [st, .int .i32 ev, .null])
    (hstr : ∀ b, os.strerrorBlk = some b → (m0.blocks b).isNone = true ∧ b ≠ os.errnoBlk ∧
      ∃ sblk, m.blocks b = some sblk ∧ sblk.kind = .global)
    (hp : StrerrorPost m os sargs rv m' os') :
    GzErrorCorePre prog gEnv m0 os0 m' os' [st, .int .i32 ev, rv] := by
  have hkeep := fun {b} {blk} => gzw_strerrorPost_heap_keep (b := b) (blk := blk) (fun b hb => (hstr b hb).2.2) hp
  have hlib' := gzw_lib_of_strerrorPost hpre.1 (fun b hb => ⟨(hstr b hb).1, (hstr b hb).2.1⟩) hp
  obtain ⟨hcs, hfresh_rv⟩ := gzw_strerrorPost_ret hp
  have hos_e : os'.errnoBlk = os.errnoBlk := by
    obtain ⟨_, _, _, _, _, hos, _⟩ := hp; rw [hos]
  rcases hpre with ⟨hlib, st0, ev0, ma0, gzBid, pathBid, msgBid?, hargs, hst, ⟨gblk, hgb, hgk, hgp, hgs, hga⟩,
    hfr, hpf, ⟨pblk, hpb, hpk, hpp, plen, hpl⟩, ⟨curErr, hce, hmsg⟩, hne1, hne2, _, hdisj0⟩
  cases hargs
  have hg' := hkeep hgb hgk
  have hp' := hkeep hpb hpk
  refine ⟨hlib', st, ev, rv, gzBid, pathBid, msgBid?, rfl, hst, ⟨gblk, hg'.trans hgb, hgk, hgp, hgs, hga⟩, hfr,
    by subst hst; rwa [readField?_congr_block prog.tags hg'], ⟨pblk, hp'.trans hpb, hpk, hpp, plen,
      by rwa [strlenAt_congr_block hp']⟩, ⟨curErr, by subst hst; rwa [readIntField?_congr_block prog.tags hg'], ?_⟩,
    hne1, hne2, Or.inr hcs, fun b hb hbad => ?_⟩
  · subst hst
    cases msgBid? with
    | none =>
      dsimp only at hmsg ⊢
      rw [readField?_congr_block prog.tags hg']; exact hmsg
    | some mb =>
      dsimp only at hmsg ⊢
      obtain ⟨h1, h2, mblk, hmb, hmk, hmp, ml, hml⟩ := hmsg
      have hm' := hkeep hmb hmk
      exact ⟨h1, by rwa [readField?_congr_block prog.tags hg'], mblk, hm'.trans hmb, hmk, hmp, ml,
        by rwa [strlenAt_congr_block hm']⟩
  · have hn := hfresh_rv b hb
    rcases hbad with rfl | rfl | hmb | rfl
    · rw [hgb] at hn; cases hn
    · rw [hpb] at hn; cases hn
    · cases msgBid? with
      | none => cases hmb
      | some mb =>
        cases hmb; obtain ⟨_, _, mblk, hmb', _⟩ := hmsg; rw [hmb'] at hn; cases hn
    · obtain ⟨eblk, he, _⟩ := hlib.2.2.errnoValid; rw [hos_e, he] at hn; cases hn

/-- `OsStrerrorValid` after a `strerror` call: the new block is a fresh read-only global, hence
outside any set of blocks that were live before the call. -/
theorem gzw_strValid_of_strerrorPost {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {args : List Val} {rv : Val} {disj : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hdisj : ∀ b, disj b → (m.blocks b).isSome = true)
    (hp : StrerrorPost m os args rv m' os') :
    OsStrerrorValid m0 m' os' disj := by
  obtain ⟨_, bid, blk, _, _, hos, _, _, hnone, hsome, _, _, hperm, hkind, _, _, _, _, _⟩ := hp
  subst hos
  intro b hb
  cases hb
  obtain ⟨eblk, he, _⟩ := hlib.2.2.errnoValid
  refine ⟨fun hd => (by have := hdisj _ hd; rw [hnone] at this; cases this), ?_,
    fun heq => (by rw [heq, he] at hnone; cases hnone), blk, hsome, hkind, hperm⟩
  cases h0 : m0.blocks bid with
  | none => rfl
  | some b0 =>
    exfalso
    have hne : bid ≠ os0.errnoBlk := fun heq => by
      rw [heq, ← hlib.2.2.errnoBlkEq, he] at hnone; cases hnone
    have := hlib.2.2.roGlobals bid (by simp [h0]) hne
    rw [this, h0] at hnone; cases hnone

theorem gzw_errPre_null {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (ev : BitVec 32)
    (hP : GzWriteStepPreCore false prog gEnv m0 os0 m os gw) :
    GzErrorCorePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 ev, .null] := by
  obtain ⟨hlib, hinv, _, hfresh, _, _⟩ := hP
  have hnd := hinv.1
  have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hpath_own : gw.pathBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hpgz : gw.pathBid ≠ gw.gzBid := fun heq => by
    dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hmsg_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmg => by
    have hnd' := hnd
    dsimp only [GzWitness.ownedList] at hnd'; rw [hmg] at hnd'; simp only [Option.toList_some, List.cons_append] at hnd'
    rcases List.nodup_cons.mp hnd' with ⟨h1, hnd1⟩; rcases List.nodup_cons.mp hnd1 with ⟨h2, _⟩
    exact ⟨fun heq => h1 (by simp [heq]), fun heq => h2 (by simp [heq])⟩
  obtain ⟨_, hgzRw, ⟨plen, ⟨pblk, hpb, hpk, hpp, _, _⟩, hplen, hpath⟩, hmsg, mode, fd, size, want, direct, again, past,
    level, strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, _⟩ := hinv
  refine ⟨hlib, .ptr gw.gzBid 0, ev, .null, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, hgzRw,
    fun b hb => hfresh b (by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hgz_own
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hpath_own
      cases hmg : gw.msg? with
      | none => rw [hmg] at hb; cases hb
      | some mb => rw [hmg] at hb; simp only [Option.toList_some, List.mem_singleton] at hb; subst hb
                   simp [GzWitness.ownedList, hmg]),
    hpath, ⟨pblk, hpb, hpk, hpp, plen, hplen⟩, ⟨err, f11, ?_⟩, hpgz, hmsg_ne, Or.inl rfl,
    fun b hb _ => by cases hb⟩
  cases hmg : gw.msg? with
  | none => rw [hmg] at hmsg; exact Or.inl hmsg
  | some mb =>
    rw [hmg] at hmsg
    obtain ⟨mlen, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg
    exact ⟨b2.1 (by simp [hmg]), hmf, mblk, hmb, hmk, hmp, mlen, hml⟩

end Zlib.Proof
