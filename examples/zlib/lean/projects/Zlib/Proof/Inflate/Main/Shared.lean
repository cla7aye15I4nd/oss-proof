import Zlib.Proof.Inflate.Main.Term

/-!
# `Zlib.Proof.InflateMainShared` — Re-establishing the Shared Loop Invariant (`IfHead`)

* `IfCore.readNat_mode`, `IfCore.ifMeas_eq'`: the mode read and the measure from the flat core.
* `IfHeadContract.congr`: the `gz_header` contract facts survive any step that leaves the header
  blocks untouched, given the EXTRA clause at the new memory.
* `IfHead.step_nonExtra`: `IfHead` at the next state from the core facts, for steps that keep
  the header blocks and `state->head`, and land in a mode other than HEAD / EXTRA.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem IfCore.readNat_mode {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) :
    readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some sf.mode.toNat := by
  have hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 8)
      (.typedef "inflate_mode" (.int .u32)) = some (.int .u32 sf.mode) := by
    simpa [Sem.readVal, CTy.unqual] using
      hc.state_at (8, 4, .int .u32, fun sf => .int .u32 sf.mode) (by simp [ifFieldTable])
  unfold readNatField?
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "mode")]
  rw [hrd]; rfl

theorem IfCore.ifMeas_eq' {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) :
    ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits :=
  ifMeas_eq hc hc.readNat_mode

/-- The `gz_header` contract survives a step leaving the header blocks unchanged. -/
theorem IfHeadContract.congr {tags : TypeEnv} {iw : InflateWitness} {strmPtr nIn nOut : Val}
    {aIn aOut : Nat} {m m' : Mem} {head : Val}
    (h : IfHeadContract tags iw strmPtr nIn nOut aIn aOut m head)
    (hblk : ∀ b, IfHeadBlk tags m head b → m'.blocks b = m.blocks b)
    (hex : head ≠ .null → ∀ (fl : BitVec 32) (len elen : Nat),
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "mode" = some 16185 →
      readField? tags m' (.ptr iw.stBid 0) "inflate_state" "flags" = some (.int .i32 fl) →
      (fl &&& 0x400#32) ≠ 0#32 →
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "length" = some len →
      readNatField? tags m' head "gz_header_s" "extra_len" = some elen →
      len ≤ elen ∧ elen ≤ 65535) :
    IfHeadContract tags iw strmPtr nIn nOut aIn aOut m' head := by
  rcases h with h | ⟨⟨htc, hdisj, ⟨elen, hel⟩, ep, emax, np, nmax, cp, cmax, hep, hemax, hnp, hnmax,
      hcp, hcmax, hwe, hwn, hwc, d1, d2, d3, d4, d5, d6⟩, hd1, hd2, hd3, _⟩
  · exact Or.inl h
  have hnn : head ≠ .null := by
    rcases htc with ⟨_, _, _, hp, _⟩; rw [hp]; exact Val.noConfusion
  rcases htc with ⟨hb, hoff, hblk0, hp, hb0, hperm, hin, hal⟩
  subst hp
  have hhb : m'.blocks hb = m.blocks hb := hblk hb (Or.inl rfl)
  have rfc : ∀ f, readField? tags m' (.ptr hb hoff) "gz_header_s" f =
      readField? tags m (.ptr hb hoff) "gz_header_s" f := fun f => readField?_congr_block _ hhb
  have rfn : ∀ f, readNatField? tags m' (.ptr hb hoff) "gz_header_s" f =
      readNatField? tags m (.ptr hb hoff) "gz_header_s" f := fun f => by
    unfold readNatField?; rw [rfc]
  have hbuf : ∀ (f : String) (p : Val) (len : Nat),
      f ∈ (["extra", "name", "comment"] : List String) →
      readField? tags m (.ptr hb hoff) "gz_header_s" f = some p →
      (p = .null ∨ (Writable m p len ∧ DisjointFrom p (fun b => b ∈ iw.ownedList))) →
      (p = .null ∨ (Writable m' p len ∧ DisjointFrom p (fun b => b ∈ iw.ownedList))) := by
    intro f p len hf hrd hw
    rcases hw with h0 | ⟨⟨b', o', blk', hpp, hb', hperm', hin'⟩, hd⟩
    · exact Or.inl h0
    · subst hpp
      have heq : m'.blocks b' = m.blocks b' := hblk b' (Or.inr ⟨f, hf, _, hrd, rfl⟩)
      exact Or.inr ⟨⟨b', o', blk', rfl, heq.trans hb', hperm', hin'⟩, hd⟩
  have hHD : ∀ p, Zlib.Spec.HeaderDisjoint tags m (.ptr hb hoff) p →
      Zlib.Spec.HeaderDisjoint tags m' (.ptr hb hoff) p := by
    intro p ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun ep' he => h2 ep' (by rw [← rfc]; exact he),
      fun np' hn => h3 np' (by rw [← rfc]; exact hn), fun cp' hc => h4 cp' (by rw [← rfc]; exact hc)⟩
  refine Or.inr ⟨⟨⟨hb, hoff, hblk0, rfl, hhb.trans hb0, hperm, hin, hal⟩, hdisj,
    ⟨elen, by rw [rfn]; exact hel⟩, ep, emax, np, nmax, cp, cmax,
    by rw [rfc]; exact hep, by rw [rfn]; exact hemax, by rw [rfc]; exact hnp, by rw [rfn]; exact hnmax,
    by rw [rfc]; exact hcp, by rw [rfn]; exact hcmax,
    hbuf "extra" ep emax (by simp) hep hwe, hbuf "name" np nmax (by simp) hnp hwn,
    hbuf "comment" cp cmax (by simp) hcp hwc, d1, d2, d3, d4, d5, d6⟩,
    hHD _ hd1, hd2.imp id (hHD _), hd3.imp id (hHD _), hex hnn⟩

/-- `IfHead` at the next state, for a step that keeps the header blocks, `state->head`, and
lands outside HEAD / EXTRA. -/
theorem IfHead.step_nonExtra {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields}
    {sv sv' : IfStkVals} {s s' : SymState}
    (hh : IfHead ctx rv sf sv s) (hc' : IfCore ctx rv' sf' sv' s')
    (hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw)
    (hg' : IfGhost ctx rv' sf') (hmsg' : IfMsgOk ctx s'.mem)
    (hret' : sf'.mode.toNat ≠ M_BAD → rv'.ret = .int .i32 0)
    (hhead : sf'.head = sf.head)
    (hmode : sf'.mode.toNat ≠ M_HEAD ∧ sf'.mode.toNat ≠ 16185)
    (hblk : ∀ b, IfHeadBlk ctx.prog.tags s.mem ctx.head0 b → s'.mem.blocks b = s.mem.blocks b)
    (hlf : IfLeaveFacts ctx rv' sf' s'.mem)
    (hent : ¬ IfEntryMode sf'.mode.toNat := by first | decide | (dsimp only; decide) | (dsimp only [IfEntryMode]; omega) | (simp only [IfEntryMode] at *; omega)) :
    IfHead ctx rv' sf' sv' s' := by
  have hrfc : ∀ f, readField? ctx.prog.tags s'.mem ctx.head0 "gz_header_s" f =
      readField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" f := by
    intro f
    cases hh0 : ctx.head0 with
    | ptr hb ho => exact readField?_congr_block _ (hblk hb (Or.inl (by rw [hh0]; rfl)))
    | _ => rfl
  refine ⟨hc', hinv', hg', hmsg', hret', hhead.trans hh.head_eq, fun h => absurd h hmode.1,
    hh.headC.congr hblk (fun _ fl len elen hmd _ _ _ _ => ?_),
    fun f hf => (hh.headFix f hf).imp (fun h => (hrfc f).trans h) (fun h => ⟨h.1, (hrfc f).trans h.2⟩),
    ifEntry_vacuous hent, hlf⟩
  rw [hc'.readNat_mode] at hmd
  exact absurd (Option.some.inj hmd) hmode.2

end Zlib.Proof.InflateMain
