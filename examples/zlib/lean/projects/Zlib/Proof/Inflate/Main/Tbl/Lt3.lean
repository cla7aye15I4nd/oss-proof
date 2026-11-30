import Zlib.Proof.Inflate.Main.Tbl.Lt2

/-!
# `Zlib.Proof.InflateMainTblLt3` — CODELENS: the `here.val < 16` arm

`{ DROPBITS(here.bits); state->lens[state->have++] = here.val; }` after the root decode loop:
the shared head in CODELENS with `have + 1` (mode-16198 clause rebuilt, `tlModeCl_codelens_step`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

/-- `InflateStateInv` survives a write of the `here` stack cell. -/
theorem tl_inv_here {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {m' : Mem}
    (hc : IfCore ctx rv sf sv s)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (hblk : ∀ b, b ≠ ctx.hereBid → m'.blocks b = s.mem.blocks b) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw := by
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hsb_ne : ctx.sb ≠ ctx.hereBid := hne_mIn _ (by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl)
  have hsbeq := hblk _ hsb_ne
  have hown : ∀ b, b ∈ ctx.iw.ownedList → m'.blocks b = s.mem.blocks b := fun b hb =>
    hblk b (fun he => by
      subst he
      simp only [InflateWitness.ownedList, List.mem_cons] at hb
      rcases hb with h | h
      · exact hne_mIn _ (by rw [hstb0]; rfl) h.symm
      · cases hw : ctx.iw.win? with
        | none => rw [hw] at h; cases h
        | some wb =>
          rw [hw] at h; simp at h; subst h
          exact hne_mIn _ (hc.base.win_blk _ hw).1 rfl)
  exact InflateStateInv.congr_blocks rfl hown
    ⟨readField?_congr_block _ hsbeq, readField?_congr_block _ hsbeq, readField?_congr_block _ hsbeq,
      readField?_congr_block _ hsbeq⟩
    (fun b blk hb hk _ => hblk b (fun he => by
      subst he
      obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
      rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk)) hinv

/-- The mode-16198 clause after one `lens[have++] = v` with `v ≤ 15`. -/
theorem tlModeCl_codelens_step {ctx : IfCtx} {m m1 m2 : Mem} {h nl nd lb : Nat} {v : BitVec 16}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hstb : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size)
    (hmode : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16198)
    (hmode2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16198)
    (hhv : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some h)
    (hhv2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some (h + 1))
    (hnl : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" = some nl)
    (hnl2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" = some nl)
    (hnd : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" = some nd)
    (hnd2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" = some nd)
    (hlb : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some lb)
    (hlb2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some lb)
    (hlt : h < nl + nd)
    (hmutA : MemMutRange m m1 ctx.iw.stBid 156 160)
    (hmutB : MemMutRange m1 m2 ctx.iw.stBid (168 + 2 * h) (168 + 2 * h + 2))
    (hrd : Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofNat (168 + 2 * h)) (.int .u16) =
      some (.int .u16 v))
    (hv : v.toNat ≤ 15) :
    TlModeCl ctx.prog.tags m2 ctx.iw := by
  obtain ⟨nl0, nd0, h0, lb0, cnt, e1, e2, e3, e4, b1, b2, b3, b4, b5, b6, hct, hcnt, hdc98, hlens⟩ :=
    (tlModeCl_of_inv hinv 16198 hmode).2.1 rfl
  rw [hnl] at e1; rw [hnd] at e2; rw [hhv] at e3; rw [hlb] at e4
  injection e1 with e1; injection e2 with e2; injection e3 with e3; injection e4 with e4
  subst e1 e2 e3 e4
  obtain ⟨stblk, hstb0, hsz⟩ := hstb
  have hstb1' := tl_st_blk_of_mut hmutA ⟨stblk, hstb0, hsz⟩
  have hct2 : CodeTableValid ctx.prog.tags m2 (.ptr ctx.iw.stBid 1384) lb cnt false :=
    CodeTableValid.of_mut_low hmutB (fun off hh => by
        cases hh; rw [show ((1384 : Int64)).toInt = 1384 from rfl]; omega)
      (CodeTableValid.of_mut_low hmutA (fun off hh => by cases hh; decide) hct)
  have hdc2 : readField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" =
      some (.ptr ctx.iw.stBid 1384) :=
    (ctx.st_read_pres hmutB hstb1' (fd := ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩) (by zlib_schema_field_tac)
      (Or.inl (by dsimp only; omega))).trans
    ((ctx.st_read_pres hmutA ⟨stblk, hstb0, hsz⟩ (fd := ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩)
      (by zlib_schema_field_tac) (Or.inl (by decide))).trans hdc98)
  intro mode hmd
  rw [hmode2] at hmd; injection hmd with hmd; subst hmd
  refine ⟨fun h => absurd h (by decide), fun _ => ⟨nl, nd, h + 1, lb, cnt, hnl2, hnd2, hhv2, hlb2,
    b1, b2, b3, b4, by omega, b6, hct2, hcnt, hdc2, fun i hi => ?_⟩, fun h => absurd h.1 (by decide)⟩
  by_cases hih : i = h
  · subst hih; exact ⟨v, hrd, hv⟩
  · obtain ⟨w, hw, hwb⟩ := hlens i (by omega)
    refine ⟨w, ?_, hwb⟩
    rw [tl_st_readVal_disj' hstb1' hmutB _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
      (by rw [sizeofTy_int]; change _ + 2 ≤ _ ∨ _; omega)]
    rw [tl_st_readVal_disj' ⟨stblk, hstb0, hsz⟩ hmutA _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
      (Or.inr (by omega))]
    exact hw

end Zlib.Proof.InflateMain.Tbl
