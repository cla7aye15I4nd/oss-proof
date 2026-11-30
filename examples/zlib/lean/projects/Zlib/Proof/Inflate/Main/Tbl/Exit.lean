import Zlib.Proof.Inflate.Main.Tbl.Inv

/-!
# `Zlib.Proof.InflateMainTblExit` — LENLENS exits: the shared head at CODELENS and at BAD

* `tl_head_mk`: `IfHead` at a successor of a state in modes 16197..16205 (mode may change).
* `tl_codelens_head`: the fall-through `state->have = 0; state->mode = CODELENS;` re-establishes
  `IfHead` in mode 16198 (the mode-16198 clause is rebuilt from the `CODES` table, `tlInv_rebuild`).
* `tl_lenlens_bad_head`: `strm->msg = ...; state->mode = BAD;` after a failed `inflate_table`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

/-- `IfMsgC` across a step keeping `msg` and every block other than the stream and state. -/
theorem tl_mc_keep {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {m' : Mem}
    (hh : IfHead ctx rv sf sv s)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "msg")
    (hblk : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → (s.mem.blocks b).isSome = true →
      m'.blocks b = s.mem.blocks b) : IfMsgC ctx m' :=
  hh.lf.1.2.2.1.of_oth hh.core hrd (fun b hs h1 h2 => hblk b h2 h1 hs)

/-- `IfMsgC` across a step keeping the stream block and every global block. -/
theorem tl_mc_of_pres {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {m' : Mem}
    (hh : IfHead ctx rv sf sv s) (hsb : m'.blocks ctx.sb = s.mem.blocks ctx.sb)
    (hg : ∀ b blk, s.mem.blocks b = some blk → blk.kind = .global → m'.blocks b = s.mem.blocks b) :
    IfMsgC ctx m' :=
  hh.lf.1.2.2.1.congr (readField?_congr_block _ hsb) (fun b blk hb hk _ => hg b blk hb hk)

/-- `IfMsgC` after a BAD exit storing a fresh string literal into `msg`. -/
theorem tl_mc_lit {ctx : IfCtx} {m' : Mem} {bid : BlockId}
    (hbin : ctx.mIn.blocks bid = none)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" = some (.ptr bid 0))
    (hblkm : ∃ blk, m'.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)
    (hcs : CString m' (.ptr bid 0)) : IfMsgC ctx m' := by
  obtain ⟨blk, hb, hk, hp⟩ := hblkm
  exact IfMsgC.of_lit hrd hbin hb hk hp hcs

theorem tl_head_mk {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields} {sv sv' : IfStkVals}
    {s s' : SymState}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hc' : IfCore ctx rv' sf' sv' s')
    (hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw)
    (hmsg' : IfMsgOk ctx s'.mem)
    (hmr' : 16181 ≤ sf'.mode.toNat ∧ sf'.mode.toNat ≤ 16209 ∧ sf'.mode.toNat ≠ 16185)
    (hret' : sf'.mode.toNat ≠ M_BAD → rv'.ret = .int .i32 0)
    (hout : rv'.out = rv.out) (hhv : rv'.have_ ≤ rv.have_)
    (hhead : sf'.head = sf.head) (hws : sf'.wsize = sf.wsize)
    (hblk : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → (s.mem.blocks b).isSome = true →
      s'.mem.blocks b = s.mem.blocks b)
    (ht : IfTotals ctx s'.mem) (hlft : rv'.left = rv.left) (hmc : IfMsgC ctx s'.mem) :
    IfHead ctx rv' sf' sv' s' := by
  have hle := hh.core.in_buf.1
  have hg' : IfGhost ctx rv' sf' := by
    refine ⟨fun hm0 hb0 hhv' => ?_, fun hlt => ?_⟩
    · have hmd0 := (hh.ghost.noInput hm0 hb0 (by omega)).2.2
      unfold M_HEAD M_TYPEDO at hmd0
      omega
    · have := hh.ghost.outReset (by rw [← hout]; exact hlt)
      unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
  exact IfHead.step_nonExtra (hent := by intro h; unfold IfEntryMode M_MEM M_HEAD at h; omega)
    hh hc' hinv' hg' hmsg' hret' hhead
    ⟨by unfold M_HEAD; omega, hmr'.2.2⟩
    (fun b hb => hblk b (hh.headBlk_ok hb).2.1 (hh.headBlk_ok hb).1 (hh.headBlk_some hb))
    (IfLeaveFacts.step (hhd := hhead) hh.lf (Or.inl hmr'.1) hws ht
      (hh.lf.1.2.1.of_oth (fun h => hlft ▸ h) (fun b hs h1 h2 => hblk b h2 h1 hs)) hmc)

/-- Flat fields at CODELENS entry after LENLENS. -/
def tlCLF (sf : IfFields) (nx c : Val) (L : Nat) : IfFields :=
  { sf with mode := BitVec.ofNat 32 16198, shave := 0, snext := nx, lencode := c, distcode := c, lenbits := BitVec.ofNat 32 L }

theorem tl_st_blk_of_mut {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi)
    (hstb : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size) :
    ∃ blk, m'.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := by
  obtain ⟨b1, hb1, hsz1⟩ := hstb
  obtain ⟨b2, hb2, ⟨ms, _⟩, _⟩ := hmut.2.2 b1 hb1
  exact ⟨b2, hb2, by rw [ms]; exact hsz1⟩

theorem tl_readField_st {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf)
    {fld : String} {fd : FieldDesc} {get : IfFields → Val}
    (hf : inflateStateSchema.field? fld = some fd)
    (hmem : (fd.off, fd.sz, fd.ty, get) ∈ ifFieldTable) :
    readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld = some (get sf) := by
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) hf]
  exact h _ hmem

theorem ifMeasOf_codelens_eq (l h b : Nat) : ifMeasOf 16198 l h b = ifMeasOf 16197 l h b := by
  simp [ifMeasOf, ifTerminal, ifRank, M_DONE, M_HEAD, M_CHECK, M_LENGTH, M_TYPE, M_TYPEDO, M_COPY_,
    M_COPY]

/-- The fall-through into CODELENS: `IfHead` in mode 16198, same measure as at the CL-loop exit. -/
theorem tl_codelens_head {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv1 sv : IfStkVals}
    {s1 s5 : SymState} {m3 m3r m4 : Mem} {x : BitVec 32} {nx : Val} {L count : Nat}
    (hh1 : IfHead ctx rv sf sv1 s1) (hm1 : sf.mode.toNat = 16197)
    (hc5 : IfCore ctx { rv with ret := .int .i32 0 }
      (tlCLF { sf with shave := x } nx (.ptr ctx.iw.stBid 1384) L) sv s5)
    (hmutA : MemMutRange s1.mem m3 ctx.iw.stBid 120 8312)
    (hroA : ROExt m3 m3r) (hstA : m3r.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid)
    (hmutB : MemMutRange m3r m4 ctx.iw.stBid 156 160)
    (hmutC : MemMutRange m4 s5.mem ctx.iw.stBid 8 12)
    (hL : L ≤ 7)
    (hct : CodeTableValid ctx.prog.tags m3r (.ptr ctx.iw.stBid 1384) L count false) (hcnt : count ≤ 128)
    (hnx : ∃ ni : Nat, ni ≤ 1732 ∧ nx = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni))) :
    IfHead ctx { rv with ret := .int .i32 0 } (tlCLF { sf with shave := x } nx (.ptr ctx.iw.stBid 1384) L)
      sv s5 ∧ ifMeas ctx s5 = ifMeas ctx s1 := by
  have hc1 := hh1.core
  obtain ⟨_, _, hnl1, hnl2, hnd1, hnd2⟩ := tl_lenlens_facts hh1 hm1
  have hstb1 := hc1.st_blk8328
  have hstb3 := tl_st_blk_of_mut hmutA hstb1
  have hstb3r : ∃ blk, m3r.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := by
    rw [hstA]; exact hstb3
  have hstb4 := tl_st_blk_of_mut hmutB hstb3r
  have hne : ∀ b, b ≠ ctx.iw.stBid → (s1.mem.blocks b).isSome = true →
      s5.mem.blocks b = s1.mem.blocks b := fun b hb hs => by
    have h3 : m3.blocks b = s1.mem.blocks b := hmutA.2.1 b hb
    have hlt : b < m3.nextBlock := by
      rcases Option.isSome_iff_exists.mp (h3 ▸ hs) with ⟨blk, hblk⟩
      exact mem_lt_nextBlock hblk
    rw [hmutC.2.1 b hb, hmutB.2.1 b hb, hroA.2.1 b hlt, h3]
  have hsbeq : s5.mem.blocks ctx.sb = s1.mem.blocks ctx.sb := by
    obtain ⟨sblk, hsb, _⟩ := hc1.strm_bounds
    exact hne _ ctx.sb_ne_st (by rw [hsb]; rfl)
  have hL32 : (BitVec.ofNat 32 L).toNat = L := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sa := hc5.state_at
  have rLB : readNatField? ctx.prog.tags s5.mem (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some L := by
    rw [IfStateAt.readNat_u32 sa (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
    exact congrArg some hL32
  have rDB := IfStateAt.readNat_u32 sa (fld := "distbits") (off := 140) (get := fun sf => sf.distbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rNC := IfStateAt.readNat_u32 sa (fld := "ncode") (off := 144) (get := fun sf => sf.ncode)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rNL := IfStateAt.readNat_u32 sa (fld := "nlen") (off := 148) (get := fun sf => sf.nlen)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rND := IfStateAt.readNat_u32 sa (fld := "ndist") (off := 152) (get := fun sf => sf.ndist)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rHV := IfStateAt.readNat_u32 sa (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  simp only [tlCLF] at rDB rNC rNL rND rHV
  have hmd5 : readNatField? ctx.prog.tags s5.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16198 := by rw [hc5.readNat_mode]; rfl
  have hct5 : CodeTableValid ctx.prog.tags s5.mem (.ptr ctx.iw.stBid 1384) L count false :=
    CodeTableValid.of_mut_low hmutC (fun off h => by cases h; decide)
      (CodeTableValid.of_mut_low hmutB (fun off h => by cases h; decide) hct)
  have hcl : TlModeCl ctx.prog.tags s5.mem ctx.iw := by
    intro mode hmd
    rw [hmd5] at hmd; injection hmd with hmd; subst hmd
    refine ⟨fun h => absurd h (by decide), fun _ => ⟨sf.nlen.toNat, sf.ndist.toNat, 0, L, count,
      rNL, rND, rHV, rLB, hnl1, hnl2, hnd1, hnd2, Nat.zero_le _, hL, hct5, hcnt,
      tl_readField_st sa (fld := "distcode") (get := fun sf => sf.distcode) (by zlib_schema_field_tac)
        (by simp [ifFieldTable]),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun h => absurd h.1 (by decide)⟩
  have hkeep : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      TlKeep fd.off →
      readField? ctx.prog.tags s5.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s1.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld := fun fld fd hf hd =>
    (tl_keep_of_mut hmutC hstb4 (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) fld hf hd).trans
      ((tl_keep_of_mut hmutB hstb3r (Or.inl ⟨by omega, by omega⟩) fld hf hd).trans
        ((readField?_congr_block _ hstA).trans
          (tl_keep_of_mut hmutA hstb1 (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩) fld hf hd)))
  obtain ⟨stb5, hstb5, hk5, hp5, hsz5, hal5, _⟩ := hc5.base.st_meta
  have hinv5 : InflateStateInv ctx.prog.tags ctx.gEnv s5.mem (.ptr ctx.sb ctx.soff) ctx.iw :=
    tlInv_rebuild hh1.inv ⟨stb5, hstb5, hk5, hp5, hsz5, hal5⟩
      (fun f _ => readField?_congr_block _ hsbeq) hkeep
      (fun wb hw => hne wb (hc1.base.win_ne wb hw)
        (by rw [(hc1.base.win_blk wb hw).2]; exact (hc1.base.win_blk wb hw).1)) hmd5 (by decide)
      (fun _ w hw => InflateStateInv.wbits8 hh1.inv hc1.readNat_mode (by rw [hm1]; decide) hw)
      ⟨_, _, _, _, _, _, rLB, rDB, rNC, rNL, rND, rHV⟩
      (by
        obtain ⟨ni, hni, rfl⟩ := hnx
        exact ⟨ni, hni, tl_readField_st sa (get := fun sf => sf.snext) (by zlib_schema_field_tac)
          (by simp [ifFieldTable])⟩)
      ⟨_, _, tl_readField_st sa (get := fun sf => sf.lencode) (by zlib_schema_field_tac)
          (by simp [ifFieldTable]),
        tl_readField_st sa (get := fun sf => sf.distcode) (by zlib_schema_field_tac)
          (by simp [ifFieldTable]),
        Or.inl ⟨rfl, 0, rfl, Nat.zero_le _⟩⟩
      hcl
  have hmsg5 : IfMsgOk ctx s5.mem := IfMsgOk.of_pres hh1.msg hsbeq
    (fun b blk hb hk => hne b (hc1.glob_ne_st hb hk) (by rw [hb]; rfl))
  refine ⟨tl_head_mk hh1 (by rw [hm1]; decide) hc5 hinv5 hmsg5 (by simp only [tlCLF]; decide)
    (fun _ => rfl) rfl (Nat.le_refl _) rfl rfl (fun b hb _ hs => hne b hb hs)
    (IfTotals.of_sb_eq hh1.lf.2.2 hsbeq) rfl
    (hh1.lf.1.2.2.1.of_oth hh1.core (readField?_congr_block _ hsbeq) (fun b hs _ hst => hne b hst hs)), ?_⟩
  rw [hc5.ifMeas_eq', hc1.ifMeas_eq', hm1]
  simp only [tlCLF]
  exact ifMeasOf_codelens_eq _ _ _

end Zlib.Proof.InflateMain.Tbl
