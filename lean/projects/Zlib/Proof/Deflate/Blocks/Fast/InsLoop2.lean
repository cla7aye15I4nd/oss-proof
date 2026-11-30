import Zlib.Proof.Deflate.Blocks.Fast.InsLoop
import Zlib.Proof.Deflate.Blocks.Fast.MatchGlue
import Zlib.Proof.Deflate.Blocks.Fast.Win

/-!
# `deflate_fast` insert loop: concrete annotation and the do-while VC
(`Zlib.Proof.DeflateBlocksFastInsLoop2`)

`dbQ4_insInv` is the concrete loop invariant of
`do { strstart++; INSERT_STRING } while (--match_length != 0)`: relative to the loop-entry state it
records the register relation (only `hash_head` changes), the current `strstart = c` and
`match_length = n` with `c + n = c0 + j0` (entry values), the static facts every iteration needs
(`dbQ4_Static`: field pointers / bounds, window bytes initialized below `B ≥ c0 + j0 + 3`, block
facts), and the insertion history from the entry memory (`dbQ4_Hist`: one `dbQ4_Step` per
iteration, i.e. the exact memory effect of `strstart++; INSERT_STRING; --match_length`).
`dbQ4_loop_vc` proves the whole do-while from these, ending in `dbQ4_insExit`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- Static facts carried through the insert loop. -/
def dbQ4_Static (tags : TypeEnv) (m : Mem) (stBid : BlockId) (B cEnd : Nat) : Prop :=
  ∃ (hsh hm wm ih : Nat) (wb pb hb : BlockId) (wblk sblk pblk hblk : Block),
    readField? tags m (.ptr stBid 0) "internal_state" "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
    hsh ≤ 16 ∧
    readField? tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧
    hm < 2 ^ 32 ∧
    readField? tags m (.ptr stBid 0) "internal_state" "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)) ∧
    wm < 2 ^ 32 ∧
    readField? tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 ih)) ∧
    m.blocks wb = some wblk ∧ B ≤ wblk.size ∧ (∀ j < B, ∃ u : UInt8, wblk.bytes j = .byte u) ∧
    cEnd + 3 ≤ B ∧ cEnd + 4 < 65536 ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    m.blocks pb = some pblk ∧ pblk.perm = .rw ∧ 2 * wm + 2 ≤ pblk.size ∧ pblk.baseAddr.toNat % 2 = 0 ∧
    m.blocks hb = some hblk ∧ hblk.perm = .rw ∧ 2 * hm + 2 ≤ hblk.size ∧ hblk.baseAddr.toNat % 2 = 0 ∧
    (∀ i ≤ hm, ∃ hv : BitVec 16,
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv)) ∧
    stBid ≠ pb ∧ stBid ≠ hb ∧ pb ≠ hb ∧ stBid ≠ wb ∧ pb ≠ wb ∧ hb ≠ wb

/-- The memory effect of one iteration `strstart++; INSERT_STRING; --match_length` from `strstart = c`. -/
def dbQ4_Step (tags : TypeEnv) (stBid : BlockId) (m : Mem) (c : Nat) (m' : Mem) : Prop :=
  ∃ (hm wm : Nat), hm < 2 ^ 32 ∧ wm < 2 ^ 32 ∧ ∃ (pb hb : BlockId) (pblk hblk blkP blkH : Block) (ma m1 m2 m3 : Mem) (W : BitVec 32)
    (I : Nat) (oldHv : BitVec 16) (j : Nat),
    readField? tags m (.ptr stBid 0) "internal_state" "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) ∧
    m.blocks pb = some pblk ∧ m.blocks hb = some hblk ∧
    BlkMut m ma stBid (fun i => 172 ≤ i ∧ i < 172 + 4) ∧
    Sem.readVal tags ma stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (c + 1))) ∧
    W.toNat ≤ hm ∧ BlkMut ma m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4) ∧
    Sem.readVal tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) ∧
    Sem.readVal tags ma hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) ∧
    I = (c + 1) &&& wm ∧ m2.blocks pb = some blkP ∧
    BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv) ∧
    MemMutRange m1 m2 pb (2 * I) (2 * I + 2) ∧
    m3.blocks hb = some blkH ∧
    BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 (c + 1))) ∧
    MemMutRange m2 m3 hb (2 * W.toNat) (2 * W.toNat + 2) ∧
    BlkMut m3 m' stBid (fun i => 160 ≤ i ∧ i < 160 + 4) ∧
    Sem.readVal tags m3 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j)) ∧
    Sem.readVal tags m' stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (j - 1)))

/-- The insertion history: a sequence of `dbQ4_Step`s from `(m, c)` to `(m', c')`. -/
inductive dbQ4_Hist (tags : TypeEnv) (stBid : BlockId) : Mem → Nat → Mem → Nat → Prop where
  | refl (m : Mem) (c : Nat) : dbQ4_Hist tags stBid m c m c
  | step {m m' m'' : Mem} {c c' : Nat} :
      dbQ4_Hist tags stBid m c m' c' → dbQ4_Step tags stBid m' c' m'' → dbQ4_Hist tags stBid m c m'' (c' + 1)

/-- The concrete insert-loop invariant (`s0` the loop-entry state, `n` the current `match_length`). -/
def dbQ4_insInv (prog : Prog) : SymState → Nat → SymState → Prop := fun s0 n s1 =>
  s1.stack = [] ∧ s1.os = s0.os ∧
  s1.regs.length = s0.regs.length ∧ (∀ x, x ≠ "hash_head" → s1.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s1.regs.lookup "hash_head" = some (v, ipTy)) ∧
  ∃ (stBid : BlockId) (c0 j0 c B : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    Sem.readVal prog.tags s0.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c0)) ∧
    Sem.readVal prog.tags s0.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j0)) ∧
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c)) ∧
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)) ∧
    1 ≤ n ∧ c + n = c0 + j0 ∧
    dbQ4_Static prog.tags s1.mem stBid B (c0 + j0) ∧ dbQ4_Hist prog.tags stBid s0.mem c0 s1.mem c

/-- The loop-exit state (`match_length = 0`, `strstart = c0 + j0`). -/
def dbQ4_insExit (prog : Prog) (s0 s3 : SymState) : Prop :=
  s3.stack = [] ∧ s3.os = s0.os ∧
  s3.regs.length = s0.regs.length ∧ (∀ x, x ≠ "hash_head" → s3.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s3.regs.lookup "hash_head" = some (v, ipTy)) ∧
  ∃ (stBid : BlockId) (c0 j0 B : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    Sem.readVal prog.tags s0.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c0)) ∧
    Sem.readVal prog.tags s0.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j0)) ∧
    Sem.readVal prog.tags s3.mem stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (c0 + j0))) ∧
    Sem.readVal prog.tags s3.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 0)) ∧
    dbQ4_Static prog.tags s3.mem stBid B (c0 + j0) ∧ dbQ4_Hist prog.tags stBid s0.mem c0 s3.mem (c0 + j0)

private theorem dbQ4_ml_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "match_length") || decide (f.off + f.sz ≤ 160) || decide (164 ≤ f.off)) = true := by
  decide

private theorem dbQ4_ml_field_untouched {fld : String} (hnf : fld ≠ "match_length") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (160 ≤ fd.off + j ∧ fd.off + j < 160 + 4) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbQ4_ml_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

private theorem dbQ4_u32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : (some (Val.int IntKind.u32 (BitVec.ofNat 32 a)) : Option Val) = some (.int .u32 (BitVec.ofNat 32 b))) :
    a = b := by
  have h1 := Option.some.inj h
  have h2 := eq_of_heq (Val.int.inj h1).2
  have h3 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  exact h3

private theorem dbQ4_meas_eq {tags : TypeEnv} {s : SymState} {stBid : BlockId} {j : Nat}
    (hok : StructLayoutOK tags internalStateSchema)
    (hs : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hrd : Sem.readVal tags s.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j)))
    (hj : j < 2 ^ 32) : dbP3_insMeas tags s = j := by
  have hN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd hj
  unfold dbP3_insMeas
  rw [hs]
  dsimp only
  rw [hN]
  rfl

/-- The insert do-while loop, from the loop-entry state to `dbQ4_insExit`. -/
theorem dbQ4_loop_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {c0 j0 B : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : ∃ v, r.lookup "hash_head" = some (v, ipTy))
    (hc0 : Sem.readVal prog.tags m stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c0)))
    (hj0 : Sem.readVal prog.tags m stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j0)))
    (hj1 : 1 ≤ j0)
    (hst : dbQ4_Static prog.tags m stBid B (c0 + j0))
    (hexit : ∀ s3, dbQ4_insExit prog { regs := r, stack := [], mem := m, os := os } s3 → k.normal s3) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy k
      { regs := r, stack := [], mem := m, os := os }
      (.doWhileLoop dbP3_body dbP3_cond (dbQ4_insInv prog) (dbP3_insMeas prog.tags)) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hE4 : c0 + j0 + 4 < 65536 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h4, _⟩ := hst
    exact h4
  rw [vcStmtGen_doWhileLoop_mk]
  simp only [↓reduceIte]
  have hmeas0 : dbP3_insMeas prog.tags { regs := r, stack := [], mem := m, os := os } = j0 :=
    dbQ4_meas_eq hok hs_r hj0 (by omega)
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · rw [hmeas0]
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, hhh, stBid, c0, j0, c0, B, hs_r, hc0, hj0, hc0, hj0, hj1, rfl, hst,
      .refl _ _⟩
  obtain ⟨r1, stk1, m1', os1⟩ := s1
  obtain ⟨hstk1, hos1, hlen1, hreg1, ⟨vh, hvh⟩, stB, c0', j0', c, B', hsB, hc0', hj0', hc1, hn1, hn1pos, hsum,
    hstat, hhist⟩ := hinv
  dsimp only at hstk1 hos1 hlen1 hreg1 hvh hsB hc0' hj0' hc1 hn1 hstat hhist
  subst stk1 os1
  rw [hs_r] at hsB
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hsB
  subst stB
  obtain ⟨hsh, hm, wm, ih, wb, pb, hb, wblk, sblk, pblk, hblk, r_sh, hsh16, r_win, r_hm, hm32, r_wm, hwm, r_pv,
    r_hd, r_ih, hwb, hBsz, hBinit, hB3, hB4, hsb, hsrw, hssz, hsba, hpb, hpp, hpsz, hpev, hhb, hhp, hhsz, hhev,
    hhd_rd, n1, n2, n3, n4, n5, n6⟩ := hstat
  have ec0 : c0' = c0 := dbQ4_u32_inj (by omega) (by omega) (hc0'.symm.trans hc0)
  have ej0 : j0' = j0 := dbQ4_u32_inj (by omega) (by omega) (hj0'.symm.trans hj0)
  subst c0' j0'
  have hs_r1 : r1.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hreg1 "s" (by decide)).trans hs_r
  refine dbP3_body_vc h hs_r1 hvh r_ih r_sh hsh16 r_win hc1 r_hm hm32 r_wm r_pv r_hd (by omega) hwm hwb
    (by omega) (hBinit _ (by omega)) hsb hsrw hssz hsba hpb hpp hpsz hpev hhb hhp hhsz hhev hhd_rd n1 n2 n3 n4
    (fun ma W I oldHv m1 m2 m3 blkP blkH hbm hrd' hW hbm1 hrd1 hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH
      hrdH hothH => ?_)
  dsimp only
  -- state-block facts along `m1' → ma → m1 → m2 → m3`
  obtain ⟨sA, hsA, hmsA, _⟩ := hbm.blkRel sblk hsb
  obtain ⟨s1b, hs1b, hms1, _⟩ := hbm1.blkRel sA hsA
  have hs2b : m2.blocks stBid = some s1b := (hmmP.2.1 _ n1).trans hs1b
  have hs3b : m3.blocks stBid = some s1b := (hmmH.2.1 _ n2).trans hs2b
  have hrw3 : s1b.perm = .rw := hms1.2.2.1.trans (hmsA.2.2.1.trans hsrw)
  have hsz3 : 5968 ≤ s1b.size := by rw [hms1.1, hmsA.1]; exact hssz
  have hba3 : s1b.baseAddr.toNat % 8 = 0 := by rw [hms1.2.2.2.2, hmsA.2.2.2.2]; exact hsba
  -- reads on the state block at `m3` vs `m1'`
  have hrv3 : ∀ off, off < 2 ^ 63 → off + 4 ≤ 128 ∨ (132 ≤ off ∧ off + 4 ≤ 172) ∨ 176 ≤ off →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat off) (.int .u32) =
        Sem.readVal prog.tags m1' stBid (Int64.ofNat off) (.int .u32) := fun off hlt hd => by
    rw [readVal_eq_of_blocks_eq prog.tags (hmmH.2.1 _ n2), readVal_eq_of_blocks_eq prog.tags (hmmP.2.1 _ n1),
      hbm1.readVal_nat_unchanged hsA hlt (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm.readVal_nat_unchanged hsb hlt (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
  have hml3 : Sem.readVal prog.tags m3 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)) :=
    (hrv3 160 (by decide) (by omega)).trans hn1
  have hlook3 : (RegEnv.set r1 "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "s" =
      some (.ptr stBid 0, huffSPtrTy) := (RegEnv.lookup_set_ne r1 _ _ (by decide)).trans hs_r1
  refine dbP3_cond_vc (s := SymState.mk (RegEnv.set r1 "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy)
      [] m3 os) hlook3
    (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl)
    hs3b hrw3 hsz3 hba3 hml3 hn1pos (by omega) (fun m' hbm' hrd'' t => ?_)
  dsimp only
  -- facts at the new memory `m'`
  have hst3 : ∀ fld, fld ≠ "strstart" → fld ≠ "ins_h" → fld ≠ "match_length" →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1' (.ptr stBid 0) "internal_state" fld := fun fld h1 h2 h3 => by
    rw [hbm'.readField?_unchanged hok hcs hs3b (dbQ4_ml_field_untouched h3),
      readField?_congr_block _ (hmmH.2.1 _ n2), readField?_congr_block _ (hmmP.2.1 _ n1),
      hbm1.readField?_unchanged hok hcs hsA (insh_field_untouched h2),
      hbm.readField?_unchanged hok hcs hsb (dbP3_ss_field_untouched h1)]
  have hss' : Sem.readVal prog.tags m' stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (c + 1))) := by
    rw [hbm'.readVal_nat_unchanged hs3b (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      readVal_eq_of_blocks_eq prog.tags (hmmH.2.1 _ n2), readVal_eq_of_blocks_eq prog.tags (hmmP.2.1 _ n1),
      hbm1.readVal_nat_unchanged hsA (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hrd'
  have hih' : Sem.readVal prog.tags m' stBid (Int64.ofNat 128) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 W.toNat)) := by
    rw [hbm'.readVal_nat_unchanged hs3b (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      readVal_eq_of_blocks_eq prog.tags (hmmH.2.1 _ n2), readVal_eq_of_blocks_eq prog.tags (hmmP.2.1 _ n1), hrd1,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hihN := readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
    (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hih' W.isLt
  obtain ⟨_, r_ih'⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hihN
  obtain ⟨s'b, hs'b, hms', _⟩ := hbm'.blkRel s1b hs3b
  have hwb' : m'.blocks wb = some wblk := by
    rw [hbm'.otherEq _ (Ne.symm n4), hmmH.2.1 _ (Ne.symm n6), hmmP.2.1 _ (Ne.symm n5),
      hbm1.otherEq _ (Ne.symm n4), hbm.otherEq _ (Ne.symm n4)]; exact hwb
  have hpb' : m'.blocks pb = some blkP := by
    rw [hbm'.otherEq _ (Ne.symm n1), hmmH.2.1 _ n3]; exact hpb2
  have hhb' : m'.blocks hb = some blkH := by
    rw [hbm'.otherEq _ (Ne.symm n2)]; exact hhb3
  have hpm := hbwP.1
  have hhm := hbwH.1
  have hhd' : ∀ i ≤ hm, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m' hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) := by
    intro i hi
    rw [readVal_eq_of_blocks_eq prog.tags (hbm'.otherEq _ (Ne.symm n2))]
    by_cases hiW : i = W.toNat
    · subst hiW; exact ⟨_, hrdH⟩
    · rw [hothH i hiW (by omega), readVal_eq_of_blocks_eq prog.tags (hmmP.2.1 _ (Ne.symm n3)),
        readVal_eq_of_blocks_eq prog.tags (hbm1.otherEq _ (Ne.symm n2)),
        readVal_eq_of_blocks_eq prog.tags (hbm.otherEq _ (Ne.symm n2))]
      exact hhd_rd i hi
  have hstat' : dbQ4_Static prog.tags m' stBid B' (c + n) :=
    ⟨hsh, hm, wm, W.toNat, wb, pb, hb, wblk, s'b, blkP, blkH,
      (hst3 _ (by decide) (by decide) (by decide)).trans r_sh, hsh16,
      (hst3 _ (by decide) (by decide) (by decide)).trans r_win,
      (hst3 _ (by decide) (by decide) (by decide)).trans r_hm, hm32,
      (hst3 _ (by decide) (by decide) (by decide)).trans r_wm, hwm,
      (hst3 _ (by decide) (by decide) (by decide)).trans r_pv,
      (hst3 _ (by decide) (by decide) (by decide)).trans r_hd, r_ih',
      hwb', hBsz, hBinit, by omega, by omega,
      hs'b, hms'.2.2.1.trans hrw3, by rw [hms'.1]; exact hsz3, by rw [hms'.2.2.2.2]; exact hba3,
      hpb', hpm.2.2.1.trans hpp, by rw [hpm.1]; exact hpsz, by rw [hpm.2.2.2.2]; exact hpev,
      hhb', hhm.2.2.1.trans hhp, by rw [hhm.1]; exact hhsz, by rw [hhm.2.2.2.2]; exact hhev,
      hhd', n1, n2, n3, n4, n5, n6⟩
  have hstep : dbQ4_Step prog.tags stBid m1' c m' :=
    ⟨hm, wm, hm32, hwm, pb, hb, pblk, hblk, blkP, blkH, ma, m1, m2, m3, W, I, oldHv, n, r_hm, r_wm, r_pv, r_hd, hpb, hhb,
      hbm, hrd', hW, hbm1, hrd1, hold, hI, hpb2, hbwP, hmmP, hhb3, hbwH, hmmH, hbm', hml3, hrd''⟩
  have hhist' := dbQ4_Hist.step hhist hstep
  have hregs' : ∀ x, x ≠ "hash_head" →
      (RegEnv.set r1 "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup x = r.lookup x :=
    fun x hx => (RegEnv.lookup_set_ne r1 _ _ (fun e => hx e.symm)).trans (hreg1 x hx)
  have hlen' : (RegEnv.set r1 "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).length = r.length := by
    simp [hlen1]
  have hhh' : (RegEnv.set r1 "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "hash_head" =
      some (.int .u32 (BitVec.ofNat 32 oldHv.toNat), ipTy) := RegEnv.lookup_set_eq _ hvh
  by_cases hz : n - 1 = 0
  · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
    refine vcBranch_zero_fb ?_
    have hn1e : n = 1 := by omega
    subst hn1e
    refine hexit _ ⟨rfl, rfl, hlen', hregs', ⟨_, hhh'⟩, stBid, c0, j0, B', hs_r, hc0, hj0, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [show c0 + j0 = c + 1 by omega]; exact hss'
    · dsimp only; exact hrd''
    · dsimp only; rw [show c0 + j0 = c + 1 by omega]; exact hstat'
    · dsimp only; rw [show c0 + j0 = c + 1 by omega]; exact hhist'
  · simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
    refine vcBranch_one_fb ⟨?_, ?_⟩
    · rw [dbQ4_meas_eq hok hlook3 hrd'' (by omega)]; omega
    · rw [dbQ4_meas_eq hok hlook3 hrd'' (by omega)]
      refine ⟨rfl, rfl, hlen', hregs', ⟨_, hhh'⟩, stBid, c0, j0, c + 1, B', hs_r, hc0, hj0, hss', hrd'',
        by omega, by omega, ?_, hhist'⟩
      dsimp only; rw [show c0 + j0 = c + n by omega]; exact hstat'

/-- Narrowed (frame transport): facts at the arm's pre-loop memory `m6` and the loop-entry
`dbQ4_Static` after `match_length--`. All of them are field / block facts transported from the
pre-insert `DeflateStateInv` (through the insert, `longest_match`, the tally and `lookahead -=`), with
`B := high_water` and P2's `dbP2_HWOk2` for `ss + ml + 2 ≤ high_water`. -/
def dbB3_EntryObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m4 m6 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat),
    FastAfterLm prog gEnv m0 os0 s0 n r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD →
    FastArmMid prog m4 m6 stBid pbufBid ml ss ms look sn litBuf oldL oldD →
    ml ≤ mlz → 3 ≤ look - ml →
    ∃ sblk : Machine.Block, m6.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧
      sblk.baseAddr.toNat % 8 = 0 ∧
      Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) ∧
      Sem.readVal prog.tags m6 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ss)) ∧
      ∀ m7, BlkMut m6 m7 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
        ∃ B, dbQ4_Static prog.tags m7 stBid B (ss + (ml - 1))

/-- Narrowed: the emission-invariant glue after the insert loop (`ml - 1` inserts at
`ss+1 … ss+ml-1` recorded by `dbQ4_Hist`, after the single insert at `ss`, the tally with the
`dyn_dtree` bump, `lookahead -= ml`, final `strstart = ss + ml`, `match_length = 0`) to `HuffEmittedS`. -/
def dbQ4_InsLoopGlue (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m4 m6 m7 m9 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat) (bfv : BitVec IntKind.i32.bits) (s3 : SymState),
    FastAfterLm prog gEnv m0 os0 s0 n r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD →
    FastArmMid prog m4 m6 stBid pbufBid ml ss ms look sn litBuf oldL oldD →
    (bfv.toInt ≠ 0 ↔ sn + 3 = se) → ml ≤ mlz → 3 ≤ look - ml →
    BlkMut m6 m7 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ml - 1))) →
    dbQ4_insExit prog { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m7, os := os } s3 →
    BlkMut s3.mem m9 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits (ss + (ml - 1)) + BitVec.ofNat IntKind.u32.bits 1)) →
    HuffEmittedS fastScratch prog gEnv m0 os0 s0 n { regs := s3.regs, stack := [], mem := m9, os := os }

/-- The `max_insert_length` insert-loop arm, with the concrete annotation `dbQ4_insInv` / `dbP3_insMeas`. -/
theorem dbB3_fastInsLoop_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hE : dbB3_EntryObl prog gEnv m0 os0) (hG : dbQ4_InsLoopGlue prog gEnv m0 os0) :
    FastInsLoopVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm (dbQ4_insInv prog) (dbP3_insMeas prog.tags) := by
  intro K s0 n r m4 m6 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv hA hMid hbf hlz h3 hN
  have hok := internalStateLayoutOK_of_init h
  have hActx := hA.2
  obtain ⟨sblk, hsb, hrw, hsz, hba, hml6, hss6, hstat⟩ := hE s0 n r m4 m6 os stBid pbufBid ml ss ms look mlz
    sn se litBuf oldL oldD hA hMid hlz h3
  obtain ⟨⟨rI, m, flush, look0, oldHv, m3, hctx, hrr, hlk0, hbm34⟩, hs_r, _, _, ⟨vbf, hbfr⟩, _, _, _, _, _, _, _, _, _,
    hml3, hml258, _⟩ := hA
  have hhI : rI.lookup "hash_head" = some (.int .u32 0, ipTy) := hctx.2.2.2.2.2.1
  have hhr : ∃ v, r.lookup "hash_head" = some (v, ipTy) := ⟨_, by rw [hrr]; exact RegEnv.lookup_set_eq _ hhI⟩
  have hs_rB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  have hhB : ∃ v, (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "hash_head" = some (v, ipTy) := by
    obtain ⟨v, hv⟩ := hhr; exact ⟨v, (RegEnv.lookup_set_ne r _ _ (by decide)).trans hv⟩
  have hlenB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).length = r.length := by simp
  rw [dbP3_fastMLoop_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have hmlt : (BitVec.ofNat 32 ml).toNat = ml := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine vc_stField_postDec_u32 (fld := "match_length") (off := 160) (oldV := BitVec.ofNat 32 ml) hs_rB
    (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb hrw hsz hba hml6 (by show 1 ≤ (BitVec.ofNat 32 ml).toNat; rw [hmlt]; omega) (fun m7 hbm7 hrd7 => ?_)
  dsimp only
  have hrd7' : Sem.readVal prog.tags m7 stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (ml - 1))) := by
    rw [hrd7]; show some (Val.int .u32 (BitVec.ofNat 32 ((BitVec.ofNat 32 ml).toNat - 1))) = _; rw [hmlt]
  have hss7 : Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss)) := by
    rw [hbm7.readVal_nat_unchanged hsb (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hss6
  obtain ⟨B, hst7⟩ := hstat m7 hbm7
  rw [vcStmtListGen_cons_mk]
  refine dbQ4_loop_vc h hs_rB hhB hss7 hrd7' (by omega) hst7 (fun s3 hx => ?_)
  dsimp only
  have hx' := hx
  obtain ⟨r3, stk3, m3', os3⟩ := s3
  obtain ⟨hstk3, hos3, hlen3, hreg3, _, stB, c0, j0, B', hsB, hc0, hj0, hc3, _, hst3, _⟩ := hx
  dsimp only at hstk3 hos3 hlen3 hreg3 hsB hc0 hj0 hc3 hst3
  subst stk3 os3
  rw [hs_rB] at hsB
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hsB
  subst stB
  have hb4 : c0 + j0 + 4 < 65536 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h4, _⟩ := hst3
    exact h4
  have ec0 : c0 = ss := dbQ4_u32_inj (by omega) (by omega) (hc0.symm.trans hss7)
  have ej0 : j0 = ml - 1 := dbQ4_u32_inj (by omega) (by omega) (hj0.symm.trans hrd7')
  subst c0 j0
  obtain ⟨_, _, _, _, _, _, _, _, _, sblk3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsb3, hrw3, hsz3, hba3,
    _⟩ := hst3
  have hs_r3 : r3.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hreg3 "s" (by decide)).trans hs_rB
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_stField_postInc_u32 (fld := "strstart") (off := 172) (oldV := BitVec.ofNat 32 (ss + (ml - 1))) hs_r3
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb3 hrw3 hsz3 hba3 hc3 (fun m9 hbm9 hrd9 => ?_)
  dsimp only
  show K.normal (SymState.exitBlock (SymState.exitBlock { regs := r3, stack := [], mem := m9, os := os } _ 0) _ 0)
  rw [SymState.exitBlock_self_bl (SymState.mk r3 [] m9 os) hlen3 (show List.length ([] : Env) = 0 from rfl),
    SymState.exitBlock_self_bl (SymState.mk r3 [] m9 os) (hlen3.trans hlenB)
      (show List.length ([] : Env) = 0 from rfl)]
  exact hN _ (hlen3.trans hlenB) rfl
    (hG s0 n r m4 m6 m7 m9 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv _
      ⟨⟨rI, m, flush, look0, oldHv, m3, hctx, hrr, hlk0, hbm34⟩, hActx⟩
      hMid hbf hlz h3 hbm7 hrd7' hx' hbm9 hrd9)

end Zlib.Proof
