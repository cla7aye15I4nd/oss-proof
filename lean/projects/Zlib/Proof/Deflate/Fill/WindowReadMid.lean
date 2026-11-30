import Zlib.Proof.Deflate.Fill.WindowMidTail

/-!
# `fill_window`: the `read_buf` branch up to the insertion loop (`Zlib.Proof.DeflateFillWindowReadMid`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 6400000

/-- The insertion-loop branch of `FwInsLeaves3` (`3 ≤ lookahead + insert`). -/
def FwInsC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness)
    (wsize more : Nat) (r : BitVec 32) (mL : Mem) (osL : OSState) (valsL : FieldVals) (strstart lookL : Nat)
    (ins _hsh hm : Nat) : Prop :=
      ∃ (wk : Nat) (pblk hblk : Block),
        valsL "lookahead" = some (.int .u32 (BitVec.ofNat 32 lookL)) ∧
        valsL "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) ∧
        valsL "window" = some (.ptr dw.winBid 0) ∧
        valsL "prev" = some (.ptr dw.prevBid 0) ∧
        valsL "head" = some (.ptr dw.headBid 0) ∧
        valsL "w_mask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wk - 1))) ∧
        hm + 1 ≤ 65536 ∧ wk ≤ 15 ∧ strstart + lookL ≤ 65536 ∧ strstart + 263 ≤ 2 * 2 ^ wk ∧
        mL.blocks dw.prevBid = some pblk ∧ pblk.perm = .rw ∧ 2 * 2 ^ wk ≤ pblk.size ∧ pblk.baseAddr.toNat % 2 = 0 ∧
        mL.blocks dw.headBid = some hblk ∧ hblk.perm = .rw ∧ 2 * (hm + 1) ≤ hblk.size ∧
        hblk.baseAddr.toNat % 2 = 0 ∧
        dw.stBid ≠ dw.prevBid ∧ dw.stBid ≠ dw.headBid ∧
        dw.winBid ≠ dw.prevBid ∧ dw.winBid ≠ dw.headBid ∧ dw.prevBid ≠ dw.headBid ∧
        (∀ i < hm + 1, ∃ hv : BitVec 16,
          Sem.readVal prog.tags mL dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv)) ∧
        ∀ mA (b0 : BitVec 8) (H : BitVec 32), H.toNat ≤ hm →
          SymHeap1B prog.tags mL osL mA osL dw.stBid 0 internalStateSchema
            ((valsL.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H))
            ["ins_h", "ins_h"] →
          (∀ (dw' : DeflateWitness) (vws' vmore' vn' : Val) (S' L' I0' ins' hsh' hm' wk' : Nat)
              (vals0' vals1 : FieldVals) (wblk' pblk' hblk' : Block) (m1 : Mem),
            fwStrRegs (strstart - ins) (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more))
                (.int .u32 r) dw.stBid = fwStrRegs (S' - I0') vws' vmore' vn' dw'.stBid →
            FwInsStatic prog.tags mA dw' S' L' I0' hsh' hm' wk' vals0' wblk' pblk' hblk' →
            FwInsData prog.tags mA m1 osL dw' S' I0' ins' hm' wk' vals0' vals1 →
            ins' ≤ I0' → (ins' = 0 ∨ L' + ins' < 3) → 2 ≤ L' + ins' →
            (fwBlkK (fwBlkK (fwAfterK prog gEnv m0 os0 m os dw (fwSpecs h userExt).toContracts
              (fwInsInv prog) fwInsMeas))).normal
              (SymState.mk (fwStrRegs (S' - ins') vws' vmore' vn' dw'.stBid) [] m1 osL))
/-- The exit obligation of the insertion loop (`FwInsC` minus its loop-entry facts). -/
def FwInsExit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness)
    (wsize more : Nat) (r : BitVec 32) (mL : Mem) (osL : OSState) (valsL : FieldVals) (strstart _lookL : Nat)
    (ins _hsh hm : Nat) : Prop :=
        ∀ mA (b0 : BitVec 8) (H : BitVec 32), H.toNat ≤ hm →
          SymHeap1B prog.tags mL osL mA osL dw.stBid 0 internalStateSchema
            ((valsL.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H))
            ["ins_h", "ins_h"] →
          (∀ (dw' : DeflateWitness) (vws' vmore' vn' : Val) (S' L' I0' ins' hsh' hm' wk' : Nat)
              (vals0' vals1 : FieldVals) (wblk' pblk' hblk' : Block) (m1 : Mem),
            fwStrRegs (strstart - ins) (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more))
                (.int .u32 r) dw.stBid = fwStrRegs (S' - I0') vws' vmore' vn' dw'.stBid →
            FwInsStatic prog.tags mA dw' S' L' I0' hsh' hm' wk' vals0' wblk' pblk' hblk' →
            FwInsData prog.tags mA m1 osL dw' S' I0' ins' hm' wk' vals0' vals1 →
            ins' ≤ I0' → (ins' = 0 ∨ L' + ins' < 3) → 2 ≤ L' + ins' →
            (fwBlkK (fwBlkK (fwAfterK prog gEnv m0 os0 m os dw (fwSpecs h userExt).toContracts
              (fwInsInv prog) fwInsMeas))).normal
              (SymState.mk (fwStrRegs (S' - ins') vws' vmore' vn' dw'.stBid) [] m1 osL))


/-- The semantic content of the insertion-loop exit: the relaxed tail-entry state holds. -/
def FwInsExitP {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness)
    (wsize more : Nat) (r : BitVec 32) (mL : Mem) (osL : OSState) (valsL : FieldVals) (strstart _lookL : Nat)
    (ins _hsh hm : Nat) (sb : BlockId) (soff : Int64) : Prop :=
        ∀ mA (b0 : BitVec 8) (H : BitVec 32), H.toNat ≤ hm →
          SymHeap1B prog.tags mL osL mA osL dw.stBid 0 internalStateSchema
            ((valsL.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H))
            ["ins_h", "ins_h"] →
          (∀ (dw' : DeflateWitness) (vws' vmore' vn' : Val) (S' L' I0' ins' hsh' hm' wk' : Nat)
              (vals0' vals1 : FieldVals) (wblk' pblk' hblk' : Block) (m1 : Mem),
            fwStrRegs (strstart - ins) (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more))
                (.int .u32 r) dw.stBid = fwStrRegs (S' - I0') vws' vmore' vn' dw'.stBid →
            FwInsStatic prog.tags mA dw' S' L' I0' hsh' hm' wk' vals0' wblk' pblk' hblk' →
            FwInsData prog.tags mA m1 osL dw' S' I0' ins' hm' wk' vals0' vals1 →
            ins' ≤ I0' → (ins' = 0 ∨ L' + ins' < 3) → 2 ≤ L' + ins' →
            FwPost0L prog gEnv m0 os0 m os dw m1 osL ∧
              TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s"))

theorem fw_exit4 (a : Nat) (vws vmore vn : Val) (st : BlockId) (m1 : Mem) (osL : OSState) :
    (SymState.mk (fwStrRegs a vws vmore vn st) [] m1 osL).exitBlock 4 0 =
      SymState.mk (fwRegs vws vmore vn st) [] m1 osL := by
  simp only [symState_exitBlock_mk, fwStrRegs, fwRegs, List.length, List.drop, List.take, List.map,
    freeStack_nil, Nat.sub_self]

theorem fw_insExit_of_P {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {r : BitVec 32} {mL : Mem} {osL : OSState} {valsL : FieldVals}
    {strstart lookL ins hsh hm : Nat} {sb : BlockId} {soff : Int64}
    (hP : FwInsExitP h userExt m os dw wsize more r mL osL valsL strstart lookL ins hsh hm sb soff)
    (hstrmM : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff)) :
    FwInsExit h userExt m os dw wsize more r mL osL valsL strstart lookL ins hsh hm := by
  intro mA b0 H hH shbA dw' vws' vmore' vn' S' L' I0' ins' hsh' hm' wk' vals0' vals1 wblk' pblk' hblk' m1 hregs hst
    hd hle hor hge
  obtain ⟨hp, htc1⟩ := hP mA b0 H hH shbA dw' vws' vmore' vn' S' L' I0' ins' hsh' hm' wk' vals0' vals1 wblk' pblk'
    hblk' m1 hregs hst hd hle hor hge
  injection hregs with _ h2
  simp only [fwRegs, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq] at h2
  obtain ⟨⟨_, rfl, _⟩, ⟨_, rfl, _⟩, ⟨_, rfl, _⟩, ⟨_, ⟨hstq, _⟩, _⟩, _⟩ := h2
  rw [← hstq]
  show (fwBlkK (fwAfterK prog gEnv m0 os0 m os dw (fwSpecs h userExt).toContracts (fwInsInv prog) fwInsMeas)).normal
    ((SymState.mk (fwStrRegs (S' - ins') _ _ _ dw.stBid) [] m1 osL).exitBlock 4 0)
  rw [fw_exit4]
  have hok_d := internalStateLayoutOK_of_init h
  have hp' := hp
  obtain ⟨_, _, sb2, soff2, _, _, _, ai', _, look', r_strm, _, hwin_m, hmid, _, _, _, _, _, r_ai', _, r_lk', _, _, _,
    _, _, _, _, _, _, _, hm4, hm5, _⟩ := hp'
  obtain ⟨_, _, _, lk, s1, hw1, wz1, _, _, _, _, _, _, _, _, r_lk1, r_ss1, r_hw1, r_wz1, hfit1, hhw1, hwz1, _⟩ := hmid
  have e_l : look' = lk := Option.some.inj (r_lk'.symm.trans r_lk1)
  subst e_l
  have r_strm1 : readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb2 soff2) :=
    (hm5 "strm" (by decide)).trans r_strm
  have r_win1 : readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) := by
    rw [hm5 "window" (by decide)]
    rcases hwin_m.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
    rcases hwg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_win, _⟩
    exact r_win
  rw [hstrmM] at r_strm
  injection r_strm with e1; injection e1 with esb esoff
  subst esb esoff
  have hs1 : StructAt prog.tags m1 dw.stBid 0 internalStateSchema true vals1 := by rw [hstq]; exact hd.1
  have rv_strm := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_strm1
  have rv_win := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_win1
  obtain ⟨hlk32, rv_lk⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_lk1
  obtain ⟨hss32, rv_ss⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ss1
  obtain ⟨hhw64, rv_hw⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_hw1
  obtain ⟨hwz64, rv_wz⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_wz1
  have hsV := (hs1.withField (fld := "strm") (by deflate_schema_field_tac) (by exact rv_strm)
    |>.withField (fld := "lookahead") (by deflate_schema_field_tac) (by exact rv_lk)
    |>.withField (fld := "strstart") (by deflate_schema_field_tac) (by exact rv_ss)
    |>.withField (fld := "high_water") (by deflate_schema_field_tac) (by exact rv_hw)
    |>.withField (fld := "window_size") (by deflate_schema_field_tac) (by exact rv_wz)
    |>.withField (fld := "window") (by deflate_schema_field_tac) (by exact rv_win))
  have htl := fw_tailLeaves_of_post0L h (vws := .int .u32 (BitVec.ofNat 32 wsize))
    (vmore := .int .u32 (BitVec.ofNat 32 more)) (vn := .int .u32 r) hp hsV
    (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac)
    (by vc_field_vals_tac) ⟨hss32, hlk32, hhw64, hwz64⟩
  have hokS := zStreamLayoutOK_of_init h
  obtain ⟨hai32, rv_ai⟩ := readVal_u32_of_readNatField?_schema hokS rfl (by zlib_schema_field_tac) (by rfl) r_ai'
  have hsS := (typedCell_to_structAt_zStream h htc1).withField (fld := "avail_in")
    (by zlib_schema_field_tac) (by exact rv_ai)
  exact fwCond_false hsV hsS (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac) hlk32 hai32 hm4
    (fwTail_of_leaves h userExt htl)


theorem fw_eff_reshape {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {mb S : BlockId → Prop}
    {sb : BlockId} {soff : Int64}
    (heff : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hsub : ∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ S b)
    (hpor : PreservesOutsideRange m m' sb soff 112) :
    LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] S (fun _ => False) (fun _ => False) := by
  rcases heff with ⟨hn, hos, hp, hm, hfr, hal⟩
  refine ⟨hn, hos, ?_, ?_, hfr, hal⟩
  · intro b hs hnt hnS _
    have hb : b ≠ sb := fun e => hnt ⟨_, List.mem_singleton_self _, e.symm⟩
    exact hp b hs (fun ht => (hsub b (Or.inl ht)).elim hb hnS) (fun hmb => (hsub b (Or.inr hmb)).elim hb hnS) id
  · intro b blk hb ht _
    by_cases hbs : b = sb
    · subst hbs
      obtain ⟨blk', hb', e1, e2, e3, e4, e5⟩ := hpor.1 blk hb
      obtain ⟨blk'', hb'', hby⟩ := hpor.2 blk hb
      rw [hb'] at hb''; cases hb''
      refine ⟨blk', hb', ⟨e1, e2, e3, e4, e5⟩, fun _ i hi => hby i ?_⟩
      have hn : ¬ (soff.toInt.toNat ≤ i ∧ i < soff.toInt.toNat + 112) :=
        fun hc => hi ⟨_, List.mem_singleton_self _, rfl, hc.1, hc.2⟩
      omega
    · rcases ht with ht | hS
      · exact absurd (fw_touches_single ht) hbs
      · by_cases hmt : TouchesBlock mr b ∨ mb b
        · obtain ⟨blk', h1, h2, _⟩ := hm b blk hb hmt id
          exact ⟨blk', h1, h2, fun hn => absurd hS hn⟩
        · have e := hp b (by rw [hb]; rfl) (fun h => hmt (Or.inl h)) (fun h => hmt (Or.inr h)) id
          exact ⟨blk, e.trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩

theorem fw_eff_trans2 {m m1 m2 : Mem} {os : OSState} {R : List (BlockId × Nat × Nat)} {S : BlockId → Prop}
    (h1 : LocalEffect m m1 os os R S (fun _ => False) (fun _ => False))
    (h2 : LocalEffect m1 m2 os os R S (fun _ => False) (fun _ => False)) :
    LocalEffect m m2 os os R S (fun _ => False) (fun _ => False) := by
  have ht := h1.trans h2
  have hf : (fun b => False ∨ (False ∧ (m.blocks b).isSome = true)) = fun _ => False :=
    funext fun _ => propext ⟨fun h => by simp at h, fun h => h.elim⟩
  rw [hf] at ht
  refine LocalEffect.mono (fun _ _ ⟨r, hr, hh⟩ => ⟨r, (List.mem_append.mp hr).elim id id, hh⟩)
    (fun _ ⟨r, hr, hh⟩ => ⟨r, (List.mem_append.mp hr).elim id id, hh⟩) ?_ ?_ ht
  · rintro b (h | h | ⟨_, h⟩)
    · exact h
    · exact h
    · exact h.elim
  · rintro b (⟨h, _⟩ | h) <;> exact h.elim

theorem fw_typedCell_meta {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {t : CTy} {blk blk' : Block}
    (hc : TypedCell tags m (.ptr b off) t) (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hmeta : BlockMetaEq blk blk') : TypedCell tags m' (.ptr b off) t := by
  obtain ⟨b1, o1, blk1, hp, hb1, hrw, hin, hal⟩ := hc
  cases hp; rw [hb] at hb1; cases hb1
  refine ⟨b, off, blk', rfl, hb', hmeta.2.2.1.trans hrw, ?_, ?_⟩
  · simpa [Mem.inBounds, hmeta.1] using hin
  · simpa [Mem.isAligned, hmeta.2.2.2.2, hmeta.2.1] using hal

theorem fw_typedCell_meta' {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off off2 : Int64} {len : Nat} {t : CTy}
    (hc : TypedCell tags m (.ptr b off) t) (hp : PreservesOutsideRange m m' b off2 len) :
    TypedCell tags m' (.ptr b off) t := by
  have hc' := hc
  obtain ⟨_, _, blk, hpe, hb, _⟩ := hc'
  cases hpe
  obtain ⟨blk', hb', e1, e2, e3, e4, e5⟩ := hp.1 blk hb
  exact fw_typedCell_meta hc hb hb' ⟨e1, e2, e3, e4, e5⟩

/-- The insertion-loop branch left after `read_buf`: the only remaining obligation. -/
def FwLoopLeaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness) (wsize more : Nat) (mX : Mem) (osX : OSState) : Prop :=
  ∀ (sb : BlockId) (soff : Int64) (vals : FieldVals) (strstart look : Nat),
    FwStart prog gEnv m0 os0 m os dw mX osX →
    DeflateWindowInv' prog.tags gEnv mX (.ptr sb soff) dw →
    TypedCell prog.tags mX (.ptr sb soff) (.structTy "z_stream_s") → sb ∉ dw.ownedList →
    StructAt prog.tags mX dw.stBid 0 internalStateSchema true vals →
    ∀ hsh hm ins hw wz, (vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
      vals "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧
      vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) ∧
      vals "high_water" = some (.int .u64 (BitVec.ofNat 64 hw)) ∧
      vals "window_size" = some (.int .u64 (BitVec.ofNat 64 wz)) ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "hash_shift" = some hsh ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "hash_mask" = some hm ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "window_size" = some wz) →
    (∃ wm, vals "prev" = some (.ptr dw.prevBid 0) ∧ vals "head" = some (.ptr dw.headBid 0) ∧
      vals "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)) ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "w_mask" = some wm) →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    strstart + look + more = 2 * wsize →
    vals "strm" = some (.ptr sb soff) →
    vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) →
    vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) →
    vals "window" = some (.ptr dw.winBid 0) →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
    ∀ m' os' (r : BitVec 32),
      FrozenReadBufPost' prog gEnv m0 os0 mX osX
        [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
          .int .u32 (BitVec.ofNat 32 more)] (.int .u32 r) m' os' →
      ∀ mL, SymHeap1B prog.tags m' os' mL os' dw.stBid 0 internalStateSchema
          (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) ["lookahead"] →
        3 ≤ look + r.toNat + ins →
        FwInsC h userExt m os dw wsize more r mL os'
          (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat) ins hsh hm

theorem fw_readLeaves_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {mX : Mem}
    (hloop : FwLoopLeaves h userExt m os dw wsize more mX os) :
    FwReadLeaves h userExt m os dw wsize more mX os := by
  intro sb soff vals strstart look hstart hwinX htcX hsbn hs hex hexw r_wsX hmeq v_strm v_ss v_lk v_win r_ss r_lk
    m' os' r hrb mL shb
  have hrb0 := hrb
  have hstart0 := hstart
  obtain ⟨hsh, hm, ins, hw, wz, v_hsh, v_hm, v_ins, v_hw, v_wz, r_hsh, r_hm, r_ins, r_hw, r_wz⟩ := hex
  have hok := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  -- the loop-entry invariant
  rcases hwinX.1 with ⟨hnd, hst_rw, r_stateX, _, _, _, _, _, _, _, _,
    ⟨_, _, lfX, lvlX, _, _, _, _, r_lfX, r_lvlX, _⟩, hwg, _⟩
  rcases hwg with ⟨wbits, wsize', _, winSize, _, r_ws', _, r_wsz, _, h15, hws_eq, _, hwinsz, _, hwin_rw, _, _, _, _,
    hhash, hgrp⟩
  have e_ws : wsize = wsize' := Option.some.inj (r_wsX.symm.trans r_ws')
  have e_wz : wz = winSize := Option.some.inj (r_wz.symm.trans r_wsz)
  subst e_ws e_wz
  rcases hhash with ⟨_, hbits, hsize, hmask, hshift, _, _, _, _, r_hm', r_hsh', _, h16, hhs_eq, hhm_eq, _, hsh2, _⟩
  have e_hm : hm = hmask := Option.some.inj (r_hm.symm.trans r_hm')
  have e_hsh : hsh = hshift := Option.some.inj (r_hsh.symm.trans r_hsh')
  subst e_hm e_hsh
  rcases hgrp with ⟨_, _, _, _, strstart0, _, look0, _, _, _, _, _, insert0, _, hw0, wblkX, _, _, _, _, r_ss0, _,
    r_lk0, _, _, _, _, _, r_ins0, _, r_hw0, hins_le, hfit, hhw, hfit2, _, _, _, _, _, _, _, _, hwbX, hinitX⟩
  have e1 : strstart = strstart0 := Option.some.inj (r_ss.symm.trans r_ss0)
  have e2 : look = look0 := Option.some.inj (r_lk.symm.trans r_lk0)
  have e3 : ins = insert0 := Option.some.inj (r_ins.symm.trans r_ins0)
  have e4 : hw = hw0 := Option.some.inj (r_hw.symm.trans r_hw0)
  subst e1 e2 e3 e4
  rcases hwin_rw with ⟨wbX, hwbX', _, hwperm, hwsz, _⟩
  have e_wb : wblkX = wbX := Option.some.inj (hwbX.symm.trans hwbX')
  subst e_wb
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hsw : dw.stBid ≠ dw.winBid := hnd'.1.1
  have hsbst : sb ≠ dw.stBid := fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])
  have hsbw : sb ≠ dw.winBid := fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hw15 : wsize ≤ 32768 := by rw [hws_eq]; exact hpow_hi
  have hhb16 : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) h16
  have hmore32 : more < 2 ^ 32 := by omega
  -- the `read_buf` postcondition
  obtain ⟨⟨hos', hlib', strmPtr, bufPtr, size, sb2, soff2, dw2, nI, nI', ai, ai', r2, hargs, hstrm, hwinA, hwinA',
    _, haccA, hzsA, hfldA, r_niA, r_aiA, r_niA', r_aiA', hret, hreq, hai', hr0, hrpos, hporA, hfpA, _, hlastA⟩,
    sb3, soff3, buf3, size3, ai3, mr, mb, hargs3, r_ai3, heffR, hsubR⟩ := hrb
  subst os'
  injection hargs with ea ta; injection ta with eb tb; injection tb with ec _
  subst ea eb
  injection ec with _ ec'
  injection hstrm with esb esoff
  subst esb esoff
  injection hargs3 with ea3 ta3; injection ta3 with eb3 tb3; injection tb3 with ec3 _
  injection ea3 with esb3 esoff3
  subst esb3 esoff3 eb3
  injection ec3 with _ ec3'
  have e_r : r = r2 := by injection hret with _ h2
  subst e_r
  have hst2 : dw2.stBid = dw.stBid := by
    have := hwinA.1.2.2.1
    rw [r_stateX] at this
    injection this with e; injection e with e'; exact e'.symm
  obtain ⟨_, hdw⟩ := fw_windowInv_unique hwinX hwinA hst2.symm
  subst hdw
  have e_ai3 : ai = ai3 := Option.some.inj (r_aiA.symm.trans r_ai3)
  subst e_ai3
  have hsz : (BitVec.ofNat 32 more).toNat = more := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hmore32)
  have hsize3 : size3.toNat = more := by rw [← ec3']; exact hsz
  have hsize : size.toNat = more := by rw [← ec']; exact hsz
  rw [hsize] at hreq
  have hreq' : r.toNat = min ai more := hreq
  have hai'' : ai' = ai - r.toNat := hai'
  have hr0' : r.toNat = 0 → nI' = nI := hr0
  have hrpos' : r.toNat > 0 → ∃ ib ioff bb boff, nI = .ptr ib ioff ∧
      Val.ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)) = .ptr bb boff ∧
      nI' = .ptr ib (Int64.ofInt (ioff.toInt + r.toNat)) ∧
      (ai' = 0 ∨ Readable m' nI' ai') ∧
      Readable m' (.ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int))) r.toNat ∧
      PreservesOutsideRange mX m' bb boff r.toNat := hrpos
  have hfpA' : ∀ b, (mX.blocks b).isSome → ¬ (b = sb ∨ (r.toNat > 0 ∧
      PtrBlock (Val.ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int))) = some b)) →
      m'.blocks b = mX.blocks b := hfpA.1
  clear hreq hai' hr0 hrpos
  -- blocks
  have hle3 := shb.sh.eff_block
  have hmL : ∀ x, x ≠ dw.stBid → (m'.blocks x).isSome → mL.blocks x = m'.blocks x :=
    fun x hx hs' => hle3.2.2.1 x hs' (by simp [TouchesBlock]) hx (fun h => h)
  obtain ⟨stbX, hstbX, _, hstpX, _⟩ := hst_rw
  have hstm' : m'.blocks dw.stBid = mX.blocks dw.stBid :=
    hfpA' _ (by rw [hstbX]; rfl) (fun hh => hh.elim (fun e => hsbst e.symm)
      (fun ⟨_, e⟩ => by simp only [PtrBlock, Option.some.injEq] at e; exact hsw e.symm))
  obtain ⟨stbL, hstL, _⟩ := hle3.2.2.2.1 dw.stBid stbX (hstm'.trans hstbX) (Or.inr rfl) (fun h => h)
  -- window after `read_buf`
  have hwin' : ∃ wb', m'.blocks dw.winBid = some wb' ∧ BlockMetaEq wblkX wb' ∧
      ∀ j < max hw (strstart + look + r.toNat), ∃ u : UInt8, wb'.bytes j = .byte u := by
    by_cases hrp : r.toNat > 0
    · obtain ⟨ib, ioff, bb, boff, _, hbuf, _, _, hrdb, hporB⟩ := hrpos' hrp
      injection hbuf with ebb eboff
      subst ebb eboff
      obtain ⟨wb', hwb', m1', m2', m3', m4', m5'⟩ := hporB.1 wblkX hwbX
      obtain ⟨wb'', hwb'', hby⟩ := hporB.2 wblkX hwbX
      rw [hwb'] at hwb''; cases hwb''
      have hoff : (Int64.ofInt ((strstart + look : Nat) : Int)).toInt = ((strstart + look : Nat) : Int) :=
        int64_ofInt_toInt (by omega) (by omega)
      refine ⟨wb', hwb', ⟨m1', m2', m3', m4', m5'⟩, fun j hj => ?_⟩
      by_cases hin : strstart + look ≤ j ∧ j < strstart + look + r.toNat
      · obtain ⟨b1, o1, blk1, hp1, hb1, _, hc1⟩ := hrdb
        injection hp1 with eb1 eo1
        subst eb1 eo1
        rw [hwb'] at hb1; cases hb1
        obtain ⟨u, hu⟩ := hc1 (j - (strstart + look)) (by omega)
        rw [hoff, Int.toNat_natCast, Nat.add_sub_cancel' hin.1] at hu
        exact ⟨u, hu⟩
      · rw [hby j (by rw [hoff]; omega)]
        exact hinitX j (by omega)
    · have hr0' : r.toNat = 0 := by omega
      have e := hfpA' dw.winBid (by rw [hwbX]; rfl)
        (fun hh => hh.elim (fun e => hsbw e.symm) (fun ⟨h1, _⟩ => by omega))
      refine ⟨wblkX, e.trans hwbX, BlockMetaEq.refl _, fun j hj => hinitX j (by omega)⟩
  obtain ⟨wb', hwb', hwmeta, hinit'⟩ := hwin'
  have hwbL : mL.blocks dw.winBid = some wb' := (hmL _ (Ne.symm hsw) (by rw [hwb']; rfl)).trans hwb'
  -- reads at `mL`
  have hboL := shb.bytesOut
  have hFL := fw_stFrameGen fw_lW_disjoint hok hcomp hboL (fun x hx => hx) (hstm'.trans hstbX) hstL
  have hNL : ∀ g, g ≠ "lookahead" → readNatField? prog.tags mL (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg =>
    (fw_readNat_congr (hFL g (by simpa using hg))).trans (fw_readNat_congr (hfldA g))
  have hIL : ∀ g, g ≠ "lookahead" → readIntField? prog.tags mL (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg =>
    (fw_readInt_congr (hFL g (by simpa using hg))).trans (fw_readInt_congr (hfldA g))
  have hRL : ∀ g, g ≠ "lookahead" → readField? prog.tags mL (.ptr dw.stBid 0) "internal_state" g =
      readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg =>
    (hFL g (by simpa using hg)).trans (hfldA g)
  have hlk32 : look + r.toNat < 2 ^ 32 := by omega
  have rL_lk : readNatField? prog.tags mL (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look + r.toNat) :=
    shb.sh.sAt.readNatField?_u32 (fld := "lookahead") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hlk32))
  have htc' : TypedCell prog.tags m' (.ptr sb soff) (.structTy "z_stream_s") := fw_typedCell_meta' htcX hporA
  have hsbS' : (m'.blocks sb).isSome := fw_typedCell_isSome htc'
  have hsbL : mL.blocks sb = m'.blocks sb := hmL sb hsbst hsbS'
  have hrle : r.toNat ≤ more := by rw [hreq']; exact Nat.min_le_right _ _
  have hfitL : strstart + (look + r.toNat) ≤ 2 * wsize := by omega
  -- the entry-to-loop relation
  obtain ⟨_, _, sb', soff', nI0, nIX, ai0, aiX, look0', lookX, r_strm0, _, hwin_m, _, hsiX, haccX, r_ni0, r_ai0,
    r_niX, r_aiX, r_lk0', r_lkX, eai, eni, elk, hdisj, b5, b6, b7, ⟨str1, wz1, r_s1, r_w1, h263⟩, hporX, _, hm5X,
    heffX⟩ := hstart
  have r_strmX : readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwinX.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  have e_sb : Val.ptr sb soff = Val.ptr sb' soff' :=
    Option.some.inj (r_strmX.symm.trans ((hm5X "strm" (by decide)).trans r_strm0))
  injection e_sb with e_sb1 e_sb2
  subst e_sb1 e_sb2
  have e_aiX : ai = aiX := Option.some.inj (r_aiA.symm.trans r_aiX)
  have e_nIX : nI = nIX := Option.some.inj (r_niA.symm.trans r_niX)
  have e_lkX : look = lookX := Option.some.inj (r_lk.symm.trans r_lkX)
  subst e_aiX e_nIX e_lkX
  have e_s1 : strstart = str1 := Option.some.inj (r_ss.symm.trans r_s1)
  have e_w1 : wz1 = 2 * wsize := Option.some.inj (r_w1.symm.trans (hwinsz ▸ r_wsz))
  subst e_s1 e_w1
  have hsbS3 : (mL.blocks sb).isSome := by rw [hsbL]; exact hsbS'
  have r_aiL : readNatField? prog.tags mL (.ptr sb soff) "z_stream_s" "avail_in" = some ai' :=
    (readNatField?_congr_block _ hsbL).trans r_aiA'
  have hm4 : 262 ≤ look + r.toNat ∨ ai' = 0 := by
    rcases Nat.le_total ai more with hle | hle
    · right; rw [hai'', hreq', Nat.min_eq_left hle]; exact Nat.sub_self _
    · left; rw [hreq', Nat.min_eq_right hle]; omega
  have hokS := zStreamLayoutOK_of_init h
  obtain ⟨hai32, rv_ai⟩ := readVal_u32_of_readNatField?_schema hokS rfl (by zlib_schema_field_tac) (by rfl) r_aiL
  refine ⟨ins, hsh, hm, wb', by rw [FieldVals.set_ne _ _ (by decide)]; exact v_hsh,
    by rw [FieldVals.set_ne _ _ (by decide)]; exact v_hm, by omega, by omega,
    by rw [FieldVals.set_ne _ _ (by decide)]; exact v_ins, hins_le, by omega, hwbL,
    by rw [hwmeta.1]; omega, fun j hj => hinit' j (by omega), hsw, fun h3b => ?_, fun h3 => ?_⟩
  · -- the `lookahead + insert < MIN_MATCH` exit goes straight to the tail
    have hlibL : LibGlobalsOk prog gEnv m0 os0 mL os := by
      refine LocalEffect.to_libGlobalsOk hlib' hle3 (fun x hm0x hne => ⟨touchesBlock_nil x, ?_, id⟩)
      rintro rfl
      obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib'.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib'.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hstm', hstbX] at hm_g; cases hm_g; rw [hstpX] at hro; cases hro.1
    have hmid : FwMidW prog gEnv dw sb soff mL :=
      ⟨m', stbL, look, look + r.toNat, strstart, hw, 2 * wsize, wb', hwinA', fun x hx hs' => hmL x hx hs', hsbS',
        hboL, hstL, (fw_readNat_congr (hfldA _)).trans r_lk, Nat.le_add_right _ _, rL_lk,
        (hNL _ (by decide)).trans r_ss, (hNL _ (by decide)).trans r_hw, (hNL _ (by decide)).trans (hwinsz ▸ r_wsz),
        hfitL, by omega, by omega, hwbL, by rw [hwmeta.2.2.1]; exact hwperm, by rw [hwmeta.1]; omega, hsw,
        fun j hj => hinit' j (by omega), fun h3' i hi => by
          have := Option.some.inj (hi.symm.trans ((hNL _ (by decide)).trans r_ins))
          omega⟩
    have hsiL : ∀ lvl,
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl → lvl ≠ 0 →
        ((∃ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∨
         (look + r.toNat = 0 ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)) →
        DeflateIdleLookExtra prog.tags mL dw := by
      intro lvl e1 e2 hc
      intro la lv lf bs ss f1 f2 f3 f4 f5
      rw [hIL _ (by decide), fw_readInt_congr (b6 "level" (by decide))] at f2
      rw [hIL _ (by decide), fw_readInt_congr (b6 "last_flush" (by decide))] at f3
      have elv : lv = lvl := Option.some.inj (f2.symm.trans e1)
      refine ⟨fun h0 => absurd (elv ▸ h0) e2, fun hlf => ?_⟩
      have ela : la = look + r.toNat := Option.some.inj (f1.symm.trans rL_lk)
      rcases hc with ⟨lf0, r_lf0, hlf0⟩ | ⟨hl0, hsi⟩
      · exact absurd ((Option.some.inj (f3.symm.trans r_lf0)) ▸ hlf) hlf0
      · rcases hwin_m.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwgm, _⟩
        rcases hwgm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgrpm⟩
        rcases hgrpm with ⟨bsm, _, _, _, ssm, _, _, _, _, _, _, _, _, _, _, _, r_bsm, _, _, _, r_ssm, _⟩
        obtain ⟨_, hbm⟩ := (hsi.2.2.2 look0' lvl lf bsm ssm r_lk0' e1 f3 r_bsm r_ssm).2 hlf
        obtain ⟨s1, b1, g1, g2, g3⟩ := b7 ssm bsm r_ssm r_bsm
        rw [hNL _ (by decide)] at f5
        rw [hIL _ (by decide)] at f4
        have es : ss = s1 := Option.some.inj (f5.symm.trans g1)
        have eb : bs = b1 := Option.some.inj (f4.symm.trans g2)
        subst es eb
        exact ⟨by omega, by omega⟩
    have hpL : FwPost0L prog gEnv m0 os0 m os dw mL os := by
      refine ⟨rfl, hlibL, sb, soff, nI0, nI', ai0, ai', look0', look + r.toNat, r_strm0, hsbn, hwin_m, hmid, hsiL,
        (haccX.trans ⟨haccA, hlastA.2⟩).congr_right hsbL, r_ni0, r_ai0, (readField?_congr_block _ hsbL).trans r_niA',
        r_aiL, r_lk0', rL_lk, by omega, by omega, fun he => ?_, fun hlt => ?_,
        fun fld hm => (readField?_congr_block _ hsbL).trans ((hzsA fld hm).trans (b5 fld hm)),
        fun fld hm => (hRL fld (by rintro rfl; exact absurd hm (by decide))).trans (b6 fld hm),
        fun s0 b0 f1 f2 => let ⟨s1, b1, g1, g2, g3⟩ := b7 s0 b0 f1 f2
          ⟨s1, b1, (hNL _ (by decide)).trans g1, (hIL _ (by decide)).trans g2, g3⟩,
        ⟨strstart, 2 * wsize, (hNL _ (by decide)).trans r_ss, (hNL _ (by decide)).trans (hwinsz ▸ r_wsz), h263⟩,
        fw_por_congr hsbL (hporX.trans hporA), hsbS3, hm4,
        fun fld hm => (hRL fld (by rintro rfl; exact hm (by decide))).trans (hm5X fld hm),
        fw_eff_trans (fw_eff_trans2 heffX (fw_eff_reshape heffR (fun b hb => ?_) hporA)) hle3
          (fun b hb => Or.inl hb)⟩
      · have hr0 : r.toNat = 0 := by omega
        rw [hr0' hr0]; exact eni
      · have hrp : r.toNat > 0 := by omega
        obtain ⟨ib, ioff, bb, boff, e_nI, _, e_nI', hrd', _, _⟩ := hrpos' hrp
        have hd0 : DisjointFrom nI0 (fun b => b = sb ∨ b ∈ dw.ownedList) := hdisj.resolve_left (by omega)
        rw [← eni] at hd0
        refine ⟨ib, ioff, eni ▸ e_nI, ?_, hrd'.imp id fun hrd => ⟨fw_readable_congr (fun b hb => ?_) hrd, ?_⟩⟩
        · have : ((ai0 : Int) - (ai' : Int)) = (r.toNat : Int) := by omega
          rw [this]; exact e_nI'
        · have hbib : b = ib := by subst e_nI'; simp only [PtrBlock, Option.some.injEq] at hb; exact hb.symm
          subst hbib
          have hnot : b ∉ dw.ownedList := fun hm => hd0 b (by rw [e_nI]; rfl) (Or.inr hm)
          exact hmL b (fun e => hnot (e ▸ by simp [DeflateWitness.ownedList])) (fw_readable_isSome hrd hb)
        · intro b hb
          subst e_nI'
          simp only [PtrBlock, Option.some.injEq] at hb
          subst hb
          exact hd0 _ (by rw [e_nI]; rfl)
      · rcases hsubR b hb with h1 | ⟨_, h2⟩
        · exact Or.inl h1
        · simp only [PtrBlock, Option.some.injEq] at h2
          exact Or.inr (Or.inr (Or.inl h2.symm))
    have htcL := fw_typedCell_congr hsbL htc'
    have hsS := (typedCell_to_structAt_zStream h htcL).withField (fld := "avail_in")
      (by zlib_schema_field_tac) (by exact rv_ai)
    refine ⟨sb, soff, _, ai', hsS, by rw [FieldVals.set_ne _ _ (by decide)]; exact v_strm, by vc_field_vals_tac,
      hlk32, hai32, hm4, ?_⟩
    exact fw_tailLeaves_of_post0L h hpL shb.sh.sAt (by rw [FieldVals.set_ne _ _ (by decide)]; exact v_hw)
      (by rw [FieldVals.set_ne _ _ (by decide)]; exact v_wz) (by rw [FieldVals.set_ne _ _ (by decide)]; exact v_ss)
      (FieldVals.set_self _ _ _) (by rw [FieldVals.set_ne _ _ (by decide)]; exact v_win)
      ⟨by omega, hlk32, by omega, by omega⟩
  · exact hloop sb soff vals strstart look hstart0 hwinX htcX hsbn hs hsh hm ins hw wz
      ⟨v_hsh, v_hm, v_ins, v_hw, v_wz, r_hsh, r_hm, r_ins, r_hw, r_wz⟩ hexw r_wsX hmeq v_strm v_ss v_lk v_win r_ss r_lk
      m' os r hrb0 mL shb h3

/-- `FwLoopLeaves` with the loop-entry facts discharged: only the loop exit remains. -/
def FwLoopLeaves2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness) (wsize more : Nat) (mX : Mem) (osX : OSState) : Prop :=
  ∀ (sb : BlockId) (soff : Int64) (vals : FieldVals) (strstart look : Nat),
    FwStart prog gEnv m0 os0 m os dw mX osX →
    DeflateWindowInv' prog.tags gEnv mX (.ptr sb soff) dw →
    TypedCell prog.tags mX (.ptr sb soff) (.structTy "z_stream_s") → sb ∉ dw.ownedList →
    StructAt prog.tags mX dw.stBid 0 internalStateSchema true vals →
    ∀ hsh hm ins hw wz, (vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
      vals "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧
      vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) ∧
      vals "high_water" = some (.int .u64 (BitVec.ofNat 64 hw)) ∧
      vals "window_size" = some (.int .u64 (BitVec.ofNat 64 wz)) ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "hash_shift" = some hsh ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "hash_mask" = some hm ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "window_size" = some wz) →
    (∃ wm, vals "prev" = some (.ptr dw.prevBid 0) ∧ vals "head" = some (.ptr dw.headBid 0) ∧
      vals "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)) ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "w_mask" = some wm) →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    strstart + look + more = 2 * wsize →
    vals "strm" = some (.ptr sb soff) →
    vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) →
    vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) →
    vals "window" = some (.ptr dw.winBid 0) →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
    ∀ m' os' (r : BitVec 32),
      FrozenReadBufPost' prog gEnv m0 os0 mX osX
        [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
          .int .u32 (BitVec.ofNat 32 more)] (.int .u32 r) m' os' →
      ∀ mL, SymHeap1B prog.tags m' os' mL os' dw.stBid 0 internalStateSchema
          (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) ["lookahead"] →
        3 ≤ look + r.toNat + ins →
        FwInsExit h userExt m os dw wsize more r mL os'
          (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat) ins hsh hm

theorem fw_loopLeaves_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {mX : Mem}
    (hl2 : FwLoopLeaves2 h userExt m os dw wsize more mX os) :
    FwLoopLeaves h userExt m os dw wsize more mX os := by
  intro sb soff vals strstart look hstart hwinX htcX hsbn hs hsh hm ins hw wz hex hexw r_wsX hmeq v_strm v_ss v_lk
    v_win r_ss r_lk m' os' r hrb mL shb h3
  have hexit := hl2 sb soff vals strstart look hstart hwinX htcX hsbn hs hsh hm ins hw wz hex hexw r_wsX hmeq v_strm
    v_ss v_lk v_win r_ss r_lk m' os' r hrb mL shb h3
  obtain ⟨v_hsh, v_hm, v_ins, _, _, _, r_hm, _, _, r_wz⟩ := hex
  obtain ⟨wm, v_pv, v_hd, v_wm, r_wm⟩ := hexw
  rcases hwinX.1 with ⟨hnd, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize', wmask, winSize, _, r_ws', r_wm', r_wsz, _, h15, hws_eq, hwm_eq, hwinsz, _, _, _,
    hprev_rw, hpev, _, hhash, _⟩
  have e_ws : wsize = wsize' := Option.some.inj (r_wsX.symm.trans r_ws')
  subst e_ws
  have e_wm : wm = wmask := Option.some.inj (r_wm.symm.trans r_wm')
  subst e_wm
  have e_wz : wz = winSize := Option.some.inj (r_wz.symm.trans r_wsz)
  subst e_wz
  rcases hhash with ⟨_, hbits, hsize, hmask, _, _, _, _, _, r_hm', _, _, h16, hhs_eq, hhm_eq, _, _, _, _, hhb,
    _, hhp, hhsz, _, hhev, hhd⟩
  have e_hm : hm = hmask := Option.some.inj (r_hm.symm.trans r_hm')
  subst e_hm
  rcases hprev_rw with ⟨pb, hpb, _, hpp, hpsz, _⟩
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨hsw, hsp_, hsh_, _, _⟩, ⟨hwp, hwh, _, _⟩, ⟨hph, _, _⟩, _, _⟩ := hnd'
  have hsbst : sb ≠ dw.stBid := fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])
  have hhb16 : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) h16
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  -- blocks after `read_buf` and the `lookahead` store
  obtain ⟨⟨hos', _, strmPtr, bufPtr, size, sb2, soff2, _, _, _, ai, _, r2, hargs, hstrm, _, _, _, _, _, _, _, _, _, _,
    hret, hreq, _, _, _, _, hfpA, _, _⟩, _⟩ := hrb
  subst hos'
  injection hargs with ea ta; injection ta with eb tb; injection tb with ec _
  subst ea eb
  injection ec with _ ec'
  injection hstrm with esb esoff
  subst esb esoff
  have e_r : r = r2 := by injection hret with _ h2
  subst e_r
  have hmore32 : more < 2 ^ 32 := by omega
  have hsz : (BitVec.ofNat 32 more).toNat = more := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hmore32)
  have hrle : r.toNat ≤ more := by
    have hq : r.toNat = min ai size.toNat := hreq
    rw [hq, ← ec']; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_eq hsz)
  have hkeep : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → x ≠ sb → (mX.blocks x).isSome → mL.blocks x = mX.blocks x := by
    intro x h1 h2 h3' hs'
    have e1 : m'.blocks x = mX.blocks x := hfpA.1 x hs' (fun hh => hh.elim (fun e => h3' e)
      (fun ⟨_, e⟩ => by simp only [PtrBlock, Option.some.injEq] at e; exact h2 e.symm))
    exact (shb.sh.eff_block.2.2.1 x (by rw [e1]; exact hs') (by simp [TouchesBlock]) h1 (fun h => h)).trans e1
  have hpbL : mL.blocks dw.prevBid = some pb :=
    (hkeep _ (Ne.symm hsp_) (Ne.symm hwp) (fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])) (by rw [hpb]; rfl)).trans hpb
  have hhbL := (hkeep _ (Ne.symm hsh_) (Ne.symm hwh) (fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList]))
    (by rw [hhb]; rfl))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨str1, wz1, r_s1, r_w1, h263⟩, _⟩ := hstart
  have e_s1 : strstart = str1 := Option.some.inj (r_ss.symm.trans r_s1)
  have e_w1 : wz1 = 2 * wsize := Option.some.inj (r_w1.symm.trans (hwinsz ▸ r_wsz))
  subst e_s1 e_w1
  refine ⟨wbits, pb, _, (FieldVals.set_self _ _ _), by rw [FieldVals.set_ne _ _ (by decide)]; exact v_ss,
    by rw [FieldVals.set_ne _ _ (by decide)]; exact v_win, by rw [FieldVals.set_ne _ _ (by decide)]; exact v_pv,
    by rw [FieldVals.set_ne _ _ (by decide)]; exact v_hd,
    by rw [FieldVals.set_ne _ _ (by decide), v_wm, hwm_eq, hws_eq], by omega, by omega, by omega,
    by rw [← hws_eq]; omega, hpbL, hpp, by rw [← hws_eq]; exact hpsz, hpev pb hpb,
    hhbL.trans hhb, hhp, by omega, hhev, hsp_, hsh_, hwp, hwh, hph, fun i hi => ?_, hexit⟩
  obtain ⟨hv, hrd, _⟩ := hhd i (by omega)
  exact ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhbL _ _).trans hrd⟩

/-- The remaining obligation: at every insertion-loop exit the relaxed tail-entry state `FwPost0L` holds. -/
def FwLoopLeaves3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness) (wsize more : Nat) (mX : Mem) (osX : OSState) : Prop :=
  ∀ (sb : BlockId) (soff : Int64) (vals : FieldVals) (strstart look : Nat),
    FwStart prog gEnv m0 os0 m os dw mX osX →
    DeflateWindowInv' prog.tags gEnv mX (.ptr sb soff) dw →
    TypedCell prog.tags mX (.ptr sb soff) (.structTy "z_stream_s") → sb ∉ dw.ownedList →
    StructAt prog.tags mX dw.stBid 0 internalStateSchema true vals →
    ∀ hsh hm ins hw wz, (vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
      vals "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧
      vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) ∧
      vals "high_water" = some (.int .u64 (BitVec.ofNat 64 hw)) ∧
      vals "window_size" = some (.int .u64 (BitVec.ofNat 64 wz)) ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "hash_shift" = some hsh ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "hash_mask" = some hm ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "window_size" = some wz) →
    (∃ wm, vals "prev" = some (.ptr dw.prevBid 0) ∧ vals "head" = some (.ptr dw.headBid 0) ∧
      vals "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)) ∧
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "w_mask" = some wm) →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    strstart + look + more = 2 * wsize →
    vals "strm" = some (.ptr sb soff) →
    vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) →
    vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) →
    vals "window" = some (.ptr dw.winBid 0) →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
    ∀ m' os' (r : BitVec 32),
      FrozenReadBufPost' prog gEnv m0 os0 mX osX
        [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
          .int .u32 (BitVec.ofNat 32 more)] (.int .u32 r) m' os' →
      ∀ mL, SymHeap1B prog.tags m' os' mL os' dw.stBid 0 internalStateSchema
          (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) ["lookahead"] →
        3 ≤ look + r.toNat + ins →
        FwInsExitP h userExt m os dw wsize more r mL os'
          (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat) ins hsh hm
          sb soff

theorem fw_loopLeaves2_of_3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {mX : Mem}
    (hl3 : FwLoopLeaves3 h userExt m os dw wsize more mX os) :
    FwLoopLeaves2 h userExt m os dw wsize more mX os := by
  intro sb soff vals strstart look hstart hwinX htcX hsbn hs hsh hm ins hw wz hex hexw r_wsX hmeq v_strm v_ss v_lk
    v_win r_ss r_lk m' os' r hrb mL shb h3
  have hP := hl3 sb soff vals strstart look hstart hwinX htcX hsbn hs hsh hm ins hw wz hex hexw r_wsX hmeq v_strm
    v_ss v_lk v_win r_ss r_lk m' os' r hrb mL shb h3
  have r_strmX : readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwinX.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5X, _⟩ :=
    hstart
  exact fw_insExit_of_P h hP ((hm5X "strm" (by decide)).symm.trans r_strmX)

end Zlib.Proof
