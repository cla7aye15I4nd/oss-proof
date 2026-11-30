import Zlib.Proof.Deflate.Fill.WindowMid2Tail

/-!
# `fill_window`: the insertion-loop exit (`Zlib.Proof.DeflateFillWindowLoopExit`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 6400000

def FwInsExitP2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
            FwPost0L2 prog gEnv m0 os0 m os dw m1 osL ∧
              TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s"))

theorem fw_insExit_of_P2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {r : BitVec 32} {mL : Mem} {osL : OSState} {valsL : FieldVals}
    {strstart lookL ins hsh hm : Nat} {sb : BlockId} {soff : Int64}
    (hP : FwInsExitP2 h userExt m os dw wsize more r mL osL valsL strstart lookL ins hsh hm sb soff)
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
  obtain ⟨_, _, _, lk, s1, hw1, wz1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_lk1, r_ss1, r_hw1, r_wz1,
    hfit1, hhw1, hwz1, _⟩ := hmid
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
  have htl := fw_tailLeaves_of_post0L2 h (vws := .int .u32 (BitVec.ofNat 32 wsize))
    (vmore := .int .u32 (BitVec.ofNat 32 more)) (vn := .int .u32 r) hp hsV
    (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac)
    (by vc_field_vals_tac) ⟨hss32, hlk32, hhw64, hwz64⟩
  have hokS := zStreamLayoutOK_of_init h
  obtain ⟨hai32, rv_ai⟩ := readVal_u32_of_readNatField?_schema hokS rfl (by zlib_schema_field_tac) (by rfl) r_ai'
  have hsS := (typedCell_to_structAt_zStream h htc1).withField (fld := "avail_in")
    (by zlib_schema_field_tac) (by exact rv_ai)
  exact fwCond_false hsV hsS (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac) hlk32 hai32 hm4
    (fwTail_of_leaves h userExt htl)


def FwLoopLeaves4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
        FwInsExitP2 h userExt m os dw wsize more r mL os'
          (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat) ins hsh hm
          sb soff

theorem fw_loopLeaves2_of_4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {mX : Mem}
    (hl3 : FwLoopLeaves4 h userExt m os dw wsize more mX os) :
    FwLoopLeaves2 h userExt m os dw wsize more mX os := by
  intro sb soff vals strstart look hstart hwinX htcX hsbn hs hsh hm ins hw wz hex hexw r_wsX hmeq v_strm v_ss v_lk
    v_win r_ss r_lk m' os' r hrb mL shb h3
  have hP := hl3 sb soff vals strstart look hstart hwinX htcX hsbn hs hsh hm ins hw wz hex hexw r_wsX hmeq v_strm
    v_ss v_lk v_win r_ss r_lk m' os' r hrb mL shb h3
  have r_strmX : readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwinX.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5X, _⟩ :=
    hstart
  exact fw_insExit_of_P2 h hP ((hm5X "strm" (by decide)).symm.trans r_strmX)

end Zlib.Proof
