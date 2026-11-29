import Zlib.Proof.DeflateFillWindowTailPost

/-!
# `fill_window`: `FwRestLeaves5` from the loop-entry state (`Zlib.Proof.DeflateFillWindowRestLeaves`)

The loop-entry struct facts are projections of `DeflateWindowInv'`; the `avail_in == 0` exit goes to the
tail through `FwPost0`. What remains is the `read_buf` branch, `FwReadLeaves`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `FwPost0` without the progress clause: the relation between the entry memory and the loop-entry memory. -/
def FwStart (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (m' : Mem) (os' : OSState) : Prop :=
  let sPtr : Val := .ptr dw.stBid 0
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sb soff nextIn nextIn' availIn availIn' look look',
    readField? prog.tags m sPtr "internal_state" "strm" = some (.ptr sb soff) ∧ sb ∉ dw.ownedList ∧
    DeflateWindowInv prog.tags gEnv m (.ptr sb soff) dw ∧
    DeflateWindowInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    (∀ lvl,
      readIntField? prog.tags m sPtr "internal_state" "level" = some lvl → lvl ≠ 0 →
      ((∃ lf, readIntField? prog.tags m sPtr "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∨
       (look' = 0 ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)) →
      DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw) ∧
    (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m' (.ptr sb soff)) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" = some nextIn' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' ∧
    readNatField? prog.tags m sPtr "internal_state" "lookahead" = some look ∧
    readNatField? prog.tags m' sPtr "internal_state" "lookahead" = some look' ∧
    availIn' = availIn ∧ nextIn' = nextIn ∧ look' = look ∧
    (availIn = 0 ∨ DisjointFrom nextIn (fun b => b = sb ∨ b ∈ dw.ownedList)) ∧
    (∀ fld, fld ∈ (["next_out", "avail_out", "total_out", "data_type", "msg"] : List String) →
      readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
    (∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
        "pending_buf_size", "last_flush", "match_available", "level", "strategy",
        "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
        "bi_valid", "bi_used"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    (∀ str0 bks0,
      readNatField? prog.tags m sPtr "internal_state" "strstart" = some str0 →
      readIntField? prog.tags m sPtr "internal_state" "block_start" = some bks0 →
      ∃ str1 bks1,
        readNatField? prog.tags m' sPtr "internal_state" "strstart" = some str1 ∧
        readIntField? prog.tags m' sPtr "internal_state" "block_start" = some bks1 ∧
        (str1 : Int) - bks1 = (str0 : Int) - bks0) ∧
    (∃ str1 winSize,
      readNatField? prog.tags m' sPtr "internal_state" "strstart" = some str1 ∧
      readNatField? prog.tags m' sPtr "internal_state" "window_size" = some winSize ∧
      str1 + 263 ≤ winSize) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    (m'.blocks sb).isSome ∧
    (∀ fld, fld ∉ fwChanged →
      readField? prog.tags m' sPtr "internal_state" fld = readField? prog.tags m sPtr "internal_state" fld) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)

/-- The `read_buf` branch of `FwRestLeaves5`, for every struct view of the loop-entry memory. -/
def FwReadLeaves {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness) (wsize more : Nat) (mX : Mem) (osX : OSState) : Prop :=
  ∀ (sb : BlockId) (soff : Int64) (vals : FieldVals) (strstart look : Nat),
    FwStart prog gEnv m0 os0 m os dw mX osX →
    DeflateWindowInv' prog.tags gEnv mX (.ptr sb soff) dw →
    TypedCell prog.tags mX (.ptr sb soff) (.structTy "z_stream_s") → sb ∉ dw.ownedList →
    StructAt prog.tags mX dw.stBid 0 internalStateSchema true vals →
    (∃ hsh hm ins hw wz, vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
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
        FwInsLeaves3 h userExt m os dw wsize more r mL os'
          (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat)

theorem fw_restLeaves5_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {mX : Mem} {sb : BlockId} {soff : Int64} {ai : Nat}
    (hwin : DeflateWindowInv' prog.tags gEnv mX (.ptr sb soff) dw)
    (htc : TypedCell prog.tags mX (.ptr sb soff) (.structTy "z_stream_s"))
    (hsbn : sb ∉ dw.ownedList)
    (r_ai : readNatField? prog.tags mX (.ptr sb soff) "z_stream_s" "avail_in" = some ai)
    (hmore : more < 2 ^ 32)
    (hP0 : ai = 0 → FwPost0 prog gEnv m0 os0 m os dw mX os)
    (hstart : FwStart prog gEnv m0 os0 m os dw mX os)
    (r_wsX : readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (hmoreEq : ∀ s l, readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some s →
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some l → s + l + more = 2 * wsize)
    (hRL : FwReadLeaves h userExt m os dw wsize more mX os) :
    FwRestLeaves5 h userExt m os dw wsize more mX os := by
  have hok_d := internalStateLayoutOK_of_init h
  rcases hwin.1 with ⟨hnd, hst_rw, _, _, _, _, _, r_strm, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize', wmask, winSize, _, _, r_wm, r_wsz, _, h15, hws_eq, _, hwinsz, r_win, hwin_rw,
    r_prev, _, _, _, hhash, hgrp⟩
  rcases hhash with ⟨_, _, _, hmask, hshift, _, _, _, _, r_hm, r_hsh, _, _, _, _, _, _, _, r_head, _⟩
  rcases hgrp with ⟨_, _, _, _, strstart, _, look, _, _, _, _, _, insert, _, hw, _, _, _, _, _, r_ss, _, r_lk, _, _,
    _, _, _, r_ins, _, r_hw, _, hfit, _⟩
  rcases hwin_rw with ⟨wblk, hwb, _, _, hwsz, _⟩
  rcases hst_rw with ⟨stb, hstb, _⟩
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hne : dw.stBid ≠ dw.winBid := hnd'.1.1
  have hne_sb : dw.stBid ≠ sb := fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hwz : winSize ≤ 65536 := by rw [hwinsz, hws_eq]; omega
  have rv_strm := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_strm
  obtain ⟨_, rv_ss⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ss
  obtain ⟨_, rv_lk⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_lk
  have rv_win := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_win
  obtain ⟨_, rv_hsh⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_hsh
  obtain ⟨_, rv_hm⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_hm
  obtain ⟨_, rv_ins⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ins
  obtain ⟨_, rv_hw⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_hw
  obtain ⟨_, rv_wsz⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_wsz
  have rv_prev := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_prev
  have rv_head := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_head
  obtain ⟨_, rv_wm⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_wm
  have hs := ((DeflateStateInvCore.to_structAt_empty h hwin.1).withField (fld := "strm")
      (by deflate_schema_field_tac) (by exact rv_strm)
    |>.withField (fld := "strstart") (by deflate_schema_field_tac) (by exact rv_ss)
    |>.withField (fld := "lookahead") (by deflate_schema_field_tac) (by exact rv_lk)
    |>.withField (fld := "window") (by deflate_schema_field_tac) (by exact rv_win)
    |>.withField (fld := "hash_shift") (by deflate_schema_field_tac) (by exact rv_hsh)
    |>.withField (fld := "hash_mask") (by deflate_schema_field_tac) (by exact rv_hm)
    |>.withField (fld := "insert") (by deflate_schema_field_tac) (by exact rv_ins)
    |>.withField (fld := "high_water") (by deflate_schema_field_tac) (by exact rv_hw)
    |>.withField (fld := "window_size") (by deflate_schema_field_tac) (by exact rv_wsz)
    |>.withField (fld := "prev") (by deflate_schema_field_tac) (by exact rv_prev)
    |>.withField (fld := "head") (by deflate_schema_field_tac) (by exact rv_head)
    |>.withField (fld := "w_mask") (by deflate_schema_field_tac) (by exact rv_wm))
  have hokS := zStreamLayoutOK_of_init h
  obtain ⟨hai32, rv_ai⟩ := readVal_u32_of_readNatField?_schema hokS rfl (by zlib_schema_field_tac) (by rfl) r_ai
  have hsS := (typedCell_to_structAt_zStream h htc).withField (fld := "avail_in")
    (by zlib_schema_field_tac) (by exact rv_ai)
  refine ⟨sb, soff, _, _, strstart, look, ai, wblk, hs, hsS, by vc_field_vals_tac, by vc_field_vals_tac,
    by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, hai32, by omega, hmore, hwb, by omega,
    fun h0 => fw_tailLeaves_of_post0 h (hP0 h0), by rw [hstb]; rfl, hne_sb, hne, fun _ => ?_⟩
  exact hRL sb soff _ strstart look hstart hwin htc hsbn hs
    ⟨hshift, hmask, insert, hw, winSize, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac,
      by vc_field_vals_tac, by vc_field_vals_tac, r_hsh, r_hm, r_ins, r_hw, r_wsz⟩
    ⟨wmask, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, r_wm⟩ r_wsX (hmoreEq _ _ r_ss r_lk)
    (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac) (by vc_field_vals_tac) r_ss r_lk

end Zlib.Proof
