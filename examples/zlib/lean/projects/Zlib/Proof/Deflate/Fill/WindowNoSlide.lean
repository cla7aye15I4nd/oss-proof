import Zlib.Proof.Deflate.Fill.WindowReadPre

/-!
# `fill_window`: `ReadBufPre'` in the no-slide case (`Zlib.Proof.DeflateFillWindowNoSlide`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- `FwRestLeaves3` without the `ReadBufPre'` obligation. -/
def FwRestLeaves5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness)
    (wsize more : Nat) (mX : Mem) (osX : OSState) : Prop :=
  ∃ (sb : BlockId) (soff : Int64) (vals valsS : FieldVals) (strstart look availIn : Nat) (wblk : Block),
    StructAt prog.tags mX dw.stBid 0 internalStateSchema true vals ∧
    StructAt prog.tags mX sb soff zStreamSchema true valsS ∧
    vals "strm" = some (.ptr sb soff) ∧
    vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) ∧
    vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) ∧
    vals "window" = some (.ptr dw.winBid 0) ∧
    valsS "avail_in" = some (.int .u32 (BitVec.ofNat 32 availIn)) ∧
    availIn < 2 ^ 32 ∧ strstart + look ≤ 65536 ∧ more < 2 ^ 32 ∧
    mX.blocks dw.winBid = some wblk ∧ strstart + look ≤ wblk.size ∧
    (availIn = 0 →
      FwTailLeaves h m os dw (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more)) .undef mX osX) ∧
    (mX.blocks dw.stBid).isSome = true ∧ dw.stBid ≠ sb ∧ dw.stBid ≠ dw.winBid ∧
    (availIn ≠ 0 →
      ∀ m' os' (r : BitVec 32),
        FrozenReadBufPost' prog gEnv m0 os0 mX osX
          [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
            .int .u32 (BitVec.ofNat 32 more)] (.int .u32 r) m' os' →
        ∀ mL, SymHeap1B prog.tags m' os' mL os' dw.stBid 0 internalStateSchema
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) ["lookahead"] →
          FwInsLeaves3 h userExt m os dw wsize more r mL os'
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat))

theorem fwRestLeaves3_of_5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize : Nat} {strmE : Val}
    (hpre : FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0])
    (hwinE : DeflateWindowInv' prog.tags gEnv m strmE dw)
    {more : Nat} (hmore : ∀ s l w,
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some s →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some l →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some w → s + l + more ≤ 2 * w)
    (hl : FwRestLeaves5 h userExt m os dw wsize more m os) :
    FwRestLeaves3 h userExt m os dw wsize more m os := by
  obtain ⟨sb', soff', vals, valsS, strstart, look, availIn', wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    hbrk, hsome, hne_sb, hne_sw, hrd⟩ := hl
  refine ⟨sb', soff', vals, valsS, strstart, look, availIn', wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    hbrk, hsome, hne_sb, hne_sw, fun hne => ⟨?_, hrd hne⟩⟩
  obtain ⟨hlib, sPtr, strmPtr, sb, soff, dw', nextIn, availIn, look0, hargs, hsp, hstrm, htc, hwin, hti, hsb, _, _,
    r_ni, r_ai, hin_or⟩ := hpre
  subst hsp hstrm
  have hst_eq : dw'.stBid = dw.stBid := by
    injection hargs with e1; injection e1 with e2; exact e2.symm
  obtain ⟨_, hdw⟩ := fw_windowInv_unique hwin hwinE hst_eq
  subst dw'
  have r_strm_v : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') :=
    a1.readField?_eq (fld := "strm") rfl (by deflate_schema_field_tac) a3
  have r_strm_w : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwin.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  rw [r_strm_v] at r_strm_w
  injection r_strm_w with e3; injection e3 with esb esoff
  subst esb esoff
  have r_ss := a1.readNatField?_u32 (fld := "strstart") rfl (by deflate_schema_field_tac) a4
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have r_lk := a1.readNatField?_u32 (fld := "lookahead") rfl (by deflate_schema_field_tac) a5
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  exact fw_readBufPre_of_win hlib htc hwin hti hsb r_ni r_ai hin_or r_ss r_lk
    (fun w hw => hmore _ _ w r_ss r_lk hw)

theorem fw_win_fit {tags : TypeEnv} {gEnv : Env} {m : Mem} {strm : Val} {dw : DeflateWitness}
    (hwin : DeflateWindowInv' tags gEnv m strm dw) {s l w : Nat}
    (r_ss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_lk : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some l)
    (r_w : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some w) : s + l ≤ 2 * w := by
  rcases hwin.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨_, wsize, _, winSize, _, r_ws, _, _, _, _, _, _, hwinsz, _, _, _, _, _, _, _, hgrp⟩
  rcases hgrp with ⟨_, _, _, _, strstart0, _, look0, _, _, _, _, _, _, _, _, _, _, _, _, _, r_ss0, _, r_lk0, _, _,
    _, _, _, _, _, _, _, hfit, _⟩
  have e1 : s = strstart0 := Option.some.inj (r_ss.symm.trans r_ss0)
  have e2 : l = look0 := Option.some.inj (r_lk.symm.trans r_lk0)
  have e3 : w = wsize := Option.some.inj (r_w.symm.trans r_ws)
  subst e1 e2 e3
  rw [hwinsz] at hfit; exact hfit

theorem fw_more_fit {s l w strstart look wsize : Nat} (hs : s = strstart) (hl : l ≤ look) (hw : w = wsize)
    (h : s + l ≤ 2 * w) : s + l + (2 * wsize - look - strstart) ≤ 2 * w := by omega

def FwEntryObl5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (wsize : Nat)
    (vals : FieldVals) (strstart look ins : Nat) (msv : BitVec 32) (bks : Int) (wblk : Block) : Prop :=
  (strstart < wsize + (wsize - 262) →
    FwRestLeaves5 h userExt m os dw wsize (2 * wsize - look - strstart) m os) ∧
  (wsize + (wsize - 262) ≤ strstart →
    ∀ m1 wblk1 m2 vals2 w2, m.nextBlock ≤ m1.nextBlock →
    (∀ x, x ≠ dw.winBid → m1.blocks x = m.blocks x) →
    m1.blocks dw.winBid = some wblk1 →
    BlockWrittenAt wblk wblk1 0
      ((List.range (strstart + look - wsize)).map fun i => wblk.bytes (wsize + i)) →
    SymHeap1B prog.tags m1 os m2 os dw.stBid 0 internalStateSchema vals2 w2 →
    (∀ f, f ∉ (["match_start", "strstart", "block_start", "insert"] : List String) → vals2 f = vals f) →
    vals2 "match_start" = some (.int .u32 (msv - BitVec.ofNat 32 wsize)) →
    vals2 "strstart" = some (.int .u32 (BitVec.ofNat 32 (strstart - wsize))) →
    vals2 "block_start" = some (.int .i64 (BitVec.ofInt 64 bks - BitVec.ofInt 64 (wsize : Int))) →
    vals2 "insert" = some (.int .u32 (BitVec.ofNat 32 (min ins (strstart - wsize)))) →
    (∀ x ∈ w2, x ∈ (["match_start", "strstart", "block_start", "insert"] : List String)) →
    ∀ m3, FrozenSlideHashPost' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m3 os →
      FwRestLeaves3 h userExt m os dw wsize (2 * wsize - look - (strstart - wsize)) m3 os)

theorem fwEntryObl4_of_5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {strmPtr : Val} {wsize : Nat} {vals : FieldVals} {strstart look ins : Nat}
    {msv : BitVec 32} {bks : Int} {wblk : Block}
    (hpre : FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0])
    (hwin : DeflateWindowInv' prog.tags gEnv m strmPtr dw)
    (hs : StructAt prog.tags m dw.stBid 0 internalStateSchema true vals)
    (hv_ss : vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)))
    (hv_lk : vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)))
    (hv_ws : vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize))) (hws : wsize ≤ 32768)
    (hl : FwEntryObl5 h userExt m os dw wsize vals strstart look ins msv bks wblk) :
    FwEntryObl4 h userExt m os dw wsize vals strstart look ins msv bks wblk := by
  refine ⟨fun hlt => fwRestLeaves3_of_5 hpre hwin ?_ (hl.1 hlt), hl.2⟩
  intro s l w r_s r_l r_w
  have q_s := hs.readNatField?_u32 (fld := "strstart") rfl (by deflate_schema_field_tac) hv_ss
    (BitVec.toNat_ofNat _ _)
  have q_l := hs.readNatField?_u32 (fld := "lookahead") rfl (by deflate_schema_field_tac) hv_lk
    (BitVec.toNat_ofNat _ _)
  have q_w := hs.readNatField?_u32 (fld := "w_size") rfl (by deflate_schema_field_tac) hv_ws
    (BitVec.toNat_ofNat _ _)
  have es : s = strstart := (Option.some.inj (r_s.symm.trans q_s)).trans (Nat.mod_eq_of_lt (by omega))
  have el : l ≤ look := (Option.some.inj (r_l.symm.trans q_l)) ▸ Nat.mod_le _ _
  have ew : w = wsize := (Option.some.inj (r_w.symm.trans q_w)).trans (Nat.mod_eq_of_lt (by omega))
  exact fw_more_fit es el ew (fw_win_fit hwin r_s r_l r_w)

noncomputable def fillWindowSpec5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hobl : ∀ m os (dw : DeflateWitness) (strmPtr : Val) (wsize : Nat) (vals : FieldVals)
      (strstart look ins matchStart : Nat) (bks : Int) (wblk : Block),
      FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0] →
      DeflateWindowInv' prog.tags gEnv m strmPtr dw →
      StructAt prog.tags m dw.stBid 0 internalStateSchema true vals →
      vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) →
      vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) →
      vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) →
      vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize)) →
      wsize ≤ 32768 →
      (∃ hsize : Nat, hsize ≤ 65536 ∧ vals "hash_size" = some (.int .u32 (BitVec.ofNat 32 hsize))) →
      vals "prev" = some (.ptr dw.prevBid 0) →
      vals "head" = some (.ptr dw.headBid 0) →
      m.blocks dw.winBid = some wblk →
      (readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_start" = some matchStart ∧
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks) →
      FwEntryObl5 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpec4 h userExt
    (fun m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      fwEntryObl4_of_5 a1 a2 a3 a4 a5 a7 a8
        (hobl m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13))

end Zlib.Proof
