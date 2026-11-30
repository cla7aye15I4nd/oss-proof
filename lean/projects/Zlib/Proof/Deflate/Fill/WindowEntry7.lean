import Zlib.Proof.Deflate.Fill.WindowNoRead

/-!
# `fill_window`: entry obligations reduced to the `read_buf` branch (`Zlib.Proof.DeflateFillWindowEntry7`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def FwEntryObl7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (wsize : Nat)
    (vals : FieldVals) (strstart look ins : Nat) (msv : BitVec 32) (bks : Int) (wblk : Block) : Prop :=
  (strstart < wsize + (wsize - 262) →
    FwReadLeaves h userExt m os dw wsize (2 * wsize - look - strstart) m os) ∧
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
      FwReadLeaves h userExt m os dw wsize (2 * wsize - look - (strstart - wsize)) m3 os)

theorem fwEntryObl6_of_7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {strmE : Val} {wsize : Nat} {vals : FieldVals} {strstart look ins matchStart : Nat}
    {bks : Int} {wblk : Block}
    (hpre : FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0])
    (hwinE : DeflateWindowInv' prog.tags gEnv m strmE dw)
    (hs : StructAt prog.tags m dw.stBid 0 internalStateSchema true vals)
    (hv_ws : vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize))) (hws : wsize ≤ 32768)
    (hwb : m.blocks dw.winBid = some wblk)
    (hrd : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_start" = some matchStart ∧
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks)
    (hl : FwEntryObl7 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FwEntryObl6 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk := by
  obtain ⟨hlib, sPtr, strmPtr, sb, soff, dw', nextIn, availIn, look0, hargs, hsp, hstrm, htc, hwin, hti, hsb, _, _,
    r_ni, r_ai, hin_or⟩ := hpre
  subst hsp hstrm
  have hst_eq : dw'.stBid = dw.stBid := by
    injection hargs with e1; injection e1 with e2; exact e2.symm
  obtain ⟨_, hdw⟩ := fw_windowInv_unique hwin hwinE hst_eq
  subst dw'
  have r_ws := hs.readNatField?_u32 (fld := "w_size") rfl (by deflate_schema_field_tac) hv_ws
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have hsbS := fw_typedCell_isSome htc
  have r_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwin.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  have r_wz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "window_size" = some (2 * wsize) := by
    rcases hwin.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
    rcases hwg with ⟨_, wsize', _, winSize, _, r_ws', _, r_wsz, _, _, _, _, hwinsz, _⟩
    have e : wsize = wsize' := Option.some.inj (r_ws.symm.trans r_ws')
    subst e; rw [← hwinsz]; exact r_wsz
  have hw512 : 512 ≤ wsize := by
    rcases hwin.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
    rcases hwg with ⟨wbits, wsize', _, _, _, r_ws', _, _, h9, _, hws_eq, _⟩
    have e : wsize = wsize' := Option.some.inj (r_ws.symm.trans r_ws')
    subst e; rw [hws_eq]; exact Nat.pow_le_pow_right (n := 2) (by decide) h9
  refine ⟨fun hlt => fw_restLeaves5_of h hwin htc hsb r_ai (by omega)
      (fun hz => fw_post0_refl hlib hwin hsb hsbS r_strm r_ni r_ai hz hrd.2.1 hrd.1 r_wz (by omega))
      (fw_start_refl hlib hwin hsb hsbS r_strm r_ni r_ai hin_or hrd.2.1 hrd.1 r_wz (by omega)) r_ws
      (fun s0 l0 f1 f2 => by
        have e1 : s0 = strstart := Option.some.inj (f1.symm.trans hrd.1)
        have e2 : l0 = look := Option.some.inj (f2.symm.trans hrd.2.1)
        subst e1 e2
        have := fw_win_fit hwin hrd.1 hrd.2.1 r_ws
        omega) (hl.1 hlt),
    fun hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 m3 hpo => ?_⟩
  obtain ⟨hwin3, hframe, hlib3, r3_ss, r3_lk, r3_ws, hF3, r3_bs, heff⟩ := fw_slide_win h hwin hsb hsbS r_ws hrd.1
    hrd.2.1 hrd.2.2.1 hrd.2.2.2.1 hrd.2.2.2.2 hsl hwb e1 e2 e3 e4 e5 e7 e8 e9 e10 e11 hpo
  have hsbeq : m3.blocks sb = m.blocks sb := hframe sb hsb hsbS
  exact fw_restLeaves5_of h hwin3 (fw_typedCell_congr hsbeq htc) hsb ((readNatField?_congr_block _ hsbeq).trans r_ai)
    (by omega)
    (fun hz => fw_post0_slide hwin hsb hsbS r_strm r_ni r_ai hz hrd.2.1 hrd.1 hrd.2.2.2.2 r_ws hsl hwin3 hframe
      hlib3 r3_ss r3_lk hF3 r3_bs heff)
    (fw_start_slide hwin hsb hsbS r_strm r_ni r_ai hin_or hrd.2.1 hrd.1 hrd.2.2.2.2 r_ws hsl hwin3 hframe
      hlib3 r3_ss r3_lk hF3 r3_bs heff) r3_ws
    (fun s0 l0 f1 f2 => by
      have e1 : s0 = strstart - wsize := Option.some.inj (f1.symm.trans r3_ss)
      have e2 : l0 = look := Option.some.inj (f2.symm.trans r3_lk)
      subst e1 e2
      have := fw_win_fit hwin3 r3_ss r3_lk r3_ws
      omega)
    (hl.2 hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 m3 hpo)

noncomputable def fillWindowSpec7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      FwEntryObl7 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpec6 h userExt
    (fun m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      fwEntryObl6_of_7 h a1 a2 a3 a7 a8 a12 a13
        (hobl m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13))

/-- Strong spec (`FillWindowPostStrong`, with M4 and M5); `hobl` is the open `read_buf` branch. -/
noncomputable def fillWindowSpecStrong7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      FwEntryObl7 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpec7 h userExt hobl

/-- The frozen-typed spec, by weakening `fillWindowSpecStrong7`. -/
noncomputable def fillWindowSpecFrozen7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      FwEntryObl7 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FrozenFillWindowPost prog gEnv m0 os0) :=
  fwSpecOfStrong (fillWindowSpecStrong7 h userExt hobl)

end Zlib.Proof
