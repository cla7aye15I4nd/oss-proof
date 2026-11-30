import Zlib.Proof.Deflate.Fill.WindowSlideMain

/-!
# `fill_window`: `ReadBufPre'` after the slide (`Zlib.Proof.DeflateFillWindowSlideRead`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem fw_readable_isSome {m : Mem} {p : Val} {len : Nat} {b : BlockId}
    (hr : Readable m p len) (hb : PtrBlock p = some b) : (m.blocks b).isSome := by
  obtain ⟨b', off, blk, hp, hb', _⟩ := hr
  subst hp
  simp only [PtrBlock, Option.some.injEq] at hb
  subst hb
  rw [hb']; rfl

theorem fw_typedCell_isSome {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (h : TypedCell tags m (.ptr b off) ty) : (m.blocks b).isSome := by
  rcases h with ⟨_, _, blk, hinj, hb, _⟩; cases hinj
  rw [hb]; rfl

def FwEntryObl6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      FwRestLeaves5 h userExt m os dw wsize (2 * wsize - look - (strstart - wsize)) m3 os)

theorem fwEntryObl5_of_6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    (hl : FwEntryObl6 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FwEntryObl5 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk := by
  refine ⟨hl.1, fun hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 m3 hpo => ?_⟩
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
  obtain ⟨hwin3, hframe, hlib3, r3_ss, r3_lk, r3_ws, -⟩ := fw_slide_win h hwin hsb hsbS r_ws hrd.1 hrd.2.1
    hrd.2.2.1 hrd.2.2.2.1 hrd.2.2.2.2 hsl hwb e1 e2 e3 e4 e5 e7 e8 e9 e10 e11 hpo
  have hsbeq : m3.blocks sb = m.blocks sb := hframe sb hsb hsbS
  refine fwRestLeaves3_of_5_gen hlib3 (fw_typedCell_congr hsbeq htc) hwin3
    (by obtain ⟨ti, hti⟩ := hti; exact ⟨ti, (readNatField?_congr_block _ hsbeq).trans hti⟩) hsb
    ((readField?_congr_block _ hsbeq).trans r_ni) ((readNatField?_congr_block _ hsbeq).trans r_ai) ?_ ?_
    (hl.2 hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 m3 hpo)
  · rcases hin_or with h0 | ⟨hr, hd⟩
    · exact Or.inl h0
    · exact Or.inr ⟨fw_readable_congr (fun b hb => hframe b (fun hm => hd b hb (Or.inr hm))
        (fw_readable_isSome hr hb)) hr, hd⟩
  · intro s'' l w' f1 f2 f3
    have es : s'' = strstart - wsize := Option.some.inj (f1.symm.trans r3_ss)
    have el : l = look := Option.some.inj (f2.symm.trans r3_lk)
    have ew : w' = wsize := Option.some.inj (f3.symm.trans r3_ws)
    exact fw_more_fit es (Nat.le_of_eq el) ew (fw_win_fit hwin3 f1 f2 f3)

noncomputable def fillWindowSpec6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      FwEntryObl6 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpec5 h userExt
    (fun m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      fwEntryObl5_of_6 h a1 a2 a3 a7 a8 a12 a13
        (hobl m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13))

end Zlib.Proof
