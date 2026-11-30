import Zlib.Proof.Deflate.Stored.SlideF

/-!
# `deflate_stored` C1 slide end: `DsTailSlideBEndOk` (`Zlib.Proof.DeflateStoredSlideG`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `ds_inv_setSl` with the old-state reads taken from the invariant. -/
theorem ds_sl_inv {tags : TypeEnv} {gEnv : Env} {m mX : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {ss2 ins2 hw2 : Nat} {bs2 : Int} {wblkX : Block}
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hoth : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → mX.blocks x = m.blocks x)
    (hstX : HeapRwBlock mX dw.stBid 5968 8)
    (hwhX : ∀ blk, m.blocks dw.winBid = some blk → ∃ blkX, mX.blocks dw.winBid = some blkX ∧ BlockMetaEq blk blkX)
    (hwbX : mX.blocks dw.winBid = some wblkX)
    (hrf : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? tags mX (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy tags ty ≤ 5888 →
      Sem.readVal tags mX dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m dw.stBid (Int64.ofNat off) ty)
    (hss2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some ss2)
    (hins2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "insert" = some ins2)
    (hhw2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "high_water" = some hw2)
    {mt2 : Nat} (hmt2 : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "matches" = some mt2)
    (hmt12 : mt2 ≠ 0)
    (hsov : mt2 = 1 → ∀ hs ws, readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      SlidOnceValid tags mX dw.headBid dw.prevBid hs ws ss2 ins2)
    (hhz : mt2 = 1 → ∀ hs ws lk, readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some lk →
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags mX dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat ≤ ws ∨ hv.toNat - ws + 3 ≤ ss2 + lk))
    (hbs2 : readIntField? tags mX (.ptr dw.stBid 0) "internal_state" "block_start" = some bs2)
    (hinsle : ins2 ≤ ss2) (hbs20 : 0 ≤ bs2) (hsshw : ss2 ≤ hw2)
    (hbsA : 0 ≤ (ss2 : Int) - bs2) (hbsB : (ss2 : Int) - bs2 ≤ 2 ^ 30)
    (hws2 : ∀ wsz, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsz →
      ss2 ≤ 2 * wsz ∧ hw2 ≤ 2 * wsz)
    (hbytes : ∀ j < hw2, ∃ u : UInt8, wblkX.bytes j = .byte u)
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0)
    (hlf : ∃ lf, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv mX (.ptr sb soff) dw := by
  obtain ⟨_, _, ss, _, bs, _, _, hss, hbs, _, _, _, _, _⟩ := ds_inv_win hinv
  obtain ⟨ins, ss', hins, hss', _⟩ := ds_inv_ins hinv
  have e := Option.some.inj (hss'.symm.trans hss)
  subst e
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsize, _, winSize, _, hwsizeR, _, hwsR, _, _, _, _, ewin, _,
    hwh0, _⟩
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsbS : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hsbW : sb ≠ dw.winBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hwhR : HeapRwBlock mX dw.winBid winSize 1 := by
    obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hwh0
    obtain ⟨blkX, hbX, hmeta⟩ := hwhX blk hb
    exact ⟨blkX, hbX, hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp, by rw [hmeta.1]; exact hsz,
      by rw [hmeta.2.1]; exact hal⟩
  obtain ⟨w1, w2⟩ := hws2 wsize hwsizeR
  exact ds_inv_setSl hinv (fun _ _ => readField?_congr_block _ (hoth sb hsbS hsbW)) hwhR hwbX
    (hoth _ (fun e => hnd.1.2.1 e.symm) (fun e => hnd.2.1.1 e.symm))
    (hoth _ (fun e => hnd.1.2.2.1 e.symm) (fun e => hnd.2.1.2.1 e.symm))
    (hoth _ (fun e => hnd.1.2.2.2 e.symm) (fun e => hnd.2.1.2.2 e.symm))
    hstX hrf hrv hss hins hbs hwsR hss2 hins2 hhw2 hmt2 hmt12 hsov hhz hbs2 hinsle (by omega) hbs20 (by omega) hsshw hbsA hbsB
    (fun wb hb => by rw [hwbX] at hb; cases hb; exact hbytes) hlvl rfl hlf

theorem ds_tuple1_slide {tags : TypeEnv} {m mX : Mem} {dw : DeflateWitness} {f : Int} {a ss0 wsz : Nat} {bs0 : Int}
    (hN : ∀ fld, fld ∈ (["lookahead", "match_available"] : List String) →
      readNatField? tags mX (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hI : readIntField? tags mX (.ptr dw.stBid 0) "internal_state" "level" =
        readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level")
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss0)
    (hssX : readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss0 - wsz))
    (hbs : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs0)
    (hbsX : readIntField? tags mX (.ptr dw.stBid 0) "internal_state" "block_start" = some (bs0 - wsz))
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0)
    (hw : (wsz : Int) ≤ bs0) (hbss : bs0 ≤ ss0) :
    (deflateEmitTuple tags mX dw a f).1 = (deflateEmitTuple tags m dw a f).1 := by
  simp only [deflateEmitTuple]
  rw [hN "lookahead" (by simp), hN "match_available" (by simp), hI, hss, hssX, hbs, hbsX, hlvl]
  have h1 : (0 : Int) ≤ bs0 := by omega
  have h2 : (0 : Int) ≤ bs0 - wsz := by omega
  simp only [Option.getD_some, beq_self_eq_true, Bool.true_and, h1, h2, decide_true, ↓reduceIte]
  omega

end Zlib.Proof
