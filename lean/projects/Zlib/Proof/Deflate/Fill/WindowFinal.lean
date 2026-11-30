import Zlib.Proof.Deflate.Fill.WindowInsWhile

/-!
# `fill_window` final assembly with the insertion loop discharged (`Zlib.Proof.DeflateFillWindowFinal`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- `FwInsLeaves` with the insertion-loop verification condition replaced by its semantic entry/exit facts. -/
def FwInsLeaves2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness)
    (wsize more : Nat) (r : BitVec 32) (mL : Mem) (osL : OSState) (valsL : FieldVals) (strstart lookL : Nat) : Prop :=
  ∃ (ins hsh hm : Nat) (wblk : Block),
    valsL "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
    valsL "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧ hsh ≤ 16 ∧ hm < 2 ^ 32 ∧
    valsL "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) ∧
    ins ≤ strstart ∧ strstart + lookL ≤ 65536 ∧
    mL.blocks dw.winBid = some wblk ∧ strstart + lookL ≤ wblk.size ∧
    (∀ j < strstart + lookL, ∃ u : UInt8, wblk.bytes j = .byte u) ∧ dw.stBid ≠ dw.winBid ∧
    (lookL + ins < 3 →
      ∃ (sb : BlockId) (soff : Int64) (valsS : FieldVals) (availIn : Nat),
        StructAt prog.tags mL sb soff zStreamSchema true valsS ∧
        valsL "strm" = some (.ptr sb soff) ∧
        valsS "avail_in" = some (.int .u32 (BitVec.ofNat 32 availIn)) ∧
        lookL < 2 ^ 32 ∧ availIn < 2 ^ 32 ∧ (262 ≤ lookL ∨ availIn = 0) ∧
        FwTailLeaves h m os dw (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more)) (.int .u32 r)
          mL osL) ∧
    (3 ≤ lookL + ins → ∀ mA (b0 : BitVec 8) (H : BitVec 32), H.toNat ≤ hm →
      SymHeap1B prog.tags mL osL mA osL dw.stBid 0 internalStateSchema
        ((valsL.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H))
        ["ins_h", "ins_h"] →
      ∃ (wk : Nat) (wblkA pblk hblk : Block),
        FwInsStatic prog.tags mA dw strstart lookL ins hsh hm wk
          ((valsL.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H)) wblkA pblk hblk ∧
        (∀ i < hm + 1, ∃ hv : BitVec 16,
          Sem.readVal prog.tags mA dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv)) ∧
        (∀ (dw' : DeflateWitness) (vws' vmore' vn' : Val) (S' L' I0' ins' hsh' hm' wk' : Nat)
            (vals0' vals1 : FieldVals) (wblk' pblk' hblk' : Block) (m1 : Mem),
          fwStrRegs (strstart - ins) (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more))
              (.int .u32 r) dw.stBid = fwStrRegs (S' - I0') vws' vmore' vn' dw'.stBid →
          FwInsStatic prog.tags mA dw' S' L' I0' hsh' hm' wk' vals0' wblk' pblk' hblk' →
          FwInsData prog.tags mA m1 osL dw' S' I0' ins' hm' wk' vals0' vals1 →
          ins' ≤ I0' → (ins' = 0 ∨ L' + ins' < 3) → 2 ≤ L' + ins' →
          (fwBlkK (fwBlkK (fwAfterK prog gEnv m0 os0 m os dw (fwSpecs h userExt).toContracts
            (fwInsInv prog) fwInsMeas))).normal
            (SymState.mk (fwStrRegs (S' - ins') vws' vmore' vn' dw'.stBid) [] m1 osL)))

theorem fwInsLeaves_of_2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {r : BitVec 32} {mL : Mem} {osL : OSState} {valsL : FieldVals}
    {strstart lookL : Nat}
    (hl : FwInsLeaves2 h userExt m os dw wsize more r mL osL valsL strstart lookL) :
    FwInsLeaves h userExt m os dw (fwInsInv prog) fwInsMeas wsize more r mL osL valsL strstart lookL := by
  obtain ⟨ins, hsh, hm, wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hskip, hloop⟩ := hl
  refine ⟨ins, hsh, hm, wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hskip, fun h3 mA b0 H hH shbA => ?_⟩
  obtain ⟨wk, wblkA, pblk, hblk, hst, hrd, hexit⟩ := hloop h3 mA b0 H hH shbA
  have hd0 : FwInsData prog.tags mA mA osL dw strstart ins ins hm wk
      ((valsL.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H))
      ((valsL.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H)) :=
    ⟨shbA.sh.sAt, fun _ _ _ => rfl,
      by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_ne _ _ (by decide)]; exact a5,
      ⟨H, FieldVals.set_self _ _ _, hH⟩,
      ⟨[], ⟨fun _ hf => absurd hf (List.not_mem_nil), StBytesOutside.refl _ _ _ _⟩⟩,
      LocalEffect.mono (fun _ _ hi => hi) (fun _ hi => hi) (fun _ hf => hf.elim) (fun _ hf => hf)
        (LocalEffect.refl mA osL),
      fun _ _ hfs => hfs, hrd, fun _ h => h, fun _ _ _ _ h => h⟩
  exact fw_ins_while_vc hst hd0 h3 hexit

/-- `FwRestLeaves` with `FwInsLeaves2`. -/
def FwRestLeaves2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    (availIn ≠ 0 →
      ReadBufPre' prog gEnv m0 os0 mX osX
        [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
          .int .u32 (BitVec.ofNat 32 more)] ∧
      ∀ m' os' (r : BitVec 32),
        FrozenReadBufPost' prog gEnv m0 os0 mX osX
          [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
            .int .u32 (BitVec.ofNat 32 more)] (.int .u32 r) m' os' →
        m'.blocks dw.stBid = mX.blocks dw.stBid ∧
        ∀ mL, SymHeap1B prog.tags m' os' mL os' dw.stBid 0 internalStateSchema
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) ["lookahead"] →
          FwInsLeaves2 h userExt m os dw wsize more r mL os'
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat))

theorem fwRestLeaves_of_2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {mX : Mem} {osX : OSState}
    (hl : FwRestLeaves2 h userExt m os dw wsize more mX osX) :
    FwRestLeaves h userExt m os dw (fwInsInv prog) fwInsMeas wsize more mX osX := by
  obtain ⟨sb, soff, vals, valsS, strstart, look, availIn, wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    hbrk, hrd⟩ := hl
  refine ⟨sb, soff, vals, valsS, strstart, look, availIn, wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    hbrk, fun hne => ⟨(hrd hne).1, fun m' os' r hpo => ⟨((hrd hne).2 m' os' r hpo).1,
      fun mL shbL => fwInsLeaves_of_2 (((hrd hne).2 m' os' r hpo).2 mL shbL)⟩⟩⟩

/-- `FwEntryObl` with `FwRestLeaves2`. -/
def FwEntryObl2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (wsize : Nat)
    (vals : FieldVals) (strstart look ins : Nat) (msv : BitVec 32) (bks : Int) (wblk : Block) : Prop :=
  (strstart < wsize + (wsize - 262) →
    FwRestLeaves2 h userExt m os dw wsize (2 * wsize - look - strstart) m os) ∧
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
    SlideHashPre' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] ∧
    ∀ m3, FrozenSlideHashPost' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m3 os →
      FwRestLeaves2 h userExt m os dw wsize (2 * wsize - look - (strstart - wsize)) m3 os)

theorem fwEntryObl_of_2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize : Nat} {vals : FieldVals} {strstart look ins : Nat} {msv : BitVec 32} {bks : Int}
    {wblk : Block}
    (hl : FwEntryObl2 h userExt m os dw wsize vals strstart look ins msv bks wblk) :
    FwEntryObl h userExt (fwInsInv prog) fwInsMeas m os dw wsize vals strstart look ins msv bks wblk :=
  ⟨fun hno => fwRestLeaves_of_2 (hl.1 hno),
   fun hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 =>
    ⟨(hl.2 hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11).1, fun m3 hpo =>
      fwRestLeaves_of_2 ((hl.2 hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11).2 m3 hpo)⟩⟩

/-- `read_buf` leaves every block other than the stream block and the destination buffer block unchanged
(the `LocalEffect` footprint narrowing used for the `fill_window` state block). -/
theorem fw_readBuf_keeps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {sb bb x : BlockId} {soff boff : Int64} {size : BitVec 32} {rv : Val}
    (hpo : FrozenReadBufPost' prog gEnv m0 os0 m os [.ptr sb soff, .ptr bb boff, .int .u32 size] rv m' os')
    (hx : (m.blocks x).isSome = true) (hxs : x ≠ sb) (hxb : x ≠ bb) :
    m'.blocks x = m.blocks x := by
  obtain ⟨_, sb2, soff2, buf2, sz2, ai2, mr, mb, hargs, _, heff, hsub⟩ := hpo
  injection hargs with e1 t1; injection e1 with esb _
  injection t1 with e2 _
  subst esb e2
  refine heff.2.2.1 x hx (fun ht => ?_) (fun hm => ?_) id
  · rcases hsub x (Or.inl ht) with h1 | ⟨_, h2⟩
    · exact hxs h1
    · exact hxb (Option.some.inj h2).symm
  · rcases hsub x (Or.inr hm) with h1 | ⟨_, h2⟩
    · exact hxs h1
    · exact hxb (Option.some.inj h2).symm

/-- `fillWindowSpec` with the insertion loop discharged; the remaining semantic obligations are `hobl`. -/
noncomputable def fillWindowSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      FwEntryObl2 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpec h userExt (fwInsInv prog) fwInsMeas
    (fun m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      fwEntryObl_of_2 (hobl m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13))

def FwInsLeaves3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (m : Mem) (os : OSState)
    (dw : DeflateWitness)
    (wsize more : Nat) (r : BitVec 32) (mL : Mem) (osL : OSState) (valsL : FieldVals) (strstart lookL : Nat) : Prop :=
  ∃ (ins hsh hm : Nat) (wblk : Block),
    valsL "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
    valsL "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧ hsh ≤ 16 ∧ hm < 2 ^ 32 ∧
    valsL "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) ∧
    ins ≤ strstart ∧ strstart + lookL ≤ 65536 ∧
    mL.blocks dw.winBid = some wblk ∧ strstart + lookL ≤ wblk.size ∧
    (∀ j < strstart + lookL, ∃ u : UInt8, wblk.bytes j = .byte u) ∧ dw.stBid ≠ dw.winBid ∧
    (lookL + ins < 3 →
      ∃ (sb : BlockId) (soff : Int64) (valsS : FieldVals) (availIn : Nat),
        StructAt prog.tags mL sb soff zStreamSchema true valsS ∧
        valsL "strm" = some (.ptr sb soff) ∧
        valsS "avail_in" = some (.int .u32 (BitVec.ofNat 32 availIn)) ∧
        lookL < 2 ^ 32 ∧ availIn < 2 ^ 32 ∧ (262 ≤ lookL ∨ availIn = 0) ∧
        FwTailLeaves h m os dw (.int .u32 (BitVec.ofNat 32 wsize)) (.int .u32 (BitVec.ofNat 32 more)) (.int .u32 r)
          mL osL) ∧
    (3 ≤ lookL + ins →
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
              (SymState.mk (fwStrRegs (S' - ins') vws' vmore' vn' dw'.stBid) [] m1 osL)))

theorem fwInsLeaves2_of_3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {r : BitVec 32} {mL : Mem} {osL : OSState} {valsL : FieldVals}
    {strstart lookL : Nat}
    (hl : FwInsLeaves3 h userExt m os dw wsize more r mL osL valsL strstart lookL) :
    FwInsLeaves2 h userExt m os dw wsize more r mL osL valsL strstart lookL := by
  obtain ⟨ins, hsh, hm, wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hskip, hloop⟩ := hl
  refine ⟨ins, hsh, hm, wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hskip, fun h3 mA b0 H hH shbA => ?_⟩
  obtain ⟨wk, pblk, hblk, v_lk, v_ss, v_win, v_pv, v_hd, v_wm, hhm, hwk, hSL, hS2w, hpb, hpp, hpsz, hpev,
    hhb, hhp, hhsz, hhev, hne_sp, hne_sh, hne_wp, hne_wh, hne_ph, hrd, hexit⟩ := hloop h3
  have hkeep : ∀ x, x ≠ dw.stBid → (mL.blocks x).isSome = true → mA.blocks x = mL.blocks x :=
    fun x hx hs => shbA.sh.eff_block.2.2.1 x hs (touchesBlock_nil _) hx id
  have hne_ws : dw.winBid ≠ dw.stBid := Ne.symm a11
  refine ⟨wk, wblk, pblk, hblk, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a3, hhm, hwk, a6, hSL, hS2w,
    (hkeep _ hne_ws (by simp [a8])).trans a8, a9, a10,
    (hkeep _ (Ne.symm hne_sp) (by simp [hpb])).trans hpb, hpp, hpsz, hpev,
    (hkeep _ (Ne.symm hne_sh) (by simp [hhb])).trans hhb, hhp, hhsz, hhev,
    a11, hne_sp, hne_sh, hne_wp, hne_wh, hne_ph⟩, fun i hi => ?_, (hexit mA b0 H hH shbA)⟩
  all_goals first
    | (rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_ne _ _ (by decide)]; assumption)
    | skip
  obtain ⟨hv, hrv⟩ := hrd i hi
  exact ⟨hv, (readVal_eq_of_blocks_eq prog.tags (hkeep _ (Ne.symm hne_sh) (by simp [hhb])) _ _).trans hrv⟩

def FwRestLeaves3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      ReadBufPre' prog gEnv m0 os0 mX osX
        [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
          .int .u32 (BitVec.ofNat 32 more)] ∧
      ∀ m' os' (r : BitVec 32),
        FrozenReadBufPost' prog gEnv m0 os0 mX osX
          [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
            .int .u32 (BitVec.ofNat 32 more)] (.int .u32 r) m' os' →
        ∀ mL, SymHeap1B prog.tags m' os' mL os' dw.stBid 0 internalStateSchema
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) ["lookahead"] →
          FwInsLeaves3 h userExt m os dw wsize more r mL os'
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) strstart (look + r.toNat))

theorem fwRestLeaves2_of_3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {mX : Mem} {osX : OSState}
    (hl : FwRestLeaves3 h userExt m os dw wsize more mX osX) :
    FwRestLeaves2 h userExt m os dw wsize more mX osX := by
  obtain ⟨sb, soff, vals, valsS, strstart, look, availIn, wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    hbrk, hsome, hne_sb, hne_sw, hrd⟩ := hl
  refine ⟨sb, soff, vals, valsS, strstart, look, availIn, wblk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    hbrk, fun hne => ⟨(hrd hne).1, fun m' os' r hpo => ⟨fw_readBuf_keeps hpo hsome hne_sb hne_sw,
      fun mL shbL => fwInsLeaves2_of_3 ((hrd hne).2 m' os' r hpo mL shbL)⟩⟩⟩

def FwEntryObl3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (wsize : Nat)
    (vals : FieldVals) (strstart look ins : Nat) (msv : BitVec 32) (bks : Int) (wblk : Block) : Prop :=
  (strstart < wsize + (wsize - 262) →
    FwRestLeaves3 h userExt m os dw wsize (2 * wsize - look - strstart) m os) ∧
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
    SlideHashPre' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] ∧
    ∀ m3, FrozenSlideHashPost' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m3 os →
      FwRestLeaves3 h userExt m os dw wsize (2 * wsize - look - (strstart - wsize)) m3 os)

theorem fwEntryObl2_of_3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize : Nat} {vals : FieldVals} {strstart look ins : Nat} {msv : BitVec 32} {bks : Int}
    {wblk : Block}
    (hl : FwEntryObl3 h userExt m os dw wsize vals strstart look ins msv bks wblk) :
    FwEntryObl2 h userExt m os dw wsize vals strstart look ins msv bks wblk :=
  ⟨fun hno => fwRestLeaves2_of_3 (hl.1 hno),
   fun hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 =>
    ⟨(hl.2 hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11).1, fun m3 hpo =>
      fwRestLeaves2_of_3 ((hl.2 hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11).2 m3 hpo)⟩⟩

/-- `fillWindowSpec` with the insertion loop and the `read_buf` state-block framing discharged. -/
noncomputable def fillWindowSpec3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      FwEntryObl3 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpec2 h userExt
    (fun m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      fwEntryObl2_of_3 (hobl m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13))

end Zlib.Proof
