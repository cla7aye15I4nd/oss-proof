import Zlib.Proof.DeflateApiSetDict5
import Zlib.Proof.InffastPrologue
import Zlib.Proof.DeflateApiCopy18

/-!
# `deflateSetDictionary`: the oversize-dictionary branch (`Zlib.Proof.DeflateApiSetDict6`)

`if (dictLength >= s->w_size) { if (wrap == 0) { CLEAR_HASH(s); s->strstart = 0; s->block_start = 0L;
s->insert = 0; } dictionary += dictLength - s->w_size; dictLength = s->w_size; }`.
The inner `wrap == 0` block is `SDClearSeg` (post `SDClearPost`); the branch structure, the pointer advance
(inside the caller's dictionary buffer) and the new `dictLength` are proved here.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def sdOverAnn : AnnStmt := (sdRestAnn.drop 4).headD (.block [])

def sdClearAnn : AnnStmt := match sdOverAnn with
  | .ifStmt _ (.block (.ifStmt _ t _ :: _)) _ => t
  | _ => .nop

/-- Effect of the inner block `CLEAR_HASH(s); s->strstart = 0; s->block_start = 0L; s->insert = 0;`:
`head` zeroed, `slid`/`strstart`/`block_start`/`insert` zero, every other byte and block unchanged. -/
def SDClearPost (tags : TypeEnv) (m2 m3 : Mem) (dw : DeflateWitness) (hsize : Nat) : Prop :=
  m2.nextBlock ≤ m3.nextBlock ∧
  (∀ b, b ≠ dw.stBid → b ≠ dw.headBid → m3.blocks b = m2.blocks b) ∧
  MemMutRange m2 m3 dw.headBid 0 (2 * hsize) ∧
  (∀ i < hsize, Sem.readVal tags m3 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) ∧
  (∀ blk2, m2.blocks dw.stBid = some blk2 → ∃ blk3, m3.blocks dw.stBid = some blk3 ∧ BlockMetaEq blk2 blk3 ∧
    ∀ i, ¬ (5960 ≤ i ∧ i < 5964) → ¬ (172 ≤ i ∧ i < 176) → ¬ (152 ≤ i ∧ i < 160) → ¬ (5932 ≤ i ∧ i < 5936) →
      blk3.bytes i = blk2.bytes i) ∧
  readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "slid" = some 0 ∧
  readNatField? tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some 0 ∧
  readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some 0 ∧
  readNatField? tags m3 (.ptr dw.stBid 0) "internal_state" "insert" = some 0

/-- State after the oversize branch. -/
def SDOverPost (tags : TypeEnv) (m2 m3 : Mem) (dw : DeflateWitness) (dictOff dictOff' : Int64)
    (dlen dlen' : BitVec IntKind.u32.bits) (w : Int) (wsize hsize : Nat) : Prop :=
  (dlen.toNat < wsize ∧ m3 = m2 ∧ dictOff' = dictOff ∧ dlen' = dlen) ∨
  (wsize ≤ dlen.toNat ∧ dlen' = BitVec.ofNat 32 wsize ∧
    dictOff' = Int64.ofInt (dictOff.toInt + ((dlen.toNat - wsize : Nat) : Int)) ∧
    ((w ≠ 0 ∧ m3 = m2) ∨ (w = 0 ∧ SDClearPost tags m2 m3 dw hsize)))

def SDClearSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (k : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 : Mem) (hsize : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) →
    Readable mc (.ptr dictB dictOff) dlen.toNat →
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w →
    SDGuardOK prog.tags mc dw.stBid w →
    ROExt mc mR → MemMutRange mR m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) →
    MemMutRange m1 m2 dw.stBid ((0 : Int64).toInt.toNat + (dcFd "wrap").off)
      ((0 : Int64).toInt.toNat + (dcFd "wrap").off + (dcFd "wrap").sz) →
    StructAt prog.tags m2 dw.stBid 0 internalStateSchema true (FieldVals.empty.set "wrap" (.int .i32 0)) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    (∀ m3, SDClearPost prog.tags m2 m3 dw hsize →
      k.normal (sdStateW dw.stBid (.ptr dictB dictOff) dlen (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w) m3 os)) →
    vcStmtGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) k
      (sdStateW dw.stBid (.ptr dictB dictOff) dlen (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w) m2 os) sdClearAnn

def SDRest3Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) →
    Readable mc (.ptr dictB dictOff) dlen.toNat →
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w →
    SDGuardOK prog.tags mc dw.stBid w →
    ROExt mc mR → MemMutRange mR m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) →
    MemMutRange m1 m2 dw.stBid ((0 : Int64).toInt.toNat + (dcFd "wrap").off)
      ((0 : Int64).toInt.toNat + (dcFd "wrap").off + (dcFd "wrap").sz) →
    StructAt prog.tags m2 dw.stBid 0 internalStateSchema true (FieldVals.empty.set "wrap" (.int .i32 0)) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    SDOverPost prog.tags m2 m3 dw dictOff dictOff' dlen dlen' w wsize hsize →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      SetDictMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := sdRegsW dw.stBid (.ptr dictB dictOff') dlen' (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w),
        stack := [], mem := m3, os := os } (sdRestAnn.drop 5)

set_option maxHeartbeats 40000000 in
theorem sdRest2Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hclr : SDClearSeg h userExt)
    (hr3 : SDRest3Seg h userExt) : SDRest2Seg h userExt := by
  intro K mc os sb soff dw dictB dictOff dlen w mR m1 m2 hlib htc hdw hsb_not hni hai hti hrd hdisj hw hg
    hro hmut1 hmut2 hsS2 hret
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsize, wmask, winSize, _, hws, _, _, _, hwb15, hwpow, _,
    _, _, _, _, _, _, _, ⟨insH, hbits, hsize, hmask, hshift, hblk, _, _, hhs, _⟩, _⟩, _⟩ := hdw.1
  have hst_c : ∀ blk, mc.blocks dw.stBid = some blk → m1.blocks dw.stBid = some blk := fun blk hb => by
    have hsb_st : sb ≠ dw.stBid := fun e => hsb_not (by rw [e]; simp [DeflateWitness.ownedList])
    rw [hmut1.2.1 _ (Ne.symm hsb_st), hro.2.1 _ (mem_lt_nextBlock hb)]; exact hb
  -- reads of unchanged state fields at `m2`
  have rdS : ∀ (f : String) (fd : FieldDesc), internalStateSchema.field? f = some fd →
      (∀ e n, fd.ty.unqual ≠ .array e n) → (fd.off + fd.sz ≤ 48 ∨ 52 ≤ fd.off) →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" f =
        readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" f := by
    intro f fd hf hna hdis
    obtain ⟨stblk, hstb, _⟩ := hdw.1.2.1
    have hsA := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hdw.1
    obtain ⟨blk', hb', _, hin', hal'⟩ := hsA.cell
    rw [hstb] at hb'; cases hb'
    have hba1 : stblk.baseAddr.toNat % 8 = 0 := by
      have := hal'; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at this; omega
    have hsz1 : 5968 ≤ stblk.size := by
      have := (inBounds_iff.mp hin').2; simpa [show internalStateSchema.size = 5968 from rfl] using this
    obtain ⟨blk2, hb2, hm2, hby2⟩ := hmut2.2.2 stblk (hst_c stblk hstb)
    exact dapi_readField_cross_part hok_d hstb hb2 hba1 (by rw [hm2.2.2.2.2]; exact hba1) hsz1
      (by rw [hm2.1]; exact hsz1) hf hna (fun i h1 h2 => hby2 i (by
        show i < 0 + 48 ∨ 0 + 48 + 4 ≤ i; omega))
  have hws_rf := (rdS "w_size" (dcFd "w_size") rfl (fun e n hh => by cases hh) (Or.inr (by decide))).trans
    (readField?_u32_of_readNatField? (fd := dcFd "w_size") hok_d rfl rfl rfl hws)
  rw [show sdRestAnn.drop 4 = (sdRestAnn.drop 4).headD (.block []) :: (sdRestAnn.drop 5).headD (.block []) ::
    (sdRestAnn.drop 6) from rfl]
  generalize hR : sdRestAnn.drop 6 = R
  refine vcStmtListGen_if_join (fun s' => s'.stack = [] ∧ s'.os = os ∧ ∃ dictOff' dlen',
      s'.regs = sdRegsW dw.stBid (.ptr dictB dictOff') dlen' (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w) ∧
      SDOverPost prog.tags m2 s'.mem dw dictOff dictOff' dlen dlen' w wsize hsize) ?_ ?_
  · dsimp only [sdRegsW]
    dapi_steps
    refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
      (by decide) hws_rf ?_
    have hwty : (dcFd "w_size").ty.decay = CTy.int .u32 := rfl
    simp only [hwty]
    dapi_steps
    trace_state
    exact absurd hws (by simp)
  · rintro ⟨r', stk', m3, os3⟩ ⟨hstk, hos, dictOff', dlen', hr', hpost⟩
    dsimp only at hstk hos hr' hpost
    subst hstk hos hr' hR
    exact hr3 K mc _ sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize hlib htc hdw hsb_not hni
      hai hti hrd hdisj hw hg hro hmut1 hmut2 hsS2 hws hhs hpost hret

end Zlib.Proof.DeflateApi
