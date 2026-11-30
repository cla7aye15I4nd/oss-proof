import Zlib.Proof.Deflate.Api.Set.Dict5
import Zlib.Proof.Inffast.Prologue
import Zlib.Proof.Deflate.Api.Copy.Copy18

/-!
# `deflateSetDictionary`: the oversize-dictionary branch (`Zlib.Proof.DeflateApiSetDict6`)

`if (dictLength >= s->w_size) { if (wrap == 0) { CLEAR_HASH(s); s->strstart = 0; s->block_start = 0L;
s->insert = 0; } dictionary += dictLength - s->w_size; dictLength = s->w_size; }`.
The inner `wrap == 0` block is `SDClearSeg` (post `SDClearPost`); the branch structure, the pointer advance
(inside the caller's dictionary buffer) and the new `dictLength` are proved here.
Hand-off note on the `deflateSetDictionary` contract (do not change it here). Current clause
(`Zlib/Code/deflate.c.lean:297`):
`requires strm == NULL || (initialized(strm->next_in) && initialized(strm->avail_in) && initialized(strm->total_in));`
What the proof actually needs is readability only, never particular values:
* `next_in` holds an initialised pointer value or `NULL`: read once by `next = strm->next_in;` (l. 333) and
  written back unchanged by `strm->next_in = next;` (l. 356); no invariant constrains the value.
* `avail_in` holds an initialised `uInt`: read by `avail = strm->avail_in;` (l. 332), written back by
  `strm->avail_in = avail;` (l. 357).
* `total_in` holds an initialised `uLong`: `fill_window` (via `read_buf`) does `strm->total_in += len`;
  `FillWindowPre` requires `∃ ti, readNatField? … "total_in" = some ti`.
So the minimal clause is `strm == NULL || (initialized(strm->next_in) && initialized(strm->avail_in) &&
initialized(strm->total_in))` read as "the three fields hold initialised values of their types", with no
constraint on the values themselves (in particular `next_in` need not be readable for `avail_in` bytes).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

variable {L1 L2 : LoopAnn}

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def sdOverAnn : AnnStmt := ((sdRestAnn sdLA0 sdLA0).drop 4).headD (.block [])

def sdClearAnn : AnnStmt := match sdOverAnn with
  | .ifStmt _ (.block (.ifStmt _ t _ :: _)) _ => t
  | _ => .nop

def sdOverThen : AnnStmt := match sdOverAnn with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem sdOverAnn_eq : sdOverAnn =
    .ifStmt (CExpr.binary BinOp.ge (CExpr.var "dictLength") ((CExpr.var "s").arrow "w_size")) sdOverThen none := rfl

theorem sdOverThen_eq : sdOverThen =
    .block [.ifStmt (CExpr.binary BinOp.eq (CExpr.var "wrap") (CExpr.lit 0)) sdClearAnn none,
      .expr (CExpr.assign AssignOp.addEq (CExpr.var "dictionary")
        (CExpr.binary BinOp.sub (CExpr.var "dictLength") ((CExpr.var "s").arrow "w_size"))),
      .expr (CExpr.assign AssignOp.eq (CExpr.var "dictLength") ((CExpr.var "s").arrow "w_size"))] := rfl

/-- Effect of the inner block `CLEAR_HASH(s); s->strstart = 0; s->block_start = 0L; s->insert = 0;`:
`head` zeroed, `slid`/`strstart`/`block_start`/`insert` zero, every other byte and block unchanged. -/
def SDClearPost (tags : TypeEnv) (m2 m3 : Mem) (dw : DeflateWitness) (hsize : Nat) : Prop :=
  m2.nextBlock ≤ m3.nextBlock ∧
  (∀ b, (m2.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.headBid → m3.blocks b = m2.blocks b) ∧
  (∀ blk, m2.blocks dw.headBid = some blk → ∃ blk', m3.blocks dw.headBid = some blk' ∧ BlockMetaEq blk blk') ∧
  (∀ i < hsize, Sem.readVal tags m3 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) ∧
  (∀ blk2, m2.blocks dw.stBid = some blk2 → ∃ blk3, m3.blocks dw.stBid = some blk3 ∧ BlockMetaEq blk2 blk3 ∧
    ∀ i, ¬ (5960 ≤ i ∧ i < 5964) → ¬ (172 ≤ i ∧ i < 176) → ¬ (152 ≤ i ∧ i < 160) → ¬ (5932 ≤ i ∧ i < 5936) →
      blk3.bytes i = blk2.bytes i) ∧
  readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "slid" = some 0 ∧
  readNatField? tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some 0 ∧
  readIntField? tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some 0 ∧
  readNatField? tags m3 (.ptr dw.stBid 0) "internal_state" "insert" = some 0 ∧
  (∀ b blk, m2.blocks b = none → m3.blocks b = some blk →
    m2.nextBlock ≤ b ∧ b < m3.nextBlock ∧ blk.kind = .global ∧ blk.perm = .ro)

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
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → SDEnt prog.tags mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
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
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (L1 L2 : LoopAnn) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw → SDEnt prog.tags mc (.ptr sb soff) dw → sb ∉ dw.ownedList →
    (∃ v, readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some v) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some n) →
    (∃ n, readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "total_in" = some n) →
    Readable mc (.ptr dictB dictOff) dlen.toNat →
    DisjointFrom (.ptr dictB dictOff) (fun b => b ∈ dw.ownedList ∨ b = sb) →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w →
    SDGuardOK prog.tags mc dw.stBid w →
    ROExt mc mR → MemMutRange mR m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 96 + 8) →
    (∃ ad, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some ad) →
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
        stack := [], mem := m3, os := os } ((sdRestAnn L1 L2).drop 5)

set_option maxHeartbeats 40000000 in
theorem sdRest2Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hclr : SDClearSeg h userExt)
    (hr3 : SDRest3Seg h userExt L1 L2) : SDRest2Seg h userExt L1 L2 := by
  intro K mc os sb soff dw dictB dictOff dlen w mR m1 m2 hlib htc hdw hent hsb_not hni hai hti hrd hdisj hw hg
    hro hmut1 hadl1 hmut2 hsS2 hret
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
  rw [show (sdRestAnn L1 L2).drop 4 = sdOverAnn :: ((sdRestAnn L1 L2).drop 5).headD (.block []) :: ((sdRestAnn L1 L2).drop 6) from rfl,
    sdOverAnn_eq]
  generalize hR : (sdRestAnn L1 L2).drop 6 = R
  generalize hR5 : ((sdRestAnn L1 L2).drop 5).headD (.block []) = S5
  refine vcStmtListGen_if_join (fun s' => s'.stack = [] ∧ s'.os = os ∧ ∃ dictOff' dlen',
      s'.regs = sdRegsW dw.stBid (.ptr dictB dictOff') dlen' (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w) ∧
      SDOverPost prog.tags m2 s'.mem dw dictOff dictOff' dlen dlen' w wsize hsize) ?_ ?_
  · dsimp only [sdRegsW]
    dapi_steps
    refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
      (by decide) hws_rf ?_
    dapi_steps
    have hws_le : wsize ≤ 32768 := by
      rw [hwpow]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hwb15) (by decide)
    have hwz : (BitVec.ofNat IntKind.u32.bits wsize).toNat = wsize := by
      simp only [BitVec.toNat_ofNat]; show wsize % 2 ^ 32 = wsize; omega
    obtain ⟨w', hw', hwlo, hwhi⟩ := hdw.1.2.2.2.2.2.2.2.2.2.1
    rw [hw] at hw'; injection hw' with e; subst e
    by_cases hge : wsize ≤ dlen.toNat
    rotate_left
    · have hlt : dlen.toNat < wsize := by omega
      have hdec : decide ((dlen.toNat : Int) ≥ ((BitVec.ofNat IntKind.u32.bits wsize).toNat : Int)) = false := by
        rw [hwz]; simp only [decide_eq_false_iff_not, ge_iff_le]; omega
      constructor
      · intro hc; rw [hdec] at hc; exact absurd rfl hc
      · intro _
        first
          | exact ⟨rfl, rfl, dictOff, dlen, rfl, Or.inl ⟨hlt, rfl, rfl, rfl⟩⟩
          | exact ⟨dictOff, dlen, rfl, Or.inl ⟨hlt, rfl, rfl, rfl⟩⟩
          | exact ⟨dictOff, dlen, Or.inl ⟨hlt, rfl, rfl, rfl⟩⟩
    have hdec : decide ((dlen.toNat : Int) ≥ ((BitVec.ofNat IntKind.u32.bits wsize).toNat : Int)) = true := by
      rw [hwz]; simp only [decide_eq_true_eq, ge_iff_le]; omega
    constructor
    rotate_left
    · intro hc; rw [hdec] at hc; exact absurd (by decide) hc
    intro _
    · -- oversize: `wsize ≤ dictLength`
      rw [sdOverThen_eq, vcStmtGen_block_cons_mk]
      refine vcStmtListGen_if_join (fun s' => s'.regs = sdRegsW dw.stBid (.ptr dictB dictOff) dlen (.ptr sb soff)
          (BitVec.ofInt IntKind.i32.bits w) ∧ s'.stack = [] ∧ s'.os = os ∧
          ((w ≠ 0 ∧ s'.mem = m2) ∨ (w = 0 ∧ SDClearPost prog.tags m2 s'.mem dw hsize))) ?_ ?_
      · dapi_steps
        constructor
        · intro hc2
          have hw0 : w = 0 := by
            rcases (by omega : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl | rfl | rfl <;>
              first | rfl | exact absurd hc2 (by decide)
          exact hclr _ mc os sb soff dw dictB dictOff dlen w mR m1 m2 hsize hlib htc hdw hent hsb_not hni hai hti hrd
            hdisj hw hg hro hmut1 hmut2 hsS2 hhs (fun m3 hcp => ⟨rfl, rfl, rfl, Or.inr ⟨hw0, hcp⟩⟩)
        · intro hc2
          have hw0 : w ≠ 0 := by
            rintro rfl; exact hc2 (by decide)
          first
            | exact ⟨rfl, Or.inl hw0⟩
            | exact ⟨rfl, Or.inl ⟨hw0, rfl⟩⟩
            | exact ⟨rfl, rfl, rfl, Or.inl ⟨hw0, rfl⟩⟩
            | exact ⟨rfl, Or.inl ⟨hw0, trivial⟩⟩
      · rintro ⟨r', stk', m3, os3⟩ ⟨hr', hstk', hos', hcase⟩
        dsimp only at hr' hstk' hos' hcase
        subst hr' hstk' hos'
        -- `w_size` at `m3`
        have hws3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "w_size" =
            some (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize)) := by
          rcases hcase with ⟨_, rfl⟩ | ⟨_, hcp⟩
          · exact hws_rf
          · obtain ⟨stblk, hstb, _⟩ := hdw.1.2.1
            have hsA := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hdw.1
            obtain ⟨blk', hb', _, hin', hal'⟩ := hsA.cell
            rw [hstb] at hb'; cases hb'
            have hba1 : stblk.baseAddr.toNat % 8 = 0 := by
              have := hal'; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at this; omega
            have hsz1 : 5968 ≤ stblk.size := by
              have := (inBounds_iff.mp hin').2; simpa [show internalStateSchema.size = 5968 from rfl] using this
            obtain ⟨blk2, hb2, hm2, hby2⟩ := hmut2.2.2 stblk (hst_c stblk hstb)
            obtain ⟨blk3, hb3, hm3, hby3⟩ := hcp.2.2.2.2.1 blk2 hb2
            refine (dapi_readField_cross_part hok_d hstb hb3 hba1
              (by rw [hm3.2.2.2.2, hm2.2.2.2.2]; exact hba1) hsz1 (by rw [hm3.1, hm2.1]; exact hsz1)
              (fd := dcFd "w_size") rfl (fun e n hh => by cases hh) (fun i h1 h2 => ?_)).trans
              (readField?_u32_of_readNatField? (fd := dcFd "w_size") hok_d rfl rfl rfl hws)
            have h1' : 80 ≤ i := h1
            have h2' : i < 84 := h2
            rw [hby3 i (by omega) (by omega) (by omega) (by omega), hby2 i (by show i < 0 + 48 ∨ 0 + 48 + 4 ≤ i; omega)]
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
        dsimp only [sdRegsW]
        dapi_steps
        refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
          (by deflate_schema_field_tac) (by decide) hws3 ?_
        dapi_steps
        -- the dictionary pointer advance
        obtain ⟨db', doff', dblk, hdp, hdb, hdin, _⟩ := id hrd
        injection hdp with e1 e2; subst e1 e2
        have hdS : dictB ≠ sb := fun e => hdisj dictB rfl (Or.inr e)
        have hdSt : dictB ≠ dw.stBid := fun e => hdisj dictB rfl (Or.inl (by rw [e]; simp [DeflateWitness.ownedList]))
        have hdH : dictB ≠ dw.headBid := fun e => hdisj dictB rfl
          (Or.inl (by rw [e]; simp [DeflateWitness.ownedList]))
        have hdb3 : m3.blocks dictB = some dblk := by
          have hm2 : m2.blocks dictB = some dblk := by
            rw [hmut2.2.1 _ hdSt, hmut1.2.1 _ hdS, hro.2.1 _ (mem_lt_nextBlock hdb)]; exact hdb
          rcases hcase with ⟨_, rfl⟩ | ⟨_, hcp⟩
          · exact hm2
          · rw [hcp.2.1 _ (by rw [hm2]; rfl) hdSt hdH]; exact hm2
        obtain ⟨hd0, hdsz⟩ := inBounds_iff.mp hdin
        have hdsz' : dictOff.toInt.toNat + (dlen.toNat : Nat) ≤ dblk.size := hdsz
        have hdlt : (dlen.toNat : Nat) < 2 ^ 32 := dlen.isLt
        have hle' : (BitVec.ofNat IntKind.u32.bits wsize).toNat ≤ dlen.toNat := by rw [hwz]; exact hge
        have hsubv : dlen - BitVec.ofNat IntKind.u32.bits wsize = BitVec.ofNat IntKind.u32.bits (dlen.toNat - wsize) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le hle', hwz, BitVec.toNat_ofNat]
          exact (Nat.mod_eq_of_lt (by show dlen.toNat - wsize < 2 ^ 32; omega)).symm
        rw [hsubv, applyBinary_ptr_add_u32 (el := (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).const_)
          rfl rfl rfl hdb3 hd0 (by omega) (by omega)]
        dsimp only
        dapi_steps
        refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
        refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl
          (by deflate_schema_field_tac) (by decide) hws3 ?_
        dapi_steps
        refine ⟨⟨_, rfl⟩, ?_⟩
        dsimp only [kJoinOf]
        exact ⟨rfl, rfl, Int64.ofInt (dictOff.toInt + ((dlen.toNat - wsize : Nat) : Int)), BitVec.ofNat 32 wsize, rfl,
          Or.inr ⟨hge, rfl, rfl, hcase⟩⟩
  · rintro ⟨r', stk', m3, os3⟩ ⟨hstk, hos, dictOff', dlen', hr', hpost⟩
    dsimp only at hstk hos hr' hpost
    subst hstk hos hr' hR hR5
    exact hr3 K mc _ sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize hlib htc hdw hent hsb_not hni
      hai hti hrd hdisj hw hg hro hmut1 hadl1 hmut2 hsS2 hws hhs hpost hret

theorem deflateSetDictionary_safe_of_rest3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hclr : SDClearSeg h userExt) (hr3 : SDRest3Seg h userExt L1 L2) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_rest2 h (sdRest2Seg_of h userExt hclr hr3)

end Zlib.Proof.DeflateApi
