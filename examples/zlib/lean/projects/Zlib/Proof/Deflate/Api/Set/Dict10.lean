import Zlib.Proof.Deflate.Api.Set.Dict9
import Zlib.Proof.Deflate.Api.Set.DictWin

/-!
# `deflateSetDictionary`: splitting the rest after the first `fill_window` (`Zlib.Proof.DeflateApiSetDict10`)

The statement list after the first `fill_window(s)` is `while (s->lookahead >= MIN_MATCH) { … } :: tail`.
`SDLoopSeg L1 L2 E` is the loop (annotated with the loop annotations `L1` (outer `while`) and `L2`
(inner `do … while (--n)`), which are parameters of `sdRestAnn`), ending in the exit predicate `E`;
`SDTailSeg E` is the straight-line tail from `E` to `return Z_OK`.

`sym_next = 0` at the exit: `sd_symNext_zero_of_guard` derives it at entry from the guard
(`wrap == 1` ⇒ `status == INIT_STATE`; `wrap == 0` ⇒ `strstart == block_start`); `sym_next` is not in
`fwChanged` and is never written by `deflateSetDictionary`, so the entry value is the exit value.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

variable {L1 L2 : LoopAnn}

/-- Exit predicate of the insert loop: parameters `mc os sb soff dw av nv w` (entry memory, OS state,
stream, witness, saved `avail`/`next`, saved `wrap`) and the symbolic state at loop exit. -/
abbrev SDExitT : Type :=
  Mem → OSState → BlockId → Int64 → DeflateWitness → Nat → Val → Int → SymState → Prop

/-- The `while (s->lookahead >= MIN_MATCH)` loop, from the state after the first `fill_window`. -/
def SDLoopSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (L1 L2 : LoopAnn) (E : SDExitT) : Prop :=
  ∀ (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (dictB : BlockId) (dictOff : Int64) (dlen : BitVec IntKind.u32.bits) (w : Int) (mR m1 m2 m3 : Mem) (dictOff' : Int64)
    (dlen' : BitVec IntKind.u32.bits) (wsize hsize : Nat) (mA m4 m5 : Mem) (av : Nat) (nv : Val),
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
    readNatField? prog.tags mc (.ptr sb soff) "z_stream_s" "avail_in" = some av →
    readField? prog.tags mc (.ptr sb soff) "z_stream_s" "next_in" = some nv →
    MemMutRange m3 mA sb (soff.toInt.toNat + 8) (soff.toInt.toNat + 8 + 4) →
    MemMutRange mA m4 sb (soff.toInt.toNat + 0) (soff.toInt.toNat + 0 + 8) →
    StructAt prog.tags m4 sb soff zStreamSchema true
      ((FieldVals.empty.set "avail_in" (.int .u32 dlen')).set "next_in" (.ptr dictB dictOff')) →
    FillWindowPre prog gEnv m0 os0 m4 os [.ptr dw.stBid 0] →
    FrozenFillWindowPost prog gEnv m0 os0 m4 os [.ptr dw.stBid 0] .void m5 os →
    ∀ (k : ContPost), (∀ s', E mc os sb soff dw av nv w s' → k.normal s') →
    vcStmtGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := sdRegsX dw.stBid (.ptr dictB dictOff') dlen' (.ptr sb soff) (BitVec.ofInt IntKind.i32.bits w)
          (.int .u32 (BitVec.ofNat IntKind.u32.bits av)) nv,
        stack := [], mem := m5, os := os } (((sdRestAnn L1 L2).drop 10).headD (.block []))

/-- The straight-line tail after the insert loop, from the exit predicate `E` to `return Z_OK`. -/
def SDTailSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (E : SDExitT) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness)
    (av : Nat) (nv : Val) (w : Int) (s' : SymState),
    E mc os sb soff dw av nv w s' →
    (∀ (r : BitVec IntKind.i32.bits) (m' : Mem), LibGlobalsOk prog gEnv m0 os0 m' os →
      SetDictMutPost prog gEnv mc os (.ptr sb soff) m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (sdSpecs h userExt).toContracts gEnv (.int .i32) K s'
      ((sdRestAnn sdLA0 sdLA0).drop 11)

theorem sdRest4Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {E : SDExitT}
    (hl : SDLoopSeg h userExt L1 L2 E) (ht : SDTailSeg h userExt E) : SDRest4Seg h userExt L1 L2 := by
  intro K mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 hret
  rw [show (sdRestAnn L1 L2).drop 10 = ((sdRestAnn L1 L2).drop 10).headD (.block []) ::
    ((sdRestAnn L1 L2).drop 11).headD (.block []) :: (sdRestAnn L1 L2).drop 12 from rfl, vcStmtListGen_cons_mk]
  refine hl mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 _ ?_
  intro s' hs'
  exact ht K mc os sb soff dw av nv w s' hs' hret

theorem deflateSetDictionary_safe_of_split {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hwin : SDWinInv h userExt)
    (hs : ∃ (L1 L2 : LoopAnn) (E : SDExitT), SDLoopSeg h userExt L1 L2 E ∧ SDTailSeg h userExt E) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract := by
  obtain ⟨L1, L2, E, hl, ht⟩ := hs
  exact deflateSetDictionary_safe_of_rest4 h hwin (sdRest4Seg_of h userExt hl ht)

/-- `SDWinInv` (`FillWindowPre` at the first `fill_window`) holds, by `dapiW_sdWinInv`. -/
theorem sdWinInv_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : SDWinInv h userExt :=
  dapiW_sdWinInv h

theorem deflateSetDictionary_safe_of_loopTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hs : ∃ (L1 L2 : LoopAnn) (E : SDExitT), SDLoopSeg h userExt L1 L2 E ∧ SDTailSeg h userExt E) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_split h (sdWinInv_holds h userExt) hs

/-- `sym_next = 0` at entry from the guard and the two state facts it rests on: a zlib-wrapped stream
in `INIT_STATE` has `sym_next = 0`, and the rest-point clause `sym_next ≠ 0 → block_start < strstart`. -/
theorem sd_symNext_zero_of_guard {tags : TypeEnv} {m : Mem} {stBid : BlockId} {w : Int}
    (hg : SDGuardOK tags m stBid w) (hw : w = 0 ∨ w = 1)
    (hsn : ∃ sn, readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hinit : readIntField? tags m (.ptr stBid 0) "internal_state" "status" = some 42 →
      readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some 0)
    (hrest : ∀ sn ss bs, readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
      readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" = some bs →
      sn ≠ 0 → bs < (ss : Int)) :
    readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some 0 := by
  rcases hw with rfl | rfl
  · obtain ⟨ss, hss, hbs⟩ := hg.2.2.2 rfl
    obtain ⟨sn, hsn⟩ := hsn
    rcases Nat.eq_zero_or_pos sn with rfl | hpos
    · exact hsn
    · exact absurd (hrest sn ss _ hsn hss hbs (Nat.pos_iff_ne_zero.mp hpos)) (Int.lt_irrefl _)
  · exact hinit (hg.2.1 rfl)

end Zlib.Proof.DeflateApi
