import Zlib.Proof.Deflate.Init.Init2Seg4d

/-!
# `deflateInit2_` segment 4 (`Zlib.Proof.DeflateInit2Seg4`): buffer allocations and sizes
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Result of one buffer `zcalloc`: `NULL`, or a fresh heap block of size `sz`. -/
def DI2AllocFact (mc m' : Mem) (os : OSState) (wv : Val) (sz : Nat) : Prop :=
  (wv = .null ∧ LocalEffect mc m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)) ∨
  (∃ b blk, wv = .ptr b 0 ∧ mc.blocks b = none ∧ mc.nextBlock ≤ b ∧ m'.blocks b = some blk ∧
    blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = sz ∧ blk.align = 16 ∧
    blk.baseAddr.toNat % 16 = 0 ∧
    LocalEffect mc m' os os [] (fun _ => False) (fun x => x = b) (fun _ => False) ∧
    (∀ i, blk.bytes i = .undef))

/-- Named hypothesis (segments 5–6): the body from the allocation-failure check on. -/
def DI2Tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m2 m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv me wb ml st ss : BitVec IntKind.i32.bits)
    (vb : BlockId) (voff : Int64) (vlen : Nat) (op1 hsv : Val) (lv' wb' wr : BitVec IntKind.i32.bits)
    (stBid : BlockId) (stBlk : Block)
    (mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz : Mem) (wv pv hv bv : Val),
    LibGlobalsOk prog gEnv m0 os0 m os →
    m.strlenAt vb voff = some vlen →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    (m0.blocks sb).isNone = true → sb ≠ os0.errnoBlk →
    (op1 = .null ∨ ∃ ob ooff, op1 = .ptr ob ooff) →
    LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun b => b = stBid) (fun _ => False) →
    DI2FP prog.tags m m2 sb soff →
    (m.blocks stBid).isNone = true → (m0.blocks stBid).isNone = true → stBid ≠ os0.errnoBlk → stBid ≠ sb →
    m2.blocks stBid = some stBlk → stBlk.kind = .heap → stBlk.perm = .rw → 5968 ≤ stBlk.size →
    8 ≤ stBlk.align → stBlk.baseAddr.toNat % 8 = 0 → (∀ i < 5968, stBlk.bytes i = .byte 0) →
    1 ≤ ml.toInt → ml.toInt ≤ 9 → me.toInt = 8 → 9 ≤ wb'.toInt → wb'.toInt ≤ 15 →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    wr.toInt = (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) →
    hsv = .int .u32 (BitVec.ofNat 32 ((ml.toInt.toNat + 7 + 2) / 3)) →
    SymHeap2 prog.tags m2 os m3 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) ["state"] stBid 0 internalStateSchema
      (d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv) d3W (fun _ => False) →
    DI2AllocFact m3 mw1 os wv (2 * 2 ^ wb'.toInt.toNat) →
    SymHeap2 prog.tags mw1 os mw2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv)
      ["window"] (fun _ => False) →
    DI2AllocFact mw2 mp1 os pv (2 * 2 ^ wb'.toInt.toNat) →
    SymHeap2 prog.tags mp1 os mp2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      (((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv) ["prev"] (fun _ => False) →
    DI2AllocFact mp2 mh1 os hv (2 * 2 ^ (ml.toInt + 7).toNat) →
    SymHeap2 prog.tags mh1 os mh2 os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv) ["head"] (fun _ => False) →
    SymHeap2 prog.tags mh1 os mx os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set
        "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat))))
      ["lit_bufsize", "high_water", "head"] (fun _ => False) →
    DI2AllocFact mx mb1 os bv (4 * 2 ^ (ml.toInt + 6).toNat) →
    SymHeap2 prog.tags mb1 os mz os sb soff zStreamSchema
      ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
      ((((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
        "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set
        "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)))).set "pending_buf" bv).set
        "pending_buf_size" (.int .u64 (BitVec.ofNat 64 (4 * 2 ^ (ml.toInt + 6).toNat))))
      ["pending_buf_size", "pending_buf"] (fun _ => False) →
    DZ mz stBid →
    vcStmtListGen true prog zlibPointerConfig
      (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts
      (prog.fnStatics "deflateInit2_" ++ prog.globalEnv) (.int .i32)
      (di2KB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 me, .int .i32 wb,
        .int .i32 ml, .int .i32 st, .ptr vb voff, .int .i32 ss])
      { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mz, os := os }
      ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 7)

theorem di2Tail5_of_tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (ht6 : DI2Tail6 h userExt) :
    DI2Tail5 h userExt := by
  intro m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk hlib hvstr htc hm0_sb
    hsb_ne hop1 heff hfq d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 zz3
  have hza : ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) "zalloc" = some (.fnPtr "zcalloc") := by
    simp only [di2Vals2]; vc_field_vals_tac
  have hopv : ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) "opaque" = some op1 := by
    simp only [di2Vals2]; vc_field_vals_tac
  have hn7 : (ml.toInt + 7).toNat ≤ 16 := by omega
  have hn6 : (ml.toInt + 6).toNat ≤ 16 := by omega
  -- window
  rw [(List.take_append_drop 1 (((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ mw1 mw2 wv,
      SymHeap2 prog.tags mw1 os mw2 os sb soff zStreamSchema
        ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
        ((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv)
        ["window"] (fun _ => False) ∧ DI2AllocFact m3 mw1 os wv (2 * 2 ^ wb'.toInt.toNat) ∧
      DZ mw2 stBid ∧ s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mw2, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (d4_window h userExt m2 m3 os sb soff me ml st ss vb voff op1 lv' wb' wr stBid _ _ _ _ sh3 zz3 hza hopv
      (by simp only [d3Vals]; vc_field_vals_tac) _ hop1 c5
      (fun mw1 mw2 wv z sh hf => ⟨mw1, mw2, wv, sh, hf, z, rfl⟩)) ?_
  rintro s' ⟨mw1, mw2, wv, shw, hfw, zzw, rfl⟩
  -- prev
  rw [(List.take_append_drop 1 ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 1)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ mp1 mp2 pv,
      SymHeap2 prog.tags mp1 os mp2 os sb soff zStreamSchema
        ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
        (((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
          "prev" pv) ["prev"] (fun _ => False) ∧ DI2AllocFact mw2 mp1 os pv (2 * 2 ^ wb'.toInt.toNat) ∧
      DZ mp2 stBid ∧ s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mp2, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (d4_prev h userExt mw1 mw2 os sb soff me ml st ss vb voff op1 lv' wb' wr stBid _ _ _ _ shw zzw hza hopv
      _ (by omega) (by simp only [d3Vals]; vc_field_vals_tac) _ hop1
      (fun mp1 mp2 pv z sh hf => ⟨mp1, mp2, pv, sh, hf, z, rfl⟩)) ?_
  rintro s' ⟨mp1, mp2, pv, shp, hfp, zzp, rfl⟩
  -- head
  rw [(List.take_append_drop 1 (((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 1).drop 1)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ mh1 mh2 hv,
      SymHeap2 prog.tags mh1 os mh2 os sb soff zStreamSchema
        ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
        ((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set
          "prev" pv).set "head" hv) ["head"] (fun _ => False) ∧
        DI2AllocFact mp2 mh1 os hv (2 * 2 ^ (ml.toInt + 7).toNat) ∧
      DZ mh2 stBid ∧ s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mh2, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (d4_head h userExt mp1 mp2 os sb soff me ml st ss vb voff op1 lv' wb' wr stBid _ _ _ _ shp zzp hza hopv
      _ hn7 (by simp only [d3Vals]; vc_field_vals_tac) _ hop1
      (fun mh1 mh2 hv z sh hf => ⟨mh1, mh2, hv, sh, hf, z, rfl⟩)) ?_
  rintro s' ⟨mh1, mh2, hv, shh, hfh, zzh, rfl⟩
  -- high_water, lit_bufsize
  rw [show (((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 1).drop 1).drop 1 = (((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 3 by simp [List.drop_drop]]
  rw [(List.take_append_drop 2 ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 3)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ mx,
      SymHeap2 prog.tags mh1 os mx os sb soff zStreamSchema
        ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
        ((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)))) ["lit_bufsize", "high_water", "head"] (fun _ => False) ∧
      DZ mx stBid ∧ s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mx, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (d4_hwlb h userExt mh1 mh2 os sb soff me ml st ss vb voff lv' wb' wr stBid _ _ _ _ shh zzh c1 c2 _
      (fun mx c1' c2' z e1 e2 sh => by subst e1 e2; exact ⟨mx, sh, z, rfl⟩)) ?_
  rintro s' ⟨mx, shx, zzx, rfl⟩
  -- pending_buf
  rw [show ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 3).drop 2 = (((((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 1).drop 1).drop 1).drop 1).drop 1 by simp [List.drop_drop]]
  rw [(List.take_append_drop 1 ((((((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 1).drop 1).drop 1).drop 1).drop 1)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ mb1 mb2 bv,
      SymHeap2 prog.tags mb1 os mb2 os sb soff zStreamSchema
        ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
        (((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)))).set "pending_buf" bv) ["pending_buf"] (fun _ => False) ∧
        DI2AllocFact mx mb1 os bv (4 * 2 ^ (ml.toInt + 6).toNat) ∧
      DZ mb2 stBid ∧ s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mb2, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (d4_pbuf h userExt mh1 mx os sb soff me ml st ss vb voff op1 lv' wb' wr stBid _ _ _ _ shx zzx hza hopv
      _ hn6 (by vc_field_vals_tac) _ hop1
      (fun mb1 mb2 bv z sh hf => ⟨mb1, mb2, bv, sh, hf, z, rfl⟩)) ?_
  rintro s' ⟨mb1, mb2, bv, shb, hfb, zzb, rfl⟩
  -- pending_buf_size
  rw [show ((((((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 1).drop 1).drop 1).drop 1).drop 1).drop 1 = (((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 6 by simp [List.drop_drop]]
  rw [(List.take_append_drop 1 ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 6)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ mz,
      SymHeap2 prog.tags mb1 os mz os sb soff zStreamSchema
        ((di2Vals2 (.fnPtr "zcfree") op1).set "state" (.ptr stBid 0)) [] stBid 0 internalStateSchema
        ((((((((d3Vals sb soff wr wb'.toInt.toNat (ml.toInt.toNat + 7) (ml.toInt + 7).toNat hsv).set "window" wv).set "prev" pv).set "head" hv).set "high_water" (.int .u64 0)).set "lit_bufsize" (.int .u32 (BitVec.ofNat 32 (2 ^ (ml.toInt + 6).toNat)))).set "pending_buf" bv).set "pending_buf_size" (.int .u64 (BitVec.ofNat 64 (4 * 2 ^ (ml.toInt + 6).toNat))))
        ["pending_buf_size", "pending_buf"] (fun _ => False) ∧
      DZ mz stBid ∧ s' = { regs := di2Regs3 sb soff lv' me wb' ml st ss vb voff wr stBid, stack := [], mem := mz, os := os })
    (fun _ => rfl) (fun _ => rfl)
    (d4_pbs h userExt mb1 mb2 os sb soff me ml st ss vb voff lv' wb' wr stBid _ _ _ _ shb zzb
      _ hn6 (by vc_field_vals_tac) _ (fun mz c z e sh => by subst e; exact ⟨mz, sh, z, rfl⟩)) ?_
  rintro s' ⟨mz, shz, zzz, rfl⟩
  rw [show ((((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 6).drop 1 = (((((di2Stmts.drop 5).drop 3).drop 4).drop 3).drop 11).drop 7 by simp [List.drop_drop]]
  exact ht6 m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz wv pv hv bv hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz

end Zlib.Proof
