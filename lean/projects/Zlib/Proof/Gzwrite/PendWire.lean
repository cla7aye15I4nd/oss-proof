import Zlib.Proof.Gzwrite.PendStep
import Zlib.Proof.Gzwrite.Comp.Flush

/-! # The pending-output statement from the concrete invariant `GzPendInv` (`Zlib.Proof.GzwritePendWire`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzPendInv_align {prog : Prog} {os0 : OSState} {gz : BlockId} {mS m : Mem} {os : OSState}
    {fd : BitVec IntKind.i32.bits} {ob b c : BlockId} {o1 o2 p1 p2 : Nat} {vz vx : FieldVals}
    (hI : GzPendInvAt prog os0 gz mS m os fd ob o1 o2)
    (hsz : StructAt prog.tags m gz 136 zStreamSchema true vz) (hvn : vz "next_out" = some (.ptr b (Int64.ofNat p1)))
    (hsx : StructAt prog.tags m gz 0 gzFileSchema true vx) (hvx : vx "next" = some (.ptr c (Int64.ofNat p2)))
    (hp1 : p1 < 2 ^ 63) (hp2 : p2 < 2 ^ 63) : b = ob ∧ p1 = o1 ∧ c = ob ∧ p2 = o2 := by
  obtain ⟨_, vz', vx', _, _, oblk, _, _, _, _, _, hsz', hvn', _, _, hsx', hvx', h21, _, hle, _⟩ := hI
  have hlt := block_size_lt_2_63 oblk
  obtain ⟨e1, e2⟩ := gzPend_vals_unique rfl (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _)
    hsz hvn hsz' hvn'
  obtain ⟨e3, e4⟩ := gzPend_vals_unique rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    hsx hvx hsx' hvx'
  exact ⟨e1, gzw_int64_ofNat_inj_lt hp1 (by omega) e2, e3, gzw_int64_ofNat_inj_lt hp2 (by omega) e4⟩

theorem gzPend_HP {prog : Prog} {os0 : OSState} {gz : BlockId} {flush : BitVec 32} {mS m : Mem} {osS os : OSState}
    {o1 o2 : Nat} (hL : GzPendInv prog os0 gz flush mS osS m os) (hp : GzPendPt prog.tags m gz o1 o2) :
    GzPendHead prog os0 gz m o1 o2 := by
  obtain ⟨fd, ob, q1, q2, hI, _⟩ := hL
  obtain ⟨vz, vx, b, blk, hsz, hvn, hsx, hvx, _, h1, h2⟩ := hp
  have hlt := block_size_lt_2_63 blk
  obtain ⟨_, rfl, _, rfl⟩ := gzPendInv_align hI hsz hvn hsx hvx (by omega) (by omega)
  exact gzPendHead_of_invAt hI

theorem gzPend_HS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {c2 : CallContract} {kret : Val → Mem → OSState → Prop}
    {gz : BlockId} {flush : BitVec 32} {mS m : Mem} {osS os : OSState} {o1 o2 : Nat} {ob : BlockId}
    (hL : GzPendInv prog os0 gz flush mS osS m os) (hh : GzPendHead prog os0 gz m o1 o2)
    (hvx : ∃ vx, StructAt prog.tags m gz 0 gzFileSchema true vx ∧ vx "next" = some (.ptr ob (Int64.ofNat o2)))
    (hlt : o2 < o1) (HErr : GzPendErrExit prog os0 c2 kret gz mS osS) :
    GzPendStep prog os0 c2 kret (GzPendInv prog os0 gz flush mS osS) gz m os ob o1 o2 := by
  obtain ⟨fd, ob', q1, q2, hI, hosS⟩ := hL
  obtain ⟨_, _, _, vz, vx0, b, blk, hsz, hvn, _, _, _, h1, h2, _⟩ := hh
  obtain ⟨vx, hsx, hvx'⟩ := hvx
  have hb := block_size_lt_2_63 blk
  obtain ⟨_, rfl, rfl, rfl⟩ := gzPendInv_align hI hsz hvn hsx hvx' (by omega) (by omega)
  exact gzPendStep_of_inv h hI hosS hlt HErr

end Zlib.Proof

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- `HF` of `GzCompLoopRes` with the pending-output invariant `GzPendInv`. -/
theorem gzComp_flushStmt_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A0 A1 : LoopAnn} (hl0 : cfg.loops 0 = some A0) (hl1 : cfg.loops 1 = some A1)
    (hl2 : cfg.loops 2 = some (gzCompPendAnn (GzPendInv prog os0) prog.tags))
    {contracts : ContractEnv} {c c2 c3 : CallContract}
    (hc : contracts "write" = some c) (hsym : c.sym = "write") (hret : c.retTy = .int .i64)
    (hpt : c.paramTys = [.int .i32, .ptr (.const_ .void), .int .u64]) (hva : c.variadic = false)
    (hpre : c.pre = WritePre) (hpost : c.post = WritePost)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : c3.pre = StrerrorPre) (hpost3 : c3.post = StrerrorPost)
    {LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    {K : ContPost} {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    (HA : ∀ m os, LI gz flush mm osm m os → ∃ vn ao, StructAt prog.tags m gz 136 zStreamSchema true vn ∧
      vn "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao)) ∧ ao < 2 ^ 32 ∧
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao)
    (HEntry : ∀ m os (r : BitVec 32) ao, LI gz flush mm osm m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao → GzFlushCond ao flush r →
      GzPendInv prog os0 gz flush m os m os)
    (HErr : ∀ m os, LI gz flush mm osm m os → GzPendErrExit prog os0 c2 K.onReturn gz m os)
    (HX : ∀ m os, LI gz flush mm osm m os → ∀ m' os' o1 o2, GzPendInv prog os0 gz flush m os m' os' →
      GzPendPt prog.tags m' gz o1 o2 → o1 ≤ o2 →
        ∃ (vals vn : FieldVals) (w : BitVec IntKind.u32.bits) (ob : BlockId) (ao' : Nat),
          StructAt prog.tags m' gz 0 gzStateSchema true vals ∧ vals "size" = some (.int .u32 w) ∧
          vals "out" = some (.ptr ob 0) ∧ StructAt prog.tags m' gz 136 zStreamSchema true vn ∧
          vn "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao')) ∧ ao' < 2 ^ 32 ∧
          (ao' ≠ 0 → GzCompFlushOut prog gEnv os0 gz m os m' os') ∧
          (ao' = 0 → ∀ m3 m4 m5, MemMutRange m' m3 gz 168 172 →
            readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "avail_out" = some (.int .u32 w) →
            MemMutRange m3 m4 gz 160 168 →
            readField? prog.tags m4 (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr ob 0) →
            MemMutRange m4 m5 gz 8 16 →
            readField? prog.tags m5 (.ptr gz 0) "gzFile_s" "next" = some (.ptr ob 0) →
            GzCompFlushOut prog gEnv os0 gz m os m5 os')) :
    ∀ m os put hv writ (ret : BitVec 32), LI gz flush mm osm m os → ∀ kf : ContPost, kf.onReturn = K.onReturn →
      (∀ mp osp put' writ', GzCompFlushOut prog gEnv os0 gz m os mp osp →
        kf.normal { regs := (gzCompRegsV gz flush put' hv writ' (.int .i32 ret)), stack := [], mem := mp, os := osp }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kf
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
        (gzCompFlushStmt cfg) :=
  gzComp_flushStmt h hjoins hgl hl0 hl1 hl2 hc hsym hret hpt hva hpre hpost hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3
    hpt3 hva3 hpre3 hpost3 HA
    (fun m os r ao hli hao hcond => ⟨HEntry m os r ao hli hao hcond,
      fun m' os' hL => by
        obtain ⟨fd, ob, o1, o2, hI, _⟩ := hL
        exact ⟨o1, o2, gzPendPt_of_invAt hI⟩,
      fun m' os' o1 o2 hL hp => gzPend_HP hL hp,
      fun m' os' o1 o2 ob hL hh hvx hlt => gzPend_HS h hL hh hvx hlt (HErr m os hli),
      HX m os hli⟩)

end Zlib.Proof
