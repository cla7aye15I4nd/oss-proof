import Zlib.Proof.Gzwrite.Comp.PendIter

/-! # `gz_comp`, segment 5j: the pending-output statement, wired (`Zlib.Proof.GzwriteCompFlush`)

`gzComp_flushIf` + `gzComp_pendBlock` (+ `gzComp_pendIter`) + `gzComp_resetIf` give the `HF` field of
`GzCompLoopRes` from loop-level facts. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzComp_flushStmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A0 A1 : LoopAnn} (hl0 : cfg.loops 0 = some A0) (hl1 : cfg.loops 1 = some A1)
    {LP : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    (hl2 : cfg.loops 2 = some (gzCompPendAnn LP prog.tags))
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
    (HPend : ∀ m os (r : BitVec 32) ao, LI gz flush mm osm m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao → GzFlushCond ao flush r →
      LP gz flush m os m os ∧
      (∀ m' os', LP gz flush m os m' os' → ∃ o1 o2, GzPendPt prog.tags m' gz o1 o2) ∧
      (∀ m' os' o1 o2, LP gz flush m os m' os' → GzPendPt prog.tags m' gz o1 o2 → GzPendHead prog os0 gz m' o1 o2) ∧
      (∀ m' os' o1 o2 ob, LP gz flush m os m' os' → GzPendHead prog os0 gz m' o1 o2 →
        (∃ vx, StructAt prog.tags m' gz 0 gzFileSchema true vx ∧ vx "next" = some (.ptr ob (Int64.ofNat o2))) →
        o2 < o1 → GzPendStep prog os0 c2 K.onReturn (LP gz flush m os) gz m' os' ob o1 o2) ∧
      (∀ m' os' o1 o2, LP gz flush m os m' os' → GzPendPt prog.tags m' gz o1 o2 → o1 ≤ o2 →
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
            GzCompFlushOut prog gEnv os0 gz m os m5 os'))) :
    ∀ m os put hv writ (ret : BitVec 32), LI gz flush mm osm m os → ∀ kf : ContPost, kf.onReturn = K.onReturn →
      (∀ mp osp put' writ', GzCompFlushOut prog gEnv os0 gz m os mp osp →
        kf.normal { regs := (gzCompRegsV gz flush put' hv writ' (.int .i32 ret)), stack := [], mem := mp, os := osp }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kf
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
        (gzCompFlushStmt cfg) := by
  intro m os put hv writ ret hli kf hkf hnorm
  obtain ⟨vn, ao, hstv, hvao, hao, hrao⟩ := HA m os hli
  refine gzComp_flushIf hjoins hgl hl1 hstv hvao hao (fun hcond => ?_) (fun hcond => ?_)
  · obtain ⟨hrefl, HC, HP, HS, HX⟩ := HPend m os ret ao hli hrao hcond
    refine gzComp_pendBlock h hjoins hgl hl1 hl2 hrefl HC
      (gzComp_pendIter h hjoins hgl hl0 hl1 hl2 hc hsym hret hpt hva hpre hpost hc2 hsym2 hret2 hpt2 hva2
        hc3 hsym3 hret3 hpt3 hva3 hpre3 hpost3 (K := kf) HP (fun m' os' o1 o2 ob hli' hhd hvx hlt => by
          rw [hkf]; exact HS m' os' o1 o2 ob hli' hhd hvx hlt))
      (fun m' os' put' writ' o1 o2 hli' hpp hle => ?_)
    obtain ⟨vals, vn', w, ob, ao', hsat', hvs, hvo, hst', hvao', hao', H0, H1⟩ := HX m' os' o1 o2 hli' hpp hle
    refine gzComp_resetIf h hjoins hgl hl1 hsat' hvs hvo hst' hvao' hao' (fun hne => ?_)
      (fun h0 m3 m4 m5 a b c d e f => ?_)
    · dsimp only [gzwKBlk]
      simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
      exact hnorm m' os' put' writ' (H0 hne)
    · dsimp only [gzwKBlk]
      simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
      exact hnorm m5 os' put' writ' (H1 h0 m3 m4 m5 a b c d e f)
  · have ha0 : ao ≠ 0 := fun he => hcond (Or.inl he)
    refine hnorm m os put writ ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun a' ha' _ => ha', fun sz h0 _ => ?_, rfl,
      ⟨[], OSLocalEffect.refl m os, fun _ ⟨_, hr, _⟩ => by cases hr⟩, fun _ _ h => h,
      fun _ _ _ _ _ _ => rfl, rfl⟩
    rw [hrao] at h0; cases h0; exact absurd rfl ha0

end Zlib.Proof
