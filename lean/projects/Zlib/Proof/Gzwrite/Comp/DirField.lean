import Zlib.Proof.Gzwrite.Comp.DirIter

/-! # `gz_comp`: the direct-mode field of `GzCompResidual` from loop-level facts (`Zlib.Proof.GzwriteCompDirField`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzComp_dirField {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    {LD : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    (hl0 : cfg.loops 0 = some (gzCompDirAnn LD prog.tags))
    {contracts : ContractEnv} {c c2 c3 : CallContract}
    (hc : contracts "write" = some c) (hsym : c.sym = "write") (hret : c.retTy = .int .i64)
    (hpt : c.paramTys = [.int .i32, .ptr (.const_ .void), .int .u64]) (hva : c.variadic = false)
    (hpre : c.pre = WritePre) (hpost : c.post = WritePost)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : c3.pre = StrerrorPre) (hpost3 : c3.post = StrerrorPost)
    {K : ContPost} {gz : BlockId} {flush : BitVec 32} {m1 : Mem} {os1 : OSState}
    (hrefl : LD gz flush m1 os1 m1 os1)
    (HC : ∀ m os, LD gz flush m1 os1 m os →
      StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty ∧
      ∃ a, readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (HP : ∀ m os, LD gz flush m1 os1 m os → GzDirPt prog os0 gz m)
    (HS : ∀ m os a, LD gz flush m1 os1 m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      GzDirStep prog os0 c2 K.onReturn (LD gz flush m1 os1) gz m os a)
    (HX : ∀ m os, LD gz flush m1 os1 m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0 → K.onReturn (.int .i32 0) m os) :
    ∀ kk : ContPost, kk.onReturn = K.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzCompRegs gz flush, stack := [], mem := m1, os := os1 } (gzCompDirBlock cfg) := by
  intro kk hkk
  refine gzComp_dirBlock h hjoins hl0 hrefl HC
    (gzComp_dirIter h hjoins hl0 hc hsym hret hpt hva hpre hpost hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3 hpt3 hva3
      hpre3 hpost3 HP (fun m os a hli hav ha => by rw [hkk]; exact HS m os a hli hav ha))
    (fun m os hli hav => by rw [hkk]; exact HX m os hli hav)

end Zlib.Proof
