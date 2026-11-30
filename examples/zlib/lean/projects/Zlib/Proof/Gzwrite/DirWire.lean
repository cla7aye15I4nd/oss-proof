import Zlib.Proof.Gzwrite.DirStep
import Zlib.Proof.Gzwrite.Comp.DirField

/-! # The direct-mode block from the concrete invariant `GzDirInv` (`Zlib.Proof.GzwriteDirWire`)

Remaining inputs: the invariant at loop entry, the `Z_ERRNO` exit (`GzDirErrExit`) and the normal exit
(`avail_in = 0`, `return 0`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzComp_dirField_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hl0 : cfg.loops 0 = some (gzCompDirAnn (GzDirInv prog os0) prog.tags))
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
    (hI1 : GzDirInv prog os0 gz flush m1 os1 m1 os1)
    (HErr : GzDirErrExit prog os0 c2 K.onReturn gz m1 os1)
    (HX : ∀ m os, GzDirInv prog os0 gz flush m1 os1 m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0 → K.onReturn (.int .i32 0) m os) :
    ∀ kk : ContPost, kk.onReturn = K.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzCompRegs gz flush, stack := [], mem := m1, os := os1 } (gzCompDirBlock cfg) :=
  gzComp_dirField h hjoins hl0 hc hsym hret hpt hva hpre hpost hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3 hpt3 hva3
    hpre3 hpost3 hI1
    (fun m os hI => by
      obtain ⟨fd, ib, xo, a, hIa, _⟩ := hI
      obtain ⟨_, vz, _, _, _, _, hsz, _, hva', halt, _⟩ := hIa
      exact ⟨StructAt.weaken_empty hsz, a, gzw_readNat_of_vals hsz ⟨_, by gz_schema_field_tac⟩ hva' halt⟩)
    (fun m os hI => gzDirPt_of_inv hI)
    (fun m os a hI hav ha => gzDirStep_of_inv h hI hav ha HErr)
    HX

end Zlib.Proof
