import Zlib.Proof.Gzwrite.DirWire

/-! # The direct-mode loop with the extended invariant `GzDirInvE` (`Zlib.Proof.GzwriteDirE`)

`GzDirInvE` = `GzDirInv` with `avail_in ≠ 0` at loop entry, or the loop entry itself with `avail_in = 0`
(e.g. right after `gz_init`, where `next_in = NULL`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzDirInvE (prog : Prog) (os0 : OSState) (gz : BlockId) (flush : BitVec 32) (m1 : Mem) (os1 : OSState)
    (m : Mem) (os : OSState) : Prop :=
  (GzDirInv prog os0 gz flush m1 os1 m os ∧
    ∃ a1, readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some a1 ∧ a1 ≠ 0) ∨
  (m = m1 ∧ os = os1 ∧ GzDirPt prog os0 gz m1 ∧
    readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some 0)

theorem gzw_dirStep_mono {prog : Prog} {os0 : OSState} {c2 : CallContract} {kret : Val → Mem → OSState → Prop}
    {LD1 LD2 : Mem → OSState → Prop} {gz : BlockId} {m : Mem} {os : OSState} {a : Nat}
    (hS : GzDirStep prog os0 c2 kret LD1 gz m os a) (hmono : ∀ m os, LD1 m os → LD2 m os) :
    GzDirStep prog os0 c2 kret LD2 gz m os a := by
  intro mA m2 hA hmut hag
  obtain ⟨vals, vn, fd, ib, xo, h1, h2, h3, h4, H⟩ := hS mA m2 hA hmut hag
  refine ⟨vals, vn, fd, ib, xo, h1, h2, h3, h4, fun pb hpb => ?_⟩
  obtain ⟨hw, he, hn⟩ := H pb hpb
  refine ⟨hw, he, fun m3 os3 k hpo hk => ?_⟩
  obtain ⟨vn3, iblk, a1, a2, a3, a4, a5, a6, F⟩ := hn m3 os3 k hpo hk
  refine ⟨vn3, iblk, a1, a2, a3, a4, a5, a6, fun wb m4 m5 hwb hs4 hm4 hs5 hm5 => ?_⟩
  obtain ⟨a', hl, hav, hlt⟩ := F wb m4 m5 hwb hs4 hm4 hs5 hm5
  exact ⟨a', hmono _ _ hl, hav, hlt⟩

theorem gzComp_dirBlockE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hl0 : cfg.loops 0 = some (gzCompDirAnn (GzDirInvE prog os0) prog.tags))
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
    (hI1 : GzDirInvE prog os0 gz flush m1 os1 m1 os1)
    (HErr : (∃ a1, readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some a1 ∧ a1 ≠ 0) →
      GzDirErrExit prog os0 c2 K.onReturn gz m1 os1)
    (HX : ∀ m os, GzDirInvE prog os0 gz flush m1 os1 m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0 → K.onReturn (.int .i32 0) m os) :
    ∀ kk : ContPost, kk.onReturn = K.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzCompRegs gz flush, stack := [], mem := m1, os := os1 } (gzCompDirBlock cfg) :=
  gzComp_dirField h hjoins hl0 hc hsym hret hpt hva hpre hpost hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3 hpt3 hva3
    hpre3 hpost3 hI1
    (fun m os hI => by
      rcases hI with ⟨hI, _⟩ | ⟨rfl, rfl, hP, hav⟩
      · obtain ⟨fd, ib, xo, a, hIa, _⟩ := hI
        obtain ⟨_, vz, _, _, _, _, hsz, _, hva', halt, _⟩ := hIa
        exact ⟨StructAt.weaken_empty hsz, a, gzw_readNat_of_vals hsz ⟨_, by gz_schema_field_tac⟩ hva' halt⟩
      · exact ⟨hP.2.1, 0, hav⟩)
    (fun m os hI => by
      rcases hI with ⟨hI, _⟩ | ⟨rfl, rfl, hP, _⟩
      · exact gzDirPt_of_inv hI
      · exact hP)
    (fun m os a hI hav ha => by
      rcases hI with ⟨hI, ha1⟩ | ⟨rfl, rfl, _, hav0⟩
      · exact gzw_dirStep_mono (gzDirStep_of_inv h hI hav ha (HErr ha1)) (fun m' os' hl => Or.inl ⟨hl, ha1⟩)
      · rw [hav0] at hav; cases hav; exact absurd rfl ha)
    HX

end Zlib.Proof
