import Zlib.Proof.Gzwrite.Zero.Ret

/-! # `gz_zero`: one loop iteration, wired in source order (`Zlib.Proof.GzwriteZeroIter`)

Statements 1-9 of the loop body composed through the point predicates `Z1` (loop head), `Z2` (after the `first`
block), `Z3` (after the two `strm` stores), `Z4 n r` (after `gz_comp` and `n -= avail_in`), `Z5 n r` (after the
`x.pos` / `skip` updates); each hypothesis is the transfer obligation from one point to the next. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzZeroIterBody_eq {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A) :
    ∃ s rest, gzZeroIterBody cfg = .block (s :: rest) ∧ gzZeroIterList cfg = s :: rest := by
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hgl, hl0]
  exact ⟨_, _, rfl, rfl⟩

theorem gzZero_iter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some C.spec.toCallContract) {c : CallContract}
    (hc : contracts "memset" = some c) (hsym : c.sym = "memset") (hret : c.retTy = .ptr .void)
    (hpt : c.paramTys = [.ptr .void, .int .i32, .int .u64]) (hva : c.variadic = false)
    (hpre : c.pre = MemsetPre) (hpost : c.post = MemsetPost)
    {kk : ContPost} {gz : BlockId} {f : BitVec 32}
    {Z1 : Mem → OSState → Prop} {Z2 Z3 : Mem → OSState → BitVec 32 → Prop}
    {Z4 Z5 : Mem → OSState → BitVec 32 → BitVec 32 → Prop}
    (H1 : ∀ m os, Z1 m os → ∃ (vals : FieldVals) (sz s : Nat) (ib : BlockId),
      StructAt prog.tags m gz 0 gzStateSchema true vals ∧ vals "size" = some (.int .u32 (BitVec.ofNat 32 sz)) ∧
      vals "skip" = some (.int .i64 (BitVec.ofInt 64 (s : Int))) ∧ vals "in" = some (.ptr ib 0) ∧
      sz < 2 ^ 32 ∧ s < 2 ^ 63 ∧
      ∀ nb : BitVec 32, nb.toNat = min sz s →
        (f = 0 → Z2 m os nb) ∧
        (f ≠ 0 → MemsetPre m os [.ptr ib 0, .int .i32 (BitVec.ofInt 32 0), .int .u64 (BitVec.ofInt 64 (nb.toNat : Int))] ∧
          ∀ rv' m' os', MemsetPost m os [.ptr ib 0, .int .i32 (BitVec.ofInt 32 0),
            .int .u64 (BitVec.ofInt 64 (nb.toNat : Int))] rv' m' os' → Z2 m' os' nb))
    (H3 : ∀ m os nb, Z2 m os nb → ∃ (vals vz : FieldVals) (ib : BlockId),
      StructAt prog.tags m gz 0 gzStateSchema true vals ∧ vals "in" = some (.ptr ib 0) ∧
      StructAt prog.tags m gz 136 zStreamSchema true vz ∧
      ∀ m1 (v : Val), StructAt prog.tags m1 gz 136 zStreamSchema true (vz.set "avail_in" v) →
        v = Sem.ofIntCast .u32 (valIntNum .u32 nb) → MemMutRange m m1 gz 144 148 →
        ∃ (vals1 vz1 : FieldVals), StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
          vals1 "in" = some (.ptr ib 0) ∧ StructAt prog.tags m1 gz 136 zStreamSchema true vz1 ∧
          ∀ m2, StructAt prog.tags m2 gz 136 zStreamSchema true (vz1.set "next_in" (.ptr ib 0)) →
            MemMutRange m1 m2 gz 136 144 → Z3 m2 os nb)
    (H4 : ∀ m os nb, Z3 m os nb → GzCompPre prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0] ∧
      ∀ (r : BitVec 32) m1 os1, GzCompPostC prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0] (.int .i32 r) m1 os1 →
        ∃ (vz : FieldVals) (a : BitVec 32), StructAt prog.tags m1 gz 136 zStreamSchema true vz ∧
          vz "avail_in" = some (.int .u32 a) ∧ Z4 m1 os1 (nb - a) r)
    (H5 : ∀ m os n r, Z4 m os n r → ∃ (vx : FieldVals) (p : BitVec 64),
      StructAt prog.tags m gz 0 gzFileSchema true vx ∧ vx "pos" = some (.int .i64 p) ∧
      IntKind.i64.inRange (p.toInt + n.toNat) = true ∧
      ∀ m1, StructAt prog.tags m1 gz 0 gzFileSchema true
          (vx.set "pos" (Sem.ofIntCast .i64 (valIntNum .i64 (p + BitVec.ofNat 64 n.toNat)))) →
        MemMutRange m m1 gz 16 24 →
        ∃ (vals : FieldVals) (sk : BitVec 64), StructAt prog.tags m1 gz 0 gzStateSchema true vals ∧
          vals "skip" = some (.int .i64 sk) ∧ IntKind.i64.inRange (sk.toInt - n.toNat) = true ∧
          ∀ m2, StructAt prog.tags m2 gz 0 gzStateSchema true
              (vals.set "skip" (Sem.ofIntCast .i64 (valIntNum .i64 (sk - BitVec.ofNat 64 n.toNat)))) →
            MemMutRange m1 m2 gz 112 120 → Z5 m2 os n r)
    (H6 : ∀ m os n r, Z5 m os n r → ∃ (vals vz : FieldVals) (ib : BlockId),
      StructAt prog.tags m gz 0 gzStateSchema true vals ∧ vals "in" = some (.ptr ib 0) ∧
      StructAt prog.tags m gz 136 zStreamSchema true vz ∧
      (r ≠ BitVec.ofInt 32 (-1) →
        kk.normal { regs := (gzZeroRegsV gz (.int .u32 n) (.int .i32 r) (.int .i32 0)), stack := [], mem := m, os := os }) ∧
      (r = BitVec.ofInt 32 (-1) → ∀ m1 v m2, StructAt prog.tags m1 gz 136 zStreamSchema true (vz.set "avail_in" v) →
        v = Sem.ofIntCast .u32 (valIntNum .i32 (BitVec.ofInt 32 0)) → MemMutRange m m1 gz 144 148 →
        StructAt prog.tags m2 gz 136 zStreamSchema true ((vz.set "avail_in" v).set "next_in" (.ptr ib 0)) →
        MemMutRange m1 m2 gz 136 144 → kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os)) :
    ∀ m os nv rv, Z1 m os →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := (gzZeroRegsV gz nv rv (.int .i32 f)), stack := [], mem := m, os := os } (gzZeroIterBody cfg) := by
  intro m os nv rv hz1
  obtain ⟨s0, rest, hb, hl⟩ := gzZeroIterBody_eq hjoins hgl hl0
  rw [hb, vcStmtGen_block_cons_mk, ← hl]
  obtain ⟨vals, sz, s, ib, hsat, hvs, hvk, hvi, hsz, hs, Hn⟩ := H1 m os hz1
  refine gzZero_nAssign h hjoins hgl hl0 hsat hvs hvk hsz hs (fun nb hnb => ?_)
  obtain ⟨hz2a, hmp⟩ := Hn nb hnb
  have K3 : ∀ m' os', Z2 m' os' nb →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk kk 5)
        { regs := gzZeroRegsV gz (.int .u32 nb) rv (.int .i32 0), stack := [], mem := m', os := os' }
        ((gzZeroIterList cfg).drop 2) := by
    intro m' os' hz2
    obtain ⟨vals2, vz2, ib2, hsat2, hvi2, hst2, Hs⟩ := H3 m' os' nb hz2
    refine gzZero_storeAvail hjoins hgl hl0 hst2 (fun m1 v hs1 hv hmut1 => ?_)
    obtain ⟨vals1, vz1, hsat1, hvi1, hst1, Hs1⟩ := Hs m1 v hs1 hv hmut1
    refine gzZero_storeNext h hjoins hgl hl0 hsat1 hvi1 hst1 (fun m2 hs2 hmut2 => ?_)
    have hz3 := Hs1 m2 hs2 hmut2
    obtain ⟨hpreC, Hc⟩ := H4 m2 os' nb hz3
    refine gzZero_comp h hjoins hgl hl0 C hctr hpreC (fun r m3 os3 hpo => ?_)
    obtain ⟨vz3, a, hst3, hva3, hz4⟩ := Hc r m3 os3 hpo
    refine ⟨vz3, a, hst3, hva3, ?_⟩
    obtain ⟨vx, p, hsx, hvp, hrp, Hp⟩ := H5 m3 os3 (nb - a) r hz4
    refine gzZero_pos h hjoins hgl hl0 hsx hvp hrp (fun m4 hs4 hmut4 => ?_)
    obtain ⟨vals4, sk, hsat4, hvk4, hrk, Hk⟩ := Hp m4 hs4 hmut4
    refine gzZero_skip h hjoins hgl hl0 hsat4 hvk4 hrk (fun m5 hs5 hmut5 => ?_)
    have hz5 := Hk m5 hs5 hmut5
    obtain ⟨vals5, vz5, ib5, hsat5, hvi5, hst5, HQ, HR⟩ := H6 m5 os3 (nb - a) r hz5
    refine gzZero_ret h hjoins hgl hl0 hsat5 hvi5 hst5 (fun hr => ?_) HR
    dsimp only [gzwKBlk]
    simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    exact HQ hr
  refine gzZero_first h hjoins hgl hl0 hc hsym hret hpt hva hpre hpost hsat hvi (fun hf0 => ?_)
    (fun hf => ⟨(hmp hf).1, fun rv' m' os' hpo => K3 m' os' ((hmp hf).2 rv' m' os' hpo)⟩)
  have hz2 := hz2a hf0
  subst hf0; exact K3 m os hz2

end Zlib.Proof
