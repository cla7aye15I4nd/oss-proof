import Zlib.Proof.Gzwrite.Comp.PendTail
import Zlib.Proof.Gzwrite.Comp.DirIter

/-! # `gz_comp`, segment 5i: one pending-output iteration, wired (`Zlib.Proof.GzwriteCompPendIter`)

Composes `gzComp_pendHead`, `gzComp_pendWrite`, the error block (`gzComp_dirErrBlock` through
`gzCompPendErrBlock_eq`) and `gzComp_pendNext` into the `HB` premise of `gzComp_pendBlock`, from the loop-head
predicate `GzPendHead` and the transfer obligation `GzPendStep`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Facts at the head of the pending-output loop beyond `GzPendPt`. -/
def GzPendHead (prog : Prog) (os0 : OSState) (gz : BlockId) (m : Mem) (o1 o2 : Nat) : Prop :=
  StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty ∧ gz ≠ os0.errnoBlk ∧
  (∃ eblk, m.blocks os0.errnoBlk = some eblk ∧ eblk.size = 4 ∧ eblk.align = 4 ∧ eblk.perm = .rw) ∧
  ∃ (vz vx : FieldVals) (ob : BlockId) (blk : Block),
    StructAt prog.tags m gz 136 zStreamSchema true vz ∧ vz "next_out" = some (.ptr ob (Int64.ofNat o1)) ∧
    StructAt prog.tags m gz 0 gzFileSchema true vx ∧ vx "next" = some (.ptr ob (Int64.ofNat o2)) ∧
    m.blocks ob = some blk ∧ o1 ≤ blk.size ∧ o2 ≤ blk.size ∧ ob ≠ gz ∧ ob ≠ os0.errnoBlk

/-- Obligations of one pending-output iteration (`put = min(o1 - o2, 2^30)`, buffer `ob`). -/
def GzPendStep (prog : Prog) (os0 : OSState) (c2 : CallContract) (kret : Val → Mem → OSState → Prop)
    (LP : Mem → OSState → Prop) (gz : BlockId) (m : Mem) (os : OSState) (ob : BlockId) (o1 o2 : Nat) : Prop :=
  ∀ m2, (∃ m1, Sem.writeVal m os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m1 ∧ MemMutRange m1 m2 gz 76 80) →
    readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "again" = some 0 →
    ∃ (vals vx : FieldVals) (fd : BitVec IntKind.i32.bits),
      StructAt prog.tags m2 gz 0 gzStateSchema true vals ∧ vals "fd" = some (.int .i32 fd) ∧
      StructAt prog.tags m2 gz 0 gzFileSchema true vx ∧ vx "next" = some (.ptr ob (Int64.ofNat o2)) ∧
      ∀ pb : BitVec 32, pb.toNat = min (o1 - o2) (2 ^ 30) →
        let args := [.int .i32 fd, .ptr ob (Int64.ofNat o2), .int .u64 (BitVec.ofInt 64 (pb.toNat : Int))]
        WritePre m2 os args ∧
        (∀ m3 os3, WritePost m2 os args (.int .i64 (BitVec.ofInt 64 (-1))) m3 os3 →
          StructAt prog.tags m3 gz 0 gzStateSchema true FieldVals.empty ∧
          ∃ e : BitVec 32, (m3.blocks os0.errnoBlk).isSome = true ∧
            Sem.readVal prog.tags m3 os0.errnoBlk 0 (.int .i32) = some (.int .i32 e) ∧
            ∀ m4, ((¬ e.toInt = 35 ∧ m4 = m3) ∨ (e.toInt = 35 ∧ MemMutRange m3 m4 gz 76 80 ∧
                readIntField? prog.tags m4 (.ptr gz 0) "gz_state" "again" = some 1)) →
              (m4.blocks os0.errnoBlk).isSome = true ∧
              Sem.readVal prog.tags m4 os0.errnoBlk 0 (.int .i32) = some (.int .i32 e) ∧
              (∀ old, os3.strerrorBlk = some old → ∃ sblk, m4.blocks old = some sblk ∧ sblk.kind ≠ .stack) ∧
              ∀ sb m' os', StrerrorPost m4 os3 [.int .i32 e] (.ptr sb 0) m' os' →
                c2.pre m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
                ∀ rv2 m'' os'', c2.post m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
                  kret (.int .i32 (BitVec.ofInt 32 (-1))) m'' os'') ∧
        (∀ m3 os3 (k : Nat), WritePost m2 os args (.int .i64 (BitVec.ofNat 64 k)) m3 os3 → k ≤ pb.toNat →
          ∃ (vx3 : FieldVals) (oblk : Block), StructAt prog.tags m3 gz 0 gzFileSchema true vx3 ∧
            vx3 "next" = some (.ptr ob (Int64.ofNat o2)) ∧ m3.blocks ob = some oblk ∧ o2 + k ≤ oblk.size ∧
            ∀ m5, StructAt prog.tags m5 gz 0 gzFileSchema true (vx3.set "next" (.ptr ob (Int64.ofNat (o2 + k)))) →
              MemMutRange m3 m5 gz 8 16 →
              ∃ o1' o2', LP m5 os3 ∧ GzPendPt prog.tags m5 gz o1' o2' ∧ o1' - o2' < o1 - o2)

theorem gzComp_pendIter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A0 A1 A2 : LoopAnn} (hl0 : cfg.loops 0 = some A0) (hl1 : cfg.loops 1 = some A1) (hl2 : cfg.loops 2 = some A2)
    {contracts : ContractEnv} {c c2 c3 : CallContract}
    (hc : contracts "write" = some c) (hsym : c.sym = "write") (hret : c.retTy = .int .i64)
    (hpt : c.paramTys = [.int .i32, .ptr (.const_ .void), .int .u64]) (hva : c.variadic = false)
    (hpre : c.pre = WritePre) (hpost : c.post = WritePost)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : c3.pre = StrerrorPre) (hpost3 : c3.post = StrerrorPost)
    {LP : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    {K : ContPost} {gz : BlockId} {flush r : BitVec 32} {mm : Mem} {osm : OSState} {hv : Val}
    (HP : ∀ m os o1 o2, LP gz flush mm osm m os → GzPendPt prog.tags m gz o1 o2 → GzPendHead prog os0 gz m o1 o2)
    (HS : ∀ m os o1 o2 ob, LP gz flush mm osm m os → GzPendHead prog os0 gz m o1 o2 →
      (∃ vx, StructAt prog.tags m gz 0 gzFileSchema true vx ∧ vx "next" = some (.ptr ob (Int64.ofNat o2))) → o2 < o1 →
      GzPendStep prog os0 c2 K.onReturn (LP gz flush mm osm) gz m os ob o1 o2) :
    ∀ m os put writ o1 o2, LP gz flush mm osm m os → GzPendPt prog.tags m gz o1 o2 → o2 < o1 →
      ∀ kb : ContPost, kb.onReturn = K.onReturn →
      (∀ m' os' put' writ' o1' o2', LP gz flush mm osm m' os' → GzPendPt prog.tags m' gz o1' o2' →
        o1' - o2' < o1 - o2 →
        kb.normal { regs := (gzCompRegsV gz flush put' hv writ' (.int .i32 r)), stack := [], mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kb
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os }
        (gzCompPendBody cfg) := by
  intro m os put writ o1 o2 hli hpp hlt kb hkb hnorm
  have hhd := HP m os o1 o2 hli hpp
  obtain ⟨hsat, hne, ⟨eblk, heb, hesz, heal, herw⟩, vz, vx, ob, blk, hsz, hvz, hsx, hvx, hb, h1, h2, hobg, hobe⟩ := hhd
  have HS' := HS m os o1 o2 ob hli (HP m os o1 o2 hli hpp) ⟨vx, hsx, hvx⟩ hlt
  refine gzComp_pendHead h hjoins hgl hl1 hl2 hsat hsz hvz hsx hvx hb h1 h2 hobg hobe hlt heb hesz heal herw hne
    (fun m2 hm2 hag pb hpb => ?_)
  obtain ⟨vals, vx2, fd, hsat2, hvfd, hsx2, hvx2, Hpb⟩ := HS' m2 hm2 hag
  obtain ⟨hwp, Herr, Hok⟩ := Hpb pb hpb
  have hpb30 : pb.toNat ≤ 2 ^ 30 := by rw [hpb]; exact Nat.min_le_right _ _
  refine gzComp_pendWrite h hjoins hgl hl1 hl2 hc hsym hret hpt hva hpre hpost hpb30 hsat2 hvfd hsx2 hvx2 hwp
    (fun m3 os3 hpo kk' hkk' wb _ => ?_) (fun m3 os3 k hpo hk wb hwb => ?_)
  · obtain ⟨hsat3, e, hblk3, hrd3, H3⟩ := Herr m3 os3 hpo
    rw [gzCompPendErrBlock_eq hjoins hgl hl0 hl1 hl2]
    refine gzComp_dirErrBlock h hjoins hl0 hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3 hpt3 hva3 hpre3 hpost3
      hsat3 hblk3 hrd3 (fun m4 hm4 => ?_)
    obtain ⟨a1, a2, a3, a4⟩ := H3 m4 hm4
    refine ⟨a1, a2, a3, fun sb m' os' hpo' => ?_⟩
    obtain ⟨b1, b2⟩ := a4 sb m' os' hpo'
    refine ⟨b1, fun rv2 m'' os'' hp2 => ?_⟩
    rw [hkk']; show kb.onReturn _ m'' os''; rw [hkb]; exact b2 rv2 m'' os'' hp2
  · obtain ⟨vx3, oblk, hsx3, hvx3, hob3, hle3, Hst⟩ := Hok m3 os3 k hpo hk
    refine gzComp_pendNext h hjoins hgl hl1 hl2 hsx3 hvx3 hob3 hle3 hwb (fun m5 hs5 hmut5 => ?_)
    obtain ⟨o1', o2', hli', hpp', hdec⟩ := Hst m5 hs5 hmut5
    dsimp only [gzwKBlk]
    simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    exact hnorm m5 os3 _ _ o1' o2' hli' hpp' hdec

end Zlib.Proof
