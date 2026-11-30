import Zlib.Proof.Gzwrite.Comp.DirNext
import Zlib.Proof.Gzwrite.Comp.DirErr

/-! # `gz_comp`, segment 3h: one direct-mode iteration, wired (`Zlib.Proof.GzwriteCompDirIter`)

Composes `gzComp_dirHead`, `gzComp_dirWrite`, `gzComp_dirErrBlock`, `gzComp_dirAvail` and `gzComp_dirNext` into the
`HB` premise of `gzComp_dirBlock`.  The facts each segment consumes are supplied by the program-point predicate
`GzDirPt` (loop head) and the transfer obligation `GzDirStep` (one iteration). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Facts at the loop head of the direct-mode loop. -/
def GzDirPt (prog : Prog) (os0 : OSState) (gz : BlockId) (m : Mem) : Prop :=
  StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty ∧
  StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty ∧
  gz ≠ os0.errnoBlk ∧
  ∃ eblk, m.blocks os0.errnoBlk = some eblk ∧ eblk.size = 4 ∧ eblk.align = 4 ∧ eblk.perm = .rw

theorem min_put_cases {a : Nat} (hav : a < 2 ^ 32) (pv : Val)
    (hpv : (2 ^ 30 < a ∧ pv = Sem.ofIntCast .u32 (valIntNum .u32 (BitVec.ofNat 32 (2 ^ 30)))) ∨
      (a ≤ 2 ^ 30 ∧ pv = Sem.ofIntCast .u32 (valIntNum .u32 (BitVec.ofNat 32 a)))) :
    ∃ pb : BitVec 32, pv = .int .u32 pb ∧ pb.toNat = min a (2 ^ 30) := by
  rcases hpv with ⟨hlt, rfl⟩ | ⟨hle, rfl⟩
  · refine ⟨BitVec.ofNat 32 (2 ^ 30), ?_, ?_⟩
    · simp only [Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast]
      exact congrArg (Val.int IntKind.u32) (BitVec.eq_of_toNat_eq (by
        show (BitVec.ofNat 32 (BitVec.ofNat 32 (2 ^ 30)).toNat).toNat = (BitVec.ofNat 32 (2 ^ 30)).toNat
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)))
    · rw [BitVec.toNat_ofNat]; omega
  · refine ⟨BitVec.ofNat 32 a, ?_, ?_⟩
    · simp only [Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast]
      exact congrArg (Val.int IntKind.u32) (BitVec.eq_of_toNat_eq (by
        show (BitVec.ofNat 32 (BitVec.ofNat 32 a).toNat).toNat = (BitVec.ofNat 32 a).toNat
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)))
    · rw [BitVec.toNat_ofNat]; omega

/-- The obligations of one direct-mode iteration from the loop-head state `m` with `avail_in = a ≠ 0`:
the field facts after `errno = 0; state->again = 0;`, the `write` pre, the error path, and the transfer of the
loop invariant `LD` across the two stores. -/
def GzDirStep (prog : Prog) (os0 : OSState) (c2 : CallContract) (kret : Val → Mem → OSState → Prop)
    (LD : Mem → OSState → Prop) (gz : BlockId) (m : Mem) (os : OSState) (a : Nat) : Prop :=
  ∀ m1 m2, Sem.writeVal m os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m1 → MemMutRange m1 m2 gz 76 80 →
    readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "again" = some 0 →
    ∃ (vals vn : FieldVals) (fd : BitVec IntKind.i32.bits) (ib : BlockId) (xo : Nat),
      StructAt prog.tags m2 gz 0 gzStateSchema true vals ∧ vals "fd" = some (.int .i32 fd) ∧
      StructAt prog.tags m2 gz 136 zStreamSchema true vn ∧ vn "next_in" = some (.ptr ib (Int64.ofNat xo)) ∧
      ∀ pb : BitVec 32, pb.toNat = min a (2 ^ 30) →
        let args := [.int .i32 fd, .ptr ib (Int64.ofNat xo), .int .u64 (BitVec.ofInt 64 (pb.toNat : Int))]
        WritePre m2 os args ∧
        -- error path (`writ = -1`)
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
        -- normal path (`writ = k`)
        (∀ m3 os3 (k : Nat), WritePost m2 os args (.int .i64 (BitVec.ofNat 64 k)) m3 os3 → k ≤ pb.toNat →
          ∃ (vn3 : FieldVals) (iblk : Block), StructAt prog.tags m3 gz 136 zStreamSchema true vn3 ∧
            vn3 "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧ vn3 "next_in" = some (.ptr ib (Int64.ofNat xo)) ∧
            m3.blocks ib = some iblk ∧ xo + k ≤ iblk.size ∧ ib ≠ gz ∧
            ∀ (wb : BitVec 32) m4 m5, wb.toInt = (k : Int) →
              StructAt prog.tags m4 gz 136 zStreamSchema true
                (vn3.set "avail_in" (.int .u32 (BitVec.ofNat 32 a - BitVec.ofInt 32 wb.toInt))) →
              MemMutRange m3 m4 gz 144 148 →
              StructAt prog.tags m5 gz 136 zStreamSchema true
                ((vn3.set "avail_in" (.int .u32 (BitVec.ofNat 32 a - BitVec.ofInt 32 wb.toInt))).set "next_in"
                  (.ptr ib (Int64.ofNat (xo + k)))) →
              MemMutRange m4 m5 gz 136 144 →
              ∃ a', LD m5 os3 ∧ readNatField? prog.tags m5 (.ptr gz 136) "z_stream_s" "avail_in" = some a' ∧ a' < a)

theorem gzComp_dirIter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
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
    {kk : ContPost} {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    (HP : ∀ m os, LD gz flush mm osm m os → GzDirPt prog os0 gz m)
    (HS : ∀ m os a, LD gz flush mm osm m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      GzDirStep prog os0 c2 kk.onReturn (LD gz flush mm osm) gz m os a) :
    ∀ m os put writ a, LD gz flush mm osm m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      ∀ kb : ContPost, kb.onReturn = kk.onReturn →
      (∀ m' os' put' writ' a', LD gz flush mm osm m' os' →
        readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' < a →
        kb.normal { regs := gzCompRegsV gz flush put' .undef writ' .undef, stack := [], mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kb
        { regs := gzCompRegsV gz flush put .undef writ .undef, stack := [], mem := m, os := os } (gzCompDirBody cfg) := by
  intro m os put writ a hli hav ha0 kb hkb hnorm
  obtain ⟨hsat, hst, hne, eblk, heb, hesz, heal, herw⟩ := HP m os hli
  have hav_lt := readNatField?_u32_lt (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hav
  refine gzComp_dirHead h hjoins hl0 hsat hst hav heb hesz heal herw hne (fun m1 hm1 m2 hmut2 hr2 pv hpv => ?_)
  obtain ⟨pb, rfl, hpbv⟩ := min_put_cases hav_lt pv hpv
  obtain ⟨vals, vn, fd, ib, xo, hsat2, hvfd, hstv2, hvn2, Hpb⟩ := HS m os a hli hav ha0 m1 m2 hm1 hmut2 hr2
  obtain ⟨hwp, Herr, Hok⟩ := Hpb pb hpbv
  have hpb30 : pb.toNat ≤ 2 ^ 30 := by rw [hpbv]; exact Nat.min_le_right _ _
  refine gzComp_dirWrite h hjoins hl0 hc hsym hret hpt hva hpre hpost hpb30 hsat2 hvfd hstv2 hvn2 hwp
    (fun m3 os3 hpo kk' hkk' wb _ => ?_) (fun m3 os3 k hpo hk wb hwb => ?_)
  · obtain ⟨hsat3, e, hblk3, hrd3, H3⟩ := Herr m3 os3 hpo
    refine gzComp_dirErrBlock h hjoins hl0 hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3 hpt3 hva3 hpre3 hpost3
      hsat3 hblk3 hrd3 (fun m4 hm4 => ?_)
    obtain ⟨a1, a2, a3, a4⟩ := H3 m4 hm4
    refine ⟨a1, a2, a3, fun sb m' os' hpo' => ?_⟩
    obtain ⟨b1, b2⟩ := a4 sb m' os' hpo'
    refine ⟨b1, fun rv2 m'' os'' hp2 => ?_⟩
    rw [hkk']; show kb.onReturn _ m'' os''; rw [hkb]; exact b2 rv2 m'' os'' hp2
  · obtain ⟨vn3, iblk, hst3, hva3, hvn3, hib3, hle3, hneib, Hst⟩ := Hok m3 os3 k hpo hk
    refine gzComp_dirAvail h hjoins hl0 hst3 hva3 (fun m4 hs4 hmut4 => ?_)
    have hvn4 : (vn3.set "avail_in" (.int .u32 (BitVec.ofNat 32 a - BitVec.ofInt 32 wb.toInt))) "next_in" =
        some (.ptr ib (Int64.ofNat xo)) := by
      rw [FieldVals.set_ne vn3 _ (by decide : ("next_in" : String) ≠ "avail_in")]; exact hvn3
    have hib4 : m4.blocks ib = some iblk := by rw [hmut4.2.1 ib hneib]; exact hib3
    refine gzComp_dirNext hjoins hl0 hs4 hvn4 hib4 hle3 hwb (fun m5 hs5 hmut5 => ?_)
    obtain ⟨a', hli', hav', hlt⟩ := Hst wb m4 m5 hwb hs4 hmut4 hs5 hmut5
    dsimp only [gzwKBlk]
    simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    exact hnorm m5 os3 _ _ a' hli' hav' hlt

end Zlib.Proof
