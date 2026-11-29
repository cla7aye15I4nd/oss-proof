import Zlib.Proof.InflateMainTailI
import Zlib.Proof.InflateMainG33
import Zlib.Proof.InflateMainProChain

/-!
# `Zlib.Proof.InflateMainG33W` — the tail state after `updatewindow` allocated the window

`IfPostQW ctx rv iw' mF m os`: the facts the tail statements need (the `IfTailI` interface) at the
new witness `iw'` (same state block, `win? = some wb`), together with the relation of `m` to the
memory `mF` before the tail (only the stream / state blocks change).  `ifTailI_postQW` is its
`IfTailI` instance.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- The scalar `inflate_state` reads of the tail. -/
structure IfRdF (ctx : IfCtx) (m : Mem) : Prop where
  ck : ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) = some (.int .u64 bv)
  tot : ∃ t, readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t
  wrap : ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 16) (.int .i32) = some (.int .i32 bv)
  flags : ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 28) (.int .i32) = some (.int .i32 bv)
  bits : ∃ bv : BitVec 32, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
      some (.int .u32 bv) ∧ bv.toNat ≤ 39
  last : ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 12) (.int .i32) = some (.int .i32 bv)
  mode : ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 8)
      (.typedef "inflate_mode" (.int .u32)) = some (.int .u32 bv)

theorem IfRdF.congr {ctx : IfCtx} {m m' : Mem} (h : IfRdF ctx m)
    (he : m'.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid) : IfRdF ctx m' := by
  have R : ∀ {off : Int64} {ty : CTy}, Sem.readVal ctx.prog.tags m' ctx.iw.stBid off ty =
      Sem.readVal ctx.prog.tags m ctx.iw.stBid off ty := fun {_ _} => readVal_of_blocks_eq he
  obtain ⟨⟨a, ha⟩, ⟨t, ht⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd, hd'⟩, ⟨e, he'⟩, ⟨f, hf⟩⟩ := h
  exact ⟨⟨a, R.trans ha⟩, ⟨t, (readNatField?_congr_block _ he).trans ht⟩, ⟨b, R.trans hb⟩,
    ⟨c, R.trans hc⟩, ⟨d, R.trans hd, hd'⟩, ⟨e, R.trans he'⟩, ⟨f, R.trans hf⟩⟩

private theorem ifw_rv_pres {ctx : IfCtx} {m m' : Mem} {lo hi : Nat} {off : Nat} {ty : CTy}
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi) (hstm : StBlockMeta m ctx.iw.stBid)
    (hsz : sizeofTy ctx.prog.tags ty ≤ 8) (hoff : off + 8 ≤ 8328)
    (hd : hi ≤ off ∨ off + sizeofTy ctx.prog.tags ty ≤ lo) :
    Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat off) ty =
      Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat off) ty := by
  obtain ⟨stblk, hstb, _, _, hss, _⟩ := hstm
  have ho : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt (by omega)
  exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
    (by rw [ho]; omega) (by rw [ho]; omega)

theorem IfRdF.mut {ctx : IfCtx} {m m' : Mem} {lo hi : Nat} (h : IfRdF ctx m)
    (hstm : StBlockMeta m ctx.iw.stBid)
    (hmut : MemMutRange m m' ctx.iw.stBid lo hi) (hlo : 40 ≤ lo) (hhi : hi ≤ 56)
    (hck : ∃ c, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c)
    (htot : ∃ t, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t) :
    IfRdF ctx m' := by
  have s4 : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  have s4u : sizeofTy ctx.prog.tags (.int .u32) = 4 := sizeofTy_int _ _
  have s4m : sizeofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  obtain ⟨_, _, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd, hd'⟩, ⟨e, he'⟩, ⟨f, hf⟩⟩ := h
  obtain ⟨cv, hcv⟩ := hck
  have r := readField?_state_eq (ctx := ctx) (m := m') (fld := "check")
  have hck' : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 40) (.int .u64) =
      some (.int .u64 (BitVec.ofNat 64 cv)) := ifh_nat_rv (k := .u64) r rfl rfl hcv
  refine ⟨⟨_, hck'⟩, htot, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_, hd'⟩, ⟨e, ?_⟩, ⟨f, ?_⟩⟩
  · rw [ifw_rv_pres hmut hstm (by rw [s4]; omega) (by omega) (Or.inr (by rw [s4]; omega))]; exact hb
  · rw [ifw_rv_pres hmut hstm (by rw [s4]; omega) (by omega) (Or.inr (by rw [s4]; omega))]; exact hc
  · rw [ifw_rv_pres hmut hstm (by rw [s4u]; omega) (by omega) (Or.inl (by omega))]; exact hd
  · rw [ifw_rv_pres hmut hstm (by rw [s4]; omega) (by omega) (Or.inr (by rw [s4]; omega))]; exact he'
  · rw [ifw_rv_pres hmut hstm (by rw [s4m]; omega) (by omega) (Or.inr (by rw [s4m]; omega))]; exact hf

theorem ifw_lib_mut {ctx : IfCtx} {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat}
    (hlib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os) (hmut : MemMutRange m m' b lo hi)
    (hb0 : (ctx.m0.blocks b).isNone = true) (herr : b ≠ ctx.os0.errnoBlk) :
    LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os := by
  have hee : os.errnoBlk = ctx.os0.errnoBlk := hlib.2.2.errnoBlkEq
  refine LibGlobalsOk.of_framePreserved (modSet := fun x => x = b) hlib
    ⟨fun x _ hne => hmut.2.1 x hne, fun x blk hn hs hne => by rw [hmut.2.1 x hne, hn] at hs; cases hs⟩
    (fun x hx _ he => by
      rw [he] at hx
      cases h0 : ctx.m0.blocks b with
      | none => rw [h0] at hx; cases hx
      | some _ => rw [h0] at hb0; cases hb0) rfl ?_
  obtain ⟨eblk, heb, rest⟩ := hlib.2.2.errnoValid
  exact ⟨eblk, (hmut.2.1 _ (by rw [hee]; exact Ne.symm herr)).trans heb, rest⟩

/-- The tail state at the new witness, relative to the memory `mF` before the tail. -/
structure IfPostQW (ctx : IfCtx) (rv : IfRegs) (iw' : InflateWitness) (mF m : Mem) (os : OSState) :
    Prop where
  os_eq : os = ctx.osIn
  lib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os
  sbb : ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧ 0 ≤ ctx.soff.toInt ∧
      ctx.soff.toInt.toNat + 112 ≤ sblk.size
  sbal : ∃ sblk, m.blocks ctx.sb = some sblk ∧ Mem.isAligned sblk ctx.soff 8 = true
  stm : StBlockMeta m ctx.iw.stBid
  rd : IfRdF ctx m
  rno : readField? ctx.prog.tags m ctx.strm "z_stream_s" "next_out" = some rv.put
  ob : IfOutBuf ctx m rv.left rv.put
  acc : StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
      StreamAccumulatorsInit ctx.prog.tags m ctx.strm
  nb : mF.nextBlock ≤ m.nextBlock
  rest : ∀ b, (mF.blocks b).isSome = true → b ≠ ctx.sb → b ≠ ctx.iw.stBid → m.blocks b = mF.blocks b

private theorem ifw_rdN {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readNatField? ctx.prog.tags m' p t f = readNatField? ctx.prog.tags m p t f := by
  unfold readNatField?; rw [h]

private theorem ifw_rdI {ctx : IfCtx} {m m' : Mem} {p : Val} {t f : String}
    (h : readField? ctx.prog.tags m' p t f = readField? ctx.prog.tags m p t f) :
    readIntField? ctx.prog.tags m' p t f = readIntField? ctx.prog.tags m p t f := by
  unfold readIntField?; rw [h]

theorem IfPostQW.step_ro {ctx : IfCtx} {rv : IfRegs} {iw' : InflateWitness} {mF m m' : Mem} {os : OSState}
    (hq : IfPostQW ctx rv iw' mF m os) (hro : ROExt m m') : IfPostQW ctx rv iw' mF m' os := by
  have hpres : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b := by
    intro b hs; rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro.2.1 b (mem_lt_nextBlock hb)
  obtain ⟨sblk, hsb, _⟩ := hq.sbb
  have hsbE : m'.blocks ctx.sb = m.blocks ctx.sb := hpres _ (by rw [hsb]; rfl)
  obtain ⟨stblk, hstb, _⟩ := hq.stm
  have hstE : m'.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid := hpres _ (by rw [hstb]; rfl)
  have R : ∀ f, readField? ctx.prog.tags m' ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsbE
  refine ⟨hq.os_eq, hq.lib.roExt hro, ?_, (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_eq hsbE)).2 hq.sbal,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_eq hstE)).1 hq.stm, hq.rd.congr hstE,
    (R _).trans hq.rno, IfOutBuf.congr hq.ob (fun b _ hs => hpres b hs), ?_,
    Nat.le_trans hq.nb hro.1, fun b hs h1 h2 => ?_⟩
  · obtain ⟨sblk, hsb, h1, h2, h3⟩ := hq.sbb
    exact ⟨sblk, hsbE.trans hsb, h1, h2, h3⟩
  · intro h0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hq.acc h0
    exact ⟨⟨a, (ifw_rdN (R _)).trans ha⟩, ⟨b, (ifw_rdN (R _)).trans hb⟩,
      ⟨c, (ifw_rdN (R _)).trans hc⟩, ⟨d, (ifw_rdI (R _)).trans hd⟩⟩
  · have he := hq.rest b hs h1 h2
    exact (hpres b (by rw [he]; exact hs)).trans he

theorem IfPostQW.step_st {ctx : IfCtx} {rv : IfRegs} {iw' : InflateWitness} {mF m m' : Mem} {os : OSState}
    {lo hi : Nat}
    (hq : IfPostQW ctx rv iw' mF m os) (hmut : MemMutRange m m' ctx.iw.stBid lo hi)
    (hlo : 40 ≤ lo) (hhi : hi ≤ 56)
    (hck : ∃ c, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c)
    (htot : ∃ t, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t) :
    IfPostQW ctx rv iw' mF m' os := by
  have hsbE : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ ctx.sb_ne_st
  have R : ∀ f, readField? ctx.prog.tags m' ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsbE
  have hst0 := ctx.hfresh _ ctx.st_mem_owned
  refine ⟨hq.os_eq, ifw_lib_mut hq.lib hmut hst0.1 hst0.2, ?_,
    (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_eq hsbE)).2 hq.sbal,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_mut hmut)).1 hq.stm,
    hq.rd.mut hq.stm hmut hlo hhi hck htot, (R _).trans hq.rno,
    IfOutBuf.congr hq.ob (fun b hfb _ => hmut.2.1 b (fun h => hfb.1 (h ▸ ctx.st_mem_owned))), ?_,
    Nat.le_trans hq.nb hmut.1, fun b hs h1 h2 => (hmut.2.1 b h2).trans (hq.rest b hs h1 h2)⟩
  · obtain ⟨sblk, hsb, h1, h2, h3⟩ := hq.sbb
    exact ⟨sblk, hsbE.trans hsb, h1, h2, h3⟩
  · intro h0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hq.acc h0
    exact ⟨⟨a, (ifw_rdN (R _)).trans ha⟩, ⟨b, (ifw_rdN (R _)).trans hb⟩,
      ⟨c, (ifw_rdN (R _)).trans hc⟩, ⟨d, (ifw_rdI (R _)).trans hd⟩⟩

theorem IfPostQW.step_sbHi {ctx : IfCtx} {rv : IfRegs} {iw' : InflateWitness} {mF m m' : Mem} {os : OSState}
    {lo hi : Nat}
    (hq : IfPostQW ctx rv iw' mF m os) (hmut : MemMutRange m m' ctx.sb lo hi)
    (hlo : ctx.soff.toInt.toNat + 88 ≤ lo) (_hhi : hi ≤ ctx.soff.toInt.toNat + 112)
    (hacc : StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
      StreamAccumulatorsInit ctx.prog.tags m' ctx.strm) :
    IfPostQW ctx rv iw' mF m' os := by
  have hstE : m'.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid := hmut.2.1 _ (Ne.symm ctx.sb_ne_st)
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := hq.sbb
  have h8p : sizeofTy ctx.prog.tags (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 8 :=
    sizeofTy_ptr _ _
  have Rno := ctx.strm_field_pres (fld := "next_out")
    (fd := ⟨"next_out", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩) hsb h0 hsize hmut
    (by rw [h8p]; decide) (Or.inr (by dsimp only; rw [h8p]; omega))
  refine ⟨hq.os_eq, ifw_lib_mut hq.lib hmut ctx.hsb_m0 ctx.hsb_err, ?_,
    (ifq_meta_tr (b := ctx.sb) (o := ctx.soff) (ifq_hp_mut hmut)).2 hq.sbal,
    (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_eq hstE)).1 hq.stm, hq.rd.congr hstE,
    Rno.trans hq.rno,
    IfOutBuf.congr hq.ob (fun b hfb _ => hmut.2.1 b hfb.2.1), hacc,
    Nat.le_trans hq.nb hmut.1, fun b hs h1 h2 => (hmut.2.1 b h1).trans (hq.rest b hs h1 h2)⟩
  obtain ⟨sblk', hsb', ⟨e1, e2, e3, e4, e5⟩, _⟩ := hmut.2.2 sblk hsb
  exact ⟨sblk', hsb', e3.trans hsp, h0, by rw [e1]; exact hsize⟩

/-- `IfPostQW` satisfies the tail interface. -/
theorem ifTailI_postQW (ctx : IfCtx) (rv : IfRegs) (iw' : InflateWitness) (mF : Mem) (os : OSState) :
    IfTailI ctx rv os (fun m => IfPostQW ctx rv iw' mF m os) where
  os_eq hq := hq.os_eq
  lib hq := hq.lib
  sbb hq := hq.sbb
  sbal hq := hq.sbal
  stm hq := hq.stm
  rdck hq := hq.rd.ck
  rdtot hq := hq.rd.tot
  rdwrap hq := hq.rd.wrap
  rdflags hq := hq.rd.flags
  rdbits hq := hq.rd.bits
  rdlast hq := hq.rd.last
  rdmode hq := hq.rd.mode
  rno hq := hq.rno
  ob hq := hq.ob
  acc hq := hq.acc
  ro hq hro := hq.step_ro hro
  st hq hmut hlo hhi hck htot := hq.step_st hmut hlo hhi hck htot
  sbHi hq hmut hlo hhi hacc := hq.step_sbHi hmut hlo hhi hacc

/-! ### Entry: the tail state at `mF` after the window allocation and the totals writes -/

private theorem ifw_rv_nat {ctx : IfCtx} {m : Mem} {fld : String} {fd : FieldDesc} {k : IntKind} {n : Nat}
    (hf : inflateStateSchema.field? fld = some fd) (hty : fd.ty.unqual = .int k) (hs : k.signed = false)
    (h : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld = some n) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat fd.off) fd.ty = some (.int k (BitVec.ofNat k.bits n)) :=
  ifh_nat_rv (readField?_state_eq (ctx := ctx) (m := m) hf) hty hs h

private theorem ifw_rv_int {ctx : IfCtx} {m : Mem} {fld : String} {fd : FieldDesc} {w : Int}
    (hf : inflateStateSchema.field? fld = some fd) (hty : fd.ty = .int .i32)
    (h : readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld = some w) :
    ∃ bv, Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat fd.off) (.int .i32) = some (.int .i32 bv) := by
  unfold readIntField? at h
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) hf, hty] at h
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat fd.off) (.int .i32) with
  | none => rw [hv] at h; simp at h
  | some v => obtain ⟨bv, rfl⟩ := readVal_int_shape hv; exact ⟨bv, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The scalar reads from an invariant at a witness with the same state block. -/
theorem ifw_rd_of_inv {ctx : IfCtx} {m : Mem} {iw' : InflateWitness}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm iw') (hst : iw'.stBid = ctx.iw.stBid) :
    IfRdF ctx m := by
  have h1 := hinv; have h2 := hinv; have h3 := hinv; have h4 := hinv; have h5 := hinv; have h6 := hinv
  rcases h1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨c, hc⟩, ⟨t, ht⟩, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, _, _, _, ⟨w, hw, _⟩, _⟩
  rcases h3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨f, hf⟩, _⟩
  rcases h4 with ⟨_, _, _, _, _, _, _, _, ⟨l, hl⟩, _⟩
  rcases h5 with ⟨_, _, _, _, _, _, _, ⟨md, hmd, _⟩, _⟩
  rcases h6 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, bi, _, _, _, _, _, _, _, _, _, _, _, _, _, hbi, hbile, _⟩, _⟩
  rw [hst] at hc ht hw hf hl hmd hbi
  refine ⟨⟨_, ifw_rv_nat (fld := "check") (fd := ⟨"check", 40, .int .u64, 8, 8⟩) (k := .u64)
      (by zlib_schema_field_tac) rfl rfl hc⟩, ⟨t, ht⟩,
    ifw_rv_int (fld := "wrap") (fd := ⟨"wrap", 16, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl hw,
    ifw_rv_int (fld := "flags") (fd := ⟨"flags", 28, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl hf,
    ⟨_, ifw_rv_nat (fld := "bits") (fd := ⟨"bits", 104, .int .u32, 4, 4⟩) (k := .u32)
      (by zlib_schema_field_tac) rfl rfl hbi, ?_⟩,
    ifw_rv_int (fld := "last") (fd := ⟨"last", 12, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl hl,
    ⟨_, ifw_rv_nat (fld := "mode") (fd := ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩) (k := .u32)
      (by zlib_schema_field_tac) rfl rfl hmd⟩⟩
  show (BitVec.ofNat 32 bi).toNat ≤ 39
  rw [BitVec.toNat_ofNat]; omega

private theorem ifw_strm_nat {ctx : IfCtx} {m : Mem} {fld : String} {fd : FieldDesc} {a : BitVec 64}
    (hf : zStreamSchema.field? fld = some fd) (hty : fd.ty = .typedef "uLong" (.int .u64))
    (h : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + fd.off)) (.typedef "uLong" (.int .u64)) =
      some (.int .u64 a)) :
    readNatField? ctx.prog.tags m ctx.strm "z_stream_s" fld = some a.toNat := by
  unfold readNatField?
  rw [readField?_strm_eq (ctx := ctx) hf, hty, h]
  rfl

/-- `IfPostQW` at `mF` from the `IfG33Alloc` premises. -/
theorem ifw_entry {ctx : IfCtx} {s : SymState} {rv : IfRegs}
    {m' m1 m2 mF : Mem} {os' : OSState} {iw' : InflateWitness}
    (q0 : IfPostQ ctx rv s.mem s.os)
    (hpo : FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os')
    (hw : ctx.iw.win? = none) (hst : iw'.stBid = ctx.iw.stBid)
    (hinvw : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm iw')
    (h1 : MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8))
    (h2 : MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8))
    (h3 : MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8))
    (hr1 : ∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 a))
    (hr2 : ∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 a))
    (hr3 : ∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) :
    IfPostQW ctx rv iw' mF mF os' := by
  obtain ⟨⟨hos', hlib', _⟩, sb2, soff2, iw2, mb, alloced, hhd2, hiw2, heff, hmb, _⟩ := hpo
  have h2' : Val.ptr ctx.sb ctx.soff = .ptr sb2 soff2 := Option.some.inj hhd2
  cases h2'
  have e2 : iw2 = ctx.iw := InflateStateInv.wit_eq hiw2 q0.inv
  subst e2
  subst hos'
  have hnmb : ∀ b, ¬ mb b := fun b h => by rw [hw] at hmb; exact absurd (hmb b h) (by simp)
  have hun : ∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → m'.blocks b = s.mem.blocks b := by
    intro b hs hne
    refine heff.2.2.1 b hs (fun ht => hne ?_) (hnmb b) id
    rcases ht with ⟨r, hr, hrb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact hrb.symm
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := ifq_sb_bounds q0.frame
  have hsbE : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hun _ (by rw [hsb]; rfl) ctx.sb_ne_st
  have hst0 := ctx.hfresh _ ctx.st_mem_owned
  -- block facts through the three writes
  have e1 : m1.blocks ctx.iw.stBid = m'.blocks ctx.iw.stBid := h1.2.1 _ (Ne.symm ctx.sb_ne_st)
  have e2 : m2.blocks ctx.iw.stBid = m1.blocks ctx.iw.stBid := h2.2.1 _ (Ne.symm ctx.sb_ne_st)
  have f3 : mF.blocks ctx.sb = m2.blocks ctx.sb := h3.2.1 _ ctx.sb_ne_st
  have hstm' : StBlockMeta m' ctx.iw.stBid := StBlockMeta.of_localEffect q0.stm heff id
  have hstm2 : StBlockMeta m2 ctx.iw.stBid := by
    obtain ⟨blk, hb, r⟩ := hstm'; exact ⟨blk, e2.trans (e1.trans hb), r⟩
  have hrd2 : IfRdF ctx m2 := (ifw_rd_of_inv hinvw hst).congr (e2.trans e1)
  -- the stream block at mF
  have h8u : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have h8p : sizeofTy ctx.prog.tags (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 8 :=
    sizeofTy_ptr _ _
  have h4i : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  have hsb' : m'.blocks ctx.sb = some sblk := hsbE.trans hsb
  obtain ⟨sb1k, hsb1, ⟨a1, a2, a3, a4, a5⟩, _⟩ := h1.2.2 sblk hsb'
  have hsize1 : ctx.soff.toInt.toNat + 112 ≤ sb1k.size := by rw [a1]; exact hsize
  obtain ⟨sb2k, hsb2, ⟨b1, b2, b3, b4, b5⟩, _⟩ := h2.2.2 sb1k hsb1
  have hsize2 : ctx.soff.toInt.toNat + 112 ≤ sb2k.size := by rw [b1]; exact hsize1
  have P1 : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd →
      fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 112 →
      (fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 16 ∨ 48 ≤ fd.off ∨
        (24 ≤ fd.off ∧ fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 40)) →
      readField? ctx.prog.tags mF ctx.strm "z_stream_s" fld =
        readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld := by
    intro fld fd hf hfit hd
    exact (readField?_congr_block _ f3).trans ((ctx.strm_field_pres hsb1 h0 hsize1 h2 hfit (by omega) hf).trans
      (ctx.strm_field_pres hsb' h0 hsize h1 hfit (by omega) hf))
  have Rno := P1 "next_out" ⟨"next_out", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
    (by zlib_schema_field_tac) (by dsimp only; rw [h8p]; omega) (Or.inr (Or.inr ⟨by decide, by dsimp only; rw [h8p]; omega⟩))
  have Rad := P1 "adler" ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩
    (by zlib_schema_field_tac) (by dsimp only; rw [h8u]; omega) (Or.inr (Or.inl (by decide)))
  have Rdt := P1 "data_type" ⟨"data_type", 88, .int .i32, 4, 4⟩
    (by zlib_schema_field_tac) (by dsimp only; rw [h4i]; omega) (Or.inr (Or.inl (by decide)))
  have hfor : ∀ b, ctx.Foreign b → (s.mem.blocks b).isSome = true → mF.blocks b = s.mem.blocks b := by
    intro b hfb hs
    have hne : b ≠ ctx.iw.stBid := fun h => hfb.1 (h ▸ ctx.st_mem_owned)
    rw [h3.2.1 b hne, h2.2.1 b hfb.2.1, h1.2.1 b hfb.2.1]
    exact hun b hs hne
  -- check at mF (outside the `total` write) and `total` from hr3
  have hck2 := hrd2.ck
  obtain ⟨cbv, hcbv⟩ := hck2
  have hckF : ∃ c, readNatField? ctx.prog.tags mF (.ptr ctx.iw.stBid 0) "inflate_state" "check" = some c := by
    refine ⟨cbv.toNat, ?_⟩
    unfold readNatField?
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "check")]
    dsimp only
    rw [ifw_rv_pres h3 hstm2 (by rw [sizeofTy_int]; decide) (by omega) (Or.inr (by rw [sizeofTy_int]; decide)),
      hcbv]
    rfl
  have htotF : ∃ t, readNatField? ctx.prog.tags mF (.ptr ctx.iw.stBid 0) "inflate_state" "total" = some t := by
    obtain ⟨a, ha⟩ := hr3
    refine ⟨a.toNat, ?_⟩
    unfold readNatField?
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "total")]
    dsimp only
    rw [ha]
    rfl
  have hlibF : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 mF s.os :=
    ifw_lib_mut (ifw_lib_mut (ifw_lib_mut hlib' h1 ctx.hsb_m0 ctx.hsb_err) h2 ctx.hsb_m0 ctx.hsb_err)
      h3 hst0.1 hst0.2
  refine ⟨q0.frame.os_eq, hlibF, ?_, ?_, ?_, hrd2.mut hstm2 h3 (by omega) (by omega) hckF htotF,
    Rno.trans ((readField?_congr_block _ hsbE).trans q0.rno), IfOutBuf.congr q0.ob hfor, ?_,
    Nat.le_refl _, fun _ _ _ _ => rfl⟩
  · exact ⟨sb2k, f3.trans hsb2, b3.trans (a3.trans hsp), h0, hsize2⟩
  · obtain ⟨sblk', hsb'', hal⟩ := q0.sbal
    rw [hsb] at hsb''; cases hsb''
    refine ⟨sb2k, f3.trans hsb2, ?_⟩
    unfold Mem.isAligned at hal ⊢; rw [b5, a5]; exact hal
  · exact (ifq_meta_tr (b := ctx.iw.stBid) (o := 0) (ifq_hp_mut h3)).1 hstm2
  · intro hacc0
    obtain ⟨_, _, ⟨c, hc⟩, ⟨d, hd⟩⟩ := q0.acc hacc0
    obtain ⟨a, ha⟩ := hr1
    obtain ⟨b, hb⟩ := hr2
    refine ⟨⟨a.toNat, ifw_strm_nat (fld := "total_in") (fd := ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩)
        (by zlib_schema_field_tac) rfl ha⟩,
      ⟨b.toNat, ifw_strm_nat (fld := "total_out") (fd := ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩)
        (by zlib_schema_field_tac) rfl hb⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
    · have E : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "adler" =
          readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "adler" := readField?_congr_block _ hsbE
      unfold readNatField? at hc ⊢; rw [Rad, E]; exact hc
    · have E : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "data_type" =
          readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "data_type" := readField?_congr_block _ hsbE
      unfold readIntField? at hd ⊢; rw [Rdt, E]; exact hd

/-- G33's allocation case, given the final post at the new witness. -/
def IfG33Post (ctx : IfCtx) : Prop :=
  ∀ (kp : ContPost), IfRetKG ctx kp →
    ∀ s rv sf sv m' os' mF (wb : BlockId) (iw' : InflateWitness) (m'' : Mem),
      (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win? = none →
      iw'.stBid = ctx.iw.stBid → iw'.win? = some wb → (s.mem.blocks wb).isNone = true →
      InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm iw' →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      IfPostQW ctx rv iw' mF m'' os' → IfPostDirect ctx kp rv m'' os'

/-- **G33** reduced to the final post at the new witness (`IfG33Post`): the tail VC is the
witness-generic `ifmI_hvc` at `IfPostQW`. -/
theorem ifg33_alloc_of {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hgS : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b))
    (hpost : IfG33Post ctx) : IfG33Alloc ctx strict := by
  intro kp hR s rv sf sv m' os' mF wb iw' hhd hc hok hinv hmsg hres hlf _hwc hpo hw hst hwb hnone hinvw
    hch hr1 hr2 hr3 J hJ
  obtain ⟨hstr, hacc, hhead, hout⟩ := hgS s rv sf sv hc
  have q0 := ifq_start hc hinv hmsg hres hlf.2.2 hstr hacc hhead hout
  have hch' := hch
  obtain ⟨m1, m2, h1, h2, h3⟩ := hch'
  have qW := ifw_entry q0 hpo hw hst hinvw h1 h2 h3 hr1 hr2 hr3
  exact ifmI_hvc (kp := kp) (ifm_crcC ctx strict) (ifm_adlC ctx strict) hbud s rv sf sv mF os'
    (ifTailI_postQW ctx rv iw' mF os') hc hok qW J
    (fun m'' hq => hJ m'' (Or.inr (hpost kp hR s rv sf sv m' os' mF wb iw' m'' hhd hc hok hinv hmsg hres hlf
      hpo hw hst hwb hnone hinvw hch hq)))

end Zlib.Proof.InflateMain
