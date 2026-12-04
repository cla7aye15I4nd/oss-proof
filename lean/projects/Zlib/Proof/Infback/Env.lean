import Zlib.Proof.Infback.Ctx
import Zlib.Proof.Infback.CbSpecs
import Zlib.Proof.Infback.Fast
import Zlib.Proof.Infback.Prefix
import Zlib.Proof.Inftrees.Basic

/-!
# `Zlib.Proof.InfbackEnv` — Context, Frame, State Invariants, & Stepping Helpers for `inflateBack`

Provides:
1. `IbCtx` (typing `"order"` as `const unsigned short[19]` matching `inflateBack_statics_prop`)
   and `IbFrame` (`step_memMutRange`, `step_roExt`, `step_callback`, `step_localEffect`,
   `restore_zlibInv`, `exit_to_contractPost`).
2. Flat state records (`CodeVal`, `IbRegs`, `IbFields`, `IbStkVals`), core invariants (`IbInBuf`,
   `IbWin`, `IbStateAt`, `CodeCellAt`, `IbStkAt`, `IbCore`, `IbLenTables`, `GotoLeavePost`),
   and outer loop measure (`infbackProgMeas`, `ibMeas`, `IbLoopInv`).
3. Congruence and atomic stepping lemmas for `state->...`, `strm->...`, stack cells, window writes,
   `code` 4-byte aggregate copies, and `contractsFor_lookup`.
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. `IbCtx` & `IbFrame` -/

/-- Bundles all static/caller context for one execution of `inflateBack`. -/
structure IbCtx where
  prog : Prog
  gEnv : Env
  m0 : Mem
  os0 : OSState
  h : InitLibzAllProps prog gEnv m0 os0
  v : ClientView
  owned : BlockSet
  userWrite : BlockSet
  userIn : BlockSet
  userExt : ExtHandler
  mInit : Mem
  osInit : OSState
  hInv0 : ZlibInv prog gEnv m0 os0 v owned mInit osInit
  hsafe : SafeUserCallbacksIn prog.tags m0 v owned userWrite userIn userExt
  hdisj_ow : DisjointSets owned userWrite
  hdisj_iw : DisjointSets userIn userWrite
  hin_cell : InCellMeta userExt
  hheap : HeapStable userExt
  sb : BlockId
  soff : Int64
  ibw : InflateBackWitness
  hhas : ((sb, soff), .inflateBack) ∈ v.streams
  hsb_unique : ∀ key k, (key, k) ∈ v.streams → key.1 = sb → key = (sb, soff)
  hown_st : owned ibw.stBid
  hsb_not_own : ¬ owned sb
  hsb_tc : TypedCell prog.tags mInit (.ptr sb soff) (.structTy "z_stream_s")
  hibw0 : InflateBackInv prog.tags mInit (.ptr sb soff) ibw
  hno_win_stream : ∀ key k, (key, k) ∈ v.streams → key.1 ≠ ibw.winBid
  hnext0 : ∀ b, PtrBlock ((readField? prog.tags mInit (.ptr sb soff) "z_stream_s" "next_in").getD .null) = some b →
    ¬ userWrite b
  hother : ∀ key' ibw', (key', .inflateBack) ∈ v.streams → key' ≠ (sb, soff) →
    InflateBackInv prog.tags mInit (.ptr key'.1 key'.2) ibw' →
    (mInit.blocks key'.1).isSome = true ∧ key'.1 ≠ ibw.stBid ∧ ibw'.stBid ≠ sb ∧ ibw'.stBid ≠ ibw.stBid ∧
      ibw'.stBid ≠ ibw.winBid ∧ owned ibw'.stBid
  inSym : String
  outSym : String
  inDesc : Val
  outDesc : Val
  hin_nfn : prog.fns inSym = none
  hin_nl : inSym ≠ "LSEEK"
  hin_nstd : isStdLibcSym inSym = false
  hout_nfn : prog.fns outSym = none
  hout_nl : outSym ≠ "LSEEK"
  hout_nstd : isStdLibcSym outSym = false
  hinDesc_ty : ValScalarTyped (.ptr .void) inDesc
  houtDesc_ty : ValScalarTyped (.ptr .void) outDesc
  b_ord : BlockId
  hord_lu : prog.fnStatics "inflateBack" = [("order", b_ord, .array (.const_ (.int .u16)) (some 19))]
  inflateFixed : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inftrees.inftreesTU_fn_inflate_fixed
    (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0)
  inflateTable : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inftrees.inftreesTU_fn_inflate_table
    (InflateTablePre prog gEnv m0 os0) (InfbackTablePost prog gEnv m0 os0)
  inflateFast : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
    Zlib.Inffast.inffastTU_fn_inflate_fast
    (InflateFastPre prog gEnv m0 os0) (InfbackFastPost prog gEnv m0 os0)
  nextBid : BlockId
  hereBid : BlockId
  lastBid : BlockId
  hstk_abs : mInit.blocks nextBid = none ∧ mInit.blocks hereBid = none ∧ mInit.blocks lastBid = none
  hstk_nd : nextBid ≠ hereBid ∧ nextBid ≠ lastBid ∧ hereBid ≠ lastBid

def IbCtx.sOff (ctx : IbCtx) (off : Nat) : Int64 :=
  Int64.ofInt (ctx.soff.toInt + (off : Int))

theorem IbCtx.sOff_toInt {ctx : IbCtx} {off : Nat} (hoff : off ≤ 112) :
    (ctx.sOff off).toInt = ctx.soff.toInt + (off : Int) := by
  rcases ctx.hsb_tc with ⟨_, _, sblk, hinj, _, _, hsin, _⟩; cases hinj
  have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hb := inBounds_iff.mp hsin; rw [hsz_z] at hb
  have hlim := sblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  exact int64_ofInt_toInt (by omega) (by omega)

theorem IbCtx.sOff_toInt_toNat {ctx : IbCtx} {off : Nat} (hoff : off ≤ 112) :
    (ctx.sOff off).toInt.toNat = ctx.soff.toInt.toNat + off := by
  rcases ctx.hsb_tc with ⟨_, _, sblk, hinj, _, _, hsin, _⟩; cases hinj
  have hb := inBounds_iff.mp hsin
  rw [ctx.sOff_toInt hoff]; omega

theorem IbCtx.sb_field_inBounds_aligned {ctx : IbCtx} {m : Mem} {sblk : Block}
    (htc : TypedCell ctx.prog.tags m (.ptr ctx.sb ctx.soff) (.structTy "z_stream_s"))
    (hsb : m.blocks ctx.sb = some sblk)
    {off : Nat} {ty : CTy}
    (hbound : off + sizeofTy ctx.prog.tags ty ≤ 112)
    (hal_dvd : alignofTy ctx.prog.tags ty ∣ 8)
    (hal_off : off % alignofTy ctx.prog.tags ty = 0) :
    Mem.inBounds sblk (ctx.sOff off) (sizeofTy ctx.prog.tags ty) = true ∧
    Mem.isAligned sblk (ctx.sOff off) (alignofTy ctx.prog.tags ty) = true := by
  rcases htc with ⟨_, _, sblk0, hinj, hsb0, _, hsin, hsal⟩; cases hinj
  rw [hsb] at hsb0; cases hsb0
  have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hal_z : alignofTy ctx.prog.tags (.structTy "z_stream_s") = 8 :=
    (zStreamLayoutOK_of_init ctx.h).alignEq
  have hb := inBounds_iff.mp hsin; rw [hsz_z] at hb
  have hoi := ctx.sOff_toInt (off := off) (by omega)
  have hotn := ctx.sOff_toInt_toNat (off := off) (by omega)
  refine ⟨inBounds_iff.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [hal_z] at hsal
  unfold Mem.isAligned at hsal ⊢
  rcases hal_dvd with ⟨q, hq⟩
  by_cases ha0 : alignofTy ctx.prog.tags ty = 0
  · rw [ha0, Nat.zero_mul] at hq; cases hq
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsal ⊢
    refine ⟨⟨by omega, Nat.pos_of_ne_zero ha0⟩, ?_⟩
    rw [hotn]
    have hdvd1 : alignofTy ctx.prog.tags ty ∣ (sblk.baseAddr.toNat + ctx.soff.toInt.toNat) :=
      Nat.dvd_trans ⟨q, hq⟩ (Nat.dvd_of_mod_eq_zero hsal.2)
    have hdvd2 : alignofTy ctx.prog.tags ty ∣ off := Nat.dvd_of_mod_eq_zero hal_off
    have hsum : sblk.baseAddr.toNat + (ctx.soff.toInt.toNat + off) =
        (sblk.baseAddr.toNat + ctx.soff.toInt.toNat) + off := by omega
    rw [hsum]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hdvd1 hdvd2)

def IbCtx.baseEnv (ctx : IbCtx) : Env :=
  [("order", ctx.b_ord, .array (.const_ (.int .u16)) (some 19))] ++ ctx.gEnv

def IbCtx.stkBlks (ctx : IbCtx) : List BlockId :=
  [ctx.lastBid, ctx.hereBid, ctx.nextBid]

def IbCtx.stkEnv (ctx : IbCtx) : List (String × BlockId × CTy) :=
  [("last", ctx.lastBid, codeCTy),
   ("here", ctx.hereBid, codeCTy),
   ("next", ctx.nextBid, u8ConstPtrTy)]

noncomputable def IbCtx.inSpecs (ctx : IbCtx) :
    SafeSpecEnv ctx.prog zlibPointerConfig (zlibExt ctx.userExt) :=
  SafeSpecEnv.insert
    (SafeSpecEnv.insert
      (SafeSpecEnv.insert
        (SafeSpecEnv.insert (zlibLibcSafeSpecEnv ctx.h.base ctx.userExt)
          ctx.inflateFixed.spec.toSafeSpec)
        ctx.inflateTable.spec.toSafeSpec)
      ctx.inflateFast.spec.toSafeSpec)
    (ibInCbSpec2 ctx.hsafe ctx.hdisj_iw ctx.hin_cell ctx.hhas ctx.hown_st ctx.hheap ctx.inSym
      ctx.hin_nfn ctx.hin_nl ctx.hin_nstd)

noncomputable def IbCtx.outSpecs (ctx : IbCtx) :
    SafeSpecEnv ctx.prog zlibPointerConfig (zlibExt ctx.userExt) :=
  SafeSpecEnv.insert (zlibLibcSafeSpecEnv ctx.h.base ctx.userExt)
    (ibOutCbSpec2 ctx.hsafe ctx.hhas ctx.hown_st ctx.hheap ctx.outSym ctx.hout_nfn ctx.hout_nl ctx.hout_nstd)

@[simp] theorem IbCtx.inSpecs_inSym (ctx : IbCtx) :
    ctx.inSpecs ctx.inSym = some (ibInCbSpec2 ctx.hsafe ctx.hdisj_iw ctx.hin_cell ctx.hhas ctx.hown_st
      ctx.hheap ctx.inSym ctx.hin_nfn ctx.hin_nl ctx.hin_nstd) := by
  simp [IbCtx.inSpecs, ibInCbSpec2]

theorem IbCtx.inSpecs_inflate_fast (ctx : IbCtx) :
    ctx.inSpecs "inflate_fast" = some ctx.inflateFast.spec.toSafeSpec := by
  have hne : ("inflate_fast" : String) ≠ ctx.inSym := fun heq => by
    have := ctx.h.prog_fns_inflate_fast; rw [heq, ctx.hin_nfn] at this; cases this
  unfold IbCtx.inSpecs
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [ibInCbSpec2] using hne)]
  have hsym : ctx.inflateFast.spec.toSafeSpec.sym = "inflate_fast" := by
    change ctx.inflateFast.spec.sym = "inflate_fast"
    rw [ctx.inflateFast.sym_eq]; rfl
  rw [← hsym, SafeSpecEnv.insert_self]

theorem IbCtx.inSpecs_inflate_table (ctx : IbCtx) :
    ctx.inSpecs "inflate_table" = some ctx.inflateTable.spec.toSafeSpec := by
  have hne1 : ("inflate_table" : String) ≠ ctx.inSym := fun heq => by
    have := ctx.h.prog_fns_inflate_table; rw [heq, ctx.hin_nfn] at this; cases this
  have hne2 : ("inflate_table" : String) ≠ ctx.inflateFast.spec.toSafeSpec.sym := by
    change "inflate_table" ≠ ctx.inflateFast.spec.sym
    rw [ctx.inflateFast.sym_eq]; decide
  unfold IbCtx.inSpecs
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [ibInCbSpec2] using hne1),
      SafeSpecEnv.insert_ne _ _ hne2]
  have hsym : ctx.inflateTable.spec.toSafeSpec.sym = "inflate_table" := by
    change ctx.inflateTable.spec.sym = "inflate_table"
    rw [ctx.inflateTable.sym_eq]; rfl
  rw [← hsym, SafeSpecEnv.insert_self]

theorem IbCtx.inSpecs_inflate_fixed (ctx : IbCtx) :
    ctx.inSpecs "inflate_fixed" = some ctx.inflateFixed.spec.toSafeSpec := by
  have hne1 : ("inflate_fixed" : String) ≠ ctx.inSym := fun heq => by
    have := ctx.h.prog_fns_inflate_fixed; rw [heq, ctx.hin_nfn] at this; cases this
  have hne2 : ("inflate_fixed" : String) ≠ ctx.inflateFast.spec.toSafeSpec.sym := by
    change "inflate_fixed" ≠ ctx.inflateFast.spec.sym
    rw [ctx.inflateFast.sym_eq]; decide
  have hne3 : ("inflate_fixed" : String) ≠ ctx.inflateTable.spec.toSafeSpec.sym := by
    change "inflate_fixed" ≠ ctx.inflateTable.spec.sym
    rw [ctx.inflateTable.sym_eq]; decide
  unfold IbCtx.inSpecs
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [ibInCbSpec2] using hne1),
      SafeSpecEnv.insert_ne _ _ hne2, SafeSpecEnv.insert_ne _ _ hne3]
  have hsym : ctx.inflateFixed.spec.toSafeSpec.sym = "inflate_fixed" := by
    change ctx.inflateFixed.spec.sym = "inflate_fixed"
    rw [ctx.inflateFixed.sym_eq]; rfl
  rw [← hsym, SafeSpecEnv.insert_self]

theorem IbCtx.inSpecs_memcpy (ctx : IbCtx) :
    ctx.inSpecs "memcpy" = zlibLibcSafeSpecEnv ctx.h.base ctx.userExt "memcpy" := by
  have hne1 : ("memcpy" : String) ≠ ctx.inSym := fun heq => by
    have : isStdLibcSym "memcpy" = true := by decide
    rw [heq, ctx.hin_nstd] at this; cases this
  have hne2 : ("memcpy" : String) ≠ ctx.inflateFast.spec.toSafeSpec.sym := by
    change "memcpy" ≠ ctx.inflateFast.spec.sym
    rw [ctx.inflateFast.sym_eq]; decide
  have hne3 : ("memcpy" : String) ≠ ctx.inflateTable.spec.toSafeSpec.sym := by
    change "memcpy" ≠ ctx.inflateTable.spec.sym
    rw [ctx.inflateTable.sym_eq]; decide
  have hne4 : ("memcpy" : String) ≠ ctx.inflateFixed.spec.toSafeSpec.sym := by
    change "memcpy" ≠ ctx.inflateFixed.spec.sym
    rw [ctx.inflateFixed.sym_eq]; decide
  unfold IbCtx.inSpecs
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [ibInCbSpec2] using hne1),
      SafeSpecEnv.insert_ne _ _ hne2, SafeSpecEnv.insert_ne _ _ hne3, SafeSpecEnv.insert_ne _ _ hne4]

@[simp] theorem IbCtx.outSpecs_outSym (ctx : IbCtx) :
    ctx.outSpecs ctx.outSym = some (ibOutCbSpec2 ctx.hsafe ctx.hhas ctx.hown_st ctx.hheap ctx.outSym
      ctx.hout_nfn ctx.hout_nl ctx.hout_nstd) := by
  simp [IbCtx.outSpecs, ibOutCbSpec2]

/-- Blocks a callback leaves unchanged (call-time memory `m`). -/
abbrev IbCbKeep (ctx : IbCtx) (m : Mem) (os : OSState) (b : BlockId) : Prop :=
  IbCbKeepP ctx.prog.tags ctx.m0 ctx.v ctx.owned ctx.userWrite ctx.userIn ctx.sb ctx.ibw m os b

/-- Initial blocks `inflateBack` must give back unchanged (besides its own stream/state/window):
everything except blocks in `userWrite ∪ userIn` that the callbacks may legitimately write. -/
def IbFrameProt (ctx : IbCtx) (b : BlockId) : Prop :=
  ctx.owned b ∨ (∃ key k, (key, k) ∈ ctx.v.streams ∧ key.1 = b) ∨ (ctx.m0.blocks b).isSome = true ∨
  (∃ blk, ctx.mInit.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) ∨
  (∃ key' ibw', (key', .inflateBack) ∈ ctx.v.streams ∧ key' ≠ (ctx.sb, ctx.soff) ∧
    InflateBackInv ctx.prog.tags ctx.mInit (.ptr key'.1 key'.2) ibw' ∧ b = ibw'.winBid) ∨
  (¬ ctx.userWrite b ∧ ¬ ctx.userIn b)

/-- Global/heap/stack frame invariant carried throughout `inflateBack`. -/
structure IbFrame (ctx : IbCtx) (m : Mem) (os : OSState) : Prop where
  libOk : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os
  next_le : ctx.mInit.nextBlock ≤ m.nextBlock
  errno_eq : os.errnoBlk = ctx.osInit.errnoBlk
  strerror_eq : os.strerrorBlk = ctx.osInit.strerrorBlk
  budget_mono : ctx.osInit.readBudget.isSome = true → os.readBudget.isSome = true
  pres_other : ∀ b, (ctx.mInit.blocks b).isSome = true →
    b ≠ ctx.sb → b ≠ ctx.ibw.stBid → b ≠ ctx.ibw.winBid → IbFrameProt ctx b →
    m.blocks b = ctx.mInit.blocks b
  sb_meta : PreservesBlockMeta ctx.mInit m ctx.sb
  win_meta : PreservesBlockMeta ctx.mInit m ctx.ibw.winBid
  st_meta : PreservesBlockMeta ctx.mInit m ctx.ibw.stBid
  new_ro : ∀ b blk, ctx.mInit.blocks b = none → m.blocks b = some blk →
    b ∉ ctx.stkBlks → blk.kind ≠ .heap ∧
      (¬ ctx.userWrite b → ¬ ctx.userIn b → blk.kind = .global ∧ blk.perm = .ro)
  stk_kind : ∀ b ∈ ctx.stkBlks, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack

theorem IbFrame.not_stk_of_init_some {ctx : IbCtx} {b : BlockId}
    (hs : (ctx.mInit.blocks b).isSome = true) : b ∉ ctx.stkBlks := by
  simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl)
  · rw [ctx.hstk_abs.2.2] at hs; cases hs
  · rw [ctx.hstk_abs.2.1] at hs; cases hs
  · rw [ctx.hstk_abs.1] at hs; cases hs

theorem IbFrame.sb_ne_stk (ctx : IbCtx) :
    ctx.sb ≠ ctx.nextBid ∧ ctx.sb ≠ ctx.hereBid ∧ ctx.sb ≠ ctx.lastBid := by
  rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb, _⟩; cases hinj
  have hnot := IbFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hsb⟩)
  simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hnot
  exact ⟨fun h => hnot (Or.inr (Or.inr h)), fun h => hnot (Or.inr (Or.inl h)), fun h => hnot (Or.inl h)⟩

theorem IbFrame.st_ne_stk (ctx : IbCtx) :
    ctx.ibw.stBid ≠ ctx.nextBid ∧ ctx.ibw.stBid ≠ ctx.hereBid ∧ ctx.ibw.stBid ≠ ctx.lastBid := by
  obtain ⟨_, hstb, _⟩ := ctx.hibw0.1
  have hnot := IbFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hstb⟩)
  simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hnot
  exact ⟨fun h => hnot (Or.inr (Or.inr h)), fun h => hnot (Or.inr (Or.inl h)), fun h => hnot (Or.inl h)⟩

theorem IbFrame.win_ne_stk (ctx : IbCtx) :
    ctx.ibw.winBid ≠ ctx.nextBid ∧ ctx.ibw.winBid ≠ ctx.hereBid ∧ ctx.ibw.winBid ≠ ctx.lastBid := by
  rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb, _⟩; cases hinj
  have hnot := IbFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hwb⟩)
  simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hnot
  exact ⟨fun h => hnot (Or.inr (Or.inr h)), fun h => hnot (Or.inr (Or.inl h)), fun h => hnot (Or.inl h)⟩

theorem IbFrame.step_memMutRange {ctx : IbCtx} {m m' : Mem} {os : OSState}
    {b : BlockId} {lo hi : Nat}
    (hf : IbFrame ctx m os) (hmut : MemMutRange m m' b lo hi)
    (hb_ok : b = ctx.sb ∨ b = ctx.ibw.stBid ∨ b = ctx.ibw.winBid ∨ b ∈ ctx.stkBlks) :
    IbFrame ctx m' os := by
  have hm0_ne : ∀ x, (ctx.m0.blocks x).isSome = true → x ≠ ctx.os0.errnoBlk → x ≠ b := by
    intro x hm0x hne heq; subst heq
    rcases Option.isSome_iff_exists.mp hm0x with ⟨gblk, hgblk⟩
    obtain ⟨hgperm, hgkind⟩ := ctx.hInv0.2.2.1 x gblk hgblk hne
    have hmx : m.blocks x = some gblk :=
      (hf.libOk.2.2.roGlobals x hm0x hne).trans hgblk
    rcases hb_ok with rfl | rfl | rfl | hstk
    · rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, hsperm0, _⟩; cases hinj
      exact ctx.hInv0.m0_blocks_disjoint_of_writable hsb0 hsperm0 _ hm0x hne rfl
    · obtain ⟨_, hstb0, hstk0, _⟩ := ctx.hibw0.1
      obtain ⟨_, hstblk, _, _, _, hkind_eq, _⟩ := hf.st_meta _ hstb0
      rw [hmx] at hstblk; cases hstblk; rw [hgkind, hstk0] at hkind_eq; cases hkind_eq
    · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, hwperm0, _⟩; cases hinj
      obtain ⟨_, hwblk, _, _, hperm_eq, _⟩ := hf.win_meta _ hwb0
      rw [hmx] at hwblk; cases hwblk; rw [hgperm, hwperm0] at hperm_eq; cases hperm_eq
    · obtain ⟨_, hsblk, hsk⟩ := hf.stk_kind _ hstk
      rw [hmx] at hsblk; cases hsblk; rw [hgkind] at hsk; cases hsk
  have hfp_m : FramePreserved m m' (fun x => x = b) :=
    ⟨fun x _ hne => hmut.2.1 x hne, fun x _ hn hs hne => by rw [hmut.2.1 x hne, hn] at hs; cases hs⟩
  have herr_ne : os.errnoBlk ≠ b := by
    intro heq; subst heq
    obtain ⟨eblk, heb, hesz, _, _, hek⟩ := hf.libOk.2.2.errnoValid
    rcases hb_ok with hsb | hst | hwin | hstk
    · exact (ctx.hInv0.stream_ne_errno ctx.hhas) (hsb.symm.trans hf.errno_eq)
    · obtain ⟨_, hstb0, hstk0, _⟩ := ctx.hibw0.1
      obtain ⟨_, hstblk, _, _, _, hkind_eq, _⟩ := hf.st_meta _ hstb0
      rw [← hst, heb] at hstblk; cases hstblk; rw [hek, hstk0] at hkind_eq; cases hkind_eq
    · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, _, hwinb0⟩; cases hinj
      obtain ⟨_, hwblk, hsz_eq, _⟩ := hf.win_meta _ hwb0
      rw [← hwin, heb] at hwblk; cases hwblk
      have hwb_lo := ctx.hibw0.2.2.2.1
      have hin_w := inBounds_iff.mp hwinb0
      have hpow : 256 ≤ 2 ^ ctx.ibw.wbits := Nat.pow_le_pow_right (Nat.succ_pos 1) hwb_lo
      omega
    · obtain ⟨_, hsblk, hsk⟩ := hf.stk_kind _ hstk
      rw [heb] at hsblk; cases hsblk; rw [hek] at hsk; cases hsk
  have hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os := by
    obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hf.libOk.2.2.errnoValid
    exact hf.libOk.of_framePreserved hfp_m hm0_ne rfl
      ⟨eblk, (hmut.2.1 _ herr_ne).trans heb, hesz, heal, hep, hek⟩
  have hmeta_step : ∀ x, PreservesBlockMeta ctx.mInit m x → PreservesBlockMeta ctx.mInit m' x := by
    intro x hpm blk0 hb0
    obtain ⟨blk1, hb1, hs1, ha1, hp1, hk1, hba1⟩ := hpm blk0 hb0
    by_cases hxb : x = b
    · subst hxb
      obtain ⟨blk2, hb2, hmeta2, _⟩ := hmut.2.2 blk1 hb1
      exact ⟨blk2, hb2, hmeta2.1.trans hs1, hmeta2.2.1.trans ha1, hmeta2.2.2.1.trans hp1,
        hmeta2.2.2.2.1.trans hk1, hmeta2.2.2.2.2.trans hba1⟩
    · exact ⟨blk1, (hmut.2.1 x hxb).trans hb1, hs1, ha1, hp1, hk1, hba1⟩
  refine ⟨hlib', Nat.le_trans hf.next_le hmut.1, hf.errno_eq, hf.strerror_eq, hf.budget_mono,
    ?_, hmeta_step _ hf.sb_meta, hmeta_step _ hf.win_meta, hmeta_step _ hf.st_meta, ?_, ?_⟩
  · intro x hx h1 h2 h3 h4
    have hnx_stk : x ∉ ctx.stkBlks := IbFrame.not_stk_of_init_some hx
    have hxb : x ≠ b := by
      rcases hb_ok with rfl | rfl | rfl | hstk
      · exact h1
      · exact h2
      · exact h3
      · exact fun h => hnx_stk (h ▸ hstk)
    exact (hmut.2.1 x hxb).trans (hf.pres_other x hx h1 h2 h3 h4)
  · intro x blk hnone hs hnx_stk
    have hxb : x ≠ b := by
      rcases hb_ok with rfl | rfl | rfl | hstk
      · rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, _⟩; cases hinj; intro h; rw [h, hsb0] at hnone; cases hnone
      · obtain ⟨_, hstb0, _⟩ := ctx.hibw0.1; intro h; rw [h, hstb0] at hnone; cases hnone
      · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, _⟩; cases hinj; intro h; rw [h, hwb0] at hnone; cases hnone
      · exact fun h => hnx_stk (h ▸ hstk)
    exact hf.new_ro x blk hnone ((hmut.2.1 x hxb).symm.trans hs) hnx_stk
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    by_cases hxb : x = b
    · subst hxb; obtain ⟨sblk', hsblk', hmeta', _⟩ := hmut.2.2 sblk hsblk
      exact ⟨sblk', hsblk', hmeta'.2.2.2.1.trans hsk⟩
    · exact ⟨sblk, (hmut.2.1 x hxb).trans hsblk, hsk⟩

theorem IbFrame.step_roExt {ctx : IbCtx} {m m' : Mem} {os : OSState}
    (hf : IbFrame ctx m os) (hro : ROExt m m') :
    IbFrame ctx m' os := by
  have hpres_some : ∀ x blk, m.blocks x = some blk → m'.blocks x = some blk :=
    fun x _ hb => (hro.2.1 x (mem_lt_nextBlock hb)).trans hb
  refine ⟨hf.libOk.roExt hro, Nat.le_trans hf.next_le hro.1, hf.errno_eq, hf.strerror_eq,
    hf.budget_mono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h1 h2 h3 h4
    have hmx := hf.pres_other x hx h1 h2 h3 h4
    rcases Option.isSome_iff_exists.mp hx with ⟨blk0, hb0⟩
    exact (hpres_some x blk0 (hmx.trans hb0)).trans hb0.symm
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.sb_meta blk0 hb0
    exact ⟨blk1, hpres_some _ _ hb1, r⟩
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.win_meta blk0 hb0
    exact ⟨blk1, hpres_some _ _ hb1, r⟩
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.st_meta blk0 hb0
    exact ⟨blk1, hpres_some _ _ hb1, r⟩
  · intro x blk hnone hs hnx
    by_cases hlt : x < m.nextBlock
    · exact hf.new_ro x blk hnone ((hro.2.1 x hlt).symm.trans hs) hnx
    · have h := hro.2.2 x blk (Nat.le_of_not_lt hlt) hs
      exact ⟨fun h' => (by rw [h.1] at h'; cases h'), fun _ _ => h⟩
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    exact ⟨sblk, hpres_some x sblk hsblk, hsk⟩

theorem IbFrame.step_callback {ctx : IbCtx} {m m' : Mem} {os os' : OSState}
    (hf : IbFrame ctx m os)
    (herr : os'.errnoBlk = os.errnoBlk)
    (hstr : os'.strerrorBlk = os.strerrorBlk)
    (hbud : os.readBudget.isSome = true → os'.readBudget.isSome = true)
    (hnext : m.nextBlock ≤ m'.nextBlock)
    (hpres : ∀ b, (m.blocks b).isSome = true → b ≠ ctx.nextBid → IbCbKeep ctx m os b →
      m'.blocks b = m.blocks b)
    (hnb : ∀ blk, m.blocks ctx.nextBid = some blk →
      ∃ blk', m'.blocks ctx.nextBid = some blk' ∧ BlockMetaEq blk blk')
    (hnew : ∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ ctx.userWrite b →
      ¬ ctx.userIn b → blk.kind = .global ∧ blk.perm = .ro)
    (hnhl : NoHeapLeak m m' ctx.owned)
    (hhk : ∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.kind = .heap →
      blk.kind = .heap) :
    IbFrame ctx m' os' := by
  obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hf.libOk.2.2.errnoValid
  obtain ⟨nblk0, hnblk0, hnk0⟩ := hf.stk_kind ctx.nextBid (by simp [IbCtx.stkBlks])
  have hne_nb : ∀ x blk, m.blocks x = some blk → blk.kind ≠ .stack → x ≠ ctx.nextBid := by
    intro x blk hx hk heq; subst heq; rw [hnblk0] at hx; cases hx; exact hk hnk0
  have herr_keep : m'.blocks os.errnoBlk = m.blocks os.errnoBlk :=
    hpres _ (by simp [heb]) (hne_nb _ _ heb (fun h => by rw [hek] at h; cases h))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hm0keep : ∀ x, (ctx.m0.blocks x).isSome = true → x ≠ ctx.os0.errnoBlk →
      m'.blocks x = m.blocks x := by
    intro x hx hne
    rcases Option.isSome_iff_exists.mp hx with ⟨gblk, hgblk⟩
    obtain ⟨_, hgk⟩ := ctx.hInv0.2.2.1 x gblk hgblk hne
    have hmx : m.blocks x = some gblk := (hf.libOk.2.2.roGlobals x hx hne).trans hgblk
    exact hpres x (by simp [hmx]) (hne_nb x gblk hmx (fun h => by rw [hgk] at h; cases h))
      (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have hfp_cb : FramePreserved m m' (fun x => ¬ ((ctx.m0.blocks x).isSome = true ∧ x ≠ ctx.os0.errnoBlk)) :=
    ⟨fun x _ hna => by
        have h := Classical.not_not.mp hna
        exact hm0keep x h.1 h.2,
     fun x blk hn _ hna => by
        have h := Classical.not_not.mp hna
        have h1 := h.1
        rw [← hf.libOk.2.2.roGlobals x h.1 h.2, hn] at h1; cases h1⟩
  have hlib_out : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os' :=
    hf.libOk.of_framePreserved hfp_cb (fun _ h1 h2 hn => hn ⟨h1, h2⟩) herr
      ⟨eblk, by rw [herr]; exact herr_keep.trans heb, hesz, heal, hep, hek⟩
  refine ⟨hlib_out, Nat.le_trans hf.next_le hnext, herr.trans hf.errno_eq,
    hstr.trans hf.strerror_eq, fun hb => hbud (hf.budget_mono hb), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb h1 h2 h3 hp
    have hmb := hf.pres_other b hb h1 h2 h3 hp
    have hbn : b ≠ ctx.nextBid := fun h => IbFrame.not_stk_of_init_some hb (h ▸ by simp [IbCtx.stkBlks])
    refine (hpres b (by rwa [hmb]) hbn ?_).trans hmb
    rcases hp with ho | ⟨key, k, hk, hkb⟩ | hm0 | ⟨blk, hblk, hgk, hgp⟩ | ⟨key', ibw', hs', hne', hinv', rfl⟩ | ⟨hw, hi⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ho)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨key, k, hk, hkb⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hm0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨blk, hmb.trans hblk, hgk, hgp⟩)))))))
    · obtain ⟨hsb's, hne_st, hst'_sb, hst'_st, hst'_win, hown'⟩ := ctx.hother key' ibw' hs' hne' hinv'
      have hne_sb' : key'.1 ≠ ctx.sb := fun h => hne' (ctx.hsb_unique key' .inflateBack hs' h)
      have hne_win : key'.1 ≠ ctx.ibw.winBid := ctx.hno_win_stream key' .inflateBack hs'
      have hsbm := hf.pres_other key'.1 hsb's hne_sb' hne_st hne_win (Or.inr (Or.inl ⟨key', .inflateBack, hs', rfl⟩))
      obtain ⟨stblk', hstb', _⟩ := hinv'.1
      have hstm := hf.pres_other ibw'.stBid (by simp [hstb']) hst'_sb hst'_st hst'_win (Or.inl hown')
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨key', ibw'.stBid, hs', by rwa [hsbm], by rw [hstm, hstb']; rfl, ?_, ?_⟩))))))))
      · rw [readField?_congr_block _ hsbm]; exact hinv'.2.2.2.2.2.2.1
      · rw [readField?_congr_block _ hstm, hinv'.2.2.2.2.2.2.2.2.2.2.1]; rfl
    · exact IbCbKeepP.free hw hi
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.sb_meta blk0 hb0
    exact ⟨blk1, (hpres _ (by simp [hb1]) (IbFrame.sb_ne_stk ctx).1 (Or.inl rfl)).trans hb1, r⟩
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.win_meta blk0 hb0
    exact ⟨blk1, (hpres _ (by simp [hb1]) (IbFrame.win_ne_stk ctx).1
      (Or.inr (Or.inr (Or.inl rfl)))).trans hb1, r⟩
  · intro blk0 hb0
    obtain ⟨blk1, hb1, r⟩ := hf.st_meta blk0 hb0
    exact ⟨blk1, (hpres _ (by simp [hb1]) (IbFrame.st_ne_stk ctx).1 (Or.inr (Or.inl rfl))).trans hb1, r⟩
  · intro b blk hnone hs hnb'
    cases hm : m.blocks b with
    | none =>
      refine ⟨fun hk => ?_, fun hw hi => hnew b blk hm hs hw hi⟩
      rcases hnhl b blk hs hk with h | h
      · rw [hm] at h; cases h
      · have h' := ctx.hInv0.toBaseInv.ownedActive b h
        rw [hnone] at h'; cases h'
    | some blk_m =>
      have hold := hf.new_ro b blk_m hnone hm hnb'
      refine ⟨fun hk => hold.1 (hhk b blk_m blk hm hs hk), fun hw hi => ?_⟩
      have hbn : b ≠ ctx.nextBid := fun h => hnb' (h ▸ by simp [IbCtx.stkBlks])
      rw [hpres b (by simp [hm]) hbn (IbCbKeepP.free hw hi), hm, Option.some.injEq] at hs
      subst hs; exact hold.2 hw hi
  · intro b hb
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind b hb
    by_cases hbn : b = ctx.nextBid
    · subst hbn
      obtain ⟨blk', hb', hmeta⟩ := hnb sblk hsblk
      exact ⟨blk', hb', hmeta.2.2.2.1.trans hsk⟩
    · exact ⟨sblk, (hpres b (by simp [hsblk]) hbn (IbCbKeepP.stack hsblk hsk)).trans hsblk, hsk⟩

theorem IbFrame.step_localEffect {ctx : IbCtx} {m m' : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (hf : IbFrame ctx m os)
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' os)
    (heff : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hallowed : ∀ b, (TouchesBlock mr b ∨ mb b) →
      b = ctx.sb ∨ b = ctx.ibw.stBid ∨ b = ctx.ibw.winBid) :
    IbFrame ctx m' os := by
  have hmeta_step : ∀ x, PreservesBlockMeta ctx.mInit m x → PreservesBlockMeta ctx.mInit m' x := by
    intro x hpm blk0 hb0
    obtain ⟨blk1, hb1, hs1, ha1, hp1, hk1, hba1⟩ := hpm blk0 hb0
    by_cases htm : TouchesBlock mr x ∨ mb x
    · obtain ⟨blk2, hb2, hmeta2, _⟩ := heff.2.2.2.1 x blk1 hb1 htm id
      exact ⟨blk2, hb2, hmeta2.1.trans hs1, hmeta2.2.1.trans ha1, hmeta2.2.2.1.trans hp1,
        hmeta2.2.2.2.1.trans hk1, hmeta2.2.2.2.2.trans hba1⟩
    · have hnot := not_or.mp htm
      exact ⟨blk1, (heff.2.2.1 x (Option.isSome_iff_exists.mpr ⟨_, hb1⟩) hnot.1 hnot.2 id).trans hb1,
        hs1, ha1, hp1, hk1, hba1⟩
  refine ⟨hlib', Nat.le_trans hf.next_le heff.1, hf.errno_eq, hf.strerror_eq, hf.budget_mono,
    ?_, hmeta_step _ hf.sb_meta, hmeta_step _ hf.win_meta, hmeta_step _ hf.st_meta, ?_, ?_⟩
  · intro x hx h1 h2 h3 h4
    have hmx := hf.pres_other x hx h1 h2 h3 h4
    have hnt : ¬ TouchesBlock mr x := fun ht => by
      rcases hallowed x (Or.inl ht) with rfl | rfl | rfl <;> contradiction
    have hnm : ¬ mb x := fun hm => by
      rcases hallowed x (Or.inr hm) with rfl | rfl | rfl <;> contradiction
    exact (heff.2.2.1 x (by rwa [hmx]) hnt hnm id).trans hmx
  · intro x blk hnone hs hnx
    cases hm : m.blocks x with
    | none =>
      obtain ⟨_, _, hor⟩ := heff.2.2.2.2.2 x blk hm hs
      have h : blk.kind = .global ∧ blk.perm = .ro := hor.elim id (fun ⟨hf0, _⟩ => False.elim hf0)
      exact ⟨fun h' => (by rw [h.1] at h'; cases h'), fun _ _ => h⟩
    | some blk_m =>
      have hnt : ¬ TouchesBlock mr x := fun ht => by
        rcases hallowed x (Or.inl ht) with rfl | rfl | rfl
        · rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, _⟩; cases hinj; rw [hsb0] at hnone; cases hnone
        · obtain ⟨_, hstb0, _⟩ := ctx.hibw0.1; rw [hstb0] at hnone; cases hnone
        · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, _⟩; cases hinj; rw [hwb0] at hnone; cases hnone
      have hnm : ¬ mb x := fun hmb => by
        rcases hallowed x (Or.inr hmb) with rfl | rfl | rfl
        · rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, _⟩; cases hinj; rw [hsb0] at hnone; cases hnone
        · obtain ⟨_, hstb0, _⟩ := ctx.hibw0.1; rw [hstb0] at hnone; cases hnone
        · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, _⟩; cases hinj; rw [hwb0] at hnone; cases hnone
      rw [heff.2.2.1 x (Option.isSome_iff_exists.mpr ⟨_, hm⟩) hnt hnm id, hm, Option.some.injEq] at hs
      subst hs; exact hf.new_ro x blk_m hnone hm hnx
  · intro x hx
    obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind x hx
    have hne_sb : x ≠ ctx.sb := by
      obtain ⟨h1, h2, h3⟩ := IbFrame.sb_ne_stk ctx
      simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h3.symm
      · exact h2.symm
      · exact h1.symm
    have hne_st : x ≠ ctx.ibw.stBid := by
      obtain ⟨h1, h2, h3⟩ := IbFrame.st_ne_stk ctx
      simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h3.symm
      · exact h2.symm
      · exact h1.symm
    have hne_win : x ≠ ctx.ibw.winBid := by
      obtain ⟨h1, h2, h3⟩ := IbFrame.win_ne_stk ctx
      simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h3.symm
      · exact h2.symm
      · exact h1.symm
    have hnt : ¬ TouchesBlock mr x := fun ht => by
      rcases hallowed x (Or.inl ht) with rfl | rfl | rfl <;> contradiction
    have hnm : ¬ mb x := fun hmb => by
      rcases hallowed x (Or.inr hmb) with rfl | rfl | rfl <;> contradiction
    exact ⟨sblk, (heff.2.2.1 x (Option.isSome_iff_exists.mpr ⟨_, hsblk⟩) hnt hnm id).trans hsblk, hsk⟩

private theorem ib_nodup_fst_eq {α β : Type} :
    ∀ (l : List (α × β)) {p q : α × β},
      (l.map Prod.fst).Nodup → p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => nomatch hp
  | _ :: tl, _, _, hnd, hp, hq, heq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | h1 <;> rcases List.mem_cons.mp hq with rfl | h2
    · rfl
    · exact False.elim (hnd.1 ⟨_, h2, heq.symm⟩)
    · exact False.elim (hnd.1 ⟨_, h1, heq⟩)
    · exact ib_nodup_fst_eq tl hnd.2 h1 h2 heq

private theorem ib_nodup_flatMap_disj {α β : Type} (f : α → List β) :
    ∀ (l : List α) {p q : α} {y : β},
      (l.flatMap f).Nodup → p ∈ l → q ∈ l → p ≠ q → y ∈ f p → y ∉ f q
  | [], _, _, _, _, hp, _, _, _, _ => nomatch hp
  | _ :: tl, _, _, _, hnd, hp, hq, hne, hyp, hyq => by
    rw [List.flatMap_cons] at hnd
    have hdis := fun x hx1 hx2 => (List.nodup_append.mp hnd).2.2 x hx1 x hx2 rfl
    rcases List.mem_cons.mp hp with rfl | h1 <;> rcases List.mem_cons.mp hq with rfl | h2
    · exact hne rfl
    · exact hdis _ hyp (List.mem_flatMap.mpr ⟨_, h2, hyq⟩)
    · exact hdis _ hyq (List.mem_flatMap.mpr ⟨_, h1, hyp⟩)
    · exact ib_nodup_flatMap_disj f tl (List.nodup_append.mp hnd).2.1 h1 h2 hne hyp hyq

theorem IbFrame.errno_ne {ctx : IbCtx} {m : Mem} {os : OSState} (hf : IbFrame ctx m os) :
    os.errnoBlk ≠ ctx.sb ∧ os.errnoBlk ≠ ctx.ibw.stBid ∧ os.errnoBlk ≠ ctx.ibw.winBid := by
  obtain ⟨eblk, heb, hesz, _, _, hek⟩ := hf.libOk.2.2.errnoValid
  refine ⟨fun hsb => ?_, fun hst => ?_, fun hwin => ?_⟩
  · exact (ctx.hInv0.stream_ne_errno ctx.hhas) (hsb.symm.trans hf.errno_eq)
  · obtain ⟨_, hstb0, hstk0, _⟩ := ctx.hibw0.1
    obtain ⟨_, hstblk, _, _, _, hkind_eq, _⟩ := hf.st_meta _ hstb0
    rw [← hst, heb] at hstblk; cases hstblk; rw [hek, hstk0] at hkind_eq; cases hkind_eq
  · rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, _, hwinb0⟩; cases hinj
    obtain ⟨_, hwblk, hsz_eq, _⟩ := hf.win_meta _ hwb0
    rw [← hwin, heb] at hwblk; cases hwblk
    have hwb_lo := ctx.hibw0.2.2.2.1
    have hin_w := inBounds_iff.mp hwinb0
    have hpow : 256 ≤ 2 ^ ctx.ibw.wbits := Nat.pow_le_pow_right (Nat.succ_pos 1) hwb_lo
    omega

theorem IbFrame.restore_zlibInv {ctx : IbCtx} {m m_ret : Mem} {os : OSState}
    (hf : IbFrame ctx m os)
    (hibw_ret : InflateBackInv ctx.prog.tags m_ret (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hblks_ret : ∀ b, m_ret.blocks b = (m.freeStack ctx.stkBlks).blocks b)
    (hpres_ret : ∀ b, (ctx.mInit.blocks b).isSome = true →
      b ≠ ctx.sb → b ≠ ctx.ibw.stBid → b ≠ ctx.ibw.winBid → IbFrameProt ctx b →
      m_ret.blocks b = ctx.mInit.blocks b) :
    ZlibInv ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.v ctx.owned m_ret os := by
  rcases ctx.hInv0 with ⟨hBase0, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg,
    hnd_v, hnd_all, hown, hst, hgz, hstr, hsafe, hrest, hapart, herrno⟩
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := (by
    exact ⟨(List.nodup_append.mp hnd_all).1, (List.nodup_append.mp hnd_all).2.1,
      fun x hx1 hx2 => (List.nodup_append.mp hnd_all).2.2 x hx1 x hx2 rfl⟩ :
    (streamWits.flatMap (·.2.ownedList)).Nodup ∧ (gzWits.flatMap GzWitness.ownedList).Nodup ∧
      ∀ x ∈ streamWits.flatMap (·.2.ownedList), x ∉ gzWits.flatMap GzWitness.ownedList)
  have hsw0_mem : ((ctx.sb, ctx.soff), .inflateBack ctx.ibw) ∈ streamWits := by
    have hex : ∃ p ∈ streamWits, (p.1, p.2.kind) = ((ctx.sb, ctx.soff), .inflateBack) := by
      have hh := ctx.hhas; rw [← hms] at hh; exact List.mem_map.mp hh
    obtain ⟨⟨key', sw'⟩, hp_mem, hp_eq⟩ := hex
    injection hp_eq with h1 h2; subst h1
    cases sw' with
    | deflate _ | inflate _ => cases h2
    | inflateBack ibw' =>
      have hinv' : InflateBackInv ctx.prog.tags ctx.mInit (.ptr ctx.sb ctx.soff) ibw' := (hst _ hp_mem).1
      rwa [hinv'.unique ctx.hibw0] at hp_mem
  have hnot_own_win : ¬ ctx.owned ctx.ibw.winBid := (hst _ hsw0_mem).2.2 ctx.ibw rfl
  have hroG : ∀ b blk, ctx.mInit.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m_ret.blocks b = ctx.mInit.blocks b := by
    intro b blk hbm hgk hgp
    refine hpres_ret b (Option.isSome_iff_exists.mpr ⟨_, hbm⟩) ?_ ?_ ?_
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨blk, hbm, hgk, hgp⟩))))
    · intro heq; subst heq; rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, hsp0, _⟩; cases hinj
      rw [hsb0] at hbm; cases hbm; rw [hsp0] at hgp; cases hgp
    · intro heq; subst heq; obtain ⟨_, hstb0, hstk0, _⟩ := ctx.hibw0.1
      rw [hstb0] at hbm; cases hbm; rw [hstk0] at hgk; cases hgk
    · intro heq; subst heq; rcases ctx.hibw0.2.2.2.2.2.1 with ⟨_, _, _, hinj, hwb0, hwp0, _⟩; cases hinj
      rw [hwb0] at hbm; cases hbm; rw [hwp0] at hgp; cases hgp
  have hBase_ret : BaseInv ctx.m0 ctx.os0 ctx.v ctx.owned m_ret os := by
    obtain ⟨eblk, heb, hesz, heal, hep, hek⟩ := hf.libOk.2.2.errnoValid
    have he_not : os.errnoBlk ∉ ctx.stkBlks := by
      intro hm; obtain ⟨_, hsblk, hsk⟩ := hf.stk_kind _ hm
      rw [heb] at hsblk; cases hsblk; rw [hek] at hsk; cases hsk
    refine ⟨?_, hf.errno_eq.trans hBase0.errnoBlkEq,
      ⟨eblk, (hblks_ret _).trans ((freeStack_blocks_not_mem m ctx.stkBlks he_not).trans heb),
        hesz, heal, hep, hek⟩, ?_, hBase0.emptyNoOwned, ?_⟩
    · intro b hm0b hne
      rcases Option.isSome_iff_exists.mp hm0b with ⟨gblk, hgblk⟩
      obtain ⟨hgp, hgk⟩ := hNonErr b gblk hgblk hne
      have hmb : ctx.mInit.blocks b = some gblk := (hBase0.roGlobals b hm0b hne).trans hgblk
      exact (hroG b gblk hmb hgk hgp).trans (hBase0.roGlobals b hm0b hne)
    · intro b ho
      by_cases hst_eq : b = ctx.ibw.stBid
      · subst hst_eq; obtain ⟨_, hstb, _⟩ := hibw_ret.1; exact Option.isSome_iff_exists.mpr ⟨_, hstb⟩
      · have hinit_act := hBase0.ownedActive b ho
        rwa [hpres_ret b hinit_act (fun h => ctx.hsb_not_own (h ▸ ho)) hst_eq
          (fun h => hnot_own_win (h ▸ ho)) (Or.inl ho)]
    · intro key k hmem
      by_cases hkb : key.1 = ctx.sb
      · rcases ctx.hsb_tc with ⟨_, _, sblk0, hinj, hsb0, _⟩; cases hinj
        obtain ⟨sblk1, hsb1, _⟩ := hf.sb_meta sblk0 hsb0
        rw [hkb, hblks_ret, freeStack_blocks_not_mem m ctx.stkBlks (IbFrame.not_stk_of_init_some (by simp [hsb0])), hsb1]
        rfl
      · have hnot_own : ¬ ctx.owned key.1 := by
          have hh := hmem; rw [← hms] at hh
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hh
          have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
        rw [hpres_ret key.1 (hBase0.streamActive key k hmem) hkb (fun h => hnot_own (h ▸ ctx.hown_st))
          (ctx.hno_win_stream key k hmem) (Or.inr (Or.inl ⟨key, k, hmem, rfl⟩))]
        exact hBase0.streamActive key k hmem
  refine ⟨hBase_ret, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg,
    hnd_v, hnd_all, hown, ?_, ?_, ?_, ?_, ?_, fun b k hbk => by rw [hf.strerror_eq]; exact hapart b k hbk, ?_⟩
  rotate_right
  · obtain ⟨eb, heb, hc⟩ := herrno
    obtain ⟨hne1, hne2, hne3⟩ := hf.errno_ne
    rw [hf.errno_eq] at hne1 hne2 hne3
    have hm0 : (ctx.m0.blocks ctx.osInit.errnoBlk).isSome = true := by
      obtain ⟨b0, hb0, _⟩ := hAll.base.errno_blk
      rw [hBase0.errnoBlkEq]; simp [hb0]
    refine ⟨eb, ?_, hc⟩
    rw [hf.errno_eq, hpres_ret _ (by simp [heb]) hne1 hne2 hne3 (Or.inr (Or.inr (Or.inl hm0)))]
    exact heb
  · intro p hp
    obtain ⟨hp_inv, hp_no, hp_nw⟩ := hst p hp
    refine ⟨?_, hp_no, hp_nw⟩
    by_cases hpsb : p.1 = (ctx.sb, ctx.soff)
    · have hnd_fst : (streamWits.map Prod.fst).Nodup := by
        have heq : streamWits.map Prod.fst = ctx.v.streams.map Prod.fst := by
          rw [← hms, List.map_map]; rfl
        rw [heq]; exact hnd_v.1
      have hp_eq := ib_nodup_fst_eq streamWits hnd_fst hp hsw0_mem hpsb
      rw [hp_eq]; exact hibw_ret
    · have hv_p : (p.1, p.2.kind) ∈ ctx.v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hp_ne_sb : p.1.1 ≠ ctx.sb := fun h => hpsb (ctx.hsb_unique p.1 p.2.kind hv_p h)
      have hp_ne_st : p.1.1 ≠ ctx.ibw.stBid := fun h => hp_no (h ▸ ctx.hown_st)
      have hp_ne_win : p.1.1 ≠ ctx.ibw.winBid := ctx.hno_win_stream p.1 p.2.kind hv_p
      have hp_some : (ctx.mInit.blocks p.1.1).isSome = true := hBase0.streamActive p.1 p.2.kind hv_p
      have hp_blk_eq : m_ret.blocks p.1.1 = ctx.mInit.blocks p.1.1 :=
        hpres_ret p.1.1 hp_some hp_ne_sb hp_ne_st hp_ne_win (Or.inr (Or.inl ⟨p.1, p.2.kind, hv_p, rfl⟩))
      have hp_own_eq : ∀ y ∈ p.2.ownedList, m_ret.blocks y = ctx.mInit.blocks y := by
        intro y hy
        have hy_own : ctx.owned y := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
        obtain ⟨_, hyb, _⟩ := hp_inv.owned_heap y hy
        have hy_ne_st : y ≠ ctx.ibw.stBid := by
          intro hy_eq; subst hy_eq
          exact ib_nodup_flatMap_disj (·.2.ownedList) streamWits hnd_sflat hp hsw0_mem
            (fun he => hpsb (congrArg Prod.fst he)) hy
            (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])
        exact hpres_ret y (Option.isSome_iff_exists.mpr ⟨_, hyb⟩) (fun h => ctx.hsb_not_own (h ▸ hy_own))
          hy_ne_st (fun h => hnot_own_win (h ▸ hy_own)) (Or.inl hy_own)
      have hsa : readField? ctx.prog.tags m_ret (.ptr p.1.1 p.1.2) "z_stream_s" "state" =
            readField? ctx.prog.tags ctx.mInit (.ptr p.1.1 p.1.2) "z_stream_s" "state" ∧
          readField? ctx.prog.tags m_ret (.ptr p.1.1 p.1.2) "z_stream_s" "zalloc" =
            readField? ctx.prog.tags ctx.mInit (.ptr p.1.1 p.1.2) "z_stream_s" "zalloc" ∧
          readField? ctx.prog.tags m_ret (.ptr p.1.1 p.1.2) "z_stream_s" "zfree" =
            readField? ctx.prog.tags ctx.mInit (.ptr p.1.1 p.1.2) "z_stream_s" "zfree" ∧
          readField? ctx.prog.tags m_ret (.ptr p.1.1 p.1.2) "z_stream_s" "opaque" =
            readField? ctx.prog.tags ctx.mInit (.ptr p.1.1 p.1.2) "z_stream_s" "opaque" :=
        ⟨readField?_congr_block _ hp_blk_eq, readField?_congr_block _ hp_blk_eq,
         readField?_congr_block _ hp_blk_eq, readField?_congr_block _ hp_blk_eq⟩
      rcases p with ⟨psb, dw | iw2 | ibw2⟩
      · refine ⟨DeflateStateInv.congr_blocks hp_own_eq
          ⟨hsa.1, hsa.2.1, hsa.2.2.1, hsa.2.2.2, readField?_congr_block _ hp_blk_eq⟩ hp_inv.1, ?_⟩
        obtain ⟨dt, hdt⟩ := hp_inv.2.1
        exact ⟨⟨dt, by rw [readIntField?_congr_block _ hp_blk_eq]; exact hdt⟩,
          DeflateRestSlack.congr_block
            (hp_own_eq dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList])) hp_inv.2.2⟩
      · exact InflateStateInv.congr_blocks rfl hp_own_eq hsa hroG hp_inv
      · dsimp only [StreamStateInv, StreamWit.kind] at hp_inv ⊢
        have hwin2 : Writable m_ret (.ptr ibw2.winBid ibw2.winOff) (2 ^ ibw2.wbits) := by
          rcases hp_inv.2.2.2.2.2.1 with ⟨_, _, wblk2, hinj, hwb2, hwp2, hwinb2⟩; cases hinj
          by_cases hw_eq : ibw2.winBid = ctx.ibw.winBid
          · obtain ⟨wblk_m, hwblk_m, hsz_m, _, hp_m, _⟩ := hf.win_meta wblk2 (hw_eq ▸ hwb2)
            have hwnot := IbFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hwb2⟩)
            have hwb_r : m_ret.blocks ibw2.winBid = some wblk_m :=
              (hblks_ret _).trans ((freeStack_blocks_not_mem m ctx.stkBlks hwnot).trans (hw_eq.symm ▸ hwblk_m))
            exact ⟨ibw2.winBid, ibw2.winOff, wblk_m, rfl, hwb_r, hp_m.trans hwp2,
              by simpa [Mem.inBounds, hsz_m] using hwinb2⟩
          · by_cases hs_eq : ibw2.winBid = ctx.sb
            · obtain ⟨wblk_m, hwblk_m, hsz_m, _, hp_m, _⟩ := hf.sb_meta wblk2 (hs_eq ▸ hwb2)
              have hwnot := IbFrame.not_stk_of_init_some (ctx := ctx) (Option.isSome_iff_exists.mpr ⟨_, hwb2⟩)
              have hwb_r : m_ret.blocks ibw2.winBid = some wblk_m :=
                (hblks_ret _).trans ((freeStack_blocks_not_mem m ctx.stkBlks hwnot).trans (hs_eq.symm ▸ hwblk_m))
              exact ⟨ibw2.winBid, ibw2.winOff, wblk_m, rfl, hwb_r, hp_m.trans hwp2,
                by simpa [Mem.inBounds, hsz_m] using hwinb2⟩
            · have hnw2 : ¬ ctx.owned ibw2.winBid := hp_nw ibw2 rfl
              have hwb_r := hpres_ret ibw2.winBid (Option.isSome_iff_exists.mpr ⟨_, hwb2⟩) hs_eq
                (fun h => hnw2 (h ▸ ctx.hown_st)) hw_eq
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨psb, ibw2, hv_p, hpsb, hp_inv, rfl⟩)))))
              exact ⟨ibw2.winBid, ibw2.winOff, wblk2, rfl, hwb_r.trans hwb2, hwp2, hwinb2⟩
        exact InflateBackInv.congr_blocks
          (hp_own_eq ibw2.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList]))
          hwin2 hsa hp_inv
  · intro gw hgw
    refine GzStateInv.congr_blocks (fun y hy => ?_) hroG (hgz gw hgw)
    obtain ⟨_, hyb, _⟩ := (hgz gw hgw).owned_heap y hy
    have hy_own : ctx.owned y := (hown y).mpr (mem_allOwnedList_of_gz hgw hy)
    have hy_ne_st : y ≠ ctx.ibw.stBid := fun h => by
      subst h
      exact hdisj_sg ctx.ibw.stBid
        (List.mem_flatMap.mpr ⟨_, hsw0_mem, by simp [StreamWit.ownedList, InflateBackWitness.ownedList]⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩)
    exact hpres_ret y (Option.isSome_iff_exists.mpr ⟨_, hyb⟩) (fun h => ctx.hsb_not_own (h ▸ hy_own))
      hy_ne_st (fun h => hnot_own_win (h ▸ hy_own)) (Or.inl hy_own)
  · intro b hb
    rw [hf.strerror_eq] at hb
    obtain ⟨hno, hm0b, hne, sblk, hsblk, hgk, hgp⟩ := hstr b hb
    exact ⟨hno, hm0b, fun he => hne (he.trans hf.errno_eq), sblk,
      (hroG b sblk hsblk hgk hgp).trans hsblk, hgk, hgp⟩
  · intro gb hgb
    obtain ⟨gw, hgw, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits.map GzWitness.gzBid by rw [hmg]; exact hgb)
    have hyg : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    obtain ⟨_, hyb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid hyg
    have hy_own : ctx.owned gw.gzBid := (hown _).mpr (mem_allOwnedList_of_gz hgw hyg)
    have hy_ne_st : gw.gzBid ≠ ctx.ibw.stBid := fun h => hdisj_sg ctx.ibw.stBid
      (List.mem_flatMap.mpr ⟨_, hsw0_mem, by simp [StreamWit.ownedList, InflateBackWitness.ownedList]⟩)
      (List.mem_flatMap.mpr ⟨gw, hgw, h ▸ hyg⟩)
    exact (hsafe gw.gzBid hgb).congr_block (hpres_ret gw.gzBid (Option.isSome_iff_exists.mpr ⟨_, hyb⟩)
      (fun h => ctx.hsb_not_own (h ▸ hy_own)) hy_ne_st (fun h => hnot_own_win (h ▸ hy_own)) (Or.inl hy_own)) hf.strerror_eq
  · intro gb hgb
    obtain ⟨gw, hgw, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits.map GzWitness.gzBid by rw [hmg]; exact hgb)
    have hyg : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    obtain ⟨_, hyb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid hyg
    have hy_own : ctx.owned gw.gzBid := (hown _).mpr (mem_allOwnedList_of_gz hgw hyg)
    have hy_ne_st : gw.gzBid ≠ ctx.ibw.stBid := fun h => hdisj_sg ctx.ibw.stBid
      (List.mem_flatMap.mpr ⟨_, hsw0_mem, by simp [StreamWit.ownedList, InflateBackWitness.ownedList]⟩)
      (List.mem_flatMap.mpr ⟨gw, hgw, h ▸ hyg⟩)
    exact (hrest gw.gzBid hgb).congr_block (hpres_ret gw.gzBid (Option.isSome_iff_exists.mpr ⟨_, hyb⟩)
      (fun h => ctx.hsb_not_own (h ▸ hy_own)) hy_ne_st (fun h => hnot_own_win (h ▸ hy_own)) (Or.inl hy_own))

theorem IbFrame.exit_to_contractPost {ctx : IbCtx} {m m_ret : Mem} {os : OSState}
    {args : List Val} {r : BitVec 32}
    (hf : IbFrame ctx m os)
    (hargs : ∃ a1 a2 a3 a4, args = [.ptr ctx.sb ctx.soff, a1, a2, a3, a4])
    (hibw_exit : InflateBackInv ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hblks_ret : ∀ b, m_ret.blocks b = (m.freeStack ctx.stkBlks).blocks b) :
    ∃ owned' v',
      inflateBack_contract.post ctx.prog.tags ctx.owned ctx.v ctx.mInit args (.int .i32 r) m_ret v' ∧
      (∀ key k, (key, k) ∈ ctx.v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match inflateBack_contract.paramTys[0]?.map CTy.unqual with
           | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m_ret.readBytes key.1 key.2 (sizeofTy ctx.prog.tags (.structTy "z_stream_s")) =
        ctx.mInit.readBytes key.1 key.2 (sizeofTy ctx.prog.tags (.structTy "z_stream_s"))) ∧
      ZlibInv ctx.prog ctx.gEnv ctx.m0 ctx.os0 v' owned' m_ret os ∧
      OwnedFresh ctx.mInit ctx.owned owned' ∧
      OSStepPreserved ctx.mInit ctx.osInit os ∧
      FramePreserved ctx.mInit m_ret (fun b =>
        ctx.owned b ∨ owned' b ∨
        inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit args b ∨
        (ctx.userWrite b ∨ ctx.userIn b) ∨ b = ctx.osInit.errnoBlk ∨
        ctx.osInit.strerrorBlk = some b ∨ os.strerrorBlk = some b) ∧
      NoHeapLeak ctx.mInit m_ret owned' ∧
      (v'.isEmpty → ∀ b, ¬ owned' b) := by
  rcases hargs with ⟨a1, a2, a3, a4, rfl⟩
  have hpres_ret : ∀ b, (ctx.mInit.blocks b).isSome = true →
      b ≠ ctx.sb → b ≠ ctx.ibw.stBid → b ≠ ctx.ibw.winBid → IbFrameProt ctx b →
      m_ret.blocks b = ctx.mInit.blocks b := by
    intro b hb h1 h2 h3 hp
    rw [hblks_ret b, freeStack_blocks_not_mem m ctx.stkBlks (IbFrame.not_stk_of_init_some hb)]
    exact hf.pres_other b hb h1 h2 h3 hp
  have hnew_ret : ∀ b blk, ctx.mInit.blocks b = none → m_ret.blocks b = some blk →
      blk.kind ≠ .heap ∧ (¬ ctx.userWrite b → ¬ ctx.userIn b → blk.kind = .global ∧ blk.perm = .ro) := by
    intro b blk hnone hs
    rw [hblks_ret b] at hs
    by_cases hmem : b ∈ ctx.stkBlks
    · obtain ⟨sblk, hsblk, hsk⟩ := hf.stk_kind b hmem
      rw [freeStack_blocks_mem_stack m ctx.stkBlks hmem hsblk hsk] at hs; cases hs
    · rw [freeStack_blocks_not_mem m ctx.stkBlks hmem] at hs
      exact hf.new_ro b blk hnone hs hmem
  have hibw_ret : InflateBackInv ctx.prog.tags m_ret (.ptr ctx.sb ctx.soff) ctx.ibw := by
    have hwin_r : Writable m_ret (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits) := by
      rcases hibw_exit.2.2.2.2.2.1 with ⟨_, _, wblk, hinj, hwb, hwp, hwin⟩; cases hinj
      exact ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk, rfl, (hblks_ret _).trans hwb, hwp, hwin⟩
    have hsa_r : readField? ctx.prog.tags m_ret (.ptr ctx.sb ctx.soff) "z_stream_s" "state" =
          readField? ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb ctx.soff) "z_stream_s" "state" ∧
        readField? ctx.prog.tags m_ret (.ptr ctx.sb ctx.soff) "z_stream_s" "zalloc" =
          readField? ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb ctx.soff) "z_stream_s" "zalloc" ∧
        readField? ctx.prog.tags m_ret (.ptr ctx.sb ctx.soff) "z_stream_s" "zfree" =
          readField? ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb ctx.soff) "z_stream_s" "zfree" ∧
        readField? ctx.prog.tags m_ret (.ptr ctx.sb ctx.soff) "z_stream_s" "opaque" =
          readField? ctx.prog.tags (m.freeStack ctx.stkBlks) (.ptr ctx.sb ctx.soff) "z_stream_s" "opaque" :=
      ⟨readField?_congr_block _ (hblks_ret _), readField?_congr_block _ (hblks_ret _),
       readField?_congr_block _ (hblks_ret _), readField?_congr_block _ (hblks_ret _)⟩
    exact InflateBackInv.congr_blocks (hblks_ret _) hwin_r hsa_r hibw_exit
  have hmod_sb : inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit
      [.ptr ctx.sb ctx.soff, a1, a2, a3, a4] ctx.sb := by
    dsimp only [inflateBack_contract, writesStream, writes]
    exact ⟨.ptr ctx.sb ctx.soff, .head _, rfl⟩
  have hmod_win : inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit
      [.ptr ctx.sb ctx.soff, a1, a2, a3, a4] ctx.ibw.winBid := by
    dsimp only [inflateBack_contract, writesStream, writes]
    rw [ctx.hibw0.2.2.2.2.2.2.1, Option.getD_some, ctx.hibw0.2.2.2.2.2.2.2.2.2.2.1, Option.getD_some]
    exact ⟨.ptr ctx.ibw.winBid ctx.ibw.winOff, .tail _ (.head _), rfl⟩
  have hfp_final : FramePreserved ctx.mInit m_ret (fun b =>
      ctx.owned b ∨ ctx.owned b ∨
      inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit
        [.ptr ctx.sb ctx.soff, a1, a2, a3, a4] b ∨
      (ctx.userWrite b ∨ ctx.userIn b) ∨ b = ctx.osInit.errnoBlk ∨
      ctx.osInit.strerrorBlk = some b ∨ os.strerrorBlk = some b) := by
    refine ⟨fun b hsome hna => hpres_ret b hsome
      (fun h => hna (Or.inr (Or.inr (Or.inl (h ▸ hmod_sb)))))
      (fun h => hna (Or.inl (h ▸ ctx.hown_st)))
      (fun h => hna (Or.inr (Or.inr (Or.inl (h ▸ hmod_win)))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h => hna (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))),
        fun h => hna (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h)))))⟩))))),
      fun b blk hnone hs hna => (hnew_ret b blk hnone hs).2
        (fun h => hna (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))))
        (fun h => hna (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))))⟩
  have hnhl : NoHeapLeak ctx.mInit m_ret ctx.owned := by
    intro b blk hs hk
    cases hm0b : ctx.mInit.blocks b with
    | some _ => exact Or.inl rfl
    | none => exact absurd hk (hnew_ret b blk hm0b hs).1
  have hos_step : OSStepPreserved ctx.mInit ctx.osInit os :=
    ⟨hf.errno_eq, hf.budget_mono, fun b hb => Or.inl (hf.strerror_eq ▸ hb)⟩
  have hInv_ret := hf.restore_zlibInv hibw_ret hblks_ret hpres_ret
  have hnt_streams : ∀ key k, (key, k) ∈ ctx.v.streams →
      ([Val.ptr ctx.sb ctx.soff, a1, a2, a3, a4][0]? ≠ some (.ptr key.1 key.2) ∨
        (match inflateBack_contract.paramTys[0]?.map CTy.unqual with
         | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
      m_ret.readBytes key.1 key.2 (sizeofTy ctx.prog.tags (.structTy "z_stream_s")) =
      ctx.mInit.readBytes key.1 key.2 (sizeofTy ctx.prog.tags (.structTy "z_stream_s")) := by
    intro key k hmem hnt
    have hne_key : key ≠ (ctx.sb, ctx.soff) := by
      rcases hnt with hne | hty
      · intro heq; subst heq; exact hne rfl
      · dsimp only [inflateBack_contract, Option.map, CTy.unqual] at hty
        exact False.elim (hty rfl)
    have hne_sb : key.1 ≠ ctx.sb := fun h => hne_key (ctx.hsb_unique key k hmem h)
    have hnot_own : ¬ ctx.owned key.1 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hno, _, _⟩ := ctx.hInv0.lookup_stream hmem
      exact hno
    have hne_st : key.1 ≠ ctx.ibw.stBid := fun h => hnot_own (h ▸ ctx.hown_st)
    have hne_win : key.1 ≠ ctx.ibw.winBid := ctx.hno_win_stream key k hmem
    have hbeq : m_ret.blocks key.1 = ctx.mInit.blocks key.1 :=
      hpres_ret key.1 (ctx.hInv0.stream_blk_some hmem) hne_sb hne_st hne_win
        (Or.inr (Or.inl ⟨key, k, hmem, rfl⟩))
    simp [Mem.readBytes, hbeq]
  exact ⟨ctx.owned, ctx.v, by simp [Zlib.Infback.inflateBack_contract], hnt_streams, hInv_ret,
    fun _ ho => Or.inl ho, hos_step, hfp_final, hnhl, fun hv_emp => hInv_ret.empty_owned hv_emp⟩

/-! ## 2. Mode Constants, Flat State Records, and Core Invariants -/

abbrev MODE_TYPE   : Nat := 16191
abbrev MODE_STORED : Nat := 16193
abbrev MODE_TABLE  : Nat := 16196
abbrev MODE_LEN    : Nat := 16200
abbrev MODE_DONE   : Nat := 16208
abbrev MODE_BAD    : Nat := 16209

def isActiveMode (m : Nat) : Prop :=
  m = MODE_TYPE ∨ m = MODE_STORED ∨ m = MODE_TABLE ∨ m = MODE_LEN

instance (m : Nat) : Decidable (isActiveMode m) := by
  unfold isActiveMode; infer_instance

structure CodeVal where
  op   : BitVec 8
  bits : BitVec 8
  val  : BitVec 16

structure IbRegs where
  ret   : Val
  len   : Val
  from_ : Val
  copy  : Val
  bits  : Nat
  hold  : Nat
  left  : Nat
  have_ : Nat
  put   : Val

def mkIbRegs (ctx : IbCtx) (rv : IbRegs) : RegEnv :=
  [ ("ret", rv.ret, .int .i32),
    ("len", rv.len, .int .u32),
    ("from", rv.from_, .ptr (.int .u8)),
    ("copy", rv.copy, .int .u32),
    ("bits", .int .u32 (BitVec.ofNat 32 rv.bits), .int .u32),
    ("hold", .int .u64 (BitVec.ofNat 64 rv.hold), .int .u64),
    ("left", .int .u32 (BitVec.ofNat 32 rv.left), .int .u32),
    ("have", .int .u32 (BitVec.ofNat 32 rv.have_), .int .u32),
    ("put", rv.put, .ptr (.int .u8)),
    ("state", .ptr ctx.ibw.stBid 0, infStatePtrTy),
    ("out_desc", ctx.outDesc, .ptr .void),
    ("out", .fnPtr ctx.outSym, outFuncParamTy),
    ("in_desc", ctx.inDesc, .ptr .void),
    ("in", .fnPtr ctx.inSym, inFuncParamTy),
    ("strm", .ptr ctx.sb ctx.soff, strmParamTy) ]

@[simp] theorem mkIbRegs_length (ctx : IbCtx) (rv : IbRegs) :
    (mkIbRegs ctx rv).length = 15 := rfl

@[simp] theorem ibStkEnv_length (ctx : IbCtx) :
    ctx.stkEnv.length = 3 := rfl

structure IbFields where
  mode     : Nat
  last     : Nat
  whave    : Nat
  length   : Nat
  offset   : Nat
  extra    : Nat
  lencode  : Val
  distcode : Val
  lenbits  : Nat
  distbits : Nat
  ncode    : Nat
  nlen     : Nat
  ndist    : Nat
  shave    : Nat
  snext    : Val

structure IbStkVals where
  next : Val
  here : Option CodeVal
  last : Option CodeVal

theorem IbCtx.blocks_disj (ctx : IbCtx) :
    ctx.sb ≠ ctx.ibw.stBid ∧ ctx.sb ≠ ctx.ibw.winBid ∧ ctx.ibw.winBid ≠ ctx.ibw.stBid :=
  ⟨fun h => ctx.hsb_not_own (h ▸ ctx.hown_st),
   fun h => ctx.hibw0.2.1 (by simp [PtrBlock, h]),
   ctx.hibw0.2.2.1⟩

def IbInBuf (ctx : IbCtx) (m : Mem) (have_ : Nat) (nextVal : Val) : Prop :=
  (nextVal = .null ∨ ∃ b o, nextVal = .ptr b o) ∧
  (have_ = 0 ∨
    (0 < have_ ∧ ∃ ib io,
      nextVal = .ptr ib io ∧
      Readable m (.ptr ib io) have_ ∧
      ib ≠ ctx.ibw.winBid ∧ ib ≠ ctx.sb ∧ ib ≠ ctx.ibw.stBid ∧
      ib ∉ ctx.stkBlks ∧ ¬ ctx.userWrite ib))

def IbWin (ctx : IbCtx) (m : Mem) (whave left : Nat) (put : Val) : Prop :=
  (whave = 0 ∨ whave = 2 ^ ctx.ibw.wbits) ∧
  left ≤ 2 ^ ctx.ibw.wbits ∧
  put = .ptr ctx.ibw.winBid (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))) ∧
  Readable m (.ptr ctx.ibw.winBid ctx.ibw.winOff)
    (if whave = 0 then 2 ^ ctx.ibw.wbits - left else 2 ^ ctx.ibw.wbits)

/-- A pointer-valued late field: typed, or still uninitialised (`.undef`). A named `def` so that
`omega` does not case-split on it. -/
def IbPtrOK (ty : CTy) (v : Val) : Prop := ValScalarTyped ty v ∨ v = .undef

/-- `P → Q` for a late-field read-back clause (`P` = "the field is known"). A named `def` so that
`omega` ignores these hypotheses. -/
def IbKnown (P Q : Prop) : Prop := P → Q

/-- State-field facts. `mode`, `last`, `whave` always read back. The late fields (`length`,
`offset`, `extra`, `lencode`, `distcode`, `lenbits`, `distbits`, `ncode`, `nlen`, `ndist`, `have`,
`next`) may be uninitialised (after `inflateBackInit_`): a value `2 ^ 32` (resp. `.undef`) in the
flat record means "unknown", and the read clause is only required for known values. Storing a
`u32` (resp. pointer) value makes the field known. -/
def IbStateAt (ctx : IbCtx) (m : Mem) (sf : IbFields) : Prop :=
  let b := ctx.ibw.stBid
  let t := ctx.prog.tags
  sf.mode < 2 ^ 32 ∧ (sf.last = 0 ∨ sf.last = 1) ∧ sf.whave ≤ 2 ^ ctx.ibw.wbits ∧
  sf.length ≤ 2 ^ 32 ∧ sf.offset ≤ 2 ^ 32 ∧ sf.extra ≤ 2 ^ 32 ∧
  sf.lenbits ≤ 2 ^ 32 ∧ sf.distbits ≤ 2 ^ 32 ∧
  sf.ncode ≤ 2 ^ 32 ∧ sf.nlen ≤ 2 ^ 32 ∧ sf.ndist ≤ 2 ^ 32 ∧ sf.shave ≤ 2 ^ 32 ∧
  IbPtrOK (.ptr codeConstTy) sf.lencode ∧
  IbPtrOK (.ptr codeConstTy) sf.distcode ∧
  IbPtrOK (.ptr codeCTy) sf.snext ∧
  Sem.readVal t m b 8 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.mode)) ∧
  Sem.readVal t m b 12 (.int .i32) = some (.int .i32 (BitVec.ofNat 32 sf.last)) ∧
  Sem.readVal t m b 76 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.whave)) ∧
  IbKnown (sf.length < 2 ^ 32)
    (Sem.readVal t m b 108 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.length))) ∧
  IbKnown (sf.offset < 2 ^ 32)
    (Sem.readVal t m b 112 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.offset))) ∧
  IbKnown (sf.extra < 2 ^ 32)
    (Sem.readVal t m b 116 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.extra))) ∧
  IbKnown (sf.lencode ≠ .undef) (Sem.readVal t m b 120 (.ptr codeConstTy) = some sf.lencode) ∧
  IbKnown (sf.distcode ≠ .undef) (Sem.readVal t m b 128 (.ptr codeConstTy) = some sf.distcode) ∧
  IbKnown (sf.lenbits < 2 ^ 32)
    (Sem.readVal t m b 136 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.lenbits))) ∧
  IbKnown (sf.distbits < 2 ^ 32)
    (Sem.readVal t m b 140 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.distbits))) ∧
  IbKnown (sf.ncode < 2 ^ 32)
    (Sem.readVal t m b 144 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.ncode))) ∧
  IbKnown (sf.nlen < 2 ^ 32)
    (Sem.readVal t m b 148 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.nlen))) ∧
  IbKnown (sf.ndist < 2 ^ 32)
    (Sem.readVal t m b 152 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.ndist))) ∧
  IbKnown (sf.shave < 2 ^ 32)
    (Sem.readVal t m b 156 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.shave))) ∧
  IbKnown (sf.snext ≠ .undef) (Sem.readVal t m b 160 (.ptr codeCTy) = some sf.snext)

def CodeCellAt (tags : TypeEnv) (m : Mem) (b : BlockId) (cv? : Option CodeVal) : Prop :=
  (∃ blk, m.blocks b = some blk ∧ blk.size = 4 ∧ blk.align = 2 ∧
    blk.perm = .rw ∧ blk.kind = .stack ∧ blk.baseAddr.toNat % 2 = 0) ∧
  ∀ cv, cv? = some cv →
    Sem.readVal tags m b 0 (.int .u8) = some (.int .u8 cv.op) ∧
    Sem.readVal tags m b 1 (.int .u8) = some (.int .u8 cv.bits) ∧
    Sem.readVal tags m b 2 (.int .u16) = some (.int .u16 cv.val)

def IbStkAt (ctx : IbCtx) (m : Mem) (sv : IbStkVals) : Prop :=
  (∃ nblk, m.blocks ctx.nextBid = some nblk ∧ nblk.size = 8 ∧ nblk.align = 8 ∧
    nblk.perm = .rw ∧ nblk.kind = .stack ∧ nblk.baseAddr.toNat % 8 = 0) ∧
  Sem.readVal ctx.prog.tags m ctx.nextBid 0 u8ConstPtrTy = some sv.next ∧
  CodeCellAt ctx.prog.tags m ctx.hereBid sv.here ∧
  CodeCellAt ctx.prog.tags m ctx.lastBid sv.last

structure IbCore (ctx : IbCtx) (strict : Bool)
    (rv : IbRegs) (sf : IbFields) (sv : IbStkVals) (s : SymState) : Prop where
  regs_eq   : s.regs = mkIbRegs ctx rv
  stack_eq  : s.stack = ctx.stkEnv
  bud_ok    : strict = true → s.os.readBudget.isSome = true
  frame     : IbFrame ctx s.mem s.os
  sb_tc     : TypedCell ctx.prog.tags s.mem (.ptr ctx.sb ctx.soff) (.structTy "z_stream_s")
  ibw_inv   : InflateBackInv ctx.prog.tags s.mem (.ptr ctx.sb ctx.soff) ctx.ibw
  ret_ty    : ValScalarTyped (.int .i32) rv.ret ∨ rv.ret = .undef
  len_ty    : ValScalarTyped (.int .u32) rv.len ∨ rv.len = .undef
  from_ty   : ValScalarTyped (.ptr (.int .u8)) rv.from_ ∨ rv.from_ = .undef
  copy_ty   : ValScalarTyped (.int .u32) rv.copy ∨ rv.copy = .undef
  bits_le   : rv.bits ≤ 56
  hold_lt   : rv.hold < 2 ^ rv.bits
  have_lt   : rv.have_ < 2 ^ 32
  state_at  : IbStateAt ctx s.mem sf
  stk_at    : IbStkAt ctx s.mem sv
  in_buf    : IbInBuf ctx s.mem rv.have_ sv.next
  win_ok    : IbWin ctx s.mem sf.whave rv.left rv.put

def IbLenTables (ctx : IbCtx) (m : Mem) (sf : IbFields) : Prop :=
  1 ≤ sf.lenbits ∧ sf.lenbits ≤ 10 ∧
  1 ≤ sf.distbits ∧ sf.distbits ≤ 8 ∧
  (∃ lcnt ≤ 1332,
    DisjointFrom sf.lencode (fun b => b = ctx.ibw.winBid) ∧
    ((∃ startIdx, sf.lencode = .ptr ctx.ibw.stBid (Int64.ofNat (1384 + 4 * startIdx)) ∧
        startIdx + lcnt ≤ 1732) ∨
     (∃ b_lf, ctx.gEnv.lookup "lenfix" = some (b_lf, codeConstTy.array (some 512)) ∧
        sf.lencode = .ptr b_lf 0 ∧ lcnt = 512)) ∧
    PrefixCodeTable ctx.prog.tags m sf.lencode sf.lenbits lcnt false) ∧
  (∃ dcnt ≤ 400,
    DisjointFrom sf.distcode (fun b => b = ctx.ibw.winBid) ∧
    ((∃ startIdx, sf.distcode = .ptr ctx.ibw.stBid (Int64.ofNat (1384 + 4 * startIdx)) ∧
        startIdx + dcnt ≤ 1732) ∨
     (∃ b_df, ctx.gEnv.lookup "distfix" = some (b_df, codeConstTy.array (some 32)) ∧
        sf.distcode = .ptr b_df 0 ∧ dcnt = 32)) ∧
    PrefixCodeTable ctx.prog.tags m sf.distcode sf.distbits dcnt true)

theorem IbLenTables.lencode_ne {ctx : IbCtx} {m : Mem} {sf : IbFields} (h : IbLenTables ctx m sf) :
    sf.lencode ≠ .undef := by
  obtain ⟨_, _, _, _, ⟨_, _, _, hor, _⟩, _⟩ := h
  rcases hor with ⟨_, he, _⟩ | ⟨_, _, he, _⟩ <;> rw [he] <;> exact fun h => Val.noConfusion h

theorem IbLenTables.distcode_ne {ctx : IbCtx} {m : Mem} {sf : IbFields} (h : IbLenTables ctx m sf) :
    sf.distcode ≠ .undef := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, hor, _⟩⟩ := h
  rcases hor with ⟨_, he, _⟩ | ⟨_, _, he, _⟩ <;> rw [he] <;> exact fun h => Val.noConfusion h

theorem IbLenTables.lenbits_lt {ctx : IbCtx} {m : Mem} {sf : IbFields} (h : IbLenTables ctx m sf) :
    sf.lenbits < 2 ^ 32 := Nat.lt_of_le_of_lt h.2.1 (by decide)

theorem IbLenTables.distbits_lt {ctx : IbCtx} {m : Mem} {sf : IbFields} (h : IbLenTables ctx m sf) :
    sf.distbits < 2 ^ 32 := Nat.lt_of_le_of_lt h.2.2.2.1 (by decide)

def GotoLeavePost (ctx : IbCtx) (strict : Bool) (s : SymState) : Prop :=
  ∃ rv sf sv r, rv.ret = .int .i32 r ∧ IbCore ctx strict rv sf sv s

def infbackProgMeas (os : OSState) (have_ bits : Nat) : Nat :=
  os.readBudget.getD 0 * 2 ^ 38 + (8 * have_ + bits)

noncomputable def ibMeas (ctx : IbCtx) (s : SymState) : Nat :=
  let mode := (readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode").getD 0
  if isActiveMode mode then
    let hv := match s.regs.lookup "have" with
      | some (.int .u32 bv, _) => bv.toNat
      | _ => 0
    let bi := match s.regs.lookup "bits" with
      | some (.int .u32 bv, _) => bv.toNat
      | _ => 0
    1 + infbackProgMeas s.os hv bi
  else 0

def IbLoopInv (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv,
    IbCore ctx strict rv sf sv s ∧
    (strict = true → n = ibMeas ctx s) ∧
    (isActiveMode sf.mode → rv.bits < 8) ∧
    (sf.mode = MODE_LEN → IbLenTables ctx s.mem sf)

/-! ## 3. Measure, Layout, & Congruence Lemmas -/

theorem readField?_inflate_state_eq {ctx : IbCtx} {m : Mem} {fld : String}
    {fd : FieldDesc} (hf : inflateStateSchema.field? fld = some fd := by zlib_schema_field_tac) :
    readField? ctx.prog.tags m (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
      Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat fd.off) fd.ty := by
  have hok := inflateStateLayoutOK_of_init ctx.h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (fd.off, fd.ty) := by
    rw [← hname]; exact hok.fieldLayoutSome fd hmem
  unfold readField?
  simp only [hfl, bind, Option.bind]
  have h0 : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off := by
    have : (0 : Int64).toInt = 0 := rfl
    rw [this, Int.zero_add]; rfl
  rw [h0]

theorem readField?_z_stream_eq {ctx : IbCtx} {m : Mem} {fld : String}
    {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd := by zlib_schema_field_tac) :
    readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" fld =
      Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff fd.off) fd.ty := by
  have hok := zStreamLayoutOK_of_init ctx.h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? ctx.prog.tags (.structTy "z_stream_s") fld = some (fd.off, fd.ty) := by
    rw [← hname]; exact hok.fieldLayoutSome fd hmem
  unfold readField? IbCtx.sOff
  simp only [hfl, bind, Option.bind]

theorem st_block_meta_of_ibw {ctx : IbCtx} {m : Mem}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw) :
    ∃ stblk, m.blocks ctx.ibw.stBid = some stblk ∧
      stblk.kind = .heap ∧ stblk.perm = .rw ∧ 8328 ≤ stblk.size ∧
      8 ≤ stblk.align ∧ stblk.baseAddr.toNat % 8 = 0 := by
  obtain ⟨stblk, hstb, hkind, hperm, hsz, hal⟩ := hibw.1
  have hrf_win := hibw.2.2.2.2.2.2.2.2.2.2.1
  rw [readField?_inflate_state_eq] at hrf_win
  dsimp only at hrf_win
  have hal0 := isAligned_8_of_readVal_ptr_88 hstb hrf_win
  unfold Mem.isAligned at hal0
  have h0 : (0 : Int64).toInt = 0 := rfl
  simp only [h0, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal0
  exact ⟨stblk, hstb, hkind, hperm, hsz, hal, by omega⟩

theorem readVal_eq_of_memMutRange_disjoint_ib {tags : TypeEnv} {m m' : Mem}
    {b : BlockId} {lo hi : Nat} {blk : Block} {pOff : Int64} {ty : CTy}
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk)
    (hp0 : 0 ≤ pOff.toInt) (hp_sz : pOff.toInt.toNat + sizeofTy tags ty ≤ blk.size)
    (hdisj : hi ≤ pOff.toInt.toNat ∨ pOff.toInt.toNat + sizeofTy tags ty ≤ lo) :
    Sem.readVal tags m' b pOff ty = Sem.readVal tags m b pOff ty := by
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hb
  have hrb : ∀ len, len ≤ sizeofTy tags ty → m'.readBytes b pOff len = m.readBytes b pOff len := by
    intro len hlen
    have hin : Mem.inBounds blk pOff len = true := inBounds_iff.mpr ⟨hp0, by omega⟩
    have hin' : Mem.inBounds blk' pOff len = true := by simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some; apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes (pOff.toInt.toNat + i) (by omega)
  have hal_eq : ∀ al, Mem.isAligned blk' pOff al = Mem.isAligned blk pOff al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  cases hu : ty.unqual with
  | «int» k =>
    have hsz : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | ptr _ =>
    have hsz : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | array _ _ => rfl
  | enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hsz : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_enum_intKind _ _ _).symm
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | fnPtr _ _ _ =>
    have hsz : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | bitField base w sh =>
    have hsz : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [CTy.intKind?, bind, Option.bind]
    simp only [hrb _ hsz]
  | vaList =>
    have hsz : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]; rw [hrb 24 hsz]
  | bool =>
    have hsz : 1 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hsz]
  | flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => rfl
    | some ik =>
      have hsz : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb, hb', hal_eq, bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hsz]
  | «void» | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
  | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl

theorem IbCore.readNat_mode {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (hc : IbCore ctx strict rv sf sv s) :
    readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some sf.mode := by
  unfold readNatField?
  rw [readField?_inflate_state_eq]
  dsimp only
  have h8 : Int64.ofNat 8 = (8 : Int64) := rfl
  have hrd : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid 8 (.typedef "inflate_mode" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 sf.mode)) := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [h8, hrd]
  simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
  dsimp only [IntKind.bits]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.state_at.1]

theorem IbCore.ibMeas_eq {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (hc : IbCore ctx strict rv sf sv s) :
    ibMeas ctx s =
      if isActiveMode sf.mode then 1 + infbackProgMeas s.os rv.have_ rv.bits else 0 := by
  unfold ibMeas
  rw [hc.readNat_mode, Option.getD_some, hc.regs_eq]
  have hh : (BitVec.ofNat 32 rv.have_).toNat = rv.have_ := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.have_lt]
  have hb : (BitVec.ofNat 32 rv.bits).toNat = rv.bits := by
    have := hc.bits_le
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlu_h : (mkIbRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat 32 rv.have_), .int .u32) := rfl
  have hlu_b : (mkIbRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat 32 rv.bits), .int .u32) := rfl
  rw [hlu_h, hlu_b]
  dsimp only [IntKind.bits]
  rw [hh, hb]

theorem IbInBuf.congr_blocks {ctx : IbCtx} {m1 m2 : Mem} {have_ : Nat} {nextVal : Val}
    (heq : ∀ ib, ib ≠ ctx.ibw.winBid → ib ≠ ctx.sb → ib ≠ ctx.ibw.stBid →
      ib ∉ ctx.stkBlks → ¬ ctx.userWrite ib → (m1.blocks ib).isSome = true → m2.blocks ib = m1.blocks ib)
    (h : IbInBuf ctx m1 have_ nextVal) :
    IbInBuf ctx m2 have_ nextVal := by
  refine ⟨h.1, h.2.imp id ?_⟩
  rintro ⟨hpos, ib, io, rfl, ⟨_, _, blk, hinj, hb, hin, hcon⟩, hn1, hn2, hn3, hnstk, huw⟩
  cases hinj
  exact ⟨hpos, ib, io, rfl,
    ⟨ib, io, blk, rfl, (heq ib hn1 hn2 hn3 hnstk huw (Option.isSome_iff_exists.mpr ⟨_, hb⟩)).trans hb,
      hin, hcon⟩,
    hn1, hn2, hn3, hnstk, huw⟩

theorem IbWin.congr_win {ctx : IbCtx} {m1 m2 : Mem} {whave left : Nat} {put : Val}
    (heq : m2.blocks ctx.ibw.winBid = m1.blocks ctx.ibw.winBid)
    (h : IbWin ctx m1 whave left put) :
    IbWin ctx m2 whave left put := by
  rcases h with ⟨hwh, hleft, hput, _, _, blk, hinj, hb, hin, hcon⟩
  cases hinj
  exact ⟨hwh, hleft, hput, ⟨ctx.ibw.winBid, ctx.ibw.winOff, blk, rfl, heq.trans hb, hin, hcon⟩⟩

theorem IbRdK.congr {P : Prop} {a b : Option Val} {v : Val} (h : a = b) (r : IbKnown P (b = some v)) :
    IbKnown P (a = some v) := fun hp => h.trans (r hp)

theorem IbStateAt.congr_st {ctx : IbCtx} {m1 m2 : Mem} {sf : IbFields}
    (heq : m2.blocks ctx.ibw.stBid = m1.blocks ctx.ibw.stBid)
    (h : IbStateAt ctx m1 sf) :
    IbStateAt ctx m2 sf := by
  rcases h with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  have rwv := readVal_eq_of_blocks_eq ctx.prog.tags heq
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    (rwv _ _).trans r1, (rwv _ _).trans r2, (rwv _ _).trans r3, IbRdK.congr (rwv _ _) r4,
    IbRdK.congr (rwv _ _) r5, IbRdK.congr (rwv _ _) r6, IbRdK.congr (rwv _ _) r7, IbRdK.congr (rwv _ _) r8,
    IbRdK.congr (rwv _ _) r9, IbRdK.congr (rwv _ _) r10, IbRdK.congr (rwv _ _) r11, IbRdK.congr (rwv _ _) r12,
    IbRdK.congr (rwv _ _) r13, IbRdK.congr (rwv _ _) r14, IbRdK.congr (rwv _ _) r15⟩

theorem CodeCellAt.congr_block {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {cv? : Option CodeVal}
    (heq : m2.blocks b = m1.blocks b) (h : CodeCellAt tags m1 b cv?) :
    CodeCellAt tags m2 b cv? := by
  rcases h with ⟨⟨blk, hb, r⟩, hcv⟩
  refine ⟨⟨blk, heq.trans hb, r⟩, fun cv hsome => ?_⟩
  obtain ⟨r0, r1, r2⟩ := hcv cv hsome
  exact ⟨(readVal_eq_of_blocks_eq tags heq _ _).trans r0,
    (readVal_eq_of_blocks_eq tags heq _ _).trans r1,
    (readVal_eq_of_blocks_eq tags heq _ _).trans r2⟩

theorem IbStkAt.congr_stk {ctx : IbCtx} {m1 m2 : Mem} {sv : IbStkVals}
    (hn : m2.blocks ctx.nextBid = m1.blocks ctx.nextBid)
    (hh : m2.blocks ctx.hereBid = m1.blocks ctx.hereBid)
    (hl : m2.blocks ctx.lastBid = m1.blocks ctx.lastBid)
    (h : IbStkAt ctx m1 sv) :
    IbStkAt ctx m2 sv := by
  rcases h with ⟨⟨nblk, hnb, r⟩, hrn, hhere, hlast⟩
  exact ⟨⟨nblk, hn.trans hnb, r⟩,
    (readVal_eq_of_blocks_eq ctx.prog.tags hn _ _).trans hrn,
    hhere.congr_block hh, hlast.congr_block hl⟩

theorem IbLenTables.congr_codes {ctx : IbCtx} {m1 m2 : Mem} {sf : IbFields}
    (hm0_eq : ∀ b, (ctx.m0.blocks b).isSome = true → b ≠ ctx.os0.errnoBlk → m2.blocks b = m1.blocks b)
    (hst_blk : ∃ blk2, m2.blocks ctx.ibw.stBid = some blk2 ∧ 8328 ≤ blk2.size ∧ blk2.baseAddr.toNat % 8 = 0)
    (hcodes : ∀ j < 1732,
      Sem.readVal ctx.prog.tags m2 ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j)) (.int .u8) =
        Sem.readVal ctx.prog.tags m1 ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j)) (.int .u8) ∧
      Sem.readVal ctx.prog.tags m2 ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j + 1)) (.int .u8) =
        Sem.readVal ctx.prog.tags m1 ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j + 1)) (.int .u8) ∧
      Sem.readVal ctx.prog.tags m2 ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j + 2)) (.int .u16) =
        Sem.readVal ctx.prog.tags m1 ctx.ibw.stBid (Int64.ofNat (1384 + 4 * j + 2)) (.int .u16))
    (h : IbLenTables ctx m1 sf) :
    IbLenTables ctx m2 sf := by
  rcases h with ⟨hl1, hl10, hd1, hd8,
    ⟨lcnt, hlcnt, hldisj, hlloc, hlpref⟩,
    ⟨dcnt, hdcnt, hddisj, hdloc, hdpref⟩⟩
  obtain ⟨stblk2, hstb2, hstsz2, hstba2⟩ := hst_blk
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have hslots_st : ∀ (startIdx cnt : Nat) (isDist : Bool) (root : Nat),
      startIdx + cnt ≤ 1732 →
      PrefixCodeTable ctx.prog.tags m1 (.ptr ctx.ibw.stBid (Int64.ofNat (1384 + 4 * startIdx))) root cnt isDist →
      PrefixCodeTable ctx.prog.tags m2 (.ptr ctx.ibw.stBid (Int64.ofNat (1384 + 4 * startIdx))) root cnt isDist := by
    intro startIdx cnt isDist root hfit hp1
    have htoff : (Int64.ofNat (1384 + 4 * startIdx)).toInt = (1384 + 4 * startIdx : Nat) :=
      int64_ofNat_toInt (by omega)
    have hin2 : Mem.inBounds stblk2 (Int64.ofNat (1384 + 4 * startIdx)) (4 * cnt) = true := by
      rw [inBounds_iff, htoff]; omega
    have hal2 : Mem.isAligned stblk2 (Int64.ofNat (1384 + 4 * startIdx)) 2 = true := by
      unfold Mem.isAligned
      rw [htoff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨by omega, by omega⟩
    refine hp1.of_slotUnchanged hstb2 hin2 hal2 (fun idx hidx => ?_)
    have hj := hcodes (startIdx + idx) (by omega)
    have ho0 : Int64.ofInt ((Int64.ofNat (1384 + 4 * startIdx)).toInt + 4 * (idx : Int)) =
        Int64.ofNat (1384 + 4 * (startIdx + idx)) := by
      apply int64_eq_of_toInt_eq
      rw [htoff, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
    have ho1 : Int64.ofInt ((Int64.ofNat (1384 + 4 * startIdx)).toInt + 4 * (idx : Int) + 1) =
        Int64.ofNat (1384 + 4 * (startIdx + idx) + 1) := by
      apply int64_eq_of_toInt_eq
      rw [htoff, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
    have ho2 : Int64.ofInt ((Int64.ofNat (1384 + 4 * startIdx)).toInt + 4 * (idx : Int) + 2) =
        Int64.ofNat (1384 + 4 * (startIdx + idx) + 2) := by
      apply int64_eq_of_toInt_eq
      rw [htoff, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
    unfold SlotUnchanged
    rw [ho0, ho1, ho2]
    exact hj
  refine ⟨hl1, hl10, hd1, hd8, ⟨lcnt, hlcnt, hldisj, hlloc, ?_⟩, ⟨dcnt, hdcnt, hddisj, hdloc, ?_⟩⟩
  · rcases hlloc with ⟨sIdx, heq_p, hfit⟩ | ⟨b_lf, hlu, heq_p, _⟩
    · rw [heq_p] at hlpref ⊢; exact hslots_st sIdx lcnt false sf.lenbits hfit hlpref
    · rcases ctx.h.lenfix_prop with ⟨b', blk_lf, hlu', hm0b, _, _, hsz_lf, _⟩
      rw [hlu] at hlu'; cases hlu'
      have hne_err : b_lf ≠ ctx.os0.errnoBlk := fun he => by
        subst he; obtain ⟨eb, heb, hesz, _⟩ := ctx.h.base.errno_blk
        rw [hm0b] at heb; cases heb; omega
      exact hlpref.congr_block (by simp [heq_p, PtrBlock])
        (hm0_eq b_lf (Option.isSome_iff_exists.mpr ⟨_, hm0b⟩) hne_err)
  · rcases hdloc with ⟨sIdx, heq_p, hfit⟩ | ⟨b_df, hlu, heq_p, _⟩
    · rw [heq_p] at hdpref ⊢; exact hslots_st sIdx dcnt true sf.distbits hfit hdpref
    · rcases ctx.h.distfix_prop with ⟨b', blk_df, hlu', hm0b, _, _, hsz_df, _⟩
      rw [hlu] at hlu'; cases hlu'
      have hne_err : b_df ≠ ctx.os0.errnoBlk := fun he => by
        subst he; obtain ⟨eb, heb, hesz, _⟩ := ctx.h.base.errno_blk
        rw [hm0b] at heb; cases heb; omega
      exact hdpref.congr_block (by simp [heq_p, PtrBlock])
        (hm0_eq b_df (Option.isSome_iff_exists.mpr ⟨_, hm0b⟩) hne_err)

theorem IbLenTables.of_non_st_eq {ctx : IbCtx} {m1 m2 : Mem} {sf : IbFields}
    (hm0_eq : ∀ b, (ctx.m0.blocks b).isSome = true → b ≠ ctx.os0.errnoBlk → m2.blocks b = m1.blocks b)
    (hst_eq : m2.blocks ctx.ibw.stBid = m1.blocks ctx.ibw.stBid)
    (hibw2 : InflateBackInv ctx.prog.tags m2 (.ptr ctx.sb ctx.soff) ctx.ibw)
    (h : IbLenTables ctx m1 sf) :
    IbLenTables ctx m2 sf := by
  obtain ⟨stblk2, hstb2, _, _, hsz2, _, hba2⟩ := st_block_meta_of_ibw hibw2
  exact h.congr_codes hm0_eq ⟨stblk2, hstb2, hsz2, hba2⟩
    (fun _ _ => ⟨readVal_eq_of_blocks_eq ctx.prog.tags hst_eq _ _,
      readVal_eq_of_blocks_eq ctx.prog.tags hst_eq _ _,
      readVal_eq_of_blocks_eq ctx.prog.tags hst_eq _ _⟩)

theorem IbLenTables.of_st_memMut_below_codes {ctx : IbCtx} {m1 m2 : Mem} {sf : IbFields}
    {os1 os2 : OSState} {lo hi : Nat} (hhi : hi ≤ 1384)
    (hf1 : IbFrame ctx m1 os1)
    (hf2 : IbFrame ctx m2 os2)
    (hibw1 : InflateBackInv ctx.prog.tags m1 (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hibw2 : InflateBackInv ctx.prog.tags m2 (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hmut : MemMutRange m1 m2 ctx.ibw.stBid lo hi)
    (h : IbLenTables ctx m1 sf) :
    IbLenTables ctx m2 sf := by
  obtain ⟨stblk1, hstb1, _, _, hsz1, _⟩ := st_block_meta_of_ibw hibw1
  obtain ⟨stblk2, hstb2, _, _, hsz2, _, hba2⟩ := st_block_meta_of_ibw hibw2
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  refine h.congr_codes
    (fun b hm0b hne => (hf2.libOk.2.2.roGlobals b hm0b hne).trans (hf1.libOk.2.2.roGlobals b hm0b hne).symm)
    ⟨stblk2, hstb2, hsz2, hba2⟩
    (fun j hj => ?_)
  have ho0 : (Int64.ofNat (1384 + 4 * j)).toInt = (1384 + 4 * j : Nat) := int64_ofNat_toInt (by omega)
  have ho1 : (Int64.ofNat (1384 + 4 * j + 1)).toInt = (1384 + 4 * j + 1 : Nat) := int64_ofNat_toInt (by omega)
  have ho2 : (Int64.ofNat (1384 + 4 * j + 2)).toInt = (1384 + 4 * j + 2 : Nat) := int64_ofNat_toInt (by omega)
  exact ⟨readVal_eq_of_memMutRange_disj_u hmut hstb1 (by rw [ho0]; omega)
      (by rw [ho0]; simp [IntKind.bytes, IntKind.bits]; omega) (by rw [ho0]; simp [IntKind.bytes, IntKind.bits]; omega),
    readVal_eq_of_memMutRange_disj_u hmut hstb1 (by rw [ho1]; omega)
      (by rw [ho1]; simp [IntKind.bytes, IntKind.bits]; omega) (by rw [ho1]; simp [IntKind.bytes, IntKind.bits]; omega),
    readVal_eq_of_memMutRange_disj_u hmut hstb1 (by rw [ho2]; omega)
      (by rw [ho2]; simp [IntKind.bytes, IntKind.bits]; omega) (by rw [ho2]; simp [IntKind.bytes, IntKind.bits]; omega)⟩

/-! ## 4. Register, `ROExt`, Field Write, Stack Write, Window Write, & Callback Helpers -/

theorem IbCore.with_regs {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (hc : IbCore ctx strict rv sf sv s) (rv' : IbRegs)
    (hret : ValScalarTyped (.int .i32) rv'.ret ∨ rv'.ret = .undef)
    (hlen : ValScalarTyped (.int .u32) rv'.len ∨ rv'.len = .undef)
    (hfrom : ValScalarTyped (.ptr (.int .u8)) rv'.from_ ∨ rv'.from_ = .undef)
    (hcopy : ValScalarTyped (.int .u32) rv'.copy ∨ rv'.copy = .undef)
    (hbits : rv'.bits ≤ 56)
    (hhold : rv'.hold < 2 ^ rv'.bits)
    (hhave : rv'.have_ < 2 ^ 32)
    (hin : IbInBuf ctx s.mem rv'.have_ sv.next)
    (hwin : IbWin ctx s.mem sf.whave rv'.left rv'.put) :
    IbCore ctx strict rv' sf sv { s with regs := mkIbRegs ctx rv' } :=
  ⟨rfl, hc.stack_eq, hc.bud_ok, hc.frame, hc.sb_tc, hc.ibw_inv,
   hret, hlen, hfrom, hcopy, hbits, hhold, hhave, hc.state_at, hc.stk_at, hin, hwin⟩

theorem TypedCell.congr_block {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (heq : m2.blocks b = m1.blocks b)
    (h : TypedCell tags m1 (.ptr b off) ty) :
    TypedCell tags m2 (.ptr b off) ty := by
  rcases h with ⟨_, _, blk, hinj, hb, hp, hin, hal⟩; cases hinj
  exact ⟨b, off, blk, rfl, heq.trans hb, hp, hin, hal⟩

theorem Writable.congr_block {m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (heq : m2.blocks b = m1.blocks b)
    (h : Writable m1 (.ptr b off) len) :
    Writable m2 (.ptr b off) len := by
  rcases h with ⟨_, _, blk, hinj, hb, hp, hin⟩; cases hinj
  exact ⟨b, off, blk, rfl, heq.trans hb, hp, hin⟩

theorem IbCore.step_roExt {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {m' : Mem}
    (hc : IbCore ctx strict rv sf sv s) (hro : ROExt s.mem m') :
    IbCore ctx strict rv sf sv { s with mem := m' } := by
  have hpres : ∀ b, (s.mem.blocks b).isSome = true → m'.blocks b = s.mem.blocks b := by
    intro b hs; rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro.2.1 b (mem_lt_nextBlock hb)
  rcases hc.sb_tc with ⟨_, _, sblk, hinj_s, hsb, hsp, hsin, hsal⟩; cases hinj_s
  obtain ⟨_, hstb, _⟩ := hc.ibw_inv.1
  rcases hc.ibw_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hinj_w, hwb, hwp, hwin⟩; cases hinj_w
  obtain ⟨⟨_, hnb, _⟩, _, ⟨⟨_, hhb, _⟩, _⟩, ⟨⟨_, hlb, _⟩, _⟩⟩ := hc.stk_at
  have hsb_eq := hpres ctx.sb (Option.isSome_iff_exists.mpr ⟨_, hsb⟩)
  have hst_eq := hpres ctx.ibw.stBid (Option.isSome_iff_exists.mpr ⟨_, hstb⟩)
  have hwin_eq := hpres ctx.ibw.winBid (Option.isSome_iff_exists.mpr ⟨_, hwb⟩)
  have hibw' : InflateBackInv ctx.prog.tags m' (.ptr ctx.sb ctx.soff) ctx.ibw :=
    InflateBackInv.congr_blocks hst_eq ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk, rfl,
      hwin_eq.trans hwb, hwp, hwin⟩
      ⟨readField?_congr_block _ hsb_eq, readField?_congr_block _ hsb_eq,
       readField?_congr_block _ hsb_eq, readField?_congr_block _ hsb_eq⟩ hc.ibw_inv
  exact ⟨hc.regs_eq, hc.stack_eq, hc.bud_ok, hc.frame.step_roExt hro,
    ⟨ctx.sb, ctx.soff, sblk, rfl, hsb_eq.trans hsb, hsp, hsin, hsal⟩, hibw',
    hc.ret_ty, hc.len_ty, hc.from_ty, hc.copy_ty, hc.bits_le, hc.hold_lt, hc.have_lt,
    hc.state_at.congr_st hst_eq,
    hc.stk_at.congr_stk (hpres _ (Option.isSome_iff_exists.mpr ⟨_, hnb⟩))
      (hpres _ (Option.isSome_iff_exists.mpr ⟨_, hhb⟩))
      (hpres _ (Option.isSome_iff_exists.mpr ⟨_, hlb⟩)),
    hc.in_buf.congr_blocks (fun ib _ _ _ _ _ hs => hpres ib hs),
    hc.win_ok.congr_win hwin_eq⟩

theorem IbCore.out_pre {ctx : IbCtx} {strict : Bool} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    {s : SymState} (hc : IbCore ctx strict rv sf sv s) {args : List Val}
    (ha : ∃ op buf len, args = [op, buf, .int .u32 len]) :
    IbOutPre2 ctx.prog.tags ctx.sb ctx.soff ctx.ibw s.mem s.os args := by
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, _⟩; cases hinj
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  exact ⟨ha, by simp [hsb], hc.ibw_inv.2.2.2.2.2.2.1, by simp [hstb], hc.ibw_inv.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Memory-independent blocks the decode loops rely on across `PULL()` (state, stream, window,
library globals, `here` / `last`). -/
def IbPK (ctx : IbCtx) (b : BlockId) : Prop :=
  b = ctx.sb ∨ b = ctx.ibw.stBid ∨ b = ctx.ibw.winBid ∨ (ctx.m0.blocks b).isSome = true ∨
  b = ctx.hereBid ∨ b = ctx.lastBid

theorem IbPK.toKeep {ctx : IbCtx} {m : Mem} {os : OSState} {b : BlockId} (hf : IbFrame ctx m os)
    (h : IbPK ctx b) : IbCbKeep ctx m os b := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · subst h; obtain ⟨blk, hb, hk⟩ := hf.stk_kind ctx.hereBid (by simp [IbCtx.stkBlks])
    exact IbCbKeepP.stack hb hk
  · subst h; obtain ⟨blk, hb, hk⟩ := hf.stk_kind ctx.lastBid (by simp [IbCtx.stkBlks])
    exact IbCbKeepP.stack hb hk

theorem IbCore.step_callback_preserve {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {m_cb : Mem} {os_cb : OSState}
    (hc : IbCore ctx strict rv sf sv s)
    (herr : os_cb.errnoBlk = s.os.errnoBlk)
    (hstr : os_cb.strerrorBlk = s.os.strerrorBlk)
    (hbud : s.os.readBudget.isSome = true → os_cb.readBudget.isSome = true)
    (hnext : s.mem.nextBlock ≤ m_cb.nextBlock)
    (hpres : ∀ b, (s.mem.blocks b).isSome = true → (IbCbKeep ctx s.mem s.os b ∨ ¬ ctx.userWrite b) →
      m_cb.blocks b = s.mem.blocks b)
    (hnew : ∀ b blk, s.mem.blocks b = none → m_cb.blocks b = some blk → ¬ ctx.userWrite b →
      blk.kind = .global ∧ blk.perm = .ro)
    (hnhl : NoHeapLeak s.mem m_cb ctx.owned)
    (hhk : ∀ b blk blk', s.mem.blocks b = some blk → m_cb.blocks b = some blk' → blk'.kind = .heap →
      blk.kind = .heap) :
    IbCore ctx strict rv sf sv { s with mem := m_cb, os := os_cb } := by
  rcases hc.sb_tc with ⟨_, _, _, hinj0, hsb0, _⟩; cases hinj0
  obtain ⟨_, hstb0, _⟩ := hc.ibw_inv.1
  rcases hc.ibw_inv.2.2.2.2.2.1 with ⟨_, _, _, hinj_w, hwb0, _⟩; cases hinj_w
  have hsb_e := hpres _ (Option.isSome_iff_exists.mpr ⟨_, hsb0⟩) (Or.inl (Or.inl rfl))
  have hst_e := hpres _ (Option.isSome_iff_exists.mpr ⟨_, hstb0⟩) (Or.inl (Or.inr (Or.inl rfl)))
  have hwin_e := hpres _ (Option.isSome_iff_exists.mpr ⟨_, hwb0⟩) (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hkeep_stk : ∀ b ∈ ctx.stkBlks, m_cb.blocks b = s.mem.blocks b := fun b hb => by
    obtain ⟨sblk, hsblk, hsk⟩ := hc.frame.stk_kind b hb
    exact hpres b (by simp [hsblk]) (Or.inl (IbCbKeepP.stack hsblk hsk))
  exact ⟨hc.regs_eq, hc.stack_eq, fun hs => hbud (hc.bud_ok hs),
    hc.frame.step_callback herr hstr hbud hnext (fun b hs _ hk => hpres b hs (Or.inl hk))
      (fun blk hb => ⟨blk, (hkeep_stk _ (by simp [IbCtx.stkBlks])).trans hb, rfl, rfl, rfl, rfl, rfl⟩)
      (fun b blk hn hs hw _ => hnew b blk hn hs hw) hnhl hhk,
    TypedCell.congr_block hsb_e hc.sb_tc,
    InflateBackInv.congr_blocks hst_e (Writable.congr_block hwin_e hc.ibw_inv.2.2.2.2.2.1)
      ⟨readField?_congr_block _ hsb_e, readField?_congr_block _ hsb_e,
       readField?_congr_block _ hsb_e, readField?_congr_block _ hsb_e⟩ hc.ibw_inv,
    hc.ret_ty, hc.len_ty, hc.from_ty, hc.copy_ty, hc.bits_le, hc.hold_lt, hc.have_lt,
    hc.state_at.congr_st hst_e,
    hc.stk_at.congr_stk (hkeep_stk _ (by simp [IbCtx.stkBlks])) (hkeep_stk _ (by simp [IbCtx.stkBlks]))
      (hkeep_stk _ (by simp [IbCtx.stkBlks])),
    hc.in_buf.congr_blocks (fun ib _ _ _ _ huw hs => hpres ib hs (Or.inr huw)),
    hc.win_ok.congr_win hwin_e⟩

theorem IbCore.step_sb_mut {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {m' : Mem}
    {lo hi : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hmut : MemMutRange s.mem m' ctx.sb lo hi)
    (hdisj_inv : hi ≤ ctx.soff.toInt.toNat + 56 ∨ ctx.soff.toInt.toNat + 88 ≤ lo) :
    IbCore ctx strict rv sf sv { s with mem := m' } := by
  obtain ⟨hne_st, hne_win, _⟩ := ctx.blocks_disj
  obtain ⟨hn_stk, hh_stk, hl_stk⟩ := IbFrame.sb_ne_stk ctx
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, hsp, hsin, hsal⟩; cases hinj
  obtain ⟨sblk', hsb', hmeta, _⟩ := hmut.2.2 sblk hsb
  have hok_z := zStreamLayoutOK_of_init ctx.h
  have hsz112 : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 := hok_z.sizeEq
  have hsbsz := inBounds_iff.mp hsin
  rw [hsz112] at hsbsz
  have hrf_unch : ∀ (fld : String) (fd : FieldDesc),
      zStreamSchema.field? fld = some fd → (56 ≤ fd.off ∧ fd.off + fd.sz ≤ 88) →
      readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" fld =
        readField? ctx.prog.tags s.mem (.ptr ctx.sb ctx.soff) "z_stream_s" fld := by
    intro fld fd hfd hrng
    rw [readField?_z_stream_eq hfd, readField?_z_stream_eq hfd]
    obtain ⟨hm, _⟩ := StructSchema.field?_mem hfd
    have hfb := (hok_z.fieldMeta hm).2.1
    have hsz_ty := (hok_z.fieldSizesAligns fd hm).1
    have h112_z : zStreamSchema.size = 112 := rfl
    rw [h112_z] at hfb
    have hoff := ctx.sOff_toInt (off := fd.off) (by omega)
    have htn := ctx.sOff_toInt_toNat (off := fd.off) (by omega)
    exact readVal_eq_of_memMutRange_disjoint_ib hmut hsb (by rw [hoff]; omega)
      (by rw [htn, hsz_ty]; omega)
      (by rw [htn, hsz_ty]; rcases hdisj_inv with h1 | h2 <;> omega)
  have hibw' : InflateBackInv ctx.prog.tags m' (.ptr ctx.sb ctx.soff) ctx.ibw :=
    InflateBackInv.congr_blocks (hmut.2.1 _ hne_st.symm)
      (Writable.congr_block (hmut.2.1 _ hne_win.symm) hc.ibw_inv.2.2.2.2.2.1)
      ⟨hrf_unch "state" _ (by zlib_schema_field_tac) (by decide),
       hrf_unch "zalloc" _ (by zlib_schema_field_tac) (by decide),
       hrf_unch "zfree" _ (by zlib_schema_field_tac) (by decide),
       hrf_unch "opaque" _ (by zlib_schema_field_tac) (by decide)⟩ hc.ibw_inv
  exact ⟨hc.regs_eq, hc.stack_eq, hc.bud_ok, hc.frame.step_memMutRange hmut (Or.inl rfl),
    ⟨ctx.sb, ctx.soff, sblk', rfl, hsb', hmeta.2.2.1.trans hsp,
      by simpa [Mem.inBounds, hmeta.1] using hsin,
      by simpa [Mem.isAligned, hmeta.2.2.2.2] using hsal⟩,
    hibw', hc.ret_ty, hc.len_ty, hc.from_ty, hc.copy_ty, hc.bits_le, hc.hold_lt, hc.have_lt,
    hc.state_at.congr_st (hmut.2.1 _ hne_st.symm),
    hc.stk_at.congr_stk (hmut.2.1 _ hn_stk.symm) (hmut.2.1 _ hh_stk.symm) (hmut.2.1 _ hl_stk.symm),
    hc.in_buf.congr_blocks (fun ib _ h2 _ _ _ _ => hmut.2.1 ib h2),
    hc.win_ok.congr_win (hmut.2.1 _ hne_win.symm)⟩

theorem IbCore.step_st_mut {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf sf' : IbFields} {sv : IbStkVals} {s : SymState} {m' : Mem}
    {lo hi : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hmut : MemMutRange s.mem m' ctx.ibw.stBid lo hi)
    (hdisj_inv : (hi ≤ 32 ∨ (36 ≤ lo ∧ hi ≤ 68) ∨ (76 ≤ lo ∧ hi ≤ 80) ∨ (96 ≤ lo ∧ hi ≤ 8312)))
    (hsf' : IbStateAt ctx m' sf')
    (hwin' : IbWin ctx m' sf'.whave rv.left rv.put) :
    IbCore ctx strict rv sf' sv { s with mem := m' } := by
  obtain ⟨hne_st, _, hwin_ne_st⟩ := ctx.blocks_disj
  obtain ⟨hn_stk, hh_stk, hl_stk⟩ := IbFrame.st_ne_stk ctx
  obtain ⟨stblk, hstb, hstk_kind, hstperm, hstsz, hstal⟩ := hc.ibw_inv.1
  obtain ⟨stblk', hstb', hmeta, _⟩ := hmut.2.2 stblk hstb
  have hok_s := inflateStateLayoutOK_of_init ctx.h
  have h8328_s : inflateStateSchema.size = 8328 := rfl
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have hrf_unch : ∀ (fld : String) (fd : FieldDesc),
      inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) →
      readField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" fld := by
    intro fld fd hfd hrng
    rw [readField?_inflate_state_eq hfd, readField?_inflate_state_eq hfd]
    obtain ⟨hm, _⟩ := StructSchema.field?_mem hfd
    have hfb := (hok_s.fieldMeta hm).2.1
    have hfs := (hok_s.fieldSizesAligns fd hm).1
    have hoff : (Int64.ofNat fd.off).toInt = (fd.off : Int) := int64_ofNat_toInt (by omega)
    exact readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [hoff]; omega)
      (by rw [hoff, hfs]; omega) (by rw [hoff, hfs]; omega)
  have hrnf_unch : ∀ (fld : String) (fd : FieldDesc),
      inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ lo ∨ hi ≤ fd.off) →
      readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" fld := by
    intro fld fd hfd hrng; unfold readNatField?; rw [hrf_unch fld fd hfd hrng]
  have hwh_m' : readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" "whave" =
      some sf'.whave := by
    unfold readNatField?; rw [readField?_inflate_state_eq]; dsimp only
    have h76 : Int64.ofNat 76 = (76 : Int64) := rfl
    have hrd := hsf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h76, hrd]
    have hwb15 := hc.ibw_inv.2.2.2.2.1
    have hwh_lt : sf'.whave < 2 ^ 32 := by
      have : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hwb15
      have := hsf'.2.2.1; omega
    simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
    dsimp only [IntKind.bits]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwh_lt]
  have hibw' : InflateBackInv ctx.prog.tags m' (.ptr ctx.sb ctx.soff) ctx.ibw := by
    rcases hc.ibw_inv with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, hwin_f, hwbits_f, hwsize_f, hwnext_f, _, hsane_f, hdmax_f⟩
    have hsb_eq := hmut.2.1 ctx.sb hne_st
    refine ⟨⟨stblk', hstb', hmeta.2.2.2.1.trans hstk_kind, hmeta.2.2.1.trans hstperm,
        by rw [hmeta.1]; exact hstsz, by rw [hmeta.2.1]; exact hstal⟩,
      h1, h2, h3, h4, Writable.congr_block (hmut.2.1 _ hwin_ne_st) h5,
      (readField?_congr_block _ hsb_eq).trans h6,
      (readField?_congr_block _ hsb_eq).trans h7,
      (readField?_congr_block _ hsb_eq).trans h8,
      let ⟨op, hop, hty⟩ := h9; ⟨op, (readField?_congr_block _ hsb_eq).trans hop, hty⟩,
      (hrf_unch "window" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hwin_f,
      (hrnf_unch "wbits" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hwbits_f,
      (hrnf_unch "wsize" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hwsize_f,
      (hrnf_unch "wnext" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hwnext_f,
      ⟨sf'.whave, hwh_m', hsf'.2.2.1⟩,
      (hrnf_unch "sane" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hsane_f,
      (hrnf_unch "dmax" _ (by zlib_schema_field_tac) (by dsimp [inflateStateSchema]; omega)).trans hdmax_f⟩
  exact ⟨hc.regs_eq, hc.stack_eq, hc.bud_ok, hc.frame.step_memMutRange hmut (Or.inr (Or.inl rfl)),
    TypedCell.congr_block (hmut.2.1 _ hne_st) hc.sb_tc, hibw',
    hc.ret_ty, hc.len_ty, hc.from_ty, hc.copy_ty, hc.bits_le, hc.hold_lt, hc.have_lt,
    hsf',
    hc.stk_at.congr_stk (hmut.2.1 _ hn_stk.symm) (hmut.2.1 _ hh_stk.symm) (hmut.2.1 _ hl_stk.symm),
    hc.in_buf.congr_blocks (fun ib _ _ h3 _ _ _ => hmut.2.1 ib h3),
    hwin'⟩

theorem IbCore.step_stk_mut {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv sv' : IbStkVals} {s : SymState} {m' : Mem}
    {b : BlockId} {lo hi : Nat}
    (hc : IbCore ctx strict rv sf sv s) (rv' : IbRegs)
    (hb_stk : b ∈ ctx.stkBlks)
    (hmut : MemMutRange s.mem m' b lo hi)
    (hsv' : IbStkAt ctx m' sv')
    (hin' : IbInBuf ctx m' rv'.have_ sv'.next)
    (hret : ValScalarTyped (.int .i32) rv'.ret ∨ rv'.ret = .undef)
    (hlen : ValScalarTyped (.int .u32) rv'.len ∨ rv'.len = .undef)
    (hfrom : ValScalarTyped (.ptr (.int .u8)) rv'.from_ ∨ rv'.from_ = .undef)
    (hcopy : ValScalarTyped (.int .u32) rv'.copy ∨ rv'.copy = .undef)
    (hbits : rv'.bits ≤ 56)
    (hhold : rv'.hold < 2 ^ rv'.bits)
    (hhave : rv'.have_ < 2 ^ 32)
    (hwin : IbWin ctx s.mem sf.whave rv'.left rv'.put) :
    IbCore ctx strict rv' sf sv' { s with regs := mkIbRegs ctx rv', mem := m' } := by
  have hsb_ne : ctx.sb ≠ b := by
    obtain ⟨h1, h2, h3⟩ := IbFrame.sb_ne_stk ctx
    simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb_stk
    rcases hb_stk with rfl | rfl | rfl <;> assumption
  have hst_ne : ctx.ibw.stBid ≠ b := by
    obtain ⟨h1, h2, h3⟩ := IbFrame.st_ne_stk ctx
    simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb_stk
    rcases hb_stk with rfl | rfl | rfl <;> assumption
  have hwin_ne : ctx.ibw.winBid ≠ b := by
    obtain ⟨h1, h2, h3⟩ := IbFrame.win_ne_stk ctx
    simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb_stk
    rcases hb_stk with rfl | rfl | rfl <;> assumption
  have hsb_eq := hmut.2.1 ctx.sb hsb_ne
  have hst_eq := hmut.2.1 ctx.ibw.stBid hst_ne
  have hwin_eq := hmut.2.1 ctx.ibw.winBid hwin_ne
  exact ⟨rfl, hc.stack_eq, hc.bud_ok, hc.frame.step_memMutRange hmut (Or.inr (Or.inr (Or.inr hb_stk))),
    TypedCell.congr_block hsb_eq hc.sb_tc,
    InflateBackInv.congr_blocks hst_eq (Writable.congr_block hwin_eq hc.ibw_inv.2.2.2.2.2.1)
      ⟨readField?_congr_block _ hsb_eq, readField?_congr_block _ hsb_eq,
       readField?_congr_block _ hsb_eq, readField?_congr_block _ hsb_eq⟩ hc.ibw_inv,
    hret, hlen, hfrom, hcopy, hbits, hhold, hhave,
    hc.state_at.congr_st hst_eq, hsv', hin', hwin.congr_win hwin_eq⟩

theorem IbCore.step_win_mut {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {m' : Mem}
    {lo hi : Nat}
    (hc : IbCore ctx strict rv sf sv s) (rv' : IbRegs)
    (hmut : MemMutRange s.mem m' ctx.ibw.winBid lo hi)
    (hwin' : IbWin ctx m' sf.whave rv'.left rv'.put)
    (hret : ValScalarTyped (.int .i32) rv'.ret ∨ rv'.ret = .undef)
    (hlen : ValScalarTyped (.int .u32) rv'.len ∨ rv'.len = .undef)
    (hfrom : ValScalarTyped (.ptr (.int .u8)) rv'.from_ ∨ rv'.from_ = .undef)
    (hcopy : ValScalarTyped (.int .u32) rv'.copy ∨ rv'.copy = .undef)
    (hbits : rv'.bits ≤ 56)
    (hhold : rv'.hold < 2 ^ rv'.bits)
    (hhave : rv'.have_ < 2 ^ 32)
    (hin : IbInBuf ctx s.mem rv'.have_ sv.next) :
    IbCore ctx strict rv' sf sv { s with regs := mkIbRegs ctx rv', mem := m' } := by
  obtain ⟨_, hsb_ne_win, hwin_ne_st⟩ := ctx.blocks_disj
  obtain ⟨hn_stk, hh_stk, hl_stk⟩ := IbFrame.win_ne_stk ctx
  rcases hc.ibw_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hinj_w, hwb, hwp, hwinb⟩; cases hinj_w
  obtain ⟨wblk', hwb', hmeta_w, _⟩ := hmut.2.2 wblk hwb
  have hsb_eq := hmut.2.1 ctx.sb hsb_ne_win
  have hst_eq := hmut.2.1 ctx.ibw.stBid hwin_ne_st.symm
  have hw_m' : Writable m' (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits) :=
    ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk', rfl, hwb', hmeta_w.2.2.1.trans hwp,
      by simpa [Mem.inBounds, hmeta_w.1] using hwinb⟩
  exact ⟨rfl, hc.stack_eq, hc.bud_ok, hc.frame.step_memMutRange hmut (Or.inr (Or.inr (Or.inl rfl))),
    TypedCell.congr_block hsb_eq hc.sb_tc,
    InflateBackInv.congr_blocks hst_eq hw_m'
      ⟨readField?_congr_block _ hsb_eq, readField?_congr_block _ hsb_eq,
       readField?_congr_block _ hsb_eq, readField?_congr_block _ hsb_eq⟩ hc.ibw_inv,
    hret, hlen, hfrom, hcopy, hbits, hhold, hhave,
    hc.state_at.congr_st hst_eq,
    hc.stk_at.congr_stk (hmut.2.1 _ hn_stk.symm) (hmut.2.1 _ hh_stk.symm) (hmut.2.1 _ hl_stk.symm),
    hin.congr_blocks (fun ib h1 _ _ _ _ _ => hmut.2.1 ib h1),
    hwin'⟩

theorem writeVal_scalar_some_readVal_memMut {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {ty : CTy} {v : Val}
    (hb : m.blocks b = some blk) (hperm : blk.perm = .rw)
    (hin : Mem.inBounds blk off (sizeofTy tags ty) = true)
    (hal : Mem.isAligned blk off (alignofTy tags ty) = true)
    (hnconst : ty.isConst = false) (hvt : ValScalarTyped ty v) :
    ∃ m', Sem.writeVal m b off ty v = some m' ∧
      Sem.readVal tags m' b off ty = some v ∧
      MemMutRange m m' b off.toInt.toNat (off.toInt.toNat + sizeofTy tags ty) := by
  obtain ⟨m', hwr, ⟨bs, hlen, hwb⟩, hrd⟩ := writeVal_scalar_some hnconst hb hperm hin hal hvt
  obtain ⟨hnext, hne, _, blk0, blk', hb0, _, _, hb', hwa⟩ := writeBytes_spec hwb
  rw [hb] at hb0; cases hb0
  refine ⟨m', hwr, hrd, by rw [hnext]; exact Nat.le_refl _, hne, fun b0 hb0 => ?_⟩
  rw [hb] at hb0; cases hb0
  refine ⟨blk', hb', hwa.1, fun i hi => ?_⟩
  have hbw := hwa.2 i
  have hnot : ¬ (off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length) := by rw [hlen]; omega
  simp only [hnot, ↓reduceIte] at hbw; exact hbw

theorem writeVal_state_scalar {ctx : IbCtx} {m : Mem}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (foff : Nat) (fty : CTy) (v : Val)
    (hbound : foff + sizeofTy ctx.prog.tags fty ≤ 808)
    (hal_dvd : alignofTy ctx.prog.tags fty ∣ 8)
    (hal_off : foff % alignofTy ctx.prog.tags fty = 0)
    (hnconst : fty.isConst = false)
    (hvt : ValScalarTyped fty v) :
    ∃ m', Sem.writeVal m ctx.ibw.stBid (Int64.ofNat foff) fty v = some m' ∧
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat foff) fty = some v ∧
      MemMutRange m m' ctx.ibw.stBid foff (foff + sizeofTy ctx.prog.tags fty) := by
  obtain ⟨stblk, hstb, _, hperm, hsz, _, hba⟩ := st_block_meta_of_ibw hibw
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have hoff_int : (Int64.ofNat foff).toInt = (foff : Int) := int64_ofNat_toInt (by omega)
  have hin : Mem.inBounds stblk (Int64.ofNat foff) (sizeofTy ctx.prog.tags fty) = true := by
    rw [inBounds_iff, hoff_int]; omega
  have hal : Mem.isAligned stblk (Int64.ofNat foff) (alignofTy ctx.prog.tags fty) = true := by
    rcases hal_dvd with ⟨q, hq⟩
    unfold Mem.isAligned
    rw [hoff_int]
    by_cases ha0 : alignofTy ctx.prog.tags fty = 0
    · rw [ha0, Nat.zero_mul] at hq; cases hq
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Int.toNat_natCast]
      have hdvd_ba : alignofTy ctx.prog.tags fty ∣ stblk.baseAddr.toNat :=
        Nat.dvd_trans ⟨q, hq⟩ (Nat.dvd_of_mod_eq_zero hba)
      have hdvd_sum : alignofTy ctx.prog.tags fty ∣ (stblk.baseAddr.toNat + foff) :=
        Nat.dvd_add hdvd_ba (Nat.dvd_of_mod_eq_zero hal_off)
      exact ⟨⟨Int.natCast_nonneg foff, Nat.pos_of_ne_zero ha0⟩, Nat.mod_eq_zero_of_dvd hdvd_sum⟩
  obtain ⟨m', hwr, hrd, hmut⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) hstb hperm hin hal hnconst hvt
  have htn : (Int64.ofNat foff).toInt.toNat = foff := by rw [hoff_int]; rfl
  rw [htn] at hmut
  exact ⟨m', hwr, hrd, hmut⟩

theorem state_readVal_disj {ctx : IbCtx} {m1 m2 : Mem} {lo hi : Nat}
    (hibw : InflateBackInv ctx.prog.tags m1 (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hmut : MemMutRange m1 m2 ctx.ibw.stBid lo hi)
    (off : Nat) (ty : CTy)
    (hbound : off + sizeofTy ctx.prog.tags ty ≤ 808)
    (hdisj : off + sizeofTy ctx.prog.tags ty ≤ lo ∨ hi ≤ off) :
    Sem.readVal ctx.prog.tags m2 ctx.ibw.stBid (Int64.ofNat off) ty =
      Sem.readVal ctx.prog.tags m1 ctx.ibw.stBid (Int64.ofNat off) ty := by
  obtain ⟨stblk, hstb, _, _, hsz, _⟩ := hibw.1
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have ho : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt (by omega)
  exact readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
    (by rw [ho]; omega) (by rw [ho]; omega)

private theorem readVal_int_inv {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block}
    {off : Int64} {ik : IntKind} {bv : BitVec ik.bits}
    (hb : m.blocks b = some blk)
    (hr : Sem.readVal tags m b off (.int ik) = some (.int ik bv)) :
    ∃ bs, m.readBytes b off ik.bytes = some bs ∧ Mem.decodeInt ik bs = some bv := by
  unfold Sem.readVal at hr
  dsimp only [CTy.unqual, CTy.intKind?] at hr
  rw [hb] at hr
  cases hal : Mem.isAligned blk off ik.align
  · simp [hal, guard, bind, Option.bind] at hr
  · cases hrb : m.readBytes b off ik.bytes with
    | none => simp [hal, hrb, guard, bind, Option.bind] at hr
    | some bs =>
      cases hdec : Mem.decodeInt ik bs with
      | none => simp [hal, hrb, hdec, guard, bind, Option.bind] at hr
      | some v =>
        simp only [hal, hrb, hdec, guard, pure, ↓reduceIte, bind, Option.bind] at hr
        injection hr with hr'
        injection hr' with _ hbv
        subst hbv
        exact ⟨bs, rfl, hdec⟩

theorem copy_code4_to_stack {tags : TypeEnv} {m : Mem}
    {srcBid dstBid : BlockId} {srcOff : Int64} {sblk : Block} {cv : CodeVal} {dstPrev? : Option CodeVal}
    (hsblk : m.blocks srcBid = some sblk)
    (hin4 : Mem.inBounds sblk srcOff 4 = true)
    (hr0 : Sem.readVal tags m srcBid srcOff (.int .u8) = some (.int .u8 cv.op))
    (hr1 : Sem.readVal tags m srcBid (Int64.ofInt (srcOff.toInt + 1)) (.int .u8) = some (.int .u8 cv.bits))
    (hr2 : Sem.readVal tags m srcBid (Int64.ofInt (srcOff.toInt + 2)) (.int .u16) = some (.int .u16 cv.val))
    (hdst : CodeCellAt tags m dstBid dstPrev?) :
    ∃ bs m',
      m.readBytes srcBid srcOff 4 = some bs ∧
      bs.length = 4 ∧
      m.writeBytes dstBid 0 bs = some m' ∧
      MemMutRange m m' dstBid 0 4 ∧
      CodeCellAt tags m' dstBid (some cv) := by
  obtain ⟨⟨dblk, hdblk, hdsz, hdal, hdperm, hdkind, hdba⟩, _⟩ := hdst
  have hlim : sblk.size < ptrDiffLimit := sblk.sizeLt
  have hlimv : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
  have hbnd4 := inBounds_iff.mp hin4
  obtain ⟨bs0, hrb0, hdec0⟩ := readVal_int_inv hsblk hr0
  obtain ⟨bs1, hrb1, hdec1⟩ := readVal_int_inv hsblk hr1
  obtain ⟨bs2, hrb2, hdec2⟩ := readVal_int_inv hsblk hr2
  dsimp only [IntKind.bytes, IntKind.bits] at hrb0 hrb1 hrb2
  have ho1_int : (Int64.ofInt (srcOff.toInt + 1)).toInt = srcOff.toInt + 1 :=
    int64_ofInt_toInt (by omega) (by omega)
  have ho2_int : (Int64.ofInt (srcOff.toInt + 2)).toInt = srcOff.toInt + 2 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hin0 : Mem.inBounds sblk srcOff 1 = true := by rw [inBounds_iff]; omega
  have hin1 : Mem.inBounds sblk (Int64.ofInt (srcOff.toInt + 1)) 1 = true := by
    rw [inBounds_iff, ho1_int]; omega
  have hin2 : Mem.inBounds sblk (Int64.ofInt (srcOff.toInt + 2)) 2 = true := by
    rw [inBounds_iff, ho2_int]; omega
  have hrd4 := readBytes_of_bounds hsblk hin4
  let bs4 := (List.range 4).map fun i => sblk.bytes (srcOff.toInt.toNat + i)
  have hlen4 : bs4.length = 4 := by simp [bs4]
  have hdin4 : Mem.inBounds dblk 0 bs4.length = true := by
    rw [inBounds_iff, hlen4, hdsz]; decide
  obtain ⟨m', hwr4⟩ := writeBytes_eq_some hdblk hdperm hdin4
  obtain ⟨hnext, hne, _, dblk0, dblk', hd0, _, _, hd', hwa⟩ := writeBytes_spec hwr4
  rw [hdblk] at hd0; cases hd0
  have hmut4 : MemMutRange m m' dstBid 0 4 := by
    refine ⟨by rw [hnext]; exact Nat.le_refl _, hne, fun b0 hb0 => ?_⟩
    rw [hdblk] at hb0; cases hb0
    refine ⟨dblk', hd', hwa.1, fun i hi => ?_⟩
    have hbw := hwa.2 i
    have hnot : ¬ ((0 : Int64).toInt.toNat ≤ i ∧ i < (0 : Int64).toInt.toNat + bs4.length) := by
      rw [hlen4]; change ¬ (0 ≤ i ∧ i < 0 + 4); omega
    simp only [hnot, ↓reduceIte] at hbw; exact hbw
  have hbyte_eq : ∀ k < 4, dblk'.bytes k = sblk.bytes (srcOff.toInt.toNat + k) := by
    intro k hk
    have hbw := hwa.2 k
    have hcnd : (0 : Int64).toInt.toNat ≤ k ∧ k < (0 : Int64).toInt.toNat + bs4.length := by
      rw [hlen4]; change 0 ≤ k ∧ k < 0 + 4; omega
    simp only [hcnd, and_self, ↓reduceIte] at hbw
    have hk0 : k - (0 : Int64).toInt.toNat = k := Nat.sub_zero k
    rw [hk0] at hbw
    simp [bs4, hk, Option.getD] at hbw
    exact hbw
  have ht0 : (0 : Int64).toInt.toNat = 0 := rfl
  have ht1 : (1 : Int64).toInt.toNat = 1 := rfl
  have ht2 : (2 : Int64).toInt.toNat = 2 := rfl
  have hrd_d0 : m'.readBytes dstBid 0 IntKind.u8.bytes = some bs0 := by
    dsimp only [IntKind.bytes, IntKind.bits]
    rw [readBytes_of_bounds hd' (by rw [inBounds_iff, hwa.1.1, hdsz]; decide), ht0]
    rw [readBytes_of_bounds hsblk hin0] at hrb0
    injection hrb0 with h0_eq; rw [← h0_eq]
    have hrng1 : List.range 1 = [0] := rfl
    rw [hrng1]; simp only [List.map, Nat.add_zero, hbyte_eq 0 (by decide)]
  have hrd_d1 : m'.readBytes dstBid 1 IntKind.u8.bytes = some bs1 := by
    dsimp only [IntKind.bytes, IntKind.bits]
    rw [readBytes_of_bounds hd' (by rw [inBounds_iff, hwa.1.1, hdsz]; decide), ht1]
    rw [readBytes_of_bounds hsblk hin1] at hrb1
    injection hrb1 with h1_eq; rw [← h1_eq]
    have htn1 : (Int64.ofInt (srcOff.toInt + 1)).toInt.toNat = srcOff.toInt.toNat + 1 := by
      rw [ho1_int]; omega
    have hrng1 : List.range 1 = [0] := rfl
    rw [hrng1, htn1]; simp only [List.map, Nat.add_zero, hbyte_eq 1 (by decide)]
  have hrd_d2 : m'.readBytes dstBid 2 IntKind.u16.bytes = some bs2 := by
    dsimp only [IntKind.bytes, IntKind.bits]
    rw [readBytes_of_bounds hd' (by rw [inBounds_iff, hwa.1.1, hdsz]; decide), ht2]
    rw [readBytes_of_bounds hsblk hin2] at hrb2
    injection hrb2 with h2_eq; rw [← h2_eq]
    have htn2 : (Int64.ofInt (srcOff.toInt + 2)).toInt.toNat = srcOff.toInt.toNat + 2 := by
      rw [ho2_int]; omega
    have hrng2 : List.range 2 = [0, 1] := rfl
    rw [hrng2, htn2]
    have ha2 : srcOff.toInt.toNat + 2 + 1 = srcOff.toInt.toNat + 3 := by omega
    simp only [List.map, Nat.add_zero, ha2, hbyte_eq 2 (by decide), hbyte_eq 3 (by decide)]
  have hdba' : dblk'.baseAddr.toNat % 2 = 0 := by rw [hwa.1.2.2.2.2]; exact hdba
  have hal_d0 : Mem.isAligned dblk' 0 IntKind.u8.align = true := by
    unfold Mem.isAligned IntKind.align IntKind.bytes IntKind.bits; simp [Nat.mod_one]
  have hal_d1 : Mem.isAligned dblk' 1 IntKind.u8.align = true := by
    unfold Mem.isAligned IntKind.align IntKind.bytes IntKind.bits; simp [Nat.mod_one]
  have hal_d2 : Mem.isAligned dblk' 2 IntKind.u16.align = true := by
    unfold Mem.isAligned IntKind.align IntKind.bytes IntKind.bits
    have h2 : (2 : Int64).toInt = 2 := rfl
    rw [h2]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  refine ⟨bs4, m', hrd4, hlen4, hwr4, hmut4,
    ⟨⟨dblk', hd', hwa.1.1.trans hdsz, hwa.1.2.1.trans hdal, hwa.1.2.2.1.trans hdperm,
      hwa.1.2.2.2.1.trans hdkind, hdba'⟩, fun cv' hcv' => ?_⟩⟩
  injection hcv' with hcv_eq; subst hcv_eq
  refine ⟨?_, ?_, ?_⟩
  · simp only [Sem.readVal, CTy.unqual, CTy.intKind?, hd', hal_d0, hrd_d0, hdec0, guard, pure,
      ↓reduceIte, bind, Option.bind]
  · simp only [Sem.readVal, CTy.unqual, CTy.intKind?, hd', hal_d1, hrd_d1, hdec1, guard, pure,
      ↓reduceIte, bind, Option.bind]
  · simp only [Sem.readVal, CTy.unqual, CTy.intKind?, hd', hal_d2, hrd_d2, hdec2, guard, pure,
      ↓reduceIte, bind, Option.bind]

theorem contractsFor_lookup {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {specs : SafeSpecEnv prog cfg ext} {sym : String}
    {sp : VCGen.CallSafeSpec prog cfg ext}
    (hsp : specs sym = some sp) :
    ∃ c, contractsFor strict specs sym = some c ∧
      c.sym = sp.sym ∧ c.retTy = sp.retTy ∧ c.paramTys = sp.paramTys ∧ c.variadic = sp.variadic ∧
      (∀ m os args, (strict = true → os.readBudget.isSome = true) → sp.pre m os args → c.pre m os args) ∧
      c.post = sp.post := by
  cases strict with
  | false =>
    exact ⟨sp.toCallContract, by simp [contractsFor, hsp], rfl, rfl, rfl, rfl,
      fun _ _ _ _ hp => hp, rfl⟩
  | true =>
    exact ⟨sp.toTermSpec.toCallContract, by simp [contractsFor, hsp], rfl, rfl, rfl, rfl,
      fun _ _ _ hb hp => ⟨hb rfl, hp⟩, rfl⟩

end Zlib.Proof.Infback
