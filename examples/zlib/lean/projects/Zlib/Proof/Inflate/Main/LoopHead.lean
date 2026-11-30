import Zlib.Proof.Inflate.Main.ProSt2

/-!
# `Zlib.Proof.InflateMainLoopHead` — the loop invariant at the first loop head

From the entry context and the memory after the prologue (`IfEntryMemOK`: blocks outside the state
block and the three stack cells unchanged, the state block unchanged or with only `mode` written
TYPE → TYPEDO), the facts `IfHead` needs.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ifh_aligned {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {k : IntKind} {v : Val}
    (h : Sem.readVal tags m b off (.int k) = some v) :
    ∃ blk, m.blocks b = some blk ∧ Mem.isAligned blk off k.align = true := by
  unfold Sem.readVal at h
  dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind, guard, pure, Pure.pure, failure,
    Alternative.failure] at h
  cases hm : m.blocks b with
  | none => rw [hm] at h; cases h
  | some blk =>
    refine ⟨blk, rfl, ?_⟩
    rw [hm] at h; dsimp only at h
    by_cases ha : Mem.isAligned blk off k.align = true
    · exact ha
    · simp [ha] at h

/-- The state block metadata from `InflateStateInv` (8-alignment from the readable `hold`). -/
theorem ifh_stMeta {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    StBlockMeta m ctx.iw.stBid := by
  have hinv' := hinv
  obtain ⟨stblk, hstb, hk, hp, hsz, hal⟩ := hinv.1
  rcases hinv' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨ho, _, _, _, _, _, _, _, _, _, _, _, _, _, hho, _⟩, _⟩
  unfold readNatField? at hho
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "hold")] at hho
  dsimp only at hho
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 96) (.int .u64) with
  | none => rw [hv] at hho; simp at hho
  | some v =>
    obtain ⟨blk, hb, hal8⟩ := ifh_aligned hv
    rw [hstb] at hb; cases hb
    refine ⟨stblk, hstb, hk, hp, hsz, hal, ?_⟩
    unfold Mem.isAligned at hal8
    have h96 : (Int64.ofNat 96).toInt.toNat = 96 := by decide
    simp only [h96, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal8
    have : IntKind.u64.align = 8 := rfl
    rw [this] at hal8
    omega

open Zlib.Proof.Infback (IbStkBlk)

/-- The memory at the first loop head, relative to the entry memory. -/
structure IfEntryMemOK (ctx : IfCtx) (mH : Mem) : Prop where
  other : ∀ b, b ≠ ctx.iw.stBid → b ∉ ctx.stkBlks → mH.blocks b = ctx.mIn.blocks b
  stcase : mH.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid ∨
    (ctx.mode0 = 16191 ∧ ∃ mA, (∀ b, b ∉ ctx.stkBlks → mA.blocks b = ctx.mIn.blocks b) ∧
      MemMutRange mA mH ctx.iw.stBid 8 (8 + 4) ∧
      readNatField? ctx.prog.tags mH (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16192)
  cells : IbStkBlk ctx.prog.tags mH ctx.hereBid codeCTy ∧ IbStkBlk ctx.prog.tags mH ctx.lastBid codeCTy ∧
    IbStkBlk ctx.prog.tags mH ctx.hbufBid (.array (.int .u8) (some 4))
  new : ∀ b, ctx.mIn.blocks b = none → (mH.blocks b).isSome = true → b ∈ ctx.stkBlks
  ge : ∀ b ∈ ctx.stkBlks, ctx.mIn.nextBlock ≤ b
  nb : ctx.mIn.nextBlock ≤ mH.nextBlock
  lib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 mH ctx.osIn

theorem ifh_inv_congr {ctx : IfCtx} {m : Mem}
    (h : ∀ b, b ∉ ctx.stkBlks → m.blocks b = ctx.mIn.blocks b) :
    InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw := by
  have hns : ∀ b, (ctx.mIn.blocks b).isSome = true → m.blocks b = ctx.mIn.blocks b :=
    fun b hb => h b (ctx.not_stk_of_mIn hb)
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj
  have hsb : m.blocks ctx.sb = ctx.mIn.blocks ctx.sb := hns _ (by rw [hsb0]; rfl)
  have R : ∀ f, readField? ctx.prog.tags m ctx.strm "z_stream_s" f =
      readField? ctx.prog.tags ctx.mIn ctx.strm "z_stream_s" f := fun _ => readField?_congr_block _ hsb
  refine InflateStateInv.congr_blocks rfl (fun b hb => ?_) ⟨R _, R _, R _, R _⟩
    (fun b blk hb _ _ => hns b (by rw [hb]; rfl)) ctx.hinv0
  obtain ⟨blk, hblk, _⟩ := ctx.hinv0.owned_heap b hb
  exact hns b (by rw [hblk]; rfl)

theorem IfEntryMemOK.inv {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) :
    InflateStateInv ctx.prog.tags ctx.gEnv mH ctx.strm ctx.iw := by
  rcases h.stcase with hst | ⟨hm0, mA, hA, hmut, hmode⟩
  · refine ifh_inv_congr (fun b hb => ?_)
    by_cases he : b = ctx.iw.stBid
    · subst he; exact hst
    · exact h.other b he hb
  · have hinvA : InflateStateInv ctx.prog.tags ctx.gEnv mA ctx.strm ctx.iw := ifh_inv_congr hA
    refine InflateStateInv.of_mode hinvA hmut 16192 hmode ⟨by decide, by decide⟩ (by decide) ?_
    intro w hw _
    obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1
    have hstA : mA.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid :=
      hA _ (ctx.not_stk_of_mIn (by rw [hstb0]; rfl))
    have hmdA : readNatField? ctx.prog.tags mA (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16191 := by
      rw [readNatField?_congr_block _ hstA, ctx.hmode0, hm0]
    exact InflateStateInv.wbits8 hinvA hmdA ⟨by decide, by decide⟩ hw

theorem IfEntryMemOK.st_meta {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) :
    PreservesBlockMeta ctx.mIn mH ctx.iw.stBid := by
  rcases h.stcase with hst | ⟨_, mA, hA, hmut, _⟩
  · exact PreservesBlockMeta.of_blocks_eq hst
  · obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1
    have hstA : mA.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid :=
      hA _ (ctx.not_stk_of_mIn (by rw [hstb0]; rfl))
    exact (PreservesBlockMeta.of_blocks_eq hstA).trans
      (PreservesBlockMeta.of_blocks_eq (m := mA) (m' := mA) rfl |>.trans
        (PreservesBlockMeta.step_mut (PreservesBlockMeta.refl mA _) hmut))

/-- Blocks of the entry memory other than the state block are unchanged. -/
theorem IfEntryMemOK.eq_of_mIn {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) {b : BlockId}
    (hs : (ctx.mIn.blocks b).isSome = true) (hne : b ≠ ctx.iw.stBid) :
    mH.blocks b = ctx.mIn.blocks b :=
  h.other b hne (ctx.not_stk_of_mIn hs)

private theorem ifh_por_eq {mI m : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (heq : m.blocks b = mI.blocks b) : PreservesOutsideRange mI m b off len :=
  ⟨fun blk hb => ⟨blk, heq.trans hb, rfl, rfl, rfl, rfl, rfl⟩, fun blk hb => ⟨blk, heq.trans hb, fun _ _ => rfl⟩⟩

theorem IfEntryMemOK.frame {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) :
    IfFrame ctx mH ctx.osIn := by
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj
  obtain ⟨c1, c2, c3⟩ := h.cells
  refine ⟨h.lib, h.nb, rfl, fun b hs hnw => ?_, ifh_por_eq (h.eq_of_mIn (by rw [hsb0]; rfl) ctx.sb_ne_st),
    h.st_meta, fun ob oo hpos hno => ?_, fun b blk hn hs => Or.inl (h.new b hn (by rw [hs]; rfl)), ?_,
    fun b hb => ?_, fun b hn hs => h.ge b (h.new b hn hs),
    fun h0 => h0.congr (h.eq_of_mIn (by obtain ⟨eblk, heb, _⟩ := ctx.hlib0.2.2.errnoValid; rw [heb]; rfl)
      (fun he => (ctx.hfresh _ ctx.st_mem_owned).2 (he.symm.trans ctx.hlib0.2.2.errnoBlkEq)))⟩
  · exact h.eq_of_mIn hs (fun he => hnw (he ▸ Or.inr (Or.inl ctx.st_mem_owned)))
  · obtain ⟨⟨_, _, wblk, hptr, hwb, _, _⟩, hdisj⟩ := ctx.out_writable hpos
    rw [hno] at hptr; cases hptr
    have hne : ob ≠ ctx.iw.stBid := fun he =>
      hdisj ob (by simp [hno, PtrBlock]) (Or.inl (he ▸ ctx.st_mem_owned))
    exact ifh_por_eq (h.eq_of_mIn (by rw [hwb]; rfl) hne)
  · intro b hb
    simp only [IfCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · obtain ⟨blk, hblk, hk, _⟩ := c3; exact ⟨blk, hblk, hk⟩
    · obtain ⟨blk, hblk, hk, _⟩ := c2; exact ⟨blk, hblk, hk⟩
    · obtain ⟨blk, hblk, hk, _⟩ := c1; exact ⟨blk, hblk, hk⟩
  · obtain ⟨⟨blk0, hb0, _⟩, _, hnown, _⟩ := ctx.hheadBlks b hb
    exact PreservesBlockMeta.of_blocks_eq
      (h.eq_of_mIn (by rw [hb0]; rfl) (fun he => hnown (he ▸ ctx.st_mem_owned)))

theorem IfEntryMemOK.base {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) : IfBase ctx mH := by
  have hinv := h.inv
  have hst := ifh_stMeta hinv
  rcases hinv with ⟨_, hwne, hs1, hs2, hs3, hs4, _⟩
  refine ⟨hst, hwne, hs1, hs2, hs3, hs4, fun wb hw => ?_⟩
  have hwo : wb ∈ ctx.iw.ownedList := by simp [InflateWitness.ownedList, hw]
  obtain ⟨wblk, hwb, _⟩ := ctx.hinv0.owned_heap wb hwo
  have hs : (ctx.mIn.blocks wb).isSome = true := by rw [hwb]; rfl
  exact ⟨hs, h.eq_of_mIn hs (hwne wb hw)⟩

/-- Entry register values at the first loop head. -/
def ifRvE (ctx : IfCtx) (nho nbi : Nat) : IfRegs :=
  { ret := .int .i32 (BitVec.ofInt 32 0), len := .undef, from_ := .undef, copy := .undef,
    out := ctx.availOut0, in_ := ctx.availIn0, bits := nbi, hold := nho, left := ctx.availOut0,
    have_ := ctx.availIn0, put := ctx.nextOut0, next := ctx.nextIn0 }

private theorem ifh_rd {m1 m2 : Mem} {p : Val} {n : Nat} (h : Readable m1 p n)
    (heq : ∀ b o, p = .ptr b o → m2.blocks b = m1.blocks b) : Readable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, (heq b off hp).trans hb, hin, hby⟩

private theorem ifh_wr {m1 m2 : Mem} {p : Val} {n : Nat} (h : Writable m1 p n)
    (heq : ∀ b o, p = .ptr b o → m2.blocks b = m1.blocks b) : Writable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := h
  exact ⟨b, off, blk, hp, (heq b off hp).trans hb, hperm, hin⟩

theorem IfEntryMemOK.core {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) {nho nbi : Nat}
    (hbits : nbi ≤ 39) (hhold : nho < 2 ^ 64) (hin32 : ctx.availIn0 < 2 ^ 32) (hout32 : ctx.availOut0 < 2 ^ 32) :
    IfCore ctx (ifRvE ctx nho nbi) (ifcSfOf ctx mH) ⟨none, none⟩
      ⟨mkIfRegs ctx (ifRvE ctx nho nbi), ctx.stkEnv, mH, ctx.osIn⟩ := by
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, hperm0, hin0, hal0⟩
  cases hinj
  have hsbE : mH.blocks ctx.sb = ctx.mIn.blocks ctx.sb := h.eq_of_mIn (by rw [hsb0]; rfl) ctx.sb_ne_st
  obtain ⟨c1, c2, c3⟩ := h.cells
  have hcode : ∀ b, IbStkBlk ctx.prog.tags mH b codeCTy →
      Zlib.Proof.Infback.CodeCellAt ctx.prog.tags mH b none := by
    intro b c
    obtain ⟨blk, hblk, hk, hp, hsz, hal⟩ := c
    have hsz' : blk.size = 4 := by rw [hsz, sizeofTy_codeCTy]; rfl
    have hal' : blk.align = 2 := by rw [hal, alignofTy_codeCTy]; rfl
    have hba := blk.baseAligned
    rw [hal'] at hba
    exact ⟨⟨blk, hblk, hsz', hal', hp, hk, hba⟩, fun cv h => by cases h⟩
  refine ⟨rfl, rfl, h.frame, ⟨_, _, sblk0, rfl, hsbE.trans hsb0, hperm0, hin0, hal0⟩, h.base,
    Or.inl ⟨_, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inr rfl, hbits, hhold, rfl, Nat.le_refl _, Nat.le_refl _,
    hout32, hin32, ifc_stateAt h.inv, ⟨?_, hcode _ c1, hcode _ c2⟩, ?_, ?_⟩
  · obtain ⟨blk, hblk, hk, hp, hsz, _⟩ := c3
    refine ⟨blk, hblk, ?_, hp, hk⟩
    rw [hsz, sizeofFlat_ty_eq rfl]; decide
  · refine ⟨Nat.le_refl _, ?_, Or.inl ⟨rfl, rfl⟩⟩
    rcases ctx.hin_buf with h0 | ⟨hrd, hdisj⟩
    · exact Or.inl h0
    · refine Or.inr (ifh_rd hrd (fun b o hp => ?_))
      obtain ⟨_, _, blk, hp', hb, _⟩ := hrd
      have hp2 : ctx.nextIn0 = .ptr b o := hp
      rw [hp2] at hp'; cases hp'
      exact h.eq_of_mIn (by rw [hb]; rfl)
        (fun he => hdisj b (by simp [hp2, PtrBlock]) (Or.inl (he ▸ ctx.st_mem_owned)))
  · refine ⟨Nat.le_refl _, Or.inl ⟨rfl, rfl⟩, ?_, Or.inl (Nat.sub_self _)⟩
    rcases ctx.hout_buf with h0 | ⟨hwr, hdisj⟩
    · exact Or.inl h0
    · refine Or.inr (ifh_wr hwr (fun b o hp => ?_))
      obtain ⟨_, _, blk, hp', hb, _⟩ := hwr
      rw [hp] at hp'; cases hp'
      exact h.eq_of_mIn (by rw [hb]; rfl)
        (fun he => hdisj b (by simp [hp, PtrBlock]) (Or.inl (he ▸ ctx.st_mem_owned)))

/-- State-block field reads outside `mode` are as at entry. -/
theorem IfEntryMemOK.st_rf {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) {fld : String}
    {fd : FieldDesc} (hf : inflateStateSchema.field? fld = some fd) (hd : fd.off + fd.sz ≤ 8 ∨ 12 ≤ fd.off) :
    readField? ctx.prog.tags mH ctx.st "inflate_state" fld =
      readField? ctx.prog.tags ctx.mIn ctx.st "inflate_state" fld := by
  obtain ⟨stblk0, hstb0, _, _, hsz0, _⟩ := ctx.hinv0.1
  rcases h.stcase with hst | ⟨_, mA, hA, hmut, _⟩
  · exact readField?_congr_block _ hst
  · have hstA : mA.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid :=
      hA _ (ctx.not_stk_of_mIn (by rw [hstb0]; rfl))
    rw [ctx.st_read_pres hmut ⟨stblk0, hstA.trans hstb0, hsz0⟩ hf (by omega)]
    exact readField?_congr_block _ hstA

theorem ifh_rv_unq {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty ty' : CTy}
    (hu : ty.unqual = ty'.unqual) : Sem.readVal tags m b off ty = Sem.readVal tags m b off ty' := by
  unfold Sem.readVal; rw [hu]

/-- The flat `u32` field value equals the `readNatField?` value. -/
theorem ifh_sfI_u32 {ctx : IfCtx} {m : Mem} {fld : String} {fd : FieldDesc} {n : Nat}
    (hf : inflateStateSchema.field? fld = some fd) (hty : fd.ty.unqual = .int .u32)
    (h : readNatField? ctx.prog.tags m ctx.st "inflate_state" fld = some n) :
    (ifcI ctx.prog.tags m ctx.iw.stBid fd.off .u32).toNat = n := by
  unfold readNatField? at h
  rw [readField?_state_eq hf] at h
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat fd.off) fd.ty with
  | none => rw [hv] at h; simp at h
  | some v =>
    rw [hv] at h
    have hv' : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat fd.off) (.int .u32) = some v :=
      (ifh_rv_unq (by rw [hty]; rfl)).trans hv
    have hs := ifcI_spec ⟨v, hv'⟩
    rw [hv'] at hs
    cases hs
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq, bind, Option.bind] at h
    simpa using h

theorem ifh_sfI_i32 {ctx : IfCtx} {m : Mem} {fld : String} {fd : FieldDesc} {n : Int}
    (hf : inflateStateSchema.field? fld = some fd) (hty : fd.ty.unqual = .int .i32)
    (h : readIntField? ctx.prog.tags m ctx.st "inflate_state" fld = some n) :
    (ifcI ctx.prog.tags m ctx.iw.stBid fd.off .i32).toInt = n := by
  unfold readIntField? at h
  rw [readField?_state_eq hf] at h
  cases hv : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat fd.off) fd.ty with
  | none => rw [hv] at h; simp at h
  | some v =>
    rw [hv] at h
    have hv' : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat fd.off) (.int .i32) = some v :=
      (ifh_rv_unq (by rw [hty]; rfl)).trans hv
    have hs := ifcI_spec ⟨v, hv'⟩
    rw [hv'] at hs
    cases hs
    simp only [Option.some.injEq, bind, Option.bind] at h
    simpa using h

theorem ifh_sfP {ctx : IfCtx} {m : Mem} {fld : String} {fd : FieldDesc} {v : Val}
    (hf : inflateStateSchema.field? fld = some fd)
    (h : readField? ctx.prog.tags m ctx.st "inflate_state" fld = some v) :
    ifcP ctx.prog.tags m ctx.iw.stBid fd.off fd.ty = v := by
  rw [readField?_state_eq hf] at h
  unfold ifcP; rw [h]; rfl

theorem ifh_sfI_u32' {ctx : IfCtx} {m : Mem} {fld : String} {fd : FieldDesc} {n off : Nat}
    (hf : inflateStateSchema.field? fld = some fd) (hty : fd.ty.unqual = .int .u32) (hoff : fd.off = off)
    (h : readNatField? ctx.prog.tags m ctx.st "inflate_state" fld = some n) :
    (ifcI ctx.prog.tags m ctx.iw.stBid off .u32).toNat = n := hoff ▸ ifh_sfI_u32 hf hty h

theorem ifh_sfI_i32' {ctx : IfCtx} {m : Mem} {fld : String} {fd : FieldDesc} {n : Int} {off : Nat}
    (hf : inflateStateSchema.field? fld = some fd) (hty : fd.ty.unqual = .int .i32) (hoff : fd.off = off)
    (h : readIntField? ctx.prog.tags m ctx.st "inflate_state" fld = some n) :
    (ifcI ctx.prog.tags m ctx.iw.stBid off .i32).toInt = n := hoff ▸ ifh_sfI_i32 hf hty h

theorem ifh_sf_mode {ctx : IfCtx} {m : Mem} {n : Nat}
    (h : readNatField? ctx.prog.tags m ctx.st "inflate_state" "mode" = some n) :
    (ifcSfOf ctx m).mode.toNat = n := by
  refine ifh_sfI_u32' (fld := "mode") (fd := ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩) ?_ ?_ ?_ h
  · zlib_schema_field_tac
  · rfl
  · rfl

theorem ifh_sf_wsize {ctx : IfCtx} {m : Mem} {n : Nat}
    (h : readNatField? ctx.prog.tags m ctx.st "inflate_state" "wsize" = some n) :
    (ifcSfOf ctx m).wsize.toNat = n := by
  refine ifh_sfI_u32' (fld := "wsize") (fd := ⟨"wsize", 72, .int .u32, 4, 4⟩) ?_ ?_ ?_ h
  · zlib_schema_field_tac
  · rfl
  · rfl

theorem ifh_sf_last {ctx : IfCtx} {m : Mem} {n : Int}
    (h : readIntField? ctx.prog.tags m ctx.st "inflate_state" "last" = some n) :
    (ifcSfOf ctx m).last.toInt = n := by
  refine ifh_sfI_i32' (fld := "last") (fd := ⟨"last", 12, .int .i32, 4, 4⟩) ?_ ?_ ?_ h
  · zlib_schema_field_tac
  · rfl
  · rfl

theorem ifh_sf_head {ctx : IfCtx} {m : Mem} {v : Val}
    (h : readField? ctx.prog.tags m ctx.st "inflate_state" "head" = some v) :
    (ifcSfOf ctx m).head = v := by
  have hf : inflateStateSchema.field? "head" = some ⟨"head", 56,
      .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩ := by
    zlib_schema_field_tac
  exact ifh_sfP hf h

theorem IfEntryMemOK.mode_at {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) :
    readNatField? ctx.prog.tags mH (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some ctx.mode0 ∨
    (ctx.mode0 = 16191 ∧
      readNatField? ctx.prog.tags mH (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16192) := by
  rcases h.stcase with hst | ⟨hm0, _, _, _, hmode⟩
  · exact Or.inl ((readNatField?_congr_block _ hst).trans ctx.hmode0)
  · exact Or.inr ⟨hm0, hmode⟩

/-- `IfHead` at the first loop head. -/
theorem IfEntryMemOK.head {ctx : IfCtx} {mH : Mem} (h : IfEntryMemOK ctx mH) {nho nbi : Nat}
    (hbits0 : nbi = ctx.bits0) (hbits : nbi ≤ 39) (hhold : nho < 2 ^ 64)
    (hin32 : ctx.availIn0 < 2 ^ 32) (hout32 : ctx.availOut0 < 2 ^ 32) :
    IfHead ctx (ifRvE ctx nho nbi) (ifcSfOf ctx mH) ⟨none, none⟩
      ⟨mkIfRegs ctx (ifRvE ctx nho nbi), ctx.stkEnv, mH, ctx.osIn⟩ := by
  have hc := h.core hbits hhold hin32 hout32
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj
  have hsbE : mH.blocks ctx.sb = ctx.mIn.blocks ctx.sb := h.eq_of_mIn (by rw [hsb0]; rfl) ctx.sb_ne_st
  have hmodeN : (ifcSfOf ctx mH).mode.toNat = ctx.mode0 ∨
      (ctx.mode0 = 16191 ∧ (ifcSfOf ctx mH).mode.toNat = 16192) := by
    rcases h.mode_at with hm | ⟨hm0, hm⟩
    · exact Or.inl (ifh_sf_mode hm)
    · exact Or.inr ⟨hm0, ifh_sf_mode hm⟩
  have hrfS : ∀ {fld : String} {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 8 ∨ 12 ≤ fd.off) →
      readField? ctx.prog.tags mH ctx.st "inflate_state" fld =
        readField? ctx.prog.tags ctx.mIn ctx.st "inflate_state" fld := fun hf hd => h.st_rf hf hd
  have hhd : readField? ctx.prog.tags mH ctx.st "inflate_state" "head" = some ctx.head0 :=
    (hrfS (fld := "head") (by zlib_schema_field_tac) (by decide)).trans ctx.hhead0
  have hblkH : ∀ b, IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b → mH.blocks b = ctx.mIn.blocks b := by
    intro b hb
    obtain ⟨⟨blk0, hb0, _⟩, _, hnown, _⟩ := ctx.hheadBlks b hb
    exact h.eq_of_mIn (by rw [hb0]; rfl) (fun he => hnown (he ▸ ctx.st_mem_owned))
  have hrfc : ∀ f, readField? ctx.prog.tags mH ctx.head0 "gz_header_s" f =
      readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" f := by
    intro f
    cases hh0 : ctx.head0 with
    | ptr hb ho => exact readField?_congr_block _ (hblkH hb (Or.inl (by rw [hh0]; rfl)))
    | _ => rfl
  refine ⟨hc, h.inv, ⟨fun hm0 hb0 _ => ?_, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩,
    fun msg0 h0 => ⟨msg0, (readField?_congr_block _ hsbE).trans h0, Or.inl rfl⟩,
    fun _ => rfl, ifh_sf_head hhd, fun _ => rfl,
    ?_, fun f _ => Or.inl (hrfc f), ?_, ⟨⟨fun hne => absurd rfl hne, ?_, ?_, ifh_sf_head hhd⟩, ?_, ?_⟩⟩
  · -- noInput
    refine ⟨hbits0.trans hb0, ?_, ?_⟩
    · have hl0 : readIntField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "last" = some 0 :=
        ctx.hheadLast (by rw [ctx.hmode0, hm0])
      have hlH : readIntField? ctx.prog.tags mH ctx.st "inflate_state" "last" = some 0 := by
        unfold readIntField?
        rw [hrfS (fld := "last") (by zlib_schema_field_tac) (by decide)]
        exact hl0
      have := ifh_sf_last hlH
      exact BitVec.eq_of_toInt_eq (by rw [this]; rfl)
    · rcases hmodeN with hm | ⟨hm', _⟩
      · exact Or.inl (hm.trans hm0)
      · rw [hm0] at hm'; exact absurd hm' (by decide)
  · -- headC
    refine ctx.hheadC.congr hblkH (fun hnn fl len elen hmd hfl hfb hln hel => ?_)
    rcases h.stcase with hst | ⟨_, _, _, _, hmode⟩
    · rcases ctx.hheadC with hn | ⟨_, _, _, _, hx⟩
      · exact absurd hn hnn
      · refine hx fl len elen ?_ ?_ hfb ?_ ?_
        · rw [← readNatField?_congr_block _ hst]; exact hmd
        · rw [← readField?_congr_block _ hst]; exact hfl
        · rw [← readNatField?_congr_block _ hst]; exact hln
        · cases hh0 : ctx.head0 with
          | ptr hb ho =>
            rw [hh0] at hel
            rw [← readNatField?_congr_block _ (hblkH hb (Or.inl (by rw [hh0]; rfl)))]; exact hel
          | _ => rw [hh0] at hel; simp [readNatField?, readField?] at hel
    · rw [hmode] at hmd; cases hmd
  · -- entry
    intro hent
    rcases h.stcase with hst | ⟨_, _, _, _, _⟩
    · refine ⟨rfl, rfl, rfl, rfl, fun b hs => ?_, fun b hn hs => h.new b hn hs⟩
      by_cases he : b = ctx.iw.stBid
      · subst he; exact hst
      · exact h.eq_of_mIn hs he
    · rename_i hmode
      rw [ifh_sf_mode hmode] at hent; exact absurd hent (by decide)
  · -- no output yet: the output block is as at entry
    intro _ b hpos hob
    obtain ⟨⟨b1, o1, blk1, hp1, hb1, _⟩, hd⟩ := ctx.out_writable hpos
    have hob' : PtrBlock ctx.nextOut0 = some b := hob
    rw [hp1] at hob'; simp only [PtrBlock, Option.some.injEq] at hob'; subst hob'
    exact h.eq_of_mIn (by rw [hb1]; rfl) (fun he => hd b1 hob (Or.inl (he ▸ ctx.st_mem_owned)))
  · -- `msg` as at entry
    intro msg' hm
    exact Or.inl ((readField?_congr_block _ hsbE).symm.trans hm)
  · -- wsize
    have hws : readNatField? ctx.prog.tags mH ctx.st "inflate_state" "wsize" = some ctx.wsize0 := by
      unfold readNatField?
      rw [hrfS (fld := "wsize") (by zlib_schema_field_tac) (by decide)]
      exact ctx.hwsize0
    exact ifh_sf_wsize hws
  · exact IfTotals.of_sb_eq (IfTotals.entry ctx) hsbE

end Zlib.Proof.InflateMain
