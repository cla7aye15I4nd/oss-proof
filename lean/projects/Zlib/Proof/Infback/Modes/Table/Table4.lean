import Zlib.Proof.Infback.Modes.Table.Table3

/-!
# `Zlib.Proof.InfbackModesTable4` — `IbCore.step_table` (range-based rebuild after `inflate_table`)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `readVal` agrees when the block metadata and the bytes read agree. -/
theorem ib_readVal_eq_of_bytes {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk blk' : Block}
    {pOff : Int64} {ty : CTy}
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk') (hmeta : BlockMetaEq blk blk')
    (hp0 : 0 ≤ pOff.toInt) (hp_sz : pOff.toInt.toNat + sizeofTy tags ty ≤ blk.size)
    (hbytes : ∀ i, pOff.toInt.toNat ≤ i → i < pOff.toInt.toNat + sizeofTy tags ty → blk'.bytes i = blk.bytes i) :
    Sem.readVal tags m' b pOff ty = Sem.readVal tags m b pOff ty := by
  have hrb : ∀ len, len ≤ sizeofTy tags ty → m'.readBytes b pOff len = m.readBytes b pOff len := by
    intro len hlen
    have hin : Mem.inBounds blk pOff len = true := inBounds_iff.mpr ⟨hp0, by omega⟩
    have hin' : Mem.inBounds blk' pOff len = true := by simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some; apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes (pOff.toInt.toNat + i) (by omega) (by omega)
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

/-- Range-local effect on the state block only. -/
def StRanges (ctx : IbCtx) (ranges : List (BlockId × Nat × Nat)) : Prop :=
  ∀ r ∈ ranges, r.1 = ctx.ibw.stBid

/-- State-block reads outside every range survive a range-local effect. -/
theorem ib_st_readVal_pres {ctx : IbCtx} {m m' : Mem} {os : OSState}
    {ranges : List (BlockId × Nat × Nat)} {stblk : Block}
    (heff : LocalEffect m m' os os ranges (fun _ => False) (fun _ => False) (fun _ => False))
    (htouch : TouchesBlock ranges ctx.ibw.stBid)
    (hstb : m.blocks ctx.ibw.stBid = some stblk) (hsz : 8328 ≤ stblk.size)
    (o : Nat) (ty : CTy) (hb : o + sizeofTy ctx.prog.tags ty ≤ 8328)
    (hdis : ∀ r ∈ ranges, r.1 = ctx.ibw.stBid → r.2.2 ≤ o ∨ o + sizeofTy ctx.prog.tags ty ≤ r.2.1) :
    Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat o) ty =
      Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat o) ty := by
  obtain ⟨blk', hb', hmeta, hbytes⟩ := heff.2.2.2.1 _ _ hstb (Or.inl htouch) id
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have ho : (Int64.ofNat o).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  have hon : (Int64.ofNat o).toInt.toNat = o := by rw [ho]; rfl
  refine ib_readVal_eq_of_bytes hstb hb' hmeta (by rw [ho]; omega) (by rw [hon]; omega) ?_
  intro i hi1 hi2
  rw [hon] at hi1 hi2
  refine hbytes id i ?_
  rintro ⟨r, hr, hrb, h1, h2⟩
  rcases hdis r hr hrb with h | h <;> omega

/-- Rebuild `IbCore` after a call whose effect is local to byte ranges of the state block that
avoid `window`, `wbits`, `wsize`, `wnext`, `whave`, `sane`, `dmax`; the new `IbStateAt` is
supplied by the caller (use `ib_st_readVal_pres` for untouched fields). -/
theorem IbCore.step_table {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf sf' : IbFields} {sv : IbStkVals} {s : SymState} {m' : Mem}
    {ranges : List (BlockId × Nat × Nat)}
    (hc : IbCore ctx strict rv sf sv s)
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' s.os)
    (heff : LocalEffect s.mem m' s.os s.os ranges (fun _ => False) (fun _ => False) (fun _ => False))
    (hst : StRanges ctx ranges) (htouch : TouchesBlock ranges ctx.ibw.stBid)
    (hfar : ∀ r ∈ ranges, 136 ≤ r.2.1 ∧ r.2.2 ≤ 8312)
    (hsf' : IbStateAt ctx m' sf') (hwh0 : sf'.whave = sf.whave) :
    IbCore ctx strict rv sf' sv { s with mem := m' } := by
  have hpres : ∀ b, b ≠ ctx.ibw.stBid → (s.mem.blocks b).isSome = true → m'.blocks b = s.mem.blocks b :=
    fun b hne hs => heff.2.2.1 b hs (fun ⟨r, hr, hrb⟩ => hne (hrb ▸ (hst r hr).symm ▸ rfl)) id id
  obtain ⟨hne_st, hne_win, hwin_ne_st⟩ := ctx.blocks_disj
  obtain ⟨hn_stk, hh_stk, hl_stk⟩ := IbFrame.st_ne_stk ctx
  have hsome_of : ∀ {b} {blk : Block}, s.mem.blocks b = some blk → (s.mem.blocks b).isSome = true :=
    fun hb => by rw [hb]; rfl
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, _⟩; cases hinj
  have hsb_eq : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hpres _ hne_st (hsome_of hsb)
  rcases hc.ibw_inv with ⟨⟨stblk, hstb, hsk, hsp, hssz, hsal⟩, hptr, hwst, hw8, hw15, hwr, hstp, hza, hzf, hop,
    hwin, hwb, hws, hwn, hwh, hsane, hdmax⟩
  rcases hwr with ⟨_, _, wblk, hinj, hwb0, hwp, hwin0⟩; cases hinj
  have hwin_eq : m'.blocks ctx.ibw.winBid = s.mem.blocks ctx.ibw.winBid :=
    hpres _ hwin_ne_st (hsome_of hwb0)
  obtain ⟨stblk', hstb', hmeta, _⟩ := heff.2.2.2.1 _ _ hstb (Or.inl htouch) id
  have hssz' : 8328 ≤ stblk.size := by
    have := hssz; omega
  have hrf : ∀ (fld : String) (fd : FieldDesc), inflateStateSchema.field? fld = some fd →
      fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 136 ∨ (8312 ≤ fd.off ∧ fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 8328) →
      readField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" fld := by
    intro fld fd hfd hrng
    rw [readField?_inflate_state_eq hfd, readField?_inflate_state_eq hfd]
    exact ib_st_readVal_pres heff htouch hstb hssz' fd.off fd.ty (by omega)
      (fun r hr _ => by have := hfar r hr; omega)
  have hrnf : ∀ (fld : String) (fd : FieldDesc), inflateStateSchema.field? fld = some fd →
      fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 136 ∨ (8312 ≤ fd.off ∧ fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 8328) →
      readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" fld :=
    fun fld fd hfd hrng => by unfold readNatField?; rw [hrf fld fd hfd hrng]
  have hibw' : InflateBackInv ctx.prog.tags m' (.ptr ctx.sb ctx.soff) ctx.ibw := by
    refine ⟨⟨stblk', hstb', by rw [hmeta.2.2.2.1]; exact hsk, by rw [hmeta.2.2.1]; exact hsp,
      by rw [hmeta.1]; exact hssz, by rw [hmeta.2.1]; exact hsal⟩, hptr, hwst, hw8, hw15,
      ⟨_, _, wblk, rfl, hwin_eq.trans hwb0, hwp, hwin0⟩,
      (readField?_congr_block _ hsb_eq).trans hstp, (readField?_congr_block _ hsb_eq).trans hza,
      (readField?_congr_block _ hsb_eq).trans hzf, ?_, ?_⟩
    · obtain ⟨op, hop1, hop2⟩ := hop
      exact ⟨op, (readField?_congr_block _ hsb_eq).trans hop1, hop2⟩
    · dsimp only at hwin hwb hws hwn hwh hsane hdmax ⊢
      obtain ⟨wh, hwh1, hwh2⟩ := hwh
      exact ⟨(hrf "window" _ (by zlib_schema_field_tac) (Or.inl (by rw [sizeofTy_ptr]; decide))).trans hwin,
        (hrnf "wbits" _ (by zlib_schema_field_tac) (Or.inl (by rw [sizeofTy_int]; decide))).trans hwb,
        (hrnf "wsize" _ (by zlib_schema_field_tac) (Or.inl (by rw [sizeofTy_int]; decide))).trans hws,
        (hrnf "wnext" _ (by zlib_schema_field_tac) (Or.inl (by rw [sizeofTy_int]; decide))).trans hwn,
        ⟨wh, (hrnf "whave" _ (by zlib_schema_field_tac) (Or.inl (by rw [sizeofTy_int]; decide))).trans hwh1, hwh2⟩,
        (hrnf "sane" _ (by zlib_schema_field_tac) (Or.inr ⟨by decide, by rw [sizeofTy_int]; decide⟩)).trans hsane,
        (hrnf "dmax" _ (by zlib_schema_field_tac) (Or.inl (by rw [sizeofTy_int]; decide))).trans hdmax⟩
  exact {
    regs_eq := hc.regs_eq
    stack_eq := hc.stack_eq
    bud_ok := hc.bud_ok
    frame := hc.frame.step_localEffect hlib' heff (fun b hb => by
      rcases hb with ⟨r, hr, hrb⟩ | hb
      · exact Or.inr (Or.inl (hrb.symm.trans (hst r hr)))
      · exact hb.elim)
    sb_tc := TypedCell.congr_block hsb_eq hc.sb_tc
    ibw_inv := hibw'
    ret_ty := hc.ret_ty
    len_ty := hc.len_ty
    from_ty := hc.from_ty
    copy_ty := hc.copy_ty
    bits_le := hc.bits_le
    hold_lt := hc.hold_lt
    have_lt := hc.have_lt
    state_at := hsf'
    stk_at := hc.stk_at.congr_stk
      (hpres _ (fun h => hn_stk h.symm) (by obtain ⟨⟨nb, hnb, _⟩, _⟩ := hc.stk_at; rw [hnb]; rfl))
      (hpres _ (fun h => hh_stk h.symm) (by obtain ⟨_, _, ⟨⟨hb, hhb, _⟩, _⟩, _⟩ := hc.stk_at; rw [hhb]; rfl))
      (hpres _ (fun h => hl_stk h.symm) (by obtain ⟨_, _, _, ⟨⟨lb, hlb, _⟩, _⟩⟩ := hc.stk_at; rw [hlb]; rfl))
    in_buf := hc.in_buf.congr_blocks (fun ib _ _ hn3 _ _ hs => hpres ib hn3 hs)
    win_ok := by rw [hwh0]; exact hc.win_ok.congr_win hwin_eq }


end Zlib.Proof.Infback
