import Zlib.Proof.Inflate.Main.Tbl.Lt3

/-!
# `Zlib.Proof.InflateMainTblLt4` — CODELENS: `if (here.val < 16) { DROPBITS(here.bits); lens[have++] = here.val; }`
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

def tlLensHaveA (rhs : CExpr) : AnnStmt :=
  .expr (.assign .eq (.index (.arrow (.var "state") "lens")
    (.incDec .postInc (.arrow (.var "state") "have"))) rhs)

def tlArmLt16 : AnnStmt := .block [tlDropHere, tlLensHaveA (.member (.var "here") "val")]

theorem tl_meas_mono {mo l h b h' b' : Nat} (hp : 8 * h' + b' ≤ 8 * h + b) :
    ifMeasOf mo l h' b' ≤ ifMeasOf mo l h b := by
  unfold ifMeasOf ifProg; split <;> omega

theorem tl_u16_val (v : BitVec 16) : BitVec.ofInt 16 (valIntNum .u16 v) = v := by
  change BitVec.ofInt 16 ((v.toNat : Nat) : Int) = v
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem tl_vc_arm_lt16 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv rv1 : IfRegs} {sf : IfFields} {sv sv1 : IfStkVals} {s s1 : SymState} {k : ContPost}
    {cv : CodeVal}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16198)
    (hlt : sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat)
    (hc1 : IfCore ctx rv1 sf sv1 s1) (hhere : sv1.here = some cv) (hag : NbAgree rv rv1)
    (hhv : rv1.have_ ≤ rv.have_) (hblk1 : ∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = s.mem.blocks b)
    (hos1 : s1.os = s.os) (hbits : cv.bits.toNat ≤ rv1.bits) (hval : cv.val.toNat < 16)
    (hk : ∀ rv' sf' sv' s', TlCdlHead ctx rv' sf' sv' s' → sf.shave.toNat < sf'.shave.toNat →
      ifMeas ctx s' ≤ ifMeas ctx s → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s1 tlArmLt16 := by
  have hc := hh.core
  obtain ⟨b1, b2, b3, b4, b5, _, _, _⟩ := tl_cdl_facts hh hmode
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by rw [hmode]; decide
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_ne : ctx.iw.stBid ≠ ctx.hereBid := hne_mIn _ (by rw [hstb0]; rfl)
  have hsb_ne : ctx.sb ≠ ctx.hereBid := hne_mIn _ (by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl)
  have hinv1 := tl_inv_here hc hh.inv hblk1
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 : r1 = mkIfRegs ctx rv1 := hc1.regs_eq
  have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
  subst hr1 hs1
  unfold tlArmLt16
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine tl_vc_drop_here hc1 hhere hbits (fun s2 hc2 hm2 ho2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  have hr2 := hc2.regs_eq
  have hs2 := hc2.stack_eq
  simp only at hr2 hs2 hm2 ho2
  subst hr2 hs2
  have hm2' := hm2.symm
  have ho2' := ho2.symm
  subst hm2' ho2'
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  have hval2 : ∀ (m' : Mem) (sv' : IfStkVals) (rv' : IfRegs) (sf' : IfFields) (s' : SymState),
      IfCore ctx rv' sf' sv' s' → sv'.here = some cv →
      Sem.readVal ctx.prog.tags s'.mem ctx.hereBid (Int64.ofInt ((0 : Int64).toInt + ((2 : Nat) : Int)))
        (.int .u16) = some (.int .u16 cv.val) := fun _ sv' _ _ _ hc' hh' => by
    obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc'.stk_at
    exact (hcv cv hh').2.2
  refine tl_vc_lens_have_assign (ik := .u16) (bw := cv.val) hc2 (by omega)
    (fun s3 hc3 K mv mh _ hmh hK => tl_read_here hc3 (tl_fl_code ctx).2.2 (hval2 m1 _ _ _ _ hc3 hhere)
      (fun p hp => by rw [hmh p hp]; exact hst_ne) hK)
    (fun s' mA hc' hos' hmA hmB hrd => ?_)
  rw [tl_u16_val] at hrd
  dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length])
    (by rw [hc'.stack_eq])]
  -- the new head
  have hsucc : (BitVec.ofNat 32 (sf.shave.toNat + 1)).toNat = sf.shave.toNat + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sa := hc'.state_at
  have sa2 := hc2.state_at
  have rdA : ∀ (fld : String) (off : Nat) (get : IfFields → BitVec 32),
      (off, 4, CTy.int .u32, fun sf => Val.int .u32 (get sf)) ∈ ifFieldTable →
      inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩ →
      readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        some (get { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) }).toNat :=
    fun _ _ _ hm hf => IfStateAt.readNat_u32 sa hm hf
  have rdB : ∀ (fld : String) (off : Nat) (get : IfFields → BitVec 32),
      (off, 4, CTy.int .u32, fun sf => Val.int .u32 (get sf)) ∈ ifFieldTable →
      inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩ →
      readNatField? ctx.prog.tags m1 (.ptr ctx.iw.stBid 0) "inflate_state" fld = some (get sf).toNat :=
    fun _ _ _ hm hf => IfStateAt.readNat_u32 sa2 hm hf
  have rd := fun (fld : String) (off : Nat) (get : IfFields → BitVec 32)
      (hm : (off, 4, CTy.int .u32, fun sf => Val.int .u32 (get sf)) ∈ ifFieldTable)
      (hf : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩) =>
    And.intro (rdA fld off get hm hf) (rdB fld off get hm hf)
  have hhv2 : readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "have" =
      some (sf.shave.toNat + 1) := by
    rw [(rd "have" 156 (fun sf => sf.shave) (by simp [ifFieldTable]) (by zlib_schema_field_tac)).1]
    exact congrArg some hsucc
  have hmd2 : readNatField? ctx.prog.tags m1 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16198 := by
    rw [hc2.readNat_mode, hmode]
  have hmd' : readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16198 := by
    rw [hc'.readNat_mode]; exact congrArg some hmode
  have hcl := tlModeCl_codelens_step hinv1 hc2.st_blk8328 hmd2 hmd'
    (rd "have" 156 (fun sf => sf.shave) (by simp [ifFieldTable]) (by zlib_schema_field_tac)).2 hhv2
    (rd "nlen" 148 (fun sf => sf.nlen) (by simp [ifFieldTable]) (by zlib_schema_field_tac)).2
    (rd "nlen" 148 (fun sf => sf.nlen) (by simp [ifFieldTable]) (by zlib_schema_field_tac)).1
    (rd "ndist" 152 (fun sf => sf.ndist) (by simp [ifFieldTable]) (by zlib_schema_field_tac)).2
    (rd "ndist" 152 (fun sf => sf.ndist) (by simp [ifFieldTable]) (by zlib_schema_field_tac)).1
    (rd "lenbits" 136 (fun sf => sf.lenbits) (by simp [ifFieldTable]) (by zlib_schema_field_tac)).2
    (rd "lenbits" 136 (fun sf => sf.lenbits) (by simp [ifFieldTable]) (by zlib_schema_field_tac)).1
    hlt hmA hmB hrd (by omega)
  have hmut : MemMutRange m1 s'.mem ctx.iw.stBid 156 1384 :=
    (hmA.widen (Nat.le_refl _) (by omega)).trans (hmB.widen (by omega) (by omega))
  have hnext' : readField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "next" =
      readField? ctx.prog.tags m1 (.ptr ctx.iw.stBid 0) "inflate_state" "next" := by
    rw [tl_readField_st sa (fld := "next") (get := fun sf => sf.snext) (by zlib_schema_field_tac)
      (by simp [ifFieldTable]),
      tl_readField_st sa2 (fld := "next") (get := fun sf => sf.snext) (by zlib_schema_field_tac)
      (by simp [ifFieldTable])]
  have hinv' := tlInv_of_mid hinv1 hmut (Nat.le_refl _) (Nat.le_refl _) ⟨_, hhv2⟩ hnext' hcl
  have hblk' : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → s'.mem.blocks b = s.mem.blocks b :=
    fun b hb hbh => (hmB.2.1 b hb).trans ((hmA.2.1 b hb).trans (hblk1 b hbh))
  have hsbeq : s'.mem.blocks ctx.sb = s.mem.blocks ctx.sb := hblk' _ ctx.sb_ne_st hsb_ne
  have hmsg' : IfMsgOk ctx s'.mem := IfMsgOk.of_pres hh.msg hsbeq
    (fun b blk hb hk => hblk' b (hc.glob_ne_st hb hk) (fun he => by
      subst he
      obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
      rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk))
  have hh' := tl_head_mk2 hh hmr hc' hinv' hmsg' (by dsimp only; rw [hmode]; decide)
    (fun _ => (hag.1).trans (hh.ret0 (by rw [hmode]; decide))) hag.2.2.2.2.1
    (by dsimp only; omega) rfl rfl
    (fun b hb hbs hs => hblk' b hb (hne_mIn b hs))
    (IfTotals.of_sb_eq hh.lf.2.2 hsbeq) hag.2.2.2.2.2.2.1
    (tl_mc_of_pres hh hsbeq (fun b blk hb hk => hblk' b (hc.glob_ne_st hb hk) (fun he => by
      subst he
      obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
      rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk)))
  refine hk _ _ _ _ ⟨hh', by dsimp only; exact hmode⟩ (by dsimp only; omega) ?_
  rw [hc'.ifMeas_eq', hc.ifMeas_eq']
  dsimp only
  rw [hmode, hag.2.2.2.2.2.2.1]
  exact tl_meas_mono (by have := hag.2.2.2.2.2.2.2.2; omega)

end Zlib.Proof.InflateMain.Tbl
