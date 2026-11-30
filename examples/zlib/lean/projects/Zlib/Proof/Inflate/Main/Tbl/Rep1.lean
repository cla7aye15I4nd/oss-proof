import Zlib.Proof.Inflate.Main.Tbl.Body

/-!
# `Zlib.Proof.InflateMainTblRep1` — CODELENS repeat arms: shared head steps

* `tl_head_regs`: the shared head after register / `here`-cell only steps (same flat state).
* `tl_lens_step_head`: the shared head in CODELENS after `lens[have++] = v` (`v ≤ 15`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

theorem tl_head_regs {ctx : IfCtx} {rv rv' : IfRegs} {sf : IfFields} {sv sv' : IfStkVals}
    {s s' : SymState}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hc' : IfCore ctx rv' sf sv' s')
    (hblk : ∀ b, b ≠ ctx.hereBid → s'.mem.blocks b = s.mem.blocks b)
    (hret : rv'.ret = rv.ret) (hout : rv'.out = rv.out) (hhv : rv'.have_ ≤ rv.have_)
    (hlft : rv'.left = rv.left) :
    IfHead ctx rv' sf sv' s' := by
  have hc := hh.core
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  have hsb_ne : ctx.sb ≠ ctx.hereBid := hne_mIn _ (by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl)
  have hsbeq := hblk _ hsb_ne
  have hnb : sf.mode.toNat ≠ M_BAD := by unfold M_BAD; omega
  exact tl_head_mk2 hh hmr hc' (tl_inv_here hc hh.inv hblk)
    (IfMsgOk.of_pres hh.msg hsbeq (fun b blk hb hk => hblk b (fun he => by
      subst he
      obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
      rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk)))
    ⟨by omega, by unfold M_BAD at hnb; omega, by omega⟩
    (fun _ => hret.trans (hh.ret0 hnb)) hout hhv rfl rfl
    (fun b _ _ hs => hblk b (hne_mIn b hs))
    (IfTotals.of_sb_eq hh.lf.2.2 hsbeq) hlft
    (tl_mc_of_pres hh hsbeq (fun b blk hb hk => hblk b (fun he => by
      subst he
      obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
      rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk)))

theorem tl_lens_step_head {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} {mA : Mem} {v : BitVec 16}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16198)
    (hlt : sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat)
    (hc' : IfCore ctx rv { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } sv s')
    (hmA : MemMutRange s.mem mA ctx.iw.stBid 156 160)
    (hmB : MemMutRange mA s'.mem ctx.iw.stBid (168 + 2 * sf.shave.toNat) (168 + 2 * sf.shave.toNat + 2))
    (hrd : Sem.readVal ctx.prog.tags s'.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * sf.shave.toNat)) (.int .u16) =
      some (.int .u16 v)) (hv : v.toNat ≤ 15) :
    IfHead ctx rv { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } sv s' ∧
      ifMeas ctx s' = ifMeas ctx s := by
  have hc := hh.core
  obtain ⟨b1, b2, b3, b4, _, _, _, _⟩ := tl_cdl_facts hh hmode
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by rw [hmode]; decide
  have hsucc : (BitVec.ofNat 32 (sf.shave.toNat + 1)).toNat = sf.shave.toNat + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sa := hc'.state_at
  have sa0 := hc.state_at
  have rdA : ∀ (fld : String) (off : Nat) (get : IfFields → BitVec 32),
      (off, 4, CTy.int .u32, fun sf => Val.int .u32 (get sf)) ∈ ifFieldTable →
      inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩ →
      readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        some (get { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) }).toNat :=
    fun _ _ _ hm hf => IfStateAt.readNat_u32 sa hm hf
  have rdB : ∀ (fld : String) (off : Nat) (get : IfFields → BitVec 32),
      (off, 4, CTy.int .u32, fun sf => Val.int .u32 (get sf)) ∈ ifFieldTable →
      inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩ →
      readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld = some (get sf).toNat :=
    fun _ _ _ hm hf => IfStateAt.readNat_u32 sa0 hm hf
  have hhv2 : readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "have" =
      some (sf.shave.toNat + 1) := by
    rw [rdA "have" 156 (fun sf => sf.shave) (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
    exact congrArg some hsucc
  have hmd0 : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16198 := by
    rw [hc.readNat_mode, hmode]
  have hmd' : readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16198 := by
    rw [hc'.readNat_mode]; exact congrArg some hmode
  have hcl := tlModeCl_codelens_step hh.inv hc.st_blk8328 hmd0 hmd'
    (rdB "have" 156 (fun sf => sf.shave) (by simp [ifFieldTable]) (by zlib_schema_field_tac)) hhv2
    (rdB "nlen" 148 (fun sf => sf.nlen) (by simp [ifFieldTable]) (by zlib_schema_field_tac))
    (rdA "nlen" 148 (fun sf => sf.nlen) (by simp [ifFieldTable]) (by zlib_schema_field_tac))
    (rdB "ndist" 152 (fun sf => sf.ndist) (by simp [ifFieldTable]) (by zlib_schema_field_tac))
    (rdA "ndist" 152 (fun sf => sf.ndist) (by simp [ifFieldTable]) (by zlib_schema_field_tac))
    (rdB "lenbits" 136 (fun sf => sf.lenbits) (by simp [ifFieldTable]) (by zlib_schema_field_tac))
    (rdA "lenbits" 136 (fun sf => sf.lenbits) (by simp [ifFieldTable]) (by zlib_schema_field_tac))
    hlt hmA hmB hrd hv
  have hmut : MemMutRange s.mem s'.mem ctx.iw.stBid 156 1384 :=
    (hmA.widen (Nat.le_refl _) (by omega)).trans (hmB.widen (by omega) (by omega))
  have hnext' : readField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "next" =
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "next" := by
    rw [tl_readField_st sa (fld := "next") (get := fun sf => sf.snext) (by zlib_schema_field_tac)
      (by simp [ifFieldTable]),
      tl_readField_st sa0 (fld := "next") (get := fun sf => sf.snext) (by zlib_schema_field_tac)
      (by simp [ifFieldTable])]
  have hinv' := tlInv_of_mid hh.inv hmut (Nat.le_refl _) (Nat.le_refl _) ⟨_, hhv2⟩ hnext' hcl
  refine ⟨tl_head_step hh hc' hinv' hmut rfl hmr rfl rfl (Nat.le_refl _) rfl rfl rfl, ?_⟩
  rw [hc'.ifMeas_eq', hc.ifMeas_eq']

end Zlib.Proof.InflateMain.Tbl
