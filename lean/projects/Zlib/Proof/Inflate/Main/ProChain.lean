import Zlib.Proof.Inflate.Main.LoopHead

/-!
# `Zlib.Proof.InflateMainProChain` — statements `[16..21]` of `inflate` at the `W` level

`state = strm->state; if (mode == TYPE) mode = TYPEDO; LOAD(); in = have; out = left; ret = Z_OK;`
from the post-declaration registers to `mkIfRegs ctx (ifRvE ctx nho bits0)` with `IfEntryMemOK`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (ModeW IbStkBlk)

theorem ifh_nat_rv {tags : TypeEnv} {m : Mem} {p : Val} {tag fld : String} {b : BlockId} {off : Int64}
    {ty : CTy} {k : IntKind} {n : Nat}
    (hrv : readField? tags m p tag fld = Sem.readVal tags m b off ty) (hu : ty.unqual = .int k)
    (hs : k.signed = false) (h : readNatField? tags m p tag fld = some n) :
    Sem.readVal tags m b off ty = some (.int k (BitVec.ofNat k.bits n)) := by
  unfold readNatField? at h
  rw [hrv] at h
  have e := ifh_rv_unq (tags := tags) (m := m) (b := b) (off := off) (ty := ty) (ty' := .int k)
    (by rw [hu]; rfl)
  rw [e] at h ⊢
  cases hv : Sem.readVal tags m b off (.int k) with
  | none => rw [hv] at h; cases h
  | some v =>
    obtain ⟨bv, rfl⟩ := Zlib.Proof.DeflateApi.readVal_int_shape hv
    rw [hv] at h
    simp [hs] at h
    subst h; simp

theorem ifh_hold_bits {ctx : IfCtx} {m : Mem}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) :
    ∃ ho bi, readNatField? ctx.prog.tags m ctx.st "inflate_state" "hold" = some ho ∧
      readNatField? ctx.prog.tags m ctx.st "inflate_state" "bits" = some bi ∧ bi ≤ 39 := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨ho, bi, _, _, _, _, _, _, _, _, _, _, _, _, hho, hbi, hb39, _⟩, _⟩
  exact ⟨ho, bi, hho, hbi, hb39⟩

theorem IfEntryMemOK.typedo {ctx : IfCtx} {m m3 : Mem} (h : IfEntryMemOK ctx m)
    (hst : m.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid) (hm0 : ctx.mode0 = 16191)
    (hmut : MemMutRange m m3 ctx.iw.stBid 8 (8 + 4))
    (hmode : readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16192) :
    IfEntryMemOK ctx m3 := by
  have hA : ∀ b, b ∉ ctx.stkBlks → m.blocks b = ctx.mIn.blocks b := by
    intro b hb
    by_cases he : b = ctx.iw.stBid
    · subst he; exact hst
    · exact h.other b he hb
  obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1
  have hfr := h.frame.step_memMutRange (herr := (fun he => absurd he h.frame.st_ne_errno)) hmut (by rw [hst, hstb0]; rfl) (Or.inr (Or.inl rfl))
  have hne : ∀ b, b ∈ ctx.stkBlks → b ≠ ctx.iw.stBid := fun b hb he =>
    ctx.not_stk_of_mIn (b := b) (by rw [he, hstb0]; rfl) hb
  have hcell : ∀ b ty, b ∈ ctx.stkBlks → IbStkBlk ctx.prog.tags m b ty → IbStkBlk ctx.prog.tags m3 b ty := by
    intro b ty hb c
    obtain ⟨blk, hblk, r⟩ := c
    exact ⟨blk, (hmut.2.1 b (hne b hb)).trans hblk, r⟩
  obtain ⟨c1, c2, c3⟩ := h.cells
  refine ⟨fun b hb hs => (hmut.2.1 b hb).trans (h.other b hb hs), Or.inr ⟨hm0, m, hA, hmut, hmode⟩,
    ⟨hcell _ _ (by simp [IfCtx.stkBlks]) c1, hcell _ _ (by simp [IfCtx.stkBlks]) c2,
      hcell _ _ (by simp [IfCtx.stkBlks]) c3⟩, fun b hn hs => ?_, h.ge, Nat.le_trans h.nb hmut.1,
    hfr.libOk⟩
  by_cases he : b = ctx.iw.stBid
  · subst he; rw [hstb0] at hn; cases hn
  · rw [hmut.2.1 b he] at hs; exact h.new b hn hs

theorem ifh_nat_lt {tags : TypeEnv} {m : Mem} {p : Val} {tag fld : String} {b : BlockId} {off : Int64}
    {ty : CTy} {k : IntKind} {n : Nat}
    (hrv : readField? tags m p tag fld = Sem.readVal tags m b off ty) (hu : ty.unqual = .int k)
    (hs : k.signed = false) (h : readNatField? tags m p tag fld = some n) : n < 2 ^ k.bits := by
  unfold readNatField? at h
  rw [hrv] at h
  have e := ifh_rv_unq (tags := tags) (m := m) (b := b) (off := off) (ty := ty) (ty' := .int k)
    (by rw [hu]; rfl)
  rw [e] at h
  cases hv : Sem.readVal tags m b off (.int k) with
  | none => rw [hv] at h; cases h
  | some v =>
    obtain ⟨bv, rfl⟩ := Zlib.Proof.DeflateApi.readVal_int_shape hv
    rw [hv] at h
    simp [hs] at h
    subst h; exact bv.isLt

/-- The reads `LOAD()` performs, at a prologue memory. -/
theorem IfEntryMemOK.loadFacts {ctx : IfCtx} {mX : Mem} (h : IfEntryMemOK ctx mX) :
    ∃ nho, nho < 2 ^ 64 ∧ ctx.bits0 ≤ 39 ∧
    (∃ blk, mX.blocks ctx.sb = some blk) ∧ (∃ blk, mX.blocks ctx.iw.stBid = some blk) ∧
    Sem.readVal ctx.prog.tags mX ctx.sb (Int64.ofInt (ctx.soff.toInt + ((24 : Nat) : Int)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some ctx.nextOut0 ∧
    Sem.readVal ctx.prog.tags mX ctx.sb (Int64.ofInt (ctx.soff.toInt + ((32 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 ctx.availOut0)) ∧
    Sem.readVal ctx.prog.tags mX ctx.sb (Int64.ofInt (ctx.soff.toInt + ((0 : Nat) : Int)))
      (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some ctx.nextIn0 ∧
    Sem.readVal ctx.prog.tags mX ctx.sb (Int64.ofInt (ctx.soff.toInt + ((8 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 ctx.availIn0)) ∧
    Sem.readVal ctx.prog.tags mX ctx.iw.stBid (Int64.ofNat 96) (.int .u64) =
      some (.int .u64 (BitVec.ofNat 64 nho)) ∧
    Sem.readVal ctx.prog.tags mX ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ctx.bits0)) := by
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj
  have hsbE : mX.blocks ctx.sb = ctx.mIn.blocks ctx.sb := h.eq_of_mIn (by rw [hsb0]; rfl) ctx.sb_ne_st
  have hinv := h.inv
  obtain ⟨stblk, hstb, _⟩ := hinv.1
  obtain ⟨ho, bi, hho, hbi, hb39⟩ := ifh_hold_bits hinv
  have hbi0 : readNatField? ctx.prog.tags mX ctx.st "inflate_state" "bits" = some ctx.bits0 := by
    unfold readNatField?
    rw [h.st_rf (fld := "bits") (by zlib_schema_field_tac) (by decide)]
    exact ctx.hbits0
  rw [hbi0] at hbi; cases hbi
  have r1 := readField?_strm_eq (ctx := ctx) (m := mX) (fld := "next_out")
  have r2 := readField?_strm_eq (ctx := ctx) (m := mX) (fld := "avail_out")
  have r3 := readField?_strm_eq (ctx := ctx) (m := mX) (fld := "next_in")
  have r4 := readField?_strm_eq (ctx := ctx) (m := mX) (fld := "avail_in")
  have r5 := readField?_state_eq (ctx := ctx) (m := mX) (fld := "hold")
  have r6 := readField?_state_eq (ctx := ctx) (m := mX) (fld := "bits")
  have q1 : readField? ctx.prog.tags mX ctx.strm "z_stream_s" "next_out" = some ctx.nextOut0 :=
    (readField?_congr_block _ hsbE).trans ctx.hnout
  have q3 : readField? ctx.prog.tags mX ctx.strm "z_stream_s" "next_in" = some ctx.nextIn0 :=
    (readField?_congr_block _ hsbE).trans ctx.hnin
  have q2 : readNatField? ctx.prog.tags mX ctx.strm "z_stream_s" "avail_out" = some ctx.availOut0 :=
    (readNatField?_congr_block _ hsbE).trans ctx.haout
  have q4 : readNatField? ctx.prog.tags mX ctx.strm "z_stream_s" "avail_in" = some ctx.availIn0 :=
    (readNatField?_congr_block _ hsbE).trans ctx.hain
  refine ⟨ho, ifh_nat_lt (k := .u64) r5 rfl rfl hho, hb39, ⟨sblk0, hsbE.trans hsb0⟩, ⟨stblk, hstb⟩,
    r1.symm.trans q1, ifh_nat_rv (k := .u32) r2 rfl rfl q2, r3.symm.trans q3,
    ifh_nat_rv (k := .u32) r4 rfl rfl q4, ifh_nat_rv (k := .u64) r5 rfl rfl hho,
    ifh_nat_rv (k := .u32) r6 rfl rfl hbi0⟩

theorem IfEntryMemOK.modeFacts {ctx : IfCtx} {m : Mem}
    (hst : m.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid) :
    ctx.mode0 < 2 ^ 32 ∧
    readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some (.int .u32 (BitVec.ofNat 32 ctx.mode0)) := by
  have r := readField?_state_eq (ctx := ctx) (m := m) (fld := "mode")
  have hN : readNatField? ctx.prog.tags m ctx.st "inflate_state" "mode" = some ctx.mode0 :=
    (readNatField?_congr_block _ hst).trans ctx.hmode0
  exact ⟨ifh_nat_lt (k := .u32) r rfl rfl hN, r.trans (ifh_nat_rv (k := .u32) r rfl rfl hN)⟩

private theorem ifc_reg_lit0 {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {x : String}
    {old : Val} {k : IntKind}
    (hlu : regs.lookup x = some (old, .int k))
    (hk : kp.normal ⟨regs.set x (.int k (BitVec.ofInt k.bits 0)) (.int k), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var x) (CExpr.lit 0))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlu]
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro bv' hbv'
  subst hbv'
  exact hk

/-- Statements `[16..21]`. -/
theorem if_pro_chainW {ctx : IfCtx} {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {env : Env} {blks : List BlockId} {m1 m : Mem} {os : OSState}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer
      ⟨ifDeclRegs ++ ifEntryRegs ctx.strm ctx.flush, ctx.stkEnv, m, os⟩ env blks m1)
    (hmem : IfEntryMemOK ctx m) (hst : m.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid)
    (hrest : ∀ cur1 env1 blks1 m1' mH nho, IfEntryMemOK ctx mH → nho < 2 ^ 64 → ctx.bits0 ≤ 39 →
      Refines ctx.prog.tags ctx.baseEnv cur1 outer
        ⟨mkIfRegs ctx (ifRvE ctx nho ctx.bits0), ctx.stkEnv, mH, os⟩ env1 blks1 m1' →
      W Q (.running (.stmt .nop) env1 blks1 m1' os (.stmts (inflateFnStmts.drop 22) k))) :
    W Q (.running (.stmt .nop) env blks m1 os (.stmts (inflateFnStmts.drop 16) k)) := by
  obtain ⟨stblk0, hstb0, _⟩ := ctx.hinv0.1
  rcases ctx.htc0 with ⟨_, _, sblk0, hinj, hsb0, _⟩
  cases hinj
  have hsbE : m.blocks ctx.sb = ctx.mIn.blocks ctx.sb := hmem.eq_of_mIn (by rw [hsb0]; rfl) ctx.sb_ne_st
  have hstate : readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" "state" =
      some (.ptr ctx.iw.stBid 0) := hmem.inv.2.2.1
  rw [show inflateFnStmts.drop 16 = ifStAssignA.erase :: inflateFnStmts.drop 17 from rfl]
  refine Zlib.Proof.Infback.wpMode_cons_nogoto hm ctx.specs _ _
    (fun s => s = ⟨ifR16 ctx, ctx.stkEnv, m, os⟩) hk hr
    (vc_if_state_assign rfl rfl (zStreamLayoutOK_of_init ctx.h) hstate ⟨sblk0, hsbE.trans hsb0⟩ rfl) ?_
  intro cur1 s' env1 blks1 m1' hr1 hs'; subst hs'
  obtain ⟨hlt0, hmodeRF⟩ := IfEntryMemOK.modeFacts (ctx := ctx) hst
  rw [show inflateFnStmts.drop 17 = ifPro17Ann.erase :: inflateFnStmts.drop 18 from rfl]
  refine Zlib.Proof.Infback.wpMode_cons_nogoto hm ctx.specs _ _
    (fun s => s.regs = ifR16 ctx ∧ s.stack = ctx.stkEnv ∧ s.os = os ∧ IfEntryMemOK ctx s.mem) hk hr1
    (vc_if_typedo rfl rfl rfl rfl rfl (ifh_stMeta hmem.inv) hmodeRF (fun _ => ⟨rfl, rfl, rfl, hmem⟩)
      (fun hy m3 hmut hmd => ⟨rfl, rfl, rfl, hmem.typedo hst (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt0] at hy; exact hy) hmut hmd⟩)) ?_
  rintro cur2 ⟨R2, stk2, mX, os2⟩ env2 blks2 m2' hr2 ⟨hR2, hS2, hO2, hmX⟩
  dsimp only at hR2 hS2 hO2 hmX; subst hR2 hS2 hO2
  obtain ⟨sfx, lb, raw, hL⟩ := ifLoad_eq
  rw [show inflateFnStmts.drop 18 = inflateFnStmts[18]! :: inflateFnStmts.drop 19 from rfl, hL]
  obtain ⟨nho, hnho, hb39, hsb, hstb, hno, hao, hni, hai, hho, hbi⟩ := hmX.loadFacts
  refine Zlib.Proof.Infback.wpMode_cons_nogoto hm ctx.specs _ _
    (fun s => s = ⟨ifR18 ctx ctx.nextOut0 ctx.availOut0 ctx.nextIn0 ctx.availIn0 nho ctx.bits0,
      ctx.stkEnv, mX, os2⟩) hk hr2
    (vc_load_pro hsb hstb hno hao hni hai hho hbi (Or.inr ctx.hnout_shape) ctx.hnin_shape rfl) ?_
  intro cur3 s3 env3 blks3 m3' hr3 hs3; subst hs3
  rw [show inflateFnStmts.drop 19 =
    (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "in") (CExpr.var "have"))).erase ::
      inflateFnStmts.drop 20 from rfl]
  refine Zlib.Proof.Infback.wpMode_cons_nogoto hm ctx.specs _ _ (fun s => s = _) hk hr3
    (ifr_copy rfl rfl rfl) ?_
  intro cur4 s4 env4 blks4 m4' hr4 hs4; subst hs4
  rw [show inflateFnStmts.drop 20 =
    (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "out") (CExpr.var "left"))).erase ::
      inflateFnStmts.drop 21 from rfl]
  refine Zlib.Proof.Infback.wpMode_cons_nogoto hm ctx.specs _ _ (fun s => s = _) hk hr4
    (ifr_copy rfl rfl rfl) ?_
  intro cur5 s5 env5 blks5 m5' hr5 hs5; subst hs5
  rw [show inflateFnStmts.drop 21 =
    (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "ret") (CExpr.lit 0))).erase ::
      inflateFnStmts.drop 22 from rfl]
  refine Zlib.Proof.Infback.wpMode_cons_nogoto hm ctx.specs _ _ (fun s => s = _) hk hr5
    (ifc_reg_lit0 (k := .i32) rfl rfl) ?_
  intro cur6 s6 env6 blks6 m6' hr6 hs6; subst hs6
  exact hrest cur6 env6 blks6 m6' mX nho hmX hnho hb39 hr6

end Zlib.Proof.InflateMain
