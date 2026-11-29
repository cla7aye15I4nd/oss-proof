import Zlib.Proof.DeflateBlocksFieldCompound
import Zlib.Proof.DeflateBlocksRleRunPost

/-!
# `deflate_rle` match arm: `lookahead -= match_length; strstart += match_length; match_length = 0`
(`Zlib.Proof.DeflateBlocksRleMatchTail`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def rleTallyDistBlkS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match rleMatchArmS prog gEnv m0 os0 rleScanInv rleScanMeas with
  | .block [_, t, _, _, _] => t
  | _ => .nop

theorem rleMatchArm_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    rleMatchArmS prog gEnv m0 os0 rleScanInv rleScanMeas =
      .block [.nop, rleTallyDistBlkS prog gEnv m0 os0,
        .expr (.assign .subEq ((CExpr.var "s").arrow "lookahead") ((CExpr.var "s").arrow "match_length")),
        .expr (.assign .addEq ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "match_length")),
        .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.lit 0))] := rfl

theorem fields_untouched_ls_rl :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "lookahead") || decide (f.name = "strstart") || decide (f.off + f.sz ≤ 172) ||
      (decide (176 ≤ f.off) && decide (f.off + f.sz ≤ 180)) || decide (184 ≤ f.off)) = true := by
  decide

/-- State after the inline `_tr_tally_dist(s, 1, match_length - MIN_MATCH, bflush)` block: the three
fields the tail touches are as before, and the emitted state follows once they are updated. -/
def RleDistTallied (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (stBid : BlockId) (r : RegEnv) (sT : SymState) : Prop :=
  sT.stack = [] ∧ sT.regs.length = r.length ∧
  sT.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
  ∃ look ss ml sblk,
    Sem.readVal prog.tags sT.mem stBid (Int64.ofNat 180) (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 look)) ∧
    Sem.readVal prog.tags sT.mem stBid (Int64.ofNat 172) (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 ss)) ∧
    Sem.readVal prog.tags sT.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) ∧
    ml ≤ look ∧ look < 2 ^ 32 ∧ ml < 2 ^ 32 ∧ ss + ml < 2 ^ 32 ∧
    sT.mem.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    ∀ m3, BlkMut sT.mem m3 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - ml))) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + ml))) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 0) →
      HuffEmittedS rleScratch prog gEnv m0 os0 s0 n { regs := sT.regs, stack := [], mem := m3, os := sT.os }

/-- Narrowed: the inline `_tr_tally_dist` block (sym bytes, `_length_code` / `d_code` frequency bumps,
`bflush`), including the emission semantics (`RleDistTallied`). -/
def RleDistTallyVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m ma : Mem) (os : OSState) (n ml : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    BlkMut m ma stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags ma stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) →
    3 ≤ ml → ml ≤ 258 → RleRun prog.tags m stBid ml →
    (∀ sT, RleDistTallied prog gEnv m0 os0 s0 n stBid r sT → K.normal sT) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r, stack := [], mem := ma, os := os } (rleTallyDistBlkS prog gEnv m0 os0)

theorem rleMatchArmVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hT : RleDistTallyVC prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    RleMatchArmVC prog gEnv m0 os0 userExt ffw ftfb ffp flm rleScanInv rleScanMeas := by
  intro K s0 r m ma os n ml stBid flush hl1 hl2 hr0 hs0 hmid hbm hrd h3 h258 hrun hN
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rw [rleMatchArm_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine hT _ s0 r m ma os n ml stBid flush hl1 hl2 hr0 hs0 hmid hbm hrd h3 h258 hrun (fun sT hTd => ?_)
  obtain ⟨rT, stkT, mT, osT⟩ := sT
  obtain ⟨hstkT, hlenT, hsT, look, ss, ml', sblk, rlk, rss, rml, hle, hlk32, hml32, hss32, hsb, hrw, hsz, hba,
    horacle⟩ := hTd
  dsimp only at hstkT hlenT hsT rlk rss rml hsb horacle
  subst hstkT
  try dsimp only
  have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl rml hml32
  obtain ⟨_, hml_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
  -- `lookahead -= match_length`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_subEq_u32 (fld := "lookahead") (off := 180) (w := BitVec.ofNat 32 ml') (old := BitVec.ofNat 32 look)
    hsT (fl_state_bl h (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb hrw hsz hba rlk
    (fun Kr hKr => vcExprR_arrow_readField?_schema (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      hok hsT (by decide) (by decide) rfl rfl rfl rfl (by decide) hml_rf hKr) (fun m1 hbm1 hrd1 => ?_)
  try dsimp only
  obtain ⟨s1, hs1, hm1, _⟩ := hbm1.blkRel sblk hsb
  have hml1 : Sem.readVal prog.tags m1 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml')) := by
    rw [hbm1.readVal_nat_unchanged hsb (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]; exact rml
  have hss1 : Sem.readVal prog.tags m1 stBid (Int64.ofNat 172) (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 ss)) := by
    rw [hbm1.readVal_nat_unchanged hsb (by decide) (fun j hj hP => by
      rw [← sizeofTy_unqual] at hj; dsimp only [CTy.unqual] at hj; rw [sizeofTy_int] at hj
      dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]; exact rss
  have hmlN1 := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hml1 hml32
  obtain ⟨_, hml_rf1⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN1
  -- `strstart += match_length`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_addEq_u32 (fld := "strstart") (off := 172) (w := BitVec.ofNat 32 ml') (old := BitVec.ofNat 32 ss)
    hsT (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs1 (hm1.2.2.1.trans hrw) (by rw [hm1.1]; exact hsz) (by rw [hm1.2.2.2.2]; exact hba) hss1
    (fun Kr hKr => vcExprR_arrow_readField?_schema (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      hok hsT (by decide) (by decide) rfl rfl rfl rfl (by decide) hml_rf1 hKr) (fun m2 hbm2 hrd2 => ?_)
  try dsimp only
  obtain ⟨s2, hs2, hm2, _⟩ := hbm2.blkRel s1 hs1
  -- `match_length = 0`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_stField_assign0_u32 (fld := "match_length") (off := 160) hsT
    (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs2 ((hm2.2.2.1.trans hm1.2.2.1).trans hrw) (by rw [hm2.1, hm1.1]; exact hsz)
    (by rw [hm2.2.2.2.2, hm1.2.2.2.2]; exact hba) (fun m3 hbm3 hrd3 => ?_)
  try dsimp only
  have hlk3 : Sem.readVal prog.tags m3 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (look - ml'))) := by
    rw [hbm3.readVal_nat_unchanged hs2 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm2.readVal_nat_unchanged hs1 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), hrd1]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hss3 : Sem.readVal prog.tags m3 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (ss + ml'))) := by
    rw [hbm3.readVal_nat_unchanged hs2 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), hrd2,
      BitVec.ofNat_add_ofNat]
  have hbmAll : BlkMut mT m3 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) :=
    ((hbm1.trans hbm2).trans hbm3).mono (fun j hj => by
      rcases hj with (h1 | h1) | h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h1)
  have he := horacle m3 hbmAll hlk3 hss3 hrd3
  show K.normal (SymState.exitBlock _ r.length 0)
  rw [SymState.exitBlock_self_bl _ hlenT (show List.length ([] : Env) = 0 from rfl)]
  exact hN _ hlenT rfl he

/-- `deflate_rle` with the finished callees; remaining: the inline `_tr_tally_dist` block with its
emission semantics (`RleDistTallyVC`). -/
noncomputable def deflateRleSpec_closedAll8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hT : RleDistTallyVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateRleSpec_closedAll7 h userExt hHdrSmall (rleMatchArmVC_of h userExt _ _ _ _ hT)

end Zlib.Proof
