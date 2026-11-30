import Zlib.Proof.Gzwrite.Comp.VC3
import Zlib.Proof.Gzwrite.Comp.Loop

/-! # `gz_comp`, segment 3b: the direct-mode `while (strm->avail_in) {...} return 0;` (`Zlib.Proof.GzwriteCompDir`)

The loop rule with measure `strm->avail_in` (audit item 19): proved for an abstract invariant `LD`; the loop body
is a continuation hypothesis that must strictly decrease `avail_in`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The direct-loop measure: `strm->avail_in` of the state's `strm` register. -/
def gzCompDirMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "strm" with
  | some (.ptr b o, _) => (readNatField? tags s.mem (.ptr b o) "z_stream_s" "avail_in").getD 0
  | _ => 0

def gzCompDirInv (LD : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) (tags : TypeEnv) :
    SymState → Nat → SymState → Prop := fun s0 n s =>
  ∀ gz flush, s0.regs = gzCompRegs gz flush → n = gzCompDirMeas tags s ∧ s.stack = [] ∧
    ∃ put writ, s.regs = gzCompRegsV gz flush put .undef writ .undef ∧ LD gz flush s0.mem s0.os s.mem s.os

def gzCompDirAnn (LD : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) (tags : TypeEnv) : LoopAnn :=
  ⟨gzCompDirInv LD tags, gzCompDirMeas tags⟩

theorem gzCompRegs_eqV (gz : BlockId) (flush : BitVec 32) :
    gzCompRegs gz flush = gzCompRegsV gz flush .undef .undef .undef .undef := rfl

theorem gzCompRegs_inj {gz gz' : BlockId} {flush flush' : BitVec 32}
    (he : gzCompRegs gz flush = gzCompRegs gz' flush') : gz = gz' ∧ flush = flush' := by
  simp only [gzCompRegs, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq] at he
  refine ⟨he.1.2.1.1, ?_⟩
  have h7 := he.2.2.2.2.2.2.1.2.1
  cases h7; rfl

/-- The direct-loop body. -/
def gzCompDirBody (cfg : AnnConfig) : AnnStmt :=
  match gzCompDirBlock cfg with
  | .block (AnnStmt.whileLoop _ b _ _ :: _) => b
  | _ => .nop

theorem gzComp_dirBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    {LD : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    (hl0 : cfg.loops 0 = some (gzCompDirAnn LD prog.tags))
    {contracts : ContractEnv} {kk : ContPost} {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    (hrefl : LD gz flush mm osm mm osm)
    (HC : ∀ m os, LD gz flush mm osm m os →
      StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty ∧
      ∃ a, readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (HB : ∀ m os put writ a, LD gz flush mm osm m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      ∀ kb : ContPost, kb.onReturn = kk.onReturn →
      (∀ m' os' put' writ' a', LD gz flush mm osm m' os' →
        readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' < a →
        kb.normal { regs := gzCompRegsV gz flush put' .undef writ' .undef, stack := [], mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kb
        { regs := gzCompRegsV gz flush put .undef writ .undef, stack := [], mem := m, os := os } (gzCompDirBody cfg))
    (HX : ∀ m os, LD gz flush mm osm m os →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0 → kk.onReturn (.int .i32 0) m os) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
      { regs := gzCompRegs gz flush, stack := [], mem := mm, os := osm } (gzCompDirBlock cfg) := by
  have hok_z := zStreamLayoutOK_of_init h
  unfold gzCompDirBody at HB
  unfold gzCompDirBlock gzCompBodyList at HB ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HB ⊢
  simp only [List.drop, hjoins, hl0] at HB ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_whileLoop_mk]
  simp only [gzCompDirAnn, ↓reduceIte]
  refine ⟨fun gz' flush' he => ⟨rfl, rfl, ?_⟩, ?_⟩
  · obtain ⟨rfl, rfl⟩ := gzCompRegs_inj he
    exact ⟨_, _, gzCompRegs_eqV gz flush, hrefl⟩
  intro n s1 hinv
  obtain ⟨r1, st1, m1, os1⟩ := s1
  obtain ⟨hn, hst, put, writ, hr, hli⟩ := hinv gz flush rfl
  dsimp only at hn hst hr hli
  subst hst hr
  obtain ⟨hsz, a, hav⟩ := HC m1 os1 hli
  have hav_lt := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl hav
  have hsz1 := hsz.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hav).2
  have hmeas : ∀ m' put' writ', gzCompDirMeas prog.tags
      { regs := gzCompRegsV gz flush put' .undef writ' .undef, stack := [], mem := m', os := os1 } =
      (readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in").getD 0 := fun _ _ _ => rfl
  have hn' : n = a := by rw [hn, hmeas, hav]; rfl
  refine sh_vcExprR_arrow hsz1 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases ha : a = 0
  · subst ha
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int rfl ?_
    dsimp only [SymState.exitFn, freeStack_nil]
    exact HX m1 os1 hli hav
  · have hne : (BitVec.ofNat IntKind.u32.bits a) ≠ 0 := by
      intro he
      have h1 := congrArg BitVec.toNat he
      have h2 : a % 2 ^ IntKind.u32.bits = a := Nat.mod_eq_of_lt hav_lt
      simp only [BitVec.toNat_ofNat] at h1
      rw [h2] at h1; exact ha (h1.trans rfl)
    refine vcBranch_int_ne_zero hne ?_
    refine HB m1 os1 put writ a hli hav ha _ rfl (fun m' os' put' writ' a' hli' hav' hlt => ?_)
    dsimp only
    have hm : gzCompDirMeas prog.tags
        { regs := gzCompRegsV gz flush put' .undef writ' .undef, stack := [], mem := m', os := os' } = a' := by
      show (readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in").getD 0 = a'
      rw [hav']; rfl
    refine ⟨by rw [hm, hn']; exact hlt, fun gz' flush' he => ?_⟩
    obtain ⟨rfl, rfl⟩ := gzCompRegs_inj he
    exact ⟨rfl, rfl, _, _, rfl, hli'⟩

end Zlib.Proof
