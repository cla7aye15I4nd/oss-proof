import Zlib.Proof.Gzwrite.Comp.Reset

/-! # `gz_comp`, segment 5e: the pending-output loop rule
`while (strm->next_out > state->x.next) { ... }` with measure `next_out − x.next` (`Zlib.Proof.GzwriteCompPend`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_ptr_gt_same {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o1 o2 : Nat}
    {blk : Block} {el1 el2 : CTy} (hb : m.blocks b = some blk) (h1 : o1 ≤ blk.size) (h2 : o2 ≤ blk.size)
    {K : Val → CTy → Prop} (hk : K (.int .i32 (if o2 < o1 then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.ptr b (Int64.ofNat o1)) (.ptr el1) (.ptr b (Int64.ofNat o2)) (.ptr el2) K := by
  have hx1 := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt h1 (block_size_lt_2_63 blk))
  have hx2 := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt h2 (block_size_lt_2_63 blk))
  change match Option.map (·, CTy.int .i32) (Sem.evalPtrCmp m .gt (.ptr b (Int64.ofNat o1)) (.ptr b (Int64.ofNat o2))) with
    | some (rv, rt) => K rv rt | none => False
  have hg : (0 ≤ (o1 : Int) && (o1 : Int) ≤ (blk.size : Int) && 0 ≤ (o2 : Int) && (o2 : Int) ≤ (blk.size : Int)) = true := by
    simp; omega
  have hc : Sem.cmpOrd .gt (o1 : Int) (o2 : Int) = decide (o2 < o1) := by
    simp [Sem.cmpOrd]
  simp only [Sem.evalPtrCmp, beq_self_eq_true, guard, hb, hx1, hx2, hg, hc, ↓reduceIte, bind, Option.bind, pure,
    Pure.pure, Option.map]
  by_cases hle : o2 < o1 <;> simpa [hle] using hk

/-- Facts at the head of the pending-output loop: `next_out = ob + o1`, `x.next = ob + o2`, both in `ob`. -/
def GzPendPt (tags : TypeEnv) (m : Mem) (gz : BlockId) (o1 o2 : Nat) : Prop :=
  ∃ (vz vx : FieldVals) (ob : BlockId) (blk : Block),
    StructAt tags m gz 136 zStreamSchema true vz ∧ vz "next_out" = some (.ptr ob (Int64.ofNat o1)) ∧
    StructAt tags m gz 0 gzFileSchema true vx ∧ vx "next" = some (.ptr ob (Int64.ofNat o2)) ∧
    m.blocks ob = some blk ∧ o1 ≤ blk.size ∧ o2 ≤ blk.size

/-- The pending-output measure `next_out − x.next` (in bytes). -/
def gzPendMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "state" with
  | some (.ptr b _, _) =>
    match readField? tags s.mem (.ptr b 136) "z_stream_s" "next_out", readField? tags s.mem (.ptr b 0) "gzFile_s" "next" with
    | some (.ptr _ o1), some (.ptr _ o2) => o1.toInt.toNat - o2.toInt.toNat
    | _, _ => 0
  | _ => 0

theorem gzPendMeas_eq {tags : TypeEnv} {m : Mem} {gz : BlockId} {o1 o2 : Nat} {flush : BitVec 32}
    {put hv writ ret : Val} {os : OSState} (hp : GzPendPt tags m gz o1 o2) :
    gzPendMeas tags { regs := gzCompRegsV gz flush put hv writ ret, stack := [], mem := m, os := os } = o1 - o2 := by
  obtain ⟨vz, vx, ob, blk, hsz, hvz, hsx, hvx, hb, h1, h2⟩ := hp
  have r1 := structAt_readField?_eq_i hsz rfl (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _) hvz
  have r2 := structAt_readField?_eq_i hsx rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) hvx
  have hx1 := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt h1 (block_size_lt_2_63 blk))
  have hx2 := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt h2 (block_size_lt_2_63 blk))
  show (match readField? tags m (.ptr gz 136) "z_stream_s" "next_out", readField? tags m (.ptr gz 0) "gzFile_s" "next" with
    | some (.ptr _ o1), some (.ptr _ o2) => o1.toInt.toNat - o2.toInt.toNat
    | _, _ => 0) = o1 - o2
  rw [r1, r2]
  simp only [hx1, hx2, Int.toNat_natCast]

theorem gzCompRegsV_inj {gz gz' : BlockId} {f f' : BitVec 32} {p h w r p' h' w' r' : Val}
    (he : gzCompRegsV gz f p h w r = gzCompRegsV gz' f' p' h' w' r') :
    gz = gz' ∧ f = f' ∧ p = p' ∧ h = h' ∧ w = w' ∧ r = r' := by
  simp only [gzCompRegsV, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq] at he
  refine ⟨he.1.2.1.1, ?_, he.2.2.1.2.1, he.2.2.2.1.2.1, he.2.2.2.2.1.2.1, he.2.2.2.2.2.1.2.1⟩
  have h7 := he.2.2.2.2.2.2.1.2.1
  cases h7; rfl

def gzCompPendInv (LP : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) (tags : TypeEnv) :
    SymState → Nat → SymState → Prop := fun s0 n s =>
  ∀ gz flush p0 hv w0 r, s0.regs = gzCompRegsV gz flush p0 hv w0 r → n = gzPendMeas tags s ∧ s.stack = [] ∧
    ∃ put writ, s.regs = gzCompRegsV gz flush put hv writ r ∧ LP gz flush s0.mem s0.os s.mem s.os

def gzCompPendAnn (LP : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) (tags : TypeEnv) : LoopAnn :=
  ⟨gzCompPendInv LP tags, gzPendMeas tags⟩

/-- The pending-output loop body. -/
def gzCompPendBody (cfg : AnnConfig) : AnnStmt :=
  match gzCompFlushBlock cfg with
  | .block (AnnStmt.whileLoop _ b _ _ :: _) => b
  | _ => .nop

theorem gzComp_pendBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A)
    {LP : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    (hl2 : cfg.loops 2 = some (gzCompPendAnn LP prog.tags))
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush r : BitVec 32} {mm : Mem} {osm : OSState}
    {put0 hv writ0 : Val}
    (hrefl : LP gz flush mm osm mm osm)
    (HC : ∀ m os, LP gz flush mm osm m os → ∃ o1 o2, GzPendPt prog.tags m gz o1 o2)
    (HB : ∀ m os put writ o1 o2, LP gz flush mm osm m os → GzPendPt prog.tags m gz o1 o2 → o2 < o1 →
      ∀ kb : ContPost, kb.onReturn = K.onReturn →
      (∀ m' os' put' writ' o1' o2', LP gz flush mm osm m' os' → GzPendPt prog.tags m' gz o1' o2' →
        o1' - o2' < o1 - o2 →
        kb.normal { regs := (gzCompRegsV gz flush put' hv writ' (.int .i32 r)), stack := [], mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kb
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os } (gzCompPendBody cfg))
    (HX : ∀ m os put writ o1 o2, LP gz flush mm osm m os → GzPendPt prog.tags m gz o1 o2 → o1 ≤ o2 →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk K 8)
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os } (gzCompResetStmt cfg)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := (gzCompRegsV gz flush put0 hv writ0 (.int .i32 r)), stack := [], mem := mm, os := osm }
      (gzCompFlushBlock cfg) := by
  unfold gzCompPendBody at HB
  unfold gzCompResetStmt at HX
  unfold gzCompFlushBlock gzCompFlushStmt gzCompIterList gzCompIterBody gzCompBodyList at HB HX ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HB HX ⊢
  simp only [List.drop, hjoins, hgl, hl1, hl2] at HB HX ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_whileLoop_mk]
  simp only [gzCompPendAnn, ↓reduceIte]
  refine ⟨fun gz' flush' p0 hv' w0 r' he => ⟨rfl, rfl, ?_⟩, ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gzCompRegsV_inj he
    exact ⟨_, _, rfl, hrefl⟩
  intro n s1 hinv
  obtain ⟨r1, st1, m1, os1⟩ := s1
  obtain ⟨hn, hst, put, writ, hr, hli⟩ := hinv gz flush put0 hv writ0 (.int .i32 r) rfl
  dsimp only at hn hst hr hli
  subst hst hr
  obtain ⟨o1, o2, hp⟩ := HC m1 os1 hli
  have hn' : n = o1 - o2 := by rw [hn]; exact gzPendMeas_eq hp
  have hp0 := hp
  obtain ⟨vz, vx, ob, blk, hsz, hvz, hsx, hvx, hb, h1, h2⟩ := hp
  rw [vcExprR_binary_mk]
  refine sh_vcExprR_arrow hsz rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) hvz ?_
  refine vcExprR_member_arrow_gzFile h rfl List.not_mem_nil hsx (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (by decide) (fun _ hp => by cases hp) hvx ?_
  refine vcBinary_ptr_gt_same hb h1 h2 ?_
  by_cases hlt : o2 < o1
  · simp only [hlt, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    refine HB m1 os1 put writ o1 o2 hli hp0 hlt _ rfl (fun m' os' put' writ' o1' o2' hli' hp' hdec => ?_)
    refine ⟨by rw [gzPendMeas_eq hp', hn']; exact hdec, fun gz' flush' p0 hv' w0 r' he => ?_⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gzCompRegsV_inj he
    exact ⟨rfl, rfl, _, _, rfl, hli'⟩
  · simp only [hlt, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtListGen_singleton_mk]
    exact HX m1 os1 put writ o1 o2 hli hp0 (Nat.le_of_not_lt hlt)

end Zlib.Proof
