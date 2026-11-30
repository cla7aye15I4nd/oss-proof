import Zlib.Proof.Infback.Main.Main9

/-!
# `Zlib.Proof.InfbackMain10` — block entry and the 13 local declarations of `inflateBack`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Registers introduced by the declarations (all `.undef`), innermost first. -/
def ibDeclRegs : RegEnv :=
  [ ("ret", .undef, .int .i32), ("len", .undef, .int .u32), ("from", .undef, .ptr (.int .u8)),
    ("copy", .undef, .int .u32), ("bits", .undef, .int .u32), ("hold", .undef, .int .u64),
    ("left", .undef, .int .u32), ("have", .undef, .int .u32), ("put", .undef, .ptr (.int .u8)),
    ("state", .undef, .ptr (.structTy "inflate_state")) ]

def IbStkBlk (tags : TypeEnv) (m : Mem) (b : BlockId) (ty : CTy) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧ blk.size = max 1 (sizeofTy tags ty) ∧
    blk.align = max 1 (alignofTy tags ty)

/-- State after statements 0..12, relative to the entry registers `R` and memory `mm`. -/
def IbDeclPost (tags : TypeEnv) (R : RegEnv) (mm : Mem) (os : OSState) (s : SymState)
    (nb hb lb : BlockId) : Prop :=
  s.regs = ibDeclRegs ++ R ∧
  s.stack = [("last", lb, codeCTy), ("here", hb, codeCTy), ("next", nb, u8ConstPtrTy)] ∧
  s.os = os ∧ mm.nextBlock ≤ nb ∧ nb < hb ∧ hb < lb ∧ s.mem.nextBlock = lb + 1 ∧
  (∀ b, b ≠ nb → b ≠ hb → b ≠ lb → s.mem.blocks b = mm.blocks b) ∧
  IbStkBlk tags s.mem nb u8ConstPtrTy ∧ IbStkBlk tags s.mem hb codeCTy ∧ IbStkBlk tags s.mem lb codeCTy

theorem ib_stkBlk_alloc {tags : TypeEnv} {m : Mem} {bid : BlockId} {hle : m.nextBlock ≤ bid}
    {ty : CTy} {base : UInt64} {hsz} {hal} {hba} :
    IbStkBlk tags (allocAt m bid hle (max 1 (sizeofTy tags ty)) (max 1 (alignofTy tags ty)) .rw .stack
      base (fun _ => .undef) hsz hal hba) bid ty :=
  ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl⟩

theorem ib_stkBlk_alloc_ne {tags : TypeEnv} {m : Mem} {bid b : BlockId} {hle : m.nextBlock ≤ bid}
    {sz al : Nat} {base : UInt64} {hsz} {hal} {hba} {ty : CTy} (hne : b ≠ bid)
    (h : IbStkBlk tags m b ty) :
    IbStkBlk tags (allocAt m bid hle sz al .rw .stack base (fun _ => .undef) hsz hal hba) b ty := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h
  exact ⟨blk, (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne).trans hb, h1, h2, h3, h4⟩

theorem ib_align_code (tags : TypeEnv) :
    max 1 (alignofTy tags
      (CTy.anonStruct [("op", CTy.int IntKind.u8), ("bits", CTy.int IntKind.u8), ("val", CTy.int IntKind.u16)])) =
      2 := by
  have h : alignofTy tags
      (CTy.anonStruct [("op", CTy.int IntKind.u8), ("bits", CTy.int IntKind.u8), ("val", CTy.int IntKind.u16)]) =
      2 := by
    have h0 := alignofTy_codeCTy tags
    simpa [codeCTy, codeFields] using h0
  rw [h]; rfl

theorem ib_size_code (tags : TypeEnv) :
    max 1 (sizeofTy tags
      (CTy.anonStruct [("op", CTy.int IntKind.u8), ("bits", CTy.int IntKind.u8), ("val", CTy.int IntKind.u16)])) =
      4 := by
  have h : sizeofTy tags
      (CTy.anonStruct [("op", CTy.int IntKind.u8), ("bits", CTy.int IntKind.u8), ("val", CTy.int IntKind.u16)]) =
      4 := by
    have h0 := sizeofTy_codeCTy tags
    simpa [codeCTy, codeFields] using h0
  rw [h]; rfl

set_option maxHeartbeats 1000000 in
/-- Block entry plus statements 0..12 (`state`, `next`, `put`, `have, left`, `hold`, `bits`, `copy`,
`from`, `here`, `last`, `len`, `ret`, `static order[19]`). -/
theorem vc_prologue_decls {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {R : RegEnv} {mm : Mem} {os : OSState} {env : Env} {blks : List BlockId}
    {m1 : Mem}
    (hRn : R.lookup "next" = none) (hRh : R.lookup "here" = none) (hRl : R.lookup "last" = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy [] kp k)
    (hr : Refines prog.tags baseEnv cur [] ⟨R, [], mm, os⟩ env blks m1)
    (hnext : ∀ (s' : SymState) nb hb lb cur1 env1 blks1 m1',
      ContOKGen prog cfg W baseEnv Q retTy [cur]
        { normal := fun s' => kp.normal (s'.exitBlock R.length 0)
          onBreak := fun s' => kp.onBreak (s'.exitBlock R.length 0)
          onContinue := fun s' => kp.onContinue (s'.exitBlock R.length 0)
          onReturn := kp.onReturn
          onGoto := fun lbl s' => kp.onGoto lbl (s'.exitBlock R.length 0) }
        (.blockEnd env blks k) →
      IbDeclPost prog.tags R mm os s' nb hb lb →
      Refines prog.tags baseEnv cur1 [cur] s' env1 blks1 m1' →
      W Q (.running (.stmt .nop) env1 blks1 m1' s'.os
        (.stmts (infbackFnStmts.drop 13) (.blockEnd env blks k)))) :
    W Q (.running (.stmt infbackTU_fn_inflateBack.body) env blks m1 os k) := by
  rw [infbackBody_eq,
    show infbackFnStmts = infbackFnStmts[0]! :: infbackFnStmts[1]! :: infbackFnStmts.drop 2 from rfl]
  refine wpMode_block_cons hm _ _ _ hk hr (fun hk' hr' => ?_)
  -- 0: `struct inflate_state *state;`
  have hkR := hk'.stmts_prepend (infbackFnStmts[1]! :: infbackFnStmts.drop 2)
    (fun s' => s' = ⟨("state", .undef, .ptr (.structTy "inflate_state")) :: R, [], mm, os⟩)
    (fun _ _ => False) (fun cur1 s1 env1 blks1 m1 hr1 hs1 => ?_) (fun _ _ _ _ _ _ _ h => h.elim)
  · refine vcStmtGen_mode_sound (stmt := .decl { name := "state", ty := .ptr (.structTy "inflate_state") })
      hm specs hkR hr' ?_
    rw [vcStmtGen_decl_mk]
    unfold vcDeclList
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨ib_hsz (by simp), ib_hal, rfl, ?_⟩
    unfold vcDeclList
    rfl
  subst hs1
  -- 1: `const unsigned char *next;` (stack)
  refine wpMode_stk_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp)) ib_hal
    (by simpa [List.lookup] using hRn) hk' hr1 (fun nb hnb bnb hbnb cur2 env2 blks2 m2 hr2 => ?_)
  rw [show infbackFnStmts.drop 2 = infbackFnStmts[2]! :: infbackFnStmts.drop 3 from rfl]
  -- 2: `unsigned char *put;`
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp)) ib_hal (by rfl) hk' hr2
    (fun cur3 env3 blks3 m3 hr3 => ?_)
  rw [show infbackFnStmts.drop 3 = infbackFnStmts[3]! :: infbackFnStmts.drop 4 from rfl]
  -- 3: `unsigned have, left;`
  refine wpMode_reg_decls2 hm specs (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits]))
    (ib_hsz (by simp [IntKind.bytes, IntKind.bits])) (by rfl) (by rfl) hk' hr3 (fun _ _ _ _ hr4 => ?_)
  rw [show infbackFnStmts.drop 4 = infbackFnStmts[4]! :: infbackFnStmts.drop 5 from rfl]
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits])) ib_hal (by rfl) hk' hr4
    (fun _ _ _ _ hr5 => ?_)
  rw [show infbackFnStmts.drop 5 = infbackFnStmts[5]! :: infbackFnStmts.drop 6 from rfl]
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits])) ib_hal (by rfl) hk' hr5
    (fun _ _ _ _ hr6 => ?_)
  rw [show infbackFnStmts.drop 6 = infbackFnStmts[6]! :: infbackFnStmts.drop 7 from rfl]
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits])) ib_hal (by rfl) hk' hr6
    (fun _ _ _ _ hr7 => ?_)
  rw [show infbackFnStmts.drop 7 = infbackFnStmts[7]! :: infbackFnStmts.drop 8 from rfl]
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp)) ib_hal (by rfl) hk' hr7
    (fun _ _ _ _ hr8 => ?_)
  rw [show infbackFnStmts.drop 8 = infbackFnStmts[8]! :: infbackFnStmts.drop 9 from rfl]
  refine wpMode_stk_decl hm specs (by rfl) (by rfl) (by rfl)
    (ib_hsz (by show sizeofTy prog.tags codeCTy ≤ 8; rw [sizeofTy_codeCTy]; decide)) ib_hal
    (by simpa [List.lookup] using hRh) hk' hr8 (fun hb hhb bhb hbhb _ _ _ _ hr9 => ?_)
  rw [show infbackFnStmts.drop 9 = infbackFnStmts[9]! :: infbackFnStmts.drop 10 from rfl]
  refine wpMode_stk_decl hm specs (by rfl) (by rfl) (by rfl)
    (ib_hsz (by show sizeofTy prog.tags codeCTy ≤ 8; rw [sizeofTy_codeCTy]; decide)) ib_hal
    (by simpa [List.lookup] using hRl) hk' hr9 (fun lb hlb blb hblb _ _ _ _ hr10 => ?_)
  rw [show infbackFnStmts.drop 10 = infbackFnStmts[10]! :: infbackFnStmts.drop 11 from rfl]
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits])) ib_hal (by rfl) hk' hr10
    (fun _ _ _ _ hr11 => ?_)
  rw [show infbackFnStmts.drop 11 = infbackFnStmts[11]! :: infbackFnStmts.drop 12 from rfl]
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits])) ib_hal (by rfl) hk' hr11
    (fun _ _ _ _ hr12 => ?_)
  rw [show infbackFnStmts.drop 12 = infbackFnStmts[12]! :: infbackFnStmts.drop 13 from rfl]
  refine wpMode_static_decl hm specs (by rfl) (by rfl) hk' hr12 (fun _ _ _ _ hr13 => ?_)
  refine hnext _ nb hb lb _ _ _ _ hk' ?_ hr13
  have e1 : nb ≠ hb := Nat.ne_of_lt hhb
  have e2 : nb ≠ lb := Nat.ne_of_lt (Nat.lt_trans hhb hlb)
  have e3 : hb ≠ lb := Nat.ne_of_lt hlb
  refine ⟨rfl, rfl, rfl, hnb, hhb, hlb, rfl, fun b h1 h2 h3 => ?_, ?_, ?_, ?_⟩
  · simp [allocAt, h1, h2, h3]
  · unfold IbStkBlk; simp [allocAt, e1, e2] <;> rfl
  · unfold IbStkBlk; simp [allocAt, e3, ib_size_code, ib_align_code]
  · unfold IbStkBlk; simp [allocAt, ib_size_code, ib_align_code]

end Zlib.Proof.Infback
