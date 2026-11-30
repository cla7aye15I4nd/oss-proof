import Zlib.Proof.Inflate.Main.Spine
import Zlib.Proof.Infback.Main.Main10

/-!
# `Zlib.Proof.InflateMainPro1` — block entry and the 15 local declarations of `inflate()`
(statements 0..14: `state`, `next`, `put`, `have, left`, `hold`, `bits`, `in, out`, `copy`,
`from`, `here`, `last`, `len`, `ret`, `hbuf[4]`, `static order[19]`)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (ModeW wpMode_block_cons wpMode_reg_decl wpMode_reg_decls2 wpMode_stk_decl
  wpMode_static_decl ib_hsz ib_hal IbStkBlk ib_size_code ib_align_code vcStmtGen_mode_sound)

set_option maxRecDepth 200000

/-- Registers introduced by the declarations (all `.undef`), innermost first. -/
def ifDeclRegs : RegEnv :=
  [ ("ret", .undef, .int .i32), ("len", .undef, .int .u32), ("from", .undef, .ptr (.int .u8)),
    ("copy", .undef, .int .u32), ("out", .undef, .int .u32), ("in", .undef, .int .u32),
    ("bits", .undef, .int .u32), ("hold", .undef, .int .u64), ("left", .undef, .int .u32),
    ("have", .undef, .int .u32), ("put", .undef, .ptr (.int .u8)), ("next", .undef, u8ConstPtrTy),
    ("state", .undef, .ptr (.structTy "inflate_state")) ]

/-- State after statements 0..14 relative to the entry registers `R` and memory `mm`. -/
def IfDeclPost (tags : TypeEnv) (R : RegEnv) (mm : Mem) (os : OSState) (s : SymState)
    (hb lb bb : BlockId) : Prop :=
  s.regs = ifDeclRegs ++ R ∧
  s.stack = [("hbuf", bb, .array (.int .u8) (some 4)), ("last", lb, codeCTy), ("here", hb, codeCTy)] ∧
  s.os = os ∧ mm.nextBlock ≤ hb ∧ hb < lb ∧ lb < bb ∧ s.mem.nextBlock = bb + 1 ∧
  (∀ b, b ≠ hb → b ≠ lb → b ≠ bb → s.mem.blocks b = mm.blocks b) ∧
  IbStkBlk tags s.mem hb codeCTy ∧ IbStkBlk tags s.mem lb codeCTy ∧
  IbStkBlk tags s.mem bb (.array (.int .u8) (some 4))

set_option maxHeartbeats 8000000 in
theorem vc_if_decls {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {R : RegEnv} {mm : Mem} {os : OSState} {env : Env} {blks : List BlockId}
    {m1 : Mem}
    (hRh : R.lookup "here" = none) (hRl : R.lookup "last" = none) (hRb : R.lookup "hbuf" = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy [] kp k)
    (hr : Refines prog.tags baseEnv cur [] ⟨R, [], mm, os⟩ env blks m1)
    (hnext : ∀ (s' : SymState) hb lb bb cur1 env1 blks1 m1',
      ContOKGen prog cfg W baseEnv Q retTy [cur]
        { normal := fun s' => kp.normal (s'.exitBlock R.length 0)
          onBreak := fun s' => kp.onBreak (s'.exitBlock R.length 0)
          onContinue := fun s' => kp.onContinue (s'.exitBlock R.length 0)
          onReturn := kp.onReturn
          onGoto := fun lbl s' => kp.onGoto lbl (s'.exitBlock R.length 0) }
        (.blockEnd env blks k) →
      IfDeclPost prog.tags R mm os s' hb lb bb →
      Refines prog.tags baseEnv cur1 [cur] s' env1 blks1 m1' →
      W Q (.running (.stmt .nop) env1 blks1 m1' s'.os
        (.stmts (inflateFnStmts.drop 15) (.blockEnd env blks k)))) :
    W Q (.running (.stmt inflateTU_fn_inflate.body) env blks m1 os k) := by
  rw [inflateBody_eq,
    show inflateFnStmts = inflateFnStmts[0]! :: inflateFnStmts[1]! :: inflateFnStmts.drop 2 from rfl]
  refine wpMode_block_cons hm _ _ _ hk hr (fun hk' hr' => ?_)
  -- 0: `struct inflate_state *state;`
  have hkR := hk'.stmts_prepend (inflateFnStmts[1]! :: inflateFnStmts.drop 2)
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
  rw [show inflateFnStmts.drop 2 = inflateFnStmts[2]! :: inflateFnStmts.drop 3 from rfl]
  -- 1: `const unsigned char *next;`  (statement index shifts: the list head is statement 1)
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp)) ib_hal (by rfl) hk' hr1
    (fun _ _ _ _ hr2 => ?_)
  rw [show inflateFnStmts.drop 3 = inflateFnStmts[3]! :: inflateFnStmts.drop 4 from rfl]
  -- 2: `unsigned char *put;`
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp)) ib_hal (by rfl) hk' hr2
    (fun _ _ _ _ hr3 => ?_)
  rw [show inflateFnStmts.drop 4 = inflateFnStmts[4]! :: inflateFnStmts.drop 5 from rfl]
  -- 3: `unsigned have, left;`
  refine wpMode_reg_decls2 hm specs (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (ib_hsz (by simp [IntKind.bytes, IntKind.bits])) (ib_hsz (by simp [IntKind.bytes, IntKind.bits]))
    (by rfl) (by rfl) hk' hr3 (fun _ _ _ _ hr4 => ?_)
  rw [show inflateFnStmts.drop 5 = inflateFnStmts[5]! :: inflateFnStmts.drop 6 from rfl]
  -- 4: `unsigned long hold;`
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits]))
    ib_hal (by rfl) hk' hr4 (fun _ _ _ _ hr5 => ?_)
  rw [show inflateFnStmts.drop 6 = inflateFnStmts[6]! :: inflateFnStmts.drop 7 from rfl]
  -- 5: `unsigned bits;`
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits]))
    ib_hal (by rfl) hk' hr5 (fun _ _ _ _ hr6 => ?_)
  rw [show inflateFnStmts.drop 7 = inflateFnStmts[7]! :: inflateFnStmts.drop 8 from rfl]
  -- 6: `unsigned in, out;`
  refine wpMode_reg_decls2 hm specs (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (ib_hsz (by simp [IntKind.bytes, IntKind.bits])) (ib_hsz (by simp [IntKind.bytes, IntKind.bits]))
    (by rfl) (by rfl) hk' hr6 (fun _ _ _ _ hr7 => ?_)
  rw [show inflateFnStmts.drop 8 = inflateFnStmts[8]! :: inflateFnStmts.drop 9 from rfl]
  -- 7: `unsigned copy;`
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits]))
    ib_hal (by rfl) hk' hr7 (fun _ _ _ _ hr8 => ?_)
  rw [show inflateFnStmts.drop 9 = inflateFnStmts[9]! :: inflateFnStmts.drop 10 from rfl]
  -- 8: `unsigned char *from;`
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp)) ib_hal (by rfl) hk' hr8
    (fun _ _ _ _ hr9 => ?_)
  rw [show inflateFnStmts.drop 10 = inflateFnStmts[10]! :: inflateFnStmts.drop 11 from rfl]
  -- 9: `code here;` (stack)
  refine wpMode_stk_decl hm specs (by rfl) (by rfl) (by rfl)
    (ib_hsz (by show sizeofTy prog.tags codeCTy ≤ 8; rw [sizeofTy_codeCTy]; decide)) ib_hal
    (by simpa [List.lookup] using hRh) hk' hr9 (fun hb hhb bhb hbhb _ _ _ _ hr10 => ?_)
  rw [show inflateFnStmts.drop 11 = inflateFnStmts[11]! :: inflateFnStmts.drop 12 from rfl]
  -- 10: `code last;` (stack)
  refine wpMode_stk_decl hm specs (by rfl) (by rfl) (by rfl)
    (ib_hsz (by show sizeofTy prog.tags codeCTy ≤ 8; rw [sizeofTy_codeCTy]; decide)) ib_hal
    (by simpa [List.lookup] using hRl) hk' hr10 (fun lb hlb blb hblb _ _ _ _ hr11 => ?_)
  rw [show inflateFnStmts.drop 12 = inflateFnStmts[12]! :: inflateFnStmts.drop 13 from rfl]
  -- 11: `unsigned len;`
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits]))
    ib_hal (by rfl) hk' hr11 (fun _ _ _ _ hr12 => ?_)
  rw [show inflateFnStmts.drop 13 = inflateFnStmts[13]! :: inflateFnStmts.drop 14 from rfl]
  -- 12: `int ret;`
  refine wpMode_reg_decl hm specs (by rfl) (by rfl) (by rfl) (ib_hsz (by simp [IntKind.bytes, IntKind.bits]))
    ib_hal (by rfl) hk' hr12 (fun _ _ _ _ hr13 => ?_)
  rw [show inflateFnStmts.drop 14 = inflateFnStmts[14]! :: inflateFnStmts.drop 15 from rfl]
  -- 13: `unsigned char hbuf[4];` (stack)
  refine wpMode_stk_decl hm specs (by rfl) (by rfl) (by rfl)
    (by rw [sizeofFlat_ty_eq rfl]; decide) ib_hal
    (by simpa [List.lookup] using hRb) hk' hr13 (fun bb hbb bbb hbbb _ _ _ _ hr14 => ?_)
  -- 14: `static const unsigned short order[19] = {...};`
  refine wpMode_static_decl hm specs (by rfl) (by rfl) hk' hr14 (fun _ _ _ _ hr15 => ?_)
  refine hnext _ hb lb bb _ _ _ _ hk' ?_ hr15
  have e1 : hb ≠ lb := Nat.ne_of_lt hlb
  have e2 : hb ≠ bb := Nat.ne_of_lt (Nat.lt_trans hlb hbb)
  have e3 : lb ≠ bb := Nat.ne_of_lt hbb
  refine ⟨rfl, rfl, rfl, hhb, hlb, hbb, rfl, fun b h1 h2 h3 => ?_, ?_, ?_, ?_⟩
  · simp [allocAt, h1, h2, h3]
  · unfold IbStkBlk; simp [allocAt, e1, e2, ib_size_code, ib_align_code]
  · unfold IbStkBlk; simp [allocAt, e3, ib_size_code, ib_align_code]
  · unfold IbStkBlk; simp [allocAt]

end Zlib.Proof.InflateMain
