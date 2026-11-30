import Zlib.Proof.Deflate.Main.Gz.Else

/-!
# `deflate()` GZIP_STATE with a header — the byte values (`Zlib.Proof.DeflateMainGzElseV`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- The value expression of the `put_byte` statement `i` of a statement list. -/
def dmgPB (l : List AnnStmt) (i : Nat) : CExpr :=
  match l.getD i (.block []) with
  | .block [.expr (.assign _ _ (.cast _ e))] => e
  | _ => .lit 0

abbrev dmgMh (stB : BlockId) : List (BlockId × Int64 × Nat) := [(stB, Int64.ofInt 40, 8)]

/-- `s->gzhead->fld` with the `pending++` mutation in flight. -/
theorem dmg_hfld {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {s : SymState}
    {stB hb : BlockId} {hoff : Int64} {vals : FieldVals} {fld : String} {n : Nat} {fty : CTy} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {mh : List (BlockId × Int64 × Nat)} (hmh : ∀ p ∈ mh, p = (stB, Int64.ofInt 40, 8))
    (hs : StructAt prog.tags s.mem stB 0 internalStateSchema true vals)
    (hr : s.regs.lookup "s" =
      some (.ptr stB 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hv : vals "gzhead" = some (.ptr hb hoff)) (hne : hb ≠ stB)
    (hblk : ∃ blk, s.mem.blocks hb = some blk)
    (hfl : fieldLayout? prog.tags (.structTy "gz_header_s") fld = some (n, fty))
    (hu : (∃ k, fty.unqual = .int k) ∨ ∃ t, fty.unqual = .ptr t)
    (hrv : readField? prog.tags s.mem (.ptr hb hoff) "gz_header_s" fld = some v)
    (hk : K v fty.decay s [] mh) :
    vcExprR prog cfg contracts baseEnv s [] mh (.arrow (.arrow (.var "s") "gzhead") fld) K := by
  have hfl' : fieldLayout? prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld = some (n, fty) := hfl
  have hrv' : Sem.readVal prog.tags s.mem hb (Int64.ofInt (hoff.toInt + (n : Int))) fty = some v := by
    unfold readField? at hrv; rw [hfl] at hrv; exact hrv
  unfold vcExprR
  refine vcExprR_arrow_var_structAt hr (by decide) (by decide) rfl rfl hs
    (by deflate_schema_field_tac) (by decide)
    (fun p hp => by have := hmh p hp; subst this; exact Or.inr (Or.inl (by dsimp only; decide))) (by exact hv) ?_
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl']; dsimp only
  unfold vcReadHeapPlace
  rcases hu with ⟨k, hu⟩ | ⟨t, hu⟩ <;> rw [hu] <;> dsimp only <;>
    refine ⟨by simp [isNonAggRvalTy, hu], hblk,
      (fun p hp => by have := hmh p hp; subst this; exact Or.inl (Ne.symm hne)), ?_⟩ <;>
    rw [hrv'] <;> exact hk

theorem dmg_peq_null {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t1 t2 : CTy} {z : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop} (ht1 : t1.isPtr = true) (hz : z = 0) (hk : K (.int .i32 1) (.int .i32)) :
    vcBinary cfg tags m .eq .null t1 (.int .i32 z) t2 K := by
  subst hz
  unfold vcBinary
  simp only [ht1, Bool.true_or, Bool.true_and]
  simp [vcPtrEqBool?]
  exact hk

theorem dmg_peq_ptr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t1 t2 : CTy} {z : BitVec IntKind.i32.bits}
    {b : BlockId} {o : Int64}
    {K : Val → CTy → Prop} (ht1 : t1.isPtr = true) (hz : z = 0) (hk : K (.int .i32 0) (.int .i32)) :
    vcBinary cfg tags m .eq (.ptr b o) t1 (.int .i32 z) t2 K := by
  subst hz
  unfold vcBinary
  simp only [ht1, Bool.true_or, Bool.true_and]
  simp [vcPtrEqBool?]
  exact hk

theorem dmg_val_flag {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {r : RegEnv} {m : Mem} {os : OSState}
    {stB hb pb : BlockId} {hoff : Int64} {vals : FieldVals} {t c : BitVec 32} {ep np cp : Val}
    (hok : StructLayoutOK prog.tags gzHeaderSchema)
    (hs : StructAt prog.tags m stB 0 internalStateSchema true vals)
    (hr : r.lookup "s" = some (.ptr stB 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hv : vals "gzhead" = some (.ptr hb hoff)) (hne : hb ≠ stB)
    (hblk : ∃ blk, m.blocks hb = some blk)
    (htx : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "text" = some (.int .i32 t))
    (hhc : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "hcrc" = some (.int .i32 c))
    (hex : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "extra" = some ep)
    (hnm : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "name" = some np)
    (hcm : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "comment" = some cp)
    (hep : ep = .null ∨ ∃ b o, ep = .ptr b o)
    (hnp : np = .null ∨ ∃ b o, np = .ptr b o)
    (hcp : cp = .null ∨ ∃ b o, cp = .ptr b o) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] (dmgMh stB)
      (dmgPB dmgElse 0)
      (fun rv _ s2 _ mh2 => s2 = { regs := r, stack := [], mem := m, os := os } ∧ (∀ p ∈ mh2, p.1 ≠ pb) ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  have F1 := hok.fieldLayoutSome ⟨"text", 0, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "text") (by rfl)).1
  have F2 := hok.fieldLayoutSome ⟨"hcrc", 68, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "hcrc") (by rfl)).1
  have F3 := hok.fieldLayoutSome ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
    (StructSchema.field?_mem (fld := "extra") (by rfl)).1
  have F4 := hok.fieldLayoutSome ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
    (StructSchema.field?_mem (fld := "name") (by rfl)).1
  have F5 := hok.fieldLayoutSome ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
    (StructSchema.field?_mem (fld := "comment") (by rfl)).1
  dsimp only at F1 F2 F3 F4 F5
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (stB, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have M1 : ∀ p ∈ dmgMh stB, p = (stB, Int64.ofInt 40, 8) := fun _ hp => by simpa using hp
  dsimp only [dmgPB, dmgElse, dmgNullElse, dmgNullIf, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  simp only [List.drop, List.take, List.headD, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_steps
  refine dmg_hfld M1 hs hr hv hne hblk F1 (Or.inl ⟨_, rfl⟩) htx ?_
  simp only [vcBranch, vcTruthy]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  all_goals
    vc_steps
    refine dmg_hfld M0 hs hr hv hne hblk F2 (Or.inl ⟨_, rfl⟩) hhc ?_
    simp only [vcBranch, vcTruthy]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
  all_goals
    vc_steps
    refine ⟨by decide, ?_⟩
    refine dmg_hfld M0 hs hr hv hne hblk F3 (Or.inr ⟨_, rfl⟩) hex ?_
    vc_steps
    rcases hep with rfl | ⟨eb, eo, rfl⟩ <;>
      first
        | refine dmg_peq_null rfl (by decide) ?_
        | refine dmg_peq_ptr rfl (by decide) ?_
        | (refine dmg_peq_null rfl rfl ?_)
        | (refine dmg_peq_ptr rfl rfl ?_)
    all_goals
      simp only [vcBranch, vcTruthy]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
  all_goals
    vc_steps
    refine ⟨by decide, ?_⟩
    refine dmg_hfld M0 hs hr hv hne hblk F4 (Or.inr ⟨_, rfl⟩) hnm ?_
    vc_steps
    rcases hnp with rfl | ⟨nb, no, rfl⟩ <;>
      first
        | refine dmg_peq_null rfl (by decide) ?_
        | refine dmg_peq_ptr rfl (by decide) ?_
        | (refine dmg_peq_null rfl rfl ?_)
        | (refine dmg_peq_ptr rfl rfl ?_)
    all_goals
      simp only [vcBranch, vcTruthy]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
  all_goals
    vc_steps
    refine ⟨by decide, ?_⟩
    refine dmg_hfld M0 hs hr hv hne hblk F5 (Or.inr ⟨_, rfl⟩) hcm ?_
    vc_steps
    rcases hcp with rfl | ⟨cb, co, rfl⟩ <;>
      first
        | refine dmg_peq_null rfl (by decide) ?_
        | refine dmg_peq_ptr rfl (by decide) ?_
        | (refine dmg_peq_null rfl rfl ?_)
        | (refine dmg_peq_ptr rfl rfl ?_)
    all_goals
      simp only [vcBranch, vcTruthy]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
  all_goals
    vc_steps
    exact ⟨by decide, _, _, rfl⟩

theorem dmg_band {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {k1 k2 : IntKind} {a : BitVec k1.bits}
    {b : BitVec k2.bits} {K : Val → CTy → Prop} (hk : ∀ k (r : BitVec k.bits), K (.int k r) (.int k)) :
    vcBinary cfg tags m .bitAnd (.int k1 a) (.int k1) (.int k2 b) (.int k2) K := by
  unfold vcBinary
  simp only [CTy.intKind?, CTy.unqual]
  exact ⟨trivial, hk _ _⟩

theorem dmg_shr8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.u32.bits}
    {K : Val → CTy → Prop} (hk : ∀ r : BitVec IntKind.u32.bits, K (.int .u32 r) (.int .u32)) :
    vcBinary cfg tags m .shr (.int .u32 a) (.int .u32) (.int .i32 (BitVec.ofInt IntKind.i32.bits 8)) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?, CTy.unqual]
  refine ⟨?_, hk _⟩
  simp [valIntNum, IntKind.signed, IntKind.bits, IntKind.promote, IntKind.rank]

/-- The statements of the `if (s->gzhead->extra != Z_NULL)` block. -/
def dmgEx : List AnnStmt := match dmgElse.getD 7 (.block []) with | .ifStmt _ (.block l) _ => l | _ => []

theorem dmg_val_time0 {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {r : RegEnv} {m : Mem} {os : OSState}
    {stB hb pb : BlockId} {hoff : Int64} {vals : FieldVals} {v : BitVec 64}
    (hok : StructLayoutOK prog.tags gzHeaderSchema)
    (hs : StructAt prog.tags m stB 0 internalStateSchema true vals)
    (hr : r.lookup "s" = some (.ptr stB 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hv : vals "gzhead" = some (.ptr hb hoff)) (hne : hb ≠ stB) (hne2 : stB ≠ pb)
    (hblk : ∃ blk, m.blocks hb = some blk)
    (htm : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "time" = some (.int .u64 v)) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] (dmgMh stB)
      (dmgPB dmgElse 1)
      (fun rv _ s2 _ mh2 => s2 = { regs := r, stack := [], mem := m, os := os } ∧ (∀ p ∈ mh2, p.1 ≠ pb) ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  have M1 : ∀ p ∈ dmgMh stB, p = (stB, Int64.ofInt 40, 8) := fun _ hp => by simpa using hp
  dsimp only [dmgPB, dmgEx, dmgElse, dmgNullElse, dmgNullIf, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  simp only [List.drop, List.take, List.headD, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_steps
  refine dmg_hfld M1 hs hr hv hne hblk (hok.fieldLayoutSome ⟨"time", 8, .typedef "uLong" (.int .u64), 8, 8⟩ (StructSchema.field?_mem (fld := "time") (by rfl)).1) (Or.inl ⟨_, rfl⟩) htm ?_
  rw [vcExprR_lit_mk]
  simp only [Sem.ofIntCast]
  refine dm_u64_and_i rfl (fun r => ?_)
  simp only [vcCast, vcPureCast?, valIntNum, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2, _, _, rfl⟩

theorem dmg_val_timek {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {r : RegEnv} {m : Mem} {os : OSState}
    {stB hb pb : BlockId} {hoff : Int64} {vals : FieldVals} {v : BitVec 64} {I : Nat}
    (hok : StructLayoutOK prog.tags gzHeaderSchema)
    (hs : StructAt prog.tags m stB 0 internalStateSchema true vals)
    (hr : r.lookup "s" = some (.ptr stB 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hv : vals "gzhead" = some (.ptr hb hoff)) (hne : hb ≠ stB) (hne2 : stB ≠ pb)
    (hblk : ∃ blk, m.blocks hb = some blk)
    (hI : I = 2 ∨ I = 3 ∨ I = 4)
    (htm : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "time" = some (.int .u64 v)) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] (dmgMh stB)
      (dmgPB dmgElse I)
      (fun rv _ s2 _ mh2 => s2 = { regs := r, stack := [], mem := m, os := os } ∧ (∀ p ∈ mh2, p.1 ≠ pb) ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  have M1 : ∀ p ∈ dmgMh stB, p = (stB, Int64.ofInt 40, 8) := fun _ hp => by simpa using hp
  rcases hI with rfl | rfl | rfl <;>
  dsimp only [dmgPB, dmgEx, dmgElse, dmgNullElse, dmgNullIf, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  all_goals simp only [List.drop, List.take, List.headD, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  all_goals vc_steps
  all_goals
    refine dmg_hfld M1 hs hr hv hne hblk (hok.fieldLayoutSome ⟨"time", 8, .typedef "uLong" (.int .u64), 8, 8⟩ (StructSchema.field?_mem (fld := "time") (by rfl)).1) (Or.inl ⟨_, rfl⟩) htm ?_
    rw [vcExprR_lit_mk]
    simp only [Sem.ofIntCast]
    refine dmt_u64_shr rfl (by decide) (fun r => ?_)
    vc_steps
    exact ⟨fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2, _, _, rfl⟩

theorem dmg_val_os {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {r : RegEnv} {m : Mem} {os : OSState}
    {stB hb pb : BlockId} {hoff : Int64} {vals : FieldVals} {v : BitVec 32}
    (hok : StructLayoutOK prog.tags gzHeaderSchema)
    (hs : StructAt prog.tags m stB 0 internalStateSchema true vals)
    (hr : r.lookup "s" = some (.ptr stB 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hv : vals "gzhead" = some (.ptr hb hoff)) (hne : hb ≠ stB) (hne2 : stB ≠ pb)
    (hblk : ∃ blk, m.blocks hb = some blk)
    (hos : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "os" = some (.int .i32 v)) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] (dmgMh stB)
      (dmgPB dmgElse 6)
      (fun rv _ s2 _ mh2 => s2 = { regs := r, stack := [], mem := m, os := os } ∧ (∀ p ∈ mh2, p.1 ≠ pb) ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  have M1 : ∀ p ∈ dmgMh stB, p = (stB, Int64.ofInt 40, 8) := fun _ hp => by simpa using hp
  dsimp only [dmgPB, dmgEx, dmgElse, dmgNullElse, dmgNullIf, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  simp only [List.drop, List.take, List.headD, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_steps
  refine dmg_hfld M1 hs hr hv hne hblk (hok.fieldLayoutSome ⟨"os", 20, .int .i32, 4, 4⟩
    (StructSchema.field?_mem (fld := "os") (by rfl)).1) (Or.inl ⟨_, rfl⟩) hos ?_
  rw [vcExprR_lit_mk]
  vc_steps
  refine dmg_band (fun _ _ => ⟨fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2, _, _, rfl⟩)

theorem dmg_val_xlen {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {r : RegEnv} {m : Mem} {os : OSState}
    {stB hb pb : BlockId} {hoff : Int64} {vals : FieldVals} {v : BitVec 32} {I : Nat}
    (hok : StructLayoutOK prog.tags gzHeaderSchema)
    (hs : StructAt prog.tags m stB 0 internalStateSchema true vals)
    (hr : r.lookup "s" = some (.ptr stB 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hv : vals "gzhead" = some (.ptr hb hoff)) (hne : hb ≠ stB) (hne2 : stB ≠ pb)
    (hblk : ∃ blk, m.blocks hb = some blk)
    (hI : I = 0 ∨ I = 1)
    (hxl : readField? prog.tags m (.ptr hb hoff) "gz_header_s" "extra_len" = some (.int .u32 v)) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] (dmgMh stB)
      (dmgPB dmgEx I)
      (fun rv _ s2 _ mh2 => s2 = { regs := r, stack := [], mem := m, os := os } ∧ (∀ p ∈ mh2, p.1 ≠ pb) ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv) := by
  have M1 : ∀ p ∈ dmgMh stB, p = (stB, Int64.ofInt 40, 8) := fun _ hp => by simpa using hp
  rcases hI with rfl | rfl <;>
  dsimp only [dmgPB, dmgEx, dmgElse, dmgNullElse, dmgNullIf, dmgG, dmgThen, dmgBlk, dmGzStmts, dmStmts, deflateMainAnn,
    deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append,
    List.nil_append]
  all_goals simp only [List.drop, List.take, List.headD, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  all_goals vc_steps
  all_goals
    refine dmg_hfld M1 hs hr hv hne hblk (hok.fieldLayoutSome ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩
      (StructSchema.field?_mem (fld := "extra_len") (by rfl)).1) (Or.inl ⟨_, rfl⟩) hxl ?_
    rw [vcExprR_lit_mk]
    vc_steps
    first
      | refine dmg_band (fun _ _ => ⟨fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2, _, _, rfl⟩)
      | (refine dmg_shr8 (fun _ => ?_)
         vc_steps
         exact ⟨fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hne2, _, _, rfl⟩)

theorem dmg_pb5 : dmgPB dmgElse 5 = dmgLevelExpr := rfl

end Zlib.Proof.DeflateMainGz
