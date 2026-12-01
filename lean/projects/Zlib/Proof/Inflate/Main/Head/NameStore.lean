import Zlib.Proof.Inflate.Main.Head.NameLoop

/-!
# `Zlib.Proof.InflateMainHeadNameStore` — the guarded byte store of the NAME / COMMENT loop

`if (state->head != Z_NULL && state->head->fld != Z_NULL && state->length < state->head->fmax)
    state->head->fld[state->length++] = (Bytef)len;`
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy u8ConstPtrTy)

set_option maxRecDepth 200000

abbrev hdBytefTy : CTy := .typedef "Bytef" (.typedef "Byte" (.int .u8))

theorem hd_evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {wb : BlockId} {off : Int64}
    {wblk : Block} {idx : Int} {el : CTy} (hsz1 : sizeofTy tags el = 1) (hb : m.blocks wb = some wblk)
    (h0 : 0 ≤ off.toInt + idx) (h1 : off.toInt + idx ≤ wblk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr wb off) el idx = some (.ptr wb (Int64.ofInt (off.toInt + idx))) := by
  unfold Sem.evalPtrAdd
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [hz, ↓reduceIte]
    have hi : idx = 0 := by simp at hz; exact hz.1
    subst hi; simp only [Int.add_zero, Int64.ofInt_toInt]
  · simp only [Bool.not_eq_true] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    simp [hb, hsz1, bind, Option.bind, guard, h0, h1, Pure.pure]

theorem hd_sizeofTy_bytef (tags : TypeEnv) : sizeofTy tags hdBytefTy = 1 := by
  rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl

theorem hd_strStore_eq (fld fmax : String) : hdStrStore fld fmax =
    .ifStmt (.logAnd (.logAnd (.binary .ne (.arrow (.var "state") "head") (.lit 0))
        (.binary .ne (.arrow (.arrow (.var "state") "head") fld) (.lit 0)))
        (.binary .lt (.arrow (.var "state") "length") (.arrow (.arrow (.var "state") "head") fmax)))
      (.expr (.assign .eq (.index (.arrow (.arrow (.var "state") "head") fld)
        (.incDec .postInc (.arrow (.var "state") "length")))
        (.cast hdBytefTy (.var "len")))) none := rfl

theorem hd_vcCast_bytef (m : Mem) (bv : BitVec 32) (K : Val → CTy → Prop) :
    vcCast m hdBytefTy (.int .u32 bv) K = K (.int .u8 (BitVec.ofNat 8 bv.toNat)) hdBytefTy := by
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    Sem.ofIntCast, valIntNum, IntKind.signed, BitVec.ofInt_natCast]
  rfl

theorem hd_vcCast_bytef8 (m : Mem) (bv : BitVec 8) (K : Val → CTy → Prop) :
    vcCast m hdBytefTy (.int .u8 bv) K = K (.int .u8 bv) hdBytefTy := by
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    Sem.ofIntCast, valIntNum, IntKind.signed, BitVec.ofInt_natCast]
  show K (.int .u8 (BitVec.ofNat 8 bv.toNat)) _ = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- What the store needs of the header for field `fld` (instantiated for `name` and `comment`). -/
def HdBufFacts (ctx : IfCtx) (m : Mem) (fld fmax : String) : Prop :=
  ∃ p pmax, readField? ctx.prog.tags m ctx.head0 "gz_header_s" fld = some p ∧
    (p ≠ .null → readNatField? ctx.prog.tags m ctx.head0 "gz_header_s" fmax = some pmax) ∧
    (p = .null ∨ Writable m p pmax) ∧ PtrDisjoint ctx.head0 p ∧
    (p ≠ .null → readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" fld = some p)

theorem hd_bufFacts_name {ctx : IfCtx} {m : Mem} (h : IfHeadOk ctx m) (hnn : ctx.head0 ≠ .null) :
    HdBufFacts ctx m "name" "name_max" := by
  rcases h with h0 | ⟨⟨_, _, ⟨_, _, np, nmax, _, _, _, _, hnp, hnm, _, _, _, hwn, _, _, d2, _⟩⟩, hfix⟩
  · exact absurd h0 hnn
  refine ⟨np, nmax, hnp, hnm, hwn.imp id (fun h => h.1), d2, fun hne => ?_⟩
  rcases hfix "name" (by simp) with e | ⟨_, e⟩
  · exact e.symm.trans hnp
  · rw [e] at hnp; cases hnp; exact absurd rfl hne

theorem hd_bufFacts_comment {ctx : IfCtx} {m : Mem} (h : IfHeadOk ctx m) (hnn : ctx.head0 ≠ .null) :
    HdBufFacts ctx m "comment" "comm_max" := by
  rcases h with h0 | ⟨⟨_, _, ⟨_, _, _, _, cp, cmax, _, _, _, _, hcp, hcm, _, _, hwc, _, _, d3, _⟩⟩, hfix⟩
  · exact absurd h0 hnn
  refine ⟨cp, cmax, hcp, hcm, hwc.imp id (fun h => h.1), d3, fun hne => ?_⟩
  rcases hfix "comment" (by simp) with e | ⟨_, e⟩
  · exact e.symm.trans hcp
  · rw [e] at hcp; cases hcp; exact absurd rfl hne

set_option linter.unusedSimpArgs false in
theorem hd_store_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {fld fmax : String}
    {fo fmo : Nat}
    (hfdP : gzHeaderSchema.field? fld = some ⟨fld, fo, bytefPtrTy, 8, 8⟩)
    (hfdM : gzHeaderSchema.field? fmax = some ⟨fmax, fmo, uIntTy, 4, 4⟩)
    (hfx : fld ∈ (["extra", "name", "comment"] : List String))
    (hget : ∀ m, IfHeadOk ctx m → ctx.head0 ≠ .null → HdBufFacts ctx m fld fmax) :
    HdStoreHyp ctx strict contracts fld fmax := by
  intro m0 rv sf sv s k' h hlenv hk
  have hc := h.core
  obtain ⟨lb, hlenv⟩ := hlenv
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hskip : k'.normal ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ := hk _ sf h rfl
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  have hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, bytefPtrTy) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl hfdP
  have hfl_m : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fmax =
      some (fmo, uIntTy) :=
    (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl hfdM
  have hfl_ln : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrd56 : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((56 : Nat) : Int)))
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) = some sf.head := by
    have h56 : Int64.ofInt ((0 : Int64).toInt + ((56 : Nat) : Int)) = Int64.ofNat 56 := rfl
    rw [h56]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [hd_strStore_eq, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk,
    vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  refine vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual, bytefPtrTy, uIntTy] at h) ⟨stblk, hstb⟩ hrd56 ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  have hho := h.headOk
  by_cases hnn : ctx.head0 = .null
  · rw [h.headC, hnn]
    erw [vcBinary_null_zero_ne]
    split
    · exact vcBranch_i32_zero (vcBranch_i32_zero (vcBranch_i32_zero hskip))
    · rename_i hnp; exact absurd (by decide) hnp
  obtain ⟨p, pmax, hrp, hrpm, hwp, hdp, hpIn⟩ := hget m hho hnn
  rcases hho with ⟨h0 | ⟨⟨htc, _⟩, _⟩, hhoT⟩
  · exact absurd h0 hnn
  obtain ⟨hb, ho, hblk, hptr, hbk, _, _, _⟩ := htc
  have hh : sf.head = .ptr hb ho := h.headC.trans hptr
  rw [hh]
  erw [vcBinary_ptr_zero_ne]
  split
  rotate_left
  · rename_i hnp; exact absurd (by decide) hnp
  refine vcBranch_i32_one ?_
  have hblk' : ∃ blk, (⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ : SymState).mem.blocks hb = some blk := ⟨_, hbk⟩
  have hrdP : Sem.readVal ctx.prog.tags m hb (Int64.ofInt (ho.toInt + (fo : Int))) bytefPtrTy = some p := by
    rw [hptr, readField?_gz_eq hfdP] at hrp; exact hrp
  rw [vcExprR_binary_mk]
  refine vc_head_rd hc hh (by simp) hfl_f (vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual, bytefPtrTy, uIntTy] at h)
    hblk' hrdP ?_)
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  rcases hwp with hpn | hwP
  · subst hpn
    erw [vcBinary_null_zero_ne]
    split
    · exact vcBranch_i32_zero (vcBranch_i32_zero (vcBranch_i32_zero hskip))
    · rename_i hnp; exact absurd (by decide) hnp
  obtain ⟨nb, no, nblk, rfl, hnb, hnperm, hnin⟩ := hwP
  have hrpm' := hrpm (by simp)
  rw [hptr] at hrpm'
  obtain ⟨hpm32, hrdM⟩ := Zlib.Proof.readVal_u32_of_readNatField?_schema (gzHeaderLayoutOK_of_init ctx.h) rfl
    hfdM rfl hrpm'
  obtain ⟨hn0, hnsz⟩ := inBounds_iff.mp hnin
  erw [vcBinary_ptr_zero_ne]
  split
  rotate_left
  · rename_i hnp; exact absurd (by decide) hnp
  refine vcBranch_i32_one (vcBranch_i32_one ?_)
  -- `state->length < state->head->fmax`
  rw [vcExprR_binary_mk]
  refine if_read_length hc (by simp) rfl ?_
  refine vc_head_rd hc hh (by simp) hfl_m (vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual, bytefPtrTy, uIntTy] at h)
    hblk' hrdM ?_)
  try dsimp only [CTy.decay]
  try rw [vcBinary_uInt_r rfl]
  have hLv : sf.length = BitVec.ofNat 32 sf.length.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hL32 : sf.length.toNat < 2 ^ 32 := sf.length.isLt
  erw [hLv]
  erw [Zlib.Proof.Infback.vcBinary_lt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e2 : (BitVec.ofNat IntKind.u32.bits pmax).toNat = pmax := by
    change (BitVec.ofNat 32 pmax).toNat = pmax; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpm32]
  have e1 : (BitVec.ofNat 32 sf.length.toNat).toNat = sf.length.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL32]
  erw [e2, e1]
  by_cases hlt : sf.length.toNat < pmax
  rotate_left
  · have hcmp : Sem.cmpOrd .lt (sf.length.toNat : Int) (pmax : Int) = false := by simp [Sem.cmpOrd]; omega
    simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
    exact vcBranch_i32_zero (vcBranch_i32_zero hskip)
  have hcmp : Sem.cmpOrd .lt (sf.length.toNat : Int) (pmax : Int) = true := by simp [Sem.cmpOrd]; omega
  simp only [hcmp, ↓reduceIte]
  refine vcBranch_i32_one (vcBranch_i32_one ?_)
  -- the store `head->fld[state->length++] = (Bytef)len;`
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  refine vc_head_rd hc hh (by simp) hfl_f (vcReadHeapPlace_of rfl (fun a n h => by simp [CTy.unqual, bytefPtrTy, uIntTy] at h)
    hblk' hrdP ?_)
  try dsimp only
  rw [vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.unqual, CTy.decay, infStatePtrTy]
  rw [hfl_ln]
  try dsimp only
  unfold vcIncDecPlaceFinish
  have h108 : Int64.ofInt ((0 : Int64).toInt + ((108 : Nat) : Int)) = Int64.ofNat 108 := rfl
  rw [h108]
  refine ⟨⟨stblk, hstb⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  rw [hc.state_at.rd_length]
  try dsimp only
  erw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hinc : sf.length + BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt =
      BitVec.ofNat 32 (sf.length.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = 1 := rfl
    change (sf.length + BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = (BitVec.ofNat 32 (sf.length.toNat + 1)).toNat
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
  erw [hinc]
  have hsz4 : sizeofTy ctx.prog.tags (.int .u32) = 4 := sizeofTy_int _ _
  have hal4 : alignofTy ctx.prog.tags (.int .u32) = 4 := alignofTy_int _ _
  obtain ⟨m2, hwr, hrd2, hmut2⟩ := writeVal_st_scalar (m := m) hc.base.st_meta 108 (.int .u32)
    (.int .u32 (BitVec.ofNat 32 (sf.length.toNat + 1))) (by rw [hsz4]; decide)
    (by rw [hal4]; decide) (by rw [hal4]) rfl ⟨_, rfl⟩
  rw [hsz4] at hmut2
  rw [hwr]
  try dsimp only
  have hsa2 : IfStateAt ctx m2 { sf with length := BitVec.ofNat 32 (sf.length.toNat + 1) } :=
    IfStateAt.write1 (sf' := { sf with length := BitVec.ofNat 32 (sf.length.toNat + 1) }) (off := 108) (sz := 4)
      hc.state_at hc.base.st_meta hmut2 hrd2
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc2 := hc.step_st_mut hmut2 hsa2
  -- the index `head->fld + length`
  have hhbN : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 nb :=
    Or.inr ⟨fld, hfx, _, hpIn (fun e => by cases e), rfl⟩
  obtain ⟨_, _, hne_own, _, _⟩ := ctx.hheadBlks nb hhbN
  have hne_st : ctx.iw.stBid ≠ nb := fun e => hne_own (e ▸ ctx.st_mem_owned)
  have hnb2 : m2.blocks nb = some nblk := (hmut2.2.1 nb (fun e => hne_st e.symm)).trans hnb
  have hv : Sem.valAsInt? (.int .u32 sf.length) = some (.u32, (sf.length.toNat : Int)) := by
    first | rfl | simp [Sem.valAsInt?, valIntNum, IntKind.signed]
  try dsimp only [CTy.unqual, CTy.decay, bytefPtrTy]
  rw [hv]
  try dsimp only
  have hszN := nblk.sizeLt
  rw [ptrDiffLimit_val] at hszN
  rw [hd_evalPtrAdd_u8 (hd_sizeofTy_bytef _) hnb2 (by omega) (by omega)]
  try dsimp only
  -- the right-hand side `(Bytef)len`
  have hlu_len : (mkIfRegs ctx rv).lookup "len" = some (rv.len, .int .u32) := rfl
  rw [vcExprR_cast_mk, vcExprR_var_mk, hlu_len, vcVarCont_some, hlenv]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only
  rw [hd_vcCast_bytef]
  unfold vcAssignPlaceFinish
  refine ⟨⟨nblk, hnb2⟩, fun p hp => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact Or.inl hne_st
  try dsimp only [Sem.assignOpToBin?]
  rw [hd_vcCast_bytef8]
  refine ⟨(by first | exact ⟨_, rfl⟩ | (simp [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩) | simp [ValScalarTyped, CTy.unqual]), ?_⟩
  have hoff : (Int64.ofInt (no.toInt + (sf.length.toNat : Int))).toInt = no.toInt + sf.length.toNat :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz1 : sizeofTy ctx.prog.tags hdBytefTy = 1 := hd_sizeofTy_bytef _
  have hinB : Mem.inBounds nblk (Int64.ofInt (no.toInt + (sf.length.toNat : Int))) (sizeofTy ctx.prog.tags hdBytefTy) = true := by
    rw [hsz1, inBounds_iff, hoff]; omega
  have halB : Mem.isAligned nblk (Int64.ofInt (no.toInt + (sf.length.toNat : Int))) (alignofTy ctx.prog.tags hdBytefTy) = true := by
    have : alignofTy ctx.prog.tags hdBytefTy = 1 := by rw [← alignofTy_unqual]; exact alignofTy_int _ _
    rw [this]; unfold Mem.isAligned; rw [hoff]; simp; omega
  obtain ⟨m3, hwr3, hrd3, hmut3⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (v := .int .u8 (BitVec.ofNat 8 (BitVec.ofNat 32 lb).toNat)) hnb2 hnperm hinB halB rfl
      (by first | exact ⟨_, rfl⟩ | (simp [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩) | simp [ValScalarTyped, CTy.unqual])
  rw [hwr3]
  try dsimp only
  have hsome : (m2.blocks nb).isSome = true := by rw [hnb2]; rfl
  have hconc3 : BytesConcAt m3 nb (Int64.ofInt (no.toInt + (sf.length.toNat : Int))).toInt.toNat
      ((Int64.ofInt (no.toInt + (sf.length.toNat : Int))).toInt.toNat + sizeofTy ctx.prog.tags hdBytefTy) := by
    rw [hsz1]
    obtain ⟨nblk3, hnb3, hmeta3, _⟩ := hmut3.2.2 nblk hnb2
    have hin3 : Mem.inBounds nblk3 (Int64.ofInt (no.toInt + (sf.length.toNat : Int))) 1 = true := by
      have h' : Mem.inBounds nblk3 (Int64.ofInt (no.toInt + (sf.length.toNat : Int)))
          (sizeofTy ctx.prog.tags hdBytefTy) = true := by simpa [Mem.inBounds, hmeta3.1] using hinB
      rwa [hsz1] at h'
    have hrd3' : Sem.readVal ctx.prog.tags m3 nb (Int64.ofInt (no.toInt + (sf.length.toNat : Int))) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (BitVec.ofNat 32 lb).toNat)) := by
      first | exact hrd3 | (rw [← hrd3]; rfl) | (simpa [Sem.readVal, CTy.unqual] using hrd3)
    exact BytesConcAt.of_byte1 ⟨nblk3, hnb3, Zlib.Proof.Infback.ib_readVal_u8_byte hnb3 hin3 hrd3'⟩
  have hc3 := hc2.step_head_mut hmut3 hhbN hsome (fun _ => hconc3)
  have hfr2 : SetFr ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ ⟨mkIfRegs ctx rv, ctx.stkEnv, m2, os⟩ :=
    SetFr.of_st (fun b hb => hmut2.2.1 b hb)
  have hne_hb : nb ≠ hb := fun e => hdp hb (by rw [hptr]; rfl) (by rw [← e]; rfl)
  have hho2 : IfHeadOk ctx m2 := h.headOk.of_fr hfr2
  exact hk _ _ (hdr_step h hc3 rfl h.lo h.hi (IfMsgOk.step_head (h.msg.of_fr h.core.frame hfr2) hmut3 hhbN)
    (IfHeadOk.step_buf hho2 hptr hmut3 hne_hb (ctx.headBlk_ne_sb hhbN)) (Nat.le_refl _) (Nat.le_refl _) rfl rfl
    (hofr := (HdOutFr.of_setFrH h hfr2).trans
      (HdOutFr.of_head hmut3 hhbN (fun blk h => by rw [hnb2] at h; cases h; exact hnperm)))) rfl

/-- `case NAME:` fully proved (inputs: `IfHdrContracts`). -/
theorem vc_name_case_full {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16186) (hK : IfCaseK ctx n k)
    (hnext : ∀ rv' sf' sv' s', HdrState ctx n rv' sf' sv' s' → sf'.mode.toNat = 16187 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (nameTail (hdStrInv ctx strict) hdStrMeas ++ rest) :=
  vc_name_case_loop hctr hrest h hmode hK
    (hd_store_holds (fo := 40) (fmo := 48) (by zlib_schema_field_tac) (by zlib_schema_field_tac) (by simp)
      (fun _ hho hnn => hd_bufFacts_name hho hnn)) hnext

/-- `case COMMENT:` fully proved (inputs: `IfHdrContracts`). -/
theorem vc_comment_case_full {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16187) (hK : IfCaseK ctx n k)
    (hnext : ∀ rv' sf' sv' s', HdrState ctx n rv' sf' sv' s' → sf'.mode.toNat = 16188 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (commentTail (hdStrInv ctx strict) hdStrMeas ++ rest) :=
  vc_comment_case_loop hctr hrest h hmode hK
    (hd_store_holds (fo := 56) (fmo := 64) (by zlib_schema_field_tac) (by zlib_schema_field_tac) (by simp)
      (fun _ hho hnn => hd_bufFacts_comment hho hnn)) hnext

end Zlib.Proof.InflateMain
