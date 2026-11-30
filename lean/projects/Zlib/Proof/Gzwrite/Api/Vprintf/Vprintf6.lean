import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf5
import Zlib.Proof.Gzwrite.StorePtr
import Zlib.Proof.Gzwrite.PtrArith

/-! # `gzvprintf`, segment 7 (`Zlib.Proof.GzwriteApiVprintf6`)

`next = (char *)(state->in + (strm->next_in - state->in) + strm->avail_in);` (`gzwa_vp_seg7`): with
`next_in = in + o` the pointer difference is `o` and `next = in + (o + a)`; all three steps stay inside the
`in` block because `o + a ≤ size ≤ 2·size ≤` its size.  Continuation `GzwaVprintfTail8HypC`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

theorem gzwa_vcBinary_ptr_add_byte_i64 {tags : TypeEnv} {m : Mem} {b : BlockId} {xOff k : Nat} {n : BitVec 64}
    {blk : Block} {el : CTy} (hn : n.toInt = (k : Int)) (hel : max 1 (sizeofTy tags el) = 1)
    (hb : m.blocks b = some blk) (hle : xOff + k ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (xOff + k))) (.ptr el)) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat xOff)) (.ptr el) (.int .i64 n) (.int .i64) K := by
  change match Option.map (·, CTy.ptr el) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b (Int64.ofNat xOff)) el
      (valIntNum .i64 n)) with
    | some (rv, rt) => K rv rt | none => False
  have hv : valIntNum .i64 n = (k : Int) := by simp only [valIntNum, IntKind.signed, ↓reduceIte]; exact hn
  rw [hv]
  unfold Sem.evalPtrAdd
  by_cases hn0 : k = 0
  · subst hn0
    have hz : ((↑(0 : Nat) : Int) == 0 && true) = true := rfl
    simpa only [zlibPointerConfig, hz, ↓reduceIte, Option.map, Nat.add_zero] using hk
  · have hnz : ((↑k : Int) == 0 && true) = false := by simp [beq_false_of_ne (by omega : (↑k : Int) ≠ 0)]
    have hxo : (Int64.ofNat xOff).toInt = (xOff : Int) :=
      int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega) (block_size_lt_2_63 blk))
    have hsz1 : (max 1 (sizeofTy tags el) : Int) = 1 := by omega
    have hg : (0 ≤ (xOff : Int) + ↑k && (xOff : Int) + ↑k ≤ ↑blk.size) = true := by simp; omega
    have hadd : Int64.ofInt ((xOff : Int) + ↑k) = Int64.ofNat (xOff + k) := by
      have hc : (xOff : Int) + ↑k = ↑(xOff + k) := by omega
      rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
    simpa only [zlibPointerConfig, hnz, Bool.false_eq_true, ↓reduceIte, hb, hxo, hsz1, Int.mul_one,
      bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd] using hk

abbrev gzwaVprintfRegsN (gz : BlockId) (fmtPtr nx : Val) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
    ("next", nx, (CTy.int .i8).ptr), ("ret", .int .i32 0, .int .i32), ("len", .undef, .int .i32),
    ("va", .vaList true, CTy.vaList), ("format", fmtPtr, (CTy.int .i8).const_.ptr),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: `gzvprintf` from `next[state->size - 1] = 0;` on, with `next = in + (o + a)`. -/
def GzwaVprintfTail8HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m1 : Mem) (os1 : OSState)
    (gw1 : GzWitness) (ib : BlockId) (inBlk : Block) (sz o a : Nat),
    GzStateInv prog.tags gEnv m gw → SafeFmtString m fmtPtr →
    DisjointFrom fmtPtr (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m1 os1 gw1 → gw1.in? = some ib →
    m1.blocks ib = some inBlk → 2 * sz ≤ inBlk.size →
    readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
    readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
    o + a ≤ sz →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsN gw.gzBid fmtPtr (.ptr ib (Int64.ofNat (o + a))), stack := [], mem := m1, os := os1 }
      (gzwaVprintfTail.drop 8)

theorem gzwa_vp_seg7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (H8 : GzwaVprintfTail8HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail7HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m1 os1 gw1 ib sz o a hinv hfmt hdj F1 hinw hsz hpos hin hav hni hoa hsk hk
  have hb1 : gw1.gzBid = gw.gzBid := F1.1.2.2.2.1
  have hinv1 := F1.1.2.2.2.2.2.1
  have hmode1 := F1.1.2.2.2.2.2.2.1
  have hsz' : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz := by rw [hb1]; exact hsz
  obtain ⟨ib', inBlk, hinw', hb, h2sz, _⟩ := gzww_in_field hinv1 hmode1 hsz' hpos
  rw [hinw] at hinw'; cases hinw'
  have hgzb := hinv1.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := id hinv1
  rw [hb1] at hgzb hpath_f
  have hok_g := gzStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  have hsat := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin)
  have hav_lt := readNatField?_u32_lt hok_s rfl (by gz_schema_field_tac) rfl hav
  have hrfA : readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) := by
    cases hrf : readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" with
    | none => unfold readNatField? at hav; rw [hrf] at hav; cases hav
    | some v =>
      have := (readVal_u32_of_readNatField?_schema hok_s rfl (by gz_schema_field_tac) rfl hav).2
      rw [readVal_of_readField?_schema hok_s rfl (by gz_schema_field_tac) hrf] at this; rw [this]
  dsimp only [gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  gz_read h, hsat, "in"
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_s (x := "strm") (stTag := "z_stream_s")
    (pty := gzwStrmTy) (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl (by decide) (by decide) rfl rfl rfl
    (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) (by decide) hni ?_
  gz_read h, hsat, "in"
  dsimp only [CTy.decay]
  have hel1 : max 1 (sizeofTy prog.tags (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).const_) = 1 := by
    rw [← sizeofTy_unqual]; show max 1 (sizeofTy prog.tags (.int .u8)) = 1; rw [sizeofTy_int]; rfl
  have hel2 : max 1 (sizeofTy prog.tags (CTy.int IntKind.u8)) = 1 := by rw [sizeofTy_int]; rfl
  rw [show (Val.ptr ib 0) = Val.ptr ib (Int64.ofNat 0) from rfl]
  refine vcBinary_ptr_sub_byte hel1 hb (by omega) (by omega) ?_
  refine gzwa_vcBinary_ptr_add_byte_i64 (k := o) (by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by have := block_size_lt_2_63 inBlk; omega)
      (by have := block_size_lt_2_63 inBlk; omega)) hel2 hb (by omega) ?_
  refine vcExprR_arrow_readField?_schema hok_s (x := "strm") (stTag := "z_stream_s")
    (pty := gzwStrmTy) (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl (by decide) (by decide) rfl rfl rfl
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (by decide) hrfA ?_
  dsimp only [CTy.decay]
  refine vcBinary_ptr_add_byte_u32 rfl hel2 hb
    (by simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hav_lt]; omega) ?_
  refine GzlibCore.vcCast_ptr_ptr ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  refine GzlibCore.vcCast_ptr_ptr ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]
  intro off' hoff'
  subst hoff'
  have hA : (BitVec.ofNat IntKind.u32.bits a).toNat = a := by
    simp only [BitVec.toNat_ofNat, IntKind.bits]; exact Nat.mod_eq_of_lt hav_lt
  simp only [Nat.zero_add, string_beq_eq_decide, decide_true, decide_false, ↓reduceIte, RegEnv.set,
    String.reduceEq, Bool.false_eq_true]
  have H := H8 m os gw fmtPtr k m1 os1 gw1 ib inBlk sz o a hinv hfmt hdj F1 hinw hb h2sz hsz hpos hin hav hni hoa hsk hk
  rw [show o + a = o + (BitVec.ofNat IntKind.u32.bits a).toNat by rw [hA]] at H
  exact H

end Zlib.Proof.GzwriteApi
