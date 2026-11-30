import Zlib.Proof.Gzwrite.Vacate.VC1

/-! # `gz_vacate`, segment 2: the early-return test (`Zlib.Proof.GzwriteVacateVC2`)

`if (strm->next_in == NULL || strm->next_in + strm->avail_in <= state->in + state->size) return 0;`

`gzVacate_if1` reduces `GzVacateRestVC` to (a) the early `return 0` (with the facts that justify it)
and (b) `GzVacateMainVC`, the VC of the rest of the body (`gz_comp` call onwards), entered with
`next_in = in + o`, `size < o + avail_in`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-! ## Small VCGen helpers -/

theorem int64_ofNat_toInt_of_lt {x : Nat} (hx : x < 2 ^ 63) : (Int64.ofNat x).toInt = (x : Int) := by
  change (BitVec.ofNat 64 x).toInt = (x : Int)
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem block_size_lt_2_63 (blk : Block) : blk.size < 2 ^ 63 := by
  have h := blk.sizeLt; have hlim : ptrDiffLimit = 2 ^ 63 := rfl; omega

/-- `p + n` for a byte-element pointer `p = b + xOff` and an `unsigned` `n`, in bounds. -/
theorem vcBinary_ptr_add_byte_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {xOff : Nat} {nBv : BitVec 32}
    {blk : Block} {el : CTy} {v1 : Val} (hv1 : v1 = .ptr b (Int64.ofNat xOff)) (hel : max 1 (sizeofTy tags el) = 1)
    (hb : m.blocks b = some blk) (hle : xOff + nBv.toNat ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (xOff + nBv.toNat))) (.ptr el)) :
    vcBinary zlibPointerConfig tags m .add v1 (.ptr el) (.int .u32 nBv) (.int .u32) K := by
  subst hv1
  change match Option.map (·, CTy.ptr el) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b (Int64.ofNat xOff)) el ↑nBv.toNat) with
    | some (rv, rt) => K rv rt | none => False
  unfold Sem.evalPtrAdd
  by_cases hn0 : nBv.toNat = 0
  · have hz : ((↑(0 : Nat) : Int) == 0 && true) = true := rfl
    simpa only [zlibPointerConfig, hn0, hz, ↓reduceIte, Option.map, Nat.add_zero] using hk
  · have hnz : ((↑nBv.toNat : Int) == 0 && true) = false := by simp [beq_false_of_ne (by omega : (↑nBv.toNat : Int) ≠ 0)]
    have hxo : (Int64.ofNat xOff).toInt = (xOff : Int) :=
      int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega) (block_size_lt_2_63 blk))
    have hsz1 : (max 1 (sizeofTy tags el) : Int) = 1 := by omega
    have hg : (0 ≤ (xOff : Int) + ↑nBv.toNat && (xOff : Int) + ↑nBv.toNat ≤ ↑blk.size) = true := by simp; omega
    have hadd : Int64.ofInt ((xOff : Int) + ↑nBv.toNat) = Int64.ofNat (xOff + nBv.toNat) := by
      have hc : (xOff : Int) + ↑nBv.toNat = ↑(xOff + nBv.toNat) := by omega
      rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
    simpa only [zlibPointerConfig, hnz, Bool.false_eq_true, ↓reduceIte, hb, hxo, hsz1, Int.mul_one,
      bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd] using hk

/-- `p <= q` for two in-bounds pointers into the same block. -/
theorem vcBinary_ptr_le_same {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o1 o2 : Nat}
    {blk : Block} {el1 el2 : CTy} (hb : m.blocks b = some blk) (h1 : o1 ≤ blk.size) (h2 : o2 ≤ blk.size)
    {K : Val → CTy → Prop} (hk : K (.int .i32 (if o1 ≤ o2 then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .le (.ptr b (Int64.ofNat o1)) (.ptr el1) (.ptr b (Int64.ofNat o2)) (.ptr el2) K := by
  have hx1 := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt h1 (block_size_lt_2_63 blk))
  have hx2 := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt h2 (block_size_lt_2_63 blk))
  change match Option.map (·, CTy.int .i32) (Sem.evalPtrCmp m .le (.ptr b (Int64.ofNat o1)) (.ptr b (Int64.ofNat o2))) with
    | some (rv, rt) => K rv rt | none => False
  have hg : (0 ≤ (o1 : Int) && (o1 : Int) ≤ (blk.size : Int) && 0 ≤ (o2 : Int) && (o2 : Int) ≤ (blk.size : Int)) = true := by
    simp; omega
  have hc : Sem.cmpOrd .le (o1 : Int) (o2 : Int) = decide (o1 ≤ o2) := by
    simp [Sem.cmpOrd]
  simp only [Sem.evalPtrCmp, beq_self_eq_true, guard, hb, hx1, hx2, hg, hc, ↓reduceIte, bind, Option.bind, pure,
    Pure.pure, Option.map]
  by_cases hle : o1 ≤ o2 <;> simpa [hle] using hk

theorem sh_vcExprR_arrow
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hx : s.regs.lookup x = some (.ptr b off, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v)
    (hk : K v fd.ty.decay s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.var x) fld) K :=
  vcExprR_arrow_var_structAt hx hpty hnmv hptr hu hs hf hnonAgg hmh hv hk

/-! ## The early-return test -/

/-- VC of the `gz_vacate` body from `(void)gz_comp(state, Z_NO_FLUSH);` on. -/
def GzVacateMainVC (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
    { regs := gzVacateRegs gz, stack := [], mem := m, os := os }
    (gzVacateBodyList.drop 3)

theorem gzVacate_if1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (Hret : ∀ sz nextIn availIn,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      ((nextIn = .null ∧ availIn = 0) ∨
        (∃ o ib, readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) ∧
          nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ sz)) →
      k.onReturn (.int .i32 0) m os)
    (Hmain : ∀ sz ib o availIn,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      sz < o + availIn → o + availIn ≤ 2 * sz →
      GzVacateMainVC prog contracts gEnv k m os gw.gzBid) :
    GzVacateRestVC prog contracts gEnv k m os gw.gzBid := by
  obtain ⟨gw', sz0, hargs, hstep, hsz0, hszpos⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨_, hinv, hmode, _, _, _⟩ := hstep
  rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
  rw [f3] at hsz0; cases hsz0
  rw [f1] at hmode; cases hmode
  obtain ⟨_, _, inBid, inBlk, _, hin_m, _, _, hin_sz, _, hin_f, hwi, _, _⟩ := hwrite ⟨hszpos, rfl⟩
  obtain ⟨nextIn, availIn, hni, havi, hc⟩ := hwi rfl
  rw [← hargs] at f3 hgz_blk hpath_f hin_f hni havi
  have hok_g := gzStateLayoutOK_of_init h
  have hok_z := zStreamLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsat := (hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin_f)).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).2
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hst0 : StructAt prog.tags m gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    have := gzState_strm_member hsat0 hok_z; rw [h136] at this; exact this
  have hst := (hst0.withField (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      (readVal_of_readField?_schema hok_z rfl (by gz_schema_field_tac) hni)).withField
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
      (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl havi).2
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl f3
  have hav_lt := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl havi
  have hsz_nat : (BitVec.ofNat 32 sz0).toNat = sz0 := Nat.mod_eq_of_lt hsz_lt
  have hav_nat : (BitVec.ofNat 32 availIn).toNat = availIn := Nat.mod_eq_of_lt hav_lt
  have hret0 := Hret sz0 nextIn availIn f3 hni havi
  have hmain0 := Hmain sz0 inBid
  clear Hret Hmain
  unfold GzVacateRestVC
  dsimp only [gzVacateBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_vacate]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk]
  have hel_in : max 1 (sizeofTy prog.tags (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = 1 := by
    rw [← sizeofTy_unqual]; show max 1 (sizeofTy prog.tags (.int .u8)) = 1; rw [sizeofTy_int]; rfl
  have hel_u8 : max 1 (sizeofTy prog.tags (.int .u8)) = 1 := by rw [sizeofTy_int]; rfl
  have hin_le : 0 + (BitVec.ofNat 32 sz0).toNat ≤ inBlk.size := by rw [hsz_nat]; omega
  have hshape : (nextIn = .null ∧ availIn = 0) ∨ ∃ o, nextIn = .ptr inBid (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz0 := by
    rcases hc with ⟨hav0, hnull | ⟨o, hole, hno⟩⟩ | ⟨o, hno, hole, _⟩
    · exact Or.inl ⟨hnull, hav0⟩
    · exact Or.inr ⟨o, hno, by omega⟩
    · exact Or.inr ⟨o, hno, hole⟩
  have hret_s : ∀ kk : ContPost, kk.onReturn = (gzwKBlk k 1).onReturn →
      ∀ s : SymState, s = { regs := gzVacateRegs gw.gzBid, stack := [], mem := m, os := os } →
      ((nextIn = .null ∧ availIn = 0) ∨
        (∃ o ib, readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) ∧
          nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ sz0)) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk s
        (AnnStmt.returnStmt (some (CExpr.lit 0 .i32 .none .dec none))) := by
    rintro kk hkk s rfl hcond
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    dsimp only [CTy.isVoid, Bool.false_eq_true, ↓reduceIte]
    unfold vcCast
    have hpc : vcPureCast? (CTy.int .i32) (Sem.ofIntCast .i32 0) = some (.int .i32 0) := by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
    rw [hpc]
    dsimp only
    rw [hkk]
    dsimp only [gzwKBlk, SymState.exitFn, freeStack_nil]
    exact hret0 hcond
  rcases hshape with ⟨rfl, rfl⟩ | ⟨o, rfl, hole⟩
  · refine vcStmt_if_logOr_pure (P := true) (Q := true) ?_ (fun h => by cases h) (fun _ => by refine hret_s _ ?_ _ rfl (Or.inl ⟨rfl, rfl⟩); rfl)
      (fun h => by cases h)
    rw [vcExprR_binary_mk]
    refine sh_vcExprR_arrow hst rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    exact vcBinary_ptr_eq_null rfl rfl ⟨rfl, rfl⟩
  · 
    refine vcStmt_if_logOr_pure (P := false) (Q := decide (o + availIn ≤ 0 + sz0)) ?_ (fun _ => ?_) ?_ ?_
    · rw [vcExprR_binary_mk]
      refine sh_vcExprR_arrow hst rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
        (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      rw [vcExprR_lit_mk]
      exact vcBinary_ptr_eq_null rfl rfl ⟨rfl, rfl⟩
    · rw [vcExprR_binary_mk, vcExprR_binary_mk]
      refine sh_vcExprR_arrow hst rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
        (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      refine sh_vcExprR_arrow hst rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
        (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      refine vcBinary_ptr_add_byte_u32 rfl hel_in hin_m (by simp only [BitVec.toNat_ofNat, IntKind.bits]; rw [Nat.mod_eq_of_lt hav_lt]; omega) ?_
      rw [vcExprR_binary_mk]
      gz_read h, hsat, "in"
      gz_read h, hsat, "size"
      refine vcBinary_ptr_add_byte_u32 (xOff := 0) rfl hel_u8 hin_m hin_le ?_
      refine vcBinary_ptr_le_same hin_m (by simp only [BitVec.toNat_ofNat, IntKind.bits]; rw [Nat.mod_eq_of_lt hav_lt]; omega) hin_le ?_
      simp only [BitVec.toNat_ofNat, IntKind.bits]; rw [Nat.mod_eq_of_lt hav_lt, Nat.mod_eq_of_lt hsz_lt]
      first | exact ⟨by simp, trivial⟩ | simp
    · rintro (h | hq)
      · cases h
      · refine hret_s _ ?_ _ rfl (Or.inr ⟨o, inBid, hin_f, rfl, by simpa using hq⟩); rfl
    · intro _ hq
      have hgt : sz0 < o + availIn := by simp at hq; omega
      exact hmain0 o availIn f3 hin_f hni havi hgt hole

end Zlib.Proof
