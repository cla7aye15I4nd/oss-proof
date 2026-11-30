import Zlib.Proof.Gzread.Avail.VC8

/-! # `gz_avail`, `HA`: `if (strm->avail_in) { ... copy ... }` (`Zlib.Proof.GzreadAvailVC9`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAvail_readNatField_int {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {A : Nat}
    (h : readNatField? tags m p st fld = some A) :
    ∃ k bv, readField? tags m p st fld = some (.int k bv) ∧ (bv = 0 ↔ A = 0) ∧ valIntNum k bv = A := by
  unfold readNatField? at h
  cases hr : readField? tags m p st fld with
  | none => rw [hr] at h; cases h
  | some v =>
    rw [hr] at h
    have hex : ∃ k bv, v = Val.int k bv := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | simp [bind, Option.bind] at h
    obtain ⟨k, bv, rfl⟩ := hex
    · refine ⟨k, bv, rfl, ?_⟩
      simp only [bind, Option.bind] at h
      split at h
      · rename_i hsg; cases h; refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro h0; subst h0; rfl
        · intro h0; exact BitVec.eq_of_toNat_eq (by simpa using h0)
        · simp only [Bool.not_eq_true'] at hsg; simp [valIntNum, hsg]
      · split at h
        · rename_i hsg hnn; cases h; refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro h0; subst h0; simp
          · intro h0
            have : bv.toInt = 0 := by omega
            exact BitVec.eq_of_toInt_eq (by simpa using this)
          · simp only [Bool.not_eq_true', Bool.not_eq_false] at hsg; simp [valIntNum, hsg]; omega
        · cases h

theorem vcBinary_ptr_ne_ptr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o1 o2 : Int64}
    {t1 t2 : CTy} (h1 : t1.isPtr = true) (_h2 : t2.isPtr = true) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if !(b == b && o1 == o2) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .ne (.ptr b o1) t1 (.ptr b o2) t2 K := by
  have hn1 : t1.intKind? = none := by unfold CTy.isPtr CTy.intKind? at *; cases hu : t1.unqual <;> simp [hu] at h1 ⊢
  unfold vcBinary; rw [hn1, h1]
  simp only [vcPtrEqBool?]
  exact hk

theorem gzAvail_off136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide

/-- Normal exit of the copy statement: registers / stack slot / OS unchanged; the `in` buffer
`[0, avail_in)` is concrete and is the only part of the heap changed since the `got` slot was pushed. -/
def gzAvailCopyJ (prog : Prog) (m : Mem) (os : OSState) (gz : BlockId) : BlockId → SymState → Prop := fun bid s =>
  s.regs = [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
      ("state", .ptr gz 0, gzAvailStateTy)] ∧
    s.stack = [("got", bid, .int .u32)] ∧ s.os = os ∧
    ∃ inBid A, readField? prog.tags m (.ptr gz 0) "gz_state" "in" = some (.ptr inBid 0) ∧
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some A ∧
      ∃ (hle : m.nextBlock ≤ bid) (base : UInt64) (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0),
        MemMutRange (allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
          .rw .stack base (fun _ => .undef) (of_eq_true (decl_sz_int _ _)) (of_eq_true (decl_al_int _ _)) hba)
          s.mem inBid 0 A ∧ CursorBuf s.mem inBid 0 A A

theorem gzAvail_copyStmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId}
    (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0]) :
    ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
      (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
      (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32))),
      (∀ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e → e = 0 ∨ e = -5) →
      readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid) with normal := gzAvailCopyJ prog m os gz bid }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
            ("state", .ptr gz 0, gzAvailStateTy)],
          stack := [("got", bid, .int .u32)],
          mem := allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
            .rw .stack base (fun _ => .undef) hsz hal hba,
          os := os }
        ((gzAvailInnerList strict).headD .nop) := by
  intro bid hle base hba hsz hal _ _
  obtain ⟨gw, sz, hargs, hstep, hszf, hszpos, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  have hinv0 := hstep.2.1
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszf] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hstep.2.2.1] at f1; cases f1; rfl
  obtain ⟨_, inBid, _, _, inBlk, _, hinw, _, _, hin_m, hin_k, hin_p, hin_sz, _, hin_f, _, _, _, _, _, _, _, _, _, _,
    ⟨nextIn, availIn, hni_f, havi_f, hni_ok⟩, _⟩ := hread ⟨hszpos, hm7⟩
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := hgz_blk
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hagz := allocAt_blocks_ne m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba hgzne
  obtain ⟨kA, bvA, hrA, hbvA, hvalA⟩ := gzAvail_readNatField_int havi_f
  have hrA1 : readField? prog.tags (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba)
      (.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s" "avail_in" =
      some (.int kA bvA) := by
    rw [gzAvail_off136, readField?_congr_block prog.tags hagz]; exact hrA
  dsimp only [gzAvailInnerList, gzAvailRefillBlock, gzAvailBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzAvailCfg, gzreadTU_fn_gz_avail]
  simp only [List.drop, List.headD, List.contains, List.elem, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_ifStmt_none_mk]
  have hA32 : availIn < 2 ^ 32 :=
    readNatField?_u32_lt (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl havi_f
  have hinne : inBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hin_m; cases hin_m
  have hin1 := (allocAt_blocks_ne m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba hinne).trans hin_m
  have hsize_lt := inBlk.sizeLt
  have hlim : ptrDiffLimit = 2 ^ 63 := rfl
  rw [hlim] at hsize_lt
  have hJ0 : ∀ (mm : Mem), (∃ blk', mm.blocks inBid = some blk' ∧ blk'.perm = .rw ∧ availIn ≤ blk'.size ∧
        ∀ i, i < availIn → ∃ u : UInt8, blk'.bytes i = .byte u) →
      MemMutRange (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba) mm inBid 0 availIn →
      gzAvailCopyJ prog m os gw.gzBid bid
        { regs := [("strm", .ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
            ("state", .ptr gw.gzBid 0, gzAvailStateTy)], stack := [("got", bid, .int .u32)], mem := mm, os := os } := by
    intro mm ⟨blk', hb', hp', hsz', hby⟩ hmut
    exact ⟨rfl, rfl, rfl, inBid, availIn, hin_f, havi_f, hle, base, hba, hmut,
      blk', hb', hp', Nat.zero_le _, Nat.le_refl _, hsz', fun i _ hi => hby i hi⟩
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzAvailStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gw.gzBid) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int kA bvA)
    (zStreamLayoutOK_of_init h) rfl (hrf := hrA1) (hk := ?_)
  by_cases hA0 : availIn = 0
  · refine vcBranch_int_eq_zero (hbvA.mpr hA0) ?_
    subst hA0
    exact hJ0 _ ⟨inBlk, hin1, hin_p, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      (MemMutRange.refl _ _ _ _)
  refine vcBranch_int_ne_zero (fun h0 => hA0 (hbvA.mp h0)) ?_
  rcases hni_ok with ⟨h0, _⟩ | ⟨o, hno, hoA, hobytes⟩
  · exact absurd h0 hA0
  subst hno
  rw [vcStmtGen_block_cons_mk]
  have hin_f1 : readField? prog.tags (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba)
      (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0) := by
    rw [readField?_congr_block prog.tags hagz]; exact hin_f
  have hpath1 : readField? prog.tags (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba)
      (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
    rw [readField?_congr_block prog.tags hagz]; exact hpath_f
  have hsat := (gzState_to_structAt_empty h ⟨gzb, hagz.trans hgzb, hgzk, hgzp, hgzs, hgza⟩ hpath1).withField
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (readVal_of_readField?_schema (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) hin_f1)
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  gz_read h, hsat, "in"
  dsimp only
  rw [vcCast_ptr]
  have hpc1 : vcPureCast? ((CTy.int IntKind.u8).ptr).stripConst (Val.ptr inBid 0) = some (Val.ptr inBid 0) := rfl
  rw [hpc1]
  dsimp only
  refine ⟨of_eq_true (decl_sz_ptr _ _), of_eq_true (decl_al_ptr _ _), rfl, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]; intro off' hoff'; subst hoff'
  simp only [vcDeclList_nil_mk]
  have hni1 : readField? prog.tags (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba)
      (.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s" "next_in" =
      some (.ptr inBid (Int64.ofNat o)) := by
    rw [gzAvail_off136, readField?_congr_block prog.tags hagz]; exact hni_f
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "next_in") (stTag := "z_stream_s")
    (pty := gzAvailStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gw.gzBid) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .ptr inBid (Int64.ofNat o))
    (zStreamLayoutOK_of_init h) rfl (hrf := hni1) (hk := ?_)
  dsimp only
  rw [vcCast_ptr]
  have hpc2 : vcPureCast? ((CTy.int IntKind.u8).const_.ptr).stripConst (Val.ptr inBid (Int64.ofNat o)) =
      some (Val.ptr inBid (Int64.ofNat o)) := rfl
  rw [hpc2]
  dsimp only
  refine ⟨of_eq_true (decl_sz_ptr _ _), of_eq_true (decl_al_ptr _ _), rfl, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]; intro qoff hqoff; subst hqoff
  simp only [vcDeclList_nil_mk]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  vc_unfold_to_loop
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcBinary_ptr_ne_ptr rfl rfl ?_
  have hosz : o + availIn ≤ inBlk.size := Nat.le_trans hoA hin_sz
  by_cases ho0 : o = 0
  · subst ho0
    have hbt : (!(inBid == inBid && Int64.ofNat 0 == (0 : Int64))) = false := by simp
    rw [hbt]
    refine vcBranch_int_eq_zero rfl ?_
    simp only [symState_exitBlock_mk, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
      List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact hJ0 _ ⟨inBlk, hin1, hin_p, by omega, fun i hi => by simpa using hobytes i hi⟩ (MemMutRange.refl _ _ _ _)
  have hne : Int64.ofNat o ≠ 0 := fun he => ho0 (by
    have := int64_ofNat_toInt_toNat (n := o) (by omega); rw [he] at this; simpa using this.symm)
  have hbt' : (!(inBid == inBid && Int64.ofNat o == (0 : Int64))) = true := by simp [hne]
  rw [hbt']
  refine vcBranch_int_ne_zero (by decide) ?_
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzAvailStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gw.gzBid) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int kA bvA)
    (zStreamLayoutOK_of_init h) rfl (hrf := hrA1) (hk := ?_)
  dsimp only
  refine Zlib.Proof.GzlibCore.vcCast_int (k := .u32) rfl ?_
  rw [hvalA, show Sem.ofIntCast .u32 (availIn : Int) = .int .u32 (BitVec.ofNat IntKind.u32.bits availIn) from by
    simp only [Sem.ofIntCast, BitVec.ofInt_natCast]]
  refine ⟨of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_int]; intro bv' hbv'; subst hbv'
  simp only [vcDeclList_nil_mk]
  rw [vcStmtListGen_singleton_mk]
  have hcb0 : CursorBuf (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba) inBid 0 0 availIn :=
    ⟨inBlk, hin1, hin_p, Nat.le_refl _, Nat.zero_le _, by omega, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hro0 : ROByteBuf (allocAt m bid hle _ _ .rw .stack base (fun _ => .undef) hsz hal hba) inBid o (o + availIn) :=
    ⟨inBlk, hin1, by omega, hosz, fun i hlo hhi => by
      have := hobytes (i - o) (by omega); rwa [show o + (i - o) = i by omega] at this⟩
  refine gzAvail_copy_loop (b := inBid) (A := availIn) (Q := o) hcb0 (by omega) hA32 hro0 (by omega)
    (fun m' hcb' hmut' _ => ?_)
  simp only [symState_exitBlock_mk, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
    List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  obtain ⟨blk', hb', hp', _, _, hcap, hbytes⟩ := hcb'
  exact hJ0 m' ⟨blk', hb', hp', hcap, fun i hi => hbytes i (Nat.zero_le _) hi⟩ hmut'

/-- Remaining VC of the refill block after the copy statement: the `gz_load` call and the two
`strm` updates, from any state satisfying `gzAvailCopyJ`. -/
def GzAvailAfterCopyVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ (bid : BlockId), m.nextBlock ≤ bid →
    (∀ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e → e = 0 ∨ e = -5) →
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some 0 →
    ∀ s', gzAvailCopyJ prog m os gz bid s' →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid)) s' ((gzAvailInnerList strict).drop 1)

theorem gzAvail_blockVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId}
    (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0])
    (HB : GzAvailAfterCopyVC prog strict contracts gEnv m0 os0 m os gz) :
    GzAvailBlockVC prog strict contracts gEnv m0 os0 m os gz :=
  gzAvail_block (gzAvailCopyJ prog m os gz) (gzAvail_copyStmt h hp) HB

end Zlib.Proof
