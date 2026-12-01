import Zlib.Proof.Deflate.Api.Bound4

/-!
# `deflateBound_z`, `gzhead` block segment (`Zlib.Proof.DeflateApiBound5`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem vcExprR_s_gzhead_fld {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {s : SymState}
    {stBid hb : BlockId} {hoff : Int64} {vals : FieldVals}
    {fld : String} {n : Nat} {fty : CTy} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem stBid 0 internalStateSchema true vals)
    (hr : s.regs.lookup "s" =
      some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hv : vals "gzhead" = some (.ptr hb hoff))
    (hblk : ∃ blk, s.mem.blocks hb = some blk)
    (hfl : fieldLayout? prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld = some (n, fty))
    (hu : (∃ k, fty.unqual = .int k) ∨ ∃ t, fty.unqual = .ptr t)
    (hrv : Sem.readVal prog.tags s.mem hb (Int64.ofInt (hoff.toInt + (n : Int))) fty = some v)
    (hk : K v fty.decay s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.arrow (.arrow (.var "s") "gzhead") fld) K := by
  unfold vcExprR
  refine vcExprR_arrow_var_structAt hr (by decide) (by decide) rfl rfl hs
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv) ?_
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]; dsimp only
  unfold vcReadHeapPlace
  rcases hu with ⟨k, hu⟩ | ⟨t, hu⟩ <;> rw [hu] <;> dsimp only <;>
    refine ⟨by simp [isNonAggRvalTy, hu], hblk, (fun _ hp => by cases hp), ?_⟩ <;> rw [hrv] <;> exact hk

theorem readVal_int_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {k : IntKind} {v : Val}
    (h : Sem.readVal tags m b off (.int k) = some v) : ∃ bv, v = .int k bv := by
  unfold Sem.readVal at h
  dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind, guard, pure, Pure.pure, failure,
    Alternative.failure] at h
  cases hm : m.blocks b with
  | none => rw [hm] at h; cases h
  | some blk =>
    rw [hm] at h; dsimp only at h
    by_cases ha : Mem.isAligned blk off k.align = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd ha h)] at h; dsimp only at h
      cases hrb : m.readBytes b off k.bytes with
      | none => rw [hrb] at h; cases h
      | some bs =>
        rw [hrb] at h; dsimp only at h
        cases hdec : Mem.decodeInt k bs with
        | none => rw [hdec] at h; cases h
        | some bv => rw [hdec] at h; dsimp only at h; injection h with hval; exact ⟨bv, hval.symm⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)] at h; cases h

macro "vc_conj2" : tactic => `(tactic| repeat (first
  | (apply And.intro (by decide))
  | (apply And.intro (by exact ⟨_, rfl⟩))
  | (apply And.intro (by exact Or.inr ⟨_, _, rfl⟩))
  | (apply And.intro (by exact Or.inl rfl))
  | (apply And.intro (by intro hc; cases hc))))

set_option hygiene false in
macro "gz_hcrc" : tactic => `(tactic| (
  refine vcExprR_s_gzhead_fld hsA rfl (FieldVals.set_self _ _ _) (by exact ⟨_, hblk_m⟩) hfl_crc (Or.inl ⟨_, rfl⟩) (by exact hrv_crc) ?_
  dapi_steps
  vc_br
  all_goals (try vc_conj)
  all_goals (try dapi_steps)
  all_goals (try vc_conj)
  all_goals (try dapi_steps)
  all_goals (exact hk _)))

set_option hygiene false in
macro "gz_comment" : tactic => `(tactic| (
  refine vcExprR_s_gzhead_fld hsA rfl (FieldVals.set_self _ _ _) (by exact ⟨_, hblk_m⟩) hfl_cm (Or.inr ⟨_, rfl⟩) (by exact hrv_cm) ?_
  dapi_steps
  rcases hcp with rfl | ⟨cb, coff, clen, rfl, hcl⟩
  · dapi_steps
    vc_conj2
    try vc_br
    all_goals (try dapi_steps)
    all_goals gz_hcrc
  · dapi_steps
    vc_conj2
    try vc_br
    all_goals (refine bzStrLoop h userExt _ mc os cb coff clen _ fl stl sl dw.stBid sb soff hcl (fun b' off' W' => ?_))
    all_goals (dsimp only [bzStrRegs, bzRegsW]; dapi_steps)
    all_goals gz_hcrc))

set_option hygiene false in
macro "gz_name" : tactic => `(tactic| (
  refine vcExprR_s_gzhead_fld hsA rfl (FieldVals.set_self _ _ _) (by exact ⟨_, hblk_m⟩) hfl_nm (Or.inr ⟨_, rfl⟩) (by exact hrv_nm) ?_
  dapi_steps
  rcases hnp with rfl | ⟨nb, noff, nlen, rfl, hnl⟩
  · dapi_steps
    vc_conj2
    try vc_br
    all_goals (try dapi_steps)
    all_goals gz_comment
  · dapi_steps
    vc_conj2
    try vc_br
    all_goals (refine bzStrLoop h userExt _ mc os nb noff nlen _ fl stl sl dw.stBid sb soff hnl (fun b' off' W' => ?_))
    all_goals (dsimp only [bzStrRegs, bzRegsW]; dapi_steps)
    all_goals gz_comment))

set_option maxHeartbeats 4000000 in
theorem bzGzSeg_proof {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : BzGzSeg h userExt := by
  intro k mc os sb soff dw hd fl stl sl W0 hdw hgz_rf hnn hhd hk
  have hok_h := gzHeaderLayoutOK_of_init h
  rcases hhd with rfl | ⟨⟨hb, hoff, hblk, hpt, hblk_m⟩, ⟨vcrc, hcrc⟩, ⟨ep, hex, hep⟩, ⟨np, hnm, hnp⟩,
    ⟨cp, hcm, hcp⟩⟩
  · exact absurd rfl hnn
  subst hpt
  dsimp only [bzGzBlock, bzGzBlockC, bzSwItems, bzSwitchC, bzBodyList, deflateTU_fn_deflateBound_z, bzCfg,
    annotateCStmtAux, annotateCStmtListAux, bzRegsW]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  dapi_steps
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  vc_conj
  dapi_steps
  have hok_d := internalStateLayoutOK_of_init h
  have hsA := (DeflateStateInvCore.to_structAt_empty h hdw.1).withField (fld := "gzhead")
    (by deflate_schema_field_tac) (by exact readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz_rf)
  have hfl_ex : fieldLayout? prog.tags (.structTy "gz_header_s") "extra" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    hok_h.fieldLayoutSome ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
      (StructSchema.field?_mem (fld := "extra") (by rfl)).1
  have hrv_ex : Sem.readVal prog.tags mc hb (Int64.ofInt (hoff.toInt + ((24 : Nat) : Int)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some ep := by
    have := hex; unfold readField? at this; rw [hfl_ex] at this; simpa [bind, Option.bind] using this
  refine vcExprR_s_gzhead_fld hsA rfl (FieldVals.set_self _ _ _) ⟨_, hblk_m⟩ hfl_ex (Or.inr ⟨_, rfl⟩) hrv_ex ?_
  have hfl_nm : fieldLayout? prog.tags (.structTy "gz_header_s") "name" =
      some (40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    hok_h.fieldLayoutSome ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
      (StructSchema.field?_mem (fld := "name") (by rfl)).1
  have hrv_nm : Sem.readVal prog.tags mc hb (Int64.ofInt (hoff.toInt + ((40 : Nat) : Int)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some np := by
    have := hnm; unfold readField? at this; rw [hfl_nm] at this; simpa [bind, Option.bind] using this
  have hfl_cm : fieldLayout? prog.tags (.structTy "gz_header_s") "comment" =
      some (56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    hok_h.fieldLayoutSome ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
      (StructSchema.field?_mem (fld := "comment") (by rfl)).1
  have hrv_cm : Sem.readVal prog.tags mc hb (Int64.ofInt (hoff.toInt + ((56 : Nat) : Int)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some cp := by
    have := hcm; unfold readField? at this; rw [hfl_cm] at this; simpa [bind, Option.bind] using this
  have hfl_crc : fieldLayout? prog.tags (.structTy "gz_header_s") "hcrc" = some (68, .int .i32) :=
    hok_h.fieldLayoutSome ⟨"hcrc", 68, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "hcrc") (by rfl)).1
  have hrv_crc : Sem.readVal prog.tags mc hb (Int64.ofInt (hoff.toInt + ((68 : Nat) : Int))) (.int .i32) =
      some vcrc := by
    have := hcrc; unfold readField? at this; rw [hfl_crc] at this; simpa [bind, Option.bind] using this
  obtain ⟨cbv, rfl⟩ := readVal_int_shape hrv_crc
  rcases hep with rfl | ⟨eb, eoff, elen, rfl, hel⟩
  · dapi_steps
    vc_br
    all_goals dapi_steps
    gz_name
  · have hfl_el : fieldLayout? prog.tags (.structTy "gz_header_s") "extra_len" =
        some (32, .typedef "uInt" (.int .u32)) :=
      hok_h.fieldLayoutSome ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩
        (StructSchema.field?_mem (fld := "extra_len") (by rfl)).1
    have hel_rf := (InflateAux.readField?_u32_of_readNatField?_schema hok_h rfl
      (by rfl : gzHeaderSchema.field? "extra_len" = some ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩) rfl hel).2
    have hrv_el : Sem.readVal prog.tags mc hb (Int64.ofInt (hoff.toInt + ((32 : Nat) : Int)))
        (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat IntKind.u32.bits elen)) := by
      have := hel_rf; unfold readField? at this; rw [hfl_el] at this; simpa [bind, Option.bind] using this
    dapi_steps
    try vc_br
    refine vcExprR_s_gzhead_fld hsA rfl (FieldVals.set_self _ _ _) ⟨_, hblk_m⟩ hfl_el (Or.inl ⟨_, rfl⟩) hrv_el ?_
    dapi_steps
    vc_conj
    dapi_steps
    vc_conj
    dapi_steps
    gz_name

end Zlib.Proof.DeflateApi
