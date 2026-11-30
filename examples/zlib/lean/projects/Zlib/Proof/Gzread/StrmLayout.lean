import Zlib.Proof.Gzlib.Core

/-! # Field layout of the `z_stream` embedded in `gz_state` (`Zlib.Proof.GzreadStrmLayout`)

`state->strm` lives at offset 136 of `gz_state` (`gzStateSchema`, field `"strm"`, size 112).
Everything is derived from the schema certificates `gzStateSchema` / `zStreamSchema` and
`zStreamLayoutOK_of_init`, generically in the field (`zStreamSchema.field? fld = some fd`), so the
same lemmas serve `next_in`, `avail_in`, `next_out`, `avail_out`, `zalloc`, `zfree`, `opaque`,
`msg` (instantiate `fd` with `gz_schema_field_tac`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Proof.GzlibCore

/-- The `strm` fields touched by `gz_look` / `gz_decomp` / `gz_fetch`. -/
abbrev gzStrmFields : List String :=
  ["next_in", "avail_in", "next_out", "avail_out", "zalloc", "zfree", "opaque", "msg"]

/-- Every `z_stream_s` field lies inside the 112-byte `strm` member. -/
theorem zStreamSchema_field_end {fld : String} {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd) :
    fd.off + fd.sz ≤ 112 := by
  have hall : zStreamSchema.fields.all (fun f => decide (f.off + f.sz ≤ 112)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall fd (StructSchema.field?_mem hf).1)

/-- The `gz_state` member `strm` as a `z_stream_s` structure at offset 136. -/
theorem gzStrm_structAt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {gz : BlockId} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt prog.tags m gz 0 gzStateSchema reqRW vals) :
    StructAt prog.tags m gz 136 zStreamSchema reqRW FieldVals.empty := by
  simpa using gzState_strm_member hs (zStreamLayoutOK_of_init h)

/-- Read-after-anything: a known `strm` field value is what `readVal` returns. -/
theorem gzStrm_read {tags : TypeEnv} {m : Mem} {gz : BlockId} {reqRW : Bool} {vals : FieldVals}
    {fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m gz 136 zStreamSchema reqRW vals) (hf : zStreamSchema.field? fld = some fd)
    (hv : vals fld = some v) :
    Sem.readVal tags m gz (Int64.ofInt ((136 : Int64).toInt + fd.off)) fd.ty = some v :=
  hs.readField hf hv

/-- Writing `state->strm.fld = v`: the write succeeds, the new value reads back, only the field's
bytes change, and the `z_stream_s` view keeps every other known field (frame) and the `gz_state` view (with `strm` forgotten) survive. -/
theorem gzStrm_write {tags : TypeEnv} {m : Mem} {gz : BlockId} {vals : FieldVals}
    {zvals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m gz 0 gzStateSchema true vals)
    (hz : StructAt tags m gz 136 zStreamSchema true zvals) (hf : zStreamSchema.field? fld = some fd)
    (hnc : fd.ty.isConst = false) (ht : ValScalarTyped fd.ty v) :
    ∃ m', Sem.writeVal m gz (Int64.ofInt ((136 : Int64).toInt + fd.off)) fd.ty v = some m' ∧
      StructAt tags m' gz 136 zStreamSchema true (zvals.set fld v) ∧
      StructAt tags m' gz 0 gzStateSchema true (vals.clear "strm") ∧
      MemMutRange m m' gz (136 + fd.off) (136 + fd.off + fd.sz) ∧
      Sem.readVal tags m' gz (Int64.ofInt ((136 : Int64).toInt + fd.off)) fd.ty = some v := by
  obtain ⟨m', hw, hs', hmut⟩ := hz.writeField_some hf hnc ht
  have h136 : (136 : Int64).toInt.toNat = 136 := rfl
  rw [h136] at hmut
  have hend := zStreamSchema_field_end hf
  have hg := hs.of_memMut_field hmut (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by change 0 + 136 ≤ 136 + fd.off; omega) (by change 136 + fd.off + fd.sz ≤ 0 + 136 + 112; omega)
  exact ⟨m', hw, hs', hg, hmut, hs'.readField hf (FieldVals.set_self _ _ _)⟩

/-- `fieldLayout?` of `strm.fld` through the `z_stream` typedef, for any schema field. -/
theorem gzStrm_fieldLayout {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {fld : String} {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd) :
    fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld = some (fd.off, fd.ty) := by
  rw [← fieldLayout?_unqual]
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  rw [← hname]; exact (zStreamLayoutOK_of_init h).fieldLayoutSome fd hmem

/-- VC of `state->strm.fld op= rhs` for any `z_stream_s` field (generalises the `avail_in` lemma). -/
theorem vcExprDiscard_assign_member_arrow_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {op : AssignOp} {r : RegEnv} {stk : Env}
    {m : Mem} {os : OSState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String} {rhs : CExpr}
    {b : BlockId} {fld : String} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} (h : InitLibzAllProps prog gEnv m0 os0)
    (hf : zStreamSchema.field? fld = some fd) (hna : isAggTy fd.ty = false)
    (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy))) (hnmv : x ∉ mv)
    (hrhs : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh rhs
      fun rval rty s2 mv2 mh2 => vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (Int64.toInt 136 + fd.off))
        fd.ty rval rty (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.assign op (.member (.arrow (.var x) "strm") fld) rhs) K := by
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only; rw [gzStrm_fieldLayout h hf]
  have h136 : Int64.ofInt (Int64.toInt 0 + (136 : Nat)) = (136 : Int64) := rfl; rw [h136]
  dsimp only; simp only [hna, Bool.false_eq_true, ↓reduceIte]; exact hrhs

end Zlib.Proof
