import Zlib.Proof.Gzread.Rd.Loop.Loop53

/-! # `gz_read` loop, `GZIP` arm (VC part): `state->strm.avail_out = n; state->strm.next_out = (unsigned char *)buf;
err = gz_decomp(state); n = state->x.have; state->x.have = 0;` (`Zlib.Proof.GzreadRdLoop54`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_coerceCallArgs_decomp {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_decomp.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_decomp, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

theorem gzrd_fieldLayout_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {fld : String} {off : Nat} {ty : CTy}
    (hf : fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "z_stream_s") fld = some (off, ty)) :
    fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld = some (off, ty) := by
  rw [← fieldLayout?_unqual, h.base.prog_tags_eq]; exact hf

theorem gzrd_assign_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {op : AssignOp} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {rhs : CExpr} {b : BlockId}
    {off : Nat} {ty : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} (h : InitLibzAllProps prog gEnv m0 os0)
    (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy))) (hnmv : x ∉ mv)
    (hf : fieldLayout? (progOfTUs Zlib.allFiles).tags (.structTy "z_stream_s") fld = some (off, ty))
    (hagg : isAggTy ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh rhs
      fun rval rty s2 mv2 mh2 => vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (Int64.toInt 136 + off))
        ty rval rty (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.assign op (.member (.arrow (.var x) "strm") fld) rhs) K := by
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only; rw [gzrd_fieldLayout_strm h hf]
  have h136 : Int64.ofInt (Int64.toInt 0 + (136 : Nat)) = (136 : Int64) := rfl; rw [h136]
  dsimp only; rw [hagg]; exact hrhs

end Zlib.Proof.GzreadRd
