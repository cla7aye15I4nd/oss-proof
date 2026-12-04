import Libpsl.Proof.Psl.Accessors
import Libpsl.Proof.InitBuiltin
import Libpsl.Contract

/-! Source VCs for the null and built-in branches of the three count APIs. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Psl

set_option maxRecDepth 2000000

/-- A null context returns `-1` without reading from memory. -/
theorem pslSuffixCount_null_vcFn (prog : Prog) {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_count
      (annotateCStmt {} pslTU_fn_psl_suffix_count.body)
      (fun _ _ args => args = [.null])
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  intro m os args htyped hlen hpre
  cases args with
  | nil => simp [pslTU_fn_psl_suffix_count] at hlen
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp [pslTU_fn_psl_suffix_count] at hlen
    | nil =>
      have harg : arg = .null := by simpa using hpre
      subst arg
      dsimp only [pslTU_fn_psl_suffix_count, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      all_goals
        simp only [bound, addressOf, objectType, Option.getD_none]
        vc_unfold
        all_goals try simp
        all_goals first
          | exact FramePreserved.refl m _
          | exact ⟨by decide, FramePreserved.refl m _⟩
          | decide

/-- The exception counter's null path also reads no memory. -/
theorem pslSuffixExceptionCount_null_vcFn (prog : Prog) {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_exception_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_exception_count
      (annotateCStmt {} pslTU_fn_psl_suffix_exception_count.body)
      (fun _ _ args => args = [.null])
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  intro m os args htyped hlen hpre
  cases args with
  | nil => simp [pslTU_fn_psl_suffix_exception_count] at hlen
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp [pslTU_fn_psl_suffix_exception_count] at hlen
    | nil =>
      have harg : arg = .null := by simpa using hpre
      subst arg
      dsimp only [pslTU_fn_psl_suffix_exception_count, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, fnEntryState,
        fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux,
        List.map]
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      all_goals
        simp only [bound, addressOf, objectType, Option.getD_none]
        vc_unfold
        all_goals try simp
        all_goals first
          | exact FramePreserved.refl m _
          | exact ⟨by decide, FramePreserved.refl m _⟩
          | decide

/-- The wildcard counter's null path also reads no memory. -/
theorem pslSuffixWildcardCount_null_vcFn (prog : Prog) {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_wildcard_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_wildcard_count
      (annotateCStmt {} pslTU_fn_psl_suffix_wildcard_count.body)
      (fun _ _ args => args = [.null])
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  intro m os args htyped hlen hpre
  cases args with
  | nil => simp [pslTU_fn_psl_suffix_wildcard_count] at hlen
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp [pslTU_fn_psl_suffix_wildcard_count] at hlen
    | nil =>
      have harg : arg = .null := by simpa using hpre
      subst arg
      dsimp only [pslTU_fn_psl_suffix_wildcard_count, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
        List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
        List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      all_goals
        simp only [bound, addressOf, objectType, Option.getD_none]
        vc_unfold
        all_goals try simp
        all_goals first
          | exact FramePreserved.refl m _
          | exact ⟨by decide, FramePreserved.refl m _⟩
          | decide

private def i32GlobalReady (prog : Prog) (m : Mem) (fnName sym : String) : Prop :=
  ∃ gb blk n,
    (prog.fnStatics fnName ++ prog.globalEnv).lookup sym = some (gb, .int .i32) ∧
    m.blocks gb = some blk ∧
    Sem.readVal prog.tags m gb 0 (.int .i32) = some (.int .i32 n)

/-- A typed scalar initializer read remains available when its global block is
preserved from the initialized memory. -/
theorem i32GlobalReady_of_blocks_eq {prog : Prog} {m0 m : Mem} {fnName sym : String}
    (ready : i32GlobalReady prog m0 fnName sym)
    (same : ∀ b, m0.blocks b = m.blocks b) :
    i32GlobalReady prog m fnName sym := by
  obtain ⟨gb, blk, n, hgb, hblk, hread⟩ := ready
  refine ⟨gb, blk, n, hgb, same gb ▸ hblk, ?_⟩
  have hreadEq : Sem.readVal prog.tags m0 gb 0 (.int .i32) =
      Sem.readVal prog.tags m gb 0 (.int .i32) := by
    unfold Sem.readVal Mem.readBytes
    rw [same gb]
  rw [← hreadEq]
  exact hread

/-- Counter readiness survives a public-call history because the counter's own
private static scalar block is outside caller write/free authority. -/
theorem i32GlobalReady_of_protectedBlockKept {prog : Prog} {m0 m : Mem}
    {fnName sym : String} {Protected : BlockId → Prop}
    (ready : i32GlobalReady prog m0 fnName sym)
    (privateBlock : ∀ b,
      (prog.fnStatics fnName ++ prog.globalEnv).lookup sym = some (b, .int .i32) →
        Protected b)
    (kept : ∀ b blk, Protected b → m0.blocks b = some blk → m.blocks b = some blk) :
    i32GlobalReady prog m fnName sym := by
  obtain ⟨gb, blk, n, hgb, hblk, hread⟩ := ready
  have hblk' := kept gb blk (privateBlock gb hgb) hblk
  refine ⟨gb, blk, n, hgb, hblk', ?_⟩
  have hreadEq : Sem.readVal prog.tags m0 gb 0 (.int .i32) =
      Sem.readVal prog.tags m gb 0 (.int .i32) := by
    unfold Sem.readVal Mem.readBytes
    rw [hblk, hblk']
  rw [← hreadEq]
  exact hread

private theorem readVal_i32_shape {tags : TypeEnv} {m : Mem} {b : BlockId}
    {off : Int64} {v : Val}
    (h : Sem.readVal tags m b off (.int .i32) = some v) :
    ∃ bv, v = .int .i32 bv := by
  cases hblk : m.blocks b with
  | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk] at h
  | some blk =>
    cases halign : Mem.isAligned blk off IntKind.i32.align with
    | false =>
      simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, guard] at h
      have hfail : (failure : Option Unit) = none := rfl
      rw [hfail] at h
      simp at h
    | true =>
      cases hbytes : m.readBytes b off IntKind.i32.bytes with
      | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes] at h
      | some bytes =>
        cases hdecode : Mem.decodeInt IntKind.i32 bytes with
        | none => simp [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes, hdecode] at h
        | some decoded =>
          have h' : some (.int .i32 decoded) = some v := by
            simpa [Sem.readVal, CTy.unqual, CTy.intKind?, hblk, halign, hbytes, hdecode] using h
          exact ⟨decoded, (Option.some.inj h').symm⟩

private theorem readVal_ptr_shape {tags : TypeEnv} {m : Mem} {b : BlockId}
    {off : Int64} {v : Val}
    (h : Sem.readVal tags m b off ((CTy.int .u8).ptr) = some v) :
    v = .null ∨ ∃ pb poff, v = .ptr pb poff := by
  cases hblk : m.blocks b with
  | none => simp [Sem.readVal, CTy.unqual, hblk] at h
  | some blk =>
    cases halign : Mem.isAligned blk off 8 with
    | false =>
      simp [Sem.readVal, CTy.unqual, hblk, halign, guard] at h
      have hfail : (failure : Option Unit) = none := rfl
      rw [hfail] at h
      simp at h
    | true =>
      cases hbytes : m.readBytes b off 8 with
      | none => simp [Sem.readVal, CTy.unqual, hblk, hbytes] at h
      | some bytes =>
        cases hdecode : Mem.decodePtr bytes with
        | none => simp [Sem.readVal, CTy.unqual, hblk, hbytes, hdecode] at h
        | some decoded =>
          cases decoded with
          | null =>
            have h' : some Val.null = some v := by
              simpa [Sem.readVal, CTy.unqual, hblk, halign, hbytes, hdecode] using h
            exact Or.inl (Option.some.inj h').symm
          | ptr pb poff =>
            have h' : some (Val.ptr pb poff) = some v := by
              simpa [Sem.readVal, CTy.unqual, hblk, halign, hbytes, hdecode] using h
            exact Or.inr ⟨pb, poff, (Option.some.inj h').symm⟩
          | fnPtr f =>
            have hn : Sem.readVal tags m b off ((CTy.int .u8).ptr) = none := by
              simp [Sem.readVal, CTy.unqual, hblk, hbytes, hdecode]
            rw [hn] at h
            simp at h

private theorem pslCtxLayoutFacts :
    fieldLayout? (Sem.progOfTUs Libpsl.allFiles).tags Libpsl.Contract.ctxTy "dafsa" =
      some (8, (CTy.int .u8).ptr) ∧
    fieldLayout? (Sem.progOfTUs Libpsl.allFiles).tags Libpsl.Contract.ctxTy "nsuffixes" =
      some (24, CTy.int .i32) ∧
    fieldLayout? (Sem.progOfTUs Libpsl.allFiles).tags Libpsl.Contract.ctxTy "nexceptions" =
      some (28, CTy.int .i32) ∧
    fieldLayout? (Sem.progOfTUs Libpsl.allFiles).tags Libpsl.Contract.ctxTy "nwildcards" =
      some (32, CTy.int .i32) ∧
    sizeofTy (Sem.progOfTUs Libpsl.allFiles).tags Libpsl.Contract.ctxTy = 40 := by
  simp [fieldLayout?, findStructField, C99.memberBit, C99.alignUp,
    sizeofTy, alignofTy, sizeofAux, alignofAux, sizeofStructFields,
    CTy.bitWidth?, CTy.unqual, Libpsl.Contract.ctxTy, Sem.progOfTUs, Sem.progOfScopedTUs,
    collectTagEnv, Libpsl.allFiles, Libpsl.lookupFiles, Libpsl.Psl.pslTU,
    Libpsl.Psl.libcABI, Libpsl.Lookup.lookupTU, List.lookup,
    Machine.IntKind.bits, Machine.IntKind.bytes, Machine.IntKind.align]

private theorem pslCtxLayoutFacts_of_tags {tags : TypeEnv}
    (htags : tags = (Sem.progOfTUs Libpsl.allFiles).tags) :
    fieldLayout? tags Libpsl.Contract.ctxTy "dafsa" =
      some (8, (CTy.int .u8).ptr) ∧
    fieldLayout? tags Libpsl.Contract.ctxTy "nsuffixes" =
      some (24, CTy.int .i32) ∧
    fieldLayout? tags Libpsl.Contract.ctxTy "nexceptions" =
      some (28, CTy.int .i32) ∧
    fieldLayout? tags Libpsl.Contract.ctxTy "nwildcards" =
      some (32, CTy.int .i32) ∧
    sizeofTy tags Libpsl.Contract.ctxTy = 40 := by
  rw [htags]
  exact pslCtxLayoutFacts

/-- The built-in branch of the suffix count reads its initialized counter global only. -/
theorem pslSuffixCount_builtin_vcFn (prog : Prog) {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_count
      (annotateCStmt {} pslTU_fn_psl_suffix_count.body)
      (fun m _ args =>
        args = [.ptr b 0] ∧ i32GlobalReady prog m "psl_suffix_count" "_psl_nsuffixes")
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  intro m os args htyped hlen ⟨hargs, hcounter⟩
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr b 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_count, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp [addressOf, objectType]
        obtain ⟨gb, blk, n, hgb, hblk, hread⟩ := hcounter
        vc_unfold
        have hbits : IntKind.i32.bits ≠ 0 := by decide
        simp [hbits, vcVarCont, hgb, hblk, hread, vcReadBaseVar, bindingFn?, vcReadHeapPlace, vcCast,
          vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
        constructor
        · rfl
        · constructor
          · exact ⟨BitVec.ofInt IntKind.i32.bits
              (if IntKind.i32.signed = true then n.toInt else (n.toNat : Int)), rfl⟩
          · exact FramePreserved.refl m _

/-- The built-in branch of the exception count reads its initialized counter global only. -/
theorem pslSuffixExceptionCount_builtin_vcFn (prog : Prog) {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_exception_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_exception_count
      (annotateCStmt {} pslTU_fn_psl_suffix_exception_count.body)
      (fun m _ args =>
        args = [.ptr b 0] ∧ i32GlobalReady prog m "psl_suffix_exception_count" "_psl_nexceptions")
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  intro m os args htyped hlen ⟨hargs, hcounter⟩
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr b 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_exception_count, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
        List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, List.zip, List.zipWith, List.reverse,
        List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp [addressOf, objectType]
        obtain ⟨gb, blk, n, hgb, hblk, hread⟩ := hcounter
        vc_unfold
        have hbits : IntKind.i32.bits ≠ 0 := by decide
        simp [hbits, vcVarCont, hgb, hblk, hread, vcReadBaseVar, bindingFn?, vcReadHeapPlace, vcCast,
          vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
        constructor
        · rfl
        · constructor
          · exact ⟨BitVec.ofInt IntKind.i32.bits
              (if IntKind.i32.signed = true then n.toInt else (n.toNat : Int)), rfl⟩
          · exact FramePreserved.refl m _

/-- The built-in branch of the wildcard count reads its initialized counter global only. -/
theorem pslSuffixWildcardCount_builtin_vcFn (prog : Prog) {ext : ExtHandler} {b : BlockId} {ty : CTy}
    (bound : (prog.fnStatics "psl_suffix_wildcard_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_wildcard_count
      (annotateCStmt {} pslTU_fn_psl_suffix_wildcard_count.body)
      (fun m _ args =>
        args = [.ptr b 0] ∧ i32GlobalReady prog m "psl_suffix_wildcard_count" "_psl_nwildcards")
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  intro m os args htyped hlen ⟨hargs, hcounter⟩
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr b 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_wildcard_count, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
        List.length_cons, List.length_nil, List.take_succ_cons,
        List.take_zero, List.zip, List.zipWith, List.reverse,
        List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp [addressOf, objectType]
        obtain ⟨gb, blk, n, hgb, hblk, hread⟩ := hcounter
        vc_unfold
        have hbits : IntKind.i32.bits ≠ 0 := by decide
        simp [hbits, vcVarCont, hgb, hblk, hread, vcReadBaseVar, bindingFn?, vcReadHeapPlace, vcCast,
          vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
        constructor
        · rfl
        · constructor
          · exact ⟨BitVec.ofInt IntKind.i32.bits
              (if IntKind.i32.signed = true then n.toInt else (n.toNat : Int)), rfl⟩
          · exact FramePreserved.refl m _

/-- The loaded suffix-count path reads the initialized context's `nsuffixes` field. -/
theorem pslSuffixCount_loaded_vcFn (prog : Prog) {ext : ExtHandler} {builtinBid : BlockId} {ty : CTy}
    (htags : prog.tags = (Sem.progOfTUs Libpsl.allFiles).tags)
    (bound : (prog.fnStatics "psl_suffix_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (builtinBid, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_count
      (annotateCStmt {} pslTU_fn_psl_suffix_count.body)
      (fun m _ args =>
        ∃ cb, args = [.ptr cb 0] ∧ cb ≠ builtinBid ∧
          Libpsl.Contract.loadedContextValid prog.tags m (.ptr cb 0))
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  obtain ⟨hDafsaLayout, hCountLayout, _, _, hCtxSize⟩ :=
    pslCtxLayoutFacts_of_tags htags
  intro m os args htyped hlen hpre
  obtain ⟨cb, hargs, hneq, hctx⟩ := hpre
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr cb 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_count, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp [addressOf, objectType, vcBinary_ptr_ptr_eq, vcBranch_int, CTy.isPtr, CTy.unqual, hneq]
        vc_unfold
        rw [vcVarCont_some]
        simp [vcBranch, vcTruthy]
        constructor
        · simp [isScalarPlaceTy, CTy.unqual]
        · vc_unfold
          rw [vcVarCont_some]
          constructor
          · simp [isScalarPlaceTy, CTy.unqual]
          · constructor
            · simp
            · constructor
              · simp
              · obtain ⟨hobj, cb', hp, dafsa, suffixes, hdafsa, hsuf,
                    hns, hne, hnw, hrest⟩ := hctx
                have hcb : cb' = cb := by
                  have ht : cb = cb' := by injection hp
                  exact ht.symm
                subst cb'
                have hreadD : Sem.readVal prog.tags m cb (Int64.ofInt 8)
                    ((CTy.int .u8).ptr) = some dafsa := by
                  simpa [Contract.field?, hDafsaLayout] using hdafsa
                have hDafsaLayoutE : fieldLayout? prog.tags
                    ((CTy.typedef "psl_ctx_t" (.structTy "psl_ctx_st")).const_)
                    "dafsa" = some (8, (CTy.int .u8).ptr) := by
                  unfold fieldLayout? at hDafsaLayout ⊢
                  simp only [Contract.ctxTy, CTy.unqual] at hDafsaLayout ⊢
                  exact hDafsaLayout
                simp only [CTy.decay, CTy.unqual]
                rw [hDafsaLayoutE]
                constructor
                · simp [CTy.unqual]
                · constructor
                  · cases hblk : m.blocks cb with
                    | none =>
                      simp [Sem.readVal, CTy.unqual, hblk] at hreadD
                    | some blk => exact ⟨blk, rfl⟩
                  · constructor
                    · simp
                    · have hreadD' : Sem.readVal prog.tags m cb
                          (Int64.ofInt (Int64.toInt 0 + (8 : Nat)))
                          ((CTy.int .u8).ptr) = some dafsa := by
                        simpa using hreadD
                      rw [hreadD']
                      cases dafsa with
                      | null =>
                        simp [vcBranch, vcTruthy]
                        obtain ⟨count, hcount⟩ := hns
                        simp [Contract.natField?, Contract.field?, hCountLayout] at hcount
                        vc_unfold
                        rw [vcVarCont_some]
                        constructor
                        · simp [isScalarPlaceTy, CTy.unqual]
                        · constructor
                          · simp
                          · constructor
                            · simp
                            · have hCountLayoutE : fieldLayout? prog.tags
                                  ((CTy.typedef "psl_ctx_t" (.structTy "psl_ctx_st")).const_)
                                  "nsuffixes" = some (24, CTy.int .i32) := by
                                unfold fieldLayout? at hCountLayout ⊢
                                simp only [Contract.ctxTy, CTy.unqual] at hCountLayout ⊢
                                exact hCountLayout
                              simp only [CTy.decay, CTy.unqual]
                              rw [hCountLayoutE]
                              cases hreadN : Sem.readVal prog.tags m cb 24
                                  (.int .i32) with
                              | none =>
                                simp [hreadN] at hcount
                              | some value =>
                                obtain ⟨bv, hv⟩ := readVal_i32_shape hreadN
                                subst value
                                constructor
                                · simp [CTy.unqual]
                                · constructor
                                  · obtain ⟨b, blk, hptr, hblk, _, _, _⟩ := hobj
                                    have hb : cb = b := by injection hptr
                                    subst b
                                    exact ⟨blk, hblk⟩
                                  · constructor
                                    · simp
                                    · simp [hreadN, vcCast, vcPureCast?, CTy.unqual,
                                        CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
                                        valIntNum]
                                      all_goals exact FramePreserved.refl m _
                      | ptr db off =>
                        simp [vcBranch, vcTruthy]
                        vc_unfold
                        all_goals
                          simp
                          all_goals first
                            | exact FramePreserved.refl m _
                            | exact ⟨by decide, FramePreserved.refl m _⟩
                            | decide
                      | fnPtr f =>
                        simp [vcBranch, vcTruthy]
                        vc_unfold
                        all_goals
                          simp
                          all_goals first
                            | exact FramePreserved.refl m _
                            | exact ⟨by decide, FramePreserved.refl m _⟩
                            | decide
                      | «int» k v | undef | vaList _ | «void» =>
                        have hshape := readVal_ptr_shape hreadD
                        rcases hshape with hnull | ⟨db, doff, hptr⟩ <;> simp_all

private def countBodyPost (m : Mem) (os : OSState) (_args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os

private def countBodyInputPre (prog : Prog) (m : Mem) (builtinBid : BlockId)
    (fnName counterName : String) (args : List Val) : Prop :=
  args = [.null] ∨
    (args = [.ptr builtinBid 0] ∧ i32GlobalReady prog m fnName counterName) ∨
    (∃ cb, args = [.ptr cb 0] ∧ cb ≠ builtinBid ∧
      Libpsl.Contract.loadedContextValid prog.tags m (.ptr cb 0))

private theorem countBodyInputPre_of_context {prog : Prog} {m : Mem}
    {view : Libpsl.Contract.ApiView} {builtinBid : BlockId} {args : List Val}
    {fnName counterName : String}
    (viewBuiltin : ∀ b, view.builtin b ↔ b = builtinBid)
    (arg : Val) (hargs : args = [arg])
    (hcontext : arg = .null ∨ Libpsl.Contract.contextValid prog.tags view m arg)
    (ready : i32GlobalReady prog m fnName counterName) :
    countBodyInputPre prog m builtinBid fnName counterName args := by
  rcases hcontext with hnull | hvalid
  · exact Or.inl (by simp [hargs, hnull])
  · rcases hvalid with hbuiltin | hloaded
    · rcases hbuiltin with ⟨b, hptr, hmember⟩
      have hb : b = builtinBid := (viewBuiltin b).mp hmember
      subst b
      exact Or.inr (Or.inl ⟨by simp [hargs, hptr], ready⟩)
    · rcases hloaded with ⟨hobj, cb, hptr, hrest⟩
      by_cases hb : cb = builtinBid
      · subst cb
        exact Or.inr (Or.inl ⟨by simp [hargs, hptr], ready⟩)
      · have hloaded' : Libpsl.Contract.loadedContextValid prog.tags m (.ptr cb 0) := by
          rw [← hptr]
          exact ⟨hobj, cb, hptr, hrest⟩
        exact Or.inr (Or.inr ⟨cb, by simp [hargs, hptr], hb, hloaded'⟩)

private theorem apiCallSafe_of_countVc {prog : Prog} {gEnv : Env} {ext : ExtHandler}
    {view : Libpsl.Contract.ApiView} {m : Mem} {c : FnContract Libpsl.Contract.ApiView}
    {fn : FnDef} {ann : AnnStmt} {pre : Mem → OSState → List Val → Prop}
    (hname : c.fnName = fn.name)
    (hparamTys : c.paramTys = fn.params.map (·.ty))
    (hretTy : fn.retTy = .int .i32)
    (hnonva : fn.variadic = false)
    (hfn : prog.fns fn.name = some fn)
    (hproto : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (herase : ann.erase = fn.body)
    (hvc : vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext)
      fn ann pre (countBodyPost · · ·))
    (hpre : ∀ os args, c.pre prog.tags (fun _ => False) view m args →
      ArgsWellTyped c.paramTys args → pre m os args)
    (hcontractPost : ∀ args bv m', ArgsWellTyped c.paramTys args →
      c.post prog.tags (fun _ => False) view m args (.int .i32 bv) m' view) :
    ApiCallSafeAt prog gEnv ext view m c := by
  intro os args s0 herrno hrequires htyped hcall
  have htyped' : ArgsWellTyped (fn.params.map (·.ty)) args := by
    simpa [hparamTys] using htyped
  have hlen : args.length = fn.params.length := by
    simpa [List.length_map] using htyped'.1
  have hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2 := by
    apply paramsScalarTyped_of_valHasCTy hsc
    intro ty v hmem
    exact (htyped'.2 ty v) (by simpa [List.zip_map_left] using hmem)
  have hw : WPTerm prog strictPointerConfig ext
      (fun rv m' os' => countBodyPost m os args rv m' os') s0 := by
    apply WPTerm.callState_of_vcFn (fn := fn) hfn hproto hnonva herase hsc
    · right
      constructor
      · rw [hretTy]
        rfl
      · intro _ _ _ rv _ _ hpost
        rcases hpost with ⟨bv, rfl, _, _⟩
        rw [hretTy]
        exact ⟨bv, rfl⟩
    · intro m0 os0 args0 rv m1 m2 os' hnext hblocks hpost
      rcases hpost with ⟨bv, hrv, hframe, hos⟩
      exact ⟨bv, hrv, FramePreserved.of_blocks_eq hblocks hframe, hos⟩
    · exact hvc
    · exact hlen
    · exact hvt
    · exact hpre os args hrequires htyped
    · simpa [hname] using hcall
  refine ⟨hw.safe, ?_⟩
  intro rv m' os' hrun
  obtain ⟨bv, rfl, hframe, rfl⟩ := hw.post hrun
  refine ⟨herrno, hcontractPost args bv m' htyped, ?_⟩
  exact FramePreserved.mono (fun _ h => False.elim h) hframe

/-- Source bodies and the API contracts compose once the caller-state precondition
has been split into the null, built-in, and live loaded-context cases. -/
private theorem pslSuffixCount_vcFn_of_branches (prog : Prog) {ext : ExtHandler}
    {builtinBid : BlockId} {ty : CTy}
    (htags : prog.tags = (Sem.progOfTUs Libpsl.allFiles).tags)
    (bound : (prog.fnStatics "psl_suffix_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (builtinBid, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext)
      pslTU_fn_psl_suffix_count (annotateCStmt {} pslTU_fn_psl_suffix_count.body)
      (fun m _ args => countBodyInputPre prog m builtinBid "psl_suffix_count"
        "_psl_nsuffixes" args)
      (countBodyPost · · ·) := by
  intro m os args htyped hlen hpre
  rcases hpre with hnull | ⟨hbuiltin, hready⟩ | ⟨cb, hloadedArgs, hneq, hloaded⟩
  · exact pslSuffixCount_null_vcFn (prog := prog) (ext := ext) bound objectType m os args
      htyped hlen hnull
  · exact pslSuffixCount_builtin_vcFn (prog := prog) (ext := ext) bound objectType m os args
      htyped hlen ⟨hbuiltin, hready⟩
  · exact pslSuffixCount_loaded_vcFn (prog := prog) (ext := ext) htags bound objectType m os args
      htyped hlen ⟨cb, hloadedArgs, hneq, hloaded⟩

/-- Public suffix-count safety, with the typed initializer read exposed as an
intermediate fact so it composes with the initialization and caller-history proofs. -/
theorem psl_suffix_count_api_safe_of_ready {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (ready : i32GlobalReady prog m "psl_suffix_count" "_psl_nsuffixes") :
    ApiCallSafeAt prog gEnv ext view m psl_suffix_count_contract := by
  obtain ⟨builtinBid, bty, _, hbind, _, _, _, _, hviewBuiltin, _, _⟩ := viewBound
  have hstatBuiltin := initialized_static_env_empty (name := "psl_builtin") init
  have hstatCount := initialized_static_env_empty (name := "psl_suffix_count") init
  have hglobalBind : prog.globalEnv.lookup "builtin_psl" = some (builtinBid, bty) := by
    simpa [hstatBuiltin] using hbind
  have hbound : (prog.fnStatics "psl_suffix_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (builtinBid, bty) := by
    simpa [hstatCount, List.nil_append] using hglobalBind
  have hprog := VCGen.Call.initProg_progOfTUs init
  have hfn : prog.fns "psl_suffix_count" = some pslTU_fn_psl_suffix_count := by
    rw [hprog.2.1]
    rfl
  have hproto : prog.fnProtos "psl_suffix_count" =
      some (pslTU_fn_psl_suffix_count.retTy,
        pslTU_fn_psl_suffix_count.params.map (·.ty), false) := by
    rw [hprog.2.2.1]
    rfl
  have hsc : ∀ p ∈ pslTU_fn_psl_suffix_count.params, isScalarPlaceTy p.ty = true := by
    simp [pslTU_fn_psl_suffix_count, isScalarPlaceTy, CTy.unqual]
  have hvc := pslSuffixCount_vcFn_of_branches (prog := prog) (ext := ext)
    hprog.1 hbound (initialized_bindingFn_none init _)
  apply apiCallSafe_of_countVc (c := psl_suffix_count_contract)
    (fn := pslTU_fn_psl_suffix_count) (ann := annotateCStmt {} pslTU_fn_psl_suffix_count.body)
    rfl rfl rfl rfl hfn hproto hsc (erase_annotateCStmt {} _) hvc
  · intro _os args hrequires htyped
    have hlen : args.length = 1 := by
      simpa [psl_suffix_count_contract, pslTU_fn_psl_suffix_count] using htyped.1
    cases args with
    | nil => simp at hlen
    | cons arg rest =>
      cases rest with
      | cons b tail => simp at hlen
      | nil =>
        have hcontext : arg = .null ∨
            Libpsl.Contract.contextValid prog.tags view m arg := by
          simpa [psl_suffix_count_contract] using hrequires
        exact countBodyInputPre_of_context hviewBuiltin arg rfl hcontext ready
  · intro args bv m' htyped
    have hlen : args.length = 1 := by
      simpa [psl_suffix_count_contract, pslTU_fn_psl_suffix_count] using htyped.1
    cases args with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp [psl_suffix_count_contract]
      | cons b tail => simp at hlen


/-- The loaded exception path reads the initialized context's `nexceptions` field. -/
theorem pslSuffixExceptionCount_loaded_vcFn (prog : Prog) {ext : ExtHandler} {builtinBid : BlockId} {ty : CTy}
    (htags : prog.tags = (Sem.progOfTUs Libpsl.allFiles).tags)
    (bound : (prog.fnStatics "psl_suffix_exception_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (builtinBid, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_exception_count
      (annotateCStmt {} pslTU_fn_psl_suffix_exception_count.body)
      (fun m _ args =>
        ∃ cb, args = [.ptr cb 0] ∧ cb ≠ builtinBid ∧
          Libpsl.Contract.loadedContextValid prog.tags m (.ptr cb 0))
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  obtain ⟨hDafsaLayout, _, hExceptionLayout, _, hCtxSize⟩ :=
    pslCtxLayoutFacts_of_tags htags
  intro m os args htyped hlen hpre
  obtain ⟨cb, hargs, hneq, hctx⟩ := hpre
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr cb 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_exception_count, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp [addressOf, objectType, vcBinary_ptr_ptr_eq, vcBranch_int, CTy.isPtr, CTy.unqual, hneq]
        vc_unfold
        rw [vcVarCont_some]
        simp [vcBranch, vcTruthy]
        constructor
        · simp [isScalarPlaceTy, CTy.unqual]
        · vc_unfold
          rw [vcVarCont_some]
          constructor
          · simp [isScalarPlaceTy, CTy.unqual]
          · constructor
            · simp
            · constructor
              · simp
              · obtain ⟨hobj, cb', hp, dafsa, suffixes, hdafsa, hsuf,
                    _, hException, hnw, hrest⟩ := hctx
                have hcb : cb' = cb := by
                  have ht : cb = cb' := by injection hp
                  exact ht.symm
                subst cb'
                have hreadD : Sem.readVal prog.tags m cb (Int64.ofInt 8)
                    ((CTy.int .u8).ptr) = some dafsa := by
                  simpa [Contract.field?, hDafsaLayout] using hdafsa
                have hDafsaLayoutE : fieldLayout? prog.tags
                    ((CTy.typedef "psl_ctx_t" (.structTy "psl_ctx_st")).const_)
                    "dafsa" = some (8, (CTy.int .u8).ptr) := by
                  unfold fieldLayout? at hDafsaLayout ⊢
                  simp only [Contract.ctxTy, CTy.unqual] at hDafsaLayout ⊢
                  exact hDafsaLayout
                simp only [CTy.decay, CTy.unqual]
                rw [hDafsaLayoutE]
                constructor
                · simp [CTy.unqual]
                · constructor
                  · cases hblk : m.blocks cb with
                    | none =>
                      simp [Sem.readVal, CTy.unqual, hblk] at hreadD
                    | some blk => exact ⟨blk, rfl⟩
                  · constructor
                    · simp
                    · have hreadD' : Sem.readVal prog.tags m cb
                          (Int64.ofInt (Int64.toInt 0 + (8 : Nat)))
                          ((CTy.int .u8).ptr) = some dafsa := by
                        simpa using hreadD
                      rw [hreadD']
                      cases dafsa with
                      | null =>
                        simp [vcBranch, vcTruthy]
                        obtain ⟨count, hcount⟩ := hException
                        simp [Contract.natField?, Contract.field?, hExceptionLayout] at hcount
                        vc_unfold
                        rw [vcVarCont_some]
                        constructor
                        · simp [isScalarPlaceTy, CTy.unqual]
                        · constructor
                          · simp
                          · constructor
                            · simp
                            · have hExceptionLayoutE : fieldLayout? prog.tags
                                  ((CTy.typedef "psl_ctx_t" (.structTy "psl_ctx_st")).const_)
                                  "nexceptions" = some (28, CTy.int .i32) := by
                                unfold fieldLayout? at hExceptionLayout ⊢
                                simp only [Contract.ctxTy, CTy.unqual] at hExceptionLayout ⊢
                                exact hExceptionLayout
                              simp only [CTy.decay, CTy.unqual]
                              rw [hExceptionLayoutE]
                              cases hreadN : Sem.readVal prog.tags m cb 28
                                  (.int .i32) with
                              | none =>
                                simp [hreadN] at hcount
                              | some value =>
                                obtain ⟨bv, hv⟩ := readVal_i32_shape hreadN
                                subst value
                                constructor
                                · simp [CTy.unqual]
                                · constructor
                                  · obtain ⟨b, blk, hptr, hblk, _, _, _⟩ := hobj
                                    have hb : cb = b := by injection hptr
                                    subst b
                                    exact ⟨blk, hblk⟩
                                  · constructor
                                    · simp
                                    · simp [hreadN, vcCast, vcPureCast?, CTy.unqual,
                                        CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
                                        valIntNum]
                                      all_goals exact FramePreserved.refl m _
                      | ptr db off =>
                        simp [vcBranch, vcTruthy]
                        vc_unfold
                        all_goals
                          simp
                          all_goals first
                            | exact FramePreserved.refl m _
                            | exact ⟨by decide, FramePreserved.refl m _⟩
                            | decide
                      | fnPtr f =>
                        simp [vcBranch, vcTruthy]
                        vc_unfold
                        all_goals
                          simp
                          all_goals first
                            | exact FramePreserved.refl m _
                            | exact ⟨by decide, FramePreserved.refl m _⟩
                            | decide
                      | «int» k v | undef | vaList _ | «void» =>
                        have hshape := readVal_ptr_shape hreadD
                        rcases hshape with hnull | ⟨db, doff, hptr⟩ <;> simp_all


/-- The loaded wildcard path reads the initialized context's `nwildcards` field. -/
theorem pslSuffixWildcardCount_loaded_vcFn (prog : Prog) {ext : ExtHandler} {builtinBid : BlockId} {ty : CTy}
    (htags : prog.tags = (Sem.progOfTUs Libpsl.allFiles).tags)
    (bound : (prog.fnStatics "psl_suffix_wildcard_count" ++ prog.globalEnv).lookup "builtin_psl" =
      some (builtinBid, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext) pslTU_fn_psl_suffix_wildcard_count
      (annotateCStmt {} pslTU_fn_psl_suffix_wildcard_count.body)
      (fun m _ args =>
        ∃ cb, args = [.ptr cb 0] ∧ cb ≠ builtinBid ∧
          Libpsl.Contract.loadedContextValid prog.tags m (.ptr cb 0))
      (fun m os _ rv m' os' => ∃ bv, rv = .int .i32 bv ∧ FramePreserved m m' (fun _ => False) ∧ os' = os) := by
  obtain ⟨hDafsaLayout, _, _, hWildcardLayout, hCtxSize⟩ :=
    pslCtxLayoutFacts_of_tags htags
  intro m os args htyped hlen hpre
  obtain ⟨cb, hargs, hneq, hctx⟩ := hpre
  cases args with
  | nil => simp at hargs
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp at hargs
    | nil =>
      have harg : arg = .ptr cb 0 := by simpa using hargs
      subst arg
      dsimp only [pslTU_fn_psl_suffix_wildcard_count, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      vc_unfold
      constructor
      · rfl
      · vc_unfold
        rw [bound]
        simp [addressOf, objectType, vcBinary_ptr_ptr_eq, vcBranch_int, CTy.isPtr, CTy.unqual, hneq]
        vc_unfold
        rw [vcVarCont_some]
        simp [vcBranch, vcTruthy]
        constructor
        · simp [isScalarPlaceTy, CTy.unqual]
        · vc_unfold
          rw [vcVarCont_some]
          constructor
          · simp [isScalarPlaceTy, CTy.unqual]
          · constructor
            · simp
            · constructor
              · simp
              · obtain ⟨hobj, cb', hp, dafsa, suffixes, hdafsa, hsuf,
                    _, hne, hWildcard, hrest⟩ := hctx
                have hcb : cb' = cb := by
                  have ht : cb = cb' := by injection hp
                  exact ht.symm
                subst cb'
                have hreadD : Sem.readVal prog.tags m cb (Int64.ofInt 8)
                    ((CTy.int .u8).ptr) = some dafsa := by
                  simpa [Contract.field?, hDafsaLayout] using hdafsa
                have hDafsaLayoutE : fieldLayout? prog.tags
                    ((CTy.typedef "psl_ctx_t" (.structTy "psl_ctx_st")).const_)
                    "dafsa" = some (8, (CTy.int .u8).ptr) := by
                  unfold fieldLayout? at hDafsaLayout ⊢
                  simp only [Contract.ctxTy, CTy.unqual] at hDafsaLayout ⊢
                  exact hDafsaLayout
                simp only [CTy.decay, CTy.unqual]
                rw [hDafsaLayoutE]
                constructor
                · simp [CTy.unqual]
                · constructor
                  · cases hblk : m.blocks cb with
                    | none =>
                      simp [Sem.readVal, CTy.unqual, hblk] at hreadD
                    | some blk => exact ⟨blk, rfl⟩
                  · constructor
                    · simp
                    · have hreadD' : Sem.readVal prog.tags m cb
                          (Int64.ofInt (Int64.toInt 0 + (8 : Nat)))
                          ((CTy.int .u8).ptr) = some dafsa := by
                        simpa using hreadD
                      rw [hreadD']
                      cases dafsa with
                      | null =>
                        simp [vcBranch, vcTruthy]
                        obtain ⟨count, hcount⟩ := hWildcard
                        simp [Contract.natField?, Contract.field?, hWildcardLayout] at hcount
                        vc_unfold
                        rw [vcVarCont_some]
                        constructor
                        · simp [isScalarPlaceTy, CTy.unqual]
                        · constructor
                          · simp
                          · constructor
                            · simp
                            · have hWildcardLayoutE : fieldLayout? prog.tags
                                  ((CTy.typedef "psl_ctx_t" (.structTy "psl_ctx_st")).const_)
                                  "nwildcards" = some (32, CTy.int .i32) := by
                                unfold fieldLayout? at hWildcardLayout ⊢
                                simp only [Contract.ctxTy, CTy.unqual] at hWildcardLayout ⊢
                                exact hWildcardLayout
                              simp only [CTy.decay, CTy.unqual]
                              rw [hWildcardLayoutE]
                              cases hreadN : Sem.readVal prog.tags m cb 32
                                  (.int .i32) with
                              | none =>
                                simp [hreadN] at hcount
                              | some value =>
                                obtain ⟨bv, hv⟩ := readVal_i32_shape hreadN
                                subst value
                                constructor
                                · simp [CTy.unqual]
                                · constructor
                                  · obtain ⟨b, blk, hptr, hblk, _, _, _⟩ := hobj
                                    have hb : cb = b := by injection hptr
                                    subst b
                                    exact ⟨blk, hblk⟩
                                  · constructor
                                    · simp
                                    · simp [hreadN, vcCast, vcPureCast?, CTy.unqual,
                                        CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
                                        valIntNum]
                                      all_goals exact FramePreserved.refl m _
                      | ptr db off =>
                        simp [vcBranch, vcTruthy]
                        vc_unfold
                        all_goals
                          simp
                          all_goals first
                            | exact FramePreserved.refl m _
                            | exact ⟨by decide, FramePreserved.refl m _⟩
                            | decide
                      | fnPtr f =>
                        simp [vcBranch, vcTruthy]
                        vc_unfold
                        all_goals
                          simp
                          all_goals first
                            | exact FramePreserved.refl m _
                            | exact ⟨by decide, FramePreserved.refl m _⟩
                            | decide
                      | «int» k v | undef | vaList _ | «void» =>
                        have hshape := readVal_ptr_shape hreadD
                        rcases hshape with hnull | ⟨db, doff, hptr⟩ <;> simp_all

private theorem pslSuffixExceptionCount_vcFn_of_branches (prog : Prog) {ext : ExtHandler}
    {builtinBid : BlockId} {ty : CTy}
    (htags : prog.tags = (Sem.progOfTUs Libpsl.allFiles).tags)
    (bound : (prog.fnStatics "psl_suffix_exception_count" ++ prog.globalEnv).lookup
      "builtin_psl" = some (builtinBid, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext)
      pslTU_fn_psl_suffix_exception_count
      (annotateCStmt {} pslTU_fn_psl_suffix_exception_count.body)
      (fun m _ args => countBodyInputPre prog m builtinBid "psl_suffix_exception_count"
        "_psl_nexceptions" args)
      (countBodyPost · · ·) := by
  intro m os args htyped hlen hpre
  rcases hpre with hnull | ⟨hbuiltin, hready⟩ | ⟨cb, hloadedArgs, hneq, hloaded⟩
  · exact pslSuffixExceptionCount_null_vcFn (prog := prog) (ext := ext) bound objectType m os args
      htyped hlen hnull
  · exact pslSuffixExceptionCount_builtin_vcFn (prog := prog) (ext := ext) bound objectType m os args
      htyped hlen ⟨hbuiltin, hready⟩
  · exact pslSuffixExceptionCount_loaded_vcFn (prog := prog) (ext := ext) htags bound objectType m os args
      htyped hlen ⟨cb, hloadedArgs, hneq, hloaded⟩

/-- Public exception-count safety after establishing its initialized counter read and
the contract-to-branch decomposition for the current caller memory. -/
theorem psl_suffix_exception_count_api_safe_of_ready {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (ready : i32GlobalReady prog m "psl_suffix_exception_count" "_psl_nexceptions") :
    ApiCallSafeAt prog gEnv ext view m psl_suffix_exception_count_contract := by
  obtain ⟨builtinBid, bty, _, hbind, _, _, _, _, hviewBuiltin, _, _⟩ := viewBound
  have hstatBuiltin := initialized_static_env_empty (name := "psl_builtin") init
  have hstatCount := initialized_static_env_empty (name := "psl_suffix_exception_count") init
  have hglobalBind : prog.globalEnv.lookup "builtin_psl" = some (builtinBid, bty) := by
    simpa [hstatBuiltin] using hbind
  have hbound : (prog.fnStatics "psl_suffix_exception_count" ++ prog.globalEnv).lookup
      "builtin_psl" = some (builtinBid, bty) := by
    simpa [hstatCount, List.nil_append] using hglobalBind
  have hprog := VCGen.Call.initProg_progOfTUs init
  have hfn : prog.fns "psl_suffix_exception_count" =
      some pslTU_fn_psl_suffix_exception_count := by
    rw [hprog.2.1]
    rfl
  have hproto : prog.fnProtos "psl_suffix_exception_count" =
      some (pslTU_fn_psl_suffix_exception_count.retTy,
        pslTU_fn_psl_suffix_exception_count.params.map (·.ty), false) := by
    rw [hprog.2.2.1]
    rfl
  have hsc : ∀ p ∈ pslTU_fn_psl_suffix_exception_count.params,
      isScalarPlaceTy p.ty = true := by
    simp [pslTU_fn_psl_suffix_exception_count, isScalarPlaceTy, CTy.unqual]
  have hvc := pslSuffixExceptionCount_vcFn_of_branches (prog := prog) (ext := ext)
    hprog.1 hbound (initialized_bindingFn_none init _)
  apply apiCallSafe_of_countVc (c := psl_suffix_exception_count_contract)
    (fn := pslTU_fn_psl_suffix_exception_count)
    (ann := annotateCStmt {} pslTU_fn_psl_suffix_exception_count.body)
    rfl rfl rfl rfl hfn hproto hsc (erase_annotateCStmt {} _) hvc
  · intro _os args hrequires htyped
    have hlen : args.length = 1 := by
      simpa [psl_suffix_exception_count_contract,
        pslTU_fn_psl_suffix_exception_count] using htyped.1
    cases args with
    | nil => simp at hlen
    | cons arg rest =>
      cases rest with
      | cons b tail => simp at hlen
      | nil =>
        have hcontext : arg = .null ∨
            Libpsl.Contract.contextValid prog.tags view m arg := by
          simpa [psl_suffix_exception_count_contract] using hrequires
        exact countBodyInputPre_of_context hviewBuiltin arg rfl hcontext ready
  · intro args bv m' htyped
    have hlen : args.length = 1 := by
      simpa [psl_suffix_exception_count_contract,
        pslTU_fn_psl_suffix_exception_count] using htyped.1
    cases args with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp [psl_suffix_exception_count_contract]
      | cons b tail => simp at hlen

private theorem pslSuffixWildcardCount_vcFn_of_branches (prog : Prog) {ext : ExtHandler}
    {builtinBid : BlockId} {ty : CTy}
    (htags : prog.tags = (Sem.progOfTUs Libpsl.allFiles).tags)
    (bound : (prog.fnStatics "psl_suffix_wildcard_count" ++ prog.globalEnv).lookup
      "builtin_psl" = some (builtinBid, ty))
    (objectType : bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (SpecEnv.empty prog strictPointerConfig ext)
      pslTU_fn_psl_suffix_wildcard_count
      (annotateCStmt {} pslTU_fn_psl_suffix_wildcard_count.body)
      (fun m _ args => countBodyInputPre prog m builtinBid "psl_suffix_wildcard_count"
        "_psl_nwildcards" args)
      (countBodyPost · · ·) := by
  intro m os args htyped hlen hpre
  rcases hpre with hnull | ⟨hbuiltin, hready⟩ | ⟨cb, hloadedArgs, hneq, hloaded⟩
  · exact pslSuffixWildcardCount_null_vcFn (prog := prog) (ext := ext) bound objectType m os args
      htyped hlen hnull
  · exact pslSuffixWildcardCount_builtin_vcFn (prog := prog) (ext := ext) bound objectType m os args
      htyped hlen ⟨hbuiltin, hready⟩
  · exact pslSuffixWildcardCount_loaded_vcFn (prog := prog) (ext := ext) htags bound objectType m os args
      htyped hlen ⟨cb, hloadedArgs, hneq, hloaded⟩

/-- Public wildcard-count safety after establishing its initialized counter read and
the contract-to-branch decomposition for the current caller memory. -/
theorem psl_suffix_wildcard_count_api_safe_of_ready {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {isOpen : Libpsl.External.Stdio.OpenStream} {view : Libpsl.Contract.ApiView}
    {ext : ExtHandler}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (viewBound : ApiViewBound prog m0 os0 isOpen view)
    (ready : i32GlobalReady prog m "psl_suffix_wildcard_count" "_psl_nwildcards") :
    ApiCallSafeAt prog gEnv ext view m psl_suffix_wildcard_count_contract := by
  obtain ⟨builtinBid, bty, _, hbind, _, _, _, _, hviewBuiltin, _, _⟩ := viewBound
  have hstatBuiltin := initialized_static_env_empty (name := "psl_builtin") init
  have hstatCount := initialized_static_env_empty (name := "psl_suffix_wildcard_count") init
  have hglobalBind : prog.globalEnv.lookup "builtin_psl" = some (builtinBid, bty) := by
    simpa [hstatBuiltin] using hbind
  have hbound : (prog.fnStatics "psl_suffix_wildcard_count" ++ prog.globalEnv).lookup
      "builtin_psl" = some (builtinBid, bty) := by
    simpa [hstatCount, List.nil_append] using hglobalBind
  have hprog := VCGen.Call.initProg_progOfTUs init
  have hfn : prog.fns "psl_suffix_wildcard_count" =
      some pslTU_fn_psl_suffix_wildcard_count := by
    rw [hprog.2.1]
    rfl
  have hproto : prog.fnProtos "psl_suffix_wildcard_count" =
      some (pslTU_fn_psl_suffix_wildcard_count.retTy,
        pslTU_fn_psl_suffix_wildcard_count.params.map (·.ty), false) := by
    rw [hprog.2.2.1]
    rfl
  have hsc : ∀ p ∈ pslTU_fn_psl_suffix_wildcard_count.params,
      isScalarPlaceTy p.ty = true := by
    simp [pslTU_fn_psl_suffix_wildcard_count, isScalarPlaceTy, CTy.unqual]
  have hvc := pslSuffixWildcardCount_vcFn_of_branches (prog := prog) (ext := ext)
    hprog.1 hbound (initialized_bindingFn_none init _)
  apply apiCallSafe_of_countVc (c := psl_suffix_wildcard_count_contract)
    (fn := pslTU_fn_psl_suffix_wildcard_count)
    (ann := annotateCStmt {} pslTU_fn_psl_suffix_wildcard_count.body)
    rfl rfl rfl rfl hfn hproto hsc (erase_annotateCStmt {} _) hvc
  · intro _os args hrequires htyped
    have hlen : args.length = 1 := by
      simpa [psl_suffix_wildcard_count_contract,
        pslTU_fn_psl_suffix_wildcard_count] using htyped.1
    cases args with
    | nil => simp at hlen
    | cons arg rest =>
      cases rest with
      | cons b tail => simp at hlen
      | nil =>
        have hcontext : arg = .null ∨
            Libpsl.Contract.contextValid prog.tags view m arg := by
          simpa [psl_suffix_wildcard_count_contract] using hrequires
        exact countBodyInputPre_of_context hviewBuiltin arg rfl hcontext ready
  · intro args bv m' htyped
    have hlen : args.length = 1 := by
      simpa [psl_suffix_wildcard_count_contract,
        pslTU_fn_psl_suffix_wildcard_count] using htyped.1
    cases args with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp [psl_suffix_wildcard_count_contract]
      | cons b tail => simp at hlen

end Libpsl.Proof
