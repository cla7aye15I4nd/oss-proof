import Zlib.Code.contrib.minizip.«zip.c»
import Zlib.Proof.Deflate.Init.Top

namespace Zlib.Proof.Clients.MiniZip

open C99 Machine
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Resolve both members in the writer's actual translation unit, including the offset
of the enclosing `ci` field in the object allocated by `zipOpen3`. -/
def zipWriterLayout : Option (Nat × Nat × Nat × Nat × Nat) := do
  let tags := collectTagEnv Zlib.MiniZip.zip.sourceTU.items
  let writer := CTy.structTy "zip64_internal"
  let (ci, ciTy) ← fieldLayout? tags writer "ci"
  let (stream, streamTy) ← fieldLayout? tags ciTy "stream"
  let (buffer, bufferTy) ← fieldLayout? tags ciTy "buffered_data"
  return (ci + stream, sizeofTy tags streamTy, ci + buffer, sizeofTy tags bufferTy, sizeofTy tags writer)

theorem zipWriterLayout_eq : zipWriterLayout = some (120, 112, 296, 65536, 66232) := by cbv

/-- The stream and the complete output buffer fit in disjoint byte ranges of one
`zip64_internal`, exactly as passed to deflate by `zipOpenNewFileInZip4_64`. -/
theorem zipWriterSlices :
    ∃ stream streamBytes output capacity allocation,
      zipWriterLayout = some (stream, streamBytes, output, capacity, allocation) ∧
      0 < stream ∧ streamBytes = 112 ∧ stream + streamBytes ≤ output ∧
      capacity = 65536 ∧ output + capacity ≤ allocation := by
  exact ⟨120, 112, 296, 65536, 66232, zipWriterLayout_eq, by decide, rfl, by decide, rfl, by decide⟩

/-- A successful write at or after the start of the output buffer preserves every byte of
the embedded stream in the same allocation. The offsets and
lengths in this statement come from the translated MiniZip writer type. -/
theorem zipOutputPreservesStream {m m' : Mem} {b : BlockId} {blk : Block}
    {stream streamBytes output capacity allocation : Nat} {atByte : Int64} {bytes : List MemByte}
    (layout : zipWriterLayout = some (stream, streamBytes, output, capacity, allocation))
    (live : m.blocks b = some blk) (start : (output : Int) ≤ atByte.toInt)
    (write : m.writeBytes b atByte bytes = some m') :
    m'.readBytes b (Int64.ofNat stream) streamBytes = m.readBytes b (Int64.ofNat stream) streamBytes := by
  rw [zipWriterLayout_eq] at layout
  cases layout
  exact VCGen.readBytes_writeBytes_disjoint live write (by omega) (by decide)
    (Or.inr (by change (120 : Int) + 112 ≤ atByte.toInt; omega))

open C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- MiniZip's `deflateInit2` call terminates safely with the stream at the offset
computed in `zipWriterLayout_eq`. The allocation is live, its allocator callbacks
are null, and zlib has initialized its globals before the call. -/
theorem writerInitTerminates {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (lib : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (globals : LibGlobalsOk prog gEnv m0 os0 m os)
    {writer vb : BlockId} {versionOff : Int64} {versionLen : Nat}
    {level window memLevel strategy : BitVec 32}
    (fresh : (m0.blocks writer).isNone = true) (neErrno : writer ≠ os0.errnoBlk)
    (object : TypedCell (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) m (.ptr writer 0)
      (.structTy "zip64_internal"))
    (alloc : readField? prog.tags m (.ptr writer 120) "z_stream_s" "zalloc" = some .null)
    (free : readField? prog.tags m (.ptr writer 120) "z_stream_s" "zfree" = some .null)
    (version : m.strlenAt vb versionOff = some versionLen) :
    TerminatesSafely prog zlibPointerConfig (zlibExt userExt)
      (callEntryState deflateTU_fn_deflateInit2_ m os
        [.ptr writer 120, .int .i32 level, .int .i32 8, .int .i32 window, .int .i32 memLevel,
         .int .i32 strategy, .ptr vb versionOff, .int .i32 112]) := by
  let args : List Val := [.ptr writer 120, .int .i32 level, .int .i32 8, .int .i32 window,
    .int .i32 memLevel, .int .i32 strategy, .ptr vb versionOff, .int .i32 112]
  let fn := deflateTU_fn_deflateInit2_
  let c := deflateInit2ClosedSpec lib userExt
  have cell : TypedCell prog.tags m (.ptr writer 120) (.structTy "z_stream_s") := by
    obtain ⟨_, _, blk, hp, live, rwPerm, fits, aligned⟩ := object
    cases hp
    have geom : (sizeofTy (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) (.structTy "zip64_internal"),
        alignofTy (collectTagEnv Zlib.MiniZip.zip.sourceTU.items) (.structTy "zip64_internal")) =
        (66232, 8) := by cbv
    have sz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init lib).sizeEq
    have al : alignofTy prog.tags (.structTy "z_stream_s") = 8 := (zStreamLayoutOK_of_init lib).alignEq
    rw [show sizeofTy _ _ = 66232 from congrArg Prod.fst geom] at fits
    rw [show alignofTy _ _ = 8 from congrArg Prod.snd geom] at aligned
    refine ⟨_, _, blk, rfl, live, rwPerm, ?_, ?_⟩
    · rw [sz]
      exact inBounds_add (k := 120) fits (by decide)
    · rw [al]
      exact isAligned_add (k := 120) aligned (by decide) (by decide)
  have pre : c.spec.pre m os args := by
    rw [c.pre_eq]
    exact ⟨globals, _, _, _, _, _, _, _, _, rfl, Or.inr ⟨_, _, _, rfl, version⟩,
      Or.inr ⟨_, _, rfl, cell, fresh, neErrno, ⟨_, alloc, Or.inl rfl⟩, ⟨_, free, Or.inl rfl⟩⟩⟩
  have hd : stepDet prog zlibPointerConfig (callEntryState fn m os args) = some
      (.callFn c.spec.sym (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic)
        (args.map (·, .void)) [] .returnVal [] [] m os (.stop fn.retTy)) := by rw [c.sym_eq]; rfl
  apply WPTerm.terminatesSafely (Q := fun _ _ _ => True)
  apply c.spec.sound hd (by rw [c.retTy_eq, c.variadic_eq]; rfl) (by rw [c.paramTys_eq])
    (args := args) _ pre
  · intro rv m' os' hp
    rw [c.post_eq] at hp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, rfl, _⟩ := hp.1.1
    rw [c.retTy_eq]
    apply WPTerm.of_det_state (s' := .returned (.int .i32 r) m' os') _ (WPTerm.returned trivial)
    unfold stepDet
    simp [Cont.topRetTy, unwindReturn, fn, deflateTU_fn_deflateInit2_,
      CTy.isVoid, CTy.unqual, ofIntCast, IntKind.signed, IntKind.bits]
    exact congrArg (Val.int .i32) (BitVec.ofInt_toInt (x := r))
  · rw [c.paramTys_eq, c.variadic_eq]
    apply coerceCallArgs_of_valScalarTyped (by rfl)
    intro pv hp
    simp [args, deflateTU_fn_deflateInit2_] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩

end Zlib.Proof.Clients.MiniZip
