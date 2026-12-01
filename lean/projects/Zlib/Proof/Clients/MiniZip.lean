import Zlib.Code.contrib.minizip.«zip.c»
import Zlib.Proof.Deflate.Init.Top
import Zlib.Proof.Core.FrozenSpecsLazy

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

private theorem portableInitSuccess {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {b : BlockId} {off : Int64} {level method wb ml strat streamSz : BitVec 32}
    {ver : Val} {r : BitVec 32}
    (post : FrozenDeflateInit2Post prog gEnv m0 os0 m os
      [.ptr b off, .int .i32 level, .int .i32 method, .int .i32 wb,
       .int .i32 ml, .int .i32 strat, ver, .int .i32 streamSz] (.int .i32 r) m' os')
    (success : r.toInt = 0) :
    ∃ dw : DeflateWitness, b ∉ dw.ownedList ∧
      DeflateStateInv prog.tags gEnv m' (.ptr b off) dw ∧
      DeflateStateInvLazy prog.tags gEnv m' (.ptr b off) dw ∧
      StreamAccumulatorsInit prog.tags m' (.ptr b off) ∧
      DeflateRestSlack prog.tags m' dw ∧
      (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
        readField? prog.tags m' (.ptr b off) "z_stream_s" fld =
          readField? prog.tags m (.ptr b off) "z_stream_s" fld) ∧
      PreservesOutsideRange m m' b off 112 ∧
      LibGlobalsOk prog gEnv m0 os0 m' os' ∧
      (∀ b ∈ dw.ownedList, (m.blocks b).isNone = true) := by
  have more := post.2 (.ptr b off) r rfl rfl
  rcases post.1.1 with ⟨_, hglobals, strm, lev, meth, w, mem, st, sz, vp, rv, hargs, hret, _, hresult⟩
  have hp : strm = .ptr b off := by
    have h := congrArg List.head? hargs
    simpa using h.symm
  subst strm
  have hr : rv = r := by cases hret; rfl
  subst rv
  rcases hresult with ⟨_, sb, soff, dw, heq, hnot, hfresh, _, hinv, hacc, _, _, hfields, _, hpres, _⟩ | hfail
  · cases heq
    rcases more with ⟨_, sb', soff', dw', heq', _, _, hinv', _, slack⟩ | bad
    · cases heq'
      have e := deflateStateInv_unique_de hinv hinv'
      subst dw'
      exact ⟨dw, hnot, hinv, hinv.toLazy, hacc, slack, hfields, hpres, hglobals, hfresh⟩
    · exact False.elim (bad.1 success)
  · exact False.elim (hfail.1 success)

/-- MiniZip's `deflateInit2` call establishes the actual stream invariant on
success, at the offset computed in `zipWriterLayout_eq`. -/
theorem writerInitWitness {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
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
    WPTerm prog zlibPointerConfig (zlibExt userExt)
      (fun rv m' os' => ∀ r, rv = .int .i32 r → r.toInt = 0 →
        ∃ dw : DeflateWitness, writer ∉ dw.ownedList ∧
          DeflateStateInv prog.tags gEnv m' (.ptr writer 120) dw ∧
          DeflateStateInvLazy prog.tags gEnv m' (.ptr writer 120) dw ∧
          StreamAccumulatorsInit prog.tags m' (.ptr writer 120) ∧
          DeflateRestSlack prog.tags m' dw ∧
          (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
            readField? prog.tags m' (.ptr writer 120) "z_stream_s" fld =
              readField? prog.tags m (.ptr writer 120) "z_stream_s" fld) ∧
          PreservesOutsideRange m m' writer 120 112 ∧
          LibGlobalsOk prog gEnv m0 os0 m' os' ∧
          (∀ b ∈ dw.ownedList, (m.blocks b).isNone = true))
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
  have hret_ok : c.spec.retTy.isVoid = false ∧
      ∀ m0 os0 args' rv m1 os1, c.spec.post m0 os0 args' rv m1 os1 → ValScalarTyped c.spec.retTy rv := by
    constructor
    · rw [c.retTy_eq]
      rfl
    · intro m0 os0 args' rv m1 os1 hp
      rw [c.post_eq] at hp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, rfl, _⟩ := hp.1.1
      rw [c.retTy_eq]
      exact ⟨_, rfl⟩
  have hco : Sem.coerceCallArgs m c.spec.paramTys c.spec.variadic (args.map (·, .void)) = some args := by
    rw [c.paramTys_eq, c.variadic_eq]
    apply coerceCallArgs_of_valScalarTyped (by rfl)
    intro pv hp
    simp [args, deflateTU_fn_deflateInit2_] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩
  have hterm := c.spec.callEntryState fn c.sym_eq c.retTy_eq c.paramTys_eq c.variadic_eq
    (Or.inr hret_ok) (args := args) hco pre
  apply WPTerm.mono _ hterm
  intro rv m' os' hp r heq success
  rw [c.post_eq] at hp
  subst rv
  exact portableInitSuccess hp success

/-- The MiniZip writer initialization terminates safely. -/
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
         .int .i32 strategy, .ptr vb versionOff, .int .i32 112]) :=
  (writerInitWitness lib userExt globals fresh neErrno object alloc free version).terminatesSafely

end Zlib.Proof.Clients.MiniZip
