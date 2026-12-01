import Zlib.Code.contrib.minizip.«unzip.c»
import Zlib.Proof.Inflate.Core

namespace Zlib.Proof.Clients.MiniZipReader
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Layout of the exact translated unzip.c reader allocation. These fields are
    accessed by unzReadCurrentFile around its call to inflate. -/
def readerLayout : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let tags := collectTagEnv Zlib.MiniZip.unzip.sourceTU.items
  let ty := CTy.structTy "file_in_zip64_read_info_s"
  let (buffer, _) ← fieldLayout? tags ty "read_buffer"
  let (stream, streamTy) ← fieldLayout? tags ty "stream"
  let (position, _) ← fieldLayout? tags ty "pos_in_zipfile"
  let (total, _) ← fieldLayout? tags ty "total_out_64"
  let (crc, _) ← fieldLayout? tags ty "crc32"
  let (compressed, _) ← fieldLayout? tags ty "rest_read_compressed"
  let (uncompressed, _) ← fieldLayout? tags ty "rest_read_uncompressed"
  return (buffer, stream, sizeofTy tags streamTy, position, total, crc, compressed, uncompressed, sizeofTy tags ty)

theorem readerLayout_eq : readerLayout = some (0, 8, 112, 120, 160, 168, 184, 192, 320) := by cbv

/-- Updates to any of the five reader metadata fields following the stream cannot
    change any byte of the embedded stream. -/
theorem readerMetadataWritePreservesStream {m m' : Mem} {b : BlockId} {blk : Block}
    {atByte : Int64} {bytes : List MemByte}
    (live : m.blocks b = some blk) (start : (120 : Int) ≤ atByte.toInt)
    (write : m.writeBytes b atByte bytes = some m') :
    m'.readBytes b (Int64.ofNat 8) 112 = m.readBytes b (Int64.ofNat 8) 112 := by
  exact VCGen.readBytes_writeBytes_disjoint live write (by omega) (by decide)
    (Or.inr (by change (8 : Int) + 112 ≤ atByte.toInt; omega))

/-- A successful fill of the separately allocated compressed input block leaves
    the embedded stream untouched. -/
theorem readerInputWritePreservesStream {m m' : Mem} {reader input : BlockId}
    {offset : Int64} {bytes : List MemByte}
    (distinct : reader ≠ input) (write : m.writeBytes input offset bytes = some m') :
    m'.readBytes reader (Int64.ofNat 8) 112 = m.readBytes reader (Int64.ofNat 8) 112 := by
  unfold Mem.readBytes
  rw [C99.Proof.writeBytes_blocks_ne write distinct]

/-- The reader allocation begins at offset zero. Its translated object layout
    entails a valid aligned embedded z_stream cell at offset eight. -/
theorem readerStreamCell {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    (lib : InitLibzAllProps prog gEnv m0 os0) {reader : BlockId}
    (whole : TypedCell (collectTagEnv Zlib.MiniZip.unzip.sourceTU.items) m
      (.ptr reader (Int64.ofNat 0)) (.structTy "file_in_zip64_read_info_s")) :
    TypedCell prog.tags m (.ptr reader (Int64.ofNat 8)) (.structTy "z_stream_s") := by
  obtain ⟨b, off, blk, heq, hb, hp, hi, ha⟩ := whole
  cases heq
  have hsize : sizeofTy (collectTagEnv Zlib.MiniZip.unzip.sourceTU.items) (.structTy "file_in_zip64_read_info_s") = 320 := by cbv
  have halign : alignofTy (collectTagEnv Zlib.MiniZip.unzip.sourceTU.items) (.structTy "file_in_zip64_read_info_s") = 8 := by cbv
  have hi' : Mem.inBounds blk (Int64.ofNat 0) 320 = true := by simpa [hsize] using hi
  have ha' : Mem.isAligned blk (Int64.ofNat 0) 8 = true := by simpa [halign] using ha
  have hs := (zStreamLayoutOK_of_init lib).sizeEq
  have hal := (zStreamLayoutOK_of_init lib).alignEq
  change sizeofTy prog.tags (.structTy "z_stream_s") = 112 at hs
  change alignofTy prog.tags (.structTy "z_stream_s") = 8 at hal
  refine ⟨reader, Int64.ofNat 8, blk, rfl, hb, hp, ?_, ?_⟩
  · rw [hs]
    have h := inBounds_add (k := 8) (len' := 112) hi' (by decide)
    simpa using h
  · rw [hal]
    have bound : (Int64.ofNat 0).toInt + (8 : Int) < 2 ^ 63 := by decide
    have h := isAligned_add (k := 8) ha' (by decide) bound
    simpa using h

theorem miniZipReaderInflateInitTerminates {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (lib : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (globals : LibGlobalsOk prog gEnv m0 os0 m os)
    {reader vb : BlockId} {versionOff : Int64} {versionLen : Nat}
    (fresh : (m0.blocks reader).isNone = true) (neErrno : reader ≠ os0.errnoBlk)
    (whole : TypedCell (collectTagEnv Zlib.MiniZip.unzip.sourceTU.items) m
      (.ptr reader (Int64.ofNat 0)) (.structTy "file_in_zip64_read_info_s"))
    (alloc : readField? prog.tags m (.ptr reader (Int64.ofNat 8)) "z_stream_s" "zalloc" = some .null)
    (free : readField? prog.tags m (.ptr reader (Int64.ofNat 8)) "z_stream_s" "zfree" = some .null)
    (version : m.strlenAt vb versionOff = some versionLen) :
    TerminatesSafely prog zlibPointerConfig (zlibExt userExt)
      (callEntryState inflateTU_fn_inflateInit2_ m os
        [.ptr reader (Int64.ofNat 8), .int .i32 (BitVec.ofInt 32 (-15)), .ptr vb versionOff, .int .i32 112]) := by
  let args : List Val := [.ptr reader (Int64.ofNat 8), .int .i32 (BitVec.ofInt 32 (-15)), .ptr vb versionOff, .int .i32 112]
  let fn := inflateTU_fn_inflateInit2_
  let c := InflateCore.inflateInit2_frozenSpec lib userExt
  have pre : c.spec.pre m os args := by
    rw [c.pre_eq]
    exact ⟨globals, _, _, _, _, rfl, Or.inr ⟨_, _, _, rfl, version⟩,
      Or.inr ⟨_, _, rfl, readerStreamCell lib whole, fresh, neErrno, ⟨_, alloc, Or.inl rfl⟩, ⟨_, free, Or.inl rfl⟩⟩⟩
  have hd : stepDet prog zlibPointerConfig (callEntryState fn m os args) = some
      (.callFn c.spec.sym (.fnPtr fn.retTy (fn.params.map (·.ty)) fn.variadic)
        (args.map (·, .void)) [] .returnVal [] [] m os (.stop fn.retTy)) := by rw [c.sym_eq]; rfl
  apply WPTerm.terminatesSafely (Q := fun _ _ _ => True)
  apply c.spec.sound hd (by rw [c.retTy_eq, c.variadic_eq]; rfl) (by rw [c.paramTys_eq])
    (args := args) _ pre
  · intro rv m' os' hp
    rw [c.post_eq] at hp
    obtain ⟨_, _, _, _, _, _, r, _, rfl, _⟩ := hp.1.1
    rw [c.retTy_eq]
    apply WPTerm.of_det_state (s' := .returned (.int .i32 r) m' os') _ (WPTerm.returned trivial)
    unfold stepDet
    simp [Cont.topRetTy, unwindReturn, fn, inflateTU_fn_inflateInit2_,
      CTy.isVoid, CTy.unqual, ofIntCast, IntKind.signed, IntKind.bits]
    exact congrArg (Val.int .i32) (BitVec.ofInt_toInt (x := r))
  · rw [c.paramTys_eq, c.variadic_eq]
    apply coerceCallArgs_of_valScalarTyped (by rfl)
    intro pv hp
    simp [args, inflateTU_fn_inflateInit2_] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩

end Zlib.Proof.Clients.MiniZipReader
